module

public import PaperLib.Analysis.FixedPoint.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Anderson Least-Squares Minimizers, Trajectories, and Gram Realizations

This module develops the Hilbert-projection least-squares theory of Anderson acceleration,
depth-one normal equations and residual-difference bounds, full sliding-window Anderson
trajectories, and finite-dimensional positive-definite Gram, Cholesky and reduced-QR, Euclidean,
and diagonally lumped bilinear-form realizations.

## Main declarations

- `IsAndersonMinimizer`, `exists_isAndersonMinimizer`, `andersonMinimizer`, `andersonGain`,
  `IsAndersonTrajectory`, `halvingTrajectorySeq`, `halvingTrajectoryWeights`: affine least-squares
  residual minimization, unconditional Hilbert-projection existence, normal equations, uniqueness,
  optimization gain factors, cross-norm comparisons, depth-one orthogonality bounds, and full
  sliding-window Anderson trajectories.
- `gramForm`, `residualCoordMatrix`, `euclidCoordForm`, `lumpedDiagForm`: finite-dimensional
  positive-definite Gram forms, Cholesky and reduced-QR least-squares reformulation, discrete
  Euclidean coordinate forms, and diagonally lumped mass forms.

## References

* Giulia Sambataro, Irina Tezaur, *On the role of relaxation and acceleration in the
  non-overlapping Schwarz alternating method for coupling*, arXiv:2603.17143 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section AndersonMinimizer

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine least-squares optimality predicate: $\alpha$ has unit sum and minimizes
$\|\sum_{j=0}^{m} \alpha_j w_j\|_B$ among all unit-sum affine weights $\alpha'$. -/
def IsAndersonMinimizer (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {m : ℕ} (w : Fin (m + 1) → E)
    (α : Fin (m + 1) → ℝ) : Prop :=
  IsAffineWeight α ∧
    ∀ α' : Fin (m + 1) → ℝ, IsAffineWeight α' →
      formNorm B (affineComb w α) ≤ formNorm B (affineComb w α')

/-- Defining equivalence unfolding `IsAndersonMinimizer` into unit sum and minimal `formNorm`
among unit-sum weights. -/
@[simp, grind =]
lemma isAndersonMinimizer_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} :
    IsAndersonMinimizer B w α ↔
      IsAffineWeight α ∧
        ∀ α' : Fin (m + 1) → ℝ, IsAffineWeight α' →
          formNorm B (affineComb w α) ≤ formNorm B (affineComb w α') :=
  Iff.rfl

/-- Optimization gain factor $\theta = \|\sum_{j=0}^{m} \alpha_j w_j\|_B / \|w_0\|_B$ measuring
the residual contraction achieved by the affine combination relative to $w_0$ (equal to $0$ when
$\|w_0\|_B = 0$ by real division convention). -/
noncomputable def andersonGain (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {m : ℕ} (w : Fin (m + 1) → E)
    (α : Fin (m + 1) → ℝ) : ℝ :=
  formNorm B (affineComb w α) / formNorm B (w 0)

/-- Explicit formula unfolding `andersonGain` to $\|\sum_j \alpha_j w_j\|_B / \|w_0\|_B$. -/
lemma andersonGain_def (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {m : ℕ} (w : Fin (m + 1) → E)
    (α : Fin (m + 1) → ℝ) :
    andersonGain B w α = formNorm B (affineComb w α) / formNorm B (w 0) :=
  rfl

/-- Evaluating `andersonGain` on the zero window vanishes identically. -/
@[simp, grind =]
lemma andersonGain_zero (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {m : ℕ} (α : Fin (m + 1) → ℝ) :
    andersonGain B (0 : Fin (m + 1) → E) α = 0 := by
  simp [andersonGain_def]

/-- Evaluating `andersonGain` at the zero weight vector vanishes identically. -/
@[simp, grind =]
lemma andersonGain_zero_right (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {m : ℕ} (w : Fin (m + 1) → E) :
    andersonGain B w 0 = 0 := by
  simp [andersonGain_def]

/-- Nonnegativity of the optimization gain factor: $0 \le \mathrm{andersonGain}(B, w, \alpha)$. -/
lemma andersonGain_nonneg (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {m : ℕ} (w : Fin (m + 1) → E)
    (α : Fin (m + 1) → ℝ) : 0 ≤ andersonGain B w α :=
  div_nonneg (formNorm_nonneg B _) (formNorm_nonneg B _)

/-- If a weight vector achieves residual norm at most $\|w_0\|_B$, then its Anderson gain
factor satisfies $\theta_B(w, \alpha) \le 1$. -/
lemma andersonGain_le_one_of_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hle : formNorm B (affineComb w α) ≤ formNorm B (w 0)) :
    andersonGain B w α ≤ 1 := by
  rw [andersonGain_def]
  rcases (formNorm_nonneg B (w 0)).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr hle

namespace IsAndersonMinimizer

/-- Every Anderson minimizer is a unit-sum affine weight. -/
lemma isAffineWeight {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsAndersonMinimizer B w α) : IsAffineWeight α :=
  hα.1

/-- Optimality of an Anderson minimizer against any competing affine weight $\alpha'$. -/
lemma formNorm_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α α' : Fin (m + 1) → ℝ} (hα : IsAndersonMinimizer B w α) (hα' : IsAffineWeight α') :
    formNorm B (affineComb w α) ≤ formNorm B (affineComb w α') :=
  hα.2 α' hα'

/-- An Anderson minimizer does no worse than the latest residual $w_0$:
$\|\sum_j \alpha_j w_j\|_B \le \|w_0\|_B$. -/
lemma formNorm_affineComb_le_zero {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsAndersonMinimizer B w α) :
    formNorm B (affineComb w α) ≤ formNorm B (w 0) := by
  have h := hα.formNorm_le (isAffineWeight_single_zero m)
  rwa [affineComb_single_zero] at h

/-- For any Anderson minimizer $\alpha$, the optimization gain satisfies
$\mathrm{andersonGain}(B, w, \alpha) \le 1$. -/
lemma andersonGain_le_one {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsAndersonMinimizer B w α) :
    andersonGain B w α ≤ 1 :=
  andersonGain_le_one_of_le hα.formNorm_affineComb_le_zero

/-- For any Anderson minimizer $\alpha$, $\|\sum_j \alpha_j w_j\|_B =
\mathrm{andersonGain}(B, w, \alpha) \cdot \|w_0\|_B$ unconditionally (including when
$\|w_0\|_B = 0$). -/
lemma formNorm_affineComb_eq_andersonGain_mul {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ}
    {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ} (hα : IsAndersonMinimizer B w α) :
    formNorm B (affineComb w α) = andersonGain B w α * formNorm B (w 0) := by
  rw [andersonGain_def]
  rcases eq_or_lt_of_le (formNorm_nonneg B (w 0)) with h0 | hpos
  · have hle := hα.formNorm_affineComb_le_zero
    rw [← h0] at hle ⊢
    rw [mul_zero]
    exact le_antisymm hle (formNorm_nonneg B _)
  · exact (div_mul_cancel₀ _ hpos.ne').symm

end IsAndersonMinimizer

/-- On $\mathbb{R}$ with $B(x, y) = x y$, the weight $(0, 1)$ is an Anderson minimizer for
$w = (1, 0)$. -/
lemma isAndersonMinimizer_real_pair :
    IsAndersonMinimizer (LinearMap.mul ℝ ℝ) ![(1 : ℝ), 0] ![0, 1] := by
  refine ⟨by simp [isAffineWeight_iff, Fin.sum_univ_two], fun α' _ ↦ ?_⟩
  have h0 : affineComb ![(1 : ℝ), 0] ![0, 1] = 0 := by
    simp [affineComb_def, Fin.sum_univ_two]
  rw [h0, formNorm_zero]
  exact formNorm_nonneg (LinearMap.mul ℝ ℝ) _

/-- Positive non-vacuity witness for `IsAndersonMinimizer` on $\mathbb{R}$. -/
lemma exists_isAndersonMinimizer_real :
    ∃ α : Fin 2 → ℝ, IsAndersonMinimizer (LinearMap.mul ℝ ℝ) ![(1 : ℝ), 0] α :=
  ⟨![0, 1], isAndersonMinimizer_real_pair⟩

/-- Non-tautology witness: on $\mathbb{R}$, the weight $(1, 0)$ fails `IsAndersonMinimizer` for
$w = (1, 0)$. -/
lemma not_isAndersonMinimizer_real_pair :
    ¬ IsAndersonMinimizer (LinearMap.mul ℝ ℝ) ![(1 : ℝ), 0] ![1, 0] := by
  intro h
  have hle := h.formNorm_le isAndersonMinimizer_real_pair.isAffineWeight
  have h1 : affineComb ![(1 : ℝ), 0] ![1, 0] = 1 := by simp [affineComb_def, Fin.sum_univ_two]
  have h0 : affineComb ![(1 : ℝ), 0] ![0, 1] = 0 := by simp [affineComb_def, Fin.sum_univ_two]
  rw [h1, h0, formNorm_zero, formNorm_def] at hle
  norm_num at hle

/-- There exists a unit-sum weight failing `IsAndersonMinimizer` on $\mathbb{R}$. -/
lemma exists_not_isAndersonMinimizer :
    ∃ α : Fin 2 → ℝ, ¬ IsAndersonMinimizer (LinearMap.mul ℝ ℝ) ![(1 : ℝ), 0] α :=
  ⟨![1, 0], not_isAndersonMinimizer_real_pair⟩

/-- Normal-equation characterization of Anderson minimizers under an inner-product form $B$:
$\alpha$ minimizes $\|\sum_j \alpha_j w_j\|_B$ over unit-sum weights if and only if
$\sum_j \alpha_j = 1$ and $B(\sum_j \alpha_j w_j, w_0 - w_{i+1}) = 0$ for all
$i \in \mathrm{Fin}\,m$. -/
theorem isAndersonMinimizer_iff_forall_apply_sub_eq_zero {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ} :
    IsAndersonMinimizer B w α ↔
      IsAffineWeight α ∧ ∀ i : Fin m, B (affineComb w α) (w 0 - w i.succ) = 0 := by
  constructor
  · rintro ⟨hα, hmin⟩
    refine ⟨hα, fun i ↦ ?_⟩
    set r := affineComb w α
    set d := w 0 - w i.succ
    by_cases hd : d = 0
    · simp [hd]
    · have hdd_pos : 0 < B d d := hB.apply_self_pos hd
      let t : ℝ := B r d / B d d
      let γ : Fin m → ℝ := fun k ↦ α k.succ + if k = i then t else 0
      let αSub := (affineWeightEquiv m).symm γ
      have hcomb : affineComb w αSub.val = r - t • d := by
        have h1 := affineComb_symm_affineWeightEquiv w γ
        have h2 := affineComb_eq_sub_sum_sub w hα
        have hsum : ∑ k : Fin m, γ k • (w 0 - w k.succ) =
            (∑ k : Fin m, α k.succ • (w 0 - w k.succ)) + t • d := by
          simp only [γ, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, d]
        rw [h1, hsum]
        dsimp only [r]
        rw [h2]
        abel
      have hle_norm : formNorm B r ≤ formNorm B (r - t • d) := by
        simpa [hcomb] using hmin αSub.val αSub.property
      have hle_sq : formNorm B r ^ 2 ≤ formNorm B (r - t • d) ^ 2 :=
        pow_le_pow_left₀ (formNorm_nonneg B r) hle_norm 2
      rw [formNorm_sub_sq hB, formNorm_smul, mul_pow, sq_abs, formNorm_sq hB d] at hle_sq
      simp only [map_smul, smul_eq_mul] at hle_sq
      have ht_calc :
          formNorm B r ^ 2 - 2 * (t * B r d) + t ^ 2 * B d d =
            formNorm B r ^ 2 - (B r d) ^ 2 / B d d := by
        dsimp only [t]
        field_simp [hdd_pos.ne']
        ring
      rw [ht_calc] at hle_sq
      have hsq_nonpos : (B r d) ^ 2 / B d d ≤ 0 := by linarith
      have hnum_nonpos : (B r d) ^ 2 ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact not_lt_of_ge hsq_nonpos (div_pos hpos hdd_pos)
      exact sq_eq_zero_iff.mp (le_antisymm hnum_nonpos (sq_nonneg (B r d)))
  · rintro ⟨hα, horth⟩
    refine ⟨hα, fun α' hα' ↦ ?_⟩
    have hdiff : affineComb w α' - affineComb w α =
        ∑ i : Fin m, (α i.succ - α' i.succ) • (w 0 - w i.succ) := by
      rw [affineComb_eq_sub_sum_sub w hα', affineComb_eq_sub_sum_sub w hα]
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    have horth_diff : B (affineComb w α) (affineComb w α' - affineComb w α) = 0 := by
      rw [hdiff, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [horth i]
    have hpyth : formNorm B (affineComb w α') ^ 2 =
        formNorm B (affineComb w α) ^ 2 +
          formNorm B (affineComb w α' - affineComb w α) ^ 2 := by
      have heq : affineComb w α' = affineComb w α + (affineComb w α' - affineComb w α) := by abel
      conv_lhs => rw [heq]
      exact formNorm_add_sq_of_apply_eq_zero hB horth_diff
    have hsq_le : formNorm B (affineComb w α) ^ 2 ≤ formNorm B (affineComb w α') ^ 2 := by
      linarith [sq_nonneg (formNorm B (affineComb w α' - affineComb w α))]
    exact nonneg_le_nonneg_of_sq_le_sq (formNorm_nonneg B _)
      (by simpa [sq] using hsq_le)

end AndersonMinimizer

section AndersonProjectionAndDepthOne

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Unconditional existence of an Anderson least-squares minimizer for every inner-product form $B$,
depth $m \in \mathbb{N}$, and vector window $w : \mathrm{Fin}(m + 1) \to E$, proved by orthogonal
projection onto the finite-dimensional difference subspace
$\mathrm{span}_{\mathbb{R}}\{w_0 - w_{i+1} \mid i \in \mathrm{Fin}\,m\}$. -/
theorem exists_isAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) :
    ∃ α : Fin (m + 1) → ℝ, IsAndersonMinimizer B w α := by
  let : InnerProductSpace.Core ℝ E := hB.toCore
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore (𝕜 := ℝ) inferInstance
  let K : Submodule ℝ E := Submodule.span ℝ (Set.range fun i : Fin m ↦ w 0 - w i.succ)
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let p : E := K.starProjection (w 0)
  have hp_mem : p ∈ K := Submodule.starProjection_apply_mem K (w 0)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp_mem
  let γ : Fin m → ℝ := fun i ↦ c i
  have hγ : ∑ i : Fin m, γ i • (w 0 - w i.succ) = p := by
    rw [← hc]
    exact (Finsupp.sum_fintype c (fun i a ↦ a • (w 0 - w i.succ))
      (fun _ ↦ zero_smul ℝ _)).symm
  let αSub := (affineWeightEquiv m).symm γ
  refine ⟨αSub.val, (isAndersonMinimizer_iff_forall_apply_sub_eq_zero hB).mpr ⟨αSub.property, fun
      i ↦ ?_⟩⟩
  have hcomb : affineComb w αSub.val = w 0 - p := by
    rw [affineComb_symm_affineWeightEquiv, hγ]
  have hmem : w 0 - w i.succ ∈ K := Submodule.subset_span ⟨i, rfl⟩
  have horth : inner ℝ (w 0 - p) (w 0 - w i.succ) = 0 :=
    K.starProjection_inner_eq_zero (w 0) (w 0 - w i.succ) hmem
  have hinner : inner ℝ (w 0 - p) (w 0 - w i.succ) = B (w 0 - p) (w 0 - w i.succ) := rfl
  rw [hcomb, ← hinner]
  exact horth

/-- Canonical choice of an Anderson least-squares minimizer associated to an inner-product form
$B$ and residual window $w$. -/
noncomputable def andersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) : Fin (m + 1) → ℝ :=
  Classical.choose (exists_isAndersonMinimizer hB w)

/-- Explicit formula unfolding `andersonMinimizer` to `Classical.choose` applied to
`exists_isAndersonMinimizer`. -/
lemma andersonMinimizer_def {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) :
    andersonMinimizer hB w = Classical.choose (exists_isAndersonMinimizer hB w) :=
  rfl

/-- `andersonMinimizer` satisfies `IsAndersonMinimizer`. -/
lemma andersonMinimizer_spec {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) :
    IsAndersonMinimizer B w (andersonMinimizer hB w) :=
  Classical.choose_spec (exists_isAndersonMinimizer hB w)

/-- `andersonMinimizer` is a unit-sum affine weight. -/
lemma isAffineWeight_andersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) :
    IsAffineWeight (andersonMinimizer hB w) :=
  (andersonMinimizer_spec hB w).isAffineWeight

/-- The entries of `andersonMinimizer` sum to $1$. -/
@[simp, grind =]
lemma sum_andersonMinimizer_eq_one {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) :
    ∑ j : Fin (m + 1), andersonMinimizer hB w j = 1 :=
  isAffineWeight_iff.mp (isAffineWeight_andersonMinimizer hB w)

/-- Uniqueness of the Anderson minimizer when the residual differences
$i \mapsto w_0 - w_{i+1}$ are linearly independent over $\mathbb{R}$. -/
theorem IsAndersonMinimizer.eq_of_linearIndependent {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E}
    (hli : LinearIndependent ℝ (fun i : Fin m ↦ w 0 - w i.succ))
    {α₁ α₂ : Fin (m + 1) → ℝ} (hα₁ : IsAndersonMinimizer B w α₁)
    (hα₂ : IsAndersonMinimizer B w α₂) : α₁ = α₂ := by
  obtain ⟨hw₁, horth₁⟩ := (isAndersonMinimizer_iff_forall_apply_sub_eq_zero hB).mp hα₁
  obtain ⟨hw₂, horth₂⟩ := (isAndersonMinimizer_iff_forall_apply_sub_eq_zero hB).mp hα₂
  have hcomb_eq : affineComb w α₁ = affineComb w α₂ := by
    set v₁ := affineComb w α₁
    set v₂ := affineComb w α₂
    have hdiff : v₁ - v₂ = ∑ i : Fin m, (α₂ i.succ - α₁ i.succ) • (w 0 - w i.succ) := by
      dsimp only [v₁, v₂]
      rw [affineComb_eq_sub_sum_sub w hw₁, affineComb_eq_sub_sum_sub w hw₂]
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    have hself : B (v₁ - v₂) (v₁ - v₂) = 0 := by
      rw [congrArg (B (v₁ - v₂)) hdiff, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, map_sub B v₁ v₂, LinearMap.sub_apply, horth₁ i, horth₂ i,
        sub_zero, mul_zero]
    exact sub_eq_zero.mp (hB.apply_self_eq_zero_iff.mp hself)
  exact eq_of_affineComb_eq_of_linearIndependent hw₁ hw₂ hcomb_eq hli

/-- Existence and uniqueness of the Anderson minimizer when the residual differences
$i \mapsto w_0 - w_{i+1}$ are linearly independent over $\mathbb{R}$. -/
theorem existsUnique_isAndersonMinimizer_of_linearIndependent {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E}
    (hli : LinearIndependent ℝ (fun i : Fin m ↦ w 0 - w i.succ)) :
    ∃! α : Fin (m + 1) → ℝ, IsAndersonMinimizer B w α :=
  ⟨andersonMinimizer hB w, andersonMinimizer_spec hB w,
    fun _ hα ↦ hα.eq_of_linearIndependent hB hli (andersonMinimizer_spec hB w)⟩

/-- Cross-norm comparison between competing optimization norms $B_1$ and $B_2$: if $\alpha_1$
minimizes $\|\cdot\|_{B_1}$ and $\alpha_2$ minimizes $\|\cdot\|_{B_2}$, then
$\|\sum_j \alpha_{1,j} w_j\|_{B_1} \le \|\sum_j \alpha_{2,j} w_j\|_{B_1}$. -/
theorem formNorm_affineComb_le_of_isAndersonMinimizer {B₁ B₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ}
    {w : Fin (m + 1) → E} {α₁ α₂ : Fin (m + 1) → ℝ}
    (hα₁ : IsAndersonMinimizer B₁ w α₁) (hα₂ : IsAndersonMinimizer B₂ w α₂) :
    formNorm B₁ (affineComb w α₁) ≤ formNorm B₁ (affineComb w α₂) :=
  hα₁.formNorm_le hα₂.isAffineWeight

/-- Zero-minimum equivalence across inner-product forms: the minimum affine residual norm vanishes
in $\|\cdot\|_{B_1}$ if and only if it vanishes in $\|\cdot\|_{B_2}$. -/
theorem formNorm_affineComb_eq_zero_iff_of_isAndersonMinimizer {B₁ B₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB₁ : IsInnerProductForm B₁) (hB₂ : IsInnerProductForm B₂) {m : ℕ} {w : Fin (m + 1) → E}
    {α₁ α₂ : Fin (m + 1) → ℝ} (hα₁ : IsAndersonMinimizer B₁ w α₁)
    (hα₂ : IsAndersonMinimizer B₂ w α₂) :
    formNorm B₁ (affineComb w α₁) = 0 ↔ formNorm B₂ (affineComb w α₂) = 0 := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hw0 : affineComb w α₁ = 0 := (formNorm_eq_zero_iff hB₁).mp h1
    have hle := hα₂.formNorm_le hα₁.isAffineWeight
    rw [hw0, formNorm_zero] at hle
    exact le_antisymm hle (formNorm_nonneg B₂ _)
  · have hw0 : affineComb w α₂ = 0 := (formNorm_eq_zero_iff hB₂).mp h2
    have hle := hα₁.formNorm_le hα₂.isAffineWeight
    rw [hw0, formNorm_zero] at hle
    exact le_antisymm hle (formNorm_nonneg B₁ _)

namespace IsAndersonMinimizer

/-- For a depth-$1$ Anderson minimizer $(\alpha_0, \alpha_1)$, $\alpha_0 + \alpha_1 = 1$. -/
lemma add_eq_one_of_fin_two {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {w₀ w₁ : E} {α₀ α₁ : ℝ}
    (hα : IsAndersonMinimizer B ![w₀, w₁] ![α₀, α₁]) : α₀ + α₁ = 1 := by
  simpa [isAffineWeight_iff, Fin.sum_univ_two] using hα.isAffineWeight

/-- Depth-$1$ normal equation: if $(\alpha_0, \alpha_1)$ minimizes
$\|\alpha_0 w_0 + \alpha_1 w_1\|_B$ under an inner-product form $B$, then
$\alpha_1 \|w_0 - w_1\|_B^2 = B(w_0, w_0 - w_1)$. -/
theorem mul_formNorm_sub_sq_eq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {w₀ w₁ : E} {α₀ α₁ : ℝ} (hα : IsAndersonMinimizer B ![w₀, w₁] ![α₀, α₁]) :
    α₁ * formNorm B (w₀ - w₁) ^ 2 = B w₀ (w₀ - w₁) := by
  obtain ⟨hw, horth⟩ := (isAndersonMinimizer_iff_forall_apply_sub_eq_zero hB).mp hα
  have h0 := horth 0
  have hd : (![w₀, w₁] 0 : E) - ![w₀, w₁] ((0 : Fin 1).succ) = w₀ - w₁ := rfl
  have hcomb : affineComb ![w₀, w₁] ![α₀, α₁] = w₀ - α₁ • (w₀ - w₁) := by
    simpa using affineComb_eq_sub_sum_sub ![w₀, w₁] hw
  rw [hd, hcomb, map_sub B, LinearMap.sub_apply, map_smul B, LinearMap.smul_apply,
    smul_eq_mul, ← formNorm_sq hB] at h0
  linarith

/-- Depth-$1$ Pythagorean identity: for an Anderson minimizer $(\alpha_0, \alpha_1)$ under an
inner-product form $B$,
$\|\alpha_0 w_0 + \alpha_1 w_1\|_B^2 + \alpha_1^2 \|w_0 - w_1\|_B^2 = \|w_0\|_B^2$. -/
theorem formNorm_add_sq_add_mul_sq_eq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {w₀ w₁ : E} {α₀ α₁ : ℝ} (hα : IsAndersonMinimizer B ![w₀, w₁] ![α₀, α₁]) :
    formNorm B (α₀ • w₀ + α₁ • w₁) ^ 2 + α₁ ^ 2 * formNorm B (w₀ - w₁) ^ 2 =
      formNorm B w₀ ^ 2 := by
  obtain ⟨hw, horth⟩ := (isAndersonMinimizer_iff_forall_apply_sub_eq_zero hB).mp hα
  have h0 : B (affineComb ![w₀, w₁] ![α₀, α₁]) (w₀ - w₁) = 0 := by simpa using horth 0
  have hcomb_add : affineComb ![w₀, w₁] ![α₀, α₁] = α₀ • w₀ + α₁ • w₁ := by
    simp [affineComb_def, Fin.sum_univ_two]
  have hcomb_sub : affineComb ![w₀, w₁] ![α₀, α₁] = w₀ - α₁ • (w₀ - w₁) := by
    simpa using affineComb_eq_sub_sum_sub ![w₀, w₁] hw
  have hw0_decomp : w₀ = (α₀ • w₀ + α₁ • w₁) + α₁ • (w₀ - w₁) := by
    rw [← hcomb_add, hcomb_sub]
    abel
  have horth_smul : B (α₀ • w₀ + α₁ • w₁) (α₁ • (w₀ - w₁)) = 0 := by
    rw [← hcomb_add, map_smul, smul_eq_mul, h0, mul_zero]
  conv_rhs => rw [hw0_decomp]
  rw [formNorm_add_sq_of_apply_eq_zero hB horth_smul, formNorm_smul, mul_pow, sq_abs]

/-- Unconditional product bound $|\alpha_1| \|w_0 - w_1\|_B \le \|w_0\|_B$ for any depth-$1$
Anderson minimizer $(\alpha_0, \alpha_1)$. -/
theorem abs_mul_formNorm_sub_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {w₀ w₁ : E} {α₀ α₁ : ℝ} (hα : IsAndersonMinimizer B ![w₀, w₁] ![α₀, α₁]) :
    |α₁| * formNorm B (w₀ - w₁) ≤ formNorm B w₀ := by
  have hpyth := hα.formNorm_add_sq_add_mul_sq_eq hB
  have hsq : (|α₁| * formNorm B (w₀ - w₁)) * (|α₁| * formNorm B (w₀ - w₁)) ≤
      formNorm B w₀ * formNorm B w₀ := by
    have hnonneg := sq_nonneg (formNorm B (α₀ • w₀ + α₁ • w₁))
    have habs : |α₁| * |α₁| = α₁ ^ 2 := by rw [← sq, sq_abs]
    nlinarith
  exact nonneg_le_nonneg_of_sq_le_sq (formNorm_nonneg B w₀) hsq

/-- Depth-$1$ residual-difference bound: when $\alpha_1 \ne 0$, any Anderson minimizer
$(\alpha_0, \alpha_1)$ satisfies $\|w_0 - w_1\|_B \le \frac{1}{|\alpha_1|} \|w_0\|_B$. -/
theorem formNorm_sub_le_one_div_abs_mul {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {w₀ w₁ : E} {α₀ α₁ : ℝ} (hα : IsAndersonMinimizer B ![w₀, w₁] ![α₀, α₁]) (hα₁ : α₁ ≠ 0) :
    formNorm B (w₀ - w₁) ≤ (1 / |α₁|) * formNorm B w₀ := by
  have habs_pos : 0 < |α₁| := abs_pos.mpr hα₁
  rw [one_div_mul_eq_div, le_div_iff₀' habs_pos]
  exact hα.abs_mul_formNorm_sub_le hB

end IsAndersonMinimizer

end AndersonProjectionAndDepthOne

section AndersonTrajectory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Full depth-$m$ Anderson acceleration trajectory predicate for an operator $G : E \to E$,
optimization bilinear form $B$, damping sequence $\beta : \mathbb{N} \to \mathbb{R}$, iterates
$u : \mathbb{N} \to E$, and weight sequence $\alpha_k : \mathrm{Fin}(\min(k, m) + 1) \to
\mathbb{R}$: $u_1 = G(u_0)$, and for every $k \ge 1$, $\alpha_k$ minimizes the $B$-norm of the
windowed residual combination and $u_{k+1}$ is updated by `andersonStep`. -/
def IsAndersonTrajectory (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (G : E → E) (m : ℕ) (β : ℕ → ℝ) (u : ℕ → E)
    (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ) : Prop :=
  u 1 = G (u 0) ∧
    ∀ k : ℕ, 1 ≤ k →
      IsAndersonMinimizer B (fun j ↦ andersonResidual G (andersonWindow u m k j)) (α k) ∧
        u (k + 1) = andersonStep G (andersonWindow u m k) (α k) (β k)

/-- Defining equivalence unfolding `IsAndersonTrajectory` into the Picard initial step and
stepwise least-squares `andersonStep` updates. -/
@[simp, grind =]
lemma isAndersonTrajectory_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {G : E → E} {m : ℕ} {β : ℕ → ℝ}
    {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ} :
    IsAndersonTrajectory B G m β u α ↔
      u 1 = G (u 0) ∧
        ∀ k : ℕ, 1 ≤ k →
          IsAndersonMinimizer B (fun j ↦ andersonResidual G (andersonWindow u m k j)) (α k) ∧
            u (k + 1) = andersonStep G (andersonWindow u m k) (α k) (β k) :=
  Iff.rfl

/-- Explicit depth-$1$ Anderson iterate sequence $(2, 1, 0, 0, \dots)$ on $\mathbb{R}$ for the
contractive map $G(x) = x / 2$, reaching the fixed point $0$ in a single accelerated step. -/
def halvingTrajectorySeq : ℕ → ℝ
  | 0 => 2
  | 1 => 1
  | _ + 2 => 0

/-- Explicit function-level formula unfolding `halvingTrajectorySeq`. -/
lemma halvingTrajectorySeq_def :
    halvingTrajectorySeq = fun
      | 0 => (2 : ℝ)
      | 1 => 1
      | _ + 2 => 0 :=
  rfl

/-- The initial iterate of `halvingTrajectorySeq` is $2$. -/
@[simp, grind =]
lemma halvingTrajectorySeq_zero : halvingTrajectorySeq 0 = 2 :=
  rfl

/-- The first iterate of `halvingTrajectorySeq` is $1$. -/
@[simp, grind =]
lemma halvingTrajectorySeq_one : halvingTrajectorySeq 1 = 1 :=
  rfl

/-- Every iterate of `halvingTrajectorySeq` from index $2$ onward vanishes. -/
@[simp, grind =]
lemma halvingTrajectorySeq_add_two (n : ℕ) : halvingTrajectorySeq (n + 2) = 0 :=
  rfl

/-- Optimal affine weights accompanying `halvingTrajectorySeq` for $G(x) = x / 2$ at depth
$m = 1$: $\alpha_1 = (2, -1)$ at step $k = 1$ and $\alpha_k = e_0$ for $k \ne 1$. -/
def halvingTrajectoryWeights : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ
  | 0 => Pi.single 0 1
  | 1 => ![2, -1]
  | _ + 2 => Pi.single 0 1

/-- Explicit dependent-function formula unfolding `halvingTrajectoryWeights`. -/
lemma halvingTrajectoryWeights_def :
    halvingTrajectoryWeights = fun
      | 0 => Pi.single 0 1
      | 1 => ![2, -1]
      | _ + 2 => Pi.single 0 1 :=
  rfl

/-- The initial weight vector of `halvingTrajectoryWeights` is the basis weight $e_0$. -/
@[simp, grind =]
lemma halvingTrajectoryWeights_zero : halvingTrajectoryWeights 0 = Pi.single 0 1 :=
  rfl

/-- At step $k = 1$, `halvingTrajectoryWeights` equals $(2, -1)$. -/
@[simp, grind =]
lemma halvingTrajectoryWeights_one : halvingTrajectoryWeights 1 = ![2, -1] :=
  rfl

/-- From step $k = 2$ onward, `halvingTrajectoryWeights` equals the basis weight $e_0$. -/
@[simp, grind =]
lemma halvingTrajectoryWeights_add_two (n : ℕ) :
    halvingTrajectoryWeights (n + 2) = Pi.single 0 1 :=
  rfl

/-- Non-vacuity witness: `halvingTrajectorySeq` and `halvingTrajectoryWeights` form a valid
depth-$1$ Anderson trajectory on $\mathbb{R}$ for $G(x) = x / 2$. -/
lemma isAndersonTrajectory_halving :
    IsAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1 (fun _ ↦ 1)
      halvingTrajectorySeq halvingTrajectoryWeights := by
  refine ⟨by norm_num [halvingTrajectorySeq], fun k hk ↦ ?_⟩
  match k with
  | 1 =>
    have hm : 2 = min 1 1 + 1 := by simp
    have hf0 : finCongr hm 0 = 0 := rfl
    have hf1 : finCongr hm 1 = 1 := rfl
    constructor
    · refine ⟨?_, fun α' _ ↦ ?_⟩
      · rw [isAffineWeight_iff, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
        norm_num [halvingTrajectoryWeights]
      · have h0 :
            affineComb
              (fun j : Fin (min 1 1 + 1) ↦
                andersonResidual (fun x : ℝ ↦ x / 2) (andersonWindow halvingTrajectorySeq 1 1 j))
              (halvingTrajectoryWeights 1) = 0 := by
          rw [affineComb_def, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
          norm_num [halvingTrajectoryWeights, andersonWindow_apply, halvingTrajectorySeq,
            andersonResidual_apply]
        rw [h0, formNorm_zero]
        exact formNorm_nonneg _ _
    · rw [andersonStep_one, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
      norm_num [halvingTrajectoryWeights, andersonWindow_apply, halvingTrajectorySeq]
  | n + 2 =>
    constructor
    · refine ⟨isAffineWeight_single_zero _, fun α' _ ↦ ?_⟩
      have h0 :
          affineComb
            (fun j ↦ andersonResidual (fun x : ℝ ↦ x / 2)
              (andersonWindow halvingTrajectorySeq 1 (n + 2) j))
            (halvingTrajectoryWeights (n + 2)) = 0 := by
        rw [halvingTrajectoryWeights, affineComb_single_zero]
        norm_num [andersonWindow_apply, halvingTrajectorySeq, andersonResidual_apply]
      rw [h0, formNorm_zero]
      exact formNorm_nonneg _ _
    · rw [halvingTrajectoryWeights, andersonStep_single_zero_one]
      norm_num [andersonWindow_apply, halvingTrajectorySeq]

/-- Positive non-vacuity witness for `IsAndersonTrajectory` on a nontrivial module. -/
lemma exists_isAndersonTrajectory :
    ∃ (u : ℕ → ℝ) (α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ),
      IsAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1 (fun _ ↦ 1) u α :=
  ⟨halvingTrajectorySeq, halvingTrajectoryWeights, isAndersonTrajectory_halving⟩

/-- Non-tautology witness: the constant sequence $u_k \equiv 2$ fails `IsAndersonTrajectory` for
$G(x) = x / 2$. -/
lemma not_isAndersonTrajectory_const_two :
    ¬ IsAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1 (fun _ ↦ 1)
      (fun _ : ℕ ↦ (2 : ℝ)) halvingTrajectoryWeights := by
  intro h
  have h1 := h.1
  norm_num at h1

/-- Negative non-tautology witness for `IsAndersonTrajectory`. -/
lemma exists_not_isAndersonTrajectory :
    ∃ (u : ℕ → ℝ) (α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ),
      ¬ IsAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1 (fun _ ↦ 1) u α :=
  ⟨fun _ ↦ 2, halvingTrajectoryWeights, not_isAndersonTrajectory_const_two⟩

end AndersonTrajectory

section GramMatrixRealizations

open Matrix

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Bilinear Gram form $(x, y) \mapsto [x]_b^{\mathsf{T}} M [y]_b$ induced on a real vector space
$E$ by a finite basis $b : \mathrm{Basis}\,\iota\,\mathbb{R}\,E$ and matrix
$M \in \mathbb{R}^{\iota \times \iota}$. -/
noncomputable def gramForm {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (M : Matrix ι ι ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ dotProduct (b.equivFun x) (M.mulVec (b.equivFun y)))
    (fun x₁ x₂ y ↦ by simp [add_dotProduct])
    (fun c x y ↦ by simp [smul_dotProduct])
    (fun x y₁ y₂ ↦ by simp [Matrix.mulVec_add, dotProduct_add])
    (fun c x y ↦ by simp [Matrix.mulVec_smul, dotProduct_smul])

/-- Explicit function-level formula unfolding `gramForm b M x`. -/
lemma gramForm_def {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (M : Matrix ι ι ℝ) (x : E) :
    ⇑(gramForm b M x) = fun y ↦ dotProduct (b.equivFun x) (M.mulVec (b.equivFun y)) :=
  rfl

/-- Pointwise evaluation formula for `gramForm`. -/
@[simp, grind =]
lemma gramForm_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (M : Matrix ι ι ℝ)
    (x y : E) :
    gramForm b M x y = dotProduct (b.equivFun x) (M.mulVec (b.equivFun y)) :=
  rfl

/-- Bridge from `gramForm` to Mathlib's `Matrix.toBilin`. -/
lemma gramForm_eq_toBilin {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (M : Matrix ι ι ℝ) :
    gramForm b M = Matrix.toBilin b M := by
  ext x y
  simp only [gramForm_apply, Matrix.toBilin_apply, dotProduct, Matrix.mulVec,
    Module.Basis.equivFun_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Whenever $M \in \mathbb{R}^{\iota \times \iota}$ satisfies `Matrix.PosDef`, `gramForm` is
an inner-product form on $E$. -/
theorem isInnerProductForm_gramForm {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    IsInnerProductForm (gramForm b M) := by
  have hMsymm : M.IsSymm := by simpa using hM.isHermitian
  refine ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · rw [gramForm_apply, gramForm_apply]
    exact hMsymm.dotProduct_mulVec_comm
  · have hrepr_ne : b.equivFun x ≠ 0 := b.equivFun.map_ne_zero_iff.mpr hx
    simpa [gramForm_apply] using hM.dotProduct_mulVec_pos hrepr_ne

/-- Rectangular coordinate matrix $F \in \mathbb{R}^{\iota \times (m + 1)}$ whose columns are the
$b$-coordinate vectors of a vector window $w : \mathrm{Fin}(m + 1) \to E$. -/
noncomputable def residualCoordMatrix {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {m : ℕ} (w : Fin (m + 1) → E) : Matrix ι (Fin (m + 1)) ℝ :=
  fun i j ↦ b.equivFun (w j) i

/-- Explicit matrix formula unfolding `residualCoordMatrix`. -/
lemma residualCoordMatrix_def {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {m : ℕ} (w : Fin (m + 1) → E) :
    residualCoordMatrix b w = fun i j ↦ b.equivFun (w j) i :=
  rfl

/-- Entrywise evaluation formula for `residualCoordMatrix` in terms of basis coordinates. -/
@[simp, grind =]
lemma residualCoordMatrix_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {m : ℕ} (w : Fin (m + 1) → E) (i : ι) (j : Fin (m + 1)) :
    residualCoordMatrix b w i j = b.equivFun (w j) i :=
  rfl

/-- The $b$-coordinate vector of an affine combination `affineComb` equals the
`Matrix.mulVec` product of `residualCoordMatrix` with $\alpha$. -/
lemma equivFun_affineComb_eq_mulVec {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {m : ℕ} (w : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ) :
    b.equivFun (affineComb w α) = (residualCoordMatrix b w).mulVec α := by
  ext i
  simp only [affineComb_def, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, residualCoordMatrix_apply, mul_comm]

/-- Quadratic evaluation of `gramForm` on `affineComb` equals the $(m + 1)$-dimensional
quadratic form $\alpha^{\mathsf{T}} (F^{\mathsf{T}} M F) \alpha$. -/
theorem gramForm_affineComb_self {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (M : Matrix ι ι ℝ) {m : ℕ} (w : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ) :
    gramForm b M (affineComb w α) (affineComb w α) =
      dotProduct α (((residualCoordMatrix b w)ᵀ * M * residualCoordMatrix b w).mulVec α) := by
  rw [gramForm_apply, equivFun_affineComb_eq_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec α, Matrix.vecMul_transpose]

/-- For a positive-semidefinite matrix $M$, the squared `gramForm` norm of `affineComb`
equals $\alpha^{\mathsf{T}} (F^{\mathsf{T}} M F) \alpha$. -/
theorem formNorm_gramForm_affineComb_sq_of_posSemidef {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {m : ℕ}
    (w : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ) :
    formNorm (gramForm b M) (affineComb w α) ^ 2 =
      dotProduct α (((residualCoordMatrix b w)ᵀ * M * residualCoordMatrix b w).mulVec α) := by
  have hnonneg : 0 ≤ gramForm b M (affineComb w α) (affineComb w α) := by
    simpa [gramForm_apply] using hM.dotProduct_mulVec_nonneg (b.equivFun (affineComb w α))
  rw [formNorm_def, Real.sq_sqrt hnonneg, gramForm_affineComb_self]

/-- For a positive-definite matrix $M$, the squared `gramForm` norm of `affineComb` equals
$\alpha^{\mathsf{T}} (F^{\mathsf{T}} M F) \alpha$. -/
theorem formNorm_gramForm_affineComb_sq {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {m : ℕ} (w : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ) :
    formNorm (gramForm b M) (affineComb w α) ^ 2 =
      dotProduct α (((residualCoordMatrix b w)ᵀ * M * residualCoordMatrix b w).mulVec α) :=
  formNorm_gramForm_affineComb_sq_of_posSemidef b hM.posSemidef w α

/-- Cholesky and reduced-QR least-squares reformulation: whenever
$R \in \mathbb{R}^{\kappa \times (m + 1)}$ satisfies $R^{\mathsf{T}} R = F^{\mathsf{T}} M F$ for
the coordinate matrix $F = \mathrm{residualCoordMatrix}(b, w)$, the squared Gram norm of
`affineComb` equals $\sum_{l \in \kappa} (R \alpha)_l^2$. -/
theorem formNorm_gramForm_affineComb_sq_eq_sum_mulVec_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis ι ℝ E) (M : Matrix ι ι ℝ) {m : ℕ} (w : Fin (m + 1) → E)
    {R : Matrix κ (Fin (m + 1)) ℝ}
    (hR : Rᵀ * R = (residualCoordMatrix b w)ᵀ * M * residualCoordMatrix b w)
    (α : Fin (m + 1) → ℝ) :
    formNorm (gramForm b M) (affineComb w α) ^ 2 = ∑ l : κ, (R.mulVec α l) ^ 2 := by
  have hquad : gramForm b M (affineComb w α) (affineComb w α) =
      ∑ l : κ, (R.mulVec α l) ^ 2 := by
    rw [gramForm_affineComb_self, ← hR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  have hnonneg : 0 ≤ ∑ l : κ, (R.mulVec α l) ^ 2 :=
    Finset.sum_nonneg fun l _ ↦ sq_nonneg (R.mulVec α l)
  rw [formNorm_def, hquad, Real.sq_sqrt hnonneg]

/-- Diagonally lumped bilinear form $(x, y) \mapsto \sum_{i \in \iota} d_i [x]_{b,i} [y]_{b,i}$
associated to a finite basis $b$ and weight vector $d : \iota \to \mathbb{R}$. -/
noncomputable def lumpedDiagForm {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (d : ι → ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ ∑ i : ι, d i * b.equivFun x i * b.equivFun y i)
    (fun x₁ x₂ y ↦ by
      simp only [map_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun c x y ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun x y₁ y₂ ↦ by
      simp only [map_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun c x y ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Explicit function-level formula unfolding `lumpedDiagForm b d x`. -/
lemma lumpedDiagForm_def {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (d : ι → ℝ) (x : E) :
    ⇑(lumpedDiagForm b d x) = fun y ↦ ∑ i : ι, d i * b.equivFun x i * b.equivFun y i :=
  rfl

/-- Pointwise evaluation formula for `lumpedDiagForm` as a weighted coordinate sum. -/
@[simp, grind =]
lemma lumpedDiagForm_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (d : ι → ℝ)
    (x y : E) :
    lumpedDiagForm b d x y = ∑ i : ι, d i * b.equivFun x i * b.equivFun y i :=
  rfl

/-- `gramForm` at a diagonal matrix `Matrix.diagonal` coincides with `lumpedDiagForm`. -/
@[simp, grind =]
lemma gramForm_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (d : ι → ℝ) :
    gramForm b (Matrix.diagonal d) = lumpedDiagForm b d := by
  ext x y
  simp only [gramForm_apply, lumpedDiagForm_apply, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- When every diagonal weight $d_i$ is strictly positive, `lumpedDiagForm` is an
inner-product form on $E$. -/
theorem isInnerProductForm_lumpedDiagForm {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {d : ι → ℝ} (hd : ∀ i : ι, 0 < d i) :
    IsInnerProductForm (lumpedDiagForm b d) := by
  refine ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [lumpedDiagForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · have hne : b.equivFun x ≠ 0 := b.equivFun.map_ne_zero_iff.mpr hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [lumpedDiagForm_apply]
    have hpos : 0 < d i * b.equivFun x i * b.equivFun x i := by
      have hsq : 0 < b.equivFun x i * b.equivFun x i := mul_self_pos.mpr hi
      linarith [mul_pos (hd i) hsq, mul_assoc (d i) (b.equivFun x i) (b.equivFun x i)]
    refine lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun j ↦ d j * b.equivFun x j * b.equivFun x j)
        (fun j _ ↦ ?_) (Finset.mem_univ i))
    have hsq : 0 ≤ b.equivFun x j * b.equivFun x j := mul_self_nonneg (b.equivFun x j)
    linarith [mul_nonneg (hd j).le hsq, mul_assoc (d j) (b.equivFun x j) (b.equivFun x j)]

/-- Squared norm formula $\|x\|_{\mathrm{lumpedDiagForm}(b, d)}^2 = \sum_i d_i [x]_{b,i}^2$ for
nonnegative diagonal weights $d_i \ge 0$. -/
lemma formNorm_lumpedDiagForm_sq {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {d : ι → ℝ} (hd : ∀ i : ι, 0 ≤ d i) (x : E) :
    formNorm (lumpedDiagForm b d) x ^ 2 = ∑ i : ι, d i * (b.equivFun x i) ^ 2 := by
  have hval : lumpedDiagForm b d x x = ∑ i : ι, d i * (b.equivFun x i) ^ 2 := by
    rw [lumpedDiagForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnonneg : 0 ≤ ∑ i : ι, d i * (b.equivFun x i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)
  rw [formNorm_def, hval, Real.sq_sqrt hnonneg]

/-- Discrete Euclidean coordinate bilinear form $(x, y) \mapsto \sum_{i \in \iota} [x]_{b,i}
[y]_{b,i}$ associated to a finite basis $b : \mathrm{Basis}\,\iota\,\mathbb{R}\,E$. -/
noncomputable def euclidCoordForm {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ dotProduct (b.equivFun x) (b.equivFun y))
    (fun x₁ x₂ y ↦ by simp [add_dotProduct])
    (fun c x y ↦ by simp [smul_dotProduct])
    (fun x y₁ y₂ ↦ by simp [dotProduct_add])
    (fun c x y ↦ by simp [dotProduct_smul])

/-- Explicit function-level formula unfolding `euclidCoordForm b x`. -/
lemma euclidCoordForm_def {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x : E) :
    ⇑(euclidCoordForm b x) = fun y ↦ dotProduct (b.equivFun x) (b.equivFun y) :=
  rfl

/-- Pointwise evaluation formula for `euclidCoordForm` via `dotProduct` of basis coordinates. -/
@[simp, grind =]
lemma euclidCoordForm_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x y : E) :
    euclidCoordForm b x y = dotProduct (b.equivFun x) (b.equivFun y) :=
  rfl

private lemma euclidCoordForm_eq_lumpedDiagForm {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    euclidCoordForm b = lumpedDiagForm b (fun _ ↦ 1) := by
  ext x y
  simp [dotProduct]

/-- `gramForm` at the identity matrix $I$ coincides with `euclidCoordForm`. -/
@[simp, grind =]
lemma gramForm_one {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) :
    gramForm b 1 = euclidCoordForm b := by
  ext x y
  simp

/-- For every finite basis $b$, `euclidCoordForm` is an inner-product form on $E$. -/
theorem isInnerProductForm_euclidCoordForm {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    IsInnerProductForm (euclidCoordForm b) := by
  rw [euclidCoordForm_eq_lumpedDiagForm]
  exact isInnerProductForm_lumpedDiagForm b (fun _ ↦ zero_lt_one)

/-- Squared norm formula $\|x\|_{\mathrm{euclidCoordForm}(b)}^2 = \sum_i [x]_{b,i}^2$. -/
lemma formNorm_euclidCoordForm_sq {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x : E) :
    formNorm (euclidCoordForm b) x ^ 2 = ∑ i : ι, (b.equivFun x i) ^ 2 := by
  rw [euclidCoordForm_eq_lumpedDiagForm, formNorm_lumpedDiagForm_sq b (fun _ ↦ zero_le_one)]
  simp

end GramMatrixRealizations

section FormResidualBounds

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Fixed-point error bound from residual norm under a $\kappa$-contraction ($\kappa < 1$) in
`formNorm`: if $G(u^*) = u^*$, $\kappa < 1$, and $\|G(u) - G(u^*)\|_B \le \kappa \|u - u^*\|_B$,
then $\|u - u^*\|_B \le \frac{1}{1 - \kappa} \|w(u)\|_B$. -/
lemma formNorm_sub_fixedPt_le_div_one_sub {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {G : E → E} {u uStar : E} (hFix : G uStar = uStar) {κ : ℝ} (hκ : κ < 1)
    (hLip : formNorm B (G u - G uStar) ≤ κ * formNorm B (u - uStar)) :
    formNorm B (u - uStar) ≤ formNorm B (andersonResidual G u) / (1 - κ) := by
  have hres : andersonResidual G uStar = 0 := by simp [andersonResidual_apply, hFix]
  have hlow := one_sub_mul_formNorm_sub_le_andersonResidual_sub hB hLip
  rw [hres, sub_zero] at hlow
  exact (le_div_iff₀' (sub_pos.mpr hκ)).mpr hlow

/-- Upper residual bound from fixed-point distance: if $G(u^*) = u^*$ and
$\|G(u) - G(u^*)\|_B \le \kappa \|u - u^*\|_B$, then
$\|w(u)\|_B \le (1 + \kappa) \|u - u^*\|_B$. -/
lemma formNorm_andersonResidual_le_one_add_mul {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {G : E → E} {u uStar : E} (hFix : G uStar = uStar) {κ : ℝ}
    (hLip : formNorm B (G u - G uStar) ≤ κ * formNorm B (u - uStar)) :
    formNorm B (andersonResidual G u) ≤ (1 + κ) * formNorm B (u - uStar) := by
  rw [show andersonResidual G u = (G u - G uStar) - (u - uStar) by
    rw [andersonResidual_apply, hFix]; abel]
  calc
    formNorm B ((G u - G uStar) - (u - uStar))
      ≤ formNorm B (G u - G uStar) + formNorm B (-(u - uStar)) := by
        simpa [sub_eq_add_neg] using formNorm_add_le hB (G u - G uStar) (-(u - uStar))
    _ = formNorm B (G u - G uStar) + formNorm B (u - uStar) := by rw [formNorm_neg]
    _ ≤ κ * formNorm B (u - uStar) + formNorm B (u - uStar) := add_le_add_left hLip _
    _ = (1 + κ) * formNorm B (u - uStar) := by ring

end FormResidualBounds
