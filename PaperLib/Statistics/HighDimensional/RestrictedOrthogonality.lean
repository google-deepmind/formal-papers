module

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import PaperLib.Statistics.HighDimensional.SparseMaximalCovering
public import PaperLib.Statistics.HighDimensional.CompressedSensing.RestrictedOrthogonality

/-!
# Restricted Orthogonality, Unified Real/Complex RIP, and Schur-Complement Spectral Bounds

This module develops a unified `[RCLike 𝕜]` formulation of the Candès–Tao restricted isometry and
$(s, s')$-restricted orthogonality properties (bridging real `Matrix.IsRestrictedIsometry`, complex
`Matrix.IsComplexRestrictedIsometry`, and real `PaperLib.Matrix.IsRestrictedOrthogonal`), together
with coercive inverse spectral norm bounds and column-submatrix Gram, pseudo-inverse, cross-Gram,
and Schur-complement spectral norm inequalities over any `[RCLike 𝕜]` (`ℝ` or `ℂ`).

## Main declarations

- **Unified `[RCLike 𝕜]` sparsity and RIP**:
  `Matrix.IsRCLikeSparseVec`, `Matrix.IsRCLikeRestrictedIsometry`,
  `Matrix.isRCLikeRestrictedIsometry_real_iff`, `Matrix.isRCLikeRestrictedIsometry_complex_iff`.
- **Unified `[RCLike 𝕜]` restricted orthogonality property**:
  `Matrix.IsRCLikeRestrictedOrthogonal`, `Matrix.IsRCLikeRestrictedOrthogonal.symm`,
  `Matrix.IsRCLikeRestrictedOrthogonal.mono`,
  `Matrix.isRCLikeRestrictedOrthogonal_real_iff`,
  `Matrix.isRCLikeRestrictedOrthogonal_of_isRCLikeRestrictedIsometry`.
- **Coercive spectral inverse and column-submatrix RIP/ROC bounds**:
  `Matrix.l2OpNorm_inv_le_of_coercive`,
  `Matrix.l2OpNorm_submatrix_conjTranspose_mul_le`,
  `Matrix.mulVec_submatrix_injective_of_rip`,
  `Matrix.l2OpNorm_gram_inv_le_of_rip`,
  `Matrix.l2OpNorm_gram_inv_mul_conjTranspose_le_of_rip`,
  `Matrix.re_dotProduct_schur_ge_of_rip`,
  `Matrix.l2OpNorm_schur_inv_le_of_rip`.

## References

* Wei Lu, Namrata Vaswani, *Modified Basis Pursuit Denoising(MODIFIED-BPDN) for Noisy
  Compressive Sensing with Partially Known Support*, arXiv:0910.1623 (2009) (source licensed
  under CC BY 3.0).
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

open PaperLib.Matrix

section EuclideanHelpers

variable {𝕜 I J K : Type*} [RCLike 𝕜]

private lemma norm_toLp_sq_eq_sum [Fintype J] (v : J → 𝕜) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : J, ‖v j‖ ^ 2 := by
  simpa using (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v))

private lemma re_dotProduct_star_self [Fintype J] (v : J → 𝕜) :
    RCLike.re (dotProduct (star v) v) = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [norm_toLp_sq_eq_sum, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma dotProduct_star_mulVec [Fintype I] [Fintype J]
    (A : Matrix I J 𝕜) (u : I → 𝕜) (v : J → 𝕜) :
    dotProduct (star u) (A *ᵥ v) = dotProduct (star (Aᴴ *ᵥ u)) v := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma norm_dotProduct_star_le [Fintype J] (u v : J → 𝕜) :
    ‖dotProduct (star u) v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hinner : @inner 𝕜 (EuclideanSpace 𝕜 J) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) =
      dotProduct (star u) v := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [← hinner]
  exact norm_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private lemma norm_toLp_mulVec_le_l2OpNorm [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (v : J → 𝕜) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ l2OpNorm A * ‖WithLp.toLp 2 v‖ := by
  have happly : toEuclideanRectCLM A (WithLp.toLp 2 v) = WithLp.toLp 2 (A *ᵥ v) := by
    ext i
    change (Matrix.toEuclideanLin A (WithLp.toLp 2 v)).ofLp i = (A *ᵥ v) i
    simp
  rw [← happly, l2OpNorm_def]
  exact (toEuclideanRectCLM A).le_opNorm (WithLp.toLp 2 v)

private lemma l2OpNorm_le_iff_mulVec [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {C : ℝ} (hC : 0 ≤ C) :
    l2OpNorm A ≤ C ↔ ∀ v : J → 𝕜, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ C * ‖WithLp.toLp 2 v‖ := by
  refine ⟨fun h v ↦ (norm_toLp_mulVec_le_l2OpNorm A v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)), fun h ↦ ?_⟩
  rw [l2OpNorm_def]
  refine (toEuclideanRectCLM A).opNorm_le_bound hC fun x ↦ ?_
  have happly : toEuclideanRectCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
    ext i
    change (Matrix.toEuclideanLin A x).ofLp i = (A *ᵥ x.ofLp) i
    simp
  rw [happly]
  simpa using h x.ofLp

private lemma isUnit_of_mulVec_injective [Fintype K] [DecidableEq K] {G : Matrix K K 𝕜}
    (hinj : Function.Injective G.mulVec) : IsUnit G := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hu_ne (hinj (by rw [hu0, Matrix.mulVec_zero]))

private def zeroExtend [DecidableEq J] (S : Finset J) (u : S → 𝕜) : J → 𝕜 :=
  fun j ↦ if h : j ∈ S then u ⟨j, h⟩ else 0

private lemma mulVec_zeroExtend [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (S : Finset J) (u : S → 𝕜) :
    A *ᵥ zeroExtend S u = A.submatrix id (Subtype.val : S → J) *ᵥ u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [Finset.univ_eq_attach]
  have hsub : ∑ j : J, A i j * zeroExtend S u j = ∑ j ∈ S, A i j * zeroExtend S u j :=
    (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [zeroExtend, hj]).symm
  rw [hsub, ← Finset.sum_attach S (fun j ↦ A i j * zeroExtend S u j)]
  exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [zeroExtend, hj]

private lemma norm_toLp_zeroExtend [Fintype J] [DecidableEq J] (S : Finset J) (u : S → 𝕜) :
    ‖WithLp.toLp 2 (zeroExtend S u)‖ = ‖WithLp.toLp 2 u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum, Finset.univ_eq_attach]
  have hsub : ∑ j : J, ‖zeroExtend S u j‖ ^ 2 = ∑ j ∈ S, ‖zeroExtend S u j‖ ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [zeroExtend, hj]).symm
  rw [hsub, ← Finset.sum_attach S (fun j ↦ ‖zeroExtend S u j‖ ^ 2)]
  exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [zeroExtend, hj]

end EuclideanHelpers

/-! ### 1. Unified `[RCLike 𝕜]` Sparsity and Restricted Isometry Property -/

section UnifiedRIP

variable {𝕜 I J : Type*} [RCLike 𝕜]

/-- A vector $v \in \mathbb{K}^J$ is $s$-sparse if it vanishes outside some finite subset
$S \subseteq J$ of cardinality at most $s$. -/
def IsRCLikeSparseVec (s : ℕ) (v : J → 𝕜) : Prop :=
  ∃ S : Finset J, S.card ≤ s ∧ ∀ j ∉ S, v j = 0

/-- Definitional unfolding of `Matrix.IsRCLikeSparseVec`. -/
lemma isRCLikeSparseVec_def (s : ℕ) (v : J → 𝕜) :
    IsRCLikeSparseVec s v = (∃ S : Finset J, S.card ≤ s ∧ ∀ j ∉ S, v j = 0) := by
  unfold IsRCLikeSparseVec; rfl

@[simp, grind =]
lemma isRCLikeSparseVec_iff {s : ℕ} {v : J → 𝕜} :
    IsRCLikeSparseVec s v ↔ ∃ S : Finset J, S.card ≤ s ∧ ∀ j ∉ S, v j = 0 := Iff.rfl

/-- Monotonicity of `Matrix.IsRCLikeSparseVec` in the sparsity order $s$. -/
lemma IsRCLikeSparseVec.mono {s₁ s₂ : ℕ} {v : J → 𝕜} (hs : s₁ ≤ s₂)
    (hv : IsRCLikeSparseVec s₁ v) : IsRCLikeSparseVec s₂ v := by
  obtain ⟨S, hScard, hS⟩ := hv
  exact ⟨S, hScard.trans hs, hS⟩

/-- Over `ℝ`, `Matrix.IsRCLikeSparseVec` coincides with `Matrix.IsSparseVec`. -/
theorem isRCLikeSparseVec_real_iff {s : ℕ} {v : J → ℝ} :
    IsRCLikeSparseVec s v ↔ IsSparseVec s v := Iff.rfl

/-- Over `ℂ`, `Matrix.IsRCLikeSparseVec` coincides with `Matrix.IsComplexSparseVec`. -/
theorem isRCLikeSparseVec_complex_iff [Fintype J] {s : ℕ} {v : J → ℂ} :
    IsRCLikeSparseVec s v ↔ IsComplexSparseVec s v := by
  rw [isRCLikeSparseVec_iff, isComplexSparseVec_iff]
  refine ⟨fun ⟨S, hScard, hS⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · exact (Finset.card_le_card (complexSparseSupport_subset_iff.mpr hS)).trans hScard
  · exact ⟨complexSparseSupport v, hcard, complexSparseSupport_subset_iff.mp (Finset.Subset.refl _)⟩

/-- Unified `[RCLike 𝕜]` Restricted Isometry Property of order $s$ with constant $\delta \ge 0$:
every $s$-sparse vector $v \in \mathbb{K}^J$ satisfies
$(1 - \delta)\|v\|_2^2 \le \|A v\|_2^2 \le (1 + \delta)\|v\|_2^2$. -/
def IsRCLikeRestrictedIsometry [Fintype I] [Fintype J]
    (A : Matrix I J 𝕜) (s : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ v : J → 𝕜, IsRCLikeSparseVec s v →
    (1 - δ) * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (1 + δ) * ‖WithLp.toLp 2 v‖ ^ 2

/-- Definitional unfolding of `Matrix.IsRCLikeRestrictedIsometry`. -/
lemma isRCLikeRestrictedIsometry_def [Fintype I] [Fintype J]
    (A : Matrix I J 𝕜) (s : ℕ) (δ : ℝ) :
    IsRCLikeRestrictedIsometry A s δ =
      (0 ≤ δ ∧ ∀ v : J → 𝕜, IsRCLikeSparseVec s v →
        (1 - δ) * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ∧
          ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (1 + δ) * ‖WithLp.toLp 2 v‖ ^ 2) := by
  unfold IsRCLikeRestrictedIsometry; rfl

@[simp, grind =]
lemma isRCLikeRestrictedIsometry_iff [Fintype I] [Fintype J]
    {A : Matrix I J 𝕜} {s : ℕ} {δ : ℝ} :
    IsRCLikeRestrictedIsometry A s δ ↔
      0 ≤ δ ∧ ∀ v : J → 𝕜, IsRCLikeSparseVec s v →
        (1 - δ) * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ∧
          ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (1 + δ) * ‖WithLp.toLp 2 v‖ ^ 2 := Iff.rfl

lemma IsRCLikeRestrictedIsometry.delta_nonneg [Fintype I] [Fintype J]
    {A : Matrix I J 𝕜} {s : ℕ} {δ : ℝ} (h : IsRCLikeRestrictedIsometry A s δ) : 0 ≤ δ := h.1

lemma IsRCLikeRestrictedIsometry.lower_bound [Fintype I] [Fintype J]
    {A : Matrix I J 𝕜} {s : ℕ} {δ : ℝ} (h : IsRCLikeRestrictedIsometry A s δ)
    {v : J → 𝕜} (hv : IsRCLikeSparseVec s v) :
    (1 - δ) * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 := (h.2 v hv).1

lemma IsRCLikeRestrictedIsometry.upper_bound [Fintype I] [Fintype J]
    {A : Matrix I J 𝕜} {s : ℕ} {δ : ℝ} (h : IsRCLikeRestrictedIsometry A s δ)
    {v : J → 𝕜} (hv : IsRCLikeSparseVec s v) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (1 + δ) * ‖WithLp.toLp 2 v‖ ^ 2 := (h.2 v hv).2

/-- Monotonicity of `Matrix.IsRCLikeRestrictedIsometry` in sparsity order and constant $\delta$. -/
theorem IsRCLikeRestrictedIsometry.mono [Fintype I] [Fintype J]
    {A : Matrix I J 𝕜} {s₁ s₂ : ℕ} {δ₁ δ₂ : ℝ} (hs : s₁ ≤ s₂) (hδ : δ₁ ≤ δ₂)
    (h : IsRCLikeRestrictedIsometry A s₂ δ₁) : IsRCLikeRestrictedIsometry A s₁ δ₂ := by
  refine ⟨h.1.trans hδ, fun v hv ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h.2 v (hv.mono hs)
  exact ⟨by nlinarith [sq_nonneg ‖WithLp.toLp 2 v‖],
    by nlinarith [sq_nonneg ‖WithLp.toLp 2 v‖]⟩

/-- Over `ℝ`, `Matrix.IsRCLikeRestrictedIsometry` coincides with `Matrix.IsRestrictedIsometry`. -/
theorem isRCLikeRestrictedIsometry_real_iff [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {s : ℕ} {δ : ℝ} :
    IsRCLikeRestrictedIsometry A s δ ↔ A.IsRestrictedIsometry s δ := by
  rw [isRCLikeRestrictedIsometry_iff, isRestrictedIsometry_iff]
  have hnorm_I : ∀ v : I → ℝ, ‖WithLp.toLp 2 v‖ ^ 2 = vecL2NormSq v := fun v ↦ by
    rw [norm_toLp_sq_eq_sum, vecL2NormSq_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hnorm_J : ∀ v : J → ℝ, ‖WithLp.toLp 2 v‖ ^ 2 = vecL2NormSq v := fun v ↦ by
    rw [norm_toLp_sq_eq_sum, vecL2NormSq_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  simp only [isRCLikeSparseVec_real_iff, hnorm_I, hnorm_J]

/-- Over `ℂ`, `Matrix.IsRCLikeRestrictedIsometry` coincides with
`Matrix.IsComplexRestrictedIsometry`. -/
theorem isRCLikeRestrictedIsometry_complex_iff [Fintype I] [Fintype J]
    {A : Matrix I J ℂ} {s : ℕ} {δ : ℝ} :
    IsRCLikeRestrictedIsometry A s δ ↔ IsComplexRestrictedIsometry A s δ := by
  rw [isRCLikeRestrictedIsometry_iff, isComplexRestrictedIsometry_iff]
  simp only [isRCLikeSparseVec_complex_iff]

end UnifiedRIP

/-! ### 2. Candès–Tao Restricted Orthogonality Property -/

section RestrictedOrthogonality

variable {𝕜 I J : Type*} [RCLike 𝕜]

/-- Unified `[RCLike 𝕜]` Candès–Tao restricted orthogonality property of orders $(s, s')$ with
constant $\theta \ge 0$: for all disjoint finite supports $S, S' \subseteq J$ with $|S| \le s$ and
$|S'| \le s'$, and all subvectors $u \in \mathbb{K}^S$ and $v \in \mathbb{K}^{S'}$,
$|\langle A_S u, A_{S'} v \rangle| \le \theta \|u\|_2 \|v\|_2$. -/
def IsRCLikeRestrictedOrthogonal [Fintype I] (A : Matrix I J 𝕜) (s s' : ℕ) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ ∀ S S' : Finset J, Disjoint S S' → S.card ≤ s → S'.card ≤ s' →
    ∀ u : S → 𝕜, ∀ v : S' → 𝕜,
      ‖dotProduct (star (A.submatrix id (Subtype.val : S → J) *ᵥ u))
        (A.submatrix id (Subtype.val : S' → J) *ᵥ v)‖ ≤
        θ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖

/-- Definitional unfolding of `Matrix.IsRCLikeRestrictedOrthogonal`. -/
lemma isRCLikeRestrictedOrthogonal_def [Fintype I] (A : Matrix I J 𝕜) (s s' : ℕ) (θ : ℝ) :
    IsRCLikeRestrictedOrthogonal A s s' θ =
      (0 ≤ θ ∧ ∀ S S' : Finset J, Disjoint S S' → S.card ≤ s → S'.card ≤ s' →
        ∀ u : S → 𝕜, ∀ v : S' → 𝕜,
          ‖dotProduct (star (A.submatrix id (Subtype.val : S → J) *ᵥ u))
            (A.submatrix id (Subtype.val : S' → J) *ᵥ v)‖ ≤
            θ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) := by
  unfold IsRCLikeRestrictedOrthogonal; rfl

@[simp, grind =]
lemma isRCLikeRestrictedOrthogonal_iff [Fintype I] {A : Matrix I J 𝕜} {s s' : ℕ} {θ : ℝ} :
    IsRCLikeRestrictedOrthogonal A s s' θ ↔
      0 ≤ θ ∧ ∀ S S' : Finset J, Disjoint S S' → S.card ≤ s → S'.card ≤ s' →
        ∀ u : S → 𝕜, ∀ v : S' → 𝕜,
          ‖dotProduct (star (A.submatrix id (Subtype.val : S → J) *ᵥ u))
            (A.submatrix id (Subtype.val : S' → J) *ᵥ v)‖ ≤
            θ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := Iff.rfl

lemma IsRCLikeRestrictedOrthogonal.theta_nonneg [Fintype I] {A : Matrix I J 𝕜} {s s' : ℕ}
    {θ : ℝ} (h : IsRCLikeRestrictedOrthogonal A s s' θ) : 0 ≤ θ := h.1

/-- Symmetry of `Matrix.IsRCLikeRestrictedOrthogonal` in the sparsity orders $(s, s')$:
$\theta_{s, s'} = \theta_{s', s}$. -/
theorem IsRCLikeRestrictedOrthogonal.symm [Fintype I] {A : Matrix I J 𝕜} {s s' : ℕ} {θ : ℝ}
    (h : IsRCLikeRestrictedOrthogonal A s s' θ) : IsRCLikeRestrictedOrthogonal A s' s θ := by
  refine ⟨h.1, fun S S' hdisj hS hS' u v ↦ ?_⟩
  have hstar : dotProduct (star (A.submatrix id (Subtype.val : S → J) *ᵥ u))
      (A.submatrix id (Subtype.val : S' → J) *ᵥ v) =
      star (dotProduct (star (A.submatrix id (Subtype.val : S' → J) *ᵥ v))
        (A.submatrix id (Subtype.val : S → J) *ᵥ u)) := by
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hstar, norm_star]
  exact (h.2 S' S hdisj.symm hS' hS v u).trans_eq (by ring)

/-- Monotonicity of `Matrix.IsRCLikeRestrictedOrthogonal` in sparsity orders and constant $\theta$.
-/
theorem IsRCLikeRestrictedOrthogonal.mono [Fintype I] {A : Matrix I J 𝕜} {s₁ s₂ s₁' s₂' : ℕ}
    {θ₁ θ₂ : ℝ} (hs : s₁ ≤ s₂) (hs' : s₁' ≤ s₂') (hθ : θ₁ ≤ θ₂)
    (h : IsRCLikeRestrictedOrthogonal A s₂ s₂' θ₁) :
    IsRCLikeRestrictedOrthogonal A s₁ s₁' θ₂ := by
  refine ⟨h.1.trans hθ, fun S S' hdisj hS hS' u v ↦ ?_⟩
  refine (h.2 S S' hdisj (hS.trans hs) (hS'.trans hs') u v).trans ?_
  have hprod : 0 ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- Over `ℝ`, `Matrix.IsRCLikeRestrictedOrthogonal` coincides with
`PaperLib.Matrix.IsRestrictedOrthogonal`. -/
theorem isRCLikeRestrictedOrthogonal_real_iff [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {s s' : ℕ} {θ : ℝ} :
    IsRCLikeRestrictedOrthogonal A s s' θ ↔
      PaperLib.Matrix.IsRestrictedOrthogonal A s s' θ := by
  classical
  have hnorm_real : ∀ (v : J → ℝ), ‖WithLp.toLp 2 v‖ = vecL2Norm v := fun v ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (vecL2Norm_nonneg v)).mp ?_
    rw [norm_toLp_sq_eq_sum, sq_vecL2Norm, vecL2NormSq_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [isRCLikeRestrictedOrthogonal_iff, PaperLib.Matrix.isRestrictedOrthogonal_iff]
  refine ⟨fun ⟨hθ, h⟩ ↦ ⟨hθ, fun u v hu hv hdisj ↦ ?_⟩,
    fun ⟨hθ, h⟩ ↦ ⟨hθ, fun S S' hdisj hS hS' u v ↦ ?_⟩⟩
  · have hSu : (sparseSupport u).card ≤ s := isSparseVec_iff_card_sparseSupport_le.mp hu
    have hSv : (sparseSupport v).card ≤ s' := isSparseVec_iff_card_sparseSupport_le.mp hv
    set uS : sparseSupport u → ℝ := fun j ↦ u j.val
    set vS : sparseSupport v → ℝ := fun j ↦ v j.val
    have hu_ext : zeroExtend (sparseSupport u) uS = u := by
      ext j
      by_cases hj : j ∈ sparseSupport u
      · simp [zeroExtend, uS, hj]
      · simp only [zeroExtend, hj, ↓reduceDIte]
        exact (not_not.mp (mt mem_sparseSupport_iff.mpr hj)).symm
    have hv_ext : zeroExtend (sparseSupport v) vS = v := by
      ext j
      by_cases hj : j ∈ sparseSupport v
      · simp [zeroExtend, vS, hj]
      · simp only [zeroExtend, hj, ↓reduceDIte]
        exact (not_not.mp (mt mem_sparseSupport_iff.mpr hj)).symm
    have hbound := h (sparseSupport u) (sparseSupport v) hdisj hSu hSv uS vS
    rw [← mulVec_zeroExtend, hu_ext, ← mulVec_zeroExtend, hv_ext,
      ← norm_toLp_zeroExtend, hu_ext, ← norm_toLp_zeroExtend, hv_ext,
      hnorm_real u, hnorm_real v, star_trivial, Real.norm_eq_abs] at hbound
    exact hbound
  · set x : J → ℝ := zeroExtend S u
    set y : J → ℝ := zeroExtend S' v
    have hx : IsSparseVec s x := ⟨S, hS, fun j hj ↦ by simp [x, zeroExtend, hj]⟩
    have hy : IsSparseVec s' y := ⟨S', hS', fun j hj ↦ by simp [y, zeroExtend, hj]⟩
    have hdisj_xy : Disjoint (sparseSupport x) (sparseSupport y) := by
      refine Finset.disjoint_left.mpr fun j hjx hjy ↦ ?_
      have hjS : j ∈ S := by
        by_contra hnot
        exact (mem_sparseSupport_iff.mp hjx) (by simp [x, zeroExtend, hnot])
      have hjS' : j ∈ S' := by
        by_contra hnot
        exact (mem_sparseSupport_iff.mp hjy) (by simp [y, zeroExtend, hnot])
      exact Finset.disjoint_left.mp hdisj hjS hjS'
    have hbound := h x y hx hy hdisj_xy
    rw [mulVec_zeroExtend, mulVec_zeroExtend] at hbound
    rw [star_trivial, Real.norm_eq_abs, ← norm_toLp_zeroExtend S u, ← norm_toLp_zeroExtend S' v,
      hnorm_real x, hnorm_real y]
    exact hbound

private lemma norm_toLp_add_sub_sq [Fintype I] (x y : I → 𝕜) :
    ‖WithLp.toLp 2 (x + y)‖ ^ 2 - ‖WithLp.toLp 2 (x - y)‖ ^ 2 =
      4 * RCLike.re (dotProduct (star x) y) := by
  rw [← re_dotProduct_star_self (x + y), ← re_dotProduct_star_self (x - y)]
  have h1 : dotProduct (star (x + y)) (x + y) =
      dotProduct (star x) x + dotProduct (star x) y +
      dotProduct (star y) x + dotProduct (star y) y := by
    simp only [star_add, add_dotProduct, dotProduct_add]
    ring
  have h2 : dotProduct (star (x - y)) (x - y) =
      dotProduct (star x) x - dotProduct (star x) y -
      dotProduct (star y) x + dotProduct (star y) y := by
    simp only [star_sub, sub_dotProduct, dotProduct_sub]
    ring
  have hre : RCLike.re (dotProduct (star y) x) = RCLike.re (dotProduct (star x) y) := by
    have hconj : dotProduct (star y) x = star (dotProduct (star x) y) := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hconj, RCLike.star_def, RCLike.conj_re]
  rw [h1, h2]
  simp only [map_add, map_sub, hre]
  ring

/-- Any matrix satisfying `IsRCLikeRestrictedIsometry A (s + s') δ` satisfies
`IsRCLikeRestrictedOrthogonal A s s' δ` ($\theta_{s, s'} \le \delta_{s + s'}$). -/
theorem isRCLikeRestrictedOrthogonal_of_isRCLikeRestrictedIsometry [Fintype I] [Fintype J]
    {A : Matrix I J 𝕜} {s s' : ℕ} {δ : ℝ} (hA : IsRCLikeRestrictedIsometry A (s + s') δ) :
    IsRCLikeRestrictedOrthogonal A s s' δ := by
  classical
  refine ⟨hA.delta_nonneg, fun S S' hdisj hS hS' u v ↦ ?_⟩
  by_cases hu0 : ‖WithLp.toLp 2 u‖ = 0
  · have hu : u = 0 := by
      have : WithLp.toLp 2 u = 0 := norm_eq_zero.mp hu0
      exact congrArg WithLp.ofLp this
    simp [hu]
  by_cases hv0 : ‖WithLp.toLp 2 v‖ = 0
  · have hv : v = 0 := by
      have : WithLp.toLp 2 v = 0 := norm_eq_zero.mp hv0
      exact congrArg WithLp.ofLp this
    simp [hv]
  have hu_pos : 0 < ‖WithLp.toLp 2 u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
  set uHat : S → 𝕜 := ((‖WithLp.toLp 2 u‖ : 𝕜)⁻¹) • u
  set vHat : S' → 𝕜 := ((‖WithLp.toLp 2 v‖ : 𝕜)⁻¹) • v
  have huHat_norm : ‖WithLp.toLp 2 uHat‖ = 1 := by
    have hsmul : WithLp.toLp 2 uHat = ((‖WithLp.toLp 2 u‖ : 𝕜)⁻¹) • WithLp.toLp 2 u := rfl
    rw [hsmul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu_pos, inv_mul_cancel₀ hu0]
  have hvHat_norm : ‖WithLp.toLp 2 vHat‖ = 1 := by
    have hsmul : WithLp.toLp 2 vHat = ((‖WithLp.toLp 2 v‖ : 𝕜)⁻¹) • WithLp.toLp 2 v := rfl
    rw [hsmul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv0]
  set z : 𝕜 := dotProduct (star (A.submatrix id (Subtype.val : S → J) *ᵥ uHat))
    (A.submatrix id (Subtype.val : S' → J) *ᵥ vHat)
  have hz_le : ‖z‖ ≤ δ := by
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero]; exact hA.delta_nonneg
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      set α : 𝕜 := star z * ((‖z‖ : 𝕜)⁻¹)
      have hα_norm : ‖α‖ = 1 := by
        rw [norm_mul, norm_star, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos,
          mul_inv_cancel₀ hz_pos.ne']
      set x : J → 𝕜 := zeroExtend S uHat
      set y : J → 𝕜 := zeroExtend S' (α • vHat)
      have hxy_orth : dotProduct (star x) y = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hjS : j ∈ S
        · have hjS' : j ∉ S' := Finset.disjoint_left.mp hdisj hjS
          simp [y, zeroExtend, hjS']
        · simp [x, zeroExtend, hjS]
      have hx_norm : ‖WithLp.toLp 2 x‖ = 1 := by
        rw [norm_toLp_zeroExtend, huHat_norm]
      have hy_norm : ‖WithLp.toLp 2 y‖ = 1 := by
        rw [norm_toLp_zeroExtend]
        have hsmul : WithLp.toLp 2 (α • vHat) = α • WithLp.toLp 2 vHat := rfl
        rw [hsmul, norm_smul, hα_norm, hvHat_norm, mul_one]
      have hwp_sq : ‖WithLp.toLp 2 (x + y)‖ ^ 2 = 2 := by
        have h := norm_toLp_add_sub_sq x y
        rw [hxy_orth, map_zero, mul_zero] at h
        have hpar : ‖WithLp.toLp 2 (x + y)‖ ^ 2 + ‖WithLp.toLp 2 (x - y)‖ ^ 2 =
            2 * ‖WithLp.toLp 2 x‖ ^ 2 + 2 * ‖WithLp.toLp 2 y‖ ^ 2 := by
          rw [← re_dotProduct_star_self (x + y), ← re_dotProduct_star_self (x - y),
            ← re_dotProduct_star_self x, ← re_dotProduct_star_self y]
          have h1 : dotProduct (star (x + y)) (x + y) + dotProduct (star (x - y)) (x - y) =
              2 * dotProduct (star x) x + 2 * dotProduct (star y) y := by
            simp only [star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
              dotProduct_sub]
            ring
          rw [← map_add, h1]
          simp [map_add]
        rw [hx_norm, hy_norm] at hpar
        linarith
      have hwm_sq : ‖WithLp.toLp 2 (x - y)‖ ^ 2 = 2 := by
        have h := norm_toLp_add_sub_sq x y
        rw [hxy_orth, map_zero, mul_zero] at h
        linarith
      have hsp : ∀ σ : 𝕜, IsRCLikeSparseVec (s + s') (x + σ • y) := fun σ ↦ by
        refine ⟨S ∪ S', (Finset.card_union_le S S').trans (Nat.add_le_add hS hS'), fun j hj ↦ ?_⟩
        have hjS : j ∉ S := fun h ↦ hj (Finset.mem_union_left S' h)
        have hjS' : j ∉ S' := fun h ↦ hj (Finset.mem_union_right S h)
        simp [x, y, zeroExtend, hjS, hjS']
      have hsp_add : IsRCLikeSparseVec (s + s') (x + y) := by simpa using hsp 1
      have hsp_sub : IsRCLikeSparseVec (s + s') (x - y) := by
        simpa [sub_eq_add_neg] using hsp (-1)
      have hhi := hA.upper_bound hsp_add
      have hlo := hA.lower_bound hsp_sub
      rw [hwp_sq] at hhi
      rw [hwm_sq] at hlo
      have hre_eq : RCLike.re (dotProduct (star (A *ᵥ x)) (A *ᵥ y)) = ‖z‖ := by
        have hAx : A *ᵥ x = A.submatrix id (Subtype.val : S → J) *ᵥ uHat :=
          mulVec_zeroExtend A S uHat
        have hAy : A *ᵥ y = α • (A.submatrix id (Subtype.val : S' → J) *ᵥ vHat) := by
          rw [mulVec_zeroExtend A S' (α • vHat), Matrix.mulVec_smul]
        rw [hAx, hAy, dotProduct_smul, smul_eq_mul]
        change RCLike.re (α * z) = ‖z‖
        have hαz : α * z = (‖z‖ : 𝕜) := by
          dsimp only [α]
          rw [mul_right_comm, RCLike.star_def, RCLike.conj_mul, sq, mul_assoc,
            mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hz_pos.ne'), mul_one]
        rw [hαz, RCLike.ofReal_re]
      have hdiff := norm_toLp_add_sub_sq (A *ᵥ x) (A *ᵥ y)
      rw [← Matrix.mulVec_add, ← Matrix.mulVec_sub, hre_eq] at hdiff
      linarith
  have hscale :
      dotProduct (star (A.submatrix id (Subtype.val : S → J) *ᵥ u))
        (A.submatrix id (Subtype.val : S' → J) *ᵥ v) =
      ((‖WithLp.toLp 2 u‖ : 𝕜) * (‖WithLp.toLp 2 v‖ : 𝕜)) * z := by
    have hu_eq : u = (‖WithLp.toLp 2 u‖ : 𝕜) • uHat := by
      dsimp only [uHat]
      rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hu0), one_smul]
    have hv_eq : v = (‖WithLp.toLp 2 v‖ : 𝕜) • vHat := by
      dsimp only [vHat]
      rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hv0), one_smul]
    have hAu : A.submatrix id (Subtype.val : S → J) *ᵥ u =
        (‖WithLp.toLp 2 u‖ : 𝕜) • (A.submatrix id (Subtype.val : S → J) *ᵥ uHat) := by
      rw [← Matrix.mulVec_smul, ← hu_eq]
    have hAv : A.submatrix id (Subtype.val : S' → J) *ᵥ v =
        (‖WithLp.toLp 2 v‖ : 𝕜) • (A.submatrix id (Subtype.val : S' → J) *ᵥ vHat) := by
      rw [← Matrix.mulVec_smul, ← hv_eq]
    rw [hAu, hAv, star_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, RCLike.star_def, RCLike.conj_ofReal]
    ring
  rw [hscale, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_pos hu_pos, abs_of_pos hv_pos]
  nlinarith [mul_nonneg hu_pos.le hv_pos.le]

end RestrictedOrthogonality

/-! ### 3. Coercive Spectral Inverse and Column-Submatrix RIP / ROC Bounds -/

section SpectralBounds

variable {𝕜 I J K : Type*} [RCLike 𝕜]

/-- Coercive spectral inverse bound over `[RCLike 𝕜]`: if $G \in \mathbb{K}^{K \times K}$ satisfies
$\mathrm{Re}(u^H G u) \ge \alpha \|u\|_2^2$ for all $u \in \mathbb{K}^K$ with $\alpha > 0$,
then $G$ is invertible and $\|G^{-1}\|_2 \le 1 / \alpha$. -/
theorem l2OpNorm_inv_le_of_coercive [Fintype K] [DecidableEq K] {G : Matrix K K 𝕜}
    {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ u : K → 𝕜, α * ‖WithLp.toLp 2 u‖ ^ 2 ≤ RCLike.re (dotProduct (star u) (G *ᵥ u))) :
    IsUnit G ∧ l2OpNorm G⁻¹ ≤ 1 / α := by
  have hinj : Function.Injective G.mulVec := by
    intro u v huv
    have hsub : G *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hle := hcoerc (u - v)
    rw [hsub, dotProduct_zero, map_zero] at hle
    have hsq0 : ‖WithLp.toLp 2 (u - v)‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hα) (sq_nonneg _)
    have h0 : WithLp.toLp 2 (u - v) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact sub_eq_zero.mp (congrArg WithLp.ofLp h0)
  have hunit : IsUnit G := isUnit_of_mulVec_injective hinj
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hunit
  refine ⟨hunit, (l2OpNorm_le_iff_mulVec (by positivity)).mpr fun w ↦ ?_⟩
  set u : K → 𝕜 := G⁻¹ *ᵥ w
  have hGu : G *ᵥ u = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]
  have hineq : α * ‖WithLp.toLp 2 u‖ ^ 2 ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 w‖ := by
    calc α * ‖WithLp.toLp 2 u‖ ^ 2
      _ ≤ RCLike.re (dotProduct (star u) (G *ᵥ u)) := hcoerc u
      _ = RCLike.re (dotProduct (star u) w) := by rw [hGu]
      _ ≤ ‖dotProduct (star u) w‖ := RCLike.re_le_norm _
      _ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 w‖ := norm_dotProduct_star_le u w
  rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 u)) with hu0 | hu_pos
  · rw [← hu0]; exact mul_nonneg (by positivity) (norm_nonneg _)
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hα]; nlinarith

/-- Cross-Gram spectral norm bound $\|A_T^H A_\Delta\|_2 \le \theta_{|T|, |\Delta|}$ under
`IsRCLikeRestrictedOrthogonal A T.card Δ.card θ` and `Disjoint T Δ`. -/
theorem l2OpNorm_submatrix_conjTranspose_mul_le [Fintype I] [DecidableEq J] {A : Matrix I J 𝕜}
    {T Δ : Finset J} {θ : ℝ} (hθ : IsRCLikeRestrictedOrthogonal A T.card Δ.card θ)
    (hdisj : Disjoint T Δ) :
    l2OpNorm ((A.submatrix id (Subtype.val : T → J))ᴴ *
      A.submatrix id (Subtype.val : Δ → J)) ≤ θ := by
  refine (l2OpNorm_le_iff_mulVec hθ.theta_nonneg).mpr fun v ↦ ?_
  set u : T → 𝕜 := ((A.submatrix id (Subtype.val : T → J))ᴴ *
    A.submatrix id (Subtype.val : Δ → J)) *ᵥ v
  have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ (θ * ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 u‖ := by
    calc ‖WithLp.toLp 2 u‖ ^ 2
      _ = RCLike.re (dotProduct (star u)
            (((A.submatrix id (Subtype.val : T → J))ᴴ *
              A.submatrix id (Subtype.val : Δ → J)) *ᵥ v)) :=
          (re_dotProduct_star_self u).symm
      _ = RCLike.re (dotProduct (star (A.submatrix id (Subtype.val : T → J) *ᵥ u))
            (A.submatrix id (Subtype.val : Δ → J) *ᵥ v)) := by
          rw [← Matrix.mulVec_mulVec, dotProduct_star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ ≤ ‖dotProduct (star (A.submatrix id (Subtype.val : T → J) *ᵥ u))
            (A.submatrix id (Subtype.val : Δ → J) *ᵥ v)‖ := RCLike.re_le_norm _
      _ ≤ θ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := hθ.2 T Δ hdisj le_rfl le_rfl u v
      _ = (θ * ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 u‖ := by ring
  rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 u)) with hu0 | hu_pos
  · rw [← hu0]; exact mul_nonneg hθ.theta_nonneg (norm_nonneg _)
  · nlinarith

/-- Lower quadratic form bound on $A_S^H A_S$ under `IsRCLikeRestrictedIsometry A S.card δ`:
$(1 - \delta)\|u\|_2^2 \le \mathrm{Re}(u^H (A_S^H A_S) u)$. -/
theorem re_dotProduct_gram_ge_of_rip [Fintype I] [Fintype J] {A : Matrix I J 𝕜}
    {S : Finset J} {δ : ℝ} (hA : IsRCLikeRestrictedIsometry A S.card δ) (u : S → 𝕜) :
    (1 - δ) * ‖WithLp.toLp 2 u‖ ^ 2 ≤
      RCLike.re (dotProduct (star u)
        (((A.submatrix id (Subtype.val : S → J))ᴴ *
          A.submatrix id (Subtype.val : S → J)) *ᵥ u)) := by
  classical
  rw [← Matrix.mulVec_mulVec, dotProduct_star_mulVec, Matrix.conjTranspose_conjTranspose,
    re_dotProduct_star_self, ← mulVec_zeroExtend A S u, ← norm_toLp_zeroExtend S u]
  exact hA.lower_bound ⟨S, le_rfl, fun j hj ↦ by simp [zeroExtend, hj]⟩

/-- Under `IsRCLikeRestrictedIsometry A S.card δ` with $\delta < 1$, the column submatrix $A_S$
has full column rank (`Function.Injective (A.submatrix id Subtype.val).mulVec`). -/
theorem mulVec_submatrix_injective_of_rip [Fintype I] [Fintype J] {A : Matrix I J 𝕜}
    {S : Finset J} {δ : ℝ} (hA : IsRCLikeRestrictedIsometry A S.card δ) (hδ : δ < 1) :
    Function.Injective (A.submatrix id (Subtype.val : S → J)).mulVec := by
  intro u v huv
  have hsub : A.submatrix id (Subtype.val : S → J) *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hle := re_dotProduct_gram_ge_of_rip hA (u - v)
  rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero, dotProduct_zero, map_zero] at hle
  have hsq0 : ‖WithLp.toLp 2 (u - v)‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle (sub_pos.mpr hδ)) (sq_nonneg _)
  have h0 : WithLp.toLp 2 (u - v) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  exact sub_eq_zero.mp (congrArg WithLp.ofLp h0)

/-- Inverse Gram spectral norm bound $\|(A_S^H A_S)^{-1}\|_2 \le 1 / (1 - \delta_{|S|})$ under
`IsRCLikeRestrictedIsometry A S.card δ` and $\delta < 1$. -/
theorem l2OpNorm_gram_inv_le_of_rip [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {S : Finset J} {δ : ℝ}
    (hA : IsRCLikeRestrictedIsometry A S.card δ) (hδ : δ < 1) :
    l2OpNorm (((A.submatrix id (Subtype.val : S → J))ᴴ *
      A.submatrix id (Subtype.val : S → J))⁻¹) ≤ 1 / (1 - δ) :=
  (l2OpNorm_inv_le_of_coercive (sub_pos.mpr hδ) (re_dotProduct_gram_ge_of_rip hA)).2

/-- Pseudo-inverse spectral norm bound
$\|(A_S^H A_S)^{-1} A_S^H\|_2 \le 1 / \sqrt{1 - \delta_{|S|}}$ under
`IsRCLikeRestrictedIsometry A S.card δ` and $\delta < 1$. -/
theorem l2OpNorm_gram_inv_mul_conjTranspose_le_of_rip [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {S : Finset J} {δ : ℝ}
    (hA : IsRCLikeRestrictedIsometry A S.card δ) (hδ : δ < 1) :
    l2OpNorm ((((A.submatrix id (Subtype.val : S → J))ᴴ *
      A.submatrix id (Subtype.val : S → J))⁻¹) *
        (A.submatrix id (Subtype.val : S → J))ᴴ) ≤ 1 / Real.sqrt (1 - δ) := by
  set AS : Matrix I S 𝕜 := A.submatrix id (Subtype.val : S → J)
  set G : Matrix S S 𝕜 := ASᴴ * AS
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hsqrt_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1δ
  have hunit : IsUnit G :=
    (l2OpNorm_inv_le_of_coercive h1δ (re_dotProduct_gram_ge_of_rip hA)).1
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hunit
  refine (l2OpNorm_le_iff_mulVec (by positivity)).mpr fun y ↦ ?_
  set u : S → 𝕜 := (G⁻¹ * ASᴴ) *ᵥ y
  have hGu : G *ᵥ u = ASᴴ *ᵥ y := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hdet, Matrix.one_mul]
  have hproj_sq : ‖WithLp.toLp 2 (AS *ᵥ u)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (AS *ᵥ u)‖ * ‖WithLp.toLp 2 y‖ := by
    calc ‖WithLp.toLp 2 (AS *ᵥ u)‖ ^ 2
      _ = RCLike.re (dotProduct (star (AS *ᵥ u)) (AS *ᵥ u)) := (re_dotProduct_star_self _).symm
      _ = RCLike.re (dotProduct (star u) (G *ᵥ u)) := by
          dsimp only [G]
          symm
          rw [← Matrix.mulVec_mulVec, dotProduct_star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = RCLike.re (dotProduct (star u) (ASᴴ *ᵥ y)) := by rw [hGu]
      _ = RCLike.re (dotProduct (star (AS *ᵥ u)) y) := by
          rw [dotProduct_star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ ≤ ‖dotProduct (star (AS *ᵥ u)) y‖ := RCLike.re_le_norm _
      _ ≤ ‖WithLp.toLp 2 (AS *ᵥ u)‖ * ‖WithLp.toLp 2 y‖ := norm_dotProduct_star_le _ y
  have hproj : ‖WithLp.toLp 2 (AS *ᵥ u)‖ ≤ ‖WithLp.toLp 2 y‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 (AS *ᵥ u))) with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · nlinarith
  have hrip : (Real.sqrt (1 - δ) * ‖WithLp.toLp 2 u‖) ^ 2 ≤ ‖WithLp.toLp 2 y‖ ^ 2 := by
    calc (Real.sqrt (1 - δ) * ‖WithLp.toLp 2 u‖) ^ 2
      _ = (1 - δ) * ‖WithLp.toLp 2 u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt h1δ.le]
      _ ≤ RCLike.re (dotProduct (star u) (G *ᵥ u)) := re_dotProduct_gram_ge_of_rip hA u
      _ = ‖WithLp.toLp 2 (AS *ᵥ u)‖ ^ 2 := by
          dsimp only [G]
          rw [← Matrix.mulVec_mulVec, dotProduct_star_mulVec,
            Matrix.conjTranspose_conjTranspose, re_dotProduct_star_self]
      _ ≤ ‖WithLp.toLp 2 y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hproj 2
  have hle : Real.sqrt (1 - δ) * ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 y‖ :=
    (sq_le_sq₀ (mul_nonneg hsqrt_pos.le (norm_nonneg _)) (norm_nonneg _)).mp hrip
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hsqrt_pos]
  exact hle

/-- Coercivity lower bound on the Schur complement
$A_\Delta^H (I - A_T (A_T^H A_T)^{-1} A_T^H) A_\Delta$ under RIP and restricted orthogonality:
$\mathrm{Re}(v^H (A_\Delta^H M A_\Delta) v) \ge
(1 - \delta_{|\Delta|} - \theta_{|T|, |\Delta|}^2 / (1 - \delta_{|T|})) \|v\|_2^2$. -/
theorem re_dotProduct_schur_ge_of_rip [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} {δT δΔ θ : ℝ}
    (hdisj : Disjoint T Δ) (hAT : IsRCLikeRestrictedIsometry A T.card δT)
    (hAΔ : IsRCLikeRestrictedIsometry A Δ.card δΔ)
    (hθ : IsRCLikeRestrictedOrthogonal A T.card Δ.card θ) (hδT : δT < 1) (v : Δ → 𝕜) :
    let AT := A.submatrix id (Subtype.val : T → J)
    let AΔ := A.submatrix id (Subtype.val : Δ → J)
    let M : Matrix I I 𝕜 := 1 - AT * (ATᴴ * AT)⁻¹ * ATᴴ
    (1 - δΔ - θ ^ 2 / (1 - δT)) * ‖WithLp.toLp 2 v‖ ^ 2 ≤
      RCLike.re (dotProduct (star v) ((AΔᴴ * M * AΔ) *ᵥ v)) := by
  dsimp only
  set AT : Matrix I T 𝕜 := A.submatrix id (Subtype.val : T → J)
  set AΔ : Matrix I Δ 𝕜 := A.submatrix id (Subtype.val : Δ → J)
  set M : Matrix I I 𝕜 := 1 - AT * (ATᴴ * AT)⁻¹ * ATᴴ
  set w : T → 𝕜 := (ATᴴ * AΔ) *ᵥ v
  have hw_norm : ‖WithLp.toLp 2 w‖ ≤ θ * ‖WithLp.toLp 2 v‖ :=
    (norm_toLp_mulVec_le_l2OpNorm (ATᴴ * AΔ) v).trans
      (mul_le_mul_of_nonneg_right
        (l2OpNorm_submatrix_conjTranspose_mul_le hθ hdisj) (norm_nonneg _))
  have hw_sq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ θ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
  have hschur_expand : AΔᴴ * M * AΔ = AΔᴴ * AΔ - (AΔᴴ * AT) * (ATᴴ * AT)⁻¹ * (ATᴴ * AΔ) := by
    dsimp only [M]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hquad_eq :
      RCLike.re (dotProduct (star v) ((AΔᴴ * M * AΔ) *ᵥ v)) =
        RCLike.re (dotProduct (star v) ((AΔᴴ * AΔ) *ᵥ v)) -
          RCLike.re (dotProduct (star w) ((ATᴴ * AT)⁻¹ *ᵥ w)) := by
    rw [hschur_expand, Matrix.sub_mulVec, dotProduct_sub, map_sub]
    congr 1
    have htr : AΔᴴ * AT = (ATᴴ * AΔ)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc (AΔᴴ * AT), htr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hcross : RCLike.re (dotProduct (star w) ((ATᴴ * AT)⁻¹ *ᵥ w)) ≤
      (θ ^ 2 / (1 - δT)) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    calc RCLike.re (dotProduct (star w) ((ATᴴ * AT)⁻¹ *ᵥ w))
      _ ≤ ‖dotProduct (star w) ((ATᴴ * AT)⁻¹ *ᵥ w)‖ := RCLike.re_le_norm _
      _ ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 ((ATᴴ * AT)⁻¹ *ᵥ w)‖ := norm_dotProduct_star_le w _
      _ ≤ ‖WithLp.toLp 2 w‖ * (l2OpNorm (ATᴴ * AT)⁻¹ * ‖WithLp.toLp 2 w‖) :=
          mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le_l2OpNorm _ w) (norm_nonneg _)
      _ ≤ ‖WithLp.toLp 2 w‖ * ((1 / (1 - δT)) * ‖WithLp.toLp 2 w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (l2OpNorm_gram_inv_le_of_rip hAT hδT) (norm_nonneg _))
            (norm_nonneg _)
      _ = (1 / (1 - δT)) * ‖WithLp.toLp 2 w‖ ^ 2 := by ring
      _ ≤ (1 / (1 - δT)) * (θ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw_sq (by positivity)
      _ = (θ ^ 2 / (1 - δT)) * ‖WithLp.toLp 2 v‖ ^ 2 := by ring
  have hΔ_ge := re_dotProduct_gram_ge_of_rip hAΔ v
  rw [hquad_eq]
  linarith

/-- Inverse Schur-complement spectral norm bound:
$\|(A_\Delta^H M A_\Delta)^{-1}\|_2 \le
(1 - \delta_{|\Delta|} - \theta_{|T|, |\Delta|}^2 / (1 - \delta_{|T|}))^{-1}$. -/
theorem l2OpNorm_schur_inv_le_of_rip [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} {δT δΔ θ : ℝ}
    (hdisj : Disjoint T Δ) (hAT : IsRCLikeRestrictedIsometry A T.card δT)
    (hAΔ : IsRCLikeRestrictedIsometry A Δ.card δΔ)
    (hθ : IsRCLikeRestrictedOrthogonal A T.card Δ.card θ) (hδT : δT < 1)
    (hdenom : 0 < 1 - δΔ - θ ^ 2 / (1 - δT)) :
    let AT := A.submatrix id (Subtype.val : T → J)
    let AΔ := A.submatrix id (Subtype.val : Δ → J)
    let M : Matrix I I 𝕜 := 1 - AT * (ATᴴ * AT)⁻¹ * ATᴴ
    l2OpNorm (AΔᴴ * M * AΔ)⁻¹ ≤ 1 / (1 - δΔ - θ ^ 2 / (1 - δT)) :=
  (l2OpNorm_inv_le_of_coercive hdenom
    (re_dotProduct_schur_ge_of_rip hdisj hAT hAΔ hθ hδT)).2

end SpectralBounds

end Matrix
