module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Switching Equivalence, Naimark Complements, and Symmetry Groups of ETFs

Switching equivalence, triple products, Gram-matrix unitary rigidity, Naimark complements, vector
and line symmetry groups (Chien–Waldron characterization), and `2`-transitive / `3`-transitive /
`3`-homogeneous ETF rigidity over `RCLike` fields.

## Main declarations

- Triple products and switching equivalence (`Matrix`): `Matrix.tripleProduct`,
  `Matrix.tripleProduct_def`, `Matrix.tripleProduct_cyclic`, `Matrix.star_tripleProduct`,
  `Matrix.IsSwitchingEquivalent`, `Matrix.isSwitchingEquivalent_def`,
  `Matrix.isSwitchingEquivalent_iff`, `Matrix.frameCol_unitary_mul_diagonal`,
  `Matrix.inner_frameCol_unitary_mul_diagonal`, `Matrix.isSwitchingEquivalent_refl`,
  `Matrix.IsSwitchingEquivalent.symm`, `Matrix.IsSwitchingEquivalent.trans`,
  `Matrix.IsSwitchingEquivalent.isTightFrameMatrix`, `Matrix.IsSwitchingEquivalent.isEquiangular`,
  `Matrix.IsSwitchingEquivalent.isETF`, `Matrix.IsSwitchingEquivalent.isSimplexETF`,
  `Matrix.IsSwitchingEquivalent.tripleProduct_eq`, `Matrix.exists_unitaryGroup_mul_eq_of_gram_eq`,
  `Matrix.isSwitchingEquivalent_iff_tripleProduct_eq`,
  `Matrix.IsETF.isSwitchingEquivalent_iff_tripleProduct_eq`.
- Naimark complements (`Matrix`): `Matrix.IsNaimarkComplement`, `Matrix.isNaimarkComplement_def`,
  `Matrix.isNaimarkComplement_iff`, `Matrix.IsNaimarkComplement.symm`,
  `Matrix.IsNaimarkComplement.inner_frameCol_of_ne`,
  `Matrix.IsNaimarkComplement.norm_frameCol_sq`,
  `Matrix.IsNaimarkComplement.tripleProduct_eq_neg`,
  `Matrix.IsETF.isETF_of_isNaimarkComplement`, `Matrix.IsETF.exists_isNaimarkComplement`.
- Symmetry groups and Chien–Waldron characterization (`Matrix`): `Matrix.IsVectorAutomorphism`,
  `Matrix.isVectorAutomorphism_def`, `Matrix.isVectorAutomorphism_iff`,
  `Matrix.isVectorAutomorphism_iff_mul_eq_submatrix`, `Matrix.IsLineAutomorphism`,
  `Matrix.isLineAutomorphism_def`, `Matrix.isLineAutomorphism_iff`,
  `Matrix.isLineAutomorphism_iff_outerProduct`, `Matrix.vectorSymmetryGroup`,
  `Matrix.vectorSymmetryGroup_def`, `Matrix.mem_vectorSymmetryGroup`, `Matrix.lineSymmetryGroup`,
  `Matrix.lineSymmetryGroup_def`, `Matrix.mem_lineSymmetryGroup`,
  `Matrix.vectorSymmetryGroup_le_lineSymmetryGroup`, `Matrix.mem_vectorSymmetryGroup_iff`,
  `Matrix.IsETF.mem_lineSymmetryGroup_iff`, `Matrix.IsNaimarkComplement.vectorSymmetryGroup_eq`,
  `Matrix.IsNaimarkComplement.lineSymmetryGroup_eq`,
  `Matrix.IsETF.vectorSymmetryGroup_eq_top_of_card_eq`,
  `Matrix.IsETF.lineSymmetryGroup_eq_top_of_card_eq`,
  `Matrix.IsRegularSimplexETF.vectorSymmetryGroup_eq_top`,
  `Matrix.IsSimplexETF.lineSymmetryGroup_eq_top`.
- Transitivity and `3`-homogeneity rigidity (`Matrix`):
  `Matrix.IsETF.card_eq_or_isRegularSimplexETF_of_two_pretransitive`,
  `Matrix.IsETF.card_eq_or_isSimplexETF_of_three_pretransitive`,
  `Matrix.IsETF.three_homogeneous_trichotomy`.
- Concrete `[Nontrivial]` witnesses (`Matrix`): `Matrix.exists_isSwitchingEquivalent_fin_two`,
  `Matrix.not_isSwitchingEquivalent_fin_two_scale`.

## References

* Emily J. King, *$k$-Homogeneous Equiangular Tight Frames*, arXiv:2505.00160 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Matrix

/-! ### Switching equivalence and triple products -/

section TripleProduct

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I]

/-- The triple product `⟪φ_j, φ_k⟫ ⟪φ_k, φ_l⟫ ⟪φ_l, φ_j⟫` of three columns of `Φ`. -/
noncomputable def tripleProduct (Φ : Matrix I J 𝕜) (j k l : J) : 𝕜 :=
  ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 * ⟪frameCol Φ k, frameCol Φ l⟫_𝕜 *
    ⟪frameCol Φ l, frameCol Φ j⟫_𝕜

theorem tripleProduct_def (Φ : Matrix I J 𝕜) (j k l : J) :
    tripleProduct Φ j k l =
      ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 * ⟪frameCol Φ k, frameCol Φ l⟫_𝕜 *
        ⟪frameCol Φ l, frameCol Φ j⟫_𝕜 := rfl

/-- Cyclic invariance of the triple product. -/
theorem tripleProduct_cyclic (Φ : Matrix I J 𝕜) (j k l : J) :
    tripleProduct Φ j k l = tripleProduct Φ k l j := by simp only [tripleProduct]; ring

/-- Conjugating a triple product reverses its cyclic orientation. -/
theorem star_tripleProduct (Φ : Matrix I J 𝕜) (j k l : J) :
    star (tripleProduct Φ j k l) = tripleProduct Φ j l k := by
  simp only [tripleProduct, star_mul', RCLike.star_def, inner_conj_symm]; ring

end TripleProduct

section SwitchingDefs

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]

private lemma star_mul_self_one {z : 𝕜} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [RCLike.star_def, RCLike.conj_mul, hz, RCLike.ofReal_one, one_pow]

private lemma mul_star_self_one {z : 𝕜} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm, star_mul_self_one hz]

private lemma star_eq_inv_of_norm_one {z : 𝕜} (hz : ‖z‖ = 1) : star z = z⁻¹ :=
  eq_inv_of_mul_eq_one_left (star_mul_self_one hz)

private lemma unitary_mul_conjT (U : Matrix.unitaryGroup I 𝕜) : U.val * U.valᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.property)

private lemma unitary_conjT_mul (U : Matrix.unitaryGroup I 𝕜) : U.valᴴ * U.val = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.property)

/-- Two matrices `Φ, Ψ : Matrix I J 𝕜` are switching equivalent if `Ψ = U * Φ * diagonal η` for
some unitary `U ∈ unitaryGroup I 𝕜` and unimodular column phases `η : J → 𝕜`. -/
def IsSwitchingEquivalent [Fintype J] [DecidableEq J] (Φ Ψ : Matrix I J 𝕜) : Prop :=
  ∃ (U : Matrix.unitaryGroup I 𝕜) (η : J → 𝕜),
    (∀ j, ‖η j‖ = 1) ∧ Ψ = U.val * Φ * Matrix.diagonal η

theorem isSwitchingEquivalent_def [Fintype J] [DecidableEq J] (Φ Ψ : Matrix I J 𝕜) :
    IsSwitchingEquivalent Φ Ψ =
      (∃ (U : Matrix.unitaryGroup I 𝕜) (η : J → 𝕜),
        (∀ j, ‖η j‖ = 1) ∧ Ψ = U.val * Φ * Matrix.diagonal η) := rfl

@[simp, grind =] theorem isSwitchingEquivalent_iff [Fintype J] [DecidableEq J]
    {Φ Ψ : Matrix I J 𝕜} :
    IsSwitchingEquivalent Φ Ψ ↔
      ∃ (U : Matrix.unitaryGroup I 𝕜) (η : J → 𝕜),
        (∀ j, ‖η j‖ = 1) ∧ Ψ = U.val * Φ * Matrix.diagonal η := Iff.rfl

omit [Fintype I] [DecidableEq I] in
private lemma diag_mul_star_diag [Fintype J] [DecidableEq J] {η : J → 𝕜} (hη : ∀ j, ‖η j‖ = 1) :
    Matrix.diagonal η * Matrix.diagonal (star η) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext j k
  by_cases hjk : j = k
  · subst hjk; simpa using mul_star_self_one (hη j)
  · simp [hjk]

/-- Column-action formula for `U * Φ * diagonal η`. -/
theorem frameCol_unitary_mul_diagonal [Fintype J] [DecidableEq J] (U : Matrix.unitaryGroup I 𝕜)
    (Φ : Matrix I J 𝕜) (η : J → 𝕜) (j : J) :
    frameCol (U.val * Φ * Matrix.diagonal η) j =
      η j • WithLp.toLp 2 (U.val.mulVec (frameCol Φ j)) := by
  ext i; rw [frameCol_apply, Matrix.mul_diagonal, PiLp.smul_apply, smul_eq_mul, mul_comm]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Inner-product transformation law for `U * Φ * diagonal η`. -/
theorem inner_frameCol_unitary_mul_diagonal [Fintype J] [DecidableEq J]
    (U : Matrix.unitaryGroup I 𝕜) (Φ : Matrix I J 𝕜) (η : J → 𝕜) (j k : J) :
    ⟪frameCol (U.val * Φ * Matrix.diagonal η) j, frameCol (U.val * Φ * Matrix.diagonal η) k⟫_𝕜 =
      star (η j) * ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 * η k := by
  rw [inner_frameCol_eq_conjTranspose_mul, inner_frameCol_eq_conjTranspose_mul]
  have hgram : (U.val * Φ * Matrix.diagonal η)ᴴ * (U.val * Φ * Matrix.diagonal η) =
      Matrix.diagonal (star η) * (Φᴴ * Φ) * Matrix.diagonal η := by
    calc (U.val * Φ * Matrix.diagonal η)ᴴ * (U.val * Φ * Matrix.diagonal η)
        = (Matrix.diagonal η)ᴴ * (Φᴴ * (U.valᴴ * U.val) * Φ) * Matrix.diagonal η := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal (star η) * (Φᴴ * Φ) * Matrix.diagonal η := by
          rw [unitary_conjT_mul U, Matrix.mul_one, Matrix.diagonal_conjTranspose]
  rw [hgram]; simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

private lemma norm_frameCol_sq_unitary_mul_diagonal [Fintype J] [DecidableEq J]
    (U : Matrix.unitaryGroup I 𝕜) (Φ : Matrix I J 𝕜) {η : J → 𝕜} (hη : ∀ j, ‖η j‖ = 1) (j : J) :
    ‖frameCol (U.val * Φ * Matrix.diagonal η) j‖ ^ 2 = ‖frameCol Φ j‖ ^ 2 := by
  have h := inner_frameCol_unitary_mul_diagonal U Φ η j j
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_pow, mul_comm (star (η j)), mul_assoc, star_mul_self_one (hη j), mul_one,
    RCLike.ofReal_inj] at h
  exact h

/-- Switching equivalence is reflexive. -/
theorem isSwitchingEquivalent_refl [Fintype J] [DecidableEq J] (Φ : Matrix I J 𝕜) :
    IsSwitchingEquivalent Φ Φ := ⟨1, fun _ ↦ 1, fun _ ↦ norm_one, by simp⟩

/-- Switching equivalence is symmetric. -/
theorem IsSwitchingEquivalent.symm [Fintype J] [DecidableEq J] {Φ Ψ : Matrix I J 𝕜}
    (h : IsSwitchingEquivalent Φ Ψ) : IsSwitchingEquivalent Ψ Φ := by
  obtain ⟨U, η, hη, rfl⟩ := h; refine ⟨U⁻¹, star η, fun j ↦ by simp [hη j], ?_⟩
  have hU : (U⁻¹ : Matrix.unitaryGroup I 𝕜).val * U.val = 1 := by simp
  calc Φ = ((U⁻¹ : Matrix.unitaryGroup I 𝕜).val * U.val) * Φ *
          (Matrix.diagonal η * Matrix.diagonal (star η)) := by rw [hU, diag_mul_star_diag hη]; simp
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Switching equivalence is transitive. -/
theorem IsSwitchingEquivalent.trans [Fintype J] [DecidableEq J] {Φ Ψ Ξ : Matrix I J 𝕜}
    (h₁ : IsSwitchingEquivalent Φ Ψ) (h₂ : IsSwitchingEquivalent Ψ Ξ) :
    IsSwitchingEquivalent Φ Ξ := by
  obtain ⟨U₁, η₁, hη₁, rfl⟩ := h₁; obtain ⟨U₂, η₂, hη₂, rfl⟩ := h₂
  exact ⟨U₂ * U₁, fun j ↦ η₁ j * η₂ j, fun j ↦ by simp [hη₁ j, hη₂ j],
    by simp [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]⟩

/-- Switching equivalence preserves `IsTightFrameMatrix`. -/
theorem IsSwitchingEquivalent.isTightFrameMatrix [Fintype J] [DecidableEq J]
    {Φ Ψ : Matrix I J 𝕜} {A : ℝ} (h : IsSwitchingEquivalent Φ Ψ)
    (hΦ : IsTightFrameMatrix Φ A) : IsTightFrameMatrix Ψ A := by
  obtain ⟨U, η, hη, rfl⟩ := h; refine ⟨hΦ.1, ?_⟩
  have h1 : (U.val * Φ * Matrix.diagonal η) * (U.val * Φ * Matrix.diagonal η)ᴴ =
      U.val * Φ * (Matrix.diagonal η * Matrix.diagonal (star η)) * Φᴴ * U.valᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rw [h1, diag_mul_star_diag hη, Matrix.mul_one, Matrix.mul_assoc U.val Φ Φᴴ, hΦ.2,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjT U]

/-- Switching equivalence preserves `IsEquiangular`. -/
theorem IsSwitchingEquivalent.isEquiangular [Fintype J] [DecidableEq J] {Φ Ψ : Matrix I J 𝕜}
    {b a : ℝ} (h : IsSwitchingEquivalent Φ Ψ) (hΦ : IsEquiangular Φ b a) :
    IsEquiangular Ψ b a := by
  obtain ⟨U, η, hη, rfl⟩ := h
  refine ⟨hΦ.sq_norm_pos, hΦ.coherence_nonneg,
    fun j ↦ (norm_frameCol_sq_unitary_mul_diagonal U Φ hη j).trans (hΦ.norm_frameCol_sq j),
    fun j k hjk ↦ ?_⟩
  rw [inner_frameCol_unitary_mul_diagonal, norm_mul, norm_mul, norm_star, hη j, hη k, one_mul,
    mul_one]; exact hΦ.norm_inner_frameCol_of_ne hjk

/-- Switching equivalence preserves `IsETF`. -/
theorem IsSwitchingEquivalent.isETF [Fintype J] [DecidableEq J] {Φ Ψ : Matrix I J 𝕜}
    {A b a : ℝ} (h : IsSwitchingEquivalent Φ Ψ) (hΦ : IsETF Φ A b a) : IsETF Ψ A b a :=
  ⟨h.isTightFrameMatrix hΦ.isTightFrameMatrix, h.isEquiangular hΦ.isEquiangular⟩

/-- Switching equivalence preserves `IsSimplexETF`. -/
theorem IsSwitchingEquivalent.isSimplexETF [Fintype J] [DecidableEq J] {Φ Ψ : Matrix I J 𝕜}
    {A b a : ℝ} (h : IsSwitchingEquivalent Φ Ψ) (hΦ : IsSimplexETF Φ A b a) :
    IsSimplexETF Ψ A b a := ⟨h.isETF hΦ.isETF, hΦ.card_eq_succ⟩

/-- Switching equivalence preserves all triple products. -/
theorem IsSwitchingEquivalent.tripleProduct_eq [Fintype J] [DecidableEq J] {Φ Ψ : Matrix I J 𝕜}
    (h : IsSwitchingEquivalent Φ Ψ) (j k l : J) :
    tripleProduct Φ j k l = tripleProduct Ψ j k l := by
  obtain ⟨U, η, hη, rfl⟩ := h; simp only [tripleProduct, inner_frameCol_unitary_mul_diagonal]
  have h1 := mul_star_self_one (hη j); have h2 := mul_star_self_one (hη k)
  have h3 := mul_star_self_one (hη l)
  linear_combination -(⟪frameCol Φ j, frameCol Φ k⟫_𝕜 * ⟪frameCol Φ k, frameCol Φ l⟫_𝕜 *
    ⟪frameCol Φ l, frameCol Φ j⟫_𝕜) *
    (h1 * (η k * star (η k)) * (η l * star (η l)) + h2 * (η l * star (η l)) + h3)

/-- **Gram-matrix unitary rigidity**: if `Φᴴ * Φ = Ψᴴ * Ψ`, then `Ψ = U * Φ` for some
`U ∈ unitaryGroup I 𝕜`. -/
theorem exists_unitaryGroup_mul_eq_of_gram_eq {Φ Ψ : Matrix I J 𝕜} (h : Φᴴ * Φ = Ψᴴ * Ψ) :
    ∃ U : Matrix.unitaryGroup I 𝕜, Ψ = U.val * Φ := by
  have hinner : ∀ j k, ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = ⟪frameCol Ψ j, frameCol Ψ k⟫_𝕜 :=
    fun j k ↦ by rw [inner_frameCol_eq_conjTranspose_mul, inner_frameCol_eq_conjTranspose_mul, h]
  obtain ⟨e, he⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq hinner
  let b := EuclideanSpace.basisFun I 𝕜
  refine ⟨⟨LinearMap.toMatrix b.toBasis b.toBasis e.toLinearMap,
    e.toMatrix_mem_unitaryGroup b b⟩, Matrix.ext fun i j ↦ ?_⟩
  have hrepr (v : EuclideanSpace 𝕜 I) (k : I) : b.toBasis.repr v k = v k := by
    simp [b, OrthonormalBasis.coe_toBasis_repr_apply]
  have h2 := congrFun (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis e.toLinearMap
    (frameCol Φ j)) i
  simp only [Matrix.mulVec, dotProduct] at h2
  have hmat : ((LinearMap.toMatrix b.toBasis b.toBasis e.toLinearMap) * Φ) i j =
      (e (frameCol Φ j)) i := by
    rw [Matrix.mul_apply, ← hrepr (e (frameCol Φ j)) i]
    calc ∑ x : I, (LinearMap.toMatrix b.toBasis b.toBasis e.toLinearMap) i x * Φ x j
        = ∑ x : I, (LinearMap.toMatrix b.toBasis b.toBasis e.toLinearMap) i x *
            b.toBasis.repr (frameCol Φ j) x :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hrepr, frameCol_apply]
      _ = b.toBasis.repr (e.toLinearMap (frameCol Φ j)) i := h2
      _ = b.toBasis.repr (e (frameCol Φ j)) i := rfl
  rw [hmat, congrArg (fun v : EuclideanSpace 𝕜 I ↦ v i) (he j)]; rfl

/-- **Switching equivalence criterion via triple products**: when all off-diagonal column inner
products of `Φ` vanish simultaneously or are all nonzero, `IsSwitchingEquivalent Φ Ψ` holds iff
column norms, inner-product moduli, and distinct triple products agree. -/
theorem isSwitchingEquivalent_iff_tripleProduct_eq [Fintype J] [DecidableEq J]
    {Φ Ψ : Matrix I J 𝕜}
    (hconst : (∀ j k, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = 0) ∨
      (∀ j k, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 ≠ 0)) :
    IsSwitchingEquivalent Φ Ψ ↔
      (∀ j, ‖frameCol Φ j‖ = ‖frameCol Ψ j‖) ∧
      (∀ j k, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ = ‖⟪frameCol Ψ j, frameCol Ψ k⟫_𝕜‖) ∧
      (∀ j k l, j ≠ k → k ≠ l → l ≠ j → tripleProduct Φ j k l = tripleProduct Ψ j k l) := by
  refine ⟨fun h ↦ ⟨?_, ?_, fun j k l _ _ _ ↦ h.tripleProduct_eq j k l⟩, ?_⟩
  · obtain ⟨U, η, hη, rfl⟩ := h; intro j
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (norm_frameCol_sq_unitary_mul_diagonal U Φ hη j).symm
  · obtain ⟨U, η, hη, rfl⟩ := h; intro j k
    rw [inner_frameCol_unitary_mul_diagonal, norm_mul, norm_mul, norm_star, hη j, hη k, one_mul,
      mul_one]
  · rintro ⟨hnorm, hmod, htp⟩
    rcases isEmpty_or_nonempty J with hJ | hne
    · exact ⟨1, fun j ↦ (IsEmpty.false j).elim, fun j ↦ (IsEmpty.false j).elim,
        Matrix.ext fun _ j ↦ (IsEmpty.false j).elim⟩
    obtain ⟨j₀⟩ := hne
    rcases hconst with hzero | hnz
    · have hgram : Φᴴ * Φ = Ψᴴ * Ψ := by
        ext j k; rw [← inner_frameCol_eq_conjTranspose_mul, ← inner_frameCol_eq_conjTranspose_mul]
        by_cases hjk : j = k
        · subst hjk; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm j]
        · have hΦ0 := hzero j k hjk
          have hΨ0 : ⟪frameCol Ψ j, frameCol Ψ k⟫_𝕜 = 0 :=
            norm_eq_zero.mp (by rw [← hmod j k, hΦ0, norm_zero])
          rw [hΦ0, hΨ0]
      obtain ⟨U, rfl⟩ := exists_unitaryGroup_mul_eq_of_gram_eq hgram
      exact ⟨U, fun _ ↦ 1, fun _ ↦ norm_one, by simp⟩
    · let η : J → 𝕜 := fun j ↦
        if j = j₀ then 1 else (⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜)⁻¹ * ⟪frameCol Ψ j₀, frameCol Ψ j⟫_𝕜
      have hη_norm : ∀ j, ‖η j‖ = 1 := fun j ↦ by
        by_cases hj : j = j₀
        · simp [η, hj]
        · simp only [η, hj, ↓reduceIte, norm_mul, norm_inv, ← hmod j₀ j]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz j₀ j (Ne.symm hj)))
      have hgram : (Φ * Matrix.diagonal η)ᴴ * (Φ * Matrix.diagonal η) = Ψᴴ * Ψ := by
        ext j k
        have hlhs : ((Φ * Matrix.diagonal η)ᴴ * (Φ * Matrix.diagonal η)) j k =
            star (η j) * ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 * η k := by
          simpa [inner_frameCol_eq_conjTranspose_mul] using
            inner_frameCol_unitary_mul_diagonal (1 : Matrix.unitaryGroup I 𝕜) Φ η j k
        rw [hlhs, ← inner_frameCol_eq_conjTranspose_mul]
        by_cases hjk : j = k
        · subst hjk; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
            mul_comm (star (η j)), mul_assoc, star_mul_self_one (hη_norm j), mul_one, hnorm j]
        · by_cases hj : j = j₀
          · subst hj; simp only [η, ↓reduceIte, star_one, one_mul, Ne.symm hjk]
            rw [← mul_assoc, mul_inv_cancel₀ (hnz j k hjk), one_mul]
          · by_cases hk : k = j₀
            · subst hk; simp only [η, hj, ↓reduceIte, mul_one, star_mul', star_inv₀,
                RCLike.star_def, inner_conj_symm]
              have hne_jk := hnz j k hjk; field_simp [hne_jk]
            · have htp0 := htp j₀ j k (Ne.symm hj) hjk hk; simp only [tripleProduct] at htp0
              have hψ_ne {u v : J} (huv : u ≠ v) : ⟪frameCol Ψ u, frameCol Ψ v⟫_𝕜 ≠ 0 :=
                fun h0 ↦ hnz u v huv (norm_eq_zero.mp (by rw [hmod u v, h0, norm_zero]))
              have hψ_j := hψ_ne (Ne.symm hj); have hψ_k := hψ_ne hk
              have hη_star : star (η j) =
                  (⟪frameCol Ψ j₀, frameCol Ψ j⟫_𝕜)⁻¹ * ⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜 := by
                rw [star_eq_inv_of_norm_one (hη_norm j)]; simp [η, hj, mul_comm]
              have hη_k : η k =
                  (⟪frameCol Ψ k, frameCol Ψ j₀⟫_𝕜)⁻¹ * ⟪frameCol Φ k, frameCol Φ j₀⟫_𝕜 := by
                rw [← star_star (η k), star_eq_inv_of_norm_one (by simpa using hη_norm k)]
                simp [η, hk, RCLike.star_def, inner_conj_symm, mul_comm]
              rw [hη_star, hη_k,
                show (⟪frameCol Ψ j₀, frameCol Ψ j⟫_𝕜)⁻¹ * ⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜 *
                  ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 *
                  ((⟪frameCol Ψ k, frameCol Ψ j₀⟫_𝕜)⁻¹ * ⟪frameCol Φ k, frameCol Φ j₀⟫_𝕜) =
                  (⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜 * ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 *
                    ⟪frameCol Φ k, frameCol Φ j₀⟫_𝕜) *
                  ((⟪frameCol Ψ j₀, frameCol Ψ j⟫_𝕜)⁻¹ * (⟪frameCol Ψ k, frameCol Ψ j₀⟫_𝕜)⁻¹)
                  by ring, htp0]
              field_simp [hψ_j, hψ_k]
      obtain ⟨U, hU⟩ := exists_unitaryGroup_mul_eq_of_gram_eq hgram
      exact ⟨U, η, hη_norm, by simpa [Matrix.mul_assoc] using hU⟩

/-- Two ETFs with the same `(A, b, a)` are switching equivalent iff all distinct triple
products agree. -/
theorem IsETF.isSwitchingEquivalent_iff_tripleProduct_eq [Fintype J] [DecidableEq J]
    {Φ Ψ : Matrix I J 𝕜} {A b a : ℝ} (hΦ : IsETF Φ A b a) (hΨ : IsETF Ψ A b a) :
    IsSwitchingEquivalent Φ Ψ ↔
      ∀ j k l, j ≠ k → k ≠ l → l ≠ j → tripleProduct Φ j k l = tripleProduct Ψ j k l := by
  have hconst : (∀ j k, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = 0) ∨
      (∀ j k, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 ≠ 0) := by
    by_cases ha : a = 0
    · exact Or.inl fun j k hjk ↦ norm_eq_zero.mp (ha ▸ hΦ.2.norm_inner_frameCol_of_ne hjk)
    · exact Or.inr fun j k hjk h0 ↦ ha <| by
        have := hΦ.2.norm_inner_frameCol_of_ne hjk; rw [h0, norm_zero] at this; exact this.symm
  rw [Matrix.isSwitchingEquivalent_iff_tripleProduct_eq hconst]
  have hnorm : ∀ j, ‖frameCol Φ j‖ = ‖frameCol Ψ j‖ := fun j ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hΦ.2.norm_frameCol_sq j).trans (hΨ.2.norm_frameCol_sq j).symm)
  have hmod : ∀ j k, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ = ‖⟪frameCol Ψ j, frameCol Ψ k⟫_𝕜‖ := by
    intro j k; by_cases hjk : j = k
    · subst hjk; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm j]
    · rw [hΦ.2.norm_inner_frameCol_of_ne hjk, hΨ.2.norm_inner_frameCol_of_ne hjk]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hnorm, hmod, h⟩⟩

end SwitchingDefs

/-! ### Naimark complements -/

section Naimark

variable {𝕜 I₁ I₂ J : Type*} [RCLike 𝕜] [Fintype I₁] [Fintype I₂] [DecidableEq J]

/-- `Ψ : Matrix I₂ J 𝕜` is an `A`-Naimark complement of `Φ : Matrix I₁ J 𝕜` if
`Ψᴴ * Ψ = (A : 𝕜) • 1 - Φᴴ * Φ`. -/
def IsNaimarkComplement (Φ : Matrix I₁ J 𝕜) (Ψ : Matrix I₂ J 𝕜) (A : ℝ) : Prop :=
  Ψᴴ * Ψ = (A : 𝕜) • (1 : Matrix J J 𝕜) - Φᴴ * Φ

theorem isNaimarkComplement_def (Φ : Matrix I₁ J 𝕜) (Ψ : Matrix I₂ J 𝕜) (A : ℝ) :
    IsNaimarkComplement Φ Ψ A = (Ψᴴ * Ψ = (A : 𝕜) • (1 : Matrix J J 𝕜) - Φᴴ * Φ) := rfl

@[simp, grind =] theorem isNaimarkComplement_iff {Φ : Matrix I₁ J 𝕜} {Ψ : Matrix I₂ J 𝕜} {A : ℝ} :
    IsNaimarkComplement Φ Ψ A ↔ Ψᴴ * Ψ = (A : 𝕜) • (1 : Matrix J J 𝕜) - Φᴴ * Φ := Iff.rfl

/-- Naimark complementarity is symmetric. -/
theorem IsNaimarkComplement.symm {Φ : Matrix I₁ J 𝕜} {Ψ : Matrix I₂ J 𝕜} {A : ℝ}
    (h : IsNaimarkComplement Φ Ψ A) : IsNaimarkComplement Ψ Φ A := by
  rw [isNaimarkComplement_iff] at h ⊢; rw [h, sub_sub_cancel]

/-- Off-diagonal column inner products are negated under a Naimark complement. -/
theorem IsNaimarkComplement.inner_frameCol_of_ne {Φ : Matrix I₁ J 𝕜} {Ψ : Matrix I₂ J 𝕜}
    {A : ℝ} (h : IsNaimarkComplement Φ Ψ A) {j k : J} (hjk : j ≠ k) :
    ⟪frameCol Ψ j, frameCol Ψ k⟫_𝕜 = -⟪frameCol Φ j, frameCol Φ k⟫_𝕜 := by
  rw [inner_frameCol_eq_conjTranspose_mul, inner_frameCol_eq_conjTranspose_mul, h]
  simp [Matrix.one_apply_ne hjk]

/-- Diagonal squared column norms satisfy `‖ψ_j‖ ^ 2 = A - ‖φ_j‖ ^ 2` under a Naimark
complement. -/
theorem IsNaimarkComplement.norm_frameCol_sq {Φ : Matrix I₁ J 𝕜} {Ψ : Matrix I₂ J 𝕜}
    {A : ℝ} (h : IsNaimarkComplement Φ Ψ A) (j : J) :
    ‖frameCol Ψ j‖ ^ 2 = A - ‖frameCol Φ j‖ ^ 2 := by
  have hdiag := congrFun (congrFun h j) j
  rw [← inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    ← inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_sub, RCLike.ofReal_inj] at hdiag
  exact hdiag

/-- Distinct triple products are negated under a Naimark complement. -/
theorem IsNaimarkComplement.tripleProduct_eq_neg {Φ : Matrix I₁ J 𝕜} {Ψ : Matrix I₂ J 𝕜}
    {A : ℝ} (h : IsNaimarkComplement Φ Ψ A) {j k l : J} (hjk : j ≠ k) (hkl : k ≠ l)
    (hlj : l ≠ j) : tripleProduct Ψ j k l = -tripleProduct Φ j k l := by
  simp only [tripleProduct, h.inner_frameCol_of_ne hjk, h.inner_frameCol_of_ne hkl,
    h.inner_frameCol_of_ne hlj]; ring

omit [DecidableEq J] in
private lemma exists_tight_factor_of_scaled_proj [Fintype J] {H : Matrix J J 𝕜} {A : ℝ} {r : ℕ}
    (hA : 0 < A) (hH : H.IsHermitian) (hidem : H * H = (A : 𝕜) • H)
    (htr : H.trace = (((r : ℝ) * A : ℝ) : 𝕜)) :
    ∃ Ψ : Matrix (Fin r) J 𝕜,
      Ψᴴ * Ψ = H ∧ Ψ * Ψᴴ = (A : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
  classical
  have heig_dich : ∀ j : J, hH.eigenvalues j = 0 ∨ hH.eigenvalues j = A := fun j ↦ by
    let v := hH.eigenvectorBasis j
    have hv1 : H *ᵥ ⇑v = (hH.eigenvalues j) • ⇑v := hH.mulVec_eigenvectorBasis j
    have hdiff : ((hH.eigenvalues j) ^ 2 - A * hH.eigenvalues j) • (⇑v : J → 𝕜) = 0 := by
      rw [sub_smul, show ((hH.eigenvalues j) ^ 2 : ℝ) • (⇑v : J → 𝕜) = (H * H) *ᵥ ⇑v by
        rw [← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, hv1, smul_smul, sq],
        hidem, Matrix.smul_mulVec, hv1, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
        sub_self]
    have hvne : (⇑v : J → 𝕜) ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have h1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
      rwa [show v = 0 from PiLp.ext fun k ↦ congrFun h0 k, norm_zero] at h1
    have hscalar := (smul_eq_zero.mp hdiff).resolve_right hvne
    exact (mul_eq_zero.mp (show hH.eigenvalues j * (hH.eigenvalues j - A) = 0 by linarith)).imp
      id sub_eq_zero.mp
  let S : Finset J := Finset.univ.filter fun j ↦ hH.eigenvalues j = A
  have hsum_eigs : ∑ j : J, hH.eigenvalues j = (S.card : ℝ) * A := by
    have hite : ∀ j : J, hH.eigenvalues j = if j ∈ S then A else 0 := fun j ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases heig_dich j with h | h <;> simp [h]
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hScard : S.card = r := by
    have htr_eigs : H.trace = ((∑ j : J, hH.eigenvalues j : ℝ) : 𝕜) := by
      rw [hH.trace_eq_sum_eigenvalues, RCLike.ofReal_sum]
    exact_mod_cast mul_right_cancel₀ hA.ne'
      (hsum_eigs ▸ (RCLike.ofReal_inj (K := 𝕜)).mp (htr_eigs.symm.trans htr))
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let U : Matrix.unitaryGroup J 𝕜 := hH.eigenvectorUnitary
  let Ψ : Matrix (Fin r) J 𝕜 := Matrix.of fun k j ↦ ((√A : ℝ) : 𝕜) * (U.valᴴ) (e k).val j
  have hsqA : ((√A : ℝ) : 𝕜) * ((√A : ℝ) : 𝕜) = (A : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hA.le]
  have hΨH (j : J) (k : Fin r) : (Ψᴴ) j k = ((√A : ℝ) : 𝕜) * U.val j (e k).val := by
    simp [Ψ, Matrix.conjTranspose_apply, star_mul', RCLike.star_def, RCLike.conj_ofReal]
  refine ⟨Ψ, ?_, ?_⟩
  · have hspec : H = U.val * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U.valᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    ext j₁ j₂; rw [Matrix.mul_apply]
    have hlhs : ∑ k : Fin r, (Ψᴴ) j₁ k * Ψ k j₂ =
        ∑ s ∈ S, U.val j₁ s * ((A : 𝕜) * (U.valᴴ) s j₂) := by
      have hterm (k : Fin r) : (Ψᴴ) j₁ k * Ψ k j₂ =
          U.val j₁ (e k).val * ((A : 𝕜) * (U.valᴴ) (e k).val j₂) := by
        rw [hΨH]; simp only [Ψ, Matrix.of_apply]; rw [← hsqA]; ring
      simp_rw [hterm, ← Finset.sum_attach S]
      exact Equiv.sum_comp e fun s : S ↦ U.val j₁ s.val * ((A : 𝕜) * (U.valᴴ) s.val j₂)
    have hrhs : H j₁ j₂ = ∑ s : J, U.val j₁ s * ((hH.eigenvalues s : 𝕜) * (U.valᴴ) s j₂) := by
      rw [congrFun (congrFun hspec j₁) j₂, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.mul_diagonal]; simp [mul_assoc]
    rw [hlhs, hrhs, ← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    · intro s _ hsS
      simp [(heig_dich s).resolve_right fun h ↦ hsS (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)]
  · ext k₁ k₂; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hrow (j : J) : Ψ k₁ j * (Ψᴴ) j k₂ =
        (A : 𝕜) * ((U.valᴴ) (e k₁).val j * U.val j (e k₂).val) := by
      rw [hΨH]; simp only [Ψ, Matrix.of_apply]; rw [← hsqA]; ring
    simp_rw [hrow, ← Finset.mul_sum]
    have hU := congrFun (congrFun (unitary_conjT_mul U) (e k₁).val) (e k₂).val
    rw [Matrix.mul_apply] at hU; rw [hU]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp [hk, show (e k₁).val ≠ (e k₂).val from fun h ↦ hk (e.injective (Subtype.ext h))]

private lemma scaled_proj_idem_of_tight [DecidableEq I₁] [Fintype J] {Φ : Matrix I₁ J 𝕜} {A : ℝ}
    (hΦ : IsTightFrameMatrix Φ A) :
    ((A : 𝕜) • (1 : Matrix J J 𝕜) - Φᴴ * Φ) * ((A : 𝕜) • (1 : Matrix J J 𝕜) - Φᴴ * Φ) =
      (A : 𝕜) • ((A : 𝕜) • (1 : Matrix J J 𝕜) - Φᴴ * Φ) := by
  have h1 : ((A : 𝕜) • (1 : Matrix J J 𝕜) - Φᴴ * Φ) *
      ((A : 𝕜) • (1 : Matrix J J 𝕜) - Φᴴ * Φ) =
      ((A : 𝕜) * (A : 𝕜)) • (1 : Matrix J J 𝕜) - (A : 𝕜) • (Φᴴ * Φ) -
        ((A : 𝕜) • (Φᴴ * Φ) - (Φᴴ * Φ) * (Φᴴ * Φ)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [h1, hΦ.gram_mul_self, sub_self, sub_zero, smul_sub, smul_smul]

omit [DecidableEq J] in
private lemma trace_gram_eq_card_mul [DecidableEq I₁] [Fintype J] {Φ : Matrix I₁ J 𝕜} {A : ℝ}
    (hΦ : IsTightFrameMatrix Φ A) : (Φᴴ * Φ).trace = ((Fintype.card I₁ : ℝ) * A : 𝕜) := by
  rw [Matrix.trace_mul_comm, hΦ.2, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]
  push_cast; rfl

/-- **Naimark complement ETF theorem**: if `Φ : Matrix I₁ J 𝕜` is an `(A, b, a)`-ETF with
`Fintype.card I₁ < Fintype.card J`, `Fintype.card I₂ + Fintype.card I₁ = Fintype.card J`, and
`IsNaimarkComplement Φ Ψ A`, then `Ψ` is an `(A, A - b, a)`-ETF. -/
theorem IsETF.isETF_of_isNaimarkComplement [DecidableEq I₁] [DecidableEq I₂] [Fintype J]
    {Φ : Matrix I₁ J 𝕜} {Ψ : Matrix I₂ J 𝕜} {A b a : ℝ} (hΦ : IsETF Φ A b a)
    (hcard_lt : Fintype.card I₁ < Fintype.card J)
    (hcard_sum : Fintype.card I₂ + Fintype.card I₁ = Fintype.card J)
    (hN : IsNaimarkComplement Φ Ψ A) : IsETF Ψ A (A - b) a := by
  have hG_herm : (Ψᴴ * Ψ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htrG : (Ψᴴ * Ψ).trace = (((Fintype.card I₂ : ℝ) * A : ℝ) : 𝕜) := by
    rw [hN, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      trace_gram_eq_card_mul hΦ.1, show ((Fintype.card J : ℕ) : 𝕜) =
        (Fintype.card I₂ : 𝕜) + (Fintype.card I₁ : 𝕜) by exact_mod_cast hcard_sum.symm]
    push_cast; ring
  obtain ⟨Ψ₀, hΨ₀_gram, hΨ₀_tight⟩ := exists_tight_factor_of_scaled_proj hΦ.1.1 hG_herm
    (hN ▸ scaled_proj_idem_of_tight hΦ.1) htrG
  let e : I₂ ≃ Fin (Fintype.card I₂) := Fintype.equivFin I₂
  let Ψ₁ : Matrix I₂ J 𝕜 := Ψ₀.submatrix e id
  have hΨ₁_gram : Ψ₁ᴴ * Ψ₁ = Ψᴴ * Ψ := by
    rw [← hΨ₀_gram]; ext j k
    simp only [Ψ₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e fun r ↦ star (Ψ₀ r j) * Ψ₀ r k
  have hΨ₁_tight : Ψ₁ * Ψ₁ᴴ = (A : 𝕜) • (1 : Matrix I₂ I₂ 𝕜) := by
    ext i₁ i₂; simpa [Ψ₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.injective.eq_iff] using congrFun (congrFun hΨ₀_tight (e i₁)) (e i₂)
  obtain ⟨U, rfl⟩ := exists_unitaryGroup_mul_eq_of_gram_eq hΨ₁_gram
  have htight : (U.val * Ψ₁) * (U.val * Ψ₁)ᴴ = (A : 𝕜) • (1 : Matrix I₂ I₂ 𝕜) := by
    calc (U.val * Ψ₁) * (U.val * Ψ₁)ᴴ = U.val * (Ψ₁ * Ψ₁ᴴ) * U.valᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (A : 𝕜) • (1 : Matrix I₂ I₂ 𝕜) := by rw [hΨ₁_tight]; simp [unitary_mul_conjT U]
  have hAb_pos : 0 < A - b := by
    have htr := hΦ.card_mul_bound_eq_card_mul_sq_norm
    have hlt : (Fintype.card I₁ : ℝ) < (Fintype.card J : ℝ) := by exact_mod_cast hcard_lt
    have hn_pos : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
    nlinarith [hΦ.2.sq_norm_pos]
  exact ⟨⟨hΦ.1.1, htight⟩, ⟨hAb_pos, hΦ.2.coherence_nonneg,
    fun j ↦ by rw [hN.norm_frameCol_sq j, hΦ.2.norm_frameCol_sq j],
    fun j k hjk ↦ by rw [hN.inner_frameCol_of_ne hjk, norm_neg,
      hΦ.2.norm_inner_frameCol_of_ne hjk]⟩⟩

/-- **Existence of Naimark complements**: every `(A, b, a)`-ETF `Φ : Matrix I₁ J 𝕜` with
`Fintype.card I₁ < Fintype.card J` admits a Naimark complement of dimension
`Fintype.card J - Fintype.card I₁`. -/
theorem IsETF.exists_isNaimarkComplement [DecidableEq I₁] [Fintype J] {Φ : Matrix I₁ J 𝕜}
    {A b a : ℝ} (hΦ : IsETF Φ A b a) (hcard_lt : Fintype.card I₁ < Fintype.card J) :
    ∃ Ψ : Matrix (Fin (Fintype.card J - Fintype.card I₁)) J 𝕜,
      IsNaimarkComplement Φ Ψ A ∧ IsETF Ψ A (A - b) a := by
  let H : Matrix J J 𝕜 := (A : 𝕜) • (1 : Matrix J J 𝕜) - Φᴴ * Φ
  have hH_herm : H.IsHermitian := by
    simp [H, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul]
  have htrH : H.trace = ((((Fintype.card J - Fintype.card I₁ : ℕ) : ℝ) * A : ℝ) : 𝕜) := by
    simp only [H, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      trace_gram_eq_card_mul hΦ.1, Nat.cast_sub hcard_lt.le]; push_cast; ring
  obtain ⟨Ψ, hΨ_gram, _⟩ :=
    exists_tight_factor_of_scaled_proj hΦ.1.1 hH_herm (scaled_proj_idem_of_tight hΦ.1) htrH
  exact ⟨Ψ, hΨ_gram, hΦ.isETF_of_isNaimarkComplement hcard_lt
    (by simp [Nat.sub_add_cancel hcard_lt.le]) hΨ_gram⟩

end Naimark

/-! ### Vector and line symmetry groups and Chien–Waldron characterization -/

section SymmetryGroups

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]

/-- A pair `(U, σ)` is a vector automorphism of `Φ` if `U * Φ_j = Φ_{σ j}` for all `j`. -/
def IsVectorAutomorphism (Φ : Matrix I J 𝕜) (U : Matrix.unitaryGroup I 𝕜)
    (σ : Equiv.Perm J) : Prop :=
  ∀ j : J, WithLp.toLp 2 (U.val.mulVec (frameCol Φ j)) = frameCol Φ (σ j)

theorem isVectorAutomorphism_def (Φ : Matrix I J 𝕜) (U : Matrix.unitaryGroup I 𝕜)
    (σ : Equiv.Perm J) :
    IsVectorAutomorphism Φ U σ =
      (∀ j : J, WithLp.toLp 2 (U.val.mulVec (frameCol Φ j)) = frameCol Φ (σ j)) := rfl

@[simp, grind =] theorem isVectorAutomorphism_iff {Φ : Matrix I J 𝕜}
    {U : Matrix.unitaryGroup I 𝕜} {σ : Equiv.Perm J} :
    IsVectorAutomorphism Φ U σ ↔
      ∀ j : J, WithLp.toLp 2 (U.val.mulVec (frameCol Φ j)) = frameCol Φ (σ j) := Iff.rfl

/-- Matrix form of `IsVectorAutomorphism`: `U * Φ = Φ.submatrix id σ`. -/
theorem isVectorAutomorphism_iff_mul_eq_submatrix {Φ : Matrix I J 𝕜}
    {U : Matrix.unitaryGroup I 𝕜} {σ : Equiv.Perm J} :
    IsVectorAutomorphism Φ U σ ↔ U.val * Φ = Φ.submatrix id σ := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h j ↦ PiLp.ext fun i ↦ ?_⟩
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrArg (fun v : EuclideanSpace 𝕜 I ↦ v i) (h j)
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun h i) j

/-- A pair `(U, σ)` is a line automorphism of `Φ` if there exist unimodular phases `η : J → 𝕜`
with `U * Φ_j = η j • Φ_{σ j}` for all `j`. -/
def IsLineAutomorphism (Φ : Matrix I J 𝕜) (U : Matrix.unitaryGroup I 𝕜)
    (σ : Equiv.Perm J) : Prop :=
  ∃ η : J → 𝕜, (∀ j, ‖η j‖ = 1) ∧
    ∀ j : J, WithLp.toLp 2 (U.val.mulVec (frameCol Φ j)) = η j • frameCol Φ (σ j)

theorem isLineAutomorphism_def (Φ : Matrix I J 𝕜) (U : Matrix.unitaryGroup I 𝕜)
    (σ : Equiv.Perm J) :
    IsLineAutomorphism Φ U σ =
      (∃ η : J → 𝕜, (∀ j, ‖η j‖ = 1) ∧
        ∀ j : J, WithLp.toLp 2 (U.val.mulVec (frameCol Φ j)) = η j • frameCol Φ (σ j)) := rfl

@[simp, grind =] theorem isLineAutomorphism_iff {Φ : Matrix I J 𝕜}
    {U : Matrix.unitaryGroup I 𝕜} {σ : Equiv.Perm J} :
    IsLineAutomorphism Φ U σ ↔
      ∃ η : J → 𝕜, (∀ j, ‖η j‖ = 1) ∧
        ∀ j : J, WithLp.toLp 2 (U.val.mulVec (frameCol Φ j)) = η j • frameCol Φ (σ j) := Iff.rfl

/-- Rank-one outer-product characterization of `IsLineAutomorphism` for matrices with nonzero
columns: `U * (φ_j φ_jᴴ) * Uᴴ = φ_{σ j} φ_{σ j}ᴴ` for every `j`. -/
theorem isLineAutomorphism_iff_outerProduct {Φ : Matrix I J 𝕜}
    (hne : ∀ j, frameCol Φ j ≠ 0) {U : Matrix.unitaryGroup I 𝕜} {σ : Equiv.Perm J} :
    IsLineAutomorphism Φ U σ ↔
      ∀ j : J,
        U.val * Matrix.vecMulVec (fun i ↦ Φ i j) (fun i ↦ star (Φ i j)) * U.valᴴ =
          Matrix.vecMulVec (fun i ↦ Φ i (σ j)) (fun i ↦ star (Φ i (σ j))) := by
  refine ⟨fun ⟨η, hη, hact⟩ j ↦ ?_, fun hout ↦ ?_⟩
  · have hvec : U.val.mulVec (fun i ↦ Φ i j) = fun i ↦ η j * Φ i (σ j) := funext fun i ↦ by
      simpa [frameCol_apply, Matrix.mulVec, dotProduct] using
        congrArg (fun v : EuclideanSpace 𝕜 I ↦ v i) (hact j)
    have hvec' : Matrix.vecMul (fun i ↦ star (Φ i j)) U.valᴴ =
        fun i ↦ star (η j) * star (Φ i (σ j)) := funext fun i ↦ by
      simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul', mul_comm] using
        congrArg star (congrFun hvec i)
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hvec, hvec']; ext i₁ i₂
    simp only [Matrix.vecMulVec_apply]
    linear_combination (Φ i₁ (σ j) * star (Φ i₂ (σ j))) * mul_star_self_one (hη j)
  · have hcol : ∀ j : J, ∃ c : 𝕜, ‖c‖ = 1 ∧
        WithLp.toLp 2 (U.val.mulVec (frameCol Φ j)) = c • frameCol Φ (σ j) := fun j ↦ by
      let u : EuclideanSpace 𝕜 I := WithLp.toLp 2 (U.val.mulVec (frameCol Φ j))
      let w : EuclideanSpace 𝕜 I := frameCol Φ (σ j)
      have hw_ne : w ≠ 0 := hne (σ j)
      have hvec_eq : Matrix.vecMulVec (fun i ↦ u i) (fun i ↦ star (u i)) =
          Matrix.vecMulVec (fun i ↦ w i) (fun i ↦ star (w i)) := by
        have h1 := hout j; rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] at h1
        have hstar : Matrix.vecMul (fun i ↦ star (Φ i j)) U.valᴴ = fun i ↦ star (u i) :=
          funext fun i ↦ by
            simp [u, Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul', mul_comm]
        rwa [hstar] at h1
      have huw : ∀ i : I, u i * ⟪u, w⟫_𝕜 = ((‖w‖ ^ 2 : ℝ) : 𝕜) * w i := fun i ↦ by
        have hsum := congrArg (fun M : Matrix I I 𝕜 ↦ ∑ k : I, M i k * w k) hvec_eq
        dsimp only at hsum
        rw [show ∑ k : I, Matrix.vecMulVec (fun r ↦ u r) (fun r ↦ star (u r)) i k * w k =
            u i * ⟪u, w⟫_𝕜 by
            simp only [Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply,
              ← RCLike.star_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
          show ∑ k : I, Matrix.vecMulVec (fun r ↦ w r) (fun r ↦ star (w r)) i k * w k =
            ((‖w‖ ^ 2 : ℝ) : 𝕜) * w i by
            rw [← show ⟪w, w⟫_𝕜 = ((‖w‖ ^ 2 : ℝ) : 𝕜) from by
              rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]]
            simp only [Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply,
              ← RCLike.star_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
          at hsum
        exact hsum
      have hnorm_w_ne : ((‖w‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
        exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hw_ne)).ne'
      have huw_ne : ⟪u, w⟫_𝕜 ≠ 0 := fun h0 ↦ hw_ne (PiLp.ext fun i ↦ by
        have hi := huw i; rw [h0, mul_zero] at hi
        exact (mul_eq_zero.mp hi.symm).resolve_left hnorm_w_ne)
      let c : 𝕜 := ((‖w‖ ^ 2 : ℝ) : 𝕜) * (⟪u, w⟫_𝕜)⁻¹
      have hu_eq : u = c • w := PiLp.ext fun i ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, c]
        apply mul_right_cancel₀ huw_ne; rw [huw i]; field_simp [huw_ne]
      have htr_v (v : EuclideanSpace 𝕜 I) :
          (Matrix.vecMulVec (fun i ↦ v i) (fun i ↦ star (v i))).trace =
            ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
          EuclideanSpace.norm_sq_eq, RCLike.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
      have hnorm_u : ‖u‖ = ‖w‖ := by
        have htr := congrArg Matrix.trace hvec_eq
        rw [htr_v u, htr_v w, RCLike.ofReal_inj] at htr
        exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg w)).mp htr
      have h1 : ‖u‖ = ‖c‖ * ‖w‖ := by rw [hu_eq, norm_smul]
      rw [hnorm_u] at h1
      exact ⟨c, (mul_right_cancel₀ (norm_ne_zero_iff.mpr hw_ne) (by linarith)).symm, hu_eq⟩
    choose η hη hact using hcol; exact ⟨η, hη, hact⟩

private lemma toLp_mulVec_mul (U V : Matrix.unitaryGroup I 𝕜) (v : EuclideanSpace 𝕜 I) :
    WithLp.toLp 2 ((U * V).val.mulVec v) =
      WithLp.toLp 2 (U.val.mulVec (WithLp.toLp 2 (V.val.mulVec v))) := by
  ext i; simp [Matrix.mulVec_mulVec]

private lemma toLp_inv_mulVec_mulVec (U : Matrix.unitaryGroup I 𝕜) (v : EuclideanSpace 𝕜 I) :
    WithLp.toLp 2 ((U⁻¹ : Matrix.unitaryGroup I 𝕜).val.mulVec
      (WithLp.toLp 2 (U.val.mulVec v))) = v := by
  ext i; have hU1 : (U⁻¹ : Matrix.unitaryGroup I 𝕜).val * U.val = 1 := by simp
  change ((U⁻¹ : Matrix.unitaryGroup I 𝕜).val *ᵥ (U.val *ᵥ v)) i = _
  rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]

/-- The vector symmetry group of `Φ`: permutations `σ : Equiv.Perm J` realized by some unitary
`U ∈ unitaryGroup I 𝕜` with `U * φ_j = φ_{σ j}`. -/
def vectorSymmetryGroup (Φ : Matrix I J 𝕜) : Subgroup (Equiv.Perm J) where
  carrier := {σ : Equiv.Perm J | ∃ U : Matrix.unitaryGroup I 𝕜, IsVectorAutomorphism Φ U σ}
  one_mem' := ⟨1, fun j ↦ by ext i; simp [Matrix.one_mulVec]⟩
  mul_mem' := fun ⟨U, hU⟩ ⟨V, hV⟩ ↦ ⟨U * V, fun j ↦ by rw [toLp_mulVec_mul, hV j, hU]; rfl⟩
  inv_mem' := by
    rintro σ ⟨U, hU⟩; refine ⟨U⁻¹, fun j ↦ ?_⟩
    have h1 := congrArg (fun v : EuclideanSpace 𝕜 I ↦
      WithLp.toLp 2 ((U⁻¹ : Matrix.unitaryGroup I 𝕜).val.mulVec v)) (hU (σ⁻¹ j))
    rw [toLp_inv_mulVec_mulVec, show σ (σ⁻¹ j) = j from Equiv.apply_symm_apply σ j] at h1
    exact h1.symm

theorem vectorSymmetryGroup_def (Φ : Matrix I J 𝕜) :
    (vectorSymmetryGroup Φ : Set (Equiv.Perm J)) =
      {σ : Equiv.Perm J | ∃ U : Matrix.unitaryGroup I 𝕜, IsVectorAutomorphism Φ U σ} := rfl

@[simp, grind =] theorem mem_vectorSymmetryGroup {Φ : Matrix I J 𝕜} {σ : Equiv.Perm J} :
    σ ∈ vectorSymmetryGroup Φ ↔
      ∃ U : Matrix.unitaryGroup I 𝕜, IsVectorAutomorphism Φ U σ := Iff.rfl

/-- The line symmetry group of `Φ`: permutations `σ : Equiv.Perm J` realized by some unitary
`U ∈ unitaryGroup I 𝕜` and unimodular phases `η` with `U * φ_j = η j • φ_{σ j}`. -/
def lineSymmetryGroup (Φ : Matrix I J 𝕜) : Subgroup (Equiv.Perm J) where
  carrier := {σ : Equiv.Perm J | ∃ U : Matrix.unitaryGroup I 𝕜, IsLineAutomorphism Φ U σ}
  one_mem' := ⟨1, fun _ ↦ 1, fun _ ↦ norm_one, fun j ↦ by ext i; simp [Matrix.one_mulVec]⟩
  mul_mem' := by
    rintro σ τ ⟨U, η₁, hη₁, hU⟩ ⟨V, η₂, hη₂, hV⟩
    refine ⟨U * V, fun j ↦ η₂ j * η₁ (τ j), fun j ↦ by simp [hη₁ (τ j), hη₂ j], fun j ↦ ?_⟩
    rw [toLp_mulVec_mul, hV j]
    have hsmul : WithLp.toLp 2 (U.val.mulVec (η₂ j • frameCol Φ (τ j))) =
        η₂ j • WithLp.toLp 2 (U.val.mulVec (frameCol Φ (τ j))) := by
            ext i; simp [Matrix.mulVec_smul]
    change WithLp.toLp 2 (U.val.mulVec (η₂ j • frameCol Φ (τ j))) = _
    rw [hsmul, hU (τ j), smul_smul]; rfl
  inv_mem' := by
    rintro σ ⟨U, η, hη, hU⟩
    refine ⟨U⁻¹, fun j ↦ star (η (σ⁻¹ j)), fun j ↦ by rw [norm_star, hη (σ⁻¹ j)], fun j ↦ ?_⟩
    have h1 := congrArg (fun v : EuclideanSpace 𝕜 I ↦
      WithLp.toLp 2 ((U⁻¹ : Matrix.unitaryGroup I 𝕜).val.mulVec v)) (hU (σ⁻¹ j))
    rw [toLp_inv_mulVec_mulVec] at h1
    have hsmul : WithLp.toLp 2 ((U⁻¹ : Matrix.unitaryGroup I 𝕜).val.mulVec
        (η (σ⁻¹ j) • frameCol Φ (σ (σ⁻¹ j)))) =
        η (σ⁻¹ j) • WithLp.toLp 2 ((U⁻¹ : Matrix.unitaryGroup I 𝕜).val.mulVec
          (frameCol Φ (σ (σ⁻¹ j)))) := by ext i; simp [Matrix.mulVec_smul]
    change _ = WithLp.toLp 2 ((U⁻¹ : Matrix.unitaryGroup I 𝕜).val.mulVec
      (η (σ⁻¹ j) • frameCol Φ (σ (σ⁻¹ j)))) at h1
    rw [hsmul, show σ (σ⁻¹ j) = j from Equiv.apply_symm_apply σ j] at h1
    have h2 := congrArg (star (η (σ⁻¹ j)) • ·) h1
    rw [smul_smul, star_mul_self_one (hη (σ⁻¹ j)), one_smul] at h2; exact h2.symm

theorem lineSymmetryGroup_def (Φ : Matrix I J 𝕜) :
    (lineSymmetryGroup Φ : Set (Equiv.Perm J)) =
      {σ : Equiv.Perm J | ∃ U : Matrix.unitaryGroup I 𝕜, IsLineAutomorphism Φ U σ} := rfl

@[simp, grind =] theorem mem_lineSymmetryGroup {Φ : Matrix I J 𝕜} {σ : Equiv.Perm J} :
    σ ∈ lineSymmetryGroup Φ ↔
      ∃ U : Matrix.unitaryGroup I 𝕜, IsLineAutomorphism Φ U σ := Iff.rfl

/-- Every vector symmetry is a line symmetry. -/
theorem vectorSymmetryGroup_le_lineSymmetryGroup (Φ : Matrix I J 𝕜) :
    vectorSymmetryGroup Φ ≤ lineSymmetryGroup Φ :=
  fun _ ⟨U, hU⟩ ↦ ⟨U, fun _ ↦ 1, fun _ ↦ norm_one, fun j ↦ by simpa using hU j⟩

/-- **Gram characterization of `vectorSymmetryGroup`**: `σ ∈ vectorSymmetryGroup Φ` iff `σ`
preserves all pairwise column inner products. -/
theorem mem_vectorSymmetryGroup_iff {Φ : Matrix I J 𝕜} {σ : Equiv.Perm J} :
    σ ∈ vectorSymmetryGroup Φ ↔
      ∀ j k : J,
        ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = ⟪frameCol Φ (σ j), frameCol Φ (σ k)⟫_𝕜 := by
  refine ⟨fun ⟨U, hU⟩ j k ↦ ?_, fun hinner ↦ ?_⟩
  · have hmat := isVectorAutomorphism_iff_mul_eq_submatrix.mp hU
    rw [inner_frameCol_eq_conjTranspose_mul, inner_frameCol_eq_conjTranspose_mul]
    have hgram : (U.val * Φ)ᴴ * (U.val * Φ) = Φᴴ * Φ := by
      calc (U.val * Φ)ᴴ * (U.val * Φ) = Φᴴ * (U.valᴴ * U.val) * Φ := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Φᴴ * Φ := by rw [unitary_conjT_mul U, Matrix.mul_one]
    calc (Φᴴ * Φ) j k = ((U.val * Φ)ᴴ * (U.val * Φ)) j k := by rw [hgram]
      _ = ((Φ.submatrix id σ)ᴴ * Φ.submatrix id σ) j k := by rw [hmat]
      _ = (Φᴴ * Φ) (σ j) (σ k) := by simp [Matrix.mul_apply]
  · have hgram : Φᴴ * Φ = (Φ.submatrix id σ)ᴴ * Φ.submatrix id σ := by
      ext j k; rw [← inner_frameCol_eq_conjTranspose_mul, hinner j k,
        inner_frameCol_eq_conjTranspose_mul]; simp [Matrix.mul_apply]
    obtain ⟨U, hU⟩ := exists_unitaryGroup_mul_eq_of_gram_eq hgram
    exact ⟨U, isVectorAutomorphism_iff_mul_eq_submatrix.mpr hU.symm⟩

/-- **Chien–Waldron theorem for ETFs**: for an ETF `Φ`, `σ ∈ lineSymmetryGroup Φ` iff `σ`
preserves all distinct triple products. -/
theorem IsETF.mem_lineSymmetryGroup_iff [Fintype J] {Φ : Matrix I J 𝕜}
    {A b a : ℝ} (hΦ : IsETF Φ A b a) {σ : Equiv.Perm J} :
    σ ∈ lineSymmetryGroup Φ ↔
      ∀ j k l : J, j ≠ k → k ≠ l → l ≠ j →
        tripleProduct Φ j k l = tripleProduct Φ (σ j) (σ k) (σ l) := by
  classical
  let Ψ : Matrix I J 𝕜 := Φ.submatrix id σ
  have hΨ_etf : IsETF Ψ A b a := by
    refine ⟨⟨hΦ.1.1, ?_⟩, ⟨hΦ.2.sq_norm_pos, hΦ.2.coherence_nonneg,
      fun j ↦ hΦ.2.norm_frameCol_sq (σ j),
      fun j k hjk ↦ hΦ.2.norm_inner_frameCol_of_ne (σ.injective.ne hjk)⟩⟩
    rw [← hΦ.1.2]; ext i₁ i₂
    simp only [Ψ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp σ fun j ↦ Φ i₁ j * star (Φ i₂ j)
  have hswitch : σ ∈ lineSymmetryGroup Φ ↔ IsSwitchingEquivalent Φ Ψ := by
    refine ⟨fun ⟨U, η, hη, hact⟩ ↦ ⟨U, star η, fun j ↦ by simp [hη j], Matrix.ext fun i j ↦ ?_⟩,
      fun ⟨U, η, hη, hmat⟩ ↦ ⟨U, star η, fun j ↦ by simp [hη j], fun j ↦ ?_⟩⟩
    · have hcol := congrArg (fun v : EuclideanSpace 𝕜 I ↦ v i)
        (frameCol_unitary_mul_diagonal U Φ (star η) j)
      rw [hact j] at hcol
      simp only [frameCol_apply, PiLp.smul_apply, smul_eq_mul, Pi.star_apply, ← mul_assoc,
        star_mul_self_one (hη j), one_mul] at hcol
      exact hcol.symm
    · have hcol : frameCol Φ (σ j) = η j • WithLp.toLp 2 (U.val.mulVec (frameCol Φ j)) := by
        rw [show frameCol Φ (σ j) = frameCol Ψ j from rfl, hmat, frameCol_unitary_mul_diagonal]
      have h1 := congrArg (star (η j) • ·) hcol
      rw [smul_smul, star_mul_self_one (hη j), one_smul] at h1; exact h1.symm
  rw [hswitch, hΦ.isSwitchingEquivalent_iff_tripleProduct_eq hΨ_etf]; rfl

/-- Naimark complements have identical vector symmetry groups. -/
theorem IsNaimarkComplement.vectorSymmetryGroup_eq {I₂ : Type*} [Fintype I₂] [DecidableEq I₂]
    [DecidableEq J] {Φ : Matrix I J 𝕜} {Ψ : Matrix I₂ J 𝕜} {A : ℝ}
    (hN : IsNaimarkComplement Φ Ψ A) :
    vectorSymmetryGroup Φ = vectorSymmetryGroup Ψ := by
  ext σ; rw [mem_vectorSymmetryGroup_iff, mem_vectorSymmetryGroup_iff]
  refine forall₂_congr fun j k ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_inj,
      hN.norm_frameCol_sq]
    constructor <;> intro h <;> linarith
  · rw [hN.inner_frameCol_of_ne hjk, hN.inner_frameCol_of_ne (σ.injective.ne hjk), neg_inj]

/-- Naimark complements of ETFs have identical line symmetry groups. -/
theorem IsNaimarkComplement.lineSymmetryGroup_eq {I₂ : Type*} [Fintype I₂] [DecidableEq I₂]
    [Fintype J] [DecidableEq J] {Φ : Matrix I J 𝕜} {Ψ : Matrix I₂ J 𝕜} {A b a : ℝ}
    (hΦ : IsETF Φ A b a) (hΨ : IsETF Ψ A (A - b) a) (hN : IsNaimarkComplement Φ Ψ A) :
    lineSymmetryGroup Φ = lineSymmetryGroup Ψ := by
  ext σ; rw [hΦ.mem_lineSymmetryGroup_iff, hΨ.mem_lineSymmetryGroup_iff]
  refine forall₃_congr fun j k l ↦ imp_congr_right fun hjk ↦ imp_congr_right fun hkl ↦
    imp_congr_right fun hlj ↦ ?_
  rw [hN.tripleProduct_eq_neg hjk hkl hlj,
    hN.tripleProduct_eq_neg (σ.injective.ne hjk) (σ.injective.ne hkl) (σ.injective.ne hlj),
    neg_inj]

/-- An orthogonal (`card J = card I`) ETF has full vector symmetry group `⊤`. -/
theorem IsETF.vectorSymmetryGroup_eq_top_of_card_eq [Fintype J] {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (hΦ : IsETF Φ A b a) (hcard : Fintype.card J = Fintype.card I) :
    vectorSymmetryGroup Φ = ⊤ := by
  rw [eq_top_iff]; intro σ _; rw [mem_vectorSymmetryGroup_iff]; intro j k
  by_cases hjk : j = k
  · subst hjk; simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hΦ.2.norm_frameCol_sq]
  · have hJ : 1 < Fintype.card J := Fintype.one_lt_card_iff.mpr ⟨j, k, hjk⟩
    have hI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    have ha : a = 0 := (hΦ.card_eq_card_iff_coherence_eq_zero hJ).mp hcard
    have h0 (u v : J) (huv : u ≠ v) : ⟪frameCol Φ u, frameCol Φ v⟫_𝕜 = 0 :=
      norm_eq_zero.mp (ha ▸ hΦ.2.norm_inner_frameCol_of_ne huv)
    rw [h0 j k hjk, h0 (σ j) (σ k) (σ.injective.ne hjk)]

/-- An orthogonal (`card J = card I`) ETF has full line symmetry group `⊤`. -/
theorem IsETF.lineSymmetryGroup_eq_top_of_card_eq [Fintype J] {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (hΦ : IsETF Φ A b a) (hcard : Fintype.card J = Fintype.card I) :
    lineSymmetryGroup Φ = ⊤ :=
  top_unique (hΦ.vectorSymmetryGroup_eq_top_of_card_eq hcard ▸
    vectorSymmetryGroup_le_lineSymmetryGroup Φ)

/-- A regular simplex ETF has full vector symmetry group `⊤`. -/
theorem IsRegularSimplexETF.vectorSymmetryGroup_eq_top [Fintype J] {Φ : Matrix I J 𝕜}
    {A b a : ℝ} (hΦ : IsRegularSimplexETF Φ A b a) : vectorSymmetryGroup Φ = ⊤ := by
  rw [eq_top_iff]; intro σ _; rw [mem_vectorSymmetryGroup_iff]; intro j k
  by_cases hjk : j = k
  · subst hjk
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hΦ.1.1.2.norm_frameCol_sq]
  · rw [hΦ.inner_frameCol_of_ne hjk, hΦ.inner_frameCol_of_ne (σ.injective.ne hjk)]

/-- Every simplex ETF on a nonempty ambient space has full line symmetry group `⊤`. -/
theorem IsSimplexETF.lineSymmetryGroup_eq_top [Nonempty I] [Fintype J]
    {Φ : Matrix I J 𝕜} {A b a : ℝ} (hΦ : IsSimplexETF Φ A b a) :
    lineSymmetryGroup Φ = ⊤ := by
  classical
  obtain ⟨η, hη, hreg⟩ := hΦ.exists_phase_isRegularSimplexETF
  let Φ' : Matrix I J 𝕜 := Matrix.of fun i j ↦ Φ i j * η j
  have hreg' : IsRegularSimplexETF Φ' A b a := hreg
  have hsw : IsSwitchingEquivalent Φ Φ' := ⟨1, η, hη, by ext i j; simp [Φ', Matrix.mul_diagonal]⟩
  rw [eq_top_iff]; intro σ _; rw [hΦ.isETF.mem_lineSymmetryGroup_iff]; intro j k l hjk hkl hlj
  rw [hsw.tripleProduct_eq j k l, hsw.tripleProduct_eq (σ j) (σ k) (σ l)]
  simp only [tripleProduct, hreg'.inner_frameCol_of_ne hjk, hreg'.inner_frameCol_of_ne hkl,
    hreg'.inner_frameCol_of_ne hlj, hreg'.inner_frameCol_of_ne (σ.injective.ne hjk),
    hreg'.inner_frameCol_of_ne (σ.injective.ne hkl),
    hreg'.inner_frameCol_of_ne (σ.injective.ne hlj)]

end SymmetryGroups

/-! ### Transitivity and `3`-homogeneity rigidity -/

section TransitivityRigidity

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype J]

private lemma card_eq_succ_and_neg_of_const_offDiag_inner {Φ : Matrix I J 𝕜} {A b a c : ℝ}
    (hΦ : IsETF Φ A b a) (hI : 1 < Fintype.card I) (ha : 0 < a) (hc : |c| = a)
    (hoff : ∀ j k : J, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = (c : 𝕜)) :
    c = -a ∧ Fintype.card J = Fintype.card I + 1 := by
  classical
  have hIn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJ : 1 < Fintype.card J := lt_of_lt_of_le hI hΦ.card_le_card
  have hcard_gt : Fintype.card I < Fintype.card J := lt_of_le_of_ne hΦ.card_le_card fun hEq ↦
    ha.ne' ((hΦ.card_eq_card_iff_coherence_eq_zero hJ).mp hEq.symm)
  have hsq := hΦ.coherence_sq_eq hJ
  have hd1 : (1 : ℝ) < Fintype.card I := by exact_mod_cast hI
  have hn1 : (0 : ℝ) < (Fintype.card J : ℝ) - 1 := by
    linarith [show (1 : ℝ) < Fintype.card J by exact_mod_cast hJ]
  have hab : a < b := by
    have hlt_nat : (Fintype.card J : ℝ) - Fintype.card I <
        (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) := by
      have h1 : (1 : ℝ) ≤ Fintype.card J - Fintype.card I := by
        linarith [show (Fintype.card I : ℝ) + 1 ≤ Fintype.card J by exact_mod_cast hcard_gt]
      nlinarith [show (2 : ℝ) ≤ Fintype.card I by exact_mod_cast hI]
    have hlt : a ^ 2 < b ^ 2 := by
      rw [hsq, div_lt_iff₀ (by nlinarith)]
      exact mul_lt_mul_of_pos_left hlt_nat (pow_pos hΦ.2.sq_norm_pos 2)
    nlinarith [hΦ.2.coherence_nonneg, hΦ.2.sq_norm_pos]
  have hnotli : ¬ LinearIndependent 𝕜 (frameCol Φ) := fun hli ↦
    not_lt_of_ge hli.fintype_card_le_finrank (by rw [finrank_euclideanSpace]; exact hcard_gt)
  rw [Fintype.linearIndependent_iff] at hnotli; push Not at hnotli
  obtain ⟨v, hv_sum, j₀, hj₀⟩ := hnotli
  have hv_ker : (Φᴴ * Φ) *ᵥ v = 0 := by
    ext j; change ∑ k : J, (Φᴴ * Φ) j k * v k = 0
    rw [show ∑ k : J, (Φᴴ * Φ) j k * v k = ⟪frameCol Φ j, ∑ k : J, v k • frameCol Φ k⟫_𝕜 by
      rw [inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← inner_frameCol_eq_conjTranspose_mul, inner_smul_right, mul_comm],
      hv_sum, inner_zero_right]
  have hv_eq (j : J) : ((b - c : ℝ) : 𝕜) * v j + (c : 𝕜) * (∑ k : J, v k) = 0 := by
    have hj := congrFun hv_ker j; change ∑ k : J, (Φᴴ * Φ) j k * v k = 0 at hj
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      show (Φᴴ * Φ) j j = (b : 𝕜) by
        rw [← inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
          ← RCLike.ofReal_pow, hΦ.2.norm_frameCol_sq j],
      show ∑ k ∈ Finset.univ.erase j, (Φᴴ * Φ) j k * v k =
        (c : 𝕜) * ∑ k ∈ Finset.univ.erase j, v k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
          rw [← inner_frameCol_eq_conjTranspose_mul, hoff j k (Finset.ne_of_mem_erase hk).symm]]
      at hj
    rw [show ((b - c : ℝ) : 𝕜) * v j + (c : 𝕜) * (∑ k : J, v k) =
      (b : 𝕜) * v j + (c : 𝕜) * ∑ k ∈ Finset.univ.erase j, v k by
      rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ j)]; push_cast; ring, hj]
  have hbc_ne : ((b - c : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast (show 0 < b - c by linarith [le_of_abs_le hc.le]).ne'
  have hv_const (j : J) : v j = v j₀ := sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination hv_eq j - hv_eq j₀ : ((b - c : ℝ) : 𝕜) * (v j - v j₀) = 0)).resolve_left
    hbc_ne)
  have hsum_v : ∑ k : J, v k = (Fintype.card J : 𝕜) * v j₀ := by
    rw [Finset.sum_congr rfl fun k _ ↦ hv_const k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have heig0 : b + ((Fintype.card J : ℝ) - 1) * c = 0 := by
    have h0 := hv_eq j₀; rw [hsum_v] at h0
    have hcoeff : ((b - c + (Fintype.card J : ℝ) * c : ℝ) : 𝕜) * v j₀ = 0 := by
      rw [show ((b - c + (Fintype.card J : ℝ) * c : ℝ) : 𝕜) * v j₀ =
        ((b - c : ℝ) : 𝕜) * v j₀ + (c : 𝕜) * ((Fintype.card J : 𝕜) * v j₀) by push_cast; ring, h0]
    have hcoeff0 : b - c + (Fintype.card J : ℝ) * c = 0 :=
      (RCLike.ofReal_inj (K := 𝕜)).mp (by simpa using (mul_eq_zero.mp hcoeff).resolve_right hj₀)
    linarith
  have hc_neg : c = -a := (abs_eq ha.le).mp hc |>.resolve_left fun h ↦ by
    subst h; nlinarith [hΦ.2.sq_norm_pos]
  refine ⟨hc_neg, ?_⟩
  rw [hc_neg] at heig0
  have hba : b = ((Fintype.card J : ℝ) - 1) * a := by linarith
  rw [hba] at hsq
  have hmul :=
    (eq_div_iff (by nlinarith : (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) ≠ 0)).mp hsq
  have hred : (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) =
      ((Fintype.card J : ℝ) - 1) ^ 2 * ((Fintype.card J : ℝ) - Fintype.card I) :=
    mul_left_cancel₀ (pow_pos ha 2).ne' (by linarith)
  have hred2 : (Fintype.card I : ℝ) =
      ((Fintype.card J : ℝ) - 1) * ((Fintype.card J : ℝ) - Fintype.card I) :=
    mul_right_cancel₀ hn1.ne' (by linarith)
  have hdiff_eq : (Fintype.card J : ℝ) - Fintype.card I = 1 := by
    by_contra hne
    have hnat : Fintype.card I + 2 ≤ Fintype.card J := by
      by_contra hlt; have h1 : Fintype.card J = Fintype.card I + 1 := by omega
      have h2 : (Fintype.card J : ℝ) = Fintype.card I + 1 := by exact_mod_cast h1
      exact hne (by linarith)
    have : (Fintype.card I : ℝ) + 2 ≤ Fintype.card J := by exact_mod_cast hnat
    nlinarith
  exact_mod_cast (show (Fintype.card J : ℝ) = (Fintype.card I : ℝ) + 1 by linarith)

private lemma switch_row_eq_coherence [DecidableEq J] {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (hΦ : IsETF Φ A b a) (ha_pos : 0 < a) (j₀ : J) :
    ∃ Ψ : Matrix I J 𝕜, IsSwitchingEquivalent Φ Ψ ∧ IsETF Ψ A b a ∧
      (∀ k : J, k ≠ j₀ → ⟪frameCol Ψ j₀, frameCol Ψ k⟫_𝕜 = (a : 𝕜)) ∧
      (∀ k : J, k ≠ j₀ → ⟪frameCol Ψ k, frameCol Ψ j₀⟫_𝕜 = (a : 𝕜)) := by
  let η : J → 𝕜 := fun j ↦
    if j = j₀ then 1 else (a : 𝕜) * (⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜)⁻¹
  have hη_norm (j : J) : ‖η j‖ = 1 := by
    by_cases hj : j = j₀
    · simp [η, hj]
    · simp only [η, hj, ↓reduceIte, norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos ha_pos, hΦ.2.norm_inner_frameCol_of_ne (Ne.symm hj)]
      exact mul_inv_cancel₀ ha_pos.ne'
  let Ψ : Matrix I J 𝕜 := Φ * Matrix.diagonal η
  have hsw : IsSwitchingEquivalent Φ Ψ := ⟨1, η, hη_norm, by simp [Ψ]⟩
  have hj₀ (k : J) (hk : k ≠ j₀) : ⟪frameCol Ψ j₀, frameCol Ψ k⟫_𝕜 = (a : 𝕜) := by
    have h := inner_frameCol_unitary_mul_diagonal (1 : Matrix.unitaryGroup I 𝕜) Φ η j₀ k
    have hne : ⟪frameCol Φ j₀, frameCol Φ k⟫_𝕜 ≠ 0 := fun h0 ↦ by
      have := hΦ.2.norm_inner_frameCol_of_ne (Ne.symm hk)
      rw [h0, norm_zero] at this; exact ha_pos.ne this
    simp only [Ψ, OneMemClass.coe_one, Matrix.one_mul, η, ↓reduceIte, star_one, one_mul, hk]
      at h ⊢
    rw [h]; field_simp [hne]
  exact ⟨Ψ, hsw, hsw.isETF hΦ, hj₀, fun k hk ↦ by
    rw [← inner_conj_symm, hj₀ k hk, RCLike.conj_ofReal]⟩

private lemma isSimplexETF_of_const_real_tripleProduct {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (hΦ : IsETF Φ A b a) (hI : 1 < Fintype.card I) (ha_pos : 0 < a) {t : 𝕜}
    (ht_real : star t = t) (hnorm_t : ‖t‖ = a ^ 3)
    (htp_const : ∀ j k l : J, j ≠ k → k ≠ l → l ≠ j → tripleProduct Φ j k l = t) :
    IsSimplexETF Φ A b a := by
  classical
  have hIn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJ : 1 < Fintype.card J := lt_of_lt_of_le hI hΦ.card_le_card
  obtain ⟨j₀, _, _⟩ := Fintype.one_lt_card_iff.mp hJ
  obtain ⟨Ψ, hsw, hΨ, hΨ_j₀, hΨ_j₀'⟩ := switch_row_eq_coherence hΦ ha_pos j₀
  let c : ℝ := RCLike.re t / a ^ 2
  have ht_ofReal : t = ((RCLike.re t : ℝ) : 𝕜) :=
    (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using ht_real)).symm
  have hc_abs : |c| = a := by
    have hre : |RCLike.re t| = a ^ 3 := by rwa [ht_ofReal, RCLike.norm_ofReal] at hnorm_t
    simp only [c, abs_div, hre, abs_of_pos (pow_pos ha_pos 2)]; field_simp [ha_pos.ne']
  have hΨ_off {j k : J} (hj : j ≠ j₀) (hk : k ≠ j₀) (hjk : j ≠ k) :
      ⟪frameCol Ψ j, frameCol Ψ k⟫_𝕜 = (c : 𝕜) := by
    have htp := (hsw.tripleProduct_eq j₀ j k).symm.trans (htp_const j₀ j k (Ne.symm hj) hjk hk)
    simp only [tripleProduct, hΨ_j₀ j hj, hΨ_j₀' k hk] at htp
    have ha_ne : (a : 𝕜) ≠ 0 := by exact_mod_cast ha_pos.ne'
    apply mul_left_cancel₀ (pow_ne_zero 2 ha_ne)
    rw [show (a : 𝕜) ^ 2 * ⟪frameCol Ψ j, frameCol Ψ k⟫_𝕜 = ((RCLike.re t : ℝ) : 𝕜) by
      rw [← ht_ofReal, ← htp]; ring]
    simp only [c, RCLike.ofReal_div, RCLike.ofReal_pow]; field_simp [ha_ne]
  rcases (abs_eq ha_pos.le).mp hc_abs with hc_pos | hc_neg
  · have hoff_all : ∀ j k : J, j ≠ k → ⟪frameCol Ψ j, frameCol Ψ k⟫_𝕜 = (a : 𝕜) := fun j k hjk ↦ by
      by_cases hj : j = j₀
      · subst hj; exact hΨ_j₀ k (Ne.symm hjk)
      · by_cases hk : k = j₀
        · subst hk; exact hΨ_j₀' j hj
        · rw [hΨ_off hj hk hjk, hc_pos]
    linarith [(card_eq_succ_and_neg_of_const_offDiag_inner hΨ hI ha_pos
      (abs_of_pos ha_pos) hoff_all).1]
  · let ξ : J → 𝕜 := fun j ↦ if j = j₀ then -1 else 1
    have hξ_norm (j : J) : ‖ξ j‖ = 1 := by by_cases hj : j = j₀ <;> simp [ξ, hj]
    let Ψ' : Matrix I J 𝕜 := Ψ * Matrix.diagonal ξ
    have hΨ' : IsETF Ψ' A b a := IsSwitchingEquivalent.isETF ⟨1, ξ, hξ_norm, by simp [Ψ']⟩ hΨ
    have hoff_all : ∀ j k : J, j ≠ k → ⟪frameCol Ψ' j, frameCol Ψ' k⟫_𝕜 = ((-a : ℝ) : 𝕜) := by
      intro j k hjk
      have h := inner_frameCol_unitary_mul_diagonal (1 : Matrix.unitaryGroup I 𝕜) Ψ ξ j k
      simp only [OneMemClass.coe_one, Matrix.one_mul] at h
      change ⟪frameCol Ψ' j, frameCol Ψ' k⟫_𝕜 = _; rw [h]
      by_cases hj : j = j₀
      · subst hj; simp [ξ, Ne.symm hjk, hΨ_j₀ k (Ne.symm hjk)]
      · by_cases hk : k = j₀
        · subst hk; simp [ξ, hj, hΨ_j₀' j hj]
        · simp [ξ, hj, hk, hΨ_off hj hk hjk, hc_neg]
    exact ⟨hΦ, (card_eq_succ_and_neg_of_const_offDiag_inner hΨ' hI ha_pos
      (by rw [abs_neg, abs_of_pos ha_pos]) hoff_all).2⟩

/-- **2-transitive vector symmetry rigidity**: if `vectorSymmetryGroup Φ` acts `2`-transitively on
`J` for an ETF `Φ` with `1 < Fintype.card I`, then `Φ` is orthogonal (`card J = card I`) or a
`RegularSimplexETF`. -/
theorem IsETF.card_eq_or_isRegularSimplexETF_of_two_pretransitive {Φ : Matrix I J 𝕜}
    {A b a : ℝ} (hΦ : IsETF Φ A b a) (hI : 1 < Fintype.card I)
    [h2 : MulAction.IsMultiplyPretransitive (vectorSymmetryGroup Φ) J 2] :
    Fintype.card J = Fintype.card I ∨ IsRegularSimplexETF Φ A b a := by
  have hIn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJ : 1 < Fintype.card J := lt_of_lt_of_le hI hΦ.card_le_card
  by_cases ha : a = 0
  · exact Or.inl ((hΦ.card_eq_card_iff_coherence_eq_zero hJ).mpr ha)
  · right; have ha_pos : 0 < a := lt_of_le_of_ne hΦ.2.coherence_nonneg (Ne.symm ha)
    obtain ⟨j₀, k₀, hjk₀⟩ := Fintype.one_lt_card_iff.mp hJ
    have hpair : ∀ j k : J, j ≠ k →
        ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = ⟪frameCol Φ j₀, frameCol Φ k₀⟫_𝕜 := fun j k hjk ↦ by
      have h2' := (MulAction.isMultiplyPretransitive_iff (G := vectorSymmetryGroup Φ) (α := J)
        (n := 2)).mp h2
      obtain ⟨⟨σ, hσ⟩, hσxy⟩ := h2'
        ⟨![j, k], fun p q hpq ↦ by fin_cases p <;> fin_cases q <;> simp_all⟩
        ⟨![j₀, k₀], fun p q hpq ↦ by fin_cases p <;> fin_cases q <;> simp_all⟩
      have h0 : σ j = j₀ := congrArg (fun f : Fin 2 ↪ J ↦ f 0) hσxy
      have h1 : σ k = k₀ := congrArg (fun f : Fin 2 ↪ J ↦ f 1) hσxy
      rw [mem_vectorSymmetryGroup_iff.mp hσ j k, h0, h1]
    let z : 𝕜 := ⟪frameCol Φ j₀, frameCol Φ k₀⟫_𝕜
    have hz_eq : z = ((RCLike.re z : ℝ) : 𝕜) :=
      (RCLike.conj_eq_iff_re.mp (by rw [inner_conj_symm]; exact hpair k₀ j₀ hjk₀.symm)).symm
    have hre_abs : |RCLike.re z| = a := by
      have hnorm : ‖z‖ = a := hΦ.2.norm_inner_frameCol_of_ne hjk₀
      rwa [hz_eq, RCLike.norm_ofReal] at hnorm
    have hoff : ∀ j k : J, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = ((RCLike.re z : ℝ) : 𝕜) :=
      fun j k hjk ↦ (hpair j k hjk).trans hz_eq
    obtain ⟨hneg, hsucc⟩ := card_eq_succ_and_neg_of_const_offDiag_inner hΦ hI ha_pos hre_abs hoff
    exact ⟨⟨hΦ, hsucc⟩, fun j k hjk ↦ by rw [hoff j k hjk, hneg, RCLike.ofReal_neg]⟩

/-- **3-transitive line symmetry rigidity**: if `lineSymmetryGroup Φ` acts `3`-transitively on
`J` for an ETF `Φ` with `1 < Fintype.card I`, then `Φ` is orthogonal (`card J = card I`) or a
`SimplexETF`. -/
theorem IsETF.card_eq_or_isSimplexETF_of_three_pretransitive {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (hΦ : IsETF Φ A b a) (hI : 1 < Fintype.card I)
    [h3 : MulAction.IsMultiplyPretransitive (lineSymmetryGroup Φ) J 3] :
    Fintype.card J = Fintype.card I ∨ IsSimplexETF Φ A b a := by
  classical
  have hIn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJ : 1 < Fintype.card J := lt_of_lt_of_le hI hΦ.card_le_card
  by_cases ha : a = 0
  · exact Or.inl ((hΦ.card_eq_card_iff_coherence_eq_zero hJ).mpr ha)
  · right; have ha_pos : 0 < a := lt_of_le_of_ne hΦ.2.coherence_nonneg (Ne.symm ha)
    have hcard_gt : Fintype.card I < Fintype.card J := lt_of_le_of_ne hΦ.card_le_card fun hEq ↦
      ha ((hΦ.card_eq_card_iff_coherence_eq_zero hJ).mp hEq.symm)
    obtain ⟨j₀, k₀, hjk₀⟩ := Fintype.one_lt_card_iff.mp hJ
    obtain ⟨l₀, -, hl₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({j₀, k₀} : Finset J).card < (Finset.univ : Finset J).card by
        rw [Finset.card_pair hjk₀, Finset.card_univ]; omega)
    have hkl₀ : k₀ ≠ l₀ := fun h ↦ hl₀ (by simp [h])
    have hlj₀ : l₀ ≠ j₀ := fun h ↦ hl₀ (by simp [h])
    let t : 𝕜 := tripleProduct Φ j₀ k₀ l₀
    have htp_const : ∀ j k l : J, j ≠ k → k ≠ l → l ≠ j → tripleProduct Φ j k l = t := by
      intro j k l hjk hkl hlj
      have h3' := (MulAction.isMultiplyPretransitive_iff (G := lineSymmetryGroup Φ) (α := J)
        (n := 3)).mp h3
      have hinj (u v w : J) (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
          Function.Injective ![u, v, w] := fun p q hpq ↦ by
        fin_cases p <;> fin_cases q <;>
          (first | rfl | exact (huv hpq).elim | exact (huv hpq.symm).elim |
            exact (hvw hpq).elim | exact (hvw hpq.symm).elim |
            exact (hwu hpq).elim | exact (hwu hpq.symm).elim)
      obtain ⟨⟨σ, hσ⟩, hσxy⟩ := h3' ⟨![j, k, l], hinj j k l hjk hkl hlj⟩
        ⟨![j₀, k₀, l₀], hinj j₀ k₀ l₀ hjk₀ hkl₀ hlj₀⟩
      have h0 : σ j = j₀ := congrArg (fun f : Fin 3 ↪ J ↦ f 0) hσxy
      have h1 : σ k = k₀ := congrArg (fun f : Fin 3 ↪ J ↦ f 1) hσxy
      have h2 : σ l = l₀ := congrArg (fun f : Fin 3 ↪ J ↦ f 2) hσxy
      rw [(hΦ.mem_lineSymmetryGroup_iff.mp hσ) j k l hjk hkl hlj, h0, h1, h2]
    have ht_real : star t = t := by
      rw [star_tripleProduct]; exact htp_const j₀ l₀ k₀ hlj₀.symm hkl₀.symm hjk₀.symm
    have hnorm_t : ‖t‖ = a ^ 3 := by
      simp only [t, tripleProduct, norm_mul, hΦ.2.norm_inner_frameCol_of_ne hjk₀,
        hΦ.2.norm_inner_frameCol_of_ne hkl₀, hΦ.2.norm_inner_frameCol_of_ne hlj₀]; ring
    exact isSimplexETF_of_const_real_tripleProduct hΦ hI ha_pos ht_real hnorm_t htp_const

private lemma exists_directed_triangle_of_regular_tournament {K : Type*} [Fintype K]
    [DecidableEq K] (S : Matrix K K ℝ) (hK : 2 < Fintype.card K)
    (hskew : ∀ x y, S y x = -S x y) (hoff : ∀ x y, x ≠ y → S x y = 1 ∨ S x y = -1)
    (hrow : ∀ x, ∑ y ∈ Finset.univ.erase x, S x y = 0) :
    ∃ x y z : K, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ S x y = 1 ∧ S y z = 1 ∧ S z x = 1 := by
  have hdiag : ∀ x, S x x = 0 := fun x ↦ by linarith [hskew x x]
  have hout_pos : ∀ x : K, ∃ y : K, x ≠ y ∧ S x y = 1 := fun x ↦ by
    by_contra hnone; push Not at hnone; have hsum := hrow x
    rw [Finset.sum_congr rfl fun y hy ↦ (hoff x y (Finset.ne_of_mem_erase hy).symm).resolve_left
      (hnone y (Finset.ne_of_mem_erase hy).symm), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul] at hsum
    have : (0 : ℝ) < (Fintype.card K - 1 : ℕ) := by
      exact_mod_cast (by omega : 0 < Fintype.card K - 1)
    linarith
  by_contra hnotri; push Not at hnotri
  have htrans : ∀ x y z : K, S x y = 1 → S y z = 1 → S x z = 1 := fun x y z hxy hyz ↦ by
    have hxy_ne : x ≠ y := fun h ↦ by subst h; linarith [hdiag x]
    have hyz_ne : y ≠ z := fun h ↦ by subst h; linarith [hdiag y]
    have hxz_ne : x ≠ z := fun h ↦ by subst h; linarith [hskew x y]
    exact (hoff x z hxz_ne).resolve_right fun hm1 ↦
      hnotri x y z hxy_ne hyz_ne hxz_ne.symm hxy hyz (by linarith [hskew x z])
  have hexists_sink : ∀ (T : Finset K), T.Nonempty → ∃ m ∈ T, ∀ y ∈ T, y ≠ m → S y m = 1 := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun h ↦ (Finset.not_nonempty_empty h).elim
    | @insert a s has ih =>
      intro _; rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨a, Finset.mem_singleton_self a,
          fun y hy hya ↦ (hya (Finset.mem_singleton.mp hy)).elim⟩
      · obtain ⟨m, hm, hm_sink⟩ := ih hs; have ham : a ≠ m := fun h ↦ has (h ▸ hm)
        rcases hoff a m ham with h1 | hm1
        · exact ⟨m, Finset.mem_insert_of_mem hm, fun y hy hym ↦
            (Finset.mem_insert.mp hy).elim (· ▸ h1) fun hys ↦ hm_sink y hys hym⟩
        · have hma : S m a = 1 := by linarith [hskew a m]
          refine ⟨a, Finset.mem_insert_self a s, fun y hy hya ↦
            (Finset.mem_insert.mp hy).elim (fun h ↦ (hya h).elim) fun hys ↦ ?_⟩
          by_cases hym : y = m
          · exact hym ▸ hma
          · exact htrans y m a (hm_sink y hys hym) hma
  obtain ⟨m, -, hm_sink⟩ := hexists_sink Finset.univ
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
  obtain ⟨y, hmy, hSmy⟩ := hout_pos m
  linarith [hm_sink y (Finset.mem_univ y) hmy.symm, hskew m y]

/-- **`3`-homogeneous ETF trichotomy** (under standard Lean axioms): if `Φ` is an `(A, b, a)`-ETF
with
`1 < Fintype.card I`, `3 < Fintype.card J`, and `lineSymmetryGroup Φ` acts transitively on
`3`-element subsets of `J`, then either `card J = card I`, `IsSimplexETF Φ A b a`, or
`card J = 2 * card I` and `Φ` switches to an ETF with purely imaginary off-diagonal inner
products. -/
theorem IsETF.three_homogeneous_trichotomy [DecidableEq J] {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (hΦ : IsETF Φ A b a) (hI : 1 < Fintype.card I) (hJ3 : 3 < Fintype.card J)
    (h3hom : ∀ s t : Finset J, s.card = 3 → t.card = 3 →
      ∃ σ ∈ lineSymmetryGroup Φ, s.image σ = t) :
    Fintype.card J = Fintype.card I ∨
    IsSimplexETF Φ A b a ∨
    (Fintype.card J = 2 * Fintype.card I ∧
      ∃ Ψ : Matrix I J 𝕜, IsSwitchingEquivalent Φ Ψ ∧
        ∀ j k : J, j ≠ k → RCLike.re ⟪frameCol Ψ j, frameCol Ψ k⟫_𝕜 = 0) := by
  have hIn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJ1 : 1 < Fintype.card J := by omega
  by_cases ha : a = 0
  · exact Or.inl ((hΦ.card_eq_card_iff_coherence_eq_zero hJ1).mpr ha)
  have ha_pos : 0 < a := lt_of_le_of_ne hΦ.2.coherence_nonneg (Ne.symm ha)
  obtain ⟨j₀, k₀, hjk₀⟩ := Fintype.one_lt_card_iff.mp hJ1
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({j₀, k₀} : Finset J).card < (Finset.univ : Finset J).card by
      rw [Finset.card_pair hjk₀, Finset.card_univ]; omega)
  have hkl₀ : k₀ ≠ l₀ := fun h ↦ hl₀ (by simp [h])
  have hlj₀ : l₀ ≠ j₀ := fun h ↦ hl₀ (by simp [h])
  let t : 𝕜 := tripleProduct Φ j₀ k₀ l₀
  have htp_pair : ∀ j k l : J, j ≠ k → k ≠ l → l ≠ j →
      tripleProduct Φ j k l = t ∨ tripleProduct Φ j k l = star t := by
    intro j k l hjk hkl hlj
    obtain ⟨σ, hσ, hσimg⟩ := h3hom {j, k, l} {j₀, k₀, l₀}
      (by rw [Finset.card_insert_of_notMem (by simp [hjk, hlj.symm]), Finset.card_pair hkl])
      (by rw [Finset.card_insert_of_notMem (by simp [hjk₀, hlj₀.symm]), Finset.card_pair hkl₀])
    rw [(hΦ.mem_lineSymmetryGroup_iff.mp hσ) j k l hjk hkl hlj]
    have hmem (x : J) (hx : x ∈ ({j, k, l} : Finset J)) : σ x ∈ ({j₀, k₀, l₀} : Finset J) :=
      hσimg ▸ Finset.mem_image_of_mem σ hx
    have h1 := hmem j (by simp); have h2 := hmem k (by simp); have h3 := hmem l (by simp)
    have h12 := σ.injective.ne hjk; have h23 := σ.injective.ne hkl; have h31 := σ.injective.ne hlj
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      rcases h3 with h3 | h3 | h3 <;> simp only [h1, h2, h3] at h12 h23 h31 ⊢
    all_goals try exact (h12 rfl).elim
    all_goals try exact (h23 rfl).elim
    all_goals try exact (h31 rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (star_tripleProduct Φ j₀ k₀ l₀).symm
    · exact Or.inr (by rw [star_tripleProduct, tripleProduct_cyclic])
    · exact Or.inl (tripleProduct_cyclic Φ j₀ k₀ l₀).symm
    · exact Or.inl (by rw [tripleProduct_cyclic Φ l₀ j₀ k₀])
    · exact Or.inr (by rw [star_tripleProduct, tripleProduct_cyclic Φ j₀ l₀ k₀])
  by_cases htreal : star t = t
  · right; left
    have hnorm_t : ‖t‖ = a ^ 3 := by
      simp only [t, tripleProduct, norm_mul, hΦ.2.norm_inner_frameCol_of_ne hjk₀,
        hΦ.2.norm_inner_frameCol_of_ne hkl₀, hΦ.2.norm_inner_frameCol_of_ne hlj₀]; ring
    exact isSimplexETF_of_const_real_tripleProduct hΦ hI ha_pos htreal hnorm_t
      fun j k l hjk hkl hlj ↦ by simpa [htreal] using htp_pair j k l hjk hkl hlj
  · right; right
    obtain ⟨Ψ, hsw, hΨ, hΨ_j₀, hΨ_j₀'⟩ := switch_row_eq_coherence hΦ ha_pos j₀
    let z : 𝕜 := t / ((a : 𝕜) ^ 2)
    have ha_ne : (a : 𝕜) ≠ 0 := by exact_mod_cast ha_pos.ne'
    have hz_ne_star : star z ≠ z := fun h ↦ htreal (by
      have h1 : star t / ((a : 𝕜) ^ 2) = t / ((a : 𝕜) ^ 2) := by
        simpa [z, RCLike.star_def, map_div₀, map_pow, RCLike.conj_ofReal] using h
      have h2 := congrArg (· * ((a : 𝕜) ^ 2)) h1
      simpa [div_mul_cancel₀ _ (pow_ne_zero 2 ha_ne)] using h2)
    have him_z_ne : RCLike.im z ≠ 0 := fun h0 ↦ hz_ne_star (by
      rw [RCLike.star_def, RCLike.conj_eq_iff_im]; exact h0)
    have hI_ne : (RCLike.I : 𝕜) ≠ 0 := fun h0 ↦ hz_ne_star (by
      have hdecomp := RCLike.re_add_im z; rw [h0, mul_zero, add_zero] at hdecomp
      rw [← hdecomp, RCLike.star_def, RCLike.conj_ofReal])
    have hΨ_z : ∀ k l : J, k ≠ j₀ → l ≠ j₀ → k ≠ l →
        ⟪frameCol Ψ k, frameCol Ψ l⟫_𝕜 = z ∨ ⟪frameCol Ψ k, frameCol Ψ l⟫_𝕜 = star z := by
      intro k l hk hl hkl
      have hmul : (a : 𝕜) ^ 2 * ⟪frameCol Ψ k, frameCol Ψ l⟫_𝕜 = tripleProduct Φ j₀ k l := by
        rw [hsw.tripleProduct_eq j₀ k l]; simp only [tripleProduct, hΨ_j₀ k hk, hΨ_j₀' l hl]; ring
      rcases htp_pair j₀ k l (Ne.symm hk) hkl hl with h1 | h2
      · left; apply mul_left_cancel₀ (pow_ne_zero 2 ha_ne)
        rw [hmul, h1]; simp only [z]; field_simp [ha_ne]
      · right; apply mul_left_cancel₀ (pow_ne_zero 2 ha_ne)
        rw [hmul, h2]
        simp only [z, RCLike.star_def, map_div₀, map_pow, RCLike.conj_ofReal]; field_simp [ha_ne]
    let K := {k : J // k ≠ j₀}
    let S : Matrix K K ℝ := Matrix.of fun x y ↦
      RCLike.im ⟪frameCol Ψ x.val, frameCol Ψ y.val⟫_𝕜 / RCLike.im z
    have hS_skew : ∀ x y : K, S y x = -S x y := fun x y ↦ by
      simp only [S, Matrix.of_apply, ← inner_conj_symm (frameCol Ψ x.val) (frameCol Ψ y.val),
        RCLike.conj_im, neg_div, neg_neg]
    have hS_off : ∀ x y : K, x ≠ y → S x y = 1 ∨ S x y = -1 := fun x y hxy ↦ by
      rcases hΨ_z x.val y.val x.property y.property (fun h ↦ hxy (Subtype.ext h)) with h1 | h2
      · exact Or.inl (by simp [S, h1, div_self him_z_ne])
      · exact Or.inr (by simp [S, h2, RCLike.star_def, RCLike.conj_im, neg_div, div_self him_z_ne])
    have hS_re : ∀ x y : K, x ≠ y →
        RCLike.re ⟪frameCol Ψ x.val, frameCol Ψ y.val⟫_𝕜 = RCLike.re z := fun x y hxy ↦ by
      rcases hΨ_z x.val y.val x.property y.property (fun h ↦ hxy (Subtype.ext h)) with h1 | h2
      · rw [h1]
      · rw [h2, RCLike.star_def, RCLike.conj_re]
    have hKcard_eq : Fintype.card K = Fintype.card J - 1 := by
      simp [K, Fintype.card_subtype_compl]
    have hrow_and_re (x : K) : (∑ y ∈ Finset.univ.erase x, S x y = 0) ∧
        2 * b + ((Fintype.card J : ℝ) - 2) * RCLike.re z = A := by
      have hjk := congrFun (congrFun hΨ.1.gram_mul_self j₀) x.val
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hjk
      simp_rw [← inner_frameCol_eq_conjTranspose_mul] at hjk
      rw [hΨ_j₀ x.val x.property, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩)] at hjk
      have hdiag (u : J) : ⟪frameCol Ψ u, frameCol Ψ u⟫_𝕜 = (b : 𝕜) := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hΨ.2.norm_frameCol_sq u]
      rw [hdiag j₀, hdiag x.val, hΨ_j₀ x.val x.property] at hjk
      have hrest : ∑ l ∈ ((Finset.univ : Finset J).erase j₀).erase x.val,
          ⟪frameCol Ψ j₀, frameCol Ψ l⟫_𝕜 * ⟪frameCol Ψ l, frameCol Ψ x.val⟫_𝕜 =
          (a : 𝕜) * ∑ y ∈ Finset.univ.erase x, ⟪frameCol Ψ y.val, frameCol Ψ x.val⟫_𝕜 := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun l hl ↦ ⟨l, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1⟩)
          (fun l hl ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun y hy ↦ ⟨y.val, Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h),
              Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ y.val⟩⟩, rfl⟩)
          (fun l hl ↦ by rw [hΨ_j₀ l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1])
      rw [hrest] at hjk
      have hdiv : ((2 * b : ℝ) : 𝕜) +
          ∑ y ∈ Finset.univ.erase x, ⟪frameCol Ψ y.val, frameCol Ψ x.val⟫_𝕜 = (A : 𝕜) := by
        apply mul_left_cancel₀ ha_ne
        calc (a : 𝕜) * (((2 * b : ℝ) : 𝕜) +
              ∑ y ∈ Finset.univ.erase x, ⟪frameCol Ψ y.val, frameCol Ψ x.val⟫_𝕜)
            = (b : 𝕜) * (a : 𝕜) + ((a : 𝕜) * (b : 𝕜) +
                (a : 𝕜) * ∑ y ∈ Finset.univ.erase x,
                  ⟪frameCol Ψ y.val, frameCol Ψ x.val⟫_𝕜) := by push_cast; ring
          _ = (A : 𝕜) * (a : 𝕜) := hjk
          _ = (a : 𝕜) * (A : 𝕜) := by ring
      have him := congrArg RCLike.im hdiv; have hre := congrArg RCLike.re hdiv
      simp only [map_add, map_sum, RCLike.ofReal_im, RCLike.ofReal_re, zero_add] at him hre
      have him_sum : ∑ y ∈ Finset.univ.erase x, RCLike.im ⟪frameCol Ψ y.val, frameCol Ψ x.val⟫_𝕜 =
          -(RCLike.im z * ∑ y ∈ Finset.univ.erase x, S x y) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hsyx := hS_skew x y; simp only [S, Matrix.of_apply] at hsyx ⊢
        field_simp [him_z_ne] at hsyx ⊢; linarith
      rw [him_sum, neg_eq_zero, mul_eq_zero] at him
      have hre_sum : ∑ y ∈ Finset.univ.erase x, RCLike.re ⟪frameCol Ψ y.val, frameCol Ψ x.val⟫_𝕜 =
          ((Fintype.card J : ℝ) - 2) * RCLike.re z := by
        rw [Finset.sum_congr rfl fun y hy ↦ hS_re y x (Finset.ne_of_mem_erase hy),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
          nsmul_eq_mul, hKcard_eq, Nat.sub_sub, Nat.cast_sub (by omega : 2 ≤ Fintype.card J)]
        norm_num
      rw [hre_sum] at hre; exact ⟨him.resolve_left him_z_ne, hre⟩
    obtain ⟨x, y, w, hxy, hyw, hwx, hSxy, hSyw, hSwx⟩ :=
      exists_directed_triangle_of_regular_tournament S (by omega : 2 < Fintype.card K)
        hS_skew hS_off fun u ↦ (hrow_and_re u).1
    have hG_of_S1 : ∀ u v : K, u ≠ v → S u v = 1 →
        ⟪frameCol Ψ u.val, frameCol Ψ v.val⟫_𝕜 = z := fun u v huv hS1 ↦
      (hΨ_z u.val v.val u.property v.property (fun h ↦ huv
          (Subtype.ext h))).resolve_right fun h2 ↦ by
        have : S u v = -1 := by
          simp [S, h2, RCLike.star_def, RCLike.conj_im, neg_div, div_self him_z_ne]
        linarith
    have hxy' : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
    have htp_tri : tripleProduct Ψ x.val y.val w.val = z ^ 3 := by
      simp only [tripleProduct, hG_of_S1 x y hxy hSxy, hG_of_S1 y w hyw hSyw,
        hG_of_S1 w x hwx hSwx]; ring
    have hz_norm_sq : z * star z = (a : 𝕜) ^ 2 := by
      rw [RCLike.star_def, RCLike.mul_conj, ← hG_of_S1 x y hxy hSxy,
        hΨ.2.norm_inner_frameCol_of_ne hxy']
    have hz_re0 : RCLike.re z = 0 := by
      have hz_ne : z ≠ 0 := fun h0 ↦ him_z_ne (by simp [h0])
      rcases htp_pair x.val y.val w.val hxy' (fun h ↦ hyw (Subtype.ext h))
        (fun h ↦ hwx (Subtype.ext h)) with h1 | h2
      · exfalso
        have h3 : z ^ 3 = (a : 𝕜) ^ 2 * z := by
          rw [← htp_tri, (hsw.tripleProduct_eq x.val y.val w.val).symm.trans h1]
          simp only [z]; field_simp [ha_ne]
        rw [← hz_norm_sq] at h3
        exact hz_ne_star (sub_eq_zero.mp ((mul_eq_zero.mp
          (by linear_combination h3 : z ^ 2 * (z - star z) = 0)).resolve_left
          (pow_ne_zero 2 hz_ne))).symm
      · have h3 : z ^ 3 = (a : 𝕜) ^ 2 * star z := by
          rw [← htp_tri, (hsw.tripleProduct_eq x.val y.val w.val).symm.trans h2]
          simp only [z, RCLike.star_def, map_div₀, map_pow, RCLike.conj_ofReal]; field_simp [ha_ne]
        rw [← hz_norm_sq] at h3
        have hsum0 : z + star z = 0 :=
          ((mul_eq_zero.mp ((mul_eq_zero.mp
            (by linear_combination h3 : z * ((z - star z) * (z + star z)) = 0)).resolve_left
            hz_ne)).resolve_left (sub_ne_zero.mpr hz_ne_star.symm))
        have hre := congrArg RCLike.re hsum0
        simp only [map_add, RCLike.star_def, RCLike.conj_re, map_zero] at hre; linarith
    have hA_eq : A = 2 * b := by
      have := (hrow_and_re x).2; rw [hz_re0, mul_zero, add_zero] at this; exact this.symm
    have hcard_2d : Fintype.card J = 2 * Fintype.card I := by
      have htr := hΦ.card_mul_bound_eq_card_mul_sq_norm; rw [hA_eq] at htr
      exact_mod_cast mul_right_cancel₀ hΦ.2.sq_norm_pos.ne' (by linarith :
        (Fintype.card J : ℝ) * b = (2 * (Fintype.card I : ℝ)) * b)
    have hI_norm : ‖(RCLike.I : 𝕜)‖ = 1 := RCLike.norm_I_of_ne_zero hI_ne
    let ξ : J → 𝕜 := fun j ↦ if j = j₀ then RCLike.I else 1
    have hξ_norm (j : J) : ‖ξ j‖ = 1 := by by_cases hj : j = j₀ <;> simp [ξ, hj, hI_norm]
    let Ψ' : Matrix I J 𝕜 := Ψ * Matrix.diagonal ξ
    refine ⟨hcard_2d, Ψ', hsw.trans ⟨1, ξ, hξ_norm, by simp [Ψ']⟩, fun j k hjk ↦ ?_⟩
    have h := inner_frameCol_unitary_mul_diagonal (1 : Matrix.unitaryGroup I 𝕜) Ψ ξ j k
    simp only [OneMemClass.coe_one, Matrix.one_mul] at h
    change RCLike.re ⟪frameCol Ψ' j, frameCol Ψ' k⟫_𝕜 = 0; rw [h]
    by_cases hj : j = j₀
    · subst hj
      simp only [ξ, ↓reduceIte, Ne.symm hjk, mul_one, hΨ_j₀ k (Ne.symm hjk), RCLike.star_def,
        RCLike.conj_I, neg_mul]
      rw [map_neg, mul_comm, RCLike.re_ofReal_mul, RCLike.I_re, mul_zero, neg_zero]
    · by_cases hk : k = j₀
      · subst hk; simp only [ξ, hj, ↓reduceIte, star_one, one_mul, hΨ_j₀' j hj]
        rw [RCLike.re_ofReal_mul, RCLike.I_re, mul_zero]
      · simp only [ξ, hj, hk, ↓reduceIte, star_one, one_mul, mul_one]
        exact (hS_re ⟨j, hj⟩ ⟨k, hk⟩ (fun h ↦ hjk (congrArg Subtype.val h))).trans hz_re0

end TransitivityRigidity

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive switching-equivalence witness on `Fin 2`. -/
theorem exists_isSwitchingEquivalent_fin_two :
    ∃ Φ Ψ : Matrix (Fin 2) (Fin 2) ℂ, Φ ≠ Ψ ∧ IsSwitchingEquivalent Φ Ψ := by
  let η : Fin 2 → ℂ := ![1, -1]
  refine ⟨1, Matrix.diagonal η, fun h ↦ ?_,
    ⟨1, η, fun j ↦ by fin_cases j <;> simp [η], by simp⟩⟩
  have h1 := congrFun (congrFun h 1) 1; simp [η] at h1; norm_num at h1

/-- Negative switching-equivalence witness on `Fin 2`. -/
theorem not_isSwitchingEquivalent_fin_two_scale :
    ¬ IsSwitchingEquivalent (1 : Matrix (Fin 2) (Fin 2) ℂ)
        ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rintro ⟨U, η, hη, hmat⟩
  have hinner := inner_frameCol_unitary_mul_diagonal U (1 : Matrix (Fin 2) (Fin 2) ℂ) η 0 0
  rw [← hmat, inner_frameCol_eq_conjTranspose_mul, inner_frameCol_eq_conjTranspose_mul] at hinner
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, mul_one, mul_zero, star_zero, add_zero,
    one_ne_zero, star_one, star_mul_self_one (hη 0)] at hinner
  norm_num at hinner

end Witnesses

end Matrix
