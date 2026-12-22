module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.Analysis.Fourier.SpectralMeasure.Lattice

import PaperLib.Probability.Independence.InfiniteConvolution.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Discrete Fourier Masks, Hadamard Triples, and Admissible Pairs

Discrete Fourier masks $\mathcal{M}_B(\xi) = (\# B)^{-1} \sum_{b \in B} e^{-2\pi i b \cdot \xi}$,
Hadamard matrices $H_{b,l} = (\# B)^{-1/2} e^{-2\pi i (R^{-1} b) \cdot l}$,
`IsAlgebraicHadamardTriple`, `IsHadamardTriple`, and `IsAdmissiblePair` on
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `discreteFourierMask`, `discreteFourierMask_eq_fourierMeasure`,
  `fourierMeasure_uniformOn_invMatrixImage`, `discreteFourierMask_congruent`,
  `discreteFourierMask_biUnion_mulVec_add`, `hadamardMatrix`, `hadamardMatrix_transpose`.
- `IsAlgebraicHadamardTriple`, `isAlgebraicHadamardTriple_iff_unitary`,
  `isAlgebraicHadamardTriple_iff_discreteFourierMask_sub_eq_zero`,
  `isAlgebraicHadamardTriple_iff_isSpectralPair`, `IsHadamardTriple`, `IsAdmissiblePair`,
  `of_congruentModIntMatrix`, `IsAlgebraicHadamardTriple.comp`,
  `IsAdmissiblePair.exists_zero_mem_reduced_dual`.
- `isAlgebraicHadamardTriple_tower`, `towerDigits_split_injective`, `towerDuals_split_injective`,
  `discreteFourierMask_towerDigits_split`, `isHadamardTriple_tower_of_isExpansiveIntMatrix`,
  `isHadamardTriple_tower_of_invSpectralNorm_lt_one`, `isHadamardTriple_two_smul_one_pair`,
  `not_isAlgebraicHadamardTriple_three_smul_one_pair`,
  `exists_isExpansiveIntMatrix_mul_not_expansive`,
  `exists_isHadamardTriple_comp_not_isHadamardTriple`.
-/

public section
noncomputable section

open Matrix ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace Matrix RealInnerProductSpace

namespace MeasureTheory
variable {d : ℕ}

/-! ### 1. Integer Lattice Characters and Matrix Adjoint Identities -/

@[simp] theorem expChar_zLatticeVec (b k : Fin d → ℤ) :
    expChar (zLatticeVec b) (zLatticeVec k) = 1 := by
  have hi : ⟪zLatticeVec b, zLatticeVec k⟫_ℝ = ((∑ i : Fin d, b i * k i : ℤ) : ℝ) := by
    rw [PiLp.inner_apply]; simp [zLatticeVec_apply, mul_comm]
  rw [expChar_def, hi, show -(2 * (Real.pi : ℂ) * Complex.I) *
    (((∑ i : Fin d, b i * k i : ℤ) : ℝ) : ℂ) =
      ((-(∑ i : Fin d, b i * k i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

@[simp] theorem expChar_add_zLatticeVec_left (ξ : EuclideanSpace ℝ (Fin d)) (k b : Fin d → ℤ) :
    expChar (ξ + zLatticeVec k) (zLatticeVec b) = expChar ξ (zLatticeVec b) := by
  rw [expChar_add_left, expChar_zLatticeVec, mul_one]

@[simp] theorem expChar_add_zLatticeVec_right (ξ : EuclideanSpace ℝ (Fin d)) (b k : Fin d → ℤ) :
    expChar (zLatticeVec b) (ξ + zLatticeVec k) = expChar (zLatticeVec b) ξ := by
  rw [expChar_add_right, expChar_zLatticeVec, mul_one]

/-- Moving an integer matrix operator across `expChar` transposes it. -/
theorem expChar_toEuclideanCLM_left (R : Matrix (Fin d) (Fin d) ℤ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    expChar (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ)) x) y =
      expChar x (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ)) y) := by
  rw [expChar_def, expChar_def, inner_toEuclideanCLM_left, Matrix.transpose_map]

/-- Moving an inverse integer matrix operator across `expChar` yields the inverse transpose. -/
theorem expChar_toEuclideanCLM_inv_left (R : Matrix (Fin d) (Fin d) ℤ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    expChar (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ x) y =
      expChar x (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹ y) := by
  rw [expChar_def, expChar_def, inner_toEuclideanCLM_left, Matrix.transpose_map,
    ← transpose_nonsing_inv]

private lemma biUnion_image_eq_product_image {α β γ : Type*} [DecidableEq γ]
    (A : Finset α) (B : Finset β) (f : α → β → γ) :
    (A.biUnion fun a ↦ B.image fun b ↦ f a b) = (A ×ˢ B).image (fun p ↦ f p.1 p.2) := by
  ext z; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Prod.exists]; tauto

private lemma card_biUnion_image_eq_mul {α β γ : Type*} [DecidableEq γ]
    (A : Finset α) (B : Finset β) (f : α → β → γ)
    (hinj : ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, f a b = f a' b' → a = a' ∧ b = b') :
    (A.biUnion fun a ↦ B.image fun b ↦ f a b).card = A.card * B.card := by
  rw [biUnion_image_eq_product_image, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h; rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  exact Prod.ext_iff.mpr (hinj a₁ h₁.1 b₁ h₁.2 a₂ h₂.1 b₂ h₂.2 h)

private lemma inv_sqrt_card_mul_self (n : ℕ) :
    ((Real.sqrt n : ℂ)⁻¹) * ((Real.sqrt n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

/-! ### 2. Discrete Fourier Mask -/

/-- Discrete Fourier mask $(\# B)^{-1} \sum_{b \in B} e^{-2\pi i b \cdot \xi}$. -/
@[expose] def discreteFourierMask (B : Finset (Fin d → ℤ)) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (B.card : ℂ)⁻¹ * ∑ b ∈ B, expChar (zLatticeVec b) ξ

lemma discreteFourierMask_def (B : Finset (Fin d → ℤ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    discreteFourierMask B ξ = (B.card : ℂ)⁻¹ * ∑ b ∈ B, expChar (zLatticeVec b) ξ := rfl

@[simp] lemma discreteFourierMask_empty (ξ : EuclideanSpace ℝ (Fin d)) :
    discreteFourierMask (∅ : Finset (Fin d → ℤ)) ξ = 0 := by simp [discreteFourierMask_def]

@[simp] lemma discreteFourierMask_singleton (b : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    discreteFourierMask ({b} : Finset (Fin d → ℤ)) ξ = expChar (zLatticeVec b) ξ := by
  simp [discreteFourierMask_def]

lemma discreteFourierMask_zero {B : Finset (Fin d → ℤ)} (hB : B.Nonempty) :
    discreteFourierMask B 0 = 1 := by rw [discreteFourierMask_def]; simp [hB.card_pos.ne']

@[simp] theorem discreteFourierMask_add_zLatticeVec (B : Finset (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    discreteFourierMask B (ξ + zLatticeVec k) = discreteFourierMask B ξ := by
  simp only [discreteFourierMask_def, expChar_add_zLatticeVec_right]

/-- For nonempty `B`, `discreteFourierMask B` equals `1` at every lattice point. -/
theorem discreteFourierMask_zLatticeVec {B : Finset (Fin d → ℤ)} (hB : B.Nonempty)
    (k : Fin d → ℤ) : discreteFourierMask B (zLatticeVec k) = 1 := by
  simpa using (discreteFourierMask_add_zLatticeVec B 0 k).trans (discreteFourierMask_zero hB)

/-- Negating the frequency conjugates `discreteFourierMask`. -/
theorem discreteFourierMask_neg (B : Finset (Fin d → ℤ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    discreteFourierMask B (-ξ) = star (discreteFourierMask B ξ) := by
  rw [discreteFourierMask_def, discreteFourierMask_def, star_mul', star_inv₀, star_natCast,
    star_sum]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ expChar_neg_right _ _)

/-- `‖discreteFourierMask B ξ‖ ≤ 1` for every finite digit set `B` and frequency `ξ`. -/
theorem norm_discreteFourierMask_le_one (B : Finset (Fin d → ℤ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖discreteFourierMask B ξ‖ ≤ 1 := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · rw [discreteFourierMask_def, norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (Nat.cast_pos.mpr hB.card_pos), mul_one]
    exact (norm_sum_le _ _).trans_eq (by simp)

/-- Bridge between `discreteFourierMask B` and `fourierMeasure` on `uniformOn`. -/
theorem discreteFourierMask_eq_fourierMeasure (B : Finset (Fin d → ℤ)) (hB : B.Nonempty)
    (ξ : EuclideanSpace ℝ (Fin d)) : discreteFourierMask B ξ =
      fourierMeasure (uniformOn (zLatticeVec '' (B : Set (Fin d → ℤ)))) ξ := by
  classical
  rw [← Finset.coe_image, fourierMeasure_uniformOn_finset _ (hB.image _), discreteFourierMask_def,
    Finset.card_image_of_injective B (zLatticeVec_injective d),
    Finset.sum_image (fun _ _ _ _ h ↦ zLatticeVec_injective d h)]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ expChar_comm _ _)

/-- Shifting `B` by `b₀` multiplies `discreteFourierMask B ξ` by `expChar (zLatticeVec b₀) ξ`. -/
theorem discreteFourierMask_image_add_right (B : Finset (Fin d → ℤ)) (b₀ : Fin d → ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : discreteFourierMask (B.image (· + b₀)) ξ =
      expChar (zLatticeVec b₀) ξ * discreteFourierMask B ξ := by
  have hinj := add_left_injective b₀
  rw [discreteFourierMask_def, discreteFourierMask_def, Finset.card_image_of_injective B hinj,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h), mul_left_comm (expChar _ _)]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [zLatticeVec_add, expChar_add_left, mul_comm]

/-- Fourier transform of `uniformOn (invMatrixImage R B)` via `discreteFourierMask`. -/
theorem fourierMeasure_uniformOn_invMatrixImage {R : Matrix (Fin d) (Fin d) ℤ} (hR : R.det ≠ 0)
    {B : Finset (Fin d → ℤ)} (hB : B.Nonempty) (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (uniformOn (invMatrixImage R B : Set (EuclideanSpace ℝ (Fin d)))) ξ =
      discreteFourierMask B (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹ ξ) := by
  classical
  rw [fourierMeasure_uniformOn_finset _ (nonempty_invMatrixImage_iff.mpr hB),
    card_invMatrixImage hR B, discreteFourierMask_def, invMatrixImage_def, Finset.sum_image]
  · exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
      rw [expChar_comm ξ, expChar_toEuclideanCLM_inv_left])
  · intro _ _ _ _ h
    have h' := congrArg (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))) h
    simp only [toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
      (det_map_intCast_real_ne_zero hR)] at h'; exact zLatticeVec_injective d h'

/-- If $B \equiv B' \pmod{R\mathbb{Z}^d}$, their masks agree at $R^{-\mathsf{T}} m$. -/
theorem discreteFourierMask_congruent {R : Matrix (Fin d) (Fin d) ℤ} (hR : R.det ≠ 0)
    {B B' : Finset (Fin d → ℤ)} (hBB' : CongruentModIntMatrix R B B') (m : Fin d → ℤ) :
    discreteFourierMask B' (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹
      (zLatticeVec m)) = discreteFourierMask B
        (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec m)) := by
  obtain ⟨e, he⟩ := hBB'
  rw [discreteFourierMask_def, discreteFourierMask_def,
    show B'.card = B.card by simpa using (Fintype.card_congr e).symm,
    ← Finset.sum_coe_sort B', ← Finset.sum_coe_sort B]
  refine congrArg _ (Fintype.sum_equiv e.symm _ _ fun b' ↦ ?_)
  obtain ⟨k, hk⟩ := he (e.symm b')
  rw [← expChar_toEuclideanCLM_inv_left, ← expChar_toEuclideanCLM_inv_left,
    show b'.val = (e.symm b').val +
        R.mulVec k by rw [Equiv.apply_symm_apply] at hk; rw [← hk]; abel,
    zLatticeVec_add, map_add, ← toEuclideanCLM_zLatticeVec R k,
    toEuclideanCLM_inv_apply_toEuclideanCLM_apply (det_map_intCast_real_ne_zero hR),
    expChar_add_zLatticeVec_left]

/-- Factorization of `discreteFourierMask` over an injective affine sum `R₂ B₁ + B₂`. -/
theorem discreteFourierMask_biUnion_mulVec_add (R₂ : Matrix (Fin d) (Fin d) ℤ)
    (B₁ B₂ : Finset (Fin d → ℤ))
    (hinj : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, ∀ b₁' ∈ B₁, ∀ b₂' ∈ B₂,
      R₂.mulVec b₁ + b₂ = R₂.mulVec b₁' + b₂' → b₁ = b₁' ∧ b₂ = b₂')
    (ξ : EuclideanSpace ℝ (Fin d)) :
    discreteFourierMask (B₁.biUnion fun b₁ ↦ B₂.image fun b₂ ↦ R₂.mulVec b₁ + b₂) ξ =
      discreteFourierMask B₁ (toEuclideanCLM (𝕜 := ℝ) (R₂ᵀ.map (Int.castRingHom ℝ)) ξ) *
        discreteFourierMask B₂ ξ := by
  have hpinj : Set.InjOn (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ R₂.mulVec p.1 + p.2)
      ((B₁ ×ˢ B₂ : Finset _) : Set _) := by
    rintro ⟨a₁, a₂⟩ ha ⟨c₁, c₂⟩ hc h; rw [Finset.mem_coe, Finset.mem_product] at ha hc
    exact Prod.ext_iff.mpr (hinj a₁ ha.1 a₂ ha.2 c₁ hc.1 c₂ hc.2 h)
  rw [discreteFourierMask_def, biUnion_image_eq_product_image, Finset.card_image_of_injOn hpinj,
    Finset.card_product, Finset.sum_image hpinj, Finset.sum_product, discreteFourierMask_def,
    discreteFourierMask_def, Nat.cast_mul, mul_inv, mul_mul_mul_comm]
  congr 1; rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [zLatticeVec_add, expChar_add_left, ← toEuclideanCLM_zLatticeVec,
      expChar_toEuclideanCLM_left]

/-! ### 3. Hadamard Exponential Matrix -/

section HadamardMatrix
variable (R : Matrix (Fin d) (Fin d) ℤ) (B L : Finset (Fin d → ℤ))
/-- Exponential matrix $H_{b, l} = (\# B)^{-1/2} e^{-2\pi i (R^{-1} b) \cdot l}$. -/
@[expose] def hadamardMatrix : Matrix B L ℂ := fun b l ↦ (Real.sqrt B.card : ℂ)⁻¹ *
  expChar (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec b.val))
    (zLatticeVec l.val)

lemma hadamardMatrix_def : hadamardMatrix R B L = fun b l ↦ (Real.sqrt B.card : ℂ)⁻¹ *
    expChar (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec b.val))
      (zLatticeVec l.val) := rfl

@[simp, grind =] lemma hadamardMatrix_apply (b : B) (l : L) :
    hadamardMatrix R B L b l = (Real.sqrt B.card : ℂ)⁻¹ * expChar
      (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec b.val))
      (zLatticeVec l.val) := rfl

/-- Transposing `hadamardMatrix` swaps $(R, B, L)$ to $(R^{\mathsf{T}}, L, B)$ when `#B = #L`. -/
theorem hadamardMatrix_transpose {B L : Finset (Fin d → ℤ)} (hcard : B.card = L.card) :
    hadamardMatrix Rᵀ L B = (hadamardMatrix R B L)ᵀ := by
  ext l b; simp only [hadamardMatrix_apply, transpose_apply, hcard]
  congr 1; rw [expChar_toEuclideanCLM_inv_left, transpose_transpose, expChar_comm]

theorem conjTranspose_mul_hadamardMatrix_apply (l₁ l₂ : L) :
    ((hadamardMatrix R B L)ᴴ * hadamardMatrix R B L) l₁ l₂ = discreteFourierMask B
      (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec (l₂.val - l₁.val))) := by
  rw [Matrix.mul_apply, discreteFourierMask_def]
  simp_rw [conjTranspose_apply, hadamardMatrix_apply, star_mul', mul_mul_mul_comm, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, inv_sqrt_card_mul_self]
  rw [← Finset.mul_sum]; congr 1
  refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans
    (Finset.sum_coe_sort B (fun b ↦ expChar (zLatticeVec b) _))
  rw [← Complex.star_def, expChar_comm _ (zLatticeVec l₁.val), expChar_comm _ (zLatticeVec l₂.val),
    star_mul_expChar, ← zLatticeVec_sub, expChar_comm, expChar_toEuclideanCLM_inv_left]

theorem mul_conjTranspose_hadamardMatrix_apply {B L : Finset (Fin d → ℤ)} (hcard : B.card = L.card)
    (b₁ b₂ : B) : (hadamardMatrix R B L * (hadamardMatrix R B L)ᴴ) b₁ b₂ = discreteFourierMask L
      (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec (b₁.val - b₂.val))) := by
  rw [show (hadamardMatrix R B L * (hadamardMatrix R B L)ᴴ) b₁ b₂ =
      ((hadamardMatrix Rᵀ L B)ᴴ * hadamardMatrix Rᵀ L B) b₂ b₁ by
    rw [hadamardMatrix_transpose R hcard, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [conjTranspose_apply, mul_comm],
    conjTranspose_mul_hadamardMatrix_apply, transpose_transpose]

theorem conjTranspose_mul_hadamardMatrix_eq_one_iff_mul_conjTranspose {B L : Finset (Fin d → ℤ)}
    (hcard : B.card = L.card) : (hadamardMatrix R B L)ᴴ * hadamardMatrix R B L = 1 ↔
      hadamardMatrix R B L * (hadamardMatrix R B L)ᴴ = 1 :=
  mul_eq_one_comm_of_card_eq _ _ _ (by simpa using hcard.symm)

theorem conjTranspose_mul_hadamardMatrix_eq_one_iff {B : Finset (Fin d → ℤ)} (hB : B.Nonempty) :
    (hadamardMatrix R B L)ᴴ * hadamardMatrix R B L = 1 ↔ ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ →
      discreteFourierMask B (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹
        (zLatticeVec (l₁ - l₂))) = 0 := by
  refine ⟨fun h l₁ hl₁ l₂ hl₂ hne ↦ ?_, fun h ↦ by
    ext l₁ l₂; rw [conjTranspose_mul_hadamardMatrix_apply]
    by_cases heq : l₁ = l₂
    · subst heq; simp [discreteFourierMask_zero hB]
    · rw [one_apply_ne heq]; exact h l₂.val l₂.property l₁.val l₁.property (fun hv ↦ heq
        (Subtype.ext hv.symm))⟩
  have h12 := congrFun (congrFun h ⟨l₂, hl₂⟩) ⟨l₁, hl₁⟩
  rwa [conjTranspose_mul_hadamardMatrix_apply,
    one_apply_ne (fun heq ↦ hne (congrArg Subtype.val heq).symm)] at h12
end HadamardMatrix

/-! ### 4. Algebraic Hadamard Triples -/

/-- Injectivity of `(b₁, b₂) ↦ R₂ b₁ + b₂` when `det R₂ ≠ 0` and `B₂` is distinct mod `R₂ ℤ^d`. -/
theorem injOn_mulVec_add_of_distinct_mod {R₂ : Matrix (Fin d) (Fin d) ℤ} (hR₂ : R₂.det ≠ 0)
    {B₁ B₂ : Finset (Fin d → ℤ)}
    (hdist : ∀ b₂ ∈ B₂, ∀ b₂' ∈ B₂, (∃ k : Fin d → ℤ, b₂ - b₂' = R₂.mulVec k) → b₂ = b₂') :
    ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, ∀ b₁' ∈ B₁, ∀ b₂' ∈ B₂,
      R₂.mulVec b₁ + b₂ = R₂.mulVec b₁' + b₂' → b₁ = b₁' ∧ b₂ = b₂' := by
  intro b₁ _ b₂ hb₂ b₁' _ b₂' hb₂' heq
  have hb2 : b₂ = b₂' := hdist b₂ hb₂ b₂' hb₂' ⟨b₁' - b₁, by
    rw [mulVec_sub]; funext i; have hi := congrFun heq i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith⟩
  subst hb2
  have h := congrArg (toEuclideanCLM (𝕜 := ℝ) (R₂.map (Int.castRingHom ℝ))⁻¹ ∘ zLatticeVec)
    (add_right_cancel heq)
  simp only [Function.comp_apply, ← toEuclideanCLM_zLatticeVec,
    toEuclideanCLM_inv_apply_toEuclideanCLM_apply (det_map_intCast_real_ne_zero hR₂)] at h
  exact ⟨zLatticeVec_injective d h, rfl⟩

/-- Injectivity of `(l₁, l₂) ↦ l₁ + R₁ᵀ l₂` when `det R₁ ≠ 0` and `L₁` is distinct mod `R₁ᵀ ℤ^d`. -/
theorem injOn_add_transpose_mulVec_of_distinct_mod {R₁ : Matrix (Fin d) (Fin d) ℤ}
    (hR₁ : R₁.det ≠ 0) {L₁ L₂ : Finset (Fin d → ℤ)}
    (hdist : ∀ l₁ ∈ L₁, ∀ l₁' ∈ L₁, (∃ k : Fin d → ℤ, l₁ - l₁' = R₁ᵀ.mulVec k) → l₁ = l₁') :
    ∀ l₁ ∈ L₁, ∀ l₂ ∈ L₂, ∀ l₁' ∈ L₁, ∀ l₂' ∈ L₂,
      l₁ + R₁ᵀ.mulVec l₂ = l₁' + R₁ᵀ.mulVec l₂' → l₁ = l₁' ∧ l₂ = l₂' :=
  fun l₁ hl₁ l₂ hl₂ l₁' hl₁' l₂' hl₂' heq ↦
    (injOn_mulVec_add_of_distinct_mod (by rw [det_transpose]; exact hR₁) hdist l₂ hl₂ l₁ hl₁
      l₂' hl₂' l₁' hl₁' (by rw [add_comm, heq, add_comm])).symm

section AlgDefs
variable (R : Matrix (Fin d) (Fin d) ℤ) (B L : Finset (Fin d → ℤ))
/-- Algebraic Hadamard triple: nonsingular $R$, nonempty $B$, `#B = #L`, unitary matrix. -/
@[expose] def IsAlgebraicHadamardTriple : Prop :=
  R.det ≠ 0 ∧ B.Nonempty ∧ B.card = L.card ∧ (hadamardMatrix R B L)ᴴ * hadamardMatrix R B L = 1

lemma isAlgebraicHadamardTriple_def : IsAlgebraicHadamardTriple R B L =
    (R.det ≠ 0 ∧ B.Nonempty ∧ B.card = L.card ∧
      (hadamardMatrix R B L)ᴴ * hadamardMatrix R B L = 1) := rfl

@[simp, grind =] lemma isAlgebraicHadamardTriple_iff : IsAlgebraicHadamardTriple R B L ↔
    R.det ≠ 0 ∧ B.Nonempty ∧ B.card = L.card ∧
      (hadamardMatrix R B L)ᴴ * hadamardMatrix R B L = 1 := Iff.rfl

/-- Characterization of `IsAlgebraicHadamardTriple` via two-sided unitarity of `hadamardMatrix`. -/
theorem isAlgebraicHadamardTriple_iff_unitary : IsAlgebraicHadamardTriple R B L ↔
    R.det ≠ 0 ∧ B.Nonempty ∧ B.card = L.card ∧ (hadamardMatrix R B L)ᴴ * hadamardMatrix R B L = 1 ∧
      hadamardMatrix R B L * (hadamardMatrix R B L)ᴴ = 1 :=
  ⟨fun ⟨hR, hB, hc, hU⟩ ↦ ⟨hR, hB, hc, hU,
    (conjTranspose_mul_hadamardMatrix_eq_one_iff_mul_conjTranspose R hc).mp hU⟩,
   fun ⟨hR, hB, hc, hU, _⟩ ↦ ⟨hR, hB, hc, hU⟩⟩

theorem isAlgebraicHadamardTriple_iff_mul_conjTranspose : IsAlgebraicHadamardTriple R B L ↔
    R.det ≠ 0 ∧ B.Nonempty ∧ B.card = L.card ∧ hadamardMatrix R B L * (hadamardMatrix R B L)ᴴ = 1 :=
  ⟨fun ⟨hR, hB, hc, hU⟩ ↦ ⟨hR, hB, hc,
    (conjTranspose_mul_hadamardMatrix_eq_one_iff_mul_conjTranspose R hc).mp hU⟩,
   fun ⟨hR, hB, hc, hU⟩ ↦ ⟨hR, hB, hc,
    (conjTranspose_mul_hadamardMatrix_eq_one_iff_mul_conjTranspose R hc).mpr hU⟩⟩

/-- Characterization of `IsAlgebraicHadamardTriple` via vanishing of `discreteFourierMask`. -/
theorem isAlgebraicHadamardTriple_iff_discreteFourierMask_sub_eq_zero :
    IsAlgebraicHadamardTriple R B L ↔ R.det ≠ 0 ∧ B.Nonempty ∧ B.card = L.card ∧
      ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → discreteFourierMask B
        (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec (l₁ - l₂))) = 0 :=
  ⟨fun ⟨hR, hB, hc, hU⟩ ↦ ⟨hR, hB, hc, (conjTranspose_mul_hadamardMatrix_eq_one_iff R L hB).mp hU⟩,
   fun ⟨hR, hB, hc, hm⟩ ↦ ⟨hR, hB, hc, (conjTranspose_mul_hadamardMatrix_eq_one_iff R L hB).mpr hm⟩⟩
end AlgDefs

namespace IsAlgebraicHadamardTriple
variable {R : Matrix (Fin d) (Fin d) ℤ} {B B' L L' : Finset (Fin d → ℤ)}
lemma det_ne_zero (h : IsAlgebraicHadamardTriple R B L) : R.det ≠ 0 := h.1

lemma nonempty_left (h : IsAlgebraicHadamardTriple R B L) : B.Nonempty := h.2.1

lemma card_eq (h : IsAlgebraicHadamardTriple R B L) : B.card = L.card := h.2.2.1

lemma nonempty_right (h : IsAlgebraicHadamardTriple R B L) : L.Nonempty :=
  Finset.card_pos.mp (h.card_eq ▸ h.nonempty_left.card_pos)

lemma conjTranspose_mul_eq_one (h : IsAlgebraicHadamardTriple R B L) :
    (hadamardMatrix R B L)ᴴ * hadamardMatrix R B L = 1 := h.2.2.2

lemma mul_conjTranspose_eq_one (h : IsAlgebraicHadamardTriple R B L) :
    hadamardMatrix R B L * (hadamardMatrix R B L)ᴴ = 1 :=
  (conjTranspose_mul_hadamardMatrix_eq_one_iff_mul_conjTranspose R h.card_eq).mp h.2.2.2

lemma discreteFourierMask_sub_eq_zero (h : IsAlgebraicHadamardTriple R B L) {l₁ l₂ : Fin d → ℤ}
    (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hne : l₁ ≠ l₂) : discreteFourierMask B
      (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec (l₁ - l₂))) = 0 :=
  ((isAlgebraicHadamardTriple_iff_discreteFourierMask_sub_eq_zero R B L).mp h).2.2.2
    l₁ hl₁ l₂ hl₂ hne

/-- Transpose duality: `(R, B, L)` algebraic Hadamard implies `(Rᵀ, L, B)` algebraic Hadamard. -/
theorem transpose (h : IsAlgebraicHadamardTriple R B L) : IsAlgebraicHadamardTriple Rᵀ L B := by
  refine ⟨by rw [det_transpose]; exact h.det_ne_zero, h.nonempty_right, h.card_eq.symm, ?_⟩
  ext b₁ b₂; rw [conjTranspose_mul_hadamardMatrix_apply, transpose_transpose]
  have hm := congrFun (congrFun h.mul_conjTranspose_eq_one b₂) b₁
  rw [mul_conjTranspose_hadamardMatrix_apply R h.card_eq] at hm
  by_cases heq : b₁ = b₂
  · subst heq; simpa using hm
  · rw [one_apply_ne (Ne.symm heq)] at hm; rwa [one_apply_ne heq]

/-- Elements of `L` in an algebraic Hadamard triple are distinct mod `Rᵀ ℤ^d`. -/
theorem distinct_mod_transpose (h : IsAlgebraicHadamardTriple R B L) :
    ∀ l₁ ∈ L, ∀ l₂ ∈ L, (∃ k : Fin d → ℤ, l₁ - l₂ = Rᵀ.mulVec k) → l₁ = l₂ := by
  intro l₁ hl₁ l₂ hl₂ ⟨k, hk⟩; by_contra hne
  have hz := h.discreteFourierMask_sub_eq_zero hl₁ hl₂ hne
  rw [hk, ← toEuclideanCLM_zLatticeVec Rᵀ k, toEuclideanCLM_inv_apply_toEuclideanCLM_apply
    (det_map_intCast_real_ne_zero (by rw [det_transpose]; exact h.det_ne_zero)),
    discreteFourierMask_zLatticeVec h.nonempty_left] at hz; exact one_ne_zero hz

/-- Elements of `B` in an algebraic Hadamard triple are distinct mod `R ℤ^d`. -/
theorem distinct_mod_matrix (h : IsAlgebraicHadamardTriple R B L) :
    ∀ b₁ ∈ B, ∀ b₂ ∈ B, (∃ k : Fin d → ℤ, b₁ - b₂ = R.mulVec k) → b₁ = b₂ := by
  simpa using h.transpose.distinct_mod_transpose

/-- Shifting `B` by `b₀` preserves `IsAlgebraicHadamardTriple`. -/
theorem image_add_left (h : IsAlgebraicHadamardTriple R B L) (b₀ : Fin d → ℤ) :
    IsAlgebraicHadamardTriple R (B.image (· + b₀)) L :=
  (isAlgebraicHadamardTriple_iff_discreteFourierMask_sub_eq_zero _ _ _).mpr
    ⟨h.det_ne_zero, h.nonempty_left.image _,
      by rw [Finset.card_image_of_injective B (add_left_injective b₀), h.card_eq],
      fun l₁ hl₁ l₂ hl₂ hne ↦ by rw [discreteFourierMask_image_add_right,
        h.discreteFourierMask_sub_eq_zero hl₁ hl₂ hne, mul_zero]⟩

/-- Shifting `L` by `l₀` preserves `IsAlgebraicHadamardTriple`. -/
theorem image_add_right (h : IsAlgebraicHadamardTriple R B L) (l₀ : Fin d → ℤ) :
    IsAlgebraicHadamardTriple R B (L.image (· + l₀)) := (h.transpose.image_add_left l₀).transpose

/-- Every algebraic Hadamard triple can be shifted on the dual side so that `0 ∈ L'`. -/
theorem exists_zero_mem_dual (h : IsAlgebraicHadamardTriple R B L) :
    ∃ L' : Finset (Fin d → ℤ), 0 ∈ L' ∧ L'.card = L.card ∧ IsAlgebraicHadamardTriple R B L' :=
  let ⟨l₀, hl₀⟩ := h.nonempty_right
  ⟨L.image (· + (-l₀)), Finset.mem_image.mpr ⟨l₀, hl₀, add_neg_cancel l₀⟩,
    Finset.card_image_of_injective L (add_left_injective (-l₀)), h.image_add_right (-l₀)⟩

/-- Congruence invariance of `IsAlgebraicHadamardTriple` mod `R ℤ^d` and `Rᵀ ℤ^d`. -/
theorem of_congruentModIntMatrix (h : IsAlgebraicHadamardTriple R B L)
    (hBB' : CongruentModIntMatrix R B B') (hLL' : CongruentModIntMatrix Rᵀ L L') :
    IsAlgebraicHadamardTriple R B' L' := by
  rw [isAlgebraicHadamardTriple_iff_discreteFourierMask_sub_eq_zero]
  have hBc := hBB'.card_eq; have hLc := hLL'.card_eq; obtain ⟨eL, heL⟩ := hLL'
  refine ⟨h.det_ne_zero, Finset.card_pos.mp (hBc ▸ h.nonempty_left.card_pos),
    hBc.symm.trans (h.card_eq.trans hLc), fun l₁' hl₁' l₂' hl₂' hne ↦ ?_⟩
  let l₁ := eL.symm ⟨l₁', hl₁'⟩; let l₂ := eL.symm ⟨l₂', hl₂'⟩
  obtain ⟨k₁, hk₁⟩ := heL l₁; obtain ⟨k₂, hk₂⟩ := heL l₂
  rw [discreteFourierMask_congruent h.det_ne_zero hBB',
    show l₁' - l₂' = (l₁.val - l₂.val) + Rᵀ.mulVec (k₁ - k₂) by
      rw [mulVec_sub, ← show l₁' - l₁.val = Rᵀ.mulVec k₁ by simpa [l₁] using hk₁,
        ← show l₂' - l₂.val = Rᵀ.mulVec k₂ by simpa [l₂] using hk₂]; abel,
    zLatticeVec_add, map_add, ← toEuclideanCLM_zLatticeVec Rᵀ (k₁ - k₂),
    toEuclideanCLM_inv_apply_toEuclideanCLM_apply
      (det_map_intCast_real_ne_zero (by rw [det_transpose]; exact h.det_ne_zero)),
    discreteFourierMask_add_zLatticeVec]
  exact h.discreteFourierMask_sub_eq_zero l₁.property l₂.property fun heq ↦
    hne (by simpa [l₁, l₂] using congrArg (fun x ↦ (eL x).val) (Subtype.ext heq))

/-- Exact cardinality of the composed digit set `R₂ B₁ + B₂`. -/
theorem card_comp_digits {R₂ : Matrix (Fin d) (Fin d) ℤ} {B₂ L₂ : Finset (Fin d → ℤ)}
    (B₁ : Finset (Fin d → ℤ)) (h₂ : IsAlgebraicHadamardTriple R₂ B₂ L₂) :
    (B₁.biUnion fun b₁ ↦ B₂.image fun b₂ ↦ R₂.mulVec b₁ + b₂).card = B₁.card * B₂.card :=
  card_biUnion_image_eq_mul B₁ B₂ (fun b₁ b₂ ↦ R₂.mulVec b₁ + b₂)
    (injOn_mulVec_add_of_distinct_mod h₂.det_ne_zero h₂.distinct_mod_matrix)

/-- Exact cardinality of the composed dual set `L₁ + R₁ᵀ L₂`. -/
theorem card_comp_duals {R₁ : Matrix (Fin d) (Fin d) ℤ} {B₁ L₁ : Finset (Fin d → ℤ)}
    (L₂ : Finset (Fin d → ℤ)) (h₁ : IsAlgebraicHadamardTriple R₁ B₁ L₁) :
    (L₁.biUnion fun l₁ ↦ L₂.image fun l₂ ↦ l₁ + R₁ᵀ.mulVec l₂).card = L₁.card * L₂.card :=
  card_biUnion_image_eq_mul L₁ L₂ (fun l₁ l₂ ↦ l₁ + R₁ᵀ.mulVec l₂)
    (injOn_add_transpose_mulVec_of_distinct_mod h₁.det_ne_zero h₁.distinct_mod_transpose)

/-- Unconditional binary composition of two algebraic Hadamard triples. -/
theorem comp {R₁ R₂ : Matrix (Fin d) (Fin d) ℤ} {B₁ L₁ B₂ L₂ : Finset (Fin d → ℤ)}
    (h₁ : IsAlgebraicHadamardTriple R₁ B₁ L₁) (h₂ : IsAlgebraicHadamardTriple R₂ B₂ L₂) :
    IsAlgebraicHadamardTriple (R₂ * R₁)
      (B₁.biUnion fun b₁ ↦ B₂.image fun b₂ ↦ R₂.mulVec b₁ + b₂)
      (L₁.biUnion fun l₁ ↦ L₂.image fun l₂ ↦ l₁ + R₁ᵀ.mulVec l₂) := by
  rw [isAlgebraicHadamardTriple_iff_discreteFourierMask_sub_eq_zero]
  have hBc := h₂.card_comp_digits B₁; have hLc := h₁.card_comp_duals L₂
  refine ⟨by rw [det_mul]; exact mul_ne_zero h₂.det_ne_zero h₁.det_ne_zero,
    Finset.card_pos.mp (hBc ▸ Nat.mul_pos h₁.nonempty_left.card_pos h₂.nonempty_left.card_pos),
    by rw [hBc, hLc, h₁.card_eq, h₂.card_eq], fun x hx y hy hne ↦ ?_⟩
  simp only [Finset.mem_biUnion, Finset.mem_image] at hx hy
  obtain ⟨l₁, hl₁, l₂, hl₂, rfl⟩ := hx; obtain ⟨l₁', hl₁', l₂', hl₂', rfl⟩ := hy
  rw [discreteFourierMask_biUnion_mulVec_add R₂ B₁ B₂
    (injOn_mulVec_add_of_distinct_mod h₂.det_ne_zero h₂.distinct_mod_matrix),
    show toEuclideanCLM (𝕜 := ℝ) ((R₂ * R₁)ᵀ.map (Int.castRingHom ℝ))⁻¹ _ =
      toEuclideanCLM (𝕜 := ℝ) (R₂ᵀ.map (Int.castRingHom ℝ))⁻¹
        (toEuclideanCLM (𝕜 := ℝ) (R₁ᵀ.map (Int.castRingHom ℝ))⁻¹ _) by
      rw [transpose_mul, ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, Matrix.mul_inv_rev, map_mul]; rfl]
  have hd₁ := det_map_intCast_real_ne_zero (R := R₁ᵀ) (by rw [det_transpose]; exact h₁.det_ne_zero)
  have hd₂ := det_map_intCast_real_ne_zero (R := R₂ᵀ) (by rw [det_transpose]; exact h₂.det_ne_zero)
  have hdiff : (l₁ + R₁ᵀ.mulVec l₂) - (l₁' + R₁ᵀ.mulVec l₂') =
      (l₁ - l₁') + R₁ᵀ.mulVec (l₂ - l₂') := by rw [mulVec_sub]; abel
  by_cases hl : l₁ = l₁'
  · subst hl; rw [hdiff, sub_self, zero_add, ← toEuclideanCLM_zLatticeVec R₁ᵀ,
      toEuclideanCLM_inv_apply_toEuclideanCLM_apply hd₁,
      h₂.discreteFourierMask_sub_eq_zero hl₂ hl₂' (fun heq ↦ hne (by rw [heq])), mul_zero]
  · rw [toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hd₂, hdiff, zLatticeVec_add, map_add,
      ← toEuclideanCLM_zLatticeVec R₁ᵀ, toEuclideanCLM_inv_apply_toEuclideanCLM_apply hd₁,
      discreteFourierMask_add_zLatticeVec, h₁.discreteFourierMask_sub_eq_zero hl₁ hl₁' hl, zero_mul]
end IsAlgebraicHadamardTriple

/-- Any nonsingular matrix with singleton digit and dual sets is algebraic Hadamard. -/
theorem isAlgebraicHadamardTriple_singleton {R : Matrix (Fin d) (Fin d) ℤ} (hR : R.det ≠ 0)
    (b l : Fin d → ℤ) : IsAlgebraicHadamardTriple R {b} {l} :=
  (isAlgebraicHadamardTriple_iff_discreteFourierMask_sub_eq_zero _ _ _).mpr
    ⟨hR, Finset.singleton_nonempty b, by simp, fun _ hl₁ _ hl₂ hne ↦ by
      simp only [Finset.mem_singleton] at hl₁ hl₂; exact (hne (hl₁.trans hl₂.symm)).elim⟩

theorem isAlgebraicHadamardTriple_transpose_iff (R : Matrix (Fin d) (Fin d) ℤ)
    (B L : Finset (Fin d → ℤ)) :
    IsAlgebraicHadamardTriple Rᵀ L B ↔ IsAlgebraicHadamardTriple R B L :=
  ⟨fun h ↦ by simpa using h.transpose, IsAlgebraicHadamardTriple.transpose⟩

private lemma spectralSum_uniformOn_invMatrixImage_eq_one {R : Matrix (Fin d) (Fin d) ℤ}
    {B L : Finset (Fin d → ℤ)} (h : IsAlgebraicHadamardTriple R B L)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum (uniformOn (invMatrixImage R B : Set (EuclideanSpace ℝ (Fin d))))
      (zLatticeVec '' (L : Set (Fin d → ℤ))) ξ = 1 := by
  classical
  set μ := uniformOn (invMatrixImage R B : Set (EuclideanSpace ℝ (Fin d)))
  rw [← Finset.coe_image, spectralSum_eq_sum_of_finset,
    Finset.sum_image (fun _ _ _ _ heq ↦ zLatticeVec_injective d heq), ← Finset.sum_coe_sort L]
  let H := hadamardMatrix R B L
  let v : B → ℂ := fun b ↦ (Real.sqrt B.card : ℂ)⁻¹ *
    expChar (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec b.val)) ξ
  have hf (l : L) : fourierMeasure μ (ξ + zLatticeVec l.val) = ∑ b : B, v b * H b l := by
    rw [fourierMeasure_uniformOn_invMatrixImage h.det_ne_zero h.nonempty_left,
      discreteFourierMask_def, ← Finset.sum_coe_sort B, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp only [v, H, hadamardMatrix_apply]
      rw [mul_mul_mul_comm, inv_sqrt_card_mul_self, ← expChar_add_right,
        expChar_toEuclideanCLM_inv_left]
  refine Complex.ofReal_injective ?_; push_cast
  have hsum : ∑ l : L, ((‖fourierMeasure μ (ξ + zLatticeVec l.val)‖ : ℂ) ^ 2) =
      ∑ b₁ : B, ∑ b₂ : B, v b₁ * star (v b₂) * (H * Hᴴ) b₁ b₂ := by
    trans ∑ l : L, ∑ b₁ : B, ∑ b₂ : B, v b₁ * star (v b₂) * (H b₁ l * Hᴴ l b₂)
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        ← Complex.star_def, hf l, star_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [conjTranspose_apply, star_mul']; ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Matrix.mul_apply, Finset.mul_sum]
  rw [hsum, show H * Hᴴ = 1 from h.mul_conjTranspose_eq_one]
  trans ∑ _b₁ : B, (B.card : ℂ)⁻¹
  · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_eq_single b₁ (fun _ _ hne ↦ by simp [one_apply_ne hne.symm])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp only [one_apply_eq, mul_one, v, star_mul', star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
    rw [mul_mul_mul_comm, inv_sqrt_card_mul_self, ← Complex.star_def, star_expChar,
      ← expChar_add_left, add_neg_cancel, expChar_zero_left, mul_one]
  · simp [h.nonempty_left.card_pos.ne']

/-- `(R, B, L)` is algebraic Hadamard iff `zLatticeVec '' L` is a spectrum of `uniformOn`. -/
theorem isAlgebraicHadamardTriple_iff_isSpectralPair {R : Matrix (Fin d) (Fin d) ℤ}
    (hR : R.det ≠ 0) (B L : Finset (Fin d → ℤ)) : IsAlgebraicHadamardTriple R B L ↔
      IsSpectralPair (uniformOn (invMatrixImage R B : Set (EuclideanSpace ℝ (Fin d))))
        (zLatticeVec '' (L : Set (Fin d → ℤ))) := by
  classical
  set A := invMatrixImage R B; set μ := uniformOn (A : Set (EuclideanSpace ℝ (Fin d)))
  set Λ : Set (EuclideanSpace ℝ (Fin d)) := zLatticeVec '' (L : Set (Fin d → ℤ))
  refine ⟨fun h ↦ by
    have := isProbabilityMeasure_uniformOn_finset (A := A)
      (nonempty_invMatrixImage_iff.mpr h.nonempty_left)
    exact (isSpectralPair_iff_spectralSum_eq_one μ Λ).mpr
      (spectralSum_uniformOn_invMatrixImage_eq_one h), fun hsp ↦ ?_⟩
  have hprob := hsp.isProbabilityMeasure
  have hA : A.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    exact zero_ne_one ((by simp [μ, he] : μ Set.univ = 0).symm.trans hprob.measure_univ)
  have hB : B.Nonempty := nonempty_invMatrixImage_iff.mp hA
  have horth : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ →
      discreteFourierMask B (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹
        (zLatticeVec (l₁ - l₂))) = 0 := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    have h0 := (orthonormal_expCharLp_iff μ Λ).mp hsp.orthonormal
      _ ⟨l₂, hl₂, rfl⟩ _ ⟨l₁, hl₁, rfl⟩ (fun heq ↦ hne (zLatticeVec_injective d heq).symm)
    rwa [← zLatticeVec_sub, fourierMeasure_uniformOn_invMatrixImage hR hB] at h0
  obtain ⟨x₀, hx₀⟩ := hA
  obtain ⟨hb, hb_eq⟩ := (isSpectralPair_iff_exists_hilbertBasis μ Λ).mp hsp
  let f : EuclideanSpace ℝ (Fin d) → ℂ := Pi.single x₀ 1
  let g : Lp ℂ 2 μ := (memLp_uniformOn_finset A f 2).toLp f
  have hg : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] f := MemLp.coeFn_toLp _
  have hinner (u : Lp ℂ 2 μ) (φ : EuclideanSpace ℝ (Fin d) → ℂ)
      (hu : (u : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] φ) :
      ⟪u, g⟫_ℂ = (A.card : ℂ)⁻¹ * ⟪φ x₀, (1 : ℂ)⟫_ℂ := by
    rw [L2.inner_def, integral_congr_ae (by filter_upwards [hu, hg] with x h₁ h₂; rw [h₁, h₂]),
      Finset.integral_uniformOn_finset, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast,
      Finset.sum_eq_single x₀ (fun _ _ hne ↦ by simp [f, Pi.single_eq_of_ne hne])
        (fun hm ↦ (hm hx₀).elim)]; simp [f]
  have hgg : (⟪g, g⟫_ℂ).re = (A.card : ℝ)⁻¹ := by
    rw [hinner g f hg, show ⟪f x₀, (1 : ℂ)⟫_ℂ = 1 by simp [f], mul_one,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hterm (l : Λ) : (⟪g, hb l⟫_ℂ * ⟪hb l, g⟫_ℂ).re = ((A.card : ℝ)⁻¹) ^ 2 := by
    rw [hb_eq l, ← inner_conj_symm g (expCharLp μ l.val), mul_comm, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, hinner _ _ (expCharLp_ae_eq μ l.val)]
    simp [RCLike.inner_apply]
  have hhas := Complex.reCLM.hasSum (hb.hasSum_inner_mul_inner g g)
  simp only [Complex.reCLM_apply, hterm, hgg] at hhas
  have : Fintype Λ := ((L.finite_toSet).image zLatticeVec).fintype
  have hcardΛ : Fintype.card Λ = L.card := by
    rw [← Fintype.card_coe L]
    exact (Fintype.card_congr <| Equiv.ofBijective
      (fun l : L ↦ (⟨zLatticeVec l.val, l.val, l.property, rfl⟩ : Λ))
      ⟨fun _ _ h ↦ Subtype.ext (zLatticeVec_injective d (congrArg Subtype.val h)),
       fun ⟨_, l, hl, hx⟩ ↦ ⟨⟨l, hl⟩, Subtype.ext hx⟩⟩).symm
  have hsum : (L.card : ℝ) * ((B.card : ℝ)⁻¹) ^ 2 = (B.card : ℝ)⁻¹ := by
    have hAcard : A.card = B.card := card_invMatrixImage hR B
    simpa [tsum_fintype, hcardΛ, hAcard] using hhas.tsum_eq
  have hcardR : (B.card : ℝ) = (L.card : ℝ) := by
    have hmul := congrArg (· * (B.card : ℝ) ^ 2) hsum
    field_simp [Nat.cast_ne_zero.mpr hB.card_pos.ne'] at hmul; linarith
  exact (isAlgebraicHadamardTriple_iff_discreteFourierMask_sub_eq_zero R B L).mpr
    ⟨hR, hB, by exact_mod_cast hcardR, horth⟩

/-- Every algebraic Hadamard triple yields a spectral pair for `uniformOn (invMatrixImage R B)`. -/
theorem IsAlgebraicHadamardTriple.isSpectralPair_invMatrixImage {R : Matrix (Fin d) (Fin d) ℤ}
    {B L : Finset (Fin d → ℤ)} (h : IsAlgebraicHadamardTriple R B L) :
    IsSpectralPair (uniformOn (invMatrixImage R B : Set (EuclideanSpace ℝ (Fin d))))
      (zLatticeVec '' (L : Set (Fin d → ℤ))) :=
  (isAlgebraicHadamardTriple_iff_isSpectralPair h.det_ne_zero B L).mp h

/-- Every translate `L + l₀` is a spectrum of `uniformOn (invMatrixImage R B)`. -/
theorem IsAlgebraicHadamardTriple.isSpectralPair_invMatrixImage_add {R : Matrix (Fin d) (Fin d) ℤ}
    {B L : Finset (Fin d → ℤ)} (h : IsAlgebraicHadamardTriple R B L)
    (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsSpectralPair (uniformOn (invMatrixImage R B : Set (EuclideanSpace ℝ (Fin d))))
      ((· + l₀) '' (zLatticeVec '' (L : Set (Fin d → ℤ)))) :=
  h.isSpectralPair_invMatrixImage.image_add_right l₀

/-! ### 5. Hadamard Triples and Admissible Pairs -/

section HadDefs
variable (R : Matrix (Fin d) (Fin d) ℤ) (B L : Finset (Fin d → ℤ))
/-- Hadamard triple $(R, B, L)$: expansive $R$, `#B ≥ 2`, and algebraic Hadamard. -/
@[expose] def IsHadamardTriple : Prop :=
  IsExpansiveIntMatrix R ∧ 2 ≤ B.card ∧ IsAlgebraicHadamardTriple R B L

lemma isHadamardTriple_def : IsHadamardTriple R B L =
    (IsExpansiveIntMatrix R ∧ 2 ≤ B.card ∧ IsAlgebraicHadamardTriple R B L) := rfl

@[simp, grind =] lemma isHadamardTriple_iff : IsHadamardTriple R B L ↔
    IsExpansiveIntMatrix R ∧ 2 ≤ B.card ∧ IsAlgebraicHadamardTriple R B L := Iff.rfl

theorem isHadamardTriple_iff_discreteFourierMask_sub_eq_zero : IsHadamardTriple R B L ↔
    IsExpansiveIntMatrix R ∧ 2 ≤ B.card ∧ B.card = L.card ∧ ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ →
      discreteFourierMask B (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹
        (zLatticeVec (l₁ - l₂))) = 0 := by
  rw [isHadamardTriple_iff, isAlgebraicHadamardTriple_iff_discreteFourierMask_sub_eq_zero]
  exact ⟨fun ⟨hR, h2, _, _, hc, hm⟩ ↦ ⟨hR, h2, hc, hm⟩,
    fun ⟨hR, h2, hc, hm⟩ ↦ ⟨hR, h2, hR.det_ne_zero, Finset.card_pos.mp (by omega), hc, hm⟩⟩
end HadDefs

namespace IsHadamardTriple
variable {R : Matrix (Fin d) (Fin d) ℤ} {B B' L L' : Finset (Fin d → ℤ)}
lemma isExpansiveIntMatrix (h : IsHadamardTriple R B L) : IsExpansiveIntMatrix R := h.1

lemma two_le_card_left (h : IsHadamardTriple R B L) : 2 ≤ B.card := h.2.1

lemma isAlgebraicHadamardTriple (h : IsHadamardTriple R B L) :
    IsAlgebraicHadamardTriple R B L := h.2.2

lemma det_ne_zero (h : IsHadamardTriple R B L) : R.det ≠ 0 := h.1.det_ne_zero

lemma nonempty_left (h : IsHadamardTriple R B L) : B.Nonempty := h.2.2.2.1

lemma nonempty_right (h : IsHadamardTriple R B L) : L.Nonempty := h.2.2.nonempty_right

lemma card_eq (h : IsHadamardTriple R B L) : B.card = L.card := h.2.2.card_eq

lemma two_le_card_right (h : IsHadamardTriple R B L) : 2 ≤ L.card := h.card_eq ▸ h.2.1

/-- Transpose duality for `IsHadamardTriple`. -/
theorem transpose (h : IsHadamardTriple R B L) : IsHadamardTriple Rᵀ L B :=
  ⟨h.1.transpose, h.two_le_card_right, h.2.2.transpose⟩

/-- Elements of `B` in a Hadamard triple are distinct mod `R ℤ^d`. -/
theorem distinct_mod_matrix (h : IsHadamardTriple R B L) :
    ∀ b₁ ∈ B, ∀ b₂ ∈ B, (∃ k : Fin d → ℤ, b₁ - b₂ = R.mulVec k) → b₁ = b₂ :=
  h.2.2.distinct_mod_matrix

/-- Elements of `L` in a Hadamard triple are distinct mod `Rᵀ ℤ^d`. -/
theorem distinct_mod_transpose (h : IsHadamardTriple R B L) :
    ∀ l₁ ∈ L, ∀ l₂ ∈ L, (∃ k : Fin d → ℤ, l₁ - l₂ = Rᵀ.mulVec k) → l₁ = l₂ :=
  h.2.2.distinct_mod_transpose

/-- Shifting `B` by `b₀` preserves `IsHadamardTriple`. -/
theorem image_add_left (h : IsHadamardTriple R B L) (b₀ : Fin d → ℤ) :
    IsHadamardTriple R (B.image (· + b₀)) L :=
  ⟨h.1, by rw [Finset.card_image_of_injective B (add_left_injective b₀)]; exact h.2.1,
    h.2.2.image_add_left b₀⟩

/-- Shifting `L` by `l₀` preserves `IsHadamardTriple`. -/
theorem image_add_right (h : IsHadamardTriple R B L) (l₀ : Fin d → ℤ) :
    IsHadamardTriple R B (L.image (· + l₀)) := ⟨h.1, h.2.1, h.2.2.image_add_right l₀⟩

/-- Every Hadamard triple can be shifted on the dual side so that `0 ∈ L'`. -/
theorem exists_zero_mem_dual (h : IsHadamardTriple R B L) :
    ∃ L' : Finset (Fin d → ℤ), 0 ∈ L' ∧ L'.card = L.card ∧ IsHadamardTriple R B L' :=
  let ⟨L', h0, hc, hL'⟩ := h.2.2.exists_zero_mem_dual; ⟨L', h0, hc, h.1, h.2.1, hL'⟩

/-- For a Hadamard triple `(R, B, L)`, every translate `L + l₀` is a spectrum. -/
theorem isSpectralPair_invMatrixImage_add (h : IsHadamardTriple R B L)
    (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsSpectralPair (uniformOn (invMatrixImage R B : Set (EuclideanSpace ℝ (Fin d))))
      ((· + l₀) '' (zLatticeVec '' (L : Set (Fin d → ℤ)))) :=
  h.2.2.isSpectralPair_invMatrixImage_add l₀

/-- Congruence invariance of `IsHadamardTriple`. -/
theorem of_congruentModIntMatrix (h : IsHadamardTriple R B L)
    (hBB' : CongruentModIntMatrix R B B') (hLL' : CongruentModIntMatrix Rᵀ L L') :
    IsHadamardTriple R B' L' :=
  ⟨h.1, hBB'.card_eq ▸ h.2.1, h.2.2.of_congruentModIntMatrix hBB' hLL'⟩
end IsHadamardTriple
theorem isHadamardTriple_transpose_iff (R : Matrix (Fin d) (Fin d) ℤ) (B L : Finset (Fin d → ℤ)) :
    IsHadamardTriple Rᵀ L B ↔ IsHadamardTriple R B L :=
  ⟨fun h ↦ by simpa using h.transpose, IsHadamardTriple.transpose⟩

/-- Admissible pair $(R, B)$: there exists $L \subset \mathbb{Z}^d$ making $(R, B, L)$ Hadamard. -/
@[expose] def IsAdmissiblePair (R : Matrix (Fin d) (Fin d) ℤ) (B : Finset (Fin d → ℤ)) : Prop :=
  ∃ L : Finset (Fin d → ℤ), IsHadamardTriple R B L

lemma isAdmissiblePair_def (R : Matrix (Fin d) (Fin d) ℤ) (B : Finset (Fin d → ℤ)) :
    IsAdmissiblePair R B = ∃ L : Finset (Fin d → ℤ), IsHadamardTriple R B L := rfl

@[simp, grind =] lemma isAdmissiblePair_iff (R : Matrix (Fin d) (Fin d) ℤ)
    (B : Finset (Fin d → ℤ)) :
    IsAdmissiblePair R B ↔ ∃ L : Finset (Fin d → ℤ), IsHadamardTriple R B L := Iff.rfl

namespace IsAdmissiblePair
variable {R : Matrix (Fin d) (Fin d) ℤ} {B B' : Finset (Fin d → ℤ)}
lemma isExpansiveIntMatrix (h : IsAdmissiblePair R B) : IsExpansiveIntMatrix R :=
  let ⟨_, hL⟩ := h; hL.1

lemma det_ne_zero (h : IsAdmissiblePair R B) : R.det ≠ 0 := h.isExpansiveIntMatrix.det_ne_zero

lemma two_le_card (h : IsAdmissiblePair R B) : 2 ≤ B.card := let ⟨_, hL⟩ := h; hL.2.1

lemma nonempty (h : IsAdmissiblePair R B) : B.Nonempty := let ⟨_, hL⟩ := h; hL.nonempty_left

/-- Elements of `B` in an admissible pair are distinct mod `R ℤ^d`. -/
theorem distinct_mod_matrix (h : IsAdmissiblePair R B) :
    ∀ b₁ ∈ B, ∀ b₂ ∈ B, (∃ k : Fin d → ℤ, b₁ - b₂ = R.mulVec k) → b₁ = b₂ :=
  let ⟨_, hL⟩ := h; hL.distinct_mod_matrix

/-- Every admissible pair admits a dual spectrum containing `0`. -/
theorem exists_zero_mem_dual (h : IsAdmissiblePair R B) :
    ∃ L : Finset (Fin d → ℤ), 0 ∈ L ∧ IsHadamardTriple R B L :=
  let ⟨_, hL⟩ := h; let ⟨L', h0, _, hL'⟩ := hL.exists_zero_mem_dual; ⟨L', h0, hL'⟩

/-- Congruence invariance of `IsAdmissiblePair`. -/
theorem of_congruentModIntMatrix (h : IsAdmissiblePair R B)
    (hBB' : CongruentModIntMatrix R B B') : IsAdmissiblePair R B' :=
  let ⟨L, hL⟩ := h; ⟨L, hL.of_congruentModIntMatrix hBB' (CongruentModIntMatrix.refl Rᵀ L)⟩

/-- Every admissible pair `(R, B)` admits a dual `L` with `0 ∈ L` and `R⁻ᵀ L ⊆ centeredCube d`. -/
theorem exists_zero_mem_reduced_dual (h : IsAdmissiblePair R B) :
    ∃ L : Finset (Fin d → ℤ), 0 ∈ L ∧
      (∀ l ∈ L, toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec l) ∈
        centeredCube d) ∧ IsHadamardTriple R B L := by
  classical
  obtain ⟨L₀, h0, hL₀⟩ := h.exists_zero_mem_dual
  have hdetT : Rᵀ.det ≠ 0 := by rw [det_transpose]; exact h.det_ne_zero
  exact ⟨L₀.image (reduceModIntMatrix Rᵀ),
    Finset.mem_image.mpr ⟨0, h0, (reduceModIntMatrix_eq_self_iff hdetT 0).mpr (by simp)⟩,
    fun l hl ↦ let ⟨l₀, _, hl₀⟩ := Finset.mem_image.mp hl
      hl₀ ▸ toEuclideanCLM_inv_reduceModIntMatrix_mem_centeredCube hdetT l₀,
    hL₀.of_congruentModIntMatrix (CongruentModIntMatrix.refl R B)
      (congruentModIntMatrix_image_reduceModIntMatrix hdetT hL₀.distinct_mod_transpose)⟩
end IsAdmissiblePair

/-! ### 6. Non-Autonomous Tower Composition -/

section Tower
variable (R : ℕ → Matrix (Fin d) (Fin d) ℤ) (B L : ℕ → Finset (Fin d → ℤ))
/-- Unconditional finite tower composition of algebraic Hadamard triples. -/
theorem isAlgebraicHadamardTriple_tower (p q : ℕ)
    (h : ∀ j ∈ Finset.Ico p q, IsAlgebraicHadamardTriple (R j) (B j) (L j)) :
    IsAlgebraicHadamardTriple (towerMatrix R p q) (towerDigits R B p q) (towerDuals R L p q) := by
  induction q with
  | zero => exact isAlgebraicHadamardTriple_singleton (by simp) 0 0
  | succ q ih =>
    by_cases hpq : p ≤ q
    · rw [towerMatrix_succ_of_le R hpq, towerDigits_succ_of_le R B hpq,
        towerDuals_succ_of_le R L hpq]
      exact (ih fun j hj ↦ h j (Finset.Ico_subset_Ico_right (Nat.le_succ q) hj)).comp
        (h q (Finset.mem_Ico.mpr ⟨hpq, Nat.lt_succ_self q⟩))
    · rw [towerMatrix_of_le R (by omega), towerDigits_of_le R B (by omega),
        towerDuals_of_le R L (by omega)]
      exact isAlgebraicHadamardTriple_singleton (by simp) 0 0

/-- Exact product cardinality formula for `towerDigits` of algebraic Hadamard triples. -/
theorem card_towerDigits_of_isAlgebraicHadamardTriple (p q : ℕ)
    (h : ∀ j ∈ Finset.Ico p q, IsAlgebraicHadamardTriple (R j) (B j) (L j)) :
    (towerDigits R B p q).card = ∏ j ∈ Finset.Ico p q, (B j).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    by_cases hpq : p ≤ q
    · rw [towerDigits_succ_of_le R B hpq, Finset.prod_Ico_succ_top hpq,
        (h q (Finset.mem_Ico.mpr ⟨hpq, Nat.lt_succ_self q⟩)).card_comp_digits,
        ih fun j hj ↦ h j (Finset.Ico_subset_Ico_right (Nat.le_succ q) hj)]
    · rw [towerDigits_of_le R B (by omega), Finset.Ico_eq_empty_of_le (by omega)]; simp

/-- Exact product cardinality formula for `towerDuals` of algebraic Hadamard triples. -/
theorem card_towerDuals_of_isAlgebraicHadamardTriple (p q : ℕ)
    (h : ∀ j ∈ Finset.Ico p q, IsAlgebraicHadamardTriple (R j) (B j) (L j)) :
    (towerDuals R L p q).card = ∏ j ∈ Finset.Ico p q, (L j).card := by
  rw [← (isAlgebraicHadamardTriple_tower R B L p q h).card_eq,
    card_towerDigits_of_isAlgebraicHadamardTriple R B L p q h]
  exact Finset.prod_congr rfl fun j hj ↦ (h j hj).card_eq

/-- Unique split representation of `towerDigits` across $p \le q$. -/
theorem towerDigits_split_injective {p q r : ℕ} (hpq : p ≤ q)
    (h : ∀ j ∈ Finset.Ico p r, IsAlgebraicHadamardTriple (R j) (B j) (L j)) :
    ∀ x₁ ∈ towerDigits R B p q, ∀ y₁ ∈ towerDigits R B q r,
    ∀ x₂ ∈ towerDigits R B p q, ∀ y₂ ∈ towerDigits R B q r,
      (towerMatrix R q r).mulVec x₁ + y₁ = (towerMatrix R q r).mulVec x₂ + y₂ →
        x₁ = x₂ ∧ y₁ = y₂ :=
  let hqr := isAlgebraicHadamardTriple_tower R B L q r
    fun j hj ↦ h j (Finset.Ico_subset_Ico_left hpq hj)
  injOn_mulVec_add_of_distinct_mod hqr.det_ne_zero hqr.distinct_mod_matrix

/-- Unique split representation of `towerDuals` across $q \le r$. -/
theorem towerDuals_split_injective {p q r : ℕ} (hqr : q ≤ r)
    (h : ∀ j ∈ Finset.Ico p r, IsAlgebraicHadamardTriple (R j) (B j) (L j)) :
    ∀ x₁ ∈ towerDuals R L p q, ∀ y₁ ∈ towerDuals R L q r,
    ∀ x₂ ∈ towerDuals R L p q, ∀ y₂ ∈ towerDuals R L q r,
      x₁ + (towerMatrix R p q)ᵀ.mulVec y₁ = x₂ + (towerMatrix R p q)ᵀ.mulVec y₂ →
        x₁ = x₂ ∧ y₁ = y₂ :=
  let hpq := isAlgebraicHadamardTriple_tower R B L p q
    fun j hj ↦ h j (Finset.Ico_subset_Ico_right hqr hj)
  injOn_add_transpose_mulVec_of_distinct_mod hpq.det_ne_zero hpq.distinct_mod_transpose

/-- Split factorization of `discreteFourierMask` for `towerDigits` across $p \le q \le r$. -/
theorem discreteFourierMask_towerDigits_split {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r)
    (h : ∀ j ∈ Finset.Ico p r, IsAlgebraicHadamardTriple (R j) (B j) (L j))
    (ξ : EuclideanSpace ℝ (Fin d)) : discreteFourierMask (towerDigits R B p r) ξ =
      discreteFourierMask (towerDigits R B p q)
          (toEuclideanCLM (𝕜 := ℝ) ((towerMatrix R q r)ᵀ.map (Int.castRingHom ℝ)) ξ) *
        discreteFourierMask (towerDigits R B q r) ξ := by
  rw [towerDigits_split R B hpq hqr]
  exact discreteFourierMask_biUnion_mulVec_add _ _ _ (towerDigits_split_injective R B L hpq h) ξ

/-- Tower composition of `IsHadamardTriple` when $p < q$ and `towerMatrix R p q` is expansive. -/
theorem isHadamardTriple_tower_of_isExpansiveIntMatrix {p q : ℕ} (hpq : p < q)
    (h : ∀ j ∈ Finset.Ico p q, IsHadamardTriple (R j) (B j) (L j))
    (hexp : IsExpansiveIntMatrix (towerMatrix R p q)) :
    IsHadamardTriple (towerMatrix R p q) (towerDigits R B p q) (towerDuals R L p q) := by
  have halg : ∀ j ∈ Finset.Ico p q, IsAlgebraicHadamardTriple (R j) (B j) (L j) :=
    fun j hj ↦ (h j hj).isAlgebraicHadamardTriple
  refine ⟨hexp, ?_, isAlgebraicHadamardTriple_tower R B L p q halg⟩
  have hp : p ∈ Finset.Ico p q := Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩
  rw [card_towerDigits_of_isAlgebraicHadamardTriple R B L p q halg, ← Finset.mul_prod_erase _ _ hp]
  exact Nat.le_trans (by omega) (Nat.mul_le_mul (h p hp).two_le_card_left
    (Finset.one_le_prod fun j hj ↦ (h j (Finset.mem_of_mem_erase hj)).nonempty_left.card_pos))

/-- Tower composition of `IsHadamardTriple` under `invSpectralNorm (R j) < 1` on `[p, q)`. -/
theorem isHadamardTriple_tower_of_invSpectralNorm_lt_one {p q : ℕ} (hpq : p < q)
    (h : ∀ j ∈ Finset.Ico p q, IsHadamardTriple (R j) (B j) (L j))
    (hnorm : ∀ j ∈ Finset.Ico p q, invSpectralNorm (R j) < 1) :
    IsHadamardTriple (towerMatrix R p q) (towerDigits R B p q) (towerDuals R L p q) := by
  refine isHadamardTriple_tower_of_isExpansiveIntMatrix R B L hpq h
    (isExpansiveIntMatrix_of_invSpectralNorm_lt_one
      (det_towerMatrix_ne_zero fun j hj ↦ (h j hj).det_ne_zero)
      ((invSpectralNorm_towerMatrix_le_prod R p q).trans_lt ?_))
  have hp : p ∈ Finset.Ico p q := Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩
  rw [← Finset.mul_prod_erase _ _ hp]
  exact (mul_le_of_le_one_right (invSpectralNorm_nonneg (R p))
    ((Finset.prod_le_prod₀ (fun j _ ↦ invSpectralNorm_nonneg (R j))
      (fun j hj ↦ (hnorm j (Finset.mem_of_mem_erase hj)).le)).trans_eq
      Finset.prod_const_one)).trans_lt (hnorm p hp)
end Tower

/-! ### 7. Nontrivial Positive, Negative, and Sharpness Witnesses -/

private lemma toEuclideanCLM_inv_of_mulVec_smul {R : Matrix (Fin d) (Fin d) ℤ} (hR : R.det ≠ 0)
    {c : ℤ} (hc : c ≠ 0) {v : Fin d → ℤ} (hv : R.mulVec v = c • v) :
    toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec v) =
      ((c : ℝ)⁻¹) • zLatticeVec v := by
  have h := congrArg (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹)
    (show toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ)) (((c : ℝ)⁻¹) • zLatticeVec v) =
        zLatticeVec v by
      rw [map_smul, toEuclideanCLM_zLatticeVec, hv]; ext i
      simp [zLatticeVec_apply, inv_mul_cancel_left₀ (show (c : ℝ) ≠ 0 by exact_mod_cast hc)])
  rw [toEuclideanCLM_inv_apply_toEuclideanCLM_apply (det_map_intCast_real_ne_zero hR)] at h
  exact h.symm

private lemma isHadamardTriple_pair_of_eigenvector_two {R : Matrix (Fin d) (Fin d) ℤ}
    (hR : IsExpansiveIntMatrix R) (k : Fin d)
    (hcol : R.mulVec (Pi.single k (1 : ℤ)) = (2 : ℤ) • Pi.single k (1 : ℤ)) :
    IsHadamardTriple R {0, Pi.single k (1 : ℤ)} {0, Pi.single k (1 : ℤ)} := by
  let e : Fin d → ℤ := Pi.single k (1 : ℤ)
  have hne : (0 : Fin d → ℤ) ≠ e := fun h ↦ by have := congrFun h k; simp [e] at this
  rw [isHadamardTriple_iff_discreteFourierMask_sub_eq_zero]
  refine ⟨hR, by rw [Finset.card_pair hne], rfl, fun l₁ hl₁ l₂ hl₂ hne12 ↦ ?_⟩
  have hm : discreteFourierMask ({0, e} : Finset (Fin d → ℤ))
      (toEuclideanCLM (𝕜 := ℝ) (Rᵀ.map (Int.castRingHom ℝ))⁻¹ (zLatticeVec e)) = 0 := by
    rw [discreteFourierMask_def, Finset.sum_pair hne, zLatticeVec_zero, expChar_zero_left,
      ← expChar_toEuclideanCLM_inv_left,
      toEuclideanCLM_inv_of_mulVec_smul hR.det_ne_zero (by norm_num) hcol, expChar_def,
      show ⟪((2 : ℤ) : ℝ)⁻¹ • zLatticeVec e, zLatticeVec e⟫_ℝ = 1 / 2 by
        rw [inner_smul_left, zLatticeVec_single_one, EuclideanSpace.inner_single_left]; norm_num,
      show -(2 * (Real.pi : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
  rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl
  · exact (hne12 rfl).elim
  · rw [zero_sub, zLatticeVec_neg, map_neg, discreteFourierMask_neg, hm, star_zero]
  · rw [sub_zero]; exact hm
  · exact (hne12 rfl).elim

/-- Negative witness: unequal cardinalities forbid `IsAlgebraicHadamardTriple`. -/
theorem not_isAlgebraicHadamardTriple_of_card_ne (R : Matrix (Fin d) (Fin d) ℤ)
    {B L : Finset (Fin d → ℤ)} (h : B.card ≠ L.card) : ¬ IsAlgebraicHadamardTriple R B L :=
  fun hH ↦ h hH.card_eq

/-- Negative witness: a singleton digit set fails `IsHadamardTriple` (`#B = 1 < 2`). -/
theorem not_isHadamardTriple_singleton (R : Matrix (Fin d) (Fin d) ℤ) (b : Fin d → ℤ)
    (L : Finset (Fin d → ℤ)) : ¬ IsHadamardTriple R {b} L := fun h ↦ by have := h.2.1; simp at this

/-- Positive witness: `(2 I_d, {0, e₀}, {0, e₀})` is a Hadamard triple for every `d ≥ 1`. -/
theorem isHadamardTriple_two_smul_one_pair [NeZero d] :
    IsHadamardTriple ((2 : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ))
      {0, Pi.single (0 : Fin d) (1 : ℤ)} {0, Pi.single (0 : Fin d) (1 : ℤ)} :=
  isHadamardTriple_pair_of_eigenvector_two (isExpansiveIntMatrix_two_smul_one d) 0
    (by rw [smul_mulVec, one_mulVec])

/-- Positive witness: `(2 I_d, {0, e₀})` is an admissible pair for every `d ≥ 1`. -/
theorem isAdmissiblePair_two_smul_one_pair [NeZero d] :
    IsAdmissiblePair ((2 : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ))
      {0, Pi.single (0 : Fin d) (1 : ℤ)} := ⟨_, isHadamardTriple_two_smul_one_pair⟩

/-- Negative witness (`#B = #L = 2`): `(3 I_d, {0, e₀}, {0, e₀})` is not algebraic Hadamard. -/
theorem not_isAlgebraicHadamardTriple_three_smul_one_pair [NeZero d] :
    ¬ IsAlgebraicHadamardTriple ((3 : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ))
      {0, Pi.single (0 : Fin d) (1 : ℤ)} {0, Pi.single (0 : Fin d) (1 : ℤ)} := by
  intro h; let e₀ : Fin d → ℤ := Pi.single (0 : Fin d) (1 : ℤ)
  have hne : (0 : Fin d → ℤ) ≠ e₀ := fun heq ↦ by have := congrFun heq 0; simp [e₀] at this
  have hinv := toEuclideanCLM_inv_of_mulVec_smul
    (R := ((3 : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ))ᵀ)
    (by rw [det_transpose]; exact h.det_ne_zero) (c := 3) (by norm_num) (v := e₀) (by simp)
  have hm := h.discreteFourierMask_sub_eq_zero
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _) hne.symm
  rw [sub_zero, hinv, discreteFourierMask_def, Finset.card_pair hne, Finset.sum_pair hne,
    zLatticeVec_zero, expChar_zero_left] at hm
  have hz := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hm).resolve_left (by norm_num))
  have hpow : (expChar (zLatticeVec e₀) (((3 : ℤ) : ℝ)⁻¹ • zLatticeVec e₀)) ^ 3 = 1 := by
    rw [expChar_def, show ⟪zLatticeVec e₀, ((3 : ℤ) : ℝ)⁻¹ • zLatticeVec e₀⟫_ℝ = 1 / 3 by
        rw [inner_smul_right, zLatticeVec_single_one, EuclideanSpace.inner_single_left]; norm_num,
      ← Complex.exp_natCast_mul,
      show ((3 : ℕ) : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I) * ((1 / 3 : ℝ) : ℂ)) =
        ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-1)
  rw [hz] at hpow; norm_num at hpow

private def shearMat1 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 50 | 1, 0 => 0 | 1, 1 => 2

private def shearMat2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => -1 | 1, 1 => 2

private lemma isRoot_charpoly_fin_two {R : Matrix (Fin 2) (Fin 2) ℤ} {μ : ℂ} :
    (R.map (Int.castRingHom ℂ)).charpoly.IsRoot μ ↔
      (μ - R 0 0) * (μ - R 1 1) - (R 0 1 : ℂ) * (R 1 0 : ℂ) = 0 := by
  rw [Polynomial.IsRoot, eval_charpoly, det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
    Int.coe_castRingHom, ↓reduceIte, show ((0 : Fin 2) = 1) = False by decide,
    show ((1 : Fin 2) = 0) = False by decide, zero_sub, neg_mul_neg]

private lemma isExpansiveIntMatrix_fin_two_diag_two {R : Matrix (Fin 2) (Fin 2) ℤ}
    (h00 : R 0 0 = 2) (h11 : R 1 1 = 2) (hoff : R 0 1 * R 1 0 = 0) : IsExpansiveIntMatrix R := by
  intro μ hμ; rw [isRoot_charpoly_fin_two, h00, h11,
    show (R 0 1 : ℂ) * (R 1 0 : ℂ) = 0 by exact_mod_cast hoff, sub_zero] at hμ
  norm_num at hμ; rw [sub_eq_zero.mp hμ]; norm_num

private lemma not_isExpansiveIntMatrix_shearMat_mul :
    ¬ IsExpansiveIntMatrix (shearMat2 * shearMat1) := by
  intro h; let μ₀ : ℝ := -21 + Real.sqrt 425
  have hgt := h (μ₀ : ℂ) (isRoot_charpoly_fin_two.mpr (by
    rw [show (shearMat2 * shearMat1) 0 0 = 4 by decide,
      show (shearMat2 * shearMat1) 0 1 = 100 by decide,
      show (shearMat2 * shearMat1) 1 0 = -2 by decide,
      show (shearMat2 * shearMat1) 1 1 = -46 by decide]
    exact_mod_cast (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 425 by norm_num)] :
      (μ₀ - 4) * (μ₀ - (-46)) - 100 * (-2) = 0)))
  rw [Complex.norm_real, Real.norm_eq_abs] at hgt
  have h1 : (20 : ℝ) < Real.sqrt 425 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 425 < 21 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith [abs_lt.mpr (show -1 < μ₀ ∧ μ₀ < 1 by constructor <;> linarith)]

/-- Sharpness: expansive $2 \times 2$ integral matrices need not have expansive product. -/
theorem exists_isExpansiveIntMatrix_mul_not_expansive :
    ∃ R₁ R₂ : Matrix (Fin 2) (Fin 2) ℤ,
      IsExpansiveIntMatrix R₁ ∧ IsExpansiveIntMatrix R₂ ∧ ¬ IsExpansiveIntMatrix (R₂ * R₁) :=
  ⟨shearMat1, shearMat2, isExpansiveIntMatrix_fin_two_diag_two rfl rfl (by decide),
    isExpansiveIntMatrix_fin_two_diag_two rfl rfl (by decide),
    not_isExpansiveIntMatrix_shearMat_mul⟩

/-- Sharpness: two Hadamard triples in $\mathbb{R}^2$ whose composition is not expansive. -/
theorem exists_isHadamardTriple_comp_not_isHadamardTriple :
    ∃ (R₁ R₂ : Matrix (Fin 2) (Fin 2) ℤ) (B₁ L₁ B₂ L₂ : Finset (Fin 2 → ℤ)),
      IsHadamardTriple R₁ B₁ L₁ ∧ IsHadamardTriple R₂ B₂ L₂ ∧
        IsAlgebraicHadamardTriple (R₂ * R₁)
          (B₁.biUnion fun b₁ ↦ B₂.image fun b₂ ↦ R₂.mulVec b₁ + b₂)
          (L₁.biUnion fun l₁ ↦ L₂.image fun l₂ ↦ l₁ + R₁ᵀ.mulVec l₂) ∧
        ¬ IsHadamardTriple (R₂ * R₁)
          (B₁.biUnion fun b₁ ↦ B₂.image fun b₂ ↦ R₂.mulVec b₁ + b₂)
          (L₁.biUnion fun l₁ ↦ L₂.image fun l₂ ↦ l₁ + R₁ᵀ.mulVec l₂) :=
  have h1 := isHadamardTriple_pair_of_eigenvector_two
    (isExpansiveIntMatrix_fin_two_diag_two (R := shearMat1) rfl rfl (by decide)) 0
    (by funext i; fin_cases i <;> decide)
  have h2 := isHadamardTriple_pair_of_eigenvector_two
    (isExpansiveIntMatrix_fin_two_diag_two (R := shearMat2) rfl rfl (by decide)) 1
    (by funext i; fin_cases i <;> decide)
  ⟨shearMat1, shearMat2, _, _, _, _, h1, h2, h1.2.2.comp h2.2.2,
    fun h ↦ not_isExpansiveIntMatrix_shearMat_mul h.1⟩
end MeasureTheory
