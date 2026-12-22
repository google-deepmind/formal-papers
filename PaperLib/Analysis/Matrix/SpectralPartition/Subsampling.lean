/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralPartition.KadisonSinger

/-!
# Iterated Two-Block Spectral Subsampling

Iterated two-block spectral subsampling over `ℝ` and general `[RCLike 𝕜]` fields derived from
`Matrix.srivastava_spectral_partition`, together with constructive duplicated-family and
rank-dimension sharpness bounds proved under standard Lean axioms.

Given two finite families of vectors whose outer-product sums satisfy a simultaneous lower Loewner
bound on the first block and upper Loewner bound on the second block with uniform squared-norm
control, one-step spectral bipartition (`Matrix.exists_two_block_bipartition`) normalizes the first
block isotropically by `(CFC.sqrt G₁)⁻¹`, scales the second block by `√(1 - δ) / √C` and pads its
deficiency `1 - (1 - δ) • S` with spectral dummy vectors, and applies Srivastava's theorem at
leverage `4 * ε / δ`. Iterating this reduction `K` times along a geometric rational schedule yields
exponential `2 ^ (-K)` cardinality compression (`Matrix.exists_subset_two_block_loewner`), and
realification from `𝕜^d` to `ℝ^(d × Bool)` extends the subsampling theorem to `[RCLike 𝕜]`
(`Matrix.exists_subset_two_block_quadForm_rclike`).

## Main declarations

* `Matrix.twoBlockSubsamplingConst`, `Matrix.twoBlockSubsamplingConst_def`,
  `Matrix.twoBlockSubsamplingConst_pos`: universal sample-complexity constant `256 * 320 ^ 2` and
  its positivity.
* `Matrix.exists_subset_two_block_duplicated`,
  `Matrix.card_le_of_smul_one_le_finsetSumVecMulVec`: zero-discrepancy `2 ^ K`-fold duplicated
  two-block subsampling witness and rank-dimension lower bound `Fintype.card d ≤ S.card` for
  strictly positive-definite partial outer-product sums (proved under standard Lean axioms).
* `Matrix.exists_two_block_bipartition`: one-step real two-block Loewner halving step with
  additive slack `δ ∈ (0, 1)`.
* `Matrix.exists_subset_two_block_loewner`: `K`-step real two-block spectral subsampling theorem
  compressing `2 ^ K * (128 * 320 ^ 2 * B_real)` vectors to at most `128 * 320 ^ 2 * B_real`
  vectors.
* `Matrix.exists_subset_two_block_quadForm_rclike`: `[RCLike 𝕜]` quadratic-form two-block spectral
  subsampling theorem with sample-complexity constant `Matrix.twoBlockSubsamplingConst`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### 1. Universal Constant, Duplicated Base Case, and Dimension Sharpness -/

section StandardLeanAxiomsFoundations

/-- Universal sample-complexity constant `256 * 320 ^ 2 = 26214400` governing iterated two-block
spectral subsampling over `[RCLike 𝕜]`. -/
def twoBlockSubsamplingConst : ℕ := 256 * 320 ^ 2

/-- Definitional expansion of `Matrix.twoBlockSubsamplingConst`. -/
theorem twoBlockSubsamplingConst_def : twoBlockSubsamplingConst = 256 * 320 ^ 2 := by
  rw [twoBlockSubsamplingConst]

/-- Strict positivity of `Matrix.twoBlockSubsamplingConst`. -/
theorem twoBlockSubsamplingConst_pos : 0 < twoBlockSubsamplingConst := by
  rw [twoBlockSubsamplingConst_def]
  positivity

private lemma smul_finsetSumVecMulVec_duplicated {ι d : Type*} [Fintype ι]
    (K : ℕ) (v : ι → d → ℝ) :
    let i₀ : Fin (2 ^ K) := ⟨0, Nat.two_pow_pos K⟩
    (2 ^ K : ℝ) • finsetSumVecMulVec (({i₀} : Finset (Fin (2 ^ K))) ×ˢ Finset.univ)
        (fun p ↦ v p.2) =
      sumVecMulVec (fun p : Fin (2 ^ K) × ι ↦ v p.2) := by
  intro i₀
  have hsub :
      finsetSumVecMulVec (({i₀} : Finset (Fin (2 ^ K))) ×ˢ Finset.univ) (fun p ↦ v p.2) =
        sumVecMulVec v := by
    rw [finsetSumVecMulVec_def, Finset.sum_product, Finset.sum_singleton, sumVecMulVec_def]
  have hfull :
      sumVecMulVec (fun p : Fin (2 ^ K) × ι ↦ v p.2) = (2 ^ K : ℝ) • sumVecMulVec v := by
    rw [sumVecMulVec_def, Fintype.sum_prod_type]
    dsimp only
    rw [← sumVecMulVec_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsub, hfull]

/-- **Exact two-block subsampling for `2 ^ K`-fold duplicated vector families.** For any `K : ℕ`
and finite families `u : ι → d₁ → ℝ` and `w : ι → d₂ → ℝ`, the `2 ^ K`-fold duplicated families on
`Fin (2 ^ K) × ι` admit a subset `S` of cardinality `Fintype.card ι` whose rescaled partial sums
`(2 ^ K : ℝ) • finsetSumVecMulVec S ...` equal the full sums on both blocks simultaneously. -/
theorem exists_subset_two_block_duplicated {ι d₁ d₂ : Type*} [Fintype ι]
    (K : ℕ) (u : ι → d₁ → ℝ) (w : ι → d₂ → ℝ) :
    ∃ S : Finset (Fin (2 ^ K) × ι),
      S.card = Fintype.card ι ∧
      (2 ^ K : ℝ) • finsetSumVecMulVec S (fun p ↦ u p.2) =
        sumVecMulVec (fun p : Fin (2 ^ K) × ι ↦ u p.2) ∧
      (2 ^ K : ℝ) • finsetSumVecMulVec S (fun p ↦ w p.2) =
        sumVecMulVec (fun p : Fin (2 ^ K) × ι ↦ w p.2) := by
  let i₀ : Fin (2 ^ K) := ⟨0, Nat.two_pow_pos K⟩
  refine ⟨({i₀} : Finset (Fin (2 ^ K))) ×ˢ Finset.univ, ?_,
    smul_finsetSumVecMulVec_duplicated K u, smul_finsetSumVecMulVec_duplicated K w⟩
  rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ]

private lemma posDef_of_smul_one_le {𝕜 d : Type*} [RCLike 𝕜] [DecidableEq d]
    {G : Matrix d d 𝕜} {c : ℝ} (hc : 0 < c) (hlo : c • (1 : Matrix d d 𝕜) ≤ G) :
    G.PosDef := by
  rw [← add_sub_cancel (c • (1 : Matrix d d 𝕜)) G]
  exact (PosDef.one.smul hc).add_posSemidef (Matrix.le_iff.mp hlo)

/-- **Dimension sharpness lower bound for spectrally lower-bounded subsums.** Over any
`[RCLike 𝕜]`, if `c • 1 ≤ finsetSumVecMulVec S u` on `d × d` matrices for some `0 < c`, then `S`
has at least `Fintype.card d` indices. -/
theorem card_le_of_smul_one_le_finsetSumVecMulVec
    {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {S : Finset ι} {u : ι → d → 𝕜} {c : ℝ} (hc : 0 < c)
    (hlo : c • (1 : Matrix d d 𝕜) ≤ finsetSumVecMulVec S u) :
    Fintype.card d ≤ S.card := by
  classical
  have hpd : (finsetSumVecMulVec S u).PosDef := posDef_of_smul_one_le hc hlo
  let f : ι → EuclideanSpace 𝕜 d := fun i ↦ WithLp.toLp 2 (u i)
  have htop : (⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 d)) = Submodule.span 𝕜 ↑(S.image f) := by
    rw [← hpd.range_toEuclideanLin_eq_top, range_toEuclideanLin_finsetSumVecMulVec_eq_span,
      Finset.coe_image]
  calc Fintype.card d
      = Module.finrank 𝕜 (EuclideanSpace 𝕜 d) := (finrank_euclideanSpace (𝕜 := 𝕜) (ι := d)).symm
    _ = Module.finrank 𝕜 (⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 d)) := (finrank_top 𝕜 _).symm
    _ = Module.finrank 𝕜 (Submodule.span 𝕜 (↑(S.image f) : Set (EuclideanSpace 𝕜 d))) := by
        rw [htop]
    _ ≤ (↑(S.image f) : Set (EuclideanSpace 𝕜 d)).toFinset.card := finrank_span_le_card _
    _ = (S.image f).card := by rw [Finset.toFinset_coe]
    _ ≤ S.card := Finset.card_image_le

end StandardLeanAxiomsFoundations

/-! ### 2. One-Step Real Two-Block Spectral Bipartition -/

section TwoBlockBipartition

private lemma real_matrix_le_iff_dotProduct_mulVec {d : Type*} [Fintype d]
    {A B : Matrix d d ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : d → ℝ, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hB.sub hA, fun x ↦ ?_⟩⟩
  · simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using h x
  · simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using h x

private lemma dotProduct_mulVec_le_of_le_real {d : Type*} [Fintype d]
    {A B : Matrix d d ℝ} (hle : A ≤ B) (x : d → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  have hq := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using hq

private lemma isHermitian_real_smul_one {d : Type*} [DecidableEq d] (r : ℝ) :
    (r • (1 : Matrix d d ℝ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, isHermitian_one.eq]

private lemma exists_isotropic_normalization_of_smul_one_le
    {ι d₁ : Type*} [Fintype d₁] [DecidableEq d₁]
    (T : Finset ι) (u : ι → d₁ → ℝ) {c ε : ℝ} (hc : 0 < c)
    (hu_lo : c • (1 : Matrix d₁ d₁ ℝ) ≤ finsetSumVecMulVec T u)
    (hu_norm : ∀ i ∈ T, u i ⬝ᵥ u i ≤ ε * c) :
    ∃ (H₁ : Matrix d₁ d₁ ℝ) (uHat : ↥T → d₁ → ℝ),
      sumVecMulVec uHat = 1 ∧
      (∀ i : ↥T, uHat i ⬝ᵥ uHat i ≤ ε) ∧
      (∀ (Q : Finset ↥T) (x : d₁ → ℝ),
        ∑ i ∈ Q, (uHat i ⬝ᵥ (H₁ *ᵥ x)) ^ 2 =
          x ⬝ᵥ finsetSumVecMulVec (Q.map (Function.Embedding.subtype _)) u *ᵥ x) ∧
      (∀ x : d₁ → ℝ, (H₁ *ᵥ x) ⬝ᵥ (H₁ *ᵥ x) = x ⬝ᵥ finsetSumVecMulVec T u *ᵥ x) := by
  classical
  set G₁ : Matrix d₁ d₁ ℝ := finsetSumVecMulVec T u
  have hG₁_pd : G₁.PosDef := posDef_of_smul_one_le hc hu_lo
  set H₁ : Matrix d₁ d₁ ℝ := CFC.sqrt G₁
  have hH₁_symm : H₁ᵀ = H₁ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G₁)).isHermitian.eq
  have hH₁_sq : H₁ * H₁ = G₁ := CFC.sqrt_mul_sqrt_self G₁ hG₁_pd.posSemidef.nonneg
  have hG₁_det : IsUnit G₁.det := (isUnit_iff_isUnit_det G₁).mp hG₁_pd.isUnit
  have hH₁_det : IsUnit H₁.det := by
    rw [← hH₁_sq, det_mul] at hG₁_det
    exact isUnit_of_mul_isUnit_left hG₁_det
  have hH₁_inv_mul : H₁⁻¹ * H₁ = 1 := nonsing_inv_mul H₁ hH₁_det
  have hH₁_mul_inv : H₁ * H₁⁻¹ = 1 := mul_nonsing_inv H₁ hH₁_det
  have hH₁_inv_symm : (H₁⁻¹)ᵀ = H₁⁻¹ := by rw [transpose_nonsing_inv, hH₁_symm]
  let uHat : ↥T → d₁ → ℝ := fun i ↦ H₁⁻¹ *ᵥ u i.val
  have huHat_dot (i : ↥T) (x : d₁ → ℝ) : uHat i ⬝ᵥ (H₁ *ᵥ x) = u i.val ⬝ᵥ x := by
    change (H₁⁻¹ *ᵥ u i.val) ⬝ᵥ (H₁ *ᵥ x) = u i.val ⬝ᵥ x
    calc (H₁⁻¹ *ᵥ u i.val) ⬝ᵥ (H₁ *ᵥ x)
        = (H₁⁻¹ *ᵥ u i.val) ⬝ᵥ (H₁ᵀ *ᵥ x) := by rw [hH₁_symm]
      _ = x ⬝ᵥ (H₁ *ᵥ (H₁⁻¹ *ᵥ u i.val)) := dotProduct_transpose_mulVec H₁ _ x
      _ = x ⬝ᵥ u i.val := by rw [mulVec_mulVec, hH₁_mul_inv, one_mulVec]
      _ = u i.val ⬝ᵥ x := dotProduct_comm x (u i.val)
  have hH₁_norm (x : d₁ → ℝ) : (H₁ *ᵥ x) ⬝ᵥ (H₁ *ᵥ x) = x ⬝ᵥ G₁ *ᵥ x := by
    calc (H₁ *ᵥ x) ⬝ᵥ (H₁ *ᵥ x)
        = (H₁ *ᵥ x) ⬝ᵥ (H₁ᵀ *ᵥ x) := by rw [hH₁_symm]
      _ = x ⬝ᵥ (H₁ *ᵥ (H₁ *ᵥ x)) := dotProduct_transpose_mulVec H₁ _ x
      _ = x ⬝ᵥ G₁ *ᵥ x := by rw [mulVec_mulVec, hH₁_sq]
  have hQ_sum (Q : Finset ↥T) (x : d₁ → ℝ) :
      ∑ i ∈ Q, (uHat i ⬝ᵥ (H₁ *ᵥ x)) ^ 2 =
        x ⬝ᵥ finsetSumVecMulVec (Q.map (Function.Embedding.subtype _)) u *ᵥ x := by
    rw [dotProduct_finsetSumVecMulVec_mulVec, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [huHat_dot]; rfl
  have hiso_quad (y : d₁ → ℝ) : y ⬝ᵥ (sumVecMulVec uHat) *ᵥ y = y ⬝ᵥ (1 : Matrix d₁ d₁ ℝ) *ᵥ y := by
    have hy : H₁ *ᵥ (H₁⁻¹ *ᵥ y) = y := by rw [mulVec_mulVec, hH₁_mul_inv, one_mulVec]
    calc y ⬝ᵥ (sumVecMulVec uHat) *ᵥ y
        = ∑ i : ↥T, (uHat i ⬝ᵥ (H₁ *ᵥ (H₁⁻¹ *ᵥ y))) ^ 2 := by
          rw [hy, dotProduct_sumVecMulVec_mulVec]
      _ = (H₁⁻¹ *ᵥ y) ⬝ᵥ
            finsetSumVecMulVec (Finset.univ.map (Function.Embedding.subtype _)) u *ᵥ
              (H₁⁻¹ *ᵥ y) := hQ_sum Finset.univ (H₁⁻¹ *ᵥ y)
      _ = (H₁⁻¹ *ᵥ y) ⬝ᵥ G₁ *ᵥ (H₁⁻¹ *ᵥ y) := by
          have hmap : Finset.univ.map (Function.Embedding.subtype fun j ↦ j ∈ T) = T := by
            ext j; simp
          rw [hmap]
      _ = y ⬝ᵥ (1 : Matrix d₁ d₁ ℝ) *ᵥ y := by
          rw [← hH₁_norm, hy, one_mulVec]
  refine ⟨H₁, uHat, ?_, ?_, hQ_sum, hH₁_norm⟩
  · refine le_antisymm ?_ ?_
    · rw [real_matrix_le_iff_dotProduct_mulVec (posSemidef_sumVecMulVec uHat).isHermitian
        isHermitian_one]
      exact fun y ↦ (hiso_quad y).le
    · rw [real_matrix_le_iff_dotProduct_mulVec isHermitian_one
        (posSemidef_sumVecMulVec uHat).isHermitian]
      exact fun y ↦ (hiso_quad y).ge
  · intro i
    have hinv_eq : H₁⁻¹ * H₁⁻¹ = G₁⁻¹ := by
      refine (inv_eq_left_inv ?_).symm
      rw [← hH₁_sq, Matrix.mul_assoc, ← Matrix.mul_assoc H₁⁻¹ H₁ H₁, hH₁_inv_mul,
        Matrix.one_mul, hH₁_inv_mul]
    have hG₁_inv_le : G₁⁻¹ ≤ c⁻¹ • (1 : Matrix d₁ d₁ ℝ) := by
      have hc1_pd : (c • (1 : Matrix d₁ d₁ ℝ)).PosDef := PosDef.one.smul hc
      have hpinv := hc1_pd.posSemidef.hermitianPseudoInverse_le_of_range_eq hG₁_pd.posSemidef hu_lo
        (hc1_pd.range_toEuclideanLin_eq_top.trans hG₁_pd.range_toEuclideanLin_eq_top.symm)
      simpa only [hermitianPseudoInverse_of_posDef hG₁_pd, hermitianPseudoInverse_smul,
        hermitianPseudoInverse_of_posDef PosDef.one, inv_one] using hpinv
    have hquad_eq : uHat i ⬝ᵥ uHat i = u i.val ⬝ᵥ G₁⁻¹ *ᵥ u i.val := by
      change (H₁⁻¹ *ᵥ u i.val) ⬝ᵥ (H₁⁻¹ *ᵥ u i.val) = u i.val ⬝ᵥ G₁⁻¹ *ᵥ u i.val
      calc (H₁⁻¹ *ᵥ u i.val) ⬝ᵥ (H₁⁻¹ *ᵥ u i.val)
          = (H₁⁻¹ *ᵥ u i.val) ⬝ᵥ ((H₁⁻¹)ᵀ *ᵥ u i.val) := by rw [hH₁_inv_symm]
        _ = u i.val ⬝ᵥ (H₁⁻¹ *ᵥ (H₁⁻¹ *ᵥ u i.val)) := dotProduct_transpose_mulVec H₁⁻¹ _ (u i.val)
        _ = u i.val ⬝ᵥ G₁⁻¹ *ᵥ u i.val := by rw [mulVec_mulVec, hinv_eq]
    calc uHat i ⬝ᵥ uHat i
        = u i.val ⬝ᵥ G₁⁻¹ *ᵥ u i.val := hquad_eq
      _ ≤ u i.val ⬝ᵥ (c⁻¹ • (1 : Matrix d₁ d₁ ℝ)) *ᵥ u i.val :=
          dotProduct_mulVec_le_of_le_real hG₁_inv_le (u i.val)
      _ = c⁻¹ * (u i.val ⬝ᵥ u i.val) := by
          rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      _ ≤ c⁻¹ * (ε * c) :=
          mul_le_mul_of_nonneg_left (hu_norm i.val i.property) (inv_nonneg.mpr hc.le)
      _ = ε := by field_simp [hc.ne']

private lemma exists_spectral_padding_of_posSemidef_le_one
    {d₂ : Type*} [Fintype d₂] [DecidableEq d₂]
    {Δ : Matrix d₂ d₂ ℝ} (hΔ : Δ.PosSemidef) (hΔ_le : Δ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let M : ℕ := Nat.ceil (1 / ε) + 1
    ∃ g : (d₂ × Fin M) → d₂ → ℝ, sumVecMulVec g = Δ ∧ ∀ p : d₂ × Fin M, g p ⬝ᵥ g p ≤ ε := by
  intro M
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_cast_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hinvM_le : 1 / (M : ℝ) ≤ ε := by
    have hlt : 1 / ε < (M : ℝ) := by
      calc 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
        _ < (Nat.ceil (1 / ε) : ℝ) + 1 := lt_add_one _
        _ = (M : ℝ) := by simp only [M, Nat.cast_add, Nat.cast_one]
    have h1lt : 1 ≤ ε * (M : ℝ) := by linarith [(div_lt_iff₀ hε).mp hlt]
    exact (div_le_iff₀ hM_cast_pos).mpr h1lt
  let hΔH : Δ.IsHermitian := hΔ.isHermitian
  let lam : d₂ → ℝ := hΔH.eigenvalues
  let q : d₂ → d₂ → ℝ := fun b ↦ (hΔH.eigenvectorBasis b).ofLp
  have hq_norm (b : d₂) : q b ⬝ᵥ q b = 1 := by
    have hn : ‖hΔH.eigenvectorBasis b‖ = 1 := hΔH.eigenvectorBasis.orthonormal.1 b
    have hinner : ⟪hΔH.eigenvectorBasis b, hΔH.eigenvectorBasis b⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hinner
  have hlam_nonneg (b : d₂) : 0 ≤ lam b := hΔ.eigenvalues_nonneg b
  have hlam_le_one (b : d₂) : lam b ≤ 1 := by
    have heq : lam b = q b ⬝ᵥ (Δ *ᵥ q b) := by
      simpa only [RCLike.re_to_real, star_trivial] using hΔH.eigenvalues_eq b
    calc lam b = q b ⬝ᵥ (Δ *ᵥ q b) := heq
      _ ≤ q b ⬝ᵥ ((1 : Matrix d₂ d₂ ℝ) *ᵥ q b) := dotProduct_mulVec_le_of_le_real hΔ_le (q b)
      _ = 1 := by rw [one_mulVec, hq_norm]
  have hspec : Δ = ∑ b : d₂, lam b • Matrix.vecMulVec (q b) (q b) := by
    have hst := hΔH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    have hstar : star (hΔH.eigenvectorUnitary : Matrix d₂ d₂ ℝ) =
        (hΔH.eigenvectorUnitary : Matrix d₂ d₂ ℝ)ᵀ :=
      conjTranspose_eq_transpose_of_trivial _
    rw [hstar] at hst
    ext a₁ a₂
    rw [hst, Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.mul_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
      transpose_apply, IsHermitian.eigenvectorUnitary_apply]
    change (hΔH.eigenvectorBasis b).ofLp a₁ * hΔH.eigenvalues b *
        (hΔH.eigenvectorBasis b).ofLp a₂ =
      hΔH.eigenvalues b *
        ((hΔH.eigenvectorBasis b).ofLp a₁ * (hΔH.eigenvectorBasis b).ofLp a₂)
    ring
  let g : (d₂ × Fin M) → d₂ → ℝ := fun p ↦ Real.sqrt (lam p.1 / M) • q p.1
  refine ⟨g, ?_, ?_⟩
  · rw [sumVecMulVec_def, Fintype.sum_prod_type, hspec]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hdiv_nn : 0 ≤ lam b / (M : ℝ) := div_nonneg (hlam_nonneg b) hM_cast_pos.le
    have hsq : Real.sqrt (lam b / M) * Real.sqrt (lam b / M) = lam b / (M : ℝ) :=
      Real.mul_self_sqrt hdiv_nn
    have houter (m : Fin M) :
        Matrix.vecMulVec (g (b, m)) (star (g (b, m))) =
          (lam b / (M : ℝ)) • Matrix.vecMulVec (q b) (q b) := by
      ext a₁ a₂
      simp only [g, star_trivial, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      calc Real.sqrt (lam b / M) * q b a₁ * (Real.sqrt (lam b / M) * q b a₂)
          = (Real.sqrt (lam b / M) * Real.sqrt (lam b / M)) * (q b a₁ * q b a₂) := by ring
        _ = (lam b / (M : ℝ)) * (q b a₁ * q b a₂) := by rw [hsq]
    simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hM_cast_pos.ne']
  · rintro ⟨b, m⟩
    have hdiv_nn : 0 ≤ lam b / (M : ℝ) := div_nonneg (hlam_nonneg b) hM_cast_pos.le
    calc g (b, m) ⬝ᵥ g (b, m)
        = (Real.sqrt (lam b / M) * Real.sqrt (lam b / M)) * (q b ⬝ᵥ q b) := by
          simp only [g, dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_assoc]
      _ = lam b / (M : ℝ) := by rw [Real.mul_self_sqrt hdiv_nn, hq_norm, mul_one]
      _ ≤ 1 / (M : ℝ) := div_le_div_of_nonneg_right (hlam_le_one b) hM_cast_pos.le
      _ ≤ ε := hinvM_le

private lemma sum_filter_inl_eq_of_inr_zero {α β : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq β] (P : Finset (α ⊕ β)) (f : α ⊕ β → ℝ)
    (hinr : ∀ b : β, f (Sum.inr b) = 0) :
    ∑ k ∈ P, f k = ∑ a ∈ Finset.univ.filter (fun a : α ↦ Sum.inl a ∈ P), f (Sum.inl a) := by
  let emb : α ↪ α ⊕ β := ⟨Sum.inl, Sum.inl_injective⟩
  have heq : ∑ a ∈ Finset.univ.filter (fun a : α ↦ Sum.inl a ∈ P), f (Sum.inl a) =
      ∑ k ∈ (Finset.univ.filter (fun a : α ↦ Sum.inl a ∈ P)).map emb, f k := by
    rw [Finset.sum_map]
    rfl
  rw [heq]
  symm
  refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hk
    exact (Finset.mem_filter.mp ha).2
  · rcases k with a | b
    · exfalso
      apply hnot
      exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hk⟩, rfl⟩
    · exact hinr b

private lemma sum_filter_inl_le_of_nonneg {α β : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq β] (P : Finset (α ⊕ β)) (f : α ⊕ β → ℝ)
    (hnn : ∀ k : α ⊕ β, 0 ≤ f k) :
    ∑ a ∈ Finset.univ.filter (fun a : α ↦ Sum.inl a ∈ P), f (Sum.inl a) ≤ ∑ k ∈ P, f k := by
  let emb : α ↪ α ⊕ β := ⟨Sum.inl, Sum.inl_injective⟩
  have heq : ∑ a ∈ Finset.univ.filter (fun a : α ↦ Sum.inl a ∈ P), f (Sum.inl a) =
      ∑ k ∈ (Finset.univ.filter (fun a : α ↦ Sum.inl a ∈ P)).map emb, f k := by
    rw [Finset.sum_map]
    rfl
  rw [heq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ hnn k
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hk
  exact (Finset.mem_filter.mp ha).2

/-- **One-step real two-block spectral bipartition.** Given a subset `T : Finset ι`, vector
families `u : ι → d₁ → ℝ` and `w : ι → d₂ → ℝ`, and parameters `0 < c`, `0 < C`, `0 < ε`, and
`0 < δ < 1` such that `c • 1 ≤ finsetSumVecMulVec T u`, `finsetSumVecMulVec T w ≤ C • 1`, and every
`i ∈ T` satisfies `u i ⬝ᵥ u i ≤ ε * c` and `w i ⬝ᵥ w i ≤ ε * C`, there exists `T' ⊆ T` of at most
half the cardinality (`2 * T'.card ≤ T.card`) preserving the lower Loewner bound within factor
`1 / 2 - 10 * √(ε / δ)` and the upper Loewner bound within factor
`(1 / 2 + 10 * √(ε / δ)) / (1 - δ)`. -/
theorem exists_two_block_bipartition
    {ι d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (T : Finset ι) (u : ι → d₁ → ℝ) (w : ι → d₂ → ℝ)
    {c C ε δ : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hu_lo : c • (1 : Matrix d₁ d₁ ℝ) ≤ finsetSumVecMulVec T u)
    (hw_hi : finsetSumVecMulVec T w ≤ C • (1 : Matrix d₂ d₂ ℝ))
    (hu_norm : ∀ i ∈ T, u i ⬝ᵥ u i ≤ ε * c)
    (hw_norm : ∀ i ∈ T, w i ⬝ᵥ w i ≤ ε * C) :
    ∃ T' : Finset ι, T' ⊆ T ∧ 2 * T'.card ≤ T.card ∧
      ((1 / 2 - 10 * Real.sqrt (ε / δ)) * c) • (1 : Matrix d₁ d₁ ℝ) ≤
        finsetSumVecMulVec T' u ∧
      finsetSumVecMulVec T' w ≤
        (((1 / 2 + 10 * Real.sqrt (ε / δ)) / (1 - δ)) * C) • (1 : Matrix d₂ d₂ ℝ) := by
  classical
  obtain ⟨H₁, uHat, huHat_iso, huHat_norm, huHat_sub, hH₁_norm⟩ :=
    exists_isotropic_normalization_of_smul_one_le T u hc hu_lo hu_norm
  have h1sub : 0 < 1 - δ := sub_pos.mpr hδ1
  let wHat : ↥T → d₂ → ℝ := fun i ↦ (1 / Real.sqrt C) • w i.val
  have hsqrtC_sq : (1 / Real.sqrt C) * (1 / Real.sqrt C) = C⁻¹ := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hC.le, one_div]
  have hwHat_norm (i : ↥T) : wHat i ⬝ᵥ wHat i ≤ ε := by
    calc wHat i ⬝ᵥ wHat i
        = ((1 / Real.sqrt C) * (1 / Real.sqrt C)) * (w i.val ⬝ᵥ w i.val) := by
          simp only [wHat, dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_assoc]
      _ = C⁻¹ * (w i.val ⬝ᵥ w i.val) := by rw [hsqrtC_sq]
      _ ≤ C⁻¹ * (ε * C) :=
          mul_le_mul_of_nonneg_left (hw_norm i.val i.property) (inv_nonneg.mpr hC.le)
      _ = ε := by field_simp [hC.ne']
  set S₂ : Matrix d₂ d₂ ℝ := sumVecMulVec wHat
  have hS₂_quad (y : d₂ → ℝ) : y ⬝ᵥ S₂ *ᵥ y = C⁻¹ * (y ⬝ᵥ finsetSumVecMulVec T w *ᵥ y) := by
    rw [dotProduct_sumVecMulVec_mulVec, dotProduct_finsetSumVecMulVec_mulVec, Finset.mul_sum,
      ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [wHat, smul_dotProduct, smul_eq_mul]
    calc (1 / Real.sqrt C * (w i.val ⬝ᵥ y)) ^ 2
        = ((1 / Real.sqrt C) * (1 / Real.sqrt C)) * (w i.val ⬝ᵥ y) ^ 2 := by ring
      _ = C⁻¹ * (w i.val ⬝ᵥ y) ^ 2 := by rw [hsqrtC_sq]
  have hS₂_le_one : S₂ ≤ (1 : Matrix d₂ d₂ ℝ) := by
    rw [real_matrix_le_iff_dotProduct_mulVec (posSemidef_sumVecMulVec wHat).isHermitian
      isHermitian_one]
    intro y
    have hy := dotProduct_mulVec_le_of_le_real hw_hi y
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hy
    calc y ⬝ᵥ S₂ *ᵥ y = C⁻¹ * (y ⬝ᵥ finsetSumVecMulVec T w *ᵥ y) := hS₂_quad y
      _ ≤ C⁻¹ * (C * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hC.le)
      _ = y ⬝ᵥ (1 : Matrix d₂ d₂ ℝ) *ᵥ y := by rw [one_mulVec]; field_simp [hC.ne']
  set θ : ℝ := Real.sqrt (1 - δ)
  have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ_sq : θ ^ 2 = 1 - δ := Real.sq_sqrt h1sub.le
  have hθ_le : θ ≤ 1 - δ / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  set Δ : Matrix d₂ d₂ ℝ := (1 : Matrix d₂ d₂ ℝ) - (1 - δ) • S₂
  have hΔ_psd : Δ.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_one.sub (by
        rw [IsHermitian, conjTranspose_smul, star_trivial,
          (posSemidef_sumVecMulVec wHat).isHermitian.eq])) fun y ↦ ?_
    have hy1 := dotProduct_mulVec_le_of_le_real hS₂_le_one y
    have hy0 : 0 ≤ y ⬝ᵥ y := dotProduct_self_star_nonneg y
    rw [one_mulVec] at hy1
    simp only [Δ, star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    nlinarith
  have hΔ_le_one : Δ ≤ 1 := by
    rw [Matrix.le_iff]
    have hsub : (1 : Matrix d₂ d₂ ℝ) - Δ = (1 - δ) • S₂ := sub_sub_cancel _ _
    rw [hsub]
    exact (posSemidef_sumVecMulVec wHat).smul h1sub.le
  obtain ⟨g, hg_sum, hg_norm⟩ := exists_spectral_padding_of_posSemidef_le_one hΔ_psd hΔ_le_one hε
  let M : ℕ := Nat.ceil (1 / ε) + 1
  let v : (↥T ⊕ (d₂ × Fin M)) → (d₁ ⊕ d₂) → ℝ
    | Sum.inl i => Sum.elim (uHat i) (θ • wHat i)
    | Sum.inr p => Sum.elim 0 (g p)
  set A : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ := sumVecMulVec v
  have hv_dot_inl (i : ↥T) (z : (d₁ ⊕ d₂) → ℝ) :
      v (Sum.inl i) ⬝ᵥ z = uHat i ⬝ᵥ (z ∘ Sum.inl) + θ * (wHat i ⬝ᵥ (z ∘ Sum.inr)) := by
    simp [v, dotProduct, Fintype.sum_sum_type, Finset.mul_sum, mul_assoc]
  have hv_dot_inr (p : d₂ × Fin M) (z : (d₁ ⊕ d₂) → ℝ) :
      v (Sum.inr p) ⬝ᵥ z = g p ⬝ᵥ (z ∘ Sum.inr) := by
    simp [v, dotProduct, Fintype.sum_sum_type]
  have hblock1_sum (x : d₁ → ℝ) : ∑ i : ↥T, (uHat i ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := by
    rw [← dotProduct_sumVecMulVec_mulVec, huHat_iso, one_mulVec]
  have hblock2_sum (y : d₂ → ℝ) :
      θ ^ 2 * (∑ i : ↥T, (wHat i ⬝ᵥ y) ^ 2) + (∑ p : d₂ × Fin M, (g p ⬝ᵥ y) ^ 2) = y ⬝ᵥ y := by
    rw [← dotProduct_sumVecMulVec_mulVec, ← dotProduct_sumVecMulVec_mulVec, hg_sum, hθ_sq]
    simp only [Δ, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  have hsum_norm (z : (d₁ ⊕ d₂) → ℝ) :
      (z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) + (z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) = z ⬝ᵥ z := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hA_lo : (δ / 2) • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ) ≤ A := by
    rw [real_matrix_le_iff_dotProduct_mulVec (isHermitian_real_smul_one _)
      (posSemidef_sumVecMulVec v).isHermitian]
    intro z
    let x : d₁ → ℝ := z ∘ Sum.inl
    let y : d₂ → ℝ := z ∘ Sum.inr
    have hpt (i : ↥T) :
        (1 - θ) * (uHat i ⬝ᵥ x) ^ 2 + θ ^ 2 * (wHat i ⬝ᵥ y) ^ 2 - θ * (wHat i ⬝ᵥ y) ^ 2 ≤
          (v (Sum.inl i) ⬝ᵥ z) ^ 2 := by
      rw [hv_dot_inl]
      have hsq : 0 ≤ θ * (uHat i ⬝ᵥ x + wHat i ⬝ᵥ y) ^ 2 :=
        mul_nonneg hθ_nn (sq_nonneg _)
      linarith
    have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have hS₂_y : ∑ i : ↥T, (wHat i ⬝ᵥ y) ^ 2 ≤ y ⬝ᵥ y := by
      rw [← dotProduct_sumVecMulVec_mulVec]
      simpa only [one_mulVec] using dotProduct_mulVec_le_of_le_real hS₂_le_one y
    have hg_nn : 0 ≤ ∑ p : d₂ × Fin M, (g p ⬝ᵥ y) ^ 2 :=
      Finset.sum_nonneg fun p _ ↦ sq_nonneg _
    have hx_nn : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
    have hy_nn : 0 ≤ y ⬝ᵥ y := dotProduct_self_star_nonneg y
    rw [dotProduct_sumVecMulVec_mulVec, Fintype.sum_sum_type]
    simp_rw [hv_dot_inr]
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← hsum_norm z]
    change (δ / 2) * (x ⬝ᵥ x + y ⬝ᵥ y) ≤
      (∑ i : ↥T, (v (Sum.inl i) ⬝ᵥ z) ^ 2) + ∑ p : d₂ × Fin M, (g p ⬝ᵥ y) ^ 2
    have hb1 := hblock1_sum x
    have hb2 := hblock2_sum y
    nlinarith
  have hA_hi : A ≤ (2 : ℝ) • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ) := by
    rw [real_matrix_le_iff_dotProduct_mulVec (posSemidef_sumVecMulVec v).isHermitian
      (isHermitian_real_smul_one _)]
    intro z
    let x : d₁ → ℝ := z ∘ Sum.inl
    let y : d₂ → ℝ := z ∘ Sum.inr
    have hpt (i : ↥T) :
        (v (Sum.inl i) ⬝ᵥ z) ^ 2 ≤ 2 * (uHat i ⬝ᵥ x) ^ 2 + 2 * (θ ^ 2 * (wHat i ⬝ᵥ y) ^ 2) := by
      rw [hv_dot_inl]
      nlinarith [sq_nonneg (uHat i ⬝ᵥ x - θ * (wHat i ⬝ᵥ y))]
    have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have hg_nn : 0 ≤ ∑ p : d₂ × Fin M, (g p ⬝ᵥ y) ^ 2 :=
      Finset.sum_nonneg fun p _ ↦ sq_nonneg _
    rw [dotProduct_sumVecMulVec_mulVec, Fintype.sum_sum_type]
    simp_rw [hv_dot_inr]
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← hsum_norm z]
    change (∑ i : ↥T, (v (Sum.inl i) ⬝ᵥ z) ^ 2) + ∑ p : d₂ × Fin M, (g p ⬝ᵥ y) ^ 2 ≤
      2 * (x ⬝ᵥ x + y ⬝ᵥ y)
    have hb1 := hblock1_sum x
    have hb2 := hblock2_sum y
    linarith
  have hpinv_hi :
      A.hermitianPseudoInverse ≤ (2 / δ) • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ) := by
    obtain ⟨-, hhi⟩ := hermitianPseudoInverse_bounds_of_smul_le_of_le
      (by positivity : 0 < δ / 2) (by norm_num : (0 : ℝ) < 2) hA_lo hA_hi
    simpa only [hermitianPseudoInverse_of_posDef PosDef.one, inv_one, inv_div] using hhi
  have hv_norm_le (k : ↥T ⊕ (d₂ × Fin M)) : v k ⬝ᵥ v k ≤ 2 * ε := by
    rcases k with i | p
    · have h1 := huHat_norm i
      have h2 := hwHat_norm i
      have h3 : v (Sum.inl i) ⬝ᵥ v (Sum.inl i) =
          uHat i ⬝ᵥ uHat i + θ ^ 2 * (wHat i ⬝ᵥ wHat i) := by
        simp only [v, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hw_nn : 0 ≤ wHat i ⬝ᵥ wHat i := dotProduct_self_star_nonneg _
      rw [h3, hθ_sq]
      nlinarith
    · have hp := hg_norm p
      have h3 : v (Sum.inr p) ⬝ᵥ v (Sum.inr p) = g p ⬝ᵥ g p := by
        simp [v, dotProduct, Fintype.sum_sum_type]
      linarith
  set α : ℝ := 4 * ε / δ
  have hα_nn : 0 ≤ α := by positivity
  have hsqrt_α : 5 * Real.sqrt α = 10 * Real.sqrt (ε / δ) := by
    have heq : α = 4 * (ε / δ) := mul_div_assoc 4 ε δ
    rw [heq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hlev (k : ↥T ⊕ (d₂ × Fin M)) : v k ⬝ᵥ A.hermitianPseudoInverse *ᵥ v k ≤ α := by
    calc v k ⬝ᵥ A.hermitianPseudoInverse *ᵥ v k
        ≤ v k ⬝ᵥ ((2 / δ) • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ)) *ᵥ v k :=
          dotProduct_mulVec_le_of_le_real hpinv_hi (v k)
      _ = (2 / δ) * (v k ⬝ᵥ v k) := by rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      _ ≤ (2 / δ) * (2 * ε) := mul_le_mul_of_nonneg_left (hv_norm_le k) (by positivity)
      _ = α := by ring
  obtain ⟨P₁, P₂, hdisj, hcov, hquad⟩ := srivastava_spectral_partition_quadForm v hα_nn hlev
  let subEmb : ↥T ↪ ι := Function.Embedding.subtype _
  let QOf : Finset (↥T ⊕ (d₂ × Fin M)) → Finset ↥T :=
    fun P ↦ Finset.univ.filter (fun i : ↥T ↦ Sum.inl i ∈ P)
  have hQ_disj : Disjoint (QOf P₁) (QOf P₂) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hQ_union : QOf P₁ ∪ QOf P₂ = Finset.univ := by
    ext i
    simp only [QOf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hcov (Sum.inl i)
  have hQ_card_sum : (QOf P₁).card + (QOf P₂).card = T.card := by
    rw [← Finset.card_union_of_disjoint hQ_disj, hQ_union, Finset.card_univ, Fintype.card_coe]
  suffices hfinish : ∀ P : Finset (↥T ⊕ (d₂ × Fin M)),
      2 * (QOf P).card ≤ T.card →
      (∀ z : (d₁ ⊕ d₂) → ℝ,
        (1 / 2 - 5 * Real.sqrt α) * (z ⬝ᵥ A *ᵥ z) ≤ ∑ k ∈ P, (v k ⬝ᵥ z) ^ 2 ∧
          ∑ k ∈ P, (v k ⬝ᵥ z) ^ 2 ≤ (1 / 2 + 5 * Real.sqrt α) * (z ⬝ᵥ A *ᵥ z)) →
      ∃ T' : Finset ι, T' ⊆ T ∧ 2 * T'.card ≤ T.card ∧
        ((1 / 2 - 10 * Real.sqrt (ε / δ)) * c) • (1 : Matrix d₁ d₁ ℝ) ≤
          finsetSumVecMulVec T' u ∧
        finsetSumVecMulVec T' w ≤
          (((1 / 2 + 10 * Real.sqrt (ε / δ)) / (1 - δ)) * C) • (1 : Matrix d₂ d₂ ℝ) by
    by_cases hcard₁ : 2 * (QOf P₁).card ≤ T.card
    · exact hfinish P₁ hcard₁ fun z ↦ (hquad z).1
    · exact hfinish P₂ (by omega) fun z ↦ (hquad z).2
  intro P hP_card hP_quad
  let Q : Finset ↥T := QOf P
  let T' : Finset ι := Q.map subEmb
  refine ⟨T', ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    exact i.property
  · rw [Finset.card_map]
    exact hP_card
  · rw [real_matrix_le_iff_dotProduct_mulVec (isHermitian_real_smul_one _)
      (posSemidef_finsetSumVecMulVec T' u).isHermitian]
    intro x
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    by_cases hβ : 0 ≤ 1 / 2 - 10 * Real.sqrt (ε / δ)
    · let z : (d₁ ⊕ d₂) → ℝ := Sum.elim (H₁ *ᵥ x) 0
      have hAz : z ⬝ᵥ A *ᵥ z = x ⬝ᵥ finsetSumVecMulVec T u *ᵥ x := by
        rw [dotProduct_sumVecMulVec_mulVec, Fintype.sum_sum_type]
        have hinr : (∑ p : d₂ × Fin M, (v (Sum.inr p) ⬝ᵥ z) ^ 2) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by simp [z, hv_dot_inr]
        have hinl : (∑ i : ↥T, (v (Sum.inl i) ⬝ᵥ z) ^ 2) = (H₁ *ᵥ x) ⬝ᵥ (H₁ *ᵥ x) := by
          rw [← hblock1_sum (H₁ *ᵥ x)]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [z, hv_dot_inl]
        rw [hinr, add_zero, hinl, hH₁_norm]
      have hPz : (∑ k ∈ P, (v k ⬝ᵥ z) ^ 2) = x ⬝ᵥ finsetSumVecMulVec T' u *ᵥ x := by
        rw [sum_filter_inl_eq_of_inr_zero P (fun k ↦ (v k ⬝ᵥ z) ^ 2)
          (fun p ↦ by simp [z, hv_dot_inr])]
        change ∑ i ∈ Q, (v (Sum.inl i) ⬝ᵥ z) ^ 2 = x ⬝ᵥ finsetSumVecMulVec T' u *ᵥ x
        rw [← huHat_sub Q x]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [z, hv_dot_inl]
      have hstep := (hP_quad z).1
      rw [hsqrt_α, hAz, hPz] at hstep
      have hcx : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ finsetSumVecMulVec T u *ᵥ x := by
        simpa only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using
          dotProduct_mulVec_le_of_le_real hu_lo x
      calc ((1 / 2 - 10 * Real.sqrt (ε / δ)) * c) * (x ⬝ᵥ x)
          = (1 / 2 - 10 * Real.sqrt (ε / δ)) * (c * (x ⬝ᵥ x)) := by ring
        _ ≤ (1 / 2 - 10 * Real.sqrt (ε / δ)) * (x ⬝ᵥ finsetSumVecMulVec T u *ᵥ x) :=
            mul_le_mul_of_nonneg_left hcx hβ
        _ ≤ x ⬝ᵥ finsetSumVecMulVec T' u *ᵥ x := hstep
    · push Not at hβ
      have hx_nn : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
      have hT'_nn : 0 ≤ x ⬝ᵥ finsetSumVecMulVec T' u *ᵥ x := by
        simpa only [star_trivial] using
          (posSemidef_finsetSumVecMulVec T' u).dotProduct_mulVec_nonneg x
      have hneg : (1 / 2 - 10 * Real.sqrt (ε / δ)) * c ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hβ.le hc.le
      exact (mul_nonpos_of_nonpos_of_nonneg hneg hx_nn).trans hT'_nn
  · rw [real_matrix_le_iff_dotProduct_mulVec (posSemidef_finsetSumVecMulVec T' w).isHermitian
      (isHermitian_real_smul_one _)]
    intro y
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    let z : (d₁ ⊕ d₂) → ℝ := Sum.elim 0 y
    have hAz : z ⬝ᵥ A *ᵥ z = y ⬝ᵥ y := by
      rw [dotProduct_sumVecMulVec_mulVec, Fintype.sum_sum_type, ← hblock2_sum y, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hd : v (Sum.inl i) ⬝ᵥ z = θ * (wHat i ⬝ᵥ y) := by simp [z, hv_dot_inl]
        rw [hd]
        ring
      · exact Finset.sum_congr rfl fun p _ ↦ by simp [z, hv_dot_inr]
    have hPz_lo :
        ((1 - δ) * C⁻¹) * (y ⬝ᵥ finsetSumVecMulVec T' w *ᵥ y) ≤ ∑ k ∈ P, (v k ⬝ᵥ z) ^ 2 := by
      refine le_trans ?_ (sum_filter_inl_le_of_nonneg P (fun k ↦ (v k ⬝ᵥ z) ^ 2)
        fun k ↦ sq_nonneg _)
      change ((1 - δ) * C⁻¹) * (y ⬝ᵥ finsetSumVecMulVec T' w *ᵥ y) ≤
        ∑ i ∈ Q, (v (Sum.inl i) ⬝ᵥ z) ^ 2
      rw [dotProduct_finsetSumVecMulVec_mulVec, Finset.sum_map, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hd : v (Sum.inl i) ⬝ᵥ z = θ * ((1 / Real.sqrt C) * (w i.val ⬝ᵥ y)) := by
        simp [z, hv_dot_inl, wHat, smul_dotProduct, smul_eq_mul]
      change ((1 - δ) * C⁻¹) * (w i.val ⬝ᵥ y) ^ 2 = (v (Sum.inl i) ⬝ᵥ z) ^ 2
      rw [hd]
      symm
      calc (θ * ((1 / Real.sqrt C) * (w i.val ⬝ᵥ y))) ^ 2
          = θ ^ 2 * ((1 / Real.sqrt C) * (1 / Real.sqrt C)) * (w i.val ⬝ᵥ y) ^ 2 := by ring
        _ = (1 - δ) * C⁻¹ * (w i.val ⬝ᵥ y) ^ 2 := by rw [hθ_sq, hsqrtC_sq]
    have hstep := hPz_lo.trans (hP_quad z).2
    rw [hsqrt_α, hAz] at hstep
    have hpos_scale : 0 < C / (1 - δ) := div_pos hC h1sub
    have hmul := mul_le_mul_of_nonneg_left hstep hpos_scale.le
    calc y ⬝ᵥ finsetSumVecMulVec T' w *ᵥ y
        = (C / (1 - δ)) * (((1 - δ) * C⁻¹) * (y ⬝ᵥ finsetSumVecMulVec T' w *ᵥ y)) := by
          field_simp [hC.ne', h1sub.ne']
      _ ≤ (C / (1 - δ)) * ((1 / 2 + 10 * Real.sqrt (ε / δ)) * (y ⬝ᵥ y)) := hmul
      _ = ((1 / 2 + 10 * Real.sqrt (ε / δ)) / (1 - δ) * C) * (y ⬝ᵥ y) := by ring

end TwoBlockBipartition

/-! ### 3. Iterated `K`-Step Real Two-Block Subsampling -/

section IteratedRealSubsampling

private lemma one_sub_sum_le_prod_one_sub {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a ≤ 1) :
    1 - ∑ a ∈ s, f a ≤ ∏ a ∈ s, (1 - f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : 0 ≤ 1 - f a := sub_nonneg.mpr (h1 a (Finset.mem_insert_self a s))
    have hs0 : 0 ≤ ∑ b ∈ s, f b :=
      Finset.sum_nonneg fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb)
    have hih : 1 - ∑ b ∈ s, f b ≤ ∏ b ∈ s, (1 - f b) :=
      ih (fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ h1 b (Finset.mem_insert_of_mem hb))
    calc 1 - (f a + ∑ b ∈ s, f b)
        ≤ (1 - f a) * (1 - ∑ b ∈ s, f b) := by nlinarith
      _ ≤ (1 - f a) * ∏ b ∈ s, (1 - f b) := mul_le_mul_of_nonneg_left hih ha1

private lemma one_le_prod_of_one_le {α : Type*} (s : Finset α) (f : α → ℝ)
    (h1 : ∀ a ∈ s, 1 ≤ f a) :
    1 ≤ ∏ a ∈ s, f a :=
  Finset.prod_induction f (fun x ↦ 1 ≤ x) (fun _ _ ha hb ↦ by nlinarith) le_rfl h1

private lemma prod_le_one_of_bounds {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a ≤ 1) :
    ∏ a ∈ s, f a ≤ 1 :=
  (Finset.prod_induction f (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨by nlinarith, by nlinarith⟩) ⟨by norm_num, le_rfl⟩
    (fun a ha ↦ ⟨h0 a ha, h1 a ha⟩)).2

private lemma sum_four_fifths_pow_succ_le_four (K : ℕ) :
    ∑ m ∈ Finset.range K, (4 / 5 : ℝ) ^ (m + 1) ≤ 4 := by
  have heq : ∑ m ∈ Finset.range K, (4 / 5 : ℝ) ^ (m + 1) = 4 * (1 - (4 / 5 : ℝ) ^ K) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hpow_nn : 0 ≤ (4 / 5 : ℝ) ^ K := by positivity
  linarith

private lemma sum_four_fifths_pow_sub_le_four {K t : ℕ} (ht : t ≤ K) :
    ∑ j ∈ Finset.range t, (4 / 5 : ℝ) ^ (K - j) ≤ 4 := by
  let f : ℕ → ℕ := fun j ↦ if j < K then K - 1 - j else K + j
  let emb : ℕ ↪ ℕ :=
    ⟨f, by
      intro i j hij
      dsimp only [f] at hij
      split_ifs at hij <;> omega⟩
  have hemb (j : ℕ) : emb j = if j < K then K - 1 - j else K + j := rfl
  have hsub : (Finset.range t).map emb ⊆ Finset.range K := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm
    rw [Finset.mem_range] at hj ⊢
    rw [hemb]
    split_ifs <;> omega
  calc ∑ j ∈ Finset.range t, (4 / 5 : ℝ) ^ (K - j)
      = ∑ j ∈ Finset.range t, (4 / 5 : ℝ) ^ (emb j + 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hjK : j < K := lt_of_lt_of_le hj ht
        rw [hemb, ite_eq_left_iff.mpr fun h ↦ absurd hjK h]
        congr 1
        omega
    _ = ∑ m ∈ (Finset.range t).map emb, (4 / 5 : ℝ) ^ (m + 1) :=
        (Finset.sum_map (Finset.range t) emb fun m ↦ (4 / 5 : ℝ) ^ (m + 1)).symm
    _ ≤ ∑ m ∈ Finset.range K, (4 / 5 : ℝ) ^ (m + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ 4 := sum_four_fifths_pow_succ_le_four K

private noncomputable def twoBlockLowerProd (K t : ℕ) : ℝ :=
  (3 / 4 : ℝ) * ∏ j ∈ Finset.range t, (1 - (1 / 16 : ℝ) * (4 / 5 : ℝ) ^ (K - j))

private noncomputable def twoBlockUpperProd (K t : ℕ) : ℝ :=
  ∏ j ∈ Finset.range t, (1 + (1 / 8 : ℝ) * (4 / 5 : ℝ) ^ (K - j))

private lemma twoBlockProd_bounds {K t : ℕ} (ht : t ≤ K) :
    1 / 2 ≤ twoBlockLowerProd K t ∧ twoBlockLowerProd K t ≤ 3 / 4 ∧
      1 ≤ twoBlockUpperProd K t ∧ twoBlockUpperProd K t ≤ 2 := by
  have hpow_le_one (n : ℕ) : (4 / 5 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hgeom := sum_four_fifths_pow_sub_le_four ht
  have hlo : 1 / 2 ≤ twoBlockLowerProd K t := by
    rw [twoBlockLowerProd]
    have hprod := one_sub_sum_le_prod_one_sub (Finset.range t)
      (fun j ↦ (1 / 16 : ℝ) * (4 / 5 : ℝ) ^ (K - j))
      (fun j _ ↦ by positivity)
      (fun j _ ↦ by linarith [hpow_le_one (K - j)])
    rw [← Finset.mul_sum] at hprod
    nlinarith
  have hlo_hi : twoBlockLowerProd K t ≤ 3 / 4 := by
    rw [twoBlockLowerProd]
    have hp := prod_le_one_of_bounds (Finset.range t)
      (fun j ↦ 1 - (1 / 16 : ℝ) * (4 / 5 : ℝ) ^ (K - j))
      (fun j _ ↦ by linarith [hpow_le_one (K - j)])
      (fun j _ ↦ by linarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (K - j) by positivity])
    linarith
  have hup_ge_one : 1 ≤ twoBlockUpperProd K t :=
    one_le_prod_of_one_le (Finset.range t) _ fun j _ ↦
      by linarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (K - j) by positivity]
  have hup_le_two : twoBlockUpperProd K t ≤ 2 := by
    let b : ℕ → ℝ := fun j ↦ (1 / 8 : ℝ) * (4 / 5 : ℝ) ^ (K - j)
    have hb_prod :
        twoBlockUpperProd K t * (∏ j ∈ Finset.range t, (1 - b j)) ≤ 1 := by
      rw [twoBlockUpperProd, ← Finset.prod_mul_distrib]
      refine prod_le_one_of_bounds (Finset.range t) _ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
      · have hbj : b j ≤ 1 / 8 := by dsimp [b]; linarith [hpow_le_one (K - j)]
        have hbj0 : 0 ≤ b j := by dsimp [b]; positivity
        change 0 ≤ (1 + b j) * (1 - b j)
        nlinarith
      · change (1 + b j) * (1 - b j) ≤ 1
        nlinarith [sq_nonneg (b j)]
    have hb_lo := one_sub_sum_le_prod_one_sub (Finset.range t) b
      (fun j _ ↦ by dsimp [b]; positivity)
      (fun j _ ↦ by dsimp [b]; linarith [hpow_le_one (K - j)])
    have hb_sum : ∑ j ∈ Finset.range t, b j ≤ 1 / 2 := by
      dsimp [b]
      rw [← Finset.mul_sum]
      linarith
    have hup_nn : 0 ≤ twoBlockUpperProd K t := by linarith
    nlinarith
  exact ⟨hlo, hlo_hi, hup_ge_one, hup_le_two⟩

private lemma twoBlock_step_arith {B_real : ℕ} (hB : 1 ≤ B_real) (k : ℕ) :
    let m₀ : ℕ := 128 * 320 ^ 2 * B_real
    let ε : ℝ := (2 * B_real : ℝ) / (2 ^ k * m₀ : ℕ)
    let δ : ℝ := (1 / 64 : ℝ) * (25 / 32 : ℝ) ^ k
    0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      Real.sqrt (ε / δ) = (1 / 320 : ℝ) * (4 / 5 : ℝ) ^ k ∧
      (1 / 2 + 10 * Real.sqrt (ε / δ)) / (1 - δ) ≤ (1 + (1 / 8 : ℝ) * (4 / 5 : ℝ) ^ k) / 2 := by
  intro m₀ ε δ
  have hB_pos : (0 : ℝ) < (B_real : ℝ) := Nat.cast_pos.mpr hB
  have hm₀_pos : 0 < m₀ := by dsimp [m₀]; positivity
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact div_pos (by positivity) (Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos k) hm₀_pos))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hr_le : (25 / 32 : ℝ) ^ k ≤ (4 / 5 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hr45_le_one : (4 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr45_nn : 0 ≤ (4 / 5 : ℝ) ^ k := by positivity
  have hδ_le_r : δ ≤ (1 / 64 : ℝ) * (4 / 5 : ℝ) ^ k := by dsimp [δ]; linarith
  have hδ_lt_one : δ < 1 := by linarith
  have hquot : ε / δ = ((1 / 320 : ℝ) * (4 / 5 : ℝ) ^ k) ^ 2 := by
    have hden : ((2 ^ k * m₀ : ℕ) : ℝ) = (2 : ℝ) ^ k * (128 * 320 ^ 2 * (B_real : ℝ)) := by
      dsimp [m₀]; push_cast; ring
    have h2pow : (2 : ℝ) ^ k * (25 / 32 : ℝ) ^ k = ((5 / 4 : ℝ) ^ 2) ^ k := by
      rw [← mul_pow]
      congr 1
      norm_num
    have h54_inv : (((5 / 4 : ℝ) ^ 2) ^ k)⁻¹ = ((4 / 5 : ℝ) ^ k) ^ 2 := by
      rw [← inv_pow, show ((5 / 4 : ℝ) ^ 2)⁻¹ = (4 / 5 : ℝ) ^ 2 by norm_num, pow_right_comm]
    dsimp [ε, δ]
    rw [hden]
    have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h25ne : (25 / 32 : ℝ) ^ k ≠ 0 := by positivity
    calc (2 * (B_real : ℝ)) / ((2 : ℝ) ^ k * (128 * 320 ^ 2 * (B_real : ℝ))) /
            ((1 / 64 : ℝ) * (25 / 32 : ℝ) ^ k)
        = (1 / 320 : ℝ) ^ 2 * ((2 : ℝ) ^ k * (25 / 32 : ℝ) ^ k)⁻¹ := by
          field_simp [hB_pos.ne', h2ne, h25ne]
          ring
      _ = ((1 / 320 : ℝ) * (4 / 5 : ℝ) ^ k) ^ 2 := by
          rw [h2pow, h54_inv, mul_pow]
  have hsqrt : Real.sqrt (ε / δ) = (1 / 320 : ℝ) * (4 / 5 : ℝ) ^ k := by
    rw [hquot, Real.sqrt_sq (by positivity)]
  refine ⟨hε_pos, hδ_pos, hδ_lt_one, hsqrt, ?_⟩
  rw [hsqrt]
  have h1sub : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  rw [div_le_div_iff₀ h1sub (by norm_num : (0 : ℝ) < 2)]
  set r : ℝ := (4 / 5 : ℝ) ^ k
  have hpoly : (1 / 2 + 10 * (1 / 320 * r)) * 2 ≤ (1 + 1 / 8 * r) * (1 - 1 / 64 * r) := by
    nlinarith [mul_nonneg hr45_nn (sub_nonneg.mpr hr45_le_one)]
  have hmono : (1 + 1 / 8 * r) * (1 - 1 / 64 * r) ≤ (1 + 1 / 8 * r) * (1 - δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact hpoly.trans hmono

/-- **Iterated `K`-step real two-block spectral subsampling.** Given `1 ≤ B_real`, `m₀ =
128 * 320 ^ 2 * B_real`, and a finite index set `E₀ : Finset ι` with `E₀.card ≤ 2 ^ K * m₀` whose
vector families `u : ι → d₁ → ℝ` and `w : ι → d₂ → ℝ` satisfy `(3 / 4) • 1 ≤ finsetSumVecMulVec E₀
u`, `finsetSumVecMulVec E₀ w ≤ 1`, and squared-norm bounds `≤ B_real / (2 ^ K * m₀)` on `E₀`, there
exists `S ⊆ E₀` with `S.card ≤ m₀` such that `(1 / 2) • 1 ≤ (2 ^ K : ℝ) • finsetSumVecMulVec S u`
and `(2 ^ K : ℝ) • finsetSumVecMulVec S w ≤ 2 • 1`. -/
theorem exists_subset_two_block_loewner
    {ι d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    {B_real K : ℕ} (hB : 1 ≤ B_real)
    (E₀ : Finset ι) (u : ι → d₁ → ℝ) (w : ι → d₂ → ℝ)
    (hcard : E₀.card ≤ 2 ^ K * (128 * 320 ^ 2 * B_real))
    (hu_lo : (3 / 4 : ℝ) • (1 : Matrix d₁ d₁ ℝ) ≤ finsetSumVecMulVec E₀ u)
    (hw_hi : finsetSumVecMulVec E₀ w ≤ (1 : Matrix d₂ d₂ ℝ))
    (hu_norm : ∀ i ∈ E₀, u i ⬝ᵥ u i ≤ (B_real : ℝ) / (2 ^ K * (128 * 320 ^ 2 * B_real) : ℕ))
    (hw_norm : ∀ i ∈ E₀, w i ⬝ᵥ w i ≤ (B_real : ℝ) / (2 ^ K * (128 * 320 ^ 2 * B_real) : ℕ)) :
    ∃ S : Finset ι, S ⊆ E₀ ∧ S.card ≤ 128 * 320 ^ 2 * B_real ∧
      (1 / 2 : ℝ) • (1 : Matrix d₁ d₁ ℝ) ≤ (2 ^ K : ℝ) • finsetSumVecMulVec S u ∧
      (2 ^ K : ℝ) • finsetSumVecMulVec S w ≤ (2 : ℝ) • (1 : Matrix d₂ d₂ ℝ) := by
  classical
  let m₀ : ℕ := 128 * 320 ^ 2 * B_real
  have hm₀_pos : 0 < m₀ := by dsimp [m₀]; positivity
  have hiter : ∀ t : ℕ, t ≤ K →
      ∃ E : Finset ι, E ⊆ E₀ ∧ E.card ≤ 2 ^ (K - t) * m₀ ∧
        (twoBlockLowerProd K t / (2 ^ t : ℝ)) • (1 : Matrix d₁ d₁ ℝ) ≤ finsetSumVecMulVec E u ∧
        finsetSumVecMulVec E w ≤ (twoBlockUpperProd K t / (2 ^ t : ℝ)) • (1 : Matrix d₂ d₂ ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨E₀, Finset.Subset.refl E₀, by simpa [m₀] using hcard, ?_, ?_⟩
      · simpa [twoBlockLowerProd] using hu_lo
      · simpa [twoBlockUpperProd] using hw_hi
    | succ t ih =>
      intro ht1
      obtain ⟨E, hE_sub, hE_card, hE_lo, hE_hi⟩ := ih (Nat.le_of_succ_le ht1)
      obtain ⟨hc_lo, hc_hi, hC_ge, -⟩ := twoBlockProd_bounds (Nat.le_of_succ_le ht1)
      let k : ℕ := K - t
      have hk_pos : 1 ≤ k := by omega
      let c_t : ℝ := twoBlockLowerProd K t / (2 ^ t : ℝ)
      let C_t : ℝ := twoBlockUpperProd K t / (2 ^ t : ℝ)
      have hc_t_pos : 0 < c_t := div_pos (by linarith) (by positivity)
      have hC_t_pos : 0 < C_t := div_pos (by linarith) (by positivity)
      obtain ⟨hε_pos, hδ_pos, hδ_lt1, hsqrt, hup_step⟩ := twoBlock_step_arith hB k
      let ε_t : ℝ := (2 * B_real : ℝ) / (2 ^ k * m₀ : ℕ)
      let δ_t : ℝ := (1 / 64 : ℝ) * (25 / 32 : ℝ) ^ k
      have hpow_split : 2 ^ K * m₀ = 2 ^ t * (2 ^ k * m₀) := by
        rw [← Nat.mul_assoc (2 ^ t) (2 ^ k) m₀, ← Nat.pow_add, show t + k = K by omega]
      have hnorm_le_εc : (B_real : ℝ) / (2 ^ K * m₀ : ℕ) ≤ ε_t * c_t := by
        have hc_ge : 1 / (2 * (2 ^ t : ℝ)) ≤ c_t := by
          rw [show (1 : ℝ) / (2 * (2 ^ t : ℝ)) = (1 / 2) / (2 ^ t : ℝ) by ring]
          exact div_le_div_of_nonneg_right hc_lo (by positivity)
        calc (B_real : ℝ) / (2 ^ K * m₀ : ℕ)
            = ((2 * B_real : ℝ) / (2 ^ k * m₀ : ℕ)) * (1 / (2 * (2 ^ t : ℝ))) := by
              rw [hpow_split]; push_cast
              have h1 : (2 : ℝ) ^ t ≠ 0 := by positivity
              have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
              have h3 : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₀_pos.ne'
              field_simp [h1, h2, h3]
          _ ≤ ε_t * c_t := mul_le_mul_of_nonneg_left hc_ge hε_pos.le
      have hnorm_le_εC : (B_real : ℝ) / (2 ^ K * m₀ : ℕ) ≤ ε_t * C_t := by
        refine hnorm_le_εc.trans (mul_le_mul_of_nonneg_left ?_ hε_pos.le)
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      obtain ⟨E', hE'_sub, hE'_card, hE'_lo, hE'_hi⟩ :=
        exists_two_block_bipartition E u w hc_t_pos hC_t_pos hε_pos hδ_pos hδ_lt1 hE_lo hE_hi
          (fun i hi ↦ (hu_norm i (hE_sub hi)).trans hnorm_le_εc)
          (fun i hi ↦ (hw_norm i (hE_sub hi)).trans hnorm_le_εC)
      refine ⟨E', hE'_sub.trans hE_sub, ?_, ?_, ?_⟩
      · have hpow_k : 2 ^ (K - t) * m₀ = 2 * (2 ^ (K - (t + 1)) * m₀) := by
          have hk_eq : K - t = (K - (t + 1)) + 1 := by omega
          rw [hk_eq, pow_succ']
          ring
        omega
      · have hlo_eq :
            (1 / 2 - 10 * Real.sqrt (ε_t / δ_t)) * c_t =
              twoBlockLowerProd K (t + 1) / (2 ^ (t + 1) : ℝ) := by
          have hprod_succ :
              twoBlockLowerProd K (t + 1) =
                twoBlockLowerProd K t * (1 - (1 / 16 : ℝ) * (4 / 5 : ℝ) ^ (K - t)) := by
            rw [twoBlockLowerProd, twoBlockLowerProd, Finset.prod_range_succ, mul_assoc]
          rw [hsqrt, hprod_succ]
          dsimp [c_t, k]
          rw [pow_succ]
          ring
        rwa [← hlo_eq]
      · refine hE'_hi.trans ?_
        have hhi_le :
            ((1 / 2 + 10 * Real.sqrt (ε_t / δ_t)) / (1 - δ_t)) * C_t ≤
              twoBlockUpperProd K (t + 1) / (2 ^ (t + 1) : ℝ) := by
          calc ((1 / 2 + 10 * Real.sqrt (ε_t / δ_t)) / (1 - δ_t)) * C_t
              ≤ ((1 + (1 / 8 : ℝ) * (4 / 5 : ℝ) ^ k) / 2) * C_t :=
                mul_le_mul_of_nonneg_right hup_step hC_t_pos.le
            _ = twoBlockUpperProd K (t + 1) / (2 ^ (t + 1) : ℝ) := by
                rw [twoBlockUpperProd, Finset.prod_range_succ, ← twoBlockUpperProd]
                dsimp [C_t, k]
                rw [pow_succ]
                ring
        rw [real_matrix_le_iff_dotProduct_mulVec (isHermitian_real_smul_one _)
          (isHermitian_real_smul_one _)]
        intro y
        simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hhi_le (dotProduct_self_star_nonneg y)
  obtain ⟨S, hS_sub, hS_card, hS_lo, hS_hi⟩ := hiter K le_rfl
  obtain ⟨hcK, -, -, hCK⟩ := twoBlockProd_bounds (le_rfl : K ≤ K)
  refine ⟨S, hS_sub, by simpa [m₀] using hS_card, ?_, ?_⟩
  · rw [real_matrix_le_iff_dotProduct_mulVec (isHermitian_real_smul_one _)
      (posSemidef_finsetSumVecMulVec S u |>.smul (by positivity)).isHermitian]
    intro x
    have hx := dotProduct_mulVec_le_of_le_real hS_lo x
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hx ⊢
    have h2K_pos : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
    have hx_nn : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
    have hmul := mul_le_mul_of_nonneg_left hx h2K_pos.le
    rw [← mul_assoc (2 ^ K : ℝ) (twoBlockLowerProd K K / (2 ^ K : ℝ)),
      mul_div_cancel₀ _ h2K_pos.ne'] at hmul
    nlinarith
  · rw [real_matrix_le_iff_dotProduct_mulVec
      (posSemidef_finsetSumVecMulVec S w |>.smul (by positivity)).isHermitian
      (isHermitian_real_smul_one _)]
    intro y
    have hy := dotProduct_mulVec_le_of_le_real hS_hi y
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hy ⊢
    have h2K_pos : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
    have hy_nn : 0 ≤ y ⬝ᵥ y := dotProduct_self_star_nonneg y
    have hmul := mul_le_mul_of_nonneg_left hy h2K_pos.le
    rw [← mul_assoc (2 ^ K : ℝ) (twoBlockUpperProd K K / (2 ^ K : ℝ)),
      mul_div_cancel₀ _ h2K_pos.ne'] at hmul
    nlinarith

end IteratedRealSubsampling

/-! ### 4. Quadratic-Form Two-Block Spectral Subsampling over `RCLike` Fields -/

section RCLikeSubsampling

private def rclikePhi {𝕜 d : Type*} [RCLike 𝕜] (z : d → 𝕜) : d × Bool → ℝ
  | (a, false) => RCLike.re (z a)
  | (a, true) => RCLike.im (z a)

private def rclikePsi {𝕜 d : Type*} [RCLike 𝕜] (z : d → 𝕜) : d × Bool → ℝ
  | (a, false) => -RCLike.im (z a)
  | (a, true) => RCLike.re (z a)

private def realRot90 {d : Type*} (y : d × Bool → ℝ) : d × Bool → ℝ
  | (a, false) => y (a, true)
  | (a, true) => -y (a, false)

private lemma rclikePhi_norm_sq {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] (z : d → 𝕜) :
    rclikePhi z ⬝ᵥ rclikePhi z = ∑ a : d, ‖z a‖ ^ 2 ∧
      rclikePsi z ⬝ᵥ rclikePsi z = ∑ a : d, ‖z a‖ ^ 2 ∧
      realRot90 (rclikePhi z) ⬝ᵥ realRot90 (rclikePhi z) = ∑ a : d, ‖z a‖ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, rclikePhi, rclikePsi,
      realRot90]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RCLike.norm_sq_eq_def]
    ring

private lemma rclikePhi_dotProduct_identities {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    (v z : d → 𝕜) :
    (rclikePhi v ⬝ᵥ rclikePhi z) ^ 2 + (rclikePsi v ⬝ᵥ rclikePhi z) ^ 2 = ‖star v ⬝ᵥ z‖ ^ 2 ∧
      rclikePhi v ⬝ᵥ realRot90 (rclikePhi z) = rclikePsi v ⬝ᵥ rclikePhi z ∧
      rclikePsi v ⬝ᵥ realRot90 (rclikePhi z) = -(rclikePhi v ⬝ᵥ rclikePhi z) := by
  have hre : RCLike.re (star v ⬝ᵥ z) = rclikePhi v ⬝ᵥ rclikePhi z := by
    simp only [dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.mul_re,
      RCLike.conj_re, RCLike.conj_im, Fintype.sum_prod_type, Fintype.sum_bool, rclikePhi]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have him : RCLike.im (star v ⬝ᵥ z) = rclikePsi v ⬝ᵥ rclikePhi z := by
    simp only [dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.mul_im,
      RCLike.conj_re, RCLike.conj_im, Fintype.sum_prod_type, Fintype.sum_bool, rclikePhi,
      rclikePsi]
  refine ⟨?_, ?_, ?_⟩
  · rw [RCLike.norm_sq_eq_def, hre, him]
    ring
  · simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, rclikePhi, rclikePsi,
      realRot90]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, rclikePhi, rclikePsi,
      realRot90, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma exists_rclike_pair_of_real_vec {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    (y : d × Bool → ℝ) :
    ∃ z₀ z₁ : d → 𝕜,
      (∑ a : d, ‖z₀ a‖ ^ 2) + (∑ a : d, ‖z₁ a‖ ^ 2) = y ⬝ᵥ y ∧
      ∀ v : d → 𝕜,
        (rclikePhi v ⬝ᵥ y) ^ 2 + (rclikePsi v ⬝ᵥ y) ^ 2 =
          ‖star v ⬝ᵥ z₀‖ ^ 2 + ‖star v ⬝ᵥ z₁‖ ^ 2 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
  · have him0 (w : 𝕜) : RCLike.im w = 0 := by simpa [hI0] using (RCLike.I_im w).symm
    let z₀ : d → 𝕜 := fun a ↦ (y (a, false) : 𝕜)
    let z₁ : d → 𝕜 := fun a ↦ (y (a, true) : 𝕜)
    refine ⟨z₀, z₁, ?_, fun v ↦ ?_⟩
    · simp only [z₀, z₁, RCLike.norm_ofReal, sq_abs, dotProduct, Fintype.sum_prod_type,
        Fintype.sum_bool, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · have hp0 : rclikePhi v ⬝ᵥ y = rclikePhi v ⬝ᵥ rclikePhi z₀ := by
        simp [dotProduct, Fintype.sum_prod_type, rclikePhi, z₀, him0]
      have hq0 : rclikePsi v ⬝ᵥ rclikePhi z₀ = 0 := by
        simp [dotProduct, Fintype.sum_prod_type, rclikePhi, rclikePsi, z₀, him0]
      have hp1 : rclikePsi v ⬝ᵥ y = rclikePhi v ⬝ᵥ rclikePhi z₁ := by
        simp [dotProduct, Fintype.sum_prod_type, rclikePhi, rclikePsi, z₁, him0]
      have hq1 : rclikePsi v ⬝ᵥ rclikePhi z₁ = 0 := by
        simp [dotProduct, Fintype.sum_prod_type, rclikePhi, rclikePsi, z₁, him0]
      have id0 := (rclikePhi_dotProduct_identities v z₀).1
      have id1 := (rclikePhi_dotProduct_identities v z₁).1
      rw [hp0, hp1, ← id0, ← id1, hq0, hq1]
      ring
  · let z₀ : d → 𝕜 := fun a ↦ (y (a, false) : 𝕜) + (y (a, true) : 𝕜) * RCLike.I
    have hphi : rclikePhi z₀ = y := by
      ext ⟨a, b⟩
      cases b <;>
        simp [rclikePhi, z₀, RCLike.mul_re, RCLike.mul_im, RCLike.I_re, hI1]
    refine ⟨z₀, 0, ?_, fun v ↦ ?_⟩
    · rw [← (rclikePhi_norm_sq z₀).1, hphi]
      simp
    · rw [← hphi, (rclikePhi_dotProduct_identities v z₀).1]
      simp

/-- **Quadratic-form two-block spectral subsampling over `[RCLike 𝕜]`.** Given `1 ≤ B`, scale
parameter `K : ℕ`, and families `u : Fin N → d₁ → 𝕜` and `w : Fin N → d₂ → 𝕜` of length
`N = 2 ^ K * (128 * 320 ^ 2 * B)` satisfying a `(3 / 4)` lower frame bound on `u`, a `(5 / 4)`
upper frame bound on `w`, and uniform squared-norm bounds `≤ B / N`, there exists an index subset
`J` of cardinality at most `twoBlockSubsamplingConst * B` whose `2 ^ K`-rescaled partial sums
preserve the lower frame bound with constant `1 / 2` and the upper frame bound with constant `5`. -/
theorem exists_subset_two_block_quadForm_rclike
    {𝕜 d₁ d₂ : Type*} [RCLike 𝕜] [Fintype d₁] [Fintype d₂]
    {B K : ℕ} (hB : 1 ≤ B)
    (u : Fin (2 ^ K * (128 * 320 ^ 2 * B)) → d₁ → 𝕜)
    (w : Fin (2 ^ K * (128 * 320 ^ 2 * B)) → d₂ → 𝕜)
    (hu_lo : ∀ z₁ : d₁ → 𝕜,
      (3 / 4 : ℝ) * ∑ a : d₁, ‖z₁ a‖ ^ 2 ≤
        ∑ i : Fin (2 ^ K * (128 * 320 ^ 2 * B)), ‖star (u i) ⬝ᵥ z₁‖ ^ 2)
    (hw_hi : ∀ z₂ : d₂ → 𝕜,
      ∑ i : Fin (2 ^ K * (128 * 320 ^ 2 * B)), ‖star (w i) ⬝ᵥ z₂‖ ^ 2 ≤
        (5 / 4 : ℝ) * ∑ b : d₂, ‖z₂ b‖ ^ 2)
    (hu_norm : ∀ i : Fin (2 ^ K * (128 * 320 ^ 2 * B)),
      ∑ a : d₁, ‖u i a‖ ^ 2 ≤ (B : ℝ) / (2 ^ K * (128 * 320 ^ 2 * B) : ℕ))
    (hw_norm : ∀ i : Fin (2 ^ K * (128 * 320 ^ 2 * B)),
      ∑ b : d₂, ‖w i b‖ ^ 2 ≤ (B : ℝ) / (2 ^ K * (128 * 320 ^ 2 * B) : ℕ)) :
    ∃ J : Finset (Fin (2 ^ K * (128 * 320 ^ 2 * B))),
      J.card ≤ twoBlockSubsamplingConst * B ∧
      (∀ z₁ : d₁ → 𝕜,
        (1 / 2 : ℝ) * ∑ a : d₁, ‖z₁ a‖ ^ 2 ≤
          (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (u i) ⬝ᵥ z₁‖ ^ 2) ∧
      (∀ z₂ : d₂ → 𝕜,
        (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ z₂‖ ^ 2 ≤
          5 * ∑ b : d₂, ‖z₂ b‖ ^ 2) := by
  classical
  let N : ℕ := 2 ^ K * (128 * 320 ^ 2 * B)
  let B_real : ℕ := 2 * B
  have hB_real : 1 ≤ B_real := by omega
  have hm₀_eq : 128 * 320 ^ 2 * B_real = twoBlockSubsamplingConst * B := by
    rw [twoBlockSubsamplingConst_def]
    dsimp [B_real]
    ring
  have hN_real : 2 ^ K * (128 * 320 ^ 2 * B_real) = 2 * N := by
    dsimp [N, B_real]
    ring
  have hquot_eq :
      (B : ℝ) / (N : ℝ) = (B_real : ℝ) / (2 ^ K * (128 * 320 ^ 2 * B_real) : ℕ) := by
    rw [hN_real]
    dsimp [B_real]
    push_cast
    have hN_ne : (N : ℝ) ≠ 0 := by
      dsimp [N]
      exact Nat.cast_ne_zero.mpr (by positivity)
    field_simp [hN_ne]
  let uReal : (Fin N × Bool) → (d₁ × Bool) → ℝ
    | (i, false) => rclikePhi (u i)
    | (i, true) => rclikePsi (u i)
  let wReal : (Fin N × Bool) → (d₂ × Bool) → ℝ
    | (i, false) => (2 / Real.sqrt 5) • rclikePhi (w i)
    | (i, true) => (2 / Real.sqrt 5) • rclikePsi (w i)
  have hsqrt5_sq : (2 / Real.sqrt 5) * (2 / Real.sqrt 5) = (4 / 5 : ℝ) := by
    rw [div_mul_div_comm, show (2 : ℝ) * 2 = 4 by norm_num, Real.mul_self_sqrt (by norm_num)]
  have hcard_univ :
      (Finset.univ : Finset (Fin N × Bool)).card ≤ 2 ^ K * (128 * 320 ^ 2 * B_real) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hN_real,
      Nat.mul_comm]
  have huReal_lo :
      (3 / 4 : ℝ) • (1 : Matrix (d₁ × Bool) (d₁ × Bool) ℝ) ≤
        finsetSumVecMulVec Finset.univ uReal := by
    rw [real_matrix_le_iff_dotProduct_mulVec (isHermitian_real_smul_one _)
      (posSemidef_finsetSumVecMulVec _ _).isHermitian]
    intro y
    obtain ⟨z₀, z₁, hynorm, hypair⟩ := exists_rclike_pair_of_real_vec (𝕜 := 𝕜) y
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← hynorm,
      finsetSumVecMulVec_univ, dotProduct_sumVecMulVec_mulVec, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hsum_eq :
        (∑ i : Fin N, ((uReal (i, true) ⬝ᵥ y) ^ 2 + (uReal (i, false) ⬝ᵥ y) ^ 2)) =
          (∑ i : Fin N, ‖star (u i) ⬝ᵥ z₀‖ ^ 2) + (∑ i : Fin N, ‖star (u i) ⬝ᵥ z₁‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [uReal]
      rw [add_comm]
      exact hypair (u i)
    rw [hsum_eq]
    linarith [hu_lo z₀, hu_lo z₁]
  have hwReal_hi :
      finsetSumVecMulVec Finset.univ wReal ≤ (1 : Matrix (d₂ × Bool) (d₂ × Bool) ℝ) := by
    rw [real_matrix_le_iff_dotProduct_mulVec (posSemidef_finsetSumVecMulVec _ _).isHermitian
      isHermitian_one]
    intro y
    obtain ⟨z₀, z₁, hynorm, hypair⟩ := exists_rclike_pair_of_real_vec (𝕜 := 𝕜) y
    rw [one_mulVec, ← hynorm, finsetSumVecMulVec_univ, dotProduct_sumVecMulVec_mulVec,
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hsum_eq :
        (∑ i : Fin N, ((wReal (i, true) ⬝ᵥ y) ^ 2 + (wReal (i, false) ⬝ᵥ y) ^ 2)) =
          (4 / 5 : ℝ) *
            ((∑ i : Fin N, ‖star (w i) ⬝ᵥ z₀‖ ^ 2) + (∑ i : Fin N, ‖star (w i) ⬝ᵥ z₁‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [wReal, smul_dotProduct, smul_eq_mul]
      calc (2 / Real.sqrt 5 * (rclikePsi (w i) ⬝ᵥ y)) ^ 2 +
              (2 / Real.sqrt 5 * (rclikePhi (w i) ⬝ᵥ y)) ^ 2
          = ((2 / Real.sqrt 5) * (2 / Real.sqrt 5)) *
              ((rclikePhi (w i) ⬝ᵥ y) ^ 2 + (rclikePsi (w i) ⬝ᵥ y) ^ 2) := by ring
        _ = (4 / 5 : ℝ) * (‖star (w i) ⬝ᵥ z₀‖ ^ 2 + ‖star (w i) ⬝ᵥ z₁‖ ^ 2) := by
            rw [hsqrt5_sq, hypair (w i)]
    rw [hsum_eq]
    linarith [hw_hi z₀, hw_hi z₁]
  have huReal_norm (p : Fin N × Bool) (_ : p ∈ (Finset.univ : Finset (Fin N × Bool))) :
      uReal p ⬝ᵥ uReal p ≤ (B_real : ℝ) / (2 ^ K * (128 * 320 ^ 2 * B_real) : ℕ) := by
    rw [← hquot_eq]
    rcases p with ⟨i, b⟩
    cases b
    · exact ((rclikePhi_norm_sq (u i)).1).trans_le (hu_norm i)
    · exact ((rclikePhi_norm_sq (u i)).2.1).trans_le (hu_norm i)
  have hwReal_norm (p : Fin N × Bool) (_ : p ∈ (Finset.univ : Finset (Fin N × Bool))) :
      wReal p ⬝ᵥ wReal p ≤ (B_real : ℝ) / (2 ^ K * (128 * 320 ^ 2 * B_real) : ℕ) := by
    rw [← hquot_eq]
    rcases p with ⟨i, b⟩
    have hn_nn : 0 ≤ ∑ a : d₂, ‖w i a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hwi : ∑ a : d₂, ‖w i a‖ ^ 2 ≤ (B : ℝ) / (N : ℝ) := hw_norm i
    cases b
    · have heq : wReal (i, false) ⬝ᵥ wReal (i, false) = (4 / 5 : ℝ) * ∑ a : d₂, ‖w i a‖ ^ 2 := by
        simp only [wReal, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc, hsqrt5_sq,
          (rclikePhi_norm_sq (w i)).1]
      exact heq.trans_le (by linarith)
    · have heq : wReal (i, true) ⬝ᵥ wReal (i, true) = (4 / 5 : ℝ) * ∑ a : d₂, ‖w i a‖ ^ 2 := by
        simp only [wReal, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc, hsqrt5_sq,
          (rclikePhi_norm_sq (w i)).2.1]
      exact heq.trans_le (by linarith)
  obtain ⟨S, -, hS_card, hS_lo, hS_hi⟩ :=
    exists_subset_two_block_loewner hB_real Finset.univ uReal wReal hcard_univ
      huReal_lo hwReal_hi huReal_norm hwReal_norm
  let J : Finset (Fin N) := S.image Prod.fst
  refine ⟨J, Finset.card_image_le.trans (hm₀_eq ▸ hS_card), ?_, ?_⟩
  · intro z₁
    have hlo_phi := dotProduct_mulVec_le_of_le_real hS_lo (rclikePhi z₁)
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_finsetSumVecMulVec_mulVec, (rclikePhi_norm_sq z₁).1] at hlo_phi
    have hS_sub_prod : S ⊆ J ×ˢ Finset.univ := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩
    have hsum_le :
        (∑ p ∈ S, (uReal p ⬝ᵥ rclikePhi z₁) ^ 2) ≤ ∑ i ∈ J, ‖star (u i) ⬝ᵥ z₁‖ ^ 2 := by
      calc ∑ p ∈ S, (uReal p ⬝ᵥ rclikePhi z₁) ^ 2
          ≤ ∑ p ∈ J ×ˢ (Finset.univ : Finset Bool), (uReal p ⬝ᵥ rclikePhi z₁) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub_prod fun _ _ _ ↦ sq_nonneg _
        _ = ∑ i ∈ J, ‖star (u i) ⬝ᵥ z₁‖ ^ 2 := by
            rw [Finset.sum_product]
            simp_rw [Fintype.sum_bool]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [uReal]
            rw [add_comm]
            exact (rclikePhi_dotProduct_identities (u i) z₁).1
    exact hlo_phi.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  · intro z₂
    let y₁ : d₂ × Bool → ℝ := rclikePhi z₂
    let y₂ : d₂ × Bool → ℝ := realRot90 y₁
    have hhi₁ := dotProduct_mulVec_le_of_le_real hS_hi y₁
    have hhi₂ := dotProduct_mulVec_le_of_le_real hS_hi y₂
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_finsetSumVecMulVec_mulVec, y₁, y₂, (rclikePhi_norm_sq z₂).1,
      (rclikePhi_norm_sq z₂).2.2] at hhi₁ hhi₂
    let pickBool : Fin N → Bool := fun i ↦ if (i, false) ∈ S then false else true
    let secEmb : Fin N ↪ Fin N × Bool :=
      ⟨fun i ↦ (i, pickBool i), fun i₁ i₂ h ↦ congrArg Prod.fst h⟩
    have hmap_sub : J.map secEmb ⊆ S := by
      intro p hp
      obtain ⟨i, hiJ, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨⟨i', b⟩, hbS, rfl⟩ := Finset.mem_image.mp hiJ
      change (i', pickBool i') ∈ S
      dsimp only [pickBool]
      split_ifs with hf
      · exact hf
      · cases b
        · exact False.elim (hf hbS)
        · exact hbS
    have hpair_eq (i : Fin N) (b : Bool) :
        (wReal (i, b) ⬝ᵥ rclikePhi z₂) ^ 2 +
            (wReal (i, b) ⬝ᵥ realRot90 (rclikePhi z₂)) ^ 2 =
          (4 / 5 : ℝ) * ‖star (w i) ⬝ᵥ z₂‖ ^ 2 := by
      obtain ⟨hid, hrot1, hrot2⟩ := rclikePhi_dotProduct_identities (w i) z₂
      cases b <;>
      · simp only [wReal, smul_dotProduct, smul_eq_mul, hrot1, hrot2]
        calc _ = ((2 / Real.sqrt 5) * (2 / Real.sqrt 5)) *
                  ((rclikePhi (w i) ⬝ᵥ rclikePhi z₂) ^ 2 +
                    (rclikePsi (w i) ⬝ᵥ rclikePhi z₂) ^ 2) := by ring
          _ = (4 / 5 : ℝ) * ‖star (w i) ⬝ᵥ z₂‖ ^ 2 := by rw [hsqrt5_sq, hid]
    have hsum_lo :
        (4 / 5 : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ z₂‖ ^ 2 ≤
          (∑ p ∈ S, (wReal p ⬝ᵥ rclikePhi z₂) ^ 2) +
            (∑ p ∈ S, (wReal p ⬝ᵥ realRot90 (rclikePhi z₂)) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      calc ∑ i ∈ J, (4 / 5 : ℝ) * ‖star (w i) ⬝ᵥ z₂‖ ^ 2
          = ∑ p ∈ J.map secEmb,
              ((wReal p ⬝ᵥ rclikePhi z₂) ^ 2 +
                (wReal p ⬝ᵥ realRot90 (rclikePhi z₂)) ^ 2) := by
            rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun i _ ↦ (hpair_eq i (pickBool i)).symm
        _ ≤ ∑ p ∈ S,
              ((wReal p ⬝ᵥ rclikePhi z₂) ^ 2 +
                (wReal p ⬝ᵥ realRot90 (rclikePhi z₂)) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦
              add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h2K_nn : (0 : ℝ) ≤ (2 ^ K : ℝ) := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hsum_lo h2K_nn
    linarith

end RCLikeSubsampling

end Matrix

end
