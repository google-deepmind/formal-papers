module

public import PaperLib.Analysis.Matrix.SpectralFunction

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Jordan–Wielandt Block Dilation Spectrum and Spectral Gap Lower Bounds

Complete spectral and eigenspace multiplicity theory for the Hermitian Jordan–Wielandt block
dilation $S(X) = \begin{pmatrix} 0 & X \\ X^* & 0 \end{pmatrix}$ (`Matrix.blockDilation X`) of a
rectangular matrix `X : Matrix m n 𝕜` over `[RCLike 𝕜]`, connecting the eigenspaces, `ℝ`-spectrum,
and decreasingly sorted eigenvalues `(isHermitian_blockDilation X).eigenvalues₀` of
`blockDilation X` to `(toEuclideanLin X).singularValues` and the source Gram operator `Xᴴ * X`.

## Main declarations

- `Matrix.toEuclideanLin_blockDilation_eq_smul_iff`,
  `Matrix.eigenspaceBlockDilationEquiv`,
  `Matrix.finrank_eigenspace_blockDilation_eq_of_ne_zero`,
  `Matrix.ncard_eigenvalues₀_blockDilation_eq_ncard_singularValues`,
  `Matrix.ncard_eigenvalues₀_blockDilation_neg_eq_ncard_singularValues`: block eigenvector
  splitting, explicit linear equivalence between the nonzero `μ`-eigenspace of `blockDilation X`
  and the `μ ^ 2`-eigenspace of `Xᴴ * X`, and multiplicity equalities for `±s` (`0 < s`).
- `Matrix.lt_min_card_of_singularValues_ne_zero`,
  `Matrix.exists_singularValues_eq_abs_eigenvalues_blockDilation`,
  `Matrix.exists_singularValues_eq_abs_of_mem_spectrum_blockDilation`,
  `Matrix.singularValues_mem_spectrum_blockDilation`,
  `Matrix.neg_singularValues_mem_spectrum_blockDilation`,
  `Matrix.zero_mem_spectrum_blockDilation_of_card_ne`,
  `Matrix.spectrum_real_blockDilation_eq_of_card_eq`,
  `Matrix.spectrum_real_blockDilation_eq_of_card_ne`: singular-value index bound and complete
  `ℝ`-spectrum of `blockDilation X`.
- `Matrix.eigenvalues₀_blockDilation_rev`,
  `Matrix.ncard_le_eigenvalues₀_blockDilation_eq_ncard_le_singularValues`,
  `Matrix.max_eigenvalues₀_blockDilation_zero_eq_singularValues`,
  `Matrix.lt_min_card_and_eigenvalues₀_blockDilation_eq_singularValues_of_pos`,
  `Matrix.eigenvalues₀_blockDilation_eq_singularValues_of_singularValues_pos`,
  `Matrix.lt_min_card_and_exists_eigenvalues₀_blockDilation_eq_singularValues_of_pos`,
  `Matrix.eigenvalues₀_blockDilation_of_lt_min`,
  `Matrix.eigenvalues₀_blockDilation_eq_zero_of_between`: chiral reversal symmetry, positive
  threshold counting identity, and exact sorted eigenvalue formulas across all index regimes.
- `Matrix.le_abs_sub_eigenvalues_blockDilation`,
  `Matrix.le_abs_sub_eigenvalues_blockDilation_of_card_eq`: spectral gap transfer from singular
  values at `0 ≤ θ` to all eigenvalues of `blockDilation X`.
- `Matrix.jwRectangularWitness`, `Matrix.singularValues_jwRectangularWitness`,
  `Matrix.zero_mem_spectrum_blockDilation_jwRectangularWitness`,
  `Matrix.eigenvalues₀_blockDilation_jwRectangularWitness`,
  `Matrix.exists_jwRectangularWitness_spectrum_and_gap_sharpness`: concrete `2 × 1` witness
  (`![5, 0, -5]`) and sharpness of `g ≤ θ` when `Fintype.card m ≠ Fintype.card n`.

## References

* Irina-Beatrice Haas, Yuji Nakatsukasa, *Sharp error bounds for approximate eigenvalues and
  singular values from subspace methods*, arXiv:2506.01207 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section PrivateHelpers

private lemma conjTranspose_mul_self_toEuclideanLin {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n 𝕜) :
    (Xᴴ * X).toEuclideanLin = (toEuclideanLin X).adjoint ∘ₗ toEuclideanLin X := by
  classical rw [← toEuclideanLin_conjTranspose_eq_adjoint]
  ext x i; exact (congrFun (mulVec_mulVec x.ofLp Xᴴ X) i).symm

private lemma ncard_eigenvalues₀_eq_finrank_eigenspace {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) (t : ℝ) :
    {k : Fin (Fintype.card ι) | hB.eigenvalues₀ k = t}.ncard =
      Module.finrank 𝕜 (Module.End.eigenspace B.toEuclideanLin (t : 𝕜)) := by
  have hSymm : B.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  have hd : Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) = Fintype.card ι := finrank_euclideanSpace
  have hset : {k : Fin (Fintype.card ι) | hB.eigenvalues₀ k = t} =
      (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦
        (hSymm.eigenvalues hd k : 𝕜) = (t : 𝕜)) := by
    ext k; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, RCLike.ofReal_inj, IsHermitian.eigenvalues₀]
  rw [hset, Set.ncard_coe_finset, hSymm.card_filter_eigenvalues_eq hd (t : 𝕜)]

private lemma le_of_antitone_fin_of_ncard_eq {N : ℕ} {a b : Fin N → ℝ} (hb : Antitone b)
    {k : Fin N} (hab : ∀ j < k, a j = b j)
    (hcard : ∀ t : ℝ, {i : Fin N | a i = t}.ncard = {i : Fin N | b i = t}.ncard) : a k ≤ b k := by
  by_contra hlt; replace hlt : b k < a k := not_le.mp hlt
  have hsub : {i : Fin N | b i = a k} ⊂ {i : Fin N | a i = a k} :=
    ⟨fun i hi ↦ (hab i (lt_of_not_ge fun hki ↦ (hb hki).not_gt (hi.symm ▸ hlt))).trans hi,
      fun h ↦ hlt.ne (h rfl)⟩
  exact (Set.ncard_lt_ncard hsub (Set.toFinite _)).ne (hcard (a k)).symm

private lemma eq_of_antitone_fin_of_ncard_eq {N : ℕ} {a b : Fin N → ℝ} (ha : Antitone a)
    (hb : Antitone b)
    (hcard : ∀ t : ℝ, {i : Fin N | a i = t}.ncard = {i : Fin N | b i = t}.ncard) : a = b := by
  funext k; induction k using WellFoundedLT.induction with
  | ind k ih =>
    exact le_antisymm (le_of_antitone_fin_of_ncard_eq hb ih hcard)
      (le_of_antitone_fin_of_ncard_eq ha (fun j hj ↦ (ih j hj).symm) fun t ↦ (hcard t).symm)

private lemma zero_mem_spectrum_real_of_toEuclideanLin_eq_zero {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜} {z : EuclideanSpace 𝕜 ι}
    (hz : z ≠ 0) (hAz : A.toEuclideanLin z = 0) : 0 ∈ spectrum ℝ A := by
  apply spectrum.of_algebraMap_mem 𝕜; rw [map_zero, ← Matrix.spectrum_toLpLin 2]
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨by rw [Module.End.mem_eigenspace_iff, zero_smul, hAz], hz⟩).mem_spectrum

private lemma exists_ne_zero_toEuclideanLin_eq_zero_of_finrank_range_lt {𝕜 ι κ : Type*}
    [RCLike 𝕜] [Fintype κ] [DecidableEq κ] {A : Matrix ι κ 𝕜}
    (hrank : Module.finrank 𝕜 (LinearMap.range (toEuclideanLin A)) < Fintype.card κ) :
    ∃ v : EuclideanSpace 𝕜 κ, v ≠ 0 ∧ toEuclideanLin A v = 0 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (toEuclideanLin A)
  rw [finrank_euclideanSpace] at hsum
  have hker_pos : 0 < Module.finrank 𝕜 (LinearMap.ker (toEuclideanLin A)) := by omega
  have hne_bot : LinearMap.ker (toEuclideanLin A) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_ker⟩

end PrivateHelpers

/-! ### Section 1: Block Eigenvector Splitting and Nonzero Eigenspace Multiplicity -/

section Eigenspace

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Under `EuclideanSpace.sumEquivProd`, `(blockDilation X).toEuclideanLin` swaps the two blocks
via `X.toEuclideanLin` and `Xᴴ.toEuclideanLin`. -/
theorem sumEquivProd_toEuclideanLin_blockDilation (X : Matrix m n 𝕜)
    (z : EuclideanSpace 𝕜 (m ⊕ n)) :
    EuclideanSpace.sumEquivProd ((blockDilation X).toEuclideanLin z) =
      (X.toEuclideanLin (EuclideanSpace.sumEquivProd z).2,
        Xᴴ.toEuclideanLin (EuclideanSpace.sumEquivProd z).1) := by
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun j ↦ ?_)
  · simp [EuclideanSpace.sumEquivProd, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [EuclideanSpace.sumEquivProd, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      conjTranspose_apply]

/-- Action of `(blockDilation X).toEuclideanLin` on `EuclideanSpace.sumEquivProd.symm (z₁, z₂)`. -/
theorem toEuclideanLin_blockDilation_sumEquivProd_symm (X : Matrix m n 𝕜)
    (z₁ : EuclideanSpace 𝕜 m) (z₂ : EuclideanSpace 𝕜 n) :
    (blockDilation X).toEuclideanLin (EuclideanSpace.sumEquivProd.symm (z₁, z₂)) =
      EuclideanSpace.sumEquivProd.symm (X.toEuclideanLin z₂, Xᴴ.toEuclideanLin z₁) := by
  apply EuclideanSpace.sumEquivProd.injective
  rw [sumEquivProd_toEuclideanLin_blockDilation, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Block eigenvector splitting for `blockDilation X`: `(blockDilation X) z = c • z` holds iff
`X z₂ = c • z₁` and `Xᴴ z₁ = c • z₂`, where `(z₁, z₂) = sumEquivProd z`. -/
theorem toEuclideanLin_blockDilation_eq_smul_iff (X : Matrix m n 𝕜) (c : 𝕜)
    (z : EuclideanSpace 𝕜 (m ⊕ n)) :
    (blockDilation X).toEuclideanLin z = c • z ↔
      X.toEuclideanLin (EuclideanSpace.sumEquivProd z).2 =
          c • (EuclideanSpace.sumEquivProd z).1 ∧
        Xᴴ.toEuclideanLin (EuclideanSpace.sumEquivProd z).1 =
          c • (EuclideanSpace.sumEquivProd z).2 := by
  rw [← EuclideanSpace.sumEquivProd.injective.eq_iff, sumEquivProd_toEuclideanLin_blockDilation,
    map_smul, Prod.smul_mk, Prod.mk.injEq]

/-- Explicit `𝕜`-linear equivalence between the `μ ^ 2`-eigenspace of `(Xᴴ * X).toEuclideanLin`
and the `μ`-eigenspace of `(blockDilation X).toEuclideanLin` for nonzero real `μ`, sending
`v ↦ WithLp.toLp 2 (Sum.elim ((μ : 𝕜)⁻¹ • (X *ᵥ v.1.ofLp)) v.1.ofLp)` with `Sum.inr` inverse. -/
noncomputable def eigenspaceBlockDilationEquiv (X : Matrix m n 𝕜) {μ : ℝ}
    (hμ : μ ≠ 0) :
    Module.End.eigenspace (Xᴴ * X).toEuclideanLin ((μ ^ 2 : ℝ) : 𝕜) ≃ₗ[𝕜]
      Module.End.eigenspace (blockDilation X).toEuclideanLin (μ : 𝕜) where
  toFun v := ⟨WithLp.toLp 2 (Sum.elim ((μ : 𝕜)⁻¹ • (X *ᵥ v.val.ofLp)) v.val.ofLp), by
    let u : EuclideanSpace 𝕜 n := v.val
    have hμK : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hμ
    have hv : (Xᴴ * X).toEuclideanLin u = ((μ ^ 2 : ℝ) : 𝕜) • u :=
      Module.End.mem_eigenspace_iff.mp v.property
    rw [Module.End.mem_eigenspace_iff, toEuclideanLin_blockDilation_eq_smul_iff]
    have hz₁ : (EuclideanSpace.sumEquivProd
        (WithLp.toLp 2 (Sum.elim ((μ : 𝕜)⁻¹ • (X *ᵥ u.ofLp)) u.ofLp))).1 =
        (μ : 𝕜)⁻¹ • X.toEuclideanLin u := by
      ext i; simp [EuclideanSpace.sumEquivProd, toLpLin_apply]
    have hz₂ : (EuclideanSpace.sumEquivProd
        (WithLp.toLp 2 (Sum.elim ((μ : 𝕜)⁻¹ • (X *ᵥ u.ofLp)) u.ofLp))).2 = u := by
      ext j; simp [EuclideanSpace.sumEquivProd]
    rw [hz₁, hz₂]; refine ⟨(smul_inv_smul₀ hμK (X.toEuclideanLin u)).symm, ?_⟩
    have hmul : Xᴴ.toEuclideanLin (X.toEuclideanLin u) = (Xᴴ * X).toEuclideanLin u := by
      ext j; exact congrFun (mulVec_mulVec u.ofLp Xᴴ X) j
    rw [map_smul, hmul, hv, RCLike.ofReal_pow, sq, smul_smul, inv_mul_cancel_left₀ hμK]⟩
  map_add' u v := by ext (i | j) <;> simp [mulVec_add, smul_add]
  map_smul' c v := by ext (i | j) <;> simp [mulVec_smul, smul_comm (μ : 𝕜)⁻¹ c]
  invFun w := ⟨WithLp.toLp 2 (fun j ↦ w.val.ofLp (Sum.inr j)), by
    have hw := (toEuclideanLin_blockDilation_eq_smul_iff X (μ : 𝕜) w.val).mp
      (Module.End.mem_eigenspace_iff.mp w.property)
    have hw₂ : WithLp.toLp 2 (fun j ↦ w.val.ofLp (Sum.inr j)) =
        (EuclideanSpace.sumEquivProd w.val).2 := by ext j; simp [EuclideanSpace.sumEquivProd]
    rw [Module.End.mem_eigenspace_iff, hw₂]
    have hmul : (Xᴴ * X).toEuclideanLin (EuclideanSpace.sumEquivProd w.val).2 =
        Xᴴ.toEuclideanLin (X.toEuclideanLin (EuclideanSpace.sumEquivProd w.val).2) := by
      ext j; exact (congrFun (mulVec_mulVec _ Xᴴ X) j).symm
    rw [hmul, hw.1, map_smul, hw.2, smul_smul, ← sq, ← RCLike.ofReal_pow]⟩
  left_inv v := by ext j; simp
  right_inv w := by
    have hμK : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hμ
    have hw := (toEuclideanLin_blockDilation_eq_smul_iff X (μ : 𝕜) w.val).mp
      (Module.End.mem_eigenspace_iff.mp w.property)
    have hw₁ : (μ : 𝕜)⁻¹ • X.toEuclideanLin (EuclideanSpace.sumEquivProd w.val).2 =
        (EuclideanSpace.sumEquivProd w.val).1 := by rw [hw.1, inv_smul_smul₀ hμK]
    ext (i | j)
    · simpa [EuclideanSpace.sumEquivProd, toLpLin_apply] using
        congrArg (fun u : EuclideanSpace 𝕜 m ↦ u.ofLp i) hw₁
    · simp

/-- Forward evaluation of `eigenspaceBlockDilationEquiv` in `EuclideanSpace`. -/
@[simp, grind =]
theorem eigenspaceBlockDilationEquiv_apply_coe (X : Matrix m n 𝕜) {μ : ℝ}
    (hμ : μ ≠ 0) (v : Module.End.eigenspace (Xᴴ * X).toEuclideanLin ((μ ^ 2 : ℝ) : 𝕜)) :
    (eigenspaceBlockDilationEquiv X hμ v : EuclideanSpace 𝕜 (m ⊕ n)) =
      WithLp.toLp 2 (Sum.elim ((μ : 𝕜)⁻¹ • (X *ᵥ v.val.ofLp)) v.val.ofLp) := rfl

/-- Inverse evaluation of `eigenspaceBlockDilationEquiv`, extracting `Sum.inr`. -/
@[simp, grind =]
theorem eigenspaceBlockDilationEquiv_symm_apply_coe (X : Matrix m n 𝕜) {μ : ℝ}
    (hμ : μ ≠ 0) (w : Module.End.eigenspace (blockDilation X).toEuclideanLin (μ : 𝕜)) :
    ((eigenspaceBlockDilationEquiv X hμ).symm w : EuclideanSpace 𝕜 n) =
      WithLp.toLp 2 (fun j ↦ w.val.ofLp (Sum.inr j)) := rfl

/-- For nonzero real `μ`, the `μ`-eigenspace of `(blockDilation X).toEuclideanLin` has the same
`𝕜`-dimension as the `μ ^ 2`-eigenspace of `(Xᴴ * X).toEuclideanLin`. -/
theorem finrank_eigenspace_blockDilation_eq_of_ne_zero (X : Matrix m n 𝕜) {μ : ℝ} (hμ : μ ≠ 0) :
    Module.finrank 𝕜 (Module.End.eigenspace (blockDilation X).toEuclideanLin (μ : 𝕜)) =
      Module.finrank 𝕜 (Module.End.eigenspace (Xᴴ * X).toEuclideanLin ((μ ^ 2 : ℝ) : 𝕜)) :=
  (eigenspaceBlockDilationEquiv X hμ).symm.finrank_eq

/-- Every `s > 0` appears among the sorted eigenvalues of `blockDilation X` with the exact
multiplicity of `s` among `(toEuclideanLin X).singularValues`. -/
theorem ncard_eigenvalues₀_blockDilation_eq_ncard_singularValues (X : Matrix m n 𝕜) {s : ℝ}
    (hs : 0 < s) :
    {k : Fin (Fintype.card (m ⊕ n)) | (isHermitian_blockDilation X).eigenvalues₀ k = s}.ncard =
      {r : ℕ | (toEuclideanLin X).singularValues r = s}.ncard := by
  rw [ncard_eigenvalues₀_eq_finrank_eigenspace (isHermitian_blockDilation X) s,
    finrank_eigenspace_blockDilation_eq_of_ne_zero X hs.ne',
    conjTranspose_mul_self_toEuclideanLin X,
    ← LinearMap.ncard_ofPred_singularValues_eq (toEuclideanLin X) hs]

/-- Every `-s` (`s > 0`) appears among the sorted eigenvalues of `blockDilation X` with the exact
multiplicity of `s` among `(toEuclideanLin X).singularValues`. -/
theorem ncard_eigenvalues₀_blockDilation_neg_eq_ncard_singularValues (X : Matrix m n 𝕜) {s : ℝ}
    (hs : 0 < s) :
    {k : Fin (Fintype.card (m ⊕ n)) | (isHermitian_blockDilation X).eigenvalues₀ k = -s}.ncard =
      {r : ℕ | (toEuclideanLin X).singularValues r = s}.ncard := by
  rw [ncard_eigenvalues₀_eq_finrank_eigenspace (isHermitian_blockDilation X) (-s),
    finrank_eigenspace_blockDilation_eq_of_ne_zero X (neg_ne_zero.mpr hs.ne'),
    neg_sq, conjTranspose_mul_self_toEuclideanLin X,
    ← LinearMap.ncard_ofPred_singularValues_eq (toEuclideanLin X) hs]

end Eigenspace

/-! ### Section 2: Complete Jordan–Wielandt Spectrum and Sorted Eigenvalue Correspondence -/

section SpectrumAndSorted

/-- Every nonzero singular value `(toEuclideanLin X).singularValues r ≠ 0` of `X : Matrix m n 𝕜`
occurs at an index `r < min (Fintype.card m) (Fintype.card n)`. -/
theorem lt_min_card_of_singularValues_ne_zero {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {X : Matrix m n 𝕜} {r : ℕ}
    (hr : (toEuclideanLin X).singularValues r ≠ 0) :
    r < min (Fintype.card m) (Fintype.card n) :=
  lt_min (lt_of_not_ge fun h ↦ hr <| (toEuclideanLin X).singularValues_of_finrank_le_right
      (finrank_euclideanSpace (𝕜 := 𝕜) (ι := m) ▸ h))
    (lt_of_not_ge fun h ↦ hr <| (toEuclideanLin X).singularValues_of_finrank_le
      (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n) ▸ h))

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The absolute value of any nonzero eigenvalue of `blockDilation X` is a singular value of `X`
at an index strictly below `min (Fintype.card m) (Fintype.card n)`. -/
theorem exists_singularValues_eq_abs_eigenvalues_blockDilation (X : Matrix m n 𝕜) {j : m ⊕ n}
    (hj : (isHermitian_blockDilation X).eigenvalues j ≠ 0) :
    ∃ r < min (Fintype.card m) (Fintype.card n),
      (toEuclideanLin X).singularValues r = |(isHermitian_blockDilation X).eigenvalues j| := by
  set μ := (isHermitian_blockDilation X).eigenvalues j
  set k₀ : Fin (Fintype.card (m ⊕ n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (m ⊕ n)))).symm j
  have hk₀ : (isHermitian_blockDilation X).eigenvalues₀ k₀ = μ := rfl
  have hpos : 0 < |μ| := abs_pos.mpr hj
  have hncard : 0 < {r : ℕ | (toEuclideanLin X).singularValues r = |μ|}.ncard := by
    rcases hj.lt_or_gt with hneg | hgt
    · rw [← ncard_eigenvalues₀_blockDilation_neg_eq_ncard_singularValues X hpos]
      exact (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨k₀, by rw [Set.mem_ofPred_eq, abs_of_neg hneg, neg_neg, hk₀]⟩
    · rw [← ncard_eigenvalues₀_blockDilation_eq_ncard_singularValues X hpos]
      exact (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨k₀, by rw [Set.mem_ofPred_eq, abs_of_pos hgt, hk₀]⟩
  obtain ⟨r, hr⟩ := Set.nonempty_of_ncard_ne_zero hncard.ne'; rw [Set.mem_ofPred_eq] at hr
  exact ⟨r, lt_min_card_of_singularValues_ne_zero (hr.symm ▸ hpos.ne'), hr⟩

/-- For every nonzero `μ ∈ spectrum ℝ (blockDilation X)`, `|μ|` equals
`(toEuclideanLin X).singularValues r` for some `r < min (Fintype.card m) (Fintype.card n)`. -/
theorem exists_singularValues_eq_abs_of_mem_spectrum_blockDilation (X : Matrix m n 𝕜) {μ : ℝ}
    (hμ_mem : μ ∈ spectrum ℝ (blockDilation X)) (hμ : μ ≠ 0) :
    ∃ r < min (Fintype.card m) (Fintype.card n), (toEuclideanLin X).singularValues r = |μ| := by
  rw [(isHermitian_blockDilation X).spectrum_real_eq_range_eigenvalues] at hμ_mem
  obtain ⟨j, rfl⟩ := hμ_mem; exact exists_singularValues_eq_abs_eigenvalues_blockDilation X hμ

private lemma zero_mem_spectrum_blockDilation_of_singularValues_eq_zero (X : Matrix m n 𝕜) {r : ℕ}
    (hr : r < min (Fintype.card m) (Fintype.card n))
    (h0 : (toEuclideanLin X).singularValues r = 0) : 0 ∈ spectrum ℝ (blockDilation X) := by
  have hle := (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mp h0
  obtain ⟨v, hv_ne, hv0⟩ := exists_ne_zero_toEuclideanLin_eq_zero_of_finrank_range_lt
    (hle.trans_lt (hr.trans_le (min_le_right _ _)))
  refine zero_mem_spectrum_real_of_toEuclideanLin_eq_zero
    (z := EuclideanSpace.sumEquivProd.symm (0, v)) (fun hz ↦ hv_ne ?_) ?_
  · simpa using congrArg Prod.snd (congrArg EuclideanSpace.sumEquivProd hz)
  · rw [toEuclideanLin_blockDilation_sumEquivProd_symm, hv0, map_zero, Prod.mk_zero_zero, map_zero]

private lemma mem_spectrum_blockDilation_of_ncard_pos (X : Matrix m n 𝕜) {t : ℝ}
    (hpos : 0 < {k : Fin (Fintype.card (m ⊕ n)) |
      (isHermitian_blockDilation X).eigenvalues₀ k = t}.ncard) :
    t ∈ spectrum ℝ (blockDilation X) := by
  obtain ⟨k, hk⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  rw [Set.mem_ofPred_eq, ← (isHermitian_blockDilation X).eigenvalues_apply_equivOfCardEq k] at hk
  exact hk ▸ (isHermitian_blockDilation X).eigenvalues_mem_spectrum_real _

/-- Every singular value `(toEuclideanLin X).singularValues r` with
`r < min (Fintype.card m) (Fintype.card n)` belongs to `spectrum ℝ (blockDilation X)`. -/
theorem singularValues_mem_spectrum_blockDilation (X : Matrix m n 𝕜) {r : ℕ}
    (hr : r < min (Fintype.card m) (Fintype.card n)) :
    (toEuclideanLin X).singularValues r ∈ spectrum ℝ (blockDilation X) := by
  rcases ((toEuclideanLin X).singularValues_nonneg r).eq_or_lt with hs0 | hs
  · rw [← hs0]; exact zero_mem_spectrum_blockDilation_of_singularValues_eq_zero X hr hs0.symm
  · refine mem_spectrum_blockDilation_of_ncard_pos X ?_
    rw [ncard_eigenvalues₀_blockDilation_eq_ncard_singularValues X hs]
    have hfin : {i : ℕ | (toEuclideanLin X).singularValues i =
        (toEuclideanLin X).singularValues r}.Finite :=
      (toEuclideanLin X).singularValues.support.finite_toSet.subset fun i hi ↦
        Finsupp.mem_support_iff.mpr (Set.mem_ofPred_eq.mp hi ▸ hs.ne')
    exact (Set.ncard_pos hfin).mpr ⟨r, rfl⟩

/-- Every negated singular value `-(toEuclideanLin X).singularValues r` with
`r < min (Fintype.card m) (Fintype.card n)` belongs to `spectrum ℝ (blockDilation X)`. -/
theorem neg_singularValues_mem_spectrum_blockDilation (X : Matrix m n 𝕜) {r : ℕ}
    (hr : r < min (Fintype.card m) (Fintype.card n)) :
    -(toEuclideanLin X).singularValues r ∈ spectrum ℝ (blockDilation X) := by
  rcases ((toEuclideanLin X).singularValues_nonneg r).eq_or_lt with hs0 | hs
  · rw [← hs0, neg_zero]
    exact zero_mem_spectrum_blockDilation_of_singularValues_eq_zero X hr hs0.symm
  · refine mem_spectrum_blockDilation_of_ncard_pos X ?_
    rw [ncard_eigenvalues₀_blockDilation_neg_eq_ncard_singularValues X hs]
    have hfin : {i : ℕ | (toEuclideanLin X).singularValues i =
        (toEuclideanLin X).singularValues r}.Finite :=
      (toEuclideanLin X).singularValues.support.finite_toSet.subset fun i hi ↦
        Finsupp.mem_support_iff.mpr (Set.mem_ofPred_eq.mp hi ▸ hs.ne')
    exact (Set.ncard_pos hfin).mpr ⟨r, rfl⟩

/-- Whenever `Fintype.card m ≠ Fintype.card n`, zero belongs to `spectrum ℝ (blockDilation X)`. -/
theorem zero_mem_spectrum_blockDilation_of_card_ne (X : Matrix m n 𝕜)
    (hmn : Fintype.card m ≠ Fintype.card n) : 0 ∈ spectrum ℝ (blockDilation X) := by
  rcases hmn.lt_or_gt with hlt | hgt
  · obtain ⟨v, hv_ne, hv0⟩ := exists_ne_zero_toEuclideanLin_eq_zero_of_finrank_range_lt
      ((Submodule.finrank_le (LinearMap.range (toEuclideanLin X))).trans_lt
        (finrank_euclideanSpace (𝕜 := 𝕜) (ι := m) ▸ hlt))
    refine zero_mem_spectrum_real_of_toEuclideanLin_eq_zero
      (z := EuclideanSpace.sumEquivProd.symm (0, v)) (fun hz ↦ hv_ne ?_) ?_
    · simpa using congrArg Prod.snd (congrArg EuclideanSpace.sumEquivProd hz)
    · rw [toEuclideanLin_blockDilation_sumEquivProd_symm, hv0, map_zero, Prod.mk_zero_zero,
        map_zero]
  · obtain ⟨u, hu_ne, hu0⟩ := exists_ne_zero_toEuclideanLin_eq_zero_of_finrank_range_lt
      ((Submodule.finrank_le (LinearMap.range (toEuclideanLin Xᴴ))).trans_lt
        (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n) ▸ hgt))
    refine zero_mem_spectrum_real_of_toEuclideanLin_eq_zero
      (z := EuclideanSpace.sumEquivProd.symm (u, 0)) (fun hz ↦ hu_ne ?_) ?_
    · simpa using congrArg Prod.fst (congrArg EuclideanSpace.sumEquivProd hz)
    · rw [toEuclideanLin_blockDilation_sumEquivProd_symm, map_zero, hu0, Prod.mk_zero_zero,
        map_zero]

/-- Chiral reversal symmetry of the sorted eigenvalues of `blockDilation X`: reversing the index
order negates every sorted eigenvalue. -/
theorem eigenvalues₀_blockDilation_rev (X : Matrix m n 𝕜) (k : Fin (Fintype.card (m ⊕ n))) :
    (isHermitian_blockDilation X).eigenvalues₀ (Fin.rev k) =
      -(isHermitian_blockDilation X).eigenvalues₀ k := by
  set hS := isHermitian_blockDilation X
  have hanti : Antitone (fun i : Fin (Fintype.card (m ⊕ n)) ↦ -hS.eigenvalues₀ (Fin.rev i)) :=
    fun i j hij ↦ neg_le_neg (hS.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij))
  have heq : (fun i : Fin (Fintype.card (m ⊕ n)) ↦ -hS.eigenvalues₀ (Fin.rev i)) =
      hS.eigenvalues₀ := by
    refine eq_of_antitone_fin_of_ncard_eq hanti hS.eigenvalues₀_antitone fun t ↦ ?_
    have hrev : {i : Fin (Fintype.card (m ⊕ n)) | -hS.eigenvalues₀ (Fin.rev i) = t} =
        Fin.revPerm '' {i : Fin (Fintype.card (m ⊕ n)) | hS.eigenvalues₀ i = -t} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_image, Fin.revPerm_apply]
      refine ⟨fun hi ↦ ⟨Fin.rev i, by linarith, Fin.rev_rev i⟩, ?_⟩
      rintro ⟨j, hj, rfl⟩; rw [Fin.rev_rev]; linarith
    rw [hrev, Set.ncard_image_of_injective _ Fin.revPerm.injective]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · conv_rhs => rw [show t = -(-t) from (neg_neg t).symm]
      rw [ncard_eigenvalues₀_blockDilation_eq_ncard_singularValues X (neg_pos.mpr ht),
        ncard_eigenvalues₀_blockDilation_neg_eq_ncard_singularValues X (neg_pos.mpr ht)]
    · simp
    · rw [ncard_eigenvalues₀_blockDilation_neg_eq_ncard_singularValues X ht,
        ncard_eigenvalues₀_blockDilation_eq_ncard_singularValues X ht]
  have hk := congrFun heq (Fin.rev k); rw [Fin.rev_rev] at hk; linarith

/-- Positive parts of the sorted eigenvalues of `blockDilation X` match the singular values of `X`
at every index `k : Fin (Fintype.card (m ⊕ n))`. -/
theorem max_eigenvalues₀_blockDilation_zero_eq_singularValues (X : Matrix m n 𝕜)
    (k : Fin (Fintype.card (m ⊕ n))) :
    max ((isHermitian_blockDilation X).eigenvalues₀ k) 0 =
      (toEuclideanLin X).singularValues k := by
  revert k; set hS := isHermitian_blockDilation X; set N := Fintype.card (m ⊕ n); intro k
  let f : ℕ →₀ ℝ := Finsupp.ofSupportFinite
    (fun r ↦ if hr : r < N then max (hS.eigenvalues₀ ⟨r, hr⟩) 0 else 0)
    ((Finset.range N).finite_toSet.subset fun r hr ↦ by
      by_cases hlt : r < N
      · exact Finset.mem_coe.mpr (Finset.mem_range.mpr hlt)
      · simp [hlt] at hr)
  have hf_apply (r : ℕ) : f r = if hr : r < N then max (hS.eigenvalues₀ ⟨r, hr⟩) 0 else 0 := rfl
  have hf_anti : Antitone f := by
    intro i j hij; simp only [hf_apply]; split_ifs with hj_lt hi_lt hi_lt
    · exact max_le_max_right 0 (hS.eigenvalues₀_antitone hij)
    · exact absurd (hij.trans_lt hj_lt) hi_lt
    · exact le_max_right _ _
    · exact le_rfl
  have hf_eq : f = (toEuclideanLin X).singularValues := by
    refine Finsupp.eq_of_antitone_of_ncard_eq hf_anti (toEuclideanLin X).singularValues_antitone
      fun s hpos ↦ ?_
    have hset : {r : ℕ | f r = s} = Fin.val '' {i : Fin N | hS.eigenvalues₀ i = s} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, hf_apply]; constructor
      · intro hr; split_ifs at hr with hlt
        · refine ⟨⟨r, hlt⟩, ?_, rfl⟩
          rcases le_total (hS.eigenvalues₀ ⟨r, hlt⟩) 0 with hle | hge
          · rw [max_eq_right hle] at hr; exact absurd hr.symm hpos.ne'
          · rwa [max_eq_left hge] at hr
        · exact absurd hr.symm hpos.ne'
      · rintro ⟨i, hi, rfl⟩; split_ifs with hlt
        · rw [hi, max_eq_left hpos.le]
        · exact absurd i.isLt hlt
    rw [hset, Set.ncard_image_of_injective _ Fin.val_injective,
      ncard_eigenvalues₀_blockDilation_eq_ncard_singularValues X hpos]
  have hlt_k : (k : ℕ) < N := k.isLt
  simpa [hf_apply, hlt_k] using Finsupp.ext_iff.mp hf_eq k

/-- For every positive threshold `0 < c`, the number of sorted eigenvalues of `blockDilation X` in
`[c, ∞)` equals the number of singular values of `X` in `[c, ∞)`. -/
theorem ncard_le_eigenvalues₀_blockDilation_eq_ncard_le_singularValues (X : Matrix m n 𝕜) {c : ℝ}
    (hc : 0 < c) :
    {i : Fin (Fintype.card (m ⊕ n)) | c ≤ (isHermitian_blockDilation X).eigenvalues₀ i}.ncard =
      {r : ℕ | c ≤ (toEuclideanLin X).singularValues r}.ncard := by
  have hset : {r : ℕ | c ≤ (toEuclideanLin X).singularValues r} =
      Fin.val '' {i : Fin (Fintype.card (m ⊕ n)) |
        c ≤ (isHermitian_blockDilation X).eigenvalues₀ i} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
    · intro hr
      have hlt : r < Fintype.card (m ⊕ n) := by
        have hmin := (lt_min_card_of_singularValues_ne_zero (hc.trans_le hr).ne').trans_le
          (min_le_left _ _)
        rw [Fintype.card_sum]; omega
      refine ⟨⟨r, hlt⟩, ?_, rfl⟩
      have hmax := max_eigenvalues₀_blockDilation_zero_eq_singularValues X ⟨r, hlt⟩
      rcases le_total ((isHermitian_blockDilation X).eigenvalues₀ ⟨r, hlt⟩) 0 with hle | hge
      · rw [← hmax, max_eq_right hle] at hr; linarith
      · rwa [← hmax, max_eq_left hge] at hr
    · rintro ⟨i, hi, rfl⟩
      rw [← max_eigenvalues₀_blockDilation_zero_eq_singularValues X i]
      exact hi.trans (le_max_left _ _)
  rw [hset, Set.ncard_image_of_injective _ Fin.val_injective]

/-- **Sorted positive eigenvalue correspondence**: every positive sorted eigenvalue
`(isHermitian_blockDilation X).eigenvalues₀ k > 0` occurs at an index
`(k : ℕ) < min (Fintype.card m) (Fintype.card n)` and equals `(toEuclideanLin X).singularValues k`.
-/
theorem lt_min_card_and_eigenvalues₀_blockDilation_eq_singularValues_of_pos (X : Matrix m n 𝕜)
    {k : Fin (Fintype.card (m ⊕ n))} (hk : 0 < (isHermitian_blockDilation X).eigenvalues₀ k) :
    (k : ℕ) < min (Fintype.card m) (Fintype.card n) ∧
      (isHermitian_blockDilation X).eigenvalues₀ k = (toEuclideanLin X).singularValues k := by
  have heq : (isHermitian_blockDilation X).eigenvalues₀ k =
      (toEuclideanLin X).singularValues k := by
    rw [← max_eigenvalues₀_blockDilation_zero_eq_singularValues X k, max_eq_left hk.le]
  exact ⟨lt_min_card_of_singularValues_ne_zero (heq ▸ hk.ne'), heq⟩

/-- Converse sorted positive eigenvalue identity: whenever `0 < (toEuclideanLin X).singularValues r`
and `hr : r < Fintype.card (m ⊕ n)`, `(isHermitian_blockDilation X).eigenvalues₀ ⟨r, hr⟩` equals
`(toEuclideanLin X).singularValues r`. -/
theorem eigenvalues₀_blockDilation_eq_singularValues_of_singularValues_pos (X : Matrix m n 𝕜)
    {r : ℕ} (hpos : 0 < (toEuclideanLin X).singularValues r) (hr : r < Fintype.card (m ⊕ n)) :
    (isHermitian_blockDilation X).eigenvalues₀ ⟨r, hr⟩ = (toEuclideanLin X).singularValues r := by
  have hmax := max_eigenvalues₀_blockDilation_zero_eq_singularValues X ⟨r, hr⟩
  rcases le_total ((isHermitian_blockDilation X).eigenvalues₀ ⟨r, hr⟩) 0 with hle | hge
  · rw [max_eq_right hle] at hmax; linarith
  · rwa [max_eq_left hge] at hmax

/-- **Converse sorted positive eigenvalue correspondence**: every positive singular value
`0 < (toEuclideanLin X).singularValues r` occurs at an index
`r < min (Fintype.card m) (Fintype.card n)` (hence `r < Fintype.card (m ⊕ n)`) and equals
`(isHermitian_blockDilation X).eigenvalues₀ ⟨r, hr⟩`. -/
theorem lt_min_card_and_exists_eigenvalues₀_blockDilation_eq_singularValues_of_pos
    (X : Matrix m n 𝕜) {r : ℕ} (hpos : 0 < (toEuclideanLin X).singularValues r) :
    r < min (Fintype.card m) (Fintype.card n) ∧
      ∃ hr : r < Fintype.card (m ⊕ n),
        (isHermitian_blockDilation X).eigenvalues₀ ⟨r, hr⟩ =
          (toEuclideanLin X).singularValues r := by
  have hmin := lt_min_card_of_singularValues_ne_zero hpos.ne'
  have hr : r < Fintype.card (m ⊕ n) := by
    rw [Fintype.card_sum]
    exact (hmin.trans_le (min_le_left _ _)).trans_le (Nat.le_add_right _ _)
  exact ⟨hmin, hr, eigenvalues₀_blockDilation_eq_singularValues_of_singularValues_pos X hpos hr⟩

/-- At every index `(k : ℕ) < min (Fintype.card m) (Fintype.card n)` (including vanishing singular
values), `(isHermitian_blockDilation X).eigenvalues₀ k` equals
`(toEuclideanLin X).singularValues k`. -/
theorem eigenvalues₀_blockDilation_of_lt_min (X : Matrix m n 𝕜)
    {k : Fin (Fintype.card (m ⊕ n))} (hk : (k : ℕ) < min (Fintype.card m) (Fintype.card n)) :
    (isHermitian_blockDilation X).eigenvalues₀ k = (toEuclideanLin X).singularValues k := by
  have hnonneg : 0 ≤ (isHermitian_blockDilation X).eigenvalues₀ k := by
    by_contra hneg
    have hrev_pos : 0 < (isHermitian_blockDilation X).eigenvalues₀ (Fin.rev k) := by
      rw [eigenvalues₀_blockDilation_rev]; linarith
    have hrev_lt :=
      (lt_min_card_and_eigenvalues₀_blockDilation_eq_singularValues_of_pos X hrev_pos).1
    have hcard : Fintype.card (m ⊕ n) = Fintype.card m + Fintype.card n := Fintype.card_sum
    have hrev_val := Fin.val_rev k
    have hk_m := hk.trans_le (min_le_left _ _); have hk_n := hk.trans_le (min_le_right _ _)
    have hr_m := hrev_lt.trans_le (min_le_left _ _)
    have hr_n := hrev_lt.trans_le (min_le_right _ _)
    omega
  rw [← max_eigenvalues₀_blockDilation_zero_eq_singularValues X k, max_eq_left hnonneg]

/-- In the rectangular middle block `min(card m, card n) ≤ k` and
`k + min(card m, card n) < card(m ⊕ n)`, the sorted eigenvalue of `blockDilation X` vanishes. -/
theorem eigenvalues₀_blockDilation_eq_zero_of_between (X : Matrix m n 𝕜)
    {k : Fin (Fintype.card (m ⊕ n))} (hlo : min (Fintype.card m) (Fintype.card n) ≤ (k : ℕ))
    (hhi : (k : ℕ) + min (Fintype.card m) (Fintype.card n) < Fintype.card (m ⊕ n)) :
    (isHermitian_blockDilation X).eigenvalues₀ k = 0 := by
  refine le_antisymm (by_contra fun hpos ↦ hlo.not_gt
      (lt_min_card_and_eigenvalues₀_blockDilation_eq_singularValues_of_pos X (not_le.mp hpos)).1) ?_
  by_contra hneg
  have hrev_pos : 0 < (isHermitian_blockDilation X).eigenvalues₀ (Fin.rev k) := by
    rw [eigenvalues₀_blockDilation_rev]; linarith
  have hrev_lt := (lt_min_card_and_eigenvalues₀_blockDilation_eq_singularValues_of_pos X hrev_pos).1
  have hrev_val := Fin.val_rev k; have hk_lt := k.isLt; omega

/-- When `Fintype.card m = Fintype.card n`, `spectrum ℝ (blockDilation X)` is the exact union of
the first `Fintype.card m` singular values and their negatives. -/
theorem spectrum_real_blockDilation_eq_of_card_eq (X : Matrix m n 𝕜)
    (hmn : Fintype.card m = Fintype.card n) :
    spectrum ℝ (blockDilation X) =
      Set.range (fun r : Fin (Fintype.card m) ↦ (toEuclideanLin X).singularValues r) ∪
        Set.range (fun r : Fin (Fintype.card m) ↦ -(toEuclideanLin X).singularValues r) := by
  ext μ; have hmin : min (Fintype.card m) (Fintype.card n) = Fintype.card m := by simp [hmn]
  constructor
  · intro hμ; rw [(isHermitian_blockDilation X).spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨j, rfl⟩ := hμ
    set k : Fin (Fintype.card (m ⊕ n)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (m ⊕ n)))).symm j
    change (isHermitian_blockDilation X).eigenvalues₀ k ∈ _
    by_cases hk : (k : ℕ) < Fintype.card m
    · exact Or.inl ⟨⟨k, hk⟩, (eigenvalues₀_blockDilation_of_lt_min X (hmin.symm ▸ hk)).symm⟩
    · have hcard : Fintype.card (m ⊕ n) = 2 * Fintype.card m := by
        rw [Fintype.card_sum, hmn, two_mul]
      have hrev : (Fin.rev k : ℕ) < Fintype.card m := by
        have hk_lt := k.isLt; have hv := Fin.val_rev k; omega
      refine Or.inr ⟨⟨Fin.rev k, hrev⟩, ?_⟩
      have h1 := eigenvalues₀_blockDilation_rev X (Fin.rev k); rw [Fin.rev_rev] at h1
      rw [h1, eigenvalues₀_blockDilation_of_lt_min X (hmin.symm ▸ hrev)]
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact singularValues_mem_spectrum_blockDilation X (hmin.symm ▸ r.isLt)
    · exact neg_singularValues_mem_spectrum_blockDilation X (hmin.symm ▸ r.isLt)

/-- When `Fintype.card m ≠ Fintype.card n`, `spectrum ℝ (blockDilation X)` is `{0}` together with
the first `min (Fintype.card m) (Fintype.card n)` singular values and their negatives. -/
theorem spectrum_real_blockDilation_eq_of_card_ne (X : Matrix m n 𝕜)
    (hmn : Fintype.card m ≠ Fintype.card n) :
    spectrum ℝ (blockDilation X) = {0} ∪
      Set.range (fun r : Fin (min (Fintype.card m) (Fintype.card n)) ↦
        (toEuclideanLin X).singularValues r) ∪
      Set.range (fun r : Fin (min (Fintype.card m) (Fintype.card n)) ↦
        -(toEuclideanLin X).singularValues r) := by
  ext μ; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]; constructor
  · intro hμ; rcases eq_or_ne μ 0 with rfl | hne
    · exact Or.inl (Or.inl rfl)
    · obtain ⟨r, hr, hval⟩ := exists_singularValues_eq_abs_of_mem_spectrum_blockDilation X hμ hne
      rcases hne.lt_or_gt with hneg | hpos
      · exact Or.inr ⟨⟨r, hr⟩, by rw [hval, abs_of_neg hneg, neg_neg]⟩
      · exact Or.inl (Or.inr ⟨⟨r, hr⟩, by rw [hval, abs_of_pos hpos]⟩)
  · rintro ((rfl | ⟨r, rfl⟩) | ⟨r, rfl⟩)
    · exact zero_mem_spectrum_blockDilation_of_card_ne X hmn
    · exact singularValues_mem_spectrum_blockDilation X r.isLt
    · exact neg_singularValues_mem_spectrum_blockDilation X r.isLt

end SpectrumAndSorted

/-! ### Section 3: Spectral Gap Lower Bounds for `blockDilation` -/

section SpectralGap

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Rectangular Jordan–Wielandt spectral gap lower bound**: if `0 ≤ θ`, `g ≤ θ`, and every
`r < min (Fintype.card m) (Fintype.card n)` satisfies `g ≤ |θ - σ_r(X)|`, then every eigenvalue of
`blockDilation X` has distance at least `g` from `θ`. -/
theorem le_abs_sub_eigenvalues_blockDilation (X : Matrix m n 𝕜) {θ g : ℝ} (hθ : 0 ≤ θ)
    (hgθ : g ≤ θ)
    (hgap : ∀ r : Fin (min (Fintype.card m) (Fintype.card n)),
      g ≤ |θ - (toEuclideanLin X).singularValues r|)
    (j : m ⊕ n) : g ≤ |θ - (isHermitian_blockDilation X).eigenvalues j| := by
  set k : Fin (Fintype.card (m ⊕ n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (m ⊕ n)))).symm j
  change g ≤ |θ - (isHermitian_blockDilation X).eigenvalues₀ k|
  rcases le_or_gt ((isHermitian_blockDilation X).eigenvalues₀ k) 0 with hle | hpos
  · rw [abs_of_nonneg (by linarith)]; linarith
  · obtain ⟨hlt, heq⟩ := lt_min_card_and_eigenvalues₀_blockDilation_eq_singularValues_of_pos X hpos
    rw [heq]; exact hgap ⟨k, hlt⟩

/-- **Square-dimension Jordan–Wielandt spectral gap lower bound**: when
`Fintype.card m = Fintype.card n` and `0 ≤ θ`, if `g ≤ |θ - σ_r(X)|` for all
`r : Fin (Fintype.card m)`, then `g ≤ |θ - λ_j(blockDilation X)|` for all `j : m ⊕ n`. -/
theorem le_abs_sub_eigenvalues_blockDilation_of_card_eq (X : Matrix m n 𝕜)
    (hmn : Fintype.card m = Fintype.card n) {θ g : ℝ} (hθ : 0 ≤ θ)
    (hgap : ∀ r : Fin (Fintype.card m), g ≤ |θ - (toEuclideanLin X).singularValues r|)
    (j : m ⊕ n) : g ≤ |θ - (isHermitian_blockDilation X).eigenvalues j| := by
  set k : Fin (Fintype.card (m ⊕ n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (m ⊕ n)))).symm j
  change g ≤ |θ - (isHermitian_blockDilation X).eigenvalues₀ k|
  have hmin : min (Fintype.card m) (Fintype.card n) = Fintype.card m := by simp [hmn]
  by_cases hk : (k : ℕ) < Fintype.card m
  · rw [eigenvalues₀_blockDilation_of_lt_min X (hmin.symm ▸ hk)]; exact hgap ⟨k, hk⟩
  · have hcard : Fintype.card (m ⊕ n) = 2 * Fintype.card m := by
      rw [Fintype.card_sum, hmn, two_mul]
    have hrev : (Fin.rev k : ℕ) < Fintype.card m := by
      have hk_lt := k.isLt; have hv := Fin.val_rev k; omega
    have hneg : (isHermitian_blockDilation X).eigenvalues₀ k =
        -(toEuclideanLin X).singularValues (Fin.rev k) := by
      have h1 := eigenvalues₀_blockDilation_rev X (Fin.rev k); rw [Fin.rev_rev] at h1
      rw [h1, eigenvalues₀_blockDilation_of_lt_min X (hmin.symm ▸ hrev)]
    set s := (toEuclideanLin X).singularValues (Fin.rev k)
    have hs : 0 ≤ s := (toEuclideanLin X).singularValues_nonneg _
    refine (hgap ⟨Fin.rev k, hrev⟩).trans ?_
    rw [hneg, sub_neg_eq_add, abs_of_nonneg (add_nonneg hθ hs), abs_le]; constructor <;> linarith

end SpectralGap

/-! ### Section 4: Non-Vacuity Rectangular Witness (`Fin 2 × Fin 1`) -/

section RectangularWitness

/-- Canonical `2 × 1` rectangular matrix $\begin{pmatrix} 3 \\ 4 \end{pmatrix}$ over `𝕜` with
singular value `5` and block-dilation eigenvalues `5, 0, -5`. -/
def jwRectangularWitness (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 1) 𝕜 :=
  Matrix.of ![![(3 : 𝕜)], ![(4 : 𝕜)]]

/-- Definitional expansion of `Matrix.jwRectangularWitness`. -/
theorem jwRectangularWitness_def (𝕜 : Type*) [RCLike 𝕜] :
    jwRectangularWitness 𝕜 = Matrix.of ![![(3 : 𝕜)], ![(4 : 𝕜)]] := rfl

/-- Entrywise evaluation of `Matrix.jwRectangularWitness`. -/
@[simp, grind =]
theorem jwRectangularWitness_apply (𝕜 : Type*) [RCLike 𝕜] (i : Fin 2) (j : Fin 1) :
    jwRectangularWitness 𝕜 i j = ![![(3 : 𝕜)], ![(4 : 𝕜)]] i j := rfl

/-- The singular-value sequence of `jwRectangularWitness 𝕜` is `Finsupp.single 0 5`. -/
theorem singularValues_jwRectangularWitness (𝕜 : Type*) [RCLike 𝕜] :
    (toEuclideanLin (jwRectangularWitness 𝕜)).singularValues = Finsupp.single 0 5 := by
  have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 1)) = 1 := by simp
  let e₀ : EuclideanSpace 𝕜 (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm : ‖toEuclideanLin (jwRectangularWitness 𝕜) e₀‖ = 5 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : (toEuclideanLin (jwRectangularWitness 𝕜) e₀).ofLp 0 = 3 := by simp [e₀, toLpLin_apply]
    have h1 : (toEuclideanLin (jwRectangularWitness 𝕜) e₀).ofLp 1 = 4 := by simp [e₀, toLpLin_apply]
    rw [h0, h1]; norm_num
  rw [(toEuclideanLin (jwRectangularWitness 𝕜)).singularValues_eq_single_of_finrank_eq_one hfin he₀,
    hnorm]

/-- The leading singular value of `jwRectangularWitness 𝕜` is `5`. -/
@[simp]
theorem singularValues_jwRectangularWitness_zero (𝕜 : Type*) [RCLike 𝕜] :
    (toEuclideanLin (jwRectangularWitness 𝕜)).singularValues 0 = 5 := by
  rw [singularValues_jwRectangularWitness, Finsupp.single_eq_same]

/-- Because `Fintype.card (Fin 2) = 2 ≠ 1 = Fintype.card (Fin 1)`, zero belongs to
`spectrum ℝ (blockDilation (jwRectangularWitness 𝕜))` despite positive singular value `5`. -/
theorem zero_mem_spectrum_blockDilation_jwRectangularWitness (𝕜 : Type*) [RCLike 𝕜] :
    0 ∈ spectrum ℝ (blockDilation (jwRectangularWitness 𝕜)) :=
  zero_mem_spectrum_blockDilation_of_card_ne (jwRectangularWitness 𝕜) (by simp)

/-- The sorted eigenvalues of `blockDilation (jwRectangularWitness 𝕜)` are `![5, 0, -5]`. -/
theorem eigenvalues₀_blockDilation_jwRectangularWitness (𝕜 : Type*) [RCLike 𝕜]
    (k : Fin (Fintype.card (Fin 2 ⊕ Fin 1))) :
    (isHermitian_blockDilation (jwRectangularWitness 𝕜)).eigenvalues₀ k =
      ![5, 0, -5] (k.cast (by simp)) := by
  have hcard : Fintype.card (Fin 2 ⊕ Fin 1) = 3 := by simp
  match hm : k.cast hcard with
  | 0 =>
    have hk0 : (k : ℕ) = 0 := congrArg Fin.val hm
    have hlt : (k : ℕ) < min (Fintype.card (Fin 2)) (Fintype.card (Fin 1)) := by simp [hk0]
    rw [eigenvalues₀_blockDilation_of_lt_min (jwRectangularWitness 𝕜) hlt, hk0,
      singularValues_jwRectangularWitness_zero]; rfl
  | 1 =>
    have hk1 : (k : ℕ) = 1 := congrArg Fin.val hm
    rw [eigenvalues₀_blockDilation_eq_zero_of_between (jwRectangularWitness 𝕜)
      (by simp [hk1]) (by simp [hk1])]; rfl
  | 2 =>
    have hk2 : (k : ℕ) = 2 := congrArg Fin.val hm
    have hrev0 : (Fin.rev k : ℕ) = 0 := by have := Fin.val_rev k; omega
    have hlt : (Fin.rev k : ℕ) < min (Fintype.card (Fin 2)) (Fintype.card (Fin 1)) := by
      have : min (Fintype.card (Fin 2)) (Fintype.card (Fin 1)) = 1 := by simp
      omega
    have h1 := eigenvalues₀_blockDilation_rev (jwRectangularWitness 𝕜) (Fin.rev k)
    rw [Fin.rev_rev, eigenvalues₀_blockDilation_of_lt_min (jwRectangularWitness 𝕜) hlt, hrev0,
      singularValues_jwRectangularWitness_zero] at h1
    simpa using h1

/-- Non-vacuity and sharpness witness on `Matrix (Fin 2) (Fin 1) 𝕜`: exhibits `X` with singular
value `5`, sorted dilation eigenvalues `![5, 0, -5]`, forced zero eigenvalue `0 ∈ spectrum ℝ`,
active gap lower bound `2 ≤ |2 - λ_j|` at `θ = 2`, and failure of `3 ≤ |2 - λ_j|` when the
rectangular hypothesis `g ≤ θ` in `le_abs_sub_eigenvalues_blockDilation` is omitted. -/
theorem exists_jwRectangularWitness_spectrum_and_gap_sharpness (𝕜 : Type*) [RCLike 𝕜] :
    ∃ X : Matrix (Fin 2) (Fin 1) 𝕜,
      (toEuclideanLin X).singularValues 0 = 5 ∧
      0 ∈ spectrum ℝ (blockDilation X) ∧
      (∀ k : Fin (Fintype.card (Fin 2 ⊕ Fin 1)),
        (isHermitian_blockDilation X).eigenvalues₀ k = ![5, 0, -5] (k.cast (by simp))) ∧
      (∀ j : Fin 2 ⊕ Fin 1, 2 ≤ |2 - (isHermitian_blockDilation X).eigenvalues j|) ∧
      ((∀ r : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 1))),
          3 ≤ |2 - (toEuclideanLin X).singularValues r|) ∧
        ¬ ∀ j : Fin 2 ⊕ Fin 1, 3 ≤ |2 - (isHermitian_blockDilation X).eigenvalues j|) := by
  refine ⟨jwRectangularWitness 𝕜, singularValues_jwRectangularWitness_zero 𝕜,
    zero_mem_spectrum_blockDilation_jwRectangularWitness 𝕜,
    eigenvalues₀_blockDilation_jwRectangularWitness 𝕜, ?_, ?_, ?_⟩
  · refine le_abs_sub_eigenvalues_blockDilation (jwRectangularWitness 𝕜) (by norm_num) le_rfl
      fun r ↦ ?_
    have hr0 : (r : ℕ) = 0 := by have := r.isLt; simp at this; omega
    rw [hr0, singularValues_jwRectangularWitness_zero]; norm_num
  · intro r
    have hr0 : (r : ℕ) = 0 := by have := r.isLt; simp at this; omega
    rw [hr0, singularValues_jwRectangularWitness_zero]; norm_num
  · intro hall
    have hcard : Fintype.card (Fin 2 ⊕ Fin 1) = 3 := by simp
    let k₁ : Fin (Fintype.card (Fin 2 ⊕ Fin 1)) := ⟨1, by omega⟩
    let j₁ : Fin 2 ⊕ Fin 1 :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2 ⊕ Fin 1))) k₁
    have hj₁ := hall j₁
    rw [(isHermitian_blockDilation (jwRectangularWitness 𝕜)).eigenvalues_apply_equivOfCardEq k₁,
      eigenvalues₀_blockDilation_jwRectangularWitness 𝕜 k₁] at hj₁
    have hc1 : k₁.cast hcard = 1 := rfl
    rw [hc1] at hj₁; norm_num at hj₁

end RectangularWitness

end Matrix
