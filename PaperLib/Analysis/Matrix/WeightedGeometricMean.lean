module

public import TauCeti.Analysis.Matrix.GeometricMean

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Loewner–Heinz Monotonicity, Furuta's Inequality, and Weighted Matrix Geometric Means

For finite-dimensional Hermitian, positive semidefinite, and positive definite matrices over an
`RCLike` scalar field `𝕜`, this module develops Loewner–Heinz operator monotonicity on `[0, 1]`,
real-power algebra and Euclidean operator-norm identities, Furuta's inequality, the weighted matrix
geometric mean $A \#_t B = A^{1/2} (A^{-1/2} B A^{-1/2})^t A^{1/2}$ with its full
`PosSemidef`/`PosDef` API and operator harmonic–geometric–arithmetic mean chain, and concrete
`Fin 2` witnesses.

## Main declarations

- `Matrix.rpow_diagonal_ofReal`, `Matrix.PosDef.rpow_posDef`, `Matrix.PosDef.rpow_neg`,
  `Matrix.PosSemidef.rpow_unitary_conj`, `Matrix.PosDef.smul_rpow`.
- `Matrix.PosSemidef.rpow_le_rpow_of_mem_Icc_zero_one`,
  `Matrix.monotoneOn_posSemidef_rpow_zero_one`, `Matrix.rpow_mul_conjTranspose_eq`.
- `Matrix.PosSemidef.l2_opNorm_le_one_iff`, `Matrix.PosSemidef.rpow_le_one_of_le_one`,
  `Matrix.PosSemidef.l2_opNorm_rpow`, `Matrix.PosDef.furuta_inequality`.
- `Matrix.weightedGeometricMean`, `Matrix.weightedGeometricMean_def`,
  `Matrix.posSemidef_weightedGeometricMean`, `Matrix.isHermitian_weightedGeometricMean`,
  `Matrix.PosSemidef.weightedGeometricMean_zero`, `Matrix.PosDef.weightedGeometricMean_one`,
  `Matrix.PosDef.weightedGeometricMean_inv_two`, `Matrix.PosDef.weightedGeometricMean_half`,
  `Matrix.PosDef.weightedGeometricMean_self`, `Matrix.one_weightedGeometricMean`,
  `Matrix.PosDef.weightedGeometricMean_one_right`,
  `Matrix.PosDef.weightedGeometricMean_posDef`, `Matrix.PosDef.weightedGeometricMean_comm`,
  `Matrix.PosDef.weightedGeometricMean_inv`, `Matrix.PosDef.weightedGeometricMean_congruence`,
  `Matrix.PosSemidef.weightedGeometricMean_unitary_conj`,
  `Matrix.PosDef.weightedGeometricMean_smul`, `Matrix.PosDef.det_weightedGeometricMean`,
  `Matrix.PosSemidef.weightedGeometricMean_mono_right`, `Matrix.PosDef.weightedGeometricMean_mono`,
  `Matrix.PosDef.weightedGeometricMean_le_add`,
  `Matrix.PosDef.inv_add_inv_le_weightedGeometricMean`.
- `Matrix.exists_weightedGeometricMean_fin_two`, `Matrix.exists_furuta_witness_fin_two`.

## References

* Tanvi Jain, *Sums and products of symplectic eigenvalues*, arXiv:2108.10741 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter Set Topology
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Loewner–Heinz Monotonicity and Real-Power Algebra -/

section LoewnerHeinzAndRpow

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Real power of a nonnegative real diagonal matrix over `𝕜` acts entrywise on the diagonal. -/
theorem rpow_diagonal_ofReal {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (t : ℝ) :
    (diagonal (fun i ↦ (d i : 𝕜))) ^ t = diagonal (fun i ↦ ((d i ^ t : ℝ) : 𝕜)) := by
  have hD : (diagonal (fun i ↦ (d i : 𝕜))).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hd i, by simp⟩
  have hdiag : ∀ (f : n → 𝕜) (j : n),
      (diagonal f).toEuclideanLin ((EuclideanSpace.basisFun n 𝕜).toBasis j) =
        f j • (EuclideanSpace.basisFun n 𝕜).toBasis j := fun f j ↦ by
    apply WithLp.ofLp_injective 2; ext i
    rw [toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, WithLp.ofLp_smul, Pi.smul_apply,
      PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  rw [CFC.rpow_eq_cfc_real hD.nonneg]
  apply Matrix.toEuclideanLin.injective
  refine (EuclideanSpace.basisFun n 𝕜).toBasis.ext fun j ↦ ?_
  rw [hD.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x ^ t) (hdiag _ j),
    hdiag]

private lemma posDef_conj_of_isUnit {A C : Matrix n n 𝕜} (hA : A.PosDef) (hC : IsUnit C) :
    (C * A * Cᴴ).PosDef := by
  have hCstar : IsUnit Cᴴ := by rw [← star_eq_conjTranspose]; exact hC.star
  have heq : C * A * Cᴴ = (Cᴴ)ᴴ * A * Cᴴ := by rw [conjTranspose_conjTranspose]
  exact heq ▸ hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCstar)

omit [DecidableEq n] in
private lemma posDef_herm_conj {A C : Matrix n n 𝕜} (hA : A.PosDef) (hC : C.PosDef) :
    (C * A * C).PosDef := by
  classical simpa only [hC.isHermitian.eq] using posDef_conj_of_isUnit hA hC.isUnit

omit [DecidableEq n] in
private lemma conjugate_le_conjugate {A B : Matrix n n 𝕜} (C : Matrix n n 𝕜) (hab : A ≤ B) :
    C * A * Cᴴ ≤ C * B * Cᴴ := by
  rw [Matrix.le_iff] at hab ⊢
  have hsub : C * B * Cᴴ - C * A * Cᴴ = C * (B - A) * Cᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  exact hsub ▸ hab.mul_mul_conjTranspose_same C

private lemma det_eq_ofReal_re_of_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.det = ((RCLike.re A.det : ℝ) : 𝕜) := by
  have hconj : star A.det = A.det := by rw [← det_conjTranspose, hA.eq]
  exact (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hconj)).symm

private lemma spectral_rpow_eq {A : Matrix n n 𝕜} (hA : A.PosSemidef) (r : ℝ) :
    A ^ r = (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ r : ℝ) : 𝕜)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]; rfl

/-- Every real power `A ^ t` of a positive definite matrix is positive definite. -/
theorem PosDef.rpow_posDef {A : Matrix n n 𝕜} (hA : A.PosDef) (t : ℝ) : (A ^ t).PosDef :=
  isStrictlyPositive_iff_posDef.mp (hA.isStrictlyPositive.rpow A t)

/-- Real power negation law on positive definite matrices: `A ^ (-t) = A⁻¹ ^ t`. -/
theorem PosDef.rpow_neg {A : Matrix n n 𝕜} (hA : A.PosDef) (t : ℝ) : A ^ (-t) = A⁻¹ ^ t := by
  let u : (Matrix n n 𝕜)ˣ := hA.isUnit.unit
  have hu : (u : Matrix n n 𝕜) = A := IsUnit.unit_spec hA.isUnit
  have hu_inv : (↑u⁻¹ : Matrix n n 𝕜) = A⁻¹ :=
    (Matrix.inv_eq_right_inv (by rw [← hu, Units.mul_inv])).symm
  simpa [hu, hu_inv] using CFC.rpow_neg u t (by rw [hu]; exact hA.posSemidef.nonneg)

private lemma PosDef.inv_rpow {A : Matrix n n 𝕜} (hA : A.PosDef) (t : ℝ) :
    (A ^ t)⁻¹ = A ^ (-t) := by
  rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow A t hA.isStrictlyPositive]

private lemma PosDef.rpow_add {A : Matrix n n 𝕜} (hA : A.PosDef) (s t : ℝ) :
    A ^ (s + t) = A ^ s * A ^ t := CFC.rpow_add hA.isUnit

private lemma PosDef.rpow_rpow {A : Matrix n n 𝕜} (hA : A.PosDef) (s t : ℝ) :
    (A ^ s) ^ t = A ^ (s * t) := CFC.rpow_rpow A s t hA.isStrictlyPositive

private lemma posDef_inv_eq_rpow_neg_one {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A⁻¹ = A ^ (-1 : ℝ) := by
  calc A⁻¹ = (A ^ (1 : ℝ))⁻¹ := by rw [CFC.rpow_one A hA.posSemidef.nonneg]
    _ = A ^ (-1 : ℝ) := hA.inv_rpow 1

private lemma rpow_mul_rpow_neg {A : Matrix n n 𝕜} (hA : A.PosDef) (s : ℝ) :
    A ^ s * A ^ (-s) = 1 := by
  rw [← hA.rpow_add, add_neg_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]

private lemma rpow_neg_mul_rpow {A : Matrix n n 𝕜} (hA : A.PosDef) (s : ℝ) :
    A ^ (-s) * A ^ s = 1 := by
  rw [← hA.rpow_add, neg_add_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]

private lemma rpow_conj_cancel {A : Matrix n n 𝕜} (hA : A.PosDef) (s : ℝ) (M : Matrix n n 𝕜) :
    A ^ s * (A ^ (-s) * M * A ^ (-s)) * A ^ s = M := by
  calc _ = (A ^ s * A ^ (-s)) * M * (A ^ (-s) * A ^ s) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [rpow_mul_rpow_neg hA, rpow_neg_mul_rpow hA, Matrix.one_mul, Matrix.mul_one]

/-- Unitary conjugation commutes with real powers of positive semidefinite matrices. -/
theorem PosSemidef.rpow_unitary_conj {A U : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hU : U ∈ unitaryGroup n 𝕜) (t : ℝ) : (U * A * Uᴴ) ^ t = U * A ^ t * Uᴴ := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hconj : (U * A * Uᴴ).PosSemidef := hA.mul_mul_conjTranspose_same U
  have hcfc := hconj.isHermitian.cfc_mul_eq_mul_cfc hA.isHermitian
    (by rw [Matrix.mul_assoc, Matrix.mul_assoc, hUU', Matrix.mul_one]) (fun x : ℝ ↦ x ^ t)
  rw [← CFC.rpow_eq_cfc_real hconj.nonneg, ← CFC.rpow_eq_cfc_real hA.nonneg] at hcfc
  calc (U * A * Uᴴ) ^ t = (U * A * Uᴴ) ^ t * (U * Uᴴ) := by rw [hUU, Matrix.mul_one]
    _ = ((U * A * Uᴴ) ^ t * U) * Uᴴ := by rw [← Matrix.mul_assoc]
    _ = U * A ^ t * Uᴴ := by rw [hcfc]

/-- Real power of a positive scalar multiple of a positive definite matrix. -/
theorem PosDef.smul_rpow {A : Matrix n n 𝕜} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (c • A) ^ t = c ^ t • A ^ t := by
  set U : Matrix n n 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hU : U ∈ unitaryGroup n 𝕜 := hA.isHermitian.eigenvectorUnitary.property
  have hspec : A = U * diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜)) * Uᴴ := by
    have h0 := hA.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have hdiag_psd : ∀ (f : n → ℝ), (∀ i, 0 ≤ f i) → (diagonal (fun i ↦ (f i : 𝕜))).PosSemidef :=
    fun f hf ↦ PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hf i, by simp⟩
  have hD := hdiag_psd _ fun i ↦ (hA.eigenvalues_pos i).le
  have hcD := hdiag_psd _ fun i ↦ mul_nonneg hc.le (hA.eigenvalues_pos i).le
  have hcA : c • A = U * diagonal (fun i ↦ ((c * hA.isHermitian.eigenvalues i : ℝ) : 𝕜)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    have hfn : c • (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜)) =
        fun i ↦ ((c * hA.isHermitian.eigenvalues i : ℝ) : 𝕜) := by
      ext i; simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
        RCLike.ofReal_mul]
    rw [hfn]
  rw [hcA, hcD.rpow_unitary_conj hU]
  conv_rhs => rw [hspec]
  rw [hD.rpow_unitary_conj hU,
    rpow_diagonal_ofReal (fun i ↦ mul_nonneg hc.le (hA.eigenvalues_pos i).le),
    rpow_diagonal_ofReal (fun i ↦ (hA.eigenvalues_pos i).le), ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← diagonal_smul]
  have hfn2 : (fun i ↦ (((c * hA.isHermitian.eigenvalues i) ^ t : ℝ) : 𝕜)) =
      c ^ t • fun i ↦ ((hA.isHermitian.eigenvalues i ^ t : ℝ) : 𝕜) := by
    ext i
    simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
      ← RCLike.ofReal_mul, Real.mul_rpow hc.le (hA.eigenvalues_pos i).le]
  rw [hfn2]

/-- **Loewner–Heinz operator monotonicity on `[0, 1]`**: if `0 ≤ A ≤ B` in the Loewner order and
`q ∈ [0, 1]`, then `A ^ q ≤ B ^ q`. -/
theorem PosSemidef.rpow_le_rpow_of_mem_Icc_zero_one {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hab : A ≤ B) : A ^ q ≤ B ^ q := by
  have hB : B.PosSemidef := nonneg_iff_posSemidef.mp (hA.nonneg.trans hab)
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · rw [CFC.rpow_zero A hA.nonneg, CFC.rpow_zero B hB.nonneg]
  have hshift : ∀ {M : Matrix n n 𝕜}, M.PosSemidef → ∀ {ε : ℝ}, 0 < ε →
      (M + ε • (1 : Matrix n n 𝕜)).PosDef := by
    intro M hM ε hε
    exact PosDef.posSemidef_add hM ((Matrix.PosDef.one (n := n) (R := 𝕜)).smul hε)
  have hpos : ∀ {ε : ℝ}, 0 < ε → (A + ε • (1 : Matrix n n 𝕜)) ^ q ≤
      (B + ε • (1 : Matrix n n 𝕜)) ^ q := by
    intro ε hε
    have hstep := (hshift hB hε).inv.rpow_le_rpow_of_mem_Icc_neg_one_zero
      (⟨by linarith [hq.2], by linarith⟩ : -q ∈ Icc (-1 : ℝ) 0)
      ((hshift hA hε).inv_le_inv (add_le_add_left hab _))
    rwa [← (hshift hA hε).rpow_neg (-q), ← (hshift hB hε).rpow_neg (-q), neg_neg] at hstep
  have htend : ∀ {M : Matrix n n 𝕜}, M.PosSemidef →
      Tendsto (fun ε : ℝ ↦ (M + ε • (1 : Matrix n n 𝕜)) ^ q) (𝓝[>] 0) (𝓝 (M ^ q)) := by
    intro M hM
    have hpath : Tendsto (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) (𝓝[>] 0) (𝓝 M) := by
      have h0 : Continuous (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) := by fun_prop
      simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [CFC.rpow_eq_cfc_real hM.nonneg]
    refine (((TauCeti.continuousOn_matrix_cfc (n := n) (𝕜 := 𝕜)
      (Real.continuous_rpow_const hq0.le)) M hM.isHermitian).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpath
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
          (hshift hM hε).isHermitian))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (CFC.rpow_eq_cfc_real (hshift hM hε).posSemidef.nonneg).symm
  rw [Matrix.le_iff]
  have hherm : (B ^ q - A ^ q).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := B) (y := q))).isHermitian.sub
      (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := q))).isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦
    RCLike.nonneg_iff.mpr ⟨?_, hherm.im_star_dotProduct_mulVec_self x⟩
  have hcont : Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re (star x ⬝ᵥ M *ᵥ x)) := by fun_prop
  refine ge_of_tendsto ((hcont.tendsto _).comp ((htend hB).sub (htend hA))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (Matrix.le_iff.mp (hpos hε)).re_dotProduct_nonneg x

/-- For every `q ∈ [0, 1]`, `A ↦ A ^ q` is `MonotoneOn` the positive semidefinite cone
`{A | A.PosSemidef}`. -/
theorem monotoneOn_posSemidef_rpow_zero_one {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun A : Matrix n n 𝕜 ↦ A ^ q) {A | A.PosSemidef} :=
  fun _ hA _ _ hab ↦ hA.rpow_le_rpow_of_mem_Icc_zero_one hq hab

/-- **Intertwining conjugation identity for real powers**: for any invertible matrix `M` and real
exponent `θ`, `(M * Mᴴ) ^ θ = M * (Mᴴ * M) ^ (θ - 1) * Mᴴ`. -/
theorem rpow_mul_conjTranspose_eq {M : Matrix n n 𝕜} (hM : IsUnit M) (θ : ℝ) :
    (M * Mᴴ) ^ θ = M * (Mᴴ * M) ^ (θ - 1) * Mᴴ := by
  have hMM : (M * Mᴴ).PosDef := by
    simpa only [Matrix.mul_one] using posDef_conj_of_isUnit (Matrix.PosDef.one (n := n) (R := 𝕜)) hM
  have hMM' : (Mᴴ * M).PosDef :=
    PosDef.conjTranspose_mul_self M (Matrix.mulVec_injective_of_isUnit hM)
  have hcfc := hMM.isHermitian.cfc_mul_eq_mul_cfc hMM'.isHermitian
    (show (M * Mᴴ) * M = M * (Mᴴ * M) by simp only [Matrix.mul_assoc]) (fun x : ℝ ↦ x ^ (θ - 1))
  rw [← CFC.rpow_eq_cfc_real hMM.posSemidef.nonneg,
    ← CFC.rpow_eq_cfc_real hMM'.posSemidef.nonneg] at hcfc
  calc (M * Mᴴ) ^ θ = (M * Mᴴ) ^ ((θ - 1) + 1) := by ring_nf
    _ = ((M * Mᴴ) ^ (θ - 1) * M) * Mᴴ := by
          rw [hMM.rpow_add, CFC.rpow_one _ hMM.posSemidef.nonneg, Matrix.mul_assoc]
    _ = M * (Mᴴ * M) ^ (θ - 1) * Mᴴ := by rw [hcfc]

/-- For positive semidefinite `A`, `‖A‖ ≤ 1` in the Euclidean operator norm if and only if
`A ≤ 1` in the Loewner order. -/
theorem PosSemidef.l2_opNorm_le_one_iff {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    ‖A‖ ≤ 1 ↔ A ≤ 1 := by
  set U : Matrix n n 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hspec : A = U * diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜)) * Uᴴ := by
    have h0 := hA.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have hsub : (1 : Matrix n n 𝕜) - A =
      U * diagonal (fun i ↦ ((1 - hA.isHermitian.eigenvalues i : ℝ) : 𝕜)) * Uᴴ := by
    calc (1 : Matrix n n 𝕜) - A
        = U * ((1 : Matrix n n 𝕜) -
            diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜))) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU, ← hspec]
      _ = _ := by congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hA.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg zero_le_one,
    Matrix.le_iff, hsub]
  refine ⟨fun h ↦ (PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U, fun h i ↦ ?_⟩
  · have hi := h i; rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i)] at hi
    exact RCLike.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr hi, by simp⟩
  · rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
    have hdiag : (diagonal (fun j ↦ ((1 - hA.isHermitian.eigenvalues j : ℝ) : 𝕜))).PosSemidef := by
      have heq : Uᴴ * (U * diagonal (fun j ↦ ((1 - hA.isHermitian.eigenvalues j : ℝ) : 𝕜)) * Uᴴ) *
          U = diagonal (fun j ↦ ((1 - hA.isHermitian.eigenvalues j : ℝ) : 𝕜)) := by
        simp only [← Matrix.mul_assoc, hUU', Matrix.one_mul]
        rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
      exact heq ▸ h.conjTranspose_mul_mul_same U
    have h0 := hdiag.re_dotProduct_nonneg (Pi.single i 1)
    simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      star_one, one_mul, RCLike.ofReal_re] at h0
    linarith

/-- For positive semidefinite `A` and `r ≥ 0`, `A ≤ 1` implies `A ^ r ≤ 1`. -/
theorem PosSemidef.rpow_le_one_of_le_one {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hle : A ≤ 1) {r : ℝ} (hr : 0 ≤ r) : A ^ r ≤ 1 := by
  have hAr : (A ^ r).PosSemidef := nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := r))
  have hnorm : ‖A‖ ≤ 1 := hA.l2_opNorm_le_one_iff.mpr hle
  rw [hA.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg zero_le_one] at hnorm
  rw [← hAr.l2_opNorm_le_one_iff, spectral_rpow_eq hA, ← star_eq_conjTranspose, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (hA.eigenvalues_nonneg i) r)]
  have hi := hnorm i; rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i)] at hi
  exact Real.rpow_le_one (hA.eigenvalues_nonneg i) hi hr

/-- The Euclidean operator norm of a positive power `A ^ r` (`r > 0`) of a positive semidefinite
matrix equals `‖A‖ ^ r`. -/
theorem PosSemidef.l2_opNorm_rpow {A : Matrix n n 𝕜} (hA : A.PosSemidef) {r : ℝ} (hr : 0 < r) :
    ‖A ^ r‖ = ‖A‖ ^ r := by
  rw [spectral_rpow_eq hA, ← star_eq_conjTranspose, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
    hA.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)).mpr fun i ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (hA.eigenvalues_nonneg i) r)]
    exact Real.rpow_le_rpow (hA.eigenvalues_nonneg i)
      (by simpa [Real.norm_of_nonneg (hA.eigenvalues_nonneg i)] using
        norm_le_pi_norm hA.isHermitian.eigenvalues i) hr.le
  · rcases isEmpty_or_nonempty n with hE | hNE
    · simp only [Pi.norm_def, Finset.univ_eq_empty, Finset.sup_empty, bot_eq_zero,
        NNReal.coe_zero, Real.zero_rpow hr.ne']; rfl
    · set D : n → 𝕜 := fun i ↦ ((hA.isHermitian.eigenvalues i ^ r : ℝ) : 𝕜)
      have hle : ‖hA.isHermitian.eigenvalues‖ ≤ ‖D‖ ^ r⁻¹ := by
        refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r⁻¹)).mpr fun i ↦ ?_
        rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i),
          ← Real.rpow_rpow_inv (hA.eigenvalues_nonneg i) hr.ne']
        exact Real.rpow_le_rpow (Real.rpow_nonneg (hA.eigenvalues_nonneg i) r)
          (by simpa [D, RCLike.norm_ofReal,
            abs_of_nonneg (Real.rpow_nonneg (hA.eigenvalues_nonneg i) r)] using norm_le_pi_norm D i)
          (inv_nonneg.mpr hr.le)
      exact (Real.rpow_le_rpow (norm_nonneg _) hle hr.le).trans_eq
        (Real.rpow_inv_rpow (norm_nonneg _) hr.ne')

end LoewnerHeinzAndRpow

/-! ### Furuta's Inequality -/

section Furuta

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma furuta_base {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (hBA : B ≤ A)
    {p r : ℝ} (hp : 1 ≤ p) (hr : r ∈ Icc (0 : ℝ) 1) :
    (A ^ (r / 2) * B ^ p * A ^ (r / 2)) ^ ((1 + r) / (p + r)) ≤ A ^ (1 + r) := by
  have hpr : 0 < p + r := by linarith [hr.1]
  have hAr2 := hA.rpow_posDef (r / 2); have hBp2 := hB.rpow_posDef (p / 2)
  set M : Matrix n n 𝕜 := A ^ (r / 2) * B ^ (p / 2)
  have hMM : M * Mᴴ = A ^ (r / 2) * B ^ p * A ^ (r / 2) := by
    simp only [M, conjTranspose_mul, hAr2.isHermitian.eq, hBp2.isHermitian.eq, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (B ^ (p / 2)), ← hB.rpow_add, add_halves]
  have hMM' : Mᴴ * M = B ^ (p / 2) * A ^ r * B ^ (p / 2) := by
    simp only [M, conjTranspose_mul, hAr2.isHermitian.eq, hBp2.isHermitian.eq, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (A ^ (r / 2)), ← hA.rpow_add, add_halves]
  rw [← hMM, rpow_mul_conjTranspose_eq (hAr2.isUnit.mul hBp2.isUnit) ((1 + r) / (p + r)),
    show (1 + r) / (p + r) - 1 = (1 - p) / (p + r) by field_simp [hpr.ne']; ring]
  have hBpr_le : B ^ (p + r) ≤ Mᴴ * M := by
    have hc := conjugate_le_conjugate (B ^ (p / 2))
      (hB.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one hr hBA)
    rw [hBp2.isHermitian.eq, ← hMM', show B ^ (p / 2) * B ^ r * B ^ (p / 2) = B ^ (p + r) by
      rw [← hB.rpow_add, ← hB.rpow_add]; congr 1; ring] at hc
    exact hc
  have hq_mem : (1 - p) / (p + r) ∈ Icc (-1 : ℝ) 0 :=
    ⟨(le_div_iff₀ hpr).mpr (by nlinarith [hr.1]),
      div_nonpos_of_nonpos_of_nonneg (by linarith) hpr.le⟩
  have hstep := (hB.rpow_posDef (p + r)).rpow_le_rpow_of_mem_Icc_neg_one_zero hq_mem hBpr_le
  rw [hB.rpow_rpow, mul_div_cancel₀ _ hpr.ne'] at hstep
  have hMBM : M * B ^ (1 - p) * Mᴴ = A ^ (r / 2) * B * A ^ (r / 2) := by
    simp only [M, conjTranspose_mul, hAr2.isHermitian.eq, hBp2.isHermitian.eq, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (B ^ (p / 2)), ← hB.rpow_add, ← Matrix.mul_assoc (B ^ _), ← hB.rpow_add,
      show p / 2 + (1 - p) + p / 2 = 1 by ring, CFC.rpow_one B hB.posSemidef.nonneg]
  have hABA : A ^ (r / 2) * B * A ^ (r / 2) ≤ A ^ (1 + r) := by
    have hc := conjugate_le_conjugate (A ^ (r / 2)) hBA
    have hA1r : A ^ (r / 2) * A * A ^ (r / 2) = A ^ (1 + r) := by
      calc _ = A ^ (r / 2) * A ^ (1 : ℝ) * A ^ (r / 2) := by
            rw [CFC.rpow_one A hA.posSemidef.nonneg]
        _ = A ^ (1 + r) := by rw [← hA.rpow_add, ← hA.rpow_add]; congr 1; ring
    rwa [hAr2.isHermitian.eq, hA1r] at hc
  exact (conjugate_le_conjugate M hstep).trans (by rw [hMBM]; exact hABA)

private lemma furuta_of_le_two_pow_sub_one : ∀ (k : ℕ) {A B : Matrix n n 𝕜},
    A.PosDef → B.PosDef → B ≤ A → ∀ {p r : ℝ}, 1 ≤ p → 0 ≤ r → r ≤ (2 : ℝ) ^ k - 1 →
      (A ^ (r / 2) * B ^ p * A ^ (r / 2)) ^ ((1 + r) / (p + r)) ≤ A ^ (1 + r)
  | 0, _, _, hA, hB, hBA, _, _, hp, hr0, hrk =>
      furuta_base hA hB hBA hp ⟨hr0, by norm_num at hrk; linarith⟩
  | k + 1, A, B, hA, hB, hBA, p, r, hp, hr0, hrk => by
      by_cases hr1 : r ≤ 1
      · exact furuta_base hA hB hBA hp ⟨hr0, hr1⟩
      push Not at hr1
      set r₀ : ℝ := (r - 1) / 2 with hr₀_def
      have hr₀0 : 0 ≤ r₀ := by rw [hr₀_def]; linarith
      have hr₀k : r₀ ≤ (2 : ℝ) ^ k - 1 := by rw [pow_succ] at hrk; rw [hr₀_def]; linarith
      have hih := furuta_of_le_two_pow_sub_one k hA hB hBA hp hr₀0 hr₀k
      set C₀ : Matrix n n 𝕜 := A ^ (r₀ / 2) * B ^ p * A ^ (r₀ / 2)
      have hC₀ : C₀.PosDef := posDef_herm_conj (hB.rpow_posDef p) (hA.rpow_posDef (r₀ / 2))
      have h1r₀ : 0 < 1 + r₀ := by linarith
      have hpr₀ : 0 < p + r₀ := by linarith
      set p₁ : ℝ := (p + r₀) / (1 + r₀) with hp₁_def
      have hp₁ : 1 ≤ p₁ := (le_div_iff₀ h1r₀).mpr (by linarith)
      have hstep := furuta_base (hA.rpow_posDef (1 + r₀)) (hC₀.rpow_posDef ((1 + r₀) / (p + r₀)))
        hih hp₁ ⟨zero_le_one, le_rfl⟩
      have hB₁p₁ : (C₀ ^ ((1 + r₀) / (p + r₀))) ^ p₁ = C₀ := by
        rw [hC₀.rpow_rpow, show (1 + r₀) / (p + r₀) * p₁ = 1 by
          rw [hp₁_def]; field_simp [hpr₀.ne', h1r₀.ne'], CFC.rpow_one C₀ hC₀.posSemidef.nonneg]
      have hinner : (A ^ (1 + r₀)) ^ ((1 : ℝ) / 2) * (C₀ ^ ((1 + r₀) / (p + r₀))) ^ p₁ *
          (A ^ (1 + r₀)) ^ ((1 : ℝ) / 2) = A ^ (r / 2) * B ^ p * A ^ (r / 2) := by
        rw [hA.rpow_rpow, hB₁p₁]; simp only [C₀, ← Matrix.mul_assoc]; rw [← hA.rpow_add]
        simp only [Matrix.mul_assoc]; rw [← hA.rpow_add]
        rw [show (1 + r₀) * (1 / 2) + r₀ / 2 = r / 2 by rw [hr₀_def]; ring,
          show r₀ / 2 + (1 + r₀) * (1 / 2) = r / 2 by rw [hr₀_def]; ring]
      rwa [hinner, show (1 + (1 : ℝ)) / (p₁ + 1) = (1 + r) / (p + r) by
        rw [hp₁_def, hr₀_def]; field_simp [h1r₀.ne']; ring,
        hA.rpow_rpow, show (1 + r₀) * (1 + 1) = 1 + r by rw [hr₀_def]; ring] at hstep

/-- **Furuta's inequality**: for positive definite matrices `0 < B ≤ A` and real exponents
`p ≥ 1`, `r ≥ 0`, `(A ^ (r / 2) * B ^ p * A ^ (r / 2)) ^ ((1 + r) / (p + r)) ≤ A ^ (1 + r)`. -/
theorem PosDef.furuta_inequality {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hBA : B ≤ A) {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) :
    (A ^ (r / 2) * B ^ p * A ^ (r / 2)) ^ ((1 + r) / (p + r)) ≤ A ^ (1 + r) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (r + 1)
  have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  exact furuta_of_le_two_pow_sub_one k hA hB hBA hp hr (by linarith)

end Furuta

/-! ### Weighted Matrix Geometric Mean -/

section WeightedGeometricMean

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The weighted matrix geometric mean $A \#_t B = A^{1/2} (A^{-1/2} B A^{-1/2})^t A^{1/2}$ for
square matrices over `𝕜` and real weight `t`. -/
def weightedGeometricMean (t : ℝ) (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  A ^ ((1 : ℝ) / 2) * (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t * A ^ ((1 : ℝ) / 2)

/-- Definitional expansion of `Matrix.weightedGeometricMean`. -/
lemma weightedGeometricMean_def (t : ℝ) (A B : Matrix n n 𝕜) :
    weightedGeometricMean t A B =
      A ^ ((1 : ℝ) / 2) * (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t *
        A ^ ((1 : ℝ) / 2) := by
  rfl

/-- `weightedGeometricMean t A B` is positive semidefinite for all `t`, `A`, and `B`. -/
theorem posSemidef_weightedGeometricMean (t : ℝ) (A B : Matrix n n 𝕜) :
    (weightedGeometricMean t A B).PosSemidef := by
  have hA1 : (A ^ ((1 : ℝ) / 2)).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := (1 : ℝ) / 2))).isHermitian
  have hmid : ((A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t).PosSemidef :=
    nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := _) (y := t))
  rw [weightedGeometricMean_def]
  simpa only [hA1.eq] using hmid.mul_mul_conjTranspose_same (A ^ ((1 : ℝ) / 2))

/-- `weightedGeometricMean t A B` is Hermitian for all `t`, `A`, and `B`. -/
theorem isHermitian_weightedGeometricMean (t : ℝ) (A B : Matrix n n 𝕜) :
    (weightedGeometricMean t A B).IsHermitian :=
  (posSemidef_weightedGeometricMean t A B).isHermitian

private lemma rpow_half_mul_neg_half {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A ^ ((1 : ℝ) / 2) * A ^ (-(1 : ℝ) / 2) = 1 := by
  simpa only [neg_div] using rpow_mul_rpow_neg hA ((1 : ℝ) / 2)

private lemma rpow_neg_half_mul_half {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A ^ (-(1 : ℝ) / 2) * A ^ ((1 : ℝ) / 2) = 1 := by
  simpa only [neg_div] using rpow_neg_mul_rpow hA ((1 : ℝ) / 2)

private lemma inv_rpow_neg_half_conj {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2))⁻¹ =
      A ^ ((1 : ℝ) / 2) * B⁻¹ * A ^ ((1 : ℝ) / 2) := by
  apply Matrix.inv_eq_right_inv
  have hBinv : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)
  calc _ = A ^ (-(1 : ℝ) / 2) * (B * ((A ^ (-(1 : ℝ) / 2) * A ^ ((1 : ℝ) / 2)) * B⁻¹)) *
        A ^ ((1 : ℝ) / 2) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [rpow_neg_half_mul_half hA, Matrix.one_mul, hBinv, Matrix.mul_one,
        rpow_neg_half_mul_half hA]

/-- At `t = 0`, the weighted geometric mean of positive semidefinite matrices reduces to `A`. -/
@[simp, grind =]
theorem PosSemidef.weightedGeometricMean_zero {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : weightedGeometricMean 0 A B = A := by
  have hAh := (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := -(1 : ℝ) / 2))).isHermitian
  have hmid : (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)).PosSemidef := by
    simpa only [hAh.eq] using hB.mul_mul_conjTranspose_same (A ^ (-(1 : ℝ) / 2))
  rw [weightedGeometricMean_def, CFC.rpow_zero _ hmid.nonneg, Matrix.mul_one,
    ← CFC.sqrt_eq_rpow, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- At `t = 1`, the weighted geometric mean of positive definite `A` and positive semidefinite `B`
reduces to `B`. -/
@[simp, grind =]
theorem PosDef.weightedGeometricMean_one {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosSemidef) : weightedGeometricMean 1 A B = B := by
  have hmid : (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)).PosSemidef := by
    simpa only [(hA.rpow_posDef _).isHermitian.eq] using
      hB.mul_mul_conjTranspose_same (A ^ (-(1 : ℝ) / 2))
  rw [weightedGeometricMean_def, CFC.rpow_one _ hmid.nonneg]
  simpa only [neg_div] using rpow_conj_cancel hA ((1 : ℝ) / 2) B

/-- At `t = 2⁻¹`, `weightedGeometricMean 2⁻¹ A B` coincides with `TauCeti.geometricMean A B`
for every positive definite `A`. -/
@[simp, grind =]
theorem PosDef.weightedGeometricMean_inv_two {A : Matrix n n 𝕜} (hA : A.PosDef)
    (B : Matrix n n 𝕜) : weightedGeometricMean (2⁻¹ : ℝ) A B = TauCeti.geometricMean A B := by
  rw [← one_div, weightedGeometricMean_def, TauCeti.geometricMean_eq_sqrt_mul_mul, CFC.sqrt_eq_rpow,
    CFC.sqrt_eq_rpow, CFC.inverse_rpow A (1 / 2) hA.isStrictlyPositive, neg_div]

/-- At `t = 1 / 2`, `weightedGeometricMean (1 / 2) A B` coincides with `TauCeti.geometricMean A B`
for every positive definite `A`. -/
theorem PosDef.weightedGeometricMean_half {A : Matrix n n 𝕜} (hA : A.PosDef) (B : Matrix n n 𝕜) :
    weightedGeometricMean (1 / 2) A B = TauCeti.geometricMean A B := by
  rw [one_div, hA.weightedGeometricMean_inv_two]

/-- Self-idempotence of the weighted geometric mean on positive definite matrices: `A #_t A = A`. -/
@[simp, grind =]
theorem PosDef.weightedGeometricMean_self {A : Matrix n n 𝕜} (hA : A.PosDef) (t : ℝ) :
    weightedGeometricMean t A A = A := by
  have hmid : A ^ (-(1 : ℝ) / 2) * A * A ^ (-(1 : ℝ) / 2) = 1 := by
    calc A ^ (-(1 : ℝ) / 2) * A * A ^ (-(1 : ℝ) / 2)
        = A ^ (-(1 : ℝ) / 2) * A ^ (1 : ℝ) * A ^ (-(1 : ℝ) / 2) := by
            rw [CFC.rpow_one A hA.posSemidef.nonneg]
      _ = 1 := by
            rw [← hA.rpow_add, ← hA.rpow_add, show -(1 : ℝ) / 2 + 1 + -(1 : ℝ) / 2 = 0 by ring,
              CFC.rpow_zero A hA.posSemidef.nonneg]
  rw [weightedGeometricMean_def, hmid, CFC.one_rpow, Matrix.mul_one, ← hA.rpow_add, add_halves,
    CFC.rpow_one A hA.posSemidef.nonneg]

/-- With `A = 1`, `weightedGeometricMean t 1 B = B ^ t`. -/
@[simp, grind =]
theorem one_weightedGeometricMean (t : ℝ) (B : Matrix n n 𝕜) :
    weightedGeometricMean t (1 : Matrix n n 𝕜) B = B ^ t := by simp [weightedGeometricMean_def]

/-- With `B = 1` and `A` positive definite, `weightedGeometricMean t A 1 = A ^ (1 - t)`. -/
@[simp, grind =]
theorem PosDef.weightedGeometricMean_one_right {A : Matrix n n 𝕜} (hA : A.PosDef) (t : ℝ) :
    weightedGeometricMean t A 1 = A ^ (1 - t) := by
  rw [weightedGeometricMean_def, Matrix.mul_one, ← hA.rpow_add, hA.rpow_rpow, ← hA.rpow_add,
    ← hA.rpow_add]; congr 1; ring

/-- The weighted geometric mean of two positive definite matrices is positive definite for every
real exponent `t`. -/
theorem PosDef.weightedGeometricMean_posDef {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) : (weightedGeometricMean t A B).PosDef :=
  posDef_herm_conj ((posDef_herm_conj hB (hA.rpow_posDef (-(1 : ℝ) / 2))).rpow_posDef t)
    (hA.rpow_posDef ((1 : ℝ) / 2))

/-- Symmetry of the weighted matrix geometric mean on positive definite matrices:
`weightedGeometricMean t A B = weightedGeometricMean (1 - t) B A`. -/
theorem PosDef.weightedGeometricMean_comm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) : weightedGeometricMean t A B = weightedGeometricMean (1 - t) B A := by
  have hA2 := hA.rpow_posDef (-(1 : ℝ) / 2); have hB1 := hB.rpow_posDef ((1 : ℝ) / 2)
  set M : Matrix n n 𝕜 := A ^ (-(1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2)
  have hMM : M * Mᴴ = A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2) := by
    simp only [M, conjTranspose_mul, hA2.isHermitian.eq, hB1.isHermitian.eq, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (B ^ _), ← hB.rpow_add, add_halves,
      CFC.rpow_one B hB.posSemidef.nonneg]
  have hMM' : Mᴴ * M = (B ^ (-(1 : ℝ) / 2) * A * B ^ (-(1 : ℝ) / 2))⁻¹ := by
    rw [inv_rpow_neg_half_conj hB hA]
    simp only [M, conjTranspose_mul, hA2.isHermitian.eq, hB1.isHermitian.eq, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (A ^ _), ← hA.rpow_add,
      show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring, ← posDef_inv_eq_rpow_neg_one hA]
  have hmidB := posDef_herm_conj hA (hB.rpow_posDef (-(1 : ℝ) / 2))
  rw [weightedGeometricMean_def, weightedGeometricMean_def, ← hMM,
    rpow_mul_conjTranspose_eq (hA2.isUnit.mul hB1.isUnit) t, hMM', ← hmidB.rpow_neg (t - 1),
    neg_sub]
  simp only [conjTranspose_mul, hA2.isHermitian.eq, hB1.isHermitian.eq]
  have hcancel := rpow_conj_cancel hA ((1 : ℝ) / 2)
    (B ^ ((1 : ℝ) / 2) * (B ^ (-(1 : ℝ) / 2) * A * B ^ (-(1 : ℝ) / 2)) ^ (1 - t) *
      B ^ ((1 : ℝ) / 2))
  simpa only [neg_div, Matrix.mul_assoc] using hcancel

/-- Inversion law for the weighted geometric mean of positive definite matrices:
`(weightedGeometricMean t A B)⁻¹ = weightedGeometricMean t A⁻¹ B⁻¹`. -/
theorem PosDef.weightedGeometricMean_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) : (weightedGeometricMean t A B)⁻¹ = weightedGeometricMean t A⁻¹ B⁻¹ := by
  have hmid := posDef_herm_conj hB (hA.rpow_posDef (-(1 : ℝ) / 2))
  have hAi1 : A⁻¹ ^ ((1 : ℝ) / 2) = A ^ (-(1 : ℝ) / 2) := by rw [← hA.rpow_neg, neg_div]
  have hAi2 : A⁻¹ ^ (-(1 : ℝ) / 2) = A ^ ((1 : ℝ) / 2) := by rw [← hA.rpow_neg]; congr 1; ring
  rw [weightedGeometricMean_def, weightedGeometricMean_def, hAi1, hAi2]
  apply Matrix.inv_eq_right_inv
  have hpow_inv : (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t *
      (A ^ ((1 : ℝ) / 2) * B⁻¹ * A ^ ((1 : ℝ) / 2)) ^ t = 1 := by
    rw [← inv_rpow_neg_half_conj hA hB, ← hmid.rpow_neg t, rpow_mul_rpow_neg hmid]
  calc _ = A ^ ((1 : ℝ) / 2) * ((A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t *
        ((A ^ ((1 : ℝ) / 2) * A ^ (-(1 : ℝ) / 2)) *
          (A ^ ((1 : ℝ) / 2) * B⁻¹ * A ^ ((1 : ℝ) / 2)) ^ t)) * A ^ (-(1 : ℝ) / 2) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [rpow_half_mul_neg_half hA, Matrix.one_mul, hpow_inv, Matrix.mul_one,
        rpow_half_mul_neg_half hA]

/-- Congruence equivariance of the weighted geometric mean: for any invertible matrix `C`,
`C * weightedGeometricMean t A B * Cᴴ = weightedGeometricMean t (C * A * Cᴴ) (C * B * Cᴴ)`. -/
theorem PosDef.weightedGeometricMean_congruence {A B C : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (hC : IsUnit C) (t : ℝ) :
    C * weightedGeometricMean t A B * Cᴴ =
      weightedGeometricMean t (C * A * Cᴴ) (C * B * Cᴴ) := by
  set A' : Matrix n n 𝕜 := C * A * Cᴴ with hA'_def
  have hA' : A'.PosDef := posDef_conj_of_isUnit hA hC
  set U : Matrix n n 𝕜 := A' ^ (-(1 : ℝ) / 2) * C * A ^ ((1 : ℝ) / 2) with hU_def
  have hU_conj : Uᴴ = A ^ ((1 : ℝ) / 2) * Cᴴ * A' ^ (-(1 : ℝ) / 2) := by
    simp only [hU_def, conjTranspose_mul, (hA.rpow_posDef _).isHermitian.eq,
      (hA'.rpow_posDef _).isHermitian.eq, Matrix.mul_assoc]
  have hU_mem : U ∈ unitaryGroup n 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hU_conj]
    calc _ = A' ^ (-(1 : ℝ) / 2) * (C * (A ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 2)) * Cᴴ) *
          A' ^ (-(1 : ℝ) / 2) := by simp only [hU_def, Matrix.mul_assoc]
      _ = A' ^ (-(1 : ℝ) / 2) * A' ^ (1 : ℝ) * A' ^ (-(1 : ℝ) / 2) := by
            rw [← hA.rpow_add, add_halves, CFC.rpow_one A hA.posSemidef.nonneg, ← hA'_def,
              CFC.rpow_one A' hA'.posSemidef.nonneg]
      _ = 1 := by
            rw [← hA'.rpow_add, ← hA'.rpow_add, show -(1 : ℝ) / 2 + 1 + -(1 : ℝ) / 2 = 0 by ring,
              CFC.rpow_zero A' hA'.posSemidef.nonneg]
  have hconj : U * (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) * Uᴴ =
      A' ^ (-(1 : ℝ) / 2) * (C * B * Cᴴ) * A' ^ (-(1 : ℝ) / 2) := by
    rw [hU_conj]
    have hc : A ^ ((1 : ℝ) / 2) * (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) *
        A ^ ((1 : ℝ) / 2) = B := by simpa only [neg_div] using rpow_conj_cancel hA ((1 : ℝ) / 2) B
    calc _ = A' ^ (-(1 : ℝ) / 2) * C *
          (A ^ ((1 : ℝ) / 2) * (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) *
            A ^ ((1 : ℝ) / 2)) * Cᴴ * A' ^ (-(1 : ℝ) / 2) := by
          simp only [hU_def, Matrix.mul_assoc]
      _ = _ := by rw [hc]; simp only [Matrix.mul_assoc]
  have hrpow := (posDef_herm_conj hB (hA.rpow_posDef (-(1 : ℝ) / 2))).posSemidef.rpow_unitary_conj
    hU_mem t
  rw [hconj] at hrpow
  rw [weightedGeometricMean_def, weightedGeometricMean_def, hrpow]
  have hleft : A' ^ ((1 : ℝ) / 2) * U = C * A ^ ((1 : ℝ) / 2) := by
    simp only [hU_def, ← Matrix.mul_assoc, rpow_half_mul_neg_half hA', Matrix.one_mul]
  have hright : Uᴴ * A' ^ ((1 : ℝ) / 2) = A ^ ((1 : ℝ) / 2) * Cᴴ := by
    rw [hU_conj, Matrix.mul_assoc, Matrix.mul_assoc, rpow_neg_half_mul_half hA', Matrix.mul_one]
  calc _ = (A' ^ ((1 : ℝ) / 2) * U) * (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t *
        (Uᴴ * A' ^ ((1 : ℝ) / 2)) := by rw [hleft, hright]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Unitary equivariance of the weighted geometric mean on positive semidefinite matrices. -/
theorem PosSemidef.weightedGeometricMean_unitary_conj {A B U : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) (t : ℝ) :
    weightedGeometricMean t (U * A * Uᴴ) (U * B * Uᴴ) =
      U * weightedGeometricMean t A B * Uᴴ := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hAh : (A ^ (-(1 : ℝ) / 2)).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := -(1 : ℝ) / 2))).isHermitian
  have hmid : (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)).PosSemidef := by
    simpa only [hAh.eq] using hB.mul_mul_conjTranspose_same (A ^ (-(1 : ℝ) / 2))
  have hinner : U * A ^ (-(1 : ℝ) / 2) * Uᴴ * (U * B * Uᴴ) * (U * A ^ (-(1 : ℝ) / 2) * Uᴴ) =
      U * (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) * Uᴴ := by
    calc _ = U * A ^ (-(1 : ℝ) / 2) * (Uᴴ * U) * B * (Uᴴ * U) * A ^ (-(1 : ℝ) / 2) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU', Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [weightedGeometricMean_def, weightedGeometricMean_def, hA.rpow_unitary_conj hU,
    hA.rpow_unitary_conj hU, hinner, hmid.rpow_unitary_conj hU]
  calc _ = U * A ^ ((1 : ℝ) / 2) * (Uᴴ * U) *
        (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t * (Uᴴ * U) *
        A ^ ((1 : ℝ) / 2) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hUU', Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Scaling homogeneity of the weighted geometric mean on positive definite matrices:
`weightedGeometricMean t (c • A) (d • B) = (c ^ (1 - t) * d ^ t) • weightedGeometricMean t A B`. -/
theorem PosDef.weightedGeometricMean_smul {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (t : ℝ) :
    weightedGeometricMean t (c • A) (d • B) =
      (c ^ (1 - t) * d ^ t) • weightedGeometricMean t A B := by
  have hmid := posDef_herm_conj hB (hA.rpow_posDef (-(1 : ℝ) / 2))
  rw [weightedGeometricMean_def, weightedGeometricMean_def, hA.smul_rpow hc, hA.smul_rpow hc]
  have hinner : c ^ (-(1 : ℝ) / 2) • A ^ (-(1 : ℝ) / 2) * (d • B) *
      (c ^ (-(1 : ℝ) / 2) • A ^ (-(1 : ℝ) / 2)) =
      (c⁻¹ * d) • (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1
    rw [mul_left_comm, ← Real.rpow_add hc, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring,
      Real.rpow_neg_one, mul_comm]
  rw [hinner, hmid.smul_rpow (mul_pos (inv_pos.mpr hc) hd)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1
  rw [Real.mul_rpow (inv_pos.mpr hc).le hd.le, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  calc _ = (c ^ ((1 : ℝ) / 2) * c ^ ((1 : ℝ) / 2) * c ^ (-t)) * d ^ t := by ring
    _ = c ^ (1 - t) * d ^ t := by rw [← Real.rpow_add hc, ← Real.rpow_add hc]; congr 2; ring

/-- Determinant of the weighted geometric mean of positive definite matrices:
`(weightedGeometricMean t A B).det = (re A.det) ^ (1 - t) * (re B.det) ^ t`. -/
theorem PosDef.det_weightedGeometricMean {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) :
    (weightedGeometricMean t A B).det =
      ((RCLike.re A.det ^ (1 - t) * RCLike.re B.det ^ t : ℝ) : 𝕜) := by
  have hmid := posDef_herm_conj hB (hA.rpow_posDef (-(1 : ℝ) / 2))
  have hAdet : 0 < RCLike.re A.det := (RCLike.pos_iff.mp hA.det_pos).1
  have hBdet : 0 < RCLike.re B.det := (RCLike.pos_iff.mp hB.det_pos).1
  have hBdet_eq : B.det = ((RCLike.re B.det : ℝ) : 𝕜) :=
    det_eq_ofReal_re_of_isHermitian hB.isHermitian
  have hmid_det : RCLike.re (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)).det =
      RCLike.re A.det ^ (-1 : ℝ) * RCLike.re B.det := by
    rw [det_mul, det_mul, hA.posSemidef.det_rpow]
    conv_lhs => rw [hBdet_eq]
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_right_comm,
      ← Real.rpow_add hAdet]
    congr 2; ring
  rw [weightedGeometricMean_def, det_mul, det_mul, hA.posSemidef.det_rpow,
    hmid.posSemidef.det_rpow, hmid_det, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
  congr 1
  rw [Real.mul_rpow (Real.rpow_nonneg hAdet.le _) hBdet.le, ← Real.rpow_mul hAdet.le]
  calc _ = (RCLike.re A.det ^ ((1 : ℝ) / 2) * RCLike.re A.det ^ ((1 : ℝ) / 2) *
        RCLike.re A.det ^ ((-1 : ℝ) * t)) * RCLike.re B.det ^ t := by ring
    _ = _ := by rw [← Real.rpow_add hAdet, ← Real.rpow_add hAdet]; congr 2; ring

/-- Right-argument Loewner monotonicity of `weightedGeometricMean t A` for `t ∈ [0, 1]` on
positive semidefinite matrices. -/
theorem PosSemidef.weightedGeometricMean_mono_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (A : Matrix n n 𝕜) {B₁ B₂ : Matrix n n 𝕜} (hB₁ : B₁.PosSemidef) (hB : B₁ ≤ B₂) :
    weightedGeometricMean t A B₁ ≤ weightedGeometricMean t A B₂ := by
  have hA2 := (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := -(1 : ℝ) / 2))).isHermitian
  have hA1 := (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := (1 : ℝ) / 2))).isHermitian
  have hmid1 : (A ^ (-(1 : ℝ) / 2) * B₁ * A ^ (-(1 : ℝ) / 2)).PosSemidef := by
    simpa only [hA2.eq] using hB₁.mul_mul_conjTranspose_same (A ^ (-(1 : ℝ) / 2))
  have hle : A ^ (-(1 : ℝ) / 2) * B₁ * A ^ (-(1 : ℝ) / 2) ≤
      A ^ (-(1 : ℝ) / 2) * B₂ * A ^ (-(1 : ℝ) / 2) := by
    simpa only [hA2.eq] using conjugate_le_conjugate (A ^ (-(1 : ℝ) / 2)) hB
  simpa only [weightedGeometricMean_def, hA1.eq] using
    conjugate_le_conjugate (A ^ ((1 : ℝ) / 2)) (hmid1.rpow_le_rpow_of_mem_Icc_zero_one ht hle)

/-- Joint Loewner monotonicity of `weightedGeometricMean t` for `t ∈ [0, 1]` on positive definite
matrices: if `0 < A₁ ≤ A₂` and `0 < B₁ ≤ B₂`, then `A₁ #_t B₁ ≤ A₂ #_t B₂`. -/
theorem PosDef.weightedGeometricMean_mono {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A₁ A₂ B₁ B₂ : Matrix n n 𝕜} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef)
    (hB₂ : B₂.PosDef) (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    weightedGeometricMean t A₁ B₁ ≤ weightedGeometricMean t A₂ B₂ :=
  calc weightedGeometricMean t A₁ B₁
      ≤ weightedGeometricMean t A₁ B₂ := hB₁.posSemidef.weightedGeometricMean_mono_right ht A₁ hB
    _ = weightedGeometricMean (1 - t) B₂ A₁ := hA₁.weightedGeometricMean_comm hB₂ t
    _ ≤ weightedGeometricMean (1 - t) B₂ A₂ :=
          hA₁.posSemidef.weightedGeometricMean_mono_right
            ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ B₂ hA
    _ = weightedGeometricMean t A₂ B₂ := (hA₂.weightedGeometricMean_comm hB₂ t).symm

/-- **Weighted operator arithmetic–geometric mean inequality**: for `t ∈ [0, 1]`, positive definite
`A`, and positive semidefinite `B`, `weightedGeometricMean t A B ≤ (1 - t) • A + t • B`. -/
theorem PosDef.weightedGeometricMean_le_add {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef) :
    weightedGeometricMean t A B ≤ (1 - t) • A + t • B := by
  have hA2 := hA.rpow_posDef (-(1 : ℝ) / 2)
  have hA1 := hA.rpow_posDef ((1 : ℝ) / 2)
  set M : Matrix n n 𝕜 := A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)
  have hM : M.PosSemidef := by
    simpa only [hA2.isHermitian.eq] using hB.mul_mul_conjTranspose_same (A ^ (-(1 : ℝ) / 2))
  set U : Matrix n n 𝕜 := (hM.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  set d : n → ℝ := hM.isHermitian.eigenvalues
  have hspec : M = U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
    have h0 := hM.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have hscalar : M ^ t ≤ (1 - t) • (1 : Matrix n n 𝕜) + t • M := by
    rw [Matrix.le_iff, spectral_rpow_eq hM]
    have hdiff : (1 - t) • (1 : Matrix n n 𝕜) + t • M -
        U * diagonal (fun i ↦ ((d i ^ t : ℝ) : 𝕜)) * Uᴴ =
        U * diagonal (fun i ↦ (((1 - t) + t * d i - d i ^ t : ℝ) : 𝕜)) * Uᴴ := by
      conv_lhs => rw [hspec]
      have h1 : (1 - t) • (1 : Matrix n n 𝕜) =
          U * diagonal (fun _ : n ↦ ((1 - t : ℝ) : 𝕜)) * Uᴴ := by
        have hd1 : diagonal (fun _ : n ↦ ((1 - t : ℝ) : 𝕜)) = (1 - t) • (1 : Matrix n n 𝕜) := by
          ext i j; by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        rw [hd1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      have h2 : t • (U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ) =
          U * diagonal (t • fun i ↦ (d i : 𝕜)) * Uᴴ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.sub_apply, diagonal_apply_eq, Pi.smul_apply,
          RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, RCLike.ofReal_sub, RCLike.ofReal_add,
          RCLike.ofReal_mul]
      · simp [hij]
    rw [hdiff]
    refine (PosSemidef.diagonal fun i ↦
      RCLike.nonneg_iff.mpr ⟨?_, by simp⟩).mul_mul_conjTranspose_same U
    rw [RCLike.ofReal_re, sub_nonneg]
    simpa using Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht.2) ht.1 zero_le_one
      (hM.eigenvalues_nonneg i) (sub_add_cancel 1 t)
  have hc := conjugate_le_conjugate (A ^ ((1 : ℝ) / 2)) hscalar
  rw [hA1.isHermitian.eq, ← weightedGeometricMean_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← hA.rpow_add, add_halves, CFC.rpow_one A hA.posSemidef.nonneg] at hc
  have hB_cancel : A ^ ((1 : ℝ) / 2) * M * A ^ ((1 : ℝ) / 2) = B := by
    simpa only [M, neg_div] using rpow_conj_cancel hA ((1 : ℝ) / 2) B
  rwa [hB_cancel] at hc

/-- **Weighted operator harmonic–geometric mean inequality**: for `t ∈ [0, 1]` and positive
definite `A, B`, `((1 - t) • A⁻¹ + t • B⁻¹)⁻¹ ≤ weightedGeometricMean t A B`. -/
theorem PosDef.inv_add_inv_le_weightedGeometricMean {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    ((1 - t) • A⁻¹ + t • B⁻¹)⁻¹ ≤ weightedGeometricMean t A B := by
  have hstep := hA.inv.weightedGeometricMean_le_add ht hB.inv.posSemidef
  have hinveq : (weightedGeometricMean t A⁻¹ B⁻¹)⁻¹ = weightedGeometricMean t A B := by
    rw [← hA.weightedGeometricMean_inv hB t]
    exact Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hA.weightedGeometricMean_posDef hB t).isUnit)
  exact hinveq ▸ (hA.inv.weightedGeometricMean_posDef hB.inv t).inv_le_inv hstep

end WeightedGeometricMean

/-! ### Concrete `Fin 2` Witnesses -/

section WitnessesFinTwo

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma posDef_diagonal_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (diagonal ![(a : 𝕜), (b : 𝕜)]).PosDef :=
  PosDef.diagonal fun i ↦ RCLike.pos_iff.mpr
    ⟨by fin_cases i <;> simpa using ‹_›, by fin_cases i <;> simp⟩

private lemma weightedGeometricMean_diagonal_fin_two {a₁ a₂ b₁ b₂ : ℝ} (t : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    weightedGeometricMean t (diagonal ![(a₁ : 𝕜), (a₂ : 𝕜)]) (diagonal ![(b₁ : 𝕜), (b₂ : 𝕜)]) =
      diagonal ![((a₁ ^ (1 - t) * b₁ ^ t : ℝ) : 𝕜), ((a₂ ^ (1 - t) * b₂ ^ t : ℝ) : 𝕜)] := by
  have hvec : ∀ x y : ℝ,
      diagonal ![(x : 𝕜), (y : 𝕜)] = diagonal (fun i : Fin 2 ↦ (![x, y] i : 𝕜)) :=
    fun _ _ ↦ by congr 1; ext i; fin_cases i <;> rfl
  have ha : ∀ i : Fin 2, 0 ≤ ![a₁, a₂] i := fun i ↦ by fin_cases i <;> [exact ha₁.le; exact ha₂.le]
  have hb : ∀ i : Fin 2, 0 ≤ ![b₁, b₂] i := fun i ↦ by fin_cases i <;> [exact hb₁.le; exact hb₂.le]
  rw [hvec a₁ a₂, hvec b₁ b₂, weightedGeometricMean_def, rpow_diagonal_ofReal ha,
    rpow_diagonal_ofReal ha, diagonal_mul_diagonal, diagonal_mul_diagonal]
  have hmid : (fun i : Fin 2 ↦ ((![a₁, a₂] i ^ (-(1 : ℝ) / 2) : ℝ) : 𝕜) * (![b₁, b₂] i : 𝕜) *
      ((![a₁, a₂] i ^ (-(1 : ℝ) / 2) : ℝ) : 𝕜)) =
      fun i : Fin 2 ↦ (((![a₁, a₂] i ^ (-1 : ℝ) * ![b₁, b₂] i : ℝ) : 𝕜)) := by
    ext i; rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]; congr 1
    have hpos : 0 < ![a₁, a₂] i := by fin_cases i <;> assumption
    rw [mul_right_comm, ← Real.rpow_add hpos]; congr 2; ring
  rw [hmid, rpow_diagonal_ofReal (fun i ↦ mul_nonneg (Real.rpow_nonneg (ha i) _) (hb i)),
    diagonal_mul_diagonal, diagonal_mul_diagonal, hvec]
  congr 1; ext i
  have hx : 0 < ![a₁, a₂] i := by fin_cases i <;> assumption
  have hy : 0 < ![b₁, b₂] i := by fin_cases i <;> assumption
  rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
  have hval : ![a₁, a₂] i ^ ((1 : ℝ) / 2) * (![a₁, a₂] i ^ (-1 : ℝ) * ![b₁, b₂] i) ^ t *
      ![a₁, a₂] i ^ ((1 : ℝ) / 2) = ![a₁, a₂] i ^ (1 - t) * ![b₁, b₂] i ^ t := by
    rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) hy.le, ← Real.rpow_mul hx.le]
    calc _ = (![a₁, a₂] i ^ ((1 : ℝ) / 2) * ![a₁, a₂] i ^ ((1 : ℝ) / 2) *
          ![a₁, a₂] i ^ ((-1 : ℝ) * t)) * ![b₁, b₂] i ^ t := by ring
      _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 2; ring
  rw [hval]; fin_cases i <;> rfl

/-- Concrete `Fin 2` witness for `Matrix.weightedGeometricMean`: explicit evaluation at `t = 1 / 2`
and `t = 1 / 4`, demonstrating `A #_(1/4) B ≠ B #_(1/4) A`. -/
theorem exists_weightedGeometricMean_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((16 : ℝ) : 𝕜)]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((16 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)]
    A.PosDef ∧ B.PosDef ∧
      weightedGeometricMean (1 / 2) A B = diagonal ![((4 : ℝ) : 𝕜), ((4 : ℝ) : 𝕜)] ∧
      weightedGeometricMean (1 / 4) A B = diagonal ![((2 : ℝ) : 𝕜), ((8 : ℝ) : 𝕜)] ∧
      weightedGeometricMean (1 / 4) A B ≠ weightedGeometricMean (1 / 4) B A := by
  intro A B
  have h16 : ∀ r : ℝ, (16 : ℝ) ^ r = (2 : ℝ) ^ (4 * r) := fun r ↦ by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  have h12 : weightedGeometricMean (1 / 2) A B = diagonal ![((4 : ℝ) : 𝕜), ((4 : ℝ) : 𝕜)] := by
    rw [weightedGeometricMean_diagonal_fin_two (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; congr 1; ext i; fin_cases i <;> (dsimp; congr 1; rw [h16]; norm_num)
  have h14 : weightedGeometricMean (1 / 4) A B = diagonal ![((2 : ℝ) : 𝕜), ((8 : ℝ) : 𝕜)] := by
    rw [weightedGeometricMean_diagonal_fin_two (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; congr 1; ext i; fin_cases i <;> (dsimp; congr 1; rw [h16]; norm_num)
  have h14' : weightedGeometricMean (1 / 4) B A = diagonal ![((8 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)] := by
    rw [weightedGeometricMean_diagonal_fin_two (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; congr 1; ext i; fin_cases i <;> (dsimp; congr 1; rw [h16]; norm_num)
  refine ⟨posDef_diagonal_fin_two (by norm_num) (by norm_num),
    posDef_diagonal_fin_two (by norm_num) (by norm_num), h12, h14, fun heq ↦ ?_⟩
  rw [h14, h14'] at heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ RCLike.re (M 0 0)) heq
  simp only [diagonal_apply_eq, Matrix.cons_val_zero, RCLike.ofReal_re] at h00; norm_num at h00

/-- Concrete non-commuting `Fin 2` witness for Furuta's inequality (`p = 2`, `r = 1`), where
`0 < B ≤ A` and `¬ (B ^ 2 ≤ A ^ 2)` while `(A ^ (1/2) * B ^ 2 * A ^ (1/2)) ^ (2/3) ≤ A ^ 2`. -/
theorem exists_furuta_witness_fin_two :
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 1], ![1, 2]]
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 1], ![1, 2]]
    A.PosDef ∧ B.PosDef ∧ B ≤ A ∧ ¬ (B ^ (2 : ℝ) ≤ A ^ (2 : ℝ)) ∧
      (A ^ ((1 : ℝ) / 2) * B ^ (2 : ℝ) * A ^ ((1 : ℝ) / 2)) ^ ((1 + (1 : ℝ)) / (2 + 1)) ≤
        A ^ (1 + (1 : ℝ)) := by
  intro B A
  have h2 := not_sq_le_sq_fin_two (𝕜 := 𝕜); dsimp only at h2
  obtain ⟨hB, hA, hBA, _, hnot2⟩ := h2
  exact ⟨hA, hB, hBA, hnot2, hA.furuta_inequality hB hBA (by norm_num) (by norm_num)⟩

end WitnessesFinTwo

end Matrix
