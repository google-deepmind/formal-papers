module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Complex Continuous-Time Lyapunov Positivity and `3 × 3` Hermitian Inertia

This module establishes two self-contained finite-dimensional matrix theorems used in the
Stroh–Fu–Mielke surface impedance and subsonic secular-equation theory:

1. **Continuous-time complex Lyapunov positivity and uniqueness**:
   If `E, P, Q : Matrix n n ℂ` satisfy `Eᴴ * P + P * E = Q` with `P.IsHermitian`, `Q.PosDef`,
   and `0 < μ.re` for every `μ ∈ spectrum ℂ E`, then `P.PosDef`. Equivalently, if
   `Eᴴ * D + D * E = -Q` with `D.IsHermitian`, then `(-D).PosDef`. Moreover, the homogeneous
   Sylvester/Lyapunov equation `E₁ᴴ * B + B * E₂ = 0` has only the trivial solution `B = 0`
   whenever `spectrum ℂ E₁` and `spectrum ℂ E₂` lie in the open right half-plane. Combining
   Lyapunov positivity with the mean-value theorem on real intervals yields strict Loewner
   monotonicity `(M a - M b).PosDef` for differentiable Hermitian matrix families
   `M : ℝ → Matrix n n ℂ` whose derivative satisfies `(-(M' t)).PosDef` on `(a, b)`.
2. **`3 × 3` Hermitian matrices with positive-definite real part**:
   For `A, B : Matrix (Fin 3) (Fin 3) ℝ` with `A.PosDef` and `Bᵀ = -B`, the complex Hermitian
   matrix `M = A + i B` has at least two strictly positive eigenvalues (via congruence by the
   positive-definite real square root of `A` to `1 + i K` with `K` real `3 × 3` skew-symmetric).
   Consequently `M.PosDef ↔ 0 < M.det.re` and `M.PosSemidef ↔ 0 ≤ M.det.re`. Along a strictly
   Loewner-decreasing continuous family on `[0, vhat)`, the secular equation `(M v).det = 0` has
   at most one root and admits a unique root if and only if `0 ≤ (M 0).det.re` and either
   `(M 0).det.re = 0` or `(M v).det.re < 0` for some `v ∈ (0, vhat)`.

## Main declarations

* `Matrix.posDef_of_lyapunov`: positive definiteness of Hermitian solutions to
  `Eᴴ * P + P * E = Q` when `Q.PosDef` and `E` has spectrum in the open right half-plane.
* `Matrix.posDef_neg_of_lyapunov_neg`: positive definiteness of `-D` when `D.IsHermitian` and
  `Eᴴ * D + D * E = -Q` with `Q.PosDef`.
* `Matrix.eq_zero_of_conjTranspose_mul_add_mul_eq_zero_of_spectrum_re_pos` and
  `Matrix.eq_zero_of_lyapunov_eq_zero_of_spectrum_re_pos`: uniqueness of solutions to homogeneous
  Sylvester and Lyapunov equations `E₁ᴴ * B + B * E₂ = 0` and `Eᴴ * D + D * E = 0` with spectrum
  in the open right half-plane.
* `Matrix.posDef_sub_of_hasDerivAt_neg_posDef`: strict Loewner decrease `(M a - M b).PosDef`
  from `(-(M' t)).PosDef` on `(a, b)`.
* `Matrix.isHermitian_of_isSymm_add_I_skew`: `(A.map ofReal + I • B.map ofReal).IsHermitian`
  for real symmetric `A` and skew-symmetric `B`.
* `Matrix.det_im_eq_zero_of_isHermitian`: `(H.det).im = 0` for any complex Hermitian matrix `H`.
* `Matrix.posDef_iff_det_re_pos_of_realPart_posDef_fin3`: `M.PosDef ↔ 0 < M.det.re` for `3 × 3`
  matrices `M = A + i B` with `A.PosDef` and `Bᵀ = -B`.
* `Matrix.posSemidef_iff_det_re_nonneg_of_realPart_posDef_fin3`:
  `M.PosSemidef ↔ 0 ≤ M.det.re` for `3 × 3` matrices `M = A + i B` with `A.PosDef` and `Bᵀ = -B`.
* `Matrix.IsHermitian.posDef_iff_det_re_pos_of_realPart_fin3` and
  `Matrix.IsHermitian.posSemidef_iff_det_re_nonneg_of_realPart_fin3`: Hermitian real-part forms
  for `M : Matrix (Fin 3) (Fin 3) ℂ` with `(M.map Complex.re).PosDef`.
* `Matrix.det_re_pos_of_posDef_sub_of_det_re_nonneg_fin3` and
  `Matrix.det_re_neg_of_posDef_sub_of_det_re_nonpos_fin3`: determinant sign propagation under
  `(M₁ - M₂).PosDef`.
* `Matrix.eq_of_det_eq_zero_of_strictAnti_realPart_posDef_fin3` and
  `Matrix.existsUnique_det_eq_zero_of_strictAnti_realPart_posDef_fin3`: uniqueness and exact
  existence-and-uniqueness criterion for secular roots on `[0, vhat)`.
* `Matrix.posDef_lyapunov_fin2_witness` and `Matrix.posDef_realPart_fin3_witness`: concrete
  nontrivial witnesses in dimensions `2` and `3`.

## References

* Emilian Bulgariu, Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff, *Rayleigh waves in
  isotropic elastic materials with micro-voids*, arXiv:2309.16147 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace Matrix

/-! ### 1. Complex Continuous-Time Lyapunov Positivity and Uniqueness -/

section Lyapunov

private lemma posDef_fromBlocks_zero_iff {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℂ} {D : Matrix n n ℂ} :
    (fromBlocks A 0 0 D).PosDef ↔ A.PosDef ∧ D.PosDef := by
  classical
  have hfm := Fintype.ofFinite m
  have hfn := Fintype.ofFinite n
  constructor
  · intro h
    exact ⟨h.submatrix Sum.inl_injective, h.submatrix Sum.inr_injective⟩
  · rintro ⟨hA, hD⟩
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, hA.1.eq, hD.1.eq]
    · have hx_ne : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hx
        ext (i | j)
        · exact congr_fun h0.1 i
        · exact congr_fun h0.2 j
      have hsum : star x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x) =
          star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
            star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
        simp [fromBlocks_mulVec, dotProduct]
      rw [hsum]
      rcases hx_ne with h1 | h2
      · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1)
          (hD.posSemidef.dotProduct_mulVec_nonneg _)
      · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
          (hD.dotProduct_mulVec_pos h2)

private lemma spectrum_subset_fromBlocks_zero₂₁ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    spectrum ℂ D ⊆ spectrum ℂ (fromBlocks A B 0 D) := by
  intro μ hμ
  rw [spectrum.mem_iff] at hμ ⊢
  intro hunit
  apply hμ
  have hsub : algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) μ - fromBlocks A B 0 D =
      fromBlocks (algebraMap ℂ (Matrix m m ℂ) μ - A) (-B) 0
        (algebraMap ℂ (Matrix n n ℂ) μ - D) := by
    ext (i | i) (j | j) <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  rw [hsub, isUnit_fromBlocks_zero₂₁] at hunit
  exact hunit.2

private def unitSumFinEquiv (m : ℕ) : Unit ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv x := by rcases x with ⟨⟩ | i <;> rfl
  right_inv i := by refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma exists_unitary_blockUpper_finSucc {m : ℕ}
    (E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ,
      ∃ (lam : ℂ) (b : Matrix Unit (Fin m) ℂ) (E₂ : Matrix (Fin m) (Fin m) ℂ),
        lam ∈ spectrum ℂ E ∧
        (star U * E * U).submatrix (unitSumFinEquiv m) (unitSumFinEquiv m) =
          fromBlocks (Matrix.of fun _ _ ↦ lam) b 0 E₂ := by
  have hEig := Module.End.exists_eigenvalue (Matrix.toEuclideanLin E)
  obtain ⟨lam, hlam⟩ := hEig
  have hlam_spec : lam ∈ spectrum ℂ E := by
    rw [← Matrix.spectrum_toLpLin 2]
    exact hlam.mem_spectrum
  obtain ⟨v, hv_mem, hv_ne⟩ := hlam.exists_hasEigenvector
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  let u₀ : EuclideanSpace ℂ (Fin (m + 1)) := (‖v‖⁻¹ : ℂ) • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, hv_norm]
  have hu₀_eig : Matrix.toEuclideanLin E u₀ = lam • u₀ := by
    have hv_eig : Matrix.toEuclideanLin E v = lam • v := Module.End.mem_eigenspace_iff.mp hv_mem
    rw [map_smul, hv_eig, smul_comm]
  have hortho : Orthonormal ℂ (({0} : Set (Fin (m + 1))).domRestrict fun _ ↦ u₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [inner_self_eq_norm_sq_to_K, hu₀_norm]
  obtain ⟨bBasis, hb₀⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb_zero : bBasis 0 = u₀ := hb₀ 0 (Set.mem_singleton 0)
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    (EuclideanSpace.basisFun (Fin (m + 1)) ℂ).toBasis.toMatrix bBasis.toBasis
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ :=
    (EuclideanSpace.basisFun (Fin (m + 1)) ℂ).toMatrix_orthonormalBasis_mem_unitary bBasis
  have hU_col0 : U *ᵥ Pi.single 0 1 = ⇑u₀ := by
    ext i
    simp [U, Module.Basis.toMatrix_apply, hb_zero]
  have hEU0 : E *ᵥ (U *ᵥ Pi.single 0 1) = lam • (U *ᵥ Pi.single 0 1) := by
    ext i
    have hi := congr_arg (fun x : EuclideanSpace ℂ (Fin (m + 1)) ↦ x i) hu₀_eig
    simpa [hU_col0] using hi
  have hstarU_mul : star U * U = 1 := mem_unitaryGroup_iff'.mp hU_mem
  have hcol0 : (star U * E * U) *ᵥ Pi.single 0 1 = lam • Pi.single 0 1 := by
    calc
      (star U * E * U) *ᵥ Pi.single 0 1 = star U *ᵥ (E *ᵥ (U *ᵥ Pi.single 0 1)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = star U *ᵥ (lam • (U *ᵥ Pi.single 0 1)) := by rw [hEU0]
      _ = lam • ((star U * U) *ᵥ Pi.single 0 1) := by
        rw [mulVec_smul, ← mulVec_mulVec]
      _ = lam • Pi.single 0 1 := by rw [hstarU_mul, one_mulVec]
  let M' : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ :=
    (star U * E * U).submatrix (unitSumFinEquiv m) (unitSumFinEquiv m)
  refine ⟨U, hU_mem, lam, M'.toBlocks₁₂, M'.toBlocks₂₂, hlam_spec, ?_⟩
  ext (u | i) (v | j)
  · cases u; cases v
    have h00 := congr_fun hcol0 0
    simp only [mulVec_single_one, col_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one] at h00
    change (star U * E * U) 0 0 = lam
    exact h00
  · cases u
    rfl
  · cases v
    have hi0 := congr_fun hcol0 (Fin.succ i)
    simp only [mulVec_single_one, col_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_eq_mul, mul_zero] at hi0
    change (star U * E * U) (Fin.succ i) 0 = 0
    exact hi0
  · rfl

private lemma posDef_of_lyapunov_fin :
    ∀ (k : ℕ) {E P Q : Matrix (Fin k) (Fin k) ℂ},
      (∀ μ ∈ spectrum ℂ E, 0 < μ.re) →
      P.IsHermitian →
      Q.PosDef →
      Eᴴ * P + P * E = Q →
      P.PosDef
  | 0, _, _, _, _, hP, _, _ =>
      PosDef.of_dotProduct_mulVec_pos hP fun x hx ↦ (hx (Subsingleton.elim x 0)).elim
  | m + 1, E, P, Q, hE, hP, hQ, hLyap => by
      obtain ⟨U, hU_mem, lam, b, E₂, hlam_mem, hE_blk⟩ := exists_unitary_blockUpper_finSucc E
      let e : Unit ⊕ Fin m ≃ Fin (m + 1) := unitSumFinEquiv m
      have hU_unit : IsUnit U :=
        isUnit_iff_exists_inv.mpr ⟨star U, Matrix.mem_unitaryGroup_iff.mp hU_mem⟩
      let E₁ : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ := (star U * E * U).submatrix e e
      let P₁ : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ := (star U * P * U).submatrix e e
      let Q₁ : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ := (star U * Q * U).submatrix e e
      have hE₁_eq : E₁ = fromBlocks (Matrix.of fun _ _ ↦ lam) b 0 E₂ := hE_blk
      have hP₁_herm : P₁.IsHermitian :=
        (isHermitian_conjTranspose_mul_mul U hP).submatrix e
      have hQ₁_pd : Q₁.PosDef :=
        ((Matrix.IsUnit.posDef_star_left_conjugate_iff hU_unit).mpr hQ).submatrix e.injective
      have hLyap_U : (star U * E * U)ᴴ * (star U * P * U) +
          (star U * P * U) * (star U * E * U) = star U * Q * U := by
        have hmul_U : U * star U = 1 := mem_unitaryGroup_iff.mp hU_mem
        calc
          (star U * E * U)ᴴ * (star U * P * U) + (star U * P * U) * (star U * E * U)
              = star U * Eᴴ * (U * star U) * P * U + star U * P * (U * star U) * E * U := by
                simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
                  Matrix.mul_assoc]
          _ = star U * (Eᴴ * P + P * E) * U := by
                rw [hmul_U]
                simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = star U * Q * U := by rw [hLyap]
      have hLyap₁ : E₁ᴴ * P₁ + P₁ * E₁ = Q₁ := by
        let φ := Matrix.reindexAlgEquiv ℂ ℂ e.symm
        have hE₁' : E₁ = φ (star U * E * U) := rfl
        have hP₁' : P₁ = φ (star U * P * U) := rfl
        have hQ₁' : Q₁ = φ (star U * Q * U) := rfl
        have hconj : E₁ᴴ = φ (star U * E * U)ᴴ := by ext i j; rfl
        rw [hconj, hE₁', hP₁', hQ₁', ← map_mul, ← map_mul, ← map_add, hLyap_U]
      have hlam_pos : 0 < lam.re := hE lam hlam_mem
      have hspec_E₁ : spectrum ℂ E₁ = spectrum ℂ E := by
        let uU : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ˣ :=
          ⟨U, star U, mem_unitaryGroup_iff.mp hU_mem, mem_unitaryGroup_iff'.mp hU_mem⟩
        have h1 : E₁ = Matrix.reindexAlgEquiv ℂ ℂ e.symm (uU⁻¹ * E * uU) := rfl
        rw [h1, AlgEquiv.spectrum_eq, spectrum.units_conjugate']
      have hE₂_spec : ∀ μ ∈ spectrum ℂ E₂, 0 < μ.re := by
        intro μ hμ
        apply hE μ
        rw [← hspec_E₁, hE₁_eq]
        exact spectrum_subset_fromBlocks_zero₂₁ _ _ _ hμ
      let p₁₁ : ℂ := P₁ (Sum.inl ()) (Sum.inl ())
      let p₁₂ : Matrix Unit (Fin m) ℂ := P₁.toBlocks₁₂
      let P₂ : Matrix (Fin m) (Fin m) ℂ := P₁.toBlocks₂₂
      have hp₁₁_conj : star p₁₁ = p₁₁ := by
        simpa [p₁₁] using congr_fun (congr_fun hP₁_herm.eq (Sum.inl ())) (Sum.inl ())
      have hP₁_blocks : P₁ = fromBlocks (Matrix.of fun _ _ ↦ p₁₁) p₁₂ p₁₂ᴴ P₂ := by
        ext (u | i) (v | j)
        · cases u; cases v; rfl
        · cases u; rfl
        · cases v
          exact (congr_fun (congr_fun hP₁_herm.eq (Sum.inr i)) (Sum.inl ())).symm
        · rfl
      have hq₁₁_pos : 0 < (Q₁ (Sum.inl ()) (Sum.inl ())).re := by
        have hne : (Pi.single (Sum.inl ()) 1 : Unit ⊕ Fin m → ℂ) ≠ 0 := fun h ↦
          (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (Sum.inl ()))
        have hdot := hQ₁_pd.re_dotProduct_pos hne
        simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_subsingleton _ (),
          Pi.star_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero,
          Finset.sum_const_zero, add_zero, star_zero, zero_mul, star_one, one_mul, mul_one,
          RCLike.re_eq_complex_re] at hdot
        exact hdot
      have hLyap₁_11 : star lam * p₁₁ + p₁₁ * lam = Q₁ (Sum.inl ()) (Sum.inl ()) := by
        have h := congr_fun (congr_fun hLyap₁ (Sum.inl ())) (Sum.inl ())
        rw [hE₁_eq, hP₁_blocks, fromBlocks_conjTranspose, conjTranspose_zero] at h
        simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Fintype.sum_subsingleton _ (), fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, Matrix.of_apply, conjTranspose_apply, Matrix.zero_apply,
          zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at h
        exact h
      have hp₁₁_im : p₁₁.im = 0 := by
        have h := congr_arg Complex.im hp₁₁_conj
        simp only [Complex.star_def, Complex.conj_im, neg_eq_iff_add_eq_zero] at h
        linarith
      have hp₁₁_eq_re : p₁₁ = (p₁₁.re : ℂ) := Complex.ext rfl hp₁₁_im
      have hp₁₁_re_pos : 0 < p₁₁.re := by
        have hre := congr_arg Complex.re hLyap₁_11
        rw [hp₁₁_eq_re] at hre
        simp only [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          zero_mul] at hre
        nlinarith
      have hp₁₁_ne : p₁₁ ≠ 0 := by
        rw [hp₁₁_eq_re]
        exact Complex.ofReal_ne_zero.mpr hp₁₁_re_pos.ne'
      let C : Matrix Unit (Fin m) ℂ := (-p₁₁⁻¹) • p₁₂
      let K : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ := fromBlocks 1 C 0 1
      let Kinv : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ := fromBlocks 1 (-C) 0 1
      have hK_mul' : K * Kinv = 1 := by
        simp [K, Kinv, fromBlocks_multiply, fromBlocks_one]
      have hK_unit : IsUnit K := isUnit_iff_exists_inv.mpr ⟨Kinv, hK_mul'⟩
      let S_P : Matrix (Fin m) (Fin m) ℂ := P₂ - (p₁₁⁻¹) • (p₁₂ᴴ * p₁₂)
      have hp₁₁_one : Matrix.of (fun _ _ : Unit ↦ p₁₁) = p₁₁ • (1 : Matrix Unit Unit ℂ) := by
        ext ⟨⟩ ⟨⟩; simp
      have hp₁₁_conj' : (starRingEnd ℂ) p₁₁ = p₁₁ := hp₁₁_conj
      have hKPK : star K * P₁ * K = fromBlocks (Matrix.of fun _ _ ↦ p₁₁) 0 0 S_P := by
        rw [star_eq_conjTranspose, hP₁_blocks, hp₁₁_one]
        simp only [K, C, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
          conjTranspose_smul, fromBlocks_multiply, Matrix.one_mul,
          Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        · simp [inv_mul_cancel₀ hp₁₁_ne]
        · simp [hp₁₁_conj', mul_inv_cancel₀ hp₁₁_ne]
        · simp [S_P, hp₁₁_conj', mul_inv_cancel₀ hp₁₁_ne, sub_eq_add_neg, add_comm]
      let b' : Matrix Unit (Fin m) ℂ := Matrix.of (fun _ _ : Unit ↦ lam) * C + b - C * E₂
      have hKEK : Kinv * E₁ * K = fromBlocks (Matrix.of fun _ _ ↦ lam) b' 0 E₂ := by
        rw [hE₁_eq]
        change fromBlocks 1 (-C) 0 1 * fromBlocks (Matrix.of fun _ _ : Unit ↦ lam) b 0 E₂ *
            fromBlocks 1 C 0 1 =
          fromBlocks (Matrix.of fun _ _ : Unit ↦ lam) b' 0 E₂
        rw [fromBlocks_multiply, fromBlocks_multiply]
        simp [b', sub_eq_add_neg, add_assoc]
      let Q_K : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ := star K * Q₁ * K
      have hQK_pd : Q_K.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hK_unit).mpr hQ₁_pd
      have hQK_22_pd : Q_K.toBlocks₂₂.PosDef := hQK_pd.submatrix Sum.inr_injective
      have hLyap_K : (Kinv * E₁ * K)ᴴ * (star K * P₁ * K) +
          (star K * P₁ * K) * (Kinv * E₁ * K) = Q_K := by
        have hKH_KinvH : Kinvᴴ * star K = 1 := by
          rw [star_eq_conjTranspose, ← conjTranspose_mul, hK_mul', conjTranspose_one]
        calc
          (Kinv * E₁ * K)ᴴ * (star K * P₁ * K) + (star K * P₁ * K) * (Kinv * E₁ * K)
              = Kᴴ * E₁ᴴ * (Kinvᴴ * star K) * P₁ * K +
                  star K * P₁ * (K * Kinv) * E₁ * K := by
                simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = star K * (E₁ᴴ * P₁ + P₁ * E₁) * K := by
                rw [hKH_KinvH, hK_mul', star_eq_conjTranspose]
                simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = Q_K := by rw [hLyap₁]
      have hLyap_S : E₂ᴴ * S_P + S_P * E₂ = Q_K.toBlocks₂₂ := by
        have h := congr_arg toBlocks₂₂ hLyap_K
        rw [hKEK, hKPK, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
          fromBlocks_multiply, fromBlocks_add, toBlocks_fromBlocks₂₂] at h
        simpa [Matrix.zero_mul, Matrix.mul_zero] using h
      have hSP_herm : S_P.IsHermitian := by
        have h := (isHermitian_conjTranspose_mul_mul K hP₁_herm)
        rw [← star_eq_conjTranspose, hKPK] at h
        exact h.submatrix Sum.inr
      have hSP_pd : S_P.PosDef :=
        posDef_of_lyapunov_fin m hE₂_spec hSP_herm hQK_22_pd hLyap_S
      have hp₁₁_mat_pd : (Matrix.of (fun _ _ : Unit ↦ p₁₁)).PosDef := by
        rw [hp₁₁_one, hp₁₁_eq_re]
        have hsmul : ((p₁₁.re : ℂ) • (1 : Matrix Unit Unit ℂ)) =
            p₁₁.re • (1 : Matrix Unit Unit ℂ) := by
          ext ⟨⟩ ⟨⟩; simp [Complex.real_smul]
        rw [hsmul]
        exact PosDef.one.smul hp₁₁_re_pos
      have hKPK_pd : (star K * P₁ * K).PosDef := by
        rw [hKPK]
        exact posDef_fromBlocks_zero_iff.mpr ⟨hp₁₁_mat_pd, hSP_pd⟩
      have hP₁_pd : P₁.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hK_unit).mp hKPK_pd
      have hUPU_pd : (star U * P * U).PosDef := by
        have heq : star U * P * U = P₁.submatrix e.symm e.symm := by
          ext i j; simp [P₁]
        rw [heq]
        exact hP₁_pd.submatrix e.symm.injective
      exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hU_unit).mp hUPU_pd

/-- **Continuous-Time Complex Lyapunov Positivity Theorem**: if `E, P, Q : Matrix n n ℂ` satisfy
`Eᴴ * P + P * E = Q` with `P` Hermitian, `Q` positive definite, and every eigenvalue `μ` in the
complex spectrum of `E` having strictly positive real part `0 < μ.re`, then `P` is positive
definite. -/
theorem posDef_of_lyapunov {n : Type*} [Fintype n] [DecidableEq n]
    {E P Q : Matrix n n ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re)
    (hP : P.IsHermitian)
    (hQ : Q.PosDef)
    (hLyap : Eᴴ * P + P * E = Q) :
    P.PosDef := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hE' : ∀ μ ∈ spectrum ℂ (φ E), 0 < μ.re := by
    simpa only [AlgEquiv.spectrum_eq] using hE
  have hP' : (φ P).IsHermitian := hP.submatrix e.symm
  have hQ' : (φ Q).PosDef := hQ.submatrix e.symm.injective
  have hLyap' : (φ E)ᴴ * (φ P) + (φ P) * (φ E) = φ Q := by
    have hconj : (φ E)ᴴ = φ (Eᴴ) := by ext i j; rfl
    rw [hconj, ← map_mul, ← map_mul, ← map_add, hLyap]
  have hpd := posDef_of_lyapunov_fin (Fintype.card n) hE' hP' hQ' hLyap'
  have heq : P = (φ P).submatrix e e := by
    ext i j; simp [φ]
  rw [heq]
  exact hpd.submatrix e.injective

/-- If `Eᴴ * D + D * E = -Q` for `E, D, Q : Matrix n n ℂ` with `D` Hermitian, `Q` positive
definite, and every `μ ∈ spectrum ℂ E` satisfying `0 < μ.re`, then `-D` is positive definite. -/
theorem posDef_neg_of_lyapunov_neg {n : Type*} [Fintype n] [DecidableEq n]
    {E D Q : Matrix n n ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re)
    (hD : D.IsHermitian)
    (hQ : Q.PosDef)
    (hLyap : Eᴴ * D + D * E = -Q) :
    (-D).PosDef := by
  refine posDef_of_lyapunov hE hD.neg hQ ?_
  rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, hLyap, neg_neg]

private lemma eq_zero_of_sylvester_fin :
    ∀ (m : ℕ) {n : ℕ} {E₁ : Matrix (Fin m) (Fin m) ℂ} {E₂ : Matrix (Fin n) (Fin n) ℂ}
      {B : Matrix (Fin m) (Fin n) ℂ},
      (∀ μ ∈ spectrum ℂ E₁, 0 < μ.re) →
      (∀ ν ∈ spectrum ℂ E₂, 0 < ν.re) →
      E₁ᴴ * B + B * E₂ = 0 →
      B = 0
  | 0, _, _, _, _, _, _, _ => by
      ext i j
      exact Fin.elim0 i
  | m + 1, n, E₁, E₂, B, hE₁, hE₂, hSyl => by
      obtain ⟨U, hU_mem, lam, b, E₁₂, hlam_mem, hE₁_blk⟩ := exists_unitary_blockUpper_finSucc E₁
      let e : Unit ⊕ Fin m ≃ Fin (m + 1) := unitSumFinEquiv m
      let E₁' : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ := (star U * E₁ * U).submatrix e e
      let B' : Matrix (Unit ⊕ Fin m) (Fin n) ℂ := (star U * B).submatrix e id
      have hU_mul : U * star U = 1 := mem_unitaryGroup_iff.mp hU_mem
      have hSyl_U : (star U * E₁ * U)ᴴ * (star U * B) + (star U * B) * E₂ = 0 := by
        calc
          (star U * E₁ * U)ᴴ * (star U * B) + (star U * B) * E₂
              = star U * E₁ᴴ * (U * star U) * B + star U * B * E₂ := by
                simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
                  Matrix.mul_assoc]
          _ = star U * (E₁ᴴ * B + B * E₂) := by
                rw [hU_mul, Matrix.mul_one]
                simp only [Matrix.mul_add, Matrix.mul_assoc]
          _ = 0 := by rw [hSyl, Matrix.mul_zero]
      have hSyl' : E₁'ᴴ * B' + B' * E₂ = 0 := by
        ext i j
        have hij := congr_fun (congr_fun hSyl_U (e i)) j
        simpa [E₁', B', Matrix.mul_apply, ← e.sum_comp] using hij
      have hE₁_eq : E₁' = fromBlocks (Matrix.of fun _ _ ↦ lam) b 0 E₁₂ := hE₁_blk
      have hlam_pos : 0 < lam.re := hE₁ lam hlam_mem
      have hspec_E₁' : spectrum ℂ E₁' = spectrum ℂ E₁ := by
        let uU : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ˣ :=
          ⟨U, star U, mem_unitaryGroup_iff.mp hU_mem, mem_unitaryGroup_iff'.mp hU_mem⟩
        have h1 : E₁' = Matrix.reindexAlgEquiv ℂ ℂ e.symm (uU⁻¹ * E₁ * uU) := rfl
        rw [h1, AlgEquiv.spectrum_eq, spectrum.units_conjugate']
      have hE₁₂_spec : ∀ μ ∈ spectrum ℂ E₁₂, 0 < μ.re := by
        intro μ hμ
        apply hE₁ μ
        rw [← hspec_E₁', hE₁_eq]
        exact spectrum_subset_fromBlocks_zero₂₁ _ _ _ hμ
      have hK_unit : IsUnit (E₂ + (star lam) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        have hnot : -star lam ∉ spectrum ℂ E₂ := by
          intro hmem
          have hpos := hE₂ (-star lam) hmem
          simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hpos
          linarith
        rw [spectrum.mem_iff, not_not] at hnot
        have hneg : E₂ + (star lam) • (1 : Matrix (Fin n) (Fin n) ℂ) =
            -(algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (-star lam) - E₂) := by
          rw [Algebra.algebraMap_eq_smul_one, neg_smul, neg_sub, sub_neg_eq_add]
        rw [hneg]
        exact hnot.neg
      have hE₁H_00 : E₁'ᴴ (Sum.inl ()) (Sum.inl ()) = star lam := by
        rw [hE₁_eq, conjTranspose_apply, fromBlocks_apply₁₁]; rfl
      have hE₁H_0r : ∀ k : Fin m, E₁'ᴴ (Sum.inl ()) (Sum.inr k) = 0 := fun k ↦ by
        rw [hE₁_eq, conjTranspose_apply, fromBlocks_apply₂₁]; simp
      have hE₁H_rr : ∀ i k : Fin m, E₁'ᴴ (Sum.inr i) (Sum.inr k) = E₁₂ᴴ i k := fun i k ↦ by
        rw [hE₁_eq, conjTranspose_apply, fromBlocks_apply₂₂]; rfl
      let r : Matrix Unit (Fin n) ℂ := fun _ j ↦ B' (Sum.inl ()) j
      have hr_mul : r * (E₂ + (star lam) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
        ext u j
        cases u
        have hj := congr_fun (congr_fun hSyl' (Sum.inl ())) j
        simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Fintype.sum_subsingleton _ (), hE₁H_00, hE₁H_0r, zero_mul, Finset.sum_const_zero,
          add_zero, Matrix.zero_apply] at hj
        change ∑ l : Fin n, B' (Sum.inl ()) l * (E₂ + (star lam) • (1 : Matrix (Fin n) (Fin n) ℂ))
          l j = 0
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        linear_combination hj
      have hr_zero : r = 0 := by
        obtain ⟨Kinv, hKinv⟩ := isUnit_iff_exists_inv.mp hK_unit
        calc
          r = r * 1 := (Matrix.mul_one r).symm
          _ = r * ((E₂ + (star lam) • (1 : Matrix (Fin n) (Fin n) ℂ)) * Kinv) := by rw [hKinv]
          _ = (r * (E₂ + (star lam) • (1 : Matrix (Fin n) (Fin n) ℂ))) * Kinv := by
              rw [Matrix.mul_assoc]
          _ = 0 := by rw [hr_mul, Matrix.zero_mul]
      have hB'_top : ∀ j : Fin n, B' (Sum.inl ()) j = 0 := fun j ↦
        congr_fun (congr_fun hr_zero ()) j
      let B₂ : Matrix (Fin m) (Fin n) ℂ := fun i j ↦ B' (Sum.inr i) j
      have hSyl₂ : E₁₂ᴴ * B₂ + B₂ * E₂ = 0 := by
        ext i j
        have hij := congr_fun (congr_fun hSyl' (Sum.inr i)) j
        simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
          hB'_top, mul_zero, zero_add, hE₁H_rr, Matrix.zero_apply] at hij
        exact hij
      have hB₂_zero : B₂ = 0 := eq_zero_of_sylvester_fin m hE₁₂_spec hE₂ hSyl₂
      have hB'_zero : B' = 0 := by
        ext (⟨⟩ | i) j
        · exact hB'_top j
        · exact congr_fun (congr_fun hB₂_zero i) j
      have hstarUB : star U * B = 0 := by
        ext i j
        have hij := congr_fun (congr_fun hB'_zero (e.symm i)) j
        simpa [B'] using hij
      calc
        B = (U * star U) * B := by rw [hU_mul, Matrix.one_mul]
        _ = U * (star U * B) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hstarUB, Matrix.mul_zero]

/-- **Sylvester uniqueness for open-right-half-plane spectra**: if `E₁ : Matrix m m ℂ` and
`E₂ : Matrix n n ℂ` have every complex eigenvalue in the open right half-plane `0 < μ.re` and
`B : Matrix m n ℂ` satisfies `E₁ᴴ * B + B * E₂ = 0`, then `B = 0`. -/
theorem eq_zero_of_conjTranspose_mul_add_mul_eq_zero_of_spectrum_re_pos {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {E₁ : Matrix m m ℂ} {E₂ : Matrix n n ℂ} {B : Matrix m n ℂ}
    (hE₁ : ∀ μ ∈ spectrum ℂ E₁, 0 < μ.re)
    (hE₂ : ∀ ν ∈ spectrum ℂ E₂, 0 < ν.re)
    (hSyl : E₁ᴴ * B + B * E₂ = 0) :
    B = 0 := by
  let e₁ : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let e₂ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let φ₁ := Matrix.reindexAlgEquiv ℂ ℂ e₁
  let φ₂ := Matrix.reindexAlgEquiv ℂ ℂ e₂
  have hE₁' : ∀ μ ∈ spectrum ℂ (φ₁ E₁), 0 < μ.re := by
    simpa only [AlgEquiv.spectrum_eq] using hE₁
  have hE₂' : ∀ ν ∈ spectrum ℂ (φ₂ E₂), 0 < ν.re := by
    simpa only [AlgEquiv.spectrum_eq] using hE₂
  let B' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℂ :=
    B.submatrix e₁.symm e₂.symm
  have hSyl' : (φ₁ E₁)ᴴ * B' + B' * φ₂ E₂ = 0 := by
    ext i j
    have hij := congr_fun (congr_fun hSyl (e₁.symm i)) (e₂.symm j)
    simpa [φ₁, φ₂, B', Matrix.mul_apply, ← e₁.symm.sum_comp, ← e₂.symm.sum_comp] using hij
  have hB'_zero : B' = 0 := eq_zero_of_sylvester_fin (Fintype.card m) hE₁' hE₂' hSyl'
  ext i j
  simpa [B'] using congr_fun (congr_fun hB'_zero (e₁ i)) (e₂ j)

/-- **Homogeneous Lyapunov uniqueness**: if `E, D : Matrix n n ℂ` satisfy `Eᴴ * D + D * E = 0`
and every `μ ∈ spectrum ℂ E` has `0 < μ.re`, then `D = 0`. -/
theorem eq_zero_of_lyapunov_eq_zero_of_spectrum_re_pos {n : Type*} [Fintype n] [DecidableEq n]
    {E D : Matrix n n ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re)
    (hLyap : Eᴴ * D + D * E = 0) :
    D = 0 :=
  eq_zero_of_conjTranspose_mul_add_mul_eq_zero_of_spectrum_re_pos hE hE hLyap

/-- If `M : ℝ → Matrix n n ℂ` is continuous on `[a, b]` (`a < b`), Hermitian on `[a, b]`, and has
derivative `M' t` on `(a, b)` with `-(M' t)` positive definite, then `M a - M b` is positive
definite. -/
theorem posDef_sub_of_hasDerivAt_neg_posDef {n : Type*} [Finite n]
    {M M' : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn M (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt M (M' t) t)
    (hHerm : ∀ t ∈ Set.Icc a b, (M t).IsHermitian)
    (hneg : ∀ t ∈ Set.Ioo a b, (-(M' t)).PosDef) :
    (M a - M b).PosDef := by
  have := Fintype.ofFinite n
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab.le
  have hHerm_sub : (M a - M b).IsHermitian := (hHerm a ha_mem).sub (hHerm b hb_mem)
  refine PosDef.of_dotProduct_mulVec_pos hHerm_sub fun x hx ↦ ?_
  have h_im_zero : (star x ⬝ᵥ ((M a - M b) *ᵥ x)).im = 0 := by
    have hself : star (star x ⬝ᵥ ((M a - M b) *ᵥ x)) = star x ⬝ᵥ ((M a - M b) *ᵥ x) := by
      rw [hHerm_sub.star_dotProduct_mulVec_comm]
    have him := congr_arg Complex.im hself
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  let φ : ℝ → ℝ := fun u ↦ (star x ⬝ᵥ (M u *ᵥ x)).re
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := by
    have hsum : φ = fun u ↦ ∑ i, ∑ j, ((star (x i) * x j) * M u i j).re := by
      ext u
      simp only [φ, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact congrArg Complex.re (by ring)
    rw [hsum]
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    have hij : ContinuousOn (fun u ↦ M u i j) (Set.Icc a b) :=
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hcont)
    exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hij)
  have hφ_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt φ ((star x ⬝ᵥ (M' u *ᵥ x)).re) u := by
    intro u hu
    have hM_ij : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' u i j) u := fun i j ↦
      hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hderiv u hu)) i) j
    have hquad : HasDerivAt (fun t ↦ star x ⬝ᵥ (M t *ᵥ x)) (star x ⬝ᵥ (M' u *ᵥ x)) u := by
      have hfn : (fun t ↦ star x ⬝ᵥ (M t *ᵥ x)) =
          fun t ↦ ∑ i, ∑ j, (star (x i) * x j) * M t i j := by
        ext t
        simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hval : star x ⬝ᵥ (M' u *ᵥ x) = ∑ i, ∑ j, (star (x i) * x j) * M' u i j := by
        simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfn, hval]
      exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (hM_ij i j).const_mul (star (x i) * x j)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hquad
  have hanti : StrictAntiOn φ (Set.Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b) hφ_cont fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hφ_deriv u hu).deriv]
    have hpos := (hneg u hu).re_dotProduct_pos hx
    simp only [neg_mulVec, dotProduct_neg, RCLike.re_eq_complex_re, Complex.neg_re,
      Left.neg_pos_iff] at hpos
    exact hpos
  have hlt : φ b < φ a := hanti ha_mem hb_mem hab
  have hre_pos : 0 < (star x ⬝ᵥ ((M a - M b) *ᵥ x)).re := by
    have hsub_re : (star x ⬝ᵥ ((M a - M b) *ᵥ x)).re = φ a - φ b := by
      simp [φ, sub_mulVec, dotProduct_sub]
    linarith
  rw [Complex.pos_iff]
  exact ⟨hre_pos, h_im_zero.symm⟩

end Lyapunov

/-! ### 2. `3 × 3` Hermitian Matrices with Positive-Definite Real Part -/

section Fin3Inertia

/-- A complex matrix `A + i B` built from a real symmetric matrix `A` and a real skew-symmetric
matrix `B` is Hermitian. -/
theorem isHermitian_of_isSymm_add_I_skew {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : Bᵀ = -B) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).IsHermitian := by
  ext i j
  have hAij : A j i = A i j := congrFun (congrFun hA.eq i) j
  have hBij : B j i = -B i j := by simpa [transpose_apply] using congrFun (congrFun hB i) j
  simp [conjTranspose_apply, hAij, hBij]

/-- The determinant of a complex Hermitian matrix has zero imaginary part. -/
theorem det_im_eq_zero_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) : H.det.im = 0 := by
  have hconj : star H.det = H.det := by rw [← det_conjTranspose, hH.eq]
  simpa only [Complex.star_def, Complex.conj_eq_iff_im] using hconj

private lemma skew_diag_eq_zero {n : Type*} {K : Matrix n n ℝ} (hK : Kᵀ = -K) (i : n) :
    K i i = 0 := by
  have h := congrFun (congrFun hK i) i
  simp only [transpose_apply, Matrix.neg_apply] at h
  linarith

private lemma skew_apply_swap {n : Type*} {K : Matrix n n ℝ} (hK : Kᵀ = -K) (i j : n) :
    K j i = -K i j := by
  simpa [transpose_apply] using congrFun (congrFun hK i) j

private lemma one_add_I_smul_apply {K : Matrix (Fin 3) (Fin 3) ℝ} (i j : Fin 3) :
    (1 + Complex.I • K.map Complex.ofReal) i j =
      (if i = j then (1 : ℂ) else 0) + Complex.I * (K i j : ℂ) := by
  change (1 : Matrix (Fin 3) (Fin 3) ℂ) i j + Complex.I * (K i j : ℂ) = _
  rw [Matrix.one_apply]

private lemma det_one_add_I_smul_of_skew_fin3 {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : Kᵀ = -K) :
    (1 + Complex.I • K.map Complex.ofReal).det =
      ((1 - (K 0 1 ^ 2 + K 0 2 ^ 2 + K 1 2 ^ 2) : ℝ) : ℂ) := by
  rw [det_fin_three]
  have h00 : K 0 0 = 0 := skew_diag_eq_zero hK 0
  have h11 : K 1 1 = 0 := skew_diag_eq_zero hK 1
  have h22 : K 2 2 = 0 := skew_diag_eq_zero hK 2
  have h10 : K 1 0 = -K 0 1 := skew_apply_swap hK 0 1
  have h20 : K 2 0 = -K 0 2 := skew_apply_swap hK 0 2
  have h21 : K 2 1 = -K 1 2 := skew_apply_swap hK 1 2
  simp only [one_add_I_smul_apply, h00, h11, h22, h10, h20, h21, Complex.ofReal_zero, mul_zero,
    add_zero, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add,
    Complex.ofReal_pow]
  norm_num
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma re_dotProduct_one_add_I_smul_of_skew_fin3_ge
    {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : Kᵀ = -K) (x : Fin 3 → ℂ) :
    let r := Real.sqrt (K 0 1 ^ 2 + K 0 2 ^ 2 + K 1 2 ^ 2)
    (1 - r) * (star x ⬝ᵥ x).re ≤
      (star x ⬝ᵥ ((1 + Complex.I • K.map Complex.ofReal) *ᵥ x)).re := by
  intro r
  set a := K 0 1
  set b := K 0 2
  set c := K 1 2
  set u₀ := (x 0).re; set u₁ := (x 1).re; set u₂ := (x 2).re
  set v₀ := (x 0).im; set v₁ := (x 1).im; set v₂ := (x 2).im
  have h00 : K 0 0 = 0 := skew_diag_eq_zero hK 0
  have h11 : K 1 1 = 0 := skew_diag_eq_zero hK 1
  have h22 : K 2 2 = 0 := skew_diag_eq_zero hK 2
  have h10 : K 1 0 = -a := skew_apply_swap hK 0 1
  have h20 : K 2 0 = -b := skew_apply_swap hK 0 2
  have h21 : K 2 1 = -c := skew_apply_swap hK 1 2
  have hnorm_re : (star x ⬝ᵥ x).re =
      u₀ ^ 2 + v₀ ^ 2 + u₁ ^ 2 + v₁ ^ 2 + u₂ ^ 2 + v₂ ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, u₀, u₁, u₂, v₀, v₁, v₂]
    ring
  have hquad_re : (star x ⬝ᵥ ((1 + Complex.I • K.map Complex.ofReal) *ᵥ x)).re =
      (star x ⬝ᵥ x).re -
        2 * (a * (u₀ * v₁ - u₁ * v₀) + b * (u₀ * v₂ - u₂ * v₀) + c * (u₁ * v₂ - u₂ * v₁)) := by
    rw [hnorm_re]
    simp only [dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, one_add_I_smul_apply,
      h00, h11, h22, h10, h20, h21, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_zero,
      Complex.ofReal_neg, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, u₀, u₁, u₂, v₀, v₁, v₂, a, b, c]
    norm_num
    ring
  set w₀ := u₀ * v₁ - u₁ * v₀
  set w₁ := u₀ * v₂ - u₂ * v₀
  set w₂ := u₁ * v₂ - u₂ * v₁
  set U := u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2
  set V := v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2
  set S := u₀ ^ 2 + v₀ ^ 2 + u₁ ^ 2 + v₁ ^ 2 + u₂ ^ 2 + v₂ ^ 2
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hcs1 : (a * w₀ + b * w₁ + c * w₂) ^ 2 ≤ r ^ 2 * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2) := by
    rw [hr_sq]
    nlinarith [sq_nonneg (a * w₁ - b * w₀), sq_nonneg (a * w₂ - c * w₀),
      sq_nonneg (b * w₂ - c * w₁)]
  have hlagrange : w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 ≤ U * V := by
    nlinarith [sq_nonneg (u₀ * v₀ + u₁ * v₁ + u₂ * v₂)]
  have hamgm : 4 * (U * V) ≤ S ^ 2 := by
    have hSUV : S = U + V := by ring
    rw [hSUV]
    nlinarith [sq_nonneg (U - V)]
  have hsq_bound : (2 * (a * w₀ + b * w₁ + c * w₂)) ^ 2 ≤ (r * S) ^ 2 := by
    have hr2_nonneg : 0 ≤ r ^ 2 := sq_nonneg r
    have h4w : 4 * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2) ≤ 4 * (U * V) := by linarith
    calc
      (2 * (a * w₀ + b * w₁ + c * w₂)) ^ 2
          = 4 * (a * w₀ + b * w₁ + c * w₂) ^ 2 := by ring
      _ ≤ 4 * (r ^ 2 * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2)) := mul_le_mul_of_nonneg_left hcs1 (by norm_num)
      _ = r ^ 2 * (4 * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2)) := by ring
      _ ≤ r ^ 2 * (4 * (U * V)) := mul_le_mul_of_nonneg_left h4w hr2_nonneg
      _ ≤ r ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_left hamgm hr2_nonneg
      _ = (r * S) ^ 2 := by ring
  have hrS_nonneg : 0 ≤ r * S := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hlin_bound : 2 * (a * w₀ + b * w₁ + c * w₂) ≤ r * S :=
    (abs_le_of_sq_le_sq' hsq_bound hrS_nonneg).2
  rw [hquad_re, hnorm_re]
  change (1 - r) * S ≤ S - 2 * (a * w₀ + b * w₁ + c * w₂)
  linarith

private lemma exists_eigenvector_one_add_I_smul_of_skew_fin3
    {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : Kᵀ = -K)
    (hr : 0 < Real.sqrt (K 0 1 ^ 2 + K 0 2 ^ 2 + K 1 2 ^ 2)) :
    ∃ x : Fin 3 → ℂ, x ≠ 0 ∧
      (1 + Complex.I • K.map Complex.ofReal) *ᵥ x =
        ((1 - Real.sqrt (K 0 1 ^ 2 + K 0 2 ^ 2 + K 1 2 ^ 2) : ℝ) : ℂ) • x := by
  set a := K 0 1
  set b := K 0 2
  set c := K 1 2
  set r := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hpos_sq : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [← hr_sq]
    exact sq_pos_of_pos hr
  have h00 : K 0 0 = 0 := skew_diag_eq_zero hK 0
  have h11 : K 1 1 = 0 := skew_diag_eq_zero hK 1
  have h22 : K 2 2 = 0 := skew_diag_eq_zero hK 2
  have h10 : K 1 0 = -a := skew_apply_swap hK 0 1
  have h20 : K 2 0 = -b := skew_apply_swap hK 0 2
  have h21 : K 2 1 = -c := skew_apply_swap hK 1 2
  have hu_ex : ∃ u : Fin 3 → ℝ, u ≠ 0 ∧ c * u 0 - b * u 1 + a * u 2 = 0 := by
    by_cases hac : a ≠ 0 ∨ c ≠ 0
    · refine ⟨![a, 0, -c], ?_, ?_⟩
      · intro hu0
        rcases hac with ha | hc
        · exact ha (by simpa using congrFun hu0 0)
        · exact hc (by simpa [neg_eq_zero] using congrFun hu0 2)
      · simp; ring
    · push Not at hac
      have hb : b ≠ 0 := by
        intro hb0
        rw [hac.1, hb0, hac.2] at hpos_sq
        norm_num at hpos_sq
      refine ⟨![b, c, 0], ?_, ?_⟩
      · intro hu0
        exact hb (by simpa using congrFun hu0 0)
      · simp; ring
  obtain ⟨u, hu_ne, hu_orth⟩ := hu_ex
  let x : Fin 3 → ℂ := (r : ℂ) • (Complex.ofReal ∘ u) - Complex.I • (Complex.ofReal ∘ (K *ᵥ u))
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    apply hu_ne
    ext i
    have hi := congr_arg Complex.re (congrFun hx0 i)
    simp only [x, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.I_re,
      Complex.I_im, zero_mul, Pi.zero_apply, Complex.zero_re] at hi
    exact (mul_eq_zero.mp (by linarith)).resolve_left hr.ne'
  · have hK2u : K *ᵥ (K *ᵥ u) = -(r ^ 2) • u := by
      ext i
      fin_cases i
      · simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
        norm_num [h00, h10, h20, h11, h21, h22]
        rw [hr_sq]
        linear_combination c * hu_orth
      · simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
        norm_num [h00, h10, h20, h11, h21, h22]
        rw [hr_sq]
        linear_combination -(b * hu_orth)
      · simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
        norm_num [h00, h10, h20, h11, h21, h22]
        rw [hr_sq]
        linear_combination a * hu_orth
    ext i
    have hKxu : ((K.map Complex.ofReal) *ᵥ x) i =
        (r : ℂ) * ((K *ᵥ u) i : ℂ) - Complex.I * ((K *ᵥ (K *ᵥ u)) i : ℂ) := by
      simp only [x, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hmap : ∀ v : Fin 3 → ℝ,
          ((K.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ v)) i = ((K *ᵥ v) i : ℂ) := by
        intro v
        simp [mulVec, dotProduct]
      rw [hmap u, hmap (K *ᵥ u)]
    have hK2u_i : (K *ᵥ (K *ᵥ u)) i = -(r ^ 2) * u i := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hK2u i
    simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hKxu, hK2u_i, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_one]
    simp only [x, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    linear_combination ((r : ℂ) ^ 2 * (u i : ℂ)) * Complex.I_sq

private lemma posDef_one_add_I_smul_iff_fin3 {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : Kᵀ = -K) :
    (1 + Complex.I • K.map Complex.ofReal).PosDef ↔
      0 < (1 + Complex.I • K.map Complex.ofReal).det.re := by
  have hHerm : (1 + Complex.I • K.map Complex.ofReal).IsHermitian := by
    rw [← Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
    exact isHermitian_of_isSymm_add_I_skew isSymm_one hK
  set N := 1 + Complex.I • K.map Complex.ofReal
  set r := Real.sqrt (K 0 1 ^ 2 + K 0 2 ^ 2 + K 1 2 ^ 2)
  have hdet_re : N.det.re = 1 - r ^ 2 := by
    rw [show N = 1 + Complex.I • K.map Complex.ofReal from rfl,
      det_one_add_I_smul_of_skew_fin3 hK, Complex.ofReal_re,
      Real.sq_sqrt (by positivity)]
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  rw [hdet_re]
  constructor
  · intro hN
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
    · rw [← hr0]; norm_num
    · obtain ⟨x, hx_ne, hx_eig⟩ := exists_eigenvector_one_add_I_smul_of_skew_fin3 hK hrpos
      have hpos := hN.re_dotProduct_pos hx_ne
      rw [RCLike.re_eq_complex_re] at hpos
      have hx_norm_pos : 0 < (star x ⬝ᵥ x).re := by
        have h1 := (PosDef.one (n := Fin 3) (R := ℂ)).re_dotProduct_pos hx_ne
        simpa [one_mulVec] using h1
      have hdot : (star x ⬝ᵥ (N *ᵥ x)).re = (1 - r) * (star x ⬝ᵥ x).re := by
        rw [show N *ᵥ x = ((1 - r : ℝ) : ℂ) • x from hx_eig, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hdot] at hpos
      have h1r : 0 < 1 - r := pos_of_mul_pos_left hpos hx_norm_pos.le
      nlinarith
  · intro h1r2
    have h1r : 0 < 1 - r := by nlinarith
    refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have him : (star x ⬝ᵥ (N *ᵥ x)).im = 0 := hHerm.im_star_dotProduct_mulVec_self x
    have hx_norm_pos : 0 < (star x ⬝ᵥ x).re := by
      have h1 := (PosDef.one (n := Fin 3) (R := ℂ)).re_dotProduct_pos hx
      simpa [one_mulVec] using h1
    have hge := re_dotProduct_one_add_I_smul_of_skew_fin3_ge hK x
    have hre_pos : 0 < (star x ⬝ᵥ (N *ᵥ x)).re :=
      lt_of_lt_of_le (mul_pos h1r hx_norm_pos) hge
    rw [Complex.pos_iff]
    exact ⟨hre_pos, him.symm⟩

private lemma posSemidef_one_add_I_smul_iff_fin3 {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : Kᵀ = -K) :
    (1 + Complex.I • K.map Complex.ofReal).PosSemidef ↔
      0 ≤ (1 + Complex.I • K.map Complex.ofReal).det.re := by
  have hHerm : (1 + Complex.I • K.map Complex.ofReal).IsHermitian := by
    rw [← Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
    exact isHermitian_of_isSymm_add_I_skew isSymm_one hK
  set N := 1 + Complex.I • K.map Complex.ofReal
  set r := Real.sqrt (K 0 1 ^ 2 + K 0 2 ^ 2 + K 1 2 ^ 2)
  have hdet_re : N.det.re = 1 - r ^ 2 := by
    rw [show N = 1 + Complex.I • K.map Complex.ofReal from rfl,
      det_one_add_I_smul_of_skew_fin3 hK, Complex.ofReal_re,
      Real.sq_sqrt (by positivity)]
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  rw [hdet_re]
  constructor
  · intro hN
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
    · rw [← hr0]; norm_num
    · obtain ⟨x, hx_ne, hx_eig⟩ := exists_eigenvector_one_add_I_smul_of_skew_fin3 hK hrpos
      have hnonneg := hN.re_dotProduct_nonneg x
      rw [RCLike.re_eq_complex_re] at hnonneg
      have hx_norm_pos : 0 < (star x ⬝ᵥ x).re := by
        have h1 := (PosDef.one (n := Fin 3) (R := ℂ)).re_dotProduct_pos hx_ne
        simpa [one_mulVec] using h1
      have hdot : (star x ⬝ᵥ (N *ᵥ x)).re = (1 - r) * (star x ⬝ᵥ x).re := by
        rw [show N *ᵥ x = ((1 - r : ℝ) : ℂ) • x from hx_eig, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hdot] at hnonneg
      have h1r : 0 ≤ 1 - r := nonneg_of_mul_nonneg_left hnonneg hx_norm_pos
      nlinarith
  · intro h1r2
    have h1r : 0 ≤ 1 - r := by nlinarith
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    have him : (star x ⬝ᵥ (N *ᵥ x)).im = 0 := hHerm.im_star_dotProduct_mulVec_self x
    have hx_norm_nonneg : 0 ≤ (star x ⬝ᵥ x).re := by
      have h1 := (PosSemidef.one (n := Fin 3) (R := ℂ)).re_dotProduct_nonneg x
      simpa [one_mulVec] using h1
    have hge := re_dotProduct_one_add_I_smul_of_skew_fin3_ge hK x
    have hre_nonneg : 0 ≤ (star x ⬝ᵥ (N *ᵥ x)).re :=
      le_trans (mul_nonneg h1r hx_norm_nonneg) hge
    rw [Complex.nonneg_iff]
    exact ⟨hre_nonneg, him.symm⟩

private lemma congruence_realPart_posDef_reduction {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : Bᵀ = -B) :
    ∃ (U : Matrix n n ℂ) (K : Matrix n n ℝ) (d : ℝ),
      IsUnit U ∧ Kᵀ = -K ∧ 0 < d ∧
      U * (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) * star U =
        1 + Complex.I • K.map Complex.ofReal ∧
      (1 + Complex.I • K.map Complex.ofReal).det.re =
        d * (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).det.re := by
  obtain ⟨C, hC⟩ := hA.exists_generalLinearGroup_mul_transpose_eq
  let Cmat : Matrix n n ℝ := C
  let Cinv : Matrix n n ℝ := ↑(C⁻¹)
  have hC_mul : Cinv * Cmat = 1 := by simp [Cinv, Cmat]
  have hC_mul' : Cmat * Cinv = 1 := by simp [Cinv, Cmat]
  have hCt_mul : Cmatᵀ * Cinvᵀ = 1 := by
    rw [← transpose_mul, hC_mul, transpose_one]
  let U : Matrix n n ℂ := Cinv.map Complex.ofReal
  let V : Matrix n n ℂ := Cmat.map Complex.ofReal
  have hmap_mul : ∀ X Y : Matrix n n ℝ,
      X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal := fun X Y ↦
    (Matrix.map_mul (f := Complex.ofRealHom)).symm
  have hU_unit : IsUnit U := by
    refine isUnit_iff_exists_inv.mpr ⟨V, ?_⟩
    rw [hmap_mul, hC_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hU_star : star U = (Cinvᵀ).map Complex.ofReal := by
    ext i j
    simp [U, transpose_apply]
  let K : Matrix n n ℝ := Cinv * B * Cinvᵀ
  have hK_skew : Kᵀ = -K := by
    simp only [K, transpose_mul, transpose_transpose, hB, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
  have hUMU : U * (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) * star U =
      1 + Complex.I • K.map Complex.ofReal := by
    have h1 : U * A.map Complex.ofReal * star U = 1 := by
      rw [hU_star]
      calc
        Cinv.map Complex.ofReal * A.map Complex.ofReal * (Cinvᵀ).map Complex.ofReal
            = (Cinv * A * Cinvᵀ).map Complex.ofReal := by rw [hmap_mul, hmap_mul]
        _ = ((Cinv * Cmat) * (Cmatᵀ * Cinvᵀ)).map Complex.ofReal := by
              rw [← hC]; simp only [Cmat, Matrix.mul_assoc]
        _ = 1 := by
              rw [hC_mul, hCt_mul, Matrix.mul_one,
                Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
    have h2 : U * (Complex.I • B.map Complex.ofReal) * star U =
        Complex.I • K.map Complex.ofReal := by
      rw [hU_star]
      simp only [U, K, Matrix.mul_smul, Matrix.smul_mul]
      rw [hmap_mul, hmap_mul]
    rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
  have hCinv_det_ne : Cinv.det ≠ 0 := by
    intro h0
    have h1 : (Cinv * Cmat).det = 1 := by rw [hC_mul, det_one]
    rw [det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨U, K, Cinv.det ^ 2, hU_unit, hK_skew, sq_pos_of_ne_zero hCinv_det_ne, hUMU, ?_⟩
  rw [← hUMU, det_mul, det_mul, hU_star]
  have hU_det : U.det = (Cinv.det : ℂ) := by
    rw [show U = Complex.ofRealHom.mapMatrix Cinv from rfl, ← RingHom.map_det]
    rfl
  have hUt_det : ((Cinvᵀ).map Complex.ofReal).det = (Cinv.det : ℂ) := by
    rw [show (Cinvᵀ).map Complex.ofReal = Complex.ofRealHom.mapMatrix Cinvᵀ from rfl,
      ← RingHom.map_det, det_transpose]
    rfl
  rw [hU_det, hUt_det]
  have hmul : (Cinv.det : ℂ) * (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).det *
      (Cinv.det : ℂ) =
      ((Cinv.det ^ 2 : ℝ) : ℂ) * (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).det := by
    push_cast; ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **3 × 3 Positive-Real-Part Inertia Criterion (Positive Definite)**:
for real `3 × 3` matrices `A, B` with `A` positive definite and `B` skew-symmetric (`Bᵀ = -B`),
the Hermitian matrix `M = A + i B` is positive definite if and only if `0 < M.det.re`. -/
theorem posDef_iff_det_re_pos_of_realPart_posDef_fin3 {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (hB : Bᵀ = -B) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).PosDef ↔
      0 < (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).det.re := by
  obtain ⟨U, K, d, hU, hK, hd, hUMU, hdet⟩ := congruence_realPart_posDef_reduction hA hB
  rw [← Matrix.IsUnit.posDef_star_right_conjugate_iff hU, hUMU,
    posDef_one_add_I_smul_iff_fin3 hK, hdet, mul_pos_iff_of_pos_left hd]

/-- **3 × 3 Positive-Real-Part Inertia Criterion (Positive Semidefinite)**:
for real `3 × 3` matrices `A, B` with `A` positive definite and `B` skew-symmetric (`Bᵀ = -B`),
the Hermitian matrix `M = A + i B` is positive semidefinite if and only if `0 ≤ M.det.re`. -/
theorem posSemidef_iff_det_re_nonneg_of_realPart_posDef_fin3 {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (hB : Bᵀ = -B) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).PosSemidef ↔
      0 ≤ (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).det.re := by
  obtain ⟨U, K, d, hU, hK, hd, hUMU, hdet⟩ := congruence_realPart_posDef_reduction hA hB
  rw [← Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU, hUMU,
    posSemidef_one_add_I_smul_iff_fin3 hK, hdet, mul_nonneg_iff_of_pos_left hd]

private lemma eq_map_re_add_I_map_im_of_isHermitian {n : Type*} {M : Matrix n n ℂ}
    (hM : M.IsHermitian) :
    M = (M.map Complex.re).map Complex.ofReal + Complex.I • (M.map Complex.im).map Complex.ofReal ∧
      (M.map Complex.im)ᵀ = -(M.map Complex.im) := by
  constructor
  · ext i j
    apply Complex.ext <;> simp
  · ext i j
    have hij := congr_arg Complex.im (congrFun (congrFun hM.eq j) i)
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at hij
    simp [transpose_apply, hij]

/-- A `3 × 3` complex Hermitian matrix `M` whose real part `M.map Complex.re` is positive definite
is positive definite if and only if `0 < M.det.re`. -/
theorem IsHermitian.posDef_iff_det_re_pos_of_realPart_fin3 {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.IsHermitian) (hre : (M.map Complex.re).PosDef) :
    M.PosDef ↔ 0 < M.det.re := by
  obtain ⟨hdecomp, him⟩ := eq_map_re_add_I_map_im_of_isHermitian hM
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  exact posDef_iff_det_re_pos_of_realPart_posDef_fin3 hre him

/-- A `3 × 3` complex Hermitian matrix `M` whose real part `M.map Complex.re` is positive definite
is positive semidefinite if and only if `0 ≤ M.det.re`. -/
theorem IsHermitian.posSemidef_iff_det_re_nonneg_of_realPart_fin3 {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.IsHermitian) (hre : (M.map Complex.re).PosDef) :
    M.PosSemidef ↔ 0 ≤ M.det.re := by
  obtain ⟨hdecomp, him⟩ := eq_map_re_add_I_map_im_of_isHermitian hM
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  exact posSemidef_iff_det_re_nonneg_of_realPart_posDef_fin3 hre him

/-- If `M₂` is `3 × 3` Hermitian with positive-definite real part and `0 ≤ M₂.det.re`, and
`(M₁ - M₂).PosDef`, then `0 < M₁.det.re`. -/
theorem det_re_pos_of_posDef_sub_of_det_re_nonneg_fin3 {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hM₂ : M₂.IsHermitian) (hre₂ : (M₂.map Complex.re).PosDef)
    (hsub : (M₁ - M₂).PosDef) (hdet₂ : 0 ≤ M₂.det.re) :
    0 < M₁.det.re := by
  have hM₂_psd : M₂.PosSemidef :=
    (hM₂.posSemidef_iff_det_re_nonneg_of_realPart_fin3 hre₂).mpr hdet₂
  have hM₁_pd : M₁.PosDef := by
    simpa only [sub_add_cancel] using hsub.add_posSemidef hM₂_psd
  have hdet_pos : 0 < M₁.det := by
    rw [hM₁_pd.isHermitian.det_eq_prod_eigenvalues]
    have hprod : 0 < ∏ i : Fin 3, hM₁_pd.isHermitian.eigenvalues i :=
      Finset.prod_pos fun i _ ↦ hM₁_pd.eigenvalues_pos i
    simpa [Complex.ofReal_prod] using Complex.zero_lt_real.mpr hprod
  exact (Complex.pos_iff.mp hdet_pos).1

/-- Contrapositive determinant sign propagation: if `M₂` is `3 × 3` Hermitian with
positive-definite real part, `(M₁ - M₂).PosDef`, and `M₁.det.re ≤ 0`, then `M₂.det.re < 0`. -/
theorem det_re_neg_of_posDef_sub_of_det_re_nonpos_fin3 {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hM₂ : M₂.IsHermitian) (hre₂ : (M₂.map Complex.re).PosDef)
    (hsub : (M₁ - M₂).PosDef) (hdet₁ : M₁.det.re ≤ 0) :
    M₂.det.re < 0 := by
  by_contra hnot
  push Not at hnot
  have hpos := det_re_pos_of_posDef_sub_of_det_re_nonneg_fin3 hM₂ hre₂ hsub hnot
  linarith

/-- **Secular-Root Uniqueness**: along a strictly Loewner-decreasing `3 × 3` Hermitian matrix
family `M : ℝ → Matrix (Fin 3) (Fin 3) ℂ` on `s` with positive-definite real part, the equation
`(M v).det = 0` has at most one solution in `s`. -/
theorem eq_of_det_eq_zero_of_strictAnti_realPart_posDef_fin3
    {M : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {s : Set ℝ}
    (hHerm : ∀ v ∈ s, (M v).IsHermitian)
    (hReal : ∀ v ∈ s, ((M v).map Complex.re).PosDef)
    (hAnti : ∀ ⦃v₁ v₂⦄, v₁ ∈ s → v₂ ∈ s → v₁ < v₂ → (M v₁ - M v₂).PosDef)
    {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ s) (hv₂ : v₂ ∈ s)
    (hdet₁ : (M v₁).det = 0) (hdet₂ : (M v₂).det = 0) :
    v₁ = v₂ := by
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · have hpos := det_re_pos_of_posDef_sub_of_det_re_nonneg_fin3 (hHerm v₂ hv₂) (hReal v₂ hv₂)
      (hAnti hv₁ hv₂ hlt) (by simp [hdet₂])
    simp [hdet₁] at hpos
  · rfl
  · have hpos := det_re_pos_of_posDef_sub_of_det_re_nonneg_fin3 (hHerm v₁ hv₁) (hReal v₁ hv₁)
      (hAnti hv₂ hv₁ hgt) (by simp [hdet₁])
    simp [hdet₂] at hpos

/-- **Secular-Root Existence and Uniqueness Criterion**: for a continuous, strictly
Loewner-decreasing `3 × 3` Hermitian family `M` on `[0, vhat)` (`0 < vhat`) with positive-definite
real part, `(M v).det = 0` has a unique solution in `[0, vhat)` if and only if
`0 ≤ (M 0).det.re` and either `(M 0).det.re = 0` or `(M v).det.re < 0` for some `v ∈ (0, vhat)`. -/
theorem existsUnique_det_eq_zero_of_strictAnti_realPart_posDef_fin3
    {M : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {vhat : ℝ} (hvhat : 0 < vhat)
    (hcont : ContinuousOn M (Set.Ico 0 vhat))
    (hHerm : ∀ v ∈ Set.Ico 0 vhat, (M v).IsHermitian)
    (hReal : ∀ v ∈ Set.Ico 0 vhat, ((M v).map Complex.re).PosDef)
    (hAnti : ∀ ⦃v₁ v₂⦄, v₁ ∈ Set.Ico 0 vhat → v₂ ∈ Set.Ico 0 vhat →
      v₁ < v₂ → (M v₁ - M v₂).PosDef) :
    (∃! v, v ∈ Set.Ico 0 vhat ∧ (M v).det = 0) ↔
      0 ≤ (M 0).det.re ∧
        ((M 0).det.re = 0 ∨ ∃ v ∈ Set.Ioo 0 vhat, (M v).det.re < 0) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 vhat := ⟨le_rfl, hvhat⟩
  constructor
  · rintro ⟨v₀, ⟨hv₀_mem, hv₀_det⟩, -⟩
    rcases eq_or_lt_of_le hv₀_mem.1 with hv₀_eq | hv₀_pos
    · rw [← hv₀_eq] at hv₀_det
      exact ⟨by simp [hv₀_det], Or.inl (by simp [hv₀_det])⟩
    · have h0_pos : 0 < (M 0).det.re :=
        det_re_pos_of_posDef_sub_of_det_re_nonneg_fin3 (hHerm v₀ hv₀_mem) (hReal v₀ hv₀_mem)
          (hAnti h0_mem hv₀_mem hv₀_pos) (by simp [hv₀_det])
      refine ⟨h0_pos.le, Or.inr ?_⟩
      let v₁ : ℝ := (v₀ + vhat) / 2
      have hv₁_gt : v₀ < v₁ := by dsimp [v₁]; linarith [hv₀_mem.2]
      have hv₁_lt : v₁ < vhat := by dsimp [v₁]; linarith [hv₀_mem.2]
      have hv₁_mem : v₁ ∈ Set.Ioo 0 vhat := ⟨hv₀_pos.trans hv₁_gt, hv₁_lt⟩
      have hv₁_ico : v₁ ∈ Set.Ico 0 vhat := ⟨hv₁_mem.1.le, hv₁_lt⟩
      have hneg := det_re_neg_of_posDef_sub_of_det_re_nonpos_fin3 (hHerm v₁ hv₁_ico)
        (hReal v₁ hv₁_ico) (hAnti hv₀_mem hv₁_ico hv₁_gt) (by simp [hv₀_det])
      exact ⟨v₁, hv₁_mem, hneg⟩
  · rintro ⟨h0_nonneg, h0_eq | ⟨v₁, hv₁_mem, hv₁_neg⟩⟩
    · refine ⟨0, ⟨h0_mem, ?_⟩, fun v ⟨hv_mem, hv_det⟩ ↦ ?_⟩
      · exact Complex.ext h0_eq (det_im_eq_zero_of_isHermitian (hHerm 0 h0_mem))
      · exact eq_of_det_eq_zero_of_strictAnti_realPart_posDef_fin3 hHerm hReal hAnti hv_mem h0_mem
          hv_det (Complex.ext h0_eq (det_im_eq_zero_of_isHermitian (hHerm 0 h0_mem)))
    · have hIcc_sub : Set.Icc 0 v₁ ⊆ Set.Ico 0 vhat := fun v hv ↦
        ⟨hv.1, lt_of_le_of_lt hv.2 hv₁_mem.2⟩
      let f : ℝ → ℝ := fun v ↦ (M v).det.re
      have hf_cont : ContinuousOn f (Set.Icc 0 v₁) :=
        Complex.continuous_re.comp_continuousOn
          (continuous_id.matrix_det.comp_continuousOn (hcont.mono hIcc_sub))
      have h0_mem_Icc : (0 : ℝ) ∈ Set.Icc (f v₁) (f 0) := ⟨hv₁_neg.le, h0_nonneg⟩
      obtain ⟨v₀, hv₀_Icc, hv₀_f⟩ := intermediate_value_Icc' hv₁_mem.1.le hf_cont h0_mem_Icc
      have hv₀_mem : v₀ ∈ Set.Ico 0 vhat := hIcc_sub hv₀_Icc
      have hv₀_det : (M v₀).det = 0 :=
        Complex.ext hv₀_f (det_im_eq_zero_of_isHermitian (hHerm v₀ hv₀_mem))
      refine ⟨v₀, ⟨hv₀_mem, hv₀_det⟩, fun v ⟨hv_mem, hv_det⟩ ↦ ?_⟩
      exact eq_of_det_eq_zero_of_strictAnti_realPart_posDef_fin3 hHerm hReal hAnti hv_mem hv₀_mem
        hv_det hv₀_det

end Fin3Inertia

/-! ### 3. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete nontrivial `2 × 2` complex witness for `Matrix.posDef_of_lyapunov`,
`Matrix.posDef_neg_of_lyapunov_neg`, and
`Matrix.eq_zero_of_lyapunov_eq_zero_of_spectrum_re_pos`:
for `E = [[1 + i, 1], [0, 2 - i]]` (eigenvalues `1 + i`, `2 - i` in the open right half-plane)
and Hermitian `P = [[2, i], [-i, 2]]`, we have `Eᴴ * P + P * E = [[4, 4 + 3i], [4 - 3i, 8]] ≻ 0`,
whence `P ≻ 0`, `-(-P) ≻ 0`, and any solution `D` of `Eᴴ * D + D * E = 0` vanishes. -/
theorem posDef_lyapunov_fin2_witness :
    ∃ E P Q : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ μ ∈ spectrum ℂ E, 0 < μ.re) ∧
      P.IsHermitian ∧ Q.PosDef ∧
      Eᴴ * P + P * E = Q ∧
      P.PosDef ∧ (-(-P)).PosDef ∧
      (∀ D : Matrix (Fin 2) (Fin 2) ℂ, Eᴴ * D + D * E = 0 → D = 0) := by
  let E : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 + Complex.I else 1)
      else (if j = 0 then 0 else 2 - Complex.I)
  let P : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else Complex.I)
      else (if j = 0 then -Complex.I else 2)
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Eᴴ * P + P * E
  have hE_spec : ∀ μ ∈ spectrum ℂ E, 0 < μ.re := by
    intro μ hμ
    rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
    have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ - E).det =
        (μ - (1 + Complex.I)) * (μ - (2 - Complex.I)) := by
      rw [det_fin_two]
      simp [E, Algebra.algebraMap_eq_smul_one]
    rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
    rcases hμ with rfl | rfl <;> norm_num
  have hP_herm : P.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, conjTranspose_apply]
  have hQ_herm : Q.IsHermitian := by
    change (Eᴴ * P + P * E)ᴴ = Eᴴ * P + P * E
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hP_herm.eq,
      conjTranspose_conjTranspose, add_comm]
  have hQ_pd : Q.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hQ_herm fun x hx ↦ ?_
    have him : (star x ⬝ᵥ (Q *ᵥ x)).im = 0 := hQ_herm.im_star_dotProduct_mulVec_self x
    set u₀ := (x 0).re; set v₀ := (x 0).im; set u₁ := (x 1).re; set v₁ := (x 1).im
    have hQ00 : Q 0 0 = 4 := by
      simp [Q, E, P, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hQ01 : Q 0 1 = 4 + 3 * Complex.I := by
      simp [Q, E, P, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; rw [Complex.I_sq]; ring
    have hQ10 : Q 1 0 = 4 - 3 * Complex.I := by
      simp [Q, E, P, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; rw [Complex.I_sq]; ring
    have hQ11 : Q 1 1 = 8 := by
      simp [Q, E, P, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hquad : 4 * (star x ⬝ᵥ (Q *ᵥ x)).re =
        (4 * u₀ + 4 * u₁ - 3 * v₁) ^ 2 + (4 * v₀ + 3 * u₁ + 4 * v₁) ^ 2 +
          7 * u₁ ^ 2 + 7 * v₁ ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, hQ00, hQ01, hQ10, hQ11,
        Complex.add_re, Complex.mul_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, u₀, v₀, u₁, v₁]
      norm_num
      ring
    have hnz : u₀ ≠ 0 ∨ v₀ ≠ 0 ∨ u₁ ≠ 0 ∨ v₁ ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hx
      ext i
      fin_cases i <;> exact Complex.ext (by simp [u₀, u₁, h0]) (by simp [v₀, v₁, h0])
    have hsum_pos : 0 < (4 * u₀ + 4 * u₁ - 3 * v₁) ^ 2 + (4 * v₀ + 3 * u₁ + 4 * v₁) ^ 2 +
        7 * u₁ ^ 2 + 7 * v₁ ^ 2 := by
      by_cases h1 : u₁ = 0 ∧ v₁ = 0
      · rcases hnz with h | h | h | h
        · have hs : 0 < (4 * u₀ + 4 * u₁ - 3 * v₁) ^ 2 :=
            sq_pos_of_ne_zero fun hq ↦ h (by rw [h1.1, h1.2] at hq; linarith)
          nlinarith [sq_nonneg (4 * v₀ + 3 * u₁ + 4 * v₁), sq_nonneg u₁, sq_nonneg v₁]
        · have hs : 0 < (4 * v₀ + 3 * u₁ + 4 * v₁) ^ 2 :=
            sq_pos_of_ne_zero fun hq ↦ h (by rw [h1.1, h1.2] at hq; linarith)
          nlinarith [sq_nonneg (4 * u₀ + 4 * u₁ - 3 * v₁), sq_nonneg u₁, sq_nonneg v₁]
        · exact absurd h1.1 h
        · exact absurd h1.2 h
      · rcases not_and_or.mp h1 with hu1 | hv1
        · have hs : 0 < 7 * u₁ ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hu1)
          nlinarith [sq_nonneg (4 * u₀ + 4 * u₁ - 3 * v₁),
            sq_nonneg (4 * v₀ + 3 * u₁ + 4 * v₁), sq_nonneg v₁]
        · have hs : 0 < 7 * v₁ ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hv1)
          nlinarith [sq_nonneg (4 * u₀ + 4 * u₁ - 3 * v₁),
            sq_nonneg (4 * v₀ + 3 * u₁ + 4 * v₁), sq_nonneg u₁]
    have hre_pos : 0 < (star x ⬝ᵥ (Q *ᵥ x)).re := by linarith
    rw [Complex.pos_iff]
    exact ⟨hre_pos, him.symm⟩
  have hP_pd : P.PosDef := posDef_of_lyapunov hE_spec hP_herm hQ_pd rfl
  have hneg_pd : (-(-P)).PosDef := by
    refine posDef_neg_of_lyapunov_neg hE_spec hP_herm.neg hQ_pd ?_
    simp [Q, add_comm]
  exact ⟨E, P, Q, hE_spec, hP_herm, hQ_pd, rfl, hP_pd, hneg_pd,
    fun D hD ↦ eq_zero_of_lyapunov_eq_zero_of_spectrum_re_pos hE_spec hD⟩

/-- Concrete `3 × 3` positive, boundary-semidefinite, and indefinite witnesses for the `3 × 3`
positive-real-part inertia criteria: with `A = diag(1, 2, 2) ≻ 0`, skew-symmetric perturbations
`B₁`, `B₀`, `B₂` yield `det(M₁).re = 2 > 0` (`M₁.PosDef`), `det(M₀).re = 0`
(`M₀.PosSemidef ∧ ¬ M₀.PosDef`), and `det(M₂).re = -1 < 0` (`¬ M₂.PosSemidef ∧ ¬ M₂.PosDef`). -/
theorem posDef_realPart_fin3_witness :
    ∃ A B₁ B₂ B₀ : Matrix (Fin 3) (Fin 3) ℝ,
      A.PosDef ∧ B₁ᵀ = -B₁ ∧ B₂ᵀ = -B₂ ∧ B₀ᵀ = -B₀ ∧
      let M₁ := A.map Complex.ofReal + Complex.I • B₁.map Complex.ofReal
      let M₂ := A.map Complex.ofReal + Complex.I • B₂.map Complex.ofReal
      let M₀ := A.map Complex.ofReal + Complex.I • B₀.map Complex.ofReal
      0 < M₁.det.re ∧ M₁.PosDef ∧
      M₀.det.re = 0 ∧ M₀.PosSemidef ∧ ¬ M₀.PosDef ∧
      M₂.det.re < 0 ∧ ¬ M₂.PosSemidef ∧ ¬ M₂.PosDef := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 2]
  let B₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let B₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ (j = 1 ∨ j = 2) then 1 else if (i = 1 ∨ i = 2) ∧ j = 0 then -1 else 0
  let B₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i < j then 1 else if j < i then -1 else 0
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB₁ : B₁ᵀ = -B₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁]
  have hB₀ : B₀ᵀ = -B₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₀]
  have hB₂ : B₂ᵀ = -B₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₂]
  let M₁ := A.map Complex.ofReal + Complex.I • B₁.map Complex.ofReal
  let M₂ := A.map Complex.ofReal + Complex.I • B₂.map Complex.ofReal
  let M₀ := A.map Complex.ofReal + Complex.I • B₀.map Complex.ofReal
  have hM₁_det : M₁.det.re = 2 := by
    have hd : M₁.det = 2 := by
      rw [det_fin_three]
      apply Complex.ext <;> simp [M₁, A, B₁]; norm_num
    simp [hd]
  have hM₀_det : M₀.det.re = 0 := by
    have hd : M₀.det = 0 := by
      rw [det_fin_three]
      apply Complex.ext <;> simp [M₀, A, B₀]; norm_num
    simp [hd]
  have hM₂_det : M₂.det.re = -1 := by
    have hd : M₂.det = -1 := by
      rw [det_fin_three]
      apply Complex.ext <;> simp [M₂, A, B₂]; norm_num
    simp [hd]
  refine ⟨A, B₁, B₂, B₀, hA, hB₁, hB₂, hB₀, ?_, ?_, hM₀_det, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · exact (posDef_iff_det_re_pos_of_realPart_posDef_fin3 hA hB₁).mpr (by linarith)
  · exact (posSemidef_iff_det_re_nonneg_of_realPart_posDef_fin3 hA hB₀).mpr (by linarith)
  · rw [posDef_iff_det_re_pos_of_realPart_posDef_fin3 hA hB₀, hM₀_det]
    norm_num
  · linarith
  · rw [posSemidef_iff_det_re_nonneg_of_realPart_posDef_fin3 hA hB₂, hM₂_det]
    norm_num
  · rw [posDef_iff_det_re_pos_of_realPart_posDef_fin3 hA hB₂, hM₂_det]
    norm_num

end Witnesses

end Matrix
