module

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Equiangular Tight Frames and Infinite-Dimensional 2-Homogeneous Tight Frames

Matrix and Hilbert-space foundations for finite equiangular tight frames (ETFs), Welch and Gerzon
bounds, simplex and regular simplex ETFs via phase alignment, and the orthogonality and
Hilbert-basis rigidity of infinite-dimensional 2-homogeneous tight frames over any `RCLike` scalar
field `𝕜`.

## Main declarations

- Matrix column-frame bridge (`Matrix`): `Matrix.frameCol`,
  `Matrix.gram_frameCol_eq_conjTranspose_mul`, `Matrix.inner_frameCol_eq_conjTranspose_mul`,
  `Matrix.IsTightFrameMatrix`, `Matrix.isTightFrame_frameCol_iff_isTightFrameMatrix`,
  `Matrix.IsEquiangular`, `Matrix.IsEquiangular.coherence_le_sq_norm`,
  `Matrix.isEquiangular_iff_norm_inner_eq_ite`, `Matrix.IsETF`.
- Welch identities and orthogonal characterization (`Matrix`):
  `Matrix.IsETF.card_mul_bound_eq_card_mul_sq_norm`, `Matrix.IsTightFrameMatrix.gram_mul_self`,
  `Matrix.IsETF.card_mul_sub_one_mul_coherence_sq`, `Matrix.IsETF.coherence_sq_eq`,
  `Matrix.IsETF.card_le_card`, `Matrix.IsETF.card_eq_card_iff_coherence_eq_zero`,
  `Matrix.isETF_iff_orthogonal_of_card_eq`, `Matrix.IsETF.linearIndependent_frameCol_of_card_eq`.
- Gerzon bound (`Matrix`): `Matrix.IsEquiangular.card_le_sq_of_lt`, `Matrix.IsETF.card_le_sq`,
  `Matrix.IsETF.not_card_two_five`.
- Simplex ETFs and witnesses (`Matrix`): `Matrix.IsSimplexETF`, `Matrix.IsRegularSimplexETF`,
  `Matrix.IsRegularSimplexETF.sum_frameCol_eq_zero`,
  `Matrix.IsSimplexETF.exists_phase_isRegularSimplexETF`, `Matrix.allOnesMatrix`,
  `Matrix.isETF_allOnesMatrix_fin_one_four`, `Matrix.isETF_one_fin_two`,
  `Matrix.not_isETF_zero_fin_two`, `Matrix.isETF_fin_one_coherence_one`.
- Infinite-dimensional 2-homogeneous tight frames (`InnerProductSpace`):
  `InnerProductSpace.HasConstantCoherence`,
  `InnerProductSpace.IsTightFrame.infinite_index_of_not_finiteDimensional`,
  `InnerProductSpace.IsTightFrame.coherence_eq_zero_of_not_finiteDimensional`,
  `InnerProductSpace.IsTightFrame.inner_eq_zero_of_not_finiteDimensional`,
  `InnerProductSpace.IsTightFrame.norm_sq_eq_of_ne_zero_of_not_finiteDimensional`,
  `InnerProductSpace.IsTightFrame.orthonormal_smul_of_not_finiteDimensional`,
  `InnerProductSpace.IsTightFrame.hilbertBasisOfNotFiniteDimensional`,
  `InnerProductSpace.not_finiteDimensional_lp_nat_complex`,
  `InnerProductSpace.isTightFrame_lp_nat_complex_witness`,
  `InnerProductSpace.not_hasConstantCoherence_one_of_isTightFrame_lp_nat_complex`.

## References

* Emily J. King, *$k$-Homogeneous Equiangular Tight Frames*, arXiv:2505.00160 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal lp

namespace Matrix

/-! ### Column-frame bridges and matrix tight frames -/

section FrameCol

variable {𝕜 I J : Type*}

/-- The `j`-th column of a matrix `Φ : Matrix I J 𝕜` viewed as a vector in
`EuclideanSpace 𝕜 I`. -/
noncomputable def frameCol (Φ : Matrix I J 𝕜) (j : J) : EuclideanSpace 𝕜 I :=
  WithLp.toLp 2 fun i ↦ Φ i j

theorem frameCol_def (Φ : Matrix I J 𝕜) (j : J) :
    frameCol Φ j = WithLp.toLp 2 fun i ↦ Φ i j := rfl

@[simp, grind =] theorem frameCol_apply (Φ : Matrix I J 𝕜) (j : J) (i : I) :
    frameCol Φ j i = Φ i j := rfl

section Inner

variable [RCLike 𝕜] [Fintype I]

/-- The Euclidean inner product of columns `j` and `k` of `Φ` equals the `(j, k)` entry of
`Φᴴ * Φ`. -/
theorem inner_frameCol_eq_conjTranspose_mul (Φ : Matrix I J 𝕜) (j k : J) :
    ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = (Φᴴ * Φ) j k := by
  simp [PiLp.inner_apply, Matrix.mul_apply, mul_comm]

/-- The Gram matrix of the column family `frameCol Φ` equals `Φᴴ * Φ`. -/
theorem gram_frameCol_eq_conjTranspose_mul (Φ : Matrix I J 𝕜) :
    Matrix.gram 𝕜 (frameCol Φ) = Φᴴ * Φ :=
  Matrix.ext fun j k ↦ inner_frameCol_eq_conjTranspose_mul Φ j k

end Inner

end FrameCol

section TightAndEquiangular

variable {𝕜 I J : Type*} [RCLike 𝕜]

section TightMatrix

variable [DecidableEq I] [Fintype J]

/-- A matrix `Φ : Matrix I J 𝕜` is an `A`-tight frame matrix if `0 < A` and
`Φ * Φᴴ = (A : 𝕜) • 1`. -/
def IsTightFrameMatrix (Φ : Matrix I J 𝕜) (A : ℝ) : Prop :=
  0 < A ∧ Φ * Φᴴ = (A : 𝕜) • (1 : Matrix I I 𝕜)

theorem isTightFrameMatrix_def (Φ : Matrix I J 𝕜) (A : ℝ) :
    IsTightFrameMatrix Φ A = (0 < A ∧ Φ * Φᴴ = (A : 𝕜) • (1 : Matrix I I 𝕜)) := rfl

@[simp, grind =] theorem isTightFrameMatrix_iff {Φ : Matrix I J 𝕜} {A : ℝ} :
    IsTightFrameMatrix Φ A ↔ 0 < A ∧ Φ * Φᴴ = (A : 𝕜) • (1 : Matrix I I 𝕜) := by rfl

private lemma frameOperator_frameCol_eq_toEuclideanLin [Fintype I] (Φ : Matrix I J 𝕜) :
    TauCeti.frameOperator 𝕜 (frameCol Φ) = Matrix.toEuclideanLin (Φ * Φᴴ) := by
  refine LinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
  simp only [TauCeti.frameOperator_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply,
    Finset.sum_mul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, frameCol_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← RCLike.star_def]; ring

/-- A matrix `Φ` is an `A`-tight frame matrix if and only if its column family `frameCol Φ` is an
`A`-tight frame in `EuclideanSpace 𝕜 I`. -/
theorem isTightFrame_frameCol_iff_isTightFrameMatrix [Fintype I] {Φ : Matrix I J 𝕜} {A : ℝ} :
    InnerProductSpace.IsTightFrame 𝕜 (frameCol Φ) A ↔ IsTightFrameMatrix Φ A := by
  rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff,
    isTightFrameMatrix_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [le_refl, true_and]
  let T : EuclideanSpace 𝕜 I →ₗ[𝕜] EuclideanSpace 𝕜 I :=
    TauCeti.frameOperator 𝕜 (frameCol Φ) - (A : 𝕜) • LinearMap.id
  have hTsym : T.IsSymmetric := fun x y ↦ by
    have hF := TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) (frameCol Φ) x y
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, hF]
  have hT_re (x : EuclideanSpace 𝕜 I) :
      RCLike.re ⟪T x, x⟫_𝕜 = (∑ j : J, ‖⟪frameCol Φ j, x⟫_𝕜‖ ^ 2) - A * ‖x‖ ^ 2 := by
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_smul_left, RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul,
      TauCeti.re_inner_frameOperator_apply_self, inner_self_eq_norm_sq]
  have hquad : (∀ x : EuclideanSpace 𝕜 I, Summable (fun j ↦ ‖⟪frameCol Φ j, x⟫_𝕜‖ ^ 2) ∧
      A * ‖x‖ ^ 2 ≤ (∑' j, ‖⟪frameCol Φ j, x⟫_𝕜‖ ^ 2) ∧
      (∑' j, ‖⟪frameCol Φ j, x⟫_𝕜‖ ^ 2) ≤ A * ‖x‖ ^ 2) ↔ T = 0 := by
    rw [← LinearMap.IsSymmetric.inner_map_self_eq_zero hTsym]
    refine forall_congr' fun x ↦ ?_
    rw [tsum_fintype, iff_true_intro (Summable.of_finite), true_and, ← le_antisymm_iff, eq_comm,
      ← sub_eq_zero, ← hT_re x, ← RCLike.ofReal_inj (K := 𝕜), hTsym.coe_re_inner_apply_self,
      RCLike.ofReal_zero]
  have hid : (A : 𝕜) • (LinearMap.id : EuclideanSpace 𝕜 I →ₗ[𝕜] EuclideanSpace 𝕜 I) =
      Matrix.toEuclideanLin ((A : 𝕜) • (1 : Matrix I I 𝕜)) :=
    LinearMap.ext fun x ↦ PiLp.ext fun i ↦ by simp [Matrix.toLpLin_apply, Matrix.smul_mulVec]
  rw [hquad, sub_eq_zero, frameOperator_frameCol_eq_toEuclideanLin, hid,
    Matrix.toEuclideanLin.injective.eq_iff]

end TightMatrix

variable [Fintype I]

/-- A matrix `Φ : Matrix I J 𝕜` is `(b, a)`-equiangular if `0 < b`, `0 ≤ a`, every column has
squared norm `b`, and every pair of distinct columns has inner-product norm `a`. -/
def IsEquiangular (Φ : Matrix I J 𝕜) (b a : ℝ) : Prop :=
  0 < b ∧ 0 ≤ a ∧ (∀ j, ‖frameCol Φ j‖ ^ 2 = b) ∧
    (∀ j k, j ≠ k → ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ = a)

theorem isEquiangular_def (Φ : Matrix I J 𝕜) (b a : ℝ) :
    IsEquiangular Φ b a = (0 < b ∧ 0 ≤ a ∧ (∀ j, ‖frameCol Φ j‖ ^ 2 = b) ∧
      (∀ j k, j ≠ k → ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ = a)) := rfl

@[simp, grind =] theorem isEquiangular_iff {Φ : Matrix I J 𝕜} {b a : ℝ} :
    IsEquiangular Φ b a ↔ 0 < b ∧ 0 ≤ a ∧ (∀ j, ‖frameCol Φ j‖ ^ 2 = b) ∧
      (∀ j k, j ≠ k → ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ = a) := by rfl

theorem IsEquiangular.sq_norm_pos {Φ : Matrix I J 𝕜} {b a : ℝ} (h : IsEquiangular Φ b a) :
    0 < b := h.1

theorem IsEquiangular.coherence_nonneg {Φ : Matrix I J 𝕜} {b a : ℝ} (h : IsEquiangular Φ b a) :
    0 ≤ a := h.2.1

theorem IsEquiangular.norm_frameCol_sq {Φ : Matrix I J 𝕜} {b a : ℝ} (h : IsEquiangular Φ b a)
    (j : J) : ‖frameCol Φ j‖ ^ 2 = b := h.2.2.1 j

theorem IsEquiangular.norm_inner_frameCol_of_ne {Φ : Matrix I J 𝕜} {b a : ℝ}
    (h : IsEquiangular Φ b a) {j k : J} (hjk : j ≠ k) :
    ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ = a := h.2.2.2 j k hjk

/-- Cauchy–Schwarz coherence bound: when `J` has at least two indices, `a ≤ b`. -/
theorem IsEquiangular.coherence_le_sq_norm [Nontrivial J] {Φ : Matrix I J 𝕜} {b a : ℝ}
    (h : IsEquiangular Φ b a) : a ≤ b := by
  obtain ⟨j, k, hjk⟩ := exists_pair_ne J
  have hcs : a ^ 2 ≤ b ^ 2 := by
    calc a ^ 2 = ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 := by rw [h.norm_inner_frameCol_of_ne hjk]
      _ ≤ (‖frameCol Φ j‖ * ‖frameCol Φ k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖frameCol Φ j‖ ^ 2 * ‖frameCol Φ k‖ ^ 2 := mul_pow _ _ 2
      _ = b ^ 2 := by rw [h.norm_frameCol_sq j, h.norm_frameCol_sq k, sq]
  exact (sq_le_sq₀ h.coherence_nonneg h.sq_norm_pos.le).mp hcs

/-- Kronecker-delta characterization of `Matrix.IsEquiangular`. -/
theorem isEquiangular_iff_norm_inner_eq_ite [DecidableEq J] {Φ : Matrix I J 𝕜} {b a : ℝ} :
    IsEquiangular Φ b a ↔ 0 < b ∧ 0 ≤ a ∧
      ∀ j k, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ = if j = k then b else a := by
  rw [isEquiangular_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hdiag, hoff⟩ j k
    by_cases hjk : j = k
    · subst hjk; simp [inner_self_eq_norm_sq_to_K, hdiag]
    · simp [hjk, hoff j k hjk]
  · intro hite
    exact ⟨fun j ↦ by simpa [inner_self_eq_norm_sq_to_K] using hite j j,
      fun j k hjk ↦ by simpa [hjk] using hite j k⟩

section ETF

variable [DecidableEq I] [Fintype J]

/-- A matrix `Φ : Matrix I J 𝕜` is an `(A, b, a)`-equiangular tight frame (ETF) if it is an
`A`-tight frame matrix and `(b, a)`-equiangular. -/
def IsETF (Φ : Matrix I J 𝕜) (A b a : ℝ) : Prop :=
  IsTightFrameMatrix Φ A ∧ IsEquiangular Φ b a

theorem isETF_def (Φ : Matrix I J 𝕜) (A b a : ℝ) :
    IsETF Φ A b a = (IsTightFrameMatrix Φ A ∧ IsEquiangular Φ b a) := rfl

@[simp, grind =] theorem isETF_iff {Φ : Matrix I J 𝕜} {A b a : ℝ} :
    IsETF Φ A b a ↔ IsTightFrameMatrix Φ A ∧ IsEquiangular Φ b a := by rfl

theorem IsETF.isTightFrameMatrix {Φ : Matrix I J 𝕜} {A b a : ℝ} (h : IsETF Φ A b a) :
    IsTightFrameMatrix Φ A := h.1

theorem IsETF.isEquiangular {Φ : Matrix I J 𝕜} {A b a : ℝ} (h : IsETF Φ A b a) :
    IsEquiangular Φ b a := h.2

end ETF

end TightAndEquiangular

/-! ### Welch parameter identities and orthogonal characterization -/

section Welch

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq I] in
private lemma trace_conjTranspose_mul_self_of_isEquiangular {Φ : Matrix I J 𝕜} {b a : ℝ}
    (h : IsEquiangular Φ b a) : (Φᴴ * Φ).trace = ((Fintype.card J : ℝ) * b : 𝕜) := by
  have hdiag (j : J) : (Φᴴ * Φ) j j = (b : 𝕜) := by
    rw [← inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      h.norm_frameCol_sq j]
  simp [Matrix.trace, Matrix.diag_apply, hdiag]

/-- Trace identity for an `(A, b, a)`-ETF: `d * A = n * b`, where `d = card I` and `n = card J`. -/
theorem IsETF.card_mul_bound_eq_card_mul_sq_norm {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (h : IsETF Φ A b a) : (Fintype.card I : ℝ) * A = (Fintype.card J : ℝ) * b := by
  have htr : (Φ * Φᴴ).trace = (Φᴴ * Φ).trace := Matrix.trace_mul_comm Φ Φᴴ
  rw [h.1.2, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    trace_conjTranspose_mul_self_of_isEquiangular h.2] at htr
  exact (RCLike.ofReal_inj (K := 𝕜)).mp (by simpa [RCLike.ofReal_mul, mul_comm] using htr)

/-- Gram matrix idempotence relation `(Φᴴ * Φ) * (Φᴴ * Φ) = (A : 𝕜) • (Φᴴ * Φ)` for an `A`-tight
frame matrix. -/
theorem IsTightFrameMatrix.gram_mul_self {Φ : Matrix I J 𝕜} {A : ℝ}
    (h : IsTightFrameMatrix Φ A) : (Φᴴ * Φ) * (Φᴴ * Φ) = (A : 𝕜) • (Φᴴ * Φ) := by
  calc (Φᴴ * Φ) * (Φᴴ * Φ) = Φᴴ * (Φ * Φᴴ) * Φ := by simp [Matrix.mul_assoc]
    _ = Φᴴ * ((A : 𝕜) • (1 : Matrix I I 𝕜)) * Φ := by rw [h.2]
    _ = (A : 𝕜) • (Φᴴ * Φ) := by simp

/-- Frobenius-norm Gram trace identity for an `(A, b, a)`-ETF:
`n * (n - 1) * a ^ 2 = n * b * (A - b)`. -/
theorem IsETF.card_mul_sub_one_mul_coherence_sq {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (h : IsETF Φ A b a) :
    (Fintype.card J : ℝ) * ((Fintype.card J : ℝ) - 1) * a ^ 2 =
      (Fintype.card J : ℝ) * b * (A - b) := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp [Fintype.card_eq_zero]
  have htr : ((Φᴴ * Φ) * (Φᴴ * Φ)).trace = ((A : 𝕜) • (Φᴴ * Φ)).trace :=
    congrArg Matrix.trace h.1.gram_mul_self
  let G : Matrix J J 𝕜 := Φᴴ * Φ
  have hent (j k : J) : G j k * G k j = if j = k then (b ^ 2 : 𝕜) else (a ^ 2 : 𝕜) := by
    change (Φᴴ * Φ) j k * (Φᴴ * Φ) k j = _
    rw [← inner_frameCol_eq_conjTranspose_mul, ← inner_frameCol_eq_conjTranspose_mul,
      ← inner_conj_symm (frameCol Φ k) (frameCol Φ j), RCLike.mul_conj, ← RCLike.ofReal_pow]
    by_cases hjk : j = k
    · subst hjk; simp [inner_self_eq_norm_sq_to_K, h.2.norm_frameCol_sq j]
    · simp [hjk, h.2.norm_inner_frameCol_of_ne hjk]
  have hrow (j : J) : (∑ k : J, G j k * G k j) =
      ((b ^ 2 + ((Fintype.card J : ℝ) - 1) * a ^ 2 : ℝ) : 𝕜) := by
    simp_rw [hent]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hconst : ∑ k ∈ Finset.univ.erase j, (if j = k then (b ^ 2 : 𝕜) else (a ^ 2 : 𝕜)) =
        ∑ _k ∈ Finset.univ.erase j, (a ^ 2 : 𝕜) :=
      Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.ne_of_mem_erase hk).symm]
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    push_cast; ring
  have hlhs : (G * G).trace = (((Fintype.card J : ℝ) * b ^ 2 +
      (Fintype.card J : ℝ) * ((Fintype.card J : ℝ) - 1) * a ^ 2 : ℝ) : 𝕜) := by
    have htrG : (G * G).trace = ∑ j : J, ∑ k : J, G j k * G k j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [htrG, Finset.sum_congr rfl fun j _ ↦ hrow j, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    push_cast; ring
  have hrhs : ((A : 𝕜) • G).trace = ((A * ((Fintype.card J : ℝ) * b) : ℝ) : 𝕜) := by
    rw [Matrix.trace_smul, trace_conjTranspose_mul_self_of_isEquiangular h.2, smul_eq_mul]
    push_cast; ring
  change (G * G).trace = ((A : 𝕜) • G).trace at htr
  rw [hlhs, hrhs, RCLike.ofReal_inj] at htr
  linarith

/-- Explicit Welch coherence formula: when `[Nonempty I]` and `1 < Fintype.card J`,
`a ^ 2 = b ^ 2 * (n - d) / (d * (n - 1))`. -/
theorem IsETF.coherence_sq_eq [Nonempty I] {Φ : Matrix I J 𝕜} {A b a : ℝ} (h : IsETF Φ A b a)
    (hJ : 1 < Fintype.card J) :
    a ^ 2 = b ^ 2 * ((Fintype.card J : ℝ) - Fintype.card I) /
      ((Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1)) := by
  have hd : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : (0 : ℝ) < (Fintype.card J : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card J := by exact_mod_cast hJ
    linarith
  have hn : (0 : ℝ) < Fintype.card J := by linarith
  have hgram := h.card_mul_sub_one_mul_coherence_sq
  have hA : A = (Fintype.card J : ℝ) * b / Fintype.card I :=
    eq_div_of_mul_eq hd.ne' (by linarith [h.card_mul_bound_eq_card_mul_sq_norm])
  rw [hA] at hgram
  have hmul : (Fintype.card J : ℝ) * (((Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1)) * a ^ 2) =
      (Fintype.card J : ℝ) * (b ^ 2 * ((Fintype.card J : ℝ) - Fintype.card I)) := by
    field_simp at hgram ⊢; linarith
  exact eq_div_of_mul_eq (mul_pos hd hn1).ne' (by linarith [mul_left_cancel₀ hn.ne' hmul])

/-- Lower bound on the frame cardinality: every ETF on a nonempty ambient space satisfies
`Fintype.card I ≤ Fintype.card J`. -/
theorem IsETF.card_le_card [Nonempty I] {Φ : Matrix I J 𝕜} {A b a : ℝ} (h : IsETF Φ A b a) :
    Fintype.card I ≤ Fintype.card J := by
  have htr := h.card_mul_bound_eq_card_mul_sq_norm
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exfalso
    have hd : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    have hzero : (Fintype.card I : ℝ) * A = 0 := by simp [htr, Fintype.card_eq_zero]
    linarith [mul_pos hd h.1.1]
  have hposJ : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have h1J : (0 : ℝ) ≤ (Fintype.card J : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
    linarith
  have hnonneg : 0 ≤ (Fintype.card J : ℝ) * b * (A - b) := by
    rw [← h.card_mul_sub_one_mul_coherence_sq]; positivity
  have hbA : b ≤ A := by nlinarith [mul_pos hposJ h.2.sq_norm_pos]
  have hle : (Fintype.card I : ℝ) * b ≤ (Fintype.card J : ℝ) * b :=
    (mul_le_mul_of_nonneg_left hbA (Nat.cast_nonneg _)).trans_eq htr
  exact_mod_cast le_of_mul_le_mul_right hle h.2.sq_norm_pos

/-- Zero coherence implies `Fintype.card J = Fintype.card I` for any ETF on a nonempty space. -/
theorem IsETF.card_eq_card_of_coherence_eq_zero [Nonempty I] {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (h : IsETF Φ A b a) (ha : a = 0) : Fintype.card J = Fintype.card I := by
  have hposJ : (0 : ℝ) < Fintype.card J :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Fintype.card_pos h.card_le_card)
  have hgram := h.card_mul_sub_one_mul_coherence_sq
  rw [ha, zero_pow two_ne_zero, mul_zero] at hgram
  have hAb : A = b := sub_eq_zero.mp
    ((mul_eq_zero.mp hgram.symm).resolve_left (mul_pos hposJ h.2.sq_norm_pos).ne')
  have htr := h.card_mul_bound_eq_card_mul_sq_norm
  rw [hAb] at htr
  exact_mod_cast (mul_right_cancel₀ h.2.sq_norm_pos.ne' htr).symm

/-- When `[Nonempty I]` and `1 < Fintype.card J`, equality `Fintype.card J = Fintype.card I` holds
if and only if the off-diagonal coherence vanishes (`a = 0`). The hypothesis `1 < Fintype.card J`
is sharp since for `1 × 1` matrices the off-diagonal condition is vacuous. -/
theorem IsETF.card_eq_card_iff_coherence_eq_zero [Nonempty I] {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (h : IsETF Φ A b a) (hJ : 1 < Fintype.card J) :
    Fintype.card J = Fintype.card I ↔ a = 0 := by
  refine ⟨fun hcard ↦ ?_, h.card_eq_card_of_coherence_eq_zero⟩
  have hsq := h.coherence_sq_eq hJ
  rw [hcard, sub_self, mul_zero, zero_div] at hsq
  exact sq_eq_zero_iff.mp hsq

/-- Characterization of square (`card J = card I`) ETFs with `a = 0` as equal-norm orthogonal
families. -/
theorem isETF_iff_orthogonal_of_card_eq {Φ : Matrix I J 𝕜} {b : ℝ} (hb : 0 < b)
    (hcard : Fintype.card J = Fintype.card I) :
    IsETF Φ b b 0 ↔ (∀ j, ‖frameCol Φ j‖ ^ 2 = b) ∧
      (∀ j k, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = 0) := by
  refine ⟨fun h ↦ ⟨h.2.norm_frameCol_sq, fun j k hjk ↦ by
      simpa using h.2.norm_inner_frameCol_of_ne hjk⟩, fun ⟨hdiag, hoff⟩ ↦ ?_⟩
  refine ⟨⟨hb, ?_⟩, ⟨hb, le_rfl, hdiag, fun j k hjk ↦ by simp [hoff j k hjk]⟩⟩
  classical
  have hgram : Φᴴ * Φ = (b : 𝕜) • (1 : Matrix J J 𝕜) := by
    ext j k
    rw [← inner_frameCol_eq_conjTranspose_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hdiag]
    · simp [hjk, hoff j k hjk]
  have hleft : ((b : 𝕜)⁻¹ • Φᴴ) * Φ = (1 : Matrix J J 𝕜) := by
    rw [Matrix.smul_mul, hgram, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hb.ne'), one_smul]
  have hright : Φ * ((b : 𝕜)⁻¹ • Φᴴ) = (1 : Matrix I I 𝕜) :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mp hleft
  rw [Matrix.mul_smul] at hright
  calc Φ * Φᴴ = (b : 𝕜) • ((b : 𝕜)⁻¹ • (Φ * Φᴴ)) := by
        rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hb.ne'), one_smul]
    _ = (b : 𝕜) • (1 : Matrix I I 𝕜) := by rw [hright]

/-- The columns of a square (`card J = card I`) ETF are `𝕜`-linearly independent. -/
theorem IsETF.linearIndependent_frameCol_of_card_eq {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (h : IsETF Φ A b a) (hcard : Fintype.card J = Fintype.card I) :
    LinearIndependent 𝕜 (frameCol Φ) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact linearIndependent_empty_type
  have hI : Nonempty I := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos (α := J))
  have horth : ∀ j k : J, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = 0 := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := J))) with h1 | hgt
    · intro j k hjk
      exact (hjk ((Fintype.card_le_one_iff_subsingleton.mp h1.symm.le).elim j k)).elim
    · have ha : a = 0 := (h.card_eq_card_iff_coherence_eq_zero hgt).mp hcard
      exact fun j k hjk ↦ norm_eq_zero.mp (ha ▸ h.2.norm_inner_frameCol_of_ne hjk)
  have hne (j : J) : frameCol Φ j ≠ 0 := fun hj ↦ by
    have hsq := h.2.norm_frameCol_sq j
    rw [hj, norm_zero, zero_pow two_ne_zero] at hsq
    exact h.2.sq_norm_pos.ne hsq
  exact linearIndependent_of_ne_zero_of_inner_eq_zero hne horth

end Welch

/-! ### Gerzon bound -/

section Gerzon

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [Fintype J]

/-- **Gerzon bound for equiangular systems**: if `Φ : Matrix I J 𝕜` is `(b, a)`-equiangular with
`a < b`, then `Fintype.card J ≤ Fintype.card I ^ 2`. -/
theorem IsEquiangular.card_le_sq_of_lt {Φ : Matrix I J 𝕜} {b a : ℝ} (h : IsEquiangular Φ b a)
    (hab : a < b) : Fintype.card J ≤ Fintype.card I ^ 2 := by
  classical
  let P : J → Matrix I I 𝕜 := fun j ↦ Matrix.vecMulVec (fun i ↦ Φ i j) (fun i ↦ star (Φ i j))
  have hPherm (j : J) : (P j)ᴴ = P j := by
    simp only [P, Matrix.conjTranspose_vecMulVec]; congr 1; ext i; simp
  have htrace (j k : J) :
      ((P j)ᴴ * P k).trace = ((‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hPherm j]
    simp only [P, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec]
    have hdot1 : (fun i ↦ star (Φ i j)) ⬝ᵥ (fun i ↦ Φ i k) = ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, frameCol_apply,
        ← RCLike.star_def]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hdot2 : (fun i ↦ Φ i j) ⬝ᵥ (fun i ↦ star (Φ i k)) =
        conj ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, frameCol_apply, RCLike.star_def]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [dotProduct_smul, smul_eq_mul, hdot1, hdot2, RCLike.mul_conj, ← RCLike.ofReal_pow]
  have hli : LinearIndependent 𝕜 P := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let M : Matrix I I 𝕜 := ∑ j, c j • P j
    have hM_trace : RCLike.re (Mᴴ * M).trace = 0 := by simp [show M = 0 from hc]
    have hM_expand : (Mᴴ * M).trace =
        ∑ j : J, ∑ k : J, (star (c j) * c k) *
          ((‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      have hMc : Mᴴ = ∑ j : J, star (c j) • (P j)ᴴ := by
        rw [show M = ∑ j : J, c j • P j from rfl, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Matrix.conjTranspose_smul (c j) (P j)
      rw [hMc, show M = ∑ k : J, c k • P k from rfl, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul, htrace]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm (j k : J) :
        RCLike.re ((star (c j) * c k) * ((‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) =
          (if j = k then b ^ 2 - a ^ 2 else 0) * RCLike.re (star (c j) * c k) +
          a ^ 2 * RCLike.re (star (c j) * c k) := by
      rw [mul_comm (star (c j) * c k), RCLike.re_ofReal_mul]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
          h.norm_frameCol_sq j, RCLike.norm_ofReal, abs_of_pos h.sq_norm_pos]; ring
      · simp only [hjk, ↓reduceIte, h.norm_inner_frameCol_of_ne hjk]; ring
    have hdiag : (∑ j : J, ∑ k : J,
        (if j = k then b ^ 2 - a ^ 2 else 0) * RCLike.re (star (c j) * c k)) =
        (b ^ 2 - a ^ 2) * ∑ j : J, ‖c j‖ ^ 2 := by
      have hinner (j : J) :
          (∑ k : J, (if j = k then b ^ 2 - a ^ 2 else 0) * RCLike.re (star (c j) * c k)) =
            (b ^ 2 - a ^ 2) * ‖c j‖ ^ 2 := by
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp)]
        simp only [↓reduceIte, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
          RCLike.ofReal_re]
      simp_rw [hinner, ← Finset.mul_sum]
    have hoff : (∑ j : J, ∑ k : J, a ^ 2 * RCLike.re (star (c j) * c k)) =
        a ^ 2 * ‖∑ j : J, c j‖ ^ 2 := by
      simp_rw [← Finset.mul_sum, ← map_sum]; congr 1
      have hsum : ∑ j : J, ∑ k : J, star (c j) * c k = ((‖∑ j : J, c j‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.ofReal_pow, ← RCLike.conj_mul, ← RCLike.star_def, star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum Finset.univ c (star (c j))).symm
      rw [hsum, RCLike.ofReal_re]
    have hre : RCLike.re (Mᴴ * M).trace =
        (b ^ 2 - a ^ 2) * (∑ j : J, ‖c j‖ ^ 2) + a ^ 2 * ‖∑ j : J, c j‖ ^ 2 := by
      rw [hM_expand, map_sum]; simp_rw [map_sum, hterm, Finset.sum_add_distrib]; rw [hdiag, hoff]
    rw [hre] at hM_trace
    have hdiff : 0 < b ^ 2 - a ^ 2 := by nlinarith [h.coherence_nonneg, hab]
    have ha2 : 0 ≤ a ^ 2 * ‖∑ j : J, c j‖ ^ 2 := by positivity
    have hsum0 : ∑ j : J, ‖c j‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hdiff)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum0
    exact fun j ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 j (Finset.mem_univ j)))
  have hfin := hli.fintype_card_le_finrank
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at hfin; exact hfin

/-- **Gerzon bound for ETFs**: when `1 < Fintype.card I`, every ETF satisfies
`Fintype.card J ≤ Fintype.card I ^ 2`. The hypothesis `1 < Fintype.card I` is sharp because
`1 × n` all-ones matrices form ETFs for any `n ≥ 1`. -/
theorem IsETF.card_le_sq [DecidableEq I] {Φ : Matrix I J 𝕜} {A b a : ℝ} (h : IsETF Φ A b a)
    (hI : 1 < Fintype.card I) : Fintype.card J ≤ Fintype.card I ^ 2 := by
  have hIn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJ : 1 < Fintype.card J := lt_of_lt_of_le hI h.card_le_card
  have hJn : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hJ
  have hab : a < b := lt_of_le_of_ne h.2.coherence_le_sq_norm fun heq ↦ by
    have hsq := h.coherence_sq_eq hJ; rw [heq] at hsq
    have hd0 : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    have hn1 : (0 : ℝ) < (Fintype.card J : ℝ) - 1 := by
      linarith [show (1 : ℝ) < Fintype.card J by exact_mod_cast hJ]
    have hmul := (eq_div_iff (mul_pos hd0 hn1).ne').mp hsq
    have hred : (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) =
        (Fintype.card J : ℝ) - Fintype.card I :=
      mul_left_cancel₀ (pow_pos h.2.sq_norm_pos 2).ne' (by linarith)
    have hd1 : (0 : ℝ) < (Fintype.card I : ℝ) - 1 := by
      linarith [show (1 : ℝ) < Fintype.card I by exact_mod_cast hI]
    linarith [mul_pos hd1 (show (0 : ℝ) < Fintype.card J by linarith)]
  exact h.2.card_le_sq_of_lt hab

/-- No `(2, 5)`-ETF exists over any `RCLike` field `𝕜`. -/
theorem IsETF.not_card_two_five [DecidableEq I] {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (h : IsETF Φ A b a) (hI : Fintype.card I = 2) (hJ : Fintype.card J = 5) : False := by
  have hle := h.card_le_sq (by omega); rw [hI, hJ] at hle; norm_num at hle

end Gerzon

/-! ### Simplex ETFs, regular simplex phase alignment, and concrete witnesses -/

section Simplex

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype J]

/-- A simplex ETF is an `(A, b, a)`-ETF with `Fintype.card J = Fintype.card I + 1`. -/
def IsSimplexETF (Φ : Matrix I J 𝕜) (A b a : ℝ) : Prop :=
  IsETF Φ A b a ∧ Fintype.card J = Fintype.card I + 1

theorem isSimplexETF_def (Φ : Matrix I J 𝕜) (A b a : ℝ) :
    IsSimplexETF Φ A b a = (IsETF Φ A b a ∧ Fintype.card J = Fintype.card I + 1) := rfl

@[simp, grind =] theorem isSimplexETF_iff {Φ : Matrix I J 𝕜} {A b a : ℝ} :
    IsSimplexETF Φ A b a ↔ IsETF Φ A b a ∧ Fintype.card J = Fintype.card I + 1 := by rfl

theorem IsSimplexETF.isETF {Φ : Matrix I J 𝕜} {A b a : ℝ} (h : IsSimplexETF Φ A b a) :
    IsETF Φ A b a := h.1

theorem IsSimplexETF.card_eq_succ {Φ : Matrix I J 𝕜} {A b a : ℝ} (h : IsSimplexETF Φ A b a) :
    Fintype.card J = Fintype.card I + 1 := h.2

/-- A regular simplex ETF is a simplex ETF whose distinct columns all have inner product
`-(a : 𝕜)`. -/
def IsRegularSimplexETF (Φ : Matrix I J 𝕜) (A b a : ℝ) : Prop :=
  IsSimplexETF Φ A b a ∧ ∀ j k, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = -(a : 𝕜)

theorem isRegularSimplexETF_def (Φ : Matrix I J 𝕜) (A b a : ℝ) :
    IsRegularSimplexETF Φ A b a =
      (IsSimplexETF Φ A b a ∧ ∀ j k, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = -(a : 𝕜)) := rfl

@[simp, grind =] theorem isRegularSimplexETF_iff {Φ : Matrix I J 𝕜} {A b a : ℝ} :
    IsRegularSimplexETF Φ A b a ↔
      IsSimplexETF Φ A b a ∧ ∀ j k, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = -(a : 𝕜) := by rfl

theorem IsRegularSimplexETF.isSimplexETF {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (h : IsRegularSimplexETF Φ A b a) : IsSimplexETF Φ A b a := h.1

theorem IsRegularSimplexETF.inner_frameCol_of_ne {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (h : IsRegularSimplexETF Φ A b a) {j k : J} (hjk : j ≠ k) :
    ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = -(a : 𝕜) := h.2 j k hjk

private lemma simplex_params [Nonempty I] {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (h : IsSimplexETF Φ A b a) :
    b = (Fintype.card I : ℝ) * a ∧ A = (Fintype.card J : ℝ) * a ∧ 0 < a := by
  have hJ : 1 < Fintype.card J := by have := Fintype.card_pos (α := I); have := h.2; omega
  have hsq := h.1.coherence_sq_eq hJ
  have hcard : (Fintype.card J : ℝ) = (Fintype.card I : ℝ) + 1 := by exact_mod_cast h.2
  have hd : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hsq' : (a * (Fintype.card I : ℝ)) ^ 2 = b ^ 2 := by
    rw [hcard, add_sub_cancel_left, add_sub_cancel_right, mul_one] at hsq
    linarith [(eq_div_iff (mul_pos hd hd).ne').mp hsq]
  have hba : b = (Fintype.card I : ℝ) * a := by
    linarith [(sq_eq_sq₀ (mul_nonneg h.1.2.coherence_nonneg hd.le) h.1.2.sq_norm_pos.le).mp hsq']
  have hA : A = (Fintype.card J : ℝ) * a := by
    have htr := h.1.card_mul_bound_eq_card_mul_sq_norm; rw [hba] at htr
    exact mul_left_cancel₀ hd.ne' (by linarith)
  exact ⟨hba, hA, pos_of_mul_pos_right (hba ▸ h.1.2.sq_norm_pos) hd.le⟩

/-- The columns of a regular simplex ETF on a nonempty space sum to zero. -/
theorem IsRegularSimplexETF.sum_frameCol_eq_zero [Nonempty I] {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (h : IsRegularSimplexETF Φ A b a) : ∑ j : J, frameCol Φ j = 0 := by
  classical
  obtain ⟨hba, _, _⟩ := simplex_params h.1
  refine (inner_self_eq_zero (𝕜 := 𝕜)).mp ?_
  rw [sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hdiag : ⟪frameCol Φ j, frameCol Φ j⟫_𝕜 = (b : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, h.1.1.2.norm_frameCol_sq j]
  have hoff : ∑ k ∈ Finset.univ.erase j, ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 =
      ((Fintype.card J - 1 : ℕ) : 𝕜) * (-(a : 𝕜)) := by
    rw [Finset.sum_congr rfl fun k hk ↦ h.inner_frameCol_of_ne (Finset.ne_of_mem_erase hk).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      nsmul_eq_mul]
  rw [hdiag, hoff, h.1.2, Nat.add_sub_cancel, hba]; push_cast; ring

private lemma exists_simplex_gram_proj [Nonempty I] [DecidableEq J] {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (h : IsSimplexETF Φ A b a) :
    ∃ w : J → 𝕜,
      Φᴴ * Φ = (A : 𝕜) • ((1 : Matrix J J 𝕜) - Matrix.vecMulVec w (star w)) ∧
      ∀ j, ‖w j‖ = √(a / A) := by
  have hnotli : ¬ LinearIndependent 𝕜 (frameCol Φ) := fun hli ↦
    not_lt_of_ge hli.fintype_card_le_finrank (by rw [finrank_euclideanSpace, h.2]; omega)
  rw [Fintype.linearIndependent_iff] at hnotli; push Not at hnotli
  obtain ⟨u, hu_sum, j₀, hj₀⟩ := hnotli
  have hu_sq_pos : 0 < ∑ j : J, ‖u j‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj₀))
      (Finset.single_le_sum (f := fun j ↦ ‖u j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
  let s : ℝ := √(∑ j : J, ‖u j‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_sq_pos
  let w : J → 𝕜 := fun j ↦ (s⁻¹ : ℝ) * u j
  have hw_norm_sq : ∑ j : J, ‖w j‖ ^ 2 = 1 := by
    have hterm (j : J) : ‖w j‖ ^ 2 = (s ^ 2)⁻¹ * ‖u j‖ ^ 2 := by
      simp only [w, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hs_pos.le),
        mul_pow, inv_pow]
    have hs2 : s ^ 2 = ∑ j : J, ‖u j‖ ^ 2 := Real.sq_sqrt hu_sq_pos.le
    simp_rw [hterm]; rw [← Finset.mul_sum, hs2, inv_mul_cancel₀ hu_sq_pos.ne']
  have hw_sum : ∑ j : J, w j • frameCol Φ j = 0 := by
    have h1 : ∑ j : J, w j • frameCol Φ j = ((s⁻¹ : ℝ) : 𝕜) • ∑ j : J, u j • frameCol Φ j := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    rw [h1, hu_sum, smul_zero]
  have hw_ker : (Φᴴ * Φ) *ᵥ w = 0 := by
    ext j; change ∑ k : J, (Φᴴ * Φ) j k * w k = 0
    have hsum : ∑ k : J, (Φᴴ * Φ) j k * w k = ⟪frameCol Φ j, ∑ k : J, w k • frameCol Φ k⟫_𝕜 := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← inner_frameCol_eq_conjTranspose_mul, inner_smul_right, mul_comm]
    rw [hsum, hw_sum, inner_zero_right]
  let P : Matrix J J 𝕜 := (1 : Matrix J J 𝕜) - (A : 𝕜)⁻¹ • (Φᴴ * Φ)
  let R : Matrix J J 𝕜 := Matrix.vecMulVec w (star w)
  have hA_ne : (A : 𝕜) ≠ 0 := by exact_mod_cast h.1.1.1.ne'
  have hP_herm : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, RCLike.star_def,
      RCLike.conj_inv, RCLike.conj_ofReal]
  have hR_herm : Rᴴ = R := by simp [R, Matrix.conjTranspose_vecMulVec]
  have hP_idem : P * P = P := by
    have hterm : ((A : 𝕜)⁻¹ • (Φᴴ * Φ)) * ((A : 𝕜)⁻¹ • (Φᴴ * Φ)) = (A : 𝕜)⁻¹ • (Φᴴ * Φ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, h.1.1.gram_mul_self, smul_smul, smul_smul,
        inv_mul_cancel_right₀ hA_ne]
    calc P * P = (1 - (A : 𝕜)⁻¹ • (Φᴴ * Φ)) * (1 - (A : 𝕜)⁻¹ • (Φᴴ * Φ)) := rfl
      _ = 1 - (A : 𝕜)⁻¹ • (Φᴴ * Φ) - ((A : 𝕜)⁻¹ • (Φᴴ * Φ) -
            ((A : 𝕜)⁻¹ • (Φᴴ * Φ)) * ((A : 𝕜)⁻¹ • (Φᴴ * Φ))) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one]
      _ = P := by rw [hterm, sub_self, sub_zero]
  have hPR : P * R = R := by
    have hPw : P *ᵥ w = w := by simp [P, Matrix.sub_mulVec, Matrix.smul_mulVec, hw_ker]
    rw [show R = Matrix.vecMulVec w (star w) from rfl, Matrix.mul_vecMulVec, hPw]
  have hRP : R * P = R := by
    simpa [Matrix.conjTranspose_mul, hP_herm, hR_herm] using congrArg Matrix.conjTranspose hPR
  have hdot : star w ⬝ᵥ w = 1 := by
    have hsum : star w ⬝ᵥ w = ∑ j : J, ((‖w j‖ ^ 2 : ℝ) : 𝕜) := Finset.sum_congr rfl fun j _ ↦ by
      rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
    rw [hsum, ← RCLike.ofReal_sum, hw_norm_sq, RCLike.ofReal_one]
  have hR_idem : R * R = R := by
    rw [show R = Matrix.vecMulVec w (star w) from rfl, Matrix.vecMulVec_mul_vecMulVec, hdot,
      one_smul]
  let D : Matrix J J 𝕜 := P - R
  have htrace_P : P.trace = 1 := by
    have htrc : ((Fintype.card I : ℝ) * A : 𝕜) = ((Fintype.card J : ℝ) * b : 𝕜) := by
      exact_mod_cast h.1.card_mul_bound_eq_card_mul_sq_norm
    rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul,
      trace_conjTranspose_mul_self_of_isEquiangular h.1.2, smul_eq_mul, ← htrc,
      mul_comm (A : 𝕜)⁻¹, mul_assoc, mul_inv_cancel₀ hA_ne, mul_one, h.2]; push_cast; ring
  have htrace_R : R.trace = 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hdot]
  have hD_zero : D = 0 := by
    have hD_idem : D * D = D := by
      calc D * D = (P * P - R * P) - (P * R - R * R) := by
            simp only [D, Matrix.mul_sub, Matrix.sub_mul]
        _ = P - R := by rw [hP_idem, hPR, hRP, hR_idem, sub_self, sub_zero]
    have htrD : (Dᴴ * D).trace = 0 := by
      rw [show Dᴴ = D by simp [D, hP_herm, hR_herm], hD_idem, Matrix.trace_sub, htrace_P,
        htrace_R, sub_self]
    have hexp : (Dᴴ * D).trace = ∑ j : J, ∑ k : J, ((‖D j k‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [mul_comm, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
    rw [hexp] at htrD; simp_rw [← RCLike.ofReal_sum] at htrD; rw [← RCLike.ofReal_zero] at htrD
    have hsum := RCLike.ofReal_inj.mp htrD
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _] at hsum
    ext j k
    have hrow := hsum j (Finset.mem_univ j)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hrow
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hrow k (Finset.mem_univ k)))
  have hgram_eq : Φᴴ * Φ = (A : 𝕜) • ((1 : Matrix J J 𝕜) - R) := by
    have h1 : (A : 𝕜)⁻¹ • (Φᴴ * Φ) = (1 : Matrix J J 𝕜) - R := by
      simpa [P] using congrArg (fun M ↦ (1 : Matrix J J 𝕜) - M) (sub_eq_zero.mp hD_zero)
    rw [← h1, smul_smul, mul_inv_cancel₀ hA_ne, one_smul]
  refine ⟨w, hgram_eq, fun j ↦ ?_⟩
  have hdiag := congrFun (congrFun hgram_eq j) j
  rw [← inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    h.1.2.norm_frameCol_sq j] at hdiag
  simp only [R, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, RCLike.star_def, RCLike.mul_conj] at hdiag
  have hreal : b = A * (1 - ‖w j‖ ^ 2) := (RCLike.ofReal_inj (K := 𝕜)).mp (by
    rw [RCLike.ofReal_mul, RCLike.ofReal_sub, RCLike.ofReal_one, RCLike.ofReal_pow]; exact hdiag)
  obtain ⟨hba, hAa, _⟩ := simplex_params h
  have hcard : (Fintype.card J : ℝ) = (Fintype.card I : ℝ) + 1 := by exact_mod_cast h.2
  have hAb : A - b = a := by rw [hAa, hba, hcard]; ring
  have hw_sq : ‖w j‖ ^ 2 = a / A := eq_div_of_mul_eq h.1.1.1.ne' (by linarith)
  rw [← hw_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Every simplex ETF on a nonempty space becomes a regular simplex ETF after right-multiplying
its columns by suitable unimodular scalars `η : J → 𝕜`. -/
theorem IsSimplexETF.exists_phase_isRegularSimplexETF [Nonempty I] {Φ : Matrix I J 𝕜}
    {A b a : ℝ} (h : IsSimplexETF Φ A b a) :
    ∃ η : J → 𝕜, (∀ j, ‖η j‖ = 1) ∧
      IsRegularSimplexETF (Matrix.of fun i j ↦ Φ i j * η j) A b a := by
  classical
  obtain ⟨_, _, ha_pos⟩ := simplex_params h
  obtain ⟨w, hgram_eq, hw_mod⟩ := exists_simplex_gram_proj h
  let c : ℝ := √(a / A)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos ha_pos h.1.1.1)
  let η : J → 𝕜 := fun j ↦ w j / (c : 𝕜)
  let Φ' : Matrix I J 𝕜 := Matrix.of fun i j ↦ Φ i j * η j
  have hη_norm (j : J) : ‖η j‖ = 1 := by
    simp only [η, norm_div, RCLike.norm_ofReal, abs_of_nonneg hc_pos.le, hw_mod j]
    exact div_self hc_pos.ne'
  have hcol (j : J) : frameCol Φ' j = η j • frameCol Φ j := by ext i; simp [Φ', mul_comm]
  have hη_sq (j : J) : η j * star (η j) = 1 := by
    rw [RCLike.star_def, RCLike.mul_conj, hη_norm j, RCLike.ofReal_one, one_pow]
  have htight' : Φ' * Φ'ᴴ = (A : 𝕜) • (1 : Matrix I I 𝕜) := by
    rw [← h.1.1.2]; ext i₁ i₂
    simp only [Φ', Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc Φ i₁ j * η j * (star (Φ i₂ j) * star (η j))
        = Φ i₁ j * (η j * star (η j)) * star (Φ i₂ j) := by ring
      _ = Φ i₁ j * star (Φ i₂ j) := by rw [hη_sq j, mul_one]
  have hinner_ne {j k : J} (hjk : j ≠ k) : ⟪frameCol Φ' j, frameCol Φ' k⟫_𝕜 = -(a : 𝕜) := by
    have hoff := congrFun (congrFun hgram_eq j) k
    rw [← inner_frameCol_eq_conjTranspose_mul] at hoff
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hjk, Matrix.vecMulVec_apply,
      Pi.star_apply, zero_sub, smul_eq_mul, mul_neg] at hoff
    rw [hcol j, hcol k, inner_smul_left, inner_smul_right, hoff]
    have hleft : conj (η j) * w j = (c : 𝕜) := by
      simp only [η, map_div₀, RCLike.conj_ofReal]
      rw [div_mul_eq_mul_div, RCLike.conj_mul, ← RCLike.ofReal_pow, hw_mod j, sq, RCLike.ofReal_mul,
        mul_div_cancel_right₀ _ (by exact_mod_cast hc_pos.ne')]
    have hright : η k * star (w k) = (c : 𝕜) := by
      simp only [η]
      rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, hw_mod k, sq,
        RCLike.ofReal_mul, mul_div_cancel_right₀ _ (by exact_mod_cast hc_pos.ne')]
    calc conj (η j) * (η k * -((A : 𝕜) * (w j * star (w k))))
        = -(A : 𝕜) * ((conj (η j) * w j) * (η k * star (w k))) := by ring
      _ = -(A : 𝕜) * ((c : 𝕜) * (c : 𝕜)) := by rw [hleft, hright]
      _ = -(a : 𝕜) := by
        rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (div_nonneg ha_pos.le h.1.1.1.le),
          neg_mul, ← RCLike.ofReal_mul, mul_div_cancel₀ _ h.1.1.1.ne']
  exact ⟨η, hη_norm, ⟨⟨⟨h.1.1.1, htight'⟩, ⟨h.1.2.sq_norm_pos, h.1.2.coherence_nonneg,
    fun j ↦ by rw [hcol j, norm_smul, hη_norm j, one_mul, h.1.2.norm_frameCol_sq j],
    fun j k hjk ↦ by rw [hinner_ne hjk, norm_neg, RCLike.norm_ofReal, abs_of_pos ha_pos]⟩⟩,
    h.2⟩, fun j k hjk ↦ hinner_ne hjk⟩

end Simplex

/-! ### Concrete ETF and non-ETF witnesses -/

section Witnesses

/-- The all-ones matrix of size `I × J` over `𝕜`. -/
def allOnesMatrix {𝕜 : Type*} [One 𝕜] (I J : Type*) : Matrix I J 𝕜 := Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def {𝕜 : Type*} [One 𝕜] (I J : Type*) :
    (allOnesMatrix I J : Matrix I J 𝕜) = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem allOnesMatrix_apply {𝕜 : Type*} [One 𝕜] (I J : Type*) (i : I) (j : J) :
    (allOnesMatrix I J : Matrix I J 𝕜) i j = 1 := rfl

/-- The `(1, 4)` all-ones matrix over any `RCLike` field `𝕜` is a `(4, 1, 1)`-ETF, witnessing the
sharpness of `1 < Fintype.card I` in `Matrix.IsETF.card_le_sq`. -/
theorem isETF_allOnesMatrix_fin_one_four {𝕜 : Type*} [RCLike 𝕜] :
    IsETF (allOnesMatrix (Fin 1) (Fin 4) : Matrix (Fin 1) (Fin 4) 𝕜) 4 1 1 := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, by norm_num,
    fun _ ↦ by simp [EuclideanSpace.norm_sq_eq], fun _ _ _ ↦ by simp [PiLp.inner_apply]⟩⟩
  ext i k; fin_cases i; fin_cases k; simp [Matrix.mul_apply]; norm_cast

/-- The `2 × 2` identity matrix over `ℂ` is a `(1, 1, 0)`-ETF. -/
theorem isETF_one_fin_two : IsETF (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 0 :=
  ⟨⟨by norm_num, by simp⟩, ⟨by norm_num, le_rfl,
    fun j ↦ by fin_cases j <;> simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two],
    fun j k hjk ↦ by fin_cases j <;> fin_cases k <;> simp_all [PiLp.inner_apply, Fin.sum_univ_two]⟩⟩

/-- The `2 × 2` zero matrix over `ℂ` is not an ETF for any parameters `(A, b, a)`. -/
theorem not_isETF_zero_fin_two (A b a : ℝ) : ¬ IsETF (0 : Matrix (Fin 2) (Fin 2) ℂ) A b a := by
  intro h; have hsq := h.2.norm_frameCol_sq 0; simp [EuclideanSpace.norm_sq_eq] at hsq
  linarith [h.2.sq_norm_pos]

/-- The `1 × 1` identity matrix over `ℝ` is a `(1, 1, 1)`-ETF with `card J = card I = 1` and
nonzero coherence `a = 1`, witnessing sharpness of `1 < Fintype.card J` in
`Matrix.IsETF.card_eq_card_iff_coherence_eq_zero`. -/
theorem isETF_fin_one_coherence_one : IsETF (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 :=
  ⟨⟨by norm_num, by simp⟩, ⟨by norm_num, by norm_num,
    fun j ↦ by fin_cases j; simp [EuclideanSpace.norm_sq_eq],
    fun j k hjk ↦ (hjk (Subsingleton.elim j k)).elim⟩⟩

end Witnesses

end Matrix

namespace InnerProductSpace

/-! ### Infinite-dimensional 2-homogeneous tight frames -/

section InfiniteTwoHomogeneous

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A family `φ : ι → H` has constant coherence `a` if `0 ≤ a` and `‖⟪φ i, φ j⟫_𝕜‖ = a` for all
distinct `i ≠ j`. -/
def HasConstantCoherence (φ : ι → H) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ i j, i ≠ j → ‖⟪φ i, φ j⟫_𝕜‖ = a

variable (𝕜) in
theorem hasConstantCoherence_def (φ : ι → H) (a : ℝ) :
    HasConstantCoherence 𝕜 φ a = (0 ≤ a ∧ ∀ i j, i ≠ j → ‖⟪φ i, φ j⟫_𝕜‖ = a) := rfl

@[simp, grind =] theorem hasConstantCoherence_iff {φ : ι → H} {a : ℝ} :
    HasConstantCoherence 𝕜 φ a ↔ 0 ≤ a ∧ ∀ i j, i ≠ j → ‖⟪φ i, φ j⟫_𝕜‖ = a := by rfl

theorem HasConstantCoherence.nonneg {φ : ι → H} {a : ℝ} (h : HasConstantCoherence 𝕜 φ a) :
    0 ≤ a := h.1

theorem HasConstantCoherence.norm_inner_of_ne {φ : ι → H} {a : ℝ} (h : HasConstantCoherence 𝕜 φ a)
    {i j : ι} (hij : i ≠ j) : ‖⟪φ i, φ j⟫_𝕜‖ = a := h.2 i j hij

/-- Any tight frame in an infinite-dimensional inner product space has an infinite index set. -/
theorem IsTightFrame.infinite_index_of_not_finiteDimensional {φ : ι → H} {A : ℝ}
    (hinf : ¬ FiniteDimensional 𝕜 H) (hφ : IsTightFrame 𝕜 φ A) : Infinite ι := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let K : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range φ)
  have hKfin : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range φ)
  have hKcomp : CompleteSpace K := FiniteDimensional.completeSpace 𝕜 K
  have hKbot : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    exact (isTightFrame_iff.mp hφ).eq_zero_of_forall_inner_eq_zero fun i ↦
      (Submodule.mem_orthogonal K x).mp hx (φ i) (Submodule.subset_span ⟨i, rfl⟩)
  exact hinf ((LinearEquiv.ofEq K ⊤ (K.orthogonal_eq_bot_iff.mp hKbot)).trans
    Submodule.topEquiv).finiteDimensional

/-- In an infinite-dimensional inner product space, any tight frame with constant coherence `a` has
`a = 0`. -/
theorem IsTightFrame.coherence_eq_zero_of_not_finiteDimensional {φ : ι → H} {A a : ℝ}
    (hinf : ¬ FiniteDimensional 𝕜 H) (hφ : IsTightFrame 𝕜 φ A)
    (ha : HasConstantCoherence 𝕜 φ a) : a = 0 := by
  have hι : Infinite ι := hφ.infinite_index_of_not_finiteDimensional hinf
  let i₀ : ι := Classical.arbitrary ι
  have htend : Filter.Tendsto (fun j ↦ ‖⟪φ j, φ i₀⟫_𝕜‖ ^ 2) Filter.cofinite (nhds 0) :=
    ((isTightFrame_iff.mp hφ).isBesselFamily.summable (φ i₀)).tendsto_cofinite_zero
  have hev : ∀ᶠ j in Filter.cofinite, ‖⟪φ j, φ i₀⟫_𝕜‖ ^ 2 = a ^ 2 :=
    Filter.mem_cofinite.mpr ((Set.finite_singleton i₀).subset fun j hj ↦ by
      by_contra hne; exact hj (by simp [ha.norm_inner_of_ne hne]))
  exact sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds (htend.congr' hev))

/-- Distinct elements of a constant-coherence tight frame in an infinite-dimensional space are
orthogonal. -/
theorem IsTightFrame.inner_eq_zero_of_not_finiteDimensional {φ : ι → H} {A a : ℝ}
    (hinf : ¬ FiniteDimensional 𝕜 H) (hφ : IsTightFrame 𝕜 φ A)
    (ha : HasConstantCoherence 𝕜 φ a) {i j : ι} (hij : i ≠ j) : ⟪φ i, φ j⟫_𝕜 = 0 :=
  norm_eq_zero.mp (hφ.coherence_eq_zero_of_not_finiteDimensional hinf ha ▸ ha.norm_inner_of_ne hij)

/-- Every nonzero element of a constant-coherence `A`-tight frame in an infinite-dimensional space
has squared norm `A`. -/
theorem IsTightFrame.norm_sq_eq_of_ne_zero_of_not_finiteDimensional {φ : ι → H} {A a : ℝ}
    (hinf : ¬ FiniteDimensional 𝕜 H) (hφ : IsTightFrame 𝕜 φ A)
    (ha : HasConstantCoherence 𝕜 φ a) {i : ι} (hi : φ i ≠ 0) : ‖φ i‖ ^ 2 = A := by
  have hhf := (isHilbertFrame_iff.mp (isTightFrame_iff.mp hφ)).2.2 (φ i)
  have htsum : (∑' j : ι, ‖⟪φ j, φ i⟫_𝕜‖ ^ 2) = A * ‖φ i‖ ^ 2 := le_antisymm hhf.2.2 hhf.2.1
  have hsingle : (∑' j : ι, ‖⟪φ j, φ i⟫_𝕜‖ ^ 2) = ‖⟪φ i, φ i⟫_𝕜‖ ^ 2 :=
    tsum_eq_single i fun j hij ↦ by simp [hφ.inner_eq_zero_of_not_finiteDimensional hinf ha hij]
  rw [hsingle, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg _), sq] at htsum
  exact mul_right_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hi)).ne' htsum

/-- Rescaling a nowhere-zero constant-coherence `A`-tight frame in an infinite-dimensional space by
`(√A)⁻¹` produces an orthonormal family. -/
theorem IsTightFrame.orthonormal_smul_of_not_finiteDimensional {φ : ι → H} {A a : ℝ}
    (hinf : ¬ FiniteDimensional 𝕜 H) (hφ : IsTightFrame 𝕜 φ A)
    (ha : HasConstantCoherence 𝕜 φ a) (hne : ∀ i, φ i ≠ 0) :
    Orthonormal 𝕜 (fun i ↦ ((√A : ℝ) : 𝕜)⁻¹ • φ i) := by
  classical
  have hA : 0 < A := (isHilbertFrame_iff.mp (isTightFrame_iff.mp hφ)).1
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hnorm : ‖((√A : ℝ) : 𝕜)⁻¹ • φ i‖ ^ 2 = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hsA.le, mul_pow, inv_pow,
        Real.sq_sqrt hA.le, hφ.norm_sq_eq_of_ne_zero_of_not_finiteDimensional hinf ha (hne i),
        inv_mul_cancel₀ hA.ne']
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hnorm, RCLike.ofReal_one]; simp
  · simp [hij, inner_smul_left, inner_smul_right,
      hφ.inner_eq_zero_of_not_finiteDimensional hinf ha hij]

/-- In an infinite-dimensional complete Hilbert space, rescaling a nowhere-zero constant-coherence
`A`-tight frame by `(√A)⁻¹` produces a `HilbertBasis`. -/
noncomputable def IsTightFrame.hilbertBasisOfNotFiniteDimensional [CompleteSpace H]
    {φ : ι → H} {A a : ℝ} (hinf : ¬ FiniteDimensional 𝕜 H) (hφ : IsTightFrame 𝕜 φ A)
    (ha : HasConstantCoherence 𝕜 φ a) (hne : ∀ i, φ i ≠ 0) : HilbertBasis ι 𝕜 H :=
  HilbertBasis.mkOfOrthogonalEqBot (hφ.orthonormal_smul_of_not_finiteDimensional hinf ha hne) <| by
    have hA : 0 < A := (isHilbertFrame_iff.mp (isTightFrame_iff.mp hφ)).1
    have hc_ne : ((√A : ℝ) : 𝕜)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hA).ne')
    rw [Submodule.eq_bot_iff]; intro x hx
    refine (isTightFrame_iff.mp hφ).eq_zero_of_forall_inner_eq_zero fun i ↦ ?_
    have hmem := (Submodule.mem_orthogonal _ x).mp hx (((√A : ℝ) : 𝕜)⁻¹ • φ i)
      (Submodule.subset_span ⟨i, rfl⟩)
    rw [inner_smul_left, RCLike.conj_inv, RCLike.conj_ofReal, mul_eq_zero] at hmem
    exact hmem.resolve_left hc_ne

@[simp]
theorem IsTightFrame.coe_hilbertBasisOfNotFiniteDimensional [CompleteSpace H] {φ : ι → H}
    {A a : ℝ} (hinf : ¬ FiniteDimensional 𝕜 H) (hφ : IsTightFrame 𝕜 φ A)
    (ha : HasConstantCoherence 𝕜 φ a) (hne : ∀ i, φ i ≠ 0) :
    ⇑(hφ.hilbertBasisOfNotFiniteDimensional hinf ha hne) =
      fun i ↦ ((√A : ℝ) : 𝕜)⁻¹ • φ i :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end InfiniteTwoHomogeneous

/-! ### Infinite-dimensional witness on `ℓ²(ℕ, ℂ)` -/

section InfiniteWitness

/-- The Hilbert space `ℓ²(ℕ, ℂ)` is not finite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_lp_nat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  let e : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 n 1
  have horth : Orthonormal ℂ e := orthonormal_iff_ite.mpr fun m n ↦ by
    rw [lp.inner_single_left, lp.coeFn_single]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn]
  have hli : LinearIndependent ℂ (fun k : Fin (Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) + 1) ↦
      e k) := horth.linearIndependent.comp Fin.val Fin.val_injective
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

/-- The scaled standard basis `n ↦ lp.single 2 n (2 : ℂ)` on `ℓ²(ℕ, ℂ)` is a `4`-tight frame with
constant coherence `0`. -/
theorem isTightFrame_lp_nat_complex_witness :
    IsTightFrame ℂ (fun n : ℕ ↦ lp.single 2 n (2 : ℂ)) 4 ∧
      HasConstantCoherence ℂ (fun n : ℕ ↦ lp.single 2 n (2 : ℂ)) 0 := by
  refine ⟨isTightFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨by norm_num, le_rfl, fun x ↦ ?_⟩),
      ⟨le_rfl, fun m n hmn ↦ by
        rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hmn]; simp⟩⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hx_sum : HasSum (fun n : ℕ ↦ ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) x
  have hinner (n : ℕ) : ‖⟪lp.single 2 n (2 : ℂ), x⟫_ℂ‖ ^ 2 = 4 * ‖x n‖ ^ 2 := by
    rw [lp.inner_single_left, RCLike.inner_apply, map_ofNat, norm_mul, mul_pow]; norm_num; ring
  simp_rw [hinner]
  have h4 : HasSum (fun n : ℕ ↦ 4 * ‖x n‖ ^ 2) (4 * ‖x‖ ^ 2) := hx_sum.mul_left 4
  exact ⟨h4.summable, h4.tsum_eq.ge, h4.tsum_eq.le⟩

/-- No tight frame in `ℓ²(ℕ, ℂ)` can have constant nonzero coherence `a = 1`. -/
theorem not_hasConstantCoherence_one_of_isTightFrame_lp_nat_complex {ι : Type*}
    {φ : ι → lp (fun _ : ℕ ↦ ℂ) 2} {A : ℝ} (hφ : IsTightFrame ℂ φ A) :
    ¬ HasConstantCoherence ℂ φ 1 := fun ha ↦
  one_ne_zero (hφ.coherence_eq_zero_of_not_finiteDimensional
    not_finiteDimensional_lp_nat_complex ha)

end InfiniteWitness

end InnerProductSpace
