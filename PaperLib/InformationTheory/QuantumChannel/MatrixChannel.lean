module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite

import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Finite-Dimensional Quantum States and Quantum Channels

Pure states, density-matrix support and kernel stability, isometric invariance and block-diagonal
direct-sum formulas for quantum entropies, Choi–Jamiołkowski correspondence, completely positive
trace-preserving maps, bundled `InformationTheory.QuantumChannel`, Stinespring dilation, and
minimal Kraus families, building on `PaperLib.InformationTheory.QuantumEntropy.Bipartite`.

## Main declarations

- **Density matrices & pure states (`Matrix`)**: `Matrix.IsDensityMatrix.eigenvalues_nonneg`,
  `Matrix.IsDensityMatrix.le_one`, `Matrix.IsDensityMatrix.convexComb`,
  `Matrix.IsDensityMatrix.ker_convexComb_eq`,
  `Matrix.IsDensityMatrix.posDef_iff_ker_eq_bot`, `Matrix.IsDensityMatrix.unitary_conj`,
  `Matrix.IsDensityMatrix.kroneckerProd`, `Matrix.IsDensityMatrix.exists_pos_smul_le`,
  `Matrix.IsPureState`, `Matrix.isPureState_iff`, `Matrix.isPureState_iff_mul_self`,
  `Matrix.isPureState_iff_finrank_range_eq_one`, and `Fin 2` witnesses.
- **Entropy invariance & strict positivity (`Matrix`)**:
  `Matrix.IsHermitian.vonNeumannEntropy_isometry_conj`,
  `Matrix.IsHermitian.vonNeumannEntropy_unitary_conj`, `Matrix.relativeEntropy_isometry_conj`,
  `Matrix.relativeEntropy_unitary_conj`, `Matrix.IsDensityMatrix.relativeEntropy_pos_of_ne`,
  `Matrix.relativeEntropy_blockDiag_convexComb`.
- **Quantum channels (`InformationTheory`)**: `InformationTheory.choiMatrix`,
  `InformationTheory.choiMatrix_posSemidef_iff_cstarChoi_nonneg`,
  `InformationTheory.IsCompletelyPositive`,
  `InformationTheory.isCompletelyPositive_iff_exists_kraus`, `InformationTheory.IsTracePreserving`,
  `InformationTheory.isTracePreserving_iff_partialTraceRight_choiMatrix`,
  `InformationTheory.isTracePreserving_kraus_iff`, `InformationTheory.QuantumChannel`,
  `InformationTheory.cpLE`, `InformationTheory.IsStinespringIsometry`,
  `InformationTheory.complementaryOfIsometry`,
  `InformationTheory.QuantumChannel.exists_stinespringIsometry`,
  `InformationTheory.QuantumChannel.exists_kraus_linearIndependent`, and `Fin 2` witnesses.

## References

* Paula Belzig, Li Gao, Graeme Smith, Peixue Wu, *Reverse-Type Data Processing Inequality*,
  arXiv:2411.19890 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Matrix

/-! ### Internal Helpers -/

private def blockIso (n : Type*) [DecidableEq n] (k : Fin 2) : Matrix (Fin 2 × n) n ℂ :=
  Matrix.of fun p j ↦ if p.1 = k ∧ p.2 = j then 1 else 0

private lemma blockIso_conj_eq {n : Type*} [Fintype n] [DecidableEq n] (k : Fin 2)
    (A : Matrix n n ℂ) : blockIso n k * A * (blockIso n k)ᴴ = Matrix.single k k (1 : ℂ) ⊗ₖ A := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.single_apply,
    blockIso, Matrix.of_apply]
  by_cases hak : a = k <;> by_cases hbk : b = k
  · subst hak; subst hbk; simp only [true_and, ↓reduceIte, one_mul]
    rw [Finset.sum_eq_single j (fun _ _ hsj ↦ by simp [Ne.symm hsj]) (by simp)]
    simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single i (fun _ _ hri ↦ by simp [Ne.symm hri]) (by simp)]; simp
  · subst hak; simp [hbk, Ne.symm hbk]
  · subst hbk; simp [hak, Ne.symm hak]
  · simp [hak, Ne.symm hak]

private lemma blockIso_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n] (k l : Fin 2) :
    (blockIso n k)ᴴ * blockIso n l = if k = l then 1 else 0 := by
  ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, blockIso, Matrix.of_apply]
  rw [Fintype.sum_prod_type]; by_cases hkl : k = l
  · subst hkl
    rw [Finset.sum_eq_single k (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha]) (by simp),
      Finset.sum_eq_single i (fun _ _ hri ↦ by simp [hri]) (by simp)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · simp only [hkl, ↓reduceIte, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      by_cases hak : a = k
      · subst hak; simp [hkl]
      · simp [hak]

private lemma unitary_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ * U = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma trace_single_one {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    (Matrix.single i j (1 : ℂ)).trace = (1 : Matrix m m ℂ) i j := by
  rw [Matrix.trace, Matrix.one_apply]; by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i (fun _ _ hri ↦ by simp [Ne.symm hri]) (by simp)]; simp
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      simp only [Matrix.diag_apply, Matrix.single_apply]
      split_ifs with h
      · exact (hij (h.1.trans h.2.symm)).elim
      · rfl

/-! ### Density Matrices -/

section DensityMatrix
variable {n : Type*} [Fintype n]

variable {ρ σ : Matrix n n ℂ}
/-- Every eigenvalue of a density matrix is nonnegative. -/
theorem IsDensityMatrix.eigenvalues_nonneg [DecidableEq n] (hρ : ρ.IsDensityMatrix) (i : n) :
    0 ≤ hρ.isHermitian.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg i

private lemma IsDensityMatrix.sum_eigenvalues_eq_one [DecidableEq n] (hρ : ρ.IsDensityMatrix) :
    ∑ j : n, hρ.isHermitian.eigenvalues j = 1 := by
  simpa [hρ.trace] using congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues.symm

private lemma IsDensityMatrix.eigenvalues_le_one [DecidableEq n] (hρ : ρ.IsDensityMatrix) (i : n) :
    hρ.isHermitian.eigenvalues i ≤ 1 :=
  hρ.sum_eigenvalues_eq_one ▸
    Finset.single_le_sum (fun j _ ↦ hρ.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Every density matrix satisfies $\rho \le 1$ in the Loewner order. -/
theorem IsDensityMatrix.le_one [DecidableEq n] (hρ : ρ.IsDensityMatrix) : ρ ≤ 1 := by
  have h1 : 1 - ρ = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hρ.isHermitian.eigenvectorUnitary
      (diagonal fun j ↦ ((1 - hρ.isHermitian.eigenvalues j : ℝ) : ℂ)) := by
    simpa [one_smul] using hρ.isHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal (1 : ℂ)
  rw [Matrix.le_iff, h1, Unitary.conjStarAlgAut_apply]
  exact (PosSemidef.diagonal fun j ↦
    RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hρ.eigenvalues_le_one j))).mul_mul_conjTranspose_same
      _

/-- A convex combination $(1 - t)\rho + t\sigma$ ($t \in [0, 1]$) of density matrices is a
density matrix. -/
theorem IsDensityMatrix.convexComb (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ((1 - t) • ρ + t • σ).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr
    ⟨(hρ.posSemidef.smul (sub_nonneg.mpr ht.2)).add (hσ.posSemidef.smul ht.1), ?_⟩
  rw [trace_add, trace_smul, trace_smul, hρ.trace, hσ.trace, Complex.real_smul, Complex.real_smul,
    mul_one, mul_one]; norm_cast; ring

/-- Mixing $\sigma$ with $\rho$ satisfying $\ker \sigma \subseteq \ker \rho$ preserves the kernel
for every $t \in [0, 1)$. -/
theorem IsDensityMatrix.ker_convexComb_eq (hσ : σ.IsDensityMatrix) (hρ : ρ.IsDensityMatrix)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker ((1 - t) • σ + t • ρ).mulVecLin = LinearMap.ker σ.mulVecLin := by
  refine le_antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · have h0 := (hσ.posSemidef.smul (sub_nonneg.mpr ht.2.le)).mulVec_eq_zero_of_posSemidef_sub
      (by simpa using hρ.posSemidef.smul ht.1) hv
    rw [smul_mulVec, smul_eq_zero] at h0; exact h0.resolve_left (sub_ne_zero.mpr (ne_of_gt ht.2))
  · change ((1 - t) • σ + t • ρ) *ᵥ v = 0
    rw [add_mulVec, smul_mulVec, smul_mulVec, show σ *ᵥ v = 0 from hv,
      show ρ *ᵥ v = 0 from hker hv, smul_zero, smul_zero, add_zero]

/-- A density matrix is positive definite if and only if its kernel is trivial. -/
theorem IsDensityMatrix.posDef_iff_ker_eq_bot (hρ : ρ.IsDensityMatrix) :
    ρ.PosDef ↔ LinearMap.ker ρ.mulVecLin = ⊥ := by
  refine ⟨fun hpd ↦ LinearMap.ker_eq_bot.mpr hpd.mulVec_injective, fun hker ↦ ?_⟩
  refine PosDef.of_dotProduct_mulVec_pos hρ.isHermitian fun x hx ↦
    lt_of_le_of_ne (hρ.posSemidef.dotProduct_mulVec_nonneg x) fun h0 ↦ hx ?_
  exact (LinearMap.ker_eq_bot.mp hker)
    (by simpa using hρ.posSemidef.dotProduct_mulVec_zero_iff.mp h0.symm)

/-- Conjugating a density matrix by a unitary matrix yields a density matrix. -/
theorem IsDensityMatrix.unitary_conj [DecidableEq n] (hρ : ρ.IsDensityMatrix)
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : (U * ρ * Uᴴ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.mul_mul_conjTranspose_same U,
    by rw [trace_mul_cycle, unitary_conjTranspose_mul_self hU, one_mul, hρ.trace]⟩

/-- The Kronecker product of two density matrices is a density matrix. -/
theorem IsDensityMatrix.kroneckerProd {m : Type*} [Fintype m] {σ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : (ρ ⊗ₖ σ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.kronecker hσ.posSemidef,
    by rw [trace_kronecker, hρ.trace, hσ.trace, mul_one]⟩

private lemma IsDensityMatrix.pos_eigenvalues_nonempty [DecidableEq n] (hρ : ρ.IsDensityMatrix) :
    (Finset.univ.filter fun i ↦ 0 < hρ.isHermitian.eigenvalues i).Nonempty := by
  by_contra hS; rw [Finset.not_nonempty_iff_eq_empty] at hS
  have h0 (i : n) : hρ.isHermitian.eigenvalues i = 0 := by
    have hni : i ∉ Finset.univ.filter (fun j ↦ 0 < hρ.isHermitian.eigenvalues j) :=
      hS ▸ Finset.notMem_empty i
    exact le_antisymm (not_lt.mp (by simpa using hni)) (hρ.eigenvalues_nonneg i)
  have htr := hρ.sum_eigenvalues_eq_one; simp [h0] at htr

/-- If $\ker \sigma \subseteq \ker \rho$ for density matrices $\rho, \sigma$, then
$\rho \le c \sigma$ for some scalar $c > 0$. -/
theorem IsDensityMatrix.exists_pos_smul_le (hσ : σ.IsDensityMatrix) (hρ : ρ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    ∃ c : ℝ, 0 < c ∧ (c • σ - ρ).PosSemidef := by
  classical
  set b := hσ.isHermitian.eigenvalues; set v := hσ.isHermitian.eigenvectorBasis
  set S : Finset n := Finset.univ.filter fun i ↦ 0 < b i
  have hSne : S.Nonempty := hσ.pos_eigenvalues_nonempty
  set m : ℝ := S.inf' hSne b
  have hm : 0 < m := (Finset.lt_inf'_iff hSne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  set P : Matrix n n ℂ := cfc (fun t : ℝ ↦ if t = 0 then 0 else 1) σ
  have hPH : P.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σ)
  have hPsq : P * P = P := by
    rw [← cfc_mul _ _ σ (σ.finite_real_spectrum.continuousOn _)
      (σ.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun t _ ↦ by by_cases ht : t = 0 <;> simp [ht]
  have hρP : ρ * P = ρ := by
    refine toEuclideanLin.injective (v.toBasis.ext fun i ↦ ?_)
    change (ρ * P).toEuclideanLin (v i) = ρ.toEuclideanLin (v i)
    have hmul : (ρ * P).toEuclideanLin (v i) = ρ.toEuclideanLin (P.toEuclideanLin (v i)) := by
      ext j; simp [toLpLin_apply, mulVec_mulVec]
    rw [hmul, hσ.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul _
        (hσ.isHermitian.toEuclideanLin_eigenvectorBasis i)]
    by_cases hbi : hσ.isHermitian.eigenvalues i = 0
    · simp only [hbi, ↓reduceIte, zero_smul, map_zero]
      have hv0 : σ *ᵥ (v i).ofLp = 0 := by
        simpa [hbi] using hσ.isHermitian.mulVec_eigenvectorBasis i
      exact (show ρ.toEuclideanLin (v i) = 0 by
        simpa [toLpLin_apply] using congrArg (WithLp.toLp 2) (hker hv0)).symm
    · simp only [hbi, ↓reduceIte, RCLike.ofReal_one, one_smul]; rfl
  have hPρP : P * ρ * P = ρ := by
    have h1 : P * ρ = ρ := by
      have h := congrArg conjTranspose hρP; rwa [conjTranspose_mul, hPH.eq, hρ.isHermitian.eq] at h
    rw [h1, hρP]
  have hρ_le_P : ρ ≤ P := by
    have h := (Matrix.le_iff.mp hρ.le_one).mul_mul_conjTranspose_same P
    rwa [hPH.eq, mul_sub, sub_mul, mul_one, hPsq, hPρP, ← Matrix.le_iff] at h
  have hP_le_σ : m • P ≤ σ := by
    rw [Matrix.le_iff, ← cfc_id' ℝ σ hσ.isHermitian.isSelfAdjoint,
      ← cfc_const_mul m _ σ (σ.finite_real_spectrum.continuousOn _),
      ← cfc_sub _ _ σ (σ.finite_real_spectrum.continuousOn _)
        (σ.finite_real_spectrum.continuousOn _), ← Matrix.nonneg_iff_posSemidef]
    refine cfc_nonneg fun t ht ↦ ?_
    rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues] at ht; obtain ⟨i, rfl⟩ := ht
    rcases (hσ.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp only [hpos.ne', ↓reduceIte, mul_one, sub_nonneg]
      exact Finset.inf'_le b (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
  have hP_le_inv : P ≤ m⁻¹ • σ := by
    have h := (Matrix.le_iff.mp hP_le_σ).smul (inv_pos.mpr hm).le
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hm.ne', one_smul, ← Matrix.le_iff] at h
  exact ⟨m⁻¹, inv_pos.mpr hm, Matrix.le_iff.mp (hρ_le_P.trans hP_le_inv)⟩

/-- Maximally mixed qubit witness: $\frac{1}{2} I_2$ is a density matrix. -/
theorem isDensityMatrix_maxMixed_fin_two :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix := by
  simpa using Matrix.isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2)

/-- Non-tautology witness on `Fin 2`: the zero matrix is not a density matrix. -/
theorem not_isDensityMatrix_zero_fin_two : ¬ (0 : Matrix (Fin 2) (Fin 2) ℂ).IsDensityMatrix :=
  fun h ↦ by have htr := h.trace; simp at htr

/-- Existence of a density matrix on `Fin 2`. -/
theorem exists_isDensityMatrix_fin_two : ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix :=
  ⟨(1 / 2 : ℝ) • 1, isDensityMatrix_maxMixed_fin_two⟩

/-- Existence of a non-density matrix on `Fin 2`. -/
theorem exists_not_isDensityMatrix_fin_two : ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, ¬ ρ.IsDensityMatrix :=
  ⟨0, not_isDensityMatrix_zero_fin_two⟩
end DensityMatrix

/-! ### Pure States -/

section PureState
variable {n : Type*} [Fintype n]

/-- A density matrix $\rho \in M_n(\mathbb{C})$ is a *pure state* if
$\rho = |\psi\rangle\langle\psi|$ for a unit vector $\psi \in \mathbb{C}^n$. -/
def IsPureState (ρ : Matrix n n ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ ∃ ψ : n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ρ = Matrix.vecMulVec ψ (star ψ)

@[simp, grind =] theorem isPureState_iff (ρ : Matrix n n ℂ) :
    ρ.IsPureState ↔
      ρ.IsDensityMatrix ∧ ∃ ψ : n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ρ = Matrix.vecMulVec ψ (star ψ) :=
  Iff.rfl

variable {ρ : Matrix n n ℂ}
/-- Every pure state is a density matrix. -/
theorem IsPureState.isDensityMatrix (hρ : ρ.IsPureState) : ρ.IsDensityMatrix := hρ.1

/-- Every pure state is idempotent: $\rho^2 = \rho$. -/
theorem IsPureState.mul_self (hρ : ρ.IsPureState) : ρ * ρ = ρ := by
  obtain ⟨-, ψ, hψ, rfl⟩ := hρ; ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
  have hsum : ∑ k : n, ψ i * star (ψ k) * (ψ k * star (ψ j)) =
      ψ i * (∑ k : n, star (ψ k) * ψ k) * star (ψ j) := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, show ∑ k : n, star (ψ k) * ψ k = 1 by simpa [dotProduct] using hψ, mul_one]

/-- A rank-one outer product $|\psi\rangle\langle\psi|$ of a unit vector $\psi$ is a pure state. -/
theorem isPureState_vecMulVec {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    (Matrix.vecMulVec ψ (star ψ)).IsPureState := by
  refine ⟨isDensityMatrix_iff.mpr ⟨posSemidef_vecMulVec_self_star ψ, ?_⟩, ψ, hψ, rfl⟩
  simp only [trace, diag_apply]
  exact (Finset.sum_congr rfl fun _ _ ↦ by simp [vecMulVec_apply, mul_comm]).trans hψ

private lemma isPureState_of_unique_eigenvalue [DecidableEq n] (hρ : ρ.IsDensityMatrix)
    {i₀ : n} (hi₀ : hρ.isHermitian.eigenvalues i₀ = 1)
    (hother : ∀ j : n, j ≠ i₀ → hρ.isHermitian.eigenvalues j = 0) : ρ.IsPureState := by
  let U : Matrix n n ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  let ψ : n → ℂ := fun a ↦ U a i₀
  have hψ : star ψ ⬝ᵥ ψ = 1 := by
    have hunit : (Uᴴ * U) i₀ i₀ = 1 := by
      rw [unitary_conjTranspose_mul_self hρ.isHermitian.eigenvectorUnitary.property]; simp
    simpa [ψ, dotProduct, Matrix.mul_apply, conjTranspose_apply] using hunit
  refine ⟨hρ, ψ, hψ, ?_⟩; ext a b
  rw [hρ.isHermitian.apply_eq_sum_eigenvalues a b,
    Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hother j hj]) (by simp)]
  simp [ψ, U, hi₀, vecMulVec_apply]

/-- A matrix is a pure state if and only if it is an idempotent density matrix ($\rho^2 = \rho$). -/
theorem isPureState_iff_mul_self : ρ.IsPureState ↔ ρ.IsDensityMatrix ∧ ρ * ρ = ρ := by
  classical
  refine ⟨fun h ↦ ⟨h.isDensityMatrix, h.mul_self⟩, fun ⟨hρ, hsq⟩ ↦ ?_⟩
  set lam := hρ.isHermitian.eigenvalues
  have heig (i : n) : lam i = 0 ∨ lam i = 1 := by
    have hv := hρ.isHermitian.toEuclideanLin_eigenvectorBasis i
    have h2 : (ρ * ρ).toEuclideanLin (hρ.isHermitian.eigenvectorBasis i) =
        ((lam i : ℂ) * (lam i : ℂ)) • hρ.isHermitian.eigenvectorBasis i := by
      have hmul : (ρ * ρ).toEuclideanLin (hρ.isHermitian.eigenvectorBasis i) =
          ρ.toEuclideanLin (ρ.toEuclideanLin (hρ.isHermitian.eigenvectorBasis i)) := by
        ext j; simp [toLpLin_apply, mulVec_mulVec]
      rw [hmul, hv, map_smul, hv, smul_smul]; rfl
    rw [hsq, hv] at h2
    have hne : hρ.isHermitian.eigenvectorBasis i ≠ 0 := fun h0 ↦ by
      have h1 := hρ.isHermitian.eigenvectorBasis.orthonormal.1 i; simp [h0] at h1
    have hsc : (lam i : ℂ) = (lam i : ℂ) * (lam i : ℂ) := smul_left_injective ℂ hne h2
    have hreal : lam i = lam i * lam i := by exact_mod_cast hsc
    exact (mul_eq_zero.mp (show lam i * (lam i - 1) = 0 by linarith)).imp id sub_eq_zero.mp
  set S : Finset n := Finset.univ.filter fun i ↦ lam i = 1
  have hScard : S.card = 1 := by
    have hsum : ∑ i : n, lam i = (S.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ lam i = 1)]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ lam i = 1), lam i = (S.card : ℝ) := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2]; simp [S]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬lam i = 1), lam i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ (heig i).resolve_right (Finset.mem_filter.mp hi).2
      rw [h1, h0, add_zero]
    exact_mod_cast hsum.symm.trans hρ.sum_eigenvalues_eq_one
  obtain ⟨i₀, hS⟩ := Finset.card_eq_one.mp hScard
  have hi₀_mem : i₀ ∈ S := by rw [hS]; exact Finset.mem_singleton_self i₀
  exact isPureState_of_unique_eigenvalue hρ (Finset.mem_filter.mp hi₀_mem).2 fun j hj ↦
    (heig j).resolve_right (by simpa [S] using (show j ∉ S by simp [hS, hj]))

/-- A density matrix is a pure state if and only if its range has complex dimension $1$. -/
theorem isPureState_iff_finrank_range_eq_one (hρ : ρ.IsDensityMatrix) :
    ρ.IsPureState ↔ Module.finrank ℂ (LinearMap.range ρ.mulVecLin) = 1 := by
  classical
  constructor
  · rintro ⟨-, ψ, hψ, rfl⟩
    have hψ0 : ψ ≠ 0 := fun h0 ↦ by simp [h0] at hψ
    have hrange : LinearMap.range (Matrix.vecMulVec ψ (star ψ)).mulVecLin =
        Submodule.span ℂ {ψ} := by
      refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨ψ, by
        ext i; simp only [mulVecLin_apply, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
        rw [show ∑ j, ψ i * star (ψ j) * ψ j = ψ i * (star ψ ⬝ᵥ ψ) by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring, hψ, mul_one]⟩)
      rintro _ ⟨x, rfl⟩
      have hmul : Matrix.vecMulVec ψ (star ψ) *ᵥ x = (star ψ ⬝ᵥ x) • ψ := by
        ext i; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Pi.star_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [mulVecLin_apply, hmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ψ))
    rw [hrange, finrank_span_singleton hψ0]
  · intro hrank
    set lam := hρ.isHermitian.eigenvalues; set v := hρ.isHermitian.eigenvectorBasis
    set S : Finset n := Finset.univ.filter fun i ↦ 0 < lam i
    have hmem (i : n) (hi : i ∈ S) : (v i).ofLp ∈ LinearMap.range ρ.mulVecLin := by
      have hpos : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hi).2.ne'
      refine ⟨(lam i : ℂ)⁻¹ • (v i).ofLp, ?_⟩
      rw [mulVecLin_apply, mulVec_smul,
        show ρ *ᵥ (v i).ofLp = (lam i : ℂ) • (v i).ofLp by
          simpa [RCLike.real_smul_eq_coe_smul] using hρ.isHermitian.mulVec_eigenvectorBasis i,
        smul_smul, inv_mul_cancel₀ hpos, one_smul]
    let f : S → LinearMap.range ρ.mulVecLin := fun i ↦ ⟨(v i.val).ofLp, hmem i.val i.property⟩
    have hli : LinearIndependent ℂ f := Fintype.linearIndependent_iff.mpr fun g hg ↦
      Fintype.linearIndependent_iff.mp
        (v.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective) g
        (by ext j; simpa [f, Finset.sum_apply] using congrFun (congrArg Subtype.val hg) j)
    have hScard : S.card = 1 :=
      le_antisymm (by simpa [hrank] using hli.fintype_card_le_finrank)
        (Finset.card_pos.mpr hρ.pos_eigenvalues_nonempty)
    obtain ⟨i₀, hS⟩ := Finset.card_eq_one.mp hScard
    have hother (j : n) (hj : j ≠ i₀) : lam j = 0 :=
      le_antisymm (not_lt.mp (by simpa [S] using (show j ∉ S by simp [hS, hj])))
        (hρ.eigenvalues_nonneg j)
    have hi₀ : lam i₀ = 1 := by
      have htr := hρ.sum_eigenvalues_eq_one
      rwa [Finset.sum_eq_single i₀ (fun j _ hj ↦ hother j hj) (by simp)] at htr
    exact isPureState_of_unique_eigenvalue hρ hi₀ hother

/-- Conjugating a pure state by a unitary matrix yields a pure state. -/
theorem IsPureState.unitary_conj [DecidableEq n] (hρ : ρ.IsPureState)
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : (U * ρ * Uᴴ).IsPureState := by
  rw [isPureState_iff_mul_self]; refine ⟨hρ.isDensityMatrix.unitary_conj hU, ?_⟩
  calc U * ρ * Uᴴ * (U * ρ * Uᴴ) = U * ρ * (Uᴴ * U) * ρ * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (ρ * ρ) * Uᴴ := by
        rw [unitary_conjTranspose_mul_self hU, mul_one]; simp only [Matrix.mul_assoc]
    _ = U * ρ * Uᴴ := by rw [hρ.mul_self]

/-- Non-vacuity witness on `Fin 2`: the rank-one basis projector $E_{00}$ is a pure state. -/
theorem isPureState_single_fin_two : (Matrix.single (0 : Fin 2) 0 (1 : ℂ)).IsPureState := by
  let ψ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  have hψ : star ψ ⬝ᵥ ψ = 1 := by simp [ψ, dotProduct]
  have heq : Matrix.single (0 : Fin 2) 0 (1 : ℂ) = Matrix.vecMulVec ψ (star ψ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ψ, vecMulVec_apply]
  exact heq ▸ isPureState_vecMulVec hψ

/-- Non-tautology witness on `Fin 2`: $\frac{1}{2} I_2$ is not pure. -/
theorem not_isPureState_maxMixed_fin_two :
    ¬ ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsPureState := fun h ↦ by
  have hsq := congrFun (congrFun h.mul_self 0) 0; simp [Complex.real_smul] at hsq
end PureState

/-! ### Entropy Invariance, Strict Positivity, and Block-Diagonal Mixtures -/

section EntropyInvariance

/-- The von Neumann entropy is invariant under isometric conjugation $V \rho V^{\mathrm{H}}$
for any isometry $V$ ($V^{\mathrm{H}} V = 1$). -/
theorem IsHermitian.vonNeumannEntropy_isometry_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ} (_hρ : ρ.IsHermitian)
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) :
    (V * ρ * Vᴴ).vonNeumannEntropy = ρ.vonNeumannEntropy :=
  vonNeumannEntropy_conj_of_conjTranspose_mul_self hV ρ

/-- The von Neumann entropy is invariant under unitary conjugation $U \rho U^{\mathrm{H}}$. -/
theorem IsHermitian.vonNeumannEntropy_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    (U * ρ * Uᴴ).vonNeumannEntropy = ρ.vonNeumannEntropy :=
  hρ.vonNeumannEntropy_isometry_conj (unitary_conjTranspose_mul_self hU)

/-- The quantum relative entropy is invariant under simultaneous isometric conjugation
$(V \rho V^{\mathrm{H}}, V \sigma V^{\mathrm{H}})$ for any isometry $V$ ($V^{\mathrm{H}} V = 1$). -/
theorem relativeEntropy_isometry_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) :
    Matrix.relativeEntropy (V * ρ * Vᴴ) (V * σ * Vᴴ) = Matrix.relativeEntropy ρ σ := by
  have hmulV_inj (w : n → ℂ) (hw : V *ᵥ w = 0) : w = 0 := by
    simpa [mulVec_mulVec, hV] using congrArg (Vᴴ *ᵥ ·) hw
  have hker_iff :
      LinearMap.ker (V * σ * Vᴴ).mulVecLin ≤ LinearMap.ker (V * ρ * Vᴴ).mulVecLin ↔
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    refine ⟨fun h w hw ↦ ?_, fun h x hx ↦ ?_⟩
    · have hVw : (V * σ * Vᴴ) *ᵥ (V *ᵥ w) = 0 := by
        rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hV, mul_one, ← mulVec_mulVec,
          show σ *ᵥ w = 0 from hw, mulVec_zero]
      have hρVw : (V * ρ * Vᴴ) *ᵥ (V *ᵥ w) = 0 := h hVw
      rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hV, mul_one, ← mulVec_mulVec] at hρVw
      exact hmulV_inj _ hρVw
    · have hσx : σ *ᵥ (Vᴴ *ᵥ x) = 0 :=
        hmulV_inj _ (by simpa [mulVec_mulVec, Matrix.mul_assoc] using hx)
      change (V * ρ * Vᴴ) *ᵥ x = 0
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, show ρ *ᵥ (Vᴴ *ᵥ x) = 0 from h hσx,
        mulVec_zero]
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [relativeEntropy_of_ker_le (hker_iff.mpr hker), relativeEntropy_of_ker_le hker,
      cfc_conj_of_conjTranspose_mul_self hV Real.log_zero ρ,
      cfc_conj_of_conjTranspose_mul_self hV Real.log_zero σ]
    have hprod : V * ρ * Vᴴ * (V * cfc Real.log ρ * Vᴴ - V * cfc Real.log σ * Vᴴ) =
        V * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Vᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      calc V * ρ * Vᴴ * (V * (cfc Real.log ρ - cfc Real.log σ) * Vᴴ)
          = V * ρ * (Vᴴ * V) * (cfc Real.log ρ - cfc Real.log σ) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Vᴴ := by
            rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, trace_mul_cycle, hV, one_mul]
  · rw [relativeEntropy_of_not_ker_le (mt hker_iff.mp hker), relativeEntropy_of_not_ker_le hker]

/-- The quantum relative entropy is invariant under simultaneous unitary conjugation. -/
theorem relativeEntropy_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Matrix.relativeEntropy (U * ρ * Uᴴ) (U * σ * Uᴴ) = Matrix.relativeEntropy ρ σ :=
  relativeEntropy_isometry_conj ρ σ (unitary_conjTranspose_mul_self hU)

/-- Distinct density matrices have strictly positive relative entropy. -/
theorem IsDensityMatrix.relativeEntropy_pos_of_ne {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hne : ρ ≠ σ) :
    0 < Matrix.relativeEntropy ρ σ :=
  lt_of_le_of_ne (hρ.relativeEntropy_nonneg hσ)
    (Ne.symm (mt (hρ.relativeEntropy_eq_zero_iff hσ).mp hne))

private lemma re_trace_mul_cfc_log_smul {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) {c : ℝ} (hc : 0 < c) :
    RCLike.re (ρ * cfc Real.log (c • σ)).trace =
      Real.log c * RCLike.re ρ.trace + RCLike.re (ρ * cfc Real.log σ).trace := by
  have hcomp : cfc Real.log (c • σ) = cfc (fun x ↦ Real.log (c * x)) σ := by
    simpa [smul_eq_mul] using
      (cfc_comp_smul c Real.log σ (σ.finite_real_spectrum.image _ |>.continuousOn _)
        hσ.isHermitian.isSelfAdjoint).symm
  have hfn : ∀ x ∈ spectrum ℝ σ,
      Real.log (c * x) = Real.log c * (if x = 0 then 0 else 1) + Real.log x := fun x _ ↦ by
    by_cases hx : x = 0 <;> simp [hx, Real.log_mul hc.ne']
  have hsplit : cfc (fun x ↦ Real.log (c * x)) σ =
      Real.log c • cfc (fun x : ℝ ↦ if x = 0 then 0 else 1) σ + cfc Real.log σ := by
    rw [cfc_congr hfn,
      cfc_add σ (fun x : ℝ ↦ Real.log c * if x = 0 then 0 else 1) Real.log
        (σ.finite_real_spectrum.continuousOn _) (σ.finite_real_spectrum.continuousOn _),
      cfc_const_mul (Real.log c) (fun x : ℝ ↦ if x = 0 then 0 else 1) σ
        (σ.finite_real_spectrum.continuousOn _)]
  rw [hcomp, hsplit, mul_add, trace_add, map_add, Matrix.mul_smul, trace_smul, RCLike.smul_re]
  congr 1; congr 1
  have htr : RCLike.re ρ.trace = ∑ i, ∑ j, hρ.isHermitian.eigenvalues i *
      ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    simpa only [cfc_const_one ℝ σ hσ.isHermitian.isSelfAdjoint, mul_one,
      cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint] using
      IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian (fun x ↦ x) (fun _ ↦ 1)
  rw [htr]; conv_lhs => rw [← cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint]
  rw [IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : ⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ = 0
  · simp [hij]
  · by_cases hb : hσ.isHermitian.eigenvalues j = 0
    · simp [hb, hρ.isHermitian.eigenvalues_eq_zero_of_inner_ne_zero hσ.isHermitian hker hij hb]
    · simp [hb]

private lemma cfc_blockDiag {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ A +
        Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ⊗ₖ B) =
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ cfc f A +
        Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ⊗ₖ cfc f B := by
  set V₀ := blockIso n 0; set V₁ := blockIso n 1
  have hV₀ : V₀ᴴ * V₀ = 1 := by simpa [V₀] using blockIso_conjTranspose_mul (n := n) 0 0
  have hV₁ : V₁ᴴ * V₁ = 1 := by simpa [V₁] using blockIso_conjTranspose_mul (n := n) 1 1
  have hV₀₁ : V₀ᴴ * V₁ = 0 := by simpa [V₀, V₁] using blockIso_conjTranspose_mul (n := n) 0 1
  have hV₁₀ : V₁ᴴ * V₀ = 0 := by simpa [V₀, V₁] using blockIso_conjTranspose_mul (n := n) 1 0
  have hVsum : V₀ * V₀ᴴ + V₁ * V₁ᴴ = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have h0 := blockIso_conj_eq (n := n) 0 (1 : Matrix n n ℂ)
    have h1 := blockIso_conj_eq (n := n) 1 (1 : Matrix n n ℂ)
    rw [Matrix.mul_one] at h0 h1
    change (V₀ * V₀ᴴ) (a, i) (b, j) + (V₁ * V₁ᴴ) (a, i) (b, j) = (1 : Matrix (Fin 2 × n) _ ℂ) _ _
    rw [show V₀ * V₀ᴴ = Matrix.single (0 : Fin 2) 0 1 ⊗ₖ (1 : Matrix n n ℂ) from h0,
      show V₁ * V₁ᴴ = Matrix.single (1 : Fin 2) 1 1 ⊗ₖ (1 : Matrix n n ℂ) from h1]
    simp only [kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, Prod.mk.injEq]
    fin_cases a <;> fin_cases b <;> simp
  rw [← blockIso_conj_eq 0 A, ← blockIso_conj_eq 1 B, ← blockIso_conj_eq 0 (cfc f A),
    ← blockIso_conj_eq 1 (cfc f B)]
  have hM : (V₀ * A * V₀ᴴ + V₁ * B * V₁ᴴ).IsHermitian :=
    ((isHermitian_conj_iff_of_conjTranspose_mul_self hV₀).mpr hA).add
      ((isHermitian_conj_iff_of_conjTranspose_mul_self hV₁).mpr hB)
  have h1 := hM.cfc_mul_eq_mul_cfc (V := V₀) hA
    (by simp only [Matrix.add_mul, Matrix.mul_assoc, hV₀, hV₁₀, Matrix.mul_one, Matrix.mul_zero,
      add_zero]) f
  have h2 := hM.cfc_mul_eq_mul_cfc (V := V₁) hB
    (by simp only [Matrix.add_mul, Matrix.mul_assoc, hV₀₁, hV₁, Matrix.mul_one, Matrix.mul_zero,
      zero_add]) f
  calc cfc f (V₀ * A * V₀ᴴ + V₁ * B * V₁ᴴ)
      = cfc f (V₀ * A * V₀ᴴ + V₁ * B * V₁ᴴ) * (V₀ * V₀ᴴ + V₁ * V₁ᴴ) := by rw [hVsum, Matrix.mul_one]
    _ = (cfc f (V₀ * A * V₀ᴴ + V₁ * B * V₁ᴴ) * V₀) * V₀ᴴ +
          (cfc f (V₀ * A * V₀ᴴ + V₁ * B * V₁ᴴ) * V₁) * V₁ᴴ := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = V₀ * cfc f A * V₀ᴴ + V₁ * cfc f B * V₁ᴴ := by rw [h1, h2]

/-- **Block-diagonal direct-sum formula for quantum relative entropy**: for density matrices
$\rho_1, \sigma_1, \rho_2, \sigma_2$ and $p \in [0, 1]$,
$D(p E_{00} \otimes \rho_1 + (1 - p) E_{11} \otimes \rho_2 \|
  p E_{00} \otimes \sigma_1 + (1 - p) E_{11} \otimes \sigma_2)
  = p D(\rho_1 \| \sigma_1) + (1 - p) D(\rho_2 \| \sigma_2)$. -/
theorem relativeEntropy_blockDiag_convexComb {n : Type*} [Fintype n] [DecidableEq n]
    {ρ₁ σ₁ ρ₂ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hσ₁ : σ₁.IsDensityMatrix)
    (hρ₂ : ρ₂.IsDensityMatrix) (hσ₂ : σ₂.IsDensityMatrix)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.relativeEntropy
      (p • Matrix.single (0 : Fin 2) 0 1 ⊗ₖ ρ₁ + (1 - p) • Matrix.single (1 : Fin 2) 1 1 ⊗ₖ ρ₂)
      (p • Matrix.single (0 : Fin 2) 0 1 ⊗ₖ σ₁ + (1 - p) • Matrix.single (1 : Fin 2) 1 1 ⊗ₖ σ₂) =
      (p : EReal) * Matrix.relativeEntropy ρ₁ σ₁ +
        ((1 - p : ℝ) : EReal) * Matrix.relativeEntropy ρ₂ σ₂ := by
  set V₀ := blockIso n 0; set V₁ := blockIso n 1
  have hV₀ : V₀ᴴ * V₀ = 1 := by simpa [V₀] using blockIso_conjTranspose_mul (n := n) 0 0
  have hV₁ : V₁ᴴ * V₁ = 1 := by simpa [V₁] using blockIso_conjTranspose_mul (n := n) 1 1
  rcases hp.1.eq_or_lt with rfl | hp0
  · simp only [zero_smul, zero_add, sub_zero, one_smul, EReal.coe_zero, zero_mul, EReal.coe_one,
      one_mul]
    rw [← blockIso_conj_eq 1 ρ₂, ← blockIso_conj_eq 1 σ₂]
    exact relativeEntropy_isometry_conj ρ₂ σ₂ hV₁
  rcases hp.2.eq_or_lt with rfl | hp1
  · simp only [one_smul, sub_self, zero_smul, add_zero, EReal.coe_one, one_mul, EReal.coe_zero,
      zero_mul]
    rw [← blockIso_conj_eq 0 ρ₁, ← blockIso_conj_eq 0 σ₁]
    exact relativeEntropy_isometry_conj ρ₁ σ₁ hV₀
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  set A₁ := p • ρ₁; set A₂ := (1 - p) • ρ₂; set B₁ := p • σ₁; set B₂ := (1 - p) • σ₂
  set E₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  set E₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  simp only [← kronecker_smul]
  change Matrix.relativeEntropy (E₀ ⊗ₖ A₁ + E₁ ⊗ₖ A₂) (E₀ ⊗ₖ B₁ + E₁ ⊗ₖ B₂) = _
  have hker_block (M₁ M₂ : Matrix n n ℂ) (x : Fin 2 × n → ℂ) :
      (E₀ ⊗ₖ M₁ + E₁ ⊗ₖ M₂) *ᵥ x = 0 ↔
        M₁ *ᵥ (fun j ↦ x (0, j)) = 0 ∧ M₂ *ᵥ (fun j ↦ x (1, j)) = 0 := by
    have h0 (i : n) : ((E₀ ⊗ₖ M₁ + E₁ ⊗ₖ M₂) *ᵥ x) (0, i) = (M₁ *ᵥ fun j ↦ x (0, j)) i := by
      simp [E₀, E₁, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.single_apply]
    have h1 (i : n) : ((E₀ ⊗ₖ M₁ + E₁ ⊗ₖ M₂) *ᵥ x) (1, i) = (M₂ *ᵥ fun j ↦ x (1, j)) i := by
      simp [E₀, E₁, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.single_apply]
    refine ⟨fun hx ↦ ⟨funext fun i ↦ (h0 i).symm.trans (congrFun hx (0, i)),
        funext fun i ↦ (h1 i).symm.trans (congrFun hx (1, i))⟩,
      fun ⟨hx0, hx1⟩ ↦ funext fun ⟨k, i⟩ ↦ ?_⟩
    fin_cases k
    · exact (h0 i).trans (congrFun hx0 i)
    · exact (h1 i).trans (congrFun hx1 i)
  have hsmul_ker {c : ℝ} (hc : c ≠ 0) (M : Matrix n n ℂ) (v : n → ℂ) :
      (c • M) *ᵥ v = 0 ↔ M *ᵥ v = 0 := by rw [smul_mulVec, smul_eq_zero, or_iff_right hc]
  have hker_iff :
      LinearMap.ker (E₀ ⊗ₖ B₁ + E₁ ⊗ₖ B₂).mulVecLin ≤
        LinearMap.ker (E₀ ⊗ₖ A₁ + E₁ ⊗ₖ A₂).mulVecLin ↔
        LinearMap.ker σ₁.mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin ∧
          LinearMap.ker σ₂.mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin := by
    refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩, fun ⟨h1, h2⟩ x hx ↦ ?_⟩
    · have hxB : (E₀ ⊗ₖ B₁ + E₁ ⊗ₖ B₂) *ᵥ (fun q : Fin 2 × n ↦ if q.1 = 0 then v q.2 else 0) = 0 :=
        (hker_block B₁ B₂ _).mpr ⟨by simpa [B₁, hsmul_ker hp0.ne'] using hv,
          by change B₂ *ᵥ 0 = 0; simp⟩
      simpa [A₁, hsmul_ker hp0.ne'] using ((hker_block A₁ A₂ _).mp (h hxB)).1
    · have hxB : (E₀ ⊗ₖ B₁ + E₁ ⊗ₖ B₂) *ᵥ (fun q : Fin 2 × n ↦ if q.1 = 1 then v q.2 else 0) = 0 :=
        (hker_block B₁ B₂ _).mpr ⟨by change B₁ *ᵥ 0 = 0; simp,
          by simpa [B₂, hsmul_ker hq0.ne'] using hv⟩
      simpa [A₂, hsmul_ker hq0.ne'] using ((hker_block A₁ A₂ _).mp (h hxB)).2
    · obtain ⟨hx1, hx2⟩ := (hker_block B₁ B₂ x).mp hx
      exact (hker_block A₁ A₂ x).mpr
        ⟨(hsmul_ker hp0.ne' _ _).mpr (h1 ((hsmul_ker hp0.ne' _ _).mp hx1)),
         (hsmul_ker hq0.ne' _ _).mpr (h2 ((hsmul_ker hq0.ne' _ _).mp hx2))⟩
  by_cases hker : LinearMap.ker σ₁.mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin ∧
      LinearMap.ker σ₂.mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin
  · rw [relativeEntropy_of_ker_le (hker_iff.mpr hker), relativeEntropy_of_ker_le hker.1,
      relativeEntropy_of_ker_le hker.2,
      cfc_blockDiag (hρ₁.posSemidef.smul hp0.le).isHermitian
        (hρ₂.posSemidef.smul hq0.le).isHermitian,
      cfc_blockDiag (hσ₁.posSemidef.smul hp0.le).isHermitian
        (hσ₂.posSemidef.smul hq0.le).isHermitian]
    have hdiff : (E₀ ⊗ₖ cfc Real.log A₁ + E₁ ⊗ₖ cfc Real.log A₂) -
        (E₀ ⊗ₖ cfc Real.log B₁ + E₁ ⊗ₖ cfc Real.log B₂) =
        E₀ ⊗ₖ (cfc Real.log A₁ - cfc Real.log B₁) + E₁ ⊗ₖ (cfc Real.log A₂ - cfc Real.log B₂) := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [E₀, E₁]; ring
    have hbmul (X₁ X₂ Y₁ Y₂ : Matrix n n ℂ) :
        (E₀ ⊗ₖ X₁ + E₁ ⊗ₖ X₂) * (E₀ ⊗ₖ Y₁ + E₁ ⊗ₖ Y₂) = E₀ ⊗ₖ (X₁ * Y₁) + E₁ ⊗ₖ (X₂ * Y₂) := by
      simp only [E₀, E₁, add_mul, mul_add, ← mul_kronecker_mul, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0),
        mul_one, zero_kronecker, add_zero, zero_add]
    change ((RCLike.re ((E₀ ⊗ₖ A₁ + E₁ ⊗ₖ A₂) *
      ((E₀ ⊗ₖ cfc Real.log A₁ + E₁ ⊗ₖ cfc Real.log A₂) -
        (E₀ ⊗ₖ cfc Real.log B₁ + E₁ ⊗ₖ cfc Real.log B₂))).trace : ℝ) : EReal) = _
    rw [hdiff, hbmul, trace_add, trace_kronecker, trace_kronecker, trace_single_one,
      trace_single_one, one_apply_eq, one_apply_eq, one_mul, one_mul, map_add]
    have hscale {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
        (hk : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) {c : ℝ} (hc : 0 < c) :
        RCLike.re ((c • ρ) * (cfc Real.log (c • ρ) - cfc Real.log (c • σ))).trace =
          c * RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
      simp only [Matrix.smul_mul, trace_smul, RCLike.smul_re, mul_sub, trace_sub, map_sub]
      rw [re_trace_mul_cfc_log_smul hρ hρ le_rfl hc, re_trace_mul_cfc_log_smul hρ hσ hk hc]; ring
    rw [hscale hρ₁.posSemidef hσ₁.posSemidef hker.1 hp0,
      hscale hρ₂.posSemidef hσ₂.posSemidef hker.2 hq0]; norm_cast
  · rw [relativeEntropy_of_not_ker_le (mt hker_iff.mp hker)]
    have hnn₁ :=
      hρ₁.posSemidef.relativeEntropy_nonneg hσ₁.posSemidef (hρ₁.trace.trans hσ₁.trace.symm)
    have hnn₂ :=
      hρ₂.posSemidef.relativeEntropy_nonneg hσ₂.posSemidef (hρ₂.trace.trans hσ₂.trace.symm)
    rcases not_and_or.mp hker with h1 | h2
    · rw [relativeEntropy_of_not_ker_le h1, EReal.coe_mul_top_of_pos hp0,
        EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
          (mul_nonneg (EReal.coe_nonneg.mpr hq0.le) hnn₂)))]
    · rw [relativeEntropy_of_not_ker_le h2, EReal.coe_mul_top_of_pos hq0,
        EReal.add_top_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
          (mul_nonneg (EReal.coe_nonneg.mpr hp0.le) hnn₁)))]
end EntropyInvariance
end Matrix

/-! ### Quantum Channels and Completely Positive Trace-Preserving Maps -/

namespace InformationTheory

section Choi
variable {m n : Type*}

/-- The Choi matrix $C_\Phi \in M_{m \times n}(\mathbb{C})$ of a linear map
$\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$, with entries
$(C_\Phi)_{(i, \alpha), (j, \beta)} = \Phi(E_{ij})_{\alpha \beta}$. -/
def choiMatrix [DecidableEq m] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2

theorem choiMatrix_def [DecidableEq m] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix Φ = Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by rfl

@[simp, grind =] theorem choiMatrix_apply [DecidableEq m] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (p q : m × n) : choiMatrix Φ p q = Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by rfl

@[simp] theorem choiMatrix_zero [DecidableEq m] :
    choiMatrix (0 : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) = 0 := by ext; simp

@[simp] theorem choiMatrix_add [DecidableEq m] (Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (Φ + Ψ) = choiMatrix Φ + choiMatrix Ψ := by ext; simp

@[simp] theorem choiMatrix_sub [DecidableEq m] (Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (Φ - Ψ) = choiMatrix Φ - choiMatrix Ψ := by ext; simp

@[simp] theorem choiMatrix_smul {R : Type*} [Monoid R] [DistribMulAction R ℂ] [SMulCommClass ℂ R ℂ]
    [DecidableEq m] (c : R) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (c • Φ) = c • choiMatrix Φ := by ext; simp

/-- Bridge between positive semidefiniteness of `InformationTheory.choiMatrix Φ` and C⋆-order
positivity of `CStarMatrix.choiMatrix`. -/
theorem choiMatrix_posSemidef_iff_cstarChoi_nonneg [Fintype m] [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    (choiMatrix Φ).PosSemidef ↔
      0 ≤ CStarMatrix.choiMatrix
        ((CStarMatrix.ofMatrixₗ (R := ℂ)).toLinearMap.comp
          (Φ.comp (CStarMatrix.ofMatrixₗ (R := ℂ)).symm.toLinearMap)) := by
  let Φ' : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
    (CStarMatrix.ofMatrixₗ (R := ℂ)).toLinearMap.comp
      (Φ.comp (CStarMatrix.ofMatrixₗ (R := ℂ)).symm.toLinearMap)
  have hflat : CStarMatrix.ofMatrix (choiMatrix Φ) =
      CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ') := by ext; rfl
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, ← hflat,
    CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]

/-- A linear map $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is *completely positive* if its Choi
matrix is positive semidefinite. -/
def IsCompletelyPositive [DecidableEq m] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  (choiMatrix Φ).PosSemidef

@[simp, grind =] theorem isCompletelyPositive_iff [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : IsCompletelyPositive Φ ↔ (choiMatrix Φ).PosSemidef :=
  Iff.rfl

private lemma kraus_single_apply [Fintype m] [DecidableEq m] (K : Matrix n m ℂ) (i j : m)
    (α β : n) : (K * Matrix.single i j (1 : ℂ) * Kᴴ) α β = K α i * star (K β j) := by
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single j (fun c _ hcj ↦ by
      rw [Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hcj], zero_mul]) (by simp),
    Finset.sum_eq_single i (fun r _ hri ↦ by simp [Ne.symm hri]) (by simp)]; simp

/-- Any finite Kraus sum $X \mapsto \sum_s K_s X K_s^{\mathrm{H}}$ is completely positive. -/
theorem isCompletelyPositive_of_kraus {ι : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Finite n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} {K : ι → Matrix n m ℂ}
    (hΦ : ∀ X, Φ X = ∑ s, K s * X * (K s)ᴴ) : IsCompletelyPositive Φ := by
  rw [isCompletelyPositive_iff]
  have hchoi : choiMatrix Φ =
      ∑ s : ι, Matrix.vecMulVec (fun p : m × n ↦ K s p.2 p.1)
        (star fun p : m × n ↦ K s p.2 p.1) := by
    ext ⟨i, α⟩ ⟨j, β⟩; rw [choiMatrix_apply, hΦ, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun s _ ↦ kraus_single_apply (K s) i j α β
  rw [hchoi]
  exact Matrix.posSemidef_sum Finset.univ fun _ _ ↦ Matrix.posSemidef_vecMulVec_self_star _

/-- **Kraus Representation Theorem**: $\Phi$ is completely positive iff it admits a finite Kraus
sum representation $\Phi(X) = \sum_s K_s X K_s^{\mathrm{H}}$. -/
theorem isCompletelyPositive_iff_exists_kraus [Fintype m] [DecidableEq m] [Finite n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCompletelyPositive Φ ↔
      ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix n m ℂ),
        ∀ X, Φ X = ∑ s, K s * X * (K s)ᴴ := by
  have := Fintype.ofFinite n
  refine ⟨fun hΦ ↦ ?_, fun ⟨ι, _, K, hK⟩ ↦ isCompletelyPositive_of_kraus hK⟩
  rw [isCompletelyPositive_iff, choiMatrix_posSemidef_iff_cstarChoi_nonneg,
    CStarMatrix.choiMatrix_nonneg_iff_exists_kraus] at hΦ
  obtain ⟨K₀, hK₀⟩ := hΦ; let e := (Fintype.equivFin (m × n)).symm
  refine ⟨Fin (Fintype.card (m × n)), inferInstance,
    fun s ↦ (CStarMatrix.ofMatrix.symm (K₀ (e s)))ᴴ, fun X ↦ ?_⟩
  have hX := congrArg CStarMatrix.ofMatrix.symm (hK₀ (CStarMatrix.ofMatrix X))
  change Φ X = _ at hX; rw [hX]; ext α β
  rw [Matrix.sum_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply]
  refine (Fintype.sum_equiv e (fun s ↦ (((CStarMatrix.ofMatrix.symm (K₀ (e s)))ᴴ * X *
    ((CStarMatrix.ofMatrix.symm (K₀ (e s)))ᴴ)ᴴ) α β))
    (fun r ↦ ((K₀ r).conjTranspose * CStarMatrix.ofMatrix X * K₀ r) α β) fun s ↦ ?_).symm
  rw [Matrix.conjTranspose_conjTranspose]; rfl

/-- Completely positive maps preserve positive semidefiniteness. -/
theorem IsCompletelyPositive.map_posSemidef [Finite m] [DecidableEq m] [Finite n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCompletelyPositive Φ)
    {X : Matrix m m ℂ} (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  have := Fintype.ofFinite m
  obtain ⟨ι, _, K, hK⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
  rw [hK X]; exact Matrix.posSemidef_sum Finset.univ fun s _ ↦ hX.mul_mul_conjTranspose_same (K s)

/-- Completely positive maps commute with conjugate transposition. -/
theorem IsCompletelyPositive.map_conjTranspose [Finite m] [DecidableEq m] [Finite n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCompletelyPositive Φ) (X : Matrix m m ℂ) :
    Φ Xᴴ = (Φ X)ᴴ := by
  have := Fintype.ofFinite m
  obtain ⟨ι, _, K, hK⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
  rw [hK Xᴴ, hK X, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]

/-- Completely positive maps preserve Hermitian matrices. -/
theorem IsCompletelyPositive.map_isHermitian [Finite m] [DecidableEq m] [Finite n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCompletelyPositive Φ)
    {X : Matrix m m ℂ} (hX : X.IsHermitian) : (Φ X).IsHermitian := by
  rw [Matrix.IsHermitian, ← hΦ.map_conjTranspose, hX.eq]

/-- Completely positive maps preserve kernel inclusion on positive semidefinite matrices. -/
theorem IsCompletelyPositive.ker_le_map [Fintype m] [DecidableEq m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCompletelyPositive Φ)
    {ρ σ : Matrix m m ℂ} (_hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker (Φ σ).mulVecLin ≤ LinearMap.ker (Φ ρ).mulVecLin := by
  obtain ⟨ι, _, K, hK⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
  intro v hv
  have hquad : ∑ s : ι, star ((K s)ᴴ *ᵥ v) ⬝ᵥ σ *ᵥ ((K s)ᴴ *ᵥ v) = 0 := by
    have hq0 : star v ⬝ᵥ (Φ σ) *ᵥ v = 0 := by rw [show (Φ σ) *ᵥ v = 0 from hv, dotProduct_zero]
    rw [hK σ, Matrix.sum_mulVec, dotProduct_sum] at hq0; rw [← hq0]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hterm (s : ι) : σ *ᵥ ((K s)ᴴ *ᵥ v) = 0 :=
    hσ.dotProduct_mulVec_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun t _ ↦ hσ.dotProduct_mulVec_nonneg ((K t)ᴴ *ᵥ v))).mp hquad s (Finset.mem_univ s))
  change (Φ ρ) *ᵥ v = 0; rw [hK ρ, Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun s _ ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show ρ *ᵥ ((K s)ᴴ *ᵥ v) = 0 from hker (hterm s), Matrix.mulVec_zero]

/-- Composition of completely positive maps is completely positive. -/
theorem IsCompletelyPositive.comp {k : Type*} [Finite m] [DecidableEq m]
    [Finite n] [DecidableEq n] [Finite k]
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ} {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ : IsCompletelyPositive Ψ) (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (Ψ.comp Φ) := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  obtain ⟨ι₁, _, K, hK⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
  obtain ⟨ι₂, _, L, hL⟩ := (isCompletelyPositive_iff_exists_kraus Ψ).mp hΨ
  refine isCompletelyPositive_of_kraus (K := fun p : ι₂ × ι₁ ↦ L p.1 * K p.2) fun X ↦ ?_
  rw [LinearMap.comp_apply, hK X, map_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hL]
  exact Finset.sum_congr rfl fun t _ ↦ by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Sum of two completely positive maps is completely positive. -/
theorem IsCompletelyPositive.add [DecidableEq m] {Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ + Ψ) := by
  rw [isCompletelyPositive_iff, choiMatrix_add]; exact Matrix.PosSemidef.add hΦ hΨ

/-- Nonnegative real scalar multiples of a completely positive map are completely positive. -/
theorem IsCompletelyPositive.smul [DecidableEq m] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCompletelyPositive Φ) {c : ℝ} (hc : 0 ≤ c) : IsCompletelyPositive (c • Φ) := by
  rw [isCompletelyPositive_iff, choiMatrix_smul]; exact Matrix.PosSemidef.smul hΦ hc

/-- The linear map amplification $\mathrm{id}_v \otimes \Phi$ acting blockwise. -/
def tensorIdLinearMap (v : Type*) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (v × m) (v × m) ℂ →ₗ[ℂ] Matrix (v × n) (v × n) ℂ where
  toFun X := Matrix.of fun p q ↦ Φ (Matrix.of fun i j ↦ X (p.1, i) (q.1, j)) p.2 q.2
  map_add' X Y := by
    ext p q
    have hsub : (Matrix.of fun i j ↦ (X + Y) (p.1, i) (q.1, j)) =
        (Matrix.of fun i j ↦ X (p.1, i) (q.1, j)) + (Matrix.of fun i j ↦ Y (p.1, i) (q.1, j)) := rfl
    change Φ _ p.2 q.2 = _; rw [hsub, map_add]; rfl
  map_smul' c X := by
    ext p q
    have hsub : (Matrix.of fun i j ↦ (c • X) (p.1, i) (q.1, j)) =
        c • (Matrix.of fun i j ↦ X (p.1, i) (q.1, j)) := rfl
    change Φ _ p.2 q.2 = _; rw [hsub, map_smul]; rfl

theorem tensorIdLinearMap_def (v : Type*) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    ⇑(tensorIdLinearMap v Φ) =
      fun X ↦ Matrix.of fun p q ↦ Φ (Matrix.of fun i j ↦ X (p.1, i) (q.1, j)) p.2 q.2 := by rfl

@[simp, grind =] theorem tensorIdLinearMap_apply (v : Type*) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (v × m) (v × m) ℂ) (p q : v × n) :
    tensorIdLinearMap v Φ X p q = Φ (Matrix.of fun i j ↦ X (p.1, i) (q.1, j)) p.2 q.2 := by rfl

/-- Tensoring a completely positive map with $\mathrm{id}_v$ preserves complete positivity. -/
theorem IsCompletelyPositive.tensorId [Finite m] [DecidableEq m] [Finite n]
    (v : Type*) [Finite v] [DecidableEq v]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (tensorIdLinearMap v Φ) := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite v
  obtain ⟨ι, _, K, hK⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
  refine isCompletelyPositive_of_kraus (K := fun s : ι ↦ (1 : Matrix v v ℂ) ⊗ₖ K s) fun X ↦ ?_
  ext ⟨a, α⟩ ⟨b, β⟩; rw [tensorIdLinearMap_apply, hK, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply]; symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b
    (fun _ _ hdb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hdb]) (by simp)]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [↓reduceIte, one_mul]; congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a
    (fun _ _ hca ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hca]) (by simp)]; simp

/-- A linear map $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is *trace-preserving* if
$\mathrm{Tr}(\Phi(X)) = \mathrm{Tr}(X)$ for all $X$. -/
def IsTracePreserving [Fintype m] [Fintype n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ X, (Φ X).trace = X.trace

@[simp, grind =] theorem isTracePreserving_iff [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : IsTracePreserving Φ ↔ ∀ X, (Φ X).trace = X.trace :=
  Iff.rfl

private lemma matrix_eq_sum_single [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    X = ∑ i : m, ∑ j : m, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a (fun _ _ hia ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hia]) (by simp),
    Finset.sum_eq_single b (fun _ _ hjb ↦ by simp [hjb]) (by simp)]; simp

/-- A linear map $\Phi$ is trace-preserving iff $\mathrm{Tr}_2(C_\Phi) = 1$. -/
theorem isTracePreserving_iff_partialTraceRight_choiMatrix [Fintype m] [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsTracePreserving Φ ↔ (choiMatrix Φ).partialTraceRight = 1 := by
  refine ⟨fun htp ↦ by
    ext i j; rw [Matrix.partialTraceRight_apply, ← Matrix.trace_single_one i j,
      ← htp (Matrix.single i j 1), Matrix.trace]; rfl, fun hpt X ↦ ?_⟩
  conv_lhs => rw [matrix_eq_sum_single X]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.trace_sum, Matrix.trace_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; have hij := congrFun (congrFun hpt i) j
  rw [Matrix.partialTraceRight_apply] at hij; exact hij.trans (Matrix.trace_single_one i j).symm

/-- A Kraus sum $\Phi(X) = \sum_s K_s X K_s^{\mathrm{H}}$ is trace-preserving iff
$\sum_s K_s^{\mathrm{H}} K_s = 1$. -/
theorem isTracePreserving_kraus_iff {ι : Type*} [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} {K : ι → Matrix n m ℂ}
    (hΦ : ∀ X, Φ X = ∑ s, K s * X * (K s)ᴴ) :
    IsTracePreserving Φ ↔ ∑ s, (K s)ᴴ * K s = 1 := by
  have htr (X : Matrix m m ℂ) : (Φ X).trace = ((∑ s, (K s)ᴴ * K s) * X).trace := by
    rw [hΦ X, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Matrix.trace_mul_cycle (K s) X (K s)ᴴ
  refine ⟨fun htp ↦ ?_, fun hsum X ↦ by rw [htr X, hsum, one_mul]⟩
  ext i j; have hX := htp (Matrix.single j i 1); rw [htr] at hX
  have hlhs : ((∑ s, (K s)ᴴ * K s) * Matrix.single j i (1 : ℂ)).trace =
      (∑ s, (K s)ᴴ * K s) i j := by
    rw [Matrix.trace, Finset.sum_eq_single i (fun _ _ hri ↦ by
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hri]) (by simp)]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j (fun _ _ hrj ↦ by simp [Ne.symm hrj]) (by simp)]; simp
  have hrhs : (Matrix.single j i (1 : ℂ)).trace = (1 : Matrix m m ℂ) i j := by
    rw [Matrix.trace_single_one, Matrix.one_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  rw [← hlhs, hX, hrhs]
end Choi

/-! #### Bundled Quantum Channels and Canonical Constructions -/

/-- A finite-dimensional *quantum channel* $M_m(\mathbb{C}) \to M_n(\mathbb{C})$: a completely
positive trace-preserving complex-linear map. -/
structure QuantumChannel (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] where
  /-- The underlying complex-linear map on matrices. -/
  toLinearMap : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ
  /-- Complete positivity of the channel. -/
  isCompletelyPositive' : IsCompletelyPositive toLinearMap
  /-- Trace preservation of the channel. -/
  isTracePreserving' : IsTracePreserving toLinearMap

namespace QuantumChannel

section Basic
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Function-like coercion for quantum channels. -/
instance instFunLike : FunLike (QuantumChannel m n) (Matrix m m ℂ) (Matrix n n ℂ) where
  coe N := N.toLinearMap
  coe_injective N M h := by cases N; cases M; congr 1; exact LinearMap.ext (congrFun h)

/-- Two quantum channels are equal if they agree on all matrices. -/
@[ext] theorem ext {N M : QuantumChannel m n} (h : ∀ X, N X = M X) : N = M := DFunLike.ext N M h

@[simp, grind =] theorem toLinearMap_apply (N : QuantumChannel m n) (X : Matrix m m ℂ) :
    N.toLinearMap X = N X := rfl

/-- Every quantum channel is completely positive. -/
theorem isCompletelyPositive (N : QuantumChannel m n) : IsCompletelyPositive N.toLinearMap :=
  N.isCompletelyPositive'

/-- Every quantum channel is trace-preserving. -/
theorem isTracePreserving (N : QuantumChannel m n) : IsTracePreserving N.toLinearMap :=
  N.isTracePreserving'

@[simp] theorem map_add (N : QuantumChannel m n) (X Y : Matrix m m ℂ) : N (X + Y) = N X + N Y :=
  N.toLinearMap.map_add X Y

@[simp] theorem map_smul (N : QuantumChannel m n) (c : ℂ) (X : Matrix m m ℂ) :
    N (c • X) = c • N X := N.toLinearMap.map_smul c X

@[simp] theorem map_smul_real (N : QuantumChannel m n) (r : ℝ) (X : Matrix m m ℂ) :
    N (r • X) = r • N X := N.toLinearMap.map_smul_of_tower r X

@[simp] theorem map_zero (N : QuantumChannel m n) : N 0 = 0 := N.toLinearMap.map_zero

@[simp] theorem map_sub (N : QuantumChannel m n) (X Y : Matrix m m ℂ) : N (X - Y) = N X - N Y :=
  N.toLinearMap.map_sub X Y

@[simp] theorem map_conjTranspose (N : QuantumChannel m n) (X : Matrix m m ℂ) : N Xᴴ = (N X)ᴴ :=
  N.isCompletelyPositive'.map_conjTranspose X

/-- Quantum channels preserve Hermitian matrices. -/
theorem map_isHermitian (N : QuantumChannel m n) {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    (N X).IsHermitian := N.isCompletelyPositive'.map_isHermitian hX

/-- Quantum channels preserve positive semidefiniteness. -/
theorem map_posSemidef (N : QuantumChannel m n) {X : Matrix m m ℂ} (hX : X.PosSemidef) :
    (N X).PosSemidef := N.isCompletelyPositive'.map_posSemidef hX

@[simp] theorem map_trace (N : QuantumChannel m n) (X : Matrix m m ℂ) : (N X).trace = X.trace :=
  N.isTracePreserving' X

/-- Quantum channels map density matrices to density matrices. -/
theorem map_isDensityMatrix (N : QuantumChannel m n) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    (N ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨N.map_posSemidef hρ.posSemidef, by rw [N.map_trace, hρ.trace]⟩

/-- Quantum channels are monotone for the Loewner order. -/
theorem map_le_map (N : QuantumChannel m n) {X Y : Matrix m m ℂ} (h : X ≤ Y) : N X ≤ N Y := by
  rw [Matrix.le_iff, ← N.map_sub]; exact N.map_posSemidef (Matrix.le_iff.mp h)

/-- Quantum channels preserve kernel inclusion on positive semidefinite matrices. -/
theorem ker_le_map (N : QuantumChannel m n) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker (N σ).mulVecLin ≤ LinearMap.ker (N ρ).mulVecLin :=
  N.isCompletelyPositive'.ker_le_map hρ hσ hker
end Basic

section IdChannel
/-- The identity quantum channel on $M_m(\mathbb{C})$. -/
def id (m : Type*) [Fintype m] [DecidableEq m] : QuantumChannel m m where
  toLinearMap := LinearMap.id
  isCompletelyPositive' :=
    isCompletelyPositive_of_kraus (K := fun _ : Unit ↦ (1 : Matrix m m ℂ)) fun X ↦ by simp
  isTracePreserving' _ := rfl

theorem id_def (m : Type*) [Fintype m] [DecidableEq m] :
    (QuantumChannel.id m).toLinearMap = LinearMap.id := by rfl

@[simp, grind =] theorem id_apply {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    QuantumChannel.id m X = X := by rfl
end IdChannel

section Constructions
variable {m n k : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k]

/-- Sequential composition $N \circ M$ of quantum channels. -/
def comp (N : QuantumChannel n k) (M : QuantumChannel m n) : QuantumChannel m k where
  toLinearMap := N.toLinearMap.comp M.toLinearMap
  isCompletelyPositive' := N.isCompletelyPositive'.comp M.isCompletelyPositive'
  isTracePreserving' X := by rw [LinearMap.comp_apply, N.isTracePreserving', M.isTracePreserving']

theorem comp_def (N : QuantumChannel n k) (M : QuantumChannel m n) :
    (N.comp M).toLinearMap = N.toLinearMap.comp M.toLinearMap := by rfl

@[simp, grind =] theorem comp_apply (N : QuantumChannel n k) (M : QuantumChannel m n)
    (X : Matrix m m ℂ) : (N.comp M) X = N (M X) := by rfl

/-- Quantum channel from Kraus operators satisfying $\sum_s K_s^{\mathrm{H}} K_s = 1$. -/
def ofKraus {ι : Type*} [Fintype ι] (K : ι → Matrix n m ℂ) (hK : ∑ s, (K s)ᴴ * K s = 1) :
    QuantumChannel m n where
  toLinearMap :=
    { toFun := fun X ↦ ∑ s, K s * X * (K s)ᴴ
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum] }
  isCompletelyPositive' := isCompletelyPositive_of_kraus fun _ ↦ rfl
  isTracePreserving' := (isTracePreserving_kraus_iff fun _ ↦ rfl).mpr hK

theorem ofKraus_def {ι : Type*} [Fintype ι] (K : ι → Matrix n m ℂ)
    (hK : ∑ s, (K s)ᴴ * K s = 1) : ⇑(ofKraus K hK) = fun X ↦ ∑ s, K s * X * (K s)ᴴ := by rfl

@[simp, grind =] theorem ofKraus_apply {ι : Type*} [Fintype ι] (K : ι → Matrix n m ℂ)
    (hK : ∑ s, (K s)ᴴ * K s = 1) (X : Matrix m m ℂ) :
    ofKraus K hK X = ∑ s, K s * X * (K s)ᴴ := by rfl

/-- Isometric channel $X \mapsto V X V^{\mathrm{H}}$ for an isometry $V$ ($V^{\mathrm{H}}V = 1$). -/
def ofIsometry (V : Matrix n m ℂ) (hV : Vᴴ * V = 1) : QuantumChannel m n where
  toLinearMap :=
    { toFun := fun X ↦ V * X * Vᴴ
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  isCompletelyPositive' := isCompletelyPositive_of_kraus (K := fun _ : Unit ↦ V) fun _ ↦ by simp
  isTracePreserving' X := by
    change (V * X * Vᴴ).trace = X.trace; rw [Matrix.trace_mul_cycle, hV, one_mul]

theorem ofIsometry_def (V : Matrix n m ℂ) (hV : Vᴴ * V = 1) :
    ⇑(ofIsometry V hV) = fun X ↦ V * X * Vᴴ := by rfl

@[simp, grind =] theorem ofIsometry_apply (V : Matrix n m ℂ) (hV : Vᴴ * V = 1) (X : Matrix m m ℂ) :
    ofIsometry V hV X = V * X * Vᴴ := by rfl

/-- Unitary channel $X \mapsto U X U^{\mathrm{H}}$ induced by $U \in U(m)$. -/
def ofUnitary (U : Matrix.unitaryGroup m ℂ) : QuantumChannel m m :=
  ofIsometry (U : Matrix m m ℂ)
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property)

theorem ofUnitary_def (U : Matrix.unitaryGroup m ℂ) :
    ofUnitary U = ofIsometry (U : Matrix m m ℂ)
      (by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp U.property) := by
  rfl

@[simp, grind =] theorem ofUnitary_apply (U : Matrix.unitaryGroup m ℂ) (X : Matrix m m ℂ) :
    ofUnitary U X = (U : Matrix m m ℂ) * X * (U : Matrix m m ℂ)ᴴ := by rfl

/-- Replacer channel $X \mapsto \mathrm{Tr}(X)\,\sigma$ for a density matrix $\sigma$. -/
def replacer (σ : Matrix n n ℂ) (hσ : σ.IsDensityMatrix) : QuantumChannel m n where
  toLinearMap :=
    { toFun := fun X ↦ X.trace • σ
      map_add' := fun _ _ ↦ by rw [Matrix.trace_add, add_smul]
      map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul, smul_smul] }
  isCompletelyPositive' := by
    rw [isCompletelyPositive_iff]
    have hchoi : choiMatrix
        { toFun := fun X : Matrix m m ℂ ↦ X.trace • σ
          map_add' := fun _ _ ↦ by rw [Matrix.trace_add, add_smul]
          map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul, smul_smul] } =
        (1 : Matrix m m ℂ) ⊗ₖ σ := by
      ext ⟨i, α⟩ ⟨j, β⟩
      simp only [choiMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul,
        Matrix.kroneckerMap_apply]
      rw [Matrix.trace_single_one]
    rw [hchoi]; exact Matrix.PosSemidef.one.kronecker hσ.posSemidef
  isTracePreserving' X := by
    change (X.trace • σ).trace = X.trace; rw [Matrix.trace_smul, hσ.trace, smul_eq_mul, mul_one]

theorem replacer_def (σ : Matrix n n ℂ) (hσ : σ.IsDensityMatrix) :
    ⇑(replacer (m := m) σ hσ) = fun X ↦ X.trace • σ := by rfl

@[simp, grind =] theorem replacer_apply (σ : Matrix n n ℂ) (hσ : σ.IsDensityMatrix)
    (X : Matrix m m ℂ) : replacer σ hσ X = X.trace • σ := by rfl

/-- Convex combination $p \mathcal{N} + (1 - p) \mathcal{M}$ of two quantum channels. -/
def convexComb (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (N M : QuantumChannel m n) :
    QuantumChannel m n where
  toLinearMap := p • N.toLinearMap + (1 - p) • M.toLinearMap
  isCompletelyPositive' :=
    (N.isCompletelyPositive'.smul hp.1).add (M.isCompletelyPositive'.smul (sub_nonneg.mpr hp.2))
  isTracePreserving' X := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, toLinearMap_apply, Matrix.trace_add,
      Matrix.trace_smul, N.map_trace, M.map_trace, Complex.real_smul]; push_cast; ring

theorem convexComb_def (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (N M : QuantumChannel m n) :
    (convexComb p hp N M).toLinearMap = p • N.toLinearMap + (1 - p) • M.toLinearMap := by rfl

@[simp, grind =] theorem convexComb_apply (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (N M : QuantumChannel m n) (X : Matrix m m ℂ) :
    convexComb p hp N M X = p • N X + (1 - p) • M X := by rfl

/-- Stabilized channel $\mathrm{id}_v \otimes \mathcal{N}$ on $M_{v \times m}(\mathbb{C})$. -/
def tensorId (v : Type*) [Fintype v] [DecidableEq v] (N : QuantumChannel m n) :
    QuantumChannel (v × m) (v × n) where
  toLinearMap := tensorIdLinearMap v N.toLinearMap
  isCompletelyPositive' := N.isCompletelyPositive'.tensorId v
  isTracePreserving' X := by
    change (tensorIdLinearMap v N.toLinearMap X).trace = X.trace
    rw [Matrix.trace, Fintype.sum_prod_type]
    have hsum (a : v) : ∑ α : n, tensorIdLinearMap v N.toLinearMap X (a, α) (a, α) =
        ∑ i : m, X (a, i) (a, i) := by
      simpa [Matrix.trace, tensorIdLinearMap_apply] using
        N.map_trace (Matrix.of fun i j ↦ X (a, i) (a, j))
    simp only [Matrix.diag_apply]; simp_rw [hsum]; rw [Matrix.trace, Fintype.sum_prod_type]; rfl

theorem tensorId_def (v : Type*) [Fintype v] [DecidableEq v] (N : QuantumChannel m n) :
    (tensorId v N).toLinearMap = tensorIdLinearMap v N.toLinearMap := by rfl

@[simp, grind =] theorem tensorId_apply (v : Type*) [Fintype v] [DecidableEq v]
    (N : QuantumChannel m n) (X : Matrix (v × m) (v × m) ℂ) :
    tensorId v N X =
      Matrix.of fun p q ↦ N (Matrix.of fun i j ↦ X (p.1, i) (q.1, j)) p.2 q.2 := by rfl

theorem tensorId_kronecker (v : Type*) [Fintype v] [DecidableEq v] (N : QuantumChannel m n)
    (A : Matrix v v ℂ) (B : Matrix m m ℂ) : tensorId v N (A ⊗ₖ B) = A ⊗ₖ N B := by
  ext ⟨a, α⟩ ⟨b, β⟩
  have hsub : (Matrix.of fun i j ↦ A a b * B i j) = A a b • B := by ext i j; rfl
  simp [hsub]

/-- Flagged convex mixture channel
$X \mapsto p E_{00} \otimes \mathcal{N}(X) + (1 - p) E_{11} \otimes \mathcal{M}(X)$. -/
def flaggedMixture (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (N M : QuantumChannel m n) :
    QuantumChannel m (Fin 2 × n) where
  toLinearMap :=
    { toFun := fun X ↦
        p • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ N X +
          (1 - p) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ⊗ₖ M X
      map_add' := fun _ _ ↦ by simp only [map_add, Matrix.kronecker_add, smul_add]; abel
      map_smul' := fun c _ ↦ by
        simp only [map_smul, Matrix.kronecker_smul, RingHom.id_apply, smul_add, smul_comm c] }
  isCompletelyPositive' := by
    let V₀ := Matrix.blockIso n 0; let V₁ := Matrix.blockIso n 1
    have hV₀ : V₀ᴴ * V₀ = 1 := by simpa [V₀] using Matrix.blockIso_conjTranspose_mul (n := n) 0 0
    have hV₁ : V₁ᴴ * V₁ = 1 := by simpa [V₁] using Matrix.blockIso_conjTranspose_mul (n := n) 1 1
    let ch := convexComb p hp ((ofIsometry V₀ hV₀).comp N) ((ofIsometry V₁ hV₁).comp M)
    have hlin : ch.toLinearMap =
        { toFun := fun X ↦
            p • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ N X +
              (1 - p) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ⊗ₖ M X
          map_add' := fun _ _ ↦ by simp only [map_add, Matrix.kronecker_add, smul_add]; abel
          map_smul' := fun c _ ↦ by
            simp only [map_smul, Matrix.kronecker_smul, RingHom.id_apply, smul_add,
              smul_comm c] } := by ext X a b; simp [ch, V₀, V₁, Matrix.blockIso_conj_eq]
    rw [← hlin]; exact ch.isCompletelyPositive'
  isTracePreserving' X := by
    change (p • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ N X +
      (1 - p) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ⊗ₖ M X).trace = X.trace
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_kronecker,
      Matrix.trace_kronecker, Matrix.trace_single_one, Matrix.trace_single_one, N.map_trace,
      M.map_trace]
    simp only [Matrix.one_apply_eq, one_mul, Complex.real_smul]; push_cast; ring

theorem flaggedMixture_def (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (N M : QuantumChannel m n) :
    ⇑(flaggedMixture p hp N M) = fun X ↦
      p • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ N X +
        (1 - p) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ⊗ₖ M X := by rfl

@[simp, grind =] theorem flaggedMixture_apply (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (N M : QuantumChannel m n) (X : Matrix m m ℂ) :
    flaggedMixture p hp N M X =
      p • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ N X +
        (1 - p) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ⊗ₖ M X := by rfl

theorem partialTraceLeft_flaggedMixture (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (N M : QuantumChannel m n) (X : Matrix m m ℂ) :
    (flaggedMixture p hp N M X).partialTraceLeft = convexComb p hp N M X := by
  rw [flaggedMixture_apply, Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_smul,
    Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_kronecker,
    Matrix.partialTraceLeft_kronecker, Matrix.trace_single_one, Matrix.trace_single_one,
    Matrix.one_apply_eq, Matrix.one_apply_eq, one_smul, one_smul, convexComb_apply]
end Constructions
end QuantumChannel

/-! #### Completely Positive Order (`cpLE`) -/

section CPOrder
variable {m n : Type*} [DecidableEq m]

/-- The completely positive partial order: $\Phi \le_{\mathrm{cp}} \Psi$ iff $\Psi - \Phi$ is CP. -/
def cpLE (Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop := IsCompletelyPositive (Ψ - Φ)

@[simp, grind =] theorem cpLE_iff (Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    cpLE Φ Ψ ↔ IsCompletelyPositive (Ψ - Φ) := Iff.rfl

/-- Complete-positivity domination is equivalent to Loewner domination of Choi matrices. -/
theorem cpLE_iff_choiMatrix_le (Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    cpLE Φ Ψ ↔ choiMatrix Φ ≤ choiMatrix Ψ := by
  rw [cpLE_iff, isCompletelyPositive_iff, choiMatrix_sub, Matrix.le_iff]

/-- Complete-positivity domination implies pointwise Loewner domination on PSD matrices. -/
theorem cpLE_map_le [Finite m] [Finite n] {Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : cpLE Φ Ψ) {X : Matrix m m ℂ} (hX : X.PosSemidef) : Φ X ≤ Ψ X := by
  rw [Matrix.le_iff]; simpa [LinearMap.sub_apply] using h.map_posSemidef hX

/-- Reflexivity of the completely positive order. -/
theorem cpLE_refl (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : cpLE Φ Φ := by
  rw [cpLE_iff, sub_self, isCompletelyPositive_iff, choiMatrix_zero]; exact Matrix.PosSemidef.zero

/-- Transitivity of the completely positive order. -/
theorem cpLE.trans {Φ Ψ Θ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h₁ : cpLE Φ Ψ) (h₂ : cpLE Ψ Θ) : cpLE Φ Θ := by
  rw [cpLE_iff, show Θ - Φ = (Θ - Ψ) + (Ψ - Φ) by abel]; exact h₂.add h₁

/-- Nonnegative real scaling preserves the completely positive order. -/
theorem cpLE.smul {Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (h : cpLE Φ Ψ)
    {c : ℝ} (hc : 0 ≤ c) : cpLE (c • Φ) (c • Ψ) := by
  rw [cpLE_iff, ← smul_sub]; exact IsCompletelyPositive.smul h hc
end CPOrder

/-! #### Stinespring Dilation, Minimal Kraus Representation, and Witnesses -/

section Complementary
variable {m n e : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype e] [DecidableEq e]

/-- The complementary channel $X \mapsto \mathrm{Tr}_n(V X V^{\mathrm{H}})$ of an isometry $V$. -/
def complementaryOfIsometry (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1) : QuantumChannel m e where
  toLinearMap :=
    { toFun := fun X ↦ (V * X * Vᴴ).partialTraceLeft
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul, Matrix.partialTraceLeft_add]
      map_smul' := fun _ _ ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.partialTraceLeft_smul,
          RingHom.id_apply] }
  isCompletelyPositive' := by
    refine isCompletelyPositive_of_kraus
      (K := fun α : n ↦ Matrix.of fun a i ↦ V (α, a) i) fun X ↦ ?_
    ext a b; change ((V * X * Vᴴ).partialTraceLeft) a b = _
    rw [Matrix.partialTraceLeft_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  isTracePreserving' X := by
    change ((V * X * Vᴴ).partialTraceLeft).trace = X.trace
    rw [Matrix.trace_partialTraceLeft, Matrix.trace_mul_cycle, hV, one_mul]

theorem complementaryOfIsometry_def (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1) :
    ⇑(complementaryOfIsometry V hV) = fun X ↦ (V * X * Vᴴ).partialTraceLeft := by rfl

@[simp, grind =] theorem complementaryOfIsometry_apply (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1)
    (X : Matrix m m ℂ) : complementaryOfIsometry V hV X = (V * X * Vᴴ).partialTraceLeft := by rfl
end Complementary

section Stinespring
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A matrix $V \in M_{(n \times e) \times m}(\mathbb{C})$ is a *Stinespring isometry* for
$\mathcal{N}$ if $V^{\mathrm{H}} V = 1$ and $\mathcal{N}(X) = \mathrm{Tr}_e(V X V^{\mathrm{H}})$. -/
def IsStinespringIsometry (N : QuantumChannel m n) {e : Type*} [Fintype e]
    (V : Matrix (n × e) m ℂ) : Prop :=
  Vᴴ * V = 1 ∧ ∀ X, N X = (V * X * Vᴴ).partialTraceRight

@[simp, grind =] theorem isStinespringIsometry_iff (N : QuantumChannel m n) {e : Type*} [Fintype e]
    (V : Matrix (n × e) m ℂ) :
    IsStinespringIsometry N V ↔ Vᴴ * V = 1 ∧ ∀ X, N X = (V * X * Vᴴ).partialTraceRight := Iff.rfl

/-- **Stinespring Dilation Theorem**: every quantum channel $\mathcal{N}$ admits a Stinespring
isometry $V \in M_{(n \times (m \times n)) \times m}(\mathbb{C})$. -/
theorem QuantumChannel.exists_stinespringIsometry (N : QuantumChannel m n) :
    ∃ V : Matrix (n × (m × n)) m ℂ, IsStinespringIsometry N V := by
  have hC := (choiMatrix_posSemidef_iff_cstarChoi_nonneg N.toLinearMap).mp N.isCompletelyPositive'
  obtain ⟨K₀, hK₀⟩ := (CStarMatrix.choiMatrix_nonneg_iff_exists_kraus _).mp hC
  let K : m × n → Matrix n m ℂ := fun s ↦ (CStarMatrix.ofMatrix.symm (K₀ s))ᴴ
  have hNK (X : Matrix m m ℂ) : N X = ∑ s : m × n, K s * X * (K s)ᴴ := by
    have hX := congrArg CStarMatrix.ofMatrix.symm (hK₀ (CStarMatrix.ofMatrix X))
    change N X = _ at hX; rw [hX]; ext α β
    rw [Matrix.sum_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [K, Matrix.conjTranspose_conjTranspose]; rfl
  have htp : ∑ s : m × n, (K s)ᴴ * K s = 1 :=
    (isTracePreserving_kraus_iff hNK).mp N.isTracePreserving'
  let V : Matrix (n × (m × n)) m ℂ := Matrix.of fun p j ↦ K p.2 p.1 j
  refine ⟨V, ?_, fun X ↦ ?_⟩
  · ext i j
    rw [← htp, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · rw [hNK X]; ext α β; rw [Matrix.sum_apply, Matrix.partialTraceRight_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **Minimal Kraus Representation**: every quantum channel $\mathcal{N}$ admits a linearly
independent Kraus family $\{K_s\}_{s \in \mathrm{Fin}\,k}$ with $\sum_s K_s^{\mathrm{H}} K_s = 1$.
-/
theorem QuantumChannel.exists_kraus_linearIndependent (N : QuantumChannel m n) :
    ∃ (k : ℕ) (K : Fin k → Matrix n m ℂ),
      LinearIndependent ℂ K ∧ ∑ s, (K s)ᴴ * K s = 1 ∧ ∀ X, N X = ∑ s, K s * X * (K s)ᴴ := by
  set C := choiMatrix N.toLinearMap; have hC : C.PosSemidef := N.isCompletelyPositive'
  set lam := hC.isHermitian.eigenvalues
  set U : Matrix (m × n) (m × n) ℂ := ↑hC.isHermitian.eigenvectorUnitary
  set u := hC.isHermitian.eigenvectorBasis
  set S : Finset (m × n) := Finset.univ.filter fun p ↦ 0 < lam p
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let K : Fin S.card → Matrix n m ℂ := fun s ↦
    Matrix.of fun α i ↦ (Real.sqrt (lam (e s).val) : ℂ) * U (i, α) (e s).val
  have hNK (X : Matrix m m ℂ) : N X = ∑ s, K s * X * (K s)ᴴ := by
    have hsingle (i j : m) :
        N (Matrix.single i j (1 : ℂ)) = ∑ s, K s * Matrix.single i j (1 : ℂ) * (K s)ᴴ := by
      ext α β; rw [Matrix.sum_apply]
      have hterm (s : Fin S.card) :
          (K s * Matrix.single i j (1 : ℂ) * (K s)ᴴ) α β =
            (lam (e s).val : ℂ) * U (i, α) (e s).val * star (U (j, β) (e s).val) := by
        rw [kraus_single_apply]
        simp only [K, Matrix.of_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
        have hsq : (Real.sqrt (lam (e s).val) : ℂ) * (Real.sqrt (lam (e s).val) : ℂ) =
            (lam (e s).val : ℂ) := by exact_mod_cast Real.mul_self_sqrt (hC.eigenvalues_nonneg _)
        linear_combination U (i, α) (e s).val * (starRingEnd ℂ) (U (j, β) (e s).val) * hsq
      simp_rw [hterm]
      rw [show ∑ s : Fin S.card, (lam (e s).val : ℂ) * U (i, α) (e s).val * star (U (j, β)
          (e s).val) =
            ∑ p ∈ S, (lam p : ℂ) * U (i, α) p * star (U (j, β) p) by
          rw [← Finset.sum_coe_sort S]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl,
        show ∑ p ∈ S, (lam p : ℂ) * U (i, α) p * star (U (j, β) p) =
            ∑ p : m × n, (lam p : ℂ) * U (i, α) p * star (U (j, β) p) from
          Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ by
            have h0 : lam p = 0 :=
              le_antisymm (not_lt.mp (by simpa [S] using hp)) (hC.eigenvalues_nonneg p)
            simp [h0]]
      exact hC.isHermitian.apply_eq_sum_eigenvalues (i, α) (j, β)
    conv_lhs => rw [matrix_eq_sum_single X, ← N.toLinearMap_apply]
    conv_rhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, map_smul, toLinearMap_apply, hsingle, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    calc ∑ i : m, ∑ j : m, X i j • ∑ s : Fin S.card, K s * Matrix.single i j (1 : ℂ) * (K s)ᴴ
        = ∑ i : m, ∑ s : Fin S.card,
            ∑ j : m, X i j • (K s * Matrix.single i j (1 : ℂ) * (K s)ᴴ) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ s : Fin S.card, ∑ i : m,
            ∑ j : m, X i j • (K s * Matrix.single i j (1 : ℂ) * (K s)ᴴ) := Finset.sum_comm
  have hli : LinearIndependent ℂ K := Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
    have hvec : ∑ r : Fin S.card, (g r * (Real.sqrt (lam (e r).val) : ℂ)) • u (e r).val = 0 := by
      ext ⟨i, α⟩; have h0 := congrFun (congrFun hg α) i
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply,
        smul_eq_mul, K] at h0
      simpa [Finset.sum_apply, mul_assoc, u, U, Matrix.IsHermitian.eigenvectorUnitary_apply]
        using h0
    have hcoeff := Fintype.linearIndependent_iff.mp
      (u.toBasis.linearIndependent.comp (fun r ↦ (e r).val)
        (Subtype.val_injective.comp e.injective)) _ hvec s
    exact (mul_eq_zero.mp hcoeff).resolve_right
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Finset.mem_filter.mp (e s).property).2).ne')
  exact ⟨S.card, K, hli, (isTracePreserving_kraus_iff hNK).mp N.isTracePreserving', hNK⟩
end Stinespring

section Witnesses
/-- Positive CP witness on `Fin 2`: the identity map on $M_2(\mathbb{C})$ is CP. -/
theorem isCompletelyPositive_id_fin_two :
    IsCompletelyPositive (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :=
  (QuantumChannel.id (Fin 2)).isCompletelyPositive'

/-- Negative CP witness on `Fin 2`: transposition on $M_2(\mathbb{C})$ is not CP. -/
theorem not_isCompletelyPositive_transpose_fin_two :
    ¬ IsCompletelyPositive (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap := by
  rw [isCompletelyPositive_iff, choiMatrix_posSemidef_iff_cstarChoi_nonneg]
  have heq : ((CStarMatrix.ofMatrixₗ (R := ℂ)).toLinearMap.comp
      ((Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap.comp
        (CStarMatrix.ofMatrixₗ (R := ℂ)).symm.toLinearMap)) =
      CStarMatrix.transposeLinearMap (Fin 2) := by ext; rfl
  rw [heq]; exact CStarMatrix.not_choiMatrix_transposeLinearMap_nonneg

/-- Positive TP witness on `Fin 2`: the identity map on $M_2(\mathbb{C})$ is TP. -/
theorem isTracePreserving_id_fin_two :
    IsTracePreserving (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :=
  (QuantumChannel.id (Fin 2)).isTracePreserving'

/-- Negative TP witness on `Fin 2`: the zero map on $M_2(\mathbb{C})$ is not TP. -/
theorem not_isTracePreserving_zero_fin_two :
    ¬ IsTracePreserving (0 : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := fun h ↦ by
  have h1 := h (1 : Matrix (Fin 2) (Fin 2) ℂ); simp at h1
end Witnesses
end InformationTheory
