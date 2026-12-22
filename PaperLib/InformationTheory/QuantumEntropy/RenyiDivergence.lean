module

public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Rényi Entropies, Petz and Sandwiched Divergences, and Quantum Fidelity

For finite-dimensional matrix algebras `Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops the spectral and convex-analytic foundations of parametric quantum entropies and
divergences:

1. **Positive-semidefinite real-power homogeneity and Peierls–Klein trace convexity**:
   scalar homogeneity `(c • A) ^ r = c ^ r • A ^ r` for `0 ≤ c` and positive semidefinite `A`,
   together with convexity and concavity of `A ↦ RCLike.re (cfc f A).trace` on the positive
   semidefinite cone whenever `f : ℝ → ℝ` is convex or concave on `[0, ∞)`.
2. **Support projections**: the orthogonal projection `Matrix.supportProj ρ` onto the support of a
   Hermitian matrix via functional calculus, idempotence, rank-trace formulas, right-hand limit
   `ρ ^ α → ρ.supportProj` as `α → 0⁺`, and strict positivity of `Tr(ρ.supportProj * σ)` under
   kernel inclusion `ker σ ≤ ker ρ`.
3. **Quantum Rényi entropy**: `Matrix.quantumRenyiEntropy α ρ`, unitary conjugation invariance,
   evaluation on the maximally mixed state `(card n)⁻¹ • 1`, and convergence to the von Neumann
   entropy as `α → 1`.
4. **Petz–Rényi quantum relative entropy**: `Matrix.petzRenyiDivReal` and the `EReal`-valued
   `Matrix.petzRenyiDiv` guarded by `ker σ ≤ ker ρ`, vanishing on identical density matrices,
   unitary invariance, and positive-scalar homogeneity.
5. **Müller-Lennert–Wilde–Winter–Yang sandwiched Rényi divergence**:
   `Matrix.sandwichedRenyiDivReal` and `Matrix.sandwichedRenyiDiv`, unitary invariance, and
   reduction to the Petz–Rényi relative entropy for commuting positive semidefinite states.
6. **Datta min-relative entropy**: `Matrix.minRelativeEntropyReal` and `Matrix.minRelativeEntropy`,
   finiteness under `ker σ ≤ ker ρ`, and recovery as the `α → 0⁺` limit of the Petz–Rényi
   divergence.
7. **Uhlmann–Jozsa root quantum fidelity**: `Matrix.fidelity`, unconditional nonnegativity,
   normalization on density matrices, unitary invariance, commuting trace simplifications, and a
   concrete non-diagonal complex two-qubit-basis benchmark on `Matrix (Fin 2) (Fin 2) ℂ`.

All results are proved under standard Lean axioms.

## Main declarations

- `Matrix.PosSemidef.smul_rpow`, `Matrix.PosSemidef.re_trace_cfc_convexOn`,
  `Matrix.PosSemidef.re_trace_cfc_concaveOn`.
- `Matrix.supportProj`, `Matrix.isHermitian_supportProj`, `Matrix.posSemidef_supportProj`,
  `Matrix.IsHermitian.supportProj_mul_self`, `Matrix.PosDef.supportProj_eq_one`,
  `Matrix.IsHermitian.re_trace_supportProj`,
  `Matrix.PosSemidef.re_trace_supportProj_pos_of_ne_zero`,
  `Matrix.PosSemidef.tendsto_rpow_nhdsGT_zero`,
  `Matrix.PosSemidef.re_trace_supportProj_mul_pos_of_ker_le`.
- `Matrix.quantumRenyiEntropy`, `Matrix.PosSemidef.quantumRenyiEntropy_unitary_conj`,
  `Matrix.quantumRenyiEntropy_inv_card_smul_one`,
  `Matrix.IsDensityMatrix.tendsto_quantumRenyiEntropy_nhdsNE_one`.
- `Matrix.petzRenyiDivReal`, `Matrix.petzRenyiDiv`, `Matrix.IsDensityMatrix.petzRenyiDivReal_self`,
  `Matrix.IsDensityMatrix.petzRenyiDiv_self`, `Matrix.PosSemidef.petzRenyiDivReal_unitary_conj`,
  `Matrix.PosSemidef.petzRenyiDiv_unitary_conj`, `Matrix.PosSemidef.petzRenyiDivReal_smul`.
- `Matrix.sandwichedRenyiDivReal`, `Matrix.sandwichedRenyiDiv`,
  `Matrix.PosSemidef.sandwichedRenyiDivReal_unitary_conj`,
  `Matrix.PosSemidef.sandwichedRenyiDiv_unitary_conj`,
  `Matrix.PosSemidef.sandwichedRenyiDivReal_eq_petzRenyiDivReal_of_commute`,
  `Matrix.PosSemidef.sandwichedRenyiDiv_eq_petzRenyiDiv_of_commute`.
- `Matrix.minRelativeEntropyReal`, `Matrix.minRelativeEntropy`,
  `Matrix.PosSemidef.minRelativeEntropy_of_ker_le`,
  `Matrix.IsDensityMatrix.tendsto_petzRenyiDivReal_nhdsGT_zero`.
- `Matrix.fidelity`, `Matrix.fidelity_nonneg`, `Matrix.PosSemidef.fidelity_self`,
  `Matrix.IsDensityMatrix.fidelity_self`, `Matrix.PosSemidef.fidelity_unitary_conj`,
  `Matrix.PosSemidef.fidelity_eq_re_trace_rpow_half_of_commute`,
  `Matrix.PosSemidef.fidelity_rpow_two_of_commute`,
  `Matrix.exists_qubit_renyi_fidelity_benchmark`.

## References

* Sayantan Roy, Atin Gayen, Aditi Kar Gangopadhyay, Sugata Gangopadhyay, *Quantum
  Relative-alpha-Entropies: A Structural and Geometric Perspective*, arXiv:2604.06908 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### Section 1: PSD Real-Power Homogeneity and Peierls–Klein Trace Convexity -/

section RpowAndPeierlsKlein

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Real powers of positive semidefinite matrices are homogeneous under nonnegative real scaling:
`(c • A) ^ r = c ^ r • A ^ r` for `0 ≤ c` and `r : ℝ`. -/
theorem PosSemidef.smul_rpow {A : Matrix n n 𝕜} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (r : ℝ) : (c • A) ^ r = c ^ r • A ^ r := by
  set U : Matrix n n 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hU : U ∈ unitaryGroup n 𝕜 := hA.isHermitian.eigenvectorUnitary.property
  have hspec : A = U * diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜)) * Uᴴ := by
    have h0 := hA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hdiag_psd : ∀ (f : n → ℝ), (∀ i, 0 ≤ f i) →
      (diagonal (fun i ↦ (f i : 𝕜))).PosSemidef :=
    fun f hf ↦ PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hf i, by simp⟩
  have hD := hdiag_psd _ hA.eigenvalues_nonneg
  have hcD := hdiag_psd _ fun i ↦ mul_nonneg hc (hA.eigenvalues_nonneg i)
  have hcA : c • A =
      U * diagonal (fun i ↦ ((c * hA.isHermitian.eigenvalues i : ℝ) : 𝕜)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    have hfn : c • (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜)) =
        fun i ↦ ((c * hA.isHermitian.eigenvalues i : ℝ) : 𝕜) := by
      ext i
      simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
        RCLike.ofReal_mul]
    rw [hfn]
  rw [hcA, hcD.rpow_unitary_conj hU r]
  conv_rhs => rw [hspec]
  rw [hD.rpow_unitary_conj hU r,
    rpow_diagonal_ofReal (fun i ↦ mul_nonneg hc (hA.eigenvalues_nonneg i)) r,
    rpow_diagonal_ofReal hA.eigenvalues_nonneg r, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← diagonal_smul]
  have hfn2 : (fun i ↦ (((c * hA.isHermitian.eigenvalues i) ^ r : ℝ) : 𝕜)) =
      c ^ r • fun i ↦ ((hA.isHermitian.eigenvalues i ^ r : ℝ) : 𝕜) := by
    ext i
    simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
      ← RCLike.ofReal_mul, Real.mul_rpow hc (hA.eigenvalues_nonneg i)]
  rw [hfn2]

private lemma re_inner_toEuclideanLin_eq_sum_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (u : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 =
      ∑ j, ‖⟪u, hA.eigenvectorBasis j⟫_𝕜‖ ^ 2 * hA.eigenvalues j := by
  conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' u]
  rw [hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_inner_symm (hA.eigenvectorBasis j) u, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
    RCLike.ofReal_re, mul_comm]

/-- **Peierls–Klein trace convexity on the positive semidefinite cone.** If `f : ℝ → ℝ` is convex
on `[0, ∞)`, then `A ↦ RCLike.re (cfc f A).trace` is convex on `{A : Matrix n n 𝕜 | A.PosSemidef}`.
-/
theorem PosSemidef.re_trace_cfc_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosSemidef} (fun A ↦ RCLike.re (cfc f A).trace) := by
  refine ⟨fun A hA B hB a b ha hb _ ↦ (hA.smul ha).add (hB.smul hb), ?_⟩
  intro A hA B hB a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hA hB
  dsimp only
  set M : Matrix n n 𝕜 := a • A + b • B
  have hM : M.PosSemidef := (hA.smul ha).add (hB.smul hb)
  have htr : ∀ {X : Matrix n n 𝕜} (hX : X.IsHermitian),
      RCLike.re (cfc f X).trace = ∑ i, f (hX.eigenvalues i) := fun hX ↦ by
    simp [hX.trace_cfc]
  rw [htr hM.1, htr hA.1, htr hB.1]
  set u := hM.1.eigenvectorBasis
  set wA : n → n → ℝ := fun i j ↦ ‖⟪u i, hA.1.eigenvectorBasis j⟫_𝕜‖ ^ 2
  set wB : n → n → ℝ := fun i j ↦ ‖⟪u i, hB.1.eigenvectorBasis j⟫_𝕜‖ ^ 2
  have hwA_row : ∀ i, ∑ j, wA i j = 1 := fun i ↦ by
    simp only [wA]
    rw [OrthonormalBasis.sum_sq_norm_inner_left, u.orthonormal.1 i, one_pow]
  have hwB_row : ∀ i, ∑ j, wB i j = 1 := fun i ↦ by
    simp only [wB]
    rw [OrthonormalBasis.sum_sq_norm_inner_left, u.orthonormal.1 i, one_pow]
  have hwA_col : ∀ j, ∑ i, wA i j = 1 := fun j ↦ by
    simp only [wA, norm_inner_symm (u _) (hA.1.eigenvectorBasis j)]
    rw [OrthonormalBasis.sum_sq_norm_inner_left, hA.1.eigenvectorBasis.orthonormal.1 j, one_pow]
  have hwB_col : ∀ j, ∑ i, wB i j = 1 := fun j ↦ by
    simp only [wB, norm_inner_symm (u _) (hB.1.eigenvectorBasis j)]
    rw [OrthonormalBasis.sum_sq_norm_inner_left, hB.1.eigenvectorBasis.orthonormal.1 j, one_pow]
  have hstep : ∀ i : n, f (hM.1.eigenvalues i) ≤
      a * ∑ j, wA i j * f (hA.1.eigenvalues j) + b * ∑ j, wB i j * f (hB.1.eigenvalues j) := by
    intro i
    set xA : ℝ := ∑ j, wA i j * hA.1.eigenvalues j
    set xB : ℝ := ∑ j, wB i j * hB.1.eigenvalues j
    have hxA_nn : xA ∈ Set.Ici (0 : ℝ) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hA.eigenvalues_nonneg j)
    have hxB_nn : xB ∈ Set.Ici (0 : ℝ) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hB.eigenvalues_nonneg j)
    have hMeig : hM.1.eigenvalues i = a * xA + b * xB := by
      have h1 : ⟪u i, M.toEuclideanLin (u i)⟫_𝕜 = (hM.1.eigenvalues i : 𝕜) := by
        rw [hM.1.toEuclideanLin_eigenvectorBasis i, inner_smul_right, u.inner_eq_one i, mul_one]
      have h2 := congrArg RCLike.re h1
      rw [RCLike.ofReal_re] at h2
      rw [← h2]
      simp only [M, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
        RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_right, map_add, RCLike.re_ofReal_mul]
      rw [re_inner_toEuclideanLin_eq_sum_eigenvalues hA.1 (u i),
        re_inner_toEuclideanLin_eq_sum_eigenvalues hB.1 (u i)]
    have hjA : f xA ≤ ∑ j, wA i j * f (hA.1.eigenvalues j) :=
      hf.map_sum_le (t := Finset.univ) (w := wA i) (p := hA.1.eigenvalues)
        (fun j _ ↦ by positivity) (hwA_row i) (fun j _ ↦ hA.eigenvalues_nonneg j)
    have hjB : f xB ≤ ∑ j, wB i j * f (hB.1.eigenvalues j) :=
      hf.map_sum_le (t := Finset.univ) (w := wB i) (p := hB.1.eigenvalues)
        (fun j _ ↦ by positivity) (hwB_row i) (fun j _ ↦ hB.eigenvalues_nonneg j)
    rw [hMeig]
    refine (hf.2 hxA_nn hxB_nn ha hb hab).trans ?_
    simp only [smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hjA ha) (mul_le_mul_of_nonneg_left hjB hb)
  calc ∑ i, f (hM.1.eigenvalues i)
      ≤ ∑ i, (a * ∑ j, wA i j * f (hA.1.eigenvalues j) +
          b * ∑ j, wB i j * f (hB.1.eigenvalues j)) := Finset.sum_le_sum fun i _ ↦ hstep i
    _ = a * ∑ i, ∑ j, wA i j * f (hA.1.eigenvalues j) +
          b * ∑ i, ∑ j, wB i j * f (hB.1.eigenvalues j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = a • ∑ j, f (hA.1.eigenvalues j) + b • ∑ j, f (hB.1.eigenvalues j) := by
        rw [Finset.sum_comm (f := fun i j ↦ wA i j * f (hA.1.eigenvalues j)),
          Finset.sum_comm (f := fun i j ↦ wB i j * f (hB.1.eigenvalues j))]
        simp_rw [← Finset.sum_mul, hwA_col, hwB_col, one_mul, smul_eq_mul]

/-- **Peierls–Klein trace concavity on the positive semidefinite cone.** If `f : ℝ → ℝ` is concave
on `[0, ∞)`, then `A ↦ RCLike.re (cfc f A).trace` is concave on `{A : Matrix n n 𝕜 | A.PosSemidef}`.
-/
theorem PosSemidef.re_trace_cfc_concaveOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosSemidef} (fun A ↦ RCLike.re (cfc f A).trace) := by
  rw [← neg_convexOn_iff]
  convert PosSemidef.re_trace_cfc_convexOn (𝕜 := 𝕜) (n := n) hf.neg using 1
  ext A
  simp [cfc_neg]

end RpowAndPeierlsKlein

/-! ### Section 2: Support Projection -/

section SupportProj

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The orthogonal *support projection* `ρ⁰` of a Hermitian matrix `ρ`, obtained via the continuous
functional calculus of `t ↦ if t = 0 then 0 else 1`. -/
def supportProj (ρ : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  cfc (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else 1) ρ

theorem supportProj_def (ρ : Matrix n n 𝕜) :
    ρ.supportProj =
      (let _ : DecidableEq ℝ := Classical.decEq ℝ
      cfc (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else 1) ρ) := by rw [supportProj]

/-- The support projection `ρ.supportProj` is positive semidefinite for every matrix `ρ`. -/
theorem posSemidef_supportProj (ρ : Matrix n n 𝕜) :
    ρ.supportProj.PosSemidef := by
  classical
  rw [supportProj_def, ← nonneg_iff_posSemidef]
  exact cfc_nonneg fun t _ ↦ by split_ifs <;> norm_num

/-- The support projection `ρ.supportProj` is Hermitian for every matrix `ρ`. -/
theorem isHermitian_supportProj (ρ : Matrix n n 𝕜) :
    ρ.supportProj.IsHermitian :=
  (posSemidef_supportProj ρ).isHermitian

/-- The support projection of a Hermitian matrix is idempotent:
`ρ.supportProj * ρ.supportProj = ρ.supportProj`. -/
theorem IsHermitian.supportProj_mul_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsHermitian) :
    ρ.supportProj * ρ.supportProj = ρ.supportProj := by
  classical
  set f : ℝ → ℝ := fun t ↦ if t = 0 then 0 else 1
  have hf : ContinuousOn f (spectrum ℝ ρ) := ρ.finite_real_spectrum.continuousOn f
  have hsa := hρ.isSelfAdjoint
  rw [supportProj_def]
  dsimp only
  rw [← _root_.cfc_mul f f ρ hf hf]
  congr 1
  ext t
  dsimp [f]
  split_ifs <;> norm_num

/-- For a positive definite matrix `σ`, the support projection is the identity matrix `1`. -/
theorem PosDef.supportProj_eq_one {σ : Matrix n n 𝕜} (hσ : σ.PosDef) :
    σ.supportProj = 1 := by
  classical
  have hpos : ∀ t ∈ spectrum ℝ σ, t ≠ 0 := fun t ht ↦
    ((isStrictlyPositive_iff_posDef.2 hσ).spectrum_pos ht).ne'
  rw [supportProj_def]
  dsimp only
  rw [cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun t ht ↦
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (hpos t ht)]
  exact cfc_const_one ℝ σ (ha := hσ.isHermitian.isSelfAdjoint)

/-- The trace of the support projection of a Hermitian matrix counts its nonzero eigenvalues. -/
theorem IsHermitian.re_trace_supportProj {ρ : Matrix n n 𝕜} (hρ : ρ.IsHermitian) :
    RCLike.re ρ.supportProj.trace =
      (let _ : DecidableEq ℝ := Classical.decEq ℝ
      ∑ i, if hρ.eigenvalues i = 0 then (0 : ℝ) else 1) := by
  classical
  simp only [supportProj_def, hρ.trace_cfc, map_sum, RCLike.ofReal_re]

private lemma exists_eigenvalue_pos_of_ne_zero {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hρ0 : ρ ≠ 0) : ∃ i : n, 0 < hρ.1.eigenvalues i := by
  have htr : 0 < ∑ i, hρ.1.eigenvalues i := by
    simpa [hρ.1.trace_eq_sum_eigenvalues] using hρ.re_trace_pos_of_ne_zero hρ0
  by_contra! hle
  have hzero : ∑ i, hρ.1.eigenvalues i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ le_antisymm (hle i) (hρ.eigenvalues_nonneg i)
  linarith

/-- A nonzero positive semidefinite matrix has strictly positive support-projection trace. -/
theorem PosSemidef.re_trace_supportProj_pos_of_ne_zero {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hρ0 : ρ ≠ 0) : 0 < RCLike.re ρ.supportProj.trace := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_pos_of_ne_zero hρ hρ0
  rw [hρ.1.re_trace_supportProj]
  dsimp only
  refine Finset.sum_pos' (fun i _ ↦ by split_ifs <;> norm_num) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  simp [hi₀.ne']

/-- As `α → 0⁺`, the real powers `ρ ^ α` of a positive semidefinite matrix `ρ` converge to its
support projection `ρ.supportProj`. -/
theorem PosSemidef.tendsto_rpow_nhdsGT_zero {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    Tendsto (fun α : ℝ ↦ ρ ^ α) (𝓝[>] 0) (𝓝 ρ.supportProj) := by
  classical
  simp_rw [CFC.rpow_eq_cfc_real hρ.nonneg, supportProj_def]
  refine TauCeti.tendsto_matrix_cfc_fun (fun t ↦ ?_) ρ
  by_cases ht : t = 0
  · subst ht
    simp only [↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact (Real.zero_rpow hα.ne').symm
  · simp only [ht, ↓reduceIte]
    have hcont : ContinuousAt (fun α : ℝ ↦ t ^ α) 0 := Real.continuousAt_const_rpow ht
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- For positive semidefinite `ρ ≠ 0` and `σ` satisfying `ker σ ≤ ker ρ`, the overlap trace
`RCLike.re (ρ.supportProj * σ).trace` is strictly positive. -/
theorem PosSemidef.re_trace_supportProj_mul_pos_of_ker_le {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    0 < RCLike.re (ρ.supportProj * σ).trace := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_pos_of_ne_zero hρ hρ0
  have hσ_id : ρ.supportProj * σ =
      cfc (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else 1) ρ * cfc (fun t : ℝ ↦ t) σ := by
    rw [supportProj_def, cfc_id' ℝ σ hσ.1.isSelfAdjoint]
  rw [hσ_id, IsHermitian.re_trace_cfc_mul_cfc hρ.1 hσ.1]
  have hnorm_sum : ∑ j, ‖⟪hρ.1.eigenvectorBasis i₀, hσ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 = 1 := by
    rw [OrthonormalBasis.sum_sq_norm_inner_left, hρ.1.eigenvectorBasis.orthonormal.1 i₀, one_pow]
  have hex_j : ∃ j : n, ⟪hρ.1.eigenvectorBasis i₀, hσ.1.eigenvectorBasis j⟫_𝕜 ≠ 0 := by
    by_contra! hall
    simp [hall] at hnorm_sum
  obtain ⟨j₀, hj₀⟩ := hex_j
  have hσ_pos : 0 < hσ.1.eigenvalues j₀ :=
    (hσ.eigenvalues_nonneg j₀).lt_of_ne' fun h0 ↦
      hi₀.ne' (hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 hker hj₀ h0)
  refine Finset.sum_pos'
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hσ.eigenvalues_nonneg j))
        (by positivity))
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hσ.eigenvalues_nonneg j))
        (by positivity))
      ⟨j₀, Finset.mem_univ j₀, ?_⟩⟩
  have hnorm_pos : 0 < ‖⟪hρ.1.eigenvectorBasis i₀, hσ.1.eigenvectorBasis j₀⟫_𝕜‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hj₀) 2
  simp only [hi₀.ne', ↓reduceIte, one_mul]
  exact mul_pos hσ_pos hnorm_pos

end SupportProj

/-! ### Section 3: Quantum Rényi Entropy -/

section QuantumRenyiEntropy

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The *quantum Rényi entropy* of order `α` of a matrix `ρ`:
`S_α(ρ) = (1 / (1 - α)) * log Tr(ρ ^ α)`. -/
def quantumRenyiEntropy (α : ℝ) (ρ : Matrix n n 𝕜) : ℝ :=
  1 / (1 - α) * Real.log (RCLike.re (ρ ^ α).trace)

theorem quantumRenyiEntropy_def (α : ℝ) (ρ : Matrix n n 𝕜) :
    ρ.quantumRenyiEntropy α = 1 / (1 - α) * Real.log (RCLike.re (ρ ^ α).trace) := by rfl

/-- Quantum Rényi entropy of a positive semidefinite matrix is invariant under unitary conjugation.
-/
theorem PosSemidef.quantumRenyiEntropy_unitary_conj {ρ U : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hU : U ∈ unitaryGroup n 𝕜) (α : ℝ) :
    (U * ρ * Uᴴ).quantumRenyiEntropy α = ρ.quantumRenyiEntropy α := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  rw [quantumRenyiEntropy_def, quantumRenyiEntropy_def, hρ.rpow_unitary_conj hU α,
    trace_conj_of_conjTranspose_mul_self hUU']

/-- On a nonempty index type `n`, the quantum Rényi entropy of the maximally mixed state
`(card n)⁻¹ • 1` equals `log (card n)` for every `α ≠ 1`. -/
theorem quantumRenyiEntropy_inv_card_smul_one [Nonempty n] {α : ℝ} (hα1 : α ≠ 1) :
    ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)).quantumRenyiEntropy α =
      Real.log (Fintype.card n) := by
  set d : ℝ := (Fintype.card n : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  rw [quantumRenyiEntropy_def, PosSemidef.one.smul_rpow (inv_nonneg.mpr hd.le) α, CFC.one_rpow,
    trace_smul, trace_one, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, RCLike.natCast_re]
  have hprod : d⁻¹ ^ α * d = d ^ (1 - α) := by
    rw [Real.inv_rpow hd.le, ← Real.rpow_neg hd.le]
    nth_rw 2 [← Real.rpow_one d]
    rw [← Real.rpow_add hd, show -α + 1 = 1 - α by ring]
  rw [hprod, Real.log_rpow hd]
  field_simp [h1α]

/-- As `α → 1` (`α ≠ 1`), the quantum Rényi entropy `S_α(ρ)` of any density matrix `ρ` converges to
its von Neumann entropy `S(ρ) = -Tr(ρ log ρ)`. -/
theorem IsDensityMatrix.tendsto_quantumRenyiEntropy_nhdsNE_one {ρ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    Tendsto (fun α : ℝ ↦ ρ.quantumRenyiEntropy α) (𝓝[≠] 1) (𝓝 ρ.vonNeumannEntropy) := by
  set lam := hρ.isHermitian.eigenvalues
  set g : ℝ → ℝ := fun α ↦
    ∑ i : n, if lam i = 0 then 0 else Real.exp (Real.log (lam i) * α)
  have hg1 : g 1 = 1 := by
    have hsum : g 1 = ∑ i : n, lam i := Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : lam i = 0
      · simp [hi]
      · have hpos : 0 < lam i := (hρ.posSemidef.eigenvalues_nonneg i).lt_of_ne' hi
        simp [hi, Real.exp_log hpos]
    rw [hsum]
    simpa [lam, hρ.isHermitian.trace_eq_sum_eigenvalues] using hρ.re_trace
  have hg_eq : ∀ α : ℝ, 0 < α → RCLike.re (ρ ^ α).trace = g α := fun α hα ↦ by
    rw [CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg, hρ.isHermitian.trace_cfc]
    simp only [map_sum, RCLike.ofReal_re, g, lam]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : hρ.isHermitian.eigenvalues i = 0
    · simp [hi, Real.zero_rpow hα.ne']
    · have hpos : 0 < hρ.isHermitian.eigenvalues i :=
        (hρ.posSemidef.eigenvalues_nonneg i).lt_of_ne' hi
      simp [hi, Real.rpow_def_of_pos hpos]
  have hderiv_g : HasDerivAt g (-ρ.vonNeumannEntropy) 1 := by
    rw [hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog, ← Finset.sum_neg_distrib]
    have hsum_deriv :
        HasDerivAt
          (∑ i : n, fun α : ℝ ↦ if lam i = 0 then (0 : ℝ) else Real.exp (Real.log (lam i) * α))
          (∑ i : n, -Real.negMulLog (lam i)) 1 := by
      refine HasDerivAt.sum (u := (Finset.univ : Finset n)) fun i _ ↦ ?_
      by_cases hi : lam i = 0
      · simp only [hi, ↓reduceIte, Real.negMulLog_zero, neg_zero]
        exact hasDerivAt_const 1 (0 : ℝ)
      · have hpos : 0 < lam i := (hρ.posSemidef.eigenvalues_nonneg i).lt_of_ne' hi
        simp only [hi, ↓reduceIte, Real.negMulLog]
        have hlin : HasDerivAt (fun α : ℝ ↦ Real.log (lam i) * α) (Real.log (lam i)) 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).const_mul (Real.log (lam i))
        simpa [mul_one, Real.exp_log hpos] using hlin.exp
    have hsum_eq : g = ∑ i : n, fun α : ℝ ↦
        if lam i = 0 then (0 : ℝ) else Real.exp (Real.log (lam i) * α) := by
      ext α
      simp only [g, Finset.sum_apply]
    simpa only [hsum_eq] using hsum_deriv
  have hderiv_log : HasDerivAt (fun α : ℝ ↦ Real.log (g α)) (-ρ.vonNeumannEntropy) 1 := by
    simpa [hg1] using hderiv_g.log (by linarith : g 1 ≠ 0)
  have hslope := hderiv_log.tendsto_slope
  have hneg := hslope.neg
  rw [neg_neg] at hneg
  refine hneg.congr' ?_
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[≠] (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hmem, self_mem_nhdsWithin] with α (hα : 0 < α) (hα1 : α ≠ 1)
  rw [slope_def_field, hg1, Real.log_one, sub_zero, quantumRenyiEntropy_def, hg_eq α hα]
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hsub' : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  field_simp [hsub, hsub']
  ring

end QuantumRenyiEntropy

/-! ### Section 4: Petz–Rényi Quantum Relative Entropy -/

section PetzRenyi

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Real-valued *Petz–Rényi quantum relative entropy* of order `α`:
`D_α(ρ ‖ σ) = (1 / (α - 1)) * log Tr(ρ ^ α * σ ^ (1 - α))`. -/
def petzRenyiDivReal (α : ℝ) (ρ σ : Matrix n n 𝕜) : ℝ :=
  1 / (α - 1) * Real.log (RCLike.re (ρ ^ α * σ ^ (1 - α)).trace)

/-- Extended-real *Petz–Rényi quantum relative entropy*, equal to `petzRenyiDivReal α ρ σ` when
`ker σ ≤ ker ρ` and `⊤` otherwise. -/
def petzRenyiDiv (α : ℝ) (ρ σ : Matrix n n 𝕜) : EReal :=
  let _ : Decidable (LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :=
    Classical.propDecidable _
  if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
    (petzRenyiDivReal α ρ σ : EReal)
  else ⊤

theorem petzRenyiDivReal_def (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    petzRenyiDivReal α ρ σ = 1 / (α - 1) * Real.log (RCLike.re (ρ ^ α * σ ^ (1 - α)).trace) := by
  rfl

theorem petzRenyiDiv_def (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    petzRenyiDiv α ρ σ =
      (let _ : Decidable (LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :=
        Classical.propDecidable _
      if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
        (petzRenyiDivReal α ρ σ : EReal)
      else ⊤) := by rw [petzRenyiDiv]

/-- Under the support condition `ker σ ≤ ker ρ`, `petzRenyiDiv` takes the finite value
`petzRenyiDivReal α ρ σ`. -/
theorem petzRenyiDiv_of_ker_le {α : ℝ} {ρ σ : Matrix n n 𝕜}
    (h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    petzRenyiDiv α ρ σ = (petzRenyiDivReal α ρ σ : EReal) := by
  classical
  rw [petzRenyiDiv_def]
  dsimp only
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- When `ker σ ≤ ker ρ` fails, `petzRenyiDiv α ρ σ = ⊤`. -/
theorem petzRenyiDiv_of_not_ker_le {α : ℝ} {ρ σ : Matrix n n 𝕜}
    (h : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    petzRenyiDiv α ρ σ = ⊤ := by
  classical
  rw [petzRenyiDiv_def]
  dsimp only
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

@[simp]
theorem petzRenyiDiv_eq_top_iff {α : ℝ} {ρ σ : Matrix n n 𝕜} :
    petzRenyiDiv α ρ σ = ⊤ ↔ ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  refine ⟨fun h hle ↦ ?_, petzRenyiDiv_of_not_ker_le⟩
  rw [petzRenyiDiv_of_ker_le hle] at h
  exact EReal.coe_ne_top _ h

@[simp]
theorem petzRenyiDiv_ne_bot (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    petzRenyiDiv α ρ σ ≠ ⊥ := by
  by_cases h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [petzRenyiDiv_of_ker_le h]; exact EReal.coe_ne_bot _
  · rw [petzRenyiDiv_of_not_ker_le h]; exact top_ne_bot

private lemma rpow_mul_rpow_one_sub {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (α : ℝ) :
    ρ ^ α * ρ ^ (1 - α) = ρ := by
  have hf : ContinuousOn (fun t : ℝ ↦ t ^ α) (spectrum ℝ ρ) :=
    ρ.finite_real_spectrum.continuousOn _
  have hg : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (spectrum ℝ ρ) :=
    ρ.finite_real_spectrum.continuousOn _
  rw [CFC.rpow_eq_cfc_real hρ.nonneg, CFC.rpow_eq_cfc_real hρ.nonneg,
    ← _root_.cfc_mul (fun t : ℝ ↦ t ^ α) (fun t : ℝ ↦ t ^ (1 - α)) ρ hf hg]
  conv_rhs => rw [← cfc_id' ℝ ρ hρ.1.isSelfAdjoint]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := by
    rw [hρ.1.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    exact hρ.eigenvalues_nonneg i
  rcases ht0.eq_or_lt with rfl | hpos
  · by_cases hα0 : α = 0
    · subst hα0; simp
    · simp [Real.zero_rpow hα0]
  · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

/-- The real-valued Petz–Rényi relative entropy of a density matrix with respect to itself vanishes
for all `α : ℝ`. -/
theorem IsDensityMatrix.petzRenyiDivReal_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (α : ℝ) : petzRenyiDivReal α ρ ρ = 0 := by
  rw [petzRenyiDivReal_def, rpow_mul_rpow_one_sub hρ.posSemidef α, hρ.re_trace, Real.log_one]
  simp

/-- The extended-real Petz–Rényi relative entropy of a density matrix with respect to itself
vanishes for all `α : ℝ`. -/
theorem IsDensityMatrix.petzRenyiDiv_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (α : ℝ) : petzRenyiDiv α ρ ρ = 0 := by
  rw [petzRenyiDiv_of_ker_le le_rfl, hρ.petzRenyiDivReal_self α, EReal.coe_zero]

private lemma ker_conj_unitary_le_iff {ρ σ U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    LinearMap.ker (U * σ * Uᴴ).mulVecLin ≤ LinearMap.ker (U * ρ * Uᴴ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hmem : ∀ (A : Matrix n n 𝕜) (v : n → 𝕜),
      v ∈ LinearMap.ker (U * A * Uᴴ).mulVecLin ↔ Uᴴ *ᵥ v ∈ LinearMap.ker A.mulVecLin := by
    intro A v
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have h1 := congrArg (Uᴴ *ᵥ ·) hv
      simpa only [mulVec_zero, mulVec_mulVec, ← Matrix.mul_assoc, hUU', Matrix.one_mul] using h1
    · calc (U * A * Uᴴ) *ᵥ v = U *ᵥ (A *ᵥ (Uᴴ *ᵥ v)) := by
            simp only [Matrix.mul_assoc, mulVec_mulVec]
        _ = 0 := by rw [hv, mulVec_zero]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ (hmem ρ v).mpr (h ((hmem σ v).mp hv))⟩
  have hv' : U *ᵥ v ∈ LinearMap.ker (U * σ * Uᴴ).mulVecLin := by
    rw [hmem, mulVec_mulVec, hUU', one_mulVec]; exact hv
  have hρv := (hmem ρ (U *ᵥ v)).mp (h hv')
  rwa [mulVec_mulVec, hUU', one_mulVec] at hρv

/-- Unitary conjugation invariance of the real-valued Petz–Rényi relative entropy on positive
semidefinite matrices. -/
theorem PosSemidef.petzRenyiDivReal_unitary_conj {ρ σ U : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) (α : ℝ) :
    petzRenyiDivReal α (U * ρ * Uᴴ) (U * σ * Uᴴ) = petzRenyiDivReal α ρ σ := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hprod : (U * ρ * Uᴴ) ^ α * (U * σ * Uᴴ) ^ (1 - α) = U * (ρ ^ α * σ ^ (1 - α)) * Uᴴ := by
    rw [hρ.rpow_unitary_conj hU α, hσ.rpow_unitary_conj hU (1 - α)]
    calc (U * ρ ^ α * Uᴴ) * (U * σ ^ (1 - α) * Uᴴ)
        = U * ρ ^ α * (Uᴴ * U) * σ ^ (1 - α) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (ρ ^ α * σ ^ (1 - α)) * Uᴴ := by
        rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [petzRenyiDivReal_def, petzRenyiDivReal_def, hprod,
    trace_conj_of_conjTranspose_mul_self hUU']

/-- Unitary conjugation invariance of the extended-real Petz–Rényi relative entropy on positive
semidefinite matrices. -/
theorem PosSemidef.petzRenyiDiv_unitary_conj {ρ σ U : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) (α : ℝ) :
    petzRenyiDiv α (U * ρ * Uᴴ) (U * σ * Uᴴ) = petzRenyiDiv α ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hker' : LinearMap.ker (U * σ * Uᴴ).mulVecLin ≤ LinearMap.ker (U * ρ * Uᴴ).mulVecLin :=
      (ker_conj_unitary_le_iff hU).mpr hker
    rw [petzRenyiDiv_of_ker_le hker', petzRenyiDiv_of_ker_le hker,
      hρ.petzRenyiDivReal_unitary_conj hσ hU α]
  · have hker' :
        ¬LinearMap.ker (U * σ * Uᴴ).mulVecLin ≤ LinearMap.ker (U * ρ * Uᴴ).mulVecLin := by
      rwa [ker_conj_unitary_le_iff hU]
    rw [petzRenyiDiv_of_not_ker_le hker', petzRenyiDiv_of_not_ker_le hker]

private lemma re_trace_rpow_mul_rpow_pos_of_ker_le {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) {α : ℝ} (hα : 0 < α) :
    0 < RCLike.re (ρ ^ α * σ ^ (1 - α)).trace := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_pos_of_ne_zero hρ hρ0
  have hi₀_pow : 0 < hρ.1.eigenvalues i₀ ^ α :=
    (Real.rpow_nonneg (hρ.eigenvalues_nonneg i₀) α).lt_of_ne' fun h0 ↦
      hi₀.ne' ((Real.rpow_eq_zero (hρ.eigenvalues_nonneg i₀) hα.ne').mp h0)
  rw [CFC.rpow_eq_cfc_real hρ.nonneg, CFC.rpow_eq_cfc_real hσ.nonneg,
    IsHermitian.re_trace_cfc_mul_cfc hρ.1 hσ.1]
  have hnorm_sum : ∑ j, ‖⟪hρ.1.eigenvectorBasis i₀, hσ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 = 1 := by
    rw [OrthonormalBasis.sum_sq_norm_inner_left, hρ.1.eigenvectorBasis.orthonormal.1 i₀, one_pow]
  have hex_j : ∃ j : n, ⟪hρ.1.eigenvectorBasis i₀, hσ.1.eigenvectorBasis j⟫_𝕜 ≠ 0 := by
    by_contra! hall
    simp [hall] at hnorm_sum
  obtain ⟨j₀, hj₀⟩ := hex_j
  have hσ_pos : 0 < hσ.1.eigenvalues j₀ :=
    (hσ.eigenvalues_nonneg j₀).lt_of_ne' fun h0 ↦
      hi₀.ne' (hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 hker hj₀ h0)
  refine Finset.sum_pos'
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hρ.eigenvalues_nonneg i) α)
        (Real.rpow_nonneg (hσ.eigenvalues_nonneg j) (1 - α))) (by positivity))
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hρ.eigenvalues_nonneg i₀) α)
        (Real.rpow_nonneg (hσ.eigenvalues_nonneg j) (1 - α))) (by positivity))
      ⟨j₀, Finset.mem_univ j₀, ?_⟩⟩
  exact mul_pos (mul_pos hi₀_pow (Real.rpow_pos_of_pos hσ_pos (1 - α)))
    (pow_pos (norm_pos_iff.mpr hj₀) 2)

/-- Positive-scalar scaling identity for the Petz–Rényi relative entropy:
`D_α(k₁ • ρ ‖ k₂ • σ) = D_α(ρ ‖ σ) + (α / (α - 1)) * log k₁ - log k₂`. -/
theorem PosSemidef.petzRenyiDivReal_smul {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0)
    (hσ : σ.PosSemidef) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    {α k₁ k₂ : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    petzRenyiDivReal α (k₁ • ρ) (k₂ • σ) =
      petzRenyiDivReal α ρ σ + α / (α - 1) * Real.log k₁ - Real.log k₂ := by
  have hQ : 0 < RCLike.re (ρ ^ α * σ ^ (1 - α)).trace :=
    re_trace_rpow_mul_rpow_pos_of_ker_le hρ hρ0 hσ hker hα
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hk1a : 0 < k₁ ^ α := Real.rpow_pos_of_pos hk₁ α
  have hk2a : 0 < k₂ ^ (1 - α) := Real.rpow_pos_of_pos hk₂ (1 - α)
  rw [petzRenyiDivReal_def, petzRenyiDivReal_def, hρ.smul_rpow hk₁.le α,
    hσ.smul_rpow hk₂.le (1 - α), smul_mul_smul_comm, trace_smul, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, Real.log_mul (mul_pos hk1a hk2a).ne' hQ.ne',
    Real.log_mul hk1a.ne' hk2a.ne', Real.log_rpow hk₁, Real.log_rpow hk₂]
  field_simp [hsub]
  ring

end PetzRenyi

/-! ### Section 5: Sandwiched Rényi Divergence and Joint Eigenbasis Reduction -/

section SandwichedRenyi

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Real-valued *sandwiched Rényi divergence* (Müller-Lennert–Wilde–Winter–Yang) of order `α`:
`\widetilde{D}_α(ρ ‖ σ) = (1 / (α - 1)) * log Tr((σ ^ ((1 - α) / (2 * α)) * ρ *
  σ ^ ((1 - α) / (2 * α))) ^ α)`. -/
def sandwichedRenyiDivReal (α : ℝ) (ρ σ : Matrix n n 𝕜) : ℝ :=
  1 / (α - 1) *
    Real.log (RCLike.re ((σ ^ ((1 - α) / (2 * α)) * ρ * σ ^ ((1 - α) / (2 * α))) ^ α).trace)

/-- Extended-real *sandwiched Rényi divergence*, equal to `sandwichedRenyiDivReal α ρ σ` when
`ker σ ≤ ker ρ` and `⊤` otherwise. -/
def sandwichedRenyiDiv (α : ℝ) (ρ σ : Matrix n n 𝕜) : EReal :=
  let _ : Decidable (LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :=
    Classical.propDecidable _
  if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
    (sandwichedRenyiDivReal α ρ σ : EReal)
  else ⊤

theorem sandwichedRenyiDivReal_def (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    sandwichedRenyiDivReal α ρ σ =
      1 / (α - 1) * Real.log
        (RCLike.re ((σ ^ ((1 - α) / (2 * α)) * ρ * σ ^ ((1 - α) / (2 * α))) ^ α).trace) := by
  rfl

theorem sandwichedRenyiDiv_def (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    sandwichedRenyiDiv α ρ σ =
      (let _ : Decidable (LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :=
        Classical.propDecidable _
      if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
        (sandwichedRenyiDivReal α ρ σ : EReal)
      else ⊤) := by rw [sandwichedRenyiDiv]

/-- Under `ker σ ≤ ker ρ`, `sandwichedRenyiDiv` equals `sandwichedRenyiDivReal α ρ σ`. -/
theorem sandwichedRenyiDiv_of_ker_le {α : ℝ} {ρ σ : Matrix n n 𝕜}
    (h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    sandwichedRenyiDiv α ρ σ = (sandwichedRenyiDivReal α ρ σ : EReal) := by
  classical
  rw [sandwichedRenyiDiv_def]
  dsimp only
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- When `ker σ ≤ ker ρ` fails, `sandwichedRenyiDiv α ρ σ = ⊤`. -/
theorem sandwichedRenyiDiv_of_not_ker_le {α : ℝ} {ρ σ : Matrix n n 𝕜}
    (h : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    sandwichedRenyiDiv α ρ σ = ⊤ := by
  classical
  rw [sandwichedRenyiDiv_def]
  dsimp only
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

@[simp]
theorem sandwichedRenyiDiv_eq_top_iff {α : ℝ} {ρ σ : Matrix n n 𝕜} :
    sandwichedRenyiDiv α ρ σ = ⊤ ↔ ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  refine ⟨fun h hle ↦ ?_, sandwichedRenyiDiv_of_not_ker_le⟩
  rw [sandwichedRenyiDiv_of_ker_le hle] at h
  exact EReal.coe_ne_top _ h

@[simp]
theorem sandwichedRenyiDiv_ne_bot (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    sandwichedRenyiDiv α ρ σ ≠ ⊥ := by
  by_cases h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [sandwichedRenyiDiv_of_ker_le h]; exact EReal.coe_ne_bot _
  · rw [sandwichedRenyiDiv_of_not_ker_le h]; exact top_ne_bot

private lemma posSemidef_sandwich_rpow {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (σ : Matrix n n 𝕜) (β : ℝ) : (σ ^ β * ρ * σ ^ β).PosSemidef := by
  have hsym : (σ ^ β)ᴴ = σ ^ β := (nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian.eq
  simpa only [hsym] using hρ.mul_mul_conjTranspose_same (σ ^ β)

/-- Unitary conjugation invariance of the real-valued sandwiched Rényi divergence on positive
semidefinite matrices. -/
theorem PosSemidef.sandwichedRenyiDivReal_unitary_conj {ρ σ U : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) (α : ℝ) :
    sandwichedRenyiDivReal α (U * ρ * Uᴴ) (U * σ * Uᴴ) = sandwichedRenyiDivReal α ρ σ := by
  set β : ℝ := (1 - α) / (2 * α)
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hM : (σ ^ β * ρ * σ ^ β).PosSemidef := posSemidef_sandwich_rpow hρ σ β
  have hsand : (U * σ * Uᴴ) ^ β * (U * ρ * Uᴴ) * (U * σ * Uᴴ) ^ β =
      U * (σ ^ β * ρ * σ ^ β) * Uᴴ := by
    rw [hσ.rpow_unitary_conj hU β]
    calc (U * σ ^ β * Uᴴ) * (U * ρ * Uᴴ) * (U * σ ^ β * Uᴴ)
        = U * σ ^ β * (Uᴴ * U) * ρ * (Uᴴ * U) * σ ^ β * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (σ ^ β * ρ * σ ^ β) * Uᴴ := by
        rw [hUU', Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [sandwichedRenyiDivReal_def, sandwichedRenyiDivReal_def]
  dsimp only [β] at hsand hM
  rw [hsand, hM.rpow_unitary_conj hU α, trace_conj_of_conjTranspose_mul_self hUU']

/-- Unitary conjugation invariance of the extended-real sandwiched Rényi divergence on positive
semidefinite matrices. -/
theorem PosSemidef.sandwichedRenyiDiv_unitary_conj {ρ σ U : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) (α : ℝ) :
    sandwichedRenyiDiv α (U * ρ * Uᴴ) (U * σ * Uᴴ) = sandwichedRenyiDiv α ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hker' : LinearMap.ker (U * σ * Uᴴ).mulVecLin ≤ LinearMap.ker (U * ρ * Uᴴ).mulVecLin :=
      (ker_conj_unitary_le_iff hU).mpr hker
    rw [sandwichedRenyiDiv_of_ker_le hker', sandwichedRenyiDiv_of_ker_le hker,
      hρ.sandwichedRenyiDivReal_unitary_conj hσ hU α]
  · have hker' :
        ¬LinearMap.ker (U * σ * Uᴴ).mulVecLin ≤ LinearMap.ker (U * ρ * Uᴴ).mulVecLin := by
      rwa [ker_conj_unitary_le_iff hU]
    rw [sandwichedRenyiDiv_of_not_ker_le hker', sandwichedRenyiDiv_of_not_ker_le hker]

private lemma toEuclideanLin_mul_apply (A B : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  simp [toLpLin_apply, mulVec_mulVec]

private lemma exists_joint_eigenbasis_of_commute {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hcomm : Commute A B) :
    ∃ (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (p q : n → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      (∀ i, A.toEuclideanLin (b i) = (p i : 𝕜) • b i) ∧
      (∀ i, B.toEuclideanLin (b i) = (q i : 𝕜) • b i) := by
  classical
  have hAsym : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA.1
  have hBsym : B.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB.1
  have hAB : Commute A.toEuclideanLin B.toEuclideanLin := by
    refine LinearMap.ext fun v ↦ ?_
    change A.toEuclideanLin (B.toEuclideanLin v) = B.toEuclideanLin (A.toEuclideanLin v)
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hcomm.eq]
  let V : 𝕜 × 𝕜 → Submodule 𝕜 (EuclideanSpace 𝕜 n) := fun χ ↦
    Module.End.eigenspace A.toEuclideanLin χ.2 ⊓ Module.End.eigenspace B.toEuclideanLin χ.1
  have hInt : DirectSum.IsInternal V := hAsym.directSum_isInternal_of_commute hBsym hAB
  have hOrth := hAsym.orthogonalFamily_eigenspace_inf_eigenspace hBsym
  let J := {χ : 𝕜 × 𝕜 // V χ ≠ ⊥}
  let _ : Fintype J := hInt.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hVJ : DirectSum.IsInternal fun χ : J ↦ V χ.val := DirectSum.isInternal_ne_bot_iff.mpr hInt
  have hOJ := hOrth.comp (Subtype.val_injective (p := fun χ : 𝕜 × 𝕜 ↦ V χ ≠ ⊥))
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let b₀ := hVJ.subordinateOrthonormalBasis hn hOJ
  let b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n) := b₀.reindex e.symm
  let idx : n → 𝕜 × 𝕜 := fun i ↦ (hVJ.subordinateOrthonormalBasisIndex hn (e i) hOJ).val
  have hmem : ∀ i : n,
      A.toEuclideanLin (b i) = (idx i).2 • b i ∧ B.toEuclideanLin (b i) = (idx i).1 • b i := by
    intro i
    have hsub := hVJ.subordinateOrthonormalBasis_subordinate hn (e i) hOJ
    have hb_eq : b i = b₀ (e i) := by simp [b]
    rw [hb_eq]
    exact ⟨Module.End.mem_eigenspace_iff.mp hsub.1, Module.End.mem_eigenspace_iff.mp hsub.2⟩
  have hreal_nonneg : ∀ {M : Matrix n n 𝕜} (hM : M.PosSemidef) (u : EuclideanSpace 𝕜 n)
      (hu : ⟪u, u⟫_𝕜 = 1) (μ : 𝕜), M.toEuclideanLin u = μ • u →
      ((RCLike.re μ : ℝ) : 𝕜) = μ ∧ 0 ≤ RCLike.re μ := by
    intro M hM u hu μ hMu
    have hinn : ⟪u, M.toEuclideanLin u⟫_𝕜 = μ := by
      rw [hMu, inner_smul_right, hu, mul_one]
    have hnonneg_k : (0 : 𝕜) ≤ μ := by
      rw [← hinn, EuclideanSpace.inner_eq_star_dotProduct]
      have hd := (posSemidef_iff_dotProduct_mulVec.mp hM).2 u.ofLp
      rw [dotProduct_comm] at hd
      simpa [toLpLin_apply] using hd
    obtain ⟨hre, him⟩ := RCLike.nonneg_iff.mp hnonneg_k
    exact ⟨RCLike.ext (by simp) (by simp [him]), hre⟩
  refine ⟨b, fun i ↦ RCLike.re (idx i).2, fun i ↦ RCLike.re (idx i).1, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hreal_nonneg hA (b i) (b.inner_eq_one i) (idx i).2 (hmem i).1).2
  · intro i
    exact (hreal_nonneg hB (b i) (b.inner_eq_one i) (idx i).1 (hmem i).2).2
  · intro i
    rw [(hreal_nonneg hA (b i) (b.inner_eq_one i) (idx i).2 (hmem i).1).1]
    exact (hmem i).1
  · intro i
    rw [(hreal_nonneg hB (b i) (b.inner_eq_one i) (idx i).1 (hmem i).2).1]
    exact (hmem i).2

private lemma toEuclideanLin_rpow_of_smul {A : Matrix n n 𝕜} (hA : A.PosSemidef) (r : ℝ)
    {u : EuclideanSpace 𝕜 n} {μ : ℝ} (hu : A.toEuclideanLin u = (μ : 𝕜) • u) :
    (A ^ r).toEuclideanLin u = ((μ ^ r : ℝ) : 𝕜) • u := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg]
  exact hA.1.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun t : ℝ ↦ t ^ r) hu

/-- When positive semidefinite matrices `ρ` and `σ` commute and `0 < α`, the real-valued
sandwiched Rényi divergence coincides with the Petz–Rényi relative entropy. -/
theorem PosSemidef.sandwichedRenyiDivReal_eq_petzRenyiDivReal_of_commute {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hcomm : Commute ρ σ) {α : ℝ} (hα : 0 < α) :
    sandwichedRenyiDivReal α ρ σ = petzRenyiDivReal α ρ σ := by
  set β : ℝ := (1 - α) / (2 * α)
  suffices hmat : (σ ^ β * ρ * σ ^ β) ^ α = ρ ^ α * σ ^ (1 - α) by
    rw [sandwichedRenyiDivReal_def, petzRenyiDivReal_def, hmat]
  obtain ⟨b, p, q, hp, hq, hρb, hσb⟩ := exists_joint_eigenbasis_of_commute hρ hσ hcomm
  have hM : (σ ^ β * ρ * σ ^ β).PosSemidef := posSemidef_sandwich_rpow hρ σ β
  apply Matrix.toEuclideanLin.injective
  refine b.toBasis.ext fun i ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  have hσβ := toEuclideanLin_rpow_of_smul hσ β (hσb i)
  have hMb : (σ ^ β * ρ * σ ^ β).toEuclideanLin (b i) =
      ((q i ^ β * p i * q i ^ β : ℝ) : 𝕜) • b i := by
    simp only [toEuclideanLin_mul_apply, hσβ, map_smul, hρb i, smul_smul, ← RCLike.ofReal_mul]
    congr 2
    ring
  have hlhs := toEuclideanLin_rpow_of_smul hM α hMb
  have hrhs : (ρ ^ α * σ ^ (1 - α)).toEuclideanLin (b i) =
      ((p i ^ α * q i ^ (1 - α) : ℝ) : 𝕜) • b i := by
    simp only [toEuclideanLin_mul_apply, toEuclideanLin_rpow_of_smul hσ (1 - α) (hσb i),
      toEuclideanLin_rpow_of_smul hρ α (hρb i), map_smul, smul_smul, ← RCLike.ofReal_mul]
    congr 2
    ring
  rw [hlhs, hrhs]
  congr 2
  rcases (hq i).eq_or_lt with hq0 | hq_pos
  · rw [← hq0]
    by_cases h1α : 1 - α = 0
    · have hα1 : α = 1 := by linarith
      simp [β, hα1]
    · have hβ0 : β ≠ 0 := div_ne_zero h1α (mul_ne_zero two_ne_zero hα.ne')
      rw [Real.zero_rpow hβ0, zero_mul, zero_mul, Real.zero_rpow hα.ne', Real.zero_rpow h1α,
        mul_zero]
  · have hqβ_nn : 0 ≤ q i ^ β := Real.rpow_nonneg hq_pos.le β
    calc (q i ^ β * p i * q i ^ β) ^ α
        = (p i * (q i ^ β * q i ^ β)) ^ α := by ring_nf
      _ = p i ^ α * (q i ^ (β + β)) ^ α := by
        rw [← Real.rpow_add hq_pos, Real.mul_rpow (hp i) (Real.rpow_nonneg hq_pos.le _)]
      _ = p i ^ α * q i ^ ((β + β) * α) := by rw [← Real.rpow_mul hq_pos.le]
      _ = p i ^ α * q i ^ (1 - α) := by
        congr 2
        dsimp [β]
        field_simp [hα.ne']
        ring

/-- When positive semidefinite matrices `ρ` and `σ` commute and `0 < α`, the extended-real
sandwiched Rényi divergence coincides with the Petz–Rényi relative entropy. -/
theorem PosSemidef.sandwichedRenyiDiv_eq_petzRenyiDiv_of_commute {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hcomm : Commute ρ σ) {α : ℝ} (hα : 0 < α) :
    sandwichedRenyiDiv α ρ σ = petzRenyiDiv α ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [sandwichedRenyiDiv_of_ker_le hker, petzRenyiDiv_of_ker_le hker,
      hρ.sandwichedRenyiDivReal_eq_petzRenyiDivReal_of_commute hσ hcomm hα]
  · rw [sandwichedRenyiDiv_of_not_ker_le hker, petzRenyiDiv_of_not_ker_le hker]

end SandwichedRenyi

/-! ### Section 6: Min-Relative Entropy -/

section MinRelativeEntropy

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Real-valued *Datta min-relative entropy*:
`D_min(ρ ‖ σ) = -log Tr(ρ.supportProj * σ)`. -/
def minRelativeEntropyReal (ρ σ : Matrix n n 𝕜) : ℝ :=
  -Real.log (RCLike.re (ρ.supportProj * σ).trace)

theorem minRelativeEntropyReal_def (ρ σ : Matrix n n 𝕜) :
    minRelativeEntropyReal ρ σ = -Real.log (RCLike.re (ρ.supportProj * σ).trace) := by rfl

/-- Extended-real *Datta min-relative entropy*, equal to `minRelativeEntropyReal ρ σ` when
`0 < Tr(ρ.supportProj * σ)` and `⊤` otherwise. -/
def minRelativeEntropy (ρ σ : Matrix n n 𝕜) : EReal :=
  let _ : Decidable (0 < RCLike.re (ρ.supportProj * σ).trace) := Classical.propDecidable _
  if 0 < RCLike.re (ρ.supportProj * σ).trace then (minRelativeEntropyReal ρ σ : EReal) else ⊤

theorem minRelativeEntropy_def (ρ σ : Matrix n n 𝕜) :
    minRelativeEntropy ρ σ =
      (let _ : Decidable (0 < RCLike.re (ρ.supportProj * σ).trace) := Classical.propDecidable _
      if 0 < RCLike.re (ρ.supportProj * σ).trace then
        (minRelativeEntropyReal ρ σ : EReal)
      else ⊤) := by rw [minRelativeEntropy]

/-- When `0 < RCLike.re (ρ.supportProj * σ).trace`, `minRelativeEntropy ρ σ` takes the finite value
`minRelativeEntropyReal ρ σ`. -/
theorem minRelativeEntropy_of_pos {ρ σ : Matrix n n 𝕜}
    (h : 0 < RCLike.re (ρ.supportProj * σ).trace) :
    minRelativeEntropy ρ σ = (minRelativeEntropyReal ρ σ : EReal) := by
  classical
  rw [minRelativeEntropy_def]
  dsimp only
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- When `¬(0 < RCLike.re (ρ.supportProj * σ).trace)`, `minRelativeEntropy ρ σ = ⊤`. -/
theorem minRelativeEntropy_of_not_pos {ρ σ : Matrix n n 𝕜}
    (h : ¬0 < RCLike.re (ρ.supportProj * σ).trace) :
    minRelativeEntropy ρ σ = ⊤ := by
  classical
  rw [minRelativeEntropy_def]
  dsimp only
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- For positive semidefinite `ρ ≠ 0` and `σ` satisfying `ker σ ≤ ker ρ`, the extended-real
min-relative entropy is finite and equal to `minRelativeEntropyReal ρ σ`. -/
theorem PosSemidef.minRelativeEntropy_of_ker_le {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    minRelativeEntropy ρ σ = (minRelativeEntropyReal ρ σ : EReal) :=
  minRelativeEntropy_of_pos (hρ.re_trace_supportProj_mul_pos_of_ker_le hρ0 hσ hker)

private lemma tendsto_rpow_one_sub_nhdsGT_zero {σ : Matrix n n 𝕜} (hσ : σ.PosSemidef) :
    Tendsto (fun α : ℝ ↦ σ ^ (1 - α)) (𝓝[>] 0) (𝓝 σ) := by
  conv in (𝓝 σ) => rw [← cfc_id' ℝ σ hσ.1.isSelfAdjoint]
  simp_rw [CFC.rpow_eq_cfc_real hσ.nonneg]
  refine TauCeti.tendsto_matrix_cfc_fun (fun t ↦ ?_) σ
  by_cases ht : t = 0
  · subst ht
    refine tendsto_const_nhds.congr' ?_
    have hlt : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hlt] with α (hα : α < 1)
    have hne : 1 - α ≠ 0 := by linarith
    exact (Real.zero_rpow hne).symm
  · have hcont : ContinuousAt (fun s : ℝ ↦ t ^ s) 1 := Real.continuousAt_const_rpow ht
    have hsub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun α : ℝ ↦ 1 - α) 0 := continuousAt_const.sub continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def] using hcont.tendsto.comp hsub

/-- As `α → 0⁺`, the Petz–Rényi relative entropy `D_α(ρ ‖ σ)` of a density matrix `ρ` with respect
to a positive semidefinite `σ` satisfying `ker σ ≤ ker ρ` converges to the Datta min-relative
entropy `D_min(ρ ‖ σ)`. -/
theorem IsDensityMatrix.tendsto_petzRenyiDivReal_nhdsGT_zero {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun α : ℝ ↦ petzRenyiDivReal α ρ σ) (𝓝[>] 0) (𝓝 (minRelativeEntropyReal ρ σ)) := by
  have hρ0 : ρ ≠ 0 := by
    intro h0
    have htr := hρ.trace
    simp [h0] at htr
  have hpos : 0 < RCLike.re (ρ.supportProj * σ).trace :=
    hρ.posSemidef.re_trace_supportProj_mul_pos_of_ker_le hρ0 hσ hker
  have hprod : Tendsto (fun α : ℝ ↦ ρ ^ α * σ ^ (1 - α)) (𝓝[>] 0) (𝓝 (ρ.supportProj * σ)) :=
    hρ.posSemidef.tendsto_rpow_nhdsGT_zero.mul (tendsto_rpow_one_sub_nhdsGT_zero hσ)
  have hre_cont : Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) := by
    simp only [Matrix.trace, diag_apply]
    fun_prop
  have htr_lim : Tendsto (fun α : ℝ ↦ RCLike.re (ρ ^ α * σ ^ (1 - α)).trace) (𝓝[>] 0)
      (𝓝 (RCLike.re (ρ.supportProj * σ).trace)) :=
    (hre_cont.tendsto _).comp hprod
  have hlog_lim : Tendsto (fun α : ℝ ↦ Real.log (RCLike.re (ρ ^ α * σ ^ (1 - α)).trace))
      (𝓝[>] 0) (𝓝 (Real.log (RCLike.re (ρ.supportProj * σ).trace))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp htr_lim
  have hcoef_lim : Tendsto (fun α : ℝ ↦ 1 / (α - 1)) (𝓝[>] 0) (𝓝 (-1 : ℝ)) := by
    have hc : ContinuousAt (fun α : ℝ ↦ 1 / (α - 1)) 0 :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [petzRenyiDivReal_def, minRelativeEntropyReal_def] using hcoef_lim.mul hlog_lim

end MinRelativeEntropy

/-! ### Section 7: Quantum Fidelity and Concrete Qubit Benchmark -/

section Fidelity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The Uhlmann–Jozsa *root quantum fidelity* between matrices `ρ` and `σ`:
`F(ρ, σ) = Tr((ρ ^ (1 / 2) * σ * ρ ^ (1 / 2)) ^ (1 / 2))`. -/
def fidelity (ρ σ : Matrix n n 𝕜) : ℝ :=
  RCLike.re ((ρ ^ ((1 : ℝ) / 2) * σ * ρ ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2)).trace

theorem fidelity_def (ρ σ : Matrix n n 𝕜) :
    fidelity ρ σ =
      RCLike.re ((ρ ^ ((1 : ℝ) / 2) * σ * ρ ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2)).trace := by
  rfl

/-- Quantum fidelity is unconditionally nonnegative for arbitrary matrices `ρ` and `σ`. -/
theorem fidelity_nonneg (ρ σ : Matrix n n 𝕜) : 0 ≤ fidelity ρ σ := by
  have hpsd : ((ρ ^ ((1 : ℝ) / 2) * σ * ρ ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2)).PosSemidef :=
    nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  rw [fidelity_def, hpsd.1.trace_eq_sum_eigenvalues, map_sum]
  simp only [RCLike.ofReal_re]
  exact Finset.sum_nonneg fun i _ ↦ hpsd.eigenvalues_nonneg i

/-- The quantum fidelity of a positive semidefinite matrix `ρ` with itself equals `Tr ρ`. -/
theorem PosSemidef.fidelity_self {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    fidelity ρ ρ = RCLike.re ρ.trace := by
  have hsq : ρ ^ ((1 : ℝ) / 2) * ρ ^ ((1 : ℝ) / 2) = ρ := by
    rw [← sq, ← CFC.rpow_natCast (ρ ^ ((1 : ℝ) / 2)) 2 CFC.rpow_nonneg, Nat.cast_ofNat,
      CFC.rpow_rpow_of_exponent_nonneg ρ (1 / 2) 2 (by positivity) (by positivity) hρ.nonneg,
      show (1 : ℝ) / 2 * 2 = 1 by ring, CFC.rpow_one ρ hρ.nonneg]
  have hmid : ρ ^ ((1 : ℝ) / 2) * ρ * ρ ^ ((1 : ℝ) / 2) = ρ ^ (2 : ℝ) := by
    calc ρ ^ ((1 : ℝ) / 2) * ρ * ρ ^ ((1 : ℝ) / 2)
        = ρ ^ ((1 : ℝ) / 2) * (ρ ^ ((1 : ℝ) / 2) * ρ ^ ((1 : ℝ) / 2)) *
            ρ ^ ((1 : ℝ) / 2) := by rw [hsq]
      _ = (ρ ^ ((1 : ℝ) / 2) * ρ ^ ((1 : ℝ) / 2)) *
            (ρ ^ ((1 : ℝ) / 2) * ρ ^ ((1 : ℝ) / 2)) := by simp only [Matrix.mul_assoc]
      _ = ρ * ρ := by rw [hsq]
      _ = ρ ^ (2 : ℝ) := by
        rw [← sq, ← CFC.rpow_natCast ρ 2 hρ.nonneg, Nat.cast_ofNat]
  rw [fidelity_def, hmid,
    CFC.rpow_rpow_of_exponent_nonneg ρ 2 (1 / 2) (by positivity) (by positivity) hρ.nonneg,
    show (2 : ℝ) * (1 / 2) = 1 by ring, CFC.rpow_one ρ hρ.nonneg]

/-- The quantum fidelity of a density matrix with itself equals `1`. -/
theorem IsDensityMatrix.fidelity_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    fidelity ρ ρ = 1 := by
  rw [hρ.posSemidef.fidelity_self, hρ.re_trace]

/-- Unitary conjugation invariance of quantum fidelity on positive semidefinite matrices. -/
theorem PosSemidef.fidelity_unitary_conj {ρ σ U : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) :
    fidelity (U * ρ * Uᴴ) (U * σ * Uᴴ) = fidelity ρ σ := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hM : (ρ ^ ((1 : ℝ) / 2) * σ * ρ ^ ((1 : ℝ) / 2)).PosSemidef :=
    posSemidef_sandwich_rpow hσ ρ ((1 : ℝ) / 2)
  have hsand : (U * ρ * Uᴴ) ^ ((1 : ℝ) / 2) * (U * σ * Uᴴ) * (U * ρ * Uᴴ) ^ ((1 : ℝ) / 2) =
      U * (ρ ^ ((1 : ℝ) / 2) * σ * ρ ^ ((1 : ℝ) / 2)) * Uᴴ := by
    rw [hρ.rpow_unitary_conj hU ((1 : ℝ) / 2)]
    calc (U * ρ ^ ((1 : ℝ) / 2) * Uᴴ) * (U * σ * Uᴴ) * (U * ρ ^ ((1 : ℝ) / 2) * Uᴴ)
        = U * ρ ^ ((1 : ℝ) / 2) * (Uᴴ * U) * σ * (Uᴴ * U) * ρ ^ ((1 : ℝ) / 2) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (ρ ^ ((1 : ℝ) / 2) * σ * ρ ^ ((1 : ℝ) / 2)) * Uᴴ := by
          rw [hUU', Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [fidelity_def, fidelity_def, hsand, hM.rpow_unitary_conj hU ((1 : ℝ) / 2),
    trace_conj_of_conjTranspose_mul_self hUU']

/-- When positive semidefinite matrices `ρ` and `σ` commute,
`F(ρ, σ) = Tr(ρ ^ (1 / 2) * σ ^ (1 / 2))`. -/
theorem PosSemidef.fidelity_eq_re_trace_rpow_half_of_commute {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hcomm : Commute ρ σ) :
    fidelity ρ σ = RCLike.re (ρ ^ ((1 : ℝ) / 2) * σ ^ ((1 : ℝ) / 2)).trace := by
  suffices hmat : (ρ ^ ((1 : ℝ) / 2) * σ * ρ ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) =
      ρ ^ ((1 : ℝ) / 2) * σ ^ ((1 : ℝ) / 2) by
    rw [fidelity_def, hmat]
  obtain ⟨b, p, q, hp, hq, hρb, hσb⟩ := exists_joint_eigenbasis_of_commute hρ hσ hcomm
  have hM : (ρ ^ ((1 : ℝ) / 2) * σ * ρ ^ ((1 : ℝ) / 2)).PosSemidef :=
    posSemidef_sandwich_rpow hσ ρ ((1 : ℝ) / 2)
  apply Matrix.toEuclideanLin.injective
  refine b.toBasis.ext fun i ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  have hρhalf := toEuclideanLin_rpow_of_smul hρ ((1 : ℝ) / 2) (hρb i)
  have hσhalf := toEuclideanLin_rpow_of_smul hσ ((1 : ℝ) / 2) (hσb i)
  have hMb : (ρ ^ ((1 : ℝ) / 2) * σ * ρ ^ ((1 : ℝ) / 2)).toEuclideanLin (b i) =
      ((p i ^ ((1 : ℝ) / 2) * q i * p i ^ ((1 : ℝ) / 2) : ℝ) : 𝕜) • b i := by
    simp only [toEuclideanLin_mul_apply, hρhalf, map_smul, hσb i, smul_smul, ← RCLike.ofReal_mul]
    congr 2
    ring
  rw [toEuclideanLin_rpow_of_smul hM ((1 : ℝ) / 2) hMb, toEuclideanLin_mul_apply, hσhalf,
    map_smul, hρhalf, smul_smul, ← RCLike.ofReal_mul]
  congr 2
  have hpsq : p i ^ ((1 : ℝ) / 2) * p i ^ ((1 : ℝ) / 2) = p i := by
    rw [← sq, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (hp i)]
    norm_num
  calc (p i ^ ((1 : ℝ) / 2) * q i * p i ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2)
      = ((p i ^ ((1 : ℝ) / 2) * p i ^ ((1 : ℝ) / 2)) * q i) ^ ((1 : ℝ) / 2) := by ring_nf
    _ = p i ^ ((1 : ℝ) / 2) * q i ^ ((1 : ℝ) / 2) := by
      rw [hpsq, Real.mul_rpow (hp i) (hq i)]
    _ = q i ^ ((1 : ℝ) / 2) * p i ^ ((1 : ℝ) / 2) := mul_comm _ _

/-- When positive semidefinite matrices `ρ` and `σ` commute,
`F(ρ ^ 2, σ ^ 2) = Tr(ρ * σ)`. -/
theorem PosSemidef.fidelity_rpow_two_of_commute {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hcomm : Commute ρ σ) :
    fidelity (ρ ^ (2 : ℝ)) (σ ^ (2 : ℝ)) = RCLike.re (ρ * σ).trace := by
  have hρ2 : ρ ^ (2 : ℝ) = ρ * ρ := by
    rw [← sq, ← CFC.rpow_natCast ρ 2 hρ.nonneg, Nat.cast_ofNat]
  have hσ2 : σ ^ (2 : ℝ) = σ * σ := by
    rw [← sq, ← CFC.rpow_natCast σ 2 hσ.nonneg, Nat.cast_ofNat]
  have hcomm2 : Commute (ρ ^ (2 : ℝ)) (σ ^ (2 : ℝ)) := by
    rw [hρ2, hσ2]
    exact (hcomm.mul_right hcomm).mul_left (hcomm.mul_right hcomm)
  have hpsdρ2 : (ρ ^ (2 : ℝ)).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hpsdσ2 : (σ ^ (2 : ℝ)).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  rw [hpsdρ2.fidelity_eq_re_trace_rpow_half_of_commute hpsdσ2 hcomm2,
    CFC.rpow_rpow_of_exponent_nonneg ρ 2 (1 / 2) (by positivity) (by positivity) hρ.nonneg,
    CFC.rpow_rpow_of_exponent_nonneg σ 2 (1 / 2) (by positivity) (by positivity) hσ.nonneg,
    show (2 : ℝ) * (1 / 2) = 1 by ring, CFC.rpow_one ρ hρ.nonneg, CFC.rpow_one σ hσ.nonneg]

/-- Concrete non-diagonal benchmark on `Matrix (Fin 2) (Fin 2) ℂ`: there exist distinct complex
density matrices `ρ` and `σ` with nonzero imaginary off-diagonal coherence, `ρ` rank-one and `σ`
positive definite, for which `S_2(ρ) = 0`, `D_2(ρ ‖ σ) = \widetilde{D}_2(ρ ‖ σ) = D_min(ρ ‖ σ) =
log 4`, and `F(ρ, σ) = 1 / 2`. -/
theorem exists_qubit_renyi_fidelity_benchmark :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧ ρ ≠ σ ∧ (ρ 0 1).im ≠ 0 ∧
      ρ.quantumRenyiEntropy 2 = 0 ∧
      petzRenyiDiv 2 ρ σ = (Real.log 4 : EReal) ∧
      sandwichedRenyiDiv 2 ρ σ = (Real.log 4 : EReal) ∧
      minRelativeEntropy ρ σ = (Real.log 4 : EReal) ∧
      fidelity ρ σ = 1 / 2 := by
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then s else s * Complex.I)
      else (if j = 0 then s * Complex.I else s)
  have hs_conj : starRingEnd ℂ s = s := by simp [s]
  have hsqrt2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have hinv_sq : s * s = (2⁻¹ : ℂ) := by
    have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
      rw [← mul_inv, hsqrt2]
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ)
    rw [← Complex.ofReal_mul, h1]
    norm_num
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, hs_conj, Matrix.mul_apply, Fin.sum_univ_two]
    · ring_nf
      rw [Complex.I_sq]
      linear_combination (1 + 1) * hinv_sq
    · ring
    · ring
    · ring_nf
      rw [Complex.I_sq]
      linear_combination (1 + 1) * hinv_sq
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  let dρ : Fin 2 → ℝ := ![1, 0]
  let dσ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let Dρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (dρ i : ℂ)
  let Dσ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (dσ i : ℂ)
  have hdρ_nn : ∀ i, 0 ≤ dρ i := fun i ↦ by fin_cases i <;> simp [dρ]
  have hdσ_pos : ∀ i, 0 < dσ i := fun i ↦ by fin_cases i <;> simp [dσ]
  have hDρ_psd : Dρ.PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hdρ_nn i, by simp⟩
  have hDσ_pd : Dσ.PosDef :=
    posDef_diagonal_iff.mpr fun i ↦ RCLike.pos_iff.mpr ⟨by simpa using hdσ_pos i, by simp⟩
  have hDρ_dm : Dρ.IsDensityMatrix := by
    rw [isDensityMatrix_iff]
    refine ⟨hDρ_psd, ?_⟩
    simp [Dρ, dρ, Matrix.trace, Fin.sum_univ_two]
  have hDσ_dm : Dσ.IsDensityMatrix := by
    rw [isDensityMatrix_iff]
    refine ⟨hDσ_pd.posSemidef, ?_⟩
    simp [Dσ, dσ, Matrix.trace, Fin.sum_univ_two]
    norm_num
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := U * Dρ * Uᴴ
  let σ : Matrix (Fin 2) (Fin 2) ℂ := U * Dσ * Uᴴ
  have hρ_dm : ρ.IsDensityMatrix := hDρ_dm.conj_of_conjTranspose_mul_self hUU'
  have hσ_dm : σ.IsDensityMatrix := hDσ_dm.conj_of_conjTranspose_mul_self hUU'
  have hσ_pd : σ.PosDef := by
    have hUunit : IsUnit Uᴴ := isUnit_iff_exists_inv.mpr ⟨U, hUU'⟩
    have heq : σ = (Uᴴ)ᴴ * Dσ * Uᴴ := by simp [σ]
    rw [heq]
    exact hDσ_pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hUunit)
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hσ_pd.mulVec_injective]
    exact bot_le
  have hcomm : Commute ρ σ := by
    have hDcomm : Commute Dρ Dσ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dρ, Dσ, mul_comm]
    change (U * Dρ * Uᴴ) * (U * Dσ * Uᴴ) = (U * Dσ * Uᴴ) * (U * Dρ * Uᴴ)
    have hstep : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
        (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := fun A B ↦ by
      calc (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (A * B) * Uᴴ := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hstep, hstep, hDcomm.eq]
  have hρ01 : (ρ 0 1).im ≠ 0 := by
    have hval : ρ 0 1 = -Complex.I / 2 := by
      have hcalc : ρ 0 1 = -(s * s) * Complex.I := by
        simp [ρ, U, Dρ, dρ, hs_conj, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hcalc, hinv_sq]
      ring
    rw [hval]
    norm_num
  have hne : ρ ≠ σ := by
    intro heq
    have hdet : ρ.det = σ.det := congrArg Matrix.det heq
    have hdetρ : ρ.det = 0 := by
      have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
      rw [show ρ = U * Dρ * Uᴴ from rfl, det_mul, det_mul, mul_right_comm, ← det_mul, hUU,
        det_one, one_mul, det_diagonal, Fin.prod_univ_two]
      simp [dρ]
    have hdetσ : IsUnit σ.det := (Matrix.isUnit_iff_isUnit_det σ).mp hσ_pd.isUnit
    exact hdetσ.ne_zero (hdet ▸ hdetρ)
  have hDρ_rpow : ∀ t : ℝ, Dρ ^ t = diagonal fun i ↦ ((dρ i ^ t : ℝ) : ℂ) := fun t ↦
    rpow_diagonal_ofReal (𝕜 := ℂ) hdρ_nn t
  have hDσ_rpow : ∀ t : ℝ, Dσ ^ t = diagonal fun i ↦ ((dσ i ^ t : ℝ) : ℂ) := fun t ↦
    rpow_diagonal_ofReal (𝕜 := ℂ) (fun i ↦ (hdσ_pos i).le) t
  have hrenyi : ρ.quantumRenyiEntropy 2 = 0 := by
    rw [hDρ_psd.quantumRenyiEntropy_unitary_conj hU 2, quantumRenyiEntropy_def, hDρ_rpow 2]
    simp [dρ, Matrix.trace, Fin.sum_univ_two]
  have hpetz_real : petzRenyiDivReal 2 ρ σ = Real.log 4 := by
    rw [hDρ_psd.petzRenyiDivReal_unitary_conj hDσ_pd.posSemidef hU 2, petzRenyiDivReal_def,
      hDρ_rpow 2, hDσ_rpow (1 - 2), diagonal_mul_diagonal]
    have htr : RCLike.re (diagonal fun i : Fin 2 ↦
        ((dρ i ^ (2 : ℝ) : ℝ) : ℂ) * ((dσ i ^ (1 - (2 : ℝ)) : ℝ) : ℂ)).trace = 4 := by
      simp [dρ, dσ, Matrix.trace, Fin.sum_univ_two]
      norm_num
    rw [htr]
    norm_num
  have hmin_real : minRelativeEntropyReal ρ σ = Real.log 4 := by
    have hsupp_Dρ : Dρ.supportProj = Dρ := by
      apply Matrix.toEuclideanLin.injective
      refine (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext fun j ↦ ?_
      have hdiag : ∀ (f : Fin 2 → ℂ),
          (diagonal f).toEuclideanLin ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis j) =
            f j • (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis j := fun f ↦ by
        apply WithLp.ofLp_injective 2
        ext i
        rw [toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, OrthonormalBasis.coe_toBasis,
          EuclideanSpace.basisFun_apply, WithLp.ofLp_smul, Pi.smul_apply,
          PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
        by_cases h : i = j <;> simp [h]
      have hdiag_Dρ :
          Dρ.toEuclideanLin ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis j) =
            ((dρ j : ℝ) : ℂ) • (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis j :=
        hdiag fun i ↦ ((dρ i : ℝ) : ℂ)
      have hval : (if dρ j = 0 then (0 : ℝ) else 1) = dρ j := by
        fin_cases j
        · change (if (1 : ℝ) = 0 then (0 : ℝ) else 1) = 1; norm_num
        · change (if (0 : ℝ) = 0 then (0 : ℝ) else 1) = 0; norm_num
      rw [supportProj_def, hDρ_psd.1.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hdiag_Dρ, hdiag_Dρ]
      congr 2
    have hsupp_ρ : ρ.supportProj = U * Dρ * Uᴴ := by
      rw [supportProj_def, cfc_conj_of_conjTranspose_mul_self hUU' (by simp) Dρ, ← supportProj_def,
        hsupp_Dρ]
    have hmul : ρ.supportProj * σ = U * (Dρ * Dσ) * Uᴴ := by
      rw [hsupp_ρ]
      calc (U * Dρ * Uᴴ) * (U * Dσ * Uᴴ) = U * Dρ * (Uᴴ * U) * Dσ * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Dρ * Dσ) * Uᴴ := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [minRelativeEntropyReal_def, hmul, trace_conj_of_conjTranspose_mul_self hUU']
    have htr : RCLike.re (Dρ * Dσ).trace = 4⁻¹ := by
      simp [Dρ, Dσ, dρ, dσ, Matrix.trace, Fin.sum_univ_two]
    rw [htr, Real.log_inv, neg_neg]
  have hfid : fidelity ρ σ = 1 / 2 := by
    rw [hDρ_psd.fidelity_unitary_conj hDσ_pd.posSemidef hU,
      hDρ_psd.fidelity_eq_re_trace_rpow_half_of_commute hDσ_pd.posSemidef
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Dρ, Dσ, mul_comm]),
      hDρ_rpow (1 / 2), hDσ_rpow (1 / 2), diagonal_mul_diagonal]
    simp only [dρ, dσ, Matrix.trace, Fin.sum_univ_two, Matrix.diag_diagonal]
    have h4 : (4 : ℝ)⁻¹ ^ (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← one_div 4, ← one_div 2, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
        Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    simp [h4]
  refine ⟨ρ, σ, hρ_dm, hσ_dm, hσ_pd, hne, hρ01, hrenyi, ?_, ?_, ?_, hfid⟩
  · rw [petzRenyiDiv_of_ker_le hker, hpetz_real]
  · rw [hρ_dm.posSemidef.sandwichedRenyiDiv_eq_petzRenyiDiv_of_commute hσ_dm.posSemidef hcomm
      zero_lt_two, petzRenyiDiv_of_ker_le hker, hpetz_real]
  · have hρ0 : ρ ≠ 0 := by intro h0; simp [h0] at hρ01
    rw [hρ_dm.posSemidef.minRelativeEntropy_of_ker_le hρ0 hσ_dm.posSemidef hker, hmin_real]

end Fidelity

end Matrix
