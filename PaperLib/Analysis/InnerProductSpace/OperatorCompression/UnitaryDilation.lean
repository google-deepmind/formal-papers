module

public import PaperLib.Analysis.InnerProductSpace.OperatorCompression.Dilation
public import PaperLib.Analysis.Spectral.WeylVonNeumann

import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Diagonal Dilations of Unitary Operators and Compact Families of Strict Contractions

This module combines the unitary Weyl--von Neumann theorem
(`PaperLib.Analysis.Spectral.WeylVonNeumann`) with Pokrzywa's convex-combination compression
lemma and the continuous Sz.-Nagy--Schäffer compression theorem
(`PaperLib.Analysis.InnerProductSpace.OperatorCompression.Dilation`) to realize unitary
operators and compact
continuous families of strict contractions as isometric compressions of bounded diagonal operators:

1. **Diagonal dilation of unitary operators**: every unitary operator `U` on a separable complex
   Hilbert space `Y` is, for every `ε > 0`, an isometric compression of a bounded diagonal operator
   `D_diag` on `PiLp 2 (fun _ : Fin 3 ↦ Y)` with `‖D_diag‖ ≤ 1 + ε` (together with an existential
   Hilbert-space form and a strict radius bound `1 < r`).
2. **Diagonal compression of strict contractions and compact families**: combining the continuous
   Sz.-Nagy--Schäffer dilation onto `ContinuousLinearMap.bilateralShiftInfMult` with its diagonal
   dilation yields, for any compact topological space `K`, any separable complex Hilbert space `Z`,
   any `r > 0`, and any `D : C(K, Z →L[ℂ] Z)` with `∀ t, ‖D t‖ < r`, a single fixed diagonal
   operator `D_diag` of norm `< r` on `PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)` and a
   continuous family of isometries `W` such that `D_diag.compression (W t) = D t` for all `t : K`
   (as well as the single-operator specialization).
3. **Non-vacuity witnesses**: concrete diagonal dilations of `bilateralShiftInfMult` on
   `ℓ²(ℤ × ℕ, ℂ)` and of `1` on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `ContinuousLinearMap.bilateralShiftInfMult_mem_unitary`: `bilateralShiftInfMult` is unitary.
- `ContinuousLinearMap.exists_isometry_compression_isDiagonalOperator_piLpFinThree_of_unitary`:
  every unitary operator on a separable complex Hilbert space `Y` is an isometric compression of a
  diagonal operator of norm at most `1 + ε` on `PiLp 2 (fun _ : Fin 3 ↦ Y)`.
- `ContinuousLinearMap.exists_isometry_compression_isDiagonalOperator_of_unitary_lt`: radius `r > 1`
  form of the diagonal dilation on `PiLp 2 (fun _ : Fin 3 ↦ Y)`.
- `ContinuousLinearMap.exists_isometry_compression_isDiagonalOperator_of_unitary`: existential
  Hilbert-space form of the diagonal dilation of a unitary operator.
- `ContinuousLinearMap.not_finiteDimensional_piLp_fin_three_lp_int_nat`,
  `ContinuousLinearMap.separableSpace_piLp_fin_three_lp_int_nat`: infinite-dimensionality and
  separability of the ambient dilation space `PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)`.
- `ContinuousLinearMap.exists_continuous_isometry_compression_isDiagonalOperator_of_norm_lt`:
  continuous compression of any compact family of operators of norm `< r` onto a single fixed
  diagonal operator of norm `< r`.
- `ContinuousLinearMap.exists_isometry_compression_isDiagonalOperator_of_norm_lt`: single-operator
  compression of any operator of norm `< r` onto a diagonal operator of norm `< r`.
- `ContinuousLinearMap.exists_diagonal_dilation_bilateralShiftInfMult`,
  `ContinuousLinearMap.exists_diagonal_dilation_one_euclideanFinTwo`: concrete non-vacuity
  witnesses.

## References

* Vladimir Müller, Yuri Tomilov, *On regularity of compressions and diagonals of operator
  functions*, arXiv:2512.15467 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace Topology

namespace ContinuousLinearMap

universe u

/-! ### Section 1: Diagonal Dilation of Unitary Operators -/

section UnitaryDiagonalDilation

private lemma norm_le_one_of_mem_unitary {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] {U : Y →L[ℂ] Y} (hU : U ∈ unitary (Y →L[ℂ] Y)) :
    ‖U‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_map_of_mem_unitary hU x]

private lemma isSelfAdjoint_realPartCLM {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] (K : Y →L[ℂ] Y) :
    IsSelfAdjoint ((1 / 2 : ℂ) • (K + ContinuousLinearMap.adjoint K)) := by
  change star ((1 / 2 : ℂ) • (K + ContinuousLinearMap.adjoint K)) =
    (1 / 2 : ℂ) • (K + ContinuousLinearMap.adjoint K)
  rw [star_smul, star_add, star_eq_adjoint, star_eq_adjoint, adjoint_adjoint, add_comm]
  simp

private lemma isSelfAdjoint_imagPartCLM {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] (K : Y →L[ℂ] Y) :
    IsSelfAdjoint ((-(Complex.I / 2)) • (K - ContinuousLinearMap.adjoint K)) := by
  change star ((-(Complex.I / 2)) • (K - ContinuousLinearMap.adjoint K)) =
    (-(Complex.I / 2)) • (K - ContinuousLinearMap.adjoint K)
  rw [star_smul, star_sub, star_eq_adjoint, star_eq_adjoint, adjoint_adjoint, star_neg, star_div₀,
    RCLike.star_def, Complex.conj_I, map_ofNat, neg_div, neg_neg, ← neg_sub K, smul_neg,
    ← neg_smul]

private lemma norm_realPartCLM_le {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] (K : Y →L[ℂ] Y) :
    ‖(1 / 2 : ℂ) • (K + ContinuousLinearMap.adjoint K)‖ ≤ ‖K‖ := by
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hadj : ‖ContinuousLinearMap.adjoint K‖ = ‖K‖ := by
    rw [← star_eq_adjoint, norm_star]
  calc ‖(1 / 2 : ℂ) • (K + ContinuousLinearMap.adjoint K)‖
      = (1 / 2) * ‖K + ContinuousLinearMap.adjoint K‖ := by rw [norm_smul, hhalf]
    _ ≤ (1 / 2) * (‖K‖ + ‖ContinuousLinearMap.adjoint K‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖K‖ := by rw [hadj]; ring

private lemma norm_imagPartCLM_le {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] (K : Y →L[ℂ] Y) :
    ‖(-(Complex.I / 2)) • (K - ContinuousLinearMap.adjoint K)‖ ≤ ‖K‖ := by
  have hhalf : ‖-(Complex.I / 2)‖ = 1 / 2 := by simp
  have hadj : ‖ContinuousLinearMap.adjoint K‖ = ‖K‖ := by
    rw [← star_eq_adjoint, norm_star]
  calc ‖(-(Complex.I / 2)) • (K - ContinuousLinearMap.adjoint K)‖
      = (1 / 2) * ‖K - ContinuousLinearMap.adjoint K‖ := by rw [norm_smul, hhalf]
    _ ≤ (1 / 2) * (‖K‖ + ‖ContinuousLinearMap.adjoint K‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ = ‖K‖ := by rw [hadj]; ring

private lemma realPartCLM_add_I_smul_imagPartCLM {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] (K : Y →L[ℂ] Y) :
    (1 / 2 : ℂ) • (K + ContinuousLinearMap.adjoint K) +
      Complex.I • ((-(Complex.I / 2)) • (K - ContinuousLinearMap.adjoint K)) = K := by
  rw [smul_smul]
  have hcoef : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
    rw [mul_neg, mul_div_assoc', Complex.I_mul_I]
    ring
  rw [hcoef, smul_add, smul_sub]
  have hadd : (1 / 2 : ℂ) • K + (1 / 2 : ℂ) • K = K := by
    rw [← add_smul]
    norm_num
  calc (1 / 2 : ℂ) • K + (1 / 2 : ℂ) • ContinuousLinearMap.adjoint K +
        ((1 / 2 : ℂ) • K - (1 / 2 : ℂ) • ContinuousLinearMap.adjoint K)
      = (1 / 2 : ℂ) • K + (1 / 2 : ℂ) • K := by abel
    _ = K := hadd

private lemma separableSpace_piLp_fin {ι : Type*} [Finite ι] {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [TopologicalSpace.SeparableSpace Y] :
    TopologicalSpace.SeparableSpace (PiLp 2 (fun _ : ι ↦ Y)) := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ Y)).symm.surjective.denseRange.separableSpace
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ Y)).symm.continuous

private lemma not_finiteDimensional_piLp_fin {n : ℕ} [NeZero n] {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (hinf : ¬ FiniteDimensional ℂ Y) :
    ¬ FiniteDimensional ℂ (PiLp 2 (fun _ : Fin n ↦ Y)) := by
  intro hfin
  apply hinf
  let f : Y →ₗ[ℂ] PiLp 2 (fun _ : Fin n ↦ Y) :=
    { toFun := fun y ↦ PiLp.single 2 (0 : Fin n) y
      map_add' := fun y₁ y₂ ↦ by
        apply WithLp.ofLp_injective 2; ext i
        by_cases hi : i = 0 <;> simp [PiLp.single_apply, hi]
      map_smul' := fun c y ↦ by
        apply WithLp.ofLp_injective 2; ext i
        by_cases hi : i = 0 <;> simp [PiLp.single_apply, hi] }
  have hf : Function.Injective f := fun y₁ y₂ h ↦ by
    have h0 := congrArg (fun v : PiLp 2 (fun _ : Fin n ↦ Y) ↦ v 0) h
    simpa [f] using h0
  exact Module.Finite.of_injective f hf

/-- **Diagonal dilation of unitary operators on `PiLp 2 (Fin 3 → Y)`.**
Every unitary operator `U` on a separable complex Hilbert space `Y` is, for any `ε > 0`, an
isometric compression of a bounded diagonal operator `D_diag` on `PiLp 2 (fun _ : Fin 3 ↦ Y)`
satisfying `‖D_diag‖ ≤ 1 + ε`. -/
theorem exists_isometry_compression_isDiagonalOperator_piLpFinThree_of_unitary
    {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y]
    {U : Y →L[ℂ] Y} (hU : U ∈ unitary (Y →L[ℂ] Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D_diag : PiLp 2 (fun _ : Fin 3 ↦ Y) →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ Y))
      (V : Y →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ Y)),
      D_diag.IsDiagonalOperator ∧ ‖D_diag‖ ≤ 1 + ε ∧ Isometry V ∧ D_diag.compression V = U := by
  obtain ⟨Dtilde, K, hUDK, hDtilde_diag, hDtilde_unit, hK_comp, hK_lt⟩ :=
    exists_isDiagonalOperator_add_isCompactOperator_of_unitary hU (half_pos hε)
  let Kre : Y →L[ℂ] Y := (1 / 2 : ℂ) • (K + ContinuousLinearMap.adjoint K)
  let Kim : Y →L[ℂ] Y := (-(Complex.I / 2)) • (K - ContinuousLinearMap.adjoint K)
  have hKre_diag : Kre.IsDiagonalOperator :=
    isDiagonalOperator_of_isCompactOperator_isStarNormal
      ((hK_comp.add hK_comp.adjoint).smul (1 / 2 : ℂ))
      (isSelfAdjoint_realPartCLM K).isStarNormal
  have hKim_diag : Kim.IsDiagonalOperator :=
    isDiagonalOperator_of_isCompactOperator_isStarNormal
      ((hK_comp.sub hK_comp.adjoint).smul (-(Complex.I / 2)))
      (isSelfAdjoint_imagPartCLM K).isStarNormal
  have h1ε_pos : 0 < 1 + ε := by linarith
  let c : ℝ := 2 * (1 + ε) / ε
  have hc_pos : 0 < c := by positivity
  let D₁ : Y →L[ℂ] Y := ((1 + ε : ℝ) : ℂ) • Dtilde
  let D₂ : Y →L[ℂ] Y := (c : ℂ) • Kre
  let D₃ : Y →L[ℂ] Y := (Complex.I * (c : ℂ)) • Kim
  let A : Fin 3 → (Y →L[ℂ] Y) := ![D₁, D₂, D₃]
  let D_diag := piLpDirectSum A
  have hA_diag : ∀ j : Fin 3, (A j).IsDiagonalOperator := fun j ↦ by
    fin_cases j
    · exact hDtilde_diag.smul _
    · exact hKre_diag.smul _
    · exact hKim_diag.smul _
  have hD_diag : D_diag.IsDiagonalOperator :=
    IsDiagonalOperator.piLpDirectSum hA_diag fun x j ↦ piLpDirectSum_apply A x j
  have hA_norm : ∀ j : Fin 3, ‖A j‖ ≤ 1 + ε := fun j ↦ by
    fin_cases j
    · change ‖D₁‖ ≤ 1 + ε
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h1ε_pos.le]
      simpa using mul_le_mul_of_nonneg_left (norm_le_one_of_mem_unitary hDtilde_unit) h1ε_pos.le
    · change ‖D₂‖ ≤ 1 + ε
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      calc c * ‖Kre‖ ≤ c * (ε / 2) :=
            mul_le_mul_of_nonneg_left ((norm_realPartCLM_le K).trans hK_lt.le) hc_pos.le
        _ = 1 + ε := by dsimp [c]; field_simp
    · change ‖D₃‖ ≤ 1 + ε
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      calc c * ‖Kim‖ ≤ c * (ε / 2) :=
            mul_le_mul_of_nonneg_left ((norm_imagPartCLM_le K).trans hK_lt.le) hc_pos.le
        _ = 1 + ε := by dsimp [c]; field_simp
  have hD_norm : ‖D_diag‖ ≤ 1 + ε := norm_piLpDirectSum_le A h1ε_pos.le hA_norm
  let α : Fin 3 → ℝ := ![1 / (1 + ε), ε / (2 * (1 + ε)), ε / (2 * (1 + ε))]
  have hα_nonneg : ∀ j : Fin 3, 0 ≤ α j := fun j ↦ by
    fin_cases j <;> dsimp [α] <;> positivity
  have hα_sum : ∑ j : Fin 3, α j = 1 := by
    rw [Fin.sum_univ_three]
    change 1 / (1 + ε) + ε / (2 * (1 + ε)) + ε / (2 * (1 + ε)) = 1
    field_simp
    ring
  obtain ⟨V, hV_iso, hV_comp⟩ :=
    exists_isometry_compression_convexComb A A (fun _ ↦ IsUnitarilyEquiv.refl _)
      α hα_nonneg hα_sum
  have hconv : ∑ j : Fin 3, (α j : ℂ) • A j = U := by
    rw [Fin.sum_univ_three]
    change (((1 / (1 + ε) : ℝ) : ℂ)) • D₁ + (((ε / (2 * (1 + ε)) : ℝ) : ℂ)) • D₂ +
      (((ε / (2 * (1 + ε)) : ℝ) : ℂ)) • D₃ = U
    have h1 : (((1 / (1 + ε) : ℝ) : ℂ)) • D₁ = Dtilde := by
      have hmul : (1 / (1 + ε) : ℝ) * (1 + ε) = 1 := by field_simp
      calc (((1 / (1 + ε) : ℝ) : ℂ)) • (((1 + ε : ℝ) : ℂ) • Dtilde)
          = ((((1 / (1 + ε) : ℝ) * (1 + ε) : ℝ) : ℂ)) • Dtilde := by
            rw [smul_smul, Complex.ofReal_mul]
        _ = Dtilde := by rw [hmul, Complex.ofReal_one, one_smul]
    have h2 : (((ε / (2 * (1 + ε)) : ℝ) : ℂ)) • D₂ = Kre := by
      have hmul : (ε / (2 * (1 + ε)) : ℝ) * c = 1 := by dsimp [c]; field_simp
      calc (((ε / (2 * (1 + ε)) : ℝ) : ℂ)) • ((c : ℂ) • Kre)
          = ((((ε / (2 * (1 + ε)) : ℝ) * c : ℝ) : ℂ)) • Kre := by
            rw [smul_smul, Complex.ofReal_mul]
        _ = Kre := by rw [hmul, Complex.ofReal_one, one_smul]
    have h3 : (((ε / (2 * (1 + ε)) : ℝ) : ℂ)) • D₃ = Complex.I • Kim := by
      have hmul : (ε / (2 * (1 + ε)) : ℝ) * c = 1 := by dsimp [c]; field_simp
      calc (((ε / (2 * (1 + ε)) : ℝ) : ℂ)) • ((Complex.I * (c : ℂ)) • Kim)
          = (Complex.I * ((((ε / (2 * (1 + ε)) : ℝ) * c : ℝ) : ℂ))) • Kim := by
            rw [smul_smul, Complex.ofReal_mul, mul_left_comm]
        _ = Complex.I • Kim := by rw [hmul, Complex.ofReal_one, mul_one]
    rw [h1, h2, h3, add_assoc, realPartCLM_add_I_smul_imagPartCLM K, ← hUDK]
  exact ⟨D_diag, V, hD_diag, hD_norm, hV_iso, hV_comp.trans hconv⟩

/-- **Diagonal dilation of unitary operators with prescribed radius `r > 1`.**
Every unitary operator `U` on a separable complex Hilbert space `Y` is, for any `r > 1`, an
isometric compression of a bounded diagonal operator `D_diag` on `PiLp 2 (fun _ : Fin 3 ↦ Y)`
satisfying `‖D_diag‖ ≤ r`. -/
theorem exists_isometry_compression_isDiagonalOperator_of_unitary_lt
    {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y]
    {U : Y →L[ℂ] Y} (hU : U ∈ unitary (Y →L[ℂ] Y)) {r : ℝ} (hr : 1 < r) :
    ∃ (D_diag : PiLp 2 (fun _ : Fin 3 ↦ Y) →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ Y))
      (V : Y →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ Y)),
      D_diag.IsDiagonalOperator ∧ ‖D_diag‖ ≤ r ∧ Isometry V ∧ D_diag.compression V = U := by
  obtain ⟨D_diag, V, hdiag, hnorm, hiso, hcomp⟩ :=
    exists_isometry_compression_isDiagonalOperator_piLpFinThree_of_unitary hU (sub_pos.mpr hr)
  exact ⟨D_diag, V, hdiag, by linarith, hiso, hcomp⟩

/-- **Diagonal dilation of unitary operators (existential Hilbert-space form).**
Every unitary operator `U` on a separable complex Hilbert space `Y` is, for any `ε > 0`, an
isometric compression of a bounded diagonal operator `D_diag` of norm at most `1 + ε` on a
separable complex Hilbert space `X` (which is infinite-dimensional whenever `Y` is). -/
theorem exists_isometry_compression_isDiagonalOperator_of_unitary
    {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y]
    {U : Y →L[ℂ] Y} (hU : U ∈ unitary (Y →L[ℂ] Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
      (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X)
      (D_diag : X →L[ℂ] X) (V : Y →L[ℂ] X),
      (¬ FiniteDimensional ℂ Y → ¬ FiniteDimensional ℂ X) ∧
      D_diag.IsDiagonalOperator ∧ ‖D_diag‖ ≤ 1 + ε ∧ Isometry V ∧ D_diag.compression V = U := by
  obtain ⟨D_diag, V, hdiag, hnorm, hiso, hcomp⟩ :=
    exists_isometry_compression_isDiagonalOperator_piLpFinThree_of_unitary hU hε
  exact ⟨PiLp 2 (fun _ : Fin 3 ↦ Y), inferInstance, inferInstance, inferInstance,
    separableSpace_piLp_fin, D_diag, V, not_finiteDimensional_piLp_fin, hdiag, hnorm, hiso, hcomp⟩

end UnitaryDiagonalDilation

/-! ### Section 2: Continuous Diagonal Compression of Strict Contractions -/

section ContinuousDiagonalCompression

/-- The canonical bilateral shift of infinite multiplicity `bilateralShiftInfMult` on
`ℓ²(ℤ × ℕ, ℂ)` is unitary. -/
theorem bilateralShiftInfMult_mem_unitary :
    bilateralShiftInfMult ∈
      unitary (lp (fun _ : ℤ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℕ ↦ ℂ) 2) := by
  rw [Unitary.mem_iff, bilateralShiftInfMult_def, LinearIsometryEquiv.star_eq_symm]
  constructor <;> (ext x; simp)

/-- The ambient diagonal dilation space `PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)` is
infinite-dimensional. -/
theorem not_finiteDimensional_piLp_fin_three_lp_int_nat :
    ¬ FiniteDimensional ℂ (PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)) :=
  not_finiteDimensional_piLp_fin not_finiteDimensional_lp_int_nat

/-- The ambient diagonal dilation space `PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)` is
separable. -/
theorem separableSpace_piLp_fin_three_lp_int_nat :
    TopologicalSpace.SeparableSpace (PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)) :=
  have := separableSpace_lp_int_nat
  separableSpace_piLp_fin

/-- **Continuous compression of a compact family of strict contractions onto a fixed diagonal
operator.**
Let `K` be a compact topological space, `Z` a separable complex Hilbert space, `r > 0`, and
`D : C(K, Z →L[ℂ] Z)` a continuous family satisfying `‖D t‖ < r` for every `t : K`. Then there
exist a single fixed bounded diagonal operator `D_diag` of norm strictly less than `r` on the
separable infinite-dimensional Hilbert space `PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)`
and a continuous family of isometries `W` such that `D_diag.compression (W t) = D t` for all
`t : K`. -/
theorem exists_continuous_isometry_compression_isDiagonalOperator_of_norm_lt
    {K Z : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z]
    {r : ℝ} (hr : 0 < r) (D : C(K, Z →L[ℂ] Z)) (hD : ∀ t : K, ‖D t‖ < r) :
    ∃ (D_diag : PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2) →L[ℂ]
        PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2))
      (W : C(K, Z →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2))),
      D_diag.IsDiagonalOperator ∧ ‖D_diag‖ < r ∧
        (∀ t : K, Isometry (W t)) ∧ (∀ t : K, D_diag.compression (W t) = D t) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨0, ContinuousMap.const K 0, isDiagonalOperator_zero, by simpa using hr,
      fun t ↦ IsEmpty.elim hK t, fun t ↦ IsEmpty.elim hK t⟩
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    D.continuous.norm.continuousOn
  let m : ℝ := ‖D t₀‖
  have hm_nonneg : 0 ≤ m := norm_nonneg _
  have hm_lt : m < r := hD t₀
  let s : ℝ := (m + r) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_lt : s < r := by dsimp [s]; linarith
  have hm_lt_s : m < s := by dsimp [s]; linarith
  let D' : C(K, Z →L[ℂ] Z) :=
    ⟨fun t ↦ ((s : ℂ)⁻¹) • D t, D.continuous.const_smul ((s : ℂ)⁻¹)⟩
  have hD'_lt : ∀ t : K, ‖D' t‖ < 1 := fun t ↦ by
    change ‖((s : ℂ)⁻¹) • D t‖ < 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hDt : ‖D t‖ < s := (ht₀ (Set.mem_univ t)).trans_lt hm_lt_s
    calc s⁻¹ * ‖D t‖ < s⁻¹ * s := mul_lt_mul_of_pos_left hDt (inv_pos.mpr hs_pos)
      _ = 1 := inv_mul_cancel₀ hs_pos.ne'
  obtain ⟨W₁, hW₁_iso, hW₁_comp⟩ :=
    exists_continuous_isometry_compression_bilateralShift
      isBilateralShiftOfInfiniteMultiplicity_bilateralShiftInfMult D' hD'_lt
  have hε_pos : 0 < (r / s - 1) / 2 := by
    have h1 : 1 < r / s := (one_lt_div hs_pos).mpr hs_lt
    linarith
  have := separableSpace_lp_int_nat
  obtain ⟨D₀, V₀, hD₀_diag, hD₀_norm, hV₀_iso, hV₀_comp⟩ :=
    exists_isometry_compression_isDiagonalOperator_piLpFinThree_of_unitary
      bilateralShiftInfMult_mem_unitary hε_pos
  let D_diag := (s : ℂ) • D₀
  let W : C(K, Z →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)) :=
    ⟨fun t ↦ V₀ ∘L W₁ t, (compL ℂ Z _ _ V₀).continuous.comp W₁.continuous⟩
  refine ⟨D_diag, W, hD₀_diag.smul (s : ℂ), ?_, ?_, ?_⟩
  · change ‖(s : ℂ) • D₀‖ < r
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hbound : s * (1 + (r / s - 1) / 2) = (s + r) / 2 := by field_simp; ring
    calc s * ‖D₀‖ ≤ s * (1 + (r / s - 1) / 2) := mul_le_mul_of_nonneg_left hD₀_norm hs_pos.le
      _ = (s + r) / 2 := hbound
      _ < r := by linarith
  · intro t
    exact hV₀_iso.comp (hW₁_iso t)
  · intro t
    change ((s : ℂ) • D₀).compression (V₀ ∘L W₁ t) = D t
    rw [compression_smul, compression_comp, hV₀_comp, hW₁_comp t]
    change (s : ℂ) • (((s : ℂ)⁻¹) • D t) = D t
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), one_smul]

/-- **Single-operator compression of a strict contraction onto a diagonal operator.**
Every bounded operator `D` of norm `< r` (`0 < r`) on a separable complex Hilbert space `Z` is an
isometric compression of a bounded diagonal operator `D_diag` of norm `< r` on the separable
infinite-dimensional Hilbert space `PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)`. -/
theorem exists_isometry_compression_isDiagonalOperator_of_norm_lt
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z]
    {r : ℝ} (hr : 0 < r) (D : Z →L[ℂ] Z) (hD : ‖D‖ < r) :
    ∃ (D_diag : PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2) →L[ℂ]
        PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2))
      (V : Z →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)),
      D_diag.IsDiagonalOperator ∧ ‖D_diag‖ < r ∧ Isometry V ∧ D_diag.compression V = D := by
  obtain ⟨D_diag, W, hdiag, hnorm, hiso, hcomp⟩ :=
    exists_continuous_isometry_compression_isDiagonalOperator_of_norm_lt hr
      (ContinuousMap.const Unit D) (fun _ ↦ hD)
  exact ⟨D_diag, W (), hdiag, hnorm, hiso (), hcomp ()⟩

end ContinuousDiagonalCompression

/-! ### Section 3: Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete infinite-dimensional non-vacuity witness: `bilateralShiftInfMult` on `ℓ²(ℤ × ℕ, ℂ)`
admits a diagonal dilation of norm at most `3 / 2` on `PiLp 2 (fun _ : Fin 3 ↦ ℓ²(ℤ × ℕ, ℂ))`. -/
theorem exists_diagonal_dilation_bilateralShiftInfMult :
    ∃ (D_diag : PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2) →L[ℂ]
        PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2))
      (V : lp (fun _ : ℤ × ℕ ↦ ℂ) 2 →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)),
      D_diag.IsDiagonalOperator ∧ ‖D_diag‖ ≤ 3 / 2 ∧
        Isometry V ∧ D_diag.compression V = bilateralShiftInfMult := by
  have := separableSpace_lp_int_nat
  obtain ⟨D_diag, V, hdiag, hnorm, hiso, hcomp⟩ :=
    exists_isometry_compression_isDiagonalOperator_piLpFinThree_of_unitary
      bilateralShiftInfMult_mem_unitary (ε := 1 / 2) (by norm_num)
  exact ⟨D_diag, V, hdiag, by linarith, hiso, hcomp⟩

/-- Concrete finite-dimensional non-vacuity witness: the identity operator on
`EuclideanSpace ℂ (Fin 2)` admits a diagonal dilation of norm at most `3 / 2`. -/
theorem exists_diagonal_dilation_one_euclideanFinTwo :
    ∃ (D_diag : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 2)) →L[ℂ]
        PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 2)))
      (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 2))),
      D_diag.IsDiagonalOperator ∧ ‖D_diag‖ ≤ 3 / 2 ∧
        Isometry V ∧
        D_diag.compression V = (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  obtain ⟨D_diag, V, hdiag, hnorm, hiso, hcomp⟩ :=
    exists_isometry_compression_isDiagonalOperator_piLpFinThree_of_unitary
      (unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).one_mem
      (ε := 1 / 2) (by norm_num)
  exact ⟨D_diag, V, hdiag, by linarith, hiso, hcomp⟩

end Witnesses

end ContinuousLinearMap
