module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.MarkovChain.Unichain

/-!
# Fundamental Matrix, Deviation Matrix, Drazin Inverse, and Kemeny's Constant

This module develops the fundamental and deviation matrix theory for finite-state unichain Markov
chains `P : Matrix S S ℝ` (`P.IsUnichain`):

1. **Generalized shifted invertibility**: `IsUnichain.isUnit_one_sub_add_constRow` shows that
   `1 - P + Matrix.of fun _ j ↦ u j` is invertible whenever `∑ j, u j ≠ 0`. Specializing `u`
   establishes invertibility of both the Kemeny–Snell matrix `1 - P + hP.stationaryMatrix` and the
   all-ones rank-one shift `1 - P + Matrix.of fun _ _ ↦ (1 : ℝ)` (and scalar multiples
   `1 - P + c • Matrix.of fun _ _ ↦ (1 : ℝ)` for `c ≠ 0`).
2. **Shifted rank-one Poisson potential identities**: for `E := Matrix.of fun _ _ : S ↦ (1 : ℝ)`,
   we establish `E * (1 - P + E)⁻¹ = hP.stationaryMatrix`, the column-sum identity
   `∑ i, (1 - P + E)⁻¹ i j = hP.stationary j`, the stationary potential normalization
   `∑ j, ((1 - P + E)⁻¹ *ᵥ f) j = hP.stationary ⬝ᵥ f`, and the Poisson equation
   `(1 - P) *ᵥ ((1 - P + E)⁻¹ *ᵥ f) = f - (hP.stationary ⬝ᵥ f) • 1`.
3. **Fundamental matrix, deviation matrix, Drazin inverse, and series representations**:
   `IsUnichain.fundamentalMatrix := (1 - P + hP.stationaryMatrix)⁻¹` and
   `IsUnichain.deviationMatrix := hP.fundamentalMatrix - hP.stationaryMatrix`. We prove the full
   algebraic calculus (`Z *ᵥ 1 = 1`, `π ᵥ* Z = π`, `P * Z = Z * P`, `D *ᵥ 1 = 0`, `π ᵥ* D = 0`,
   `(1 - P) * D = 1 - Π`, `D * (1 - P) = 1 - Π`), the Drazin / group inverse identities
   `D * (1 - P) * D = D` and `(1 - P) * D * (1 - P) = 1 - P`, Poisson potential uniqueness, the
   always-convergent Cesàro representation of `D`, and the convergent Neumann series
   `∑ t < N, (P ^ t - Π) → D` under closed-class or global aperiodicity.
4. **Mean hitting times and Kemeny's constant**: bridging via `MeanHitting.lean`, we prove
   `(κ.meanHittingTime i j).toReal = (Z j j - Z i j) / hP.stationary j = (D j j - D i j) / π j`
   for `j ∈ hP.uniqueClosedClass`, define `IsUnichain.kemenyConstant := Matrix.trace D`, prove
   `kemenyConstant = Matrix.trace Z - 1`, prove invariance of
   `∑ j, (κ.meanHittingTime i j).toReal * π j` over starting states `i` (on `hP.uniqueClosedClass`,
   and globally for irreducible chains), and supply explicit `Fin 2` witnesses (`swapMatrixFinTwo`,
   `absorbentUnichainFinTwo`).

## Main declarations

* `Matrix.IsUnichain.isUnit_one_sub_add_constRow`,
  `Matrix.IsUnichain.isUnit_one_sub_add_stationaryMatrix`,
  `Matrix.IsUnichain.isUnit_one_sub_add_ones`,
  `Matrix.IsUnichain.isUnit_one_sub_add_smul_ones`.
* `Matrix.IsUnichain.ones_mul_one_sub_add_ones_inv`,
  `Matrix.IsUnichain.sum_one_sub_add_ones_inv_col`,
  `Matrix.IsUnichain.sum_one_sub_add_ones_inv_mulVec`,
  `Matrix.IsUnichain.one_sub_mulVec_one_sub_add_ones_inv_mulVec`.
* `Matrix.IsUnichain.fundamentalMatrix`, `Matrix.IsUnichain.deviationMatrix`,
  `Matrix.IsUnichain.one_sub_mul_deviationMatrix`,
  `Matrix.IsUnichain.deviationMatrix_mul_one_sub`,
  `Matrix.IsUnichain.deviationMatrix_mul_one_sub_mul_deviationMatrix`,
  `Matrix.IsUnichain.one_sub_mul_deviationMatrix_mul_one_sub`,
  `Matrix.IsUnichain.one_sub_mulVec_deviationMatrix_mulVec`,
  `Matrix.IsUnichain.tendsto_cesaro_sum_pow_sub_stationaryMatrix`,
  `Matrix.IsUnichain.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass`.
* `Matrix.IsUnichain.toReal_meanHittingTime_eq_fundamentalMatrix`,
  `Matrix.IsUnichain.toReal_meanHittingTime_eq_deviationMatrix`,
  `Matrix.IsUnichain.kemenyConstant`,
  `Matrix.IsUnichain.sum_toReal_meanHittingTime_mul_stationary_of_isIrreducible`,
  `Matrix.IsUnichain.sum_positiveMeanHittingTime_mul_stationary_of_isIrreducible`.

## References

* Li Xia, Shuai Ma, *Global Algorithms for Mean-Variance Optimization in Markov Decision
  Processes*, arXiv:2302.13710 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology ENNReal

namespace Matrix

section ShiftedInvertibility

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma stationary_vecMul_one_sub {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationary ᵥ* (1 - P) = 0 := by
  ext j
  simp only [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, Pi.zero_apply]
  exact sub_eq_zero.mpr (congrFun hP.isStationaryMeasure_stationary j).symm

private lemma stationary_vecMul_constRow {P : Matrix S S ℝ} (hP : P.IsUnichain) (u : S → ℝ) :
    hP.stationary ᵥ* (Matrix.of fun _ j ↦ u j) = u := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, ← Finset.sum_mul,
    hP.isProbDist_stationary.sum_eq_one, one_mul]

/-- **Generalized shifted invertibility for finite unichains.** For any row vector `u : S → ℝ` with
nonzero total mass `∑ j, u j ≠ 0`, the rank-one shifted matrix `1 - P + Matrix.of fun _ j ↦ u j`
is invertible. -/
theorem IsUnichain.isUnit_one_sub_add_constRow {P : Matrix S S ℝ} (hP : P.IsUnichain)
    {u : S → ℝ} (hu : ∑ j : S, u j ≠ 0) :
    IsUnit (1 - P + Matrix.of fun _ j ↦ u j) := by
  let U : Matrix S S ℝ := Matrix.of fun _ j ↦ u j
  let A : Matrix S S ℝ := 1 - P + U
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hEq
  rw [← sub_eq_zero]
  set v := v₁ - v₂
  have hvA : A *ᵥ v = 0 := by
    rw [Matrix.mulVec_sub, hEq, sub_self]
  have hstat_A : hP.stationary ᵥ* A = u := by
    rw [Matrix.vecMul_add, stationary_vecMul_one_sub hP, zero_add, stationary_vecMul_constRow hP]
  have huv : u ⬝ᵥ v = 0 := by
    calc u ⬝ᵥ v = (hP.stationary ᵥ* A) ⬝ᵥ v := by rw [hstat_A]
      _ = hP.stationary ⬝ᵥ (A *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = 0 := by rw [hvA, dotProduct_zero]
  have hUv : U *ᵥ v = 0 := by
    ext i
    simpa [U, Matrix.mulVec, dotProduct] using huv
  have hPv : P *ᵥ v = v := by
    have h1Pv : (1 - P) *ᵥ v = 0 := by
      have hsum : (1 - P) *ᵥ v + U *ᵥ v = A *ᵥ v := (Matrix.add_mulVec (1 - P) U v).symm
      rw [hvA, hUv, add_zero] at hsum
      exact hsum
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1Pv
    exact h1Pv.symm
  have hpow_v (t : ℕ) : (P ^ t) *ᵥ v = v := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hPv]
  have hces_v (N : ℕ) (hN : 1 ≤ N) :
      ((1 / (N : ℝ)) • ∑ t ∈ Finset.range N, P ^ t) *ᵥ v = v := by
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp_rw [hpow_v, Finset.sum_const, Finset.card_range]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Nat.cast_smul_eq_nsmul ℝ N v, smul_smul, one_div, inv_mul_cancel₀ hN0, one_smul]
  have hlim_mulVec :
      Tendsto (fun N : ℕ ↦ ((1 / (N : ℝ)) • ∑ t ∈ Finset.range N, P ^ t) *ᵥ v)
        atTop (𝓝 (hP.stationaryMatrix *ᵥ v)) := by
    rw [tendsto_pi_nhds]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hP.tendsto_cesaro_pow_matrix i) j).mul
        (tendsto_const_nhds (x := v j)))
  have hv_stat : hP.stationaryMatrix *ᵥ v = v :=
    tendsto_nhds_unique hlim_mulVec
      (tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN ↦ hces_v N hN)
  have hconst : ∀ i : S, v i = hP.stationary ⬝ᵥ v := fun i ↦ by
    have := congrFun hv_stat i
    simpa [Matrix.mulVec, dotProduct] using this.symm
  have hdot_mul : (∑ j : S, u j) * (hP.stationary ⬝ᵥ v) = 0 := by
    have hsum : u ⬝ᵥ v = ∑ j : S, u j * (hP.stationary ⬝ᵥ v) := by
      change ∑ j : S, u j * v j = _
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hconst j]
    rw [← Finset.sum_mul] at hsum
    linarith
  have hzero : hP.stationary ⬝ᵥ v = 0 := (mul_eq_zero.mp hdot_mul).resolve_left hu
  ext i
  rw [hconst i, hzero, Pi.zero_apply]

/-- Invertibility of the Kemeny–Snell shifted matrix `1 - P + hP.stationaryMatrix`. -/
theorem IsUnichain.isUnit_one_sub_add_stationaryMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    IsUnit (1 - P + hP.stationaryMatrix) := by
  have hsum : ∑ j : S, hP.stationary j ≠ 0 := by
    rw [hP.isProbDist_stationary.sum_eq_one]
    exact one_ne_zero
  simpa only [IsUnichain.stationaryMatrix_def] using hP.isUnit_one_sub_add_constRow hsum

/-- Invertibility of the rank-one all-ones shifted matrix `1 - P + Matrix.of fun _ _ ↦ (1 : ℝ)`. -/
theorem IsUnichain.isUnit_one_sub_add_ones {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    IsUnit (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ)) := by
  have : Nonempty S := hP.nonempty
  have hsum : ∑ _j : S, (1 : ℝ) ≠ 0 := by
    simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  exact hP.isUnit_one_sub_add_constRow hsum

/-- Invertibility of `1 - P + c • Matrix.of fun _ _ ↦ (1 : ℝ)` for every nonzero `c : ℝ`. -/
theorem IsUnichain.isUnit_one_sub_add_smul_ones {P : Matrix S S ℝ} (hP : P.IsUnichain) {c : ℝ}
    (hc : c ≠ 0) : IsUnit (1 - P + c • Matrix.of fun _ _ : S ↦ (1 : ℝ)) := by
  have : Nonempty S := hP.nonempty
  have hsum : ∑ _j : S, c ≠ 0 := by
    simp [hc, Fintype.card_ne_zero]
  have hmat : (c • Matrix.of fun _ _ : S ↦ (1 : ℝ)) = Matrix.of fun _ _ : S ↦ c := by
    ext i j; simp
  rw [hmat]
  exact hP.isUnit_one_sub_add_constRow hsum

end ShiftedInvertibility

section ShiftedOnesIdentities

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `hP.stationary ᵥ* (1 - P + eeᵀ) = 1`. -/
theorem IsUnichain.stationary_vecMul_one_sub_add_ones {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationary ᵥ* (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ)) = 1 := by
  rw [Matrix.vecMul_add, stationary_vecMul_one_sub hP, zero_add,
    stationary_vecMul_constRow hP (fun _ ↦ 1)]
  rfl

/-- `hP.stationaryMatrix * (1 - P + eeᵀ) = eeᵀ`. -/
theorem IsUnichain.stationaryMatrix_mul_one_sub_add_ones {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationaryMatrix * (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ)) =
      Matrix.of fun _ _ : S ↦ (1 : ℝ) := by
  ext i j
  rw [Matrix.mul_apply]
  have hrow := congrFun hP.stationary_vecMul_one_sub_add_ones j
  simpa [Matrix.vecMul, dotProduct] using hrow

/-- Right inverse identity `(1 - P + eeᵀ) * (1 - P + eeᵀ)⁻¹ = 1`. -/
theorem IsUnichain.one_sub_add_ones_mul_inv {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ)) *
      (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP.isUnit_one_sub_add_ones)

/-- Left inverse identity `(1 - P + eeᵀ)⁻¹ * (1 - P + eeᵀ) = 1`. -/
theorem IsUnichain.inv_mul_one_sub_add_ones {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *
      (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ)) = 1 :=
  Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP.isUnit_one_sub_add_ones)

/-- `eeᵀ * (1 - P + eeᵀ)⁻¹ = Π`. -/
theorem IsUnichain.ones_mul_one_sub_add_ones_inv {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    (Matrix.of fun _ _ : S ↦ (1 : ℝ)) *
      (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ = hP.stationaryMatrix := by
  calc (Matrix.of fun _ _ : S ↦ (1 : ℝ)) * (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹
      = (hP.stationaryMatrix * (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))) *
          (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ := by
          rw [hP.stationaryMatrix_mul_one_sub_add_ones]
    _ = hP.stationaryMatrix *
          ((1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ)) *
            (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹) := Matrix.mul_assoc _ _ _
    _ = hP.stationaryMatrix := by rw [hP.one_sub_add_ones_mul_inv, Matrix.mul_one]

/-- Each column sum of `(1 - P + eeᵀ)⁻¹` equals the stationary probability `hP.stationary j`. -/
theorem IsUnichain.sum_one_sub_add_ones_inv_col {P : Matrix S S ℝ} (hP : P.IsUnichain) (j : S) :
    ∑ i : S, (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ i j = hP.stationary j := by
  have : Nonempty S := hP.nonempty
  obtain ⟨i₀⟩ := ‹Nonempty S›
  have h := congrFun (congrFun hP.ones_mul_one_sub_add_ones_inv i₀) j
  simpa [Matrix.mul_apply] using h

/-- Stationary normalization of the Poisson potential `(1 - P + eeᵀ)⁻¹ *ᵥ f`:
`∑ j, ((1 - P + eeᵀ)⁻¹ *ᵥ f) j = hP.stationary ⬝ᵥ f`. -/
theorem IsUnichain.sum_one_sub_add_ones_inv_mulVec {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (f : S → ℝ) :
    ∑ j : S, ((1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *ᵥ f) j = hP.stationary ⬝ᵥ f := by
  let B : Matrix S S ℝ := 1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ)
  calc ∑ j : S, (B⁻¹ *ᵥ f) j
      = (1 : S → ℝ) ⬝ᵥ (B⁻¹ *ᵥ f) := by simp [dotProduct]
    _ = (hP.stationary ᵥ* B) ⬝ᵥ (B⁻¹ *ᵥ f) := by rw [hP.stationary_vecMul_one_sub_add_ones]
    _ = hP.stationary ⬝ᵥ (B *ᵥ (B⁻¹ *ᵥ f)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = hP.stationary ⬝ᵥ f := by rw [Matrix.mulVec_mulVec, hP.one_sub_add_ones_mul_inv,
        Matrix.one_mulVec]

/-- `(1 - P) * (1 - P + eeᵀ)⁻¹ = 1 - hP.stationaryMatrix`. -/
theorem IsUnichain.one_sub_mul_one_sub_add_ones_inv {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    (1 - P) * (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ = 1 - hP.stationaryMatrix := by
  let E : Matrix S S ℝ := Matrix.of fun _ _ : S ↦ (1 : ℝ)
  calc (1 - P) * (1 - P + E)⁻¹
      = ((1 - P + E) - E) * (1 - P + E)⁻¹ := by rw [add_sub_cancel_right]
    _ = (1 - P + E) * (1 - P + E)⁻¹ - E * (1 - P + E)⁻¹ := Matrix.sub_mul _ _ _
    _ = 1 - hP.stationaryMatrix := by
        rw [hP.one_sub_add_ones_mul_inv, hP.ones_mul_one_sub_add_ones_inv]

/-- **Poisson potential equation for `(1 - P + eeᵀ)⁻¹`:**
`(1 - P) *ᵥ ((1 - P + eeᵀ)⁻¹ *ᵥ f) = f - (hP.stationary ⬝ᵥ f) • 1`. -/
theorem IsUnichain.one_sub_mulVec_one_sub_add_ones_inv_mulVec {P : Matrix S S ℝ}
    (hP : P.IsUnichain) (f : S → ℝ) :
    (1 - P) *ᵥ ((1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *ᵥ f) =
      f - (hP.stationary ⬝ᵥ f) • (1 : S → ℝ) := by
  rw [Matrix.mulVec_mulVec, hP.one_sub_mul_one_sub_add_ones_inv, Matrix.sub_mulVec,
    Matrix.one_mulVec]
  ext i
  simp [Matrix.mulVec, dotProduct]

end ShiftedOnesIdentities

section FundamentalAndDeviation

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The **Kemeny–Snell fundamental matrix** `Z = (1 - P + Π)⁻¹` of a finite unichain `P`. -/
noncomputable def IsUnichain.fundamentalMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    Matrix S S ℝ :=
  (1 - P + hP.stationaryMatrix)⁻¹

/-- Definitional equality for `IsUnichain.fundamentalMatrix`. -/
theorem IsUnichain.fundamentalMatrix_def {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.fundamentalMatrix = (1 - P + hP.stationaryMatrix)⁻¹ :=
  rfl

/-- The **deviation matrix** (Drazin inverse of `1 - P`) `D = Z - Π` of a finite unichain `P`. -/
noncomputable def IsUnichain.deviationMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    Matrix S S ℝ :=
  hP.fundamentalMatrix - hP.stationaryMatrix

/-- Definitional equality for `IsUnichain.deviationMatrix`. -/
theorem IsUnichain.deviationMatrix_def {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.deviationMatrix = hP.fundamentalMatrix - hP.stationaryMatrix :=
  rfl

/-- `(1 - P + Π) * Z = 1`. -/
@[simp]
theorem IsUnichain.one_sub_add_stationaryMatrix_mul_fundamentalMatrix {P : Matrix S S ℝ}
    (hP : P.IsUnichain) :
    (1 - P + hP.stationaryMatrix) * hP.fundamentalMatrix = 1 :=
  Matrix.mul_nonsing_inv _
    (Matrix.isUnit_iff_isUnit_det _ |>.mp hP.isUnit_one_sub_add_stationaryMatrix)

/-- `Z * (1 - P + Π) = 1`. -/
@[simp]
theorem IsUnichain.fundamentalMatrix_mul_one_sub_add_stationaryMatrix {P : Matrix S S ℝ}
    (hP : P.IsUnichain) :
    hP.fundamentalMatrix * (1 - P + hP.stationaryMatrix) = 1 :=
  Matrix.nonsing_inv_mul _
    (Matrix.isUnit_iff_isUnit_det _ |>.mp hP.isUnit_one_sub_add_stationaryMatrix)

/-- `(1 - P + Π) *ᵥ 1 = 1`. -/
private lemma one_sub_add_stationaryMatrix_mulVec_one {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    (1 - P + hP.stationaryMatrix) *ᵥ (1 : S → ℝ) = 1 := by
  have hP1 : P *ᵥ (1 : S → ℝ) = 1 := by
    ext i; simp [Matrix.mulVec, dotProduct, hP.isStochasticMatrix.row_sum i]
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hP1, sub_self, zero_add,
    hP.stationaryMatrix_mulVec_one]

/-- `hP.stationary ᵥ* (1 - P + Π) = hP.stationary`. -/
private lemma stationary_vecMul_one_sub_add_stationaryMatrix {P : Matrix S S ℝ}
    (hP : P.IsUnichain) :
    hP.stationary ᵥ* (1 - P + hP.stationaryMatrix) = hP.stationary := by
  rw [Matrix.vecMul_add, stationary_vecMul_one_sub hP, zero_add,
    IsUnichain.stationaryMatrix_def, stationary_vecMul_constRow hP]

/-- `Z *ᵥ 1 = 1`. -/
@[simp]
theorem IsUnichain.fundamentalMatrix_mulVec_one {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.fundamentalMatrix *ᵥ (1 : S → ℝ) = 1 := by
  calc hP.fundamentalMatrix *ᵥ 1
      = hP.fundamentalMatrix *ᵥ ((1 - P + hP.stationaryMatrix) *ᵥ 1) := by
          rw [one_sub_add_stationaryMatrix_mulVec_one hP]
    _ = (hP.fundamentalMatrix * (1 - P + hP.stationaryMatrix)) *ᵥ 1 :=
        Matrix.mulVec_mulVec _ _ _
    _ = 1 := by rw [hP.fundamentalMatrix_mul_one_sub_add_stationaryMatrix, Matrix.one_mulVec]

/-- Row sums of `Z` equal `1`: `∑ j, Z i j = 1`. -/
theorem IsUnichain.sum_fundamentalMatrix_row {P : Matrix S S ℝ} (hP : P.IsUnichain) (i : S) :
    ∑ j : S, hP.fundamentalMatrix i j = 1 := by
  simpa [Matrix.mulVec, dotProduct] using congrFun hP.fundamentalMatrix_mulVec_one i

/-- `hP.stationary ᵥ* Z = hP.stationary`. -/
@[simp]
theorem IsUnichain.stationary_vecMul_fundamentalMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationary ᵥ* hP.fundamentalMatrix = hP.stationary := by
  calc hP.stationary ᵥ* hP.fundamentalMatrix
      = (hP.stationary ᵥ* (1 - P + hP.stationaryMatrix)) ᵥ* hP.fundamentalMatrix := by
          rw [stationary_vecMul_one_sub_add_stationaryMatrix hP]
    _ = hP.stationary ᵥ* ((1 - P + hP.stationaryMatrix) * hP.fundamentalMatrix) :=
        Matrix.vecMul_vecMul _ _ _
    _ = hP.stationary := by
        rw [hP.one_sub_add_stationaryMatrix_mul_fundamentalMatrix, Matrix.vecMul_one]

/-- `Z * Π = Π`. -/
@[simp]
theorem IsUnichain.fundamentalMatrix_mul_stationaryMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.fundamentalMatrix * hP.stationaryMatrix = hP.stationaryMatrix := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [stationaryMatrix_apply, ← Finset.sum_mul, hP.sum_fundamentalMatrix_row i, one_mul]

/-- `Π * Z = Π`. -/
@[simp]
theorem IsUnichain.stationaryMatrix_mul_fundamentalMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationaryMatrix * hP.fundamentalMatrix = hP.stationaryMatrix := by
  ext i j
  rw [Matrix.mul_apply]
  simpa [Matrix.vecMul, dotProduct] using congrFun hP.stationary_vecMul_fundamentalMatrix j

/-- `P` commutes with `hP.fundamentalMatrix`: `P * Z = Z * P`. -/
theorem IsUnichain.mul_fundamentalMatrix_comm {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    P * hP.fundamentalMatrix = hP.fundamentalMatrix * P := by
  have hcomm : P * (1 - P + hP.stationaryMatrix) = (1 - P + hP.stationaryMatrix) * P := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, hP.mul_stationaryMatrix,
      hP.stationaryMatrix_mul]
  calc P * hP.fundamentalMatrix
      = (hP.fundamentalMatrix * (1 - P + hP.stationaryMatrix)) * (P * hP.fundamentalMatrix) := by
          rw [hP.fundamentalMatrix_mul_one_sub_add_stationaryMatrix, Matrix.one_mul]
    _ = hP.fundamentalMatrix * (((1 - P + hP.stationaryMatrix) * P) * hP.fundamentalMatrix) := by
          simp only [Matrix.mul_assoc]
    _ = hP.fundamentalMatrix * ((P * (1 - P + hP.stationaryMatrix)) * hP.fundamentalMatrix) := by
          rw [hcomm]
    _ = hP.fundamentalMatrix * P := by
          simp only [Matrix.mul_assoc, hP.one_sub_add_stationaryMatrix_mul_fundamentalMatrix,
            Matrix.mul_one]

/-- `(1 - P) * Z = 1 - Π`. -/
@[simp]
theorem IsUnichain.one_sub_mul_fundamentalMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    (1 - P) * hP.fundamentalMatrix = 1 - hP.stationaryMatrix := by
  have h := hP.one_sub_add_stationaryMatrix_mul_fundamentalMatrix
  rw [Matrix.add_mul, hP.stationaryMatrix_mul_fundamentalMatrix] at h
  exact eq_sub_of_add_eq h

/-- `Z * (1 - P) = 1 - Π`. -/
@[simp]
theorem IsUnichain.fundamentalMatrix_mul_one_sub {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.fundamentalMatrix * (1 - P) = 1 - hP.stationaryMatrix := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← hP.mul_fundamentalMatrix_comm]
  nth_rw 1 [← Matrix.one_mul hP.fundamentalMatrix]
  rw [← Matrix.sub_mul, hP.one_sub_mul_fundamentalMatrix]

/-- `D *ᵥ 1 = 0`. -/
@[simp]
theorem IsUnichain.deviationMatrix_mulVec_one {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.deviationMatrix *ᵥ (1 : S → ℝ) = 0 := by
  rw [IsUnichain.deviationMatrix_def, Matrix.sub_mulVec, hP.fundamentalMatrix_mulVec_one,
    hP.stationaryMatrix_mulVec_one, sub_self]

/-- Row sums of `D` equal `0`: `∑ j, D i j = 0`. -/
theorem IsUnichain.sum_deviationMatrix_row {P : Matrix S S ℝ} (hP : P.IsUnichain) (i : S) :
    ∑ j : S, hP.deviationMatrix i j = 0 := by
  simpa [Matrix.mulVec, dotProduct] using congrFun hP.deviationMatrix_mulVec_one i

/-- `hP.stationary ᵥ* D = 0`. -/
@[simp]
theorem IsUnichain.stationary_vecMul_deviationMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationary ᵥ* hP.deviationMatrix = 0 := by
  rw [IsUnichain.deviationMatrix_def, Matrix.vecMul_sub, hP.stationary_vecMul_fundamentalMatrix,
    IsUnichain.stationaryMatrix_def, stationary_vecMul_constRow hP, sub_self]

/-- `D * Π = 0`. -/
@[simp]
theorem IsUnichain.deviationMatrix_mul_stationaryMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.deviationMatrix * hP.stationaryMatrix = 0 := by
  rw [IsUnichain.deviationMatrix_def, Matrix.sub_mul, hP.fundamentalMatrix_mul_stationaryMatrix,
    hP.stationaryMatrix_mul_self, sub_self]

/-- `Π * D = 0`. -/
@[simp]
theorem IsUnichain.stationaryMatrix_mul_deviationMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationaryMatrix * hP.deviationMatrix = 0 := by
  rw [IsUnichain.deviationMatrix_def, Matrix.mul_sub, hP.stationaryMatrix_mul_fundamentalMatrix,
    hP.stationaryMatrix_mul_self, sub_self]

/-- `P * D = D * P`. -/
theorem IsUnichain.mul_deviationMatrix_comm {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    P * hP.deviationMatrix = hP.deviationMatrix * P := by
  rw [IsUnichain.deviationMatrix_def, Matrix.mul_sub, Matrix.sub_mul, hP.mul_fundamentalMatrix_comm,
    hP.mul_stationaryMatrix, hP.stationaryMatrix_mul]

/-- `(1 - P) * D = 1 - Π`. -/
@[simp]
theorem IsUnichain.one_sub_mul_deviationMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    (1 - P) * hP.deviationMatrix = 1 - hP.stationaryMatrix := by
  rw [IsUnichain.deviationMatrix_def, Matrix.mul_sub, hP.one_sub_mul_fundamentalMatrix,
    Matrix.sub_mul, Matrix.one_mul, hP.mul_stationaryMatrix, sub_self, sub_zero]

/-- `D * (1 - P) = 1 - Π`. -/
@[simp]
theorem IsUnichain.deviationMatrix_mul_one_sub {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.deviationMatrix * (1 - P) = 1 - hP.stationaryMatrix := by
  rw [IsUnichain.deviationMatrix_def, Matrix.sub_mul, hP.fundamentalMatrix_mul_one_sub,
    Matrix.mul_sub, Matrix.mul_one, hP.stationaryMatrix_mul, sub_self, sub_zero]

/-- **Drazin inverse equation 2:** `D * (1 - P) * D = D`. -/
theorem IsUnichain.deviationMatrix_mul_one_sub_mul_deviationMatrix {P : Matrix S S ℝ}
    (hP : P.IsUnichain) :
    hP.deviationMatrix * (1 - P) * hP.deviationMatrix = hP.deviationMatrix := by
  rw [hP.deviationMatrix_mul_one_sub, Matrix.sub_mul, Matrix.one_mul,
    hP.stationaryMatrix_mul_deviationMatrix, sub_zero]

/-- **Drazin / group inverse equation 1:** `(1 - P) * D * (1 - P) = 1 - P`. -/
theorem IsUnichain.one_sub_mul_deviationMatrix_mul_one_sub {P : Matrix S S ℝ}
    (hP : P.IsUnichain) :
    (1 - P) * hP.deviationMatrix * (1 - P) = 1 - P := by
  rw [hP.one_sub_mul_deviationMatrix, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, hP.stationaryMatrix_mul, sub_self, sub_zero]

/-- Expressing the deviation matrix via the shifted all-ones inverse:
`D = (1 - Π) * (1 - P + eeᵀ)⁻¹`. -/
theorem IsUnichain.deviationMatrix_eq_one_sub_stationaryMatrix_mul_one_sub_add_ones_inv
    {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.deviationMatrix =
      (1 - hP.stationaryMatrix) * (1 - P + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ := by
  let E : Matrix S S ℝ := Matrix.of fun _ _ : S ↦ (1 : ℝ)
  have hDE : hP.deviationMatrix * E = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simpa [E] using hP.sum_deviationMatrix_row i
  have hDB : hP.deviationMatrix * (1 - P + E) = 1 - hP.stationaryMatrix := by
    rw [Matrix.mul_add, hP.deviationMatrix_mul_one_sub, hDE, add_zero]
  calc hP.deviationMatrix
      = hP.deviationMatrix * ((1 - P + E) * (1 - P + E)⁻¹) := by
          rw [hP.one_sub_add_ones_mul_inv, Matrix.mul_one]
    _ = (hP.deviationMatrix * (1 - P + E)) * (1 - P + E)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = (1 - hP.stationaryMatrix) * (1 - P + E)⁻¹ := by rw [hDB]

/-- **Poisson equation for the deviation matrix:** `(1 - P) *ᵥ (D *ᵥ f) = f - (π ⬝ᵥ f) • 1`. -/
theorem IsUnichain.one_sub_mulVec_deviationMatrix_mulVec {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (f : S → ℝ) :
    (1 - P) *ᵥ (hP.deviationMatrix *ᵥ f) = f - (hP.stationary ⬝ᵥ f) • (1 : S → ℝ) := by
  rw [Matrix.mulVec_mulVec, hP.one_sub_mul_deviationMatrix, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- **Uniqueness of Poisson potentials modulo constants:** if `(1 - P) *ᵥ h = f - (π ⬝ᵥ f) • 1`,
then `h = D *ᵥ f + (hP.stationary ⬝ᵥ h) • 1`. -/
theorem IsUnichain.eq_deviationMatrix_mulVec_add_smul_one_of_one_sub_mulVec {P : Matrix S S ℝ}
    (hP : P.IsUnichain) {h f : S → ℝ} (hh : (1 - P) *ᵥ h = f - (hP.stationary ⬝ᵥ f) • 1) :
    h = hP.deviationMatrix *ᵥ f + (hP.stationary ⬝ᵥ h) • (1 : S → ℝ) := by
  have hD : hP.deviationMatrix *ᵥ ((1 - P) *ᵥ h) = hP.deviationMatrix *ᵥ f := by
    rw [hh, Matrix.mulVec_sub, Matrix.mulVec_smul, hP.deviationMatrix_mulVec_one, smul_zero,
      sub_zero]
  rw [Matrix.mulVec_mulVec, hP.deviationMatrix_mul_one_sub, Matrix.sub_mulVec,
    Matrix.one_mulVec] at hD
  have hstat_h : hP.stationaryMatrix *ᵥ h = (hP.stationary ⬝ᵥ h) • (1 : S → ℝ) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [hstat_h] at hD
  exact eq_add_of_sub_eq hD

/-- Finite telescoping identity: `D * (1 - P ^ N) = ∑ t < N, (P ^ t - Π)`. -/
theorem IsUnichain.deviationMatrix_mul_one_sub_pow {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (N : ℕ) :
    hP.deviationMatrix * (1 - P ^ N) =
      ∑ t ∈ Finset.range N, (P ^ t - hP.stationaryMatrix) := by
  have htel : (1 - P) * (∑ t ∈ Finset.range N, (P ^ t - hP.stationaryMatrix)) = 1 - P ^ N := by
    rw [Matrix.mul_sum]
    have hterm (t : ℕ) :
        (1 - P) * (P ^ t - hP.stationaryMatrix) = P ^ t - P ^ (t + 1) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, pow_succ', Matrix.sub_mul,
        Matrix.one_mul, hP.mul_stationaryMatrix, sub_self, sub_zero]
    simp_rw [hterm]
    exact Finset.sum_range_sub' (fun t ↦ P ^ t) N
  have hmul : hP.deviationMatrix * ((1 - P) * ∑ t ∈ Finset.range N, (P ^ t - hP.stationaryMatrix)) =
      (1 - hP.stationaryMatrix) * ∑ t ∈ Finset.range N, (P ^ t - hP.stationaryMatrix) := by
    rw [← Matrix.mul_assoc, hP.deviationMatrix_mul_one_sub]
  rw [htel] at hmul
  rw [hmul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sum]
  have hzero (t : ℕ) : hP.stationaryMatrix * (P ^ t - hP.stationaryMatrix) = 0 := by
    rw [Matrix.mul_sub, hP.stationaryMatrix_mul_pow, hP.stationaryMatrix_mul_self, sub_self]
  simp [hzero]

/-- **Cesàro representation of the deviation matrix (valid for all finite unichains, including
periodic chains):** `(1 / N) • ∑ n < N, ∑ t < n, (P ^ t - Π) → D`. -/
theorem IsUnichain.tendsto_cesaro_sum_pow_sub_stationaryMatrix {P : Matrix S S ℝ}
    (hP : P.IsUnichain) :
    Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) • ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range n, (P ^ t - hP.stationaryMatrix))
      atTop (𝓝 hP.deviationMatrix) := by
  have hid (N : ℕ) (hN : 1 ≤ N) :
      (1 / (N : ℝ)) • ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range n, (P ^ t - hP.stationaryMatrix) =
        hP.deviationMatrix * (1 - (1 / (N : ℝ)) • ∑ n ∈ Finset.range N, P ^ n) := by
    simp_rw [← hP.deviationMatrix_mul_one_sub_pow]
    rw [← Matrix.mul_sum, ← Matrix.mul_smul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, smul_sub]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Nat.cast_smul_eq_nsmul ℝ N (1 : Matrix S S ℝ), smul_smul, one_div,
      inv_mul_cancel₀ hN0, one_smul]
  have hlim : Tendsto (fun N : ℕ ↦
      hP.deviationMatrix * (1 - (1 / (N : ℝ)) • ∑ n ∈ Finset.range N, P ^ n))
      atTop (𝓝 (hP.deviationMatrix * (1 - hP.stationaryMatrix))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    exact (tendsto_const_nhds (x := hP.deviationMatrix i k)).mul
      ((tendsto_const_nhds (x := if k = j then (1 : ℝ) else 0)).sub
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hP.tendsto_cesaro_pow_matrix k) j))
  have hlim' := hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hid N hN).symm⟩)
  simpa [Matrix.mul_sub, Matrix.mul_one, hP.deviationMatrix_mul_stationaryMatrix] using hlim'

/-- **Neumann series representation under closed-class aperiodicity:**
`∑ t < N, (P ^ t - Π) → D` as `N → ∞`. -/
theorem IsUnichain.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass
    {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (hAp : ∀ x ∈ hP.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x) :
    Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, (P ^ t - hP.stationaryMatrix))
      atTop (𝓝 hP.deviationMatrix) := by
  simp_rw [← hP.deviationMatrix_mul_one_sub_pow]
  have hlim : Tendsto (fun N : ℕ ↦ hP.deviationMatrix * (1 - P ^ N))
      atTop (𝓝 (hP.deviationMatrix * (1 - hP.stationaryMatrix))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    exact (tendsto_const_nhds (x := hP.deviationMatrix i k)).mul
      ((tendsto_const_nhds (x := if k = j then (1 : ℝ) else 0)).sub
        (hP.tendsto_pow_of_isAperiodic_on_closedClass hAp k j))
  simpa [Matrix.mul_sub, Matrix.mul_one, hP.deviationMatrix_mul_stationaryMatrix] using hlim

/-- **Neumann series representation for globally aperiodic finite unichains:**
`Π + ∑ t < N, (P ^ t - Π) → Z` as `N → ∞`. -/
theorem IsUnichain.tendsto_stationary_add_sum_pow_sub_of_isAperiodic
    {P : Matrix S S ℝ} (hP : P.IsUnichain) (hAp : P.IsAperiodic) :
    Tendsto (fun N : ℕ ↦
      hP.stationaryMatrix + ∑ t ∈ Finset.range N, (P ^ t - hP.stationaryMatrix))
      atTop (𝓝 hP.fundamentalMatrix) := by
  have hsum := (tendsto_const_nhds (x := hP.stationaryMatrix)).add
    (hP.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass
      (fun x _ ↦ (isAperiodic_iff P).mp hAp x))
  simpa [IsUnichain.deviationMatrix_def, add_sub_cancel] using hsum

end FundamentalAndDeviation

section HittingTimesAndKemeny

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For every state `j ∈ hP.uniqueClosedClass`, the mean hitting time from any starting state `i`
to `{j}` is finite and equals `(Z j j - Z i j) / hP.stationary j`. -/
theorem IsUnichain.toReal_meanHittingTime_eq_fundamentalMatrix [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P.IsUnichain) (i : S) {j : S}
    (hj : j ∈ hP.uniqueClosedClass) :
    let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)
    κ.meanHittingTime i j ≠ ⊤ ∧
      (κ.meanHittingTime i j).toReal =
        (hP.fundamentalMatrix j j - hP.fundamentalMatrix i j) / hP.stationary j := by
  let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)
  have hπj : 0 < hP.stationary j := (hP.stationary_pos_iff_mem_uniqueClosedClass j).mpr hj
  let m : S → ℝ := fun x ↦
    (hP.fundamentalMatrix j j - hP.fundamentalMatrix x j) / hP.stationary j
  have hm_zero : m j = 0 := by simp [m]
  have hm_step : ∀ x ≠ j, m x = 1 + ∑ k : S, P x k * m k := fun x hxj ↦ by
    have hZ := congrFun (congrFun hP.one_sub_mul_fundamentalMatrix x) j
    have hZ' : hP.fundamentalMatrix x j - ∑ k : S, P x k * hP.fundamentalMatrix k j =
        -hP.stationary j := by
      simpa [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, hxj, sub_mul,
        Finset.sum_sub_distrib] using hZ
    have hsum1 : ∑ k : S, P x k = 1 := hP.isStochasticMatrix.row_sum x
    have hsum_split : ∑ k : S, P x k * (hP.fundamentalMatrix j j - hP.fundamentalMatrix k j) =
        hP.fundamentalMatrix j j - ∑ k : S, P x k * hP.fundamentalMatrix k j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    simp only [m, mul_div_assoc', ← Finset.sum_div, one_add_div hπj.ne']
    rw [hsum_split]
    congr 1
    linarith
  have hm_nonneg : ∀ x : S, 0 ≤ m x := by
    by_contra hneg
    push Not at hneg
    have : Nonempty S := hP.nonempty
    obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
    have hx₀_lt : m x₀ < 0 := by
      obtain ⟨y, hy⟩ := hneg
      exact (hx₀_min y (Finset.mem_univ y)).trans_lt hy
    have hx₀_ne : x₀ ≠ j := fun h ↦ by rw [h, hm_zero] at hx₀_lt; exact lt_irrefl 0 hx₀_lt
    have hstep := hm_step x₀ hx₀_ne
    have hge : 1 + m x₀ ≤ 1 + ∑ k : S, P x₀ k * m k := by
      have hsum_le : m x₀ ≤ ∑ k : S, P x₀ k * m k := by
        calc m x₀ = ∑ k : S, P x₀ k * m x₀ := by
              rw [← Finset.sum_mul, hP.isStochasticMatrix.row_sum x₀, one_mul]
          _ ≤ ∑ k : S, P x₀ k * m k := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hx₀_min k (Finset.mem_univ k))
                (hP.isStochasticMatrix.nonneg x₀ k)
      linarith
    linarith
  let g : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (m x)
  have hg_meas : Measurable g := measurable_of_finite g
  have hg_fin : ∀ x, g x ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hg_zero : ∀ x ∈ ({j} : Set S), g x = 0 := fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx, show g j = ENNReal.ofReal (m j) from rfl, hm_zero,
      ENNReal.ofReal_zero]
  have hg_eq : ∀ x ∉ ({j} : Set S), g x = 1 + ∫⁻ y, g y ∂(κ x) := fun x hx ↦ by
    have hxj : x ≠ j := Set.mem_singleton_iff.not.mp hx
    rw [lintegral_fintype]
    have hterm (k : S) : g k * (κ x) {k} = ENNReal.ofReal (P x k * m k) := by
      have hκk : (κ x) {k} = ENNReal.ofReal (P x k) := by
        rw [rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
          IsStochasticMatrix.coe_toRowStochastic_apply]
      rw [hκk, show g k = ENNReal.ofReal (m k) from rfl, mul_comm,
        ← ENNReal.ofReal_mul (hP.isStochasticMatrix.nonneg x k)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (hP.isStochasticMatrix.nonneg x k)
      (hm_nonneg k)), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hP.isStochasticMatrix.nonneg x k) (hm_nonneg k)), ← hm_step x hxj]
  have hreach : ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x {j} := fun x ↦ by
    obtain ⟨n, hn⟩ := hP.forall_pow_pos_of_mem_uniqueClosedClass x hj
    refine ⟨n, ?_⟩
    rw [← rowStochastic.toKernel_pow, rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
      IsStochasticMatrix.coe_toRowStochastic_pow_apply hP.isStochasticMatrix]
    exact hn
  have hmeq : g i = κ.meanHittingTime i j := by
    rw [Kernel.meanHittingTime_def]
    exact κ.eq_meanSetHittingTime_of_finite (measurableSet_singleton j) hg_meas hg_fin hg_zero
      hg_eq hreach i
  refine ⟨by rw [← hmeq]; exact hg_fin i, ?_⟩
  rw [← hmeq]
  exact ENNReal.toReal_ofReal (hm_nonneg i)

/-- Deviation-matrix version of the hitting-time formula for `j ∈ hP.uniqueClosedClass`. -/
theorem IsUnichain.toReal_meanHittingTime_eq_deviationMatrix [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P.IsUnichain) (i : S) {j : S}
    (hj : j ∈ hP.uniqueClosedClass) :
    let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)
    (κ.meanHittingTime i j).toReal =
      (hP.deviationMatrix j j - hP.deviationMatrix i j) / hP.stationary j := by
  dsimp only
  rw [(hP.toReal_meanHittingTime_eq_fundamentalMatrix i hj).2]
  simp [IsUnichain.deviationMatrix_def]

/-- For every `i ∈ hP.uniqueClosedClass` and `j ∉ hP.uniqueClosedClass`,
`hP.fundamentalMatrix i j = 0`. -/
theorem IsUnichain.fundamentalMatrix_apply_eq_zero_of_mem_of_notMem {P : Matrix S S ℝ}
    (hP : P.IsUnichain) {i j : S} (hi : i ∈ hP.uniqueClosedClass)
    (hj : j ∉ hP.uniqueClosedClass) : hP.fundamentalMatrix i j = 0 := by
  classical
  let C := hP.uniqueClosedClass
  let u : S → ℝ := fun x ↦ if x ∈ C then hP.fundamentalMatrix x j else 0
  have hπ_zero : ∀ x ∉ C, hP.stationary x = 0 := fun x hx ↦
    hP.stationary_eq_zero_of_notMem_uniqueClosedClass hx
  have hπu : hP.stationary ⬝ᵥ u = 0 := by
    have hdot : hP.stationary ⬝ᵥ u = ∑ x : S, hP.stationary x * hP.fundamentalMatrix x j := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ C <;> simp [u, hx, hπ_zero]
    rw [hdot]
    have hv := congrFun hP.stationary_vecMul_fundamentalMatrix j
    simpa [Matrix.vecMul, dotProduct, hπ_zero j hj] using hv
  have hu_step (x : S) (hx : x ∈ C) : u x = ∑ k : S, P x k * u k := by
    have h1 := congrFun (congrFun hP.one_sub_add_stationaryMatrix_mul_fundamentalMatrix x) j
    have hxj : x ≠ j := fun h ↦ hj (h ▸ hx)
    simp only [Matrix.one_apply, hxj, ↓reduceIte] at h1
    have hsum_P : ∑ k : S, P x k * u k = ∑ k : S, P x k * hP.fundamentalMatrix k j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k ∈ C
      · simp [u, hk]
      · simp [u, hk, hP.eq_zero_of_mem_of_notMem hx hk]
    have hsum_stat : ∑ k : S, hP.stationaryMatrix x k * hP.fundamentalMatrix k j = 0 := by
      rw [← hπu]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k ∈ C <;> simp [u, hk, hπ_zero]
    rw [Matrix.mul_apply] at h1
    have h1' : hP.fundamentalMatrix x j - ∑ k : S, P x k * hP.fundamentalMatrix k j +
        ∑ k : S, hP.stationaryMatrix x k * hP.fundamentalMatrix k j = 0 := by
      have : ∑ k : S, ((if x = k then (1 : ℝ) else 0) - P x k + hP.stationaryMatrix x k) *
          hP.fundamentalMatrix k j = 0 := by simpa [Matrix.sub_apply, Matrix.one_apply] using h1
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
      simpa [Finset.sum_ite_eq'] using this
    rw [hsum_stat, add_zero] at h1'
    rw [hsum_P]
    simp [u, hx]
    linarith
  have hu_pow (n : ℕ) (x : S) (hx : x ∈ C) : u x = ∑ k : S, (P ^ n) x k * u k := by
    induction n generalizing x with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      rw [hu_step x hx]
      simp_rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k ∈ C
      · simp_rw [mul_assoc, ← Finset.mul_sum, ← ih k hk]
      · simp [hP.eq_zero_of_mem_of_notMem hx hk]
  have hpow_zero (m : ℕ) : ∀ y ∈ C, ∀ k ∉ C, (P ^ m) y k = 0 := by
    induction m with
    | zero =>
      intro y hy k hk
      simp [show y ≠ k from fun h ↦ hk (h ▸ hy)]
    | succ m ih =>
      intro y hy k hk
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw : w ∈ C
      · rw [ih w hw k hk, mul_zero]
      · rw [hP.eq_zero_of_mem_of_notMem hy hw, zero_mul]
  have hC_nonempty : (Finset.univ.filter (· ∈ C)).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    Finset.exists_max_image (Finset.univ.filter (· ∈ C)) u hC_nonempty
  have hx₀C : x₀ ∈ C := (Finset.mem_filter.mp hx₀_mem).2
  have hu_const : ∀ y ∈ C, u y = u x₀ := fun y hy ↦ by
    obtain ⟨n, hn⟩ := hP.forall_pow_pos_of_mem_uniqueClosedClass x₀ hy
    have hsum_pow : ∑ k : S, (P ^ n) x₀ k = 1 :=
      (IsStochasticMatrix.pow hP.isStochasticMatrix n).row_sum x₀
    have hdiff_zero : ∑ k : S, (P ^ n) x₀ k * (u x₀ - u k) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_pow, one_mul,
        ← hu_pow n x₀ hx₀C, sub_self]
    have hterm_nonneg : ∀ k ∈ Finset.univ, 0 ≤ (P ^ n) x₀ k * (u x₀ - u k) := fun k _ ↦ by
      by_cases hk : k ∈ C
      · exact mul_nonneg ((IsStochasticMatrix.pow hP.isStochasticMatrix n).nonneg x₀ k)
          (sub_nonneg.mpr (hx₀_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)))
      · simp [hpow_zero n x₀ hx₀C k hk]
    have hy_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_zero y (Finset.mem_univ y)
    have hsub := (mul_eq_zero.mp hy_zero).resolve_left hn.ne'
    linarith
  have hM_zero : u x₀ = 0 := by
    have hdot : hP.stationary ⬝ᵥ u = u x₀ := by
      simp only [dotProduct]
      calc ∑ x : S, hP.stationary x * u x
          = ∑ x : S, hP.stationary x * u x₀ := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases hx : x ∈ C
              · rw [hu_const x hx]
              · simp [hπ_zero x hx]
        _ = (∑ x : S, hP.stationary x) * u x₀ := (Finset.sum_mul _ _ _).symm
        _ = u x₀ := by rw [hP.isProbDist_stationary.sum_eq_one, one_mul]
    linarith
  have h_ui : u i = hP.fundamentalMatrix i j := by simp [u, C, hi]
  rw [← h_ui, hu_const i hi, hM_zero]

/-- **Kemeny's constant** of a finite unichain `P`, defined as `Matrix.trace hP.deviationMatrix`. -/
noncomputable def IsUnichain.kemenyConstant {P : Matrix S S ℝ} (hP : P.IsUnichain) : ℝ :=
  Matrix.trace hP.deviationMatrix

/-- Definitional equality for `IsUnichain.kemenyConstant`. -/
theorem IsUnichain.kemenyConstant_def {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.kemenyConstant = Matrix.trace hP.deviationMatrix :=
  rfl

/-- `hP.kemenyConstant = Matrix.trace hP.fundamentalMatrix - 1`. -/
theorem IsUnichain.kemenyConstant_eq_trace_fundamentalMatrix_sub_one {P : Matrix S S ℝ}
    (hP : P.IsUnichain) :
    hP.kemenyConstant = Matrix.trace hP.fundamentalMatrix - 1 := by
  simp [IsUnichain.kemenyConstant_def, IsUnichain.deviationMatrix_def, Matrix.trace, Matrix.diag,
    Finset.sum_sub_distrib, hP.isProbDist_stationary.sum_eq_one]

/-- For every starting state `i ∈ hP.uniqueClosedClass`, the stationary-weighted sum of mean
hitting times `∑ j, (κ.meanHittingTime i j).toReal * hP.stationary j` equals
`∑ j : S, hP.uniqueClosedClass.indicator (fun j ↦ hP.deviationMatrix j j) j`. -/
theorem IsUnichain.sum_toReal_meanHittingTime_mul_stationary_of_mem_uniqueClosedClass
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P.IsUnichain)
    {i : S} (hi : i ∈ hP.uniqueClosedClass) :
    let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)
    ∑ j : S, (κ.meanHittingTime i j).toReal * hP.stationary j =
      ∑ j : S, hP.uniqueClosedClass.indicator (fun j ↦ hP.deviationMatrix j j) j := by
  classical
  let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)
  let Cfin := Finset.univ.filter (· ∈ hP.uniqueClosedClass)
  have hlhs : ∑ j : S, (κ.meanHittingTime i j).toReal * hP.stationary j =
      ∑ j ∈ Cfin, (hP.deviationMatrix j j - hP.deviationMatrix i j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ hP.uniqueClosedClass)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun x ↦ x ∉ hP.uniqueClosedClass),
        (κ.meanHittingTime i j).toReal * hP.stationary j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hP.stationary_eq_zero_of_notMem_uniqueClosedClass (Finset.mem_filter.mp hj).2, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjC : j ∈ hP.uniqueClosedClass := (Finset.mem_filter.mp hj).2
    have hπj : 0 < hP.stationary j := (hP.stationary_pos_iff_mem_uniqueClosedClass j).mpr hjC
    rw [hP.toReal_meanHittingTime_eq_deviationMatrix i hjC, div_mul_cancel₀ _ hπj.ne']
  have hrow_C : ∑ j ∈ Cfin, hP.deviationMatrix i j = 0 := by
    have htot := hP.sum_deviationMatrix_row i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ hP.uniqueClosedClass)] at htot
    have hzero : ∑ j ∈ Finset.univ.filter (fun x ↦ x ∉ hP.uniqueClosedClass),
        hP.deviationMatrix i j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_not : j ∉ hP.uniqueClosedClass := (Finset.mem_filter.mp hj).2
      rw [IsUnichain.deviationMatrix_def, Matrix.sub_apply,
        hP.fundamentalMatrix_apply_eq_zero_of_mem_of_notMem hi hj_not,
        IsUnichain.stationaryMatrix_apply,
        hP.stationary_eq_zero_of_notMem_uniqueClosedClass hj_not, sub_zero]
    linarith
  have hrhs : ∑ j : S, hP.uniqueClosedClass.indicator (fun j ↦ hP.deviationMatrix j j) j =
      ∑ j ∈ Cfin, hP.deviationMatrix j j := by
    simp [Cfin, Set.indicator_apply, Finset.sum_filter]
  dsimp only
  rw [hlhs, Finset.sum_sub_distrib, hrow_C, sub_zero, hrhs]

/-- **Kemeny's constant theorem for irreducible finite Markov chains:** for every starting state
`i : S`, `∑ j, (κ.meanHittingTime i j).toReal * hP.stationary j = hP.kemenyConstant`, independent
of `i`. -/
theorem IsUnichain.sum_toReal_meanHittingTime_mul_stationary_of_isIrreducible [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (hIrr : P.IsIrreducible) (i : S) :
    let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)
    ∑ j : S, (κ.meanHittingTime i j).toReal * hP.stationary j = hP.kemenyConstant := by
  dsimp only
  have : Nonempty S := hP.nonempty
  have huniv : hP.uniqueClosedClass = Set.univ := hIrr.uniqueClosedClass_eq_univ hP
  have hi : i ∈ hP.uniqueClosedClass := huniv ▸ Set.mem_univ i
  rw [hP.sum_toReal_meanHittingTime_mul_stationary_of_mem_uniqueClosedClass hi]
  simp [huniv, IsUnichain.kemenyConstant_def, Matrix.trace, Matrix.diag]

/-- **Positive-return Kemeny's constant identity for irreducible chains:** counting return time at
`j = i` via `κ.meanReturnTime i` (`= 1 / π i`), the weighted sum equals
`Matrix.trace hP.fundamentalMatrix` (`= hP.kemenyConstant + 1`). -/
theorem IsUnichain.sum_positiveMeanHittingTime_mul_stationary_of_isIrreducible [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (hIrr : P.IsIrreducible) (i : S) :
    let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)
    ∑ j : S, (if j = i then (κ.meanReturnTime j).toReal else (κ.meanHittingTime i j).toReal) *
        hP.stationary j =
      Matrix.trace hP.fundamentalMatrix := by
  dsimp only
  let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)
  let hκ :=
    (isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP
  have : Nonempty S := hP.nonempty
  have huniv : hP.uniqueClosedClass = Set.univ := hIrr.uniqueClosedClass_eq_univ hP
  have hsplit :
      (∑ j : S, (if j = i then (κ.meanReturnTime j).toReal else (κ.meanHittingTime i j).toReal) *
          hP.stationary j) -
        ∑ j : S, (κ.meanHittingTime i j).toReal * hP.stationary j = 1 := by
    rw [← Finset.sum_sub_distrib]
    have hsingle : ∀ j : S,
        ((if j = i then (κ.meanReturnTime j).toReal else (κ.meanHittingTime i j).toReal) *
            hP.stationary j -
          (κ.meanHittingTime i j).toReal * hP.stationary j) =
        if j = i then 1 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        have hjC : j ∈ hκ.uniqueClosedClass := by
          rw [← hP.uniqueClosedClass_eq_toKernel, huniv]; trivial
        have hret : κ.meanReturnTime j = (hκ.stationary {j})⁻¹ :=
          hκ.meanReturnTime_eq_inv_stationary hjC
        have hπj : 0 < hP.stationary j :=
          (hP.stationary_pos_iff_mem_uniqueClosedClass j).mpr (huniv ▸ Set.mem_univ j)
        have hstat_eq : hP.stationary j = hκ.stationary.real {j} :=
          hP.stationary_eq_toKernel_stationary j
        simp [hret, ENNReal.toReal_inv, ← Measure.real_def, ← hstat_eq, inv_mul_cancel₀ hπj.ne']
      · simp [hji]
    simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [eq_add_of_sub_eq hsplit,
    hP.sum_toReal_meanHittingTime_mul_stationary_of_isIrreducible hIrr i,
    hP.kemenyConstant_eq_trace_fundamentalMatrix_sub_one, add_sub_cancel]

/-- Nonnegativity of Kemeny's constant for irreducible finite Markov chains. -/
theorem IsUnichain.kemenyConstant_nonneg_of_isIrreducible {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (hIrr : P.IsIrreducible) : 0 ≤ hP.kemenyConstant := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  obtain ⟨i⟩ := hP.nonempty
  rw [← hP.sum_toReal_meanHittingTime_mul_stationary_of_isIrreducible hIrr i]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hP.isProbDist_stationary.nonneg j)

end HittingTimesAndKemeny

section Witnesses

/-- Fundamental matrix of `ProbabilityTheory.swapMatrixFinTwo`: `[[3/4, 1/4], [1/4, 3/4]]`. -/
theorem fundamentalMatrix_swapMatrixFinTwo :
    isUnichain_swapMatrixFinTwo.fundamentalMatrix =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4 := by
  let A := 1 - swapMatrixFinTwo + isUnichain_swapMatrixFinTwo.stationaryMatrix
  let Z0 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4
  have hmul : A * Z0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Z0, stationary_swapMatrixFinTwo, Matrix.mul_apply, Fin.sum_univ_two]
  calc isUnichain_swapMatrixFinTwo.fundamentalMatrix
      = isUnichain_swapMatrixFinTwo.fundamentalMatrix * (A * Z0) := by rw [hmul, Matrix.mul_one]
    _ = (isUnichain_swapMatrixFinTwo.fundamentalMatrix * A) * Z0 := (Matrix.mul_assoc _ _ _).symm
    _ = Z0 := by
        rw [isUnichain_swapMatrixFinTwo.fundamentalMatrix_mul_one_sub_add_stationaryMatrix,
          Matrix.one_mul]

/-- Kemeny's constant of `ProbabilityTheory.swapMatrixFinTwo` equals `1 / 2`. -/
theorem kemenyConstant_swapMatrixFinTwo : isUnichain_swapMatrixFinTwo.kemenyConstant = 1 / 2 := by
  rw [isUnichain_swapMatrixFinTwo.kemenyConstant_eq_trace_fundamentalMatrix_sub_one,
    fundamentalMatrix_swapMatrixFinTwo]
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- Fundamental matrix of `Matrix.absorbentUnichainFinTwo`: `[[2, -1], [0, 1]]`. -/
theorem fundamentalMatrix_absorbentUnichainFinTwo :
    isUnichain_absorbentUnichainFinTwo.fundamentalMatrix =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 2 else -1) else if j = 1 then 1 else 0 := by
  let A := 1 - absorbentUnichainFinTwo + isUnichain_absorbentUnichainFinTwo.stationaryMatrix
  let Z0 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (2 : ℝ) else -1) else if j = 1 then 1 else 0
  have hmul : A * Z0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Z0, stationary_absorbentUnichainFinTwo, Matrix.mul_apply, Fin.sum_univ_two]
  calc isUnichain_absorbentUnichainFinTwo.fundamentalMatrix
      = isUnichain_absorbentUnichainFinTwo.fundamentalMatrix * (A * Z0) := by
          rw [hmul, Matrix.mul_one]
    _ = (isUnichain_absorbentUnichainFinTwo.fundamentalMatrix * A) * Z0 :=
          (Matrix.mul_assoc _ _ _).symm
    _ = Z0 := by
        rw [isUnichain_absorbentUnichainFinTwo.fundamentalMatrix_mul_one_sub_add_stationaryMatrix,
          Matrix.one_mul]

/-- Kemeny's constant (`Matrix.trace deviationMatrix`) of `Matrix.absorbentUnichainFinTwo` is
`2`, while its closed-class trace is `0` (illustrating the transient-state contribution
`Z 0 0 = 2`). -/
theorem kemenyConstant_absorbentUnichainFinTwo :
    isUnichain_absorbentUnichainFinTwo.kemenyConstant = 2 := by
  rw [isUnichain_absorbentUnichainFinTwo.kemenyConstant_eq_trace_fundamentalMatrix_sub_one,
    fundamentalMatrix_absorbentUnichainFinTwo]
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

end Witnesses

end Matrix
