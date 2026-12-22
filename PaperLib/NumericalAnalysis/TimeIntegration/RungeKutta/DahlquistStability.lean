module

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.RadauCollocation
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta.ButcherOrder
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Dahlquist Stability Functions, Explicit Barriers, and A/L/B-Stability

This module develops the linear and nonlinear stability theory of general `s`-stage Runge–Kutta
methods represented by `ButcherTableau s` (extending `AlgebraicStability`, `DeferredCorrection`,
`RadauCollocation`, `VolumePreserving`, and `RungeKutta.ButcherOrder`):

- **Explicit Runge–Kutta stability polynomials and barriers**: nilpotency (`A ^ s = 0`) of strictly
  lower-triangular Butcher matrices, unit determinant `det (I - z A) = 1`, finite Neumann series
  `(I - z A)⁻¹ = ∑_{k < s} z^k A^k`, polynomial representation `explicitStabilityPoly` of the
  Dahlquist stability function `R(z)`, exact matching with the exponential Taylor truncation
  `Dahlquist.expTaylorPoly p` for `s = p ∈ {2, 3, 4}`, boundedness of the stability region
  `{z : ℂ | ‖R z‖ ≤ 1}`, and unconditional impossibility of A-stability (whenever `∑ b_i ≠ 0`),
  L-stability (for every explicit tableau, with no weight condition), and algebraic stability
  (whenever `∃ i, b_i ≠ 0`).
- **Nonautonomous BN-stability and symplectic conservation**: exact nonautonomous Burrage–Butcher
  identity on real inner product spaces, one-step and multi-step variable-step contraction bounds
  for algebraically stable tableaux on dissipative vector fields, and nonautonomous one-step and
  multi-step quadratic invariant conservation for symplectic tableaux.
- **Concrete stability profiles and separation witnesses**: explicit closed-form stability
  functions and A/L/algebraic/symplectic classifications for explicit RK2/RK3/RK4 methods, the
  2-stage implicit trapezoidal rule (`implicitTrapezoidTableau` — A-stable but neither L-stable nor
  algebraically stable), the 2-stage third-order Radau IIA collocation method (`radauIIA2` —
  L-stable and algebraically stable, not symplectic), and the 2-stage fourth-order Gauss–Legendre
  collocation method (`gaussLegendreTwoTableau` — order 4, symplectic, algebraically stable,
  A-stable, not L-stable), plus a sharpness witness for the zero-weight explicit A-stable edge case.

All results are proved under standard Lean axioms.

## Main declarations

- `ButcherTableau.IsExplicit.complexMatrix_pow_eq_zero`,
  `ButcherTableau.IsExplicit.det_stabilityPencil`,
  `ButcherTableau.IsExplicit.stabilityPencil_inv_eq_sum`,
  `ButcherTableau.explicitStabilityPoly`,
  `ButcherTableau.IsExplicit.stabilityFunction_eq_eval_explicitStabilityPoly`: explicit nilpotency,
  Neumann inverse, and polynomial representation of the Dahlquist stability function.
- `ButcherTableau.explicitStabilityPoly_coeff_one_of_isOrderOne`,
  `ButcherTableau.explicitStabilityPoly_coeff_two_of_isOrderTwo`,
  `ButcherTableau.explicitStabilityPoly_coeff_three_of_isOrderThree`,
  `ButcherTableau.explicitStabilityPoly_coeff_four_of_isOrderFour`,
  `ButcherTableau.IsExplicit.stabilityFunction_eq_expTaylorPoly_two`,
  `ButcherTableau.IsExplicit.stabilityFunction_eq_expTaylorPoly_three`,
  `ButcherTableau.IsExplicit.stabilityFunction_eq_expTaylorPoly_four`: order-condition coefficient
  identities and exact exponential Taylor truncations for `p ∈ {2, 3, 4}`.
- `ButcherTableau.IsExplicit.isBounded_stabilityRegion`,
  `ButcherTableau.IsExplicit.not_isAStable`,
  `ButcherTableau.IsExplicit.not_isLStable`,
  `ButcherTableau.IsExplicit.not_isAlgebraicallyStable`,
  `NumericalAnalysis.RungeKutta.not_isAStable_of_isExplicit`,
  `NumericalAnalysis.RungeKutta.exists_isExplicit_isAStable_zero_weights`: explicit Dahlquist
  stability barriers and zero-weight sharpness witness.
- `ButcherTableau.norm_stageOutNonauto_sub_sq`,
  `ButcherTableau.IsAlgebraicallyStable.norm_stageOutNonauto_sub_le_of_dissipative`,
  `ButcherTableau.IsAlgebraicallyStable.norm_rollout_sub_le_of_dissipative`: nonautonomous
  Burrage–Butcher identity and one-step / variable-step multi-step BN-stability.
- `ButcherTableau.IsSymplecticTableau.bilinear_stageOutNonauto_self`,
  `ButcherTableau.IsSymplecticTableau.bilinear_rollout_self`: nonautonomous and multi-step
  quadratic invariant conservation for symplectic tableaux.
- `NumericalAnalysis.RungeKutta.implicitTrapezoidTableau_stabilityFunction`,
  `NumericalAnalysis.RungeKutta.implicitTrapezoidTableau_isAStable`,
  `NumericalAnalysis.RungeKutta.radauIIA2_stabilityFunction`,
  `NumericalAnalysis.RungeKutta.radauIIA2_isLStable`,
  `NumericalAnalysis.RungeKutta.gaussLegendreTwoTableau_stabilityFunction`,
  `NumericalAnalysis.RungeKutta.gaussLegendreTwoTableau_isAStable`,
  `NumericalAnalysis.RungeKutta.exists_dahlquist_stability_separation`: concrete stability profiles
  and five-method separation witness across explicit, A-stable, L-stable, algebraically stable,
  and symplectic classes.

## References

* Daniel Doehring, Michael Schlottke-Lakemper, Gregor J. Gassner, Manuel Torrilhon, *Multirate
  Time-Integration based on Dynamic ODE Partitioning through Adaptively Refined Meshes for
  Compressible Fluid Dynamics*, arXiv:2403.05144 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology BigOperators

namespace ButcherTableau

/-! ### Explicit Runge–Kutta Nilpotency, Stability Polynomial, and Stability Barriers -/

section ExplicitStability

variable {s : ℕ}

/-- Entrywise nilpotency bound for strictly lower-triangular Butcher matrices: if `T.IsExplicit`,
then `(T.complexMatrix ^ k) i j = 0` whenever `i.1 < j.1 + k`. -/
theorem IsExplicit.complexMatrix_pow_eq_zero_of_lt {T : ButcherTableau s} (hT : T.IsExplicit) :
    ∀ k : ℕ, ∀ i j : Fin s, i.val < j.val + k → (T.complexMatrix ^ k) i j = 0
  | 0, i, j, hij => by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [hne]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : l.val ≤ j.val
    · have hle : l ≤ j := Fin.le_def.mpr hlj
      simp [complexMatrix_apply, hT l j hle]
    · have hil : i.val < l.val + k := by omega
      simp [IsExplicit.complexMatrix_pow_eq_zero_of_lt hT k i l hil]

/-- The `s`-th power of the complexified Butcher matrix of any explicit `s`-stage tableau is
identically zero. -/
theorem IsExplicit.complexMatrix_pow_eq_zero {T : ButcherTableau s} (hT : T.IsExplicit) :
    T.complexMatrix ^ s = 0 := by
  ext i j
  exact hT.complexMatrix_pow_eq_zero_of_lt s i j (by omega)

/-- For any explicit Runge–Kutta tableau `T`, the stability pencil `I - z A` has determinant `1`
for every `z : ℂ`. -/
theorem IsExplicit.det_stabilityPencil {T : ButcherTableau s} (hT : T.IsExplicit) (z : ℂ) :
    (T.stabilityPencil z).det = 1 := by
  rw [← Matrix.det_transpose]
  have htri : Matrix.BlockTriangular
      (Matrix.transpose (T.stabilityPencil z)) (id : Fin s → Fin s) := by
    intro i j hij
    have hlt : j < i := hij
    simp [Matrix.transpose_apply, stabilityPencil_apply, hlt.ne, hT j i hlt.le]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [Matrix.transpose_apply, stabilityPencil_apply, hT i i le_rfl]

/-- Finite Neumann series identity: for any explicit `s`-stage tableau `T`,
`(I - z A) * (∑_{k < s} z^k A^k) = I`. -/
theorem IsExplicit.stabilityPencil_mul_geomSum {T : ButcherTableau s} (hT : T.IsExplicit)
    (z : ℂ) :
    T.stabilityPencil z * (∑ k ∈ Finset.range s, z ^ k • T.complexMatrix ^ k) = 1 := by
  let M : Matrix (Fin s) (Fin s) ℂ := z • T.complexMatrix
  have hpow : ∀ k : ℕ, z ^ k • T.complexMatrix ^ k = M ^ k := fun k ↦ by
    simp only [M, smul_pow]
  simp_rw [hpow, stabilityPencil_def, sub_mul, one_mul, Finset.mul_sum]
  have hshift : (∑ k ∈ Finset.range s, M * M ^ k) = ∑ k ∈ Finset.range s, M ^ (k + 1) :=
    Finset.sum_congr rfl fun k _ ↦ (pow_succ' M k).symm
  change (∑ k ∈ Finset.range s, M ^ k) - (∑ k ∈ Finset.range s, M * M ^ k) = 1
  rw [hshift]
  have htele : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, M ^ k) - (∑ k ∈ Finset.range m, M ^ (k + 1)) = 1 - M ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        (∑ k ∈ Finset.range m, M ^ k) + M ^ m - ((∑ k ∈ Finset.range m, M ^ (k + 1)) + M ^ (m + 1))
            = ((∑ k ∈ Finset.range m, M ^ k) - ∑ k ∈ Finset.range m, M ^ (k + 1)) +
                M ^ m - M ^ (m + 1) := by abel
        _ = (1 - M ^ m) + M ^ m - M ^ (m + 1) := by rw [ih]
        _ = 1 - M ^ (m + 1) := by abel
  rw [htele s]
  simp only [M, smul_pow, hT.complexMatrix_pow_eq_zero, smul_zero, sub_zero]

/-- Explicit closed-form inverse of the stability pencil of any explicit `s`-stage Runge–Kutta
tableau: `(I - z A)⁻¹ = ∑_{k < s} z^k A^k`. -/
theorem IsExplicit.stabilityPencil_inv_eq_sum {T : ButcherTableau s} (hT : T.IsExplicit)
    (z : ℂ) :
    (T.stabilityPencil z)⁻¹ = ∑ k ∈ Finset.range s, z ^ k • T.complexMatrix ^ k :=
  Matrix.inv_eq_right_inv (hT.stabilityPencil_mul_geomSum z)

/-- The polynomial `P_T(X) = 1 + ∑_{k < s} (bᵀ A^k 𝟏) X^{k + 1} ∈ ℂ[X]` whose evaluation agrees
with the Dahlquist stability function `T.stabilityFunction` for every explicit tableau `T`. -/
noncomputable def explicitStabilityPoly (T : ButcherTableau s) : Polynomial ℂ :=
  1 + ∑ k ∈ Finset.range s,
    Polynomial.C (dotProduct T.complexWeights (Matrix.mulVec (T.complexMatrix ^ k) 1)) *
      Polynomial.X ^ (k + 1)

/-- Definitional unfolding of `ButcherTableau.explicitStabilityPoly`. -/
lemma explicitStabilityPoly_def (T : ButcherTableau s) :
    T.explicitStabilityPoly =
      1 + ∑ k ∈ Finset.range s,
        Polynomial.C (dotProduct T.complexWeights (Matrix.mulVec (T.complexMatrix ^ k) 1)) *
          Polynomial.X ^ (k + 1) := by rfl

/-- Constant term of `explicitStabilityPoly` equals `1`. -/
@[simp, grind =] lemma explicitStabilityPoly_coeff_zero (T : ButcherTableau s) :
    T.explicitStabilityPoly.coeff 0 = 1 := by
  rw [explicitStabilityPoly_def, Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero]
  have hsum : (∑ k ∈ Finset.range s,
      Polynomial.C (dotProduct T.complexWeights (Matrix.mulVec (T.complexMatrix ^ k) 1)) *
        Polynomial.X ^ (k + 1)).coeff 0 = 0 := by
    change Polynomial.lcoeff ℂ 0 _ = 0
    rw [map_sum]
    simp
  rw [hsum, add_zero]

/-- Coefficient `(k + 1)` of `explicitStabilityPoly` for `k < s` equals `bᵀ A^k 𝟏`. -/
lemma explicitStabilityPoly_coeff_succ_of_lt (T : ButcherTableau s) {k : ℕ} (hk : k < s) :
    T.explicitStabilityPoly.coeff (k + 1) =
      dotProduct T.complexWeights (Matrix.mulVec (T.complexMatrix ^ k) 1) := by
  rw [explicitStabilityPoly_def, Polynomial.coeff_add, Polynomial.coeff_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), zero_add]
  change Polynomial.lcoeff ℂ (k + 1) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Nat.succ_inj]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hmk
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmk
  · intro hk'
    exact absurd (Finset.mem_range.mpr hk) hk'

/-- Coefficients of `explicitStabilityPoly` of degree `k + 1` vanish whenever `s ≤ k`. -/
lemma explicitStabilityPoly_coeff_succ_of_le (T : ButcherTableau s) {k : ℕ} (hk : s ≤ k) :
    T.explicitStabilityPoly.coeff (k + 1) = 0 := by
  rw [explicitStabilityPoly_def, Polynomial.coeff_add, Polynomial.coeff_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), zero_add]
  change Polynomial.lcoeff ℂ (k + 1) _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hms : m < s := Finset.mem_range.mp hm
  simp [show k ≠ m by omega]

/-- Linear coefficient of `explicitStabilityPoly` equals `∑ i, (T.weights i : ℂ)` whenever `1 ≤ s`.
-/
lemma explicitStabilityPoly_coeff_one (T : ButcherTableau s) (hs : 1 ≤ s) :
    T.explicitStabilityPoly.coeff 1 = ∑ i : Fin s, (T.weights i : ℂ) := by
  rw [explicitStabilityPoly_coeff_succ_of_lt T (by omega : 0 < s), pow_zero, Matrix.one_mulVec]
  simp [dotProduct, complexWeights_apply]

/-- Degree upper bound: `(T.explicitStabilityPoly).natDegree ≤ s`. -/
theorem natDegree_explicitStabilityPoly_le (T : ButcherTableau s) :
    T.explicitStabilityPoly.natDegree ≤ s := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  exact T.explicitStabilityPoly_coeff_succ_of_le (by omega)

/-- Whenever `∑ i, T.weights i ≠ 0`, `explicitStabilityPoly` has degree at least `1`. -/
theorem one_le_natDegree_explicitStabilityPoly (T : ButcherTableau s)
    (hb : (∑ i : Fin s, T.weights i) ≠ 0) :
    1 ≤ T.explicitStabilityPoly.natDegree := by
  have hs : 1 ≤ s := by
    by_contra hs0
    have hs' : s = 0 := by omega
    subst hs'
    exact hb (by simp)
  have hc1 : T.explicitStabilityPoly.coeff 1 ≠ 0 := by
    rw [T.explicitStabilityPoly_coeff_one hs]
    exact_mod_cast hb
  exact Polynomial.le_natDegree_of_ne_zero hc1

/-- For every explicit Runge–Kutta tableau `T`, the Dahlquist stability function
`T.stabilityFunction` is the polynomial evaluation of `T.explicitStabilityPoly`. -/
theorem IsExplicit.stabilityFunction_eq_eval_explicitStabilityPoly {T : ButcherTableau s}
    (hT : T.IsExplicit) (z : ℂ) :
    T.stabilityFunction z = T.explicitStabilityPoly.eval z := by
  have hdet : (T.stabilityPencil z).det ≠ 0 := by
    rw [hT.det_stabilityPencil z]
    exact one_ne_zero
  rw [T.stabilityFunction_of_det_ne_zero hdet, hT.stabilityPencil_inv_eq_sum z,
    explicitStabilityPoly_def, Polynomial.eval_add, Polynomial.eval_one]
  congr 1
  change z * dotProduct T.complexWeights
      (Matrix.mulVec (∑ k ∈ Finset.range s, z ^ k • T.complexMatrix ^ k) 1) =
    Polynomial.evalRingHom z (∑ k ∈ Finset.range s,
      Polynomial.C (dotProduct T.complexWeights (Matrix.mulVec (T.complexMatrix ^ k) 1)) *
        Polynomial.X ^ (k + 1))
  rw [map_sum]
  simp only [Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, pow_succ]
  ring

/-- Order-1 Butcher condition fixes the degree-1 stability coefficient to `1`. -/
theorem explicitStabilityPoly_coeff_one_of_isOrderOne {T : ButcherTableau s} (hs : 1 ≤ s)
    (h1 : T.IsOrderOne) :
    T.explicitStabilityPoly.coeff 1 = 1 := by
  rw [T.explicitStabilityPoly_coeff_one hs]
  have h1' := isOrderOne_iff.mp h1
  exact_mod_cast h1'

/-- Order-2 Butcher condition (with node consistency) fixes the degree-2 stability coefficient to
`1 / 2`. -/
theorem explicitStabilityPoly_coeff_two_of_isOrderTwo {T : ButcherTableau s} (hs : 2 ≤ s)
    (hnc : T.IsNodeConsistent) (h2 : T.IsOrderTwo) :
    T.explicitStabilityPoly.coeff 2 = 1 / 2 := by
  rw [T.explicitStabilityPoly_coeff_succ_of_lt (by omega : 1 < s), pow_one]
  have hbc : (∑ i : Fin s, T.weights i * T.nodes i) = 1 / 2 := (isOrderTwo_iff.mp h2).2
  have hident : dotProduct T.complexWeights (Matrix.mulVec T.complexMatrix 1) =
      ((∑ i : Fin s, T.weights i * T.nodes i : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, complexWeights_apply, complexMatrix_apply, Pi.one_apply,
      mul_one, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [isNodeConsistent_iff.mp hnc i, Complex.ofReal_sum]
  rw [hident, hbc]
  norm_num

/-- Order-3 Butcher condition (with node consistency) fixes the degree-3 stability coefficient to
`1 / 6`. -/
theorem explicitStabilityPoly_coeff_three_of_isOrderThree {T : ButcherTableau s} (hs : 3 ≤ s)
    (hnc : T.IsNodeConsistent) (h3 : T.IsOrderThree) :
    T.explicitStabilityPoly.coeff 3 = 1 / 6 := by
  rw [T.explicitStabilityPoly_coeff_succ_of_lt (by omega : 2 < s), sq]
  have htree : (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j) = 1 / 6 :=
    (isOrderThree_iff.mp h3).2.2
  have hident : dotProduct T.complexWeights
      (Matrix.mulVec (T.complexMatrix * T.complexMatrix) 1) =
      ((∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec, complexWeights_apply, complexMatrix_apply, Pi.one_apply,
      mul_one, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [isNodeConsistent_iff.mp hnc j, Complex.ofReal_sum]
    ring
  rw [hident, htree]
  norm_num

/-- Order-4 Butcher condition (with node consistency) fixes the degree-4 stability coefficient to
`1 / 24`. -/
theorem explicitStabilityPoly_coeff_four_of_isOrderFour {T : ButcherTableau s} (hs : 4 ≤ s)
    (hnc : T.IsNodeConsistent) (h4 : T.IsOrderFour) :
    T.explicitStabilityPoly.coeff 4 = 1 / 24 := by
  rw [T.explicitStabilityPoly_coeff_succ_of_lt (by omega : 3 < s)]
  have hchain : (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 :=
    (isOrderFour_iff.mp h4).2.2.2.2
  have hpow3 : T.complexMatrix ^ 3 = T.complexMatrix * (T.complexMatrix * T.complexMatrix) := by
    rw [pow_succ', sq]
  have hident : dotProduct T.complexWeights (Matrix.mulVec (T.complexMatrix ^ 3) 1) =
      ((∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k : ℝ) : ℂ) := by
    rw [hpow3, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec, complexWeights_apply, complexMatrix_apply, Pi.one_apply,
      mul_one, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [isNodeConsistent_iff.mp hnc k, Complex.ofReal_sum]
    ring
  rw [hident, hchain]
  norm_num

/-- Any explicit 2-stage node-consistent order-2 Runge–Kutta method has stability function
identically equal to `Dahlquist.expTaylorPoly 2 z = 1 + z + z^2 / 2`. -/
theorem IsExplicit.stabilityFunction_eq_expTaylorPoly_two {T : ButcherTableau 2}
    (hT : T.IsExplicit) (hnc : T.IsNodeConsistent) (h2 : T.IsOrderTwo) (z : ℂ) :
    T.stabilityFunction z = Dahlquist.expTaylorPoly 2 z := by
  rw [hT.stabilityFunction_eq_eval_explicitStabilityPoly z, Dahlquist.expTaylorPoly_eq_eval]
  congr 1
  ext n
  rw [Dahlquist.coeff_expTaylorPolynomial]
  match n with
  | 0 => simp
  | 1 =>
    rw [explicitStabilityPoly_coeff_one_of_isOrderOne (by decide) h2.isOrderOne]
    norm_num
  | 2 =>
    rw [explicitStabilityPoly_coeff_two_of_isOrderTwo (by decide) hnc h2]
    norm_num
  | k + 3 =>
    rw [T.explicitStabilityPoly_coeff_succ_of_le (by omega)]
    simp

/-- Any explicit 3-stage node-consistent order-3 Runge–Kutta method has stability function
identically equal to `Dahlquist.expTaylorPoly 3 z = 1 + z + z^2 / 2 + z^3 / 6`. -/
theorem IsExplicit.stabilityFunction_eq_expTaylorPoly_three {T : ButcherTableau 3}
    (hT : T.IsExplicit) (hnc : T.IsNodeConsistent) (h3 : T.IsOrderThree) (z : ℂ) :
    T.stabilityFunction z = Dahlquist.expTaylorPoly 3 z := by
  rw [hT.stabilityFunction_eq_eval_explicitStabilityPoly z, Dahlquist.expTaylorPoly_eq_eval]
  congr 1
  ext n
  rw [Dahlquist.coeff_expTaylorPolynomial]
  match n with
  | 0 => simp
  | 1 =>
    rw [explicitStabilityPoly_coeff_one_of_isOrderOne (by decide) h3.isOrderTwo.isOrderOne]
    norm_num
  | 2 =>
    rw [explicitStabilityPoly_coeff_two_of_isOrderTwo (by decide) hnc h3.isOrderTwo]
    norm_num
  | 3 =>
    rw [explicitStabilityPoly_coeff_three_of_isOrderThree (by decide) hnc h3]
    norm_num
  | k + 4 =>
    rw [T.explicitStabilityPoly_coeff_succ_of_le (by omega)]
    simp

/-- Any explicit 4-stage node-consistent order-4 Runge–Kutta method has stability function
identically equal to `Dahlquist.expTaylorPoly 4 z = 1 + z + z^2 / 2 + z^3 / 6 + z^4 / 24`. -/
theorem IsExplicit.stabilityFunction_eq_expTaylorPoly_four {T : ButcherTableau 4}
    (hT : T.IsExplicit) (hnc : T.IsNodeConsistent) (h4 : T.IsOrderFour) (z : ℂ) :
    T.stabilityFunction z = Dahlquist.expTaylorPoly 4 z := by
  rw [hT.stabilityFunction_eq_eval_explicitStabilityPoly z, Dahlquist.expTaylorPoly_eq_eval]
  congr 1
  ext n
  rw [Dahlquist.coeff_expTaylorPolynomial]
  match n with
  | 0 => simp
  | 1 =>
    rw [explicitStabilityPoly_coeff_one_of_isOrderOne (by decide) h4.isOrderOne]
    norm_num
  | 2 =>
    rw [explicitStabilityPoly_coeff_two_of_isOrderTwo (by decide) hnc h4.isOrderTwo]
    norm_num
  | 3 =>
    rw [explicitStabilityPoly_coeff_three_of_isOrderThree (by decide) hnc h4.isOrderThree]
    norm_num
  | 4 =>
    rw [explicitStabilityPoly_coeff_four_of_isOrderFour (by decide) hnc h4]
    norm_num
  | k + 5 =>
    rw [T.explicitStabilityPoly_coeff_succ_of_le (by omega)]
    simp

/-- **Boundedness of Explicit Runge–Kutta Stability Regions**: for any explicit `s`-stage tableau
with nonzero total weight `∑ i, T.weights i ≠ 0`, the absolute stability region
`{z : ℂ | ‖T.stabilityFunction z‖ ≤ 1}` is bounded in `ℂ`. -/
theorem IsExplicit.isBounded_stabilityRegion {T : ButcherTableau s} (hT : T.IsExplicit)
    (hb : (∑ i : Fin s, T.weights i) ≠ 0) :
    Bornology.IsBounded (Dahlquist.stabilityRegion T.stabilityFunction) := by
  have hfun : T.stabilityFunction = T.explicitStabilityPoly.eval :=
    funext fun z ↦ hT.stabilityFunction_eq_eval_explicitStabilityPoly z
  rw [hfun]
  exact Dahlquist.isBounded_stabilityRegion_poly (T.one_le_natDegree_explicitStabilityPoly hb)

/-- **Dahlquist Barrier for Explicit Runge–Kutta Methods**: no explicit `s`-stage Runge–Kutta
method with nonzero total weight `∑ i, T.weights i ≠ 0` is A-stable. -/
theorem IsExplicit.not_isAStable {T : ButcherTableau s} (hT : T.IsExplicit)
    (hb : (∑ i : Fin s, T.weights i) ≠ 0) :
    ¬ T.IsAStable := by
  intro hA
  have hamp : Dahlquist.IsAStableAmplification T.explicitStabilityPoly.eval := by
    have hfun : T.stabilityFunction = T.explicitStabilityPoly.eval :=
      funext fun z ↦ hT.stabilityFunction_eq_eval_explicitStabilityPoly z
    rw [← hfun]
    exact hA.isAStableAmplification
  exact Dahlquist.not_isAStableAmplification_poly
    (T.one_le_natDegree_explicitStabilityPoly hb) hamp

/-- **Unconditional Impossibility of Explicit L-Stability**: no explicit `s`-stage Runge–Kutta
tableau whatsoever (even without a nonzero-weight assumption) is L-stable. -/
theorem IsExplicit.not_isLStable {T : ButcherTableau s} (hT : T.IsExplicit) :
    ¬ T.IsLStable := by
  intro hL
  by_cases hdeg : 1 ≤ T.explicitStabilityPoly.natDegree
  · have hamp : Dahlquist.IsAStableAmplification T.explicitStabilityPoly.eval := by
      have hfun : T.stabilityFunction = T.explicitStabilityPoly.eval :=
        funext fun z ↦ hT.stabilityFunction_eq_eval_explicitStabilityPoly z
      rw [← hfun]
      exact hL.isAStable.isAStableAmplification
    exact Dahlquist.not_isAStableAmplification_poly hdeg hamp
  · have hdeg0 : T.explicitStabilityPoly.natDegree = 0 := by omega
    have hconst : T.explicitStabilityPoly = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, explicitStabilityPoly_coeff_zero, map_one]
    have hR1 : T.stabilityFunction = fun _ ↦ (1 : ℂ) := by
      ext z
      rw [hT.stabilityFunction_eq_eval_explicitStabilityPoly z, hconst, Polynomial.eval_one]
    have htend : Filter.Tendsto (fun _ : ℂ ↦ (1 : ℂ)) (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa [hR1] using (isLStable_iff.mp hL).2
    have hne : Filter.NeBot (Bornology.cobounded ℂ) := NormedSpace.cobounded_neBot ℝ ℂ
    have h10 : (1 : ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    exact one_ne_zero h10

/-- No explicit Runge–Kutta tableau with at least one nonzero quadrature weight is algebraically
stable (its Burrage–Butcher matrix has negative diagonal entry `-b_i^2 < 0`). -/
theorem IsExplicit.not_isAlgebraicallyStable {T : ButcherTableau s} (hT : T.IsExplicit)
    (hb : ∃ i : Fin s, T.weights i ≠ 0) :
    ¬ T.IsAlgebraicallyStable := by
  intro halg
  obtain ⟨i, hi⟩ := hb
  have hpsd := (isAlgebraicallyStable_iff.mp halg).2
  let e : Fin s → ℝ := Pi.single i 1
  have hnonneg : 0 ≤ dotProduct (star e) (Matrix.mulVec T.burrageButcherMatrix e) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 e
  have hval : dotProduct (star e) (Matrix.mulVec T.burrageButcherMatrix e) =
      -(T.weights i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, e, Pi.single_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      burrageButcherMatrix_apply, hT i i le_rfl]
    ring
  rw [hval] at hnonneg
  have hpos : 0 < T.weights i ^ 2 := sq_pos_of_ne_zero hi
  linarith

end ExplicitStability

/-! ### Nonautonomous BN-Stability and Multi-Step Symplectic Conservation -/

section NonautonomousStability

variable {s : ℕ}

/-- **Nonautonomous Burrage–Butcher Energy Identity**: for any `s`-stage Butcher tableau `T` on a
real inner product space `H`, any nonautonomous vector field `f : ℝ → H → H`, base time `t₀`, step
size `h`, and two stage solutions `Y, Y'` starting from `y₀, y₀'`, the squared norm of the
difference of outputs expands exactly in terms of stage inner products and the Burrage–Butcher
matrix `T.burrageButcherMatrix`. -/
theorem norm_stageOutNonauto_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : ButcherTableau s) {f : ℝ → H → H} {t₀ h : ℝ} {y₀ y₀' : H} {Y Y' : Fin s → H}
    (hY : T.IsStageSolutionNonauto f t₀ h y₀ Y)
    (hY' : T.IsStageSolutionNonauto f t₀ h y₀' Y') :
    ‖T.stageOutNonauto f t₀ h y₀ Y - T.stageOutNonauto f t₀ h y₀' Y'‖ ^ 2 =
      ‖y₀ - y₀'‖ ^ 2 +
        2 * h * ∑ i : Fin s, T.weights i *
          @inner ℝ H _ (f (t₀ + h * T.nodes i) (Y i) - f (t₀ + h * T.nodes i) (Y' i))
            (Y i - Y' i) -
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s, T.burrageButcherMatrix i j *
          @inner ℝ H _ (f (t₀ + h * T.nodes i) (Y i) - f (t₀ + h * T.nodes i) (Y' i))
            (f (t₀ + h * T.nodes j) (Y j) - f (t₀ + h * T.nodes j) (Y' j)) := by
  let δ : Fin s → H := fun i ↦ f (t₀ + h * T.nodes i) (Y i) - f (t₀ + h * T.nodes i) (Y' i)
  let Δ : H := ∑ i : Fin s, T.weights i • δ i
  have hout : T.stageOutNonauto f t₀ h y₀ Y - T.stageOutNonauto f t₀ h y₀' Y' =
      (y₀ - y₀') + h • Δ := by
    rw [stageOutNonauto_apply, stageOutNonauto_apply]
    have hsum : (∑ i : Fin s, T.weights i • f (t₀ + h * T.nodes i) (Y i)) -
        (∑ i : Fin s, T.weights i • f (t₀ + h * T.nodes i) (Y' i)) = Δ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    calc
      (y₀ + h • ∑ i : Fin s, T.weights i • f (t₀ + h * T.nodes i) (Y i)) -
          (y₀' + h • ∑ i : Fin s, T.weights i • f (t₀ + h * T.nodes i) (Y' i))
          = (y₀ - y₀') + h • ((∑ i : Fin s, T.weights i • f (t₀ + h * T.nodes i) (Y i)) -
              (∑ i : Fin s, T.weights i • f (t₀ + h * T.nodes i) (Y' i))) := by
            rw [smul_sub]; abel
      _ = (y₀ - y₀') + h • Δ := by rw [hsum]
  have hstage : ∀ i : Fin s,
      y₀ - y₀' = (Y i - Y' i) - h • ∑ j : Fin s, T.matrix i j • δ j := fun i ↦ by
    have hi := isStageSolutionNonauto_iff_forall.mp hY i
    have hi' := isStageSolutionNonauto_iff_forall.mp hY' i
    have hsub : (∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y j)) -
        (∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y' j)) =
        ∑ j : Fin s, T.matrix i j • δ j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    have heq : (Y i - Y' i) = (y₀ - y₀') + h • ∑ j : Fin s, T.matrix i j • δ j := by
      rw [← hi, ← hi', ← hsub, smul_sub]; abel
    rw [heq]; abel
  have hnorm_expand : ‖(y₀ - y₀') + h • Δ‖ ^ 2 =
      ‖y₀ - y₀'‖ ^ 2 + 2 * h * @inner ℝ H _ Δ (y₀ - y₀') + h ^ 2 * @inner ℝ H _ Δ Δ := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (y₀ - y₀') Δ, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_self_eq_norm_sq]
    ring
  have hcross : @inner ℝ H _ Δ (y₀ - y₀') =
      (∑ i : Fin s, T.weights i * @inner ℝ H _ (δ i) (Y i - Y' i)) -
        h * ∑ i : Fin s, ∑ j : Fin s,
          (T.weights i * T.matrix i j) * @inner ℝ H _ (δ i) (δ j) := by
    calc
      @inner ℝ H _ Δ (y₀ - y₀')
          = ∑ i : Fin s, T.weights i * @inner ℝ H _ (δ i) (y₀ - y₀') := by
            simp [Δ, sum_inner, real_inner_smul_left]
      _ = ∑ i : Fin s, T.weights i *
            (@inner ℝ H _ (δ i) (Y i - Y' i) -
              h * ∑ j : Fin s, T.matrix i j * @inner ℝ H _ (δ i) (δ j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hstage i, inner_sub_right, real_inner_smul_right, inner_sum]
            simp [real_inner_smul_right]
      _ = (∑ i : Fin s, T.weights i * @inner ℝ H _ (δ i) (Y i - Y' i)) -
            h * ∑ i : Fin s, ∑ j : Fin s,
              (T.weights i * T.matrix i j) * @inner ℝ H _ (δ i) (δ j) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : @inner ℝ H _ Δ Δ =
      ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * @inner ℝ H _ (δ i) (δ j) := by
    simp only [Δ, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (δ j) (δ i)]
    ring
  have hsymm :
      (∑ i : Fin s, ∑ j : Fin s, (T.weights j * T.matrix j i) * @inner ℝ H _ (δ i) (δ j)) =
        ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * @inner ℝ H _ (δ i) (δ j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (δ j) (δ i)]
  have hM :
      (∑ i : Fin s, ∑ j : Fin s, T.burrageButcherMatrix i j * @inner ℝ H _ (δ i) (δ j)) =
        2 * (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * @inner ℝ H _ (δ i) (δ j)) -
          ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * @inner ℝ H _ (δ i) (δ j) := by
    have hsplit :
        (∑ i : Fin s, ∑ j : Fin s, T.burrageButcherMatrix i j * @inner ℝ H _ (δ i) (δ j)) =
          (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * @inner ℝ H _ (δ i) (δ j)) +
          (∑ i : Fin s, ∑ j : Fin s, (T.weights j * T.matrix j i) * @inner ℝ H _ (δ i) (δ j)) -
          (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * @inner ℝ H _ (δ i) (δ j)) := by
      simp_rw [burrageButcherMatrix_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    rw [hsplit, hsymm]
    ring
  rw [hout, hnorm_expand, hcross, hquad, hM]
  ring

/-- **Burrage–Butcher BN-Stability Theorem**: every algebraically stable Runge–Kutta tableau `T`
is contractive for arbitrary nonautonomous dissipative ODEs `y' = f(t, y)` on any real inner
product space `H` at any step size `h ≥ 0`. -/
theorem IsAlgebraicallyStable.norm_stageOutNonauto_sub_le_of_dissipative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ButcherTableau s}
    (hT : T.IsAlgebraicallyStable) {f : ℝ → H → H} {t₀ h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ i : Fin s, ∀ u v : H,
      @inner ℝ H _ (f (t₀ + h * T.nodes i) u - f (t₀ + h * T.nodes i) v) (u - v) ≤ 0)
    {y₀ y₀' : H} {Y Y' : Fin s → H}
    (hY : T.IsStageSolutionNonauto f t₀ h y₀ Y)
    (hY' : T.IsStageSolutionNonauto f t₀ h y₀' Y') :
    ‖T.stageOutNonauto f t₀ h y₀ Y - T.stageOutNonauto f t₀ h y₀' Y'‖ ≤ ‖y₀ - y₀'‖ := by
  have hsq : ‖T.stageOutNonauto f t₀ h y₀ Y - T.stageOutNonauto f t₀ h y₀' Y'‖ ^ 2 ≤
      ‖y₀ - y₀'‖ ^ 2 := by
    rw [T.norm_stageOutNonauto_sub_sq hY hY']
    have h1 : ∑ i : Fin s, T.weights i *
        @inner ℝ H _ (f (t₀ + h * T.nodes i) (Y i) - f (t₀ + h * T.nodes i) (Y' i))
          (Y i - Y' i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos ((isAlgebraicallyStable_iff.mp hT).1 i)
          (hdiss i (Y i) (Y' i))
    have h2 : 0 ≤ ∑ i : Fin s, ∑ j : Fin s, T.burrageButcherMatrix i j *
        @inner ℝ H _ (f (t₀ + h * T.nodes i) (Y i) - f (t₀ + h * T.nodes i) (Y' i))
          (f (t₀ + h * T.nodes j) (Y j) - f (t₀ + h * T.nodes j) (Y' j)) :=
      (isAlgebraicallyStable_iff.mp hT).2.sum_inner_nonneg
        (fun i ↦ f (t₀ + h * T.nodes i) (Y i) - f (t₀ + h * T.nodes i) (Y' i))
    nlinarith [sq_nonneg h]
  nlinarith [norm_nonneg (T.stageOutNonauto f t₀ h y₀ Y - T.stageOutNonauto f t₀ h y₀' Y'),
    norm_nonneg (y₀ - y₀')]

/-- **Multi-Step Variable-Step BN-Stability**: along any sequence of nonautonomous Runge–Kutta
steps of an algebraically stable tableau `T` with arbitrary nonnegative step sizes `h_k ≥ 0` on a
dissipative vector field `f : ℝ → H → H`, the distance between two discrete trajectories is
nonincreasing: `‖y n - y' n‖ ≤ ‖y 0 - y' 0‖`. -/
theorem IsAlgebraicallyStable.norm_rollout_sub_le_of_dissipative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ButcherTableau s}
    (hT : T.IsAlgebraicallyStable) {f : ℝ → H → H} {t h : ℕ → ℝ} {y y' : ℕ → H}
    {Y Y' : ℕ → Fin s → H} {n : ℕ}
    (hh : ∀ k < n, 0 ≤ h k)
    (hdiss : ∀ k < n, ∀ i : Fin s, ∀ u v : H,
      @inner ℝ H _ (f (t k + h k * T.nodes i) u - f (t k + h k * T.nodes i) v) (u - v) ≤ 0)
    (hY : ∀ k < n, T.IsStageSolutionNonauto f (t k) (h k) (y k) (Y k))
    (hY' : ∀ k < n, T.IsStageSolutionNonauto f (t k) (h k) (y' k) (Y' k))
    (hstep : ∀ k < n, y (k + 1) = T.stageOutNonauto f (t k) (h k) (y k) (Y k))
    (hstep' : ∀ k < n, y' (k + 1) = T.stageOutNonauto f (t k) (h k) (y' k) (Y' k)) :
    ‖y n - y' n‖ ≤ ‖y 0 - y' 0‖ := by
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    have hm : ‖y m - y' m‖ ≤ ‖y 0 - y' 0‖ :=
      ih (fun k hk ↦ hh k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hdiss k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hY k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hY' k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hstep' k (Nat.lt_succ_of_lt hk))
    rw [hstep m (Nat.lt_succ_self m), hstep' m (Nat.lt_succ_self m)]
    exact (hT.norm_stageOutNonauto_sub_le_of_dissipative (hh m (Nat.lt_succ_self m))
      (hdiss m (Nat.lt_succ_self m)) (hY m (Nat.lt_succ_self m))
      (hY' m (Nat.lt_succ_self m))).trans hm

/-- **Nonautonomous Quadratic Invariant Conservation for Symplectic Tableaux**: if
`T.IsSymplecticTableau`, `B` is a symmetric bilinear form on a real vector space `E`, and
`B u (f (t₀ + h * c_i) u) = 0` for every stage time, then one nonautonomous step preserves `B`:
`B y₁ y₁ = B y₀ y₀`. -/
theorem IsSymplecticTableau.bilinear_stageOutNonauto_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau s} (hT : T.IsSymplecticTableau) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB_symm : ∀ u v : E, B u v = B v u) {f : ℝ → E → E} {t₀ h : ℝ}
    (hfB : ∀ i : Fin s, ∀ u : E, B u (f (t₀ + h * T.nodes i) u) = 0)
    {y₀ : E} {Y : Fin s → E} (hY : T.IsStageSolutionNonauto f t₀ h y₀ Y) :
    B (T.stageOutNonauto f t₀ h y₀ Y) (T.stageOutNonauto f t₀ h y₀ Y) = B y₀ y₀ := by
  let k : Fin s → E := fun i ↦ f (t₀ + h * T.nodes i) (Y i)
  let Δ : E := ∑ i : Fin s, T.weights i • k i
  have hstage : ∀ i : Fin s, y₀ = Y i - h • ∑ j : Fin s, T.matrix i j • k j := fun i ↦ by
    have hi := isStageSolutionNonauto_iff_forall.mp hY i
    rw [← hi]; abel
  have hfk : ∀ i : Fin s, B (Y i) (k i) = 0 := fun i ↦ hfB i (Y i)
  have hexpand : B (T.stageOutNonauto f t₀ h y₀ Y) (T.stageOutNonauto f t₀ h y₀ Y) =
      B y₀ y₀ + 2 * h * B y₀ Δ + h ^ 2 * B Δ Δ := by
    rw [stageOutNonauto_apply]
    change B (y₀ + h • Δ) (y₀ + h • Δ) = _
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hB_symm Δ y₀]
    ring
  have hcross : B y₀ Δ =
      -h * ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * B (k j) (k i) := by
    calc
      B y₀ Δ = ∑ i : Fin s, T.weights i * B y₀ (k i) := by
        simp [Δ, map_sum, map_smul, smul_eq_mul]
      _ = ∑ i : Fin s, T.weights i *
            (B (Y i) (k i) - h * ∑ j : Fin s, T.matrix i j * B (k j) (k i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hstage i, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          map_sum, LinearMap.sum_apply]
        simp [map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = -h * ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * B (k j) (k i) := by
        simp_rw [hfk, zero_sub, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : B Δ Δ =
      ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (k i) (k j) := by
    simp only [Δ, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB_symm (k j) (k i)]
    ring
  have hsymm1 :
      (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * B (k j) (k i)) =
        ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * B (k i) (k j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hB_symm (k j) (k i)]
  have hsymm2 :
      (∑ i : Fin s, ∑ j : Fin s, (T.weights j * T.matrix j i) * B (k i) (k j)) =
        ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * B (k i) (k j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hB_symm (k j) (k i)]
  have hzero :
      (∑ i : Fin s, ∑ j : Fin s,
          (T.weights i * T.matrix i j + T.weights j * T.matrix j i - T.weights i * T.weights j) *
            B (k i) (k j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [isSymplecticTableau_iff_forall.mp hT i j, zero_mul]
  have hM :
      2 * (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * B (k i) (k j)) -
          ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (k i) (k j) = 0 := by
    have hsplit :
        (∑ i : Fin s, ∑ j : Fin s,
            (T.weights i * T.matrix i j + T.weights j * T.matrix j i - T.weights i * T.weights j) *
              B (k i) (k j)) =
          (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.matrix i j) * B (k i) (k j)) +
          (∑ i : Fin s, ∑ j : Fin s, (T.weights j * T.matrix j i) * B (k i) (k j)) -
          (∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * B (k i) (k j)) := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith [hzero, hsplit, hsymm2]
  rw [hexpand, hcross, hsymm1, hquad]
  nlinarith [hM]

/-- **Multi-Step Nonautonomous Quadratic Invariant Conservation**: along any variable-step
nonautonomous trajectory of a symplectic Runge–Kutta tableau `T`, any symmetric quadratic
invariant `B` conserved infinitesimally by `f` at stage times satisfies
`B (y n) (y n) = B (y 0) (y 0)`. -/
theorem IsSymplecticTableau.bilinear_rollout_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau s} (hT : T.IsSymplecticTableau) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB_symm : ∀ u v : E, B u v = B v u) {f : ℝ → E → E} {t h : ℕ → ℝ} {y : ℕ → E}
    {Y : ℕ → Fin s → E} {n : ℕ}
    (hfB : ∀ k < n, ∀ i : Fin s, ∀ u : E, B u (f (t k + h k * T.nodes i) u) = 0)
    (hY : ∀ k < n, T.IsStageSolutionNonauto f (t k) (h k) (y k) (Y k))
    (hstep : ∀ k < n, y (k + 1) = T.stageOutNonauto f (t k) (h k) (y k) (Y k)) :
    B (y n) (y n) = B (y 0) (y 0) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [hstep m (Nat.lt_succ_self m),
      hT.bilinear_stageOutNonauto_self B hB_symm (hfB m (Nat.lt_succ_self m))
        (hY m (Nat.lt_succ_self m))]
    exact ih (fun k hk ↦ hfB k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hY k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))

end NonautonomousStability

end ButcherTableau

/-! ### Concrete Stability Functions and A/L/B-Stability Classifications -/

namespace NumericalAnalysis.RungeKutta

section ExplicitBarriersAndMethods

variable {s : ℕ}

/-- Every explicit consistent (order-1) Runge–Kutta method fails to be A-stable. -/
theorem not_isAStable_of_isExplicit {T : ButcherTableau s} (hT : T.IsExplicit)
    (h1 : T.IsOrderOne) : ¬ T.IsAStable :=
  hT.not_isAStable (by rw [ButcherTableau.isOrderOne_iff.mp h1]; exact one_ne_zero)

/-- Sharpness witness for the nonzero-weight hypothesis in
`ButcherTableau.IsExplicit.not_isAStable`: the degenerate 1-stage zero tableau
(`A = 0, b = 0, c = 0`) is explicit and A-stable (with constant stability function `R(z) = 1`),
yet still fails to be L-stable. -/
theorem exists_isExplicit_isAStable_zero_weights :
    ∃ T : ButcherTableau 1, T.IsExplicit ∧ T.IsAStable ∧ ¬ T.IsLStable := by
  let T : ButcherTableau 1 := ⟨0, 0, 0⟩
  have hT : T.IsExplicit := fun _ _ _ ↦ rfl
  have hpoly : T.explicitStabilityPoly = 1 := by
    rw [ButcherTableau.explicitStabilityPoly_def, Finset.sum_range_one]
    simp [T, dotProduct, ButcherTableau.complexWeights_apply]
  have hA : T.IsAStable := by
    rw [ButcherTableau.isAStable_iff]
    intro z _
    refine ⟨?_, ?_⟩
    · rw [hT.det_stabilityPencil z]; exact one_ne_zero
    · rw [hT.stabilityFunction_eq_eval_explicitStabilityPoly z, hpoly, Polynomial.eval_one,
        norm_one]
  exact ⟨T, hT, hA, hT.not_isLStable⟩

/-- The stability function of the 2-stage explicit midpoint method is `1 + z + z^2 / 2`. -/
theorem explicitMidpointTableau_stabilityFunction (z : ℂ) :
    NumericalAnalysis.explicitMidpointTableau.stabilityFunction z = Dahlquist.expTaylorPoly 2 z :=
  NumericalAnalysis.explicitMidpointTableau_isExplicit.stabilityFunction_eq_expTaylorPoly_two
    NumericalAnalysis.explicitMidpointTableau_isNodeConsistent
    NumericalAnalysis.explicitMidpointTableau_isOrderTwo z

/-- `NumericalAnalysis.explicitMidpointTableau` is not A-stable. -/
theorem not_explicitMidpointTableau_isAStable :
    ¬ NumericalAnalysis.explicitMidpointTableau.IsAStable :=
  not_isAStable_of_isExplicit NumericalAnalysis.explicitMidpointTableau_isExplicit
    NumericalAnalysis.explicitMidpointTableau_isOrderTwo.isOrderOne

/-- The stability function of Kutta's 3-stage RK3 method is `1 + z + z^2 / 2 + z^3 / 6`. -/
theorem kuttaRK3Tableau_stabilityFunction (z : ℂ) :
    ButcherTableau.kuttaRK3Tableau.stabilityFunction z = Dahlquist.expTaylorPoly 3 z :=
  ButcherTableau.kuttaRK3Tableau_isExplicit.stabilityFunction_eq_expTaylorPoly_three
    ButcherTableau.kuttaRK3Tableau_isNodeConsistent
    ButcherTableau.kuttaRK3Tableau_isOrderThree z

/-- `ButcherTableau.kuttaRK3Tableau` is not A-stable. -/
theorem not_kuttaRK3Tableau_isAStable : ¬ ButcherTableau.kuttaRK3Tableau.IsAStable :=
  not_isAStable_of_isExplicit ButcherTableau.kuttaRK3Tableau_isExplicit
    ButcherTableau.kuttaRK3Tableau_isOrderThree.isOrderTwo.isOrderOne

/-- The stability function of classical 4-stage RK4 is `1 + z + z^2 / 2 + z^3 / 6 + z^4 / 24`. -/
theorem classicRK4Tableau_stabilityFunction (z : ℂ) :
    classicRK4Tableau.stabilityFunction z = Dahlquist.expTaylorPoly 4 z :=
  classicRK4Tableau_isExplicit.stabilityFunction_eq_expTaylorPoly_four
    classicRK4Tableau_isNodeConsistent classicRK4Tableau_isOrderFour z

/-- `classicRK4Tableau` is not A-stable. -/
theorem not_classicRK4Tableau_isAStable : ¬ classicRK4Tableau.IsAStable :=
  not_isAStable_of_isExplicit classicRK4Tableau_isExplicit
    classicRK4Tableau_isOrderFour.isOrderOne

/-- The stability function of Kutta's 3/8-rule RK4 method is `1 + z + z^2 / 2 + z^3 / 6 + z^4 / 24`.
-/
theorem kuttaThreeEighths_stabilityFunction (z : ℂ) :
    ButcherTableau.kuttaThreeEighths.stabilityFunction z = Dahlquist.expTaylorPoly 4 z :=
  ButcherTableau.kuttaThreeEighths_isExplicit.stabilityFunction_eq_expTaylorPoly_four
    ButcherTableau.kuttaThreeEighths_isNodeConsistent
    ButcherTableau.kuttaThreeEighths_isOrderFour z

/-- `ButcherTableau.kuttaThreeEighths` is not A-stable. -/
theorem not_kuttaThreeEighths_isAStable : ¬ ButcherTableau.kuttaThreeEighths.IsAStable :=
  not_isAStable_of_isExplicit ButcherTableau.kuttaThreeEighths_isExplicit
    ButcherTableau.kuttaThreeEighths_isOrderFour.isOrderOne

end ExplicitBarriersAndMethods

/-! ### Implicit Trapezoidal Rule: A-Stable, Neither L-Stable Nor Algebraically Stable -/

section ImplicitTrapezoidStability

private lemma det_stabilityPencil_fin_two (T : ButcherTableau 2) (z : ℂ) :
    (T.stabilityPencil z).det =
      (1 - z * (T.matrix 0 0 : ℂ)) * (1 - z * (T.matrix 1 1 : ℂ)) -
        (-z * (T.matrix 0 1 : ℂ)) * (-z * (T.matrix 1 0 : ℂ)) := by
  rw [Matrix.det_fin_two]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  ring

private lemma det_stabilityNumerator_fin_two (T : ButcherTableau 2) (z : ℂ) :
    (T.stabilityPencil z + z • Matrix.vecMulVec 1 T.complexWeights).det =
      (1 - z * (T.matrix 0 0 : ℂ) + z * (T.weights 0 : ℂ)) *
        (1 - z * (T.matrix 1 1 : ℂ) + z * (T.weights 1 : ℂ)) -
      (-z * (T.matrix 0 1 : ℂ) + z * (T.weights 1 : ℂ)) *
        (-z * (T.matrix 1 0 : ℂ) + z * (T.weights 0 : ℂ)) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.one_apply,
    ButcherTableau.stabilityPencil_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
    Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  ring

private lemma sq_sub_ofReal_add_pos_ne_zero {z : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : z.re ≤ 0) :
    (z - (a : ℂ)) ^ 2 + (b : ℂ) ≠ 0 := by
  intro h0
  have hsq : (z - (a : ℂ)) ^ 2 = -(b : ℂ) := eq_neg_of_add_eq_zero_left h0
  have hre_sq : (z - (a : ℂ)).re ^ 2 - (z - (a : ℂ)).im ^ 2 = -b := by
    have h := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using h
  have him_sq : 2 * (z - (a : ℂ)).re * (z - (a : ℂ)).im = 0 := by
    have h := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at h
    linarith
  have hre_neg : (z - (a : ℂ)).re < 0 := by simp; linarith
  have him0 : (z - (a : ℂ)).im = 0 := by
    rcases mul_eq_zero.mp him_sq with h1 | h2
    · exfalso; linarith
    · exact h2
  rw [him0] at hre_sq
  nlinarith [sq_nonneg (z - (a : ℂ)).re]

/-- Determinant of the stability pencil of `implicitTrapezoidTableau` equals `1 - z / 2`. -/
theorem det_implicitTrapezoidTableau_stabilityPencil (z : ℂ) :
    (implicitTrapezoidTableau.stabilityPencil z).det = 1 - z / 2 := by
  rw [det_stabilityPencil_fin_two]
  simp only [implicitTrapezoidTableau_matrix_zero_zero, implicitTrapezoidTableau_matrix_zero_one,
    implicitTrapezoidTableau_matrix_one_zero, implicitTrapezoidTableau_matrix_one_one]
  push_cast
  ring

/-- Stability function of `implicitTrapezoidTableau`: the `(1, 1)` Padé approximant
`(1 + z / 2) / (1 - z / 2)` for `z ≠ 2`. -/
theorem implicitTrapezoidTableau_stabilityFunction {z : ℂ} (hz : z ≠ 2) :
    implicitTrapezoidTableau.stabilityFunction z = (1 + z / 2) / (1 - z / 2) := by
  have hdet : (implicitTrapezoidTableau.stabilityPencil z).det ≠ 0 := by
    rw [det_implicitTrapezoidTableau_stabilityPencil]
    intro h
    apply hz
    linear_combination -2 * h
  rw [implicitTrapezoidTableau.stabilityFunction_eq_det_div hdet,
    det_implicitTrapezoidTableau_stabilityPencil, det_stabilityNumerator_fin_two]
  congr 1
  simp only [implicitTrapezoidTableau_matrix_zero_zero, implicitTrapezoidTableau_matrix_zero_one,
    implicitTrapezoidTableau_matrix_one_zero, implicitTrapezoidTableau_matrix_one_one,
    implicitTrapezoidTableau_weights_apply]
  push_cast
  ring

/-- `implicitTrapezoidTableau` is A-stable (sharing the `(1, 1)` Padé stability function with
`implicitMidpointTableau`). -/
theorem implicitTrapezoidTableau_isAStable : implicitTrapezoidTableau.IsAStable := by
  rw [ButcherTableau.isAStable_iff]
  intro z hz
  have hz2 : z ≠ 2 := by
    intro h
    subst h
    norm_num at hz
  refine ⟨?_, ?_⟩
  · rw [det_implicitTrapezoidTableau_stabilityPencil]
    intro h
    apply hz2
    linear_combination -2 * h
  · rw [implicitTrapezoidTableau_stabilityFunction hz2,
      ← implicitMidpointTableau_stabilityFunction hz2]
    exact (ButcherTableau.isAStable_iff.mp implicitMidpointTableau_isAStable z hz).2

/-- `implicitTrapezoidTableau` is not L-stable: along `z = i n` (`n : ℕ`) its stability function
has unit modulus `‖R(i n)‖ = 1`, hence does not tend to `0` at infinity. -/
theorem not_implicitTrapezoidTableau_isLStable : ¬ implicitTrapezoidTableau.IsLStable := by
  intro hL
  have hseq : Filter.Tendsto (fun n : ℕ ↦ Complex.I * (n : ℂ)) Filter.atTop
      (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa [norm_mul] using tendsto_natCast_atTop_atTop (R := ℝ)
  have h0 : Filter.Tendsto
      (fun n : ℕ ↦ ‖implicitTrapezoidTableau.stabilityFunction (Complex.I * (n : ℂ))‖)
      Filter.atTop (𝓝 0) := by
    have hc := continuous_norm.continuousAt.tendsto.comp
      ((ButcherTableau.isLStable_iff.mp hL).2.comp hseq)
    simpa [Function.comp_def] using hc
  have h1 : (fun n : ℕ ↦ ‖implicitTrapezoidTableau.stabilityFunction (Complex.I * (n : ℂ))‖) =
      fun _ ↦ (1 : ℝ) := by
    ext n
    have hne2 : Complex.I * (n : ℂ) ≠ 2 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    rw [implicitTrapezoidTableau_stabilityFunction hne2,
      ← implicitMidpointTableau_stabilityFunction hne2]
    exact norm_implicitMidpointTableau_stabilityFunction_imag (n : ℝ)
  rw [h1] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- `implicitTrapezoidTableau` is **not** algebraically stable: its Burrage–Butcher matrix has
`(0, 0)` entry `-1 / 4 < 0`, separating A-stability from algebraic stability (and BN-stability). -/
theorem not_implicitTrapezoidTableau_isAlgebraicallyStable :
    ¬ implicitTrapezoidTableau.IsAlgebraicallyStable := by
  intro halg
  have hpsd := (ButcherTableau.isAlgebraicallyStable_iff.mp halg).2
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  have hnonneg : 0 ≤ dotProduct (star e₀)
      (Matrix.mulVec implicitTrapezoidTableau.burrageButcherMatrix e₀) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 e₀
  have hval : dotProduct (star e₀)
      (Matrix.mulVec implicitTrapezoidTableau.burrageButcherMatrix e₀) = -(1 / 4 : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, e₀, Pi.single_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ButcherTableau.burrageButcherMatrix_apply, implicitTrapezoidTableau_weights_apply,
      implicitTrapezoidTableau_matrix_zero_zero]
    norm_num
  linarith

/-- `implicitTrapezoidTableau` is not symplectic. -/
theorem not_implicitTrapezoidTableau_isSymplecticTableau :
    ¬ implicitTrapezoidTableau.IsSymplecticTableau := by
  intro hsymp
  have h00 := ButcherTableau.isSymplecticTableau_iff_forall.mp hsymp 0 0
  simp only [implicitTrapezoidTableau_weights_apply,
    implicitTrapezoidTableau_matrix_zero_zero] at h00
  norm_num at h00

end ImplicitTrapezoidStability

/-! ### 2-Stage Radau IIA: Order-3, Algebraically Stable, L-Stable, Non-Symplectic -/

section RadauIIA2Stability

/-- Entry formula for the Burrage–Butcher matrix of `ButcherTableau.radauIIA2`:
`M = [[1/16, -1/16], [-1/16, 1/16]] = (1/4, -1/4)ᵀ (1/4, -1/4)`. -/
lemma radauIIA2_burrageButcherMatrix_apply (i j : Fin 2) :
    ButcherTableau.radauIIA2.burrageButcherMatrix i j =
      if i = j then (1 / 16 : ℝ) else -(1 / 16 : ℝ) := by
  rw [ButcherTableau.burrageButcherMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ButcherTableau.radauIIA2_weights_zero,
      ButcherTableau.radauIIA2_weights_one, ButcherTableau.radauIIA2_matrix_zero_zero,
      ButcherTableau.radauIIA2_matrix_zero_one, ButcherTableau.radauIIA2_matrix_one_zero,
      ButcherTableau.radauIIA2_matrix_one_one, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] <;>
    norm_num

/-- `ButcherTableau.radauIIA2` is algebraically stable (hence BN-stable for all nonautonomous
dissipative problems). -/
theorem radauIIA2_isAlgebraicallyStable : ButcherTableau.radauIIA2.IsAlgebraicallyStable := by
  rw [ButcherTableau.isAlgebraicallyStable_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · rw [Fin.zero_eta, ButcherTableau.radauIIA2_weights_zero]; norm_num
    · rw [Fin.mk_one, ButcherTableau.radauIIA2_weights_one]; norm_num
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨ButcherTableau.radauIIA2.isHermitian_burrageButcherMatrix, fun x ↦ ?_⟩
    have hquad : dotProduct (star x)
        (Matrix.mulVec ButcherTableau.radauIIA2.burrageButcherMatrix x) =
        ((x 0 - x 1) / 4) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two,
        radauIIA2_burrageButcherMatrix_apply, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
      ring
    rw [hquad]
    exact sq_nonneg _

/-- `ButcherTableau.radauIIA2` is not symplectic (it dissipates quadratic energy). -/
theorem not_radauIIA2_isSymplecticTableau : ¬ ButcherTableau.radauIIA2.IsSymplecticTableau := by
  intro hsymp
  have h00 := congrFun (congrFun (ButcherTableau.isSymplecticTableau_iff.mp hsymp) 0) 0
  rw [radauIIA2_burrageButcherMatrix_apply] at h00
  norm_num at h00

/-- Determinant of the stability pencil of `ButcherTableau.radauIIA2` equals
`1 - 2 * z / 3 + z ^ 2 / 6`. -/
theorem det_radauIIA2_stabilityPencil (z : ℂ) :
    (ButcherTableau.radauIIA2.stabilityPencil z).det = 1 - 2 * z / 3 + z ^ 2 / 6 := by
  rw [det_stabilityPencil_fin_two]
  simp only [ButcherTableau.radauIIA2_matrix_zero_zero, ButcherTableau.radauIIA2_matrix_zero_one,
    ButcherTableau.radauIIA2_matrix_one_zero, ButcherTableau.radauIIA2_matrix_one_one]
  push_cast
  ring

/-- The stability pencil of `ButcherTableau.radauIIA2` is nonsingular on the closed left half-plane
`{z : ℂ | z.re ≤ 0}` (its poles lie at `2 ± i √2` in the right half-plane). -/
theorem det_radauIIA2_stabilityPencil_ne_zero {z : ℂ} (hz : z.re ≤ 0) :
    (ButcherTableau.radauIIA2.stabilityPencil z).det ≠ 0 := by
  rw [det_radauIIA2_stabilityPencil]
  intro h0
  apply sq_sub_ofReal_add_pos_ne_zero (a := 2) (b := 2) (by norm_num) (by norm_num) hz
  push_cast
  linear_combination 6 * h0

/-- Stability function of `ButcherTableau.radauIIA2`: the `(1, 2)` Padé approximant
`(1 + z / 3) / (1 - 2 * z / 3 + z ^ 2 / 6)` whenever the denominator is nonzero. -/
theorem radauIIA2_stabilityFunction {z : ℂ} (hz : 1 - 2 * z / 3 + z ^ 2 / 6 ≠ 0) :
    ButcherTableau.radauIIA2.stabilityFunction z = (1 + z / 3) / (1 - 2 * z / 3 + z ^ 2 / 6) := by
  have hdet : (ButcherTableau.radauIIA2.stabilityPencil z).det ≠ 0 := by
    rwa [det_radauIIA2_stabilityPencil]
  rw [ButcherTableau.radauIIA2.stabilityFunction_eq_det_div hdet, det_radauIIA2_stabilityPencil,
    det_stabilityNumerator_fin_two]
  congr 1
  simp only [ButcherTableau.radauIIA2_matrix_zero_zero, ButcherTableau.radauIIA2_matrix_zero_one,
    ButcherTableau.radauIIA2_matrix_one_zero, ButcherTableau.radauIIA2_matrix_one_one,
    ButcherTableau.radauIIA2_weights_zero, ButcherTableau.radauIIA2_weights_one]
  push_cast
  ring

/-- `ButcherTableau.radauIIA2` is A-stable. -/
theorem radauIIA2_isAStable : ButcherTableau.radauIIA2.IsAStable :=
  radauIIA2_isAlgebraicallyStable.isAStable fun _ hz ↦ det_radauIIA2_stabilityPencil_ne_zero hz

/-- `ButcherTableau.radauIIA2` is L-stable (A-stable with `R(z) → 0` as `‖z‖ → ∞`). -/
theorem radauIIA2_isLStable : ButcherTableau.radauIIA2.IsLStable := by
  rw [ButcherTableau.isLStable_iff]
  refine ⟨radauIIA2_isAStable, ?_⟩
  have hdetA : IsUnit ButcherTableau.radauIIA2.matrix.det := by
    have hval : ButcherTableau.radauIIA2.matrix.det = 1 / 6 := by
      rw [Matrix.det_fin_two, ButcherTableau.radauIIA2_matrix_zero_zero,
        ButcherTableau.radauIIA2_matrix_zero_one, ButcherTableau.radauIIA2_matrix_one_zero,
        ButcherTableau.radauIIA2_matrix_one_one]
      norm_num
    rw [hval]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hrow : ∃ r : Fin 2, ∀ j : Fin 2,
      ButcherTableau.radauIIA2.matrix r j = ButcherTableau.radauIIA2.weights j :=
    ⟨1, fun j ↦ by
      fin_cases j
      · simp [ButcherTableau.radauIIA2_matrix_one_zero, ButcherTableau.radauIIA2_weights_zero]
      · simp [ButcherTableau.radauIIA2_matrix_one_one, ButcherTableau.radauIIA2_weights_one]⟩
  exact ButcherTableau.radauIIA2.tendsto_stabilityFunction_cobounded_zero hdetA hrow

end RadauIIA2Stability

/-! ### 2-Stage Gauss–Legendre: Order-4, Symplectic, Algebraically Stable, A-Stable, Not L-Stable -/

section GaussLegendreTwoStability

/-- `gaussLegendreTwoTableau` satisfies all eight classical fourth-order Butcher conditions
(`IsOrderFour`), combining its third-order and four fourth-order tree conditions. -/
theorem gaussLegendreTwoTableau_isOrderFour : gaussLegendreTwoTableau.IsOrderFour := by
  rw [ButcherTableau.isOrderFour_iff]
  exact ⟨gaussLegendreTwoTableau_isOrderThree,
    gaussLegendreTwoTableau_orderFour_bushy,
    gaussLegendreTwoTableau_orderFour_mixed,
    gaussLegendreTwoTableau_orderFour_tall,
    gaussLegendreTwoTableau_orderFour_chain⟩

/-- `gaussLegendreTwoTableau` is algebraically stable (hence BN-stable for all nonautonomous
dissipative ODEs). -/
theorem gaussLegendreTwoTableau_isAlgebraicallyStable :
    gaussLegendreTwoTableau.IsAlgebraicallyStable :=
  gaussLegendreTwoTableau_isSymplecticTableau.isAlgebraicallyStable fun _ ↦ by
    rw [gaussLegendreTwoTableau_weights_apply]; norm_num

/-- Determinant of the stability pencil of `gaussLegendreTwoTableau` equals
`1 - z / 2 + z ^ 2 / 12`. -/
theorem det_gaussLegendreTwoTableau_stabilityPencil (z : ℂ) :
    (gaussLegendreTwoTableau.stabilityPencil z).det = 1 - z / 2 + z ^ 2 / 12 := by
  rw [det_stabilityPencil_fin_two]
  simp only [gaussLegendreTwoTableau_matrix_zero_zero, gaussLegendreTwoTableau_matrix_zero_one,
    gaussLegendreTwoTableau_matrix_one_zero, gaussLegendreTwoTableau_matrix_one_one]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  push_cast
  linear_combination (z ^ 2 / 36) * hsq

/-- The stability pencil of `gaussLegendreTwoTableau` is nonsingular on the closed left half-plane
`{z : ℂ | z.re ≤ 0}` (its poles lie at `3 ± i √3`). -/
theorem det_gaussLegendreTwoTableau_stabilityPencil_ne_zero {z : ℂ} (hz : z.re ≤ 0) :
    (gaussLegendreTwoTableau.stabilityPencil z).det ≠ 0 := by
  rw [det_gaussLegendreTwoTableau_stabilityPencil]
  intro h0
  apply sq_sub_ofReal_add_pos_ne_zero (a := 3) (b := 3) (by norm_num) (by norm_num) hz
  push_cast
  linear_combination 12 * h0

/-- Stability function of `gaussLegendreTwoTableau`: the `(2, 2)` diagonal Padé approximant
`(1 + z / 2 + z ^ 2 / 12) / (1 - z / 2 + z ^ 2 / 12)` whenever the denominator is nonzero. -/
theorem gaussLegendreTwoTableau_stabilityFunction {z : ℂ}
    (hz : 1 - z / 2 + z ^ 2 / 12 ≠ 0) :
    gaussLegendreTwoTableau.stabilityFunction z =
      (1 + z / 2 + z ^ 2 / 12) / (1 - z / 2 + z ^ 2 / 12) := by
  have hdet : (gaussLegendreTwoTableau.stabilityPencil z).det ≠ 0 := by
    rwa [det_gaussLegendreTwoTableau_stabilityPencil]
  rw [gaussLegendreTwoTableau.stabilityFunction_eq_det_div hdet,
    det_gaussLegendreTwoTableau_stabilityPencil, det_stabilityNumerator_fin_two]
  congr 1
  simp only [gaussLegendreTwoTableau_matrix_zero_zero, gaussLegendreTwoTableau_matrix_zero_one,
    gaussLegendreTwoTableau_matrix_one_zero, gaussLegendreTwoTableau_matrix_one_one,
    gaussLegendreTwoTableau_weights_apply]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  push_cast
  linear_combination (z ^ 2 / 36) * hsq

/-- `gaussLegendreTwoTableau` is A-stable. -/
theorem gaussLegendreTwoTableau_isAStable : gaussLegendreTwoTableau.IsAStable :=
  gaussLegendreTwoTableau_isAlgebraicallyStable.isAStable fun _ hz ↦
    det_gaussLegendreTwoTableau_stabilityPencil_ne_zero hz

/-- `gaussLegendreTwoTableau` is not L-stable: along the negative real axis `z = -n`,
`R(-n) → 1 ≠ 0` as `n → ∞`. -/
theorem not_gaussLegendreTwoTableau_isLStable : ¬ gaussLegendreTwoTableau.IsLStable := by
  intro hL
  have htend : Filter.Tendsto (fun n : ℕ ↦ gaussLegendreTwoTableau.stabilityFunction (-(n : ℂ)))
      Filter.atTop (𝓝 0) := by
    have hcob : Filter.Tendsto (fun n : ℕ ↦ -(n : ℂ)) Filter.atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_natCast_atTop_atTop (R := ℝ)
    exact (ButcherTableau.isLStable_iff.mp hL).2.comp hcob
  have htend1 : Filter.Tendsto (fun n : ℕ ↦ gaussLegendreTwoTableau.stabilityFunction (-(n : ℂ)))
      Filter.atTop (𝓝 1) := by
    have hform : ∀ n : ℕ, 1 ≤ n →
        gaussLegendreTwoTableau.stabilityFunction (-(n : ℂ)) =
          (12 / (n : ℂ) ^ 2 - 6 / (n : ℂ) + 1) / (12 / (n : ℂ) ^ 2 + 6 / (n : ℂ) + 1) := by
      intro n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hre : (-(n : ℂ)).re ≤ 0 := by simp
      have hden : 1 - (-(n : ℂ)) / 2 + (-(n : ℂ)) ^ 2 / 12 ≠ 0 := by
        have hdet := det_gaussLegendreTwoTableau_stabilityPencil_ne_zero hre
        rwa [det_gaussLegendreTwoTableau_stabilityPencil] at hdet
      have hden2 : (12 : ℂ) / (n : ℂ) ^ 2 + 6 / (n : ℂ) + 1 ≠ 0 := by
        intro h0
        apply hden
        have hmul : (12 + 6 * (n : ℂ) + (n : ℂ) ^ 2) = 0 := by
          have := congrArg (fun w : ℂ ↦ w * (n : ℂ) ^ 2) h0
          field_simp [hn0] at this
          linear_combination this
        linear_combination hmul / 12
      rw [gaussLegendreTwoTableau_stabilityFunction hden, div_eq_div_iff hden hden2]
      field_simp [hn0]
      ring
    have hinv_real : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) Filter.atTop (𝓝 0) := by
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hinv_real
      simpa [Function.comp_def] using hc
    have hinv2 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℂ) ^ 2)⁻¹) Filter.atTop (𝓝 0) := by
      have : (fun n : ℕ ↦ ((n : ℂ) ^ 2)⁻¹) = fun n : ℕ ↦ ((n : ℂ))⁻¹ * ((n : ℂ))⁻¹ := by
        ext n; rw [sq, mul_inv]
      rw [this]
      simpa using hinv.mul hinv
    have hnum : Filter.Tendsto (fun n : ℕ ↦ (12 : ℂ) / (n : ℂ) ^ 2 - 6 / (n : ℂ) + 1)
        Filter.atTop (𝓝 (1 : ℂ)) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_const_nhds.mul hinv2).sub (tendsto_const_nhds.mul hinv)).add tendsto_const_nhds
    have hden' : Filter.Tendsto (fun n : ℕ ↦ (12 : ℂ) / (n : ℂ) ^ 2 + 6 / (n : ℂ) + 1)
        Filter.atTop (𝓝 (1 : ℂ)) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_const_nhds.mul hinv2).add (tendsto_const_nhds.mul hinv)).add tendsto_const_nhds
    have hdiv : Filter.Tendsto
        (fun n : ℕ ↦ (12 / (n : ℂ) ^ 2 - 6 / (n : ℂ) + 1) /
          (12 / (n : ℂ) ^ 2 + 6 / (n : ℂ) + 1)) Filter.atTop (𝓝 (1 : ℂ)) := by
      simpa [Pi.div_def] using hnum.div hden' one_ne_zero
    exact hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (hform n hn).symm⟩)
  exact one_ne_zero (tendsto_nhds_unique htend1 htend)

end GaussLegendreTwoStability

/-! ### Complete Stability-Class Separation Witness -/

section SeparationWitness

/-- Comprehensive separation witness across the classical Runge–Kutta stability classes:
1. `classicRK4Tableau`: explicit, order 4, neither A-stable nor algebraically stable;
2. `implicitTrapezoidTableau`: order 2, A-stable, neither L-stable nor algebraically stable;
3. `implicitMidpointTableau`: order 2, symplectic, algebraically stable, A-stable, not L-stable;
4. `ButcherTableau.radauIIA2`: order 3, algebraically stable, L-stable, not symplectic;
5. `gaussLegendreTwoTableau`: order 4, symplectic, algebraically stable, A-stable, not L-stable. -/
theorem exists_dahlquist_stability_separation :
    (classicRK4Tableau.IsExplicit ∧ classicRK4Tableau.IsOrderFour ∧
        ¬ classicRK4Tableau.IsAStable ∧ ¬ classicRK4Tableau.IsAlgebraicallyStable) ∧
      (implicitTrapezoidTableau.IsOrderTwo ∧ implicitTrapezoidTableau.IsAStable ∧
        ¬ implicitTrapezoidTableau.IsLStable ∧ ¬ implicitTrapezoidTableau.IsAlgebraicallyStable) ∧
      (implicitMidpointTableau.IsOrderTwo ∧ implicitMidpointTableau.IsSymplecticTableau ∧
        implicitMidpointTableau.IsAStable ∧ ¬ implicitMidpointTableau.IsLStable) ∧
      (ButcherTableau.radauIIA2.IsOrderThree ∧ ButcherTableau.radauIIA2.IsAlgebraicallyStable ∧
        ButcherTableau.radauIIA2.IsLStable ∧ ¬ ButcherTableau.radauIIA2.IsSymplecticTableau) ∧
      (gaussLegendreTwoTableau.IsOrderFour ∧ gaussLegendreTwoTableau.IsSymplecticTableau ∧
        gaussLegendreTwoTableau.IsAlgebraicallyStable ∧ gaussLegendreTwoTableau.IsAStable ∧
        ¬ gaussLegendreTwoTableau.IsLStable) :=
  ⟨⟨classicRK4Tableau_isExplicit, classicRK4Tableau_isOrderFour, not_classicRK4Tableau_isAStable,
      classicRK4Tableau_isExplicit.not_isAlgebraicallyStable ⟨0, by norm_num⟩⟩,
    ⟨implicitTrapezoidTableau_isOrderTwo, implicitTrapezoidTableau_isAStable,
      not_implicitTrapezoidTableau_isLStable, not_implicitTrapezoidTableau_isAlgebraicallyStable⟩,
    ⟨implicitMidpointTableau_isOrderTwo, implicitMidpointTableau_isSymplecticTableau,
      implicitMidpointTableau_isAStable, not_implicitMidpointTableau_isLStable⟩,
    ⟨ButcherTableau.radauIIA2_isOrderThree, radauIIA2_isAlgebraicallyStable, radauIIA2_isLStable,
      not_radauIIA2_isSymplecticTableau⟩,
    ⟨gaussLegendreTwoTableau_isOrderFour, gaussLegendreTwoTableau_isSymplecticTableau,
      gaussLegendreTwoTableau_isAlgebraicallyStable, gaussLegendreTwoTableau_isAStable,
      not_gaussLegendreTwoTableau_isLStable⟩⟩

end SeparationWitness

end NumericalAnalysis.RungeKutta

end
