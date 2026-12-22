module

public import PaperLib.NumericalAnalysis.Approximation.ExpRationalOrder
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.GaussCollocation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Padé Coprimality, Gauss–Legendre Collocation Stability, and Diagonal Padé $A$-Stability

Bezout coprimality and uniqueness of $[k/m]$ exponential Padé approximants
`padeExpNum k m / padeExpDenom k m`, symplecticity and algebraic stability of the $(M+1)$-stage
Gauss–Legendre collocation Runge–Kutta method `ButcherTableau.gaussCollocation M`, identification
of its linear stability function with the $[M+1/M+1]$ diagonal Padé approximant, and
unconditional $A$-stability and imaginary-axis unimodularity of diagonal Padé approximants.

## Main declarations

* `Polynomial.isCoprime_padeExp`, `Polynomial.isCoprime_padeExp_map`,
  `Polynomial.eq_C_mul_padeExp_of_isExpRationalOrder`: Bezout coprimality and uniqueness of
  rational exponential approximants of order $k + m$.
* `ButcherTableau.isSymplecticTableau_gaussCollocation`,
  `ButcherTableau.isAlgebraicallyStable_gaussCollocation`,
  `ButcherTableau.det_stabilityPencil_ne_zero_gaussCollocation_of_aeval_ne_zero`,
  `ButcherTableau.stabilityFunction_gaussCollocation`: symplecticity, algebraic stability,
  stability-pencil invertibility, and diagonal Padé identification $[M+1/M+1]$ for
  `gaussCollocation M`.
* `Polynomial.aeval_padeExpDenom_diag_ne_zero`,
  `ButcherTableau.isAStable_gaussCollocation`, `Polynomial.isAStableAmplification_padeExp_diag`,
  `Polynomial.norm_aeval_padeExp_diag_imag`: closed left half-plane zero-freeness, $A$-stability,
  and imaginary-axis unimodularity $|p_{M,M}(iy) / q_{M,M}(iy)| = 1$.

## References

* Chongmin Song, Xiaoran Zhang, Sascha Eisenträger, Ankit Ankit, *High-order implicit time
  integration scheme with controllable numerical dissipation based on mixed-order Padé
  expansions*, arXiv:2206.04183 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.NumericalAnalysis.Approximation
open scoped Nat Polynomial Matrix Topology

namespace Polynomial

/-! ### Coprimality and Uniqueness of `[k/m]` Exponential Padé Approximants -/

section PadeCoprime

/-- Over $\mathbb{Q}$, the $[k/m]$ exponential Padé numerator and denominator polynomials are
coprime in $\mathbb{Q}[X]$. -/
theorem isCoprime_padeExp (k m : ℕ) : IsCoprime (padeExpNum k m) (padeExpDenom k m) := by
  classical
  let P := padeExpNum k m
  let Q := padeExpDenom k m
  let g := EuclideanDomain.gcd P Q
  have hP_id : (padeExpNum k m).map (algebraMap ℚ ℚ) = P := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
  have hQ_id : (padeExpDenom k m).map (algebraMap ℚ ℚ) = Q := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
  have hordPQ : IsExpRationalOrder P Q (k + m) := by
    rw [← hP_id, ← hQ_id]
    exact isExpRationalOrder_padeExp (K := ℚ) k m
  have hord : IsExpRationalOrder (P / g) (Q / g) (k + m) :=
    hordPQ.div_of_dvd (EuclideanDomain.gcd_dvd_left P Q) (EuclideanDomain.gcd_dvd_right P Q)
  have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hgQ : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  have hP0 : P ≠ 0 := padeExpNum_ne_zero k m
  have hQ0 : Q ≠ 0 := padeExpDenom_ne_zero k m
  have hg0 : g ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hgP))
  have hPq0 : P / g ≠ 0 := fun h ↦ by
    have hmul := EuclideanDomain.mul_div_cancel' hg0 hgP
    rw [h, mul_zero] at hmul
    exact hP0 hmul.symm
  have hQq0 : Q / g ≠ 0 := fun h ↦ by
    have hmul := EuclideanDomain.mul_div_cancel' hg0 hgQ
    rw [h, mul_zero] at hmul
    exact hQ0 hmul.symm
  have hdegP : g.natDegree + (P / g).natDegree = k := by
    rw [← natDegree_mul hg0 hPq0, EuclideanDomain.mul_div_cancel' hg0 hgP]
    exact natDegree_padeExpNum k m
  have hdegQ : g.natDegree + (Q / g).natDegree = m := by
    rw [← natDegree_mul hg0 hQq0, EuclideanDomain.mul_div_cancel' hg0 hgQ]
    exact natDegree_padeExpDenom k m
  have hbar := hord.le_add_natDegree
  have hg_deg : g.natDegree = 0 := by omega
  have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hg_deg
  have hg0' : g.coeff 0 ≠ 0 := fun h ↦ hg0 (by rw [hgC, h, map_zero])
  have hbez := EuclideanDomain.gcd_eq_gcd_ab P Q
  refine ⟨C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA P Q,
    C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB P Q, ?_⟩
  have hmul : C (g.coeff 0)⁻¹ * g = 1 := by
    conv_lhs => rhs; rw [hgC]
    rw [← C_mul, inv_mul_cancel₀ hg0', map_one]
  calc
    C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA P Q * P +
        C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB P Q * Q
        = C (g.coeff 0)⁻¹ * (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) := by
          ring
    _ = C (g.coeff 0)⁻¹ * g := by rw [← hbez]
    _ = 1 := hmul

/-- Over any commutative ring $K$ equipped with a $\mathbb{Q}$-algebra structure (in particular any
characteristic-zero field), the mapped $[k/m]$ Padé polynomials remain coprime in $K[X]$. -/
theorem isCoprime_padeExp_map {K : Type*} [CommRing K] [Algebra ℚ K] (k m : ℕ) :
    IsCoprime ((padeExpNum k m).map (algebraMap ℚ K))
      ((padeExpDenom k m).map (algebraMap ℚ K)) := by
  simpa [Polynomial.coe_mapRingHom] using
    (isCoprime_padeExp k m).map (Polynomial.mapRingHom (algebraMap ℚ K))

/-- Uniqueness of rational exponential approximants of Padé order $k + m$: over any
characteristic-zero field $K$, any pair $(N, D)$ with $\deg N \le k$, $\deg D \le m$, and
`IsExpRationalOrder N D (k + m)` is the scalar multiple $D(0) \cdot (p_{k,m}, q_{k,m})$. -/
theorem eq_C_mul_padeExp_of_isExpRationalOrder {K : Type*} [Field K] [CharZero K]
    {N D : K[X]} {k m : ℕ} (hord : IsExpRationalOrder N D (k + m))
    (hN : N.natDegree ≤ k) (hD : D.natDegree ≤ m) :
    N = C (D.eval 0) * (padeExpNum k m).map (algebraMap ℚ K) ∧
      D = C (D.eval 0) * (padeExpDenom k m).map (algebraMap ℚ K) := by
  let P : K[X] := (padeExpNum k m).map (algebraMap ℚ K)
  let Q : K[X] := (padeExpDenom k m).map (algebraMap ℚ K)
  have hPdeg : P.natDegree = k := by
    dsimp [P]
    rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, natDegree_padeExpNum]
  have hQdeg : Q.natDegree = m := by
    dsimp [Q]
    rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, natDegree_padeExpDenom]
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero (padeExpNum_ne_zero k m)
  have hQ0 : Q ≠ 0 := Polynomial.map_ne_zero (padeExpDenom_ne_zero k m)
  have hpade : IsExpRationalOrder P Q (k + m) := isExpRationalOrder_padeExp k m
  have hord' := (isExpRationalOrder_iff N D (k + m)).mp hord
  have hpade' := (isExpRationalOrder_iff P Q (k + m)).mp hpade
  have hcast : ∀ A B : K[X], ((A * B : K[X]) : PowerSeries K) =
      (A : PowerSeries K) * (B : PowerSeries K) := fun A B ↦ by ext n; simp [PowerSeries.coeff_mul]
  have hident : ((D * P - N * Q : K[X]) : PowerSeries K) =
      (Q : PowerSeries K) * ((D : PowerSeries K) * PowerSeries.exp K - (N : PowerSeries K)) -
        (D : PowerSeries K) *
          ((Q : PowerSeries K) * PowerSeries.exp K - (P : PowerSeries K)) := by
    rw [Polynomial.coe_sub, hcast, hcast]
    ring
  have hdiff_deg : (D * P - N * Q).natDegree ≤ k + m :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_le).trans (by rw [hPdeg]; omega))
      ((natDegree_mul_le).trans (by rw [hQdeg]; omega)))
  have hdiff_zero : D * P - N * Q = 0 := by
    ext n
    rw [coeff_zero]
    by_cases hn : n ≤ k + m
    · rw [← Polynomial.coeff_coe, hident, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.sum_eq_zero fun ij hij ↦ by
          have := Finset.mem_antidiagonal.mp hij
          rw [hord'.2 ij.2 (by omega), mul_zero],
        Finset.sum_eq_zero fun ij hij ↦ by
          have := Finset.mem_antidiagonal.mp hij
          rw [hpade'.2 ij.2 (by omega), mul_zero], sub_zero]
    · exact coeff_eq_zero_of_natDegree_lt (hdiff_deg.trans_lt (lt_of_not_ge hn))
  have hmul_eq : D * P = N * Q := sub_eq_zero.mp hdiff_zero
  have hQdvd : Q ∣ D := by
    change (padeExpDenom k m).map (algebraMap ℚ K) ∣ D
    exact (isCoprime_padeExp_map (K := K) k m).symm.dvd_of_dvd_mul_right
      ⟨N, by dsimp [P, Q] at hmul_eq; rw [mul_comm _ N]; exact hmul_eq⟩
  obtain ⟨G, hDG⟩ := hQdvd
  have hG0 : G ≠ 0 := fun h ↦ hord.denom_ne_zero (by rw [hDG, h, mul_zero])
  have hGdeg : G.natDegree = 0 := by
    have hm := congrArg natDegree hDG
    rw [natDegree_mul hQ0 hG0, hQdeg] at hm
    omega
  let c : K := G.coeff 0
  have hc : G = C c := eq_C_of_natDegree_eq_zero hGdeg
  have hDc : D = C c * Q := by rw [hDG, hc, mul_comm]
  have hQeval0 : Q.eval 0 = 1 := by
    dsimp [Q]
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, eval_zero_padeExpDenom,
      map_one]
  have hc_eq : c = D.eval 0 := by
    have hev := congrArg (eval 0) hDc
    simpa [eval_mul, eval_C, hQeval0] using hev.symm
  have hDc' : D = C (D.eval 0) * Q := by rwa [← hc_eq]
  have hN_eq : N = C (D.eval 0) * P := by
    have hmul' : (C (D.eval 0) * P - N) * Q = 0 := by
      calc
        (C (D.eval 0) * P - N) * Q = (C (D.eval 0) * Q) * P - N * Q := by ring
        _ = D * P - N * Q := by rw [← hDc']
        _ = 0 := hdiff_zero
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_right hQ0)).symm
  exact ⟨hN_eq, hDc'⟩

end PadeCoprime

end Polynomial

/-! ### Symplecticity, Stability Function, and $A$-Stability of Gauss–Legendre Collocation -/

namespace ButcherTableau

section GaussCollocationStability

private noncomputable def antiderivZeroPoly (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)

private lemma natDegree_antiderivZeroPoly_le (p : ℝ[X]) :
    (antiderivZeroPoly p).natDegree ≤ p.natDegree + 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hkle : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  omega

private lemma derivative_antiderivZeroPoly (p : ℝ[X]) :
    (antiderivZeroPoly p).derivative = p := by
  rw [antiderivZeroPoly, Polynomial.derivative_sum]
  ext n
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (p.natDegree + 1),
      ((Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)).derivative).coeff n =
        if k = n then p.coeff n else 0 := fun k _ ↦ by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hnk : k = n
    · subst k
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [↓reduceIte]
      push_cast
      field_simp [hne]
    · simp [hnk, Ne.symm hnk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (by simp only [Finset.mem_range] at hn; omega)).symm

private lemma eval_zero_antiderivZeroPoly (p : ℝ[X]) :
    (antiderivZeroPoly p).eval 0 = 0 := by
  simp [antiderivZeroPoly, Polynomial.eval_finsetSum]

private lemma integral_eq_eval_antiderivZeroPoly (p : ℝ[X]) (c : ℝ) :
    ∫ τ in (0 : ℝ)..c, p.eval τ = (antiderivZeroPoly p).eval c := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ (antiderivZeroPoly p).eval t)
    (f' := fun t ↦ p.eval t)
    (fun t _ ↦ by
      simpa only [derivative_antiderivZeroPoly] using (antiderivZeroPoly p).hasDerivAt t)
    (p.continuous.intervalIntegrable 0 c)
  rw [hint, eval_zero_antiderivZeroPoly, sub_zero]

/-- **Symplecticity of Gauss–Legendre Collocation**: every $(M + 1)$-stage Gauss–Legendre
collocation Runge–Kutta tableau satisfies $b_i a_{ij} + b_j a_{ji} - b_i b_j = 0$ for all
$i, j$. -/
theorem isSymplecticTableau_gaussCollocation (M : ℕ) :
    (gaussCollocation M).IsSymplecticTableau := by
  rw [isSymplecticTableau_iff_forall]
  intro i j
  let ξ := Quadrature.gaussLegendreUnitNodes M
  have hξ : Function.Injective ξ := Quadrature.injective_gaussLegendreUnitNodes M
  let bPoly : Fin (M + 1) → ℝ[X] := fun r ↦ Lagrange.basis Finset.univ ξ r
  let lPoly : Fin (M + 1) → ℝ[X] := fun r ↦ antiderivZeroPoly (bPoly r)
  have hb_deg : ∀ r : Fin (M + 1), (bPoly r).natDegree ≤ M := fun r ↦ by
    have h := Lagrange.natDegree_basis (s := (Finset.univ : Finset (Fin (M + 1)))) hξ.injOn
      (Finset.mem_univ r)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
    exact h.le
  have hl_deg : ∀ r : Fin (M + 1), (lPoly r).natDegree ≤ M + 1 := fun r ↦
    (natDegree_antiderivZeroPoly_le _).trans (Nat.add_le_add_right (hb_deg r) 1)
  have hmat : ∀ r s : Fin (M + 1), (gaussCollocation M).matrix r s = (lPoly s).eval (ξ r) :=
    fun r s ↦ by
      rw [gaussCollocation_matrix_apply, integral_eq_eval_antiderivZeroPoly]
  have hwt : ∀ r : Fin (M + 1), (gaussCollocation M).weights r = (lPoly r).eval 1 :=
    fun r ↦ by
      rw [gaussCollocation_weights_apply, integral_eq_eval_antiderivZeroPoly]
  let P : ℝ[X] := lPoly i * lPoly j
  have hPderiv : P.derivative = bPoly i * lPoly j + lPoly i * bPoly j := by
    dsimp [P, lPoly]
    rw [Polynomial.derivative_mul, derivative_antiderivZeroPoly, derivative_antiderivZeroPoly]
  have hPd_deg : P.derivative.natDegree ≤ 2 * M + 1 := by
    rw [hPderiv]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans (by have := hb_deg i; have := hl_deg j; omega)
    · exact (Polynomial.natDegree_mul_le).trans (by have := hl_deg i; have := hb_deg j; omega)
  have hP0 : P.eval 0 = 0 := by
    dsimp [P, lPoly]
    rw [Polynomial.eval_mul, eval_zero_antiderivZeroPoly, zero_mul]
  have hP1 : P.eval 1 = (gaussCollocation M).weights i * (gaussCollocation M).weights j := by
    dsimp only [P]
    rw [Polynomial.eval_mul, ← hwt i, ← hwt j]
  have hint_ftc : ∫ t in (0 : ℝ)..1, P.derivative.eval t =
      (gaussCollocation M).weights i * (gaussCollocation M).weights j := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ P.eval t)
      (fun t _ ↦ P.hasDerivAt t) (P.derivative.continuous.intervalIntegrable 0 1), hP1, hP0,
      sub_zero]
  have hint_quad := (Quadrature.isExactOfDegree_gaussLegendreUnitRule M) P.derivative hPd_deg
  rw [Quadrature.UnitRule.eval_apply, Quadrature.gaussLegendreUnitRule_nodes,
    ← gaussCollocation_weights_eq_gaussLegendreUnitRule] at hint_quad
  have hsum :
      (∑ k : Fin (M + 1), (gaussCollocation M).weights k • P.derivative.eval (ξ k)) =
        (gaussCollocation M).weights i * (gaussCollocation M).matrix i j +
          (gaussCollocation M).weights j * (gaussCollocation M).matrix j i := by
    have hterm : ∀ k : Fin (M + 1),
        (gaussCollocation M).weights k • P.derivative.eval (ξ k) =
          (if k = i then (gaussCollocation M).weights i * (gaussCollocation M).matrix i j else 0) +
          (if k = j then (gaussCollocation M).weights j * (gaussCollocation M).matrix j i else 0) :=
      fun k ↦ by
        rw [smul_eq_mul, hPderiv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
        by_cases hki : k = i <;> by_cases hkj : k = j
        · have hbi : (bPoly i).eval (ξ k) = 1 := by
            dsimp only [bPoly]
            rw [← hki]
            exact Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ k)
          have hbj : (bPoly j).eval (ξ k) = 1 := by
            dsimp only [bPoly]
            rw [← hkj]
            exact Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ k)
          rw [hbi, hbj, ← hmat k j, ← hmat k i]
          split_ifs
          rw [← hki, ← hkj]
          ring
        · have hbi : (bPoly i).eval (ξ k) = 1 := by
            dsimp only [bPoly]
            rw [← hki]
            exact Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ k)
          have hbj : (bPoly j).eval (ξ k) = 0 :=
            Lagrange.eval_basis_of_ne (Ne.symm hkj) (Finset.mem_univ k)
          rw [hbi, hbj, ← hmat k j]
          split_ifs
          rw [← hki]
          ring
        · have hbi : (bPoly i).eval (ξ k) = 0 :=
            Lagrange.eval_basis_of_ne (Ne.symm hki) (Finset.mem_univ k)
          have hbj : (bPoly j).eval (ξ k) = 1 := by
            dsimp only [bPoly]
            rw [← hkj]
            exact Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ k)
          rw [hbi, hbj, ← hmat k i]
          split_ifs
          rw [← hkj]
          ring
        · have hbi : (bPoly i).eval (ξ k) = 0 :=
            Lagrange.eval_basis_of_ne (Ne.symm hki) (Finset.mem_univ k)
          have hbj : (bPoly j).eval (ξ k) = 0 :=
            Lagrange.eval_basis_of_ne (Ne.symm hkj) (Finset.mem_univ k)
          rw [hbi, hbj]
          split_ifs
          ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith

/-- **Algebraic Stability of Gauss–Legendre Collocation**: every $(M + 1)$-stage Gauss–Legendre
collocation tableau is algebraically stable. -/
theorem isAlgebraicallyStable_gaussCollocation (M : ℕ) :
    (gaussCollocation M).IsAlgebraicallyStable :=
  (isSymplecticTableau_gaussCollocation M).isAlgebraicallyStable
    fun r ↦ (gaussCollocation_weights_pos M r).le

private noncomputable def collocationEvalUPoly (M : ℕ) (z : ℂ) : ℂ[X] :=
  let P : ℝ[X] := Quadrature.shiftedLegendreReal (M + 1)
  ∑ r ∈ Finset.range (M + 2),
    Polynomial.C (z ^ (M + 1 - r)) * (Polynomial.derivative^[r] P).map (algebraMap ℝ ℂ)

private noncomputable def collocationDenomPoly (M : ℕ) : ℝ[X] :=
  let P : ℝ[X] := Quadrature.shiftedLegendreReal (M + 1)
  ∑ r ∈ Finset.range (M + 2),
    Polynomial.C ((Polynomial.derivative^[r] P).eval 0) * Polynomial.X ^ (M + 1 - r)

private noncomputable def collocationNumPoly (M : ℕ) : ℝ[X] :=
  let P : ℝ[X] := Quadrature.shiftedLegendreReal (M + 1)
  ∑ r ∈ Finset.range (M + 2),
    Polynomial.C ((Polynomial.derivative^[r] P).eval 1) * Polynomial.X ^ (M + 1 - r)

private lemma natDegree_collocationEvalUPoly_le (M : ℕ) (z : ℂ) :
    (collocationEvalUPoly M z).natDegree ≤ M + 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  exact (Polynomial.natDegree_iterate_derivative _ _).trans (by
    rw [Quadrature.natDegree_shiftedLegendreReal]; omega)

private lemma derivative_collocationEvalUPoly (M : ℕ) (z : ℂ) :
    (collocationEvalUPoly M z).derivative - Polynomial.C z * collocationEvalUPoly M z =
      -Polynomial.C (z ^ (M + 2)) *
        (Quadrature.shiftedLegendreReal (M + 1)).map (algebraMap ℝ ℂ) := by
  let P : ℝ[X] := Quadrature.shiftedLegendreReal (M + 1)
  have hP0 : Polynomial.derivative^[M + 2] P = 0 :=
    Polynomial.iterate_derivative_eq_zero (by rw [Quadrature.natDegree_shiftedLegendreReal]; omega)
  have h1 : (collocationEvalUPoly M z).derivative =
      ∑ r ∈ Finset.range (M + 1), Polynomial.C (z ^ (M + 2 - (r + 1))) *
        (Polynomial.derivative^[r + 1] P).map (algebraMap ℝ ℂ) := by
    rw [collocationEvalUPoly, Polynomial.derivative_sum, Finset.sum_range_succ]
    have hlast : (Polynomial.C (z ^ (M + 1 - (M + 1))) *
        (Polynomial.derivative^[M + 1] P).map (algebraMap ℝ ℂ)).derivative = 0 := by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_map,
        ← Function.iterate_succ_apply' Polynomial.derivative (M + 1) P,
        Nat.succ_eq_add_one, hP0, Polynomial.map_zero, mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_map,
      ← Function.iterate_succ_apply' Polynomial.derivative r P,
      show M + 1 - r = M + 2 - (r + 1) by omega]
  have h2 : Polynomial.C z * collocationEvalUPoly M z =
      ∑ r ∈ Finset.range (M + 2), Polynomial.C (z ^ (M + 2 - r)) *
        (Polynomial.derivative^[r] P).map (algebraMap ℝ ℂ) := by
    rw [collocationEvalUPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← mul_assoc, ← Polynomial.C_mul, ← pow_succ', show M + 1 - r + 1 = M + 2 - r by omega]
  rw [h1, h2]
  conv_lhs => rhs; rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Function.iterate_zero_apply]
  ring

private lemma eval_zero_collocationEvalUPoly (M : ℕ) (z : ℂ) :
    (collocationEvalUPoly M z).eval 0 = Polynomial.aeval z (collocationDenomPoly M) := by
  rw [collocationEvalUPoly, Polynomial.eval_finsetSum, collocationDenomPoly, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hz0 : (0 : ℂ) = algebraMap ℝ ℂ 0 := (map_zero _).symm
  rw [Polynomial.eval_mul, Polynomial.eval_C, hz0, Polynomial.eval_map_algebraMap,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X]
  ring

private lemma eval_one_collocationEvalUPoly (M : ℕ) (z : ℂ) :
    (collocationEvalUPoly M z).eval 1 = Polynomial.aeval z (collocationNumPoly M) := by
  rw [collocationEvalUPoly, Polynomial.eval_finsetSum, collocationNumPoly, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hz1 : (1 : ℂ) = algebraMap ℝ ℂ 1 := (map_one _).symm
  rw [Polynomial.eval_mul, Polynomial.eval_C, hz1, Polynomial.eval_map_algebraMap,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X]
  ring

private noncomputable def rePoly (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k).re * Polynomial.X ^ k

private noncomputable def imPoly (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k).im * Polynomial.X ^ k

private lemma natDegree_rePoly_le (p : ℂ[X]) : (rePoly p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ k).trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private lemma natDegree_imPoly_le (p : ℂ[X]) : (imPoly p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ k).trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private lemma eval_rePoly_add_imPoly (p : ℂ[X]) (t : ℝ) :
    (((rePoly p).eval t : ℝ) : ℂ) + Complex.I * (((imPoly p).eval t : ℝ) : ℂ) =
      p.eval (t : ℂ) := by
  rw [rePoly, imPoly, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [Polynomial.eval_finsetSum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Complex.ofReal_mul, Complex.ofReal_pow]
  have hz := Complex.re_add_im (p.coeff k)
  calc
    ((p.coeff k).re : ℂ) * (t : ℂ) ^ k + Complex.I * (((p.coeff k).im : ℂ) * (t : ℂ) ^ k)
        = (((p.coeff k).re : ℂ) + (p.coeff k).im * Complex.I) * (t : ℂ) ^ k := by ring
    _ = p.coeff k * (t : ℂ) ^ k := by rw [hz]

private lemma complex_sum_collocation_eval {M : ℕ} (U : ℂ[X]) (hU : U.natDegree ≤ M + 1) :
    (∀ m : Fin (M + 1),
      ∑ r : Fin (M + 1), ((gaussCollocation M).matrix m r : ℂ) *
        U.derivative.eval (Quadrature.gaussLegendreUnitNodes M r : ℂ) =
      U.eval (Quadrature.gaussLegendreUnitNodes M m : ℂ) - U.eval 0) ∧
    (∑ r : Fin (M + 1), ((gaussCollocation M).weights r : ℂ) *
        U.derivative.eval (Quadrature.gaussLegendreUnitNodes M r : ℂ) =
      U.eval 1 - U.eval 0) := by
  let ξ := Quadrature.gaussLegendreUnitNodes M
  have hξ : Function.Injective ξ := Quadrature.injective_gaussLegendreUnitNodes M
  let uRe := rePoly U
  let uIm := imPoly U
  have huRe_deg : uRe.natDegree ≤ M + 1 := (natDegree_rePoly_le U).trans hU
  have huIm_deg : uIm.natDegree ≤ M + 1 := (natDegree_imPoly_le U).trans hU
  have huRe_d : uRe.derivative.natDegree ≤ M :=
    (Polynomial.natDegree_derivative_le uRe).trans (by omega)
  have huIm_d : uIm.derivative.natDegree ≤ M :=
    (Polynomial.natDegree_derivative_le uIm).trans (by omega)
  have hUd_eval : ∀ t : ℝ, U.derivative.eval (t : ℂ) =
      (((uRe.derivative.eval t : ℝ) : ℂ) + Complex.I * ((uIm.derivative.eval t : ℝ) : ℂ)) :=
    fun t ↦ by
      have hfn : (fun s : ℝ ↦ U.eval (s : ℂ)) =
          fun s : ℝ ↦ ((uRe.eval s : ℝ) : ℂ) + Complex.I * ((uIm.eval s : ℝ) : ℂ) :=
        funext fun s ↦ (eval_rePoly_add_imPoly U s).symm
      have hd1 : HasDerivAt (fun s : ℝ ↦ U.eval (s : ℂ)) (U.derivative.eval (t : ℂ)) t := by
        simpa using (U.hasDerivAt (t : ℂ)).comp_ofReal
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((uRe.eval s : ℝ) : ℂ) +
            Complex.I * ((uIm.eval s : ℝ) : ℂ))
          (((uRe.derivative.eval t : ℝ) : ℂ) + Complex.I * ((uIm.derivative.eval t : ℝ) : ℂ)) t :=
        (uRe.hasDerivAt t).ofReal_comp.add
          ((uIm.hasDerivAt t).ofReal_comp.const_mul Complex.I)
      rw [hfn] at hd1
      exact hd1.unique hd2
  have hsum_split : ∀ (w : Fin (M + 1) → ℝ),
      ∑ r : Fin (M + 1), (w r : ℂ) * U.derivative.eval (ξ r : ℂ) =
        ((∑ r : Fin (M + 1), w r * uRe.derivative.eval (ξ r) : ℝ) : ℂ) +
          Complex.I * ((∑ r : Fin (M + 1), w r * uIm.derivative.eval (ξ r) : ℝ) : ℂ) :=
    fun w ↦ by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hUd_eval (ξ r)]; ring
  have hftc : ∀ a b : ℝ, ∀ P : ℝ[X],
      ∫ τ in a..b, P.derivative.eval τ = P.eval b - P.eval a := fun a b P ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ P.hasDerivAt t)
      (P.derivative.continuous.intervalIntegrable a b)
  have hm0 : ((uRe.eval 0 : ℝ) : ℂ) + Complex.I * ((uIm.eval 0 : ℝ) : ℂ) = U.eval 0 := by
    simpa using eval_rePoly_add_imPoly U 0
  refine ⟨fun m ↦ ?_, ?_⟩
  · have hr1 := collocation_sum_matrix_mul_eval_poly hξ huRe_d m
    have hr2 := collocation_sum_matrix_mul_eval_poly hξ huIm_d m
    rw [hftc] at hr1 hr2
    rw [hsum_split (fun r ↦ (gaussCollocation M).matrix m r)]
    simp only [gaussCollocation_def] at hr1 hr2 ⊢
    rw [hr1, hr2]
    have hmm : ((uRe.eval (ξ m) : ℝ) : ℂ) + Complex.I * ((uIm.eval (ξ m) : ℝ) : ℂ) =
        U.eval (ξ m : ℂ) := eval_rePoly_add_imPoly U (ξ m)
    push_cast
    calc
      ((uRe.eval (ξ m) : ℝ) : ℂ) - ((uRe.eval 0 : ℝ) : ℂ) +
          Complex.I * (((uIm.eval (ξ m) : ℝ) : ℂ) - ((uIm.eval 0 : ℝ) : ℂ))
          = (((uRe.eval (ξ m) : ℝ) : ℂ) + Complex.I * ((uIm.eval (ξ m) : ℝ) : ℂ)) -
              (((uRe.eval 0 : ℝ) : ℂ) + Complex.I * ((uIm.eval 0 : ℝ) : ℂ)) := by ring
      _ = U.eval (ξ m : ℂ) - U.eval 0 := by rw [hmm, hm0]
  · have hq1 := (Quadrature.isExactOfDegree_gaussLegendreUnitRule M) uRe.derivative (by omega)
    have hq2 := (Quadrature.isExactOfDegree_gaussLegendreUnitRule M) uIm.derivative (by omega)
    rw [hftc, Quadrature.UnitRule.eval_apply, Quadrature.gaussLegendreUnitRule_nodes,
      ← gaussCollocation_weights_eq_gaussLegendreUnitRule] at hq1 hq2
    simp_rw [smul_eq_mul] at hq1 hq2
    rw [hsum_split (gaussCollocation M).weights, hq1, hq2]
    have hm1 : ((uRe.eval 1 : ℝ) : ℂ) + Complex.I * ((uIm.eval 1 : ℝ) : ℂ) = U.eval 1 := by
      simpa using eval_rePoly_add_imPoly U 1
    push_cast
    calc
      ((uRe.eval 1 : ℝ) : ℂ) - ((uRe.eval 0 : ℝ) : ℂ) +
          Complex.I * (((uIm.eval 1 : ℝ) : ℂ) - ((uIm.eval 0 : ℝ) : ℂ))
          = (((uRe.eval 1 : ℝ) : ℂ) + Complex.I * ((uIm.eval 1 : ℝ) : ℂ)) -
              (((uRe.eval 0 : ℝ) : ℂ) + Complex.I * ((uIm.eval 0 : ℝ) : ℂ)) := by ring
      _ = U.eval 1 - U.eval 0 := by rw [hm1, hm0]

private lemma collocation_pencil_system (M : ℕ) (z : ℂ) :
    let y : Fin (M + 1) → ℂ := fun r ↦
      (collocationEvalUPoly M z).eval (Quadrature.gaussLegendreUnitNodes M r : ℂ)
    ((gaussCollocation M).stabilityPencil z *ᵥ y =
      Polynomial.aeval z (collocationDenomPoly M) • 1) ∧
    (Polynomial.aeval z (collocationDenomPoly M) +
      z * dotProduct (gaussCollocation M).complexWeights y =
      Polynomial.aeval z (collocationNumPoly M)) := by
  intro y
  have hcol := complex_sum_collocation_eval (collocationEvalUPoly M z)
    (natDegree_collocationEvalUPoly_le M z)
  have hderiv_node : ∀ r : Fin (M + 1),
      (collocationEvalUPoly M z).derivative.eval (Quadrature.gaussLegendreUnitNodes M r : ℂ) =
        z * y r := fun r ↦ by
    have hev := congrArg (Polynomial.eval (Quadrature.gaussLegendreUnitNodes M r : ℂ))
      (derivative_collocationEvalUPoly M z)
    have hP0 : ((Quadrature.shiftedLegendreReal (M + 1)).map (algebraMap ℝ ℂ)).eval
        (Quadrature.gaussLegendreUnitNodes M r : ℂ) = 0 := by
      change ((Quadrature.shiftedLegendreReal (M + 1)).map (algebraMap ℝ ℂ)).eval
          (algebraMap ℝ ℂ (Quadrature.gaussLegendreUnitNodes M r)) = 0
      rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
        Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes M r, map_zero]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
      hP0, mul_zero, sub_eq_zero] at hev
    exact hev
  constructor
  · ext m
    have hm := hcol.1 m
    simp_rw [hderiv_node] at hm
    simp only [Matrix.mulVec, dotProduct, stabilityPencil_apply, sub_mul, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    have hsum : (∑ x : Fin (M + 1), z * ((gaussCollocation M).matrix m x : ℂ) * y x) =
        ∑ x : Fin (M + 1), ((gaussCollocation M).matrix m x : ℂ) * (z * y x) :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, hm, eval_zero_collocationEvalUPoly]
    ring
  · have hw := hcol.2
    simp_rw [hderiv_node] at hw
    rw [← eval_zero_collocationEvalUPoly M z, ← eval_one_collocationEvalUPoly M z]
    have hdot : dotProduct (gaussCollocation M).complexWeights y =
        ∑ r : Fin (M + 1), ((gaussCollocation M).weights r : ℂ) * y r := by
      simp [dotProduct, complexWeights_apply]
    rw [hdot, Finset.mul_sum]
    have hsum2 : (∑ r : Fin (M + 1), z * (((gaussCollocation M).weights r : ℂ) * y r)) =
        ∑ r : Fin (M + 1), ((gaussCollocation M).weights r : ℂ) * (z * y r) :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum2, hw]
    ring

private lemma collocationDenomPoly_eval_zero_ne_zero (M : ℕ) :
    (collocationDenomPoly M).eval 0 ≠ 0 := by
  let P := Quadrature.shiftedLegendreReal (M + 1)
  have hsum : (collocationDenomPoly M).eval 0 = (Polynomial.derivative^[M + 1] P).eval 0 := by
    rw [collocationDenomPoly, Polynomial.eval_finsetSum, Finset.sum_range_succ]
    have h0 : ∑ r ∈ Finset.range (M + 1),
        (Polynomial.C ((Polynomial.derivative^[r] P).eval 0) * Polynomial.X ^ (M + 1 - r)).eval 0 =
          0 := Finset.sum_eq_zero fun r hr ↦ by
      have hpos : M + 1 - r ≠ 0 := by simp only [Finset.mem_range] at hr; omega
      simp [zero_pow hpos]
    rw [h0, zero_add, Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C]
  rw [hsum]
  have hcoeff : (Polynomial.derivative^[M + 1] P).coeff 0 =
      ((M + 1)! : ℝ) * P.leadingCoeff := by
    rw [Polynomial.coeff_iterate_derivative (k := M + 1) P 0, zero_add, Nat.descFactorial_self,
      Polynomial.leadingCoeff, Quadrature.natDegree_shiftedLegendreReal, nsmul_eq_mul]
  rw [← Polynomial.coeff_zero_eq_eval_zero, hcoeff]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Polynomial.leadingCoeff_ne_zero.mpr (Quadrature.shiftedLegendreReal_ne_zero (M + 1)))

private lemma collocationDenomPoly_eq_padeExp (M : ℕ) :
    collocationNumPoly M =
      Polynomial.C ((collocationDenomPoly M).eval 0) *
        (padeExpNum (M + 1) (M + 1)).map (algebraMap ℚ ℝ) ∧
    collocationDenomPoly M =
      Polynomial.C ((collocationDenomPoly M).eval 0) *
        (padeExpDenom (M + 1) (M + 1)).map (algebraMap ℚ ℝ) := by
  let P := Quadrature.shiftedLegendreReal (M + 1)
  have hPnorm : ∃ C_P : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |P.eval t| ≤ C_P := by
    obtain ⟨c, _, hcmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
      P.continuous.abs.continuousOn
    exact ⟨|P.eval c|, fun t ht ↦ hcmax ht⟩
  obtain ⟨C_P, hCP⟩ := hPnorm
  let C_rem : ℝ := (M + 2 : ℝ) / (((M + 1)! : ℝ) * (M + 1 : ℝ))
  have hC_rem_nonneg : 0 ≤ C_rem := by positivity
  have hbigO : (fun x : ℝ ↦ (collocationNumPoly M).eval x / (collocationDenomPoly M).eval x -
      Real.exp x) =O[𝓝 0] (fun x : ℝ ↦ x ^ (2 * (M + 1) + 1)) := by
    have hdiff_O : (fun x : ℝ ↦ (collocationDenomPoly M).eval x * Real.exp x -
        (collocationNumPoly M).eval x) =O[𝓝 0] (fun x : ℝ ↦ x ^ (2 * (M + 1) + 1)) := by
      refine Asymptotics.IsBigO.of_bound (Real.exp 1 * (C_rem * C_P)) ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with x hx
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
      let uReal : ℝ[X] := ∑ r ∈ Finset.range (M + 2),
        Polynomial.C (x ^ (M + 1 - r)) * Polynomial.derivative^[r] P
      have huReal_deriv : uReal.derivative - Polynomial.C x * uReal =
          -Polynomial.C (x ^ (M + 2)) * P := by
        have hmapU : uReal.map (algebraMap ℝ ℂ) = collocationEvalUPoly M (x : ℂ) := by
          dsimp [uReal, collocationEvalUPoly, P]
          rw [Polynomial.map_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by
            simp [Polynomial.map_mul, Polynomial.map_C]
        have hmap_eq := derivative_collocationEvalUPoly M (x : ℂ)
        have hlhs : (uReal.derivative - Polynomial.C x * uReal).map (algebraMap ℝ ℂ) =
            (collocationEvalUPoly M (x : ℂ)).derivative -
              Polynomial.C (x : ℂ) * collocationEvalUPoly M (x : ℂ) := by
          simp [← hmapU, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.derivative_map]
        have hrhs : (-Polynomial.C (x ^ (M + 2)) * P).map (algebraMap ℝ ℂ) =
            -Polynomial.C ((x : ℂ) ^ (M + 2)) * P.map (algebraMap ℝ ℂ) := by
          simp [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C]
        exact Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
          (hlhs.trans (hmap_eq.trans hrhs.symm))
      have hu0 : uReal.eval 0 = (collocationDenomPoly M).eval x := by
        simp only [uReal, collocationDenomPoly, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hu1 : uReal.eval 1 = (collocationNumPoly M).eval x := by
        simp only [uReal, collocationNumPoly, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      let g : ℝ → ℝ := fun t ↦ Real.exp (-x * t) * uReal.eval t
      have hgderiv : ∀ t : ℝ, HasDerivAt g (Real.exp (-x * t) * (-x ^ (M + 2) * P.eval t)) t :=
        fun t ↦ by
          have hex : HasDerivAt (fun s ↦ Real.exp (-x * s)) (Real.exp (-x * t) * (-x)) t := by
            have h := ((hasDerivAt_id t).const_mul (-x)).exp
            simpa [mul_comm] using h
          have hev := congrArg (Polynomial.eval t) huReal_deriv
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_neg] at hev
          refine (hex.mul (uReal.hasDerivAt t)).congr_deriv ?_
          calc
            Real.exp (-x * t) * (-x) * uReal.eval t + Real.exp (-x * t) * uReal.derivative.eval t
                = Real.exp (-x * t) * (uReal.derivative.eval t - x * uReal.eval t) := by ring
            _ = Real.exp (-x * t) * (-x ^ (M + 2) * P.eval t) := by rw [hev]
      have hg_int : IntervalIntegrable (fun t ↦ Real.exp (-x * t) * (-x ^ (M + 2) * P.eval t))
          MeasureTheory.volume 0 1 :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.mul P.continuous)).intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hgderiv t) hg_int
      simp only [g, mul_zero, Real.exp_zero, one_mul, mul_one, hu0, hu1] at hftc
      have hdiff_eq : (collocationDenomPoly M).eval x * Real.exp x -
          (collocationNumPoly M).eval x =
          x ^ (M + 2) * Real.exp x * ∫ t in (0 : ℝ)..1, Real.exp (-x * t) * P.eval t := by
        have heq := congrArg (fun v : ℝ ↦ -Real.exp x * v) hftc
        have hexp_mul : Real.exp x * Real.exp (-x) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hconst : ∫ t in (0 : ℝ)..1, Real.exp (-x * t) * (-x ^ (M + 2) * P.eval t) =
            -x ^ (M + 2) * ∫ t in (0 : ℝ)..1, Real.exp (-x * t) * P.eval t := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ by ring
        rw [hconst] at heq
        calc
          (collocationDenomPoly M).eval x * Real.exp x - (collocationNumPoly M).eval x
              = Real.exp x * (collocationDenomPoly M).eval x -
                  (Real.exp x * Real.exp (-x)) * (collocationNumPoly M).eval x := by
                    rw [hexp_mul, one_mul, mul_comm]
          _ = -Real.exp x * (Real.exp (-x) * (collocationNumPoly M).eval x -
                  (collocationDenomPoly M).eval x) := by ring
          _ = -Real.exp x * (-x ^ (M + 2) * ∫ t in (0 : ℝ)..1, Real.exp (-x * t) * P.eval t) :=
                heq.symm
          _ = x ^ (M + 2) * Real.exp x * ∫ t in (0 : ℝ)..1, Real.exp (-x * t) * P.eval t := by
                ring
      let T_M : ℝ → ℝ[X] := fun y ↦ ∑ k ∈ Finset.range (M + 1),
        Polynomial.C ((-y) ^ k / (k ! : ℝ)) * Polynomial.X ^ k
      have hT_deg : (T_M x).natDegree < M + 1 := by
        refine (Polynomial.natDegree_sum_le (Finset.range (M + 1)) _).trans_lt ?_
        rw [Finset.fold_max_lt]
        exact ⟨Nat.succ_pos M, fun k hk ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ k).trans_lt (Finset.mem_range.mp hk)⟩
      have hortho : ∫ t in (0 : ℝ)..1, (T_M x).eval t * P.eval t = 0 := by
        simpa [mul_comm] using
          Quadrature.integral_shiftedLegendreReal_mul_eq_zero (n := M + 1) hT_deg
      have hsub_int : ∫ t in (0 : ℝ)..1, Real.exp (-x * t) * P.eval t =
          ∫ t in (0 : ℝ)..1, (Real.exp (-x * t) - (T_M x).eval t) * P.eval t := by
        have h1 : IntervalIntegrable (fun t ↦ Real.exp (-x * t) * P.eval t)
            MeasureTheory.volume 0 1 :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            P.continuous).intervalIntegrable 0 1
        have h2 : IntervalIntegrable (fun t ↦ (T_M x).eval t * P.eval t)
            MeasureTheory.volume 0 1 :=
          ((T_M x).continuous.mul P.continuous).intervalIntegrable 0 1
        rw [← sub_zero (∫ t in (0 : ℝ)..1, Real.exp (-x * t) * P.eval t)]
        conv_lhs => rhs; rw [← hortho]
        rw [← intervalIntegral.integral_sub h1 h2]
        refine intervalIntegral.integral_congr fun t _ ↦ by ring
      have hbound_int : |∫ t in (0 : ℝ)..1, Real.exp (-x * t) * P.eval t| ≤
          C_rem * C_P * |x| ^ (M + 1) := by
        rw [hsub_int]
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |(Real.exp (-x * t) - (T_M x).eval t) * P.eval t| ≤ C_rem * C_P * |x| ^ (M + 1) := by
          intro t ht
          have hT_eval : (T_M x).eval t =
              ∑ k ∈ Finset.range (M + 1), (-x * t) ^ k / (k ! : ℝ) := by
            simp only [T_M, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          have hxt : |-x * t| ≤ 1 := by
            rw [abs_mul, abs_neg]
            exact (mul_le_mul hx (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) (abs_nonneg t)
              zero_le_one).trans_eq (one_mul 1)
          have hreb := Real.exp_bound hxt (Nat.succ_pos M)
          rw [← hT_eval, Nat.succ_eq_add_one] at hreb
          have hC_rem_eq : ((M + 1 + 1 : ℕ) : ℝ) / (((M + 1)! : ℝ) * ((M + 1 : ℕ) : ℝ)) =
              C_rem := by
            dsimp [C_rem]
            push_cast
            ring
          rw [hC_rem_eq] at hreb
          have hxt_pow : |-x * t| ^ (M + 1) ≤ |x| ^ (M + 1) := by
            rw [abs_mul, abs_neg, mul_pow]
            exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) _)
              (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
          have habs_sub : |Real.exp (-x * t) - (T_M x).eval t| ≤ C_rem * |x| ^ (M + 1) := by
            calc
              |Real.exp (-x * t) - (T_M x).eval t|
                  ≤ |-x * t| ^ (M + 1) * C_rem := hreb
              _ ≤ |x| ^ (M + 1) * C_rem := mul_le_mul_of_nonneg_right hxt_pow hC_rem_nonneg
              _ = C_rem * |x| ^ (M + 1) := mul_comm _ _
          rw [abs_mul]
          calc
            |Real.exp (-x * t) - (T_M x).eval t| * |P.eval t|
                ≤ (C_rem * |x| ^ (M + 1)) * C_P := mul_le_mul habs_sub (hCP t ht) (abs_nonneg _)
                  (mul_nonneg hC_rem_nonneg (pow_nonneg (abs_nonneg x) _))
            _ = C_rem * C_P * |x| ^ (M + 1) := by ring
        calc
          ∫ t in (0 : ℝ)..1, |(Real.exp (-x * t) - (T_M x).eval t) * P.eval t|
              ≤ ∫ _ in (0 : ℝ)..1, C_rem * C_P * |x| ^ (M + 1) := by
                refine intervalIntegral.integral_mono_on zero_le_one ?_
                  (continuous_const.intervalIntegrable 0 1) hpt
                exact ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
                  (T_M x).continuous).mul P.continuous).abs).intervalIntegrable 0 1
          _ = C_rem * C_P * |x| ^ (M + 1) := by simp
      rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_mul, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos x)]
      have hexp1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp hx).2
      calc
        |x| ^ (M + 2) * Real.exp x * |∫ t in (0 : ℝ)..1, Real.exp (-x * t) * P.eval t|
            ≤ |x| ^ (M + 2) * Real.exp 1 * (C_rem * C_P * |x| ^ (M + 1)) := by
              gcongr
        _ = Real.exp 1 * (C_rem * C_P) * |x| ^ (2 * (M + 1) + 1) := by
              rw [show 2 * (M + 1) + 1 = (M + 2) + (M + 1) by omega, pow_add]; ring
    have hD_inv_O : (fun x : ℝ ↦ ((collocationDenomPoly M).eval x)⁻¹) =O[𝓝 0]
        (fun _ : ℝ ↦ (1 : ℝ)) :=
      ((collocationDenomPoly M).continuous.continuousAt.inv₀
        (collocationDenomPoly_eval_zero_ne_zero M)).norm.isBoundedUnder_le.isBigO_const one_ne_zero
    have hquot := (hD_inv_O.mul hdiff_O).neg_left
    refine hquot.congr' ?_ (Filter.Eventually.of_forall fun x ↦ by simp)
    filter_upwards [(collocationDenomPoly M).continuous.continuousAt.eventually_ne
      (collocationDenomPoly_eval_zero_ne_zero M)] with x hx
    field_simp [hx]; ring
  have hord := (Polynomial.isExpRationalOrder_iff_isBigO_real
    (collocationDenomPoly_eval_zero_ne_zero M) (2 * (M + 1))).mpr hbigO
  have hNumDeg : (collocationNumPoly M).natDegree ≤ M + 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hDenDeg : (collocationDenomPoly M).natDegree ≤ M + 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  rw [show 2 * (M + 1) = (M + 1) + (M + 1) by omega] at hord
  exact Polynomial.eq_C_mul_padeExp_of_isExpRationalOrder hord hNumDeg hDenDeg

/-- Invertibility of the Gauss–Legendre collocation stability pencil $I_{M+1} - z A$ whenever the
diagonal Padé denominator $q_{M+1,M+1}(z)$ is nonzero. -/
theorem det_stabilityPencil_ne_zero_gaussCollocation_of_aeval_ne_zero (M : ℕ) {z : ℂ}
    (hz : Polynomial.aeval z (padeExpDenom (M + 1) (M + 1)) ≠ 0) :
    ((gaussCollocation M).stabilityPencil z).det ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  intro hdet0
  obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let ξ := Quadrature.gaussLegendreUnitNodes M
  have hξ : Function.Injective ξ := Quadrature.injective_gaussLegendreUnitNodes M
  let P : ℝ[X] := Quadrature.shiftedLegendreReal (M + 1)
  let bPoly : Fin (M + 1) → ℝ[X] := fun r ↦ Lagrange.basis Finset.univ ξ r
  let lPoly : Fin (M + 1) → ℝ[X] := fun r ↦ antiderivZeroPoly (bPoly r)
  let V : ℂ[X] := ∑ r : Fin (M + 1), Polynomial.C (u r) * (lPoly r).map (algebraMap ℝ ℂ)
  have hV_zero : V.eval 0 = 0 := by
    dsimp [V]
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun r _ ↦ by
      have hz0' : (0 : ℂ) = algebraMap ℝ ℂ 0 := (map_zero _).symm
      rw [Polynomial.eval_mul, hz0', Polynomial.eval_map_algebraMap,
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
      simp [lPoly, eval_zero_antiderivZeroPoly]
  have hV_deriv : V.derivative =
      ∑ r : Fin (M + 1), Polynomial.C (u r) * (bPoly r).map (algebraMap ℝ ℂ) := by
    dsimp [V]
    rw [Polynomial.derivative_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_map]
      simp [lPoly, derivative_antiderivZeroPoly]
  have hVd_node : ∀ m : Fin (M + 1), V.derivative.eval (ξ m : ℂ) = u m := fun m ↦ by
    rw [hV_deriv, Polynomial.eval_finsetSum]
    have hterm : ∀ r : Fin (M + 1),
        (Polynomial.C (u r) * (bPoly r).map (algebraMap ℝ ℂ)).eval (ξ m : ℂ) =
          if r = m then u m else 0 := fun r ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        show (ξ m : ℂ) = algebraMap ℝ ℂ (ξ m) from rfl, Polynomial.eval_map_algebraMap,
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
      by_cases hrm : r = m
      · subst hrm
        simp [bPoly, Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ r)]
      · simp [bPoly, Lagrange.eval_basis_of_ne hrm (Finset.mem_univ m), hrm]
    simp [hterm]
  have hV_node : ∀ m : Fin (M + 1),
      V.eval (ξ m : ℂ) = ∑ r : Fin (M + 1), ((gaussCollocation M).matrix m r : ℂ) * u r :=
    fun m ↦ by
      have hmat : ∀ r : Fin (M + 1), (gaussCollocation M).matrix m r = (lPoly r).eval (ξ m) :=
        fun r ↦ by rw [gaussCollocation_matrix_apply, integral_eq_eval_antiderivZeroPoly]
      dsimp only [V]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        show (ξ m : ℂ) = algebraMap ℝ ℂ (ξ m) from rfl, Polynomial.eval_map_algebraMap,
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap, ← hmat r,
        mul_comm]
  have hV_diff_node : ∀ m : Fin (M + 1),
      (V.derivative - Polynomial.C z * V).eval (ξ m : ℂ) = 0 := fun m ↦ by
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hVd_node m, hV_node m]
    have hm := congr_fun hu_ker m
    simp only [stabilityPencil_apply, Matrix.mulVec, dotProduct, sub_mul, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Pi.zero_apply] at hm
    have hsum : (∑ x : Fin (M + 1), z * ((gaussCollocation M).matrix m x : ℂ) * u x) =
        z * ∑ x : Fin (M + 1), ((gaussCollocation M).matrix m x : ℂ) * u x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rwa [← hsum]
  have hb_deg : ∀ r : Fin (M + 1), (bPoly r).natDegree ≤ M := fun r ↦ by
    have h := Lagrange.natDegree_basis (s := (Finset.univ : Finset (Fin (M + 1)))) hξ.injOn
      (Finset.mem_univ r)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
    exact h.le
  have hl_deg : ∀ r : Fin (M + 1), (lPoly r).natDegree ≤ M + 1 := fun r ↦
    (natDegree_antiderivZeroPoly_le _).trans (Nat.add_le_add_right (hb_deg r) 1)
  have hV_deg : V.natDegree ≤ M + 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; exact hl_deg r)
  have hdiff_deg : (V.derivative - Polynomial.C z * V).natDegree ≤ M + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_derivative_le V).trans (by omega))
      ((Polynomial.natDegree_C_mul_le _ _).trans hV_deg))
  let Pc : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hPc_deg : Pc.natDegree = M + 1 := by
    dsimp [Pc]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Quadrature.natDegree_shiftedLegendreReal]
  have hPc0 : Pc ≠ 0 := Polynomial.map_ne_zero (Quadrature.shiftedLegendreReal_ne_zero (M + 1))
  let N : ℂ[X] := ∏ m : Fin (M + 1), (Polynomial.X - Polynomial.C (ξ m : ℂ))
  have hN_deg : N.natDegree = M + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hcop : Pairwise (Function.onFun IsCoprime fun m : Fin (M + 1) ↦
      Polynomial.X - Polynomial.C (ξ m : ℂ)) :=
    Polynomial.pairwise_coprime_X_sub_C fun a b hab ↦ hξ (Complex.ofReal_injective hab)
  have hN_dvd_Pc : N ∣ Pc := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ hcop hij) fun m _ ↦ ?_
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
      show (ξ m : ℂ) = algebraMap ℝ ℂ (ξ m) from rfl, Polynomial.eval_map_algebraMap,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    dsimp only [P, ξ]
    rw [Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes M m, map_zero]
  have hN_dvd_diff : N ∣ V.derivative - Polynomial.C z * V := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ hcop hij) fun m _ ↦ ?_
    exact Polynomial.dvd_iff_isRoot.mpr (hV_diff_node m)
  obtain ⟨cP, hcP⟩ := hN_dvd_Pc
  have hcP0 : cP ≠ 0 := fun h ↦ hPc0 (by rw [hcP, h, mul_zero])
  have hcPdeg : cP.natDegree = 0 := by
    have hm := congrArg Polynomial.natDegree hcP
    rw [Polynomial.natDegree_mul (Polynomial.monic_prod_of_monic _ _
      fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero hcP0, hPc_deg, hN_deg] at hm
    omega
  let aP : ℂ := cP.coeff 0
  have haP : cP = Polynomial.C aP := Polynomial.eq_C_of_natDegree_eq_zero hcPdeg
  have haP0 : aP ≠ 0 := fun h ↦ hcP0 (by rw [haP, h, map_zero])
  have hPc_dvd_N : Pc ∣ N := ⟨Polynomial.C aP⁻¹, by
    rw [hcP, haP, mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ haP0, map_one, mul_one]⟩
  obtain ⟨Q_c, hQ_c⟩ := hPc_dvd_N.trans hN_dvd_diff
  have hQ_c_deg : Q_c.natDegree = 0 := by
    by_cases h0 : Q_c = 0
    · simp [h0]
    · have hm := congrArg Polynomial.natDegree hQ_c
      rw [Polynomial.natDegree_mul hPc0 h0, hPc_deg] at hm
      omega
  let c : ℂ := Q_c.coeff 0
  have hdiff_eq : V.derivative - Polynomial.C z * V = Polynomial.C c * Pc := by
    rw [hQ_c, Polynomial.eq_C_of_natDegree_eq_zero hQ_c_deg]; ring
  let H : ℂ[X] := V + Polynomial.C (c / z ^ (M + 2)) * collocationEvalUPoly M z
  have hH_ode : H.derivative = Polynomial.C z * H := by
    have hkill : Polynomial.C (c / z ^ (M + 2)) * Polynomial.C (z ^ (M + 2)) =
        Polynomial.C c := by
      rw [← Polynomial.C_mul, div_mul_cancel₀ c (pow_ne_zero _ hz0)]
    have hderiv_sum : H.derivative - Polynomial.C z * H = 0 := by
      calc
        H.derivative - Polynomial.C z * H
            = (V.derivative - Polynomial.C z * V) +
                Polynomial.C (c / z ^ (M + 2)) *
                  ((collocationEvalUPoly M z).derivative -
                    Polynomial.C z * collocationEvalUPoly M z) := by
              dsimp [H]; rw [Polynomial.derivative_add, Polynomial.derivative_C_mul]; ring
        _ = Polynomial.C c * Pc +
              Polynomial.C (c / z ^ (M + 2)) * (-Polynomial.C (z ^ (M + 2)) * Pc) := by
              rw [hdiff_eq, derivative_collocationEvalUPoly M z]
        _ = (Polynomial.C c - Polynomial.C (c / z ^ (M + 2)) * Polynomial.C (z ^ (M + 2))) *
              Pc := by ring
        _ = 0 := by rw [hkill, sub_self, zero_mul]
    exact sub_eq_zero.mp hderiv_sum
  have hH0 : H = 0 := by
    by_contra hne
    have hdeg_eq := congrArg Polynomial.natDegree hH_ode
    rw [Polynomial.natDegree_C_mul hz0] at hdeg_eq
    have hlt := Polynomial.natDegree_derivative_lt (p := H) (fun hd0 ↦ by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hd_zero : H.derivative = 0 :=
        (congrArg Polynomial.derivative hC).trans Polynomial.derivative_C
      rw [hd_zero, zero_eq_mul, Polynomial.C_eq_zero] at hH_ode
      rcases hH_ode with rfl | hH_eq
      · exact hz0 rfl
      · exact hne hH_eq)
    omega
  have hHev0 := congrArg (Polynomial.eval 0) hH0
  rw [Polynomial.eval_add, hV_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_zero_collocationEvalUPoly, Polynomial.eval_zero, mul_eq_zero] at hHev0
  have hden0 : Polynomial.aeval z (collocationDenomPoly M) ≠ 0 := by
    rw [(collocationDenomPoly_eq_padeExp M).2, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_map_algebraMap]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (collocationDenomPoly_eval_zero_ne_zero M)) hz
  have hc0 : c = 0 := by
    have hcdiv : c / z ^ (M + 2) = 0 := hHev0.resolve_right hden0
    exact (div_eq_zero_iff.mp hcdiv).resolve_right (pow_ne_zero _ hz0)
  have hV0 : V = 0 := by
    have hH' := hH0
    simp only [H, hc0, zero_div, map_zero, zero_mul, add_zero] at hH'
    exact hH'
  exact hu_ne (funext fun m ↦ by
    simp [← hVd_node m, hV0])

/-- **Gauss–Legendre Collocation Stability Function**: wherever $q_{M+1,M+1}(z) \neq 0$, the
linear stability function of `gaussCollocation M` equals the diagonal Padé rational function
$p_{M+1,M+1}(z) / q_{M+1,M+1}(z)$. -/
theorem stabilityFunction_gaussCollocation (M : ℕ) {z : ℂ}
    (hz : Polynomial.aeval z (padeExpDenom (M + 1) (M + 1)) ≠ 0) :
    (gaussCollocation M).stabilityFunction z =
      Polynomial.aeval z (padeExpNum (M + 1) (M + 1)) /
        Polynomial.aeval z (padeExpDenom (M + 1) (M + 1)) := by
  have hdet : ((gaussCollocation M).stabilityPencil z).det ≠ 0 :=
    det_stabilityPencil_ne_zero_gaussCollocation_of_aeval_ne_zero M hz
  have hu : IsUnit ((gaussCollocation M).stabilityPencil z).det := isUnit_iff_ne_zero.mpr hdet
  obtain ⟨hsys, hout⟩ := collocation_pencil_system M z
  let y : Fin (M + 1) → ℂ := fun r ↦
    (collocationEvalUPoly M z).eval (Quadrature.gaussLegendreUnitNodes M r : ℂ)
  change Polynomial.aeval z (collocationDenomPoly M) +
      z * dotProduct (gaussCollocation M).complexWeights y =
      Polynomial.aeval z (collocationNumPoly M) at hout
  have hy_eq : y =
      Polynomial.aeval z (collocationDenomPoly M) •
        (((gaussCollocation M).stabilityPencil z)⁻¹ *ᵥ 1) := by
    have := congrArg (((gaussCollocation M).stabilityPencil z)⁻¹ *ᵥ ·) hsys
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
      Matrix.mulVec_smul] at this
    exact this
  rw [hy_eq, dotProduct_smul, smul_eq_mul] at hout
  have hQtilde_ne : Polynomial.aeval z (collocationDenomPoly M) ≠ 0 := by
    rw [(collocationDenomPoly_eq_padeExp M).2, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_map_algebraMap]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (collocationDenomPoly_eval_zero_ne_zero M)) hz
  have hP_over_Q : Polynomial.aeval z (collocationNumPoly M) =
      Polynomial.aeval z (collocationDenomPoly M) * (gaussCollocation M).stabilityFunction z := by
    rw [(gaussCollocation M).stabilityFunction_of_isUnit hu, mul_add, mul_one, ← hout]
    ring
  rw [eq_div_iff hz]
  have hid := collocationDenomPoly_eq_padeExp M
  have hP := congrArg (Polynomial.aeval z) hid.1
  have hQ := congrArg (Polynomial.aeval z) hid.2
  simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap] at hP hQ
  rw [hP, hQ] at hP_over_Q
  have hcancel : (Complex.ofRealHom ((collocationDenomPoly M).eval 0)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (collocationDenomPoly_eval_zero_ne_zero M)
  exact mul_left_cancel₀ hcancel (by linear_combination -hP_over_Q)

end GaussCollocationStability

end ButcherTableau

namespace Polynomial

section DiagonalPadeAStable

private lemma star_aeval_ratPoly_mul_I (R : ℚ[X]) (y : ℝ) :
    starRingEnd ℂ (aeval (y * Complex.I) R) = aeval (y * Complex.I) (R.comp (-X)) := by
  symm
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, map_add, hp, hq]
  | monomial k a =>
    simp only [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, map_mul, map_pow,
      aeval_C, aeval_neg, aeval_X, Complex.conj_I, mul_neg]
    rw [Complex.conj_ofReal, eq_ratCast, map_ratCast]

/-- Zero-freeness of the diagonal Padé denominator $q_{M,M}(z)$ on the closed left half-plane
$\mathrm{Re}\,z \le 0$ for all $M \in \mathbb{N}$. -/
theorem aeval_padeExpDenom_diag_ne_zero (M : ℕ) {z : ℂ} (hz : z.re ≤ 0) :
    aeval z (padeExpDenom M M) ≠ 0 := by
  cases M with
  | zero => simp [padeExpDenom_zero_right]
  | succ m =>
    rcases lt_or_eq_of_le hz with hlt | heq
    · intro hq0
      have hc_eq := ButcherTableau.collocationDenomPoly_eq_padeExp m
      have hQt0 : aeval z (ButcherTableau.collocationDenomPoly m) = 0 := by
        rw [hc_eq.2, map_mul, aeval_map_algebraMap, hq0, mul_zero]
      have hdet0 : ((ButcherTableau.gaussCollocation m).stabilityPencil z).det = 0 := by
        obtain ⟨hsys, _⟩ := ButcherTableau.collocation_pencil_system m z
        rw [hQt0, zero_smul] at hsys
        refine Matrix.exists_mulVec_eq_zero_iff.mp
          ⟨fun r ↦ (ButcherTableau.collocationEvalUPoly m z).eval
            (Quadrature.gaussLegendreUnitNodes m r : ℂ), ?_, hsys⟩
        intro hy0
        let U := ButcherTableau.collocationEvalUPoly m z
        have hU_deg : U.natDegree ≤ m + 1 :=
          ButcherTableau.natDegree_collocationEvalUPoly_le m z
        have hUdeg : U.derivative.natDegree ≤ m :=
          (natDegree_derivative_le U).trans (by omega)
        have hUroot : ∀ r : Fin (m + 1),
            U.derivative.IsRoot (Quadrature.gaussLegendreUnitNodes m r : ℂ) := fun r ↦ by
          have hev := congrArg (eval (Quadrature.gaussLegendreUnitNodes m r : ℂ))
            (ButcherTableau.derivative_collocationEvalUPoly m z)
          have hP0 : ((Quadrature.shiftedLegendreReal (m + 1)).map (algebraMap ℝ ℂ)).eval
              (Quadrature.gaussLegendreUnitNodes m r : ℂ) = 0 := by
            change ((Quadrature.shiftedLegendreReal (m + 1)).map (algebraMap ℝ ℂ)).eval
                (algebraMap ℝ ℂ (Quadrature.gaussLegendreUnitNodes m r)) = 0
            rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval,
              Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes m r, map_zero]
          rw [eval_sub, eval_mul, eval_C, eval_mul, hP0, mul_zero, sub_eq_zero] at hev
          have hyr := congr_fun hy0 r
          simp only [Pi.zero_apply] at hyr
          rw [Polynomial.IsRoot, hev, hyr, mul_zero]
        have hUd0 : U.derivative = 0 := by
          by_contra hne
          have hcard : (U.derivative.roots.toFinset).card ≤ m :=
            (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hUdeg)
          have hsub : Finset.univ.image (fun r : Fin (m + 1) ↦
              (Quadrature.gaussLegendreUnitNodes m r : ℂ)) ⊆ U.derivative.roots.toFinset := by
            intro w hw
            obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hw
            exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hUroot r))
          have hinj : Function.Injective (fun r : Fin (m + 1) ↦
              (Quadrature.gaussLegendreUnitNodes m r : ℂ)) :=
            fun _ _ hab ↦
              Quadrature.injective_gaussLegendreUnitNodes m (Complex.ofReal_injective hab)
          have hge := (Finset.card_le_card hsub).trans hcard
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hge
          omega
        have hU_c : U.natDegree = 0 := Polynomial.derivative_eq_zero.mp hUd0
        have hcoeff : U.coeff (m + 1) ≠ 0 := by
          have hz0 : z ≠ 0 := by
            intro hzr
            rw [hzr, aeval_def, eval₂_at_zero, map_eq_zero, coeff_zero_eq_eval_zero] at hQt0
            exact ButcherTableau.collocationDenomPoly_eval_zero_ne_zero m hQt0
          have hUsum : U.coeff (m + 1) =
              z ^ (m + 1) * ((Quadrature.shiftedLegendreReal (m + 1)).leadingCoeff : ℂ) := by
            dsimp [U, ButcherTableau.collocationEvalUPoly]
            rw [finsetSum_coeff, Finset.sum_range_succ']
            have htail : ∑ r ∈ Finset.range (m + 1),
                (C (z ^ (m + 1 - (r + 1))) *
                  (derivative^[r + 1] (Quadrature.shiftedLegendreReal (m + 1))).map
                    (algebraMap ℝ ℂ)).coeff (m + 1) = 0 :=
              Finset.sum_eq_zero fun r _ ↦ by
                rw [coeff_C_mul]
                have hdeg_lt : ((derivative^[r + 1] (Quadrature.shiftedLegendreReal (m + 1))).map
                    (algebraMap ℝ ℂ)).natDegree < m + 1 := by
                  rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
                  exact (natDegree_iterate_derivative _ _).trans_lt (by
                    rw [Quadrature.natDegree_shiftedLegendreReal]; omega)
                rw [coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
            rw [htail, zero_add, Nat.sub_zero, Function.iterate_zero_apply, coeff_C_mul,
              coeff_map]
            have hdeg := Quadrature.natDegree_shiftedLegendreReal (m + 1)
            simp [Polynomial.leadingCoeff, hdeg]
          rw [hUsum]
          exact mul_ne_zero (pow_ne_zero _ hz0)
            (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr
              (Quadrature.shiftedLegendreReal_ne_zero (m + 1))))
        exact hcoeff (coeff_eq_zero_of_natDegree_lt (by omega))
      exact (ButcherTableau.det_stabilityPencil_ne_zero_of_re_neg _
        (ButcherTableau.isAlgebraicallyStable_gaussCollocation m)
        (ButcherTableau.gaussCollocation_weights_pos m) hlt) hdet0
    · intro hq0
      have hz_im : z = z.im * Complex.I := by
        apply Complex.ext <;> simp [heq]
      have hq_im : aeval (z.im * Complex.I) (padeExpDenom (m + 1) (m + 1)) = 0 := by
        rwa [← hz_im]
      have hp0 : aeval (z.im * Complex.I) (padeExpNum (m + 1) (m + 1)) = 0 := by
        rw [← padeExpDenom_comp_neg_X, ← star_aeval_ratPoly_mul_I, hq_im, map_zero]
      obtain ⟨a, b, hab⟩ := isCoprime_padeExp (m + 1) (m + 1)
      have hev := congrArg (aeval (z.im * Complex.I)) hab
      rw [map_add, map_mul, map_mul, hp0, hq_im, mul_zero, mul_zero, add_zero, map_one] at hev
      exact zero_ne_one hev

end DiagonalPadeAStable

end Polynomial

namespace ButcherTableau

/-- **$A$-Stability of Gauss–Legendre Collocation**: every $(M + 1)$-stage Gauss–Legendre
collocation Runge–Kutta method is $A$-stable. -/
theorem isAStable_gaussCollocation (M : ℕ) : (gaussCollocation M).IsAStable :=
  (isAlgebraicallyStable_gaussCollocation M).isAStable fun _ hz ↦
    det_stabilityPencil_ne_zero_gaussCollocation_of_aeval_ne_zero M
      (Polynomial.aeval_padeExpDenom_diag_ne_zero (M + 1) hz)

end ButcherTableau

namespace Polynomial

section DiagonalPadeAStable

/-- **$A$-Stability of Diagonal Exponential Padé Approximants**: for every $M \in \mathbb{N}$,
`z ↦ aeval z (padeExpNum M M) / aeval z (padeExpDenom M M)` is $A$-stable on
$\mathrm{Re}\,z \le 0$. -/
theorem isAStableAmplification_padeExp_diag (M : ℕ) :
    Dahlquist.IsAStableAmplification
      (fun z : ℂ ↦ aeval z (padeExpNum M M) / aeval z (padeExpDenom M M)) := by
  cases M with
  | zero =>
    intro z _
    have hp00 : padeExpNum 0 0 = 1 := by
      ext j
      cases j with
      | zero => simp
      | succ k => simp [padeExpOmega_of_gt, coeff_one]
    rw [hp00, padeExpDenom_zero_right]
    simp
  | succ m =>
    intro z hz
    have heq := ButcherTableau.stabilityFunction_gaussCollocation m
      (aeval_padeExpDenom_diag_ne_zero (m + 1) hz)
    dsimp only
    rw [← heq]
    exact (ButcherTableau.isAStable_iff.mp (ButcherTableau.isAStable_gaussCollocation m) z hz).2

/-- On the imaginary axis $\mathrm{Re}\,z = 0$, every diagonal Padé approximant has unit modulus
$|p_{M,M}(iy) / q_{M,M}(iy)| = 1$. -/
theorem norm_aeval_padeExp_diag_imag (M : ℕ) (y : ℝ) :
    ‖aeval (y * Complex.I) (padeExpNum M M) / aeval (y * Complex.I) (padeExpDenom M M)‖ = 1 := by
  have hq0 : aeval (y * Complex.I) (padeExpDenom M M) ≠ 0 :=
    aeval_padeExpDenom_diag_ne_zero M (by simp)
  have hconj : starRingEnd ℂ (aeval (y * Complex.I) (padeExpDenom M M)) =
      aeval (y * Complex.I) (padeExpNum M M) := by
    rw [star_aeval_ratPoly_mul_I, padeExpDenom_comp_neg_X]
  rw [norm_div, ← hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hq0)]

end DiagonalPadeAStable

end Polynomial
