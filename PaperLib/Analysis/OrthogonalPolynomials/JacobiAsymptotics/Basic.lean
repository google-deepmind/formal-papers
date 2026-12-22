module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Asymptotic Estimates, Nevai's Identity, and Boundary Zero Gaps for Jacobi Polynomials

Develops quantitative asymptotic and pointwise bounds for classical Jacobi polynomials
`Polynomial.jacobiPoly ℝ γ δ n` and orthonormal Jacobi polynomials
`Polynomial.orthonormalJacobiPoly γ δ n` for all classical parameters `-1 < γ` and `-1 < δ`:

1. **Christoffel–Darboux and Nevai's identity**: the Christoffel–Darboux summation formula for
   `orthonormalJacobiPoly γ δ`, together with Nevai's quadrature-derivative identity expressing
   `(p_{n-1}(x_{k,n}))⁻¹` in terms of `orthonormalJacobiRecA γ δ n`, `gaussJacobiWeight γ δ n k`,
   and `p_n'(x_{k,n})`.
2. **Recurrence ratio bounds**: two-sided positive uniform bounds on `orthonormalJacobiRecA γ δ n`
   for `n ≥ 1`.
3. **Endpoint asymptotics**: exact parameter-symmetry of `jacobiNormSq` and
   `orthonormalJacobiPoly`, and two-sided `n ^ (γ + 1 / 2)` and `n ^ (δ + 1 / 2)` endpoint
   bounds at `±1` via Wendel's Gamma-ratio estimates.
4. **Sonin–Jacobi energy monotonicity, near-endpoint bounds, and boundary zero gaps**: the Sonin
   energy `Polynomial.soninJacobiEnergy`, its derivative identity and monotonicity on
   `[(δ - γ) / (γ + δ + 1), 1]` for `0 < γ, 0 < δ`, uniform `[1/2, 3/2]` near-one bounds for
   `jacobiPoly` and `n ^ (γ + 1 / 2)` / `n ^ (δ + 1 / 2)` near-endpoint bounds for
   `orthonormalJacobiPoly` on `O(n⁻²)` boundary neighborhoods, and `Ω(n⁻²)` gaps from all Jacobi
   zeros to `±1`.

## Main declarations

* `Polynomial.christoffelDarboux_orthonormalJacobiPoly`,
  `Polynomial.inv_orthonormalJacobiPoly_pred_jacobiZero`: Christoffel–Darboux and Nevai's identity.
* `Polynomial.exists_pos_orthonormalJacobiRecA_bounds`: uniform two-sided positive bounds for
  `orthonormalJacobiRecA γ δ n`.
* `Polynomial.jacobiNormSq_comm`, `Polynomial.orthonormalJacobiPoly_eval_neg`,
  `Polynomial.exists_pos_orthonormalJacobiPoly_eval_one_bounds`,
  `Polynomial.exists_pos_abs_orthonormalJacobiPoly_eval_neg_one_bounds`: symmetry and `±1`
  endpoint asymptotics.
* `Polynomial.soninJacobiEnergy`, `Polynomial.soninJacobiEnergy_def`,
  `Polynomial.hasDerivAt_soninJacobiEnergy`,
  `Polynomial.abs_eval_jacobiPoly_le_eval_one_of_pos`,
  `Polynomial.abs_eval_derivative_jacobiPoly_le_eval_one`,
  `Polynomial.eval_one_derivative_jacobiPoly`, `Polynomial.exists_pos_jacobiPoly_near_one_bounds`,
  `Polynomial.exists_pos_orthonormalJacobiPoly_near_one_bounds`,
  `Polynomial.exists_pos_orthonormalJacobiPoly_near_neg_one_bounds`,
  `Polynomial.exists_pos_one_sub_jacobiLargestZero_ge`,
  `Polynomial.exists_pos_one_add_jacobiSmallestZero_ge`: Sonin energy monotonicity, near-endpoint
  bounds, and boundary zero gaps.
* `Polynomial.soninJacobiEnergy_one_one_one_zero`,
  `Polynomial.inv_orthonormalJacobiPoly_pred_jacobiZero_legendre_one`: concrete witnesses.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society, 1975.
* P. Nevai, *Orthogonal Polynomials*, Mem. Amer. Math. Soc. **18** (1979), no. 213.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace Polynomial

section ChristoffelDarbouxAndNevai

/-- **Christoffel–Darboux summation identity** for orthonormal Jacobi polynomials with `-1 < γ`,
`-1 < δ`, and `1 ≤ n`:
`(X - C y) * ∑ j < n, p_j(y) p_j(X) = a_n * (p_{n-1}(y) p_n(X) - p_n(y) p_{n-1}(X))`. -/
theorem christoffelDarboux_orthonormalJacobiPoly {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    (X - C y) * ∑ j ∈ Finset.range n,
        C ((orthonormalJacobiPoly γ δ j).eval y) * orthonormalJacobiPoly γ δ j =
      C (orthonormalJacobiRecA γ δ n) *
        (C ((orthonormalJacobiPoly γ δ (n - 1)).eval y) * orthonormalJacobiPoly γ δ n -
          C ((orthonormalJacobiPoly γ δ n).eval y) * orthonormalJacobiPoly γ δ (n - 1)) := by
  let p := orthonormalJacobiPoly γ δ
  let a := orthonormalJacobiRecA γ δ
  let T : ℕ → ℝ[X] := fun j ↦
    C (a j) * (C ((p (j - 1)).eval y) * p j - C ((p j).eval y) * p (j - 1))
  have hT0 : T 0 = 0 := by simp [T, a, orthonormalJacobiRecA_zero]
  have hstep : ∀ j : ℕ, (X - C y) * (C ((p j).eval y) * p j) = T (j + 1) - T j := by
    intro j
    have hrec := X_mul_orthonormalJacobiPoly hγ hδ j
    have htail : (if j = 0 then (0 : ℝ[X]) else C (a j) * p (j - 1)) = C (a j) * p (j - 1) := by
      by_cases hj : j = 0
      · subst hj; simp [a, orthonormalJacobiRecA_zero]
      · simp [hj]
    rw [htail] at hrec
    have hev := congrArg (eval y) hrec
    simp only [eval_add, eval_mul, eval_C, eval_X] at hev
    have h1 : (X - C y) * (C ((p j).eval y) * p j) =
        C ((p j).eval y) * (X * p j) - C (y * (p j).eval y) * p j := by
      rw [map_mul]; ring
    rw [h1, hrec, hev]
    simp only [map_add, map_mul, T, Nat.add_sub_cancel]
    ring
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range (m + 1), (X - C y) * (C ((p j).eval y) * p j)
      = ∑ j ∈ Finset.range (m + 1), (T (j + 1) - T j) :=
        Finset.sum_congr rfl fun j _ ↦ hstep j
    _ = T (m + 1) - T 0 := Finset.sum_range_sub T (m + 1)
    _ = T (m + 1) := by rw [hT0, sub_zero]

/-- **Nevai's identity** at the `k`-th Gauss–Jacobi node `y = jacobiZero γ δ n k` (`1 ≤ n`,
`-1 < γ`, `-1 < δ`): `p_{n-1}(y) ≠ 0` and
`(p_{n-1}(y))⁻¹ = a_n * w_k * p_n'(y)`. -/
theorem inv_orthonormalJacobiPoly_pred_jacobiZero {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    (orthonormalJacobiPoly γ δ (n - 1)).eval (jacobiZero γ δ n k) ≠ 0 ∧
      ((orthonormalJacobiPoly γ δ (n - 1)).eval (jacobiZero γ δ n k))⁻¹ =
        orthonormalJacobiRecA γ δ n * gaussJacobiWeight γ δ n k *
          (orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k) := by
  let p := orthonormalJacobiPoly γ δ
  let y : ℝ := jacobiZero γ δ n k
  let K : ℝ[X] := ∑ j ∈ Finset.range n, C ((p j).eval y) * p j
  let L : ℝ[X] := Lagrange.basis Finset.univ (jacobiZero γ δ n) k
  have hpy : (p n).eval y = 0 := by
    simp [p, orthonormalJacobiPoly_def, y, eval_jacobiZero hγ hδ n k]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hpy
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply orthonormalJacobiPoly_ne_zero hγ hδ n
    change p n = 0
    rw [hq, hq0, mul_zero]
  have hq_eval : q.eval y = (p n).derivative.eval y := by
    rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  have hq_deg : q.natDegree = n - 1 := by
    have hpn_nd : (p n).natDegree = n := natDegree_orthonormalJacobiPoly hγ hδ n
    have hmul_nd := natDegree_mul (X_sub_C_ne_zero y) hq_ne
    rw [← hq, hpn_nd, natDegree_X_sub_C] at hmul_nd
    omega
  have hCD := christoffelDarboux_orthonormalJacobiPoly hγ hδ hn y
  change (X - C y) * K =
      C (orthonormalJacobiRecA γ δ n) *
        (C ((p (n - 1)).eval y) * p n - C ((p n).eval y) * p (n - 1)) at hCD
  rw [hpy, map_zero, zero_mul, sub_zero, hq] at hCD
  have hK_eq : K = C (orthonormalJacobiRecA γ δ n * (p (n - 1)).eval y) * q := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero y)
    rw [hCD, map_mul]
    ring
  have hinj : Set.InjOn (jacobiZero γ δ n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_jacobiZero hγ hδ n).injective.injOn
  have hL_deg : L.degree = ((n - 1 : ℕ) : WithBot ℕ) := by
    simpa [L] using Lagrange.degree_basis hinj (Finset.mem_univ k)
  have hL_lt : L.degree < (n : ℕ) := by
    rw [hL_deg]
    exact_mod_cast (by omega : n - 1 < n)
  have hL_self : L.eval y = 1 := Lagrange.eval_basis_self hinj (Finset.mem_univ k)
  have hI1 : ∫ x, K.eval x * L.eval x ∂(jacobiMeasure γ δ) = 1 := by
    have hL_exp := congrArg (eval y) (poly_eq_sum_orthonormalJacobiPoly hγ hδ n hL_lt)
    rw [hL_self, eval_finsetSum] at hL_exp
    have hfun : (fun x : ℝ ↦ K.eval x * L.eval x) =
        fun x : ℝ ↦ ∑ j ∈ Finset.range n, (p j).eval y * (L.eval x * (p j).eval x) := by
      ext x
      simp only [K, eval_finsetSum, eval_mul, eval_C, sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfun, MeasureTheory.integral_finsetSum]
    · simp_rw [MeasureTheory.integral_const_mul]
      rw [hL_exp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [eval_mul, eval_C]
      ring
    · intro j _
      exact ((integrable_eval_jacobiMeasure hγ hδ (L * p j)).congr
        (ae_of_all _ fun _ ↦ eval_mul)).const_mul _
  have hqL_deg : (q * L).degree < (2 * n : ℕ) := by
    refine (degree_mul_le q L).trans_lt ?_
    have hq_le : q.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) :=
      degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hq_deg.le)
    rw [hL_deg]
    exact (add_le_add hq_le le_rfl).trans_lt
      (by exact_mod_cast (by omega : (n - 1) + (n - 1) < 2 * n))
  have hI2 : ∫ x, K.eval x * L.eval x ∂(jacobiMeasure γ δ) =
      (p (n - 1)).eval y *
        (orthonormalJacobiRecA γ δ n * gaussJacobiWeight γ δ n k *
          (p n).derivative.eval y) := by
    have hfun1 : (fun x : ℝ ↦ K.eval x * L.eval x) =
        fun x : ℝ ↦ (orthonormalJacobiRecA γ δ n * (p (n - 1)).eval y) * (q.eval x * L.eval x) := by
      ext x
      simp only [hK_eq, eval_mul, eval_C]
      ring
    have hfun2 : (fun x : ℝ ↦ jacobiWeight γ δ x * (q.eval x * L.eval x)) =
        fun x : ℝ ↦ jacobiWeight γ δ x * (q * L).eval x := by
      ext x
      simp [eval_mul]
    rw [hfun1, MeasureTheory.integral_const_mul, integral_jacobiMeasure_eq_intervalIntegral, hfun2,
      integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight hγ hδ n hqL_deg, Finset.sum_eq_single k]
    · rw [eval_mul, hq_eval]
      change (orthonormalJacobiRecA γ δ n * (p (n - 1)).eval y) *
          (gaussJacobiWeight γ δ n k * ((p n).derivative.eval y * L.eval y)) = _
      rw [hL_self, mul_one]
      ring
    · intro j _ hjk
      have hLz : L.eval (jacobiZero γ δ n j) = 0 :=
        Lagrange.eval_basis_of_ne hjk.symm (Finset.mem_univ j)
      simp [eval_mul, hLz]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hprod : (p (n - 1)).eval y *
      (orthonormalJacobiRecA γ δ n * gaussJacobiWeight γ δ n k *
        (p n).derivative.eval y) = 1 :=
    hI2.symm.trans hI1
  exact ⟨left_ne_zero_of_mul_eq_one hprod, inv_eq_of_mul_eq_one_right hprod⟩

end ChristoffelDarbouxAndNevai

section RecurrenceBounds

/-- Uniform two-sided positive bounds on the off-diagonal recurrence coefficients
`orthonormalJacobiRecA γ δ n` for `n ≥ 1`, `-1 < γ`, and `-1 < δ`. -/
theorem exists_pos_orthonormalJacobiRecA_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, n ≥ 1 →
      c ≤ orthonormalJacobiRecA γ δ n ∧ orthonormalJacobiRecA γ δ n ≤ C := by
  have hlim := Metric.tendsto_atTop.mp (tendsto_orthonormalJacobiRecA hγ hδ) (1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := hlim
  let M : ℕ := max N 2
  let s : Finset ℕ := Finset.Ico 1 M
  have hs : s.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let c : ℝ := min (1 / 4) (s.inf' hs (orthonormalJacobiRecA γ δ))
  let C : ℝ := max (3 / 4) (s.sup' hs (orthonormalJacobiRecA γ δ))
  have hc : 0 < c := by
    refine lt_min (by norm_num) ?_
    rw [Finset.lt_inf'_iff]
    intro n hn
    exact orthonormalJacobiRecA_pos hγ hδ (Finset.mem_Ico.mp hn).1
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨c, hc, C, hC, fun n hn ↦ ?_⟩
  by_cases hlt : n < M
  · have hmem : n ∈ s := Finset.mem_Ico.mpr ⟨hn, hlt⟩
    exact ⟨(min_le_right _ _).trans (Finset.inf'_le _ hmem),
      (Finset.le_sup' _ hmem).trans (le_max_right _ _)⟩
  · have hNle : N ≤ n := by omega
    have hdist := Real.dist_eq (orthonormalJacobiRecA γ δ n) (1 / 2) ▸ hN n hNle
    rw [abs_lt] at hdist
    exact ⟨(min_le_left _ _).trans (by linarith),
      (by linarith : _ ≤ (3 / 4 : ℝ)).trans (le_max_left _ _)⟩

end RecurrenceBounds

section EndpointAsymptotics

private lemma ascPochhammer_mul_Gamma {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (ascPochhammer ℝ n).eval s * Real.Gamma s = Real.Gamma (s + n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsk : s + (k : ℝ) ≠ 0 := by positivity
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one hsk]
    ring

private lemma ring_choose_add_eq_gamma_div {γ : ℝ} (hγ : -1 < γ) (n : ℕ) :
    Ring.choose (γ + n) n = Real.Gamma (n + γ + 1) / (Real.Gamma (γ + 1) * (n ! : ℝ)) := by
  have h1 : (n ! : ℝ) * Ring.multichoose (γ + 1) n = (ascPochhammer ℕ n).smeval (γ + 1) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (γ + 1) n
  rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
    show γ + 1 + (n : ℝ) - 1 = γ + n by ring] at h1
  have h2 := ascPochhammer_mul_Gamma (by linarith : 0 < γ + 1) n
  rw [← h1, show γ + 1 + (n : ℝ) = (n : ℝ) + γ + 1 by ring] at h2
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓ : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hfac, hΓ]
  linear_combination h2

private lemma exists_pos_shiftedGammaRatio_nat_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c > 0, ∃ C > 0, ∀ m : ℕ,
      c * ((m : ℝ) + 1) ^ (a - b) ≤ Real.shiftedGammaRatio a b m ∧
        Real.shiftedGammaRatio a b m ≤ C * ((m : ℝ) + 1) ^ (a - b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c', hc', hlo⟩ := Real.exists_mul_rpow_le_shiftedGammaRatio ha hab
    obtain ⟨C', hC', hhi⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow ha hab
    refine ⟨C'⁻¹, inv_pos.mpr hC', c'⁻¹, inv_pos.mpr hc', fun m ↦ ?_⟩
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hswap : Real.shiftedGammaRatio a b m = (Real.shiftedGammaRatio b a m)⁻¹ :=
      Real.shiftedGammaRatio_swap b a m
    have hpos : 0 < Real.shiftedGammaRatio b a m :=
      Real.shiftedGammaRatio_pos (by linarith) (by linarith)
    have hrpow : (((m : ℝ) + 1) ^ (b - a))⁻¹ = ((m : ℝ) + 1) ^ (a - b) := by
      rw [← Real.rpow_neg hm1.le, neg_sub]
    rw [hswap]
    refine ⟨?_, ?_⟩
    · have hle := inv_anti₀ hpos (hhi m hm0)
      rwa [mul_inv, hrpow] at hle
    · have hle := inv_anti₀ (mul_pos hc' (Real.rpow_pos_of_pos hm1 (b - a))) (hlo m hm0)
      rwa [mul_inv, hrpow] at hle
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun m ↦ ?_⟩
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [Real.shiftedGammaRatio_self (by linarith), sub_self, Real.rpow_zero, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨c, hc, hlo⟩ := Real.exists_mul_rpow_le_shiftedGammaRatio hb hba
    obtain ⟨C, hC, hhi⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow hb hba
    exact ⟨c, hc, C, hC, fun m ↦ ⟨hlo m (Nat.cast_nonneg m), hhi m (Nat.cast_nonneg m)⟩⟩

/-- Symmetry of the squared `L²` norm `jacobiNormSq γ δ n = jacobiNormSq δ γ n` for `-1 < γ`
and `-1 < δ`. -/
theorem jacobiNormSq_comm {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) (n : ℕ) :
    jacobiNormSq γ δ n = jacobiNormSq δ γ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [jacobiNormSq_zero_eq hγ hδ, jacobiNormSq_zero_eq hδ hγ, add_comm γ δ,
      ProbabilityTheory.beta_comm]
  · rw [jacobiNormSq_eq hγ hδ n (Or.inl hn), jacobiNormSq_eq hδ hγ n (Or.inl hn)]
    ring_nf

/-- Pointwise reflection symmetry of orthonormal Jacobi polynomials for `-1 < γ` and `-1 < δ`:
`(orthonormalJacobiPoly γ δ n).eval (-x) = (-1 : ℝ) ^ n * (orthonormalJacobiPoly δ γ n).eval x`.
-/
theorem orthonormalJacobiPoly_eval_neg {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) (n : ℕ) (x : ℝ) :
    (orthonormalJacobiPoly γ δ n).eval (-x) =
      (-1 : ℝ) ^ n * (orthonormalJacobiPoly δ γ n).eval x := by
  rw [orthonormalJacobiPoly_def, orthonormalJacobiPoly_def, eval_mul, eval_C, eval_mul, eval_C,
    jacobiPoly_eval_neg, jacobiNormSq_comm hγ hδ n]
  ring

/-- Two-sided `n ^ (γ + 1 / 2)` asymptotics of `(orthonormalJacobiPoly γ δ n).eval 1` for
`n ≥ 1`, `-1 < γ`, and `-1 < δ`. -/
theorem exists_pos_orthonormalJacobiPoly_eval_one_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, n ≥ 1 →
      c * (n : ℝ) ^ (γ + 1 / 2) ≤ (orthonormalJacobiPoly γ δ n).eval 1 ∧
        (orthonormalJacobiPoly γ δ n).eval 1 ≤ C * (n : ℝ) ^ (γ + 1 / 2) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hb₁⟩ :=
    exists_pos_shiftedGammaRatio_nat_bounds (a := γ + 2) (b := 2) (by linarith) (by norm_num)
  obtain ⟨c₂, hc₂, C₂, hC₂, hb₂⟩ :=
    exists_pos_shiftedGammaRatio_nat_bounds (a := γ + δ + 2) (b := δ + 2)
      (by linarith) (by linarith)
  let K : ℝ := 2 ^ (γ + δ + 1) * (Real.Gamma (γ + 1)) ^ 2
  have hK : 0 < K :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)))
  let A : ℝ := 2 + max 0 (γ + δ + 1)
  have hA : 0 < A := by dsimp only [A]; linarith [le_max_left (0 : ℝ) (γ + δ + 1)]
  let csq : ℝ := c₁ * c₂ / K
  let Csq : ℝ := A * C₁ * C₂ / K
  have hcsq : 0 < csq := div_pos (mul_pos hc₁ hc₂) hK
  have hCsq : 0 < Csq := div_pos (mul_pos (mul_pos hA hC₁) hC₂) hK
  refine ⟨Real.sqrt csq, Real.sqrt_pos.mpr hcsq, Real.sqrt Csq, Real.sqrt_pos.mpr hCsq,
    fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hmn : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hp_pos : 0 < (orthonormalJacobiPoly γ δ (m + 1)).eval 1 := by
    rw [orthonormalJacobiPoly_def, eval_mul, eval_C]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (jacobiNormSq_pos hγ hδ (m + 1))))
      (eval_one_jacobiPoly_pos hγ δ (m + 1))
  have hsq_id : ((orthonormalJacobiPoly γ δ (m + 1)).eval 1) ^ 2 =
      (2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1) / K *
        Real.shiftedGammaRatio (γ + 2) 2 m *
        Real.shiftedGammaRatio (γ + δ + 2) (δ + 2) m := by
    have hnorm_pos : 0 < jacobiNormSq γ δ (m + 1) := jacobiNormSq_pos hγ hδ (m + 1)
    rw [orthonormalJacobiPoly_def, eval_mul, eval_C, mul_pow, inv_pow,
      Real.sq_sqrt hnorm_pos.le, eval_one_jacobiPoly, ring_choose_add_eq_gamma_div hγ (m + 1),
      jacobiNormSq_eq hγ hδ (m + 1) (Or.inl (Nat.succ_ne_zero m)),
      ← Real.Gamma_nat_eq_factorial (m + 1)]
    have hΓ1 : Real.Gamma ((m + 1 : ℕ) + γ + 1) = Real.Gamma ((γ + 2) + (m : ℝ)) := by
      congr 1; push_cast; ring
    have hΓ2 : Real.Gamma ((m + 1 : ℕ) + 1) = Real.Gamma (2 + (m : ℝ)) := by
      congr 1; push_cast; ring
    have hΓ3 : Real.Gamma ((m + 1 : ℕ) + γ + δ + 1) = Real.Gamma ((γ + δ + 2) + (m : ℝ)) := by
      congr 1; push_cast; ring
    have hΓ4 : Real.Gamma ((m + 1 : ℕ) + δ + 1) = Real.Gamma ((δ + 2) + (m : ℝ)) := by
      congr 1; push_cast; ring
    have h2 : (2 : ℝ) ^ (γ + δ + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hΓγ : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hΓ1n : Real.Gamma ((γ + 2) + (m : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓ2n : Real.Gamma (2 + (m : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓ3n : Real.Gamma ((γ + δ + 2) + (m : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓ4n : Real.Gamma ((δ + 2) + (m : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hden : 2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1 ≠ 0 := by
      push_cast; linarith
    rw [Real.shiftedGammaRatio_def, Real.shiftedGammaRatio_def, hΓ1, hΓ2, hΓ3, hΓ4]
    dsimp only [K]
    field_simp [h2, hΓγ, hΓ1n, hΓ2n, hΓ3n, hΓ4n, hden]
  have hlin_lo : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlin_hi : 2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1 ≤ A * ((m + 1 : ℕ) : ℝ) := by
    have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hmax : γ + δ + 1 ≤ max 0 (γ + δ + 1) * ((m + 1 : ℕ) : ℝ) := by
      calc γ + δ + 1 ≤ max 0 (γ + δ + 1) := le_max_right _ _
        _ = max 0 (γ + δ + 1) * 1 := (mul_one _).symm
        _ ≤ max 0 (γ + δ + 1) * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hm1_ge (le_max_left _ _)
    dsimp only [A]
    linarith
  have hpow_sq : ((m + 1 : ℕ) : ℝ) ^ (2 * γ + 1) =
      ((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ γ * ((m : ℝ) + 1) ^ γ := by
    rw [← hmn, show (2 * γ + 1 : ℝ) = 1 + γ + γ by ring, Real.rpow_add hn_pos,
      Real.rpow_add hn_pos, Real.rpow_one]
  have hrpow_sqrt : Real.sqrt (((m + 1 : ℕ) : ℝ) ^ (2 * γ + 1)) =
      ((m + 1 : ℕ) : ℝ) ^ (γ + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    congr 1
    ring
  obtain ⟨h1_lo, h1_hi⟩ := hb₁ m
  obtain ⟨h2_lo, h2_hi⟩ := hb₂ m
  rw [show (γ + 2 : ℝ) - 2 = γ by ring] at h1_lo h1_hi
  rw [show (γ + δ + 2 : ℝ) - (δ + 2) = γ by ring] at h2_lo h2_hi
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr1_pos : 0 ≤ Real.shiftedGammaRatio (γ + 2) 2 m :=
    (Real.shiftedGammaRatio_pos (by linarith) (by linarith)).le
  have hr2_pos : 0 ≤ Real.shiftedGammaRatio (γ + δ + 2) (δ + 2) m :=
    (Real.shiftedGammaRatio_pos (by linarith) (by linarith)).le
  have hlin_pos : 0 ≤ (2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1) / K :=
    div_nonneg (hn_pos.le.trans hlin_lo) hK.le
  have hpow_pos : 0 ≤ ((m : ℝ) + 1) ^ γ := Real.rpow_nonneg (by positivity) γ
  have hsq_lo : csq * ((m + 1 : ℕ) : ℝ) ^ (2 * γ + 1) ≤
      ((orthonormalJacobiPoly γ δ (m + 1)).eval 1) ^ 2 := by
    rw [hsq_id, hpow_sq]
    have hnum : ((m + 1 : ℕ) : ℝ) / K * (c₁ * ((m : ℝ) + 1) ^ γ) * (c₂ * ((m : ℝ) + 1) ^ γ) ≤
        (2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1) / K *
          Real.shiftedGammaRatio (γ + 2) 2 m *
          Real.shiftedGammaRatio (γ + δ + 2) (δ + 2) m := by
      gcongr
    refine le_trans (le_of_eq ?_) hnum
    dsimp only [csq]
    ring
  have hsq_hi : ((orthonormalJacobiPoly γ δ (m + 1)).eval 1) ^ 2 ≤
      Csq * ((m + 1 : ℕ) : ℝ) ^ (2 * γ + 1) := by
    rw [hsq_id, hpow_sq]
    have hnum : (2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1) / K *
          Real.shiftedGammaRatio (γ + 2) 2 m *
          Real.shiftedGammaRatio (γ + δ + 2) (δ + 2) m ≤
        (A * ((m + 1 : ℕ) : ℝ)) / K * (C₁ * ((m : ℝ) + 1) ^ γ) * (C₂ * ((m : ℝ) + 1) ^ γ) := by
      gcongr
    refine le_trans hnum (le_of_eq ?_)
    dsimp only [Csq]
    ring
  constructor
  · have hrt := Real.sqrt_le_sqrt hsq_lo
    rw [Real.sqrt_sq hp_pos.le, Real.sqrt_mul hcsq.le, hrpow_sqrt] at hrt
    exact hrt
  · have hrt := Real.sqrt_le_sqrt hsq_hi
    rw [Real.sqrt_sq hp_pos.le, Real.sqrt_mul hCsq.le, hrpow_sqrt] at hrt
    exact hrt

/-- Two-sided `n ^ (δ + 1 / 2)` asymptotics of `|(orthonormalJacobiPoly γ δ n).eval (-1)|` for
`n ≥ 1`, `-1 < γ`, and `-1 < δ`. -/
theorem exists_pos_abs_orthonormalJacobiPoly_eval_neg_one_bounds {γ δ : ℝ} (hγ : -1 < γ)
    (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, n ≥ 1 →
      c * (n : ℝ) ^ (δ + 1 / 2) ≤ |(orthonormalJacobiPoly γ δ n).eval (-1)| ∧
        |(orthonormalJacobiPoly γ δ n).eval (-1)| ≤ C * (n : ℝ) ^ (δ + 1 / 2) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_orthonormalJacobiPoly_eval_one_bounds hδ hγ
  refine ⟨c, hc, C, hC, fun n hn ↦ ?_⟩
  have hneg : |(orthonormalJacobiPoly γ δ n).eval (-1)| =
      (orthonormalJacobiPoly δ γ n).eval 1 := by
    rw [orthonormalJacobiPoly_eval_neg hγ hδ n 1, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos]
    rw [orthonormalJacobiPoly_def, eval_mul, eval_C]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (jacobiNormSq_pos hδ hγ n)))
      (eval_one_jacobiPoly_pos hδ γ n)
  rw [hneg]
  exact hbd n hn

end EndpointAsymptotics

section SoninEnergyAndNearEndpointBounds

/-- The Sonin–Jacobi energy functional
`E(x) = P_n^{(γ, δ)}(x)^2 + ((1 - x^2) / (n(n + γ + δ + 1))) * (P_n^{(γ, δ)})'(x)^2`. -/
noncomputable def soninJacobiEnergy (γ δ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((jacobiPoly ℝ γ δ n).eval x) ^ 2 +
    (1 - x ^ 2) / ((n : ℝ) * ((n : ℝ) + γ + δ + 1)) *
      ((jacobiPoly ℝ γ δ n).derivative.eval x) ^ 2

/-- Definitional unfolding of `Polynomial.soninJacobiEnergy`. -/
theorem soninJacobiEnergy_def (γ δ : ℝ) (n : ℕ) (x : ℝ) :
    soninJacobiEnergy γ δ n x =
      ((jacobiPoly ℝ γ δ n).eval x) ^ 2 +
        (1 - x ^ 2) / ((n : ℝ) * ((n : ℝ) + γ + δ + 1)) *
          ((jacobiPoly ℝ γ δ n).derivative.eval x) ^ 2 :=
  rfl

/-- Derivative formula for the Sonin–Jacobi energy functional for `1 ≤ n`, `-1 < γ`, and `-1 < δ`:
`E'(x) = 2 * (((γ + δ + 1) * x - (δ - γ)) / (n * (n + γ + δ + 1))) * (P_n'(x)) ^ 2`. -/
theorem hasDerivAt_soninJacobiEnergy {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (soninJacobiEnergy γ δ n)
      (2 * (((γ + δ + 1) * x - (δ - γ)) / ((n : ℝ) * ((n : ℝ) + γ + δ + 1))) *
        ((jacobiPoly ℝ γ δ n).derivative.eval x) ^ 2) x := by
  let P := jacobiPoly ℝ γ δ n
  let lam : ℝ := (n : ℝ) * ((n : ℝ) + γ + δ + 1)
  have hn0 : (n : ℝ) ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlin0 : (n : ℝ) + γ + δ + 1 ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hP := P.hasDerivAt x
  have hP' := P.derivative.hasDerivAt x
  have hsq1 : HasDerivAt (fun t : ℝ ↦ (P.eval t) ^ 2) (2 * P.eval x * P.derivative.eval x) x := by
    simpa [Nat.cast_ofNat] using hP.fun_pow 2
  have hsq2 : HasDerivAt (fun t : ℝ ↦ (P.derivative.eval t) ^ 2)
      (2 * P.derivative.eval x * P.derivative.derivative.eval x) x := by
    simpa [Nat.cast_ofNat] using hP'.fun_pow 2
  have hfac : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) / lam) (-2 * x / lam) x := by
    have h1x2 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).fun_sub
        ((hasDerivAt_id x).fun_pow 2)).congr_deriv (by dsimp; ring)
    exact (h1x2.div_const lam).congr_deriv (by ring)
  have hsum := hsq1.add (hfac.mul hsq2)
  have hode := congrArg (eval x) (jacobiPoly_ode ℝ γ δ n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    eval_zero] at hode
  have hfun : soninJacobiEnergy γ δ n =
      fun t : ℝ ↦ (P.eval t) ^ 2 + (1 - t ^ 2) / lam * (P.derivative.eval t) ^ 2 := rfl
  rw [hfun]
  refine hsum.congr_deriv ?_
  dsimp only [P, lam] at *
  have hnum :
      2 * (jacobiPoly ℝ γ δ n).eval x * (jacobiPoly ℝ γ δ n).derivative.eval x *
          ((n : ℝ) * ((n : ℝ) + γ + δ + 1)) -
        2 * x * ((jacobiPoly ℝ γ δ n).derivative.eval x) ^ 2 +
        (1 - x ^ 2) * (2 * (jacobiPoly ℝ γ δ n).derivative.eval x *
          (jacobiPoly ℝ γ δ n).derivative.derivative.eval x) =
      2 * ((γ + δ + 1) * x - (δ - γ)) * ((jacobiPoly ℝ γ δ n).derivative.eval x) ^ 2 := by
    linear_combination 2 * (jacobiPoly ℝ γ δ n).derivative.eval x * hode
  calc 2 * (jacobiPoly ℝ γ δ n).eval x * (jacobiPoly ℝ γ δ n).derivative.eval x +
        ((-2 * x / ((n : ℝ) * ((n : ℝ) + γ + δ + 1))) *
            ((jacobiPoly ℝ γ δ n).derivative.eval x) ^ 2 +
          ((1 - x ^ 2) / ((n : ℝ) * ((n : ℝ) + γ + δ + 1))) *
            (2 * (jacobiPoly ℝ γ δ n).derivative.eval x *
              (jacobiPoly ℝ γ δ n).derivative.derivative.eval x))
      = (2 * (jacobiPoly ℝ γ δ n).eval x * (jacobiPoly ℝ γ δ n).derivative.eval x *
            ((n : ℝ) * ((n : ℝ) + γ + δ + 1)) -
          2 * x * ((jacobiPoly ℝ γ δ n).derivative.eval x) ^ 2 +
          (1 - x ^ 2) * (2 * (jacobiPoly ℝ γ δ n).derivative.eval x *
            (jacobiPoly ℝ γ δ n).derivative.derivative.eval x)) /
          ((n : ℝ) * ((n : ℝ) + γ + δ + 1)) := by
        field_simp [hn0, hlin0]
        ring
    _ = (2 * ((γ + δ + 1) * x - (δ - γ)) *
          ((jacobiPoly ℝ γ δ n).derivative.eval x) ^ 2) /
          ((n : ℝ) * ((n : ℝ) + γ + δ + 1)) := by rw [hnum]
    _ = 2 * (((γ + δ + 1) * x - (δ - γ)) / ((n : ℝ) * ((n : ℝ) + γ + δ + 1))) *
          ((jacobiPoly ℝ γ δ n).derivative.eval x) ^ 2 := by ring

/-- Sonin–Jacobi monotonicity bound: for `0 < γ`, `0 < δ`, `1 ≤ n`, and
`x ∈ [(δ - γ) / (γ + δ + 1), 1]`, `|P_n^{(γ, δ)}(x)| ≤ P_n^{(γ, δ)}(1)`. -/
theorem abs_eval_jacobiPoly_le_eval_one_of_pos {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc ((δ - γ) / (γ + δ + 1)) 1) :
    |(jacobiPoly ℝ γ δ n).eval x| ≤ (jacobiPoly ℝ γ δ n).eval 1 := by
  let a : ℝ := (δ - γ) / (γ + δ + 1)
  have hγ_neg1 : -1 < γ := by linarith
  have hδ_neg1 : -1 < δ := by linarith
  have hlam : 0 < (n : ℝ) * ((n : ℝ) + γ + δ + 1) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hcont : ContinuousOn (soninJacobiEnergy γ δ n) (Set.Icc a 1) := fun t _ ↦
    (hasDerivAt_soninJacobiEnergy hγ_neg1 hδ_neg1 hn t).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (soninJacobiEnergy γ δ n) (Set.Icc a 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a 1) hcont
      (fun t _ ↦ DifferentiableAt.differentiableWithinAt
        (hasDerivAt_soninJacobiEnergy hγ_neg1 hδ_neg1 hn t).differentiableAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_soninJacobiEnergy hγ_neg1 hδ_neg1 hn t).deriv]
    have hnum : 0 ≤ (γ + δ + 1) * t - (δ - γ) := by
      have hgt : a < t := ht.1
      have hpos : 0 < γ + δ + 1 := by linarith
      have hmul := (div_lt_iff₀ hpos).mp hgt
      linarith
    exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hnum hlam.le)) (sq_nonneg _)
  have ha1 : a ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hm1a : -1 ≤ a := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hEx1 : soninJacobiEnergy γ δ n x ≤ soninJacobiEnergy γ δ n 1 :=
    hmono hx (Set.right_mem_Icc.mpr ha1) hx.2
  have hx1_sq : 0 ≤ 1 - x ^ 2 := by
    have hxlo : -1 ≤ x := hm1a.trans hx.1
    have hxhi : x ≤ 1 := hx.2
    nlinarith
  have hE_ge : ((jacobiPoly ℝ γ δ n).eval x) ^ 2 ≤ soninJacobiEnergy γ δ n x := by
    rw [soninJacobiEnergy_def]
    have hterm : 0 ≤ (1 - x ^ 2) / ((n : ℝ) * ((n : ℝ) + γ + δ + 1)) *
        ((jacobiPoly ℝ γ δ n).derivative.eval x) ^ 2 :=
      mul_nonneg (div_nonneg hx1_sq hlam.le) (sq_nonneg _)
    linarith
  have hE1 : soninJacobiEnergy γ δ n 1 = ((jacobiPoly ℝ γ δ n).eval 1) ^ 2 := by
    simp [soninJacobiEnergy_def]
  have hP1 : 0 ≤ (jacobiPoly ℝ γ δ n).eval 1 := (eval_one_jacobiPoly_pos hγ_neg1 δ n).le
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hE_ge.trans (hEx1.trans_eq hE1)) hP1)

/-- Derivative bound via shifted Sonin monotonicity: for `-1 < γ`, `-1 < δ`, `1 ≤ n`, and
`x ∈ [max 0 ((δ - γ) / (γ + δ + 3)), 1]`,
`|(jacobiPoly ℝ γ δ n).derivative.eval x| ≤ (jacobiPoly ℝ γ δ n).derivative.eval 1`. -/
theorem abs_eval_derivative_jacobiPoly_le_eval_one {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (max 0 ((δ - γ) / (γ + δ + 3))) 1) :
    |(jacobiPoly ℝ γ δ n).derivative.eval x| ≤ (jacobiPoly ℝ γ δ n).derivative.eval 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [derivative_jacobiPoly_succ ℝ γ δ m, eval_mul, eval_C, eval_mul, eval_C]
  have hc_pos : 0 < ((m : ℝ) + γ + δ + 2) / 2 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [abs_mul, abs_of_pos hc_pos]
  refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
  rcases eq_or_ne m 0 with rfl | hm
  · simp [jacobiPoly_zero]
  · have hx' : x ∈ Set.Icc (((δ + 1) - (γ + 1)) / ((γ + 1) + (δ + 1) + 1)) 1 := by
      refine ⟨?_, hx.2⟩
      calc ((δ + 1) - (γ + 1)) / ((γ + 1) + (δ + 1) + 1) = (δ - γ) / (γ + δ + 3) := by ring
        _ ≤ max 0 ((δ - γ) / (γ + δ + 3)) := le_max_right _ _
        _ ≤ x := hx.1
    exact abs_eval_jacobiPoly_le_eval_one_of_pos (by linarith : 0 < γ + 1) (by linarith : 0 < δ + 1)
      (Nat.pos_of_ne_zero hm) hx'

/-- Endpoint derivative formula `(jacobiPoly ℝ γ δ n).derivative.eval 1 =
n * (n + γ + δ + 1) / (2 * (γ + 1)) * (jacobiPoly ℝ γ δ n).eval 1` for `-1 < γ`. -/
theorem eval_one_derivative_jacobiPoly {γ : ℝ} (hγ : -1 < γ) (δ : ℝ) (n : ℕ) :
    (jacobiPoly ℝ γ δ n).derivative.eval 1 =
      (n : ℝ) * ((n : ℝ) + γ + δ + 1) / (2 * (γ + 1)) * (jacobiPoly ℝ γ δ n).eval 1 := by
  have hode := congrArg (eval 1) (jacobiPoly_ode ℝ γ δ n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    eval_zero] at hode
  have hden : 2 * (γ + 1) ≠ 0 := by linarith
  have hnum : 2 * (γ + 1) * (jacobiPoly ℝ γ δ n).derivative.eval 1 =
      (n : ℝ) * ((n : ℝ) + γ + δ + 1) * (jacobiPoly ℝ γ δ n).eval 1 := by
    linear_combination -hode
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  linarith [hnum]

/-- Uniform near-one two-sided comparison for `jacobiPoly ℝ γ δ n`: for `-1 < γ` and `-1 < δ`,
there exists `c_int > 0` such that for all `n ≥ 1` and `t ∈ [1 - c_int / n^2, 1]`,
`(1 / 2) * P_n(1) ≤ P_n(t) ≤ (3 / 2) * P_n(1)`. -/
theorem exists_pos_jacobiPoly_near_one_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c_int > 0, ∀ n : ℕ, n ≥ 1 → ∀ t ∈ Set.Icc (1 - c_int / (n : ℝ) ^ 2) 1,
      (1 / 2 : ℝ) * (jacobiPoly ℝ γ δ n).eval 1 ≤ (jacobiPoly ℝ γ δ n).eval t ∧
        (jacobiPoly ℝ γ δ n).eval t ≤ (3 / 2 : ℝ) * (jacobiPoly ℝ γ δ n).eval 1 := by
  let m₀ : ℝ := max 0 ((δ - γ) / (γ + δ + 3))
  have hm₀_lt : m₀ < 1 := by
    refine max_lt zero_lt_one ?_
    rw [div_lt_one (by linarith)]
    linarith
  let A : ℝ := (γ + δ + 3) / (2 * (γ + 1))
  have hA : 0 < A := div_pos (by linarith) (by linarith)
  let c_int : ℝ := min (1 - m₀) (1 / (2 * A))
  have hc_int : 0 < c_int := lt_min (sub_pos.mpr hm₀_lt) (div_pos one_pos (by positivity))
  refine ⟨c_int, hc_int, fun n hn t ht ↦ ?_⟩
  have hP1 : 0 < (jacobiPoly ℝ γ δ n).eval 1 := eval_one_jacobiPoly_pos hγ δ n
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · constructor <;> linarith
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2_ge : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hm₀_le_t : m₀ ≤ t := by
      have hdiv_le : c_int / (n : ℝ) ^ 2 ≤ c_int := div_le_self hc_int.le hn2_ge
      have hle_c : c_int ≤ 1 - m₀ := min_le_left _ _
      linarith [ht.1]
    have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ (jacobiPoly ℝ γ δ n).eval x)
      (fun x : ℝ ↦ (jacobiPoly ℝ γ δ n).derivative.eval x) ht1
      (jacobiPoly ℝ γ δ n).continuous.continuousOn
      (fun x _ ↦ (jacobiPoly ℝ γ δ n).hasDerivAt x)
    obtain ⟨ξ, hξ, hslope⟩ := hmvt
    have hξ_mem : ξ ∈ Set.Icc m₀ 1 := ⟨hm₀_le_t.trans hξ.1.le, hξ.2.le⟩
    have hderiv_bd : |(jacobiPoly ℝ γ δ n).derivative.eval ξ| ≤
        A * (n : ℝ) ^ 2 * (jacobiPoly ℝ γ δ n).eval 1 := by
      refine (abs_eval_derivative_jacobiPoly_le_eval_one hγ hδ hn hξ_mem).trans ?_
      rw [eval_one_derivative_jacobiPoly hγ δ n]
      have hlin : (n : ℝ) + γ + δ + 1 ≤ (γ + δ + 3) * (n : ℝ) := by
        have hpos_coeff : 0 < γ + δ + 2 := by linarith
        nlinarith
      have hmul1 : (n : ℝ) * ((n : ℝ) + γ + δ + 1) ≤ (γ + δ + 3) * (n : ℝ) ^ 2 := by
        calc (n : ℝ) * ((n : ℝ) + γ + δ + 1)
            ≤ (n : ℝ) * ((γ + δ + 3) * (n : ℝ)) := mul_le_mul_of_nonneg_left hlin (by positivity)
          _ = (γ + δ + 3) * (n : ℝ) ^ 2 := by ring
      have hdiv : (n : ℝ) * ((n : ℝ) + γ + δ + 1) / (2 * (γ + 1)) ≤ A * (n : ℝ) ^ 2 := by
        rw [show A * (n : ℝ) ^ 2 = (γ + δ + 3) * (n : ℝ) ^ 2 / (2 * (γ + 1)) by dsimp [A]; ring]
        exact div_le_div_of_nonneg_right hmul1 (by linarith)
      exact mul_le_mul_of_nonneg_right hdiv hP1.le
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have h1t_le : 1 - t ≤ (1 / (2 * A)) / (n : ℝ) ^ 2 := by
      have hc_le : c_int ≤ 1 / (2 * A) := min_le_right _ _
      have hdiv : c_int / (n : ℝ) ^ 2 ≤ (1 / (2 * A)) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hc_le hn2_pos.le
      linarith [ht.1]
    have hdiff_eq : (jacobiPoly ℝ γ δ n).eval 1 - (jacobiPoly ℝ γ δ n).eval t =
        (jacobiPoly ℝ γ δ n).derivative.eval ξ * (1 - t) := by
      have h1t_ne : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
      field_simp [h1t_ne] at hslope
      linarith
    have hdiff_abs : |(jacobiPoly ℝ γ δ n).eval 1 - (jacobiPoly ℝ γ δ n).eval t| ≤
        (1 / 2 : ℝ) * (jacobiPoly ℝ γ δ n).eval 1 := by
      rw [hdiff_eq, abs_mul, abs_of_nonneg h1t_nonneg]
      calc |(jacobiPoly ℝ γ δ n).derivative.eval ξ| * (1 - t)
          ≤ (A * (n : ℝ) ^ 2 * (jacobiPoly ℝ γ δ n).eval 1) * ((1 / (2 * A)) / (n : ℝ) ^ 2) :=
            mul_le_mul hderiv_bd h1t_le h1t_nonneg (by positivity)
        _ = (1 / 2 : ℝ) * (jacobiPoly ℝ γ δ n).eval 1 := by
            field_simp [hA.ne', hn2_pos.ne']
    rw [abs_sub_le_iff] at hdiff_abs
    exact ⟨by linarith, by linarith⟩

/-- Uniform near-one two-sided `n ^ (γ + 1 / 2)` bounds for `orthonormalJacobiPoly γ δ n`
(`-1 < γ`, `-1 < δ`). -/
theorem exists_pos_orthonormalJacobiPoly_near_one_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c_int > 0, ∃ c > 0, ∃ C > 0, ∀ n : ℕ, n ≥ 1 →
      ∀ t ∈ Set.Icc (1 - c_int / (n : ℝ) ^ 2) 1,
        c * (n : ℝ) ^ (γ + 1 / 2) ≤ |(orthonormalJacobiPoly γ δ n).eval t| ∧
          |(orthonormalJacobiPoly γ δ n).eval t| ≤ C * (n : ℝ) ^ (γ + 1 / 2) := by
  obtain ⟨c_int, hc_int, hnear⟩ := exists_pos_jacobiPoly_near_one_bounds hγ hδ
  obtain ⟨c₀, hc₀, C₀, hC₀, hend⟩ := exists_pos_orthonormalJacobiPoly_eval_one_bounds hγ hδ
  refine ⟨c_int, hc_int, c₀ / 2, by positivity, 3 / 2 * C₀, by positivity, fun n hn t ht ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hnear n hn t ht
  obtain ⟨he_lo, he_hi⟩ := hend n hn
  have hinv : 0 < (Real.sqrt (jacobiNormSq γ δ n))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (jacobiNormSq_pos hγ hδ n))
  have hp1 : 0 < (orthonormalJacobiPoly γ δ n).eval 1 := by
    rw [orthonormalJacobiPoly_def, eval_mul, eval_C]
    exact mul_pos hinv (eval_one_jacobiPoly_pos hγ δ n)
  have hpt_eq : (orthonormalJacobiPoly γ δ n).eval t =
      (Real.sqrt (jacobiNormSq γ δ n))⁻¹ * (jacobiPoly ℝ γ δ n).eval t := by
    rw [orthonormalJacobiPoly_def, eval_mul, eval_C]
  have hp1_eq : (orthonormalJacobiPoly γ δ n).eval 1 =
      (Real.sqrt (jacobiNormSq γ δ n))⁻¹ * (jacobiPoly ℝ γ δ n).eval 1 := by
    rw [orthonormalJacobiPoly_def, eval_mul, eval_C]
  have hpt_lo : (1 / 2 : ℝ) * (orthonormalJacobiPoly γ δ n).eval 1 ≤
      (orthonormalJacobiPoly γ δ n).eval t := by
    rw [hpt_eq, hp1_eq]
    nlinarith [mul_le_mul_of_nonneg_left hlo hinv.le]
  have hpt_hi : (orthonormalJacobiPoly γ δ n).eval t ≤
      (3 / 2 : ℝ) * (orthonormalJacobiPoly γ δ n).eval 1 := by
    rw [hpt_eq, hp1_eq]
    nlinarith [mul_le_mul_of_nonneg_left hhi hinv.le]
  have hpt_pos : 0 < (orthonormalJacobiPoly γ δ n).eval t := lt_of_lt_of_le (by positivity) hpt_lo
  rw [abs_of_pos hpt_pos]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Uniform near-`-1` two-sided `n ^ (δ + 1 / 2)` bounds for `orthonormalJacobiPoly γ δ n`
(`-1 < γ`, `-1 < δ`). -/
theorem exists_pos_orthonormalJacobiPoly_near_neg_one_bounds {γ δ : ℝ} (hγ : -1 < γ)
    (hδ : -1 < δ) :
    ∃ c_int > 0, ∃ c > 0, ∃ C > 0, ∀ n : ℕ, n ≥ 1 →
      ∀ t ∈ Set.Icc (-1) (-1 + c_int / (n : ℝ) ^ 2),
        c * (n : ℝ) ^ (δ + 1 / 2) ≤ |(orthonormalJacobiPoly γ δ n).eval t| ∧
          |(orthonormalJacobiPoly γ δ n).eval t| ≤ C * (n : ℝ) ^ (δ + 1 / 2) := by
  obtain ⟨c_int, hc_int, c, hc, C, hC, hbd⟩ :=
    exists_pos_orthonormalJacobiPoly_near_one_bounds hδ hγ
  refine ⟨c_int, hc_int, c, hc, C, hC, fun n hn t ht ↦ ?_⟩
  have hmem : -t ∈ Set.Icc (1 - c_int / (n : ℝ) ^ 2) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have heq : |(orthonormalJacobiPoly γ δ n).eval t| =
      |(orthonormalJacobiPoly δ γ n).eval (-t)| := by
    have h := orthonormalJacobiPoly_eval_neg hγ hδ n (-t)
    rw [neg_neg] at h
    rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [heq]
  exact hbd n hn (-t) hmem

/-- Boundary zero gap near `+1`: for `-1 < γ` and `-1 < δ`, there exists `c > 0` such that
`c / n ^ 2 ≤ 1 - jacobiZero γ δ n k` for every `n ≥ 1` and `k : Fin n`. -/
theorem exists_pos_one_sub_jacobiLargestZero_ge {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∀ n : ℕ, n ≥ 1 → ∀ k : Fin n, c / (n : ℝ) ^ 2 ≤ 1 - jacobiZero γ δ n k := by
  obtain ⟨c_int, hc_int, hnear⟩ := exists_pos_jacobiPoly_near_one_bounds hγ hδ
  refine ⟨c_int, hc_int, fun n hn k ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hx_lt1 : jacobiZero γ δ n k < 1 := (jacobiZero_mem_Ioo hγ hδ n k).2
  have hmem : jacobiZero γ δ n k ∈ Set.Icc (1 - c_int / (n : ℝ) ^ 2) 1 :=
    ⟨by linarith, hx_lt1.le⟩
  have hpos := (hnear n hn (jacobiZero γ δ n k) hmem).1
  rw [eval_jacobiZero hγ hδ n k] at hpos
  linarith [eval_one_jacobiPoly_pos hγ δ n]

/-- Boundary zero gap near `-1`: for `-1 < γ` and `-1 < δ`, there exists `c > 0` such that
`c / n ^ 2 ≤ 1 + jacobiZero γ δ n k` for every `n ≥ 1` and `k : Fin n`. -/
theorem exists_pos_one_add_jacobiSmallestZero_ge {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∀ n : ℕ, n ≥ 1 → ∀ k : Fin n, c / (n : ℝ) ^ 2 ≤ 1 + jacobiZero γ δ n k := by
  obtain ⟨c, hc, hbd⟩ := exists_pos_one_sub_jacobiLargestZero_ge hδ hγ
  refine ⟨c, hc, fun n hn k ↦ ?_⟩
  rw [jacobiZero_eq_neg_jacobiZero_rev hγ hδ n k, ← sub_eq_add_neg]
  exact hbd n hn k.rev

end SoninEnergyAndNearEndpointBounds

section Witnesses

/-- Concrete Sonin energy witness at `γ = 1, δ = 1, n = 1, x = 0`:
`soninJacobiEnergy 1 1 1 0 = 1` and
`|(jacobiPoly ℝ 1 1 1).eval 0| ≤ (jacobiPoly ℝ 1 1 1).eval 1`. -/
theorem soninJacobiEnergy_one_one_one_zero :
    soninJacobiEnergy 1 1 1 0 = 1 ∧
      |(jacobiPoly ℝ 1 1 1).eval 0| ≤ (jacobiPoly ℝ 1 1 1).eval 1 := by
  refine ⟨?_, ?_⟩
  · simp [soninJacobiEnergy_def, jacobiPoly_one]
    norm_num
  · exact abs_eval_jacobiPoly_le_eval_one_of_pos (by norm_num) (by norm_num) le_rfl
      ⟨by norm_num, by norm_num⟩

/-- Concrete Legendre Nevai identity witness at `n = 1`, `k = 0`. -/
theorem inv_orthonormalJacobiPoly_pred_jacobiZero_legendre_one :
    (orthonormalJacobiPoly 0 0 0).eval (jacobiZero 0 0 1 0) ≠ 0 ∧
      ((orthonormalJacobiPoly 0 0 0).eval (jacobiZero 0 0 1 0))⁻¹ =
        orthonormalJacobiRecA 0 0 1 * gaussJacobiWeight 0 0 1 0 *
          (orthonormalJacobiPoly 0 0 1).derivative.eval (jacobiZero 0 0 1 0) :=
  inv_orthonormalJacobiPoly_pred_jacobiZero (by norm_num) (by norm_num) le_rfl 0

end Witnesses

end Polynomial
