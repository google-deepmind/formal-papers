module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature

import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exact Gauss–Jacobi Weight Formula, Norm-Squared Asymptotics, and Markov–Stieltjes Inequalities

Establishes the exact derivative-square formula for `gaussJacobiWeight γ δ n k`, its reflection
symmetry `γ ↔ δ`, uniform `Θ(n⁻¹)` bounds for `jacobiNormSq γ δ n`, and the Posse–Markov–Stieltjes
quadrature step-function inequalities for classical Jacobi weights `jacobiWeight γ δ` (`-1 < γ`,
`-1 < δ`).

## Main declarations

* `Polynomial.gaussJacobiWeight_eq_div_derivative_sq`, `Polynomial.gaussJacobiWeight_eq_rev`,
  `Polynomial.exists_pos_jacobiNormSq_bounds`: exact derivative-square formula, reflection
  symmetry, and `Θ(n⁻¹)` squared-norm bounds.
* `Polynomial.sum_gaussJacobiWeight_lt_le_integral`,
  `Polynomial.integral_le_sum_gaussJacobiWeight_le`,
  `Polynomial.gaussJacobiWeight_le_integral_Icc`: Posse–Markov–Stieltjes quadrature inequalities.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., Amer. Math. Soc., 1975.
* P. Nevai, *Orthogonal Polynomials*, Mem. Amer. Math. Soc. **18** (1979), no. 213.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Real
open scoped Nat Topology

namespace Polynomial

section ExactFormulasAndSymmetry

private lemma eval_orthonormalJacobiPoly_pred_eq_deriv_ratio {γ δ : ℝ} (hγ : -1 < γ)
    (hδ : -1 < δ) {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    (orthonormalJacobiPoly γ δ (n - 1)).eval (jacobiZero γ δ n k) =
      ((1 - jacobiZero γ δ n k ^ 2) *
          (orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) /
        (orthonormalJacobiRecA γ δ n * (2 * (n : ℝ) + γ + δ + 1)) := by
  let p := orthonormalJacobiPoly γ δ
  let x := jacobiZero γ δ n k
  have hpx : (p n).eval x = 0 := by
    simp [p, orthonormalJacobiPoly_def, x, eval_jacobiZero hγ hδ n k]
  have hrec := congrArg (eval x) (one_sub_X_sq_mul_derivative_orthonormalJacobiPoly hγ hδ n)
  have htail1 : (if n = 0 then (0 : ℝ[X]) else
      C (orthonormalJacobiDerivC γ δ n) * p (n - 1)) =
      C (orthonormalJacobiDerivC γ δ n) * p (n - 1) := by
    simp [show n ≠ 0 by omega]
  rw [htail1] at hrec
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C] at hrec
  rw [hpx, mul_zero, add_zero] at hrec
  have hX := congrArg (eval x) (X_mul_orthonormalJacobiPoly hγ hδ n)
  have htail2 : (if n = 0 then (0 : ℝ[X]) else
      C (orthonormalJacobiRecA γ δ n) * p (n - 1)) =
      C (orthonormalJacobiRecA γ δ n) * p (n - 1) := by
    simp [show n ≠ 0 by omega]
  rw [htail2] at hX
  simp only [eval_add, eval_mul, eval_X, eval_C] at hX
  change x * (p n).eval x =
      orthonormalJacobiRecA γ δ (n + 1) * (p (n + 1)).eval x +
        orthonormalJacobiRecB γ δ n * (p n).eval x +
        orthonormalJacobiRecA γ δ n * (p (n - 1)).eval x at hX
  rw [hpx, mul_zero, mul_zero, add_zero] at hX
  have hAp1 : orthonormalJacobiRecA γ δ (n + 1) * (p (n + 1)).eval x =
      -(orthonormalJacobiRecA γ δ n * (p (n - 1)).eval x) := by
    linarith
  have hA_val : orthonormalJacobiDerivA γ δ n = -(n : ℝ) * orthonormalJacobiRecA γ δ (n + 1) :=
    orthonormalJacobiDerivA_def γ δ n
  have hC_val : orthonormalJacobiDerivC γ δ n =
      ((n : ℝ) + γ + δ + 1) * orthonormalJacobiRecA γ δ n :=
    orthonormalJacobiDerivC_def γ δ n
  have hcomb : (1 - x ^ 2) * (p n).derivative.eval x =
      (2 * (n : ℝ) + γ + δ + 1) * orthonormalJacobiRecA γ δ n * (p (n - 1)).eval x := by
    change (1 - x ^ 2) * (p n).derivative.eval x =
        orthonormalJacobiDerivA γ δ n * (p (n + 1)).eval x +
          orthonormalJacobiDerivC γ δ n * (p (n - 1)).eval x at hrec
    rw [hrec, hA_val, hC_val]
    calc -(n : ℝ) * orthonormalJacobiRecA γ δ (n + 1) * (p (n + 1)).eval x +
          ((n : ℝ) + γ + δ + 1) * orthonormalJacobiRecA γ δ n * (p (n - 1)).eval x
        = -(n : ℝ) * (orthonormalJacobiRecA γ δ (n + 1) * (p (n + 1)).eval x) +
            ((n : ℝ) + γ + δ + 1) * orthonormalJacobiRecA γ δ n * (p (n - 1)).eval x := by ring
      _ = -(n : ℝ) * -(orthonormalJacobiRecA γ δ n * (p (n - 1)).eval x) +
            ((n : ℝ) + γ + δ + 1) * orthonormalJacobiRecA γ δ n * (p (n - 1)).eval x := by
          rw [hAp1]
      _ = (2 * (n : ℝ) + γ + δ + 1) * orthonormalJacobiRecA γ δ n * (p (n - 1)).eval x := by ring
  have ha_ne : orthonormalJacobiRecA γ δ n ≠ 0 := (orthonormalJacobiRecA_pos hγ hδ hn).ne'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n_ne : 2 * (n : ℝ) + γ + δ + 1 ≠ 0 := by linarith
  have hden : orthonormalJacobiRecA γ δ n * (2 * (n : ℝ) + γ + δ + 1) ≠ 0 :=
    mul_ne_zero ha_ne h2n_ne
  exact (eq_div_iff hden).mpr (by linear_combination -hcomb)

/-- **Exact Gauss–Jacobi quadrature weight formula** in terms of `(p_n'(x_{n,k}))^2` for `-1 < γ`,
`-1 < δ`, and `1 ≤ n`:
`λ_{n,k} = (2n + γ + δ + 1) / ((1 - x_{n,k}^2) * (p_n'(x_{n,k}))^2)`. -/
theorem gaussJacobiWeight_eq_div_derivative_sq {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    gaussJacobiWeight γ δ n k =
      (2 * (n : ℝ) + γ + δ + 1) /
        ((1 - jacobiZero γ δ n k ^ 2) *
          ((orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) ^ 2) := by
  obtain ⟨hne, hnev⟩ := inv_orthonormalJacobiPoly_pred_jacobiZero hγ hδ hn k
  have hpred := eval_orthonormalJacobiPoly_pred_eq_deriv_ratio hγ hδ hn k
  have ha_ne : orthonormalJacobiRecA γ δ n ≠ 0 := (orthonormalJacobiRecA_pos hγ hδ hn).ne'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n_ne : 2 * (n : ℝ) + γ + δ + 1 ≠ 0 := by linarith
  have hx_mem := jacobiZero_mem_Ioo hγ hδ n k
  have h1mx2_ne : 1 - jacobiZero γ δ n k ^ 2 ≠ 0 := by nlinarith [hx_mem.1, hx_mem.2]
  have hp'_ne : (orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_div] at hpred
    exact hne hpred
  have hmul : (orthonormalJacobiPoly γ δ (n - 1)).eval (jacobiZero γ δ n k) *
      (orthonormalJacobiRecA γ δ n * gaussJacobiWeight γ δ n k *
        (orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) = 1 := by
    rw [← hnev, mul_inv_cancel₀ hne]
  rw [hpred] at hmul
  have hden : (1 - jacobiZero γ δ n k ^ 2) *
      ((orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) ^ 2 ≠ 0 :=
    mul_ne_zero h1mx2_ne (pow_ne_zero 2 hp'_ne)
  apply (eq_div_iff hden).mpr
  have hmul' := congrArg (· * (orthonormalJacobiRecA γ δ n * (2 * (n : ℝ) + γ + δ + 1))) hmul
  have hcancel : orthonormalJacobiRecA γ δ n * (2 * (n : ℝ) + γ + δ + 1) ≠ 0 :=
    mul_ne_zero ha_ne h2n_ne
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hcancel] at hmul'
  have ha_cancel :
      (1 - jacobiZero γ δ n k ^ 2) *
          (orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k) *
          (orthonormalJacobiRecA γ δ n * gaussJacobiWeight γ δ n k *
            (orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) =
        orthonormalJacobiRecA γ δ n *
          (gaussJacobiWeight γ δ n k * ((1 - jacobiZero γ δ n k ^ 2) *
            ((orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) ^ 2)) := by
    ring
  rw [ha_cancel, one_mul] at hmul'
  exact mul_left_cancel₀ ha_ne hmul'

private lemma jacobiWeight_neg (γ δ x : ℝ) : jacobiWeight γ δ (-x) = jacobiWeight δ γ x := by
  simp only [jacobiWeight_def, sub_neg_eq_add]
  rw [show (1 : ℝ) + (-x) = 1 - x by ring, mul_comm]

private lemma eval_lagrangeBasis_jacobiZero_neg {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    (n : ℕ) (k : Fin n) (x : ℝ) :
    (Lagrange.basis Finset.univ (jacobiZero γ δ n) k).eval (-x) =
      (Lagrange.basis Finset.univ (jacobiZero δ γ n) k.rev).eval x := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos k)
  let P : ℝ[X] := (Lagrange.basis Finset.univ (jacobiZero γ δ n) k).comp (-X)
  have hinj : Set.InjOn (jacobiZero γ δ n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_jacobiZero hγ hδ n).injective.injOn
  have hinj' : Set.InjOn (jacobiZero δ γ n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_jacobiZero hδ hγ n).injective.injOn
  have hLdeg : (Lagrange.basis Finset.univ (jacobiZero γ δ n) k).degree =
      ((n - 1 : ℕ) : WithBot ℕ) := by
    rw [Lagrange.degree_basis hinj (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hPdeg : P.degree < (#(Finset.univ : Finset (Fin n)) : WithBot ℕ) := by
    have hnd : P.natDegree ≤ n - 1 := by
      dsimp only [P]
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
      exact natDegree_le_of_degree_le hLdeg.le
    have hlt : P.natDegree < n := by omega
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
  have hPeq : P = Lagrange.basis Finset.univ (jacobiZero δ γ n) k.rev := by
    have hinterp := Lagrange.eq_interpolate_of_eval_eq
      (fun i : Fin n ↦ if i = k.rev then (1 : ℝ) else 0) hinj' hPdeg (fun i _ ↦ by
        dsimp only [P]
        have hnode : -jacobiZero δ γ n i = jacobiZero γ δ n i.rev := by
          rw [jacobiZero_eq_neg_jacobiZero_rev hγ hδ n i.rev, Fin.rev_rev]
        rw [eval_comp, eval_neg, eval_X, hnode]
        by_cases hij : i = k.rev
        · subst hij
          simp only [↓reduceIte, Fin.rev_rev]
          exact Lagrange.eval_basis_self hinj (Finset.mem_univ k)
        · have hij' : k ≠ i.rev := fun h ↦ hij (by rw [h, Fin.rev_rev])
          simp only [hij, ↓reduceIte]
          exact Lagrange.eval_basis_of_ne hij' (Finset.mem_univ i.rev))
    rw [hinterp, Lagrange.interpolate_apply, Finset.sum_eq_single k.rev]
    · simp only [↓reduceIte, map_one, one_mul]
    · intro i _ hi
      simp only [hi, ↓reduceIte, map_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k.rev) hk
  rw [← hPeq]
  simp only [P, eval_comp, eval_neg, eval_X]

/-- Reflection symmetry of Gauss–Jacobi quadrature weights under `γ ↔ δ`:
`gaussJacobiWeight γ δ n k = gaussJacobiWeight δ γ n k.rev`. -/
theorem gaussJacobiWeight_eq_rev {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    (n : ℕ) (k : Fin n) :
    gaussJacobiWeight γ δ n k = gaussJacobiWeight δ γ n k.rev := by
  rw [gaussJacobiWeight_def, gaussJacobiWeight_def]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun x ↦ jacobiWeight γ δ x *
      (Lagrange.basis Finset.univ (jacobiZero γ δ n) k).eval x)
    (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg] at hneg
  rw [← hneg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [jacobiWeight_neg, eval_lagrangeBasis_jacobiZero_neg hγ hδ n k x]

private lemma shiftedGammaRatio_nat_bounds_any {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c > 0, ∃ C > 0, ∀ m : ℕ,
      c * ((m : ℝ) + 1) ^ (a - b) ≤ Real.shiftedGammaRatio a b m ∧
        Real.shiftedGammaRatio a b m ≤ C * ((m : ℝ) + 1) ^ (a - b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c₀, hc₀, hlo⟩ := Real.exists_mul_rpow_le_shiftedGammaRatio_nat ha hab
    obtain ⟨C₀, hC₀, hhi_r⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow ha hab
    refine ⟨C₀⁻¹, inv_pos.mpr hC₀, c₀⁻¹, inv_pos.mpr hc₀, fun m ↦ ?_⟩
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hr_pos : 0 < Real.shiftedGammaRatio b a m :=
      Real.shiftedGammaRatio_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hlo' : c₀ * ((m : ℝ) + 1) ^ (b - a) ≤ Real.shiftedGammaRatio b a m := hlo m
    have hhi' : Real.shiftedGammaRatio b a m ≤ C₀ * ((m : ℝ) + 1) ^ (b - a) :=
      hhi_r m (Nat.cast_nonneg m)
    have hneg_pow : ((m : ℝ) + 1) ^ (a - b) = (((m : ℝ) + 1) ^ (b - a))⁻¹ := by
      rw [← Real.rpow_neg hm1.le]; congr 1; ring
    rw [Real.shiftedGammaRatio_swap b a m, hneg_pow]
    constructor
    · rw [mul_comm C₀⁻¹, ← mul_inv_rev]
      exact inv_anti₀ hr_pos hhi'
    · rw [mul_comm c₀⁻¹, ← mul_inv_rev]
      exact inv_anti₀ (mul_pos hc₀ (Real.rpow_pos_of_pos hm1 _)) hlo'
  · refine ⟨1, one_pos, 1, one_pos, fun m ↦ ?_⟩
    have hm1 : 0 < a + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Real.shiftedGammaRatio_self hm1, sub_self, Real.rpow_zero, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨c₀, hc₀, hlo⟩ := Real.exists_mul_rpow_le_shiftedGammaRatio_nat hb hba
    obtain ⟨C₀, hC₀, hhi_r⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow hb hba
    exact ⟨c₀, hc₀, C₀, hC₀, fun m ↦ ⟨hlo m, hhi_r m (Nat.cast_nonneg m)⟩⟩

/-- Uniform `Θ(n⁻¹)` two-sided bounds for `jacobiNormSq γ δ n` (`-1 < γ`, `-1 < δ`, `n ≥ 1`). -/
theorem exists_pos_jacobiNormSq_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      c / (n : ℝ) ≤ jacobiNormSq γ δ n ∧ jacobiNormSq γ δ n ≤ C / (n : ℝ) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hbd1⟩ :=
    shiftedGammaRatio_nat_bounds_any (a := γ + 2) (b := 2) (by linarith) zero_lt_two
  obtain ⟨c₂, hc₂, C₂, hC₂, hbd2⟩ :=
    shiftedGammaRatio_nat_bounds_any (a := δ + 2) (b := γ + δ + 2) (by linarith) (by linarith)
  let K : ℝ := 2 ^ (γ + δ + 1)
  have hK : 0 < K := Real.rpow_pos_of_pos two_pos _
  let D_hi : ℝ := 2 + |γ + δ + 1|
  have hD_hi : 0 < D_hi := by positivity
  let c : ℝ := K * (c₁ * c₂) / D_hi
  let C : ℝ := K * (C₁ * C₂)
  refine ⟨c, by positivity, C, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hden_pos : 0 < 2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1 := by
    rw [hm1_eq]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hden_lo : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1 := by
    rw [hm1_eq]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hden_hi : 2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1 ≤ D_hi * ((m + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have habs : γ + δ + 1 ≤ |γ + δ + 1| * ((m + 1 : ℕ) : ℝ) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
    dsimp only [D_hi]
    linarith
  have heq : jacobiNormSq γ δ (m + 1) =
      (K / (2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1)) *
        (Real.shiftedGammaRatio (γ + 2) 2 m *
          Real.shiftedGammaRatio (δ + 2) (γ + δ + 2) m) := by
    rw [jacobiNormSq_eq hγ hδ (m + 1) (Or.inl (Nat.succ_ne_zero m)),
      Real.shiftedGammaRatio_def, Real.shiftedGammaRatio_def]
    have h1 : (2 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have h2 : (γ + 2) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) + γ + 1 := by push_cast; ring
    have h3 : (δ + 2) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) + δ + 1 := by push_cast; ring
    have h4 : (γ + δ + 2) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) + γ + δ + 1 := by push_cast; ring
    have hgam_fac : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) = (((m + 1)! : ℕ) : ℝ) := by
      rw [← Real.Gamma_nat_eq_factorial]
    rw [h1, h2, h3, h4, hgam_fac]
    have hG1 : Real.Gamma (((m + 1 : ℕ) : ℝ) + γ + δ + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by rw [hm1_eq]; linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have hfac_ne : (((m + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    dsimp only [K]
    field_simp [hden_pos.ne', hG1, hfac_ne]
  have hr1_pos : 0 < Real.shiftedGammaRatio (γ + 2) 2 m :=
    Real.shiftedGammaRatio_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hr2_pos : 0 < Real.shiftedGammaRatio (δ + 2) (γ + δ + 2) m :=
    Real.shiftedGammaRatio_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
  obtain ⟨h1_lo, h1_hi⟩ := hbd1 m
  obtain ⟨h2_lo, h2_hi⟩ := hbd2 m
  have h1_lo' : c₁ * ((m : ℝ) + 1) ^ γ ≤ Real.shiftedGammaRatio (γ + 2) 2 m := by
    simpa [show γ + 2 - 2 = γ by ring] using h1_lo
  have h1_hi' : Real.shiftedGammaRatio (γ + 2) 2 m ≤ C₁ * ((m : ℝ) + 1) ^ γ := by
    simpa [show γ + 2 - 2 = γ by ring] using h1_hi
  have h2_lo' : c₂ * ((m : ℝ) + 1) ^ (-γ) ≤ Real.shiftedGammaRatio (δ + 2) (γ + δ + 2) m := by
    simpa [show δ + 2 - (γ + δ + 2) = -γ by ring] using h2_lo
  have h2_hi' : Real.shiftedGammaRatio (δ + 2) (γ + δ + 2) m ≤ C₂ * ((m : ℝ) + 1) ^ (-γ) := by
    simpa [show δ + 2 - (γ + δ + 2) = -γ by ring] using h2_hi
  have hrpow_mul : ((m : ℝ) + 1) ^ γ * ((m : ℝ) + 1) ^ (-γ) = 1 := by
    rw [← Real.rpow_add hm1_pos, add_neg_cancel, Real.rpow_zero]
  have hprod_lo : c₁ * c₂ ≤
      Real.shiftedGammaRatio (γ + 2) 2 m * Real.shiftedGammaRatio (δ + 2) (γ + δ + 2) m := by
    calc c₁ * c₂ = (c₁ * ((m : ℝ) + 1) ^ γ) * (c₂ * ((m : ℝ) + 1) ^ (-γ)) := by
          rw [mul_mul_mul_comm, hrpow_mul, mul_one]
      _ ≤ Real.shiftedGammaRatio (γ + 2) 2 m *
            Real.shiftedGammaRatio (δ + 2) (γ + δ + 2) m := by
          gcongr
  have hprod_hi :
      Real.shiftedGammaRatio (γ + 2) 2 m * Real.shiftedGammaRatio (δ + 2) (γ + δ + 2) m ≤
        C₁ * C₂ := by
    calc Real.shiftedGammaRatio (γ + 2) 2 m * Real.shiftedGammaRatio (δ + 2) (γ + δ + 2) m
        ≤ (C₁ * ((m : ℝ) + 1) ^ γ) * (C₂ * ((m : ℝ) + 1) ^ (-γ)) := by
          gcongr
      _ = C₁ * C₂ := by rw [mul_mul_mul_comm, hrpow_mul, mul_one]
  rw [heq]
  constructor
  · calc c / ((m + 1 : ℕ) : ℝ)
        = (K / (D_hi * ((m + 1 : ℕ) : ℝ))) * (c₁ * c₂) := by
          dsimp only [c]; rw [div_div, mul_comm D_hi]; ring
      _ ≤ (K / (2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1)) *
            (Real.shiftedGammaRatio (γ + 2) 2 m *
              Real.shiftedGammaRatio (δ + 2) (γ + δ + 2) m) := by gcongr
  · calc (K / (2 * ((m + 1 : ℕ) : ℝ) + γ + δ + 1)) *
            (Real.shiftedGammaRatio (γ + 2) 2 m *
              Real.shiftedGammaRatio (δ + 2) (γ + δ + 2) m)
        ≤ (K / ((m + 1 : ℕ) : ℝ)) * (C₁ * C₂) := by
          gcongr
      _ = C / ((m + 1 : ℕ) : ℝ) := by dsimp only [C]; ring

end ExactFormulasAndSymmetry

section MarkovStieltjesAndUpperBound

private lemma X_sub_C_sq_dvd_eval {P : ℝ[X]} {a : ℝ} (hdvd : (X - C a) ^ 2 ∣ P) :
    P.eval a = 0 ∧ P.derivative.eval a = 0 := by
  rcases hdvd with ⟨Q, rfl⟩
  refine ⟨by simp, ?_⟩
  rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero]
  simp

private lemma prod_X_sub_C_dvd_of_eval_eq_zero {P : ℝ[X]} {S : Finset ℝ}
    (hS : ∀ r ∈ S, P.eval r = 0) : (∏ r ∈ S, (X - C r)) ∣ P := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ r ∈ s, P.eval r = 0 := fun r hr ↦ hS r (mem_insert_of_mem hr)
    obtain ⟨Q, hQ⟩ := ih hs
    rw [Finset.prod_insert ha, hQ]
    have ha0 : P.eval a = 0 := hS a (mem_insert_self a s)
    rw [hQ, eval_mul, eval_prod] at ha0
    have hprod_ne : (∏ r ∈ s, (X - C r).eval a) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r hr
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (fun h ↦ ha (h ▸ hr))
    have hQa : Q.eval a = 0 := (mul_eq_zero.mp ha0).resolve_left hprod_ne
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hQa
    exact ⟨R, by rw [hR]; ring⟩

private lemma prod_sub_pos_iff {S : Finset ℝ} {t : ℝ} (ht : t ∉ S) :
    (0 < ∏ r ∈ S, (t - r) ↔ Even (S.filter (fun r ↦ t < r)).card) ∧
    (∏ r ∈ S, (t - r) < 0 ↔ Odd (S.filter (fun r ↦ t < r)).card) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hts : t ∉ s := fun h ↦ ht (mem_insert_of_mem h)
    have hta : t ≠ a := fun h ↦ ht (h ▸ mem_insert_self a s)
    obtain ⟨ih1, ih2⟩ := ih hts
    rw [Finset.prod_insert ha, Finset.filter_insert]
    by_cases hlt : t < a
    · have hnot : a ∉ s.filter (fun r ↦ t < r) := fun h ↦ ha (Finset.mem_filter.mp h).1
      simp only [hlt, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hnot, Nat.even_add_one, Nat.odd_add_one,
        Nat.not_even_iff_odd, Nat.not_odd_iff_even]
      have hneg : t - a < 0 := sub_neg.mpr hlt
      constructor
      · rw [mul_pos_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ absurd h1 hneg.not_gt) (fun ⟨_, h2⟩ ↦ ih2.mp h2),
          fun h ↦ Or.inr ⟨hneg, ih2.mpr h⟩⟩
      · rw [mul_neg_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ absurd h1 hneg.not_gt) (fun ⟨_, h2⟩ ↦ ih1.mp h2),
          fun h ↦ Or.inr ⟨hneg, ih1.mpr h⟩⟩
    · have hgt : a < t := lt_of_le_of_ne (not_lt.mp hlt) hta.symm
      simp only [hlt, ↓reduceIte]
      have hpos : 0 < t - a := sub_pos.mpr hgt
      constructor
      · rw [mul_pos_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ ih1.mp h2)
            (fun ⟨h1, _⟩ ↦ absurd h1 (not_lt_of_gt hpos)),
          fun h ↦ Or.inl ⟨hpos, ih1.mpr h⟩⟩
      · rw [mul_neg_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ ih2.mp h2)
            (fun ⟨h1, _⟩ ↦ absurd h1 (not_lt_of_gt hpos)),
          fun h ↦ Or.inl ⟨hpos, ih2.mpr h⟩⟩

private lemma exists_hermite_step_lower_poly {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (hk : 1 ≤ k.val) :
    ∃ R : ℝ[X], R.natDegree ≤ 2 * n - 2 ∧
      (∀ m : Fin n, R.eval (jacobiZero γ δ n m) = if m < k then 1 else 0) ∧
      (∀ t ∈ Icc (-1 : ℝ) (jacobiZero γ δ n k), R.eval t ≤ 1) ∧
      (∀ t ∈ Icc (jacobiZero γ δ n k) 1, R.eval t ≤ 0) := by
  let x : Fin n → ℝ := jacobiZero γ δ n
  have hx_strict : StrictMono x := strictMono_jacobiZero hγ hδ n
  have hx_inj : Function.Injective x := hx_strict.injective
  let M : Fin n → ℝ[X] := fun j ↦
    (X - C (x k)) * ∏ i ∈ (Finset.univ.erase j).erase k, (X - C (x i)) ^ 2
  have hM_ne : ∀ j : Fin n, j ≠ k → (M j).eval (x j) ≠ 0 := fun j hj ↦ by
    dsimp only [M]
    rw [eval_mul, eval_sub, eval_X, eval_C, eval_prod]
    refine mul_ne_zero (sub_ne_zero.mpr (hx_inj.ne hj)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero 2 (sub_ne_zero.mpr (hx_inj.ne hij.symm))
  let A : Fin n → ℝ[X] := fun j ↦ C ((M j).eval (x j))⁻¹ * M j
  let H : Fin n → ℝ[X] := fun j ↦ A j * (1 - C ((A j).derivative.eval (x j)) * (X - C (x j)))
  have hM_deg : ∀ j : Fin n, j ≠ k → (M j).natDegree ≤ 2 * n - 3 := fun j hj ↦ by
    have hcard : ((Finset.univ.erase j).erase k).card = n - 2 := by
      have hk_in : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ k⟩
      rw [Finset.card_erase_of_mem hk_in, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hprod_deg : (∏ i ∈ (Finset.univ.erase j).erase k, (X - C (x i)) ^ 2).natDegree ≤
        2 * (n - 2) := by
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum (f := fun i ↦ ((X - C (x i)) ^ 2).natDegree)
        (g := fun _ ↦ 2) fun i _ ↦ ?_).trans_eq ?_
      · have h := natDegree_pow_le (p := X - C (x i)) (n := 2)
        have hlin : (X - C (x i)).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
        omega
      · rw [Finset.sum_const, smul_eq_mul, hcard]; ring
    have h1_deg : (X - C (x k)).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    dsimp only [M]
    exact natDegree_mul_le.trans (by omega)
  have hH_deg : ∀ j : Fin n, j ≠ k → (H j).natDegree ≤ 2 * n - 2 := fun j hj ↦ by
    have hA_deg : (A j).natDegree ≤ 2 * n - 3 := (natDegree_C_mul_le _ _).trans (hM_deg j hj)
    have hlin_deg : (1 - C ((A j).derivative.eval (x j)) * (X - C (x j))).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
    dsimp only [H]
    exact natDegree_mul_le.trans (by omega)
  have hA_self : ∀ j : Fin n, j ≠ k → (A j).eval (x j) = 1 := fun j hj ↦ by
    dsimp only [A]
    rw [eval_mul, eval_C, inv_mul_cancel₀ (hM_ne j hj)]
  have hA_zero : ∀ j m : Fin n, j ≠ k → m ≠ j →
      (A j).eval (x m) = 0 ∧ (m ≠ k → (A j).derivative.eval (x m) = 0) := fun j m hj hmj ↦ by
    by_cases hmk : m = k
    · subst hmk
      have hMk : (M j).eval (x m) = 0 := by dsimp only [M]; simp
      exact ⟨by dsimp only [A]; rw [eval_mul, eval_C, hMk, mul_zero], fun h ↦ absurd rfl h⟩
    · have hm_mem : m ∈ (Finset.univ.erase j).erase k :=
        Finset.mem_erase.mpr ⟨hmk, Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩⟩
      have hdvd : (X - C (x m)) ^ 2 ∣ A j := by
        have hdvd_prod : (X - C (x m)) ^ 2 ∣
            ∏ i ∈ (Finset.univ.erase j).erase k, (X - C (x i)) ^ 2 :=
          Finset.dvd_prod_of_mem _ hm_mem
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd_prod _) _
      obtain ⟨h0, h1⟩ := X_sub_C_sq_dvd_eval hdvd
      exact ⟨h0, fun _ ↦ h1⟩
  have hH_eval : ∀ j m : Fin n, j ≠ k →
      (H j).eval (x m) = if m = j then 1 else 0 := fun j m hj ↦ by
    by_cases hmj : m = j
    · subst hmj
      dsimp only [H]
      simp only [↓reduceIte, eval_mul, hA_self m hj, one_mul, eval_sub, eval_one, eval_C, eval_X,
        sub_self, mul_zero, sub_zero]
    · simp only [hmj, ↓reduceIte]
      dsimp only [H]
      rw [eval_mul, (hA_zero j m hj hmj).1, zero_mul]
  have hH_deriv : ∀ j m : Fin n, j ≠ k → m ≠ k →
      (H j).derivative.eval (x m) = 0 := fun j m hj hmk ↦ by
    dsimp only [H]
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    by_cases hmj : m = j
    · subst hmj
      have hd : (1 - C ((A m).derivative.eval (x m)) * (X - C (x m))).derivative.eval (x m) =
          -((A m).derivative.eval (x m)) := by
        rw [derivative_sub, derivative_one, derivative_mul, derivative_C, zero_mul, zero_add,
          derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, zero_sub, eval_neg, eval_C]
      rw [hd, hA_self m hj]
      simp [mul_comm]
    · obtain ⟨ha0, had0⟩ := hA_zero j m hj hmj
      rw [ha0, had0 hmk, zero_mul, zero_mul, add_zero]
  let J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j < k)
  let R : ℝ[X] := ∑ j ∈ J, H j
  have hR_deg : R.natDegree ≤ 2 * n - 2 := by
    refine natDegree_sum_le_of_forall_le J H fun j hj ↦ ?_
    have hjk : j ≠ k := ((Finset.mem_filter.mp hj).2).ne
    exact hH_deg j hjk
  have hR_eval : ∀ m : Fin n, R.eval (x m) = if m < k then 1 else 0 := fun m ↦ by
    dsimp only [R]
    rw [eval_finsetSum]
    have hsum : ∑ j ∈ J, (H j).eval (x m) = ∑ j ∈ J, (if m = j then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j hj ↦ hH_eval j m ((Finset.mem_filter.mp hj).2).ne
    rw [hsum]
    by_cases hmk : m < k
    · have hmJ : m ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk⟩
      simp only [hmk, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [hjm.symm]
      · intro h; exact absurd hmJ h
    · simp only [hmk, ↓reduceIte]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hjk : j < k := (Finset.mem_filter.mp hj).2
        have hmj : m ≠ j := fun h ↦ hmk (h ▸ hjk)
        simp [hmj]
  have hR_deriv : ∀ m : Fin n, m ≠ k → R.derivative.eval (x m) = 0 := fun m hmk ↦ by
    dsimp only [R]
    rw [derivative_sum, eval_finsetSum]
    exact Finset.sum_eq_zero fun j hj ↦
      hH_deriv j m ((Finset.mem_filter.mp hj).2).ne hmk
  have hR'_ne : R.derivative ≠ 0 := by
    intro h0
    have hnd0 : R.natDegree = 0 := (Polynomial.derivative_eq_zero).mp h0
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hnd0
    have h0k : (⟨0, by omega⟩ : Fin n) < k := hk
    have hR0 := hR_eval ⟨0, by omega⟩
    have hRk := hR_eval k
    simp only [h0k, ↓reduceIte] at hR0
    simp only [lt_irrefl k, ↓reduceIte] at hRk
    have heq0 := congrArg (eval (x ⟨0, by omega⟩)) hc
    have heqk := congrArg (eval (x k)) hc
    simp only [eval_C] at heq0 heqk
    linarith
  have hR'_deg : R.derivative.natDegree ≤ 2 * n - 3 := by
    have hnd := natDegree_derivative_lt (p := R) (fun h0 ↦ by simp [h0] at hR'_ne)
    omega
  have hrolle_ex : ∀ j : Fin n, ∀ hjn : j.val + 1 < n, j.val + 1 ≠ k.val →
      ∃ ξ ∈ Ioo (x j) (x ⟨j.val + 1, hjn⟩), R.derivative.eval ξ = 0 := by
    intro j hjn hjk
    let j1 : Fin n := ⟨j.val + 1, hjn⟩
    have hlt : x j < x j1 := hx_strict (show j < j1 by change j.val < j.val + 1; omega)
    have heq : R.eval (x j) = R.eval (x j1) := by
      rw [hR_eval j, hR_eval j1]
      by_cases hj : j < k
      · have hj1 : j1 < k := by
          change j.val + 1 < k.val
          have : j.val < k.val := hj
          omega
        simp [hj, hj1]
      · have hj1 : ¬ j1 < k := by
          change ¬ j.val + 1 < k.val
          have : ¬ j.val < k.val := hj
          omega
        simp [hj, hj1]
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ R.eval t)
      (fun t ↦ R.derivative.eval t) hlt R.continuous.continuousOn (fun t _ ↦ R.hasDerivAt t)
    rw [heq, sub_self, zero_div] at hξ_slope
    exact ⟨ξ, hξ_mem, hξ_slope⟩
  classical
  let ξ : Fin n → ℝ := fun j ↦
    if h : ∃ hjn : j.val + 1 < n, j.val + 1 ≠ k.val then
      (hrolle_ex j h.1 h.2).choose
    else 0
  let I_rolle : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n ↦ j.val + 1 < n ∧ j.val + 1 ≠ k.val)
  have hξ_spec : ∀ j ∈ I_rolle, ∀ hjn : j.val + 1 < n,
      ξ j ∈ Ioo (x j) (x ⟨j.val + 1, hjn⟩) ∧ R.derivative.eval (ξ j) = 0 := by
    intro j hj hjn
    have hmem := (Finset.mem_filter.mp hj).2
    have hex : ∃ hjn' : j.val + 1 < n, j.val + 1 ≠ k.val := ⟨hjn, hmem.2⟩
    dsimp only [ξ]
    simp only [hex, ↓reduceDIte]
    exact (hrolle_ex j hjn hmem.2).choose_spec
  let S_node : Finset ℝ := (Finset.univ.erase k).image x
  let S_rolle : Finset ℝ := I_rolle.image ξ
  let S : Finset ℝ := S_node ∪ S_rolle
  have hI_card : I_rolle.card = n - 2 := by
    let km1 : Fin n := ⟨k.val - 1, by omega⟩
    let I_all : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val + 1 < n)
    have hI_all_eq : I_all = Finset.univ.filter (fun j : Fin n ↦ j.val < n - 1) := by
      ext j; simp only [I_all, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hI_all_card : I_all.card = n - 1 := by
      have hmap : I_all = (Finset.range (n - 1)).attach.image
          (fun i ↦ (⟨i.val, by have := Finset.mem_range.mp i.property; omega⟩ : Fin n)) := by
        ext j
        simp only [hI_all_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hj; exact ⟨j.val, Finset.mem_range.mpr hj, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
      rw [hmap, Finset.card_image_of_injective _ (fun a b h ↦ by
        ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
    have hkm1_mem : km1 ∈ I_all := by
      simp only [I_all, Finset.mem_filter, Finset.mem_univ, true_and, km1]; omega
    have hI_eq : I_rolle = I_all.erase km1 := by
      ext j
      simp only [I_rolle, I_all, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and]
      have hk1 : 1 ≤ k.val := hk
      constructor
      · rintro ⟨hj1, hjk⟩
        refine ⟨?_, hj1⟩
        intro h
        have hv : j.val = k.val - 1 := by simpa [km1] using congrArg Fin.val h
        omega
      · rintro ⟨hjk, hj1⟩
        refine ⟨hj1, ?_⟩
        intro h
        apply hjk
        exact Fin.ext (by dsimp [km1]; omega)
    rw [hI_eq, Finset.card_erase_of_mem hkm1_mem, hI_all_card]
    omega
  have hS_node_card : S_node.card = n - 1 := by
    rw [Finset.card_image_of_injective _ hx_inj,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hξ_inj : Set.InjOn ξ (I_rolle : Set (Fin n)) := by
    intro i hi j hj hij
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hxi := (hξ_spec i hi hi'.1).1
    have hxj := (hξ_spec j hj hj'.1).1
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hle : (⟨i.val + 1, hi'.1⟩ : Fin n) ≤ j := by change i.val + 1 ≤ j.val; exact hlt
      have hxr := hx_strict.monotone hle
      linarith [hxi.2, hxj.1]
    · rfl
    · have hle : (⟨j.val + 1, hj'.1⟩ : Fin n) ≤ i := by change j.val + 1 ≤ i.val; exact hgt
      have hxr := hx_strict.monotone hle
      linarith [hxj.2, hxi.1]
  have hS_rolle_card : S_rolle.card = n - 2 := by
    rw [Finset.card_image_of_injOn hξ_inj, hI_card]
  have hdisj : Disjoint S_node S_rolle := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hr1
    obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp hr2
    have hj' := (Finset.mem_filter.mp hj).2
    have hmem := (hξ_spec j hj hj'.1).1
    rw [hjm] at hmem
    rcases le_total m j with hmj | hjm_le
    · have := hx_strict.monotone hmj; linarith [hmem.1]
    · have hge : (⟨j.val + 1, hj'.1⟩ : Fin n) ≤ m := by
        change j.val + 1 ≤ m.val
        have : j.val < m.val := lt_of_le_of_ne hjm_le (fun h ↦ by
          have : m = j := Fin.ext h.symm
          subst this
          exact absurd (hx_strict.monotone le_rfl) (by linarith [hmem.1]))
        omega
      have := hx_strict.monotone hge; linarith [hmem.2]
  have hS_card : S.card = 2 * n - 3 := by
    rw [Finset.card_union_of_disjoint hdisj, hS_node_card, hS_rolle_card]
    omega
  have hS_roots : ∀ r ∈ S, R.derivative.eval r = 0 := fun r hr ↦ by
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
      exact hR_deriv m (Finset.mem_erase.mp hm).1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      exact (hξ_spec j hj (Finset.mem_filter.mp hj).2.1).2
  have hdvd : (∏ r ∈ S, (X - C r)) ∣ R.derivative := prod_X_sub_C_dvd_of_eval_eq_zero hS_roots
  obtain ⟨Q, hQ⟩ := hdvd
  have hprod_monic : (∏ r ∈ S, (X - C r)).Monic :=
    monic_prod_of_monic _ _ (fun r _ ↦ monic_X_sub_C r)
  have hprod_deg : (∏ r ∈ S, (X - C r)).natDegree = 2 * n - 3 := by
    rw [natDegree_prod_of_monic _ _ (fun r _ ↦ monic_X_sub_C r)]
    simp [hS_card]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hR'_ne (by rw [hQ, h0, mul_zero])
  have hprod_ne : (∏ r ∈ S, (X - C r)) ≠ 0 := hprod_monic.ne_zero
  have hQ_deg : Q.natDegree = 0 := by
    have hmul_deg := natDegree_mul hprod_ne hQ_ne
    rw [← hQ, hprod_deg] at hmul_deg
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hQ_deg
  have hR'_eq : ∀ t : ℝ, R.derivative.eval t = c * ∏ r ∈ S, (t - r) := fun t ↦ by
    rw [hQ, ← hc, eval_mul, eval_C, eval_prod, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun r _ ↦ by simp
  have hnot_in_gap : ∀ t ∈ Ioo (x ⟨k.val - 1, by omega⟩) (x k), t ∉ S := by
    intro t ht hS
    rcases Finset.mem_union.mp hS with hr | hr
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
      have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · have hm_le : m ≤ ⟨k.val - 1, by omega⟩ := by
          change m.val ≤ k.val - 1; have : m.val < k.val := hlt; omega
        linarith [hx_strict.monotone hm_le, ht.1]
      · linarith [hx_strict hgt, ht.2]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have hj' := (Finset.mem_filter.mp hj).2
      have hξ_mem := (hξ_spec j hj hj'.1).1
      rcases lt_or_gt_of_ne hj'.2 with hlt | hgt
      · have hj1_le : (⟨j.val + 1, hj'.1⟩ : Fin n) ≤ ⟨k.val - 1, by omega⟩ := by
          change j.val + 1 ≤ k.val - 1; omega
        linarith [hx_strict.monotone hj1_le, hξ_mem.2, ht.1]
      · have hk_le_j : k ≤ j := by change k.val ≤ j.val; omega
        linarith [hx_strict.monotone hk_le_j, hξ_mem.1, ht.2]
  have hcount_gap : ∀ t ∈ Ioo (x ⟨k.val - 1, by omega⟩) (x k),
      (S.filter (fun r ↦ t < r)).card = 2 * (n - 1 - k.val) := by
    intro t ht
    have hdisj_f : Disjoint (S_node.filter (fun r ↦ t < r)) (S_rolle.filter (fun r ↦ t < r)) :=
      Finset.disjoint_filter_filter hdisj
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj_f]
    have h1 : (S_node.filter (fun r ↦ t < r)).card = n - 1 - k.val := by
      have hset : S_node.filter (fun r ↦ t < r) =
          (Finset.univ.filter (fun m : Fin n ↦ k < m)).image x := by
        ext r
        simp only [S_node, Finset.mem_filter, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨⟨m, hmk, rfl⟩, htm⟩
          refine ⟨m, ?_, rfl⟩
          by_contra hle
          push Not at hle
          have hm1 : m ≤ ⟨k.val - 1, by omega⟩ := by
            change m.val ≤ k.val - 1
            have : m.val ≤ k.val := hle
            have : m.val ≠ k.val := fun h ↦ hmk (Fin.ext h)
            omega
          linarith [hx_strict.monotone hm1, ht.1]
        · rintro ⟨m, hkm, rfl⟩
          exact ⟨⟨m, hkm.ne', rfl⟩, lt_trans ht.2 (hx_strict hkm)⟩
      rw [hset, Finset.card_image_of_injective _ hx_inj]
      have hmap : Finset.univ.filter (fun m : Fin n ↦ k < m) =
          (Finset.range (n - 1 - k.val)).attach.image
            (fun i ↦
              (⟨k.val + 1 + i.val, by have := Finset.mem_range.mp i.property; omega⟩ : Fin n)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hm
          have hkm : k.val < m.val := hm
          refine ⟨m.val - (k.val + 1), Finset.mem_range.mpr (by omega), ?_⟩
          exact Fin.ext (by dsimp; omega)
        · rintro ⟨a, ha, rfl⟩
          change k.val < k.val + 1 + a; omega
      rw [hmap, Finset.card_image_of_injective _ (fun a b h ↦ by
        ext; have hv := congrArg Fin.val h; dsimp at hv; omega),
        Finset.card_attach, Finset.card_range]
    have h2 : (S_rolle.filter (fun r ↦ t < r)).card = n - 1 - k.val := by
      have hset : S_rolle.filter (fun r ↦ t < r) =
          (I_rolle.filter (fun j : Fin n ↦ k ≤ j)).image ξ := by
        ext r
        simp only [S_rolle, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, htj⟩
          refine ⟨j, ⟨hj, ?_⟩, rfl⟩
          have hj' := (Finset.mem_filter.mp hj).2
          have hξ_mem := (hξ_spec j hj hj'.1).1
          by_contra hlt
          push Not at hlt
          have hj1 : (⟨j.val + 1, hj'.1⟩ : Fin n) ≤ ⟨k.val - 1, by omega⟩ := by
            change j.val + 1 ≤ k.val - 1
            have : j.val < k.val := hlt
            omega
          linarith [hx_strict.monotone hj1, hξ_mem.2, ht.1]
        · rintro ⟨j, ⟨hj, hkj⟩, rfl⟩
          have hj' := (Finset.mem_filter.mp hj).2
          have hξ_mem := (hξ_spec j hj hj'.1).1
          exact ⟨⟨j, hj, rfl⟩, lt_of_lt_of_le ht.2 ((hx_strict.monotone hkj).trans hξ_mem.1.le)⟩
      rw [hset, Finset.card_image_of_injOn (hξ_inj.mono (Finset.filter_subset _ _))]
      have hmap : I_rolle.filter (fun j : Fin n ↦ k ≤ j) =
          (Finset.range (n - 1 - k.val)).attach.image
            (fun i ↦
              (⟨k.val + i.val, by have := Finset.mem_range.mp i.property; omega⟩ : Fin n)) := by
        ext j
        simp only [I_rolle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨⟨hj1, _⟩, hkj⟩
          have hkj' : k.val ≤ j.val := hkj
          refine ⟨j.val - k.val, Finset.mem_range.mpr (by omega), ?_⟩
          exact Fin.ext (by dsimp; omega)
        · rintro ⟨a, ha, rfl⟩
          have ha_lt := Finset.mem_range.mp ha
          refine ⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
          change k.val ≤ k.val + a; omega
      rw [hmap, Finset.card_image_of_injective _ (fun a b h ↦ by
        ext; have hv := congrArg Fin.val h; dsimp at hv; omega),
        Finset.card_attach, Finset.card_range]
    rw [h1, h2]
    ring
  have hc_neg : c < 0 := by
    have hlt_x : x ⟨k.val - 1, by omega⟩ < x k :=
      hx_strict (show (⟨k.val - 1, by omega⟩ : Fin n) < k by change k.val - 1 < k.val; omega)
    obtain ⟨t₀, ht₀_mem, ht₀_slope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ R.eval t)
      (fun t ↦ R.derivative.eval t) hlt_x R.continuous.continuousOn (fun t _ ↦ R.hasDerivAt t)
    have hR_m1 : R.eval (x ⟨k.val - 1, by omega⟩) = 1 := by
      rw [hR_eval]
      simp [show (⟨k.val - 1, by omega⟩ : Fin n) < k by change k.val - 1 < k.val; omega]
    have hR_k : R.eval (x k) = 0 := by
      rw [hR_eval]; simp
    rw [hR_m1, hR_k, zero_sub] at ht₀_slope
    have ht₀_neg : R.derivative.eval t₀ < 0 := by
      rw [ht₀_slope]
      exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hlt_x)
    have hprod_pos : 0 < ∏ r ∈ S, (t₀ - r) := by
      rw [(prod_sub_pos_iff (hnot_in_gap t₀ ht₀_mem)).1, hcount_gap t₀ ht₀_mem]
      exact ⟨n - 1 - k.val, by ring⟩
    rw [hR'_eq t₀] at ht₀_neg
    exact (mul_neg_iff.mp ht₀_neg).elim (fun h ↦ absurd h.2 (not_lt_of_gt hprod_pos))
      (fun h ↦ h.1)
  have hderiv_sign : ∀ t : ℝ, t ∉ S →
      (Even (S.filter (fun r ↦ t < r)).card → R.derivative.eval t < 0) ∧
      (Odd (S.filter (fun r ↦ t < r)).card → 0 < R.derivative.eval t) := fun t ht ↦ by
    rw [hR'_eq t]
    exact ⟨fun hev ↦ mul_neg_of_neg_of_pos hc_neg ((prod_sub_pos_iff ht).1.mpr hev),
      fun hodd ↦ mul_pos_of_neg_of_neg hc_neg ((prod_sub_pos_iff ht).2.mpr hodd)⟩
  have hmono_le : ∀ {a b : ℝ}, a ≤ b →
      (∀ t ∈ Ioo a b, t ∉ S ∧ Odd (S.filter (fun r ↦ t < r)).card) →
      ∀ t ∈ Icc a b, R.eval t ≤ R.eval b := by
    intro a b hab hprop t ht
    have hmono : MonotoneOn (fun τ ↦ R.eval τ) (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) R.continuous.continuousOn
        (fun τ _ ↦ R.differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
      rw [interior_Icc] at hτ
      rw [(R.hasDerivAt τ).deriv]
      exact ((hderiv_sign τ (hprop τ hτ).1).2 (hprop τ hτ).2).le
    exact hmono ht (right_mem_Icc.mpr hab) ht.2
  have hanti_le : ∀ {a b : ℝ}, a ≤ b →
      (∀ t ∈ Ioo a b, t ∉ S ∧ Even (S.filter (fun r ↦ t < r)).card) →
      ∀ t ∈ Icc a b, R.eval t ≤ R.eval a := by
    intro a b hab hprop t ht
    have hanti : AntitoneOn (fun τ ↦ R.eval τ) (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) R.continuous.continuousOn
        (fun τ _ ↦ R.differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
      rw [interior_Icc] at hτ
      rw [(R.hasDerivAt τ).deriv]
      exact ((hderiv_sign τ (hprop τ hτ).1).1 (hprop τ hτ).2).le
    exact hanti (left_mem_Icc.mpr hab) ht ht.1
  have hS_le_last : ∀ r ∈ S, r ≤ x ⟨n - 1, by omega⟩ := fun r hr ↦ by
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hr
      exact hx_strict.monotone (show m ≤ ⟨n - 1, by omega⟩ by change m.val ≤ n - 1; omega)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have hj' := (Finset.mem_filter.mp hj).2
      exact (hξ_spec j hj hj'.1).1.2.le.trans
        (hx_strict.monotone (show (⟨j.val + 1, hj'.1⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by
          change j.val + 1 ≤ n - 1; omega))
  have hzero_le_S : ∀ r ∈ S, x ⟨0, by omega⟩ ≤ r := fun r hr ↦ by
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hr
      exact hx_strict.monotone (show ⟨0, by omega⟩ ≤ m by change 0 ≤ m.val; omega)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have hj' := (Finset.mem_filter.mp hj).2
      exact (hx_strict.monotone (show ⟨0, by omega⟩ ≤ j by change 0 ≤ j.val; omega)).trans
        (hξ_spec j hj hj'.1).1.1.le
  have hrolle_interval : ∀ j ∈ I_rolle, ∀ hjn : j.val + 1 < n,
      ∀ t ∈ Icc (x j) (x ⟨j.val + 1, hjn⟩), R.eval t ≤ R.eval (x j) := by
    intro j hj hjn t ht
    let j1 : Fin n := ⟨j.val + 1, hjn⟩
    have hj_mem := (Finset.mem_filter.mp hj).2
    have hξ_mem := (hξ_spec j hj hjn).1
    have hno_ioo : ∀ τ ∈ Ioo (x j) (x j1), τ ∈ S → τ = ξ j := by
      intro τ hτ hS
      rcases Finset.mem_union.mp hS with hr | hr
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hr
        rcases le_or_gt m j with hmj | hjm
        · linarith [hx_strict.monotone hmj, hτ.1]
        · have : j1 ≤ m := by change j.val + 1 ≤ m.val; exact hjm
          linarith [hx_strict.monotone this, hτ.2]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        have hi' := (Finset.mem_filter.mp hi).2
        have hξi := (hξ_spec i hi hi'.1).1
        rcases lt_trichotomy i j with hij | rfl | hji
        · have : (⟨i.val + 1, hi'.1⟩ : Fin n) ≤ j := by change i.val + 1 ≤ j.val; exact hij
          linarith [hξi.2, hx_strict.monotone this, hτ.1]
        · rfl
        · have : j1 ≤ i := by change j.val + 1 ≤ i.val; exact hji
          linarith [hξi.1, hx_strict.monotone this, hτ.2]
    have hfilter_eq : ∀ τ ∈ Ioo (x j) (ξ j),
        S.filter (fun r ↦ τ < r) = S.filter (fun r ↦ x j < r) := by
      intro τ hτ
      ext r
      simp only [Finset.mem_filter]
      constructor
      · exact fun ⟨hrS, htr⟩ ↦ ⟨hrS, lt_trans hτ.1 htr⟩
      · rintro ⟨hrS, hjr⟩
        refine ⟨hrS, ?_⟩
        by_contra hle
        push Not at hle
        have hlt_j1 : ξ j < x j1 := hξ_mem.2
        have hτ_lt : r ∈ Ioo (x j) (x j1) := ⟨hjr, lt_of_le_of_lt hle (lt_trans hτ.2 hlt_j1)⟩
        have heq := hno_ioo r hτ_lt hrS
        rw [heq] at hle
        linarith [hτ.2]
    have hcard_even : ∃ m : ℕ, 1 ≤ m ∧ (S.filter (fun r ↦ x j < r)).card = 2 * m := by
      have hdisj_f : Disjoint (S_node.filter (fun r ↦ x j < r))
          (S_rolle.filter (fun r ↦ x j < r)) := Finset.disjoint_filter_filter hdisj
      rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj_f]
      have h_eq_nodes : (S_node.filter (fun r ↦ x j < r)).card =
          (I_rolle.filter (fun i ↦ j ≤ i)).card := by
        have hsn : S_node.filter (fun r ↦ x j < r) =
            (Finset.univ.filter (fun m : Fin n ↦ j < m ∧ m ≠ k)).image x := by
          ext r
          simp only [S_node, Finset.mem_filter, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, true_and]
          constructor
          · rintro ⟨⟨m, hmk, rfl⟩, hjr⟩
            refine ⟨m, ⟨?_, hmk⟩, rfl⟩
            by_contra hle
            push Not at hle
            linarith [hx_strict.monotone hle]
          · rintro ⟨m, ⟨hjm, hmk⟩, rfl⟩
            exact ⟨⟨m, hmk, rfl⟩, hx_strict hjm⟩
        rw [hsn, Finset.card_image_of_injective _ hx_inj]
        refine Finset.card_bij (fun m hm ↦ ⟨m.val - 1, by have := m.isLt; omega⟩)
          ?_ ?_ ?_
        · intro m hm
          have hmem := (Finset.mem_filter.mp hm).2
          have hjm : j.val < m.val := hmem.1
          have hmk_ne : m.val ≠ k.val := fun h ↦ hmem.2 (Fin.ext h)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · dsimp; have := m.isLt; omega
          · dsimp; omega
          · change j.val ≤ m.val - 1; omega
        · intro m₁ hm₁ m₂ hm₂ h
          have h1 : j.val < m₁.val := (Finset.mem_filter.mp hm₁).2.1
          have h2 : j.val < m₂.val := (Finset.mem_filter.mp hm₂).2.1
          have hv := congrArg Fin.val h; dsimp at hv
          exact Fin.ext (by omega)
        · intro i hi
          have hmem := Finset.mem_filter.mp hi
          have hiR := (Finset.mem_filter.mp hmem.1).2
          have hji : j ≤ i := hmem.2
          refine ⟨⟨i.val + 1, hiR.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · change j.val < i.val + 1; omega
          · intro h; apply hiR.2; exact congrArg Fin.val h
          · exact Fin.ext (by dsimp)
      have h_eq_rolle : (S_rolle.filter (fun r ↦ x j < r)).card =
          (I_rolle.filter (fun i ↦ j ≤ i)).card := by
        have hsr : S_rolle.filter (fun r ↦ x j < r) =
            (I_rolle.filter (fun i ↦ j ≤ i)).image ξ := by
          ext r
          simp only [S_rolle, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨i, hi, rfl⟩, hjr⟩
            have hi' := (Finset.mem_filter.mp hi).2
            have hξi := (hξ_spec i hi hi'.1).1
            refine ⟨i, ⟨hi, ?_⟩, rfl⟩
            by_contra hlt
            push Not at hlt
            have hi1 : (⟨i.val + 1, hi'.1⟩ : Fin n) ≤ j := by
              change i.val + 1 ≤ j.val; have : i.val < j.val := hlt; omega
            linarith [hξi.2, hx_strict.monotone hi1]
          · rintro ⟨i, ⟨hi, hji⟩, rfl⟩
            have hi' := (Finset.mem_filter.mp hi).2
            have hξi := (hξ_spec i hi hi'.1).1
            exact ⟨⟨i, hi, rfl⟩, lt_of_le_of_lt (hx_strict.monotone hji) hξi.1⟩
        rw [hsr, Finset.card_image_of_injOn (hξ_inj.mono (Finset.filter_subset _ _))]
      rw [h_eq_nodes, h_eq_rolle, ← two_mul]
      refine ⟨(I_rolle.filter (fun i ↦ j ≤ i)).card, ?_, rfl⟩
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, le_rfl⟩⟩
    obtain ⟨m, hm1, hm_eq⟩ := hcard_even
    rcases le_total t (ξ j) with hle | hge
    · refine hanti_le hξ_mem.1.le ?_ t ⟨ht.1, hle⟩
      intro τ hτ
      refine ⟨fun hS ↦ ?_, ?_⟩
      · have heq := hno_ioo τ ⟨hτ.1, lt_trans hτ.2 hξ_mem.2⟩ hS
        linarith [hτ.2]
      · rw [hfilter_eq τ hτ, hm_eq]
        exact ⟨m, by ring⟩
    · have hle2 : R.eval t ≤ R.eval (x j1) := by
        refine hmono_le hξ_mem.2.le ?_ t ⟨hge, ht.2⟩
        intro τ hτ
        refine ⟨fun hS ↦ ?_, ?_⟩
        · have heq := hno_ioo τ ⟨lt_trans hξ_mem.1 hτ.1, hτ.2⟩ hS
          linarith [hτ.1]
        · have hfer : S.filter (fun r ↦ τ < r) = (S.filter (fun r ↦ x j < r)).erase (ξ j) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hrS, htr⟩
              have hne : r ≠ ξ j := fun h ↦ by rw [h] at htr; linarith [hτ.1]
              exact ⟨hne, hrS, lt_trans hξ_mem.1 (lt_trans hτ.1 htr)⟩
            · rintro ⟨hne, hrS, hjr⟩
              refine ⟨hrS, ?_⟩
              by_contra hle_r
              push Not at hle_r
              have hr_ioo : r ∈ Ioo (x j) (x j1) :=
                ⟨hjr, lt_of_le_of_lt hle_r (by change τ < x ⟨j.val + 1, hjn⟩; exact hτ.2)⟩
              exact hne (hno_ioo r hr_ioo hrS)
          have hξ_in : ξ j ∈ S.filter (fun r ↦ x j < r) :=
            Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
              ⟨j, hj, rfl⟩)), hξ_mem.1⟩
          rw [hfer, Finset.card_erase_of_mem hξ_in, hm_eq]
          refine ⟨m - 1, ?_⟩
          omega
      have heq_j1 : R.eval (x j1) = R.eval (x j) := by
        rw [hR_eval j, hR_eval j1]
        by_cases hjk : j < k
        · have hj1k : j1 < k := by
            change j.val + 1 < k.val; have : j.val < k.val := hjk; omega
          simp [hjk, hj1k]
        · have hj1k : ¬ j1 < k := by
            change ¬ j.val + 1 < k.val; have : ¬ j.val < k.val := hjk; omega
          simp [hjk, hj1k]
      exact hle2.trans_eq heq_j1
  refine ⟨R, hR_deg, hR_eval, ?_, ?_⟩
  · intro t ht
    rcases le_total t (x ⟨0, by omega⟩) with ht0 | ht0
    · have hle : R.eval t ≤ R.eval (x ⟨0, by omega⟩) := by
        refine @hmono_le (-1) (x ⟨0, by omega⟩)
          (jacobiZero_mem_Ioo hγ hδ n ⟨0, by omega⟩).1.le ?_ t ⟨ht.1, ht0⟩
        intro τ hτ
        have hnot : τ ∉ S := fun h ↦ by linarith [hzero_le_S τ h, hτ.2]
        have hfilt : S.filter (fun r ↦ τ < r) = S := by
          ext r; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact fun hr ↦ lt_of_lt_of_le hτ.2 (hzero_le_S r hr)
        refine ⟨hnot, ?_⟩
        rw [hfilt, hS_card]
        refine ⟨n - 2, ?_⟩
        omega
      have hR0 : R.eval (x ⟨0, by omega⟩) = 1 := by
        rw [hR_eval]; simp [show (⟨0, by omega⟩ : Fin n) < k from hk]
      linarith
    · rcases le_or_gt (x ⟨k.val - 1, by omega⟩) t with htk1 | htk1
      · have hle : R.eval t ≤ R.eval (x ⟨k.val - 1, by omega⟩) := by
          refine hanti_le (hx_strict (show (⟨k.val - 1, by omega⟩ : Fin n) < k by
            change k.val - 1 < k.val; omega)).le ?_ t ⟨htk1, ht.2⟩
          intro τ hτ
          refine ⟨hnot_in_gap τ hτ, ?_⟩
          rw [hcount_gap τ hτ]
          exact ⟨n - 1 - k.val, by ring⟩
        have hRm1 : R.eval (x ⟨k.val - 1, by omega⟩) = 1 := by
          rw [hR_eval]
          simp [show (⟨k.val - 1, by omega⟩ : Fin n) < k by change k.val - 1 < k.val; omega]
        linarith
      · let S_idx : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ x j ≤ t)
        have hS_ne : S_idx.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ht0⟩⟩
        let j : Fin n := S_idx.max' hS_ne
        have hj_le : x j ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S_idx hS_ne)).2
        have hj_lt_km1 : j < ⟨k.val - 1, by omega⟩ := by
          by_contra hge
          push Not at hge
          linarith [hx_strict.monotone hge]
        have hj_val_lt : j.val + 1 < k.val := by
          have : j.val < k.val - 1 := hj_lt_km1
          omega
        have hj1_lt_n : j.val + 1 < n := by omega
        have ht_le_j1 : t ≤ x ⟨j.val + 1, hj1_lt_n⟩ := by
          by_contra hgt
          push Not at hgt
          have hmem : (⟨j.val + 1, hj1_lt_n⟩ : Fin n) ∈ S_idx :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
          have hle := Finset.le_max' S_idx _ hmem
          change j.val + 1 ≤ j.val at hle
          omega
        have hj_in : j ∈ I_rolle := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hj1_lt_n, by omega⟩
        have hle := hrolle_interval j hj_in hj1_lt_n t ⟨hj_le, ht_le_j1⟩
        have hRj : R.eval (x j) = 1 := by
          rw [hR_eval]
          simp [show j < k by change j.val < k.val; omega]
        linarith
  · intro t ht
    rcases le_or_gt (x ⟨n - 1, by omega⟩) t with ht_last | ht_last
    · have hle : R.eval t ≤ R.eval (x ⟨n - 1, by omega⟩) := by
        refine hanti_le ht_last ?_ t ⟨ht_last, le_rfl⟩
        intro τ hτ
        have hnot : τ ∉ S := fun h ↦ by linarith [hS_le_last τ h, hτ.1]
        have hfilt : S.filter (fun r ↦ τ < r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r hr; exact not_lt_of_ge ((hS_le_last r hr).trans hτ.1.le)
        refine ⟨hnot, ?_⟩
        rw [hfilt, Finset.card_empty]
        exact ⟨0, rfl⟩
      have hRn : R.eval (x ⟨n - 1, by omega⟩) = 0 := by
        rw [hR_eval]
        simp [show ¬ (⟨n - 1, by omega⟩ : Fin n) < k by change ¬ n - 1 < k.val; omega]
      linarith
    · let S_idx : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ x j ≤ t)
      have hS_ne : S_idx.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩⟩
      let j : Fin n := S_idx.max' hS_ne
      have hj_le : x j ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S_idx hS_ne)).2
      have hk_le_j : k ≤ j := Finset.le_max' S_idx k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩)
      have hj_lt_last : j < ⟨n - 1, by omega⟩ := by
        by_contra hge
        push Not at hge
        linarith [hx_strict.monotone hge]
      have hj1_lt_n : j.val + 1 < n := by
        have : j.val < n - 1 := hj_lt_last
        omega
      have ht_le_j1 : t ≤ x ⟨j.val + 1, hj1_lt_n⟩ := by
        by_contra hgt
        push Not at hgt
        have hmem : (⟨j.val + 1, hj1_lt_n⟩ : Fin n) ∈ S_idx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
        have hle := Finset.le_max' S_idx _ hmem
        change j.val + 1 ≤ j.val at hle
        omega
      have hj_in : j ∈ I_rolle := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hj1_lt_n, by
          have : k.val ≤ j.val := hk_le_j
          omega⟩
      have hle := hrolle_interval j hj_in hj1_lt_n t ⟨hj_le, ht_le_j1⟩
      have hRj : R.eval (x j) = 0 := by
        rw [hR_eval]
        simp [show ¬ j < k from not_lt.mpr hk_le_j]
      linarith

private lemma intervalIntegrable_jacobiWeight {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    IntervalIntegrable (jacobiWeight γ δ) volume (-1) 1 := by
  have h := intervalIntegrable_jacobiWeight_mul hγ hδ (continuousOn_const (c := (1 : ℝ)))
  have heq : (fun x ↦ (1 - x) ^ γ * (1 + x) ^ δ * (1 : ℝ)) = jacobiWeight γ δ := by
    ext x; simp [jacobiWeight_def]
  rwa [heq] at h

private lemma uIcc_Ioo_subset_neg_one_one {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    Set.uIcc (-1 : ℝ) z ⊆ Set.uIcc (-1 : ℝ) 1 ∧
      Set.uIcc z 1 ⊆ Set.uIcc (-1 : ℝ) 1 := by
  have hz' : z ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Ioo_subset_Icc_self hz
  exact ⟨Set.uIcc_subset_uIcc_left hz', Set.uIcc_subset_uIcc_right hz'⟩

private lemma uIcc_Ioo_subset_Ioo {a b : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    (hb : b ∈ Set.Ioo (-1 : ℝ) 1) : Set.uIcc a b ⊆ Set.uIcc (-1 : ℝ) 1 := by
  have ha' : a ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Ioo_subset_Icc_self ha
  have hb' : b ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Ioo_subset_Icc_self hb
  exact Set.uIcc_subset_uIcc ha' hb'

/-- **Posse–Markov–Stieltjes lower-sum inequality**: for `-1 < γ`, `-1 < δ`, `n ≥ 1`, and
`k : Fin n`,
`∑ j < k, gaussJacobiWeight γ δ n j ≤ ∫ t in (-1)..(jacobiZero γ δ n k), jacobiWeight γ δ t`. -/
theorem sum_gaussJacobiWeight_lt_le_integral {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), gaussJacobiWeight γ δ n j ≤
      ∫ t in (-1 : ℝ)..(jacobiZero γ δ n k), jacobiWeight γ δ t := by
  have hx := jacobiZero_mem_Ioo hγ hδ n k
  have hint_full : IntervalIntegrable (jacobiWeight γ δ) volume (-1) 1 :=
    intervalIntegrable_jacobiWeight hγ hδ
  have hint_left : IntervalIntegrable (jacobiWeight γ δ) volume (-1) (jacobiZero γ δ n k) :=
    hint_full.mono_set (uIcc_Ioo_subset_neg_one_one hx).1
  by_cases hk0 : k.val = 0
  · have hfilt : Finset.univ.filter (fun j : Fin n ↦ j < k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _
      change ¬ j.val < k.val
      omega
    rw [hfilt, Finset.sum_empty]
    refine intervalIntegral.integral_nonneg hx.1.le fun t ht ↦ ?_
    exact jacobiWeight_nonneg γ δ ⟨ht.1, ht.2.trans hx.2.le⟩
  · have hn2 : 2 ≤ n := by have := k.isLt; omega
    obtain ⟨R, hR_deg, hR_eval, hR_le1, hR_le0⟩ :=
      exists_hermite_step_lower_poly hγ hδ hn2 k (by omega)
    have hdeg_lt : R.natDegree < 2 * n := lt_of_le_of_lt hR_deg (by omega)
    have hquad := integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt hγ hδ hdeg_lt
    have hlhs : ∑ j : Fin n, gaussJacobiWeight γ δ n j * R.eval (jacobiZero γ δ n j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), gaussJacobiWeight γ δ n j := by
      have hcongr : ∑ j : Fin n, gaussJacobiWeight γ δ n j * R.eval (jacobiZero γ δ n j) =
          ∑ j : Fin n, if j < k then gaussJacobiWeight γ δ n j else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hR_eval j]
        split_ifs <;> ring
      rw [hcongr, ← Finset.sum_filter]
    have hint_R : IntervalIntegrable (fun t ↦ jacobiWeight γ δ t * R.eval t) volume (-1) 1 := by
      have h := intervalIntegrable_jacobiWeight_mul hγ hδ R.continuous.continuousOn
      simpa only [jacobiWeight_def] using h
    have hint_R1 : IntervalIntegrable (fun t ↦ jacobiWeight γ δ t * R.eval t)
        volume (-1) (jacobiZero γ δ n k) :=
      hint_R.mono_set (uIcc_Ioo_subset_neg_one_one hx).1
    have hint_R2 : IntervalIntegrable (fun t ↦ jacobiWeight γ δ t * R.eval t)
        volume (jacobiZero γ δ n k) 1 :=
      hint_R.mono_set (uIcc_Ioo_subset_neg_one_one hx).2
    have hsplit : ∫ t in (-1 : ℝ)..1, jacobiWeight γ δ t * R.eval t =
        (∫ t in (-1 : ℝ)..(jacobiZero γ δ n k), jacobiWeight γ δ t * R.eval t) +
        (∫ t in (jacobiZero γ δ n k)..1, jacobiWeight γ δ t * R.eval t) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_R1 hint_R2).symm
    have h1 : ∫ t in (-1 : ℝ)..(jacobiZero γ δ n k), jacobiWeight γ δ t * R.eval t ≤
        ∫ t in (-1 : ℝ)..(jacobiZero γ δ n k), jacobiWeight γ δ t := by
      refine intervalIntegral.integral_mono_on hx.1.le hint_R1 hint_left fun t ht ↦ ?_
      have hw : 0 ≤ jacobiWeight γ δ t :=
        jacobiWeight_nonneg γ δ ⟨ht.1, ht.2.trans hx.2.le⟩
      calc jacobiWeight γ δ t * R.eval t ≤ jacobiWeight γ δ t * 1 :=
            mul_le_mul_of_nonneg_left (hR_le1 t ht) hw
        _ = jacobiWeight γ δ t := mul_one _
    have h2 : ∫ t in (jacobiZero γ δ n k)..1, jacobiWeight γ δ t * R.eval t ≤ 0 := by
      have hle := intervalIntegral.integral_mono_on hx.2.le hint_R2 (intervalIntegrable_const)
        (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos
          (jacobiWeight_nonneg γ δ ⟨hx.1.le.trans ht.1, ht.2⟩) (hR_le0 t ht))
      simpa using hle
    linarith

/-- **Posse–Markov–Stieltjes upper-sum inequality**: for `-1 < γ`, `-1 < δ`, `n ≥ 1`, and
`k : Fin n`,
`∫ t in (-1)..(jacobiZero γ δ n k), jacobiWeight γ δ t ≤ ∑ j ≤ k, gaussJacobiWeight γ δ n j`. -/
theorem integral_le_sum_gaussJacobiWeight_le {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    ∫ t in (-1 : ℝ)..(jacobiZero γ δ n k), jacobiWeight γ δ t ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ k), gaussJacobiWeight γ δ n j := by
  have hrev := sum_gaussJacobiWeight_lt_le_integral hδ hγ hn k.rev
  have hsum_rev :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k.rev), gaussJacobiWeight δ γ n j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k < i), gaussJacobiWeight γ δ n i := by
    refine Finset.sum_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
    · intro j hj
      have hjk : j < k.rev := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change k.val < j.rev.val
      have : j.val < k.rev.val := hjk
      rw [Fin.val_rev] at this ⊢
      omega
    · intro a _ b _ h; exact Fin.rev_injective h
    · intro i hi
      have hki : k < i := (Finset.mem_filter.mp hi).2
      refine ⟨i.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev i⟩
      change i.rev.val < k.rev.val
      have : k.val < i.val := hki
      rw [Fin.val_rev, Fin.val_rev]
      omega
    · intro j _; rw [gaussJacobiWeight_eq_rev hδ hγ n j]
  have hint_rev :
      ∫ t in (-1 : ℝ)..(jacobiZero δ γ n k.rev), jacobiWeight δ γ t =
        ∫ t in (jacobiZero γ δ n k)..1, jacobiWeight γ δ t := by
    have hnode : jacobiZero δ γ n k.rev = -jacobiZero γ δ n k := by
      rw [jacobiZero_eq_neg_jacobiZero_rev hδ hγ n k.rev, Fin.rev_rev]
    rw [hnode]
    have hcomp := intervalIntegral.integral_comp_neg (f := jacobiWeight δ γ)
      (a := jacobiZero γ δ n k) (b := 1)
    have hcongr : ∫ t in (jacobiZero γ δ n k)..1, jacobiWeight δ γ (-t) =
        ∫ t in (jacobiZero γ δ n k)..1, jacobiWeight γ δ t :=
      intervalIntegral.integral_congr fun t _ ↦ jacobiWeight_neg δ γ t
    exact hcomp.symm.trans hcongr
  have hsplit_sum :
      ∑ i : Fin n, gaussJacobiWeight γ δ n i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), gaussJacobiWeight γ δ n i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k < i), gaussJacobiWeight γ δ n i) := by
    have hpart : (Finset.univ : Finset (Fin n)) =
        Finset.univ.filter (fun i : Fin n ↦ i ≤ k) ∪
          Finset.univ.filter (fun i : Fin n ↦ k < i) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      exact le_or_gt i k
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ i ≤ k))
        (Finset.univ.filter (fun i : Fin n ↦ k < i)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact absurd (Finset.mem_filter.mp hi2).2 (not_lt.mpr (Finset.mem_filter.mp hi1).2)
    conv_lhs => rw [hpart]
    exact Finset.sum_union hdisj
  have htot : ∑ i : Fin n, gaussJacobiWeight γ δ n i =
      ∫ t in (-1 : ℝ)..1, jacobiWeight γ δ t := by
    rw [sum_gaussJacobiWeight hγ hδ hn, jacobiNormSq_def]
    simp only [jacobiPoly_zero, eval_one, one_pow, mul_one]
  have hx := jacobiZero_mem_Ioo hγ hδ n k
  have hint_full : IntervalIntegrable (jacobiWeight γ δ) volume (-1) 1 :=
    intervalIntegrable_jacobiWeight hγ hδ
  have hint_left : IntervalIntegrable (jacobiWeight γ δ) volume (-1) (jacobiZero γ δ n k) :=
    hint_full.mono_set (uIcc_Ioo_subset_neg_one_one hx).1
  have hint_right : IntervalIntegrable (jacobiWeight γ δ) volume (jacobiZero γ δ n k) 1 :=
    hint_full.mono_set (uIcc_Ioo_subset_neg_one_one hx).2
  have hint_split : ∫ t in (-1 : ℝ)..1, jacobiWeight γ δ t =
      (∫ t in (-1 : ℝ)..(jacobiZero γ δ n k), jacobiWeight γ δ t) +
      (∫ t in (jacobiZero γ δ n k)..1, jacobiWeight γ δ t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_left hint_right).symm
  rw [hsum_rev, hint_rev] at hrev
  linarith

/-- Local integral enclosure for interior Gauss–Jacobi weights: for `-1 < γ`, `-1 < δ`, `n ≥ 2`,
and `k : Fin n` with `1 ≤ k.val` and `k.val + 1 < n`,
`gaussJacobiWeight γ δ n k ≤ ∫ t in x_{n, k - 1}..x_{n, k + 1}, jacobiWeight γ δ t`. -/
theorem gaussJacobiWeight_le_integral_Icc {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (hk1 : 1 ≤ k.val) (hk2 : k.val + 1 < n) :
    gaussJacobiWeight γ δ n k ≤
      ∫ t in (jacobiZero γ δ n ⟨k.val - 1, by omega⟩)..(jacobiZero γ δ n ⟨k.val + 1, hk2⟩),
        jacobiWeight γ δ t := by
  let km1 : Fin n := ⟨k.val - 1, by omega⟩
  let kp1 : Fin n := ⟨k.val + 1, hk2⟩
  have hup := sum_gaussJacobiWeight_lt_le_integral hγ hδ (by omega) kp1
  have hlo := integral_le_sum_gaussJacobiWeight_le hγ hδ (by omega) km1
  have hsum_diff :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < kp1), gaussJacobiWeight γ δ n j) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ km1), gaussJacobiWeight γ δ n j) =
        gaussJacobiWeight γ δ n k := by
    have hsplit : Finset.univ.filter (fun j : Fin n ↦ j < kp1) =
        insert k (Finset.univ.filter (fun j : Fin n ↦ j ≤ km1)) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, kp1, km1,
        Fin.ext_iff]
      change j.val < k.val + 1 ↔ j.val = k.val ∨ j.val ≤ k.val - 1
      omega
    have hnot : k ∉ Finset.univ.filter (fun j : Fin n ↦ j ≤ km1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, km1]
      change ¬ k.val ≤ k.val - 1
      omega
    rw [hsplit, Finset.sum_insert hnot]
    ring
  have hx_m1 := jacobiZero_mem_Ioo hγ hδ n km1
  have hx_p1 := jacobiZero_mem_Ioo hγ hδ n kp1
  have hint_full : IntervalIntegrable (jacobiWeight γ δ) volume (-1) 1 :=
    intervalIntegrable_jacobiWeight hγ hδ
  have hint1 : IntervalIntegrable (jacobiWeight γ δ) volume (-1) (jacobiZero γ δ n km1) :=
    hint_full.mono_set (uIcc_Ioo_subset_neg_one_one hx_m1).1
  have hint2 : IntervalIntegrable (jacobiWeight γ δ)
      volume (jacobiZero γ δ n km1) (jacobiZero γ δ n kp1) :=
    hint_full.mono_set (uIcc_Ioo_subset_Ioo hx_m1 hx_p1)
  have hint_add :
      (∫ t in (-1 : ℝ)..(jacobiZero γ δ n km1), jacobiWeight γ δ t) +
      (∫ t in (jacobiZero γ δ n km1)..(jacobiZero γ δ n kp1), jacobiWeight γ δ t) =
        ∫ t in (-1 : ℝ)..(jacobiZero γ δ n kp1), jacobiWeight γ δ t :=
    intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  linarith

end MarkovStieltjesAndUpperBound

end Polynomial
