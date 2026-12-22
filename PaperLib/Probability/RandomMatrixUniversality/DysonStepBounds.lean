module

public import PaperLib.Probability.RandomMatrixUniversality.DysonCoupling
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Single-Step Analytic, Taylor, and Rayleigh–Schrödinger Bounds for Discrete Dyson Flow

Reusable (under standard Lean axioms) analytical and probabilistic building blocks for
`DiscreteDysonEdge`:
- Orthogonal operator-norm invariance (`l2_opNorm_conj_orthogonal`),
- Moment functional Taylor, Weyl, norm, and monotonicity bounds (`dysonMomentPow_nonneg`,
  `dysonMomentPow_taylor_le`, `dysonMomentPow_le_norm_pow`, `dysonMomentPow_weyl_diff_le`,
  `dysonMomentPow_le_prev`),
- Cauchy–Schwarz set-integral bound (`setIntegral_le_sqrt_mul_sqrt_real`),
- Elementary exponential, logarithmic, and `1/128`-power estimates (`exp_step_bounds`,
  `log_inv_add_two_le`, `rpow_inv128_add_le`, `integral_abs_le_rpow_128`),
- GOE Rayleigh–Schrödinger expectation identities (`integral_rsThird_indicator_zero`,
  `integral_rsSecond_eq_sum_inv`, `realSortedEigenvalues_ou_step_eq`),
- Deterministic inner-step conditional expectation bound (`ou_step_inner_integral_le`).
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal ENNReal
open MeasureTheory Filter Topology

namespace ProbabilityTheory

private lemma orthogonal_transpose_mem {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    Qᵀ ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact hQ

private lemma euclideanLin_norm_orthogonal {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanLin Q x‖ = ‖x‖ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ
  have hsq : ‖Matrix.toEuclideanLin Q x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    change ∑ i, ((Q *ᵥ x.ofLp) i) ^ 2 = ∑ i, (x.ofLp i) ^ 2
    have hdot : (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
        Matrix.one_mulVec, dotProduct_comm]
    simpa [dotProduct, sq] using hdot
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1

/-- Orthogonal conjugation does not increase the real `ℓ²` operator norm. -/
theorem l2_opNorm_conj_orthogonal {N : ℕ} {Q A : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) : ‖Q * A * Qᵀ‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  change ‖Matrix.toEuclideanLin (Q * A * Qᵀ) x‖ ≤ ‖A‖ * ‖x‖
  have hcomp : Matrix.toEuclideanLin (Q * A * Qᵀ) x =
      Matrix.toEuclideanLin Q (Matrix.toEuclideanLin A (Matrix.toEuclideanLin Qᵀ x)) := by
    ext i
    change ((Q * A * Qᵀ) *ᵥ x.ofLp) i = (Q *ᵥ (A *ᵥ (Qᵀ *ᵥ x.ofLp))) i
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hcomp, euclideanLin_norm_orthogonal hQ]
  have hle : ‖Matrix.toEuclideanLin A (Matrix.toEuclideanLin Qᵀ x)‖ ≤
      ‖A‖ * ‖Matrix.toEuclideanLin Qᵀ x‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) (Matrix.toEuclideanLin Qᵀ x)
  rwa [euclideanLin_norm_orthogonal (orthogonal_transpose_mem hQ)] at hle

private lemma pow_add_sub_linear_le : ∀ (n : ℕ) {a d M : ℝ},
    0 ≤ M → |a| ≤ M → |d| ≤ M →
    |(a + d) ^ n - a ^ n - (n : ℝ) * a ^ (n - 1) * d| ≤ (2 : ℝ) ^ n * M ^ (n - 2) * d ^ 2
  | 0, _, _, _, _, _, _ => by
      simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul, abs_zero]; positivity
  | 1, _, _, _, _, _, _ => by
      simp only [pow_one, Nat.cast_one, tsub_self, pow_zero, mul_one, one_mul,
        add_sub_cancel_left, sub_self, abs_zero]
      positivity
  | n + 2, a, d, M, hM, ha, hd => by
    rw [show a + d = d + a by ring, add_pow]
    have h0 : 0 ∈ Finset.range (n + 3) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ (Finset.range (n + 3)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hsplit :
        (∑ k ∈ Finset.range (n + 3), d ^ k * a ^ (n + 2 - k) * ↑((n + 2).choose k)) -
        a ^ (n + 2) - ↑(n + 2) * a ^ (n + 1) * d =
        ∑ k ∈ ((Finset.range (n + 3)).erase 0).erase 1,
          d ^ k * a ^ (n + 2 - k) * ↑((n + 2).choose k) := by
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        pow_one, Nat.choose_one_right, show n + 2 - 1 = n + 1 by omega]; ring
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, hsplit]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ ((Finset.range (n + 3)).erase 0).erase 1,
        |d ^ k * a ^ (n + 2 - k) * ↑((n + 2).choose k)| ≤
          ↑((n + 2).choose k) * (M ^ n * d ^ 2) :=
      fun k hk ↦ by
        have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkr : k < n + 3 :=
          Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
        have hdk : |d| ^ k = |d| ^ (k - 2) * d ^ 2 := by
          rw [← sq_abs, ← pow_add]; congr 1; omega
        rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, hdk]
        have hM1 : |d| ^ (k - 2) * |a| ^ (n + 2 - k) ≤ M ^ n := by
          calc |d| ^ (k - 2) * |a| ^ (n + 2 - k)
              ≤ M ^ (k - 2) * M ^ (n + 2 - k) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd _)
                  (pow_le_pow_left₀ (abs_nonneg _) ha _) (by positivity) (by positivity)
            _ = M ^ n := by rw [← pow_add]; congr 1; omega
        have hM2 : |d| ^ (k - 2) * d ^ 2 * |a| ^ (n + 2 - k) ≤ M ^ n * d ^ 2 := by
          nlinarith [sq_nonneg d]
        calc |d| ^ (k - 2) * d ^ 2 * |a| ^ (n + 2 - k) * ↑((n + 2).choose k)
            = ↑((n + 2).choose k) * (|d| ^ (k - 2) * d ^ 2 * |a| ^ (n + 2 - k)) := by ring
          _ ≤ ↑((n + 2).choose k) * (M ^ n * d ^ 2) :=
              mul_le_mul_of_nonneg_left hM2 (Nat.cast_nonneg _)
    have hbin :
        (∑ k ∈ Finset.range (n + 3), ((n + 2).choose k : ℝ)) = (2 : ℝ) ^ (n + 2) := by
      exact_mod_cast Nat.sum_range_choose (n + 2)
    calc ∑ k ∈ ((Finset.range (n + 3)).erase 0).erase 1,
            |d ^ k * a ^ (n + 2 - k) * ↑((n + 2).choose k)|
        ≤ ∑ k ∈ ((Finset.range (n + 3)).erase 0).erase 1,
            ↑((n + 2).choose k) * (M ^ n * d ^ 2) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.range (n + 3), ↑((n + 2).choose k) * (M ^ n * d ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
            (fun _ _ _ ↦ by positivity)
      _ = (2 : ℝ) ^ (n + 2) * M ^ n * d ^ 2 := by rw [← Finset.sum_mul, hbin]; ring

/-- First-order Taylor expansion upper bound for `dysonMomentPow q s` with quadratic remainder. -/
theorem dysonMomentPow_taylor_le {N q s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hqs : 2 * q * s = 128) {w Δ : Fin N → ℝ} {B δ_max : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ_max) (hδB : δ_max ≤ B)
    (hw : ∀ i, |w i| ≤ B) (hΔ : ∀ i, |Δ i| ≤ δ_max) :
    dysonMomentPow q s (fun i ↦ w i + Δ i) - dysonMomentPow q s w ≤
      2 * (q : ℝ) * (s : ℝ) * (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) *
        (∑ i : Fin N, w i ^ (2 * q - 1) * Δ i) +
      2 * (2 : ℝ) ^ 256 * (max 1 (N : ℝ)) ^ s * B ^ 126 * δ_max ^ 2 := by
  let S : ℝ := ∑ i : Fin N, w i ^ (2 * q)
  let D : ℝ := ∑ i : Fin N, ((w i + Δ i) ^ (2 * q) - w i ^ (2 * q))
  let N' : ℝ := max 1 (N : ℝ)
  have hN'_ge : (N : ℝ) ≤ N' := le_max_right _ _
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
  have hinner (i : Fin N) :
      |(w i + Δ i) ^ (2 * q) - w i ^ (2 * q) - (2 * q : ℝ) * w i ^ (2 * q - 1) * Δ i| ≤
        (2 : ℝ) ^ (2 * q) * B ^ (2 * q - 2) * δ_max ^ 2 := by
    have h1 := pow_add_sub_linear_le (2 * q) hB (hw i) ((hΔ i).trans hδB)
    have h2 : Δ i ^ 2 ≤ δ_max ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ i) 2
    simpa [Nat.cast_mul, Nat.cast_ofNat] using
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hdiff_i (i : Fin N) :
      |(w i + Δ i) ^ (2 * q) - w i ^ (2 * q)| ≤
        (2 : ℝ) ^ (2 * q + 1) * B ^ (2 * q - 1) * δ_max := by
    have h1 := hinner i
    have h2 : |(2 * (q : ℝ)) * w i ^ (2 * q - 1) * Δ i| ≤
        (2 * (q : ℝ)) * B ^ (2 * q - 1) * δ_max := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hw i) _)
        (by positivity)) (hΔ i) (abs_nonneg _) (by positivity)
    have h3 : (2 : ℝ) ^ (2 * q) * B ^ (2 * q - 2) * δ_max ^ 2 ≤
        (2 : ℝ) ^ (2 * q) * B ^ (2 * q - 1) * δ_max := by
      have hpow : B ^ (2 * q - 2) * δ_max ≤ B ^ (2 * q - 1) := by
        calc B ^ (2 * q - 2) * δ_max ≤ B ^ (2 * q - 2) * B :=
              mul_le_mul_of_nonneg_left hδB (by positivity)
          _ = B ^ (2 * q - 1) := by rw [← pow_succ]; congr 1; omega
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * q))) hδ
      linarith [show (2 : ℝ) ^ (2 * q) * B ^ (2 * q - 2) * δ_max ^ 2 =
        (2 : ℝ) ^ (2 * q) * (B ^ (2 * q - 2) * δ_max) * δ_max by ring]
    have h2q : (2 * (q : ℝ)) ≤ (2 : ℝ) ^ (2 * q) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 2 * q)).le
    have h4 : (2 * (q : ℝ)) * B ^ (2 * q - 1) * δ_max ≤
        (2 : ℝ) ^ (2 * q) * B ^ (2 * q - 1) * δ_max :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2q (pow_nonneg hB _)) hδ
    have htri := abs_sub_le ((w i + Δ i) ^ (2 * q) - w i ^ (2 * q))
      ((2 * (q : ℝ)) * w i ^ (2 * q - 1) * Δ i) 0
    simp only [sub_zero] at htri
    rw [pow_succ]; linarith
  have hS_le : S ≤ N' * B ^ (2 * q) := by
    calc S ≤ ∑ _i : Fin N, B ^ (2 * q) := Finset.sum_le_sum fun i _ ↦ by
            rw [pow_mul, ← sq_abs, ← pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i) _
      _ = (N : ℝ) * B ^ (2 * q) := by simp
      _ ≤ N' * B ^ (2 * q) := mul_le_mul_of_nonneg_right hN'_ge (by positivity)
  have hD_le : |D| ≤ (2 : ℝ) ^ (2 * q + 1) * N' * B ^ (2 * q - 1) * δ_max := by
    calc |D| ≤ ∑ i : Fin N, |(w i + Δ i) ^ (2 * q) - w i ^ (2 * q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, ((2 : ℝ) ^ (2 * q + 1) * B ^ (2 * q - 1) * δ_max) :=
          Finset.sum_le_sum fun i _ ↦ hdiff_i i
      _ = (N : ℝ) * ((2 : ℝ) ^ (2 * q + 1) * B ^ (2 * q - 1) * δ_max) := by simp
      _ ≤ N' * ((2 : ℝ) ^ (2 * q + 1) * B ^ (2 * q - 1) * δ_max) :=
          mul_le_mul_of_nonneg_right hN'_ge (by positivity)
      _ = (2 : ℝ) ^ (2 * q + 1) * N' * B ^ (2 * q - 1) * δ_max := by ring
  let M_out : ℝ := (2 : ℝ) ^ (2 * q + 1) * N' * B ^ (2 * q)
  have hS_M : |S| ≤ M_out := by
    rw [abs_of_nonneg hS_nn]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q + 1) := one_le_pow₀ (by norm_num)
    have hNB : 0 ≤ N' * B ^ (2 * q) :=
      mul_nonneg (le_trans zero_le_one (le_max_left 1 (N : ℝ))) (pow_nonneg hB (2 * q))
    have hmul := mul_le_mul_of_nonneg_right h1 hNB
    linarith [show (2 : ℝ) ^ (2 * q + 1) * (N' * B ^ (2 * q)) = M_out by dsimp only [M_out]; ring]
  have hD_M : |D| ≤ M_out := by
    have hpow : B ^ (2 * q - 1) * δ_max ≤ B ^ (2 * q) := by
      calc B ^ (2 * q - 1) * δ_max ≤ B ^ (2 * q - 1) * B :=
            mul_le_mul_of_nonneg_left hδB (by positivity)
        _ = B ^ (2 * q) := by rw [← pow_succ]; congr 1; omega
    calc |D| ≤ (2 : ℝ) ^ (2 * q + 1) * N' * (B ^ (2 * q - 1) * δ_max) := by linarith
      _ ≤ M_out := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hD_lin : |D - (2 * (q : ℝ)) * ∑ i : Fin N, w i ^ (2 * q - 1) * Δ i| ≤
      (2 : ℝ) ^ (2 * q) * N' * B ^ (2 * q - 2) * δ_max ^ 2 := by
    have heq : D - (2 * (q : ℝ)) * ∑ i : Fin N, w i ^ (2 * q - 1) * Δ i =
        ∑ i : Fin N, ((w i + Δ i) ^ (2 * q) - w i ^ (2 * q) -
          (2 * (q : ℝ)) * w i ^ (2 * q - 1) * Δ i) := by
      simp only [D, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_assoc]
    rw [heq]
    calc |∑ i : Fin N, _|
        ≤ ∑ _i : Fin N, ((2 : ℝ) ^ (2 * q) * B ^ (2 * q - 2) * δ_max ^ 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hinner i)
      _ = (N : ℝ) * ((2 : ℝ) ^ (2 * q) * B ^ (2 * q - 2) * δ_max ^ 2) := by simp
      _ ≤ N' * ((2 : ℝ) ^ (2 * q) * B ^ (2 * q - 2) * δ_max ^ 2) :=
          mul_le_mul_of_nonneg_right hN'_ge (by positivity)
      _ = (2 : ℝ) ^ (2 * q) * N' * B ^ (2 * q - 2) * δ_max ^ 2 := by ring
  have hlin_err : (s : ℝ) * S ^ (s - 1) *
      (D - (2 * (q : ℝ)) * ∑ i : Fin N, w i ^ (2 * q - 1) * Δ i) ≤
      (s : ℝ) * (2 : ℝ) ^ (2 * q) * N' ^ s * B ^ 126 * δ_max ^ 2 := by
    have hSs : S ^ (s - 1) ≤ N' ^ (s - 1) * B ^ (2 * q * (s - 1)) := by
      calc S ^ (s - 1) ≤ (N' * B ^ (2 * q)) ^ (s - 1) := pow_le_pow_left₀ hS_nn hS_le _
        _ = N' ^ (s - 1) * B ^ (2 * q * (s - 1)) := by rw [mul_pow, ← pow_mul]
    have h1 : (s : ℝ) * S ^ (s - 1) *
        (D - (2 * (q : ℝ)) * ∑ i : Fin N, w i ^ (2 * q - 1) * Δ i) ≤
        (s : ℝ) * (N' ^ (s - 1) * B ^ (2 * q * (s - 1))) *
          ((2 : ℝ) ^ (2 * q) * N' * B ^ (2 * q - 2) * δ_max ^ 2) :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hSs (by positivity)) hD_lin (abs_nonneg _)
          (by positivity))
    refine h1.trans_eq ?_
    have hN1 : N' ^ (s - 1) * N' = N' ^ s := by rw [← pow_succ]; congr 1; omega
    have hB1 : B ^ (2 * q * (s - 1)) * B ^ (2 * q - 2) = B ^ 126 := by
      rw [← pow_add]; congr 1
      have hmul : 2 * q * (s - 1) + 2 * q = 2 * q * s := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
      omega
    calc (s : ℝ) * (N' ^ (s - 1) * B ^ (2 * q * (s - 1))) *
            ((2 : ℝ) ^ (2 * q) * N' * B ^ (2 * q - 2) * δ_max ^ 2)
        = (s : ℝ) * (2 : ℝ) ^ (2 * q) * (N' ^ (s - 1) * N') *
            (B ^ (2 * q * (s - 1)) * B ^ (2 * q - 2)) * δ_max ^ 2 := by ring
      _ = _ := by rw [hN1, hB1]
  have hout_err : (S + D) ^ s - S ^ s - (s : ℝ) * S ^ (s - 1) * D ≤
      (2 : ℝ) ^ (s + (2 * q + 1) * s) * N' ^ s * B ^ 126 * δ_max ^ 2 := by
    by_cases hs1 : s = 1
    · subst hs1
      simp only [pow_one, add_sub_cancel_left, Nat.cast_one, tsub_self, pow_zero, mul_one, one_mul,
        sub_self]
      positivity
    · have hs2 : 2 ≤ s := by omega
      have hD2 : D ^ 2 ≤ ((2 : ℝ) ^ (2 * q + 1) * N' * B ^ (2 * q - 1) * δ_max) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD_le 2
      have h1 := (le_abs_self _).trans ((pow_add_sub_linear_le s (by positivity) hS_M hD_M).trans
        (mul_le_mul_of_nonneg_left hD2 (by positivity)))
      refine h1.trans_eq ?_
      have h2 :
          (2 : ℝ) ^ s * ((2 : ℝ) ^ (2 * q + 1)) ^ (s - 2) * ((2 : ℝ) ^ (2 * q + 1)) ^ 2 =
          (2 : ℝ) ^ (s + (2 * q + 1) * s) := by
        rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add, ← pow_add]; congr 1
        have : (2 * q + 1) * (s - 2) + (2 * q + 1) * 2 = (2 * q + 1) * s := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hs2]
        omega
      have hN2 : N' ^ (s - 2) * N' ^ 2 = N' ^ s := by rw [← pow_add]; congr 1; omega
      have hB2 : (B ^ (2 * q)) ^ (s - 2) * (B ^ (2 * q - 1)) ^ 2 = B ^ 126 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
        have hmul : 2 * q * (s - 2) + 2 * q * 2 = 2 * q * s := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hs2]
        have hsub : (2 * q - 1) * 2 + 2 = 2 * q * 2 := by omega
        omega
      dsimp only [M_out]; simp only [mul_pow]
      calc (2 : ℝ) ^ s * (((2 : ℝ) ^ (2 * q + 1)) ^ (s - 2) * N' ^ (s - 2) *
              (B ^ (2 * q)) ^ (s - 2)) *
              (((2 : ℝ) ^ (2 * q + 1)) ^ 2 * N' ^ 2 * (B ^ (2 * q - 1)) ^ 2 * δ_max ^ 2)
          = ((2 : ℝ) ^ s * ((2 : ℝ) ^ (2 * q + 1)) ^ (s - 2) * ((2 : ℝ) ^ (2 * q + 1)) ^ 2) *
              (N' ^ (s - 2) * N' ^ 2) * ((B ^ (2 * q)) ^ (s - 2) * (B ^ (2 * q - 1)) ^ 2) *
              δ_max ^ 2 := by ring
        _ = _ := by rw [h2, hN2, hB2]
  have hconst : (s : ℝ) * (2 : ℝ) ^ (2 * q) + (2 : ℝ) ^ (s + (2 * q + 1) * s) ≤
      2 * (2 : ℝ) ^ 256 := by
    have hs64 : s ≤ 64 := by nlinarith
    have h2q128 : 2 * q ≤ 128 := by nlinarith
    have hnat : s * 2 ^ (2 * q) + 2 ^ (s + (2 * q + 1) * s) ≤ 2 * 2 ^ 256 := by
      have ha : s * 2 ^ (2 * q) ≤ 2 ^ 256 := by
        calc s * 2 ^ (2 * q) ≤ 2 ^ 6 * 2 ^ 128 :=
              Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) h2q128)
          _ = 2 ^ 134 := by rw [← pow_add]
          _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) (by omega)
      have hb : 2 ^ (s + (2 * q + 1) * s) ≤ 2 ^ 256 :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      omega
    exact_mod_cast hnat
  have hSD : dysonMomentPow q s (fun i ↦ w i + Δ i) = (S + D) ^ s := by
    rw [dysonMomentPow_def]; congr 1; simp only [S, D, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hSD, dysonMomentPow_def]
  change (S + D) ^ s - S ^ s ≤ _
  have hsplit : (S + D) ^ s - S ^ s =
      2 * (q : ℝ) * (s : ℝ) * S ^ (s - 1) * (∑ i : Fin N, w i ^ (2 * q - 1) * Δ i) +
      (s : ℝ) * S ^ (s - 1) * (D - (2 * (q : ℝ)) * ∑ i : Fin N, w i ^ (2 * q - 1) * Δ i) +
      ((S + D) ^ s - S ^ s - (s : ℝ) * S ^ (s - 1) * D) := by ring
  rw [hsplit]
  have hcomb : ((s : ℝ) * (2 : ℝ) ^ (2 * q) + (2 : ℝ) ^ (s + (2 * q + 1) * s)) *
      (N' ^ s * B ^ 126 * δ_max ^ 2) ≤ (2 * (2 : ℝ) ^ 256) * (N' ^ s * B ^ 126 * δ_max ^ 2) :=
    mul_le_mul_of_nonneg_right hconst (by positivity)
  linarith

/-- `dysonMomentPow q s w` is always nonnegative. -/
theorem dysonMomentPow_nonneg {N : ℕ} (q s : ℕ) (w : Fin N → ℝ) :
    0 ≤ dysonMomentPow q s w := by
  rw [dysonMomentPow_def]
  exact pow_nonneg
    (Finset.sum_nonneg fun i _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q) s

/-- Operator-norm upper bounds on `dysonMomentPow q s` and its square when `2 * q * s = 128`. -/
theorem dysonMomentPow_le_norm_pow {N q s : ℕ} (hqs : 2 * q * s = 128)
    {H W : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian) (hW : W.IsHermitian) :
    dysonMomentPow q s (fun i ↦ realSortedEigenvalues H i - realSortedEigenvalues W i) ≤
      (N : ℝ) ^ s * (2 : ℝ) ^ 128 * (‖H‖ ^ 128 + ‖W‖ ^ 128) ∧
    (dysonMomentPow q s (fun i ↦ realSortedEigenvalues H i - realSortedEigenvalues W i)) ^ 2 ≤
      (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * (‖H‖ ^ 256 + ‖W‖ ^ 256) := by
  have h1 (i : Fin N) :
      |realSortedEigenvalues H i - realSortedEigenvalues W i| ≤ ‖H‖ + ‖W‖ :=
    (abs_sub _ _).trans (add_le_add (abs_realSortedEigenvalues_le_norm hH i)
      (abs_realSortedEigenvalues_le_norm hW i))
  have hF : dysonMomentPow q s (fun i ↦ realSortedEigenvalues H i - realSortedEigenvalues W i) ≤
      (N : ℝ) ^ s * (‖H‖ + ‖W‖) ^ 128 := by
    rw [dysonMomentPow_def]
    have hsum : ∑ i : Fin N, (realSortedEigenvalues H i - realSortedEigenvalues W i) ^ (2 * q) ≤
        (N : ℝ) * (‖H‖ + ‖W‖) ^ (2 * q) := by
      calc ∑ i : Fin N, (realSortedEigenvalues H i - realSortedEigenvalues W i) ^ (2 * q)
          ≤ ∑ _i : Fin N, (‖H‖ + ‖W‖) ^ (2 * q) := Finset.sum_le_sum fun i _ ↦ by
              rw [pow_mul, ← sq_abs, ← pow_mul]
              exact pow_le_pow_left₀ (abs_nonneg _) (h1 i) _
        _ = (N : ℝ) * (‖H‖ + ‖W‖) ^ (2 * q) := by simp
    calc (∑ i : Fin N, (realSortedEigenvalues H i - realSortedEigenvalues W i) ^ (2 * q)) ^ s
        ≤ ((N : ℝ) * (‖H‖ + ‖W‖) ^ (2 * q)) ^ s := pow_le_pow_left₀
            (Finset.sum_nonneg fun i _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) hsum s
      _ = (N : ℝ) ^ s * (‖H‖ + ‖W‖) ^ 128 := by rw [mul_pow, ← pow_mul, hqs]
  have hadd (k : ℕ) :
      (‖H‖ + ‖W‖) ^ k ≤ (2 : ℝ) ^ k * (‖H‖ ^ k + ‖W‖ ^ k) := by
    calc (‖H‖ + ‖W‖) ^ k ≤ (2 * max ‖H‖ ‖W‖) ^ k :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [le_max_left ‖H‖ ‖W‖, le_max_right ‖H‖ ‖W‖]) k
      _ = (2 : ℝ) ^ k * (max ‖H‖ ‖W‖) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (‖H‖ ^ k + ‖W‖ ^ k) := mul_le_mul_of_nonneg_left (by
          rcases le_total ‖H‖ ‖W‖ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg H) k]
          · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg W) k]) (by positivity)
  refine ⟨hF.trans
    ((mul_le_mul_of_nonneg_left (hadd 128) (by positivity)).trans_eq (by ring)), ?_⟩
  calc (dysonMomentPow q s _) ^ 2 ≤ ((N : ℝ) ^ s * (‖H‖ + ‖W‖) ^ 128) ^ 2 :=
        pow_le_pow_left₀ (dysonMomentPow_nonneg _ _ _) hF 2
    _ = (N : ℝ) ^ (2 * s) * (‖H‖ + ‖W‖) ^ 256 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, show s * 2 = 2 * s by omega]
    _ ≤ (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * (‖H‖ ^ 256 + ‖W‖ ^ 256) :=
        (mul_le_mul_of_nonneg_left (hadd 256) (by positivity)).trans_eq (by ring)

private lemma abs_pow_sub_pow_le {n : ℕ} (hn : 1 ≤ n) {x y R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hx : |x| ≤ R) (hy : |y| ≤ R) (hxy : |x - y| ≤ δ) :
    |x ^ n - y ^ n| ≤ (n : ℝ) * R ^ (n - 1) * δ := by
  rw [show x ^ n - y ^ n = (x - y) * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j) by
    rw [mul_comm]; exact (geom_sum₂_mul x y n).symm, abs_mul]
  have hsum : |∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)| ≤ (n : ℝ) * R ^ (n - 1) := by
    calc |∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)|
        ≤ ∑ j ∈ Finset.range n, |x ^ j * y ^ (n - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, R ^ (n - 1) := Finset.sum_le_sum fun j hj ↦ by
          have hjlt : j < n := Finset.mem_range.mp hj
          rw [abs_mul, abs_pow, abs_pow]
          calc |x| ^ j * |y| ^ (n - 1 - j) ≤ R ^ j * R ^ (n - 1 - j) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
                  (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity) (by positivity)
            _ = R ^ (n - 1) := by rw [← pow_add]; congr 1; omega
      _ = (n : ℝ) * R ^ (n - 1) := by simp
  exact (mul_le_mul hxy hsum (abs_nonneg _) hδ).trans_eq (by ring)

/-- Lipschitz bound on `dysonMomentPow q s` under uniform coordinate perturbations. -/
theorem dysonMomentPow_weyl_diff_le {N q s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hqs : 2 * q * s = 128) {w w' : Fin N → ℝ} {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hw : ∀ i, |w i| ≤ R) (hw' : ∀ i, |w' i| ≤ R)
    (hdiff : ∀ i, |w' i - w i| ≤ δ) :
    |dysonMomentPow q s w' - dysonMomentPow q s w| ≤
      128 * (max 1 (N : ℝ)) ^ s * R ^ 127 * δ := by
  let N' : ℝ := max 1 (N : ℝ)
  have hN'_ge : (N : ℝ) ≤ N' := le_max_right _ _
  have hS_bd (v : Fin N → ℝ) (hv : ∀ i, |v i| ≤ R) :
      |∑ i : Fin N, v i ^ (2 * q)| ≤ N' * R ^ (2 * q) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)]
    calc ∑ i : Fin N, v i ^ (2 * q)
        ≤ ∑ _i : Fin N, R ^ (2 * q) := Finset.sum_le_sum fun i _ ↦ by
            rw [pow_mul, ← sq_abs, ← pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) _
      _ = (N : ℝ) * R ^ (2 * q) := by simp
      _ ≤ N' * R ^ (2 * q) := mul_le_mul_of_nonneg_right hN'_ge (by positivity)
  have hSS' : |(∑ i : Fin N, w' i ^ (2 * q)) - ∑ i : Fin N, w i ^ (2 * q)| ≤
      N' * ((2 * (q : ℝ)) * R ^ (2 * q - 1) * δ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin N, |w' i ^ (2 * q) - w i ^ (2 * q)|
        ≤ ∑ _i : Fin N, ((2 * (q : ℝ)) * R ^ (2 * q - 1) * δ) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa [Nat.cast_mul, Nat.cast_ofNat] using
                abs_pow_sub_pow_le (by omega : 1 ≤ 2 * q) hR hδ (hw' i) (hw i) (hdiff i)
      _ = (N : ℝ) * ((2 * (q : ℝ)) * R ^ (2 * q - 1) * δ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hN'_ge (by positivity)
  rw [dysonMomentPow_def, dysonMomentPow_def]
  refine (abs_pow_sub_pow_le hs (by positivity) (by positivity)
    (hS_bd w' hw') (hS_bd w hw) hSS').trans_eq ?_
  have hN1 : N' ^ (s - 1) * N' = N' ^ s := by rw [← pow_succ]; congr 1; omega
  have hR1 : (R ^ (2 * q)) ^ (s - 1) * R ^ (2 * q - 1) = R ^ 127 := by
    rw [← pow_mul, ← pow_add]; congr 1
    have hmul : 2 * q * (s - 1) + 2 * q = 2 * q * s := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
    omega
  have hc : (s : ℝ) * (2 * (q : ℝ)) = 128 := by
    exact_mod_cast (by nlinarith : s * (2 * q) = 128)
  rw [mul_pow]
  calc (s : ℝ) * (N' ^ (s - 1) * (R ^ (2 * q)) ^ (s - 1)) *
          (N' * (2 * ↑q * R ^ (2 * q - 1) * δ))
      = ((s : ℝ) * (2 * (q : ℝ))) * (N' ^ (s - 1) * N') *
          ((R ^ (2 * q)) ^ (s - 1) * R ^ (2 * q - 1)) * δ := by ring
    _ = 128 * N' ^ s * R ^ 127 * δ := by rw [hc, hN1, hR1]

/-- Dyadic monotonicity `Φ_{2q, s}(w) ≤ Φ_{q, 2s}(w)` between consecutive Moser scales. -/
theorem dysonMomentPow_le_prev {N q s : ℕ} (w : Fin N → ℝ) :
    dysonMomentPow (2 * q) s w ≤ dysonMomentPow q (2 * s) w := by
  rw [dysonMomentPow_def, dysonMomentPow_def]
  have hsum : ∑ i : Fin N, w i ^ (2 * (2 * q)) ≤ (∑ i : Fin N, w i ^ (2 * q)) ^ 2 := by
    rw [show ∑ i : Fin N, w i ^ (2 * (2 * q)) = ∑ i : Fin N, (w i ^ (2 * q)) ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul]; congr 1; ring]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) hsum s).trans_eq (by rw [← pow_mul])

/-- Cauchy–Schwarz inequality for set integrals: `∫_E f ≤ √(∫ f²) √(μ(E))`. -/
theorem setIntegral_le_sqrt_mul_sqrt_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    ∫ ω in E, f ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (μ.real E) := by
  have hstep (t : ℝ) (ht : 0 < t) :
      ∫ ω in E, f ω ∂μ ≤
        (1 / (2 * t)) * (∫ ω, f ω ^ 2 ∂μ) + (t / 2) * μ.real E := by
    have hpt (ω : Ω) : E.indicator f ω ≤
        (1 / (2 * t)) * f ω ^ 2 + (t / 2) * E.indicator (fun _ ↦ (1 : ℝ)) ω := by
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω, mul_one]
        have : f ω * (2 * t) ≤ f ω ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (f ω - t)]
        have hdiv := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * t)
        have h1 : f ω * (2 * t) / (2 * t) = f ω := mul_div_cancel_right₀ _ (by positivity)
        have h2 : (f ω ^ 2 + t ^ 2) / (2 * t) = (1 / (2 * t)) * f ω ^ 2 + t / 2 := by
          field_simp [ht.ne']
        linarith
      · simp only [Set.indicator_of_notMem hω, mul_zero, add_zero]
        exact mul_nonneg (by positivity) (sq_nonneg _)
    have hmono := integral_mono (hf.indicator hE)
      ((hf2.const_mul _).add (((integrable_const (1 : ℝ)).indicator hE).const_mul _)) hpt
    have hadd := integral_add (hf2.const_mul (1 / (2 * t)))
      (((integrable_const (1 : ℝ)).indicator hE).const_mul (t / 2))
    rw [integral_indicator hE] at hmono
    rw [integral_const_mul, integral_const_mul, integral_indicator hE, setIntegral_const,
      smul_eq_mul, mul_one] at hadd
    exact hmono.trans_eq hadd
  set A := ∫ ω, f ω ^ 2 ∂μ; set B := μ.real E
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
  by_cases hB0 : B = 0
  · have hμ0 : μ E = 0 :=
      ((ENNReal.toReal_eq_zero_iff (μ E)).mp hB0).resolve_right (measure_ne_top _ _)
    rw [hB0, Real.sqrt_zero, mul_zero, Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure]
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hpos; push Not at hpos
    have hle := hstep ((∫ ω in E, f ω ∂μ) / B) (div_pos hpos hB_pos)
    rw [hA0, mul_zero, zero_add] at hle
    have hsimp : (∫ ω in E, f ω ∂μ) / B / 2 * B = (∫ ω in E, f ω ∂μ) / 2 := by
      field_simp [hB_pos.ne']
    linarith
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  let t := Real.sqrt (A / B); have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hA_pos hB_pos)
  refine (hstep t ht).trans_eq ?_
  have hAB : A = t ^ 2 * B := by
    dsimp only [t]; rw [Real.sq_sqrt (div_nonneg hA_nn hB_nn)]; field_simp [hB_pos.ne']
  have hsimp : (1 / (2 * t)) * A + t / 2 * B = t * B := by
    rw [hAB]; field_simp [ht.ne']; ring
  rw [hsimp]
  dsimp only [t]
  calc Real.sqrt (A / B) * B
      = Real.sqrt A / Real.sqrt B * (Real.sqrt B * Real.sqrt B) := by
          rw [Real.sqrt_div hA_nn, Real.mul_self_sqrt hB_nn]
    _ = Real.sqrt A * Real.sqrt B := by field_simp [(Real.sqrt_pos.mpr hB_pos).ne']


/-- Sharp Taylor bounds on the discrete OU coefficients `α = e^(-h/2)`, `β = √(1 - e^(-h))`,
and `ε = β / α` for `0 < h ≤ 1`. -/
theorem exp_step_bounds {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    let α := Real.exp (-h / 2)
    let β := Real.sqrt (1 - Real.exp (-h))
    let ε := β / α
    (0 < α ∧ α ≤ 1) ∧
    (0 ≤ 1 - α ∧ 1 - α ≤ h / 2 ∧ |α - 1 + h / 2| ≤ h ^ 2 / 4) ∧
    (0 ≤ β ∧ β ≤ Real.sqrt h) ∧
    (0 ≤ ε ∧ ε ≤ 2 * Real.sqrt h ∧ ε ^ 2 ≤ 2 * h ∧ |α * ε ^ 2 - h| ≤ h ^ 2) := by
  intro α β ε
  have hα_pos : 0 < α := Real.exp_pos _
  have hα_le1 : α ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1mα_le : 1 - α ≤ h / 2 := by linarith [Real.add_one_le_exp (-h / 2)]
  have hα_quad : |α - 1 + h / 2| ≤ h ^ 2 / 4 := by
    have h1 := Real.exp_bound (x := -h / 2) (n := 2)
      (by rw [abs_of_nonpos (by linarith)]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at h1
    rw [abs_of_nonpos (by linarith : -h / 2 ≤ 0)] at h1
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (-h / 2)])]
    nlinarith [(abs_le.mp h1).2]
  have h1me_nn : 0 ≤ 1 - Real.exp (-h) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -h ≤ 0)]
  have hβ_le : β ≤ Real.sqrt h := Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (-h)])
  have hε_sq : ε ^ 2 = Real.exp h - 1 := by
    dsimp only [ε, β, α]
    rw [div_pow, Real.sq_sqrt h1me_nn, ← Real.exp_natCast_mul, show (2 : ℕ) * (-h / 2) = -h by ring,
      sub_div, div_self (Real.exp_pos _).ne', one_div, ← Real.exp_neg, neg_neg]
  have heh_le : Real.exp h - 1 ≤ 2 * h := by
    have h1 := Real.exp_bound (x := h) (n := 1) (by rw [abs_of_pos hh0]; exact hh1) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one, abs_of_pos hh0, Nat.succ_eq_add_one, Nat.reduceAdd,
      Nat.cast_ofNat] at h1
    linarith [(abs_le.mp h1).2]
  have hε_le : ε ≤ 2 * Real.sqrt h := le_of_sq_le_sq
    (by rw [hε_sq, mul_pow, Real.sq_sqrt hh0.le]; nlinarith) (by positivity)
  have hαε2_err : |α * ε ^ 2 - h| ≤ h ^ 2 := by
    rw [show α * ε ^ 2 = Real.exp (h / 2) - Real.exp (-h / 2) by
      rw [hε_sq]; dsimp only [α]; rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
    have hpos_bd := Real.exp_bound (x := h / 2) (n := 2)
      (by rw [abs_of_pos (by linarith)]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat,
      abs_of_pos (by linarith : 0 < h / 2)] at hpos_bd
    have h1 := abs_le.mp hpos_bd; have h2 := abs_le.mp hα_quad; dsimp only [α] at h2
    rw [abs_le]; constructor <;> nlinarith
  exact ⟨⟨hα_pos, hα_le1⟩, ⟨by linarith, h1mα_le, hα_quad⟩,
    ⟨Real.sqrt_nonneg _, hβ_le⟩,
    ⟨div_nonneg (Real.sqrt_nonneg _) hα_pos.le, hε_le, by linarith, hαε2_err⟩⟩

/-- Sub-polynomial upper bound `log(1/h) + 2 ≤ 2002 * h^(-1/2000)` for `0 < h ≤ 1`. -/
theorem log_inv_add_two_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    Real.log (1 / h) + 2 ≤ 2002 * h ^ (-(1 : ℝ) / 2000) := by
  have hx : 0 < 1 / h := div_pos zero_lt_one hh0
  have hlog : Real.log (1 / h) ≤ 2000 * (1 / h) ^ ((1 : ℝ) / 2000) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ((1 : ℝ) / 2000))
    rw [Real.log_rpow hx] at h1; linarith
  have h1 : 1 ≤ (1 / h) ^ ((1 : ℝ) / 2000) :=
    Real.one_le_rpow ((one_le_div hh0).mpr hh1) (by norm_num)
  rw [show h ^ (-(1 : ℝ) / 2000) = (1 / h) ^ ((1 : ℝ) / 2000) by
    rw [one_div, Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le]; congr 1; ring]
  linarith

/-- Subadditivity of `x ↦ x^(1/128)` on `[0, ∞)`. -/
theorem rpow_inv128_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ ((1 : ℝ) / 128) ≤ u ^ ((1 : ℝ) / 128) + v ^ ((1 : ℝ) / 128) := by
  have ha := Real.rpow_nonneg hu ((1 : ℝ) / 128); have hb := Real.rpow_nonneg hv ((1 : ℝ) / 128)
  have h128 : u + v ≤ (u ^ ((1 : ℝ) / 128) + v ^ ((1 : ℝ) / 128)) ^ (128 : ℕ) := by
    have hge : (u ^ ((1 : ℝ) / 128)) ^ (128 : ℕ) + (v ^ ((1 : ℝ) / 128)) ^ (128 : ℕ) ≤
        (u ^ ((1 : ℝ) / 128) + v ^ ((1 : ℝ) / 128)) ^ (128 : ℕ) := by
      rw [add_pow, ← Finset.add_sum_erase _ _ (by simp : 0 ∈ Finset.range 129),
        ← Finset.add_sum_erase _ _ (by simp : 128 ∈ (Finset.range 129).erase 0)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.sub_self, Nat.choose_self]
      have hnn : 0 ≤ ∑ x ∈ ((Finset.range 129).erase 0).erase 128,
          (u ^ ((1 : ℝ) / 128)) ^ x * (v ^ ((1 : ℝ) / 128)) ^ (128 - x) * ↑((128).choose x) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hu1 : (u ^ ((1 : ℝ) / 128)) ^ (128 : ℕ) = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
    have hv1 : (v ^ ((1 : ℝ) / 128)) ^ (128 : ℕ) = v := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num
    rwa [hu1, hv1] at hge
  calc (u + v) ^ ((1 : ℝ) / 128)
      ≤ ((u ^ ((1 : ℝ) / 128) + v ^ ((1 : ℝ) / 128)) ^ (128 : ℕ)) ^ ((1 : ℝ) / 128) :=
        Real.rpow_le_rpow (add_nonneg hu hv) h128 (by norm_num)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg ha hb)]; norm_num

/-- `L¹`–`L¹²⁸` Jensen bound: `E[|f|] ≤ B^(1/128)` whenever `E[|f|^128] ≤ B`. -/
theorem integral_abs_le_rpow_128 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : Integrable (fun ω ↦ |f ω|) μ) (hf128 : Integrable (fun ω ↦ |f ω| ^ 128) μ)
    (hbd : ∫ ω, |f ω| ^ 128 ∂μ ≤ B) : ∫ ω, |f ω| ∂μ ≤ B ^ ((1 : ℝ) / 128) := by
  let t : ℝ := B ^ ((1 : ℝ) / 128); have ht : 0 < t := Real.rpow_pos_of_pos hB _
  have hpt (ω : Ω) :
      |f ω| ≤ (1 / 128 : ℝ) * (|f ω| ^ 128 / t ^ 127) + (127 / 128 : ℝ) * t := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (show (0 : ℝ) ≤ 1 / 128 by norm_num)
      (show (0 : ℝ) ≤ 127 / 128 by norm_num)
      (show 0 ≤ |f ω| ^ 128 / t ^ 127 by positivity) ht.le (by norm_num)
    rwa [show (|f ω| ^ 128 / t ^ 127) ^ ((1 : ℝ) / 128) * t ^ ((127 : ℝ) / 128) = |f ω| by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast |f ω|,
        ← Real.rpow_natCast t, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul ht.le]
      norm_num
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']] at hgm
  have hle := integral_mono hf (((hf128.div_const _).const_mul _).add (integrable_const _)) hpt
  have hadd := integral_add ((hf128.div_const (t ^ 127)).const_mul (1 / 128 : ℝ))
    (integrable_const ((127 / 128 : ℝ) * t) (μ := μ))
  rw [integral_const_mul, integral_div, integral_const, probReal_univ, one_smul] at hadd
  have hle' := hle.trans_eq hadd
  have hBt : B / t ^ 127 = t := by
    have ht128 : t ^ 128 = B := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]; norm_num
    rw [← ht128, show t ^ 128 = t ^ 127 * t by ring,
      mul_div_cancel_left₀ _ (pow_ne_zero 127 ht.ne')]
  have hdiv := div_le_div_of_nonneg_right hbd (by positivity : (0 : ℝ) ≤ t ^ 127)
  rw [hBt] at hdiv; linarith

/-- Odd-symmetry cancellation of the norm-truncated third-order Rayleigh–Schrödinger term. -/
theorem integral_rsThird_indicator_zero {N : ℕ} (lam : Fin N → ℝ) (R : ℝ) (i : Fin N) :
    ∫ g, ({A : Matrix (Fin N) (Fin N) ℝ | ‖A‖ ≤ R}).indicator
      (fun A ↦ rsThird lam A i) (goeScaledMatrix N g) ∂gaussianMatrixMeasure N = 0 := by
  let S : Set (Matrix (Fin N) (Fin N) ℝ) := {A | ‖A‖ ≤ R}
  let φ : Matrix (Fin N) (Fin N) ℝ → ℝ := S.indicator (fun A ↦ rsThird lam A i)
  have hφ_m : Measurable φ := by
    refine Measurable.indicator ?_ (measurableSet_le continuous_norm.measurable measurable_const)
    rw [show (fun A : Matrix (Fin N) (Fin N) ℝ ↦ rsThird lam A i) =
        fun A ↦ ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          A i j * (A j k - (if j = k then A i i else 0)) * A k i /
            ((lam i - lam j) * (lam i - lam k)) from funext fun A ↦ rsThird_def lam A i]
    refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
    have hm (a b : Fin N) : Measurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦ A a b) :=
      (measurable_pi_apply b).comp (measurable_pi_apply a)
    have hsub : Measurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦
        A j k - (if j = k then A i i else 0)) := by
      split_ifs
      · exact (hm j k).sub (hm i i)
      · exact (hm j k).sub measurable_const
    exact (((hm i j).mul hsub).mul (hm k i)).div_const _
  have hodd (A : Matrix (Fin N) (Fin N) ℝ) : φ (-A) = -φ A := by
    dsimp only [φ]; by_cases hA : A ∈ S
    · rw [Set.indicator_of_mem (by simpa [S] using hA), Set.indicator_of_mem hA, rsThird_neg]
    · rw [Set.indicator_of_notMem (by simpa [S] using hA), Set.indicator_of_notMem hA, neg_zero]
  have heq : ∫ g, φ (goeScaledMatrix N g) ∂gaussianMatrixMeasure N =
      -∫ g, φ (goeScaledMatrix N g) ∂gaussianMatrixMeasure N := by
    calc ∫ g, φ (goeScaledMatrix N g) ∂gaussianMatrixMeasure N
        = ∫ A, φ A ∂((gaussianMatrixMeasure N).map (goeScaledMatrix N)) :=
          (integral_map (measurable_goeScaledMatrix N).aemeasurable hφ_m.aestronglyMeasurable).symm
      _ = ∫ A, φ A ∂((gaussianMatrixMeasure N).map (fun g ↦ -goeScaledMatrix N g)) := by
          rw [map_neg_goeScaledMatrix]
      _ = ∫ g, φ (-goeScaledMatrix N g) ∂gaussianMatrixMeasure N :=
          integral_map (measurable_goeScaledMatrix N).neg.aemeasurable hφ_m.aestronglyMeasurable
      _ = -∫ g, φ (goeScaledMatrix N g) ∂gaussianMatrixMeasure N := by
          simp_rw [hodd]; exact integral_neg _
  linarith

/-- Exact GOE expectation of the second-order Rayleigh–Schrödinger coefficient. -/
theorem integral_rsSecond_eq_sum_inv {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℝ) (i : Fin N) :
    Integrable (fun g ↦ rsSecond lam (goeScaledMatrix N g) i) (gaussianMatrixMeasure N) ∧
    ∫ g, rsSecond lam (goeScaledMatrix N g) i ∂gaussianMatrixMeasure N =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹ := by
  have hint_sq (j : Fin N) :
      Integrable (fun g ↦ (goeScaledMatrix N g i j) ^ 2) (gaussianMatrixMeasure N) := by
    obtain ⟨_, _, ⟨hi2, _⟩, _⟩ :=
      coupledOU_l2_opNorm_moments (N := N) 2 (S₀ := 0) zero_lt_one
        (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    refine hi2.mono' (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_goeScaledMatrix N))).pow_const 2).aestronglyMeasurable (.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm (goeScaledMatrix N g) i j) 2
  rw [show (fun g ↦ rsSecond lam (goeScaledMatrix N g) i) =
      fun g ↦ ∑ j ∈ Finset.univ.erase i, (goeScaledMatrix N g i j) ^ 2 / (lam i - lam j) from
    funext fun g ↦ rsSecond_def lam _ i]
  refine ⟨integrable_finsetSum _ fun j _ ↦ (hint_sq j).div_const _, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ (hint_sq j).div_const _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_div, (goeScaledMatrix_entry_moments hN i j).2,
    ite_eq_right (Finset.ne_of_mem_erase hj).symm]; ring

/-- Diagonalization identity reducing one coupled OU step to `diagonal(λ) + (β/α) G`. -/
theorem realSortedEigenvalues_ou_step_eq {N : ℕ} {A G : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hG : G.IsHermitian) (hstrict : StrictAnti (realSortedEigenvalues A))
    {α β : ℝ} (hα : 0 < α) (i : Fin N) :
    realSortedEigenvalues
      (α • A + β • (measurableEigenbasis A * G * (measurableEigenbasis A)ᵀ)) i =
      α * realSortedEigenvalues
        (Matrix.diagonal (realSortedEigenvalues A) + (β / α) • G) i := by
  let U := measurableEigenbasis A
  obtain ⟨hUtU, hdiag⟩ := measurableEigenbasis_diag hA hstrict
  have hAt : Aᵀ = A := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA
  have hGt : Gᵀ = G := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hG
  have hstep_h : (α • A + β • (U * G * Uᵀ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, hAt, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hGt, Matrix.mul_assoc]
  have hconj : Uᵀ * (α • A + β • (U * G * Uᵀ)) * (Uᵀ)ᵀ =
      α • (Matrix.diagonal (realSortedEigenvalues A) + (β / α) • G) := by
    rw [Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hdiag, smul_add, smul_smul,
      mul_div_cancel₀ _ hα.ne']
    congr 2
    calc Uᵀ * (U * G * Uᵀ) * U = (Uᵀ * U) * G * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = G := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have h1 := congrFun (realSortedEigenvalues_conj_orthogonal hstep_h
    (orthogonal_transpose_mem (measurableEigenbasis_mem_orthogonalGroup A))) i
  rw [hconj] at h1; rw [← h1]
  exact realSortedEigenvalues_smul_of_nonneg (isHermitian_diagonal_add_smul _ hG _) hα.le i

private lemma strictAnti_of_antitone_gap {N : ℕ} {lam : Fin N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hanti : Antitone lam) (hgap : ∀ i j : Fin N, i ≠ j → δ ≤ |lam i - lam j|) :
    StrictAnti lam := fun i j hij ↦ by
  have hle : lam j ≤ lam i := hanti hij.le
  have hne : lam i ≠ lam j := fun heq ↦ by
    have := hgap i j hij.ne; rw [heq, sub_self, abs_zero] at this; linarith
  exact lt_of_le_of_ne hle hne.symm

private lemma measurable_rsThird_goe {N : ℕ} (lam : Fin N → ℝ) (i : Fin N) :
    Measurable (fun g ↦ rsThird lam (goeScaledMatrix N g) i) := by
  rw [show (fun g ↦ rsThird lam (goeScaledMatrix N g) i) =
      fun g ↦ ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        goeScaledMatrix N g i j *
          (goeScaledMatrix N g j k - (if j = k then goeScaledMatrix N g i i else 0)) *
          goeScaledMatrix N g k i / ((lam i - lam j) * (lam i - lam k)) from
    funext fun g ↦ rsThird_def lam _ i]
  refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
  have hm (a b : Fin N) : Measurable (fun g ↦ goeScaledMatrix N g a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_goeScaledMatrix N))
  have hsub : Measurable (fun g ↦
      goeScaledMatrix N g j k - (if j = k then goeScaledMatrix N g i i else 0)) := by
    split_ifs
    · exact (hm j k).sub (hm i i)
    · exact (hm j k).sub measurable_const
  exact (((hm i j).mul hsub).mul (hm k i)).div_const _

private lemma abs_setIntegral_rsSecond_compl_le {N : ℕ} (hN : 1 ≤ N) {lam : Fin N → ℝ}
    {δ R M_4 : ℝ} (hδ : 0 < δ) (hgap : ∀ i j : Fin N, i ≠ j → δ ≤ |lam i - lam j|)
    (hM4 : ∫ g, ‖goeScaledMatrix N g‖ ^ 4 ∂gaussianMatrixMeasure N ≤ M_4) (i : Fin N) :
    |∫ g in {g | ‖goeScaledMatrix N g‖ ≤ R}, rsSecond lam (goeScaledMatrix N g) i
        ∂gaussianMatrixMeasure N -
      (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹| ≤
      Real.sqrt M_4 *
        Real.sqrt ((gaussianMatrixMeasure N).real {g | R < ‖goeScaledMatrix N g‖}) / δ := by
  let μG := gaussianMatrixMeasure N
  let S : Set (Fin N × Fin N → ℝ) := {g | ‖goeScaledMatrix N g‖ ≤ R}
  have hSm : MeasurableSet S := measurableSet_le
    (continuous_norm.measurable.comp (measurable_goeScaledMatrix N)) measurable_const
  have hSc : Sᶜ = {g | R < ‖goeScaledMatrix N g‖} := by ext g; simp [S]
  obtain ⟨hrs_int, hrs_eq⟩ := integral_rsSecond_eq_sum_inv hN lam i
  have hsub_eq : (∫ g in S, rsSecond lam (goeScaledMatrix N g) i ∂μG) -
      (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹ =
      -(∫ g in Sᶜ, rsSecond lam (goeScaledMatrix N g) i ∂μG) := by
    linarith [integral_add_compl hSm hrs_int, hrs_eq]
  rw [hsub_eq, abs_neg]
  obtain ⟨_, _, ⟨hi2, _⟩, _⟩ :=
    coupledOU_l2_opNorm_moments (N := N) 2 (S₀ := 0) zero_lt_one
      (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
  obtain ⟨_, _, ⟨hi4, _⟩, _⟩ :=
    coupledOU_l2_opNorm_moments (N := N) 4 (S₀ := 0) zero_lt_one
      (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
  have hnorm_le : |∫ g in Sᶜ, rsSecond lam (goeScaledMatrix N g) i ∂μG| ≤
      (1 / δ) * ∫ g in Sᶜ, ‖goeScaledMatrix N g‖ ^ 2 ∂μG := by
    calc |∫ g in Sᶜ, rsSecond lam (goeScaledMatrix N g) i ∂μG|
        ≤ ∫ g in Sᶜ, |rsSecond lam (goeScaledMatrix N g) i| ∂μG :=
          abs_integral_le_integral_abs
      _ ≤ ∫ g in Sᶜ, (1 / δ) * ‖goeScaledMatrix N g‖ ^ 2 ∂μG := by
          refine setIntegral_mono_on hrs_int.abs.integrableOn (hi2.const_mul (1 / δ)).integrableOn
            hSm.compl fun g _ ↦ ?_
          simpa [div_eq_mul_inv, mul_comm] using
            abs_rsSecond_le hδ hgap (isHermitian_goeScaledMatrix N g) le_rfl i
      _ = (1 / δ) * ∫ g in Sᶜ, ‖goeScaledMatrix N g‖ ^ 2 ∂μG := integral_const_mul _ _
  have hcs := setIntegral_le_sqrt_mul_sqrt_real (μ := μG) hSm.compl hi2
    (by simpa [← pow_mul] using hi4)
  have hsq4 : ∫ g, (‖goeScaledMatrix N g‖ ^ 2) ^ 2 ∂μG ≤ M_4 := by
    simpa [← pow_mul] using hM4
  have hcs' : ∫ g in Sᶜ, ‖goeScaledMatrix N g‖ ^ 2 ∂μG ≤
      Real.sqrt M_4 * Real.sqrt (μG.real {g | R < ‖goeScaledMatrix N g‖}) := by
    rw [hSc] at hcs ⊢
    exact hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq4) (Real.sqrt_nonneg _))
  calc |∫ g in Sᶜ, rsSecond lam (goeScaledMatrix N g) i ∂μG|
      ≤ (1 / δ) * (Real.sqrt M_4 * Real.sqrt (μG.real {g | R < ‖goeScaledMatrix N g‖})) :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left hcs' (by positivity))
    _ = _ := by ring

private lemma dysonMomentPow_prefactor_le {N q s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hqs : 2 * q * s = 128) {w : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i, |w i| ≤ B) :
    2 * (q : ℝ) * (s : ℝ) * (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) *
        ∑ i : Fin N, |w i ^ (2 * q - 1)| ≤ 128 * (N : ℝ) ^ s * B ^ 127 ∧
      2 * (q : ℝ) * (s : ℝ) * dysonMomentPow q s w ≤ 128 * (N : ℝ) ^ s * B ^ 128 := by
  have hSq_nn : 0 ≤ ∑ i : Fin N, w i ^ (2 * q) := Finset.sum_nonneg fun i _ ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
  have hSq_le : ∑ i : Fin N, w i ^ (2 * q) ≤ (N : ℝ) * B ^ (2 * q) := by
    calc ∑ i : Fin N, w i ^ (2 * q)
        ≤ ∑ _i : Fin N, B ^ (2 * q) := Finset.sum_le_sum fun i _ ↦ by
            rw [pow_mul, ← sq_abs, ← pow_mul]
            exact pow_le_pow_left₀ (abs_nonneg _) (hw i) _
      _ = (N : ℝ) * B ^ (2 * q) := by simp
  have h2qs : 2 * (q : ℝ) * (s : ℝ) = 128 := by exact_mod_cast hqs
  constructor
  · have hSs : (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) ≤
        (N : ℝ) ^ (s - 1) * B ^ (2 * q * (s - 1)) :=
      (pow_le_pow_left₀ hSq_nn hSq_le _).trans_eq (by rw [mul_pow, ← pow_mul])
    have hsum1 : ∑ i : Fin N, |w i ^ (2 * q - 1)| ≤ (N : ℝ) * B ^ (2 * q - 1) := by
      calc ∑ i : Fin N, |w i ^ (2 * q - 1)|
          ≤ ∑ _i : Fin N, B ^ (2 * q - 1) := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i) _
        _ = (N : ℝ) * B ^ (2 * q - 1) := by simp
    have hNpow : (N : ℝ) ^ (s - 1) * (N : ℝ) = (N : ℝ) ^ s := by
      rw [← pow_succ]; congr 1; omega
    have hBpow : B ^ (2 * q * (s - 1)) * B ^ (2 * q - 1) = B ^ 127 := by
      rw [← pow_add]; congr 1
      have : 2 * q * (s - 1) + 2 * q = 2 * q * s := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
      omega
    calc 2 * (q : ℝ) * (s : ℝ) * (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) *
            ∑ i : Fin N, |w i ^ (2 * q - 1)|
        ≤ 128 * ((N : ℝ) ^ (s - 1) * B ^ (2 * q * (s - 1))) *
            ((N : ℝ) * B ^ (2 * q - 1)) := by
          rw [h2qs]; exact mul_le_mul (mul_le_mul_of_nonneg_left hSs (by positivity)) hsum1
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      _ = 128 * ((N : ℝ) ^ (s - 1) * (N : ℝ)) *
            (B ^ (2 * q * (s - 1)) * B ^ (2 * q - 1)) := by ring
      _ = 128 * (N : ℝ) ^ s * B ^ 127 := by rw [hNpow, hBpow]
  · rw [h2qs, dysonMomentPow_def]
    calc 128 * (∑ i : Fin N, w i ^ (2 * q)) ^ s
        ≤ 128 * ((N : ℝ) * B ^ (2 * q)) ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSq_nn hSq_le s) (by norm_num)
      _ = 128 * (N : ℝ) ^ s * B ^ 128 := by rw [mul_pow, ← pow_mul, hqs]; ring

private lemma ou_step_pointwise_le {N q s : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hqs : 2 * q * s = 128) {H W G : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (hW : W.IsHermitian) (hG : G.IsHermitian)
    {h δ R : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hR1 : 1 ≤ R)
    (hstep_small : 2 * Real.sqrt h * R ≤ δ / 8)
    (hHR : ‖H‖ ≤ R) (hWR : ‖W‖ ≤ R) (hGR : ‖G‖ ≤ R)
    (hgapH : ∀ i j : Fin N, i ≠ j →
      δ ≤ |realSortedEigenvalues H i - realSortedEigenvalues H j|)
    (hgapW : ∀ i j : Fin N, i ≠ j →
      δ ≤ |realSortedEigenvalues W i - realSortedEigenvalues W j|) :
    let α := Real.exp (-h / 2)
    let β := Real.sqrt (1 - Real.exp (-h))
    let ε := β / α
    let lam := realSortedEigenvalues H
    let mu := realSortedEigenvalues W
    let w := fun i ↦ lam i - mu i
    let stepH := α • H + β • (measurableEigenbasis H * G * (measurableEigenbasis H)ᵀ)
    let stepW := α • W + β • (measurableEigenbasis W * G * (measurableEigenbasis W)ᵀ)
    let P := 2 * (q : ℝ) * (s : ℝ) * (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1)
    dysonMomentPow q s (fun i ↦ realSortedEigenvalues stepH i - realSortedEigenvalues stepW i) -
        dysonMomentPow q s w ≤
      P * (α - 1) * (∑ i : Fin N, w i ^ (2 * q)) +
      P * (α * ε ^ 2) *
        (∑ i : Fin N, w i ^ (2 * q - 1) * (rsSecond lam G i - rsSecond mu G i)) +
      P * (α * ε ^ 3) * (∑ i : Fin N, w i ^ (2 * q - 1) * (rsThird lam G i - rsThird mu G i)) +
      (128 * (N : ℝ) ^ s * (2 * R) ^ 127 * (80 * h ^ 2 * R ^ 4 / δ ^ 3) +
        2 * (2 : ℝ) ^ 256 * (N : ℝ) ^ s * (2 * R) ^ 126 * (8 * h * R ^ 2 / δ) ^ 2) := by
  intro α β ε lam mu w stepH stepW P
  obtain ⟨⟨hα_pos, hα_le1⟩, ⟨h1mα_nn, h1mα_le, _⟩, ⟨_, _⟩,
    ⟨hε_nn, hε_le, hε2_le, _⟩⟩ := exp_step_bounds hh0 hh1
  have hεR : |ε| * R ≤ δ / 8 := by
    rw [abs_of_nonneg hε_nn]
    exact (mul_le_mul_of_nonneg_right hε_le (by positivity)).trans hstep_small
  have hstrictH : StrictAnti lam :=
    strictAnti_of_antitone_gap hδ0 (realSortedEigenvalues_antitone H) hgapH
  have hstrictW : StrictAnti mu :=
    strictAnti_of_antitone_gap hδ0 (realSortedEigenvalues_antitone W) hgapW
  have hw_bd (i : Fin N) : |w i| ≤ 2 * R := by
    have h1 := abs_realSortedEigenvalues_le_norm hH i
    have h2 := abs_realSortedEigenvalues_le_norm hW i
    calc |lam i - mu i| ≤ |lam i| + |mu i| := abs_sub _ _
      _ ≤ R + R := add_le_add (h1.trans hHR) (h2.trans hWR)
      _ = 2 * R := by ring
  have hpref_abs := (dysonMomentPow_prefactor_le hq hs hqs (by positivity) hw_bd).1
  have hsmall : Real.sqrt h * R / δ ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hδ0 (by norm_num : (0 : ℝ) < 16)]; linarith
  have hδ_le_B : 8 * h * R ^ 2 / δ ≤ 2 * R := by
    have h1 : h * R ^ 2 / δ = (Real.sqrt h * R / δ) * (Real.sqrt h * R) := by
      have : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
      linear_combination -(R ^ 2 / δ) * this
    have h2 : Real.sqrt h * R ≤ R := by
      have : Real.sqrt h ≤ 1 := (Real.sqrt_le_sqrt hh1).trans_eq Real.sqrt_one
      nlinarith
    have h3 : (Real.sqrt h * R / δ) * (Real.sqrt h * R) ≤ (1 / 16) * R :=
      mul_le_mul hsmall h2 (by positivity) (by norm_num)
    linarith [show 8 * h * R ^ 2 / δ = 8 * (h * R ^ 2 / δ) by ring]
  let Δ : Fin N → ℝ := fun i ↦
    (realSortedEigenvalues stepH i - realSortedEigenvalues stepW i) - w i
  have hrem_i (i : Fin N) :
      |Δ i - ((α - 1) * w i + α * ε ^ 2 * (rsSecond lam G i - rsSecond mu G i) +
        α * ε ^ 3 * (rsThird lam G i - rsThird mu G i))| ≤ 80 * h ^ 2 * R ^ 4 / δ ^ 3 := by
    have hH_eq := realSortedEigenvalues_ou_step_eq (β := β) hH hG hstrictH hα_pos i
    have hW_eq := realSortedEigenvalues_ou_step_eq (β := β) hW hG hstrictW hα_pos i
    have hH_rs := rayleigh_schrodinger_eigenvalues₀_bound hδ0
      (realSortedEigenvalues_antitone H) hgapH hG hGR hεR i
    have hW_rs := rayleigh_schrodinger_eigenvalues₀_bound hδ0
      (realSortedEigenvalues_antitone W) hgapW hG hGR hεR i
    dsimp only at hH_rs hW_rs
    rw [isHermitian_map_ofReal_eigenvalues₀_eq (isHermitian_diagonal_add_smul _ hG _),
      ← realSortedEigenvalues_eq_eigenvalues₀] at hH_rs
    rw [isHermitian_map_ofReal_eigenvalues₀_eq (isHermitian_diagonal_add_smul _ hG _),
      ← realSortedEigenvalues_eq_eigenvalues₀] at hW_rs
    have heq_sub : Δ i - ((α - 1) * w i + α * ε ^ 2 * (rsSecond lam G i - rsSecond mu G i) +
          α * ε ^ 3 * (rsThird lam G i - rsThird mu G i)) =
        α * ((realSortedEigenvalues (Matrix.diagonal lam + ε • G) i -
            (lam i + ε * G i i + ε ^ 2 * rsSecond lam G i + ε ^ 3 * rsThird lam G i)) -
          (realSortedEigenvalues (Matrix.diagonal mu + ε • G) i -
            (mu i + ε * G i i + ε ^ 2 * rsSecond mu G i + ε ^ 3 * rsThird mu G i))) := by
      dsimp only [Δ, stepH, stepW, lam, mu, w, ε] at hH_eq hW_eq ⊢
      rw [hH_eq, hW_eq]; ring
    rw [heq_sub, abs_mul, abs_of_pos hα_pos]
    have hε4 : ε ^ 4 ≤ 4 * h ^ 2 := by
      calc ε ^ 4 = (ε ^ 2) ^ 2 := by ring
        _ ≤ (2 * h) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hε2_le 2
        _ = 4 * h ^ 2 := by ring
    calc α * |_ - _| ≤ 1 * (10 * ε ^ 4 * R ^ 4 / δ ^ 3 + 10 * ε ^ 4 * R ^ 4 / δ ^ 3) :=
          mul_le_mul hα_le1 ((abs_sub _ _).trans (add_le_add hH_rs hW_rs))
            (abs_nonneg _) zero_le_one
      _ = 20 * ε ^ 4 * R ^ 4 / δ ^ 3 := by ring
      _ ≤ 20 * (4 * h ^ 2) * R ^ 4 / δ ^ 3 := by gcongr
      _ = 80 * h ^ 2 * R ^ 4 / δ ^ 3 := by ring
  have hΔ_bd (i : Fin N) : |Δ i| ≤ 8 * h * R ^ 2 / δ := by
    have h1 : |(α - 1) * w i| ≤ h * R := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg h1mα_nn]
      exact (mul_le_mul h1mα_le (hw_bd i) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h1' : h * R ≤ h * R ^ 2 / δ := by
      have hdiv : R ^ 2 ≤ R ^ 2 / δ := le_div_self (sq_nonneg R) hδ0 hδ1
      exact (mul_le_mul_of_nonneg_left ((by nlinarith : R ≤ R ^ 2).trans hdiv) hh0.le).trans_eq
        (by ring)
    have h2 : |α * ε ^ 2 * (rsSecond lam G i - rsSecond mu G i)| ≤ 4 * h * R ^ 2 / δ := by
      rw [abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_nonneg (sq_nonneg ε)]
      have hrs : |rsSecond lam G i - rsSecond mu G i| ≤ 2 * (R ^ 2 / δ) :=
        (abs_sub _ _).trans ((add_le_add (abs_rsSecond_le hδ0 hgapH hG hGR i)
          (abs_rsSecond_le hδ0 hgapW hG hGR i)).trans_eq (by ring))
      exact (mul_le_mul (mul_le_mul hα_le1 hε2_le (sq_nonneg _) zero_le_one) hrs
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : |α * ε ^ 3 * (rsThird lam G i - rsThird mu G i)| ≤ 2 * h * R ^ 2 / δ := by
      rw [abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_nonneg (pow_nonneg hε_nn 3)]
      have hrs : |rsThird lam G i - rsThird mu G i| ≤ 4 * R ^ 3 / δ ^ 2 :=
        (abs_sub _ _).trans ((add_le_add (abs_rsThird_le hδ0 hgapH hG hGR i)
          (abs_rsThird_le hδ0 hgapW hG hGR i)).trans_eq (by ring))
      have hε3 : ε ^ 3 ≤ 4 * h * Real.sqrt h := by
        calc ε ^ 3 = ε ^ 2 * ε := by ring
          _ ≤ (2 * h) * (2 * Real.sqrt h) := mul_le_mul hε2_le hε_le hε_nn (by positivity)
          _ = 4 * h * Real.sqrt h := by ring
      calc α * ε ^ 3 * |rsThird lam G i - rsThird mu G i|
          ≤ 1 * (4 * h * Real.sqrt h) * (4 * R ^ 3 / δ ^ 2) :=
            mul_le_mul (mul_le_mul hα_le1 hε3 (pow_nonneg hε_nn 3) zero_le_one) hrs
              (abs_nonneg _) (by positivity)
        _ = 16 * (Real.sqrt h * R / δ) * (h * R ^ 2 / δ) := by ring
        _ ≤ 16 * (1 / 16) * (h * R ^ 2 / δ) := by gcongr
        _ ≤ 2 * h * R ^ 2 / δ := by
            linarith [show 0 ≤ h * R ^ 2 / δ by positivity,
              show 2 * h * R ^ 2 / δ = 2 * (h * R ^ 2 / δ) by ring]
    have h4 : 80 * h ^ 2 * R ^ 4 / δ ^ 3 ≤ h * R ^ 2 / δ := by
      have hsq : h * R ^ 2 / δ ^ 2 = (Real.sqrt h * R / δ) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hh0.le]
      have hle1 : (Real.sqrt h * R / δ) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsmall 2
      calc 80 * h ^ 2 * R ^ 4 / δ ^ 3
          = 80 * (Real.sqrt h * R / δ) ^ 2 * (h * R ^ 2 / δ) := by rw [← hsq]; ring
        _ ≤ 80 * (1 / 16 : ℝ) ^ 2 * (h * R ^ 2 / δ) := by gcongr
        _ ≤ h * R ^ 2 / δ := by nlinarith [show 0 ≤ h * R ^ 2 / δ by positivity]
    have htri := abs_sub_le (Δ i) ((α - 1) * w i +
      α * ε ^ 2 * (rsSecond lam G i - rsSecond mu G i) +
      α * ε ^ 3 * (rsThird lam G i - rsThird mu G i)) 0
    simp only [sub_zero] at htri
    have htri2 : |(α - 1) * w i + α * ε ^ 2 * (rsSecond lam G i - rsSecond mu G i) +
        α * ε ^ 3 * (rsThird lam G i - rsThird mu G i)| ≤
        |(α - 1) * w i| + |α * ε ^ 2 * (rsSecond lam G i - rsSecond mu G i)| +
        |α * ε ^ 3 * (rsThird lam G i - rsThird mu G i)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hr := hrem_i i
    linarith [show 2 * h * R ^ 2 / δ = 2 * (h * R ^ 2 / δ) by ring,
      show 4 * h * R ^ 2 / δ = 4 * (h * R ^ 2 / δ) by ring,
      show 8 * h * R ^ 2 / δ = 8 * (h * R ^ 2 / δ) by ring]
  have htay := dysonMomentPow_taylor_le hq hs hqs (by positivity : (0 : ℝ) ≤ 2 * R)
    (by positivity : (0 : ℝ) ≤ 8 * h * R ^ 2 / δ) hδ_le_B hw_bd hΔ_bd
  rw [max_eq_right (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)),
    show (fun i ↦ w i + Δ i) =
      fun i ↦ realSortedEigenvalues stepH i - realSortedEigenvalues stepW i from
      funext fun i ↦ by dsimp only [Δ]; ring] at htay
  have hP_nn : 0 ≤ P := by
    dsimp only [P]
    exact mul_nonneg (by positivity) (pow_nonneg (Finset.sum_nonneg fun i _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q) _)
  have hrem_sum : P * ∑ i : Fin N, w i ^ (2 * q - 1) *
      (Δ i - ((α - 1) * w i + α * ε ^ 2 * (rsSecond lam G i - rsSecond mu G i) +
        α * ε ^ 3 * (rsThird lam G i - rsThird mu G i))) ≤
      128 * (N : ℝ) ^ s * (2 * R) ^ 127 * (80 * h ^ 2 * R ^ 4 / δ ^ 3) := by
    have h1 : ∑ i : Fin N, w i ^ (2 * q - 1) *
        (Δ i - ((α - 1) * w i + α * ε ^ 2 * (rsSecond lam G i - rsSecond mu G i) +
          α * ε ^ 3 * (rsThird lam G i - rsThird mu G i))) ≤
        (∑ i : Fin N, |w i ^ (2 * q - 1)|) * (80 * h ^ 2 * R ^ 4 / δ ^ 3) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrem_i i) (abs_nonneg _))
    calc P * ∑ i : Fin N, _
        ≤ P * ((∑ i : Fin N, |w i ^ (2 * q - 1)|) * (80 * h ^ 2 * R ^ 4 / δ ^ 3)) :=
          mul_le_mul_of_nonneg_left h1 hP_nn
      _ = (P * ∑ i : Fin N, |w i ^ (2 * q - 1)|) * (80 * h ^ 2 * R ^ 4 / δ ^ 3) := by ring
      _ ≤ 128 * (N : ℝ) ^ s * (2 * R) ^ 127 * (80 * h ^ 2 * R ^ 4 / δ ^ 3) :=
          mul_le_mul_of_nonneg_right hpref_abs (by positivity)
  have hlin_decomp : P * ∑ i : Fin N, w i ^ (2 * q - 1) * Δ i =
      P * (α - 1) * (∑ i : Fin N, w i ^ (2 * q)) +
      P * (α * ε ^ 2) *
        (∑ i : Fin N, w i ^ (2 * q - 1) * (rsSecond lam G i - rsSecond mu G i)) +
      P * (α * ε ^ 3) * (∑ i : Fin N, w i ^ (2 * q - 1) * (rsThird lam G i - rsThird mu G i)) +
      P * ∑ i : Fin N, w i ^ (2 * q - 1) *
        (Δ i - ((α - 1) * w i + α * ε ^ 2 * (rsSecond lam G i - rsSecond mu G i) +
          α * ε ^ 3 * (rsThird lam G i - rsThird mu G i))) := by
    have hpow (i : Fin N) : w i ^ (2 * q - 1) * w i = w i ^ (2 * q) := by
      rw [← pow_succ, show 2 * q - 1 + 1 = 2 * q by omega]
    simp only [mul_assoc P, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hpow i]; ring
  change _ ≤ _ at htay; linarith

/-- **Deterministic inner-step expectation bound** on the good state event: integrates the
eigenbasis-coupled GOE increment over `{‖G‖ ≤ R}` using second-order Rayleigh–Schrödinger
perturbation theory, odd cancellation of `rsThird`, exact expectation of `rsSecond`, and
Stroock–Varopoulos dissipation for `dysonMomentPow q s`. -/
theorem ou_step_inner_integral_le {N q s : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hqs : 2 * q * s = 128) {H W : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (hW : W.IsHermitian) {h δ R M_4 : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hR1 : 1 ≤ R)
    (hstep_small : 2 * Real.sqrt h * R ≤ δ / 8)
    (hHR : ‖H‖ ≤ R) (hWR : ‖W‖ ≤ R)
    (hgapH : ∀ i j : Fin N, i ≠ j →
      δ ≤ |realSortedEigenvalues H i - realSortedEigenvalues H j|)
    (hgapW : ∀ i j : Fin N, i ≠ j →
      δ ≤ |realSortedEigenvalues W i - realSortedEigenvalues W j|)
    (hM4 : ∫ g, ‖goeScaledMatrix N g‖ ^ 4 ∂gaussianMatrixMeasure N ≤ M_4) :
    let α := Real.exp (-h / 2)
    let β := Real.sqrt (1 - Real.exp (-h))
    let U := measurableEigenbasis H
    let V := measurableEigenbasis W
    let stepH := fun g ↦ α • H + β • (U * goeScaledMatrix N g * Uᵀ)
    let stepW := fun g ↦ α • W + β • (V * goeScaledMatrix N g * Vᵀ)
    let lam := realSortedEigenvalues H
    let mu := realSortedEigenvalues W
    let w := fun i ↦ lam i - mu i
    let p_tail := (gaussianMatrixMeasure N).real {g | R < ‖goeScaledMatrix N g‖}
    ∫ g in {g | ‖goeScaledMatrix N g‖ ≤ R},
        (dysonMomentPow q s (fun i ↦ realSortedEigenvalues (stepH g) i -
          realSortedEigenvalues (stepW g) i) - dysonMomentPow q s w)
        ∂gaussianMatrixMeasure N ≤
      -h * ((2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
        (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) *
        dysonDirichletForm N lam mu (fun i ↦ w i ^ q)) +
      h * (128 * (N : ℝ) ^ s * (2 * R) ^ 128 * (h / 4 + p_tail / 2) +
        128 * (N : ℝ) ^ s * (2 * R) ^ 127 *
          (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ +
            80 * h * R ^ 4 / δ ^ 3) +
        2 * (2 : ℝ) ^ 256 * (N : ℝ) ^ s * (2 * R) ^ 126 * (64 * h * R ^ 4 / δ ^ 2)) := by
  intro α β U V stepH stepW lam mu w p_tail
  let μG := gaussianMatrixMeasure N
  let ε := β / α
  let S : Set (Fin N × Fin N → ℝ) := {g | ‖goeScaledMatrix N g‖ ≤ R}
  have hSm : MeasurableSet S := measurableSet_le
    (continuous_norm.measurable.comp (measurable_goeScaledMatrix N)) measurable_const
  obtain ⟨⟨hα_pos, hα_le1⟩, ⟨h1mα_nn, h1mα_le, hα_quad⟩, ⟨hβ_nn, hβ_le⟩,
    ⟨_, _, hε2_le, hαε2_err⟩⟩ := exp_step_bounds hh0 hh1
  have hw_bd (i : Fin N) : |w i| ≤ 2 * R := by
    calc |lam i - mu i| ≤ |lam i| + |mu i| := abs_sub _ _
      _ ≤ R + R := add_le_add ((abs_realSortedEigenvalues_le_norm hH i).trans hHR)
          ((abs_realSortedEigenvalues_le_norm hW i).trans hWR)
      _ = 2 * R := by ring
  obtain ⟨hpref_abs, hpref_phi⟩ := dysonMomentPow_prefactor_le hq hs hqs (by positivity) hw_bd
  let P : ℝ := 2 * (q : ℝ) * (s : ℝ) * (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1)
  have hP_nn : 0 ≤ P := mul_nonneg (by positivity) (pow_nonneg (Finset.sum_nonneg fun i _ ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q) _)
  let c_rem : ℝ := 128 * (N : ℝ) ^ s * (2 * R) ^ 127 * (80 * h ^ 2 * R ^ 4 / δ ^ 3) +
    2 * (2 : ℝ) ^ 256 * (N : ℝ) ^ s * (2 * R) ^ 126 * (8 * h * R ^ 2 / δ) ^ 2
  let c0 : ℝ := P * (α - 1) * (∑ i : Fin N, w i ^ (2 * q))
  let f2 : (Fin N × Fin N → ℝ) → ℝ := fun g ↦ ∑ i : Fin N, w i ^ (2 * q - 1) *
    (rsSecond lam (goeScaledMatrix N g) i - rsSecond mu (goeScaledMatrix N g) i)
  let f3 : (Fin N × Fin N → ℝ) → ℝ := fun g ↦ ∑ i : Fin N, w i ^ (2 * q - 1) *
    (rsThird lam (goeScaledMatrix N g) i - rsThird mu (goeScaledMatrix N g) i)
  have hstep_m (A : Matrix (Fin N) (Fin N) ℝ) :
      Measurable (fun g ↦ α • A + β • (measurableEigenbasis A * goeScaledMatrix N g *
        (measurableEigenbasis A)ᵀ)) :=
    measurable_const.add
      (((measurable_const.mul (measurable_goeScaledMatrix N)).mul measurable_const).const_smul β)
  have hstep_norm (A : Matrix (Fin N) (Fin N) ℝ) (hAR : ‖A‖ ≤ R)
      (g : Fin N × Fin N → ℝ) (hg : g ∈ S) :
      ‖α • A + β • (measurableEigenbasis A * goeScaledMatrix N g *
        (measurableEigenbasis A)ᵀ)‖ ≤ 2 * R := by
    have hβ1 : β ≤ 1 := hβ_le.trans ((Real.sqrt_le_sqrt hh1).trans_eq Real.sqrt_one)
    calc ‖α • A + β • (measurableEigenbasis A * goeScaledMatrix N g *
            (measurableEigenbasis A)ᵀ)‖
        ≤ ‖α • A‖ + ‖β • (measurableEigenbasis A * goeScaledMatrix N g *
            (measurableEigenbasis A)ᵀ)‖ := norm_add_le _ _
      _ = α * ‖A‖ + β * ‖measurableEigenbasis A * goeScaledMatrix N g *
            (measurableEigenbasis A)ᵀ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα_pos.le, Real.norm_of_nonneg hβ_nn]
      _ ≤ 1 * R + 1 * R := add_le_add (mul_le_mul hα_le1 hAR (norm_nonneg _) zero_le_one)
          (mul_le_mul hβ1
            ((l2_opNorm_conj_orthogonal (measurableEigenbasis_mem_orthogonalGroup A)).trans hg)
            (norm_nonneg _) zero_le_one)
      _ = 2 * R := by ring
  have hlhs_int : IntegrableOn (fun g ↦ dysonMomentPow q s (fun i ↦
      realSortedEigenvalues (stepH g) i - realSortedEigenvalues (stepW g) i) -
      dysonMomentPow q s w) S μG := by
    have hmeas : Measurable (fun g ↦ dysonMomentPow q s (fun i ↦
        realSortedEigenvalues (stepH g) i - realSortedEigenvalues (stepW g) i) -
        dysonMomentPow q s w) := by
      simp_rw [dysonMomentPow_def]
      refine ((Finset.measurable_sum _ fun i _ ↦ (((measurable_pi_apply i).comp
        ((measurable_realSortedEigenvalues N).comp (hstep_m H))).sub ((measurable_pi_apply i).comp
        ((measurable_realSortedEigenvalues N).comp (hstep_m W)))).pow_const
        (2 * q)).pow_const s).sub measurable_const
    refine ((integrable_const ((N : ℝ) ^ s * (2 : ℝ) ^ 128 * ((2 * R) ^ 128 + (2 * R) ^ 128) +
        dysonMomentPow q s w)).integrableOn).mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_mem hSm).mono fun g hg ↦ ?_
    have hHh : (stepH g).IsHermitian := (hH.smul (by simp [IsSelfAdjoint])).add
      ((isHermitian_conj_orthogonal (isHermitian_goeScaledMatrix N g)).smul
        (by simp [IsSelfAdjoint]))
    have hWh : (stepW g).IsHermitian := (hW.smul (by simp [IsSelfAdjoint])).add
      ((isHermitian_conj_orthogonal (isHermitian_goeScaledMatrix N g)).smul
        (by simp [IsSelfAdjoint]))
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_of_nonneg (dysonMomentPow_nonneg _ _ _)]))
    rw [abs_of_nonneg (dysonMomentPow_nonneg _ _ _)]
    exact (dysonMomentPow_le_norm_pow hqs hHh hWh).1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hstep_norm H hHR g hg) 128)
        (pow_le_pow_left₀ (norm_nonneg _) (hstep_norm W hWR g hg) 128)) (by positivity))
  have hrs2_i (i : Fin N) : IntegrableOn (fun g ↦ w i ^ (2 * q - 1) *
      (rsSecond lam (goeScaledMatrix N g) i - rsSecond mu (goeScaledMatrix N g) i)) S μG :=
    ((integral_rsSecond_eq_sum_inv hN lam i).1.sub
      (integral_rsSecond_eq_sum_inv hN mu i).1).integrableOn.const_mul _
  have hf2_int : IntegrableOn f2 S μG := integrable_finsetSum _ fun i _ ↦ hrs2_i i
  have hrs3_int_side (v : Fin N → ℝ)
      (hv : ∀ a b : Fin N, a ≠ b → δ ≤ |v a - v b|) (i : Fin N) :
      IntegrableOn (fun g ↦ rsThird v (goeScaledMatrix N g) i) S μG :=
    ((integrable_const (2 * R ^ 3 / δ ^ 2)).integrableOn).mono'
      (measurable_rsThird_goe v i).aestronglyMeasurable
      ((ae_restrict_mem hSm).mono fun g hg ↦ by
        rw [Real.norm_eq_abs]
        exact abs_rsThird_le hδ0 hv (isHermitian_goeScaledMatrix N g) hg i)
  have hrs3_i (i : Fin N) : IntegrableOn (fun g ↦ w i ^ (2 * q - 1) *
      (rsThird lam (goeScaledMatrix N g) i - rsThird mu (goeScaledMatrix N g) i)) S μG :=
    ((hrs3_int_side lam hgapH i).sub (hrs3_int_side mu hgapW i)).const_mul _
  have hf3_int : IntegrableOn f3 S μG := integrable_finsetSum _ fun i _ ↦ hrs3_i i
  have hc0_int : IntegrableOn (fun _ : Fin N × Fin N → ℝ ↦ c0) S μG :=
    (integrable_const c0).integrableOn
  have hcr_int : IntegrableOn (fun _ : Fin N × Fin N → ℝ ↦ c_rem) S μG :=
    (integrable_const c_rem).integrableOn
  have hsum1_int : IntegrableOn (fun g ↦ c0 + P * (α * ε ^ 2) * f2 g) S μG :=
    hc0_int.add (hf2_int.const_mul (P * (α * ε ^ 2)))
  have hsum2_int :
      IntegrableOn (fun g ↦ c0 + P * (α * ε ^ 2) * f2 g + P * (α * ε ^ 3) * f3 g) S μG :=
    hsum1_int.add (hf3_int.const_mul (P * (α * ε ^ 3)))
  have hrhs_int : IntegrableOn (fun g ↦
      c0 + P * (α * ε ^ 2) * f2 g + P * (α * ε ^ 3) * f3 g + c_rem) S μG :=
    hsum2_int.add hcr_int
  have hint_le := setIntegral_mono_on hlhs_int hrhs_int hSm fun g hg ↦
    ou_step_pointwise_le hN hq hs hqs hH hW (isHermitian_goeScaledMatrix N g)
      hh0 hh1 hδ0 hδ1 hR1 hstep_small hHR hWR hg hgapH hgapW
  have hS_prob : μG.real S = 1 - p_tail := by
    have hcomp : Sᶜ = {g | R < ‖goeScaledMatrix N g‖} := by ext g; simp [S]
    have h1 := measureReal_compl (μ := μG) hSm
    rw [hcomp, probReal_univ] at h1; dsimp only [p_tail, μG]; linarith
  have hf3_zero : ∫ g in S, f3 g ∂μG = 0 := by
    dsimp only [f3]
    rw [integral_finsetSum _ fun i _ ↦ hrs3_i i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, integral_sub (hrs3_int_side lam hgapH i) (hrs3_int_side mu hgapW i)]
    have hz (v : Fin N → ℝ) : ∫ g in S, rsThird v (goeScaledMatrix N g) i ∂μG = 0 := by
      rw [← integral_indicator hSm]
      have heq : S.indicator (fun g ↦ rsThird v (goeScaledMatrix N g) i) =
          fun g ↦ ({A : Matrix (Fin N) (Fin N) ℝ | ‖A‖ ≤ R}).indicator
            (fun A ↦ rsThird v A i) (goeScaledMatrix N g) := by
        funext g; by_cases hg : ‖goeScaledMatrix N g‖ ≤ R
        · rw [Set.indicator_of_mem (show g ∈ S from hg), Set.indicator_of_mem hg]
        · rw [Set.indicator_of_notMem (show g ∉ S from hg), Set.indicator_of_notMem hg]
      rw [heq]; exact integral_rsThird_indicator_zero v R i
    rw [hz lam, hz mu, sub_self, mul_zero]
  have hrhs_eval : ∫ g in S, (c0 + P * (α * ε ^ 2) * f2 g +
        P * (α * ε ^ 3) * f3 g + c_rem) ∂μG =
      (1 - p_tail) * c0 + P * (α * ε ^ 2) * (∑ i : Fin N, w i ^ (2 * q - 1) *
        ((∫ g in S, rsSecond lam (goeScaledMatrix N g) i ∂μG) -
          (∫ g in S, rsSecond mu (goeScaledMatrix N g) i ∂μG))) +
      (1 - p_tail) * c_rem := by
    rw [integral_add hsum2_int hcr_int, integral_add hsum1_int (hf3_int.const_mul _),
      integral_add hc0_int (hf2_int.const_mul _),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hS_prob,
      integral_const_mul, integral_const_mul, hf3_zero, mul_zero, add_zero]
    congr 2; congr 1
    dsimp only [f2]
    rw [integral_finsetSum _ fun i _ ↦ hrs2_i i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_sub (integral_rsSecond_eq_sum_inv hN lam i).1.integrableOn
      (integral_rsSecond_eq_sum_inv hN mu i).1.integrableOn]
  rw [hrhs_eval] at hint_le
  have hlin_err : (1 - p_tail) * c0 ≤
      h * (P * ∑ i : Fin N, w i ^ (2 * q - 1) * (-(1 / 2 : ℝ) * w i)) +
      h * (128 * (N : ℝ) ^ s * (2 * R) ^ 128 * (h / 4 + p_tail / 2)) := by
    have hp_nn : 0 ≤ p_tail := ENNReal.toReal_nonneg
    have hcoeff : (1 - p_tail) * (α - 1) + h / 2 ≤ h * (h / 4 + p_tail / 2) := by
      have h1 : (1 - p_tail) * (α - 1) + h / 2 = (α - 1 + h / 2) + p_tail * (1 - α) := by ring
      rw [h1]; linarith [(abs_le.mp hα_quad).2, mul_le_mul_of_nonneg_left h1mα_le hp_nn]
    have hPhi_eq : P * (∑ i : Fin N, w i ^ (2 * q)) =
        2 * (q : ℝ) * (s : ℝ) * dysonMomentPow q s w := by
      dsimp only [P]
      rw [dysonMomentPow_def, mul_assoc, ← pow_succ, show s - 1 + 1 = s by omega]
    have hsum_w : P * ∑ i : Fin N, w i ^ (2 * q - 1) * (-(1 / 2 : ℝ) * w i) =
        -(1 / 2 : ℝ) * (P * ∑ i : Fin N, w i ^ (2 * q)) := by
      rw [show (∑ i : Fin N, w i ^ (2 * q - 1) * (-(1 / 2 : ℝ) * w i)) =
          -(1 / 2 : ℝ) * ∑ i : Fin N, w i ^ (2 * q) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hp : w i ^ (2 * q - 1) * w i = w i ^ (2 * q) := by
          rw [← pow_succ, show 2 * q - 1 + 1 = 2 * q by omega]
        rw [← hp]; ring]; ring
    rw [hsum_w]
    have hPsum_nn : 0 ≤ P * ∑ i : Fin N, w i ^ (2 * q) :=
      mul_nonneg hP_nn (Finset.sum_nonneg fun i _ ↦ by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q)
    have hstep1 := mul_le_mul_of_nonneg_right hcoeff hPsum_nn
    have hstep2 := mul_le_mul_of_nonneg_left (hPhi_eq ▸ hpref_phi) (by positivity :
      0 ≤ h * (h / 4 + p_tail / 2))
    dsimp only [c0]; linarith
  have hrs2_err : P * (α * ε ^ 2) * (∑ i : Fin N, w i ^ (2 * q - 1) *
        ((∫ g in S, rsSecond lam (goeScaledMatrix N g) i ∂μG) -
          (∫ g in S, rsSecond mu (goeScaledMatrix N g) i ∂μG))) ≤
      h * (P * ∑ i : Fin N, w i ^ (2 * q - 1) *
        ((1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹) -
          (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (mu i - mu j)⁻¹))) +
      h * (128 * (N : ℝ) ^ s * (2 * R) ^ 127 *
        (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ)) := by
    have hdiff_i (i : Fin N) :
        |(α * ε ^ 2) * ((∫ g in S, rsSecond lam (goeScaledMatrix N g) i ∂μG) -
            (∫ g in S, rsSecond mu (goeScaledMatrix N g) i ∂μG)) -
          h * ((1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹) -
            (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (mu i - mu j)⁻¹))| ≤
        h * (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ) := by
      let LH := (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹
      let LW := (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, (mu i - mu j)⁻¹
      have hL_bd (v : Fin N → ℝ) (hv : ∀ a b : Fin N, a ≠ b → δ ≤ |v a - v b|) :
          |(1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, (v i - v j)⁻¹| ≤ 1 / δ := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hsum : |∑ j ∈ Finset.univ.erase i, (v i - v j)⁻¹| ≤ (N : ℝ) / δ := by
          calc |∑ j ∈ Finset.univ.erase i, (v i - v j)⁻¹|
              ≤ ∑ j ∈ Finset.univ.erase i, |(v i - v j)⁻¹| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.univ.erase i, (1 / δ) := Finset.sum_le_sum fun j hj ↦ by
                rw [abs_inv, one_div]
                exact inv_anti₀ hδ0 (hv i j (Finset.ne_of_mem_erase hj).symm)
            _ = ((Finset.univ.erase i).card : ℝ) * (1 / δ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N : ℝ) * (1 / δ) := mul_le_mul_of_nonneg_right (by
                exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq
                  (Fintype.card_fin N)) (by positivity)
            _ = (N : ℝ) / δ := by ring
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        calc (1 / (N : ℝ)) * |∑ j ∈ Finset.univ.erase i, (v i - v j)⁻¹|
            ≤ (1 / (N : ℝ)) * ((N : ℝ) / δ) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 / δ := by field_simp [hNpos.ne']
      have hsplit : (α * ε ^ 2) * ((∫ g in S, rsSecond lam (goeScaledMatrix N g) i ∂μG) -
            (∫ g in S, rsSecond mu (goeScaledMatrix N g) i ∂μG)) - h * (LH - LW) =
          (α * ε ^ 2 - h) * (LH - LW) +
            (α * ε ^ 2) * (((∫ g in S, rsSecond lam (goeScaledMatrix N g) i ∂μG) - LH) -
              ((∫ g in S, rsSecond mu (goeScaledMatrix N g) i ∂μG) - LW)) := by ring
      rw [hsplit]
      have hA : |(α * ε ^ 2 - h) * (LH - LW)| ≤ h ^ 2 * (2 / δ) := by
        rw [abs_mul]
        exact mul_le_mul hαε2_err ((abs_sub _ _).trans ((add_le_add (hL_bd lam hgapH)
          (hL_bd mu hgapW)).trans_eq (by ring))) (abs_nonneg _) (sq_nonneg h)
      have hB : |(α * ε ^ 2) * (((∫ g in S, rsSecond lam (goeScaledMatrix N g) i ∂μG) - LH) -
            ((∫ g in S, rsSecond mu (goeScaledMatrix N g) i ∂μG) - LW))| ≤
          (2 * h) * (2 * Real.sqrt M_4 * Real.sqrt p_tail / δ) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hα_pos.le (sq_nonneg ε))]
        have hαε_le : α * ε ^ 2 ≤ 2 * h :=
          (mul_le_mul hα_le1 hε2_le (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact mul_le_mul hαε_le ((abs_sub _ _).trans ((add_le_add
          (abs_setIntegral_rsSecond_compl_le hN hδ0 hgapH hM4 i)
          (abs_setIntegral_rsSecond_compl_le hN hδ0 hgapW hM4 i)).trans_eq (by ring)))
          (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))
    have heq : P * (α * ε ^ 2) * (∑ i : Fin N, w i ^ (2 * q - 1) *
          ((∫ g in S, rsSecond lam (goeScaledMatrix N g) i ∂μG) -
            (∫ g in S, rsSecond mu (goeScaledMatrix N g) i ∂μG))) -
        h * (P * ∑ i : Fin N, w i ^ (2 * q - 1) *
          ((1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹) -
            (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (mu i - mu j)⁻¹))) =
        P * ∑ i : Fin N, w i ^ (2 * q - 1) *
          ((α * ε ^ 2) * ((∫ g in S, rsSecond lam (goeScaledMatrix N g) i ∂μG) -
              (∫ g in S, rsSecond mu (goeScaledMatrix N g) i ∂μG)) -
            h * ((1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹) -
              (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (mu i - mu j)⁻¹))) := by
      rw [mul_assoc P, ← mul_assoc h P, mul_comm h P, mul_assoc P, ← mul_sub,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : ∑ i : Fin N, w i ^ (2 * q - 1) *
          ((α * ε ^ 2) * ((∫ g in S, rsSecond lam (goeScaledMatrix N g) i ∂μG) -
              (∫ g in S, rsSecond mu (goeScaledMatrix N g) i ∂μG)) -
            h * ((1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹) -
              (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (mu i - mu j)⁻¹))) ≤
        (∑ i : Fin N, |w i ^ (2 * q - 1)|) *
          (h * (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_i i) (abs_nonneg _))
    have h2 : P * ∑ i : Fin N, w i ^ (2 * q - 1) *
          ((α * ε ^ 2) * ((∫ g in S, rsSecond lam (goeScaledMatrix N g) i ∂μG) -
              (∫ g in S, rsSecond mu (goeScaledMatrix N g) i ∂μG)) -
            h * ((1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹) -
              (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (mu i - mu j)⁻¹))) ≤
        h * (128 * (N : ℝ) ^ s * (2 * R) ^ 127 *
          (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ)) := by
      calc P * _ ≤ P * ((∑ i : Fin N, |w i ^ (2 * q - 1)|) *
              (h * (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ))) :=
            mul_le_mul_of_nonneg_left h1 hP_nn
        _ = (P * ∑ i : Fin N, |w i ^ (2 * q - 1)|) *
              (h * (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ)) := by ring
        _ ≤ (128 * (N : ℝ) ^ s * (2 * R) ^ 127) *
              (h * (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ)) :=
            mul_le_mul_of_nonneg_right hpref_abs (by positivity)
        _ = _ := by ring
    linarith
  have hdrift : P * ∑ i : Fin N, w i ^ (2 * q - 1) * (-(1 / 2 : ℝ) * w i) +
      P * ∑ i : Fin N, w i ^ (2 * q - 1) *
        ((1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹) -
          (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (mu i - mu j)⁻¹)) ≤
      -((2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
        (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) *
        dysonDirichletForm N lam mu (fun i ↦ w i ^ q)) := by
    have hcomb : P * ∑ i : Fin N, w i ^ (2 * q - 1) * (-(1 / 2 : ℝ) * w i) +
        P * ∑ i : Fin N, w i ^ (2 * q - 1) *
          ((1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹) -
            (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, (mu i - mu j)⁻¹)) =
        P * ∑ i : Fin N, w i ^ (2 * q - 1) *
          (dysonDrift (2 / (N : ℝ)) 1 lam i - dysonDrift (2 / (N : ℝ)) 1 mu i) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dysonDrift_apply, dysonDrift_apply]; dsimp only [w]; ring
    rw [hcomb]
    have hdiss := dysonMomentPow_drift_dissipation hN hq hs
      (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ))
      1 (Or.inr ⟨strictAnti_of_antitone_gap hδ0 (realSortedEigenvalues_antitone H) hgapH,
        strictAnti_of_antitone_gap hδ0 (realSortedEigenvalues_antitone W) hgapW⟩)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h2N : (2 / (N : ℝ)) * (N : ℝ) = 2 := div_mul_cancel₀ 2 hNpos.ne'
    dsimp only at hdiss; rw [h2N] at hdiss
    have hphi_nn : 0 ≤ (q : ℝ) * (s : ℝ) * dysonMomentPow q s w :=
      mul_nonneg (by positivity) (dysonMomentPow_nonneg q s w)
    dsimp only [P]; linarith
  have hcrem_le : (1 - p_tail) * c_rem ≤
      h * (128 * (N : ℝ) ^ s * (2 * R) ^ 127 * (80 * h * R ^ 4 / δ ^ 3) +
        2 * (2 : ℝ) ^ 256 * (N : ℝ) ^ s * (2 * R) ^ 126 * (64 * h * R ^ 4 / δ ^ 2)) := by
    have hp_nn : 0 ≤ p_tail := ENNReal.toReal_nonneg
    have h1mp_le1 : 1 - p_tail ≤ 1 := by linarith
    have hc_nn : 0 ≤ c_rem := by dsimp only [c_rem]; positivity
    calc (1 - p_tail) * c_rem ≤ 1 * c_rem := mul_le_mul_of_nonneg_right h1mp_le1 hc_nn
      _ = _ := by dsimp only [c_rem]; ring
  have hdrift_h := mul_le_mul_of_nonneg_left hdrift hh0.le
  linarith

end ProbabilityTheory
