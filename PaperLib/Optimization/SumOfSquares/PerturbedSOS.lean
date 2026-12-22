module

public import PaperLib.Optimization.SumOfSquares.PerturbedSOSCone

import PaperLib.Optimization.SumOfSquares.SOSConvex
import PaperLib.Probability.Moments.MultivariateNussbaum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.PSeries

/-!
# Perturbed Sum-of-Squares Approximations on Hypercubes and Euclidean Space

This module develops perturbed sum-of-squares (SOS) representations for multivariate real
polynomials nonnegative on compact coordinate boxes `[-b, b]^σ` or globally on `ℝ^σ`, following
Lasserre (2006) and Lasserre–Netzer (2007), building on the closedness of the bounded-degree SOS
cone and separation helpers in `PaperLib.Optimization.SumOfSquares.PerturbedSOSCone`:

1. **Canonical SOS perturbation polynomials**: the unit-box perturbation
   `thetaBoxUnitPoly σ r = 1 + ∑ i, X i ^ (2 * r)`, the rescaled box perturbation
   `thetaBoxPoly σ r b = 1 + ∑ i, C (b⁻¹ ^ (2 * r)) * X i ^ (2 * r)`, and the truncated
   coordinate-exponential perturbation
   `thetaExpPoly σ r = ∑ i, ∑ k ∈ range (r + 1), C (1 / k!) * X i ^ (2 * k)`, together with
   evaluation formulas, bounded-degree SOS membership, total-degree bounds, and uniform box bounds.
2. **Lasserre–Netzer perturbed box SOS theorem**: for every `f : MvPolynomial σ ℝ` nonnegative on
   `[-1, 1]^σ` and every `ε > 0`, there exists `rHat ≥ 1` such that
   `IsSumSq (f + ε • thetaBoxUnitPoly σ r)` for all `r ≥ rHat`
   (`exists_isSumSq_add_smul_thetaBoxUnitPoly`), along with its rescaled corollary on `[-b, b]^σ`
   (`exists_isSumSq_add_smul_thetaBoxPoly`).
3. **Lasserre perturbed global SOS theorem**: for every globally nonnegative `f : MvPolynomial σ ℝ`
   and every `ε > 0`, there exists `rHat ≥ 1` such that `IsSumSq (f + ε • thetaExpPoly σ r)` for
   all `r ≥ rHat` (`exists_isSumSq_add_smul_thetaExpPoly`), proved via Hahn–Banach separation,
   Carleman moment bounds, and the multivariate Nussbaum theorem.
4. **Sharpness and benchmark witnesses**: `1 - X 0 ^ 2` on `[-1, 1]`
   (`eval_one_sub_X_sq_nonneg_of_mem_Icc`, `not_isSumSq_one_sub_X_sq`) and Motzkin's bivariate
   sextic `motzkinPoly` (`eval_motzkinPoly_nonneg`, `not_isSumSq_motzkinPoly`), witnessing that the
   `ε > 0` perturbation cannot be dropped in either theorem.

## Main declarations

- `Optimization.SumOfSquares.thetaBoxUnitPoly`,
  `Optimization.SumOfSquares.thetaBoxPoly`,
  `Optimization.SumOfSquares.thetaExpPoly`.
- `Optimization.SumOfSquares.exists_isSumSq_add_smul_thetaBoxUnitPoly`,
  `Optimization.SumOfSquares.exists_isSumSq_add_smul_thetaBoxPoly`.
- `Optimization.SumOfSquares.exists_isSumSq_add_smul_thetaExpPoly`.
- `Optimization.SumOfSquares.eval_one_sub_X_sq_nonneg_of_mem_Icc`,
  `Optimization.SumOfSquares.not_isSumSq_one_sub_X_sq`,
  `Optimization.SumOfSquares.motzkinPoly`,
  `Optimization.SumOfSquares.eval_motzkinPoly_nonneg`,
  `Optimization.SumOfSquares.not_isSumSq_motzkinPoly`.

## References

* Masakazu Muramatsu, Hayato Waki, Levent Tuncel, *A Perturbed Sums of Squares Theorem for
  Polynomial Optimization and its Applications*, arXiv:1304.0065 (2013) (source licensed under
  CC BY 3.0).
-/

@[expose] public section

open Filter MvPolynomial Set Topology

namespace Optimization.SumOfSquares

/-! ### Perturbation polynomials and basic API -/

section PerturbationPolynomials

/-- The unit-hypercube Lasserre–Netzer SOS perturbation polynomial
`1 + ∑ i : σ, X i ^ (2 * r)` of degree at most `2 * r`. -/
noncomputable def thetaBoxUnitPoly (σ : Type*) [Fintype σ] (r : ℕ) : MvPolynomial σ ℝ :=
  1 + ∑ i : σ, X i ^ (2 * r)

/-- Definitional formula for `Optimization.SumOfSquares.thetaBoxUnitPoly`. -/
theorem thetaBoxUnitPoly_def (σ : Type*) [Fintype σ] (r : ℕ) :
    thetaBoxUnitPoly σ r = 1 + ∑ i : σ, X i ^ (2 * r) := rfl

@[simp, grind =] theorem eval_thetaBoxUnitPoly {σ : Type*} [Fintype σ] (r : ℕ) (x : σ → ℝ) :
    eval x (thetaBoxUnitPoly σ r) = 1 + ∑ i : σ, x i ^ (2 * r) := by
  simp [thetaBoxUnitPoly_def]

/-- `thetaBoxUnitPoly σ r` is a bounded-degree sum of squares of half-degree at most `r`. -/
theorem isBoundedDegreeSOS_thetaBoxUnitPoly (σ : Type*) [Fintype σ] (r : ℕ) :
    IsBoundedDegreeSOS r (thetaBoxUnitPoly σ r) := by
  rw [thetaBoxUnitPoly_def]
  refine (isBoundedDegreeSOS_one r).add (IsBoundedDegreeSOS.sum fun i _ ↦ ?_)
  rw [mul_comm, pow_mul]
  exact isBoundedDegreeSOS_sq ((totalDegree_pow (X i) r).trans (by simp [totalDegree_X]))

/-- `thetaBoxUnitPoly σ r` is a sum of squares in `MvPolynomial σ ℝ`. -/
theorem isSumSq_thetaBoxUnitPoly (σ : Type*) [Fintype σ] (r : ℕ) :
    IsSumSq (thetaBoxUnitPoly σ r) :=
  (isBoundedDegreeSOS_thetaBoxUnitPoly σ r).isSumSq

/-- `thetaBoxUnitPoly σ r` has total degree at most `2 * r`. -/
theorem totalDegree_thetaBoxUnitPoly_le (σ : Type*) [Fintype σ] (r : ℕ) :
    (thetaBoxUnitPoly σ r).totalDegree ≤ 2 * r :=
  (isBoundedDegreeSOS_thetaBoxUnitPoly σ r).totalDegree_le

/-- On the unit hypercube `[-1, 1]^σ`, `thetaBoxUnitPoly σ r` is bounded above by `|σ| + 1`. -/
theorem eval_thetaBoxUnitPoly_le_card_add_one {σ : Type*} [Fintype σ] (r : ℕ) {x : σ → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-1) 1) :
    eval x (thetaBoxUnitPoly σ r) ≤ (Fintype.card σ : ℝ) + 1 := by
  rw [eval_thetaBoxUnitPoly, add_comm]
  gcongr
  calc ∑ i : σ, x i ^ (2 * r)
      ≤ ∑ _i : σ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hsq : x i ^ 2 ≤ 1 := by
          have habs : |x i| ≤ 1 := abs_le.mpr (hx i)
          rw [← sq_abs]
          nlinarith [abs_nonneg (x i)]
        rw [pow_mul]
        exact pow_le_one₀ (sq_nonneg (x i)) hsq
    _ = (Fintype.card σ : ℝ) := by simp

/-- The rescaled box SOS perturbation polynomial
`1 + ∑ i : σ, C (b⁻¹ ^ (2 * r)) * X i ^ (2 * r)` adapted to `[-b, b]^σ`. -/
noncomputable def thetaBoxPoly (σ : Type*) [Fintype σ] (r : ℕ) (b : ℝ) : MvPolynomial σ ℝ :=
  1 + ∑ i : σ, C (b⁻¹ ^ (2 * r)) * X i ^ (2 * r)

/-- Definitional formula for `Optimization.SumOfSquares.thetaBoxPoly`. -/
theorem thetaBoxPoly_def (σ : Type*) [Fintype σ] (r : ℕ) (b : ℝ) :
    thetaBoxPoly σ r b = 1 + ∑ i : σ, C (b⁻¹ ^ (2 * r)) * X i ^ (2 * r) := rfl

@[simp, grind =] theorem eval_thetaBoxPoly {σ : Type*} [Fintype σ] (r : ℕ) (b : ℝ) (x : σ → ℝ) :
    eval x (thetaBoxPoly σ r b) = 1 + ∑ i : σ, (x i / b) ^ (2 * r) := by
  rw [thetaBoxPoly_def, map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, eval_C, map_pow, eval_X, div_eq_mul_inv, mul_pow, mul_comm]

@[simp] theorem thetaBoxPoly_one (σ : Type*) [Fintype σ] (r : ℕ) :
    thetaBoxPoly σ r 1 = thetaBoxUnitPoly σ r := by
  simp [thetaBoxPoly_def, thetaBoxUnitPoly_def]

/-- `thetaBoxPoly σ r b` is a bounded-degree sum of squares of half-degree at most `r`. -/
theorem isBoundedDegreeSOS_thetaBoxPoly (σ : Type*) [Fintype σ] (r : ℕ) (b : ℝ) :
    IsBoundedDegreeSOS r (thetaBoxPoly σ r b) := by
  rw [thetaBoxPoly_def]
  refine (isBoundedDegreeSOS_one r).add (IsBoundedDegreeSOS.sum fun i _ ↦ ?_)
  have hsq : C (b⁻¹ ^ (2 * r)) * (X i : MvPolynomial σ ℝ) ^ (2 * r) =
      (C (b⁻¹ ^ r) * X i ^ r) ^ 2 := by
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm r 2]
  rw [hsq]
  refine isBoundedDegreeSOS_sq ((totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, zero_add]
  exact (totalDegree_pow (X i) r).trans (by simp [totalDegree_X])

/-- `thetaBoxPoly σ r b` is a sum of squares in `MvPolynomial σ ℝ`. -/
theorem isSumSq_thetaBoxPoly (σ : Type*) [Fintype σ] (r : ℕ) (b : ℝ) :
    IsSumSq (thetaBoxPoly σ r b) :=
  (isBoundedDegreeSOS_thetaBoxPoly σ r b).isSumSq

/-- `thetaBoxPoly σ r b` has total degree at most `2 * r`. -/
theorem totalDegree_thetaBoxPoly_le (σ : Type*) [Fintype σ] (r : ℕ) (b : ℝ) :
    (thetaBoxPoly σ r b).totalDegree ≤ 2 * r :=
  (isBoundedDegreeSOS_thetaBoxPoly σ r b).totalDegree_le

/-- Coordinate rescaling `X i ↦ b⁻¹ X i` maps `thetaBoxUnitPoly σ r` to `thetaBoxPoly σ r b`. -/
theorem aeval_scale_thetaBoxUnitPoly {σ : Type*} [Fintype σ] (r : ℕ) (b : ℝ) :
    aeval (fun i : σ ↦ C b⁻¹ * X i) (thetaBoxUnitPoly σ r) = thetaBoxPoly σ r b := by
  rw [thetaBoxUnitPoly_def, thetaBoxPoly_def, map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_pow, aeval_X, mul_pow, ← map_pow]

/-- On the coordinate box `[-b, b]^σ` (`0 < b`), `thetaBoxPoly σ r b` is bounded above by
`|σ| + 1`. -/
theorem eval_thetaBoxPoly_le_card_add_one {σ : Type*} [Fintype σ] (r : ℕ) {b : ℝ} (hb : 0 < b)
    {x : σ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-b) b) :
    eval x (thetaBoxPoly σ r b) ≤ (Fintype.card σ : ℝ) + 1 := by
  have heq : eval x (thetaBoxPoly σ r b) =
      eval (fun i ↦ x i / b) (thetaBoxUnitPoly σ r) := by simp
  rw [heq]
  refine eval_thetaBoxUnitPoly_le_card_add_one r fun i ↦ ?_
  rcases hx i with ⟨hlo, hhi⟩
  exact ⟨(le_div_iff₀ hb).mpr (by linarith), (div_le_iff₀ hb).mpr (by linarith)⟩

/-- Lasserre's truncated coordinate-exponential SOS perturbation polynomial
`∑ i : σ, ∑ k ∈ Finset.range (r + 1), C (1 / k!) * X i ^ (2 * k)` for global polynomial
optimization on `ℝ^σ`. -/
noncomputable def thetaExpPoly (σ : Type*) [Fintype σ] (r : ℕ) : MvPolynomial σ ℝ :=
  ∑ i : σ, ∑ k ∈ Finset.range (r + 1), C (1 / (k.factorial : ℝ)) * X i ^ (2 * k)

/-- Definitional formula for `Optimization.SumOfSquares.thetaExpPoly`. -/
theorem thetaExpPoly_def (σ : Type*) [Fintype σ] (r : ℕ) :
    thetaExpPoly σ r =
      ∑ i : σ, ∑ k ∈ Finset.range (r + 1), C (1 / (k.factorial : ℝ)) * X i ^ (2 * k) := rfl

@[simp, grind =] theorem eval_thetaExpPoly {σ : Type*} [Fintype σ] (r : ℕ) (x : σ → ℝ) :
    eval x (thetaExpPoly σ r) =
      ∑ i : σ, ∑ k ∈ Finset.range (r + 1), (1 / (k.factorial : ℝ)) * x i ^ (2 * k) := by
  simp [thetaExpPoly_def]

/-- `thetaExpPoly σ r` is a bounded-degree sum of squares of half-degree at most `r`. -/
theorem isBoundedDegreeSOS_thetaExpPoly (σ : Type*) [Fintype σ] (r : ℕ) :
    IsBoundedDegreeSOS r (thetaExpPoly σ r) := by
  rw [thetaExpPoly_def]
  refine IsBoundedDegreeSOS.sum fun i _ ↦ IsBoundedDegreeSOS.sum fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← smul_eq_C_mul, mul_comm 2 k, pow_mul]
  refine IsBoundedDegreeSOS.smul (by positivity) (isBoundedDegreeSOS_sq ?_)
  exact (totalDegree_pow (X i) k).trans (by simp [totalDegree_X, hkr])

/-- `thetaExpPoly σ r` is a sum of squares in `MvPolynomial σ ℝ`. -/
theorem isSumSq_thetaExpPoly (σ : Type*) [Fintype σ] (r : ℕ) :
    IsSumSq (thetaExpPoly σ r) :=
  (isBoundedDegreeSOS_thetaExpPoly σ r).isSumSq

/-- `thetaExpPoly σ r` has total degree at most `2 * r`. -/
theorem totalDegree_thetaExpPoly_le (σ : Type*) [Fintype σ] (r : ℕ) :
    (thetaExpPoly σ r).totalDegree ≤ 2 * r :=
  (isBoundedDegreeSOS_thetaExpPoly σ r).totalDegree_le

/-- On any coordinate box `[-b, b]^σ`, `thetaExpPoly σ r` is uniformly bounded above for all
`r : ℕ` by `|σ| * exp (b ^ 2)`. -/
theorem eval_thetaExpPoly_le_card_mul_exp {σ : Type*} [Fintype σ] (r : ℕ) {b : ℝ}
    {x : σ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-b) b) :
    eval x (thetaExpPoly σ r) ≤ (Fintype.card σ : ℝ) * Real.exp (b ^ 2) := by
  rw [eval_thetaExpPoly]
  calc ∑ i : σ, ∑ k ∈ Finset.range (r + 1), (1 / (k.factorial : ℝ)) * x i ^ (2 * k)
      ≤ ∑ _i : σ, Real.exp (b ^ 2) := Finset.sum_le_sum fun i _ ↦ by
        have hxsq : x i ^ 2 ≤ b ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx i)) 2
        calc ∑ k ∈ Finset.range (r + 1), (1 / (k.factorial : ℝ)) * x i ^ (2 * k)
            ≤ ∑ k ∈ Finset.range (r + 1), (b ^ 2) ^ k / (k.factorial : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [pow_mul, one_div_mul_eq_div]
                gcongr
          _ ≤ Real.exp (b ^ 2) := Real.sum_le_exp_of_nonneg (sq_nonneg b) (r + 1)
    _ = (Fintype.card σ : ℝ) * Real.exp (b ^ 2) := by simp

end PerturbationPolynomials

/-! ### Lasserre–Netzer perturbed box SOS theorem -/

section LasserreNetzerBox

private lemma linearMap_apply_eq_sum_monomial' {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (p : MvPolynomial σ ℝ) :
    L p = ∑ α ∈ p.support, p.coeff α * L (monomial α 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← mul_one (p.coeff α), ← C_mul_monomial, mul_one, ← smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma exists_isSumSq_add_smul_thetaBoxUnitPoly_nonempty {σ : Type*} [Fintype σ]
    [Nonempty σ] (f : MvPolynomial σ ℝ)
    (hf : ∀ x : σ → ℝ, (∀ i, x i ∈ Set.Icc (-1) 1) → 0 ≤ eval x f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ rHat : ℕ, 1 ≤ rHat ∧ ∀ r ≥ rHat, IsSumSq (f + ε • thetaBoxUnitPoly σ r) := by
  by_contra! hnot
  have hex_next : ∀ N : ℕ, ∃ r ≥ N, ¬ IsSumSq (f + ε • thetaBoxUnitPoly σ r) := fun N ↦ by
    obtain ⟨r, hrN, hr⟩ := hnot (max N 1) (le_max_right N 1)
    exact ⟨r, (le_max_left N 1).trans hrN, hr⟩
  let d₀ : ℕ := max 1 f.totalDegree
  let r : ℕ → ℕ := Nat.rec
    ((hex_next (d₀ + 1)).choose)
    (fun _ prev ↦ (hex_next (prev + 1)).choose)
  have hr_ge_d₀ : ∀ n, d₀ + 1 ≤ r n := fun n ↦ by
    induction n with
    | zero => exact (hex_next (d₀ + 1)).choose_spec.1
    | succ n ih => exact ih.trans ((hex_next (r n + 1)).choose_spec.1.trans' (by omega))
  have hr_strictMono : StrictMono r := strictMono_nat_of_lt_succ fun n ↦
    (hex_next (r n + 1)).choose_spec.1
  have hr_not_sos : ∀ n, ¬ IsSumSq (f + ε • thetaBoxUnitPoly σ (r n)) := fun n ↦ by
    cases n with
    | zero => exact (hex_next (d₀ + 1)).choose_spec.2
    | succ n => exact (hex_next (r n + 1)).choose_spec.2
  have hdeg_f_le : ∀ n, f.totalDegree ≤ r n := fun n ↦ by
    have := hr_ge_d₀ n
    omega
  have hdeg_p_le : ∀ n, (f + ε • thetaBoxUnitPoly σ (r n)).totalDegree ≤ 2 * r n := fun n ↦ by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (hdeg_f_le n).trans (by omega)
    · exact (totalDegree_smul_le _ _).trans (totalDegree_thetaBoxUnitPoly_le σ (r n))
  have hp_not_bsos : ∀ n, ¬ IsBoundedDegreeSOS (r n) (f + ε • thetaBoxUnitPoly σ (r n)) :=
    fun n h ↦ hr_not_sos n h.isSumSq
  have hsep_exists : ∀ n, ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      L 1 = 1 ∧
      (∀ q, IsBoundedDegreeSOS (r n) q → 0 ≤ L q) ∧
      L (f + ε • thetaBoxUnitPoly σ (r n)) < 0 := fun n ↦ by
    obtain ⟨L₀, -, hL₀_sos, hL₀_neg⟩ :=
      exists_separating_linearMap (hdeg_p_le n) (hp_not_bsos n)
    have hL₀_1_pos : 0 < L₀ 1 := by
      have hL₀_theta : 0 ≤ L₀ (thetaBoxUnitPoly σ (r n)) :=
        hL₀_sos _ (isBoundedDegreeSOS_thetaBoxUnitPoly σ (r n))
      have hL₀_f_neg : L₀ f < 0 := by
        rw [map_add, map_smul, smul_eq_mul] at hL₀_neg
        nlinarith
      exact linearMap_pos_one_of_sos (hdeg_f_le n) hL₀_sos hL₀_f_neg
    refine ⟨(L₀ 1)⁻¹ • L₀, ?_, fun q hq ↦ ?_, ?_⟩
    · simp [inv_mul_cancel₀ hL₀_1_pos.ne']
    · exact mul_nonneg (inv_nonneg.mpr hL₀_1_pos.le) (hL₀_sos q hq)
    · exact mul_neg_of_pos_of_neg (inv_pos.mpr hL₀_1_pos) hL₀_neg
  choose L_raw hL_1 hL_sos hL_neg using hsep_exists
  let K_f : ℕ := f.totalDegree
  have hKf : f.totalDegree ≤ 2 ^ K_f := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hr_ge_Kf : ∀ᶠ n in atTop, 2 ^ K_f ≤ r n :=
    hr_strictMono.tendsto_atTop.eventually (eventually_ge_atTop (2 ^ K_f))
  let W_f : ℝ := ∑ α ∈ f.support, |f.coeff α|
  have hW_nn : 0 ≤ W_f := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpow2 : Tendsto (fun n ↦ (2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) atTop (𝓝 0) := by
    have hdiv : (fun n ↦ (2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) =
        fun n ↦ (2 : ℝ) ^ (2 * 2 ^ K_f) * ((1 / 4 : ℝ) ^ r n) := by
      ext n
      rw [div_eq_mul_inv, mul_comm 2 (r n), pow_mul (2 : ℝ) (r n) 2, ← inv_pow]
      congr 1
      have hsq : ((2 : ℝ) ^ r n)⁻¹ ^ 2 = ((2 : ℝ) ^ 2)⁻¹ ^ r n := by
        rw [← inv_pow, ← pow_mul, mul_comm (r n) 2, pow_mul, inv_pow]
      have h4 : ((2 : ℝ) ^ 2)⁻¹ = (1 / 4 : ℝ) := by norm_num
      rw [hsq, h4]
    rw [hdiv]
    have h0 : Tendsto (fun n ↦ (2 : ℝ) ^ (2 * 2 ^ K_f) * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
    exact h0.comp hr_strictMono.tendsto_atTop
  have hsmall : ∀ᶠ n in atTop,
      (W_f / 2) * ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) ≤ ε / 2 := by
    have hlim : Tendsto (fun n ↦ (W_f / 2) * ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow2
    exact (hlim.eventually (gt_mem_nhds (half_pos hε))).mono fun _ h ↦ h.le
  let M₀ : ℝ := (W_f / 2) * (2 + (Fintype.card σ : ℝ) * (2 : ℝ) ^ (2 * 2 ^ K_f))
  have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have htheta_bd : ∀ᶠ n in atTop, L_raw n (thetaBoxUnitPoly σ (r n)) ≤ 2 * M₀ / ε := by
    filter_upwards [hr_ge_Kf, hsmall] with n hnr hsm
    have hmon_bd : ∀ α ∈ f.support,
        |L_raw n (monomial α 1)| ≤
          (2 + (Fintype.card σ : ℝ) * (2 : ℝ) ^ (2 * 2 ^ K_f) +
            ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) *
              L_raw n (thetaBoxUnitPoly σ (r n))) / 2 := fun α hα ↦ by
      have hα_deg : α.degree ≤ r n := (le_totalDegree hα).trans (hdeg_f_le n)
      have hcs := abs_riesz_le_one_add_sq (hL_sos n) (hL_1 n)
        ((totalDegree_monomial_le α 1).trans hα_deg) zero_lt_one
      rw [inv_one, one_mul, sq, monomial_mul_monomial, one_mul, ← two_nsmul] at hcs
      have ham := am_gm_monomial_bound (hL_sos n) α K_f ((le_totalDegree hα).trans hKf) hnr
      rw [hL_1 n] at ham
      have hpow_dom : ∀ i : σ, L_raw n (X i ^ (2 * 2 ^ K_f)) ≤
          (2 : ℝ) ^ (2 * 2 ^ K_f) +
            ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) *
              L_raw n (X i ^ (2 * r n)) := fun i ↦ by
        have hdom := hL_sos n _ (isBoundedDegreeSOS_power_domination (r n) (2 ^ K_f) hnr i
          (by norm_num : (1 : ℝ) ≤ 2))
        rw [map_sub, map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul,
          C_eq_smul_one, map_smul, smul_eq_mul, hL_1 n, mul_one] at hdom
        linarith
      have hsum_X : ∑ i : σ, L_raw n (X i ^ (2 * 2 ^ K_f)) ≤
          (Fintype.card σ : ℝ) * (2 : ℝ) ^ (2 * 2 ^ K_f) +
            ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) *
              L_raw n (thetaBoxUnitPoly σ (r n)) := by
        have htheta_eq : L_raw n (thetaBoxUnitPoly σ (r n)) =
            1 + ∑ i : σ, L_raw n (X i ^ (2 * r n)) := by
          rw [thetaBoxUnitPoly_def, map_add, hL_1 n, map_sum]
        have hsum_rn : ∑ i : σ, L_raw n (X i ^ (2 * r n)) ≤
            L_raw n (thetaBoxUnitPoly σ (r n)) := by linarith
        calc ∑ i : σ, L_raw n (X i ^ (2 * 2 ^ K_f))
            ≤ ∑ _i : σ, (2 : ℝ) ^ (2 * 2 ^ K_f) +
                ∑ i : σ, ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) *
                  L_raw n (X i ^ (2 * r n)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun i _ ↦ hpow_dom i
          _ = (Fintype.card σ : ℝ) * (2 : ℝ) ^ (2 * 2 ^ K_f) +
                ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) *
                  ∑ i : σ, L_raw n (X i ^ (2 * r n)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          _ ≤ (Fintype.card σ : ℝ) * (2 : ℝ) ^ (2 * 2 ^ K_f) +
                ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) *
                  L_raw n (thetaBoxUnitPoly σ (r n)) := by
              gcongr
      linarith
    have hf_abs : |L_raw n f| ≤
        M₀ + (W_f / 2) * ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) *
          L_raw n (thetaBoxUnitPoly σ (r n)) := by
      rw [linearMap_apply_eq_sum_monomial']
      calc |∑ α ∈ f.support, f.coeff α * L_raw n (monomial α 1)|
          ≤ ∑ α ∈ f.support, |f.coeff α| * |L_raw n (monomial α 1)| := by
            simp_rw [← abs_mul]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α ∈ f.support, |f.coeff α| *
              ((2 + (Fintype.card σ : ℝ) * (2 : ℝ) ^ (2 * 2 ^ K_f) +
                ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) *
                  L_raw n (thetaBoxUnitPoly σ (r n))) / 2) :=
            Finset.sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_left (hmon_bd α hα) (abs_nonneg _)
        _ = M₀ + (W_f / 2) * ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) *
              L_raw n (thetaBoxUnitPoly σ (r n)) := by
            rw [← Finset.sum_mul]
            dsimp only [M₀, W_f]
            ring
    have htheta_nn : 0 ≤ L_raw n (thetaBoxUnitPoly σ (r n)) :=
      hL_sos n _ (isBoundedDegreeSOS_thetaBoxUnitPoly σ (r n))
    have hmul_le : (W_f / 2) * ((2 : ℝ) ^ (2 * 2 ^ K_f) / (2 : ℝ) ^ (2 * r n)) *
        L_raw n (thetaBoxUnitPoly σ (r n)) ≤
        (ε / 2) * L_raw n (thetaBoxUnitPoly σ (r n)) :=
      mul_le_mul_of_nonneg_right hsm htheta_nn
    have hLf_lt : L_raw n f + ε * L_raw n (thetaBoxUnitPoly σ (r n)) < 0 := by
      simpa only [map_add, map_smul, smul_eq_mul] using hL_neg n
    have hLf_ge : -(M₀ + (ε / 2) * L_raw n (thetaBoxUnitPoly σ (r n))) ≤ L_raw n f :=
      (abs_le.mp (hf_abs.trans (by linarith))).1
    have hcomb : (ε / 2) * L_raw n (thetaBoxUnitPoly σ (r n)) ≤ M₀ := by linarith
    exact (le_div_iff₀ hε).mpr (by linarith)
  let B₀ : ℝ := 2 * M₀ / ε
  have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hX_even_bd : ∀ (i : σ) (m : ℕ) (c : ℝ), 1 < c →
      ∀ᶠ n in atTop,
        L_raw n (X i ^ (2 * m)) ≤ c ^ (2 * m) + (c ^ (2 * m) / c ^ (2 * r n)) * B₀ := by
    intro i m c hc
    filter_upwards [hr_strictMono.tendsto_atTop.eventually (eventually_ge_atTop m),
      htheta_bd] with n hmn htb
    have hdom := hL_sos n _ (isBoundedDegreeSOS_power_domination (r n) m hmn i hc.le)
    rw [map_sub, map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      C_eq_smul_one, map_smul, smul_eq_mul, hL_1 n, mul_one] at hdom
    have hX_le : L_raw n (X i ^ (2 * r n)) ≤ B₀ := by
      have htheta_eq : L_raw n (thetaBoxUnitPoly σ (r n)) =
          1 + ∑ j : σ, L_raw n (X j ^ (2 * r n)) := by
        rw [thetaBoxUnitPoly_def, map_add, hL_1 n, map_sum]
      have hj_nn : ∀ j : σ, 0 ≤ L_raw n (X j ^ (2 * r n)) := fun j ↦ by
        rw [mul_comm 2 (r n), pow_mul]
        exact hL_sos n _ (isBoundedDegreeSOS_sq ((totalDegree_pow (X j) (r n)).trans (by
          simp [totalDegree_X])))
      have hsingle : L_raw n (X i ^ (2 * r n)) ≤ ∑ j : σ, L_raw n (X j ^ (2 * r n)) :=
        Finset.single_le_sum (fun j _ ↦ hj_nn j) (Finset.mem_univ i)
      linarith
    have hcoef_nn : 0 ≤ c ^ (2 * m) / c ^ (2 * r n) := by positivity
    nlinarith
  have hX_even_bd2 : ∀ (i : σ) (m : ℕ),
      ∀ᶠ n in atTop, L_raw n (X i ^ (2 * m)) ≤ (2 : ℝ) ^ (2 * m) + B₀ := by
    intro i m
    filter_upwards [hX_even_bd i m 2 (by norm_num),
      hr_strictMono.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn hmn
    have hratio : (2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (2 * r n) ≤ 1 :=
      div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    nlinarith
  let C_mon : (σ →₀ ℕ) → ℝ := fun α ↦
    (2 + (Fintype.card σ : ℝ) * ((2 : ℝ) ^ (2 * 2 ^ α.degree) + B₀)) / 2
  have hC_nn : ∀ α, 0 ≤ C_mon α := fun α ↦ by dsimp [C_mon]; positivity
  have hmon_bound : ∀ α : σ →₀ ℕ, ∀ᶠ n in atTop, |L_raw n (monomial α 1)| ≤ C_mon α := by
    intro α
    have hα_pow : α.degree ≤ 2 ^ α.degree := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have hall : ∀ᶠ n in atTop,
        2 ^ α.degree ≤ r n ∧
          ∀ i : σ, L_raw n (X i ^ (2 * 2 ^ α.degree)) ≤ (2 : ℝ) ^ (2 * 2 ^ α.degree) + B₀ :=
      (hr_strictMono.tendsto_atTop.eventually (eventually_ge_atTop (2 ^ α.degree))).and
        (eventually_all.mpr fun i ↦ hX_even_bd2 i (2 ^ α.degree))
    filter_upwards [hall] with n ⟨hnr, hXi⟩
    have hα_rn : α.degree ≤ r n := hα_pow.trans hnr
    have hcs := abs_riesz_le_one_add_sq (hL_sos n) (hL_1 n)
      ((totalDegree_monomial_le α 1).trans hα_rn) zero_lt_one
    rw [inv_one, one_mul, sq, monomial_mul_monomial, one_mul, ← two_nsmul] at hcs
    have ham := am_gm_monomial_bound (hL_sos n) α α.degree hα_pow hnr
    rw [hL_1 n] at ham
    have hsum_le : ∑ i : σ, L_raw n (X i ^ (2 * 2 ^ α.degree)) ≤
        (Fintype.card σ : ℝ) * ((2 : ℝ) ^ (2 * 2 ^ α.degree) + B₀) := by
      calc ∑ i : σ, L_raw n (X i ^ (2 * 2 ^ α.degree))
          ≤ ∑ _i : σ, ((2 : ℝ) ^ (2 * 2 ^ α.degree) + B₀) :=
            Finset.sum_le_sum fun i _ ↦ hXi i
        _ = (Fintype.card σ : ℝ) * ((2 : ℝ) ^ (2 * 2 ^ α.degree) + B₀) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1_le : L_raw n (monomial (2 • α) 1) ≤
        1 + (Fintype.card σ : ℝ) * ((2 : ℝ) ^ (2 * 2 ^ α.degree) + B₀) := by
      linarith
    dsimp only [C_mon]
    linarith
  obtain ⟨L, φ, hφ_mono, hL1, hL_sq, hlim⟩ :=
    linearMap_cluster_of_bounded L_raw C_mon hC_nn hmon_bound hL_1 r hr_strictMono.tendsto_atTop
      hL_sos
  have hLX_le_one : ∀ (i : σ) (m : ℕ), L (X i ^ (2 * m)) ≤ 1 := fun i m ↦ by
    have hXc : ∀ c : ℝ, 1 < c → L (X i ^ (2 * m)) ≤ c ^ (2 * m) := fun c hc ↦ by
      have hpow_lim : Tendsto (fun n ↦ c ^ (2 * m) + (c ^ (2 * m) / c ^ (2 * r (φ n))) * B₀)
          atTop (𝓝 (c ^ (2 * m))) := by
        have hr_lim : Tendsto (fun n ↦ 2 * r (φ n)) atTop atTop :=
          tendsto_atTop_mono (fun n ↦ by omega : ∀ n, r (φ n) ≤ 2 * r (φ n))
            (hr_strictMono.tendsto_atTop.comp hφ_mono.tendsto_atTop)
        have hinv : Tendsto (fun n ↦ c ^ (2 * r (φ n))) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt hc).comp hr_lim
        have hzero : Tendsto (fun n ↦ (c ^ (2 * m) / c ^ (2 * r (φ n))) * B₀) atTop (𝓝 0) := by
          simpa only [zero_mul] using
            (tendsto_const_nhds.div_atTop hinv).mul tendsto_const_nhds
        simpa only [add_zero] using tendsto_const_nhds.add hzero
      have hev : ∀ᶠ n in atTop,
          L_raw (φ n) (X i ^ (2 * m)) ≤
            c ^ (2 * m) + (c ^ (2 * m) / c ^ (2 * r (φ n))) * B₀ :=
        (hφ_mono.tendsto_atTop).eventually (hX_even_bd i m c hc)
      exact le_of_tendsto_of_tendsto (hlim _) hpow_lim hev
    have hc_lim : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1)) ^ (2 * m)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1
      simpa only [one_pow] using h1.pow (2 * m)
    exact ge_of_tendsto' hc_lim fun k ↦ hXc _ (by
      have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith)
  have hL_qm_gen : ∀ (g : MvPolynomial σ ℝ) (i : σ), 0 ≤ L (g ^ 2 * (1 - X i ^ 2)) := fun g i ↦ by
    let a : ℕ → ℝ := fun m ↦ L (g ^ 2 * X i ^ (2 * m))
    have ha_nn : ∀ m, 0 ≤ a m := fun m ↦ by
      have heq : g ^ 2 * (X i : MvPolynomial σ ℝ) ^ (2 * m) = (g * X i ^ m) ^ 2 := by ring
      rw [show a m = L (g ^ 2 * X i ^ (2 * m)) from rfl, heq]
      exact hL_sq _
    have ha_lc : ∀ m, a (m + 1) ^ 2 ≤ a m * a (m + 2) := fun m ↦ by
      have hcs := cauchy_schwarz_riesz_sq_all hL_sq (g * X i ^ m) (g * X i ^ (m + 2))
      have h1 : (g * X i ^ m) * (g * X i ^ (m + 2)) = g ^ 2 * X i ^ (2 * (m + 1)) := by ring
      have h2 : (g * X i ^ m) ^ 2 = g ^ 2 * X i ^ (2 * m) := by ring
      have h3 : (g * X i ^ (m + 2)) ^ 2 = g ^ 2 * X i ^ (2 * (m + 2)) := by ring
      rwa [h1, h2, h3] at hcs
    have ha_bd : ∀ m, a m ≤ Real.sqrt (L (g ^ 4)) := fun m ↦ by
      have hcs := cauchy_schwarz_riesz_sq_all hL_sq (g ^ 2) (X i ^ (2 * m))
      have hg4 : (g ^ 2) ^ 2 = g ^ 4 := by ring
      have hX4 : (X i ^ (2 * m)) ^ 2 = (X i : MvPolynomial σ ℝ) ^ (2 * (2 * m)) := by ring
      rw [hg4, hX4] at hcs
      have hX_bd := hLX_le_one i (2 * m)
      have hg4_nn : 0 ≤ L (g ^ 4) := by rw [← hg4]; exact hL_sq _
      exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_of_le_one_right hg4_nn hX_bd))
    have ha1_le : a 1 ≤ a 0 := logConvex_bounded_first_le_zero ha_nn ha_lc ha_bd
    have hsub : g ^ 2 * (1 - X i ^ 2) = g ^ 2 * X i ^ (2 * 0) - g ^ 2 * X i ^ (2 * 1) := by
      simp [mul_sub]
    rw [hsub, map_sub]
    exact sub_nonneg.mpr ha1_le
  let G : Set (MvPolynomial σ ℝ) := Set.range fun i : σ ↦ (1 : MvPolynomial σ ℝ) - X i ^ 2
  have hL_qm : ∀ q ∈ AddSubmonoid.quadraticModuleClosure G, 0 ≤ L q := by
    intro q hq
    rw [AddSubmonoid.quadraticModuleClosure_def] at hq
    induction hq using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨g, rfl⟩ | ⟨g, gen, hgen, rfl⟩
      · exact hL_sq g
      · obtain ⟨i, rfl⟩ := hgen
        exact hL_qm_gen g i
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add]; exact add_nonneg ihx ihy
  have hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule :=
    AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mpr
      ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure G, fun i ↦
        ⟨1, by simpa using AddSubmonoid.subset_quadraticModuleClosure G ⟨i, rfl⟩⟩⟩
  have hK_eq : basicClosedSet (AddSubmonoid.quadraticModuleClosure G : Set (MvPolynomial σ ℝ)) =
      {x : σ → ℝ | ∀ i, x i ∈ Set.Icc (-1) 1} := by
    rw [basicClosedSet_quadraticModuleClosure]
    ext x
    simp only [G, mem_basicClosedSet_iff, mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, map_sub, map_one, map_pow, eval_X, sub_nonneg, mem_ofPred_eq,
      mem_Icc]
    refine forall_congr' fun i ↦ ?_
    rw [sq_le_one_iff_abs_le_one, abs_le]
  have hf_pos : ∀ x ∈ basicClosedSet
      (AddSubmonoid.quadraticModuleClosure G : Set (MvPolynomial σ ℝ)),
      0 < eval x (f + C (ε / 2)) := fun x hx ↦ by
    rw [hK_eq] at hx
    have hfx := hf x hx
    rw [map_add, eval_C]
    linarith
  have hput :=
    MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch hf_pos
  have hL_put : 0 ≤ L (f + C (ε / 2)) := hL_qm _ hput
  have hLf_eq : L (f + C (ε / 2)) = L f + ε / 2 := by
    rw [map_add, C_eq_smul_one, map_smul, smul_eq_mul, hL1, mul_one]
  have hLf_le : L f ≤ -ε := by
    have hev : ∀ᶠ n in atTop, L_raw (φ n) f ≤ -ε := by
      filter_upwards with n
      have htheta_ge1 : 1 ≤ L_raw (φ n) (thetaBoxUnitPoly σ (r (φ n))) := by
        rw [thetaBoxUnitPoly_def, map_add, hL_1 (φ n), map_sum]
        have hsum_nn : 0 ≤ ∑ i : σ, L_raw (φ n) (X i ^ (2 * r (φ n))) :=
          Finset.sum_nonneg fun i _ ↦ by
            rw [mul_comm 2 (r (φ n)), pow_mul]
            exact hL_sos (φ n) _ (isBoundedDegreeSOS_sq ((totalDegree_pow (X i) _).trans (by
              simp [totalDegree_X])))
        linarith
      have hneg := hL_neg (φ n)
      rw [map_add, map_smul, smul_eq_mul] at hneg
      nlinarith
    exact le_of_tendsto (hlim f) hev
  linarith

/-- **Lasserre–Netzer Perturbed Box SOS Theorem** (unit hypercube `[-1, 1]^σ`):
if `f : MvPolynomial σ ℝ` in finitely many variables (`[Fintype σ]`) is nonnegative on the unit
hypercube `[-1, 1]^σ`, then for every `ε > 0` there exists `rHat ≥ 1` such that
`f + ε • thetaBoxUnitPoly σ r` is a sum of squares for every `r ≥ rHat`. -/
theorem exists_isSumSq_add_smul_thetaBoxUnitPoly {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ ℝ) (hf : ∀ x : σ → ℝ, (∀ i, x i ∈ Set.Icc (-1) 1) → 0 ≤ eval x f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ rHat : ℕ, 1 ≤ rHat ∧ ∀ r ≥ rHat, IsSumSq (f + ε • thetaBoxUnitPoly σ r) := by
  by_cases hne : Nonempty σ
  · exact exists_isSumSq_add_smul_thetaBoxUnitPoly_nonempty f hf hε
  · rw [not_nonempty_iff] at hne
    refine ⟨1, le_rfl, fun r _ ↦ ?_⟩
    have hf_const : f = C (eval isEmptyElim f) := by
      have heq : f.support ⊆ {0} := fun α _ ↦ by
        rw [Finset.mem_singleton]
        ext i; exact isEmptyElim i
      calc f = ∑ α ∈ f.support, monomial α (f.coeff α) := f.as_sum
        _ = ∑ α ∈ ({0} : Finset (σ →₀ ℕ)), monomial α (f.coeff α) :=
            Finset.sum_subset heq fun α _ hα ↦ by rw [notMem_support_iff.mp hα, monomial_zero]
        _ = C (f.coeff 0) := by simp
        _ = C (eval isEmptyElim f) := by
            congr 1
            rw [eval_eq']
            rw [Finset.sum_subset heq fun α _ hα ↦ by simp [notMem_support_iff.mp hα]]
            simp
    have htheta : thetaBoxUnitPoly σ r = 1 := by
      rw [thetaBoxUnitPoly_def, Finset.sum_eq_zero (fun i _ ↦ isEmptyElim i), add_zero]
    rw [hf_const, htheta, smul_eq_C_mul, mul_one, ← map_add]
    have hnonneg : 0 ≤ eval isEmptyElim f + ε := by
      have := hf isEmptyElim (fun i ↦ isEmptyElim i)
      linarith
    have hsq : C (eval isEmptyElim f + ε : ℝ) =
        (C (Real.sqrt (eval isEmptyElim f + ε)) : MvPolynomial σ ℝ) ^ 2 := by
      rw [← map_pow, Real.sq_sqrt hnonneg]
    rw [hsq]
    exact (IsSquare.sq _).isSumSq

/-- **Lasserre–Netzer Perturbed Box SOS Theorem** (rescaled box `[-b, b]^σ`, `0 < b`):
if `f : MvPolynomial σ ℝ` is nonnegative on `[-b, b]^σ`, then for every `ε > 0` there exists
`rHat ≥ 1` such that `f + ε • thetaBoxPoly σ r b` is a sum of squares for every `r ≥ rHat`. -/
theorem exists_isSumSq_add_smul_thetaBoxPoly {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ ℝ) {b : ℝ} (hb : 0 < b)
    (hf : ∀ x : σ → ℝ, (∀ i, x i ∈ Set.Icc (-b) b) → 0 ≤ eval x f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ rHat : ℕ, 1 ≤ rHat ∧ ∀ r ≥ rHat, IsSumSq (f + ε • thetaBoxPoly σ r b) := by
  let g : MvPolynomial σ ℝ := aeval (fun i : σ ↦ C b * X i) f
  have hg_nonneg : ∀ y : σ → ℝ, (∀ i, y i ∈ Set.Icc (-1) 1) → 0 ≤ eval y g := fun y hy ↦ by
    have hev : eval y g = eval (fun i ↦ b * y i) f := by
      dsimp only [g]
      rw [← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
      have hfn : (fun i ↦ (aeval y) (C b * X i)) = fun i ↦ b * y i := by
        ext i; simp
      rw [hfn]
    rw [hev]
    refine hf (fun i ↦ b * y i) fun i ↦ ?_
    rcases hy i with ⟨hlo, hhi⟩
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨rHat, hrHat1, hrHat⟩ := exists_isSumSq_add_smul_thetaBoxUnitPoly g hg_nonneg hε
  refine ⟨rHat, hrHat1, fun r hr ↦ ?_⟩
  let φ : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ := aeval (fun i : σ ↦ C b⁻¹ * X i)
  have hφ_g : φ g = f := by
    have hcomp : φ.comp (aeval (fun i : σ ↦ C b * X i)) = AlgHom.id ℝ (MvPolynomial σ ℝ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.coe_id, id_eq, φ]
      rw [map_mul, aeval_C, algebraMap_eq, aeval_X, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb.ne',
        map_one, one_mul]
    exact AlgHom.congr_fun hcomp f
  have hφ_theta : φ (thetaBoxUnitPoly σ r) = thetaBoxPoly σ r b :=
    aeval_scale_thetaBoxUnitPoly r b
  have hφ_sum : φ (g + ε • thetaBoxUnitPoly σ r) = f + ε • thetaBoxPoly σ r b := by
    rw [map_add, map_smul, hφ_g, hφ_theta]
  rw [← hφ_sum]
  have hdeg : (g + ε • thetaBoxUnitPoly σ r).totalDegree ≤
      2 * ((g + ε • thetaBoxUnitPoly σ r).totalDegree + 1) := by omega
  obtain ⟨k, q, -, hq⟩ :=
    isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le (hrHat r hr) hdeg
  have hsum_sq : φ (g + ε • thetaBoxUnitPoly σ r) = ∑ j : Fin k, (φ (q j)) ^ 2 := by
    rw [hq, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_pow φ (q j) 2
  rw [hsum_sq]
  exact IsSumSq.sum_sq Finset.univ fun j ↦ φ (q j)

end LasserreNetzerBox

/-! ### Lasserre perturbed global SOS theorem -/

section LasserreExp

private lemma isBoundedDegreeSOS_exp_domination {σ : Type*} (d m : ℕ) (hm : m + 1 ≤ d)
    (i : σ) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧
      IsBoundedDegreeSOS d
        (C B + C δ * (X i : MvPolynomial σ ℝ) ^ (2 * (m + 1)) -
          C A * (X i : MvPolynomial σ ℝ) ^ (2 * m)) := by
  let B : ℝ := max A (A ^ (m + 1) / δ ^ m)
  refine ⟨B, le_max_of_le_left hA, ?_⟩
  let q : Polynomial ℝ :=
    Polynomial.C B + Polynomial.C δ * Polynomial.X ^ (2 * (m + 1)) -
      Polynomial.C A * Polynomial.X ^ (2 * m)
  have hq_eq : Polynomial.aeval (X i : MvPolynomial σ ℝ) q =
      C B + C δ * (X i : MvPolynomial σ ℝ) ^ (2 * (m + 1)) -
        C A * (X i : MvPolynomial σ ℝ) ^ (2 * m) := by
    simp [q]
  rw [← hq_eq]
  refine isBoundedDegreeSOS_univariate_eval d i q ?_ fun t ↦ ?_
  · have h1 : (Polynomial.C B + Polynomial.C δ * Polynomial.X ^ (2 * (m + 1))).natDegree ≤ 2 * d :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)))
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le h1 ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)))
  · simp only [q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases ht : δ * t ^ 2 ≤ A
    · have hpow : (t ^ 2) ^ m ≤ (A / δ) ^ m :=
        pow_le_pow_left₀ (sq_nonneg t) ((le_div_iff₀ hδ).mpr (by linarith)) m
      have hterm : A * t ^ (2 * m) ≤ B := by
        rw [pow_mul]
        calc A * (t ^ 2) ^ m ≤ A * (A / δ) ^ m := mul_le_mul_of_nonneg_left hpow hA
          _ = A ^ (m + 1) / δ ^ m := by rw [div_pow, pow_succ']; ring
          _ ≤ B := le_max_right _ _
      have hrem : 0 ≤ δ * t ^ (2 * (m + 1)) := by
        rw [mul_comm 2 (m + 1), pow_mul]
        positivity
      linarith
    · push Not at ht
      have hterm : A * t ^ (2 * m) ≤ δ * t ^ (2 * (m + 1)) := by
        have hpow : t ^ (2 * (m + 1)) = t ^ (2 * m) * t ^ 2 := by
          rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
        rw [hpow]
        have htm_nn : 0 ≤ t ^ (2 * m) := by rw [mul_comm 2 m, pow_mul]; exact sq_nonneg _
        calc A * t ^ (2 * m) ≤ (δ * t ^ 2) * t ^ (2 * m) :=
            mul_le_mul_of_nonneg_right ht.le htm_nn
          _ = δ * (t ^ (2 * m) * t ^ 2) := by ring
      have hB_nn : 0 ≤ B := le_max_of_le_left hA
      linarith

private lemma satisfiesCarlemanSeries_sqrt_factorial_bound {B : ℝ} (hB : 0 < B) {m : ℕ → ℝ}
    (hm_bd : ∀ k, m k ≤ B * (k.factorial : ℝ)) :
    ProbabilityTheory.SatisfiesCarlemanSeries (fun k : ℕ ↦ Real.sqrt (m k)) := by
  by_cases hnonpos : ∃ n : ℕ, Real.sqrt (m (n + 1)) ≤ 0
  · exact ProbabilityTheory.satisfiesCarlemanSeries_of_exists_nonpos hnonpos
  · push Not at hnonpos
    rw [ProbabilityTheory.satisfiesCarlemanSeries_iff_not_summable hnonpos]
    have hcomp : ∀ n : ℕ, (min 1 B⁻¹ / 2) * (1 / ((n : ℝ) + 1)) ≤
        (Real.sqrt (m (n + 1))) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) := fun n ↦ by
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfac : ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℝ) ^ (n + 1)) := by
        exact_mod_cast Nat.factorial_le_pow (n + 1)
      have hB_le : m (n + 1) ≤ (max 1 B * ((n : ℝ) + 1)) ^ (2 * (n + 1)) := by
        have h1B : B ≤ (max 1 B) ^ (2 * (n + 1)) := by
          have hm1 : 1 ≤ max 1 B := le_max_left 1 B
          exact (le_max_right 1 B).trans (le_self_pow₀ hm1 (by omega))
        have hn1_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith
        calc m (n + 1) ≤ B * ((n + 1).factorial : ℝ) := hm_bd (n + 1)
          _ ≤ (max 1 B) ^ (2 * (n + 1)) * ((n : ℝ) + 1) ^ (n + 1) :=
              mul_le_mul h1B (by exact_mod_cast hfac) (by positivity) (by positivity)
          _ ≤ (max 1 B) ^ (2 * (n + 1)) * (((n : ℝ) + 1) ^ 2) ^ (n + 1) := by
              gcongr
          _ = (max 1 B * ((n : ℝ) + 1)) ^ (2 * (n + 1)) := by
              rw [← pow_mul, mul_comm 2 (n + 1), mul_pow]
      have hsqrt_le : Real.sqrt (m (n + 1)) ≤ (max 1 B * ((n : ℝ) + 1)) ^ (n + 1) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [← pow_mul, mul_comm (n + 1) 2]
        exact hB_le
      have hrpow_le : (Real.sqrt (m (n + 1))) ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
          max 1 B * ((n : ℝ) + 1) := by
        calc (Real.sqrt (m (n + 1))) ^ ((1 : ℝ) / ((n : ℝ) + 1))
            ≤ ((max 1 B * ((n : ℝ) + 1)) ^ (n + 1)) ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
              Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le (by positivity)
          _ = max 1 B * ((n : ℝ) + 1) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              have hexp : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by
                push_cast; field_simp
              rw [hexp, Real.rpow_one]
      have hneg_rpow : (Real.sqrt (m (n + 1))) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) =
          ((Real.sqrt (m (n + 1))) ^ ((1 : ℝ) / ((n : ℝ) + 1)))⁻¹ := by
        rw [show -(1 : ℝ) / ((n : ℝ) + 1) = -((1 : ℝ) / ((n : ℝ) + 1)) by ring,
          Real.rpow_neg (Real.sqrt_nonneg _)]
      rw [hneg_rpow]
      have hinv : (max 1 B * ((n : ℝ) + 1))⁻¹ ≤
          ((Real.sqrt (m (n + 1))) ^ ((1 : ℝ) / ((n : ℝ) + 1)))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos (hnonpos n) _) hrpow_le
      have hconst : (min 1 B⁻¹ / 2) * (1 / ((n : ℝ) + 1)) ≤ (max 1 B * ((n : ℝ) + 1))⁻¹ := by
        rw [mul_inv, one_div]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hinv_max : (max 1 B)⁻¹ = min 1 B⁻¹ := by
          rcases le_total 1 B with h1B | h1B
          · rw [max_eq_right h1B, min_eq_right ((inv_le_one_iff₀).mpr (Or.inr h1B))]
          · rw [max_eq_left h1B, min_eq_left ((one_le_inv₀ hB).mpr h1B), inv_one]
        rw [hinv_max]
        have hmin_nn : 0 ≤ min 1 B⁻¹ := le_min zero_le_one (inv_nonneg.mpr hB.le)
        exact div_le_self hmin_nn (by norm_num)
      exact hconst.trans hinv
    intro hsum
    have hsum_scaled : Summable fun n : ℕ ↦ (min 1 B⁻¹ / 2) * (1 / ((n : ℝ) + 1)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hcomp hsum
    have hc_pos : min 1 B⁻¹ / 2 ≠ 0 := by
      have : 0 < min 1 B⁻¹ := lt_min zero_lt_one (inv_pos.mpr hB)
      linarith
    have hharm : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      have := hsum_scaled.mul_left (min 1 B⁻¹ / 2)⁻¹
      simpa only [← mul_assoc, inv_mul_cancel₀ hc_pos, one_mul] using this
    have hharm0 : Summable fun n : ℕ ↦ 1 / (n : ℝ) := by
      rw [← summable_nat_add_iff 1]
      simpa only [Nat.cast_add, Nat.cast_one] using hharm
    exact Real.not_summable_one_div_natCast hharm0

private lemma exists_isSumSq_add_smul_thetaExpPoly_nonempty {σ : Type*} [Fintype σ] [Nonempty σ]
    (f : MvPolynomial σ ℝ) (hf : ∀ x : σ → ℝ, 0 ≤ eval x f) {ε : ℝ} (hε : 0 < ε) :
    ∃ rHat : ℕ, 1 ≤ rHat ∧ ∀ r ≥ rHat, IsSumSq (f + ε • thetaExpPoly σ r) := by
  by_contra! hnot
  have hex_next : ∀ N : ℕ, ∃ r ≥ N, ¬ IsSumSq (f + ε • thetaExpPoly σ r) := fun N ↦ by
    obtain ⟨r, hrN, hr⟩ := hnot (max N 1) (le_max_right N 1)
    exact ⟨r, (le_max_left N 1).trans hrN, hr⟩
  let d₀ : ℕ := max 1 f.totalDegree
  let r : ℕ → ℕ := Nat.rec
    ((hex_next (d₀ + 1)).choose)
    (fun _ prev ↦ (hex_next (prev + 1)).choose)
  have hr_ge_d₀ : ∀ n, d₀ + 1 ≤ r n := fun n ↦ by
    induction n with
    | zero => exact (hex_next (d₀ + 1)).choose_spec.1
    | succ n ih => exact ih.trans ((hex_next (r n + 1)).choose_spec.1.trans' (by omega))
  have hr_strictMono : StrictMono r := strictMono_nat_of_lt_succ fun n ↦
    (hex_next (r n + 1)).choose_spec.1
  have hr_not_sos : ∀ n, ¬ IsSumSq (f + ε • thetaExpPoly σ (r n)) := fun n ↦ by
    cases n with
    | zero => exact (hex_next (d₀ + 1)).choose_spec.2
    | succ n => exact (hex_next (r n + 1)).choose_spec.2
  have hdeg_f_le : ∀ n, f.totalDegree ≤ r n := fun n ↦ by have := hr_ge_d₀ n; omega
  have hdeg_p_le : ∀ n, (f + ε • thetaExpPoly σ (r n)).totalDegree ≤ 2 * r n := fun n ↦ by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (hdeg_f_le n).trans (by omega)
    · exact (totalDegree_smul_le _ _).trans (totalDegree_thetaExpPoly_le σ (r n))
  have hp_not_bsos : ∀ n, ¬ IsBoundedDegreeSOS (r n) (f + ε • thetaExpPoly σ (r n)) :=
    fun n h ↦ hr_not_sos n h.isSumSq
  have hsep_exists : ∀ n, ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      L 1 = 1 ∧
      (∀ q, IsBoundedDegreeSOS (r n) q → 0 ≤ L q) ∧
      L (f + ε • thetaExpPoly σ (r n)) < 0 := fun n ↦ by
    obtain ⟨L₀, -, hL₀_sos, hL₀_neg⟩ :=
      exists_separating_linearMap (hdeg_p_le n) (hp_not_bsos n)
    have hL₀_1_pos : 0 < L₀ 1 := by
      have hL₀_theta : 0 ≤ L₀ (thetaExpPoly σ (r n)) :=
        hL₀_sos _ (isBoundedDegreeSOS_thetaExpPoly σ (r n))
      have hL₀_f_neg : L₀ f < 0 := by
        rw [map_add, map_smul, smul_eq_mul] at hL₀_neg
        nlinarith
      exact linearMap_pos_one_of_sos (hdeg_f_le n) hL₀_sos hL₀_f_neg
    refine ⟨(L₀ 1)⁻¹ • L₀, ?_, fun q hq ↦ ?_, ?_⟩
    · simp [inv_mul_cancel₀ hL₀_1_pos.ne']
    · exact mul_nonneg (inv_nonneg.mpr hL₀_1_pos.le) (hL₀_sos q hq)
    · exact mul_neg_of_pos_of_neg (inv_pos.mpr hL₀_1_pos) hL₀_neg
  choose L_raw hL_1 hL_sos hL_neg using hsep_exists
  let K_f : ℕ := f.totalDegree
  have hKf : f.totalDegree ≤ 2 ^ K_f := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  let W_f : ℝ := ∑ α ∈ f.support, |f.coeff α|
  have hW_nn : 0 ≤ W_f := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let δ₀ : ℝ := ε / (max W_f 1 * ((2 ^ K_f + 1).factorial : ℝ))
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hdom_each : ∀ i : σ, ∃ B_i : ℝ, 0 ≤ B_i ∧
      IsBoundedDegreeSOS (2 ^ K_f + 1)
        (C B_i + C δ₀ * (X i : MvPolynomial σ ℝ) ^ (2 * (2 ^ K_f + 1)) -
          C 1 * (X i : MvPolynomial σ ℝ) ^ (2 * 2 ^ K_f)) := fun i ↦
    isBoundedDegreeSOS_exp_domination (2 ^ K_f + 1) (2 ^ K_f) le_rfl i zero_le_one hδ₀_pos
  choose B_coord hB_nn hB_sos using hdom_each
  let B_sum : ℝ := ∑ i : σ, B_coord i
  have hB_sum_nn : 0 ≤ B_sum := Finset.sum_nonneg fun i _ ↦ hB_nn i
  let M₀ : ℝ := (W_f / 2) * (2 + B_sum)
  have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hr_ge_Kf1 : ∀ᶠ n in atTop, 2 ^ K_f + 1 ≤ r n :=
    hr_strictMono.tendsto_atTop.eventually (eventually_ge_atTop (2 ^ K_f + 1))
  have htheta_bd : ∀ᶠ n in atTop, L_raw n (thetaExpPoly σ (r n)) ≤ 2 * M₀ / ε := by
    filter_upwards [hr_ge_Kf1] with n hnr
    have hsum_X : ∑ i : σ, L_raw n (X i ^ (2 * 2 ^ K_f)) ≤
        B_sum + (ε / max W_f 1) * L_raw n (thetaExpPoly σ (r n)) := by
      have hterm : ∀ i : σ, L_raw n (X i ^ (2 * 2 ^ K_f)) ≤
          B_coord i + δ₀ * L_raw n (X i ^ (2 * (2 ^ K_f + 1))) := fun i ↦ by
        have hdom := hL_sos n _ ((hB_sos i).mono hnr)
        rw [map_sub, map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul,
          ← smul_eq_C_mul, map_smul, smul_eq_mul, one_mul,
          C_eq_smul_one, map_smul, smul_eq_mul, hL_1 n, mul_one] at hdom
        linarith
      have hX_le_theta : ∑ i : σ, L_raw n (X i ^ (2 * (2 ^ K_f + 1))) ≤
          ((2 ^ K_f + 1).factorial : ℝ) * L_raw n (thetaExpPoly σ (r n)) := by
        rw [thetaExpPoly_def, map_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [map_sum]
        have hmem : 2 ^ K_f + 1 ∈ Finset.range (r n + 1) :=
          Finset.mem_range.mpr (by omega)
        have hnn_term : ∀ k ∈ Finset.range (r n + 1),
            0 ≤ L_raw n (C (1 / (k.factorial : ℝ)) * X i ^ (2 * k)) := fun k hk ↦ by
          rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
          refine mul_nonneg (by positivity) ?_
          rw [mul_comm 2 k, pow_mul]
          exact hL_sos n _ (isBoundedDegreeSOS_sq ((totalDegree_pow (X i) k).trans (by
            simp [totalDegree_X]; have := Finset.mem_range.mp hk; omega)))
        have hsingle := Finset.single_le_sum hnn_term hmem
        rw [← smul_eq_C_mul, map_smul, smul_eq_mul] at hsingle
        have hfac_ne : ((2 ^ K_f + 1).factorial : ℝ) ≠ 0 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsingle
          (by positivity : (0 : ℝ) ≤ (2 ^ K_f + 1).factorial)
        rwa [← mul_assoc, mul_one_div_cancel hfac_ne, one_mul] at hmul
      calc ∑ i : σ, L_raw n (X i ^ (2 * 2 ^ K_f))
          ≤ ∑ i : σ, (B_coord i + δ₀ * L_raw n (X i ^ (2 * (2 ^ K_f + 1)))) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = B_sum + δ₀ * ∑ i : σ, L_raw n (X i ^ (2 * (2 ^ K_f + 1))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ B_sum + δ₀ * (((2 ^ K_f + 1).factorial : ℝ) * L_raw n (thetaExpPoly σ (r n))) := by
            gcongr
        _ = B_sum + (ε / max W_f 1) * L_raw n (thetaExpPoly σ (r n)) := by
            dsimp only [δ₀]
            have hfac_ne : ((2 ^ K_f + 1).factorial : ℝ) ≠ 0 := by positivity
            have hmax_ne : max W_f 1 ≠ 0 := by positivity
            field_simp [hfac_ne, hmax_ne]
    have hf_abs : |L_raw n f| ≤ M₀ + (ε / 2) * L_raw n (thetaExpPoly σ (r n)) := by
      have hmon_bd : ∀ α ∈ f.support,
          |L_raw n (monomial α 1)| ≤
            (2 + B_sum + (ε / max W_f 1) * L_raw n (thetaExpPoly σ (r n))) / 2 := fun α hα ↦ by
        have hα_deg : α.degree ≤ r n := (le_totalDegree hα).trans (hdeg_f_le n)
        have hcs := abs_riesz_le_one_add_sq (hL_sos n) (hL_1 n)
          ((totalDegree_monomial_le α 1).trans hα_deg) zero_lt_one
        rw [inv_one, one_mul, sq, monomial_mul_monomial, one_mul, ← two_nsmul] at hcs
        have ham := am_gm_monomial_bound (hL_sos n) α K_f ((le_totalDegree hα).trans hKf)
          (by omega)
        rw [hL_1 n] at ham
        linarith
      rw [linearMap_apply_eq_sum_monomial']
      calc |∑ α ∈ f.support, f.coeff α * L_raw n (monomial α 1)|
          ≤ ∑ α ∈ f.support, |f.coeff α| * |L_raw n (monomial α 1)| := by
            simp_rw [← abs_mul]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α ∈ f.support, |f.coeff α| *
              ((2 + B_sum + (ε / max W_f 1) * L_raw n (thetaExpPoly σ (r n))) / 2) :=
            Finset.sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_left (hmon_bd α hα) (abs_nonneg _)
        _ = M₀ + (W_f / 2) * (ε / max W_f 1) * L_raw n (thetaExpPoly σ (r n)) := by
            rw [← Finset.sum_mul]; dsimp only [M₀, W_f]; ring
        _ ≤ M₀ + (ε / 2) * L_raw n (thetaExpPoly σ (r n)) := by
            have htheta_nn : 0 ≤ L_raw n (thetaExpPoly σ (r n)) :=
              hL_sos n _ (isBoundedDegreeSOS_thetaExpPoly σ (r n))
            have hW_le : (W_f / 2) * (ε / max W_f 1) ≤ ε / 2 := by
              rw [show (W_f / 2) * (ε / max W_f 1) = (W_f / max W_f 1) * (ε / 2) by ring]
              refine mul_le_of_le_one_left (half_pos hε).le ?_
              exact div_le_one_of_le₀ (le_max_left W_f 1) (by positivity)
            gcongr
    have hLf_lt : L_raw n f + ε * L_raw n (thetaExpPoly σ (r n)) < 0 := by
      simpa only [map_add, map_smul, smul_eq_mul] using hL_neg n
    have hLf_ge : -(M₀ + (ε / 2) * L_raw n (thetaExpPoly σ (r n))) ≤ L_raw n f :=
      (abs_le.mp hf_abs).1
    have hcomb : (ε / 2) * L_raw n (thetaExpPoly σ (r n)) ≤ M₀ := by linarith
    exact (le_div_iff₀ hε).mpr (by linarith)
  let B₀ : ℝ := max (2 * M₀ / ε) 1
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hX_fac_bd : ∀ (i : σ) (m : ℕ),
      ∀ᶠ n in atTop, L_raw n (X i ^ (2 * m)) ≤ B₀ * (m.factorial : ℝ) := by
    intro i m
    filter_upwards [hr_strictMono.tendsto_atTop.eventually (eventually_ge_atTop m),
      htheta_bd] with n hmn htb
    have htb' : L_raw n (thetaExpPoly σ (r n)) ≤ B₀ := htb.trans (le_max_left _ _)
    rw [thetaExpPoly_def, map_sum] at htb'
    have hsingle_i : L_raw n (∑ k ∈ Finset.range (r n + 1),
          C (1 / (k.factorial : ℝ)) * X i ^ (2 * k)) ≤ B₀ := by
      have hterm_nn : ∀ j : σ, 0 ≤ L_raw n (∑ k ∈ Finset.range (r n + 1),
            C (1 / (k.factorial : ℝ)) * X j ^ (2 * k)) := fun j ↦ by
        rw [map_sum]
        refine Finset.sum_nonneg fun k hk ↦ ?_
        rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
        refine mul_nonneg (by positivity) ?_
        rw [mul_comm 2 k, pow_mul]
        exact hL_sos n _ (isBoundedDegreeSOS_sq ((totalDegree_pow (X j) k).trans (by
          simp [totalDegree_X]; have := Finset.mem_range.mp hk; omega)))
      exact (Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)).trans htb'
    rw [map_sum] at hsingle_i
    have hmem : m ∈ Finset.range (r n + 1) := Finset.mem_range.mpr (by omega)
    have hk_nn : ∀ k ∈ Finset.range (r n + 1),
        0 ≤ L_raw n (C (1 / (k.factorial : ℝ)) * X i ^ (2 * k)) := fun k hk ↦ by
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
      refine mul_nonneg (by positivity) ?_
      rw [mul_comm 2 k, pow_mul]
      exact hL_sos n _ (isBoundedDegreeSOS_sq ((totalDegree_pow (X i) k).trans (by
        simp [totalDegree_X]; have := Finset.mem_range.mp hk; omega)))
    have hsingle := (Finset.single_le_sum hk_nn hmem).trans hsingle_i
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul] at hsingle
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsingle (by positivity : (0 : ℝ) ≤ m.factorial)
    rw [← mul_assoc, mul_one_div_cancel hfac_ne, one_mul] at hmul
    linarith
  let C_mon : (σ →₀ ℕ) → ℝ := fun α ↦
    (2 + (Fintype.card σ : ℝ) * (B₀ * ((2 ^ α.degree).factorial : ℝ))) / 2
  have hC_nn : ∀ α, 0 ≤ C_mon α := fun α ↦ by dsimp [C_mon]; positivity
  have hmon_bound : ∀ α : σ →₀ ℕ, ∀ᶠ n in atTop, |L_raw n (monomial α 1)| ≤ C_mon α := by
    intro α
    have hα_pow : α.degree ≤ 2 ^ α.degree := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have hall : ∀ᶠ n in atTop,
        2 ^ α.degree ≤ r n ∧
          ∀ i : σ, L_raw n (X i ^ (2 * 2 ^ α.degree)) ≤ B₀ * ((2 ^ α.degree).factorial : ℝ) :=
      (hr_strictMono.tendsto_atTop.eventually (eventually_ge_atTop (2 ^ α.degree))).and
        (eventually_all.mpr fun i ↦ hX_fac_bd i (2 ^ α.degree))
    filter_upwards [hall] with n ⟨hnr, hXi⟩
    have hα_rn : α.degree ≤ r n := hα_pow.trans hnr
    have hcs := abs_riesz_le_one_add_sq (hL_sos n) (hL_1 n)
      ((totalDegree_monomial_le α 1).trans hα_rn) zero_lt_one
    rw [inv_one, one_mul, sq, monomial_mul_monomial, one_mul, ← two_nsmul] at hcs
    have ham := am_gm_monomial_bound (hL_sos n) α α.degree hα_pow hnr
    rw [hL_1 n] at ham
    have hsum_le : ∑ i : σ, L_raw n (X i ^ (2 * 2 ^ α.degree)) ≤
        (Fintype.card σ : ℝ) * (B₀ * ((2 ^ α.degree).factorial : ℝ)) := by
      have h_const : ∑ _i : σ, (B₀ * ((2 ^ α.degree).factorial : ℝ)) =
          (Fintype.card σ : ℝ) * (B₀ * ((2 ^ α.degree).factorial : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (Finset.sum_le_sum fun i _ ↦ hXi i).trans h_const.le
    have h1_le : L_raw n (monomial (2 • α) 1) ≤
        1 + (Fintype.card σ : ℝ) * (B₀ * ((2 ^ α.degree).factorial : ℝ)) :=
      ham.trans (by linarith)
    dsimp only [C_mon]
    linarith
  obtain ⟨L, φ, hφ_mono, hL1, hL_sq, hlim⟩ :=
    linearMap_cluster_of_bounded L_raw C_mon hC_nn hmon_bound hL_1 r hr_strictMono.tendsto_atTop
      hL_sos
  have hL_sumSq : ∀ q ∈ AddSubmonoid.sumSq (MvPolynomial σ ℝ), 0 ≤ L q := by
    intro q hq
    rw [AddSubmonoid.mem_sumSq] at hq
    induction hq with
    | zero => simp
    | sq_add a b _ =>
      rw [map_add, ← sq]
      exact add_nonneg (hL_sq a) (by assumption)
  have hLX_fac : ∀ (i : σ) (m : ℕ), L (X i ^ (2 * m)) ≤ B₀ * (m.factorial : ℝ) := fun i m ↦
    le_of_tendsto (hlim (X i ^ (2 * m))) ((hφ_mono.tendsto_atTop).eventually (hX_fac_bd i m))
  have hL_carl : ∀ i : σ,
      ProbabilityTheory.SatisfiesCarlemanSeries
        (fun k : ℕ ↦ Real.sqrt (L (X i ^ (2 * k)))) := fun i ↦
    satisfiesCarlemanSeries_sqrt_factorial_bound hB₀_pos (fun k ↦ hLX_fac i k)
  obtain ⟨μ, hμ, -⟩ := ProbabilityTheory.existsUnique_isMvMomentMeasure_of_satisfiesCarlemanSeries
    (AddSubmonoid.isQuadraticModule_sumSq (R := MvPolynomial σ ℝ)) hL_sumSq hL_carl
  have hf_posCone : f ∈ MvPolynomial.posCone
      (MvPolynomial.basicClosedSet
        (AddSubmonoid.sumSq (MvPolynomial σ ℝ) : Set (MvPolynomial σ ℝ))) := by
    rw [MvPolynomial.mem_posCone_iff]
    intro x _
    exact hf x
  have hLf_nonneg : 0 ≤ L f := hμ.nonneg_of_mem_posCone hf_posCone
  have hLf_neg : L f ≤ -ε * (Fintype.card σ : ℝ) := by
    have hev : ∀ᶠ n in atTop, L_raw (φ n) f ≤ -ε * (Fintype.card σ : ℝ) := by
      filter_upwards with n
      have htheta_ge : (Fintype.card σ : ℝ) ≤ L_raw (φ n) (thetaExpPoly σ (r (φ n))) := by
        rw [thetaExpPoly_def, map_sum]
        calc (Fintype.card σ : ℝ) = ∑ _i : σ, (1 : ℝ) := by simp
          _ ≤ ∑ i : σ, L_raw (φ n) (∑ k ∈ Finset.range (r (φ n) + 1),
                C (1 / (k.factorial : ℝ)) * X i ^ (2 * k)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [map_sum]
              have h0_mem : 0 ∈ Finset.range (r (φ n) + 1) := Finset.mem_range.mpr (by omega)
              have hk_nn : ∀ k ∈ Finset.range (r (φ n) + 1),
                  0 ≤ L_raw (φ n) (C (1 / (k.factorial : ℝ)) * X i ^ (2 * k)) := fun k hk ↦ by
                rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
                refine mul_nonneg (by positivity) ?_
                rw [mul_comm 2 k, pow_mul]
                exact hL_sos (φ n) _ (isBoundedDegreeSOS_sq ((totalDegree_pow (X i) k).trans (by
                  simp [totalDegree_X]; have := Finset.mem_range.mp hk; omega)))
              have h0 := Finset.single_le_sum hk_nn h0_mem
              simpa [hL_1 (φ n)] using h0
      have hneg := hL_neg (φ n)
      rw [map_add, map_smul, smul_eq_mul] at hneg
      nlinarith
    exact le_of_tendsto (hlim f) hev
  have hcard_pos : (0 : ℝ) < (Fintype.card σ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

/-- **Lasserre Perturbed Global SOS Theorem**: if a multivariate real polynomial
`f : MvPolynomial σ ℝ` in finitely many variables (`[Fintype σ]`) is globally nonnegative on
`ℝ^σ`, then for every `ε > 0` there exists `rHat ≥ 1` such that `f + ε • thetaExpPoly σ r` is
a sum of squares for every `r ≥ rHat`. -/
theorem exists_isSumSq_add_smul_thetaExpPoly {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ ℝ) (hf : ∀ x : σ → ℝ, 0 ≤ eval x f) {ε : ℝ} (hε : 0 < ε) :
    ∃ rHat : ℕ, 1 ≤ rHat ∧ ∀ r ≥ rHat, IsSumSq (f + ε • thetaExpPoly σ r) := by
  by_cases hne : Nonempty σ
  · exact exists_isSumSq_add_smul_thetaExpPoly_nonempty f hf hε
  · rw [not_nonempty_iff] at hne
    refine ⟨1, le_rfl, fun r _ ↦ ?_⟩
    have hf_const : f = C (eval isEmptyElim f) := by
      have heq : f.support ⊆ {0} := fun α _ ↦ by
        rw [Finset.mem_singleton]
        ext i; exact isEmptyElim i
      calc f = ∑ α ∈ f.support, monomial α (f.coeff α) := f.as_sum
        _ = ∑ α ∈ ({0} : Finset (σ →₀ ℕ)), monomial α (f.coeff α) :=
            Finset.sum_subset heq fun α _ hα ↦ by rw [notMem_support_iff.mp hα, monomial_zero]
        _ = C (f.coeff 0) := by simp
        _ = C (eval isEmptyElim f) := by
            congr 1
            rw [eval_eq']
            rw [Finset.sum_subset heq fun α _ hα ↦ by simp [notMem_support_iff.mp hα]]
            simp
    have htheta : thetaExpPoly σ r = 0 := by
      rw [thetaExpPoly_def, Finset.sum_eq_zero (fun i _ ↦ isEmptyElim i)]
    rw [hf_const, htheta, smul_zero, add_zero]
    have hnonneg : 0 ≤ eval isEmptyElim f := hf isEmptyElim
    have hsq : C (eval isEmptyElim f : ℝ) =
        (C (Real.sqrt (eval isEmptyElim f)) : MvPolynomial σ ℝ) ^ 2 := by
      rw [← map_pow, Real.sq_sqrt hnonneg]
    rw [hsq]
    exact (IsSquare.sq _).isSumSq

end LasserreExp

/-! ### Sharpness and benchmark witnesses -/

section Witnesses

/-- On `[-1, 1]`, the polynomial `1 - X 0 ^ 2 : MvPolynomial (Fin 1) ℝ` is everywhere
nonnegative. -/
theorem eval_one_sub_X_sq_nonneg_of_mem_Icc (x : Fin 1 → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1) 1) :
    0 ≤ eval x ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) := by
  have h0 : |x 0| ≤ 1 := abs_le.mpr (hx 0)
  have hsq : x 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
  simp only [map_sub, map_one, map_pow, eval_X]
  linarith

/-- Sharpness witness for `exists_isSumSq_add_smul_thetaBoxUnitPoly`: `1 - X 0 ^ 2` is nonnegative
on `[-1, 1]` yet is not a sum of squares in `MvPolynomial (Fin 1) ℝ`. -/
theorem not_isSumSq_one_sub_X_sq :
    ¬ IsSumSq ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) := by
  intro hs
  have hev := MvPolynomial.isSumSq_eval_nonneg hs (fun _ ↦ 2)
  simp only [map_sub, map_one, map_pow, eval_X] at hev
  norm_num at hev

/-- Motzkin's bivariate sextic polynomial
`1 + X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def motzkinPoly : MvPolynomial (Fin 2) ℝ :=
  1 + X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2

/-- Definitional formula for `Optimization.SumOfSquares.motzkinPoly`. -/
theorem motzkinPoly_def :
    motzkinPoly =
      (1 : MvPolynomial (Fin 2) ℝ) + X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 -
        3 * X 0 ^ 2 * X 1 ^ 2 := rfl

@[simp, grind =] theorem eval_motzkinPoly (x : Fin 2 → ℝ) :
    eval x motzkinPoly =
      1 + x 0 ^ 4 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 4 - 3 * x 0 ^ 2 * x 1 ^ 2 := by
  simp [motzkinPoly_def]

/-- Motzkin's polynomial `motzkinPoly` is globally nonnegative on `ℝ²` by AM–GM:
`3 * a ^ 2 * b ^ 2 ≤ 1 + a ^ 4 * b ^ 2 + a ^ 2 * b ^ 4`. -/
theorem eval_motzkinPoly_nonneg (x : Fin 2 → ℝ) : 0 ≤ eval x motzkinPoly := by
  rw [eval_motzkinPoly]
  let a : ℝ := x 0
  let b : ℝ := x 1
  change 0 ≤ 1 + a ^ 4 * b ^ 2 + a ^ 2 * b ^ 4 - 3 * a ^ 2 * b ^ 2
  have hAM := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (p₁ := 1) (p₂ := a ^ 4 * b ^ 2) (p₃ := a ^ 2 * b ^ 4)
    (by norm_num) (by norm_num) (by norm_num)
    zero_le_one (by positivity) (by positivity) (by norm_num)
  have hprod : (1 : ℝ) ^ (1 / 3 : ℝ) * (a ^ 4 * b ^ 2) ^ (1 / 3 : ℝ) *
      (a ^ 2 * b ^ 4) ^ (1 / 3 : ℝ) = a ^ 2 * b ^ 2 := by
    rw [Real.one_rpow, one_mul, ← Real.mul_rpow (by positivity) (by positivity)]
    have hexp : (a ^ 4 * b ^ 2) * (a ^ 2 * b ^ 4) = (a ^ 2 * b ^ 2) ^ 3 := by ring
    rw [hexp, ← Real.rpow_natCast (a ^ 2 * b ^ 2) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hprod] at hAM
  linarith

/-- Sharpness witness for `exists_isSumSq_add_smul_thetaExpPoly`: Motzkin's polynomial
`motzkinPoly` is globally nonnegative on `ℝ²` yet is not a sum of squares. -/
theorem not_isSumSq_motzkinPoly : ¬ IsSumSq motzkinPoly := by
  intro hs
  have hdeg : motzkinPoly.totalDegree ≤ 2 * 3 := by
    rw [motzkinPoly_def]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
        exact (totalDegree_mul _ _).trans <| by simp
      · exact (totalDegree_mul _ _).trans <| by simp
    · refine (totalDegree_mul _ _).trans <| by
        refine Nat.add_le_add ?_ ?_
        · exact (totalDegree_mul _ _).trans <| by
            rw [show (3 : MvPolynomial (Fin 2) ℝ) = C 3 from rfl, totalDegree_C, zero_add]
            exact (totalDegree_pow (X 0) 2).trans (by simp [totalDegree_X])
        · exact (totalDegree_pow (X 1) 2).trans (by simp [totalDegree_X])
  obtain ⟨k, h, hdeg_h, hsum⟩ := isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hs hdeg
  let exp (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have hmem_exp : ∀ α : Fin 2 →₀ ℕ, α.degree ≤ 3 →
      α = exp (α 0) (α 1) := fun α _ ↦ by
    ext i; fin_cases i <;> simp [exp]
  have hsupp_h : ∀ j (α : Fin 2 →₀ ℕ), α.degree > 3 → (h j).coeff α = 0 := fun j α hα ↦
    coeff_eq_zero_of_totalDegree_lt ((hdeg_h j).trans_lt hα)
  have hcoeff_motz : ∀ a b : ℕ,
      motzkinPoly.coeff (exp a b) =
        (if a = 0 ∧ b = 0 then 1 else 0) +
        (if a = 4 ∧ b = 2 then 1 else 0) +
        (if a = 2 ∧ b = 4 then 1 else 0) -
        (if a = 2 ∧ b = 2 then 3 else 0) := fun a b ↦ by
    have heq_if : ∀ a₁ b₁ : ℕ,
        (exp a b = exp a₁ b₁ ↔ a = a₁ ∧ b = b₁) := fun a₁ b₁ ↦ by
      constructor
      · intro h0
        have h00 := DFunLike.congr_fun h0 0
        have h01 := DFunLike.congr_fun h0 1
        simp only [exp, add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h00 h01
        exact ⟨h00, h01⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have h1 : (1 : MvPolynomial (Fin 2) ℝ) = monomial (exp 0 0) 1 := by simp [exp]
    have h2 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4 * X 1 ^ 2 = monomial (exp 4 2) 1 := by
      simp [exp, X_pow_eq_monomial, monomial_mul_monomial]
    have h3 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 4 = monomial (exp 2 4) 1 := by
      simp [exp, X_pow_eq_monomial, monomial_mul_monomial]
    have h4 : 3 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 2 =
        monomial (exp 2 2) 3 := by
      rw [mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        show (3 : MvPolynomial (Fin 2) ℝ) = C 3 from rfl, C_mul_monomial, mul_one]
    have hcsub : ∀ p q : MvPolynomial (Fin 2) ℝ,
        (p - q).coeff (exp a b) = p.coeff (exp a b) - q.coeff (exp a b) := fun p q ↦
      (lcoeff ℝ (exp a b)).map_sub p q
    have hcadd : ∀ p q : MvPolynomial (Fin 2) ℝ,
        (p + q).coeff (exp a b) = p.coeff (exp a b) + q.coeff (exp a b) := fun p q ↦
      (lcoeff ℝ (exp a b)).map_add p q
    rw [motzkinPoly_def, h1, h2, h3, h4, hcsub, hcadd, hcadd,
      coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
    simp only [heq_if 0 0, heq_if 4 2, heq_if 2 4, heq_if 2 2]
  have hcoeff_sum : ∀ a b : ℕ,
      (∑ j : Fin k, h j ^ 2).coeff (exp a b) =
        ∑ j : Fin k, ∑ p ∈ Finset.antidiagonal (exp a b), (h j).coeff p.1 * (h j).coeff p.2 := by
    intro a b
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq, coeff_mul]
  let φ_const : ∀ (ψ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ),
      ψ motzkinPoly = 1 → ∀ j : Fin k, ∃ c : ℝ, ψ (h j) = Polynomial.C c := fun ψ hψ j ↦ by
    have h1 : (1 : Polynomial ℝ) = ∑ i : Fin k, ψ (h i) ^ 2 := by
      rw [← hψ, hsum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_pow _ _ _
    have hdeg0 : ∀ i : Fin k, (ψ (h i)).natDegree = 0 := fun i ↦ by
      by_contra hpos
      have hpos' : 0 < (ψ (h i)).natDegree := Nat.pos_of_ne_zero hpos
      let M : ℕ := Finset.univ.sup fun l : Fin k ↦ (ψ (h l)).natDegree
      have hM_pos : 0 < M := lt_of_lt_of_le hpos'
        (Finset.le_sup (f := fun l : Fin k ↦ (ψ (h l)).natDegree) (Finset.mem_univ i))
      have hcoeff_2M : (∑ l : Fin k, ψ (h l) ^ 2).coeff (2 * M) =
          ∑ l : Fin k, (if (ψ (h l)).natDegree = M then (ψ (h l)).leadingCoeff ^ 2 else 0) := by
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hle : (ψ (h l)).natDegree ≤ M :=
          Finset.le_sup (f := fun l : Fin k ↦ (ψ (h l)).natDegree) (Finset.mem_univ l)
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
          by_cases hl0 : ψ (h l) = 0
          · simp [hl0]
          · have h2deg : (ψ (h l) ^ 2).natDegree = 2 * M := by
              rw [Polynomial.natDegree_pow'
                (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hl0)), heq]
            rw [← h2deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (Polynomial.natDegree_pow_le.trans_lt (by omega))
      have h0 : (∑ l : Fin k, ψ (h l) ^ 2).coeff (2 * M) = 0 := by
        rw [← h1, Polynomial.coeff_one]
        simp [show 2 * M ≠ 0 by omega]
      rw [hcoeff_2M] at h0
      have hsum_0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ by
        split_ifs <;> positivity).mp h0
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        fun l : Fin k ↦ (ψ (h l)).natDegree
      have hi₀_eq : (ψ (h i₀)).natDegree = M := hi₀.symm
      have hi₀_sq := hsum_0 i₀ (Finset.mem_univ i₀)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi₀_eq h, sq_eq_zero_iff,
        Polynomial.leadingCoeff_eq_zero] at hi₀_sq
      rw [hi₀_sq, Polynomial.natDegree_zero] at hi₀_eq
      omega
    exact ⟨(ψ (h j)).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero (hdeg0 j)⟩
  let φ₀ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ := aeval ![Polynomial.X, 0]
  have hφ₀_const := φ_const φ₀ (by simp [φ₀, motzkinPoly_def])
  let φ₁ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ := aeval ![0, Polynomial.X]
  have hφ₁_const := φ_const φ₁ (by simp [φ₁, motzkinPoly_def])
  have hφ₀_coeff : ∀ (p : MvPolynomial (Fin 2) ℝ) (m : ℕ),
      (φ₀ p).coeff m = p.coeff (exp m 0) := fun p m ↦ by
    have hcoeff_mon : ∀ α : Fin 2 →₀ ℕ,
        (φ₀ (monomial α (1 : ℝ))).coeff m = if α = exp m 0 then 1 else 0 := fun α ↦ by
      dsimp only [φ₀]
      rw [aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      by_cases hα1 : α 1 = 0
      · rw [hα1, pow_zero, mul_one, Polynomial.coeff_X_pow]
        by_cases hm : m = α 0
        · have h_eq : α = exp m 0 := by ext i; fin_cases i <;> simp [exp, hm, hα1]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h_eq h)]
        · have h_ne : α ≠ exp m 0 := fun h0 ↦ hm (by
            have := DFunLike.congr_fun h0 0; simp [exp] at this; exact this.symm)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h_ne)]
      · rw [zero_pow hα1, mul_zero, Polynomial.coeff_zero]
        have hne : α ≠ exp m 0 := fun h0 ↦ hα1 (by
          have h01 := DFunLike.congr_fun h0 1
          simpa only [exp, add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] using h01)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    have hsum_eq : φ₀ p = ∑ α ∈ p.support, p.coeff α • φ₀ (monomial α 1) := by
      conv_lhs => rw [p.as_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← mul_one (p.coeff α), ← C_mul_monomial, mul_one, ← smul_eq_C_mul, map_smul]
    calc (φ₀ p).coeff m = (∑ α ∈ p.support, p.coeff α • φ₀ (monomial α 1)).coeff m := by
          rw [hsum_eq]
      _ = ∑ α ∈ p.support, p.coeff α * (φ₀ (monomial α 1)).coeff m := by
          rw [Polynomial.finsetSum_coeff]
          exact Finset.sum_congr rfl fun α _ ↦ by
            rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      _ = ∑ α ∈ p.support, if α = exp m 0 then p.coeff α else 0 := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hcoeff_mon α]; split_ifs <;> simp
      _ = p.coeff (exp m 0) := by
          by_cases hm : exp m 0 ∈ p.support
          · rw [Finset.sum_eq_single (exp m 0)
              (fun α _ hα ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hα)
              (fun h ↦ absurd hm h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · rw [Finset.sum_eq_zero fun α hα ↦
              ite_eq_right_iff.mpr fun h_eq ↦ absurd (by rwa [← h_eq]) hm,
              notMem_support_iff.mp hm]
  have hφ₁_coeff : ∀ (p : MvPolynomial (Fin 2) ℝ) (m : ℕ),
      (φ₁ p).coeff m = p.coeff (exp 0 m) := fun p m ↦ by
    have hcoeff_mon : ∀ α : Fin 2 →₀ ℕ,
        (φ₁ (monomial α (1 : ℝ))).coeff m = if α = exp 0 m then 1 else 0 := fun α ↦ by
      dsimp only [φ₁]
      rw [aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      by_cases hα0 : α 0 = 0
      · rw [hα0, pow_zero, one_mul, Polynomial.coeff_X_pow]
        by_cases hm : m = α 1
        · have h_eq : α = exp 0 m := by ext i; fin_cases i <;> simp [exp, hm, hα0]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h_eq h)]
        · have h_ne : α ≠ exp 0 m := fun h0 ↦ hm (by
            have := DFunLike.congr_fun h0 1; simp [exp] at this; exact this.symm)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h_ne)]
      · rw [zero_pow hα0, zero_mul, Polynomial.coeff_zero]
        have hne : α ≠ exp 0 m := fun h0 ↦ hα0 (by
          have h00 := DFunLike.congr_fun h0 0
          simpa only [exp, add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] using h00)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    have hsum_eq : φ₁ p = ∑ α ∈ p.support, p.coeff α • φ₁ (monomial α 1) := by
      conv_lhs => rw [p.as_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← mul_one (p.coeff α), ← C_mul_monomial, mul_one, ← smul_eq_C_mul, map_smul]
    calc (φ₁ p).coeff m = (∑ α ∈ p.support, p.coeff α • φ₁ (monomial α 1)).coeff m := by
          rw [hsum_eq]
      _ = ∑ α ∈ p.support, p.coeff α * (φ₁ (monomial α 1)).coeff m := by
          rw [Polynomial.finsetSum_coeff]
          exact Finset.sum_congr rfl fun α _ ↦ by
            rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      _ = ∑ α ∈ p.support, if α = exp 0 m then p.coeff α else 0 := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hcoeff_mon α]; split_ifs <;> simp
      _ = p.coeff (exp 0 m) := by
          by_cases hm : exp 0 m ∈ p.support
          · rw [Finset.sum_eq_single (exp 0 m)
              (fun α _ hα ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hα)
              (fun h ↦ absurd hm h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · rw [Finset.sum_eq_zero fun α hα ↦
              ite_eq_right_iff.mpr fun h_eq ↦ absurd (by rwa [← h_eq]) hm,
              notMem_support_iff.mp hm]
  have hzero_m0 : ∀ j : Fin k, ∀ m ≥ 1, (h j).coeff (exp m 0) = 0 := fun j m hm ↦ by
    obtain ⟨c, hc⟩ := hφ₀_const j
    rw [← hφ₀_coeff, hc, Polynomial.coeff_C]
    simp [show m ≠ 0 by omega]
  have hzero_0m : ∀ j : Fin k, ∀ m ≥ 1, (h j).coeff (exp 0 m) = 0 := fun j m hm ↦ by
    obtain ⟨c, hc⟩ := hφ₁_const j
    rw [← hφ₁_coeff, hc, Polynomial.coeff_C]
    simp [show m ≠ 0 by omega]
  have hvanish : ∀ (j : Fin k) (α : Fin 2 →₀ ℕ),
      α ≠ 0 → α ≠ exp 1 1 → α ≠ exp 2 1 → α ≠ exp 1 2 → (h j).coeff α = 0 := by
    intro j α h0 h11 h21 h12
    by_cases hdegα : 3 < α.degree
    · exact hsupp_h j α hdegα
    · have hα_eq := hmem_exp α (by omega)
      have hdeg_ab : α 0 + α 1 ≤ 3 := by
        have h : (exp (α 0) (α 1)).degree ≤ 3 := by rw [← hα_eq]; omega
        have hsum_ab : (exp (α 0) (α 1)).degree = α 0 + α 1 := by
          change (Finsupp.single (0 : Fin 2) (α 0) + Finsupp.single (1 : Fin 2) (α 1)).degree =
            α 0 + α 1
          rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
        omega
      by_cases h0_z : α 0 = 0
      · have h1_ge : 1 ≤ α 1 := by
          by_contra hlt
          apply h0
          ext i; fin_cases i <;> simp [h0_z, show α 1 = 0 by omega]
        rw [hα_eq, h0_z]
        exact hzero_0m j (α 1) h1_ge
      · by_cases h1_z : α 1 = 0
        · have h0_ge : 1 ≤ α 0 := Nat.pos_of_ne_zero h0_z
          rw [hα_eq, h1_z]
          exact hzero_m0 j (α 0) h0_ge
        · have h0_ge : 1 ≤ α 0 := Nat.pos_of_ne_zero h0_z
          have h1_ge : 1 ≤ α 1 := Nat.pos_of_ne_zero h1_z
          have hcases : (α 0 = 1 ∧ α 1 = 1) ∨ (α 0 = 2 ∧ α 1 = 1) ∨ (α 0 = 1 ∧ α 1 = 2) := by
            omega
          rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact absurd (by rw [hα_eq, ha, hb]) h11
          · exact absurd (by rw [hα_eq, ha, hb]) h21
          · exact absurd (by rw [hα_eq, ha, hb]) h12
  have hexp_add : ∀ a₁ b₁ a₂ b₂ : ℕ, exp a₁ b₁ + exp a₂ b₂ = exp (a₁ + a₂) (b₁ + b₂) :=
    fun a₁ b₁ a₂ b₂ ↦ by ext i; fin_cases i <;> simp [exp]
  have hcoeff_22 : (∑ j : Fin k, h j ^ 2).coeff (exp 2 2) =
      ∑ j : Fin k, (h j).coeff (exp 1 1) ^ 2 := by
    rw [hcoeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : ∀ p ∈ Finset.antidiagonal (exp 2 2),
        (h j).coeff p.1 * (h j).coeff p.2 =
          if p = (exp 1 1, exp 1 1) then (h j).coeff (exp 1 1) ^ 2 else 0 := fun p hp ↦ by
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases hp_eq : p = (exp 1 1, exp 1 1)
      · subst hp_eq; simp [sq]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_eq]
        by_contra hne0
        have hp1_ne : (h j).coeff p.1 ≠ 0 := left_ne_zero_of_mul hne0
        have hp2_ne : (h j).coeff p.2 ≠ 0 := right_ne_zero_of_mul hne0
        have hc1 : p.1 = 0 ∨ p.1 = exp 1 1 ∨ p.1 = exp 2 1 ∨ p.1 = exp 1 2 := by
          by_contra! hall
          exact hp1_ne (hvanish j p.1 hall.1 hall.2.1 hall.2.2.1 hall.2.2.2)
        have hc2 : p.2 = 0 ∨ p.2 = exp 1 1 ∨ p.2 = exp 2 1 ∨ p.2 = exp 1 2 := by
          by_contra! hall
          exact hp2_ne (hvanish j p.2 hall.1 hall.2.1 hall.2.2.1 hall.2.2.2)
        have h00 := congrArg (fun q : Fin 2 →₀ ℕ ↦ q 0) hadd
        have h01 := congrArg (fun q : Fin 2 →₀ ℕ ↦ q 1) hadd
        simp only [add_apply, exp, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h00 h01
        have h0eq : (0 : Fin 2 →₀ ℕ) 0 = 0 ∧ (0 : Fin 2 →₀ ℕ) 1 = 0 := ⟨rfl, rfl⟩
        have h11eq : (exp 1 1) 0 = 1 ∧ (exp 1 1) 1 = 1 := by simp [exp]
        have h21eq : (exp 2 1) 0 = 2 ∧ (exp 2 1) 1 = 1 := by simp [exp]
        have h12eq : (exp 1 2) 0 = 1 ∧ (exp 1 2) 1 = 2 := by simp [exp]
        rcases hc1 with h1 | h1 | h1 | h1 <;> rcases hc2 with h2 | h2 | h2 | h2
        · rw [h1, h2, h0eq.1] at h00; omega
        · rw [h1, h2, h0eq.1, h11eq.1] at h00; omega
        · rw [h1, h2, h0eq.2, h21eq.2] at h01; omega
        · rw [h1, h2, h0eq.1, h12eq.1] at h00; omega
        · rw [h1, h2, h11eq.1, h0eq.1] at h00; omega
        · exact hp_eq (Prod.ext h1 h2)
        · rw [h1, h2, h11eq.1, h21eq.1] at h00; omega
        · rw [h1, h2, h11eq.2, h12eq.2] at h01; omega
        · rw [h1, h2, h21eq.2, h0eq.2] at h01; omega
        · rw [h1, h2, h21eq.1, h11eq.1] at h00; omega
        · rw [h1, h2, h21eq.1] at h00; omega
        · rw [h1, h2, h21eq.1, h12eq.1] at h00; omega
        · rw [h1, h2, h12eq.1, h0eq.1] at h00; omega
        · rw [h1, h2, h12eq.2, h11eq.2] at h01; omega
        · rw [h1, h2, h12eq.1, h21eq.1] at h00; omega
        · rw [h1, h2, h12eq.2] at h01; omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
    have hmem : (exp 1 1, exp 1 1) ∈ Finset.antidiagonal (exp 2 2) := by
      rw [Finset.mem_antidiagonal, hexp_add]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
  have h22_lhs := hcoeff_motz 2 2
  have h22_val : motzkinPoly.coeff (exp 2 2) = -3 := by
    rw [h22_lhs]
    norm_num
  have h22_nonneg : 0 ≤ motzkinPoly.coeff (exp 2 2) := by
    rw [hsum, hcoeff_22]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

end Witnesses

end Optimization.SumOfSquares
