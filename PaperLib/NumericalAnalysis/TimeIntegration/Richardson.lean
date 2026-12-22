module

public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Richardson Extrapolation and Order-Four Richardson–Strang Splitting

Abstract Richardson extrapolation over real vector spaces and normed spaces, asymptotic error-order
cancellation for step-halving expansions, Banach-algebra exponential Taylor remainders and
time-symmetry cancellation, and fourth-order convergence of Richardson-extrapolated Strang–Marchuk
operator splitting on real Banach spaces with concrete active and non-commuting matrix witnesses.

## Main declarations

- `NumericalAnalysis.richardsonExtrap`, `NumericalAnalysis.richardsonExtrap_def`,
  `NumericalAnalysis.richardsonExtrap_zero`, `NumericalAnalysis.richardsonExtrap_two`,
  `NumericalAnalysis.richardsonExtrap_two_eq`, `NumericalAnalysis.richardsonExtrap_four`,
  `NumericalAnalysis.richardsonExtrap_four_eq`, `NumericalAnalysis.richardsonExtrap_const`,
  `NumericalAnalysis.richardsonExtrap_add`, `NumericalAnalysis.richardsonExtrap_sub`,
  `NumericalAnalysis.richardsonExtrap_neg`, `NumericalAnalysis.richardsonExtrap_smul`,
  `NumericalAnalysis.richardsonExtrap_linear`, `NumericalAnalysis.map_richardsonExtrap`,
  `NumericalAnalysis.richardsonExtrap_half_pow_smul`,
  `NumericalAnalysis.norm_richardsonExtrap_sub_le_pair`,
  `NumericalAnalysis.norm_richardsonExtrap_sub_le`: abstract Richardson extrapolation operator,
  algebraic API, and asymptotic order-cancellation estimates.
- `NumericalAnalysis.strangCommutator`, `NumericalAnalysis.strangCommutator_def`,
  `NumericalAnalysis.strangCommutator_apply`, `NumericalAnalysis.strangCommutator_self`,
  `NumericalAnalysis.strangModifiedGen`, `NumericalAnalysis.strangModifiedGen_def`,
  `NumericalAnalysis.strangStep_ofBounded_zero`,
  `NumericalAnalysis.strangStep_ofBounded_eq_exp`,
  `NumericalAnalysis.norm_strangStep_ofBounded_le`,
  `NumericalAnalysis.norm_strangStep_ofBounded_sub_modifiedExp_le`,
  `NumericalAnalysis.norm_strangStep_ofBounded_pow_sub_modifiedExp_le`:
  third-order Strang commutator generator, modified exponential expansion, and local $O(h^5)$ /
  global $O(h^4)$ modified-flow error bounds for `StronglyContinuousSemigroup.strangStep`.
- `NumericalAnalysis.strangRichardsonStep`, `NumericalAnalysis.strangRichardsonStep_def`,
  `NumericalAnalysis.strangRichardsonStep_zero_time`,
  `NumericalAnalysis.strangRichardsonStep_zero_steps`,
  `NumericalAnalysis.strangRichardsonStep_of_commute`,
  `NumericalAnalysis.norm_strangRichardsonStep_sub_exp_le`: Richardson-extrapolated Strang splitting
  propagator, exactness for commuting generators, and global fourth-order convergence
  $O((T/K)^4)$ on real Banach spaces.
- `NumericalAnalysis.richardsonExtrap_two_quad_quartic`,
  `NumericalAnalysis.exists_richardsonExtrap_two_cancellation_witness`,
  `NumericalAnalysis.exists_strangRichardson_noncomm_twoByTwo_witness`,
  `NumericalAnalysis.exists_strangStep_vs_richardson_upperTriangular_witness`: active asymptotic
  cancellation witness and non-commuting $2 \times 2$ matrix separation witnesses.

## References

* Joshua C Chang, *Operator splitting for exploiting linear-rate closure in solving infinite ODE
  hierarchies*, arXiv:2605.17186 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open NormedSpace

/-! ## 1. Abstract Richardson Extrapolation and Order Cancellation -/

namespace NumericalAnalysis

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Abstract Richardson extrapolation operator of order `p` combining a half-step approximation
`fHalf` and a full-step approximation `fFull`: `(2 ^ p • fHalf - fFull) / (2 ^ p - 1)`. -/
def richardsonExtrap (p : ℕ) (fHalf fFull : E) : E :=
  (1 / ((2 : ℝ) ^ p - 1)) • ((2 : ℝ) ^ p • fHalf - fFull)

/-- Definitional unfolding of `richardsonExtrap`. -/
lemma richardsonExtrap_def (p : ℕ) (fHalf fFull : E) :
    richardsonExtrap p fHalf fFull = (1 / ((2 : ℝ) ^ p - 1)) • ((2 : ℝ) ^ p • fHalf - fFull) :=
  rfl

/-- At `p = 0`, `richardsonExtrap` evaluates to `0` by totalized division by zero. -/
@[simp, grind =] lemma richardsonExtrap_zero (fHalf fFull : E) :
    richardsonExtrap 0 fHalf fFull = 0 := by rw [richardsonExtrap_def]; norm_num

/-- Order-2 Richardson extrapolation formula `(1 / 3) • (4 • fHalf - fFull)`. -/
theorem richardsonExtrap_two (fHalf fFull : E) :
    richardsonExtrap 2 fHalf fFull = (1 / 3 : ℝ) • ((4 : ℝ) • fHalf - fFull) := by
  rw [richardsonExtrap_def]; norm_num

/-- Expanded order-2 Richardson extrapolation formula `(4 / 3) • fHalf - (1 / 3) • fFull`. -/
theorem richardsonExtrap_two_eq (fHalf fFull : E) :
    richardsonExtrap 2 fHalf fFull = (4 / 3 : ℝ) • fHalf - (1 / 3 : ℝ) • fFull := by
  rw [richardsonExtrap_two, smul_sub, smul_smul]; norm_num

/-- Order-4 Richardson extrapolation formula `(1 / 15) • (16 • fHalf - fFull)`. -/
theorem richardsonExtrap_four (fHalf fFull : E) :
    richardsonExtrap 4 fHalf fFull = (1 / 15 : ℝ) • ((16 : ℝ) • fHalf - fFull) := by
  rw [richardsonExtrap_def]; norm_num

/-- Expanded order-4 Richardson extrapolation formula `(16 / 15) • fHalf - (1 / 15) • fFull`. -/
theorem richardsonExtrap_four_eq (fHalf fFull : E) :
    richardsonExtrap 4 fHalf fFull = (16 / 15 : ℝ) • fHalf - (1 / 15 : ℝ) • fFull := by
  rw [richardsonExtrap_four, smul_sub, smul_smul]; norm_num

/-- `richardsonExtrap` vanishes at zero inputs for every `p : ℕ`. -/
@[simp, grind =] lemma richardsonExtrap_zero_zero (p : ℕ) :
    richardsonExtrap p (0 : E) (0 : E) = 0 := by
  rw [richardsonExtrap_def, smul_zero, sub_zero, smul_zero]

/-- For `1 ≤ p`, `richardsonExtrap p` preserves constant values: `richardsonExtrap p x x = x`. -/
@[simp, grind =] theorem richardsonExtrap_const {p : ℕ} (hp : 1 ≤ p) (x : E) :
    richardsonExtrap p x x = x := by
  have hden : (2 : ℝ) ^ p - 1 ≠ 0 := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast (Nat.le_self_pow (by omega) 2)
    linarith
  rw [richardsonExtrap_def, show (2 : ℝ) ^ p • x - x = ((2 : ℝ) ^ p - 1) • x by
    rw [sub_smul, one_smul], smul_smul, one_div_mul_cancel hden, one_smul]

/-- Additivity of `richardsonExtrap` in the pair `(fHalf, fFull)`. -/
@[simp, grind =] theorem richardsonExtrap_add (p : ℕ) (x₁ x₂ y₁ y₂ : E) :
    richardsonExtrap p (x₁ + x₂) (y₁ + y₂) = richardsonExtrap p x₁ y₁ + richardsonExtrap p x₂ y₂ :=
  by simp only [richardsonExtrap_def]; module

/-- Subtraction compatibility of `richardsonExtrap` in the pair `(fHalf, fFull)`. -/
@[simp, grind =] theorem richardsonExtrap_sub (p : ℕ) (x₁ x₂ y₁ y₂ : E) :
    richardsonExtrap p (x₁ - x₂) (y₁ - y₂) = richardsonExtrap p x₁ y₁ - richardsonExtrap p x₂ y₂ :=
  by simp only [richardsonExtrap_def]; module

/-- Negation compatibility of `richardsonExtrap` in the pair `(fHalf, fFull)`. -/
@[simp, grind =] theorem richardsonExtrap_neg (p : ℕ) (x y : E) :
    richardsonExtrap p (-x) (-y) = -richardsonExtrap p x y := by
  simp only [richardsonExtrap_def]; module

/-- Homogeneity of `richardsonExtrap` in the pair `(fHalf, fFull)`. -/
@[simp, grind =] theorem richardsonExtrap_smul (p : ℕ) (c : ℝ) (x y : E) :
    richardsonExtrap p (c • x) (c • y) = c • richardsonExtrap p x y := by
  simp only [richardsonExtrap_def]; module

/-- Full `ℝ`-linearity of `richardsonExtrap p` in the pair `(fHalf, fFull)`. -/
theorem richardsonExtrap_linear (p : ℕ) (a b : ℝ) (x₁ x₂ y₁ y₂ : E) :
    richardsonExtrap p (a • x₁ + b • x₂) (a • y₁ + b • y₂) =
      a • richardsonExtrap p x₁ y₁ + b • richardsonExtrap p x₂ y₂ := by
  rw [richardsonExtrap_add, richardsonExtrap_smul, richardsonExtrap_smul]

/-- Every `ℝ`-linear map commutes with `richardsonExtrap`. -/
theorem map_richardsonExtrap {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (p : ℕ) (fHalf fFull : E) :
    L (richardsonExtrap p fHalf fFull) = richardsonExtrap p (L fHalf) (L fFull) := by
  simp only [richardsonExtrap_def, map_smul, map_sub]

/-- Exact cancellation of the leading `h ^ p` error term under step halving. -/
@[simp, grind =] theorem richardsonExtrap_half_pow_smul (p : ℕ) (h : ℝ) (c : E) :
    richardsonExtrap p ((h / 2) ^ p • c) (h ^ p • c) = 0 := by
  rw [richardsonExtrap_def, smul_smul, ← mul_pow, show (2 : ℝ) * (h / 2) = h by ring,
    sub_self, smul_zero]

end Algebraic

section NormedCancellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-point asymptotic error-order cancellation for `richardsonExtrap`: given step-halving
expansions `fHalf = exact + (h / 2) ^ p • c + rHalf` and `fFull = exact + h ^ p • c + rFull`
with `1 ≤ p`, `0 < h`, `‖rHalf‖ ≤ C * (h / 2) ^ q`, and `‖rFull‖ ≤ C * h ^ q`, the extrapolated
difference satisfies
`‖richardsonExtrap p fHalf fFull - exact‖ ≤ ((2 ^ p / 2 ^ q + 1) / (2 ^ p - 1)) * C * h ^ q`. -/
theorem norm_richardsonExtrap_sub_le_pair {fHalf fFull exact c rHalf rFull : E}
    {p q : ℕ} {C h : ℝ} (hp : 1 ≤ p) (hh : 0 < h)
    (hfHalf : fHalf = exact + (h / 2) ^ p • c + rHalf)
    (hfFull : fFull = exact + h ^ p • c + rFull)
    (hrHalf : ‖rHalf‖ ≤ C * (h / 2) ^ q) (hrFull : ‖rFull‖ ≤ C * h ^ q) :
    ‖richardsonExtrap p fHalf fFull - exact‖ ≤
      (((2 : ℝ) ^ p / (2 : ℝ) ^ q + 1) / ((2 : ℝ) ^ p - 1)) * C * h ^ q := by
  have hden : 0 < (2 : ℝ) ^ p - 1 := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.le_self_pow (by omega) 2
    linarith
  have hdiff : richardsonExtrap p fHalf fFull - exact = richardsonExtrap p rHalf rFull := by
    rw [hfHalf, hfFull, richardsonExtrap_add, richardsonExtrap_add,
      richardsonExtrap_const hp exact, richardsonExtrap_half_pow_smul]; abel
  rw [hdiff, richardsonExtrap_def, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hden.le)]
  have hnum : ‖(2 : ℝ) ^ p • rHalf - rFull‖ ≤ (2 : ℝ) ^ p * (C * (h / 2) ^ q) + C * h ^ q := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ hrFull)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hrHalf (by positivity)
  refine (mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq ?_
  rw [div_pow]; field_simp

/-- **Asymptotic Order Cancellation for Richardson Extrapolation**: if
`f s = exact + s ^ p • c + R s` and `‖R s‖ ≤ C * s ^ q` for all `s > 0` (with `1 ≤ p`), then for
every `h > 0`,
`‖richardsonExtrap p (f (h / 2)) (f h) - exact‖ ≤ ((2 ^ p / 2 ^ q + 1) / (2 ^ p - 1)) * C * h ^ q`.
-/
theorem norm_richardsonExtrap_sub_le {f : ℝ → E} {exact c : E} {R : ℝ → E}
    {p q : ℕ} {C h : ℝ} (hp : 1 ≤ p) (hh : 0 < h)
    (hf : ∀ s : ℝ, 0 < s → f s = exact + s ^ p • c + R s)
    (hR : ∀ s : ℝ, 0 < s → ‖R s‖ ≤ C * s ^ q) :
    ‖richardsonExtrap p (f (h / 2)) (f h) - exact‖ ≤
      (((2 : ℝ) ^ p / (2 : ℝ) ^ q + 1) / ((2 : ℝ) ^ p - 1)) * C * h ^ q :=
  norm_richardsonExtrap_sub_le_pair hp hh (hf (h / 2) (half_pos hh)) (hf h hh)
    (hR (h / 2) (half_pos hh)) (hR h hh)

end NormedCancellation

end NumericalAnalysis

/-! ## 2. Banach-Algebra Exponential Taylor Bounds and Modified Strang Flow -/

section BanachAlgebraTaylor

private noncomputable def expTaylorSum {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]
    (N : ℕ) (x : 𝔸) : 𝔸 :=
  ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) • x ^ k

private lemma norm_exp_sub_expTaylorSum_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {N : ℕ} (hN : 1 ≤ N) (x : 𝔸) :
    ‖exp x - expTaylorSum N x‖ ≤ (‖x‖ ^ N / (N.factorial : ℝ)) * Real.exp ‖x‖ := by
  have htail : HasSum (fun n : ℕ ↦ (((n + N).factorial : ℝ)⁻¹) • x ^ (n + N))
      (exp x - expTaylorSum N x) :=
    (hasSum_nat_add_iff' N).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have hreal : HasSum (fun n : ℕ ↦ (‖x‖ ^ N / (N.factorial : ℝ)) *
      (((n.factorial : ℝ)⁻¹) * ‖x‖ ^ n)) ((‖x‖ ^ N / (N.factorial : ℝ)) * Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).mul_left (‖x‖ ^ N / (N.factorial : ℝ))
  rw [← htail.tsum_eq]; refine tsum_of_norm_bounded hreal fun n ↦ ?_
  have hfac : N.factorial * n.factorial ≤ (n + N).factorial := by
    have hid := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n N)
    rw [Nat.add_sub_cancel_left, mul_assoc] at hid
    calc N.factorial * n.factorial = 1 * (n.factorial * N.factorial) := by ring
      _ ≤ (n + N).choose n * (n.factorial * N.factorial) :=
          Nat.mul_le_mul_right _ (Nat.choose_pos (Nat.le_add_right n N))
      _ = (n + N).factorial := hid
  have hinv : (((n + N).factorial : ℝ)⁻¹) ≤ (N.factorial : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (by positivity) (by exact_mod_cast hfac)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (((n + N).factorial : ℝ)⁻¹) * ‖x ^ (n + N)‖
      ≤ (((n + N).factorial : ℝ)⁻¹) * ‖x‖ ^ (n + N) :=
        mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by positivity)
    _ ≤ ((N.factorial : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹) * ‖x‖ ^ (n + N) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = (‖x‖ ^ N / (N.factorial : ℝ)) * (((n.factorial : ℝ)⁻¹) * ‖x‖ ^ n) := by
        rw [pow_add]; ring

private lemma norm_exp_sub_one_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) : ‖exp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := by
  simpa [expTaylorSum, Finset.sum_range_one] using norm_exp_sub_expTaylorSum_le (N := 1) le_rfl x

private noncomputable def taylor4Eval {𝔸 : Type*} [AddCommMonoid 𝔸] [Module ℝ 𝔸]
    (c : Fin 5 → 𝔸) (h : ℝ) : 𝔸 := ∑ k : Fin 5, h ^ (k : ℕ) • c k

private noncomputable def taylor4Mul {𝔸 : Type*} [NonUnitalNonAssocSemiring 𝔸]
    (a b : Fin 5 → 𝔸) (k : Fin 5) : 𝔸 :=
  ∑ i : Fin 5, ∑ j : Fin 5, if (i : ℕ) + (j : ℕ) = (k : ℕ) then a i * b j else 0

private lemma taylor4Mul_zero {𝔸 : Type*} [NonUnitalNonAssocSemiring 𝔸] (a b : Fin 5 → 𝔸) :
    taylor4Mul a b 0 = a 0 * b 0 := by simp [taylor4Mul, Fin.sum_univ_five]

private lemma taylor4Mul_one {𝔸 : Type*} [NonUnitalNonAssocSemiring 𝔸] (a b : Fin 5 → 𝔸) :
    taylor4Mul a b 1 = a 0 * b 1 + a 1 * b 0 := by simp [taylor4Mul, Fin.sum_univ_five, add_comm]

private lemma taylor4Eval_sub_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : Fin 5 → E} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) (h3 : a 3 = b 3)
    (h : ℝ) : taylor4Eval a h - taylor4Eval b h = h ^ 4 • (a 4 - b 4) := by
  simp only [taylor4Eval, Fin.sum_univ_five, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3,
    smul_sub]; abel

private lemma taylor4Mul_two {𝔸 : Type*} [NonUnitalNonAssocSemiring 𝔸] (a b : Fin 5 → 𝔸) :
    taylor4Mul a b 2 = a 0 * b 2 + a 1 * b 1 + a 2 * b 0 := by
  simp only [taylor4Mul, Fin.sum_univ_five]; norm_num [add_assoc]

private lemma taylor4Mul_three {𝔸 : Type*} [NonUnitalNonAssocSemiring 𝔸] (a b : Fin 5 → 𝔸) :
    taylor4Mul a b 3 = a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 := by
  simp only [taylor4Mul, Fin.sum_univ_five]; norm_num [add_assoc]

private lemma taylor4Eval_mul_sub_taylor4Mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (a b : Fin 5 → 𝔸) {H : ℝ} (hH : 1 ≤ H) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ H →
      ‖taylor4Eval a h * taylor4Eval b h - taylor4Eval (taylor4Mul a b) h‖ ≤ C * |h| ^ 5 := by
  refine ⟨∑ i : Fin 5, ∑ j : Fin 5,
      if 5 ≤ (i : ℕ) + (j : ℕ) then H ^ ((i : ℕ) + (j : ℕ) - 5) * ‖a i * b j‖ else 0,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity,
    fun h hh ↦ ?_⟩
  have hexp : taylor4Eval a h * taylor4Eval b h =
      ∑ i : Fin 5, ∑ j : Fin 5, h ^ ((i : ℕ) + (j : ℕ)) • (a i * b j) := by
    simp only [taylor4Eval, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm, pow_add]
  have hlow : taylor4Eval (taylor4Mul a b) h = ∑ i : Fin 5, ∑ j : Fin 5,
      if (i : ℕ) + (j : ℕ) < 5 then h ^ ((i : ℕ) + (j : ℕ)) • (a i * b j) else 0 := by
    simp only [taylor4Eval, taylor4Mul, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : (i : ℕ) + (j : ℕ) < 5
    · simp only [hij, ↓reduceIte]; rw [Finset.sum_eq_single ⟨(i : ℕ) + (j : ℕ), hij⟩]
      · simp
      · intro k _ hk; have hne : (i : ℕ) + (j : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
        simp [hne]
      · simp
    · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : (i : ℕ) + (j : ℕ) ≠ (k : ℕ) := by omega
      simp [hne]
  have hsplit : (∑ i : Fin 5, ∑ j : Fin 5, h ^ ((i : ℕ) + (j : ℕ)) • (a i * b j)) =
      taylor4Eval (taylor4Mul a b) h + ∑ i : Fin 5, ∑ j : Fin 5,
        if 5 ≤ (i : ℕ) + (j : ℕ) then h ^ ((i : ℕ) + (j : ℕ)) • (a i * b j) else 0 := by
    rw [hlow, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : (i : ℕ) + (j : ℕ) < 5
    · have hge : ¬ 5 ≤ (i : ℕ) + (j : ℕ) := by omega
      simp [hij, hge]
    · have hge : 5 ≤ (i : ℕ) + (j : ℕ) := by omega
      simp [hij, hge]
  rw [hexp, hsplit, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hij
  · have hexp_split : (i : ℕ) + (j : ℕ) = 5 + ((i : ℕ) + (j : ℕ) - 5) := by omega
    have hpow : |h| ^ ((i : ℕ) + (j : ℕ) - 5) ≤ H ^ ((i : ℕ) + (j : ℕ) - 5) :=
      pow_le_pow_left₀ (abs_nonneg h) hh _
    calc ‖h ^ ((i : ℕ) + (j : ℕ)) • (a i * b j)‖
        = |h| ^ ((i : ℕ) + (j : ℕ)) * ‖a i * b j‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
      _ = |h| ^ (5 + ((i : ℕ) + (j : ℕ) - 5)) * ‖a i * b j‖ := by
          conv_lhs => rw [hexp_split]
      _ = |h| ^ 5 * |h| ^ ((i : ℕ) + (j : ℕ) - 5) * ‖a i * b j‖ := by rw [pow_add, mul_assoc]
      _ ≤ |h| ^ 5 * H ^ ((i : ℕ) + (j : ℕ) - 5) * ‖a i * b j‖ := by gcongr
      _ = H ^ ((i : ℕ) + (j : ℕ) - 5) * ‖a i * b j‖ * |h| ^ 5 := by ring
  · simp

private lemma taylor4_bdd {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (a : Fin 5 → 𝔸) {H : ℝ} (hH : 0 ≤ H) :
    ∃ M ≥ 0, ∀ h : ℝ, |h| ≤ H → ‖taylor4Eval a h‖ ≤ M := by
  refine ⟨∑ k : Fin 5, H ^ (k : ℕ) * ‖a k‖,
    Finset.sum_nonneg fun k _ ↦ by positivity, fun h hh ↦ ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg h) hh _) (norm_nonneg _)

private lemma exists_taylor4_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {u v : ℝ → 𝔸} {a b : Fin 5 → 𝔸} {H C_u C_v : ℝ} (hH : 1 ≤ H)
    (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v)
    (hu : ∀ h : ℝ, |h| ≤ H → ‖u h - taylor4Eval a h‖ ≤ C_u * |h| ^ 5)
    (hv : ∀ h : ℝ, |h| ≤ H → ‖v h - taylor4Eval b h‖ ≤ C_v * |h| ^ 5) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ H →
      ‖u h * v h - taylor4Eval (taylor4Mul a b) h‖ ≤ C * |h| ^ 5 := by
  obtain ⟨M_a, hMa, ha_bdd⟩ := taylor4_bdd a (zero_le_one.trans hH)
  obtain ⟨M_b, hMb, hb_bdd⟩ := taylor4_bdd b (zero_le_one.trans hH)
  obtain ⟨C_m, hCm, hm⟩ := taylor4Eval_mul_sub_taylor4Mul a b hH
  have hMv : ∀ h : ℝ, |h| ≤ H → ‖v h‖ ≤ M_b + C_v * H ^ 5 := fun h hh ↦ by
    have htri := norm_le_insert' (v h) (taylor4Eval b h)
    have hpow : |h| ^ 5 ≤ H ^ 5 := pow_le_pow_left₀ (abs_nonneg h) hh 5
    linarith [hb_bdd h hh, hv h hh, mul_le_mul_of_nonneg_left hpow hCv]
  refine ⟨C_u * (M_b + C_v * H ^ 5) + M_a * C_v + C_m, by positivity, fun h hh ↦ ?_⟩
  have hid : u h * v h - taylor4Eval (taylor4Mul a b) h =
      (u h - taylor4Eval a h) * v h + taylor4Eval a h * (v h - taylor4Eval b h) +
        (taylor4Eval a h * taylor4Eval b h - taylor4Eval (taylor4Mul a b) h) := by
    simp only [sub_mul, mul_sub]; abel
  have h1 : ‖(u h - taylor4Eval a h) * v h‖ ≤ C_u * (M_b + C_v * H ^ 5) * |h| ^ 5 :=
    (norm_mul_le _ _).trans ((mul_le_mul (hu h hh) (hMv h hh) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have h2 : ‖taylor4Eval a h * (v h - taylor4Eval b h)‖ ≤ M_a * C_v * |h| ^ 5 :=
    (norm_mul_le _ _).trans ((mul_le_mul (ha_bdd h hh) (hv h hh) (norm_nonneg _) hMa).trans_eq
      (by ring))
  rw [hid]
  linarith [norm_add_le ((u h - taylor4Eval a h) * v h +
      taylor4Eval a h * (v h - taylor4Eval b h))
      (taylor4Eval a h * taylor4Eval b h - taylor4Eval (taylor4Mul a b) h),
    norm_add_le ((u h - taylor4Eval a h) * v h) (taylor4Eval a h * (v h - taylor4Eval b h)),
    hm h hh]

private lemma eq_zero_of_symm_inv_taylor4 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {f g : ℝ → 𝔸} {c₄ : 𝔸} {r : ℝ → 𝔸} {K_g M : ℝ} (hKg : 0 ≤ K_g) (hM : 0 ≤ M)
    (hf_sym : ∀ h : ℝ, |h| ≤ 1 → f (-h) * f h = 1)
    (hg_sym : ∀ h : ℝ, |h| ≤ 1 → g (-h) * g h = 1)
    (hg_one : ∀ h : ℝ, |h| ≤ 1 → ‖g h - 1‖ ≤ K_g * |h|)
    (hdiff : ∀ h : ℝ, |h| ≤ 1 → f h - g h = h ^ 4 • c₄ + r h)
    (hr : ∀ h : ℝ, |h| ≤ 1 → ‖r h‖ ≤ M * |h| ^ 5) : c₄ = 0 := by
  by_contra hc; have hc_pos : 0 < ‖c₄‖ := norm_pos_iff.mpr hc
  let C_rem : ℝ := 2 * M + 2 * K_g * (‖c₄‖ + M) + (‖c₄‖ + M) ^ 2
  have hCrem : 0 ≤ C_rem := by positivity
  have hbound : ∀ h : ℝ, 0 < h → h ≤ 1 → 2 * ‖c₄‖ ≤ C_rem * h := fun h hh0 hh1 ↦ by
    have hmem : |h| ≤ 1 := by rwa [abs_of_pos hh0]
    have hmem_neg : |-h| ≤ 1 := by rwa [abs_neg]
    let φ : ℝ → 𝔸 := fun s ↦ f s - g s
    have halg : g (-h) * φ h + φ (-h) * g h + φ (-h) * φ h = 0 := by
      have hmul : (g (-h) + φ (-h)) * (g h + φ h) =
          g (-h) * g h + (g (-h) * φ h + φ (-h) * g h + φ (-h) * φ h) := by
        simp only [add_mul, mul_add]; abel
      rw [show g (-h) + φ (-h) = f (-h) by dsimp only [φ]; abel,
        show g h + φ h = f h by dsimp only [φ]; abel, hf_sym h hmem, hg_sym h hmem] at hmul
      exact add_right_injective (1 : 𝔸) (by simpa using hmul.symm)
    have h2c : (2 * h ^ 4) • c₄ = -(r h + r (-h) +
        (g (-h) - 1) * φ h + φ (-h) * (g h - 1) + φ (-h) * φ h) := by
      have hid : g (-h) * φ h + φ (-h) * g h + φ (-h) * φ h =
          (φ h + φ (-h)) + (g (-h) - 1) * φ h + φ (-h) * (g h - 1) + φ (-h) * φ h := by
        simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
      have hsum : φ h + φ (-h) = (2 * h ^ 4) • c₄ + (r h + r (-h)) := by
        rw [show φ h = h ^ 4 • c₄ + r h from hdiff h hmem, show φ (-h) = h ^ 4 • c₄ + r (-h) from
          by simpa only [show (-h) ^ 4 = h ^ 4 by ring] using hdiff (-h) hmem_neg,
          show (2 * h ^ 4) • c₄ = h ^ 4 • c₄ + h ^ 4 • c₄ by rw [two_mul, add_smul]]; abel
      rw [hid, hsum] at halg
      exact eq_neg_of_add_eq_zero_left (by rw [← halg]; simp only [add_assoc])
    have hφ_norm : ∀ s : ℝ, |s| ≤ 1 → ‖φ s‖ ≤ (‖c₄‖ + M) * |s| ^ 4 := fun s hs ↦ by
      rw [show φ s = s ^ 4 • c₄ + r s from hdiff s hs, add_mul]
      refine (norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]) ?_)
      have h5 : |s| ^ 5 ≤ |s| ^ 4 := by
        rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ]; exact mul_le_of_le_one_right (by positivity) hs
      exact (hr s hs).trans (mul_le_mul_of_nonneg_left h5 hM)
    have hφp : ‖φ h‖ ≤ (‖c₄‖ + M) * h ^ 4 := by simpa [abs_of_pos hh0] using hφ_norm h hmem
    have hφn : ‖φ (-h)‖ ≤ (‖c₄‖ + M) * h ^ 4 := by
      simpa [abs_neg, abs_of_pos hh0] using hφ_norm (-h) hmem_neg
    have hgp : ‖g h - 1‖ ≤ K_g * h := by simpa [abs_of_pos hh0] using hg_one h hmem
    have hgn : ‖g (-h) - 1‖ ≤ K_g * h := by
      simpa [abs_neg, abs_of_pos hh0] using hg_one (-h) hmem_neg
    have hrp : ‖r h‖ ≤ M * h ^ 5 := by simpa [abs_of_pos hh0] using hr h hmem
    have hrn : ‖r (-h)‖ ≤ M * h ^ 5 := by
      simpa [abs_neg, abs_of_pos hh0] using hr (-h) hmem_neg
    have ht1 : ‖(g (-h) - 1) * φ h‖ ≤ K_g * (‖c₄‖ + M) * h ^ 5 :=
      (norm_mul_le _ _).trans ((mul_le_mul hgn hφp (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
    have ht2 : ‖φ (-h) * (g h - 1)‖ ≤ K_g * (‖c₄‖ + M) * h ^ 5 :=
      (norm_mul_le _ _).trans ((mul_le_mul hφn hgp (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
    have ht3 : ‖φ (-h) * φ h‖ ≤ (‖c₄‖ + M) ^ 2 * h ^ 5 :=
      (norm_mul_le _ _).trans ((mul_le_mul hφn hφp (norm_nonneg _) (by positivity)).trans (by
        have h85 := pow_le_pow_of_le_one hh0.le hh1 (by decide : 5 ≤ 8)
        calc ((‖c₄‖ + M) * h ^ 4) * ((‖c₄‖ + M) * h ^ 4) = (‖c₄‖ + M) ^ 2 * h ^ 8 := by ring
          _ ≤ (‖c₄‖ + M) ^ 2 * h ^ 5 := mul_le_mul_of_nonneg_left h85 (by positivity)))
    have hcomb : 2 * h ^ 4 * ‖c₄‖ ≤ C_rem * h ^ 5 := by
      rw [← show ‖(2 * h ^ 4) • c₄‖ = 2 * h ^ 4 * ‖c₄‖ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)], h2c, norm_neg]
      have htri : ‖r h + r (-h) + (g (-h) - 1) * φ h + φ (-h) * (g h - 1) + φ (-h) * φ h‖ ≤
          ‖r h‖ + ‖r (-h)‖ + ‖(g (-h) - 1) * φ h‖ + ‖φ (-h) * (g h - 1)‖ + ‖φ (-h) * φ h‖ := by
        linarith [norm_add_le (r h + r (-h) + (g (-h) - 1) * φ h + φ (-h) * (g h - 1))
            (φ (-h) * φ h),
          norm_add_le (r h + r (-h) + (g (-h) - 1) * φ h) (φ (-h) * (g h - 1)),
          norm_add_le (r h + r (-h)) ((g (-h) - 1) * φ h), norm_add_le (r h) (r (-h))]
      dsimp only [C_rem]; linarith
    exact le_of_mul_le_mul_left (by calc h ^ 4 * (2 * ‖c₄‖) = 2 * h ^ 4 * ‖c₄‖ := by ring
      _ ≤ C_rem * h ^ 5 := hcomb
      _ = h ^ 4 * (C_rem * h) := by ring) (pow_pos hh0 4)
  let h := min (1 : ℝ) (‖c₄‖ / (C_rem + 1))
  have hh0 : 0 < h := lt_min zero_lt_one (div_pos hc_pos (by positivity))
  have hle : C_rem * h ≤ ‖c₄‖ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hCrem).trans (by
      calc C_rem * (‖c₄‖ / (C_rem + 1)) ≤ (C_rem + 1) * (‖c₄‖ / (C_rem + 1)) := by gcongr; linarith
        _ = ‖c₄‖ := mul_div_cancel₀ _ (by positivity))
  linarith [hbound h hh0 (min_le_left _ _)]

end BanachAlgebraTaylor

/-! ## 3. Modified Generator and Fourth-Order Local/Global Strang Splitting Bounds -/

namespace NumericalAnalysis

section ModifiedStrangNormed

open TauCeti.Semigroups (clmCommutator clmCommutator_def clmCommutator_self)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma clmCommutator_eq_sub (P Q : X →L[ℝ] X) :
    clmCommutator P Q = P * Q - Q * P := by
  rw [clmCommutator_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]

/-- Third-order Strang commutator correction operator
`C₃(A, B) := -(1 / 24) • [A, [A, B]] - (1 / 12) • [B, [A, B]]`. -/
def strangCommutator (A B : X →L[ℝ] X) : X →L[ℝ] X :=
  -(1 / 24 : ℝ) • clmCommutator A (clmCommutator A B) -
    (1 / 12 : ℝ) • clmCommutator B (clmCommutator A B)

/-- Definitional unfolding of `strangCommutator`. -/
lemma strangCommutator_def (A B : X →L[ℝ] X) :
    strangCommutator A B = -(1 / 24 : ℝ) • clmCommutator A (clmCommutator A B) -
      (1 / 12 : ℝ) • clmCommutator B (clmCommutator A B) := rfl

/-- Pointwise evaluation of `strangCommutator`. -/
@[simp, grind =] lemma strangCommutator_apply (A B : X →L[ℝ] X) (x : X) :
    strangCommutator A B x = -(1 / 24 : ℝ) • clmCommutator A (clmCommutator A B) x -
      (1 / 12 : ℝ) • clmCommutator B (clmCommutator A B) x := rfl

/-- When `A` and `B` commute (`Commute A B`), `strangCommutator A B = 0`. -/
lemma strangCommutator_of_commute {A B : X →L[ℝ] X} (hAB : Commute A B) :
    strangCommutator A B = 0 := by
  have hc : clmCommutator A B = 0 := by rw [clmCommutator_eq_sub, sub_eq_zero.mpr hAB.eq]
  rw [strangCommutator_def, hc, clmCommutator_eq_sub, clmCommutator_eq_sub]; simp

/-- Self-commutator vanishes: `strangCommutator A A = 0`. -/
@[simp, grind =] lemma strangCommutator_self (A : X →L[ℝ] X) : strangCommutator A A = 0 := by
  rw [strangCommutator_def, clmCommutator_self, clmCommutator_eq_sub]; simp

/-- Modified generator `G_h := (A + B) + h ^ 2 • strangCommutator A B` matching Strang splitting
through fourth order in `h`. -/
def strangModifiedGen (A B : X →L[ℝ] X) (h : ℝ) : X →L[ℝ] X :=
  (A + B) + h ^ 2 • strangCommutator A B

/-- Definitional unfolding of `strangModifiedGen`. -/
lemma strangModifiedGen_def (A B : X →L[ℝ] X) (h : ℝ) :
    strangModifiedGen A B h = (A + B) + h ^ 2 • strangCommutator A B := rfl

/-- Evenness in `h` of `strangModifiedGen A B`. -/
@[simp, grind =] lemma strangModifiedGen_neg (A B : X →L[ℝ] X) (h : ℝ) :
    strangModifiedGen A B (-h) = strangModifiedGen A B h := by simp [strangModifiedGen_def]

/-- At `h = 0`, `strangModifiedGen A B 0 = A + B`. -/
@[simp, grind =] lemma strangModifiedGen_zero (A B : X →L[ℝ] X) :
    strangModifiedGen A B 0 = A + B := by simp [strangModifiedGen_def]

end ModifiedStrangNormed

section ModifiedStrang

open TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- At `h = 0`, `(ofBounded A).strangStep (ofBounded B) 0 = 1`. -/
@[simp, grind =] theorem strangStep_ofBounded_zero
    (A B : X →L[ℝ] X) :
    (StronglyContinuousSemigroup.ofBounded A).strangStep
      (StronglyContinuousSemigroup.ofBounded B) 0 = 1 := by
  rw [StronglyContinuousSemigroup.strangStep_def]
  simp only [zero_div, StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ le_rfl,
    zero_smul, exp_zero]; rfl

/-- For `0 ≤ h`, `(ofBounded A).strangStep (ofBounded B) h` equals the exponential product
`exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A)`. -/
theorem strangStep_ofBounded_eq_exp (A B : X →L[ℝ] X)
    {h : ℝ} (hh : 0 ≤ h) :
    (StronglyContinuousSemigroup.ofBounded A).strangStep
        (StronglyContinuousSemigroup.ofBounded B) h =
      exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A) := by
  rw [StronglyContinuousSemigroup.strangStep_def,
    StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A (div_nonneg hh zero_le_two),
    StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg B hh,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

/-- Norm bound `‖(ofBounded A).strangStep (ofBounded B) h‖ ≤ exp ((‖A‖ + ‖B‖) * h)` for `h ≥ 0`. -/
theorem norm_strangStep_ofBounded_le (A B : X →L[ℝ] X)
    {h : ℝ} (hh : 0 ≤ h) :
    ‖(StronglyContinuousSemigroup.ofBounded A).strangStep
        (StronglyContinuousSemigroup.ofBounded B) h‖ ≤ Real.exp ((‖A‖ + ‖B‖) * h) := by
  rw [strangStep_ofBounded_eq_exp A B hh]
  have hA := TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le A (h / 2)
  have hB := TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le B h
  rw [Real.norm_of_nonneg (div_nonneg hh zero_le_two)] at hA
  rw [Real.norm_of_nonneg hh] at hB
  refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul hA hB (norm_nonneg _)
    (Real.exp_nonneg _)) hA (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private noncomputable def strangExpReal (A B : X →L[ℝ] X) (h : ℝ) : X →L[ℝ] X :=
  exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A)

private lemma strangExpReal_neg_mul (A B : X →L[ℝ] X) (h : ℝ) :
    strangExpReal A B (-h) * strangExpReal A B h = 1 := by
  dsimp only [strangExpReal]
  have hA : exp ((-h / 2) • A) * exp ((h / 2) • A) = 1 := by
    rw [← NormedSpace.exp_add_smul A (-h / 2) (h / 2), neg_div, neg_add_cancel, zero_smul,
      exp_zero]
  have hB : exp ((-h) • B) * exp (h • B) = 1 := by
    rw [← NormedSpace.exp_add_smul B (-h) h, neg_add_cancel, zero_smul, exp_zero]
  calc exp ((-h / 2) • A) * exp ((-h) • B) * exp ((-h / 2) • A) *
        (exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A))
      = exp ((-h / 2) • A) * exp ((-h) • B) *
          (exp ((-h / 2) • A) * exp ((h / 2) • A)) * exp (h • B) * exp ((h / 2) • A) := by
        simp only [mul_assoc]
    _ = exp ((-h / 2) • A) * (exp ((-h) • B) * exp (h • B)) * exp ((h / 2) • A) := by
        rw [hA, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [hB, mul_one, hA]

private lemma exp_modifiedGen_neg_mul (A B : X →L[ℝ] X) (h : ℝ) :
    exp ((-h) • strangModifiedGen A B (-h)) * exp (h • strangModifiedGen A B h) = 1 := by
  rw [strangModifiedGen_neg, ← NormedSpace.exp_add_smul _ (-h) h, neg_add_cancel, zero_smul,
    exp_zero]

private noncomputable def expSmulCoeffs (C : X →L[ℝ] X) (α : ℝ) : Fin 5 → (X →L[ℝ] X) :=
  fun k ↦ (((k : ℕ).factorial : ℝ)⁻¹ * α ^ (k : ℕ)) • C ^ (k : ℕ)

private noncomputable def strangCF (A B : X →L[ℝ] X) : Fin 5 → (X →L[ℝ] X) :=
  taylor4Mul (taylor4Mul (expSmulCoeffs A (1 / 2)) (expSmulCoeffs B 1)) (expSmulCoeffs A (1 / 2))

private noncomputable def strangModM (A B : X →L[ℝ] X) : Fin 5 → (X →L[ℝ] X) :=
  ![0, A + B, 0, strangCommutator A B, 0]

private noncomputable def strangModM2 (A B : X →L[ℝ] X) : Fin 5 → (X →L[ℝ] X) :=
  taylor4Mul (strangModM A B) (strangModM A B)

private noncomputable def strangModM3 (A B : X →L[ℝ] X) : Fin 5 → (X →L[ℝ] X) :=
  taylor4Mul (strangModM2 A B) (strangModM A B)

private noncomputable def strangModM4 (A B : X →L[ℝ] X) : Fin 5 → (X →L[ℝ] X) :=
  taylor4Mul (strangModM2 A B) (strangModM2 A B)

private noncomputable def modifiedCG (A B : X →L[ℝ] X) : Fin 5 → (X →L[ℝ] X) :=
  fun k ↦ (if k = 0 then (1 : X →L[ℝ] X) else 0) + strangModM A B k +
    (2⁻¹ : ℝ) • strangModM2 A B k + (6⁻¹ : ℝ) • strangModM3 A B k +
    (24⁻¹ : ℝ) • strangModM4 A B k

private lemma exp_smul_taylor4_approx {C : X →L[ℝ] X} (α H : ℝ) :
    ∃ K ≥ 0, ∀ h : ℝ, |h| ≤ H →
      ‖exp ((α * h) • C) - taylor4Eval (expSmulCoeffs C α) h‖ ≤ K * |h| ^ 5 := by
  refine ⟨(|α| * ‖C‖) ^ 5 / 120 * Real.exp (H * |α| * ‖C‖), by positivity, fun h hh ↦ ?_⟩
  have heq : expTaylorSum 5 ((α * h) • C) = taylor4Eval (expSmulCoeffs C α) h := by
    simp only [expTaylorSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, taylor4Eval, expSmulCoeffs, Fin.sum_univ_five, Fin.coe_ofNat_eq_mod,
      Nat.reduceMod, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      show (3 : ℕ).factorial = 6 by decide, show (4 : ℕ).factorial = 24 by decide,
      Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_smul, one_mul, mul_one,
      smul_pow, smul_smul, mul_pow]
    module
  rw [← heq]
  have h5 : (5 : ℕ).factorial = 120 := by decide
  have hrem := norm_exp_sub_expTaylorSum_le (N := 5) (by decide) ((α * h) • C)
  rw [h5, show ‖(α * h) • C‖ = |α| * ‖C‖ * |h| by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]; ring] at hrem
  have hexp_le : Real.exp (|α| * ‖C‖ * |h|) ≤ Real.exp (H * |α| * ‖C‖) :=
    Real.exp_le_exp.mpr (by calc |α| * ‖C‖ * |h| ≤ |α| * ‖C‖ * H :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = H * |α| * ‖C‖ := by ring)
  exact hrem.trans (by calc (|α| * ‖C‖ * |h|) ^ 5 / (120 : ℝ) * Real.exp (|α| * ‖C‖ * |h|)
      = ((|α| * ‖C‖) ^ 5 / 120 * Real.exp (|α| * ‖C‖ * |h|)) * |h| ^ 5 := by ring
    _ ≤ ((|α| * ‖C‖) ^ 5 / 120 * Real.exp (H * |α| * ‖C‖)) * |h| ^ 5 := by gcongr)

private lemma strangExpReal_taylor4 (A B : X →L[ℝ] X) {H : ℝ} (hH : 1 ≤ H) :
    ∃ K ≥ 0, ∀ h : ℝ, |h| ≤ H →
      ‖strangExpReal A B h - taylor4Eval (strangCF A B) h‖ ≤ K * |h| ^ 5 := by
  obtain ⟨K_A, hKA, hA⟩ := exp_smul_taylor4_approx (C := A) (1 / 2 : ℝ) H
  obtain ⟨K_B, hKB, hB⟩ := exp_smul_taylor4_approx (C := B) (1 : ℝ) H
  have hA' : ∀ h : ℝ, |h| ≤ H →
      ‖exp ((h / 2) • A) - taylor4Eval (expSmulCoeffs A (1 / 2)) h‖ ≤ K_A * |h| ^ 5 :=
    fun h hh ↦ by simpa only [show (1 / 2 : ℝ) * h = h / 2 by ring] using hA h hh
  have hB' : ∀ h : ℝ, |h| ≤ H →
      ‖exp (h • B) - taylor4Eval (expSmulCoeffs B 1) h‖ ≤ K_B * |h| ^ 5 :=
    fun h hh ↦ by simpa only [one_mul] using hB h hh
  obtain ⟨K_AB, hKAB, hAB⟩ := exists_taylor4_mul hH hKA hKB hA' hB'
  obtain ⟨K, hK, hABA⟩ := exists_taylor4_mul hH hKAB hKA hAB hA'
  exact ⟨K, hK, fun h hh ↦ by simpa only [strangExpReal, strangCF] using hABA h hh⟩

private lemma exp_modifiedGen_taylor4 (A B : X →L[ℝ] X) {H : ℝ} (hH : 1 ≤ H) :
    ∃ K ≥ 0, ∀ h : ℝ, |h| ≤ H →
      ‖exp (h • strangModifiedGen A B h) - taylor4Eval (modifiedCG A B) h‖ ≤ K * |h| ^ 5 := by
  let M : ℝ → (X →L[ℝ] X) := fun h ↦ h • strangModifiedGen A B h
  have hM_eval : ∀ h : ℝ, M h = taylor4Eval (strangModM A B) h := fun h ↦ by
    simp only [M, strangModifiedGen_def, smul_add, smul_smul, show h * h ^ 2 = h ^ 3 by ring,
      taylor4Eval, Fin.sum_univ_five, strangModM]; simp
  have hm0 : ∀ h : ℝ, |h| ≤ H → ‖M h - taylor4Eval (strangModM A B) h‖ ≤ 0 * |h| ^ 5 :=
    fun h _ ↦ by rw [hM_eval, sub_self, norm_zero, zero_mul]
  obtain ⟨K2, hK2, hm2⟩ := exists_taylor4_mul hH le_rfl le_rfl hm0 hm0
  obtain ⟨K3, hK3, hm3⟩ := exists_taylor4_mul hH hK2 le_rfl hm2 hm0
  obtain ⟨K4, hK4, hm4⟩ := exists_taylor4_mul hH hK2 hK2 hm2 hm2
  let B_M := ‖A + B‖ + H ^ 2 * ‖strangCommutator A B‖
  have hBM : 0 ≤ B_M := by positivity
  have hM_norm : ∀ h : ℝ, |h| ≤ H → ‖M h‖ ≤ B_M * |h| := fun h hh ↦ by
    have hMs : M h = h • (A + B) + h ^ 3 • strangCommutator A B := by
      dsimp only [M]
      rw [strangModifiedGen_def, smul_add, smul_smul, show h * h ^ 2 = h ^ 3 by ring]
    rw [hMs]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
    have hsq : |h| ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (abs_nonneg h) hh 2
    calc |h| * ‖A + B‖ + |h| ^ 2 * |h| * ‖strangCommutator A B‖
        ≤ |h| * ‖A + B‖ + H ^ 2 * |h| * ‖strangCommutator A B‖ := by gcongr
      _ = B_M * |h| := by dsimp only [B_M]; ring
  have hrem_exp : ∀ h : ℝ, |h| ≤ H →
      ‖exp (M h) - expTaylorSum 5 (M h)‖ ≤
        (B_M ^ 5 / 120 * Real.exp (H * B_M)) * |h| ^ 5 := fun h hh ↦ by
    have h1 := norm_exp_sub_expTaylorSum_le (N := 5) (by decide) (M h)
    rw [show (5 : ℕ).factorial = 120 by decide] at h1
    have hMB : ‖M h‖ ≤ H * B_M :=
      (hM_norm h hh).trans ((mul_le_mul_of_nonneg_left hh hBM).trans_eq (mul_comm B_M H))
    exact h1.trans (by calc ‖M h‖ ^ 5 / 120 * Real.exp ‖M h‖
        ≤ (B_M * |h|) ^ 5 / 120 * Real.exp (H * B_M) := by gcongr; exact hM_norm h hh
      _ = (B_M ^ 5 / 120 * Real.exp (H * B_M)) * |h| ^ 5 := by ring)
  have h_sum_eval : ∀ h : ℝ, expTaylorSum 5 (M h) - taylor4Eval (modifiedCG A B) h =
      (2⁻¹ : ℝ) • (M h * M h - taylor4Eval (strangModM2 A B) h) +
        (6⁻¹ : ℝ) • ((M h * M h) * M h - taylor4Eval (strangModM3 A B) h) +
        (24⁻¹ : ℝ) • ((M h * M h) * (M h * M h) - taylor4Eval (strangModM4 A B) h) := fun h ↦ by
    have hconst : (∑ k : Fin 5, h ^ (k : ℕ) •
        (if k = 0 then (1 : X →L[ℝ] X) else 0)) = 1 := by rw [Fin.sum_univ_five]; simp
    have hsm : ∀ (r : ℝ) (f : Fin 5 → (X →L[ℝ] X)),
        (∑ k : Fin 5, h ^ (k : ℕ) • (r • f k)) = r • ∑ k : Fin 5, h ^ (k : ℕ) • f k := fun r f ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    have hlin : taylor4Eval (modifiedCG A B) h = 1 + taylor4Eval (strangModM A B) h +
        (2⁻¹ : ℝ) • taylor4Eval (strangModM2 A B) h +
        (6⁻¹ : ℝ) • taylor4Eval (strangModM3 A B) h +
        (24⁻¹ : ℝ) • taylor4Eval (strangModM4 A B) h := by
      rw [taylor4Eval]; simp only [modifiedCG, smul_add, Finset.sum_add_distrib]
      rw [hconst, hsm, hsm, hsm]; rfl
    rw [hlin, ← hM_eval h]
    simp only [expTaylorSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      show (3 : ℕ).factorial = 6 by decide, show (4 : ℕ).factorial = 24 by decide,
      pow_succ, one_mul, mul_assoc]; module
  refine ⟨B_M ^ 5 / 120 * Real.exp (H * B_M) + 2⁻¹ * K2 + 6⁻¹ * K3 + 24⁻¹ * K4,
    by positivity, fun h hh ↦ ?_⟩
  have hid : exp (M h) - taylor4Eval (modifiedCG A B) h =
      (exp (M h) - expTaylorSum 5 (M h)) +
        (expTaylorSum 5 (M h) - taylor4Eval (modifiedCG A B) h) := by abel
  have h2 : ‖M h * M h - taylor4Eval (strangModM2 A B) h‖ ≤ K2 * |h| ^ 5 := hm2 h hh
  have h3 : ‖(M h * M h) * M h - taylor4Eval (strangModM3 A B) h‖ ≤ K3 * |h| ^ 5 := by
    simpa [strangModM3, strangModM2, mul_assoc] using hm3 h hh
  have h4 : ‖(M h * M h) * (M h * M h) - taylor4Eval (strangModM4 A B) h‖ ≤ K4 * |h| ^ 5 := by
    simpa [strangModM4, strangModM2, mul_assoc] using hm4 h hh
  have htail : ‖expTaylorSum 5 (M h) - taylor4Eval (modifiedCG A B) h‖ ≤
      (2⁻¹ * K2 + 6⁻¹ * K3 + 24⁻¹ * K4) * |h| ^ 5 := by
    rw [h_sum_eval h]
    have htri : ‖(2⁻¹ : ℝ) • (M h * M h - taylor4Eval (strangModM2 A B) h) +
          (6⁻¹ : ℝ) • ((M h * M h) * M h - taylor4Eval (strangModM3 A B) h) +
          (24⁻¹ : ℝ) • ((M h * M h) * (M h * M h) - taylor4Eval (strangModM4 A B) h)‖ ≤
        2⁻¹ * ‖M h * M h - taylor4Eval (strangModM2 A B) h‖ +
          6⁻¹ * ‖(M h * M h) * M h - taylor4Eval (strangModM3 A B) h‖ +
          24⁻¹ * ‖(M h * M h) * (M h * M h) - taylor4Eval (strangModM4 A B) h‖ := by
      have h12 := norm_add_le ((2⁻¹ : ℝ) • (M h * M h - taylor4Eval (strangModM2 A B) h) +
          (6⁻¹ : ℝ) • ((M h * M h) * M h - taylor4Eval (strangModM3 A B) h))
          ((24⁻¹ : ℝ) • ((M h * M h) * (M h * M h) - taylor4Eval (strangModM4 A B) h))
      have h1' := norm_add_le ((2⁻¹ : ℝ) • (M h * M h - taylor4Eval (strangModM2 A B) h))
          ((6⁻¹ : ℝ) • ((M h * M h) * M h - taylor4Eval (strangModM3 A B) h))
      simp only [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 6⁻¹),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 24⁻¹)] at h12 h1'
      linarith
    exact htri.trans (by calc _ ≤ 2⁻¹ * (K2 * |h| ^ 5) + 6⁻¹ * (K3 * |h| ^ 5) +
        24⁻¹ * (K4 * |h| ^ 5) := by gcongr
      _ = (2⁻¹ * K2 + 6⁻¹ * K3 + 24⁻¹ * K4) * |h| ^ 5 := by ring)
  rw [show exp (h • strangModifiedGen A B h) = exp (M h) from rfl, hid]
  exact (norm_add_le _ _).trans ((add_le_add (hrem_exp h hh) htail).trans_eq (by ring))

private lemma strangExp_sub_modifiedExp_le_of_coeffs (A B : X →L[ℝ] X)
    {cF cG : Fin 5 → (X →L[ℝ] X)} {H K_f K_g : ℝ} (hH : 1 ≤ H) (hKf : 0 ≤ K_f) (hKg : 0 ≤ K_g)
    (hc0 : cF 0 = cG 0) (hc1 : cF 1 = cG 1) (hc2 : cF 2 = cG 2) (hc3 : cF 3 = cG 3)
    (hf : ∀ h : ℝ, |h| ≤ H → ‖strangExpReal A B h - taylor4Eval cF h‖ ≤ K_f * |h| ^ 5)
    (hg : ∀ h : ℝ, |h| ≤ H →
      ‖exp (h • strangModifiedGen A B h) - taylor4Eval cG h‖ ≤ K_g * |h| ^ 5) :
    ∀ h : ℝ, 0 ≤ h → h ≤ H →
      ‖(StronglyContinuousSemigroup.ofBounded A).strangStep
          (StronglyContinuousSemigroup.ofBounded B) h -
        exp (h • strangModifiedGen A B h)‖ ≤ (K_f + K_g) * h ^ 5 := by
  let L := A + B; let C₃ := strangCommutator A B; let c₄ : X →L[ℝ] X := cF 4 - cG 4
  let r : ℝ → (X →L[ℝ] X) := fun h ↦
    (strangExpReal A B h - taylor4Eval cF h) -
      (exp (h • strangModifiedGen A B h) - taylor4Eval cG h)
  have hdiff : ∀ h : ℝ, strangExpReal A B h - exp (h • strangModifiedGen A B h) =
      h ^ 4 • c₄ + r h := fun h ↦ by
    have hpoly : taylor4Eval cF h - taylor4Eval cG h = h ^ 4 • c₄ :=
      taylor4Eval_sub_of_eq hc0 hc1 hc2 hc3 h
    dsimp only [r]; rw [← hpoly]; abel
  have hr_bd : ∀ h : ℝ, |h| ≤ H → ‖r h‖ ≤ (K_f + K_g) * |h| ^ 5 := fun h hh ↦
    (norm_sub_le _ _).trans ((add_le_add (hf h hh) (hg h hh)).trans_eq (by ring))
  have hG_one : ∀ h : ℝ, |h| ≤ 1 →
      ‖exp (h • strangModifiedGen A B h) - 1‖ ≤
        ((‖L‖ + ‖C₃‖) * Real.exp (‖L‖ + ‖C₃‖)) * |h| := fun h hh ↦ by
    have h1 := norm_exp_sub_one_le (h • strangModifiedGen A B h)
    have hsq : |h| ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg h) hh 2
    have hgn : ‖h • strangModifiedGen A B h‖ ≤ (‖L‖ + ‖C₃‖) * |h| := by
      rw [strangModifiedGen_def, norm_smul]
      have hsc : ‖h ^ 2 • C₃‖ ≤ ‖C₃‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_pow]; exact mul_le_of_le_one_left (norm_nonneg _) hsq
      have hn : ‖L + h ^ 2 • C₃‖ ≤ ‖L‖ + ‖C₃‖ := (norm_add_le _ _).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left hn (abs_nonneg h)).trans_eq (mul_comm _ _)
    have hexp_le : Real.exp ‖h • strangModifiedGen A B h‖ ≤ Real.exp (‖L‖ + ‖C₃‖) :=
      Real.exp_le_exp.mpr (hgn.trans (mul_le_of_le_one_right (by positivity) hh))
    exact h1.trans ((mul_le_mul hgn hexp_le (Real.exp_nonneg _) (by positivity)).trans_eq
      (by ring))
  have hc4_zero : c₄ = 0 := eq_zero_of_symm_inv_taylor4 (by positivity) (add_nonneg hKf hKg)
    (fun h _ ↦ strangExpReal_neg_mul A B h) (fun h _ ↦ exp_modifiedGen_neg_mul A B h)
    hG_one (fun h _ ↦ hdiff h) (fun h hh ↦ hr_bd h (hh.trans hH))
  intro h hh0 hhH
  rw [strangStep_ofBounded_eq_exp A B hh0]
  have hmem : |h| ≤ H := by rwa [abs_of_nonneg hh0]
  have heq : exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A) -
      exp (h • strangModifiedGen A B h) = r h := by
    change strangExpReal A B h - exp (h • strangModifiedGen A B h) = r h
    rw [hdiff h, hc4_zero, smul_zero, zero_add]
  rw [heq]; simpa [abs_of_nonneg hh0] using hr_bd h hmem

/-- **Fifth-order single-step agreement between Strang splitting and the modified generator flow**:
for bounded operators `A, B : X →L[ℝ] X` and any bound `H ≥ 1`, there exists `C ≥ 0` such that
for all `h ∈ [0, H]`,
`‖(ofBounded A).strangStep (ofBounded B) h - exp (h • strangModifiedGen A B h)‖ ≤ C * h ^ 5`. -/
theorem norm_strangStep_ofBounded_sub_modifiedExp_le
    (A B : X →L[ℝ] X) {H : ℝ} (hH : 1 ≤ H) :
    ∃ C ≥ 0, ∀ h : ℝ, 0 ≤ h → h ≤ H →
      ‖(StronglyContinuousSemigroup.ofBounded A).strangStep
          (StronglyContinuousSemigroup.ofBounded B) h -
        exp (h • strangModifiedGen A B h)‖ ≤ C * h ^ 5 := by
  obtain ⟨K_f, hKf, hf⟩ := strangExpReal_taylor4 A B hH
  obtain ⟨K_g, hKg, hg⟩ := exp_modifiedGen_taylor4 A B hH
  have hc0 : strangCF A B 0 = modifiedCG A B 0 := by
    simp only [strangCF, modifiedCG, strangModM2, strangModM3, strangModM4, strangModM,
      expSmulCoeffs, taylor4Mul_zero]
    simp
  have hc1 : strangCF A B 1 = modifiedCG A B 1 := by
    simp only [strangCF, modifiedCG, strangModM2, strangModM3, strangModM4, strangModM,
      expSmulCoeffs, taylor4Mul_zero, taylor4Mul_one]
    simp; module
  have hc2 : strangCF A B 2 = modifiedCG A B 2 := by
    simp only [strangCF, modifiedCG, strangModM2, strangModM3, strangModM4, strangModM,
      expSmulCoeffs, taylor4Mul_zero, taylor4Mul_one, taylor4Mul_two, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      one_smul, Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, zero_mul,
      mul_zero, add_zero, zero_add, smul_zero, one_mul, mul_add, add_mul, smul_add,
      smul_mul_assoc, mul_smul_comm, sq]
    norm_num; module
  have hc3 : strangCF A B 3 = modifiedCG A B 3 := by
    simp only [strangCF, modifiedCG, strangModM2, strangModM3, strangModM4, strangModM,
      expSmulCoeffs, taylor4Mul_zero, taylor4Mul_one, taylor4Mul_two, taylor4Mul_three,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.factorial_zero, Nat.cast_one, inv_one,
      pow_zero, mul_one, one_smul, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      show (3 : ℕ).factorial = 6 by decide, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, zero_mul, mul_zero, add_zero,
      zero_add, smul_zero, one_mul, strangCommutator_def, clmCommutator_eq_sub, pow_succ, mul_add,
      add_mul, sub_mul, mul_sub, smul_add, smul_sub, smul_smul, smul_mul_assoc, mul_smul_comm,
      mul_assoc]
    norm_num; module
  exact ⟨K_f + K_g, add_nonneg hKf hKg,
    strangExp_sub_modifiedExp_le_of_coeffs A B hH hKf hKg hc0 hc1 hc2 hc3 hf hg⟩

private lemma clm_exp_nsmul (G : X →L[ℝ] X) (n : ℕ) : exp G ^ n = exp ((n : ℝ) • G) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : exp G = exp ((1 : ℝ) • G) := by rw [one_smul]
    rw [pow_succ, ih, h1, ← NormedSpace.exp_add_smul G (k : ℝ) 1,
      show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring]

private lemma clm_exp_add_of_commute {A B : X →L[ℝ] X} (h : Commute A B) :
    exp (A + B) = exp A * exp B := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_add_of_commute h

private lemma norm_pow_sub_pow_le {𝔸 : Type*} [NormedRing 𝔸] (h_one : ‖(1 : 𝔸)‖ ≤ 1)
    {a b : 𝔸} {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h)
    (ha : ‖a‖ ≤ Real.exp (R * h)) (hb : ‖b‖ ≤ Real.exp (R * h)) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * Real.exp (R * ((n : ℝ) * h)) * ‖a - b‖ := by
  have hbpow : ∀ k : ℕ, ‖b ^ k‖ ≤ Real.exp (R * ((k : ℝ) * h)) := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h_one
    · refine (norm_pow_le' b hk).trans ((pow_le_pow_left₀ (norm_nonneg _) hb k).trans_eq ?_)
      rw [← Real.exp_natCast_mul]; congr 1; ring
  induction n with
  | zero => simp
  | succ k ih =>
    have hid : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by
      simp only [pow_succ', mul_sub, sub_mul]; abel
    have h1 : ‖a * (a ^ k - b ^ k)‖ ≤
        (k : ℝ) * Real.exp (R * (((k + 1 : ℕ) : ℝ) * h)) * ‖a - b‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul ha ih (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
        (by rw [show Real.exp (R * h) * ((k : ℝ) * Real.exp (R * ((k : ℝ) * h)) * ‖a - b‖) =
          (k : ℝ) * (Real.exp (R * h) * Real.exp (R * ((k : ℝ) * h))) * ‖a - b‖ by ring,
          ← Real.exp_add]; congr 3; push_cast; ring))
    have hexp_le : Real.exp (R * ((k : ℝ) * h)) ≤ Real.exp (R * (((k + 1 : ℕ) : ℝ) * h)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh) hR)
    have h2 : ‖(a - b) * b ^ k‖ ≤ Real.exp (R * (((k + 1 : ℕ) : ℝ) * h)) * ‖a - b‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((hbpow k).trans hexp_le)
        (norm_nonneg _)).trans_eq (mul_comm _ _))
    rw [hid]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))

/-- **Fourth-order global agreement between iterated Strang splitting and the modified generator
flow**: for `0 ≤ T`, there exists `C ≥ 0` such that for all `h ≥ 0` and `n : ℕ` with
`(n : ℝ) * h ≤ T`,
`‖((ofBounded A).strangStep (ofBounded B) h) ^ n -`
`  exp (((n : ℝ) * h) • strangModifiedGen A B h)‖ ≤ C * h ^ 4`. -/
theorem norm_strangStep_ofBounded_pow_sub_modifiedExp_le
    (A B : X →L[ℝ] X) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ {h : ℝ}, 0 ≤ h → ∀ {n : ℕ}, (n : ℝ) * h ≤ T →
      ‖((StronglyContinuousSemigroup.ofBounded A).strangStep
          (StronglyContinuousSemigroup.ofBounded B) h) ^ n -
        exp (((n : ℝ) * h) • strangModifiedGen A B h)‖ ≤ C * h ^ 4 := by
  let H : ℝ := max T 1
  have hH : 1 ≤ H := le_max_right T 1
  obtain ⟨C₁, hC₁, hloc⟩ :=
    norm_strangStep_ofBounded_sub_modifiedExp_le A B hH
  let R : ℝ := ‖A‖ + ‖B‖ + H ^ 2 * ‖strangCommutator A B‖
  have hR : 0 ≤ R := by positivity
  refine ⟨T * Real.exp (R * T) * C₁, by positivity, fun {h} hh {n} hnT ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [pow_zero, CharP.cast_eq_zero, zero_mul, zero_smul, exp_zero, sub_self, norm_zero]
    positivity
  · have hnh_le : h ≤ H := ((le_mul_of_one_le_left hh (by exact_mod_cast hn_pos)).trans hnT).trans
      (le_max_left T 1)
    let a := (StronglyContinuousSemigroup.ofBounded A).strangStep
      (StronglyContinuousSemigroup.ofBounded B) h
    let b := exp (h • strangModifiedGen A B h)
    have ha : ‖a‖ ≤ Real.exp (R * h) :=
      (norm_strangStep_ofBounded_le A B hh).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by dsimp only [R]; linarith [show 0 ≤ H ^ 2 * ‖strangCommutator A B‖ by positivity]) hh))
    have hb : ‖b‖ ≤ Real.exp (R * h) := by
      have hgn : ‖strangModifiedGen A B h‖ ≤ R := by
        rw [strangModifiedGen_def]; refine (norm_add_le _ _).trans (add_le_add (norm_add_le A B) ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hh]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hnh_le 2) (norm_nonneg _)
      have h1 := TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le
        (strangModifiedGen A B h) h
      rw [Real.norm_of_nonneg hh] at h1
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hgn hh))
    have hb_pow : b ^ n = exp (((n : ℝ) * h) • strangModifiedGen A B h) := by
      dsimp only [b]; rw [clm_exp_nsmul, smul_smul]
    rw [← hb_pow]
    have hpow_le := norm_pow_sub_pow_le ContinuousLinearMap.norm_id_le hR hh ha hb n
    have hexp_le : Real.exp (R * ((n : ℝ) * h)) ≤ Real.exp (R * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnT hR)
    calc ‖a ^ n - b ^ n‖
        ≤ (n : ℝ) * Real.exp (R * ((n : ℝ) * h)) * ‖a - b‖ := hpow_le
      _ ≤ (n : ℝ) * Real.exp (R * T) * (C₁ * h ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg n))
            (hloc h hh hnh_le) (norm_nonneg _) (by positivity)
      _ = ((n : ℝ) * h) * Real.exp (R * T) * C₁ * h ^ 4 := by ring
      _ ≤ T * Real.exp (R * T) * C₁ * h ^ 4 := by gcongr

end ModifiedStrang

/-! ## 4. Duhamel Sensitivity Expansion and Order-Four Richardson–Strang Convergence -/

section DuhamelSensitivity

private lemma duhamel_exp_sub_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (L E : 𝔸) (t ε : ℝ) :
    exp (t • (L + ε • E)) - exp (t • L) =
      ε • ∫ s in (0 : ℝ)..t, exp ((t - s) • L) * E * exp (s • (L + ε • E)) := by
  let φ : ℝ → 𝔸 := fun s ↦ exp ((t - s) • L) * exp (s • (L + ε • E))
  have h1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ exp ((t - u) • L))
      (-(exp ((t - s) • L) * L)) s := fun s ↦ by
    have hs : (fun u : ℝ ↦ exp ((t - u) • L)) = fun u : ℝ ↦ exp (t • L) * exp (u • (-L)) :=
      funext fun u ↦ by rw [sub_eq_add_neg, NormedSpace.exp_add_smul, neg_smul, smul_neg]
    have hval : exp (t • L) * exp (s • (-L)) = exp ((t - s) • L) := by
      rw [sub_eq_add_neg, NormedSpace.exp_add_smul, neg_smul, smul_neg]
    rw [hs]; refine ((hasDerivAt_const s (exp (t • L))).mul
      (hasDerivAt_exp_smul_const (-L) s)).congr_deriv ?_
    rw [zero_mul, zero_add, mul_neg, mul_neg, ← mul_assoc, hval]
  have hφ : ∀ s : ℝ, HasDerivAt φ
      (ε • (exp ((t - s) • L) * E * exp (s • (L + ε • E)))) s := fun s ↦
    ((h1 s).mul (hasDerivAt_exp_smul_const' (L + ε • E) s)).congr_deriv
      (by simp only [neg_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]; module)
  have hcont : Continuous (fun s : ℝ ↦ exp ((t - s) • L) * E * exp (s • (L + ε • E))) :=
    (((differentiable_exp_smul_const ℝ L).continuous.comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (differentiable_exp_smul_const ℝ (L + ε • E)).continuous
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ s)
    ((continuous_const.smul hcont).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_smul] at hint; simpa [φ] using hint.symm

private lemma norm_duhamel_exp_sub_exp_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h_one : ‖(1 : 𝔸)‖ ≤ 1) (L E : 𝔸) {T t ε ε_max : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hε : |ε| ≤ ε_max) :
    ‖exp (t • (L + ε • E)) - exp (t • L)‖ ≤
      |ε| * T * ‖E‖ * Real.exp (T * (‖L‖ + ε_max * ‖E‖)) := by
  have hεm : 0 ≤ ε_max := (abs_nonneg ε).trans hε
  have hT : 0 ≤ T := ht0.trans htT
  rw [duhamel_exp_sub_exp L E t ε, norm_smul, Real.norm_eq_abs]
  have hint_le : ‖∫ s in (0 : ℝ)..t, exp ((t - s) • L) * E * exp (s • (L + ε • E))‖ ≤
      (‖E‖ * Real.exp (T * (‖L‖ + ε_max * ‖E‖))) * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs ↦ ?_)
    rw [Set.uIoc_of_le ht0] at hs
    have hL1 := TauCeti.norm_exp_smul_le h_one L (t - s)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.2)] at hL1
    have hL2 := TauCeti.norm_exp_smul_le h_one (L + ε • E) s
    rw [Real.norm_of_nonneg hs.1.le] at hL2
    have hLE : ‖L + ε • E‖ ≤ ‖L‖ + ε_max * ‖E‖ :=
      (norm_add_le L (ε • E)).trans (by rw [norm_smul, Real.norm_eq_abs]; gcongr)
    have hexp : Real.exp (‖L‖ * (t - s)) * Real.exp (‖L + ε • E‖ * s) ≤
        Real.exp (T * (‖L‖ + ε_max * ‖E‖)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hs0 := hs.1.le; have hst := hs.2
      calc ‖L‖ * (t - s) + ‖L + ε • E‖ * s ≤ ‖L‖ * (t - s) + (‖L‖ + ε_max * ‖E‖) * s := by
            gcongr
        _ = ‖L‖ * t + ε_max * ‖E‖ * s := by ring
        _ ≤ ‖L‖ * T + ε_max * ‖E‖ * T := by gcongr; exact hst.trans htT
        _ = T * (‖L‖ + ε_max * ‖E‖) := by ring
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans (by
      calc ‖exp ((t - s) • L)‖ * ‖E‖ * ‖exp (s • (L + ε • E))‖
          ≤ ‖E‖ * (Real.exp (‖L‖ * (t - s)) * Real.exp (‖L + ε • E‖ * s)) :=
            (mul_le_mul (mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)) hL2 (norm_nonneg _)
              (by positivity)).trans_eq (by ring)
        _ ≤ ‖E‖ * Real.exp (T * (‖L‖ + ε_max * ‖E‖)) :=
            mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
  rw [sub_zero, abs_of_nonneg ht0] at hint_le
  calc |ε| * ‖∫ s in (0 : ℝ)..t, exp ((t - s) • L) * E * exp (s • (L + ε • E))‖
      ≤ |ε| * (‖E‖ * Real.exp (T * (‖L‖ + ε_max * ‖E‖)) * t) :=
        mul_le_mul_of_nonneg_left hint_le (abs_nonneg ε)
    _ ≤ |ε| * (‖E‖ * Real.exp (T * (‖L‖ + ε_max * ‖E‖)) * T) := by gcongr
    _ = |ε| * T * ‖E‖ * Real.exp (T * (‖L‖ + ε_max * ‖E‖)) := by ring

private lemma norm_duhamel_exp_linear_defect_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h_one : ‖(1 : 𝔸)‖ ≤ 1) (L E : 𝔸) {T ε ε_max : ℝ}
    (hT : 0 ≤ T) (hε : |ε| ≤ ε_max) :
    ‖exp (T • (L + ε • E)) - exp (T • L) -
        ε • ∫ s in (0 : ℝ)..T, exp ((T - s) • L) * E * exp (s • L)‖ ≤
      ε ^ 2 * (T ^ 2 * ‖E‖ ^ 2 * Real.exp (T * (2 * ‖L‖ + ε_max * ‖E‖))) := by
  have hεm : 0 ≤ ε_max := (abs_nonneg ε).trans hε
  rw [duhamel_exp_sub_exp L E T ε]
  have hc1 : Continuous (fun s : ℝ ↦ exp ((T - s) • L) * E * exp (s • (L + ε • E))) :=
    (((differentiable_exp_smul_const ℝ L).continuous.comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (differentiable_exp_smul_const ℝ (L + ε • E)).continuous
  have hc2 : Continuous (fun s : ℝ ↦ exp ((T - s) • L) * E * exp (s • L)) :=
    (((differentiable_exp_smul_const ℝ L).continuous.comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (differentiable_exp_smul_const ℝ L).continuous
  rw [← smul_sub, ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 T)
    (hc2.intervalIntegrable 0 T), norm_smul, Real.norm_eq_abs]
  let M : ℝ := Real.exp (T * ‖L‖) * ‖E‖ *
    (|ε| * T * ‖E‖ * Real.exp (T * (‖L‖ + ε_max * ‖E‖)))
  have hint_le : ‖∫ s in (0 : ℝ)..T, (exp ((T - s) • L) * E * exp (s • (L + ε • E)) -
      exp ((T - s) • L) * E * exp (s • L))‖ ≤ M * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs ↦ ?_)
    rw [Set.uIoc_of_le hT] at hs
    rw [show exp ((T - s) • L) * E * exp (s • (L + ε • E)) -
        exp ((T - s) • L) * E * exp (s • L) =
        exp ((T - s) • L) * E * (exp (s • (L + ε • E)) - exp (s • L)) by rw [mul_sub]]
    have hLs : ‖exp ((T - s) • L)‖ ≤ Real.exp (T * ‖L‖) := by
      have h1 := TauCeti.norm_exp_smul_le h_one L (T - s)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.2)] at h1
      exact h1.trans (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (sub_le_self T hs.1.le)
        (norm_nonneg L)).trans_eq (mul_comm _ _)))
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans (mul_le_mul (mul_le_mul_of_nonneg_right hLs (norm_nonneg _))
      (norm_duhamel_exp_sub_exp_le h_one L E hs.1.le hs.2 hε) (norm_nonneg _) (by positivity))
  rw [sub_zero, abs_of_nonneg hT] at hint_le
  calc |ε| * ‖∫ s in (0 : ℝ)..T, (exp ((T - s) • L) * E * exp (s • (L + ε • E)) -
        exp ((T - s) • L) * E * exp (s • L))‖
      ≤ |ε| * (M * T) := mul_le_mul_of_nonneg_left hint_le (abs_nonneg ε)
    _ = |ε| ^ 2 * (T ^ 2 * ‖E‖ ^ 2 *
        (Real.exp (T * ‖L‖) * Real.exp (T * (‖L‖ + ε_max * ‖E‖)))) := by
        dsimp only [M]; ring
    _ = ε ^ 2 * (T ^ 2 * ‖E‖ ^ 2 * Real.exp (T * (2 * ‖L‖ + ε_max * ‖E‖))) := by
        rw [sq_abs, ← Real.exp_add]; congr 3; ring

end DuhamelSensitivity

section ExtrapCoeff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- First-order Duhamel sensitivity coefficient
`D₂(A, B, T) := ∫ s in 0..T, exp ((T - s) • (A + B)) * strangCommutator A B * exp (s • (A + B))`
governing the `h ^ 2` error term of `exp (T • strangModifiedGen A B h) - exp (T • (A + B))`. -/
def strangExtrapolationCoeff (A B : X →L[ℝ] X) (T : ℝ) : X →L[ℝ] X :=
  ∫ s in (0 : ℝ)..T, exp ((T - s) • (A + B)) * strangCommutator A B * exp (s • (A + B))

/-- Definitional unfolding of `strangExtrapolationCoeff`. -/
lemma strangExtrapolationCoeff_def (A B : X →L[ℝ] X) (T : ℝ) :
    strangExtrapolationCoeff A B T =
      ∫ s in (0 : ℝ)..T, exp ((T - s) • (A + B)) * strangCommutator A B * exp (s • (A + B)) :=
  rfl

/-- At `T = 0`, `strangExtrapolationCoeff A B 0 = 0`. -/
@[simp, grind =] lemma strangExtrapolationCoeff_zero (A B : X →L[ℝ] X) :
    strangExtrapolationCoeff A B 0 = 0 := by simp [strangExtrapolationCoeff_def]

/-- When `A` and `B` commute, `strangExtrapolationCoeff A B T = 0`. -/
lemma strangExtrapolationCoeff_of_commute {A B : X →L[ℝ] X} (hAB : Commute A B) (T : ℝ) :
    strangExtrapolationCoeff A B T = 0 := by
  simp [strangExtrapolationCoeff_def, strangCommutator_of_commute hAB]

end ExtrapCoeff

section RichardsonStrang

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Richardson-extrapolated Strang–Marchuk operator splitting propagator over horizon `T` with
`K` macro steps:
`richardsonExtrap 2 ((ofBounded A).strangStep (ofBounded B) (T / (2 * K)) ^ (2 * K))`
`  ((ofBounded A).strangStep (ofBounded B) (T / K) ^ K)`. -/
def strangRichardsonStep (A B : X →L[ℝ] X) (K : ℕ) (T : ℝ) : X →L[ℝ] X :=
  richardsonExtrap 2
    ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) (T / (2 * K)) ^ (2 * K))
    ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) (T / K) ^ K)

/-- Definitional unfolding of `strangRichardsonStep`. -/
lemma strangRichardsonStep_def (A B : X →L[ℝ] X) (K : ℕ) (T : ℝ) :
    strangRichardsonStep A B K T =
      richardsonExtrap 2
        ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) (T / (2 * K)) ^ (2 * K))
        ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) (T / K) ^ K) := rfl

/-- At `T = 0`, `strangRichardsonStep A B K 0 = 1`. -/
@[simp, grind =] theorem strangRichardsonStep_zero_time (A B : X →L[ℝ] X) (K : ℕ) :
    strangRichardsonStep A B K 0 = 1 := by
  rw [strangRichardsonStep_def]
  simp only [zero_div, strangStep_ofBounded_zero, one_pow]
  exact richardsonExtrap_const (by decide) 1

/-- At `K = 0`, `strangRichardsonStep A B 0 T = 1`. -/
@[simp, grind =] theorem strangRichardsonStep_zero_steps (A B : X →L[ℝ] X) (T : ℝ) :
    strangRichardsonStep A B 0 T = 1 := by
  rw [strangRichardsonStep_def]; simp only [Nat.cast_zero, mul_zero, pow_zero]
  exact richardsonExtrap_const (by decide) 1

/-- Exactness of `strangRichardsonStep` when `A` and `B` commute (`0 ≤ T`, `1 ≤ K`):
`strangRichardsonStep A B K T = exp (T • (A + B))`. -/
theorem strangRichardsonStep_of_commute {A B : X →L[ℝ] X} (hAB : Commute A B)
    {K : ℕ} (hK : 1 ≤ K) {T : ℝ} (hT : 0 ≤ T) :
    strangRichardsonStep A B K T = exp (T • (A + B)) := by
  have hstep : ∀ {h : ℝ}, 0 ≤ h →
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) h = exp (h • (A + B)) := by
    intro h hh
    rw [strangStep_ofBounded_eq_exp A B hh]
    have hcomm_exp : Commute (exp (h • B)) (exp ((h / 2) • A)) :=
      ((hAB.symm.smul_left h).smul_right (h / 2)).exp
    rw [mul_assoc, hcomm_exp.eq, ← mul_assoc, ← NormedSpace.exp_add_smul A (h / 2) (h / 2),
      add_halves, ← clm_exp_add_of_commute ((hAB.smul_left h).smul_right h), ← smul_add]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [strangRichardsonStep_def, hstep (div_nonneg hT (by positivity)),
    hstep (div_nonneg hT hKpos.le), clm_exp_nsmul, clm_exp_nsmul, smul_smul, smul_smul,
    show ((2 * K : ℕ) : ℝ) * (T / (2 * (K : ℝ))) = T by push_cast; field_simp [hKpos.ne'],
    mul_div_cancel₀ T hKpos.ne']
  exact richardsonExtrap_const (by decide) _

/-- **Fourth-Order Global Convergence of Richardson–Strang Splitting**: for bounded linear
operators `A, B : X →L[ℝ] X` on a real Banach space `X` and every horizon `T ≥ 0`, there exists
`C ≥ 0` such that for every integer `K ≥ 1`,
`‖strangRichardsonStep A B K T - NormedSpace.exp (T • (A + B))‖ ≤ C * (T / K) ^ 4`. -/
theorem norm_strangRichardsonStep_sub_exp_le (A B : X →L[ℝ] X) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ K : ℕ, 1 ≤ K →
      ‖strangRichardsonStep A B K T - exp (T • (A + B))‖ ≤ C * (T / K) ^ 4 := by
  obtain ⟨C₂, hC₂, hpow⟩ := norm_strangStep_ofBounded_pow_sub_modifiedExp_le A B hT
  let C₃ := strangCommutator A B
  let C_duh : ℝ := T ^ 2 * ‖C₃‖ ^ 2 * Real.exp (T * (2 * ‖A + B‖ + T ^ 2 * ‖C₃‖))
  have hCduh : 0 ≤ C_duh := by positivity
  refine ⟨(5 / 12 : ℝ) * (C₂ + C_duh), by positivity, fun K hK ↦ ?_⟩
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp only [strangRichardsonStep_zero_time, zero_smul, exp_zero, sub_self, norm_zero,
      zero_div, zero_pow (by decide : 4 ≠ 0), mul_zero, le_rfl]
  · have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    set h : ℝ := T / K; have hh_pos : 0 < h := div_pos hT_pos hKpos
    have hh_le : h ≤ T := div_le_self hT_pos.le (by exact_mod_cast hK)
    have h2K_mul : ((2 * K : ℕ) : ℝ) * (h / 2) = T := by
      dsimp only [h]; push_cast; field_simp [hKpos.ne']
    have hK_mul : (K : ℝ) * h = T := mul_div_cancel₀ T hKpos.ne'
    have hhalf_eq : T / (2 * (K : ℝ)) = h / 2 := by dsimp only [h]; ring
    let fStep : ℝ → ℕ → (X →L[ℝ] X) := fun s m ↦
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) s ^ m
    let exact := exp (T • (A + B)); let D₂ := strangExtrapolationCoeff A B T
    let rem : ℝ → ℕ → (X →L[ℝ] X) := fun s m ↦ fStep s m - exact - s ^ 2 • D₂
    have hexp_rem : ∀ s : ℝ, 0 ≤ s → s ≤ T → ∀ m : ℕ, (m : ℝ) * s = T →
        ‖rem s m‖ ≤ (C₂ + C_duh) * s ^ 4 := fun s hs0 hsT m hms ↦ by
      have hmod := hpow hs0 hms.le; rw [hms] at hmod
      have hε : |s ^ 2| ≤ T ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg s)]; exact pow_le_pow_left₀ hs0 hsT 2
      have hduh := norm_duhamel_exp_linear_defect_le ContinuousLinearMap.norm_id_le (A + B) C₃
        hT_pos.le hε
      rw [show (s ^ 2) ^ 2 = s ^ 4 by ring, mul_comm (s ^ 4)] at hduh
      have hduh' : ‖exp (T • strangModifiedGen A B s) - exact - s ^ 2 • D₂‖ ≤
          C_duh * s ^ 4 := by
        simpa only [strangModifiedGen_def, D₂, strangExtrapolationCoeff_def, exact, C₃, C_duh]
          using hduh
      rw [show rem s m = (fStep s m - exp (T • strangModifiedGen A B s)) +
          (exp (T • strangModifiedGen A B s) - exact - s ^ 2 • D₂) by dsimp only [rem]; abel]
      exact (norm_add_le _ _).trans ((add_le_add hmod hduh').trans_eq (by ring))
    have hrich := norm_richardsonExtrap_sub_le_pair (p := 2) (q := 4) (by decide) hh_pos
      (show fStep (h / 2) (2 * K) = exact + (h / 2) ^ 2 • D₂ + rem (h / 2) (2 * K) by
        dsimp only [rem]; abel)
      (show fStep h K = exact + h ^ 2 • D₂ + rem h K by dsimp only [rem]; abel)
      (hexp_rem (h / 2) (half_pos hh_pos).le ((half_le_self hh_pos.le).trans hh_le)
        (2 * K) h2K_mul)
      (hexp_rem h hh_pos.le hh_le K hK_mul)
    rw [show ((2 : ℝ) ^ 2 / (2 : ℝ) ^ 4 + 1) / ((2 : ℝ) ^ 2 - 1) = (5 / 12 : ℝ) by norm_num]
      at hrich
    simpa only [strangRichardsonStep_def, hhalf_eq, fStep, exact, h, mul_assoc] using hrich

end RichardsonStrang

/-! ## 5. Active Order-Cancellation and Non-Commuting `2 × 2` Matrix Witnesses -/

section Witnesses

/-- Active $O(h^2)$ elimination identity for order-2 Richardson extrapolation: on
$f(h) = x_0 + h^2 \cdot c + h^4 \cdot d$, `richardsonExtrap 2 (f (h / 2)) (f h) - x₀`
eliminates the $h^2$-term identically and equals `-(1 / 4) • (h ^ 4 • d)`. -/
theorem richardsonExtrap_two_quad_quartic {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ c d : E) (h : ℝ) :
    richardsonExtrap 2 (x₀ + (h / 2) ^ 2 • c + (h / 2) ^ 4 • d)
      (x₀ + h ^ 2 • c + h ^ 4 • d) - x₀ = -(1 / 4 : ℝ) • (h ^ 4 • d) := by
  rw [richardsonExtrap_two_eq]; module

/-- Concrete active witness on `ℝ`: for `f h = 1 + h ^ 2 + h ^ 4`, the unextrapolated error is at
least `h ^ 2` while order-2 Richardson extrapolation reduces the error to `(1 / 4) * h ^ 4`. -/
theorem exists_richardsonExtrap_two_cancellation_witness :
    ∃ f : ℝ → ℝ, (∀ h : ℝ, h ^ 2 ≤ |f h - 1|) ∧
      ∀ h : ℝ, |richardsonExtrap 2 (f (h / 2)) (f h) - 1| = (1 / 4 : ℝ) * h ^ 4 := by
  refine ⟨fun h ↦ 1 + h ^ 2 + h ^ 4, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show 1 + h ^ 2 + h ^ 4 - 1 = h ^ 2 + h ^ 4 by ring, abs_of_nonneg (by positivity)]
    linarith [pow_nonneg (sq_nonneg h) 2]
  · have hid : richardsonExtrap 2 (1 + (h / 2) ^ 2 + (h / 2) ^ 4) (1 + h ^ 2 + h ^ 4) - 1 =
        -(1 / 4 : ℝ) * h ^ 4 := by
      simpa [smul_eq_mul] using richardsonExtrap_two_quad_quartic (1 : ℝ) 1 1 h
    rw [hid, abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]

private def fin2Elem (r c : Fin 2) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) where
  toFun v i := if i = r then v c else 0
  map_add' _ _ := by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext i; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  cont := continuous_pi fun i ↦ by
    by_cases hir : i = r
    · simp only [hir, ↓reduceIte]; exact continuous_apply c
    · simp only [hir, ↓reduceIte]; exact continuous_const

private lemma fin2Elem_apply (r c : Fin 2) (v : Fin 2 → ℝ) (i : Fin 2) :
    fin2Elem r c v i = if i = r then v c else 0 := rfl

private lemma exp_smul_of_sq_zero {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {A : 𝔸} (hA : A ^ 2 = 0) (t : ℝ) : exp (t • A) = 1 + t • A := by
  have hpow : ∀ n : ℕ, A ^ (n + 2) = 0 := fun n ↦ by rw [add_comm, pow_add, hA, zero_mul]
  have htail : HasSum (fun n : ℕ ↦ (((n + 2).factorial : ℝ)⁻¹) • (t • A) ^ (n + 2))
      (exp (t • A) - (1 + t • A)) := by
    simpa [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] using
      (hasSum_nat_add_iff' 2).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  exact sub_eq_zero.mp (htail.unique (hasSum_zero.congr_fun fun n ↦ by
    rw [smul_pow, hpow n, smul_zero, smul_zero]))

private lemma exp_smul_of_sq_eq_self {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {P : 𝔸} (hP : P ^ 2 = P) (t : ℝ) :
    exp (t • P) = 1 + (Real.exp t - 1) • P := by
  have hpow : ∀ n : ℕ, P ^ (n + 1) = P := fun n ↦ by
    induction n with | zero => simp | succ k ih => rw [pow_succ, ih, ← sq, hP]
  have htail : HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℝ)⁻¹) • (t • P) ^ (n + 1))
      (exp (t • P) - 1) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • P))
  have hreal : HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℝ)⁻¹) * t ^ (n + 1)) (Real.exp t - 1) := by
    simpa [Finset.sum_range_one, Real.exp_eq_exp_ℝ] using
      (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t)
  have hPsum : HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℝ)⁻¹) • (t • P) ^ (n + 1))
      ((Real.exp t - 1) • P) :=
    (hreal.smul_const P).congr_fun fun n ↦ by rw [smul_pow, hpow n, smul_smul]
  rw [← htail.unique hPsum]; abel

/-- Non-commuting $2 \times 2$ matrix witness (`A = E₀₁, B = E₁₀` on `Fin 2 → ℝ`):
`clmCommutator A B ≠ 0`, `‖(ofBounded A).strangStep (ofBounded B) h - exp (h • (A + B))‖ ≠ 0`
for every `h > 0`, while `strangRichardsonStep A B K T` satisfies the fourth-order convergence bound
$O((T/K)^4)$. -/
theorem exists_strangRichardson_noncomm_twoByTwo_witness {T : ℝ} (hT : 0 ≤ T) :
    ∃ A B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      TauCeti.Semigroups.clmCommutator A B ≠ 0 ∧
      (∀ h : ℝ, 0 < h →
        ‖(TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) h -
          exp (h • (A + B))‖ ≠ 0) ∧
      ∃ C ≥ 0, ∀ K : ℕ, 1 ≤ K →
        ‖strangRichardsonStep A B K T - exp (T • (A + B))‖ ≤ C * (T / K) ^ 4 := by
  let A := fin2Elem 0 1; let B := fin2Elem 1 0
  have hA2 : A ^ 2 = 0 := by ext v i; fin_cases i <;> simp [sq, A, fin2Elem_apply]
  have hB2 : B ^ 2 = 0 := by ext v i; fin_cases i <;> simp [sq, B, fin2Elem_apply]
  have hJ2 : (A + B) ^ 2 = 1 := by ext v i; fin_cases i <;> simp [sq, A, B, fin2Elem_apply]
  have hJ_even : ∀ m : ℕ, (A + B) ^ (2 * m) = 1 := fun m ↦ by
    induction m with | zero => simp | succ k ih => rw [mul_add, pow_add, ih, one_mul, mul_one, hJ2]
  have hJ_odd : ∀ m : ℕ, (A + B) ^ (2 * m + 1) = A + B := fun m ↦ by
    rw [pow_succ, hJ_even m, one_mul]
  refine ⟨A, B, fun hc ↦ ?_, fun h hh heq ↦ ?_, norm_strangRichardsonStep_sub_exp_le A B hT⟩
  · have h0 := congrFun (congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L ![1, 0]) hc) 0
    simp [TauCeti.Semigroups.clmCommutator_apply, A, B, fin2Elem_apply] at h0
  · rw [norm_eq_zero, sub_eq_zero] at heq
    have hv := congrFun (congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L ![1, 0]) heq) 0
    have hlhs : ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) h ![1, 0]) 0 =
        1 + h ^ 2 / 2 := by
      have hprod : (1 + (h / 2) • A) * (1 + h • B) * (1 + (h / 2) • A) =
          1 + h • (A + B) + (h ^ 2 / 2) • (A * B + B * A) + (h ^ 3 / 4) • (A * B * A) := by
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← sq, hA2,
          smul_zero, add_zero]; module
      have hA0 : A ![1, 0] 0 = 0 := by simp [A, fin2Elem_apply]
      have hB0 : B ![1, 0] 0 = 0 := by simp [B, fin2Elem_apply]
      have hAB0 : (A * B) ![1, 0] 0 = 1 := by simp [A, B, fin2Elem_apply]
      have hBA0 : (B * A) ![1, 0] 0 = 0 := by simp [A, B, fin2Elem_apply]
      have hABA0 : (A * B * A) ![1, 0] 0 = 0 := by simp [A, B, fin2Elem_apply]
      rw [strangStep_ofBounded_eq_exp A B hh.le,
        exp_smul_of_sq_zero hA2, exp_smul_of_sq_zero hB2, hprod]
      simp only [add_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, hA0, hB0, hAB0, hBA0,
        hABA0]; ring
    let eval0 : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) ![1, 0])
    have hsum : HasSum (fun k : ℕ ↦ eval0 (((k.factorial : ℝ)⁻¹) • (h • (A + B)) ^ k))
        (exp (h • (A + B)) ![1, 0] 0) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (h • (A + B))).map eval0 eval0.continuous
    have hterm_nonneg : ∀ k : ℕ, 0 ≤ eval0 (((k.factorial : ℝ)⁻¹) • (h • (A + B)) ^ k) := by
      intro k; rw [smul_pow]
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [hJ_even m]
        have hev : eval0 (((2 * m).factorial : ℝ)⁻¹ •
            (h ^ (2 * m) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)))) =
            ((2 * m).factorial : ℝ)⁻¹ * h ^ (2 * m) := by simp [eval0, ContinuousLinearMap.one_def]
        rw [hev]; positivity
      · rw [hJ_odd m]; simp [eval0, A, B, fin2Elem_apply]
    have hge := sum_le_hasSum (Finset.range 5) (fun k _ ↦ hterm_nonneg k) hsum
    have hpart : (∑ k ∈ Finset.range 5, eval0 (((k.factorial : ℝ)⁻¹) • (h • (A + B)) ^ k)) =
        1 + h ^ 2 / 2 + h ^ 4 / 24 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, smul_pow,
        pow_zero, pow_one, hJ2, show (A + B) ^ 3 = A + B from hJ_odd 1,
        show (A + B) ^ 4 = 1 from hJ_even 2]
      simp [eval0, A, B, fin2Elem_apply, ContinuousLinearMap.one_def, Nat.factorial]; ring
    rw [← hv, hlhs] at hge; rw [hpart] at hge
    have h4pos : 0 < h ^ 4 / 24 := by positivity
    linarith

private lemma strang_upperTriangular_lower_bound {h : ℝ} (hh : 0 < h) :
    h ^ 3 / 12 < (h / 2) * (Real.exp h + 1) - (Real.exp h - 1) := by
  let ψ : ℝ → ℝ := fun x ↦ (x / 2) * (Real.exp x + 1) - (Real.exp x - 1) - x ^ 3 / 12
  let ψ' : ℝ → ℝ := fun x ↦ 1 / 2 + ((x - 1) / 2) * Real.exp x - x ^ 2 / 4
  let ψ'' : ℝ → ℝ := fun x ↦ (x / 2) * (Real.exp x - 1)
  have hψ' : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦
    ((((hasDerivAt_id' x).div_const 2).mul ((Real.hasDerivAt_exp x).add_const 1)).sub
      ((Real.hasDerivAt_exp x).sub_const 1)).sub ((hasDerivAt_pow 3 x).div_const 12) |>.congr_deriv
      (by dsimp only [ψ']; push_cast; ring)
  have hψ'' : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x := fun x ↦
    (((((hasDerivAt_id' x).sub_const 1).div_const 2).mul (Real.hasDerivAt_exp x)).const_add
      (1 / 2 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 4) |>.congr_deriv
      (by dsimp only [ψ'']; push_cast; ring)
  have hmono' : StrictMonoOn ψ' (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ ↦ (hψ'' x).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hψ'' x).deriv]
        exact mul_pos (half_pos hx) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))
  have hmono : StrictMonoOn ψ (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ ↦ (hψ' x).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx
        have h0 := hmono' (by simp : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt hx) hx
        dsimp only [ψ'] at h0; rw [(hψ' x).deriv]; dsimp only [ψ']; norm_num at h0; linarith
  have hpos := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hh.le hh
  dsimp only [ψ] at hpos; norm_num at hpos; linarith

/-- Sharp multi-step upper-triangular $2 \times 2$ matrix witness (`A = E₀₁, B = E₀₀` on
`Fin 2 → ℝ`): unextrapolated Strang splitting suffers a genuine nonzero $\Omega((T / K)^2)$ global
error for every `T > 0` and `K ≥ 1`, while `strangRichardsonStep A B K T` cancels the `(T / K)^2`
term and achieves fourth-order $O((T / K)^4)$ convergence. -/
theorem exists_strangStep_vs_richardson_upperTriangular_witness {T : ℝ} (hT : 0 < T) :
    ∃ A B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      TauCeti.Semigroups.clmCommutator A B ≠ 0 ∧
      (∀ K : ℕ, 1 ≤ K →
        ((Real.exp T - 1) / (12 * Real.exp T)) * (T / K) ^ 2 <
          ‖((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
            (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) (T / K) ^ K) -
            exp (T • (A + B))‖) ∧
      ∃ C ≥ 0, ∀ K : ℕ, 1 ≤ K →
        ‖strangRichardsonStep A B K T - exp (T • (A + B))‖ ≤ C * (T / K) ^ 4 := by
  let A := fin2Elem 0 1; let B := fin2Elem 0 0
  have hA2 : A ^ 2 = 0 := by ext v i; fin_cases i <;> simp [sq, A, fin2Elem_apply]
  have hB2 : B ^ 2 = B := by ext v i; fin_cases i <;> simp [sq, B, fin2Elem_apply]
  have hAB : A * B = 0 := by ext v i; fin_cases i <;> simp [A, B, fin2Elem_apply]
  have hBA : B * A = A := by ext v i; fin_cases i <;> simp [A, B, fin2Elem_apply]
  have hAB2 : (A + B) ^ 2 = A + B := by
    rw [sq, mul_add, add_mul, add_mul, ← sq, ← sq, hA2, hB2, hAB, hBA]; abel
  refine ⟨A, B, fun hc ↦ ?_, fun K hK ↦ ?_, norm_strangRichardsonStep_sub_exp_le A B hT.le⟩
  · have h0 := congrFun (congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L ![0, 1]) hc) 0
    simp [TauCeti.Semigroups.clmCommutator_apply, A, B, fin2Elem_apply] at h0
  · have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    set h : ℝ := T / K; have hh_pos : 0 < h := div_pos hT hKpos
    have hstep : (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) h =
        1 + (Real.exp h - 1) • B + ((h / 2) * (Real.exp h + 1)) • A := by
      rw [strangStep_ofBounded_eq_exp A B hh_pos.le,
        exp_smul_of_sq_zero hA2, exp_smul_of_sq_eq_self hB2]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hAB, hBA,
        ← sq, hA2, smul_zero, add_zero]; module
    have hpow : ∀ m : ℕ,
        ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) h) ^ m =
          1 + (Real.exp ((m : ℝ) * h) - 1) • B +
            ((h / 2) * (Real.exp h + 1) * ∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * h)) • A := by
      intro m; induction m with | zero => simp [pow_zero] | succ k ih =>
        rw [pow_succ, ih, hstep]
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hAB, hBA,
          ← sq, hA2, hB2, smul_zero, add_zero, Finset.sum_range_succ, mul_add]
        have hB_c : (Real.exp ((k : ℝ) * h) - 1) + (Real.exp h - 1) +
            (Real.exp ((k : ℝ) * h) - 1) * (Real.exp h - 1) =
            Real.exp (((k + 1 : ℕ) : ℝ) * h) - 1 := by
          rw [show ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h by push_cast; ring, Real.exp_add]; ring
        have hA_c : (h / 2) * (Real.exp h + 1) * ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * h) +
            (h / 2) * (Real.exp h + 1) +
            (Real.exp ((k : ℝ) * h) - 1) * ((h / 2) * (Real.exp h + 1)) =
            h / 2 * Real.exp h * ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * h) +
              h / 2 * ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * h) +
              (h / 2 * Real.exp h * Real.exp ((k : ℝ) * h) +
                h / 2 * Real.exp ((k : ℝ) * h)) := by ring
        calc _ = 1 + ((Real.exp ((k : ℝ) * h) - 1) + (Real.exp h - 1) +
              (Real.exp ((k : ℝ) * h) - 1) * (Real.exp h - 1)) • B +
              ((h / 2) * (Real.exp h + 1) * ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * h) +
                (h / 2) * (Real.exp h + 1) +
                (Real.exp ((k : ℝ) * h) - 1) * ((h / 2) * (Real.exp h + 1))) • A := by module
          _ = _ := by rw [hB_c, hA_c]
    have hgeom : (Real.exp h - 1) * ∑ j ∈ Finset.range K, Real.exp ((j : ℝ) * h) =
        Real.exp T - 1 := by
      have hexp_j : ∀ j : ℕ, Real.exp ((j : ℝ) * h) = (Real.exp h) ^ j := fun j ↦ by
        rw [← Real.exp_natCast_mul, mul_comm]
      simp_rw [hexp_j]; rw [mul_comm, geom_sum_mul (Real.exp h) K, ← Real.exp_natCast_mul,
        show (K : ℝ) * h = T from mul_div_cancel₀ T hKpos.ne']
    have heh_pos : 0 < Real.exp h - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hh_pos)
    have hsum_eq : ∑ j ∈ Finset.range K, Real.exp ((j : ℝ) * h) =
        (Real.exp T - 1) / (Real.exp h - 1) :=
      (eq_div_iff heh_pos.ne').2 (by rw [mul_comm, hgeom])
    let errOp := ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).strangStep
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B) h ^ K) - exp (T • (A + B))
    have hdiff : errOp =
        ((Real.exp T - 1) * (((h / 2) * (Real.exp h + 1)) / (Real.exp h - 1) - 1)) • A := by
      dsimp only [errOp]; rw [hpow K, exp_smul_of_sq_eq_self hAB2 T,
        show (K : ℝ) * h = T from mul_div_cancel₀ T hKpos.ne', hsum_eq, smul_add]; module
    have hev : (errOp ![0, 1]) 0 = (Real.exp T - 1) *
        (((h / 2) * (Real.exp h + 1) - (Real.exp h - 1)) / (Real.exp h - 1)) := by
      have hA01 : A ![0, 1] 0 = 1 := by simp [A, fin2Elem_apply]
      rw [hdiff, smul_apply, Pi.smul_apply, hA01, smul_eq_mul, mul_one,
        div_sub_one heh_pos.ne']
    have hv_norm : ‖(![0, 1] : Fin 2 → ℝ)‖ = 1 := le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by fin_cases i <;> norm_num)
      (by simpa using norm_le_pi_norm (![0, 1] : Fin 2 → ℝ) 1)
    have hnorm_ge : |(Real.exp T - 1) *
        (((h / 2) * (Real.exp h + 1) - (Real.exp h - 1)) / (Real.exp h - 1))| ≤ ‖errOp‖ := by
      rw [← hev]
      have hcoord : |(errOp ![0, 1]) 0| ≤ ‖errOp ![0, 1]‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (errOp ![0, 1]) (0 : Fin 2)
      exact hcoord.trans ((errOp.le_opNorm ![0, 1]).trans_eq (by rw [hv_norm, mul_one]))
    have heh_ub : Real.exp h - 1 ≤ h * Real.exp h := by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-h)) (Real.exp_pos h).le
      rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1; linarith
    have heh_T : Real.exp h ≤ Real.exp T :=
      Real.exp_le_exp.mpr (div_le_self hT.le (by exact_mod_cast hK))
    have hratio : h ^ 2 / (12 * Real.exp T) <
        ((h / 2) * (Real.exp h + 1) - (Real.exp h - 1)) / (Real.exp h - 1) := by
      have h1 : h ^ 3 / 12 / (h * Real.exp T) <
          ((h / 2) * (Real.exp h + 1) - (Real.exp h - 1)) / (Real.exp h - 1) := calc
        h ^ 3 / 12 / (h * Real.exp T) ≤ h ^ 3 / 12 / (h * Real.exp h) := by gcongr
        _ ≤ h ^ 3 / 12 / (Real.exp h - 1) :=
            div_le_div_of_nonneg_left (by positivity) heh_pos heh_ub
        _ < ((h / 2) * (Real.exp h + 1) - (Real.exp h - 1)) / (Real.exp h - 1) :=
            div_lt_div_of_pos_right (strang_upperTriangular_lower_bound hh_pos) heh_pos
      exact (le_of_eq (by field_simp [hh_pos.ne'])).trans_lt h1
    have hT_pos : 0 < Real.exp T - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hT)
    have hstrict : ((Real.exp T - 1) / (12 * Real.exp T)) * h ^ 2 <
        (Real.exp T - 1) *
          (((h / 2) * (Real.exp h + 1) - (Real.exp h - 1)) / (Real.exp h - 1)) :=
      (by ring : ((Real.exp T - 1) / (12 * Real.exp T)) * h ^ 2 =
        (Real.exp T - 1) * (h ^ 2 / (12 * Real.exp T))).symm ▸
        mul_lt_mul_of_pos_left hratio hT_pos
    exact hstrict.trans_le ((le_abs_self _).trans hnorm_ge)

end Witnesses

end NumericalAnalysis

end
