module

public import PaperLib.Analysis.Polynomial.RudinShapiro.Basic

/-!
# Normalized Rudin–Shapiro Circle Functions, Dyadic Spectrum, and Zero Bounds

This module develops the analytic unit-circle properties of the normalized Rudin–Shapiro pair
and the algebraic zero-counting bound for modulus level sets of real-coefficient polynomials:
1. **Normalized unit-circle functions (`Polynomial.rudinShapiroNormP`,
   `Polynomial.rudinShapiroNormQ`)**: the unit-sphere pair
   $u_k(t) = P_k(e^{it}) / \sqrt{2^{k+1}}$ and $v_k(t) = Q_k(e^{it}) / \sqrt{2^{k+1}}$, their
   coupled recurrence, continuity, $2\pi$-periodicity, closed-unit-disk membership, and dyadic
   Fourier spectrum vanishing for $u_k^i v_k^{a-i} \overline{u_k}^j \overline{v_k}^{b-j}$ at
   frequencies $\ell \cdot 2^k$ outside $[-b, a]$.
2. **Trigonometric polynomial zero-counting bound**: for real-coefficient $p \in \mathbb{C}[X]$
   with $p(0) \neq 0$ and $\deg p \ge 1$, $\{t \in [0, 2\pi) : |p(e^{it})|^2 = c\}$ and its
   quotient image in `AddCircle (2 * π)` are finite with equal cardinality at most $2 \deg p$,
   with specializations to $P_k$ and $Q_k$ ($k \ge 1$).

## Main declarations

- `Polynomial.rudinShapiroNormP`, `Polynomial.rudinShapiroNormQ`,
  `Polynomial.rudinShapiroNormP_def`, `Polynomial.rudinShapiroNormQ_def`,
  `Polynomial.rudinShapiroNormP_zero`, `Polynomial.rudinShapiroNormQ_zero`,
  `Polynomial.rudinShapiroNormP_succ`, `Polynomial.rudinShapiroNormQ_succ`,
  `Polynomial.continuous_rudinShapiroNormP`, `Polynomial.continuous_rudinShapiroNormQ`,
  `Polynomial.periodic_rudinShapiroNormP`, `Polynomial.periodic_rudinShapiroNormQ`,
  `Polynomial.norm_rudinShapiroNormP_sq_add_Q_sq`,
  `Polynomial.norm_rudinShapiroNormP_le_one`, `Polynomial.norm_rudinShapiroNormQ_le_one`,
  `Polynomial.mem_closedBall_rudinShapiroNormP`, `Polynomial.mem_closedBall_rudinShapiroNormQ`,
  `Polynomial.integral_exp_neg_mul_rudinShapiroNorm_eq_zero_of_not_mem_Icc`.
- `Polynomial.finite_zeros_norm_eval_exp_sq_sub`,
  `Polynomial.ncard_zeros_norm_eval_exp_sq_sub_le`,
  `Polynomial.toAddCircle_coe_eq_eval_exp`,
  `Polynomial.ncard_zeros_norm_toAddCircle_sq_eq_Ico`,
  `Polynomial.finite_zeros_norm_toAddCircle_sq_sub`,
  `Polynomial.ncard_zeros_norm_toAddCircle_sq_sub_le`,
  `Polynomial.finite_zeros_norm_eval_rudinShapiroP_exp_sq`,
  `Polynomial.finite_zeros_norm_eval_rudinShapiroQ_exp_sq`,
  `Polynomial.ncard_zeros_norm_eval_rudinShapiroP_exp_sq_le`,
  `Polynomial.ncard_zeros_norm_eval_rudinShapiroQ_exp_sq_le`,
  `Polynomial.ncard_zeros_norm_toAddCircle_rudinShapiroP_sq_le`,
  `Polynomial.ncard_zeros_norm_toAddCircle_rudinShapiroQ_sq_le`.

## References

* Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro
  polynomials on the unit circle*, arXiv:1802.02906 (2018) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped Polynomial Real

namespace Polynomial

/-! ### Normalized Unit-Circle Functions and Dyadic Fourier Support -/

section RudinShapiroNormalized

/-- Normalized Rudin–Shapiro unit-circle function $u_k(t) = P_k(e^{it}) / \sqrt{2^{k+1}}$. -/
def rudinShapiroNormP (k : ℕ) (t : ℝ) : ℂ :=
  (rudinShapiroP k).eval (Complex.exp (Complex.I * t)) / (√((2 : ℝ) ^ (k + 1)) : ℂ)

/-- Companion normalized unit-circle function $v_k(t) = Q_k(e^{it}) / \sqrt{2^{k+1}}$. -/
def rudinShapiroNormQ (k : ℕ) (t : ℝ) : ℂ :=
  (rudinShapiroQ k).eval (Complex.exp (Complex.I * t)) / (√((2 : ℝ) ^ (k + 1)) : ℂ)

/-- Unfolding equation for `Polynomial.rudinShapiroNormP`. -/
theorem rudinShapiroNormP_def (k : ℕ) (t : ℝ) :
    rudinShapiroNormP k t =
      (rudinShapiroP k).eval (Complex.exp (Complex.I * t)) / (√((2 : ℝ) ^ (k + 1)) : ℂ) := by rfl

/-- Unfolding equation for `Polynomial.rudinShapiroNormQ`. -/
theorem rudinShapiroNormQ_def (k : ℕ) (t : ℝ) :
    rudinShapiroNormQ k t =
      (rudinShapiroQ k).eval (Complex.exp (Complex.I * t)) / (√((2 : ℝ) ^ (k + 1)) : ℂ) := by rfl

/-- Base value $u_0(t) = 1 / \sqrt{2}$. -/
@[simp, grind =] theorem rudinShapiroNormP_zero (t : ℝ) : rudinShapiroNormP 0 t = 1 / (√2 : ℂ) := by
  simp [rudinShapiroNormP_def]

/-- Base value $v_0(t) = 1 / \sqrt{2}$. -/
@[simp, grind =] theorem rudinShapiroNormQ_zero (t : ℝ) : rudinShapiroNormQ 0 t = 1 / (√2 : ℂ) := by
  simp [rudinShapiroNormQ_def]

private lemma exp_I_mul_pow (n : ℕ) (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) ^ n = Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) := by
  rw [← Complex.exp_natCast_mul]; congr 1; ring

private lemma sqrt_two_pow_succ_succ (k : ℕ) :
    (√((2 : ℝ) ^ (k + 1 + 1)) : ℂ) = (√((2 : ℝ) ^ (k + 1)) : ℂ) * (√2 : ℂ) := by
  rw [pow_succ, Real.sqrt_mul (by positivity), Complex.ofReal_mul]

/-- Coupled recurrence $u_{k+1}(t) = (u_k(t) + e^{i 2^k t} v_k(t)) / \sqrt{2}$. -/
theorem rudinShapiroNormP_succ (k : ℕ) (t : ℝ) :
    rudinShapiroNormP (k + 1) t =
      (rudinShapiroNormP k t +
        Complex.exp (Complex.I * (2 ^ k : ℂ) * t) * rudinShapiroNormQ k t) / (√2 : ℂ) := by
  rw [rudinShapiroNormP_def, rudinShapiroNormP_def, rudinShapiroNormQ_def, rudinShapiroP_succ,
    eval_add, eval_mul, eval_pow, eval_X, exp_I_mul_pow, Nat.cast_pow, Nat.cast_ofNat,
    sqrt_two_pow_succ_succ, ← div_div, add_div, mul_div_assoc]

/-- Coupled recurrence $v_{k+1}(t) = (u_k(t) - e^{i 2^k t} v_k(t)) / \sqrt{2}$. -/
theorem rudinShapiroNormQ_succ (k : ℕ) (t : ℝ) :
    rudinShapiroNormQ (k + 1) t =
      (rudinShapiroNormP k t -
        Complex.exp (Complex.I * (2 ^ k : ℂ) * t) * rudinShapiroNormQ k t) / (√2 : ℂ) := by
  rw [rudinShapiroNormQ_def, rudinShapiroNormP_def, rudinShapiroNormQ_def, rudinShapiroQ_succ,
    eval_sub, eval_mul, eval_pow, eval_X, exp_I_mul_pow, Nat.cast_pow, Nat.cast_ofNat,
    sqrt_two_pow_succ_succ, ← div_div, sub_div, mul_div_assoc]

/-- Unit-sphere normalization $|u_k(t)|^2 + |v_k(t)|^2 = 1$. -/
theorem norm_rudinShapiroNormP_sq_add_Q_sq (k : ℕ) (t : ℝ) :
    ‖rudinShapiroNormP k t‖ ^ 2 + ‖rudinShapiroNormQ k t‖ ^ 2 = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  rw [rudinShapiroNormP_def, rudinShapiroNormQ_def, norm_div, norm_div,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, div_pow, Real.sq_sqrt hpos.le,
    ← add_div, norm_eval_rudinShapiroP_exp_sq_add_Q_sq, div_self hpos.ne']

/-- Pointwise bound $|u_k(t)| \le 1$. -/
theorem norm_rudinShapiroNormP_le_one (k : ℕ) (t : ℝ) : ‖rudinShapiroNormP k t‖ ≤ 1 := by
  nlinarith [norm_rudinShapiroNormP_sq_add_Q_sq k t, norm_nonneg (rudinShapiroNormP k t),
    sq_nonneg ‖rudinShapiroNormQ k t‖]

/-- Pointwise bound $|v_k(t)| \le 1$. -/
theorem norm_rudinShapiroNormQ_le_one (k : ℕ) (t : ℝ) : ‖rudinShapiroNormQ k t‖ ≤ 1 := by
  nlinarith [norm_rudinShapiroNormP_sq_add_Q_sq k t, norm_nonneg (rudinShapiroNormQ k t),
    sq_nonneg ‖rudinShapiroNormP k t‖]

/-- Every value $u_k(t)$ lies in the closed unit disk $\overline{D} = \overline{B}(0, 1)$. -/
theorem mem_closedBall_rudinShapiroNormP (k : ℕ) (t : ℝ) :
    rudinShapiroNormP k t ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_rudinShapiroNormP_le_one k t

/-- Every value $v_k(t)$ lies in the closed unit disk $\overline{D} = \overline{B}(0, 1)$. -/
theorem mem_closedBall_rudinShapiroNormQ (k : ℕ) (t : ℝ) :
    rudinShapiroNormQ k t ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_rudinShapiroNormQ_le_one k t

/-- Continuity of `Polynomial.rudinShapiroNormP k`. -/
theorem continuous_rudinShapiroNormP (k : ℕ) : Continuous (rudinShapiroNormP k) := by
  rw [_root_.funext (rudinShapiroNormP_def k)]
  fun_prop

/-- Continuity of `Polynomial.rudinShapiroNormQ k`. -/
theorem continuous_rudinShapiroNormQ (k : ℕ) : Continuous (rudinShapiroNormQ k) := by
  rw [_root_.funext (rudinShapiroNormQ_def k)]
  fun_prop

private lemma exp_I_mul_add_two_pi (t : ℝ) :
    Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add,
    show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

/-- $2\pi$-periodicity of `Polynomial.rudinShapiroNormP k`. -/
theorem periodic_rudinShapiroNormP (k : ℕ) :
    Function.Periodic (rudinShapiroNormP k) (2 * Real.pi) := fun t ↦ by
  simp only [rudinShapiroNormP_def, exp_I_mul_add_two_pi]

/-- $2\pi$-periodicity of `Polynomial.rudinShapiroNormQ k`. -/
theorem periodic_rudinShapiroNormQ (k : ℕ) :
    Function.Periodic (rudinShapiroNormQ k) (2 * Real.pi) := fun t ↦ by
  simp only [rudinShapiroNormQ_def, exp_I_mul_add_two_pi]

private def HasFourierSupportIn (L U : ℤ) (f : ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ t : ℝ,
    f t = ∑ m ∈ Finset.Icc L U, c m * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))

private lemma hasFourierSupportIn_one : HasFourierSupportIn 0 0 (fun _ ↦ (1 : ℂ)) :=
  ⟨fun _ ↦ 1, fun _ ↦ by simp⟩

private lemma hasFourierSupportIn_exp (M : ℤ) :
    HasFourierSupportIn M M (fun t ↦ Complex.exp (Complex.I * (M : ℂ) * (t : ℂ))) :=
  ⟨fun _ ↦ 1, fun _ ↦ by simp⟩

private lemma hasFourierSupportIn_mul {L₁ U₁ L₂ U₂ : ℤ} {f g : ℝ → ℂ}
    (hf : HasFourierSupportIn L₁ U₁ f) (hg : HasFourierSupportIn L₂ U₂ g) :
    HasFourierSupportIn (L₁ + L₂) (U₁ + U₂) (fun t ↦ f t * g t) := by
  obtain ⟨c₁, hc₁⟩ := hf; obtain ⟨c₂, hc₂⟩ := hg
  refine ⟨fun m ↦ ∑ p ∈ (Finset.Icc L₁ U₁ ×ˢ Finset.Icc L₂ U₂).filter (fun p ↦ p.1 + p.2 = m),
      c₁ p.1 * c₂ p.2, fun t ↦ ?_⟩
  dsimp only
  rw [hc₁ t, hc₂ t, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ p ∈ Finset.Icc L₁ U₁ ×ˢ Finset.Icc L₂ U₂,
      p.1 + p.2 ∈ Finset.Icc (L₁ + L₂) (U₁ + U₂) := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Finset.mem_Icc.mpr ⟨add_le_add (Finset.mem_Icc.mp hp1).1 (Finset.mem_Icc.mp hp2).1,
      add_le_add (Finset.mem_Icc.mp hp1).2 (Finset.mem_Icc.mp hp2).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hexp : Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (p.2 : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add, ← (Finset.mem_filter.mp hp).2]; congr 1; push_cast; ring
  rw [← hexp]; ring

private lemma hasFourierSupportIn_pow {L U : ℤ} {f : ℝ → ℂ} (hf : HasFourierSupportIn L U f)
    (n : ℕ) : HasFourierSupportIn ((n : ℤ) * L) ((n : ℤ) * U) (fun t ↦ (f t) ^ n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using hasFourierSupportIn_one
  | succ n ih =>
    rw [show (fun t : ℝ ↦ (f t) ^ (n + 1)) = fun t ↦ (f t) ^ n * f t from
        _root_.funext fun t ↦ pow_succ (f t) n,
      show ((n + 1 : ℕ) : ℤ) * L = (n : ℤ) * L + L by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) * U = (n : ℤ) * U + U by push_cast; ring]
    exact hasFourierSupportIn_mul ih hf

private lemma hasFourierSupportIn_poly_eval_div {p : ℂ[X]} {d : ℕ} (hdeg : p.natDegree ≤ d)
    (s : ℂ) :
    HasFourierSupportIn 0 (d : ℤ) (fun t : ℝ ↦ p.eval (Complex.exp (Complex.I * t)) / s) := by
  refine ⟨fun m ↦ if 0 ≤ m then p.coeff m.toNat / s else 0, fun t ↦ ?_⟩
  dsimp only
  have hsub : p.support ⊆ Finset.range (d + 1) := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp m hm).trans hdeg))
  rw [eval_eq_sum, sum_eq_of_subset _ (fun _ ↦ by simp) hsub, Finset.sum_div]
  refine Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ))
    (fun n hn ↦ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg n, by have := Finset.mem_range.mp hn; omega⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun m hm ↦ ⟨m.toNat, Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hm with ⟨_, _⟩; omega),
      Int.toNat_of_nonneg (Finset.mem_Icc.mp hm).1⟩)
    (fun n _ ↦ by rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast, exp_I_mul_pow,
      Int.cast_natCast, div_mul_eq_mul_div])

private lemma hasFourierSupportIn_conj {L U : ℤ} {f : ℝ → ℂ} (hf : HasFourierSupportIn L U f) :
    HasFourierSupportIn (-U) (-L) (fun t ↦ starRingEnd ℂ (f t)) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun m ↦ starRingEnd ℂ (c (-m)), fun t ↦ ?_⟩
  dsimp only; rw [hc t, map_sum]
  refine Finset.sum_nbij (fun m : ℤ ↦ -m)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨neg_le_neg (Finset.mem_Icc.mp hm).2,
      neg_le_neg (Finset.mem_Icc.mp hm).1⟩)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun m hm ↦ ⟨-m, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).2; omega,
      by have := (Finset.mem_Icc.mp hm).1; omega⟩, neg_neg m⟩)
    (fun m _ ↦ by rw [neg_neg, map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
      map_intCast, Complex.conj_ofReal]; congr 2; push_cast; ring)

private lemma integral_eq_zero_of_hasFourierSupportIn {L U : ℤ} {f : ℝ → ℂ}
    (hf : HasFourierSupportIn L U f) (hzero : U < 0 ∨ 0 < L) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), f t = 0 := by
  obtain ⟨c, hc⟩ := hf
  rw [_root_.funext hc, intervalIntegral.integral_finsetSum
    (fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by rcases Finset.mem_Icc.mp hm with ⟨_, _⟩; omega
  have hmc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm0)
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (a := 0) (b := 2 * Real.pi) hmc,
    show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self,
    zero_div, mul_zero]

/-- **Dyadic Fourier spectrum vanishing lemma**: for all $a, b, k \in \mathbb{N}$, $i \le a$,
$j \le b$, and $\ell \in \mathbb{Z}$ outside $[-b, a]$, the $\ell \cdot 2^k$-th Fourier integral
of $u_k^i v_k^{a-i} \overline{u_k}^j \overline{v_k}^{b-j}$ vanishes. -/
theorem integral_exp_neg_mul_rudinShapiroNorm_eq_zero_of_not_mem_Icc
    {a b k i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) {ℓ : ℤ}
    (hℓ : ℓ < -(b : ℤ) ∨ (a : ℤ) < ℓ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ k : ℂ)) * (t : ℂ)) *
        (rudinShapiroNormP k t) ^ i * (rudinShapiroNormQ k t) ^ (a - i) *
        (starRingEnd ℂ (rudinShapiroNormP k t)) ^ j *
        (starRingEnd ℂ (rudinShapiroNormQ k t)) ^ (b - j) = 0 := by
  have hP : HasFourierSupportIn 0 ((2 ^ k - 1 : ℕ) : ℤ) (rudinShapiroNormP k) := by
    rw [_root_.funext (rudinShapiroNormP_def k)]
    exact hasFourierSupportIn_poly_eval_div (natDegree_rudinShapiroP k).le _
  have hQ : HasFourierSupportIn 0 ((2 ^ k - 1 : ℕ) : ℤ) (rudinShapiroNormQ k) := by
    rw [_root_.funext (rudinShapiroNormQ_def k)]
    exact hasFourierSupportIn_poly_eval_div (natDegree_rudinShapiroQ k).le _
  have hcP : HasFourierSupportIn (-((2 ^ k - 1 : ℕ) : ℤ)) 0
      (fun t ↦ starRingEnd ℂ (rudinShapiroNormP k t)) := by
    simpa only [neg_zero] using hasFourierSupportIn_conj hP
  have hcQ : HasFourierSupportIn (-((2 ^ k - 1 : ℕ) : ℤ)) 0
      (fun t ↦ starRingEnd ℂ (rudinShapiroNormQ k t)) := by
    simpa only [neg_zero] using hasFourierSupportIn_conj hQ
  have hexp : HasFourierSupportIn (-(ℓ * (2 ^ k : ℤ))) (-(ℓ * (2 ^ k : ℤ)))
      (fun t : ℝ ↦ Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ k : ℂ)) * (t : ℂ))) := by
    rw [show (fun t : ℝ ↦ Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ k : ℂ)) * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp (Complex.I * ((-(ℓ * (2 ^ k : ℤ)) : ℤ) : ℂ) * (t : ℂ)) from
      _root_.funext fun t ↦ by congr 1; push_cast; ring]
    exact hasFourierSupportIn_exp _
  refine integral_eq_zero_of_hasFourierSupportIn (hasFourierSupportIn_mul
    (hasFourierSupportIn_mul (hasFourierSupportIn_mul
      (hasFourierSupportIn_mul hexp (hasFourierSupportIn_pow hP i))
      (hasFourierSupportIn_pow hQ (a - i)))
      (hasFourierSupportIn_pow hcP j)) (hasFourierSupportIn_pow hcQ (b - j))) ?_
  have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast (Nat.one_le_two_pow (n := k))
  have hd : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow (n := k)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hia : (i : ℤ) + ((a - i : ℕ) : ℤ) = (a : ℤ) := by omega
  have hjb : (j : ℤ) + ((b - j : ℕ) : ℤ) = (b : ℤ) := by omega
  rw [hd]
  rcases hℓ with hlt | hgt
  · right
    have : (j : ℤ) * -((2 : ℤ) ^ k - 1) + ((b - j : ℕ) : ℤ) * -((2 : ℤ) ^ k - 1) =
        (b : ℤ) * -((2 : ℤ) ^ k - 1) := by rw [← add_mul, hjb]
    nlinarith
  · left
    have : (i : ℤ) * ((2 : ℤ) ^ k - 1) + ((a - i : ℕ) : ℤ) * ((2 : ℤ) ^ k - 1) =
        (a : ℤ) * ((2 : ℤ) ^ k - 1) := by rw [← add_mul, hia]
    nlinarith

end RudinShapiroNormalized

/-! ### Trigonometric Polynomial Zero-Counting Bound -/

section TrigPolyZeroBound

private lemma conj_eval_of_im_coeff_eq_zero {p : ℂ[X]} (hp : ∀ m, (p.coeff m).im = 0) (z : ℂ) :
    starRingEnd ℂ (p.eval z) = p.eval (starRingEnd ℂ z) := by
  rw [eval_eq_sum, sum_def, map_sum, eval_eq_sum, sum_def]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [map_mul, map_pow, Complex.conj_eq_iff_im.mpr (hp m)]

private lemma inv_eq_conj_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = starRingEnd ℂ z :=
  inv_eq_of_mul_eq_one_right <| by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma injOn_exp_I_mul_Ico :
    Set.InjOn (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  intro t₁ ht₁ t₂ ht₂ h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him : t₁ = t₂ + (n : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc] using congrArg Complex.im hn
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hlt1 : n < 1 := by
    exact_mod_cast (by nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2] : (n : ℝ) < 1)
  have hgt1 : -1 < n := by
    exact_mod_cast (by nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2] : (-1 : ℝ) < n)
  have hn0 : n = 0 := by omega
  simpa [hn0] using him

private lemma norm_eval_exp_sq_sub_poly_properties {p : ℂ[X]}
    (hp_real : ∀ m, (p.coeff m).im = 0) (hp0 : p.coeff 0 ≠ 0) (hdeg : 1 ≤ p.natDegree) (c : ℝ) :
    let g : ℂ[X] := p * p.reverse - C (c : ℂ) * X ^ p.natDegree
    g ≠ 0 ∧ g.natDegree ≤ 2 * p.natDegree ∧
      ∀ t : ℝ, ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 = c →
        Complex.exp (Complex.I * t) ∈ g.roots.toFinset := by
  intro g
  have hp_ne : p ≠ 0 := fun h ↦ hp0 (by simp [h])
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have hcoeff0 : g.coeff 0 = 0 := by simp [h0]
    rw [coeff_sub, mul_coeff_zero, coeff_zero_reverse, coeff_C_mul_X_pow,
      ite_eq_right (by omega : (0 : ℕ) ≠ p.natDegree), sub_zero] at hcoeff0
    exact mul_ne_zero hp0 (leadingCoeff_ne_zero.mpr hp_ne) hcoeff0
  have hg_deg : g.natDegree ≤ 2 * p.natDegree := (natDegree_sub_le _ _).trans <| max_le
    (natDegree_mul_le.trans (by have := p.reverse_natDegree_le; omega))
    (natDegree_mul_le.trans (by simp only [natDegree_C, natDegree_X_pow, zero_add]; omega))
  refine ⟨hg_ne, hg_deg, fun t ht ↦ ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot]
  set z : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hz_norm : ‖z‖ = 1 := by dsimp only [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hrev : p.reverse.eval z = z ^ p.natDegree * starRingEnd ℂ (p.eval z) := by
    rw [eval_reverse_eq_pow_mul_eval_inv (Complex.exp_ne_zero _),
      inv_eq_conj_of_norm_eq_one hz_norm, ← conj_eval_of_im_coeff_eq_zero hp_real]
  have hmul_conj : p.eval z * starRingEnd ℂ (p.eval z) = (c : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
  calc
    g.eval z = p.eval z * (z ^ p.natDegree * starRingEnd ℂ (p.eval z)) -
        (c : ℂ) * z ^ p.natDegree := by simp [g, hrev]
    _ = (p.eval z * starRingEnd ℂ (p.eval z) - (c : ℂ)) * z ^ p.natDegree := by ring
    _ = 0 := by rw [hmul_conj, sub_self, zero_mul]

/-- Finiteness of $\{t \in [0, 2\pi) : |p(e^{it})|^2 = c\}$ for real-coefficient $p$ with
$p(0) \neq 0$ and $\deg p \ge 1$. -/
theorem finite_zeros_norm_eval_exp_sq_sub {p : ℂ[X]} (hp_real : ∀ m, (p.coeff m).im = 0)
    (hp0 : p.coeff 0 ≠ 0) (hdeg : 1 ≤ p.natDegree) (c : ℝ) :
    {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 = c}.Finite := by
  obtain ⟨_, _, hmem⟩ := norm_eval_exp_sq_sub_poly_properties hp_real hp0 hdeg c
  let g : ℂ[X] := p * p.reverse - C (c : ℂ) * X ^ p.natDegree
  have hsub : (fun t : ℝ ↦ Complex.exp (Complex.I * t)) ''
      {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 = c} ⊆
      (g.roots.toFinset : Set ℂ) := by
    rintro _ ⟨t, ⟨_, ht⟩, rfl⟩; exact Finset.mem_coe.mpr (hmem t ht)
  exact Set.Finite.of_finite_image ((Finset.finite_toSet g.roots.toFinset).subset hsub)
    (injOn_exp_I_mul_Ico.mono fun _ ht ↦ ht.1)

/-- Zero-counting bound $\#\{t \in [0, 2\pi) : |p(e^{it})|^2 = c\} \le 2 \deg p$ for
real-coefficient $p \in \mathbb{C}[X]$ with $p(0) \neq 0$ and $\deg p \ge 1$. -/
theorem ncard_zeros_norm_eval_exp_sq_sub_le {p : ℂ[X]} (hp_real : ∀ m, (p.coeff m).im = 0)
    (hp0 : p.coeff 0 ≠ 0) (hdeg : 1 ≤ p.natDegree) (c : ℝ) :
    {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 = c}.ncard ≤
      2 * p.natDegree := by
  obtain ⟨_, hg_deg, hmem⟩ := norm_eval_exp_sq_sub_poly_properties hp_real hp0 hdeg c
  let g : ℂ[X] := p * p.reverse - C (c : ℂ) * X ^ p.natDegree
  let Z : Set ℝ :=
    {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 = c}
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
  have hsub : f '' Z ⊆ (g.roots.toFinset : Set ℂ) := by
    rintro _ ⟨t, ⟨_, ht⟩, rfl⟩; exact Finset.mem_coe.mpr (hmem t ht)
  have hinj : Set.InjOn f Z := injOn_exp_I_mul_Ico.mono fun _ ht ↦ ht.1
  calc
    Z.ncard = (f '' Z).ncard := hinj.ncard_image.symm
    _ ≤ (g.roots.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = g.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
    _ ≤ g.natDegree := card_roots' g
    _ ≤ 2 * p.natDegree := hg_deg

/-- Evaluating `Polynomial.toAddCircle p` at the quotient image of $t \in \mathbb{R}$ agrees with
$p(e^{it})$. -/
theorem toAddCircle_coe_eq_eval_exp (p : ℂ[X]) (t : ℝ) :
    p.toAddCircle (t : AddCircle (2 * Real.pi)) = p.eval (Complex.exp (Complex.I * (t : ℂ))) := by
  rw [as_sum_range p, map_sum, eval_finsetSum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [toAddCircle_monomial_eq_smul_fourier, eval_monomial, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  rw [AddCircle.fourier_coe_apply, exp_I_mul_pow, Int.cast_natCast, Complex.ofReal_mul,
      Complex.ofReal_ofNat,
    show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) =
      (2 * (Real.pi : ℂ)) * (Complex.I * (n : ℂ) * (t : ℂ)) by ring,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]

private lemma image_coe_zeros_Ico_eq_toAddCircle (p : ℂ[X]) (c : ℝ) :
    (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) ''
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 = c} =
      {x : AddCircle (2 * Real.pi) | ‖p.toAddCircle x‖ ^ 2 = c} := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨t, ⟨_, ht⟩, htx⟩ ↦ by rwa [← htx, toAddCircle_coe_eq_eval_exp], fun hx ↦ ?_⟩
  let y := AddCircle.equivIco (2 * Real.pi) (0 : ℝ) x
  have hy_coe : ((y : ℝ) : AddCircle (2 * Real.pi)) = x :=
    AddCircle.coe_equivIco (p := 2 * Real.pi) (a := (0 : ℝ))
  exact ⟨(y : ℝ), ⟨by simpa only [zero_add] using y.property,
    by rwa [← toAddCircle_coe_eq_eval_exp, hy_coe]⟩, hy_coe⟩

private lemma injOn_coe_addCircle_Ico :
    Set.InjOn (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  intro t₁ ht₁ t₂ ht₂ h; dsimp only at h
  have h1 := AddCircle.equivIco_coe_eq (p := 2 * Real.pi) (a := (0 : ℝ))
    (by simpa only [zero_add] using ht₁)
  have h2 := AddCircle.equivIco_coe_eq (p := 2 * Real.pi) (a := (0 : ℝ))
    (by simpa only [zero_add] using ht₂)
  exact congrArg Subtype.val (h1.symm.trans (h ▸ h2))

/-- Level-set zero count on `AddCircle (2 * π)` agrees with that on `[0, 2 * π)`. -/
theorem ncard_zeros_norm_toAddCircle_sq_eq_Ico (p : ℂ[X]) (c : ℝ) :
    {x : AddCircle (2 * Real.pi) | ‖p.toAddCircle x‖ ^ 2 = c}.ncard =
      {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 = c}.ncard := by
  rw [← image_coe_zeros_Ico_eq_toAddCircle p c]
  have hinj : Set.InjOn (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi)))
      {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 = c} :=
    injOn_coe_addCircle_Ico.mono fun _ ht ↦ ht.1
  exact hinj.ncard_image

/-- Finiteness of $\{x \in \mathbb{R} / 2\pi\mathbb{Z} : |p(e^{ix})|^2 = c\}$ for real-coefficient
$p \in \mathbb{C}[X]$ with $p(0) \neq 0$ and $\deg p \ge 1$. -/
theorem finite_zeros_norm_toAddCircle_sq_sub {p : ℂ[X]} (hp_real : ∀ m, (p.coeff m).im = 0)
    (hp0 : p.coeff 0 ≠ 0) (hdeg : 1 ≤ p.natDegree) (c : ℝ) :
    {x : AddCircle (2 * Real.pi) | ‖p.toAddCircle x‖ ^ 2 = c}.Finite := by
  rw [← image_coe_zeros_Ico_eq_toAddCircle p c]
  exact (finite_zeros_norm_eval_exp_sq_sub hp_real hp0 hdeg c).image _

/-- Zero-counting bound $\#\{x \in \mathbb{R} / 2\pi\mathbb{Z} : |p(e^{ix})|^2 = c\} \le 2 \deg p$
for real-coefficient $p \in \mathbb{C}[X]$ with $p(0) \neq 0$ and $\deg p \ge 1$. -/
theorem ncard_zeros_norm_toAddCircle_sq_sub_le {p : ℂ[X]} (hp_real : ∀ m, (p.coeff m).im = 0)
    (hp0 : p.coeff 0 ≠ 0) (hdeg : 1 ≤ p.natDegree) (c : ℝ) :
    {x : AddCircle (2 * Real.pi) | ‖p.toAddCircle x‖ ^ 2 = c}.ncard ≤ 2 * p.natDegree :=
  (ncard_zeros_norm_toAddCircle_sq_eq_Ico p c).trans_le
    (ncard_zeros_norm_eval_exp_sq_sub_le hp_real hp0 hdeg c)

/-- For $k \ge 1$, $\{t \in [0, 2\pi) : |P_k(e^{it})|^2 = c\}$ is finite. -/
theorem finite_zeros_norm_eval_rudinShapiroP_exp_sq {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      ‖(rudinShapiroP k).eval (Complex.exp (Complex.I * t))‖ ^ 2 = c}.Finite := by
  have h2k : 2 ≤ 2 ^ k := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) hk
  exact finite_zeros_norm_eval_exp_sq_sub (im_coeff_rudinShapiroP k)
    (by simp : (rudinShapiroP k).coeff 0 ≠ 0) (by rw [natDegree_rudinShapiroP]; omega) c

/-- For $k \ge 1$, $\{t \in [0, 2\pi) : |Q_k(e^{it})|^2 = c\}$ is finite. -/
theorem finite_zeros_norm_eval_rudinShapiroQ_exp_sq {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      ‖(rudinShapiroQ k).eval (Complex.exp (Complex.I * t))‖ ^ 2 = c}.Finite := by
  have h2k : 2 ≤ 2 ^ k := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) hk
  exact finite_zeros_norm_eval_exp_sq_sub (im_coeff_rudinShapiroQ k)
    (by simp : (rudinShapiroQ k).coeff 0 ≠ 0) (by rw [natDegree_rudinShapiroQ]; omega) c

/-- For $k \ge 1$, $|P_k(e^{it})|^2 = c$ has at most $2^{k+1} - 2$ solutions in $[0, 2\pi)$. -/
theorem ncard_zeros_norm_eval_rudinShapiroP_exp_sq_le {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        ‖(rudinShapiroP k).eval (Complex.exp (Complex.I * t))‖ ^ 2 = c}.ncard ≤
      2 ^ (k + 1) - 2 := by
  have h2k : 2 ≤ 2 ^ k := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) hk
  have hle := ncard_zeros_norm_eval_exp_sq_sub_le (im_coeff_rudinShapiroP k)
    (by simp : (rudinShapiroP k).coeff 0 ≠ 0) (by rw [natDegree_rudinShapiroP]; omega) c
  rwa [natDegree_rudinShapiroP, show 2 * (2 ^ k - 1) = 2 ^ (k + 1) - 2 by rw [pow_succ']; omega]
    at hle

/-- For $k \ge 1$, $|Q_k(e^{it})|^2 = c$ has at most $2^{k+1} - 2$ solutions in $[0, 2\pi)$. -/
theorem ncard_zeros_norm_eval_rudinShapiroQ_exp_sq_le {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        ‖(rudinShapiroQ k).eval (Complex.exp (Complex.I * t))‖ ^ 2 = c}.ncard ≤
      2 ^ (k + 1) - 2 := by
  have h2k : 2 ≤ 2 ^ k := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) hk
  have hle := ncard_zeros_norm_eval_exp_sq_sub_le (im_coeff_rudinShapiroQ k)
    (by simp : (rudinShapiroQ k).coeff 0 ≠ 0) (by rw [natDegree_rudinShapiroQ]; omega) c
  rwa [natDegree_rudinShapiroQ, show 2 * (2 ^ k - 1) = 2 ^ (k + 1) - 2 by rw [pow_succ']; omega]
    at hle

/-- For $k \ge 1$, $|P_k(e^{ix})|^2 = c$ has at most $2^{k+1} - 2$ solutions in
$\mathbb{R} / 2\pi\mathbb{Z}$. -/
theorem ncard_zeros_norm_toAddCircle_rudinShapiroP_sq_le {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    {x : AddCircle (2 * Real.pi) | ‖(rudinShapiroP k).toAddCircle x‖ ^ 2 = c}.ncard ≤
      2 ^ (k + 1) - 2 :=
  (ncard_zeros_norm_toAddCircle_sq_eq_Ico (rudinShapiroP k) c).trans_le
    (ncard_zeros_norm_eval_rudinShapiroP_exp_sq_le hk c)

/-- For $k \ge 1$, $|Q_k(e^{ix})|^2 = c$ has at most $2^{k+1} - 2$ solutions in
$\mathbb{R} / 2\pi\mathbb{Z}$. -/
theorem ncard_zeros_norm_toAddCircle_rudinShapiroQ_sq_le {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    {x : AddCircle (2 * Real.pi) | ‖(rudinShapiroQ k).toAddCircle x‖ ^ 2 = c}.ncard ≤
      2 ^ (k + 1) - 2 :=
  (ncard_zeros_norm_toAddCircle_sq_eq_Ico (rudinShapiroQ k) c).trans_le
    (ncard_zeros_norm_eval_rudinShapiroQ_exp_sq_le hk c)

end TrigPolyZeroBound

end Polynomial
