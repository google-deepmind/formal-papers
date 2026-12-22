module

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars

/-!
# Truncated Degenerate Exponential and Stirling Numbers of the Second Kind

This module formalizes the $r$-truncated degenerate exponential formal power series
$\mathrm{exp}_{r,\lambda}(X) = \sum_{k=0}^{r} (1)_{k,\lambda} \frac{X^k}{k!}$, the associated
$r$-truncated degenerate Stirling numbers of the second kind $S_{r,\lambda}(n, k)$ defined via
$$\sum_{n=0}^{\infty} S_{r,\lambda}(n, k) \frac{X^n}{n!}
  = \frac{1}{k!}\bigl(\mathrm{exp}_{\lambda}(X) - \mathrm{exp}_{r,\lambda}(X)\bigr)^k,$$
their polynomial truncations over $\mathbb{R}$, and analytic power series expansions on balls.
All results are proved under standard Lean axioms.

## References

* Taekyun Kim, Dae san Kim, Si-Hyeon Lee, Seong-Ho Park, Lee-Chae jang, *Some results on
  r-truncated degenerate Poisson Random Variables*, arXiv:2104.13522 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace PowerSeries

section TruncatedDegenerate

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $r$-truncated degenerate exponential formal power series
$\sum_{k=0}^{r} (1)_{k,\lambda} \frac{X^k}{k!}$. -/
@[expose]
def truncatedDegExp (lam : R) (r : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦
    if k ≤ r then (k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 k else 0

/-- Defining formula for `PowerSeries.truncatedDegExp`. -/
theorem truncatedDegExp_def (lam : R) (r : ℕ) :
    truncatedDegExp lam r =
      PowerSeries.mk fun k ↦
        if k ≤ r then (k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 k else 0 :=
  rfl

/-- The $k$-th coefficient of `PowerSeries.truncatedDegExp lam r`. -/
@[simp, grind =]
theorem coeff_truncatedDegExp (lam : R) (r k : ℕ) :
    coeff k (truncatedDegExp lam r) =
      if k ≤ r then (k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 k else 0 := by
  rw [truncatedDegExp_def, coeff_mk]

/-- The $0$-truncated degenerate exponential series equals $1$. -/
@[simp]
theorem truncatedDegExp_zero (lam : R) : truncatedDegExp lam 0 = 1 := by
  ext k
  cases k <;> simp [coeff_one]

/-- Mapping coefficients along a ring homomorphism commutes with `PowerSeries.truncatedDegExp`. -/
@[simp]
theorem map_truncatedDegExp {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (r : ℕ) :
    map f (truncatedDegExp lam r) = truncatedDegExp (f lam) r := by
  ext k
  simp only [coeff_map, coeff_truncatedDegExp]
  split_ifs with hk
  · have hq : f (algebraMap ℚ R (k.factorial : ℚ)⁻¹) = algebraMap ℚ S (k.factorial : ℚ)⁻¹ :=
      RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hq,
      RingHom.map_degenerateDescFactorial, map_one]
  · simp

/-- The exponential generating series $\frac{1}{k!} (\exp_\lambda(X) - \exp_{r,\lambda}(X))^k$
for the $r$-truncated degenerate Stirling numbers of the second kind. -/
@[expose]
noncomputable def truncatedDegStirlingSecondSeries (lam : R) (r k : ℕ) : R⟦X⟧ :=
  (k.factorial : ℚ)⁻¹ • (degExp lam 1 - truncatedDegExp lam r) ^ k

/-- Defining formula for `PowerSeries.truncatedDegStirlingSecondSeries`. -/
theorem truncatedDegStirlingSecondSeries_def (lam : R) (r k : ℕ) :
    truncatedDegStirlingSecondSeries lam r k =
      (k.factorial : ℚ)⁻¹ • (degExp lam 1 - truncatedDegExp lam r) ^ k :=
  rfl

/-- At $k = 0$, the generating series of $r$-truncated degenerate Stirling numbers of the second
kind equals $1$. -/
@[simp]
theorem truncatedDegStirlingSecondSeries_zero (lam : R) (r : ℕ) :
    truncatedDegStirlingSecondSeries lam r 0 = 1 := by
  simp [truncatedDegStirlingSecondSeries_def]

/-- Mapping coefficients along a ring homomorphism commutes with
`PowerSeries.truncatedDegStirlingSecondSeries`. -/
@[simp]
theorem map_truncatedDegStirlingSecondSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (r k : ℕ) :
    map f (truncatedDegStirlingSecondSeries lam r k) =
      truncatedDegStirlingSecondSeries (f lam) r k := by
  have hq : (map f) (algebraMap ℚ R⟦X⟧ (k.factorial : ℚ)⁻¹) =
      algebraMap ℚ S⟦X⟧ (k.factorial : ℚ)⁻¹ :=
    RingHom.congr_fun
      (Subsingleton.elim ((map f).comp (algebraMap ℚ R⟦X⟧)) (algebraMap ℚ S⟦X⟧)) _
  rw [truncatedDegStirlingSecondSeries_def, truncatedDegStirlingSecondSeries_def,
    Algebra.smul_def, Algebra.smul_def, map_mul, hq, map_pow, map_sub,
    map_degExp, map_truncatedDegExp, map_one]

/-- At $\lambda = 0$ and $r = 0$, `PowerSeries.truncatedDegStirlingSecondSeries` reduces to the
classical Stirling number of the second kind generating series `PowerSeries.stirlingSecondPow`. -/
@[simp]
theorem truncatedDegStirlingSecondSeries_zero_left (k : ℕ) :
    truncatedDegStirlingSecondSeries (0 : R) 0 k = stirlingSecondPow R k := by
  have hk : ((k.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [truncatedDegStirlingSecondSeries_def, degExp_zero_left, rescale_one, RingHom.id_apply,
    truncatedDegExp_zero, exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hk]

end TruncatedDegenerate

end PowerSeries

section TruncatedDegenerateStirling

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $r$-truncated degenerate Stirling number of the second kind $S_{r,\lambda}(n, k)$,
defined as $n!$ times the coefficient of $X^n$ in
$\frac{1}{k!}(\exp_\lambda(X) - \exp_{r,\lambda}(X))^k$. -/
@[expose]
noncomputable def truncatedDegStirlingSecond (lam : R) (r n k : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (PowerSeries.truncatedDegStirlingSecondSeries lam r k)

/-- Defining formula for `truncatedDegStirlingSecond`. -/
theorem truncatedDegStirlingSecond_def (lam : R) (r n k : ℕ) :
    truncatedDegStirlingSecond lam r n k =
      (n.factorial : R) *
        PowerSeries.coeff n (PowerSeries.truncatedDegStirlingSecondSeries lam r k) :=
  rfl

/-- At $r = 0$, `truncatedDegStirlingSecond` reduces to `degenerateStirlingSecond`. -/
@[simp, grind =]
theorem truncatedDegStirlingSecond_zero_eq (lam : R) (n k : ℕ) :
    truncatedDegStirlingSecond lam 0 n k = degenerateStirlingSecond lam n k := by
  have hk : ((k.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : ((n.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [truncatedDegStirlingSecond_def, PowerSeries.truncatedDegStirlingSecondSeries_def,
    PowerSeries.truncatedDegExp_zero, PowerSeries.degExp_one_sub_one_pow,
    Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hk,
    PowerSeries.coeff_degStirlingSecondPow, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
    ← map_mul, one_div, mul_inv_cancel₀ hn, map_one, one_mul]

/-- The $n$-th coefficient of `PowerSeries.truncatedDegStirlingSecondSeries lam r k` equals
$(n!)^{-1} \cdot S_{r,\lambda}(n, k)$. -/
theorem PowerSeries.coeff_truncatedDegStirlingSecondSeries (lam : R) (r k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.truncatedDegStirlingSecondSeries lam r k) =
      (n.factorial : ℚ)⁻¹ • truncatedDegStirlingSecond lam r n k := by
  have hn : ((n.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [truncatedDegStirlingSecond_def, Algebra.smul_def, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

/-- Power series expansion of `PowerSeries.truncatedDegStirlingSecondSeries` in terms of
`truncatedDegStirlingSecond`. -/
theorem PowerSeries.truncatedDegStirlingSecondSeries_eq_mk (lam : R) (r k : ℕ) :
    PowerSeries.truncatedDegStirlingSecondSeries lam r k =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • truncatedDegStirlingSecond lam r n k := by
  ext n
  rw [coeff_truncatedDegStirlingSecondSeries, coeff_mk]

private theorem coeff_degExp_sub_truncatedDegExp_pow_eq_zero (lam : R) (r : ℕ) :
    ∀ {k n : ℕ}, n < k * (r + 1) →
      PowerSeries.coeff n ((PowerSeries.degExp lam 1 - PowerSeries.truncatedDegExp lam r) ^ k) = 0
  | 0, n, h => by omega
  | k + 1, n, h => by
    rw [add_mul, one_mul] at h
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 < k * (r + 1)
    · rw [coeff_degExp_sub_truncatedDegExp_pow_eq_zero lam r hp1, zero_mul]
    · have hp2 : p.2 ≤ r := by omega
      simp [PowerSeries.coeff_degExp, PowerSeries.coeff_truncatedDegExp, hp2]

/-- Vanishing below the threshold $n < k(r + 1)$: $S_{r,\lambda}(n, k) = 0$. -/
theorem truncatedDegStirlingSecond_eq_zero_of_lt (lam : R) (r : ℕ) {n k : ℕ}
    (h : n < k * (r + 1)) :
    truncatedDegStirlingSecond lam r n k = 0 := by
  rw [truncatedDegStirlingSecond_def, PowerSeries.truncatedDegStirlingSecondSeries_def,
    PowerSeries.coeff_smul, coeff_degExp_sub_truncatedDegExp_pow_eq_zero lam r h, smul_zero,
    mul_zero]

/-- At $\lambda = 0$ and $r = 0$, `truncatedDegStirlingSecond` reduces to the classical Stirling
number of the second kind `Nat.stirlingSecond`. -/
@[grind =]
theorem truncatedDegStirlingSecond_zero_left (n k : ℕ) :
    truncatedDegStirlingSecond (0 : R) 0 n k = (Nat.stirlingSecond n k : R) := by
  rw [truncatedDegStirlingSecond_zero_eq, degenerateStirlingSecond_zero_left]

/-- Applying a ring homomorphism commutes with `truncatedDegStirlingSecond`. -/
theorem RingHom.map_truncatedDegStirlingSecond {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (r n k : ℕ) :
    f (truncatedDegStirlingSecond lam r n k) = truncatedDegStirlingSecond (f lam) r n k := by
  rw [truncatedDegStirlingSecond_def, truncatedDegStirlingSecond_def, map_mul, map_natCast,
    ← PowerSeries.coeff_map, PowerSeries.map_truncatedDegStirlingSecondSeries]

end TruncatedDegenerateStirling

namespace Real

open scoped Topology ENNReal NNReal

/-- The $r$-truncated degenerate exponential polynomial
$\sum_{k=0}^{r} (1)_{k,\lambda} \frac{t^k}{k!}$ over $\mathbb{R}$. -/
@[expose]
noncomputable def truncatedDegenerateExp (lam : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), degenerateDescFactorial lam 1 k * (t ^ k / (k.factorial : ℝ))

/-- Defining formula for `Real.truncatedDegenerateExp`. -/
theorem truncatedDegenerateExp_def (lam : ℝ) (r : ℕ) (t : ℝ) :
    Real.truncatedDegenerateExp lam r t =
      ∑ k ∈ Finset.range (r + 1), degenerateDescFactorial lam 1 k * (t ^ k / (k.factorial : ℝ)) :=
  rfl

/-- At $r = 0$, `Real.truncatedDegenerateExp` equals $1$. -/
@[simp, grind =]
theorem truncatedDegenerateExp_zero (lam t : ℝ) :
    Real.truncatedDegenerateExp lam 0 t = 1 := by
  simp [truncatedDegenerateExp_def]

/-- Recurrence step from $r$ to $r + 1$ for `Real.truncatedDegenerateExp`. -/
theorem truncatedDegenerateExp_succ (lam : ℝ) (r : ℕ) (t : ℝ) :
    Real.truncatedDegenerateExp lam (r + 1) t =
      Real.truncatedDegenerateExp lam r t +
        degenerateDescFactorial lam 1 (r + 1) * (t ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
  rw [truncatedDegenerateExp_def, truncatedDegenerateExp_def, Finset.sum_range_succ]

/-- At $\lambda = 0$, `Real.truncatedDegenerateExp` reduces to the Taylor polynomial of $\exp(t)$
of degree $r$. -/
@[simp, grind =]
theorem truncatedDegenerateExp_zero_left (r : ℕ) (t : ℝ) :
    Real.truncatedDegenerateExp 0 r t = ∑ k ∈ Finset.range (r + 1), t ^ k / (k.factorial : ℝ) := by
  simp [truncatedDegenerateExp_def, degenerateDescFactorial_zero_left]

/-- At $t = 0$, `Real.truncatedDegenerateExp` equals $1$. -/
@[simp, grind =]
theorem truncatedDegenerateExp_zero_arg (lam : ℝ) (r : ℕ) :
    Real.truncatedDegenerateExp lam r 0 = 1 := by
  rw [truncatedDegenerateExp_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

private theorem continuous_degenerateDescFactorial_one (k : ℕ) :
    Continuous fun lam : ℝ ↦ degenerateDescFactorial lam 1 k := by
  induction k with
  | zero =>
    simp only [degenerateDescFactorial_zero]
    exact continuous_const
  | succ k ih =>
    simp only [degenerateDescFactorial_succ]
    exact ih.mul (continuous_const.sub (continuous_const.mul continuous_id))

private theorem continuous_truncatedDegenerateExp_left (r : ℕ) (t : ℝ) :
    Continuous fun lam : ℝ ↦ Real.truncatedDegenerateExp lam r t := by
  induction r with
  | zero =>
    simp only [truncatedDegenerateExp_zero]
    exact continuous_const
  | succ r ih =>
    simp only [truncatedDegenerateExp_succ]
    exact ih.add ((continuous_degenerateDescFactorial_one (r + 1)).mul continuous_const)

/-- As $\lambda \to 0$, `Real.truncatedDegenerateExp lam r t` converges to the degree-$r$ Taylor
polynomial of $\exp(t)$. -/
theorem tendsto_truncatedDegenerateExp_zero (r : ℕ) (t : ℝ) :
    Filter.Tendsto (fun lam ↦ Real.truncatedDegenerateExp lam r t) (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range (r + 1), t ^ k / (k.factorial : ℝ))) := by
  simpa using (continuous_truncatedDegenerateExp_left r t).tendsto 0

private theorem hasFPowerSeriesOnBall_ofScalars_one {R : ℝ≥0∞} (hR : 0 < R) :
    HasFPowerSeriesOnBall (fun _ : ℝ ↦ (1 : ℝ))
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ if n = 0 then (1 : ℝ) else 0) 0 R where
  r_le := by
    have htop :
        (FormalMultilinearSeries.ofScalars (𝕜 := ℝ) (E := ℝ)
          fun n ↦ if n = 0 then (1 : ℝ) else 0).radius = ⊤ := by
      refine FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
        (p := FormalMultilinearSeries.ofScalars (𝕜 := ℝ) (E := ℝ)
          fun n ↦ if n = 0 then (1 : ℝ) else 0) ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      simp [Nat.ne_of_gt hn]
    simp [htop]
  r_pos := hR
  hasSum {y} _ := by
    have h0 : (fun n : ℕ ↦
        (FormalMultilinearSeries.ofScalars ℝ fun n ↦ if n = 0 then (1 : ℝ) else 0) n
          fun _ ↦ y) = fun n ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n
      rw [FormalMultilinearSeries.ofScalars_apply_eq]
      split_ifs with hn <;> simp [hn]
    rw [h0]
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)

private theorem summable_norm_antidiagonal_mul_pow {a b : ℕ → ℝ} {r : ℝ≥0}
    (ha : Summable fun n ↦ ‖a n‖ * (r : ℝ) ^ n)
    (hb : Summable fun n ↦ ‖b n‖ * (r : ℝ) ^ n) :
    Summable fun n ↦ ‖∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2‖ * (r : ℝ) ^ n := by
  have ha' : Summable fun n ↦ ‖a n * (r : ℝ) ^ n‖ := by
    simpa [norm_mul, norm_pow, Real.norm_of_nonneg r.val_nonneg] using ha
  have hb' : Summable fun n ↦ ‖b n * (r : ℝ) ^ n‖ := by
    simpa [norm_mul, norm_pow, Real.norm_of_nonneg r.val_nonneg] using hb
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.val_nonneg _))
    (fun n ↦ ?_) (summable_norm_sum_mul_antidiagonal_of_summable_norm ha' hb')
  have hterm :
      (∑ p ∈ Finset.antidiagonal n, (a p.1 * (r : ℝ) ^ p.1) * (b p.2 * (r : ℝ) ^ p.2)) =
        (∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) * (r : ℝ) ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    calc (a p.1 * (r : ℝ) ^ p.1) * (b p.2 * (r : ℝ) ^ p.2)
        = (a p.1 * b p.2) * ((r : ℝ) ^ p.1 * (r : ℝ) ^ p.2) := by ring
      _ = (a p.1 * b p.2) * (r : ℝ) ^ n := by rw [← pow_add, hp]
  simp [hterm, norm_mul, norm_pow]

private theorem hasSum_antidiagonal_mul_pow {a b : ℕ → ℝ} {s₁ s₂ y : ℝ}
    (ha_norm : Summable fun n ↦ ‖a n‖ * ‖y‖ ^ n)
    (hb_norm : Summable fun n ↦ ‖b n‖ * ‖y‖ ^ n)
    (ha_sum : HasSum (fun n ↦ a n * y ^ n) s₁)
    (hb_sum : HasSum (fun n ↦ b n * y ^ n) s₂) :
    HasSum (fun n ↦ (∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) * y ^ n) (s₁ * s₂) := by
  have ha' : Summable fun n ↦ ‖a n * y ^ n‖ := by
    simpa [norm_mul, norm_pow] using ha_norm
  have hb' : Summable fun n ↦ ‖b n * y ^ n‖ := by
    simpa [norm_mul, norm_pow] using hb_norm
  have hrange := hasSum_sum_range_mul_of_summable_norm'
    (f := fun k ↦ a k * y ^ k) (g := fun k ↦ b k * y ^ k)
    ha' ha_sum.summable hb' hb_sum.summable
  rw [ha_sum.tsum_eq, hb_sum.tsum_eq] at hrange
  refine hrange.congr_fun fun n ↦ ?_
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (a i * y ^ i) * (b j * y ^ j)) n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  calc (a p.1 * b p.2) * y ^ n
      = (a p.1 * b p.2) * (y ^ p.1 * y ^ p.2) := by rw [← hp, pow_add]
    _ = (a p.1 * y ^ p.1) * (b p.2 * y ^ p.2) := by ring

private theorem radius_ofScalars_antidiagonal_ge {a b : ℕ → ℝ} {R : ℝ≥0∞}
    (haR : R ≤ (FormalMultilinearSeries.ofScalars ℝ a).radius)
    (hbR : R ≤ (FormalMultilinearSeries.ofScalars ℝ b).radius) :
    R ≤ (FormalMultilinearSeries.ofScalars ℝ fun n ↦
      ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have ha := (FormalMultilinearSeries.ofScalars ℝ a).summable_norm_mul_pow
    (lt_of_lt_of_le hr haR)
  have hb := (FormalMultilinearSeries.ofScalars ℝ b).summable_norm_mul_pow
    (lt_of_lt_of_le hr hbR)
  simp only [FormalMultilinearSeries.ofScalars_norm] at ha hb
  refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
  simpa [FormalMultilinearSeries.ofScalars_norm] using summable_norm_antidiagonal_mul_pow ha hb

private theorem hasFPowerSeriesOnBall_ofScalars_mul {a b : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} {R : ℝ≥0∞}
    (hg₁ : HasFPowerSeriesOnBall g₁ (FormalMultilinearSeries.ofScalars ℝ a) 0 R)
    (hg₂ : HasFPowerSeriesOnBall g₂ (FormalMultilinearSeries.ofScalars ℝ b) 0 R) :
    HasFPowerSeriesOnBall (fun t ↦ g₁ t * g₂ t)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) 0 R where
  r_le := radius_ofScalars_antidiagonal_ge hg₁.r_le hg₂.r_le
  r_pos := hg₁.r_pos
  hasSum {y} hy := by
    have hyR : (‖y‖₊ : ℝ≥0∞) < R := by
      simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hy
    have ha_norm := (FormalMultilinearSeries.ofScalars ℝ a).summable_norm_mul_pow
      (lt_of_lt_of_le hyR hg₁.r_le)
    have hb_norm := (FormalMultilinearSeries.ofScalars ℝ b).summable_norm_mul_pow
      (lt_of_lt_of_le hyR hg₂.r_le)
    simp only [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm] at ha_norm hb_norm
    have ha_sum : HasSum (fun n ↦ a n * y ^ n) (g₁ y) := by
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hg₁.hasSum hy
    have hb_sum : HasSum (fun n ↦ b n * y ^ n) (g₂ y) := by
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hg₂.hasSum hy
    rw [zero_add]
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hasSum_antidiagonal_mul_pow ha_norm hb_norm ha_sum hb_sum

private theorem hasFPowerSeriesOnBall_ofScalars_pow {a : ℕ → ℝ} {f : ℝ → ℝ} {R : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 R) (k : ℕ) :
    HasFPowerSeriesOnBall (fun t ↦ (f t) ^ k)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        PowerSeries.coeff n ((PowerSeries.mk a) ^ k)) 0 R := by
  induction k with
  | zero =>
    simpa [PowerSeries.coeff_one] using hasFPowerSeriesOnBall_ofScalars_one hf.r_pos
  | succ k ih =>
    have hmul := hasFPowerSeriesOnBall_ofScalars_mul ih hf
    convert hmul using 1
    · ext t
      exact pow_succ (f t) k
    · congr 1
      ext n
      simp [pow_succ, PowerSeries.coeff_mul]

/-- Power series expansion of $\frac{1}{k!} f(t)^k$ on the open ball $B(0, R)$ when $f$ has the
truncated degenerate exponential power series with scaling parameter $\alpha$. -/
theorem hasFPowerSeriesOnBall_truncatedDegStirlingSecond {lam α : ℝ} {r k : ℕ} {R : ℝ≥0∞}
    {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        if n ≤ r then 0 else degenerateDescFactorial lam 1 n * (α ^ n / (n.factorial : ℝ))) 0 R) :
    HasFPowerSeriesOnBall (fun t ↦ (k.factorial : ℝ)⁻¹ * (f t) ^ k)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        truncatedDegStirlingSecond lam r n k * (α ^ n / (n.factorial : ℝ))) 0 R := by
  let p : PowerSeries ℝ := PowerSeries.mk fun m ↦
    if m ≤ r then 0 else degenerateDescFactorial lam 1 m * (α ^ m / (m.factorial : ℝ))
  have hmk : p = PowerSeries.rescale α
      (PowerSeries.degExp lam 1 - PowerSeries.truncatedDegExp lam r) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, map_sub,
      PowerSeries.coeff_degExp, PowerSeries.coeff_truncatedDegExp]
    split_ifs with hn
    · simp
    · rw [sub_zero, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
      ring
  have hcoeff : ∀ n : ℕ,
      truncatedDegStirlingSecond lam r n k * (α ^ n / (n.factorial : ℝ)) =
        (k.factorial : ℝ)⁻¹ * PowerSeries.coeff n (p ^ k) := by
    intro n
    calc truncatedDegStirlingSecond lam r n k * (α ^ n / (n.factorial : ℝ))
        = α ^ n * ((n.factorial : ℝ)⁻¹ * truncatedDegStirlingSecond lam r n k) := by ring
      _ = α ^ n * PowerSeries.coeff n
            (PowerSeries.truncatedDegStirlingSecondSeries lam r k) := by
          rw [PowerSeries.coeff_truncatedDegStirlingSecondSeries, Rat.smul_def, Rat.cast_inv,
            Rat.cast_natCast]
      _ = PowerSeries.coeff n
            (PowerSeries.rescale α (PowerSeries.truncatedDegStirlingSecondSeries lam r k)) := by
          rw [PowerSeries.coeff_rescale]
      _ = (k.factorial : ℝ)⁻¹ * PowerSeries.coeff n (p ^ k) := by
          rw [hmk, ← map_pow, PowerSeries.truncatedDegStirlingSecondSeries_def,
            PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_smul,
            Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
          ring
  have hseries :
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        truncatedDegStirlingSecond lam r n k * (α ^ n / (n.factorial : ℝ))) =
      (k.factorial : ℝ)⁻¹ •
        FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n (p ^ k) := by
    rw [funext hcoeff]
    ext n
    simp [smul_eq_mul]
  rw [hseries]
  exact (hasFPowerSeriesOnBall_ofScalars_pow hf k).const_smul (c := (k.factorial : ℝ)⁻¹)

/-- Summability of the exponential generating series of $S_{r,\lambda}(n, k)$ at $t$ with
$\|t\|_e < R$. -/
theorem hasSum_truncatedDegStirlingSecond_of_hasFPowerSeriesOnBall {lam α : ℝ} {r k : ℕ} {R : ℝ≥0∞}
    {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        if n ≤ r then 0 else degenerateDescFactorial lam 1 n * (α ^ n / (n.factorial : ℝ))) 0 R)
    {t : ℝ} (ht : ‖t‖ₑ < R) :
    HasSum (fun n : ℕ ↦ truncatedDegStirlingSecond lam r n k * ((α * t) ^ n / (n.factorial : ℝ)))
      ((k.factorial : ℝ)⁻¹ * (f t) ^ k) := by
  have hg := (hasFPowerSeriesOnBall_truncatedDegStirlingSecond (f := f) (k := k) hf).hasSum
    (by simpa using ht)
  rw [zero_add] at hg
  refine hg.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow]
  ring

end Real

open scoped PowerSeries in
/-- Non-vacuity witness confirming nontriviality of $\mathbb{Q}$ and
$\mathbb{Q}\llbracket X \rrbracket$ and explicit evaluations of `truncatedDegStirlingSecond` and
`Real.truncatedDegenerateExp`. -/
theorem exists_truncatedDegStirlingSecond_witness :
    Nontrivial ℚ ∧ Nontrivial ℚ⟦X⟧ ∧
      truncatedDegStirlingSecond (1 / 2 : ℚ) 1 4 2 = 3 / 4 ∧
      truncatedDegStirlingSecond (1 / 2 : ℚ) 1 3 2 = 0 ∧
      truncatedDegStirlingSecond (2 : ℚ) 0 2 1 = -1 ∧
      truncatedDegStirlingSecond (0 : ℚ) 0 2 1 = 1 ∧
      Real.truncatedDegenerateExp (1 / 4) 2 2 = 9 / 2 := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rw [truncatedDegStirlingSecond_def, PowerSeries.truncatedDegStirlingSecondSeries_def,
      PowerSeries.coeff_smul, sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_image,
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.1 h).1)]
    simp [Finset.sum_range_succ, PowerSeries.coeff_degExp, PowerSeries.coeff_truncatedDegExp,
      degenerateDescFactorial_succ, degenerateDescFactorial_zero]
    norm_num
  · exact truncatedDegStirlingSecond_eq_zero_of_lt (1 / 2 : ℚ) 1 (by omega)
  · rw [truncatedDegStirlingSecond_zero_eq, degenerateStirlingSecond_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, zero_add,
      degenerateStirlingFirst_def, Nat.stirlingSecond, tsub_self, tsub_zero, pow_zero,
      mul_one, mul_zero, Nat.cast_zero, Nat.cast_one]
    have hs21 : Nat.signedStirlingFirst 2 1 = -1 := rfl
    rw [hs21]
    norm_num
  · rw [truncatedDegStirlingSecond_zero_left]
    simp [Nat.stirlingSecond]
  · rw [Real.truncatedDegenerateExp_def]
    simp [Finset.sum_range_succ, degenerateDescFactorial_succ, degenerateDescFactorial_zero]
    norm_num

end
