module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Choose.Sum

/-!
# Harper Smoothing Weights and Cosine-Exponential Diagonal Bounds

Mertens prime-block weights and finite combinatorial diagonal bounds for Harper's dyadic
interval-splitting zeta-moment estimates:
1. Harper smoothing weights `AnalyticNumberTheory.harperWeight` and explicit Mertens bounds
   `sum_inv_primes_Ioc_le`, `sum_inv_primes_le`, and `sum_prime_gt_one_div_sq_le`.
2. Cosine prime sums `AnalyticNumberTheory.cosPrimeSum`, single-prime Fourier Taylor coefficients
   `AnalyticNumberTheory.cosCoeff`, the shifted correlation bound
   `sum_cosCoeff_mul_cosCoeff_shift_le`, and the coupled `cos(t log p)` + `cos(2 t log p)`
   diagonal bound `sum_coupledCosCoeff_sq_le`.
3. Concrete non-vacuity witnesses on small parameters.

## Main declarations

- `AnalyticNumberTheory.harperWeight`, `harperWeight_def`, `harperWeight_nonneg`,
  `harperWeight_le_one`, `harperWeight_pos`, `sum_inv_primes_Ioc_le`, `sum_inv_primes_le`,
  `sum_prime_gt_one_div_sq_le`.
- `AnalyticNumberTheory.cosPrimeSum`, `cosPrimeSum_def`, `cosPrimeSum_empty`,
  `cosPrimeSum_zero_left`, `cosPrimeSum_zero_right`, `continuous_cosPrimeSum`.
- `AnalyticNumberTheory.cosCoeff`, `cosCoeff_def`, `sum_cosCoeff_mul_cosCoeff_shift_le`,
  `AnalyticNumberTheory.coupledCosCoeff`, `coupledCosCoeff_def`, `sum_coupledCosCoeff_sq_le`.

## References

* Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
  zeta Function*, arXiv:2407.20023 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AnalyticNumberTheory

/-! ### Harper Smoothing Weights and Mertens Block Bounds -/

section HarperWeightsAndMertens

/-- Harper's smoothing weight $p^{-1 / \log x} \cdot \frac{\log(x / p)}{\log x}$ for a real
cutoff $x$ and natural number $p$. -/
noncomputable def harperWeight (x : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-(1 / Real.log x)) * (Real.log (x / (p : ℝ)) / Real.log x)

/-- Definitional equality for `AnalyticNumberTheory.harperWeight`. -/
theorem harperWeight_def (x : ℝ) (p : ℕ) :
    harperWeight x p =
      (p : ℝ) ^ (-(1 / Real.log x)) * (Real.log (x / (p : ℝ)) / Real.log x) := rfl

@[simp, grind =]
theorem harperWeight_zero_right (x : ℝ) : harperWeight x 0 = 0 := by
  simp [harperWeight_def]

@[simp, grind =]
theorem harperWeight_one_left (p : ℕ) : harperWeight 1 p = 0 := by
  simp [harperWeight_def]

/-- Nonnegativity of `AnalyticNumberTheory.harperWeight` for $1 < x$ and $1 \le p \le x$. -/
theorem harperWeight_nonneg {x : ℝ} {p : ℕ} (hx : 1 < x) (hp : 1 ≤ p) (hpx : (p : ℝ) ≤ x) :
    0 ≤ harperWeight x p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlog_xp : 0 ≤ Real.log (x / (p : ℝ)) :=
    Real.log_nonneg ((one_le_div hp_pos).mpr hpx)
  rw [harperWeight_def]
  exact mul_nonneg (Real.rpow_nonneg hp_pos.le _) (div_nonneg hlog_xp hlogx.le)

/-- Upper bound `harperWeight x p ≤ 1` for $1 < x$ and $1 \le p \le x$. -/
theorem harperWeight_le_one {x : ℝ} {p : ℕ} (hx : 1 < x) (hp : 1 ≤ p) (hpx : (p : ℝ) ≤ x) :
    harperWeight x p ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le hp1
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hpow_nn : 0 ≤ (p : ℝ) ^ (-(1 / Real.log x)) := Real.rpow_nonneg hp_pos.le _
  have hpow_le : (p : ℝ) ^ (-(1 / Real.log x)) ≤ 1 := by
    calc (p : ℝ) ^ (-(1 / Real.log x))
        ≤ (p : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (neg_nonpos.mpr (div_nonneg zero_le_one hlogx.le))
      _ = 1 := Real.rpow_zero _
  have hlog_nn : 0 ≤ Real.log (x / (p : ℝ)) / Real.log x :=
    div_nonneg (Real.log_nonneg ((one_le_div hp_pos).mpr hpx)) hlogx.le
  have hlog_le : Real.log (x / (p : ℝ)) / Real.log x ≤ 1 := by
    rw [Real.log_div hx_pos.ne' hp_pos.ne', div_le_one hlogx]
    linarith [Real.log_nonneg hp1]
  rw [harperWeight_def]
  exact (mul_le_mul_of_nonneg_left hlog_le hpow_nn).trans ((mul_one _).trans_le hpow_le)

/-- Strict positivity of `AnalyticNumberTheory.harperWeight` for $1 < x$ and $1 \le p < x$. -/
theorem harperWeight_pos {x : ℝ} {p : ℕ} (hx : 1 < x) (hp : 1 ≤ p) (hpx : (p : ℝ) < x) :
    0 < harperWeight x p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlog_xp : 0 < Real.log (x / (p : ℝ)) :=
    Real.log_pos ((one_lt_div hp_pos).mpr hpx)
  rw [harperWeight_def]
  exact mul_pos (Real.rpow_pos_of_pos hp_pos _) (div_pos hlog_xp hlogx)

/-- Explicit Mertens upper bound on $\sum_{x < p \le y} 1 / p$ for $2 \le x \le y$. -/
theorem sum_inv_primes_Ioc_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ∑ p ∈ (Nat.primesBelow (⌊y⌋₊ + 1)).filter (fun p : ℕ ↦ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log y / Real.log x) + 30 / Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  have hfilter_eq :
      (Nat.primesBelow (⌊y⌋₊ + 1)).filter (fun p : ℕ ↦ x < (p : ℝ)) =
        Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesLE,
      Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hpy, hp⟩, hxp⟩
      refine ⟨⟨hpy, hp⟩, fun ⟨hpx, _⟩ ↦ ?_⟩
      linarith [(Nat.cast_le.mpr hpx).trans (Nat.floor_le hx0)]
    · rintro ⟨⟨hpy, hp⟩, hnot⟩
      refine ⟨⟨hpy, hp⟩, ?_⟩
      have hgt : ⌊x⌋₊ < p := by
        by_contra hle; exact hnot ⟨Nat.le_of_not_lt hle, hp⟩
      exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hgt)
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hxy), hp.2⟩
  have hsum_eq :
      ∑ p ∈ (Nat.primesBelow (⌊y⌋₊ + 1)).filter (fun p : ℕ ↦ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) =
        EulerProduct.mertensSecondSum y - EulerProduct.mertensSecondSum x := by
    rw [hfilter_eq, Finset.sum_sdiff_eq_sub hsub,
      EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq]
  have hy : 2 ≤ y := hx.trans hxy
  have hx_mert :=
    abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx)
  have hy_mert :=
    abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hy)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  have h15_le : 15 / Real.log y ≤ 15 / Real.log x :=
    div_le_div_of_nonneg_left (by norm_num) hlogx hlog_le
  have hadd15 : 15 / Real.log y + 15 / Real.log x ≤ 30 / Real.log x := by
    have h30 : 15 / Real.log x + 15 / Real.log x = 30 / Real.log x := by ring
    linarith [h15_le, h30]
  rw [hsum_eq, Real.log_div hlogy.ne' hlogx.ne']
  linarith [hx_mert.1, hy_mert.2, hadd15]

/-- Explicit Mertens upper bound on $\sum_{p \le x} 1 / p$ for $2 \le x$. -/
theorem sum_inv_primes_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log x) + EulerProduct.meisselMertensConstant + 15 / Real.log x := by
  have hsum_eq :
      ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 : ℝ) / (p : ℝ) =
        EulerProduct.mertensSecondSum x := by
    rw [EulerProduct.mertensSecondSum_eq]; rfl
  have hmert :=
    abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx)
  rw [hsum_eq]
  linarith [hmert.2]

/-- Explicit tail bound on $\sum_{p \in S} 1 / p^2$ for any finite set $S$ of primes exceeding
$K > e$. -/
theorem sum_prime_gt_one_div_sq_le {S : Finset ℕ} {K : ℝ} (hK : Real.exp 1 < K)
    (hS : ∀ p ∈ S, p.Prime ∧ K < (p : ℝ)) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 4 * Real.log 4 / (K * Real.log K) := by
  have hcongr : (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) =
      ∑ p ∈ S, if p.Prime ∧ K < (p : ℝ) then (1 : ℝ) / (p : ℝ) ^ 2 else 0 :=
    Finset.sum_congr rfl fun p hp ↦ (ite_eq_left (hS p hp)).symm
  rw [hcongr]
  exact ((EulerProduct.summable_prime_gt_one_div_sq K).sum_le_tsum S
    fun _ _ ↦ by split_ifs <;> positivity).trans (EulerProduct.tsum_prime_gt_one_div_sq_le hK)

end HarperWeightsAndMertens

/-! ### Cosine Prime Sums and Finite Combinatorial Diagonal Bounds -/

section CosineDiagonalBounds

/-- The real cosine prime sum $\sum_{p \in B} a_p \cos(t \log p)$. -/
noncomputable def cosPrimeSum (B : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ B, a p * Real.cos (t * Real.log (p : ℝ))

/-- Definitional equality for `AnalyticNumberTheory.cosPrimeSum`. -/
theorem cosPrimeSum_def (B : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    cosPrimeSum B a t = ∑ p ∈ B, a p * Real.cos (t * Real.log (p : ℝ)) := rfl

@[simp, grind =]
theorem cosPrimeSum_empty (a : ℕ → ℝ) (t : ℝ) : cosPrimeSum ∅ a t = 0 := by
  simp [cosPrimeSum]

@[simp, grind =]
theorem cosPrimeSum_zero_left (B : Finset ℕ) (t : ℝ) : cosPrimeSum B 0 t = 0 := by
  simp [cosPrimeSum]

@[simp, grind =]
theorem cosPrimeSum_zero_right (B : Finset ℕ) (a : ℕ → ℝ) :
    cosPrimeSum B a 0 = ∑ p ∈ B, a p := by
  simp [cosPrimeSum]

/-- Continuity of `t ↦ cosPrimeSum B a t` on `ℝ`. -/
@[fun_prop]
theorem continuous_cosPrimeSum (B : Finset ℕ) (a : ℕ → ℝ) : Continuous (cosPrimeSum B a) := by
  rw [show cosPrimeSum B a = fun t : ℝ ↦ ∑ p ∈ B, a p * Real.cos (t * Real.log (p : ℝ)) from
    funext (cosPrimeSum_def B a)]
  fun_prop

/-- Truncated cosine Taylor coefficient $\sum_{u, v \le r,\, u - v = k} (a / 2)^{u+v} / (u! v!)$.
-/
noncomputable def cosCoeff (r : ℕ) (a : ℝ) (k : ℤ) : ℝ :=
  ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
      (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
    (a / 2) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))

/-- Definitional equality for `AnalyticNumberTheory.cosCoeff`. -/
theorem cosCoeff_def (r : ℕ) (a : ℝ) (k : ℤ) :
    cosCoeff r a k =
      ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
          (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
        (a / 2) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) := rfl

@[simp, grind =]
theorem cosCoeff_zero_left (a : ℝ) (k : ℤ) : cosCoeff 0 a k = if k = 0 then 1 else 0 := by
  rw [cosCoeff_def]
  have hprod : Finset.range 1 ×ˢ Finset.range 1 = {(0, 0)} := by decide
  rw [hprod]
  split_ifs with hk
  · subst hk; rw [Finset.filter_singleton, ite_eq_left (by simp)]; simp
  · have hfl :
        ({((0 : ℕ), (0 : ℕ))} : Finset (ℕ × ℕ)).filter (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = k) =
          ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro rfl; simp [Ne.symm hk]
    rw [hfl, Finset.sum_empty]

@[simp, grind =]
theorem cosCoeff_zero_right (r : ℕ) (k : ℤ) : cosCoeff r 0 k = if k = 0 then 1 else 0 := by
  rw [cosCoeff_def]
  have hmem : ((0 : ℕ), (0 : ℕ)) ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1) := by simp
  split_ifs with hk
  · subst hk
    rw [Finset.sum_eq_single (0, 0)]
    · simp
    · intro p _ hp0
      have h12 : p.1 + p.2 ≠ 0 := fun h ↦ hp0 (Prod.ext (by omega) (by omega))
      rw [zero_div, zero_pow h12, zero_div]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, by simp⟩) hnot
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hdiff := (Finset.mem_filter.mp hp).2
    have h12 : p.1 + p.2 ≠ 0 := fun h ↦ hk (by rw [← hdiff]; omega)
    rw [zero_div, zero_pow h12, zero_div]

/-- Nonnegativity of `AnalyticNumberTheory.cosCoeff` for `0 ≤ a`. -/
theorem cosCoeff_nonneg (r : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : ℤ) : 0 ≤ cosCoeff r a k := by
  rw [cosCoeff_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Support bound: `cosCoeff r a k = 0` outside `Finset.Icc (-(r : ℤ)) r`. -/
theorem cosCoeff_eq_zero_of_notMem_Icc {r : ℕ} {a : ℝ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(r : ℤ)) r) : cosCoeff r a k = 0 := by
  rw [cosCoeff_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  exfalso; apply hk
  rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
  rw [Finset.mem_range, Nat.lt_succ_iff] at hp1 hp2
  rw [← (Finset.mem_filter.mp hp).2, Finset.mem_Icc]
  omega

private lemma sum_antidiagonal_half_pow_div_factorial (n : ℕ) (a : ℝ) :
    ∑ p ∈ Finset.antidiagonal n,
        (a / 2) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) =
      a ^ n / (n.factorial : ℝ) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (a / 2) ^ (i + j) / ((i.factorial : ℝ) * (j.factorial : ℝ))) n]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (a / 2) ^ (i + (n - i)) / ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) =
        ((a / 2) ^ n / (n.factorial : ℝ)) * (n.choose i : ℝ) := fun i hi ↦ by
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_cancel' hin]
    have hfac : ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) * (n.choose i : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast (by
        rw [Nat.mul_comm, ← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hin] :
        i.factorial * (n - i).factorial * n.choose i = n.factorial)
    have hfac_ne : (i.factorial : ℝ) * ((n - i).factorial : ℝ) ≠ 0 := by positivity
    have hn_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    have hch_ne : (n.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
    rw [← hfac]; field_simp [hfac_ne, hn_ne, hch_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose,
    Nat.cast_pow, Nat.cast_ofNat, div_pow]
  field_simp

private lemma ite_eq_mul_ite_eq_sum (S : Finset ℤ) (a b : ℤ) (x y : ℝ) (ha : a ∈ S) :
    (∑ k ∈ S, (if a = k then x else 0) * (if b = k then y else 0)) =
      if a = b then x * y else 0 := by
  have hterm : ∀ k ∈ S,
      (if a = k then x else 0) * (if b = k then y else 0) =
        if k = a then (if a = b then x * y else 0) else 0 := fun k _ ↦ by
    by_cases h1 : a = k
    · subst h1; by_cases h2 : a = b <;> simp [h2, eq_comm]
    · simp [h1, Ne.symm h1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S a, ite_eq_left ha]

/-- **Exact finite-bijection shifted diagonal bound for `cosCoeff`**: for `r, s : ℕ` and `0 ≤ a`,
$$\sum_{k=-r}^{r} c_r(a, k)\,c_r(a, k + s) \le \frac{a^s}{s!} e^{a^2}.$$ -/
theorem sum_cosCoeff_mul_cosCoeff_shift_le (r s : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ k ∈ Finset.Icc (-(r : ℤ)) r, cosCoeff r a k * cosCoeff r a (k + (s : ℤ)) ≤
      a ^ s / (s.factorial : ℝ) * Real.exp (a ^ 2) := by
  let R := Finset.range (r + 1)
  let w : ℕ × ℕ → ℝ := fun p ↦ (a / 2) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))
  have hw_nn : ∀ p : ℕ × ℕ, 0 ≤ w p := fun p ↦ by dsimp [w]; positivity
  have hcos_eq : ∀ k : ℤ, cosCoeff r a k =
      ∑ p ∈ R ×ˢ R, if (p.1 : ℤ) - (p.2 : ℤ) = k then w p else 0 := fun k ↦ by
    rw [cosCoeff_def, Finset.sum_filter]
  have hstep1 :
      (∑ k ∈ Finset.Icc (-(r : ℤ)) r, cosCoeff r a k * cosCoeff r a (k + (s : ℤ))) =
        ∑ p ∈ R ×ˢ R, ∑ q ∈ R ×ˢ R,
          if (p.1 : ℤ) - (p.2 : ℤ) + (s : ℤ) = (q.1 : ℤ) - (q.2 : ℤ) then w p * w q else 0 := by
    simp_rw [hcos_eq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range, Nat.lt_succ_iff] at hp1 hp2
    have hp_mem : (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(r : ℤ)) r := by
      rw [Finset.mem_Icc]; omega
    have hrw : ∀ k : ℤ,
        (if (q.1 : ℤ) - (q.2 : ℤ) = k + (s : ℤ) then w q else 0) =
          if (q.1 : ℤ) - (q.2 : ℤ) - (s : ℤ) = k then w q else 0 := fun k ↦ by
      refine if_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩ rfl rfl
    simp_rw [hrw]
    rw [ite_eq_mul_ite_eq_sum _ ((p.1 : ℤ) - (p.2 : ℤ))
      ((q.1 : ℤ) - (q.2 : ℤ) - (s : ℤ)) (w p) (w q) hp_mem]
    exact if_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩ rfl rfl
  have hstep2 :
      (∑ p ∈ R ×ˢ R, ∑ q ∈ R ×ˢ R,
          if (p.1 : ℤ) - (p.2 : ℤ) + (s : ℤ) = (q.1 : ℤ) - (q.2 : ℤ) then w p * w q else 0) =
        ∑ x ∈ R ×ˢ R, ∑ y ∈ R ×ˢ R, if x.1 + x.2 + s = y.1 + y.2 then w x * w y else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun pq _ ↦ ((pq.1.1, pq.2.2), (pq.2.1, pq.1.2)))
      (fun pq hpq ↦ by
        rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp1, hq2⟩,
          Finset.mem_product.mpr ⟨hq1, hp2⟩⟩)
      (fun a₁ _ a₂ _ h ↦ by
        rcases a₁ with ⟨⟨a11, a12⟩, ⟨a21, a22⟩⟩
        rcases a₂ with ⟨⟨b11, b12⟩, ⟨b21, b22⟩⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := h; rfl)
      (fun xy hxy ↦ by
        rcases xy with ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
        rcases Finset.mem_product.mp hy with ⟨hy1, hy2⟩
        exact ⟨((x1, y2), (y1, x2)), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx1, hy2⟩,
          Finset.mem_product.mpr ⟨hy1, hx2⟩⟩, rfl⟩)
      fun pq _ ↦ by
        have hiff : (pq.1.1 : ℤ) - (pq.1.2 : ℤ) + (s : ℤ) = (pq.2.1 : ℤ) - (pq.2.2 : ℤ) ↔
            pq.1.1 + pq.2.2 + s = pq.2.1 + pq.1.2 := by omega
        have hmul : w pq.1 * w pq.2 = w (pq.1.1, pq.2.2) * w (pq.2.1, pq.1.2) := by
          dsimp [w]
          have hpow : (a / 2) ^ (pq.1.1 + pq.1.2) * (a / 2) ^ (pq.2.1 + pq.2.2) =
              (a / 2) ^ (pq.1.1 + pq.2.2) * (a / 2) ^ (pq.2.1 + pq.1.2) := by
            rw [← pow_add, ← pow_add, show pq.1.1 + pq.1.2 + (pq.2.1 + pq.2.2) =
              pq.1.1 + pq.2.2 + (pq.2.1 + pq.1.2) by ring]
          calc ((a / 2) ^ (pq.1.1 + pq.1.2) /
                  ((pq.1.1.factorial : ℝ) * (pq.1.2.factorial : ℝ))) *
                ((a / 2) ^ (pq.2.1 + pq.2.2) /
                  ((pq.2.1.factorial : ℝ) * (pq.2.2.factorial : ℝ)))
              = ((a / 2) ^ (pq.1.1 + pq.1.2) * (a / 2) ^ (pq.2.1 + pq.2.2)) /
                  ((pq.1.1.factorial : ℝ) * (pq.1.2.factorial : ℝ) *
                    (pq.2.1.factorial : ℝ) * (pq.2.2.factorial : ℝ)) := by ring
            _ = ((a / 2) ^ (pq.1.1 + pq.2.2) * (a / 2) ^ (pq.2.1 + pq.1.2)) /
                  ((pq.1.1.factorial : ℝ) * (pq.2.2.factorial : ℝ) *
                    (pq.2.1.factorial : ℝ) * (pq.1.2.factorial : ℝ)) := by
                rw [hpow]; ring_nf
            _ = _ := by ring
        simp only [hiff, hmul]
  have hstep3 :
      (∑ x ∈ R ×ˢ R, ∑ y ∈ R ×ˢ R, if x.1 + x.2 + s = y.1 + y.2 then w x * w y else 0) ≤
        ∑ m ∈ Finset.range (2 * r + 1),
          (a ^ m / (m.factorial : ℝ)) * (a ^ (m + s) / ((m + s).factorial : ℝ)) := by
    have hfib : (∑ x ∈ R ×ˢ R, ∑ y ∈ R ×ˢ R,
          if x.1 + x.2 + s = y.1 + y.2 then w x * w y else 0) =
        ∑ m ∈ Finset.range (2 * r + 1),
          (∑ x ∈ (R ×ˢ R).filter (fun x ↦ x.1 + x.2 = m), w x) *
            (∑ y ∈ (R ×ˢ R).filter (fun y ↦ y.1 + y.2 = m + s), w y) := by
      have hmaps : ∀ x ∈ R ×ˢ R, x.1 + x.2 ∈ Finset.range (2 * r + 1) := fun x hx ↦ by
        rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
        rw [Finset.mem_range] at hx1 hx2 ⊢; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps
        (fun x ↦ ∑ y ∈ R ×ˢ R, if x.1 + x.2 + s = y.1 + y.2 then w x * w y else 0)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxm := (Finset.mem_filter.mp hx).2
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hxm]
      by_cases hy : y.1 + y.2 = m + s
      · simp [hy]
      · simp [hy, Ne.symm hy]
    rw [hfib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hsub_x : (R ×ˢ R).filter (fun x ↦ x.1 + x.2 = m) ⊆ Finset.antidiagonal m :=
      fun x hx ↦ Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2
    have hsub_y : (R ×ˢ R).filter (fun y ↦ y.1 + y.2 = m + s) ⊆ Finset.antidiagonal (m + s) :=
      fun y hy ↦ Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hy).2
    have hx_le : ∑ x ∈ (R ×ˢ R).filter (fun x ↦ x.1 + x.2 = m), w x ≤
        a ^ m / (m.factorial : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_x fun x _ _ ↦ hw_nn x).trans_eq
        (sum_antidiagonal_half_pow_div_factorial m a)
    have hy_le : ∑ y ∈ (R ×ˢ R).filter (fun y ↦ y.1 + y.2 = m + s), w y ≤
        a ^ (m + s) / ((m + s).factorial : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_y fun y _ _ ↦ hw_nn y).trans_eq
        (sum_antidiagonal_half_pow_div_factorial (m + s) a)
    exact mul_le_mul hx_le hy_le (Finset.sum_nonneg fun _ _ ↦ hw_nn _)
      (div_nonneg (pow_nonneg ha _) (Nat.cast_nonneg _))
  have hstep4 :
      ∑ m ∈ Finset.range (2 * r + 1),
          (a ^ m / (m.factorial : ℝ)) * (a ^ (m + s) / ((m + s).factorial : ℝ)) ≤
        a ^ s / (s.factorial : ℝ) * Real.exp (a ^ 2) := by
    have hterm : ∀ m ∈ Finset.range (2 * r + 1),
        (a ^ m / (m.factorial : ℝ)) * (a ^ (m + s) / ((m + s).factorial : ℝ)) ≤
          (a ^ s / (s.factorial : ℝ)) * ((a ^ 2) ^ m / (m.factorial : ℝ)) := fun m _ ↦ by
      have hm_fac : 1 ≤ m.factorial := Nat.factorial_pos m
      have hms_fac : m.factorial * s.factorial ≤ (m + s).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add m s)
      have hden : (s.factorial : ℝ) * (m.factorial : ℝ) ≤
          (m.factorial : ℝ) * ((m + s).factorial : ℝ) := by
        have h1 : (s.factorial : ℝ) ≤ ((m + s).factorial : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_mul_of_pos_left s.factorial hm_fac) hms_fac)
        rw [mul_comm (s.factorial : ℝ) (m.factorial : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have hnum : a ^ m * a ^ (m + s) = a ^ s * (a ^ 2) ^ m := by
        rw [pow_add, ← pow_mul, mul_comm 2 m, pow_mul]; ring
      rw [div_mul_div_comm, div_mul_div_comm, hnum]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (sq_nonneg a) (2 * r + 1))
      (by positivity)
  rw [hstep1, hstep2]
  exact hstep3.trans hstep4

/-- Coupled `cos(t log p)` + `cos(2 t log p)` Taylor coefficient
$\sum_{k=-r}^r \sum_{m=-R_0}^{R_0} \mathbf{1}_{k + 2m = n}\, c_r(a, k)\, c_{R_0}(b, m)$. -/
noncomputable def coupledCosCoeff (r R₀ : ℕ) (a b : ℝ) (n : ℤ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(r : ℤ)) r, ∑ m ∈ Finset.Icc (-(R₀ : ℤ)) R₀,
    if k + 2 * m = n then cosCoeff r a k * cosCoeff R₀ b m else 0

/-- Definitional equality for `AnalyticNumberTheory.coupledCosCoeff`. -/
theorem coupledCosCoeff_def (r R₀ : ℕ) (a b : ℝ) (n : ℤ) :
    coupledCosCoeff r R₀ a b n =
      ∑ k ∈ Finset.Icc (-(r : ℤ)) r, ∑ m ∈ Finset.Icc (-(R₀ : ℤ)) R₀,
        if k + 2 * m = n then cosCoeff r a k * cosCoeff R₀ b m else 0 := rfl

@[simp, grind =]
theorem coupledCosCoeff_zero_zero (a b : ℝ) (n : ℤ) :
    coupledCosCoeff 0 0 a b n = if n = 0 then 1 else 0 := by
  simp [coupledCosCoeff_def, eq_comm]

/-- Nonnegativity of `AnalyticNumberTheory.coupledCosCoeff` for `0 ≤ a, b`. -/
theorem coupledCosCoeff_nonneg (r R₀ : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℤ) :
    0 ≤ coupledCosCoeff r R₀ a b n := by
  rw [coupledCosCoeff_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs
    · exact mul_nonneg (cosCoeff_nonneg r ha _) (cosCoeff_nonneg R₀ hb _)
    · exact le_rfl

/-- **Coupled `cos(t log p)` + `cos(2 t log p)` diagonal bound**:
$$\sum_{n = -(r + 2 R_0)}^{r + 2 R_0} \mathrm{coupledCosCoeff}(r, R_0, a, b, n)^2
  \le \exp(a^2 + a^2 b + b^2).$$ -/
theorem sum_coupledCosCoeff_sq_le (r R₀ : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ n ∈ Finset.Icc (-(r + 2 * R₀ : ℤ)) (r + 2 * R₀),
        (coupledCosCoeff r R₀ a b n) ^ 2 ≤
      Real.exp (a ^ 2 + a ^ 2 * b + b ^ 2) := by
  let Ir := Finset.Icc (-(r : ℤ)) r
  let IR := Finset.Icc (-(R₀ : ℤ)) R₀
  let P := Ir ×ˢ IR
  let f : ℤ × ℤ → ℝ := fun p ↦ cosCoeff r a p.1 * cosCoeff R₀ b p.2
  have hc_eq : ∀ n : ℤ, coupledCosCoeff r R₀ a b n =
      ∑ p ∈ P, if p.1 + 2 * p.2 = n then f p else 0 := fun n ↦ by
    rw [coupledCosCoeff_def]
    exact (Finset.sum_product (s := Ir) (t := IR)
      (f := fun p ↦ if p.1 + 2 * p.2 = n then f p else 0)).symm
  have hsq_eq :
      (∑ n ∈ Finset.Icc (-(r + 2 * R₀ : ℤ)) (r + 2 * R₀),
          (coupledCosCoeff r R₀ a b n) ^ 2) =
        ∑ pq ∈ P ×ˢ P, if pq.1.1 + 2 * pq.1.2 = pq.2.1 + 2 * pq.2.2 then
          f pq.1 * f pq.2 else 0 := by
    simp_rw [hc_eq, sq, Finset.sum_mul, Finset.mul_sum]
    calc (∑ n ∈ Finset.Icc (-(r + 2 * R₀ : ℤ)) (r + 2 * R₀),
            ∑ p ∈ P, ∑ q ∈ P,
              (if p.1 + 2 * p.2 = n then f p else 0) *
                (if q.1 + 2 * q.2 = n then f q else 0))
        = ∑ p ∈ P, ∑ n ∈ Finset.Icc (-(r + 2 * R₀ : ℤ)) (r + 2 * R₀), ∑ q ∈ P,
            (if p.1 + 2 * p.2 = n then f p else 0) *
              (if q.1 + 2 * q.2 = n then f q else 0) := Finset.sum_comm
      _ = ∑ p ∈ P, ∑ q ∈ P,
            if p.1 + 2 * p.2 = q.1 + 2 * q.2 then f p * f q else 0 := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          rw [Finset.mem_Icc] at hp1 hp2
          have hmem : p.1 + 2 * p.2 ∈ Finset.Icc (-(r + 2 * R₀ : ℤ)) (r + 2 * R₀) := by
            rw [Finset.mem_Icc]; omega
          exact ite_eq_mul_ite_eq_sum (Finset.Icc (-(r + 2 * R₀ : ℤ)) (r + 2 * R₀))
            (p.1 + 2 * p.2) (q.1 + 2 * q.2) (f p) (f q) hmem
      _ = ∑ pq ∈ P ×ˢ P,
            if pq.1.1 + 2 * pq.1.2 = pq.2.1 + 2 * pq.2.2 then f pq.1 * f pq.2 else 0 :=
          (Finset.sum_product (s := P) (t := P)
            (f := fun pq ↦ if pq.1.1 + 2 * pq.1.2 = pq.2.1 + 2 * pq.2.2 then
              f pq.1 * f pq.2 else 0)).symm
  let g : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun pq ↦
    if pq.1.1 + 2 * pq.1.2 = pq.2.1 + 2 * pq.2.2 then f pq.1 * f pq.2 else 0
  have hsplit : ∑ pq ∈ P ×ˢ P, g pq =
      (∑ pq ∈ (P ×ˢ P).filter (fun pq ↦ pq.1.2 = pq.2.2), g pq) +
        (∑ pq ∈ (P ×ˢ P).filter (fun pq ↦ pq.2.2 < pq.1.2), g pq) +
        (∑ pq ∈ (P ×ˢ P).filter (fun pq ↦ pq.1.2 < pq.2.2), g pq) := by
    have hdisj1 : Disjoint ((P ×ˢ P).filter (fun pq ↦ pq.1.2 = pq.2.2))
        ((P ×ˢ P).filter (fun pq ↦ pq.2.2 < pq.1.2)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdisj2 : Disjoint (((P ×ˢ P).filter (fun pq ↦ pq.1.2 = pq.2.2)) ∪
          ((P ×ˢ P).filter (fun pq ↦ pq.2.2 < pq.1.2)))
        ((P ×ˢ P).filter (fun pq ↦ pq.1.2 < pq.2.2)) :=
      Finset.disjoint_left.mpr fun pq h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hunion : ((P ×ˢ P).filter (fun pq ↦ pq.1.2 = pq.2.2)) ∪
          ((P ×ˢ P).filter (fun pq ↦ pq.2.2 < pq.1.2)) ∪
          ((P ×ˢ P).filter (fun pq ↦ pq.1.2 < pq.2.2)) = P ×ˢ P := by
      ext pq; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro h; rcases lt_trichotomy pq.1.2 pq.2.2 with hlt | heq | hgt
        · exact Or.inr ⟨h, hlt⟩
        · exact Or.inl (Or.inl ⟨h, heq⟩)
        · exact Or.inl (Or.inr ⟨h, hgt⟩)
    rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]
  have hsymm :
      (∑ pq ∈ (P ×ˢ P).filter (fun pq ↦ pq.1.2 < pq.2.2), g pq) =
        ∑ pq ∈ (P ×ˢ P).filter (fun pq ↦ pq.2.2 < pq.1.2), g pq :=
    Finset.sum_bij (fun pq _ ↦ (pq.2, pq.1))
      (fun pq hpq ↦ by
        rcases Finset.mem_filter.mp hpq with ⟨hp, hlt⟩
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩)
      (fun _ _ _ _ h ↦ by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1)
      (fun pq hpq ↦ by
        rcases Finset.mem_filter.mp hpq with ⟨hp, hlt⟩
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        exact ⟨(pq.2, pq.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩, rfl⟩)
      fun pq _ ↦ by
        dsimp [g]
        by_cases h : pq.1.1 + 2 * pq.1.2 = pq.2.1 + 2 * pq.2.2
        · rw [ite_eq_left h.symm, ite_eq_left h, mul_comm]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  have hdiag :
      (∑ pq ∈ (P ×ˢ P).filter (fun pq ↦ pq.1.2 = pq.2.2), g pq) =
        (∑ k ∈ Ir, cosCoeff r a k * cosCoeff r a (k + ((0 : ℕ) : ℤ))) *
          (∑ m ∈ IR, cosCoeff R₀ b m * cosCoeff R₀ b (m + ((0 : ℕ) : ℤ))) := by
    rw [Finset.sum_filter, Finset.sum_product]
    have hrw : ∀ p q : ℤ × ℤ,
        (if p.2 = q.2 then g (p, q) else 0) = if q = p then f p * f p else 0 := fun p q ↦ by
      dsimp [g]
      by_cases h1 : p.2 = q.2 <;> by_cases h2 : q = p
      · subst h2; simp
      · have hne : p.1 + 2 * p.2 ≠ q.1 + 2 * q.2 := fun heq ↦
          h2 (Prod.ext (by omega) h1.symm)
        rw [ite_eq_left h1, ite_eq_right hne, ite_eq_right h2]
      · subst h2; exact absurd rfl h1
      · simp [h1, h2]
    simp_rw [hrw]
    have hsum_p : ∀ p ∈ P, (∑ q ∈ P, if q = p then f p * f p else 0) = f p * f p :=
      fun p hp ↦ by rw [Finset.sum_ite_eq' P p, ite_eq_left hp]
    rw [Finset.sum_congr rfl hsum_p]
    simp only [Nat.cast_zero, add_zero, P, Finset.sum_product, f]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have hoff :
      (∑ pq ∈ (P ×ˢ P).filter (fun pq ↦ pq.2.2 < pq.1.2), g pq) ≤
        ∑ s ∈ Finset.Icc 1 (2 * R₀),
          (∑ k ∈ Ir, cosCoeff r a k * cosCoeff r a (k + ((2 * s : ℕ) : ℤ))) *
            (∑ m ∈ IR, cosCoeff R₀ b m * cosCoeff R₀ b (m + (s : ℤ))) := by
    let F := (P ×ˢ P).filter (fun pq ↦
      pq.2.2 < pq.1.2 ∧ pq.1.1 + 2 * pq.1.2 = pq.2.1 + 2 * pq.2.2)
    have hF_eq : (∑ pq ∈ (P ×ˢ P).filter (fun pq ↦ pq.2.2 < pq.1.2), g pq) =
        ∑ pq ∈ F, f pq.1 * f pq.2 := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      dsimp [g]
      by_cases h1 : pq.2.2 < pq.1.2 <;> by_cases h2 : pq.1.1 + 2 * pq.1.2 = pq.2.1 + 2 * pq.2.2
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1]
      · simp [h1]
    rw [hF_eq]
    let φ : (ℤ × ℤ) × (ℤ × ℤ) → ℕ × (ℤ × ℤ) := fun pq ↦
      ((pq.1.2 - pq.2.2).toNat, (pq.1.1, pq.2.2))
    let T := Finset.Icc 1 (2 * R₀) ×ˢ (Ir ×ˢ IR)
    let H : ℕ × (ℤ × ℤ) → ℝ := fun t ↦
      (cosCoeff r a t.2.1 * cosCoeff r a (t.2.1 + ((2 * t.1 : ℕ) : ℤ))) *
        (cosCoeff R₀ b t.2.2 * cosCoeff R₀ b (t.2.2 + (t.1 : ℤ)))
    have hmaps : ∀ pq ∈ F, φ pq ∈ T := fun pq hpq ↦ by
      rcases Finset.mem_filter.mp hpq with ⟨hpqP, hlt, _⟩
      rcases Finset.mem_product.mp hpqP with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hp1 with ⟨hp11, hp12⟩
      rcases Finset.mem_product.mp hp2 with ⟨_, hp22⟩
      have hp12' := Finset.mem_Icc.mp (show pq.1.2 ∈ Finset.Icc (-(R₀ : ℤ)) R₀ from hp12)
      have hp22' := Finset.mem_Icc.mp (show pq.2.2 ∈ Finset.Icc (-(R₀ : ℤ)) R₀ from hp22)
      have hpos : 1 ≤ (pq.1.2 - pq.2.2).toNat := by omega
      have hle : (pq.1.2 - pq.2.2).toNat ≤ 2 * R₀ :=
        Int.toNat_le.mpr (by push_cast; omega)
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩,
        Finset.mem_product.mpr ⟨hp11, hp22⟩⟩
    have hinj : Set.InjOn φ F := fun pq₁ hpq₁ pq₂ hpq₂ heq ↦ by
      rcases Finset.mem_filter.mp hpq₁ with ⟨_, hlt₁, hline₁⟩
      rcases Finset.mem_filter.mp hpq₂ with ⟨_, hlt₂, hline₂⟩
      simp only [φ, Prod.mk.injEq] at heq
      rcases heq with ⟨hs_eq, hk_eq, hm_eq⟩
      have hd₁ : pq₁.1.2 - pq₁.2.2 = pq₂.1.2 - pq₂.2.2 := by omega
      ext <;> omega
    have himg_le : ∑ pq ∈ F, f pq.1 * f pq.2 ≤ ∑ t ∈ T, H t := by
      have hterm_eq : ∀ pq ∈ F, f pq.1 * f pq.2 = H (φ pq) := fun pq hpq ↦ by
        rcases Finset.mem_filter.mp hpq with ⟨_, hlt, hline⟩
        dsimp [φ, H, f]
        have h1 : cosCoeff R₀ b pq.1.2 = cosCoeff R₀ b ((φ pq).2.2 + ((φ pq).1 : ℤ)) := by
          dsimp [φ]; congr 1; omega
        have h2 : cosCoeff r a pq.2.1 =
            cosCoeff r a ((φ pq).2.1 + ((2 * (φ pq).1 : ℕ) : ℤ)) := by
          dsimp [φ]; congr 1; omega
        dsimp [φ, H, f] at h1 h2 ⊢; rw [h1, h2]; ring
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmaps) fun _ _ _ ↦ ?_
      exact mul_nonneg (mul_nonneg (cosCoeff_nonneg r ha _) (cosCoeff_nonneg r ha _))
        (mul_nonneg (cosCoeff_nonneg R₀ hb _) (cosCoeff_nonneg R₀ hb _))
    refine himg_le.trans_eq ?_
    dsimp [T, H]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_product, Finset.sum_mul_sum]
  have hbound :
      ∑ pq ∈ P ×ˢ P, g pq ≤
        Real.exp (a ^ 2) * Real.exp (b ^ 2) *
          ∑ s ∈ Finset.range (2 * R₀ + 1), (a ^ 2 * b) ^ s / (s.factorial : ℝ) := by
    have hdiag_le :
        (∑ k ∈ Ir, cosCoeff r a k * cosCoeff r a (k + ((0 : ℕ) : ℤ))) *
            (∑ m ∈ IR, cosCoeff R₀ b m * cosCoeff R₀ b (m + ((0 : ℕ) : ℤ))) ≤
          Real.exp (a ^ 2) * Real.exp (b ^ 2) * ((a ^ 2 * b) ^ 0 / ((0 : ℕ).factorial : ℝ)) := by
      have ha0 := sum_cosCoeff_mul_cosCoeff_shift_le r 0 ha
      have hb0 := sum_cosCoeff_mul_cosCoeff_shift_le R₀ 0 hb
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one] at ha0 hb0 ⊢
      exact mul_le_mul ha0 hb0 (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (cosCoeff_nonneg R₀ hb _) (cosCoeff_nonneg R₀ hb _)) (Real.exp_pos _).le
    have hoff_le :
        2 * ∑ s ∈ Finset.Icc 1 (2 * R₀),
            (∑ k ∈ Ir, cosCoeff r a k * cosCoeff r a (k + ((2 * s : ℕ) : ℤ))) *
              (∑ m ∈ IR, cosCoeff R₀ b m * cosCoeff R₀ b (m + (s : ℤ))) ≤
          Real.exp (a ^ 2) * Real.exp (b ^ 2) *
            ∑ s ∈ Finset.Icc 1 (2 * R₀), (a ^ 2 * b) ^ s / (s.factorial : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have ha_s := sum_cosCoeff_mul_cosCoeff_shift_le r (2 * s) ha
      have hb_s := sum_cosCoeff_mul_cosCoeff_shift_le R₀ s hb
      have hprod_le :
          (∑ k ∈ Ir, cosCoeff r a k * cosCoeff r a (k + ((2 * s : ℕ) : ℤ))) *
              (∑ m ∈ IR, cosCoeff R₀ b m * cosCoeff R₀ b (m + (s : ℤ))) ≤
            (a ^ (2 * s) / ((2 * s).factorial : ℝ) * Real.exp (a ^ 2)) *
              (b ^ s / (s.factorial : ℝ) * Real.exp (b ^ 2)) :=
        mul_le_mul ha_s hb_s (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
          (cosCoeff_nonneg R₀ hb _) (cosCoeff_nonneg R₀ hb _)) (by positivity)
      have h2fac : (2 : ℝ) ≤ ((2 * s).factorial : ℝ) := by
        exact_mod_cast (by
          calc 2 = (2 : ℕ).factorial := by decide
            _ ≤ (2 * s).factorial := Nat.factorial_le (by omega))
      have h2_le : 2 / ((2 * s).factorial : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr h2fac
      calc 2 * ((∑ k ∈ Ir, cosCoeff r a k * cosCoeff r a (k + ((2 * s : ℕ) : ℤ))) *
              (∑ m ∈ IR, cosCoeff R₀ b m * cosCoeff R₀ b (m + (s : ℤ))))
          ≤ 2 * ((a ^ (2 * s) / ((2 * s).factorial : ℝ) * Real.exp (a ^ 2)) *
              (b ^ s / (s.factorial : ℝ) * Real.exp (b ^ 2))) := by linarith
        _ = (Real.exp (a ^ 2) * Real.exp (b ^ 2) * ((a ^ 2 * b) ^ s / (s.factorial : ℝ))) *
              (2 / ((2 * s).factorial : ℝ)) := by
            rw [mul_pow, ← pow_mul, mul_comm 2 s]; ring
        _ ≤ (Real.exp (a ^ 2) * Real.exp (b ^ 2) * ((a ^ 2 * b) ^ s / (s.factorial : ℝ))) *
              1 := mul_le_mul_of_nonneg_left h2_le (by positivity)
        _ = Real.exp (a ^ 2) * Real.exp (b ^ 2) * ((a ^ 2 * b) ^ s / (s.factorial : ℝ)) := by ring
    have hrange_split :
        ∑ s ∈ Finset.range (2 * R₀ + 1), (a ^ 2 * b) ^ s / (s.factorial : ℝ) =
          (a ^ 2 * b) ^ 0 / ((0 : ℕ).factorial : ℝ) +
            ∑ s ∈ Finset.Icc 1 (2 * R₀), (a ^ 2 * b) ^ s / (s.factorial : ℝ) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * R₀ + 1),
        show Finset.Ico 1 (2 * R₀ + 1) = Finset.Icc 1 (2 * R₀) by ext; simp]
    calc ∑ pq ∈ P ×ˢ P, g pq
        = (∑ pq ∈ (P ×ˢ P).filter (fun pq ↦ pq.1.2 = pq.2.2), g pq) +
            2 * ∑ pq ∈ (P ×ˢ P).filter (fun pq ↦ pq.2.2 < pq.1.2), g pq := by
          rw [hsplit, hsymm]; ring
      _ ≤ (∑ k ∈ Ir, cosCoeff r a k * cosCoeff r a (k + ((0 : ℕ) : ℤ))) *
              (∑ m ∈ IR, cosCoeff R₀ b m * cosCoeff R₀ b (m + ((0 : ℕ) : ℤ))) +
            2 * ∑ s ∈ Finset.Icc 1 (2 * R₀),
              (∑ k ∈ Ir, cosCoeff r a k * cosCoeff r a (k + ((2 * s : ℕ) : ℤ))) *
                (∑ m ∈ IR, cosCoeff R₀ b m * cosCoeff R₀ b (m + (s : ℤ))) := by
          linarith [hdiag, hoff]
      _ ≤ Real.exp (a ^ 2) * Real.exp (b ^ 2) * ((a ^ 2 * b) ^ 0 / ((0 : ℕ).factorial : ℝ)) +
            Real.exp (a ^ 2) * Real.exp (b ^ 2) *
              ∑ s ∈ Finset.Icc 1 (2 * R₀), (a ^ 2 * b) ^ s / (s.factorial : ℝ) := by
          linarith [hdiag_le, hoff_le]
      _ = Real.exp (a ^ 2) * Real.exp (b ^ 2) *
            ∑ s ∈ Finset.range (2 * R₀ + 1), (a ^ 2 * b) ^ s / (s.factorial : ℝ) := by
          rw [hrange_split]; ring
  rw [hsq_eq]
  refine hbound.trans ?_
  calc Real.exp (a ^ 2) * Real.exp (b ^ 2) *
          ∑ s ∈ Finset.range (2 * R₀ + 1), (a ^ 2 * b) ^ s / (s.factorial : ℝ)
      ≤ Real.exp (a ^ 2) * Real.exp (b ^ 2) * Real.exp (a ^ 2 * b) :=
        mul_le_mul_of_nonneg_left
          (Real.sum_le_exp_of_nonneg (mul_nonneg (sq_nonneg a) hb) (2 * R₀ + 1))
          (by positivity)
    _ = Real.exp (a ^ 2 + a ^ 2 * b + b ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end CosineDiagonalBounds

/-! ### Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for `harperWeight`: `0 < harperWeight 4 2 ∧ harperWeight 4 2 ≤ 1`. -/
theorem harperWeight_four_two : 0 < harperWeight 4 2 ∧ harperWeight 4 2 ≤ 1 :=
  ⟨harperWeight_pos (by norm_num) (by norm_num) (by norm_num),
    harperWeight_le_one (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for `cosCoeff`: `cosCoeff 1 2 1 = 1 ∧ cosCoeff 1 2 0 = 2`. -/
theorem cosCoeff_one_two_one : cosCoeff 1 2 1 = 1 ∧ cosCoeff 1 2 0 = 2 := by
  have hr : Finset.range 2 ×ˢ Finset.range 2 = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
  rw [cosCoeff_def, cosCoeff_def, hr]
  have hf1 : ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℕ × ℕ)).filter
      (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = 1) = {(1, 0)} := by decide
  have hf0 : ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℕ × ℕ)).filter
      (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = 0) = {(0, 0), (1, 1)} := by decide
  rw [hf1, hf0, Finset.sum_singleton, Finset.sum_pair (by decide)]
  norm_num

/-- Non-vacuity witness for `coupledCosCoeff`:
`coupledCosCoeff 1 1 2 2 0 = 4 ∧ coupledCosCoeff 1 1 2 2 1 = 3`. -/
theorem coupledCosCoeff_one_one_two_two_zero :
    coupledCosCoeff 1 1 2 2 0 = 4 ∧ coupledCosCoeff 1 1 2 2 1 = 3 := by
  have hm1 : cosCoeff 1 2 (-1) = 1 := by
    have hr : Finset.range 2 ×ˢ Finset.range 2 = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
    have hf : ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℕ × ℕ)).filter
        (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = -1) = {(0, 1)} := by decide
    rw [cosCoeff_def, hr, hf, Finset.sum_singleton]; norm_num
  have hI : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [coupledCosCoeff_def, coupledCosCoeff_def, hI]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true]
  rw [hm1, cosCoeff_one_two_one.1, cosCoeff_one_two_one.2]
  norm_num

end NonVacuityWitnesses

end AnalyticNumberTheory
