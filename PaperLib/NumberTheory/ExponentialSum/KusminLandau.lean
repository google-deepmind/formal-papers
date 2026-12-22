module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smooth Derivative Scales, Discrete Kusmin--Landau, and Second-Derivative Bounds

This module establishes the smooth derivative-scale interface and the discrete Kusmin--Landau and
van der Corput second-derivative bounds in `CircleMethod`:

- **Smooth derivative-scale condition** (`CircleMethod.HasSmoothDerivScale`,
  `CircleMethod.hasSmoothDerivScale_def`, `CircleMethod.hasSmoothDerivScale_iff`,
  `CircleMethod.hasSmoothDerivScale_log`, `CircleMethod.not_hasSmoothDerivScale_const`): $C^\infty$
  phases on $[B, B + h]$ whose derivatives satisfy $c_1(j) A B^{1 - j} \le |g^{(j)}(x)| \le
  c_2(j) A B^{1 - j}$.
- **Discrete Kusmin--Landau inequality** (`CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau`):
  for phases with monotonic forward differences lying in $[k + \theta, k + 1 - \theta]$ with
  $\theta \in (0, 1/2]$, the exponential sum over $(M, N]$ is bounded by $1 + 1/\theta$.
- **Van der Corput's $(1/2, 1/2)$ theorem**
  (`CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale`): for any smooth phase on
  $[B, B + h]$ ($B \ge 1$, $1 \le h \le B$, $A > 0$) satisfying `HasSmoothDerivScale`, the sum of
  $e(g(n))$ over $\lfloor B \rfloor < n \le \lfloor B + h \rfloor$ is bounded by
  $C (A^{1/2} B^{1/2} + A^{-1})$ with an explicit constant $C$ depending only on
  $c_1(1), c_2(1), c_1(2), c_2(2)$.

## Main declarations

- `CircleMethod.HasSmoothDerivScale`, `CircleMethod.hasSmoothDerivScale_def`,
  `CircleMethod.hasSmoothDerivScale_iff`: smooth derivative-scale predicate and unfolding API.
- `CircleMethod.hasSmoothDerivScale_log`, `CircleMethod.not_hasSmoothDerivScale_const`: positive
  logarithmic and negative constant witnesses for `HasSmoothDerivScale`.
- `CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau`: discrete Kusmin--Landau exponential sum
  bound.
- `CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale`: van der Corput's $(1/2, 1/2)$
  second-derivative exponential sum bound.
-/

public section

namespace CircleMethod

/-! ### Smooth derivative-scale condition -/

section SmoothScale

/-- Smooth derivative-scale condition on $[B, B + h]$: $g$ is $C^\infty$ on $[B, B + h]$ and for
every $j \ge 1$ and $x \in [B, B + h]$,
$c_1(j) A B^{1 - j} \le |g^{(j)}(x)| \le c_2(j) A B^{1 - j}$ with $0 < c_1(j) \le c_2(j)$. -/
def HasSmoothDerivScale (g : ℝ → ℝ) (B h A : ℝ) (c₁ c₂ : ℕ → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧ ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j ∧
    ∀ x ∈ Set.Icc B (B + h), c₁ j * (A * B ^ (1 - (j : ℤ))) ≤ |iteratedDeriv j g x| ∧
      |iteratedDeriv j g x| ≤ c₂ j * (A * B ^ (1 - (j : ℤ)))

/-- Definitional equality for `CircleMethod.HasSmoothDerivScale`. -/
theorem hasSmoothDerivScale_def (g : ℝ → ℝ) (B h A : ℝ) (c₁ c₂ : ℕ → ℝ) :
    HasSmoothDerivScale g B h A c₁ c₂ =
      (ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧ ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j ∧
        ∀ x ∈ Set.Icc B (B + h), c₁ j * (A * B ^ (1 - (j : ℤ))) ≤ |iteratedDeriv j g x| ∧
          |iteratedDeriv j g x| ≤ c₂ j * (A * B ^ (1 - (j : ℤ)))) := by rfl

/-- Unfolding equivalence for `CircleMethod.HasSmoothDerivScale`. -/
@[simp, grind =]
theorem hasSmoothDerivScale_iff {g : ℝ → ℝ} {B h A : ℝ} {c₁ c₂ : ℕ → ℝ} :
    HasSmoothDerivScale g B h A c₁ c₂ ↔
      ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧ ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j ∧
        ∀ x ∈ Set.Icc B (B + h), c₁ j * (A * B ^ (1 - (j : ℤ))) ≤ |iteratedDeriv j g x| ∧
          |iteratedDeriv j g x| ≤ c₂ j * (A * B ^ (1 - (j : ℤ))) := by rfl

/-- Positive witness for `CircleMethod.HasSmoothDerivScale`: $\log x$ on $[1, 2]$ satisfies the
smooth derivative-scale bounds with $B = h = A = 1$, $c_1(j) = (j - 1)!/2^j$, and
$c_2(j) = (j - 1)!$. -/
theorem hasSmoothDerivScale_log :
    HasSmoothDerivScale Real.log 1 1 1
      (fun j ↦ ((j - 1).factorial : ℝ) / (2 : ℝ) ^ j)
      (fun j ↦ ((j - 1).factorial : ℝ)) := by
  rw [hasSmoothDerivScale_iff]
  refine ⟨fun x hx ↦
      (Real.contDiffAt_log.mpr (by rw [Set.mem_Icc] at hx; linarith)).contDiffWithinAt,
    fun j hj ↦ ?_⟩
  have hfac_pos : (0 : ℝ) < ((j - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (j - 1))
  refine ⟨div_pos hfac_pos (by positivity), div_le_self hfac_pos.le (one_le_pow₀ (by norm_num)),
    fun x hx ↦ ?_⟩
  rw [Set.mem_Icc] at hx
  have hx_pos : 0 < x := by linarith
  rw [Real.iteratedDeriv_log hj x, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hfac_pos, abs_of_pos (pow_pos hx_pos _), one_zpow, mul_one, mul_one, one_mul]
  exact ⟨div_le_div_of_nonneg_left hfac_pos.le (pow_pos hx_pos _)
      (pow_le_pow_left₀ hx_pos.le (by linarith) j),
    div_le_self hfac_pos.le (one_le_pow₀ hx.1)⟩

/-- Negative witness for `CircleMethod.HasSmoothDerivScale`: no constant function satisfies the
smooth derivative-scale condition on any nonempty interval $[B, B + h]$ ($h \ge 0$, $A > 0$). -/
theorem not_hasSmoothDerivScale_const {B h A c : ℝ} {c₁ c₂ : ℕ → ℝ} (hh : 0 ≤ h) (hA : 0 < A) :
    ¬ HasSmoothDerivScale (fun _ ↦ c) B h A c₁ c₂ := by
  intro hscale
  rw [hasSmoothDerivScale_iff] at hscale
  obtain ⟨hc1, _, hbound⟩ := hscale.2 1 le_rfl
  have hlo := (hbound B ⟨le_rfl, by linarith⟩).1
  rw [show iteratedDeriv 1 (fun _ : ℝ ↦ c) B = 0 by simp [iteratedDeriv_succ], abs_zero] at hlo
  simp only [Nat.cast_one, sub_self, zpow_zero, mul_one] at hlo
  linarith [mul_pos hc1 hA]

end SmoothScale

/-! ### Discrete Kusmin--Landau inequality and van der Corput's $(1/2, 1/2)$ theorem -/

section KusminLandau

private lemma norm_inv_stdExp_sub_one_diff_eq {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : d₂ < 1) (hle : d₁ ≤ d₂) :
    ‖1 / (stdExp d₁ - 1) - 1 / (stdExp d₂ - 1)‖ =
      Real.cos (Real.pi * d₁) / (2 * Real.sin (Real.pi * d₁)) -
        Real.cos (Real.pi * d₂) / (2 * Real.sin (Real.pi * d₂)) := by
  have hsin1_pos : 0 < Real.sin (Real.pi * d₁) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hd₁) (by nlinarith [Real.pi_pos])
  have hsin2_pos : 0 < Real.sin (Real.pi * d₂) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le hd₁ hle))
      (by nlinarith [Real.pi_pos])
  have hexp_inv : ∀ d : ℝ, 0 < Real.sin (Real.pi * d) →
      1 / (stdExp d - 1) = (-(1 / 2 : ℝ) : ℂ) -
        Complex.I * ((Real.cos (Real.pi * d) / (2 * Real.sin (Real.pi * d)) : ℝ) : ℂ) := by
    intro d hsin
    set s : ℝ := Real.sin (Real.pi * d)
    set c : ℝ := Real.cos (Real.pi * d)
    have hne : stdExp d - 1 ≠ 0 := by
      intro hz
      have h0 : ‖stdExp d - 1‖ = 0 := by rw [hz, norm_zero]
      rw [show stdExp d = Complex.exp (Complex.I * ((2 * Real.pi * d : ℝ) : ℂ)) by
        rw [stdExp_def]; push_cast; ring_nf,
        Complex.norm_exp_I_mul_ofReal_sub_one,
        show 2 * Real.pi * d / 2 = Real.pi * d by ring, Real.norm_eq_abs, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hsin] at h0
      linarith
    rw [div_eq_iff hne]
    have hcis : stdExp d = ((c ^ 2 - s ^ 2 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I := by
      rw [stdExp_def, show (2 * Real.pi * Complex.I * d : ℂ) =
        ((2 * Real.pi * d : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I,
        show 2 * Real.pi * d = 2 * (Real.pi * d) by ring, Real.cos_two_mul', Real.sin_two_mul]
    have hpyth : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi * d)
    have hre : (-(1 / 2 : ℝ)) * (c ^ 2 - s ^ 2 - 1) + (c / (2 * s)) * (2 * s * c) = 1 := by
      field_simp [hsin.ne']; nlinarith [hpyth]
    have him : (-(1 / 2 : ℝ)) * (2 * s * c) - (c / (2 * s)) * (c ^ 2 - s ^ 2 - 1) = 0 := by
      field_simp [hsin.ne']; linear_combination -c * hpyth
    rw [hcis, show ((c ^ 2 - s ^ 2 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I - 1 =
      ((c ^ 2 - s ^ 2 - 1 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show ((-(1 / 2 : ℝ) : ℂ) - Complex.I * ((c / (2 * s) : ℝ) : ℂ)) *
          (((c ^ 2 - s ^ 2 - 1 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I) =
        ((-(1 / 2 : ℝ)) * (c ^ 2 - s ^ 2 - 1) : ℝ) -
          ((c / (2 * s)) * (2 * s * c) : ℝ) * Complex.I ^ 2 +
          (((-(1 / 2 : ℝ)) * (2 * s * c) - (c / (2 * s)) * (c ^ 2 - s ^ 2 - 1) : ℝ) : ℂ) *
            Complex.I by push_cast; ring,
      Complex.I_sq, him, Complex.ofReal_zero, zero_mul, add_zero, mul_neg_one, sub_neg_eq_add,
      ← Complex.ofReal_add, hre, Complex.ofReal_one]
  have hsub : 1 / (stdExp d₁ - 1) - 1 / (stdExp d₂ - 1) =
      -Complex.I * ((Real.cos (Real.pi * d₁) / (2 * Real.sin (Real.pi * d₁)) -
        Real.cos (Real.pi * d₂) / (2 * Real.sin (Real.pi * d₂)) : ℝ) : ℂ) := by
    rw [hexp_inv d₁ hsin1_pos, hexp_inv d₂ hsin2_pos]; push_cast; ring
  have hanti : Real.cos (Real.pi * d₂) / (2 * Real.sin (Real.pi * d₂)) ≤
      Real.cos (Real.pi * d₁) / (2 * Real.sin (Real.pi * d₁)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hadd : Real.sin (Real.pi * (d₂ - d₁)) =
        Real.sin (Real.pi * d₂) * Real.cos (Real.pi * d₁) -
          Real.cos (Real.pi * d₂) * Real.sin (Real.pi * d₁) := by
      rw [show Real.pi * (d₂ - d₁) = Real.pi * d₂ - Real.pi * d₁ by ring, Real.sin_sub]
    have hsin_diff : 0 ≤ Real.sin (Real.pi * (d₂ - d₁)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hle))
        (by nlinarith [Real.pi_pos])
    linarith
  rw [hsub, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hanti)]

private lemma distInt_eq_self_of_mem_Ioo {u : ℝ} (hu0 : 0 < u) (hu_half : u ≤ 1 / 2) :
    Real.distInt u = u := by
  refine le_antisymm (by simpa [abs_of_pos hu0] using Real.distInt_le_abs_sub_int u 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq u
  rw [hm]
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    rw [abs_of_pos (by linarith)]; linarith
  · simp [abs_of_pos hu0]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
    rw [abs_of_neg (by linarith)]; linarith

private lemma abs_cot_half_le_inv_four_distInt {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    |Real.cos (Real.pi * d) / (2 * Real.sin (Real.pi * d))| ≤ 1 / (4 * Real.distInt d) := by
  have hsin_pos : 0 < Real.sin (Real.pi * d) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hd0) (by nlinarith [Real.pi_pos])
  rcases le_or_gt d (1 / 2) with hlo | hhi
  · have hcos_nn : 0 ≤ Real.cos (Real.pi * d) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hsin_ge : 2 * d ≤ Real.sin (Real.pi * d) := by
      have h1 := Real.mul_le_sin (x := Real.pi * d) (by positivity) (by nlinarith [Real.pi_pos])
      rwa [show 2 / Real.pi * (Real.pi * d) = 2 * d by field_simp [Real.pi_ne_zero]] at h1
    rw [abs_of_nonneg (div_nonneg hcos_nn (by positivity)), distInt_eq_self_of_mem_Ioo hd0 hlo]
    calc Real.cos (Real.pi * d) / (2 * Real.sin (Real.pi * d))
        ≤ 1 / (2 * Real.sin (Real.pi * d)) :=
          div_le_div_of_nonneg_right (Real.cos_le_one _) (by positivity)
      _ ≤ 1 / (4 * d) := one_div_le_one_div_of_le (by positivity) (by linarith)
  · set u : ℝ := 1 - d
    have hu0 : 0 < u := by dsimp [u]; linarith
    have hu_half : u ≤ 1 / 2 := by dsimp [u]; linarith
    have hcos_eq : Real.cos (Real.pi * d) = -Real.cos (Real.pi * u) := by
      rw [show Real.pi * d = Real.pi - Real.pi * u by dsimp [u]; ring, Real.cos_pi_sub]
    have hsin_eq : Real.sin (Real.pi * d) = Real.sin (Real.pi * u) := by
      rw [show Real.pi * d = Real.pi - Real.pi * u by dsimp [u]; ring, Real.sin_pi_sub]
    have hcos_u_nn : 0 ≤ Real.cos (Real.pi * u) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hsin_ge : 2 * u ≤ Real.sin (Real.pi * u) := by
      have h1 := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith [Real.pi_pos])
      rwa [show 2 / Real.pi * (Real.pi * u) = 2 * u by field_simp [Real.pi_ne_zero]] at h1
    have hdist : Real.distInt d = u := by
      rw [show Real.distInt d = Real.distInt u by
        dsimp [u]; rw [← Real.distInt_neg (1 - d), neg_sub, Real.distInt_sub_one]]
      exact distInt_eq_self_of_mem_Ioo hu0 hu_half
    rw [hcos_eq, hsin_eq, neg_div, abs_neg,
      abs_of_nonneg (div_nonneg hcos_u_nn (by linarith [hsin_eq])), hdist]
    calc Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u))
        ≤ 1 / (2 * Real.sin (Real.pi * u)) :=
          div_le_div_of_nonneg_right (Real.cos_le_one _) (by linarith [hsin_eq])
      _ ≤ 1 / (4 * u) := one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **Discrete Kusmin--Landau inequality**: if the forward differences
$\Delta(n) = \varphi(n + 1) - \varphi(n)$ on $M < n < N$ are monotonic and lie in
$[k + \theta, k + 1 - \theta]$ for some integer $k \in \mathbb{Z}$ and $\theta \in (0, 1/2]$, then
$$\left|\sum_{M < n \le N} e(\varphi(n))\right| \le 1 + \frac{1}{\theta}.$$ -/
theorem norm_sum_Ioc_stdExp_le_kusminLandau {M N : ℕ} {φ : ℕ → ℝ} {k : ℤ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hrange : ∀ n ∈ Finset.Ico (M + 1) N,
      (k : ℝ) + θ ≤ φ (n + 1) - φ n ∧ φ (n + 1) - φ n ≤ (k : ℝ) + 1 - θ)
    (hmono : (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → φ (n₁ + 1) - φ n₁ ≤ φ (n₂ + 1) - φ n₂) ∨
      (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → φ (n₂ + 1) - φ n₂ ≤ φ (n₁ + 1) - φ n₁)) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤ 1 + 1 / θ := by
  by_cases hMN : N ≤ M + 1
  · have hsub : Finset.Ioc M N ⊆ {M + 1} := fun n hn ↦ by
      rw [Finset.mem_Ioc] at hn; rw [Finset.mem_singleton]; omega
    calc ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖
        ≤ ((Finset.Ioc M N).card : ℝ) := (norm_sum_le _ _).trans_eq (by simp)
      _ ≤ 1 := by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      _ ≤ 1 + 1 / θ := le_add_of_nonneg_right (by positivity)
  push Not at hMN
  set d : ℕ → ℝ := fun n ↦ φ (n + 1) - φ n - k
  have hd_mem : ∀ n ∈ Finset.Ico (M + 1) N, θ ≤ d n ∧ d n ≤ 1 - θ := fun n hn ↦ by
    have h := hrange n hn; dsimp [d]; exact ⟨by linarith, by linarith⟩
  have hd_dist : ∀ n ∈ Finset.Ico (M + 1) N, θ ≤ Real.distInt (d n) := fun n hn ↦ by
    obtain ⟨h1, h2⟩ := hd_mem n hn
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (d n)
    rw [hm]
    rcases lt_trichotomy m 0 with hneg | rfl | hpos
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      rw [abs_of_pos (by linarith)]; linarith
    · simp only [Int.cast_zero, sub_zero, abs_of_pos (lt_of_lt_of_le hθ0 h1)]; exact h1
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
      rw [abs_of_neg (by linarith)]; linarith
  have hexp_ne : ∀ n ∈ Finset.Ico (M + 1) N, stdExp (d n) - 1 ≠ 0 := fun n hn hz ↦ by
    have h4 := four_mul_distInt_le_norm_stdExp_sub_one (d n)
    rw [hz, norm_zero] at h4; linarith [hd_dist n hn]
  have hstep_id : ∀ n ∈ Finset.Ico (M + 1) N,
      stdExp (φ n) = (stdExp (φ (n + 1)) - stdExp (φ n)) * (1 / (stdExp (d n) - 1)) :=
    fun n hn ↦ by
      have hshift : stdExp (φ (n + 1)) = stdExp (φ n) * stdExp (d n) := by
        rw [← stdExp_add, show φ n + d n = φ (n + 1) - (k : ℝ) by dsimp [d]; ring,
          stdExp_sub_intCast]
      rw [hshift, ← mul_sub_one, mul_assoc, mul_one_div_cancel (hexp_ne n hn), mul_one]
  set w : ℕ → ℂ := fun n ↦ 1 / (stdExp (d n) - 1)
  have hw_norm : ∀ n ∈ Finset.Ico (M + 1) N, ‖w n‖ ≤ 1 / (4 * θ) := fun n hn ↦ by
    dsimp [w]; rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul_of_nonneg_left (hd_dist n hn) (by positivity)).trans
        (four_mul_distInt_le_norm_stdExp_sub_one (d n)))
  set L : ℕ := N - 1
  have hML : M + 1 ≤ L := by omega
  have hNL : N = L + 1 := by omega
  have hIco_eq : Finset.Ico (M + 1) N = Finset.Icc (M + 1) L := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have habel : ∀ K : ℕ, M + 1 ≤ K →
      ∑ n ∈ Finset.Icc (M + 1) K, (stdExp (φ (n + 1)) - stdExp (φ n)) * w n =
        stdExp (φ (K + 1)) * w K - stdExp (φ (M + 1)) * w (M + 1) -
          ∑ n ∈ Finset.Ico (M + 1) K, stdExp (φ (n + 1)) * (w (n + 1) - w n) := by
    intro K hK; induction K with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = M
      · subst hr; simp [sub_zero]; ring
      · rw [show Finset.Icc (M + 1) (r + 1) = insert (r + 1) (Finset.Icc (M + 1) r) by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih (by omega),
          show Finset.Ico (M + 1) (r + 1) = insert r (Finset.Ico (M + 1) r) by
          ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]; ring
  rw [show Finset.Ioc M N = insert N (Finset.Icc (M + 1) L) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp; omega),
    Finset.sum_congr rfl (fun n hn ↦ hstep_id n (hIco_eq ▸ hn)), habel L hML, ← hNL]
  set cotHalf : ℕ → ℝ := fun n ↦ Real.cos (Real.pi * d n) / (2 * Real.sin (Real.pi * d n))
  have hcot_abs : ∀ n ∈ Finset.Icc (M + 1) L, |cotHalf n| ≤ 1 / (4 * θ) := fun n hn ↦ by
    have hn' : n ∈ Finset.Ico (M + 1) N := hIco_eq ▸ hn
    obtain ⟨h1, h2⟩ := hd_mem n hn'
    exact (abs_cot_half_le_inv_four_distInt (lt_of_lt_of_le hθ0 h1) (by linarith)).trans
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (hd_dist n hn') (by positivity)))
  have htele_norm : ‖∑ n ∈ Finset.Ico (M + 1) L, stdExp (φ (n + 1)) * (w (n + 1) - w n)‖ ≤
      1 / (2 * θ) := by
    have hnorm_sum : ‖∑ n ∈ Finset.Ico (M + 1) L, stdExp (φ (n + 1)) * (w (n + 1) - w n)‖ ≤
        ∑ n ∈ Finset.Ico (M + 1) L, ‖w (n + 1) - w n‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by
        rw [norm_mul, norm_stdExp, one_mul])
    have htele_sum : ∀ K : ℕ, M + 1 ≤ K →
        (∑ n ∈ Finset.Ico (M + 1) K, (cotHalf n - cotHalf (n + 1)) =
          cotHalf (M + 1) - cotHalf K) ∧
        (∑ n ∈ Finset.Ico (M + 1) K, (cotHalf (n + 1) - cotHalf n) =
          cotHalf K - cotHalf (M + 1)) := by
      intro K hK; induction K with
      | zero => omega
      | succ r ih =>
        by_cases hr : r = M
        · subst hr; simp
        · obtain ⟨ih1, ih2⟩ := ih (by omega)
          have h2 : Finset.Ico (M + 1) (r + 1) = insert r (Finset.Ico (M + 1) r) := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih1, ih2]
          exact ⟨by ring, by ring⟩
    rcases hmono with hinc | hdec
    · have hterm_eq : ∀ n ∈ Finset.Ico (M + 1) L,
          ‖w (n + 1) - w n‖ = cotHalf n - cotHalf (n + 1) := fun n hn ↦ by
        rw [Finset.mem_Ico] at hn
        have hn1 : n ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨hn.1, by omega⟩
        have hn2 : n + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        rw [norm_sub_rev]
        exact norm_inv_stdExp_sub_one_diff_eq (lt_of_lt_of_le hθ0 (hd_mem n hn1).1)
          (by linarith [(hd_mem (n + 1) hn2).2])
          (by dsimp [d]; linarith [hinc n hn1 (n + 1) hn2 (Nat.le_succ n)])
      rw [Finset.sum_congr rfl hterm_eq, (htele_sum L hML).1] at hnorm_sum
      linarith [hcot_abs (M + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hML⟩),
        hcot_abs L (Finset.mem_Icc.mpr ⟨hML, le_rfl⟩),
        le_abs_self (cotHalf (M + 1)), neg_le_abs (cotHalf L),
        show 1 / (4 * θ) + 1 / (4 * θ) = 1 / (2 * θ) by field_simp [hθ0.ne']; ring]
    · have hterm_eq : ∀ n ∈ Finset.Ico (M + 1) L,
          ‖w (n + 1) - w n‖ = cotHalf (n + 1) - cotHalf n := fun n hn ↦ by
        rw [Finset.mem_Ico] at hn
        have hn1 : n ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨hn.1, by omega⟩
        have hn2 : n + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact norm_inv_stdExp_sub_one_diff_eq (lt_of_lt_of_le hθ0 (hd_mem (n + 1) hn2).1)
          (by linarith [(hd_mem n hn1).2])
          (by dsimp [d]; linarith [hdec n hn1 (n + 1) hn2 (Nat.le_succ n)])
      rw [Finset.sum_congr rfl hterm_eq, (htele_sum L hML).2] at hnorm_sum
      linarith [hcot_abs (M + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hML⟩),
        hcot_abs L (Finset.mem_Icc.mpr ⟨hML, le_rfl⟩),
        le_abs_self (cotHalf L), neg_le_abs (cotHalf (M + 1)),
        show 1 / (4 * θ) + 1 / (4 * θ) = 1 / (2 * θ) by field_simp [hθ0.ne']; ring]
  have hwL : ‖stdExp (φ N) * w L‖ ≤ 1 / (4 * θ) := by
    rw [norm_mul, norm_stdExp, one_mul]
    exact hw_norm L (hIco_eq ▸ Finset.mem_Icc.mpr ⟨hML, le_rfl⟩)
  have hwM : ‖stdExp (φ (M + 1)) * w (M + 1)‖ ≤ 1 / (4 * θ) := by
    rw [norm_mul, norm_stdExp, one_mul]
    exact hw_norm (M + 1) (hIco_eq ▸ Finset.mem_Icc.mpr ⟨le_rfl, hML⟩)
  have h1 := norm_add_le (stdExp (φ N))
    (stdExp (φ N) * w L - stdExp (φ (M + 1)) * w (M + 1) -
      ∑ n ∈ Finset.Ico (M + 1) L, stdExp (φ (n + 1)) * (w (n + 1) - w n))
  have h2 := norm_sub_le (stdExp (φ N) * w L - stdExp (φ (M + 1)) * w (M + 1))
    (∑ n ∈ Finset.Ico (M + 1) L, stdExp (φ (n + 1)) * (w (n + 1) - w n))
  have h3 := norm_sub_le (stdExp (φ N) * w L) (stdExp (φ (M + 1)) * w (M + 1))
  rw [norm_stdExp] at h1
  linarith [show 1 / (4 * θ) + 1 / (4 * θ) + 1 / (2 * θ) = 1 / θ by field_simp [hθ0.ne']; ring]

private lemma const_sign_of_continuousOn_Ioo {a b L U : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hL : 0 < L) (hf : ContinuousOn f (Set.Ioo a b))
    (hbd : ∀ x ∈ Set.Ioo a b, L ≤ |f x| ∧ |f x| ≤ U) :
    (∀ x ∈ Set.Ioo a b, L ≤ f x ∧ f x ≤ U) ∨
      (∀ x ∈ Set.Ioo a b, -U ≤ f x ∧ f x ≤ -L) := by
  have hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0 := fun x hx hz ↦ by
    have hlo := (hbd x hx).1; rw [hz, abs_zero] at hlo; linarith
  set x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    have hlt0 : f x < 0 := by
      by_contra! hge0
      have hgt0 : 0 < f x := lt_of_le_of_ne hge0 (hne x hx).symm
      rcases le_total x x₀ with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hx.1 hx₀.2)) ⟨hneg.le, hgt0.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hx₀.1 hx.2)) ⟨hneg.le, hgt0.le⟩
        exact hne z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    have hb := hbd x hx; rw [abs_of_neg hlt0] at hb; exact ⟨by linarith, by linarith⟩
  · refine Or.inl fun x hx ↦ ?_
    have hgt0 : 0 < f x := by
      by_contra! hle0
      have hlt0 : f x < 0 := lt_of_le_of_ne hle0 (hne x hx)
      rcases le_total x x₀ with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hx.1 hx₀.2)) ⟨hlt0.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hx₀.1 hx.2)) ⟨hlt0.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    have hb := hbd x hx; rwa [abs_of_pos hgt0] at hb

private lemma exists_second_deriv_eq_second_diff {M N m : ℕ} {g : ℝ → ℝ}
    (hm : m ∈ Finset.Ico (M + 1) (N - 1))
    (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ))) :
    ∃ c ∈ Set.Ioo (M : ℝ) (N : ℝ),
      (g ((m + 2 : ℕ) : ℝ) - g ((m + 1 : ℕ) : ℝ)) -
        (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) = deriv (deriv g) c := by
  rw [Finset.mem_Ico] at hm
  have hcd_at : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), ContDiffAt ℝ ⊤ g x :=
    fun x hx ↦ hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hcont_g : ContinuousOn g (Set.Icc (M : ℝ) (N : ℝ)) := hcd.continuousOn
  have hm_lt1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  have hm1_le_N : ((m + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show m + 2 ≤ N by omega)
  have hh_cont : ContinuousOn (fun t ↦ g (t + 1) - g t) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    (hcont_g.comp (f := fun t : ℝ ↦ t + 1) (continuous_id.add continuous_const).continuousOn
      fun y hy ↦ ⟨by linarith [hy.1, show (M : ℝ) < m by exact_mod_cast hm.1],
        by linarith [hy.2, hm1_le_N]⟩).sub (hcont_g.mono (Set.Icc_subset_Icc
          (by exact_mod_cast (show M ≤ m by omega))
          (by exact_mod_cast (show m + 1 ≤ N by omega))))
  have hh_deriv : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun x ↦ g (x + 1) - g x) (deriv g (t + 1) - deriv g t) t := fun t ht ↦ by
    have ht0 : t ∈ Set.Ioo (M : ℝ) (N : ℝ) :=
      ⟨lt_trans (by exact_mod_cast (show M < m by omega)) ht.1,
        lt_trans ht.2 (by exact_mod_cast (show m + 1 < N by omega))⟩
    have ht1 : t + 1 ∈ Set.Ioo (M : ℝ) (N : ℝ) :=
      ⟨by linarith [ht0.1], by linarith [ht.2, hm1_le_N]⟩
    exact ((((hcd_at (t + 1) ht1).differentiableAt (by simp)).hasDerivAt).comp t
      ((hasDerivAt_id t).add_const 1)).sub
        (((hcd_at t ht0).differentiableAt (by simp)).hasDerivAt) |>.congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope (fun x ↦ g (x + 1) - g x)
    (fun t ↦ deriv g (t + 1) - deriv g t) hm_lt1 hh_cont hh_deriv
  have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Ioo (M : ℝ) (N : ℝ) := fun y hy ↦
    ⟨lt_of_lt_of_le (lt_trans (by exact_mod_cast (show M < m by omega)) hξ.1) hy.1,
      lt_of_le_of_lt hy.2 (by linarith [hξ.2, hm1_le_N])⟩
  have hcont_d1 : ContinuousOn (deriv g) (Set.Icc ξ (ξ + 1)) := fun x hx ↦
    ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x (hξ_sub hx))
      (by simp)).continuousAt).continuousWithinAt
  have hdiff_d1 : DifferentiableOn ℝ (deriv g) (Set.Ioo ξ (ξ + 1)) := fun x hx ↦
    ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x (hξ_sub ⟨hx.1.le, hx.2.le⟩))
      (by simp)).differentiableAt one_ne_zero).differentiableWithinAt
  obtain ⟨c, hc, hslope2⟩ := exists_deriv_eq_slope (deriv g) (by linarith : ξ < ξ + 1)
    hcont_d1 hdiff_d1
  refine ⟨c, hξ_sub ⟨hc.1.le, hc.2.le⟩, ?_⟩
  rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hslope1
  rw [show ξ + 1 - ξ = 1 by ring, div_one] at hslope2
  rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  linarith

private lemma continuousOn_second_deriv_Ioo {M N : ℕ} {g : ℝ → ℝ}
    (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ))) :
    ContinuousOn (deriv (deriv g)) (Set.Ioo (M : ℝ) (N : ℝ)) := fun x hx ↦ by
  have h1 : ContDiffAt ℝ ⊤ (deriv g) x :=
    ContDiffAt.derivWithin (m := ⊤) (hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)) (by simp)
  exact (ContDiffAt.derivWithin (m := (1 : ℕ)) h1 (by simp)).continuousAt.continuousWithinAt

private lemma norm_sum_stdExp_inc_second_deriv {M N : ℕ} {φ Δ : ℕ → ℝ} {lam2 U2 : ℝ}
    (hMN : M + 2 < N) (hlam2 : 0 < lam2) (hU2_lt : U2 < Real.sqrt lam2)
    (hΔ_def : ∀ n, Δ n = φ (n + 1) - φ n)
    (hstep_lo : ∀ n ∈ Finset.Ico (M + 1) (N - 1), lam2 ≤ Δ (n + 1) - Δ n)
    (hstep_hi : ∀ n ∈ Finset.Ico (M + 1) (N - 1), Δ (n + 1) - Δ n ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
  have hsqrt_pos : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  set θ : ℝ := min (1 / 4) (Real.sqrt lam2 / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_quarter : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_half : θ ≤ 1 / 2 := hθ_quarter.trans (by norm_num)
  have hθ_le_sqrt : 2 * θ ≤ Real.sqrt lam2 := by
    linarith [min_le_right (1 / 4) (Real.sqrt lam2 / 2)]
  have hinv_θ_le : 1 / θ ≤ 4 + 2 / Real.sqrt lam2 := by
    rcases le_total (1 / 4) (Real.sqrt lam2 / 2) with hle | hle
    · rw [show θ = 1 / 4 from min_eq_left hle]
      have : (0 : ℝ) ≤ 2 / Real.sqrt lam2 := by positivity
      linarith
    · rw [show θ = Real.sqrt lam2 / 2 from min_eq_right hle,
        show 1 / (Real.sqrt lam2 / 2) = 2 / Real.sqrt lam2 by field_simp [hsqrt_pos.ne']]
      linarith
  have hmono_diff : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
      Δ n₁ + (d : ℝ) * lam2 ≤ Δ (n₁ + d) ∧ Δ (n₁ + d) ≤ Δ n₁ + (d : ℝ) * U2 := by
    intro d; induction d with
    | zero => intro n₁ _ _; simp
    | succ r ih =>
      intro n₁ hn₁ hn₂
      obtain ⟨ih1, ih2⟩ := ih n₁ hn₁ (by omega)
      have hmem : n₁ + r ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hlo := hstep_lo (n₁ + r) hmem
      have hhi := hstep_hi (n₁ + r) hmem
      rw [← Nat.add_assoc]; push_cast; exact ⟨by linarith, by linarith⟩
  have hmono_pair : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
      n₁ ≤ n₂ → Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ Δ n₂ ∧
        Δ n₂ ≤ Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * U2 := fun n₁ hn₁ n₂ hn₂ hle ↦ by
    rw [Finset.mem_Ico] at hn₁ hn₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [Nat.add_sub_cancel_left] using hmono_diff d n₁ hn₁.1 hn₂.2
  have hlam2_le_U2 : lam2 ≤ U2 := by
    have hmem : M + 1 ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    linarith [hstep_lo (M + 1) hmem, hstep_hi (M + 1) hmem]
  have hsqrt_lt_one : Real.sqrt lam2 < 1 := by
    have hlt : Real.sqrt lam2 * Real.sqrt lam2 < 1 * Real.sqrt lam2 := by
      rw [Real.mul_self_sqrt hlam2.le, one_mul]; exact hlam2_le_U2.trans_lt hU2_lt
    exact lt_of_mul_lt_mul_right hlt hsqrt_pos.le
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam2 := (one_le_div hsqrt_pos).mpr hsqrt_lt_one.le
  set k₀ : ℤ := ⌊Δ (M + 1)⌋
  set k₁ : ℤ := ⌊Δ (N - 1)⌋ + 1
  have hk_range : ∀ n ∈ Finset.Ico (M + 1) N, (k₀ : ℝ) ≤ Δ n ∧ Δ n ≤ (k₁ : ℝ) := fun n hn ↦ by
    have hM_mem : M + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hN_mem : N - 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [Finset.mem_Ico] at hn
    have h1 := (hmono_pair (M + 1) hM_mem n (Finset.mem_Ico.mpr hn) hn.1).1
    have h2 := (hmono_pair n (Finset.mem_Ico.mpr hn) (N - 1) hN_mem (by omega)).1
    have hd1 : (0 : ℝ) ≤ ((n - (M + 1) : ℕ) : ℝ) * lam2 := by positivity
    have hd2 : (0 : ℝ) ≤ ((N - 1 - n : ℕ) : ℝ) * lam2 := by positivity
    exact ⟨(Int.floor_le (Δ (M + 1))).trans (by linarith),
      (by linarith : Δ n ≤ Δ (N - 1)).trans
        (by push_cast [k₁]; linarith [Int.lt_floor_add_one (Δ (N - 1))])⟩
  have hk₀_le_k₁ : k₀ ≤ k₁ := by
    have h := hk_range (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    exact_mod_cast h.1.trans h.2
  have hk_span : ((k₁ - k₀ : ℤ) : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 2 := by
    have hM_mem : M + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hN_mem : N - 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hdiff := (hmono_pair (M + 1) hM_mem (N - 1) hN_mem (by omega)).2
    have hlen : ((N - 1 - (M + 1) : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
      exact_mod_cast (show N - 1 - (M + 1) ≤ N - M by omega)
    have hk0_gt : Δ (M + 1) - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
    have hk1_le : (k₁ : ℝ) ≤ Δ (N - 1) + 1 := by
      dsimp [k₁]; push_cast; linarith [Int.floor_le (Δ (N - 1))]
    push_cast; nlinarith [lt_of_lt_of_le hlam2 hlam2_le_U2]
  set Ks : Finset ℤ := Finset.Icc k₀ k₁
  set Bset : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) - θ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + θ)
  set Gopen : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ)
  have hdisj_BG : ∀ k₁' k₂' : ℤ, Disjoint (Bset k₁') (Gopen k₂') := fun k₁' k₂' ↦ by
    rw [Finset.disjoint_left]; intro n hnB hnG
    simp only [Bset, Gopen, Finset.mem_filter] at hnB hnG
    rcases lt_or_ge k₁' (k₂' + 1) with hlt | hge
    · have : (k₁' : ℝ) ≤ (k₂' : ℝ) := by exact_mod_cast Int.le_of_lt_add_one hlt
      linarith [hnB.2.2, hnG.2.1]
    · have : (k₂' : ℝ) + 1 ≤ (k₁' : ℝ) := by exact_mod_cast hge
      linarith [hnB.2.1, hnG.2.2]
  have hdisj_B : (Ks : Set ℤ).PairwiseDisjoint Bset := fun a _ b _ hab ↦ by
    change Disjoint (Bset a) (Bset b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Bset, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hna.2.2, hnb.2.1, hθ_quarter]
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith [hna.2.1, hnb.2.2, hθ_quarter]
  have hdisj_G : (Ks : Set ℤ).PairwiseDisjoint Gopen := fun a _ b _ hab ↦ by
    change Disjoint (Gopen a) (Gopen b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Gopen, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hna.2.2, hnb.2.1, hθ_pos]
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith [hna.2.1, hnb.2.2, hθ_pos]
  have hpart : Finset.Ico (M + 1) N = Ks.biUnion Bset ∪ Ks.biUnion Gopen := by
    ext n
    simp only [Finset.mem_union, Finset.mem_biUnion, Bset, Gopen, Finset.mem_filter, Ks,
      Finset.mem_Icc]
    refine ⟨fun hn ↦ ?_, ?_⟩
    · obtain ⟨hlo, hhi⟩ := hk_range n hn
      set m : ℤ := ⌊Δ n⌋
      have hm_le : (m : ℝ) ≤ Δ n := Int.floor_le (Δ n)
      have hm_gt : Δ n < (m : ℝ) + 1 := Int.lt_floor_add_one (Δ n)
      have hm_k₀ : k₀ ≤ m := by
        by_contra! hlt
        have : (m : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
        linarith
      have hm_k₁ : m ≤ k₁ := Int.floor_le_iff.mpr (by linarith)
      by_cases hleft : Δ n ≤ (m : ℝ) + θ
      · exact Or.inl ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, hleft⟩⟩
      · by_cases hright : (m : ℝ) + 1 - θ ≤ Δ n
        · have hm1_k₁ : m + 1 ≤ k₁ := by
            by_contra! hgt
            have : (m : ℝ) + 1 ≥ (k₁ : ℝ) + 1 := by exact_mod_cast hgt
            linarith [hθ_quarter]
          exact Or.inl ⟨m + 1, ⟨by omega, hm1_k₁⟩, hn,
            ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · exact Or.inr ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, by linarith⟩⟩
    · rintro (⟨k, _, hn, _⟩ | ⟨k, _, hn, _⟩) <;> exact hn
  have hB_card : ∀ k ∈ Ks, ((Bset k).card : ℝ) ≤ 2 * θ / lam2 + 1 := fun k _ ↦ by
    by_cases hne : (Bset k).Nonempty
    · set u := (Bset k).min' hne
      set v := (Bset k).max' hne
      have hu_mem := Finset.min'_mem (Bset k) hne
      have hv_mem := Finset.max'_mem (Bset k) hne
      have huv : u ≤ v := Finset.min'_le (Bset k) _ hv_mem
      have hsub : Bset k ⊆ Finset.Icc u v := fun n hn ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩
      have hcard_le : ((Bset k).card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by
        have h1 : (Bset k).card ≤ v + 1 - u :=
          (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
        exact_mod_cast h1.trans_eq (by omega)
      simp only [Bset, Finset.mem_filter] at hu_mem hv_mem
      have hstep := (hmono_pair u hu_mem.1 v hv_mem.1 huv).1
      have hdiv : ((v - u : ℕ) : ℝ) ≤ 2 * θ / lam2 :=
        (le_div_iff₀ hlam2).mpr (by linarith [hu_mem.2.1, hv_mem.2.2])
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hG_sum : ∀ k ∈ Ks, ‖∑ n ∈ Gopen k, stdExp (φ n)‖ ≤ 1 + 1 / θ := fun k _ ↦ by
    have hmono_Δ : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → Δ n₁ ≤ Δ n₂ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
      have h := (hmono_pair n₁ hn₁ n₂ hn₂ hle).1
      have : (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) * lam2 := by positivity
      linarith
    by_cases hne : (Gopen k).Nonempty
    · let u₀ := (Gopen k).min' hne; let u := u₀ - 1; let v := (Gopen k).max' hne
      have hu₀_mem : u₀ ∈ Gopen k := Finset.min'_mem (Gopen k) hne
      have hv_mem : v ∈ Gopen k := Finset.max'_mem (Gopen k) hne
      have hu₀_Ico : M + 1 ≤ u₀ ∧ u₀ < N := Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀_mem).1
      have hv_Ico : M + 1 ≤ v ∧ v < N := Finset.mem_Ico.mp (Finset.mem_filter.mp hv_mem).1
      have hu₀_bd := (Finset.mem_filter.mp hu₀_mem).2; have hv_bd := (Finset.mem_filter.mp hv_mem).2
      have hG_eq : Gopen k = Finset.Ioc u v := by
        ext n; refine ⟨fun hn ↦ Finset.mem_Ioc.mpr
          ⟨by have := Finset.min'_le (Gopen k) n hn; omega, Finset.le_max' (Gopen k) n hn⟩,
          fun hn ↦ ?_⟩
        rw [Finset.mem_Ioc] at hn
        have hn_Ico : n ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact Finset.mem_filter.mpr ⟨hn_Ico,
          lt_of_lt_of_le hu₀_bd.1 (hmono_Δ u₀ (Finset.mem_Ico.mpr hu₀_Ico) n hn_Ico (by omega)),
          lt_of_le_of_lt (hmono_Δ n hn_Ico v (Finset.mem_Ico.mpr hv_Ico) hn.2) hv_bd.2⟩
      rw [hG_eq]
      refine norm_sum_Ioc_stdExp_le_kusminLandau (k := k) hθ_pos hθ_half (fun n hn ↦ ?_) (Or.inl ?_)
      · rw [Finset.mem_Ico] at hn
        have hn_bd := (Finset.mem_filter.mp (by rw [hG_eq, Finset.mem_Ioc]; omega : n ∈ Gopen k)).2
        rw [← hΔ_def n]; exact ⟨hn_bd.1.le, hn_bd.2.le⟩
      · intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
        rw [← hΔ_def n₁, ← hΔ_def n₂]
        exact hmono_Δ n₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          n₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
  rw [show Finset.Ioc M N = insert N (Finset.Ico (M + 1) N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  have hdisj_union : Disjoint (Ks.biUnion Bset) (Ks.biUnion Gopen) := by
    rw [Finset.disjoint_biUnion_left]; intro k₁' _
    rw [Finset.disjoint_biUnion_right]; intro k₂' _; exact hdisj_BG k₁' k₂'
  rw [hpart, Finset.sum_union hdisj_union, Finset.sum_biUnion hdisj_B, Finset.sum_biUnion hdisj_G]
  have hB_norm : ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) := by
    have h2θ_lam : 2 * θ / lam2 ≤ 1 / Real.sqrt lam2 := by
      rw [div_le_div_iff₀ hlam2 hsqrt_pos, one_mul, show 2 * θ * Real.sqrt lam2 ≤ lam2 ↔
        2 * θ * Real.sqrt lam2 ≤ Real.sqrt lam2 * Real.sqrt lam2
        by rw [Real.mul_self_sqrt hlam2.le]]
      exact mul_le_mul_of_nonneg_right hθ_le_sqrt hsqrt_pos.le
    calc ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖
        ≤ ∑ k ∈ Ks, ((Bset k).card : ℝ) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans_eq (by simp))
      _ ≤ ∑ _k ∈ Ks, (1 / Real.sqrt lam2 + 1) := Finset.sum_le_sum fun k hk ↦
          (hB_card k hk).trans (by linarith)
      _ = (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hG_norm : ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) :=
    calc ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖
        ≤ ∑ _k ∈ Ks, (5 + 2 / Real.sqrt lam2) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k hk ↦ (hG_sum k hk).trans (by linarith))
      _ = (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hKs_card : (Ks.card : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 3 := by
    have hcard_eq : (Ks.card : ℝ) = ((k₁ - k₀ : ℤ) : ℝ) + 1 := by
      dsimp [Ks]; rw [Int.card_Icc k₀ k₁]
      have hcastR : (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (a := k₁ + 1 - k₀) (by omega)
      rw [hcastR]; push_cast; ring
    linarith
  have hfactor_le : 6 + 3 / Real.sqrt lam2 ≤ 9 / Real.sqrt lam2 := by
    have : 6 ≤ 6 / Real.sqrt lam2 := by
      rw [show 6 / Real.sqrt lam2 = 6 * (1 / Real.sqrt lam2) by ring]
      exact le_mul_of_one_le_right (by norm_num) hone_le_inv_sqrt
    linarith [show 6 / Real.sqrt lam2 + 3 / Real.sqrt lam2 = 9 / Real.sqrt lam2 by ring]
  have htri1 := norm_add_le (stdExp (φ N))
    ((∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)) + ∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  have htri2 := norm_add_le (∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n))
    (∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  rw [norm_stdExp] at htri1
  have hsum_BG : ‖stdExp (φ N) + ((∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)) +
        ∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))‖ ≤
      1 + (Ks.card : ℝ) * (9 / Real.sqrt lam2) := by
    have h1 : (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) + (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) =
        (Ks.card : ℝ) * (6 + 3 / Real.sqrt lam2) := by ring
    have h2 := mul_le_mul_of_nonneg_left hfactor_le (Nat.cast_nonneg Ks.card)
    linarith
  have h2 : (Ks.card : ℝ) * (9 / Real.sqrt lam2) ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 := by
    have hm := mul_le_mul_of_nonneg_right hKs_card (by positivity : 0 ≤ 9 / Real.sqrt lam2)
    linarith [show (((N - M : ℕ) : ℝ) * U2 + 3) * (9 / Real.sqrt lam2) =
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 by ring]
  linarith [hone_le_inv_sqrt, show 1 / Real.sqrt lam2 + 27 / Real.sqrt lam2 =
    28 / Real.sqrt lam2 by ring]

private lemma norm_sum_stdExp_le_first_deriv {M N : ℕ} {g : ℝ → ℝ} {lam1 U1 lam2 U2 : ℝ}
    (hMN : M + 2 < N) (hlam1 : 0 < lam1) (hU1_le : U1 ≤ 1 / 4) (hlam2 : 0 < lam2)
    (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ)))
    (hd1 : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam1 ≤ |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| ≤ U1)
    (hd2 : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam2 ≤ |iteratedDeriv 2 g x| ∧ |iteratedDeriv 2 g x| ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤ 1 + 1 / lam1 := by
  have hMN_lt : (M : ℝ) < N := by exact_mod_cast (show M < N by omega)
  have hcd_at : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), ContDiffAt ℝ ⊤ g x :=
    fun x hx ↦ hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hcont_g : ContinuousOn g (Set.Icc (M : ℝ) (N : ℝ)) := hcd.continuousOn
  have hcont_d1 : ContinuousOn (deriv g) (Set.Ioo (M : ℝ) (N : ℝ)) :=
    fun x hx ↦ ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x hx)
      (by simp)).continuousAt).continuousWithinAt
  have hlam1_le_quarter : lam1 ≤ 1 / 4 := by
    have hM_bd := hd1 M ⟨le_rfl, hMN_lt.le⟩; linarith [hM_bd.1, hM_bd.2]
  have hd1_sign := const_sign_of_continuousOn_Ioo hMN_lt hlam1 hcont_d1
    (fun x hx ↦ by simpa [iteratedDeriv_one] using hd1 x ⟨hx.1.le, hx.2.le⟩)
  have hd2_sign := const_sign_of_continuousOn_Ioo hMN_lt hlam2
    (continuousOn_second_deriv_Ioo hcd)
    (fun x hx ↦ by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2 x ⟨hx.1.le, hx.2.le⟩)
  have hmono_Δ : (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤ g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ)) ∨
      (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ) ≤ g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ)) := by
    rcases hd2_sign with hd2_pos | hd2_neg
    · refine Or.inl ?_
      have hinc_step : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
          g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤
            g ((n₁ + d + 1 : ℕ) : ℝ) - g ((n₁ + d : ℕ) : ℝ) := by
        intro d; induction d with
        | zero => intro n₁ _ _; simp
        | succ r ih =>
          intro n₁ hn₁ hn₂
          obtain ⟨c, hc, hceq⟩ := exists_second_deriv_eq_second_diff
            (m := n₁ + r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hcd
          have := (hd2_pos c hc).1
          have ih' := ih n₁ hn₁ (by omega)
          rw [show n₁ + (r + 1) + 1 = n₁ + r + 2 by omega,
            show n₁ + (r + 1) = n₁ + r + 1 by omega]; linarith
      intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hinc_step d n₁ hn₁.1 hn₂.2
    · refine Or.inr ?_
      have hdec_step : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
          g ((n₁ + d + 1 : ℕ) : ℝ) - g ((n₁ + d : ℕ) : ℝ) ≤
            g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) := by
        intro d; induction d with
        | zero => intro n₁ _ _; simp
        | succ r ih =>
          intro n₁ hn₁ hn₂
          obtain ⟨c, hc, hceq⟩ := exists_second_deriv_eq_second_diff
            (m := n₁ + r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hcd
          have := (hd2_neg c hc).2
          have ih' := ih n₁ hn₁ (by omega)
          rw [show n₁ + (r + 1) + 1 = n₁ + r + 2 by omega,
            show n₁ + (r + 1) = n₁ + r + 1 by omega]; linarith
      intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hdec_step d n₁ hn₁.1 hn₂.2
  have hΔ_mvt : ∀ n ∈ Finset.Ico (M + 1) N,
      ∃ ξ ∈ Set.Ioo (M : ℝ) (N : ℝ), g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) = deriv g ξ := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc (by exact_mod_cast (show M ≤ n by omega))
        (by exact_mod_cast (show n + 1 ≤ N by omega))
    have hdiff_on : DifferentiableOn ℝ g (Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun x hx ↦ ((hcd_at x ⟨lt_trans (by exact_mod_cast (show M < n by omega)) hx.1,
        lt_of_lt_of_le hx.2 (by exact_mod_cast (show n + 1 ≤ N by omega))⟩).differentiableAt
        (by simp)).differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt (hcont_g.mono hsub) hdiff_on
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope
    exact ⟨ξ, ⟨lt_trans (by exact_mod_cast (show M < n by omega)) hξ.1,
      lt_of_lt_of_le hξ.2 (by exact_mod_cast (show n + 1 ≤ N by omega))⟩, hslope.symm⟩
  rcases hd1_sign with hd1_pos | hd1_neg
  · refine norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hlam1 (hlam1_le_quarter.trans (by norm_num))
      (fun n hn ↦ ?_) hmono_Δ
    obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_pos ξ hξ
    rw [hξeq, Int.cast_zero, zero_add, zero_add]; exact ⟨h1, by linarith⟩
  · refine norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hlam1
      (hlam1_le_quarter.trans (by norm_num)) (fun n hn ↦ ?_) hmono_Δ
    obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_neg ξ hξ
    rw [hξeq, Int.cast_neg, Int.cast_one]; exact ⟨by linarith, by linarith⟩

/-- **Van der Corput's $(1/2, 1/2)$ exponential sum theorem** (Graham--Kolesnik Theorem 2.2):
if $g$ is $C^\infty$ on $[B, B + h]$ ($B \ge 1$, $1 \le h \le B$, $A > 0$) and satisfies
`CircleMethod.HasSmoothDerivScale g B h A c₁ c₂`, then
$$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} e(g(n))\right| \le
\left(\frac{18 c_2(2) + 112 c_2(1)}{\sqrt{c_1(2)}} + \frac{1}{c_1(1)} + 3\right)
\bigl(A^{1/2} B^{1/2} + A^{-1}\bigr).$$ -/
theorem norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale {g : ℝ → ℝ} {B h A : ℝ}
    {c₁ c₂ : ℕ → ℝ} (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    (hscale : HasSmoothDerivScale g B h A c₁ c₂) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
      ((18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3) *
        (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
  rcases hasSmoothDerivScale_iff.mp hscale with ⟨hcd, hderivs⟩
  obtain ⟨hc1_1_pos, hc1_le_c2_1, hd1_bd⟩ := hderivs 1 le_rfl
  obtain ⟨hc1_2_pos, hc1_le_c2_2, hd2_bd⟩ := hderivs 2 (by decide)
  have hc2_1_pos : 0 < c₂ 1 := lt_of_lt_of_le hc1_1_pos hc1_le_c2_1
  have hc2_2_pos : 0 < c₂ 2 := lt_of_lt_of_le hc1_2_pos hc1_le_c2_2
  have hB_pos : 0 < B := by linarith
  set C_vdc : ℝ := (18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2)
  have hCvdc_pos : 0 < C_vdc := by positivity
  set C₀ : ℝ := C_vdc + 1 / c₁ 1 + 3
  have hC₀_ge3 : 3 ≤ C₀ := by dsimp [C₀]; linarith [show 0 ≤ 1 / c₁ 1 by positivity]
  have hsum_ge_one : 1 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹ := by
    rcases le_or_gt 1 A with hA1 | hA1
    · have : 1 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA1 (by norm_num))
          (Real.one_le_rpow hB (by norm_num))
      linarith [inv_nonneg.mpr hA.le]
    · linarith [(one_le_inv₀ hA).mpr hA1.le,
        show 0 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) by positivity]
  set M₀ : ℕ := ⌊B⌋₊; set N : ℕ := ⌊B + h⌋₊; set M : ℕ := M₀ + 1
  by_cases hMN : N ≤ M + 2
  · have hcard : ((Finset.Ioc M₀ N).card : ℝ) ≤ 3 := by
      rw [Nat.card_Ioc]; exact_mod_cast (show N - M₀ ≤ 3 by dsimp [M] at hMN; omega)
    exact ((norm_sum_le _ _).trans_eq (by simp)).trans
      (hcard.trans ((by linarith : (3 : ℝ) ≤ C₀ * 1).trans
        (mul_le_mul_of_nonneg_left hsum_ge_one (by linarith))))
  push Not at hMN
  have hM_ge_B : B ≤ (M : ℝ) := by dsimp [M, M₀]; push_cast; exact (Nat.lt_floor_add_one B).le
  have hN_le_Bh : (N : ℝ) ≤ B + h := Nat.floor_le (by linarith)
  have hsub_Icc : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Icc B (B + h) := Set.Icc_subset_Icc hM_ge_B hN_le_Bh
  rw [show Finset.Ioc M₀ N = insert M (Finset.Ioc M N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp [M]; omega,
    Finset.sum_insert (by simp)]
  have htri_M : ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_stdExp])
  set lam2 : ℝ := c₁ 2 * (A * B⁻¹); set U2 : ℝ := c₂ 2 * (A * B⁻¹)
  have hlam2_pos : 0 < lam2 := by positivity
  have hd2_on_MN : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam2 ≤ |iteratedDeriv 2 g x| ∧ |iteratedDeriv 2 g x| ≤ U2 := fun x hx ↦ by
    simpa [lam2, U2, show (1 - (2 : ℤ) : ℤ) = -1 by decide, zpow_neg_one] using
      hd2_bd x (hsub_Icc hx)
  by_cases hA_small : c₂ 1 * A ≤ 1 / 4
  · have hd1_MN : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
        c₁ 1 * A ≤ |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| ≤ c₂ 1 * A := fun x hx ↦ by
      simpa [Nat.cast_one, sub_self, zpow_zero, mul_one] using hd1_bd x (hsub_Icc hx)
    have hkl := norm_sum_stdExp_le_first_deriv hMN (mul_pos hc1_1_pos hA) hA_small hlam2_pos
      (hcd.mono hsub_Icc) hd1_MN hd2_on_MN
    have hinv_eq : 1 / (c₁ 1 * A) = (1 / c₁ 1) * A⁻¹ := by field_simp [hc1_1_pos.ne', hA.ne']
    calc ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
        ≤ 2 + (1 / c₁ 1) * A⁻¹ := by linarith [htri_M, hkl, hinv_eq]
      _ ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
          dsimp [C₀]
          nlinarith [hsum_ge_one, inv_nonneg.mpr hA.le, show 0 ≤ 1 / c₁ 1 by positivity,
            show 0 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) by positivity]
  push Not at hA_small
  have hNM_le : ((N - M : ℕ) : ℝ) ≤ 2 * B := by
    linarith [Nat.cast_sub (R := ℝ) (show M ≤ N by omega)]
  have hsqrt_lam2 : Real.sqrt lam2 = Real.sqrt (c₁ 2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) := by
    dsimp [lam2]
    rw [Real.sqrt_mul hc1_2_pos.le, Real.sqrt_mul hA.le, Real.sqrt_eq_rpow A, Real.sqrt_inv,
      Real.sqrt_eq_rpow B, ← Real.rpow_neg hB_pos.le, mul_assoc]
  have hU_div : U2 / Real.sqrt lam2 =
      (c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) := by
    dsimp [U2]; rw [hsqrt_lam2]
    have hA_half : A / A ^ (1 / 2 : ℝ) = A ^ (1 / 2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one A]
      rw [← Real.rpow_sub hA]; norm_num
    have hB_half : B⁻¹ / B ^ (-(1 / 2 : ℝ)) = B ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one B, ← Real.rpow_sub hB_pos]; norm_num
    rw [show c₂ 2 * (A * B⁻¹) / (Real.sqrt (c₁ 2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
      (c₂ 2 / Real.sqrt (c₁ 2)) * (A / A ^ (1 / 2 : ℝ)) * (B⁻¹ / B ^ (-(1 / 2 : ℝ))) by ring,
      hA_half, hB_half]
  have hB_prod : B * B ^ (-(1 / 2 : ℝ)) = B ^ (1 / 2 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one B]
    rw [← Real.rpow_add hB_pos]; norm_num
  by_cases hU2_big : Real.sqrt lam2 ≤ U2
  · have hratio : 1 ≤ U2 / Real.sqrt lam2 := (one_le_div (Real.sqrt_pos.mpr hlam2_pos)).mpr hU2_big
    have htriv : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
        (2 * c₂ 2 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
      calc ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
          ≤ ((N - M : ℕ) : ℝ) * (U2 / Real.sqrt lam2) :=
            ((norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])).trans
              (le_mul_of_one_le_right (Nat.cast_nonneg _) hratio)
        _ ≤ (2 * B) * ((c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) := by
            rw [hU_div]; exact mul_le_mul_of_nonneg_right hNM_le (by positivity)
        _ = (2 * c₂ 2 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
            rw [show (2 * B) * ((c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
              (2 * c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * (B * B ^ (-(1 / 2 : ℝ))) by ring,
              hB_prod, mul_assoc]
    have hc_le : 2 * c₂ 2 / Real.sqrt (c₁ 2) ≤ C_vdc :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    calc ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
        ≤ 1 + C_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
          linarith [htri_M, htriv.trans (mul_le_mul_of_nonneg_right hc_le (by positivity))]
      _ ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
          dsimp [C₀]; nlinarith [hsum_ge_one, inv_nonneg.mpr hA.le, show 0 ≤ 1 / c₁ 1 by positivity]
  push Not at hU2_big
  have hMN_lt : (M : ℝ) < N := by exact_mod_cast (show M < N by omega)
  have hsign := const_sign_of_continuousOn_Ioo hMN_lt hlam2_pos
    (continuousOn_second_deriv_Ioo (hcd.mono hsub_Icc))
    (fun x hx ↦ by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2_on_MN x ⟨hx.1.le, hx.2.le⟩)
  have hMN_bound : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
    rcases hsign with hpos | hneg
    · exact norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ g n)
        (Δ := fun n ↦ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) hMN hlam2_pos hU2_big (fun _ ↦ rfl)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          rw [heq]; exact (hpos c hc).1)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          rw [heq]; exact (hpos c hc).2)
    · rw [show ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ = ‖∑ n ∈ Finset.Ioc M N, stdExp (-g n)‖ by
        rw [← norm_star, star_sum]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ star_stdExp (g n)]
      exact norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ -g n)
        (Δ := fun n ↦ (-g ((n + 1 : ℕ) : ℝ)) - (-g (n : ℝ))) hMN hlam2_pos hU2_big (fun _ ↦ rfl)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          linarith [(hneg c hc).2])
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          linarith [(hneg c hc).1])
  have hterm1 : 9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 ≤
      (18 * c₂ 2 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    rw [mul_div_assoc, hU_div]
    calc 9 * ((N - M : ℕ) : ℝ) *
          ((c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)))
        ≤ 9 * (2 * B) * ((c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNM_le (by norm_num))
            (by positivity)
      _ = (18 * c₂ 2 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
          rw [show 9 * (2 * B) *
              ((c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
            (18 * c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * (B * B ^ (-(1 / 2 : ℝ))) by ring,
            hB_prod, mul_assoc]
  have hterm2 : 28 / Real.sqrt lam2 ≤
      (112 * c₂ 1 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    have hA_inv_le : 1 / A ^ (1 / 2 : ℝ) ≤ 4 * c₂ 1 * A ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hA _), mul_assoc, ← Real.rpow_add hA,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      linarith [hA_small]
    have hB_inv_eq : 1 / B ^ (-(1 / 2 : ℝ)) = B ^ (1 / 2 : ℝ) := by
      rw [one_div, ← Real.rpow_neg hB_pos.le, neg_neg]
    rw [hsqrt_lam2, show 28 / (Real.sqrt (c₁ 2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
      (28 / Real.sqrt (c₁ 2)) * (1 / A ^ (1 / 2 : ℝ)) * (1 / B ^ (-(1 / 2 : ℝ))) by ring, hB_inv_eq]
    calc (28 / Real.sqrt (c₁ 2)) * (1 / A ^ (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ)
        ≤ (28 / Real.sqrt (c₁ 2)) * (4 * c₂ 1 * A ^ (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) := by gcongr
      _ = (112 * c₂ 1 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by ring
  calc ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
      ≤ 1 + C_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
        linarith [htri_M, hMN_bound, hterm1, hterm2,
          show (18 * c₂ 2 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) +
            (112 * c₂ 1 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) =
            C_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) by dsimp [C_vdc]; ring]
    _ ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
        dsimp [C₀]
        nlinarith [hsum_ge_one, inv_nonneg.mpr hA.le, show 0 ≤ 1 / c₁ 1 by positivity]

end KusminLandau

end CircleMethod
