module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Euclidean Quadratic Subgaussian Laws and Uniform Empirical Proxies

Quadratic-exponential subgaussian probability measures on `EuclideanSpace ℝ (Fin d)` satisfying
$\mathbb{E}[\exp(\|X\|^2 / (2 d \sigma^2))] \le 2$ (Mena and Niles-Weed 2019), polynomial and
linear-exponential moment estimates, scaling and bounded-support closure, and existence of an
$n$-uniform random subgaussian parameter $\tilde{\sigma}$ dominating both the population law and
all empirical measures simultaneously with $\mathbb{E}[\tilde{\sigma}^{2k}] \le 2 k^k \sigma^{2k}$.

## Main declarations

- `ProbabilityTheory.IsEuclideanSubgaussian`: quadratic-exponential subgaussian predicate on
  `EuclideanSpace ℝ (Fin d)` requiring `0 < σ`, integrability of
  `x ↦ Real.exp (‖x‖ ^ 2 / (2 * d * σ ^ 2))`, and expectation at most `2`.
- `ProbabilityTheory.IsEuclideanSubgaussian.mono`,
  `ProbabilityTheory.isEuclideanSubgaussian_of_norm_ae_le`,
  `ProbabilityTheory.IsEuclideanSubgaussian.map_smul`: parameter monotonicity, bounded-support
  criterion, and scalar dilation scaling.
- `ProbabilityTheory.IsEuclideanSubgaussian.integral_norm_pow_two_mul_le`,
  `ProbabilityTheory.IsEuclideanSubgaussian.integral_norm_sq_le`,
  `ProbabilityTheory.IsEuclideanSubgaussian.integral_norm_pow_six_le`,
  `ProbabilityTheory.IsEuclideanSubgaussian.integral_norm_pow_three_le`,
  `ProbabilityTheory.IsEuclideanSubgaussian.hasFiniteMoment_two`,
  `ProbabilityTheory.IsEuclideanSubgaussian.integral_exp_mul_norm_le`,
  `ProbabilityTheory.IsEuclideanSubgaussian.integral_exp_add_quarter_norm_sq_le`: polynomial
  even/odd moments, finite second Wasserstein moment, and tilted exponential integrability.
- `ProbabilityTheory.exists_empiricalEuclideanSubgaussian_proxy`: uniform random subgaussian
  proxy `σ_tilde` for i.i.d. Euclidean samples with moment bound `2 * k ^ k * σ ^ (2 * k)`.
- `ProbabilityTheory.isEuclideanSubgaussian_dirac_zero`,
  `ProbabilityTheory.not_isEuclideanSubgaussian_of_nonpos`,
  `ProbabilityTheory.exists_isEuclideanSubgaussian_sharp_twoPoint`: non-vacuity and sharpness
  witnesses.

## References

* Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan Niles-Weed, *An
  improved central limit theorem and fast convergence rates for entropic transportation costs*,
  arXiv:2204.09105 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Definition and Basic Closure Properties -/

/-- A measure `P` on `EuclideanSpace ℝ (Fin d)` is `σ`-quadratic-subgaussian (`σ²`-subgaussian in
the convention of Mena and Niles-Weed 2019) if `0 < σ`, `x ↦ exp (‖x‖² / (2 d σ²))` is
`P`-integrable, and its integral is at most `2`. -/
def IsEuclideanSubgaussian {d : ℕ} (σ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < σ ∧ Integrable (fun x ↦ Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2))) P ∧
    ∫ x, Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) ∂P ≤ 2

theorem isEuclideanSubgaussian_def {d : ℕ} (σ : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    IsEuclideanSubgaussian σ P ↔
      0 < σ ∧ Integrable (fun x ↦ Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2))) P ∧
        ∫ x, Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) ∂P ≤ 2 :=
  Iff.rfl

/-- Strict positivity of the subgaussian parameter `σ`. -/
theorem IsEuclideanSubgaussian.sigma_pos {d : ℕ} {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (h : IsEuclideanSubgaussian σ P) : 0 < σ :=
  h.1

/-- Integrability of the quadratic-exponential moment under `IsEuclideanSubgaussian`. -/
theorem IsEuclideanSubgaussian.integrable_exp {d : ℕ} {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (h : IsEuclideanSubgaussian σ P) :
    Integrable (fun x ↦ Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2))) P :=
  h.2.1

/-- Quadratic-exponential moment bound `∫ exp(‖x‖² / (2 d σ²)) dP ≤ 2`. -/
theorem IsEuclideanSubgaussian.integral_exp_le {d : ℕ} {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (h : IsEuclideanSubgaussian σ P) :
    ∫ x, Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) ∂P ≤ 2 :=
  h.2.2

/-- Equivalence between `IsEuclideanSubgaussian` and the Lebesgue `lintegral` bound `≤ 2`. -/
@[simp]
theorem isEuclideanSubgaussian_iff_lintegral {d : ℕ} {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} :
    IsEuclideanSubgaussian σ P ↔
      0 < σ ∧
        ∫⁻ x, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2))) ∂P ≤ 2 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2))
  have hg_meas : Measurable g := by fun_prop
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ Real.exp_nonneg _
  constructor
  · rintro ⟨hσ, hint, hle⟩
    refine ⟨hσ, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg_nn)]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by norm_num)
  · rintro ⟨hσ, hlint⟩
    have hlt : ∫⁻ x, ‖g x‖ₑ ∂P < ∞ := by
      have heq : (∫⁻ x, ‖g x‖ₑ ∂P) = ∫⁻ x, ENNReal.ofReal (g x) ∂P :=
        lintegral_congr fun x ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hg_nn x)]
      rw [heq]
      exact hlint.trans_lt (by norm_num)
    have hint : Integrable g P := ⟨hg_meas.aestronglyMeasurable, hlt⟩
    refine ⟨hσ, hint, ?_⟩
    have hof := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg_nn)
    have hle' : ENNReal.ofReal (∫ x, g x ∂P) ≤ ENNReal.ofReal 2 := by
      simpa [hof] using hlint
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_two).1 hle'

/-- Monotonicity of `IsEuclideanSubgaussian` in the scale parameter `σ ≤ τ`. -/
theorem IsEuclideanSubgaussian.mono {d : ℕ} {σ τ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (h : IsEuclideanSubgaussian σ P) (hστ : σ ≤ τ) :
    IsEuclideanSubgaussian τ P := by
  have hσ := h.sigma_pos
  have hτ : 0 < τ := hσ.trans_le hστ
  rw [isEuclideanSubgaussian_iff_lintegral] at h ⊢
  refine ⟨hτ, (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans h.2⟩
  by_cases hd : d = 0
  · subst hd; simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
    exact div_le_div_of_nonneg_left (sq_nonneg ‖x‖) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ.le hστ 2) (by positivity))

/-- Every probability measure whose norm is a.e. bounded by `R ≥ 0` is subgaussian for any
`σ > 0` satisfying `R ^ 2 ≤ 2 * d * σ ^ 2 * Real.log 2`. -/
theorem isEuclideanSubgaussian_of_norm_ae_le {d : ℕ} [NeZero d] {σ R : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hσ : 0 < σ) (hR : 0 ≤ R) (hbdd : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    (hscale : R ^ 2 ≤ 2 * (d : ℝ) * σ ^ 2 * Real.log 2) :
    IsEuclideanSubgaussian σ P := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hden : 0 < 2 * (d : ℝ) * σ ^ 2 := by positivity
  rw [isEuclideanSubgaussian_iff_lintegral]
  refine ⟨hσ, ?_⟩
  have hae : ∀ᵐ x ∂P,
      ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2))) ≤ (2 : ℝ≥0∞) := by
    filter_upwards [hbdd] with x hx
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by simpa [sq] using mul_le_mul hx hx (norm_nonneg x) hR
    have hdiv : ‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2) ≤ Real.log 2 := by
      rw [div_le_iff₀ hden]; linarith
    have hexp : Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) ≤ 2 :=
      (Real.exp_le_exp.2 hdiv).trans_eq (Real.exp_log zero_lt_two)
    exact (ENNReal.ofReal_le_ofReal hexp).trans_eq (by norm_num)
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2))) ∂P
    _ ≤ ∫⁻ _, (2 : ℝ≥0∞) ∂P := lintegral_mono_ae hae
    _ = 2 := by simp

/-- Pushing a `σ`-subgaussian measure forward along scalar multiplication `x ↦ c • x` (`0 < c`)
yields a `(c * σ)`-subgaussian measure. -/
theorem IsEuclideanSubgaussian.map_smul {d : ℕ} {σ c : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (h : IsEuclideanSubgaussian σ P) (hc : 0 < c) :
    IsEuclideanSubgaussian (c * σ) (P.map (fun x ↦ c • x)) := by
  have hσ := h.sigma_pos
  rw [isEuclideanSubgaussian_iff_lintegral] at h ⊢
  refine ⟨mul_pos hc hσ, ?_⟩
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) :=
    continuous_const_smul c |>.measurable
  rw [lintegral_map (by fun_prop) hm]
  refine (lintegral_congr fun x ↦ ?_).trans_le h.2
  congr 2
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  by_cases hd : d = 0
  · subst hd; simp
  · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
    field_simp [hc.ne', hσ.ne', hd_ne]

/-! ### 2. Polynomial and Exponential-Linear Moment Bounds -/

private lemma pow_le_factorial_mul_exp_sub_one {u : ℝ} (hu : 0 ≤ u) (k : ℕ) (hk : 1 ≤ k) :
    u ^ k ≤ (k.factorial : ℝ) * (Real.exp u - 1) := by
  have hsum := Real.sum_le_exp_of_nonneg hu (k + 1)
  have h0 : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
  have hk_mem : k ∈ Finset.erase (Finset.range (k + 1)) 0 :=
    Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
  have hsplit : (∑ i ∈ Finset.range (k + 1), u ^ i / (i.factorial : ℝ)) =
      1 + ∑ i ∈ Finset.erase (Finset.range (k + 1)) 0, u ^ i / (i.factorial : ℝ) := by
    rw [← Finset.add_sum_erase _ _ h0]; simp
  have hterm : u ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.erase (Finset.range (k + 1)) 0, u ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) hk_mem
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
  rw [← div_le_iff₀' hfac]
  linarith

/-- All polynomial moments `‖x‖ ^ m` are integrable under `IsEuclideanSubgaussian` on a finite
measure when `0 < d`. -/
theorem IsEuclideanSubgaussian.integrable_norm_pow {d : ℕ} [NeZero d] {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P]
    (h : IsEuclideanSubgaussian σ P) (m : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ m) P := by
  have hσ := h.sigma_pos
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hden : 0 < 2 * (d : ℝ) * σ ^ 2 := by positivity
  set s : ℝ := Real.sqrt (2 * (d : ℝ) * σ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hden
  have hs_sq : s ^ 2 = 2 * (d : ℝ) * σ ^ 2 := Real.sq_sqrt hden.le
  refine ((integrable_const (s ^ m)).add
    (h.integrable_exp.const_mul ((m.factorial : ℝ) * s ^ m))).mono'
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m)]
  by_cases hx : ‖x‖ ≤ s
  · have h1 : ‖x‖ ^ m ≤ s ^ m := pow_le_pow_left₀ (norm_nonneg x) hx m
    have h2 : 0 ≤ (m.factorial : ℝ) * s ^ m * Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) := by
      positivity
    linarith
  · push Not at hx
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul,
        le_add_iff_nonneg_right]
      positivity
    · have hdiv_ge : 1 ≤ ‖x‖ / s := (one_le_div hs_pos).2 hx.le
      have hpow_le : (‖x‖ / s) ^ m ≤ ((‖x‖ / s) ^ 2) ^ m :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) m
      have hexp_le : ((‖x‖ / s) ^ 2) ^ m ≤
          (m.factorial : ℝ) * (Real.exp ((‖x‖ / s) ^ 2) - 1) :=
        pow_le_factorial_mul_exp_sub_one (sq_nonneg _) m hm
      have harg : (‖x‖ / s) ^ 2 = ‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2) := by
        rw [div_pow, hs_sq]
      have hmul := mul_le_mul_of_nonneg_left (hpow_le.trans hexp_le) (pow_nonneg hs_pos.le m)
      have hlhs : s ^ m * (‖x‖ / s) ^ m = ‖x‖ ^ m := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hs_pos.ne')]
      rw [hlhs, harg] at hmul
      have hsm_nn : 0 ≤ s ^ m := by positivity
      have hfac_nn : 0 ≤ (m.factorial : ℝ) * s ^ m := by positivity
      nlinarith

/-- Even moment bound `∫ ‖x‖^(2k) dP ≤ k! * (2 d σ²)^k` for `1 ≤ k` (Mena and Niles-Weed 2019,
Lemma 1). -/
theorem IsEuclideanSubgaussian.integral_norm_pow_two_mul_le {d : ℕ} [NeZero d] {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (h : IsEuclideanSubgaussian σ P) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, ‖x‖ ^ (2 * k) ∂P ≤ (k.factorial : ℝ) * (2 * (d : ℝ) * σ ^ 2) ^ k := by
  have hσ := h.sigma_pos
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  set c : ℝ := 2 * (d : ℝ) * σ ^ 2
  have hc : 0 < c := by positivity
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ (2 * k) ≤ (k.factorial : ℝ) * c ^ k * (Real.exp (‖x‖ ^ 2 / c) - 1) := fun x ↦ by
    have h1 := pow_le_factorial_mul_exp_sub_one (div_nonneg (sq_nonneg ‖x‖) hc.le) k hk
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hc.le k)
    have hlhs : c ^ k * (‖x‖ ^ 2 / c) ^ k = ‖x‖ ^ (2 * k) := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero k hc.ne'), ← pow_mul]
    linarith
  have hint_c : Integrable (fun x ↦ Real.exp (‖x‖ ^ 2 / c)) P := h.integrable_exp
  have hint_rhs : Integrable (fun x ↦
      (k.factorial : ℝ) * c ^ k * (Real.exp (‖x‖ ^ 2 / c) - 1)) P :=
    (hint_c.sub (integrable_const 1)).const_mul _
  calc ∫ x, ‖x‖ ^ (2 * k) ∂P
    _ ≤ ∫ x, (k.factorial : ℝ) * c ^ k * (Real.exp (‖x‖ ^ 2 / c) - 1) ∂P :=
        integral_mono (h.integrable_norm_pow (2 * k)) hint_rhs hpt
    _ = (k.factorial : ℝ) * c ^ k * ((∫ x, Real.exp (‖x‖ ^ 2 / c) ∂P) - 1) := by
        rw [integral_const_mul, integral_sub hint_c (integrable_const 1), integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul]
    _ ≤ (k.factorial : ℝ) * c ^ k * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [show ∫ x, Real.exp (‖x‖ ^ 2 / c) ∂P ≤ 2 from
          h.integral_exp_le]) (by positivity)
    _ = (k.factorial : ℝ) * c ^ k := mul_one _

/-- Second moment bound `∫ ‖x‖² dP ≤ 2 d σ²`. -/
theorem IsEuclideanSubgaussian.integral_norm_sq_le {d : ℕ} [NeZero d] {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (h : IsEuclideanSubgaussian σ P) :
    ∫ x, ‖x‖ ^ 2 ∂P ≤ 2 * (d : ℝ) * σ ^ 2 := by
  simpa using h.integral_norm_pow_two_mul_le (k := 1) le_rfl

/-- First moment bound `∫ ‖x‖ dP ≤ √(2 d) σ`. -/
theorem IsEuclideanSubgaussian.integral_norm_le {d : ℕ} [NeZero d] {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (h : IsEuclideanSubgaussian σ P) :
    ∫ x, ‖x‖ ∂P ≤ Real.sqrt (2 * (d : ℝ)) * σ := by
  have hσ := h.sigma_pos
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hjen : (∫ x, ‖x‖ ∂P) ^ 2 ≤ ∫ x, ‖x‖ ^ 2 ∂P := by
    have hconv : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow ⟨1, rfl⟩
    have h1 : Integrable (fun x ↦ ‖x‖) P := by simpa using h.integrable_norm_pow 1
    have h2 : Integrable ((fun t ↦ t ^ 2) ∘ fun x ↦ ‖x‖) P := h.integrable_norm_pow 2
    simpa using hconv.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) h1 h2
  have hsq : (∫ x, ‖x‖ ∂P) ^ 2 ≤ (Real.sqrt (2 * (d : ℝ)) * σ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hjen.trans h.integral_norm_sq_le
  exact le_of_sq_le_sq hsq (by positivity)

/-- Sixth moment bound `∫ ‖x‖⁶ dP ≤ 48 d³ σ⁶`. -/
theorem IsEuclideanSubgaussian.integral_norm_pow_six_le {d : ℕ} [NeZero d] {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (h : IsEuclideanSubgaussian σ P) :
    ∫ x, ‖x‖ ^ 6 ∂P ≤ 48 * (d : ℝ) ^ 3 * σ ^ 6 := by
  have h3 := h.integral_norm_pow_two_mul_le (k := 3) (by omega)
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [show 2 * 3 = 6 by omega, hfac] at h3
  linarith [show (6 : ℝ) * (2 * (d : ℝ) * σ ^ 2) ^ 3 = 48 * (d : ℝ) ^ 3 * σ ^ 6 by ring]

/-- Third moment bound `∫ ‖x‖³ dP ≤ 4 √3 d^(3/2) σ³`. -/
theorem IsEuclideanSubgaussian.integral_norm_pow_three_le {d : ℕ} [NeZero d] {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (h : IsEuclideanSubgaussian σ P) :
    ∫ x, ‖x‖ ^ 3 ∂P ≤ 4 * Real.sqrt 3 * (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ 3 := by
  have hσ := h.sigma_pos
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hjen : (∫ x, ‖x‖ ^ 3 ∂P) ^ 2 ≤ ∫ x, (‖x‖ ^ 3) ^ 2 ∂P := by
    have hconv : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow ⟨1, rfl⟩
    have h6_int : Integrable ((fun t ↦ t ^ 2) ∘ fun x ↦ ‖x‖ ^ 3) P := by
      change Integrable (fun x ↦ (‖x‖ ^ 3) ^ 2) P
      simpa [← pow_mul] using h.integrable_norm_pow 6
    simpa using hconv.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) (h.integrable_norm_pow 3) h6_int
  have h6 : ∫ x, (‖x‖ ^ 3) ^ 2 ∂P ≤ 48 * (d : ℝ) ^ 3 * σ ^ 6 := by
    simpa [← pow_mul] using h.integral_norm_pow_six_le
  have htarget_sq :
      (4 * Real.sqrt 3 * (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ 3) ^ 2 = 48 * (d : ℝ) ^ 3 * σ ^ 6 := by
    have hd_pow : ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (d : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd.le]
      norm_num
    calc (4 * Real.sqrt 3 * (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ 3) ^ 2
      _ = 16 * (Real.sqrt 3) ^ 2 * ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 * (σ ^ 3) ^ 2 := by ring
      _ = 48 * (d : ℝ) ^ 3 * σ ^ 6 := by
          rw [Real.sq_sqrt (by norm_num), hd_pow]; ring
  exact le_of_sq_le_sq (hjen.trans (h6.trans_eq htarget_sq.symm)) (by positivity)

/-- Every `IsEuclideanSubgaussian` probability measure has finite second Wasserstein moment
`TauCeti.HasFiniteMoment 2 P`. -/
theorem IsEuclideanSubgaussian.hasFiniteMoment_two {d : ℕ} [NeZero d] {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (h : IsEuclideanSubgaussian σ P) :
    TauCeti.HasFiniteMoment 2 P := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top 0 P]
  have hint := h.integrable_norm_pow 2
  have heq : (∫⁻ x, edist 0 x ^ (2 : ℝ≥0∞).toReal ∂P) = ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂P := by
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.toReal_ofNat, edist_dist, dist_zero_left, ENNReal.rpow_ofNat,
      ← ENNReal.ofReal_pow (norm_nonneg x)]
  rw [heq]
  exact ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hint.2).ne

private lemma exp_add_quarter_norm_sq_le {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 0 < σ) (A : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (A * ‖x‖ + ‖x‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2)) ≤
      Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2) * Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hnn : 0 ≤ (‖x‖ - 2 * (d : ℝ) * σ ^ 2 * A) ^ 2 / (4 * (d : ℝ) * σ ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hident :
      ((d : ℝ) * σ ^ 2 * A ^ 2 + ‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) -
        (A * ‖x‖ + ‖x‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2)) =
      (‖x‖ - 2 * (d : ℝ) * σ ^ 2 * A) ^ 2 / (4 * (d : ℝ) * σ ^ 2) := by
    field_simp [hσ.ne', hd.ne']; ring
  linarith

/-- Tilted quarter-quadratic exponential integrability under `IsEuclideanSubgaussian`. -/
theorem IsEuclideanSubgaussian.integrable_exp_add_quarter_norm_sq {d : ℕ} [NeZero d] {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsEuclideanSubgaussian σ P) (A : ℝ) :
    Integrable (fun x ↦ Real.exp (A * ‖x‖ + ‖x‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2))) P :=
  (h.integrable_exp.const_mul (Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2))).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le
      (exp_add_quarter_norm_sq_le h.sigma_pos A x))

/-- Quantitative tilted quarter-quadratic exponential integral bound:
`∫ exp(A ‖x‖ + ‖x‖² / (4 d σ²)) dP ≤ 2 exp(d σ² A²)`. -/
theorem IsEuclideanSubgaussian.integral_exp_add_quarter_norm_sq_le {d : ℕ} [NeZero d] {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsEuclideanSubgaussian σ P) (A : ℝ) :
    ∫ x, Real.exp (A * ‖x‖ + ‖x‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2)) ∂P ≤
      2 * Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2) := by
  calc ∫ x, Real.exp (A * ‖x‖ + ‖x‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2)) ∂P
    _ ≤ ∫ x, Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2) *
          Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) ∂P :=
        integral_mono (h.integrable_exp_add_quarter_norm_sq A) (h.integrable_exp.const_mul _)
          (exp_add_quarter_norm_sq_le h.sigma_pos A)
    _ = Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2) *
          ∫ x, Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) ∂P := integral_const_mul _ _
    _ ≤ Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left h.integral_exp_le (Real.exp_nonneg _)
    _ = 2 * Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2) := mul_comm _ _

/-- Exponential-linear integrability `x ↦ exp (A ‖x‖)` under `IsEuclideanSubgaussian`. -/
theorem IsEuclideanSubgaussian.integrable_exp_mul_norm {d : ℕ} [NeZero d] {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsEuclideanSubgaussian σ P) (A : ℝ) :
    Integrable (fun x ↦ Real.exp (A * ‖x‖)) P := by
  refine (h.integrable_exp_add_quarter_norm_sq A).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity))

/-- Exponential-linear integral bound `∫ exp(A ‖x‖) dP ≤ 2 exp(d σ² A² / 2)`. -/
theorem IsEuclideanSubgaussian.integral_exp_mul_norm_le {d : ℕ} [NeZero d] {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsEuclideanSubgaussian σ P) (A : ℝ) :
    ∫ x, Real.exp (A * ‖x‖) ∂P ≤ 2 * Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2 / 2) := by
  have hσ := h.sigma_pos
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      Real.exp (A * ‖x‖) ≤
        Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2 / 2) *
          Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) := fun x ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hnn : 0 ≤ (‖x‖ - (d : ℝ) * σ ^ 2 * A) ^ 2 / (2 * (d : ℝ) * σ ^ 2) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hident :
        ((d : ℝ) * σ ^ 2 * A ^ 2 / 2 + ‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) - A * ‖x‖ =
        (‖x‖ - (d : ℝ) * σ ^ 2 * A) ^ 2 / (2 * (d : ℝ) * σ ^ 2) := by
      field_simp [hσ.ne', hd.ne']; ring
    linarith
  calc ∫ x, Real.exp (A * ‖x‖) ∂P
    _ ≤ ∫ x, Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2 / 2) *
          Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) ∂P :=
        integral_mono (h.integrable_exp_mul_norm A) (h.integrable_exp.const_mul _) hpt
    _ = Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2 / 2) *
          ∫ x, Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) ∂P :=
        integral_const_mul _ _
    _ ≤ Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2 / 2) * 2 :=
        mul_le_mul_of_nonneg_left h.integral_exp_le (Real.exp_nonneg _)
    _ = 2 * Real.exp ((d : ℝ) * σ ^ 2 * A ^ 2 / 2) := mul_comm _ _

/-! ### 3. Exchangeable Maximal Inequality and Uniform Empirical Subgaussian Proxy -/

private def prefixAvg {N : ℕ} (w : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : ℝ :=
  ((n.val + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1), if i.val ≤ n.val then w i else 0

private def lastExceedEvent {N : ℕ} (a : ℝ) (n : Fin (N + 1)) : Set (Fin (N + 1) → ℝ) :=
  {w | a < prefixAvg w n ∧ ∀ m : Fin (N + 1), n.val < m.val → prefixAvg w m ≤ a}

private lemma prefixAvg_comp_swap {N : ℕ} (w : Fin (N + 1) → ℝ) (m i : Fin (N + 1))
    (hi : i.val ≤ m.val) :
    prefixAvg (w ∘ Equiv.swap 0 i) m = prefixAvg w m := by
  dsimp only [prefixAvg]
  congr 1
  have hcongr :
      (∑ j : Fin (N + 1), if j.val ≤ m.val then (w ∘ Equiv.swap 0 i) j else 0) =
        ∑ j : Fin (N + 1),
          (fun k : Fin (N + 1) ↦ if k.val ≤ m.val then w k else 0) (Equiv.swap 0 i j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : ((Equiv.swap (0 : Fin (N + 1)) i j).val ≤ m.val) ↔ j.val ≤ m.val := by
      by_cases hj0 : j = 0
      · subst hj0; simp [hi]
      · by_cases hji : j = i
        · subst hji; simp [hi]
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hji]
    simp only [Function.comp_apply, hiff]
  exact hcongr.trans (Equiv.sum_comp (Equiv.swap (0 : Fin (N + 1)) i)
    (fun k ↦ if k.val ≤ m.val then w k else 0))

private lemma preimage_swap_lastExceedEvent {N : ℕ} (a : ℝ) (n i : Fin (N + 1))
    (hi : i.val ≤ n.val) :
    (fun w : Fin (N + 1) → ℝ ↦ w ∘ Equiv.swap 0 i) ⁻¹' lastExceedEvent a n =
      lastExceedEvent a n := by
  ext w
  simp only [mem_preimage, lastExceedEvent, mem_ofPred_eq]
  rw [prefixAvg_comp_swap w n i hi]
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ imp_congr_right fun hnm ↦ ?_
  rw [prefixAvg_comp_swap w m i (hi.trans hnm.le)]

private lemma measurableSet_lastExceedEvent {N : ℕ} (a : ℝ) (n : Fin (N + 1)) :
    MeasurableSet (lastExceedEvent a n) := by
  have hm_avg : ∀ m : Fin (N + 1), Measurable (fun w : Fin (N + 1) → ℝ ↦ prefixAvg w m) :=
    fun m ↦ measurable_const.mul <| Finset.measurable_sum _ fun i _ ↦ by
      by_cases h : i.val ≤ m.val <;> simp [h, measurable_pi_apply]
  change MeasurableSet ({w | a < prefixAvg w n} ∩
    {w | ∀ m : Fin (N + 1), n.val < m.val → prefixAvg w m ≤ a})
  refine (measurableSet_lt measurable_const (hm_avg n)).inter ?_
  have hfin : MeasurableSet (⋂ m : Fin (N + 1),
      {w : Fin (N + 1) → ℝ | n.val < m.val → prefixAvg w m ≤ a}) :=
    MeasurableSet.iInter fun m ↦ by
      by_cases h : n.val < m.val
      · simp [h, measurableSet_le (hm_avg m) measurable_const]
      · simp [h]
  convert hfin using 1
  ext w; simp

private lemma disjoint_lastExceedEvent {N : ℕ} (a : ℝ) :
    Pairwise (Function.onFun Disjoint (lastExceedEvent (N := N) a)) := by
  intro n₁ n₂ hne
  change Disjoint (lastExceedEvent a n₁) (lastExceedEvent a n₂)
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact not_le_of_gt hw₂.1 (hw₁.2 n₂ hlt)
  · exact not_le_of_gt hw₁.1 (hw₂.2 n₁ hgt)

private lemma iUnion_lastExceedEvent {N : ℕ} (a : ℝ) :
    (⋃ n : Fin (N + 1), lastExceedEvent a n) =
      {w : Fin (N + 1) → ℝ | ∃ n : Fin (N + 1), a < prefixAvg w n} := by
  ext w
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, _⟩; exact ⟨n, hn⟩
  · rintro ⟨n₀, hn₀⟩
    let S : Finset (Fin (N + 1)) := Finset.univ.filter (fun m ↦ a < prefixAvg w m)
    have hS : S.Nonempty := ⟨n₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn₀⟩⟩
    refine ⟨S.max' hS, (Finset.mem_filter.1 (Finset.max'_mem S hS)).2, fun m hm ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hmS : m ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
    exact not_le_of_gt hm (Finset.le_max' S m hmS)

private lemma measure_exists_prefixAvg_gt_le {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hnn : ∀ᵐ u ∂ν, 0 ≤ u) (a : ℝ) :
    let μN := Measure.pi (fun _ : Fin (N + 1) ↦ ν)
    ENNReal.ofReal a * μN {w | ∃ n : Fin (N + 1), a < prefixAvg w n} ≤
      ∫⁻ u, ENNReal.ofReal u ∂ν := by
  intro μN
  rw [← iUnion_lastExceedEvent a,
    measure_iUnion (disjoint_lastExceedEvent a) (measurableSet_lastExceedEvent a),
    tsum_eq_sum fun x hx ↦ (hx (Finset.mem_univ x)).elim, Finset.mul_sum]
  have hstep : ∀ n : Fin (N + 1),
      ENNReal.ofReal a * μN (lastExceedEvent a n) ≤
        ∫⁻ w in lastExceedEvent a n, ENNReal.ofReal (w 0) ∂μN := by
    intro n
    have hE_meas := measurableSet_lastExceedEvent a n
    have hswap_eq : ∀ i : Fin (N + 1), i.val ≤ n.val →
        (∫⁻ w in lastExceedEvent a n, ENNReal.ofReal (w i) ∂μN) =
          ∫⁻ w in lastExceedEvent a n, ENNReal.ofReal (w 0) ∂μN := by
      intro i hi
      let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) ↦ ℝ) (Equiv.swap 0 i)
      have hmp : MeasurePreserving e μN μN :=
        measurePreserving_piCongrLeft (fun _ : Fin (N + 1) ↦ ν) (Equiv.swap 0 i)
      have he_apply : ∀ w j, e w j = w (Equiv.swap 0 i j) := fun w j ↦ by
        conv_lhs => rw [← Equiv.swap_apply_self 0 i j, MeasurableEquiv.piCongrLeft_apply_apply]
      have he_coe : (e : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ)) =
          fun w ↦ w ∘ Equiv.swap 0 i := by ext w j; exact he_apply w j
      have hpre : e ⁻¹' lastExceedEvent a n = lastExceedEvent a n := by
        rw [he_coe]
        exact preimage_swap_lastExceedEvent a n i hi
      have h0 : ∀ w : Fin (N + 1) → ℝ, e w 0 = w i := fun w ↦ by
        rw [he_apply, Equiv.swap_apply_left]
      calc (∫⁻ w in lastExceedEvent a n, ENNReal.ofReal (w i) ∂μN)
        _ = ∫⁻ w in e ⁻¹' lastExceedEvent a n, ENNReal.ofReal (e w 0) ∂μN := by
            rw [hpre]; simp only [h0]
        _ = ∫⁻ w in lastExceedEvent a n, ENNReal.ofReal (w 0) ∂μN :=
            hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
              (fun w ↦ ENNReal.ofReal (w 0)) (lastExceedEvent a n)
    have hcard_pos : ((n.val + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have hcard_top : ((n.val + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hsum_eq :
        ((n.val + 1 : ℕ) : ℝ≥0∞) * (∫⁻ w in lastExceedEvent a n, ENNReal.ofReal (w 0) ∂μN) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ i.val ≤ n.val),
            ∫⁻ w in lastExceedEvent a n, ENNReal.ofReal (w i) ∂μN := by
      have hfilt_card :
          (Finset.univ.filter (fun i : Fin (N + 1) ↦ i.val ≤ n.val)).card = n.val + 1 := by
        have heq : Finset.univ.filter (fun i : Fin (N + 1) ↦ i.val ≤ n.val) =
            (Finset.range (n.val + 1)).attach.map
              ⟨fun k ↦ ⟨k.val, (Finset.mem_range.1 k.property).trans_le n.isLt⟩,
                fun k₁ k₂ h ↦ Subtype.ext (Fin.mk.inj_iff.1 h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, true_and]
          constructor
          · intro hi; exact ⟨⟨i.val, Finset.mem_range.2 (Nat.lt_succ_of_le hi)⟩, rfl⟩
          · rintro ⟨⟨k, hk⟩, rfl⟩; exact Nat.le_of_lt_succ (Finset.mem_range.1 hk)
        rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [Finset.sum_congr rfl fun i hi ↦ hswap_eq i (Finset.mem_filter.1 hi).2,
        Finset.sum_const, hfilt_card, nsmul_eq_mul]
    have hae_nn : ∀ᵐ w ∂μN, ∀ i : Fin (N + 1), 0 ≤ w i := by
      rw [eventually_all]
      intro i
      exact (measurePreserving_eval (fun _ : Fin (N + 1) ↦ ν) i).quasiMeasurePreserving.ae hnn
    have havg_le :
        ENNReal.ofReal ((n.val + 1 : ℕ) * a) * μN (lastExceedEvent a n) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ i.val ≤ n.val),
            ∫⁻ w in lastExceedEvent a n, ENNReal.ofReal (w i) ∂μN := by
      rw [← lintegral_finsetSum _ fun i _ ↦ (measurable_pi_apply i).ennreal_ofReal]
      have hconst : ENNReal.ofReal ((n.val + 1 : ℕ) * a) * μN (lastExceedEvent a n) =
          ∫⁻ _ in lastExceedEvent a n, ENNReal.ofReal ((n.val + 1 : ℕ) * a) ∂μN := by
        rw [setLIntegral_const]
      rw [hconst]
      refine setLIntegral_mono_ae ((Finset.measurable_sum _ fun i _ ↦
          (measurable_pi_apply i).ennreal_ofReal).aemeasurable) (hae_nn.mono fun w hw hmem ↦ ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgt : a < prefixAvg w n := hmem.1
      dsimp only [prefixAvg] at hgt
      have hpos : (0 : ℝ) < (n.val + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos _)
      have hsum_filt :
          (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ i.val ≤ n.val), w i) =
            ∑ i : Fin (N + 1), if i.val ≤ n.val then w i else 0 :=
        Finset.sum_filter _ _
      rw [← hsum_filt] at hgt
      linarith [(lt_inv_mul_iff₀ hpos).mp hgt]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc, ← hsum_eq]
      at havg_le
    have hmul_inv := mul_le_mul_of_nonneg_left havg_le (bot_le : 0 ≤ ((n.val + 1 : ℕ) : ℝ≥0∞)⁻¹)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_pos hcard_top, one_mul] at hmul_inv
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hcard_pos hcard_top, one_mul] at hmul_inv
  refine (Finset.sum_le_sum fun n _ ↦ hstep n).trans ?_
  have hdisj_sum :
      (∑ n : Fin (N + 1), ∫⁻ w in lastExceedEvent a n, ENNReal.ofReal (w 0) ∂μN) =
        ∫⁻ w in ⋃ n : Fin (N + 1), lastExceedEvent a n, ENNReal.ofReal (w 0) ∂μN := by
    symm
    rw [lintegral_iUnion (measurableSet_lastExceedEvent a) (disjoint_lastExceedEvent a),
      tsum_eq_sum fun x hx ↦ (hx (Finset.mem_univ x)).elim]
  rw [hdisj_sum]
  calc (∫⁻ w in ⋃ n : Fin (N + 1), lastExceedEvent a n, ENNReal.ofReal (w 0) ∂μN)
    _ ≤ ∫⁻ w, ENNReal.ofReal (w 0) ∂μN := setLIntegral_le_lintegral _ _
    _ = ∫⁻ u, ENNReal.ofReal u ∂ν :=
        (measurePreserving_eval (fun _ : Fin (N + 1) ↦ ν) 0).lintegral_comp (by fun_prop)

private def expDecayPoly (a : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, ((k.factorial : ℝ) / ((j.factorial : ℝ) * a ^ (k - j))) * u ^ j

private lemma hasDerivAt_neg_exp_mul_expDecayPoly {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k)
    (u : ℝ) :
    HasDerivAt (fun x ↦ -Real.exp (-a * x) * expDecayPoly a k x)
      ((k : ℝ) * u ^ (k - 1) * Real.exp (-a * u)) u := by
  have hd_exp : HasDerivAt (fun x ↦ -Real.exp (-a * x)) (a * Real.exp (-a * u)) u := by
    have h1 : HasDerivAt (fun x ↦ -a * x) (-a) u :=
      by simpa using (hasDerivAt_id u).const_mul (-a)
    exact h1.exp.neg.congr_deriv (by ring)
  have hd_poly : HasDerivAt (expDecayPoly a k)
      (∑ j ∈ Finset.range k,
        ((k.factorial : ℝ) / ((j.factorial : ℝ) * a ^ (k - j))) * ((j : ℝ) * u ^ (j - 1))) u := by
    unfold expDecayPoly
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    rcases j with _ | m
    · simp [hasDerivAt_const]
    · simpa [Nat.succ_sub_one] using ((hasDerivAt_pow (m + 1) u).const_mul
        ((k.factorial : ℝ) / (((m + 1).factorial : ℝ) * a ^ (k - (m + 1)))))
  refine (hd_exp.mul hd_poly).congr_deriv ?_
  have htele : a * expDecayPoly a k u -
      (∑ j ∈ Finset.range k,
        ((k.factorial : ℝ) / ((j.factorial : ℝ) * a ^ (k - j))) * ((j : ℝ) * u ^ (j - 1))) =
      (k : ℝ) * u ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_eq_add_one]
    unfold expDecayPoly
    rw [Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    have hsum_eq :
        (∑ j ∈ Finset.range m,
          a * (((m + 1).factorial : ℝ) / ((j.factorial : ℝ) * a ^ (m + 1 - j)) * u ^ j)) =
        ∑ j ∈ Finset.range m,
          (((m + 1).factorial : ℝ) / (((j + 1).factorial : ℝ) * a ^ (m + 1 - (j + 1)))) *
            (((j + 1 : ℕ) : ℝ) * u ^ j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.1 hj
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      have hsub2 : m + 1 - (j + 1) = m - j := by omega
      rw [hsub, hsub2, pow_succ]
      have hfac_eq : (((j + 1).factorial : ℝ)) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
      have hap : a ^ (m - j) ≠ 0 := pow_ne_zero _ ha.ne'
      rw [hfac_eq]
      field_simp [ha.ne', hjf, hj1, hap]
    rw [hsum_eq, show m + 1 - m = 1 by omega, pow_one]
    have hlast : a * (((m + 1).factorial : ℝ) / ((m.factorial : ℝ) * a) * u ^ m) =
        ((m + 1 : ℕ) : ℝ) * u ^ m := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      field_simp [ha.ne', hmf]
    rw [hlast]
    ring
  linear_combination Real.exp (-a * u) * htele

private lemma tendsto_neg_exp_mul_expDecayPoly_atTop {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun x ↦ -Real.exp (-a * x) * expDecayPoly a k x) atTop (𝓝 0) := by
  unfold expDecayPoly
  suffices Tendsto (fun x ↦ ∑ j ∈ Finset.range k,
      ((k.factorial : ℝ) / ((j.factorial : ℝ) * a ^ (k - j))) *
        (x ^ j * Real.exp (-a * x))) atTop (𝓝 0) by
    have hneg : Tendsto (fun x ↦ -∑ j ∈ Finset.range k,
        ((k.factorial : ℝ) / ((j.factorial : ℝ) * a ^ (k - j))) *
          (x ^ j * Real.exp (-a * x))) atTop (𝓝 0) := by
      simpa using this.neg
    refine hneg.congr fun x ↦ ?_
    rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm : ∀ j : ℕ, Tendsto (fun x : ℝ ↦
      ((k.factorial : ℝ) / ((j.factorial : ℝ) * a ^ (k - j))) *
        (x ^ j * Real.exp (-a * x))) atTop (𝓝 0) := fun j ↦ by
    have hbase := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (tendsto_id.const_mul_atTop ha)).const_mul
        (((k.factorial : ℝ) / ((j.factorial : ℝ) * a ^ (k - j))) / a ^ j)
    rw [mul_zero] at hbase
    refine hbase.congr fun x ↦ ?_
    have hap : a ^ j ≠ 0 := pow_ne_zero j ha.ne'
    dsimp only [Function.comp_apply, id_eq]
    rw [mul_pow]
    field_simp [hap]
  refine Finset.induction_on (Finset.range k) (by simp) fun j s hjs ih ↦ ?_
  simp_rw [Finset.sum_insert hjs]
  simpa using (hterm j).add ih

private lemma continuous_neg_exp_mul_expDecayPoly (a : ℝ) (k : ℕ) :
    Continuous (fun x ↦ -Real.exp (-a * x) * expDecayPoly a k x) := by
  unfold expDecayPoly; fun_prop

private lemma integrableOn_Ioi_pow_mul_two_rpow_neg {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun u : ℝ ↦ (k : ℝ) * u ^ (k - 1) * (2 : ℝ) ^ (-u)) (Ioi b) := by
  have ha : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcongr : EqOn (fun u : ℝ ↦ (k : ℝ) * u ^ (k - 1) * (2 : ℝ) ^ (-u))
      (fun u : ℝ ↦ (k : ℝ) * u ^ (k - 1) * Real.exp (-Real.log 2 * u)) (Ioi b) := fun u _ ↦ by
    dsimp only
    rw [Real.rpow_def_of_pos zero_lt_two]; ring_nf
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
  exact integrableOn_Ioi_deriv_of_nonneg
    (continuous_neg_exp_mul_expDecayPoly (Real.log 2) k).continuousWithinAt
    (fun u _ ↦ hasDerivAt_neg_exp_mul_expDecayPoly ha hk u)
    (fun u hu ↦ by have hu0 : 0 ≤ u := hb.trans (mem_Ioi.1 hu).le; positivity)
    (tendsto_neg_exp_mul_expDecayPoly_atTop ha k)

private lemma integral_Ioi_pow_mul_two_rpow_neg {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb : 0 ≤ b) :
    ∫ u in Ioi b, (k : ℝ) * u ^ (k - 1) * (2 : ℝ) ^ (-u) =
      (2 : ℝ) ^ (-b) * expDecayPoly (Real.log 2) k b := by
  have ha : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcongr : EqOn (fun u : ℝ ↦ (k : ℝ) * u ^ (k - 1) * (2 : ℝ) ^ (-u))
      (fun u : ℝ ↦ (k : ℝ) * u ^ (k - 1) * Real.exp (-Real.log 2 * u)) (Ioi b) := fun u _ ↦ by
    dsimp only
    rw [Real.rpow_def_of_pos zero_lt_two]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg
    (continuous_neg_exp_mul_expDecayPoly (Real.log 2) k).continuousWithinAt
    (fun u _ ↦ hasDerivAt_neg_exp_mul_expDecayPoly ha hk u)
    (fun u hu ↦ by have hu0 : 0 ≤ u := hb.trans (mem_Ioi.1 hu).le; positivity)
    (tendsto_neg_exp_mul_expDecayPoly_atTop ha k)
  rw [hint, Real.rpow_def_of_pos zero_lt_two]
  ring_nf

private lemma integrableOn_and_integral_Ioi_inv_two_rpow_sub_one :
    IntegrableOn (fun u : ℝ ↦ ((2 : ℝ) ^ u - 1)⁻¹) (Ioi (1 : ℝ)) ∧
      ∫ u in Ioi (1 : ℝ), ((2 : ℝ) ^ u - 1)⁻¹ = 1 := by
  have ha : 0 < Real.log 2 := Real.log_pos one_lt_two
  let F : ℝ → ℝ := fun x ↦ Real.log (Real.exp (Real.log 2 * x) - 1) / Real.log 2 - x
  have hexp_eq : ∀ x : ℝ, (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) :=
    fun x ↦ Real.rpow_def_of_pos zero_lt_two x
  have hpos_sub : ∀ x : ℝ, 0 < x → 0 < Real.exp (Real.log 2 * x) - 1 := fun x hx ↦
    sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos ha hx))
  have hF_cont : ContinuousWithinAt F (Ici 1) 1 := by
    refine ContinuousAt.continuousWithinAt ?_
    have hcont_in : Continuous (fun y : ℝ ↦ Real.exp (Real.log 2 * y) - 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const
    exact ((hcont_in.continuousAt (x := 1)).log (hpos_sub 1 zero_lt_one).ne').div_const _ |>.sub
      continuousAt_id
  have hF_deriv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt F (((2 : ℝ) ^ x - 1)⁻¹) x := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans (mem_Ioi.1 hx)
    have hsub : 0 < Real.exp (Real.log 2 * x) - 1 := hpos_sub x hx0
    have hd_in : HasDerivAt (fun y : ℝ ↦ Real.exp (Real.log 2 * y) - 1)
        (Real.log 2 * Real.exp (Real.log 2 * x)) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul (Real.log 2)).exp.sub_const 1)
    have hd_log := (hd_in.log hsub.ne').div_const (Real.log 2) |>.sub (hasDerivAt_id x)
    refine hd_log.congr_deriv ?_
    rw [hexp_eq x]
    field_simp [ha.ne', hsub.ne']
    ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hcongr : F =ᶠ[atTop] fun x ↦ Real.log (1 - Real.exp (-Real.log 2 * x)) / Real.log 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [F]
      have h1 : Real.exp (Real.log 2 * x) - 1 =
          Real.exp (Real.log 2 * x) * (1 - Real.exp (-Real.log 2 * x)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        have hsum : Real.log 2 * x + -Real.log 2 * x = 0 := by ring
        rw [hsum, Real.exp_zero]
      have h2 : 0 < 1 - Real.exp (-Real.log 2 * x) := by
        rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
      rw [h1, Real.log_mul (Real.exp_pos _).ne' h2.ne', Real.log_exp]
      field_simp [ha.ne']
      ring
    rw [tendsto_congr' hcongr]
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-Real.log 2 * x)) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
        (tendsto_id.const_mul_atTop ha)
      refine h0.congr fun x ↦ ?_
      simp [neg_mul]
    have h1 : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-Real.log 2 * x)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hexp0
    rw [sub_zero] at h1
    simpa using (h1.log one_ne_zero).div_const (Real.log 2)
  have hnn : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ ((2 : ℝ) ^ x - 1)⁻¹ := fun x hx ↦ by
    rw [hexp_eq x]
    exact inv_nonneg.2 (hpos_sub x (zero_lt_one.trans (mem_Ioi.1 hx))).le
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv hnn hF_lim
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hF_cont hF_deriv hnn hF_lim, hval.trans ?_⟩
  dsimp only [F]
  rw [mul_one, Real.exp_log zero_lt_two]
  norm_num

private lemma two_rpow_sub_one_ge_half {u : ℝ} (hu : 1 ≤ u) :
    (2 : ℝ) ^ (u - 1) ≤ (2 : ℝ) ^ u - 1 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (u - 1) := Real.one_le_rpow one_le_two (sub_nonneg.2 hu)
  have h2 : (2 : ℝ) ^ u = 2 * (2 : ℝ) ^ (u - 1) := by
    conv_lhs => rw [show u = 1 + (u - 1) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
  linarith

private lemma three_mul_fac_mul_three_halves_pow_le :
    ∀ k : ℕ, 4 ≤ k → 3 * (k.factorial : ℝ) * ((3 : ℝ) / 2) ^ k ≤ 2 * (k : ℝ) ^ k - 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hbern : 2 * (m : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ m := by
      have hge2 : (-2 : ℝ) ≤ 1 / (m : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
        linarith
      have h1 : 1 + (m : ℝ) * (1 / (m : ℝ)) ≤ (1 + 1 / (m : ℝ)) ^ m :=
        one_add_mul_le_pow hge2 m
      rw [mul_one_div_cancel hm_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hm_pos.le m)
      have hrhs : (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m = ((m + 1 : ℕ) : ℝ) ^ m := by
        rw [← mul_pow, add_mul, one_mul, one_div_mul_cancel hm_pos.ne', Nat.cast_add, Nat.cast_one]
      linarith
    have hpow_succ : ((m + 1 : ℕ) : ℝ) ^ (m + 1) = ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ m :=
      pow_succ' _ m
    have hfac_succ : 3 * ((m + 1).factorial : ℝ) * ((3 : ℝ) / 2) ^ (m + 1) =
        ((3 : ℝ) / 2) * ((m + 1 : ℕ) : ℝ) * (3 * (m.factorial : ℝ) * ((3 : ℝ) / 2) ^ m) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
    rw [hfac_succ, hpow_succ]
    have hm1_ge : (5 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ m + 1)
    have hm_pow_ge : (1 : ℝ) ≤ (m : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
    have hstep1 : ((3 : ℝ) / 2) * ((m + 1 : ℕ) : ℝ) * (3 * (m.factorial : ℝ) * ((3 : ℝ) / 2) ^ m) ≤
        ((3 : ℝ) / 2) * ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) ^ m - 1) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hstep2 : 4 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ m ≤
        2 * (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ m) := by
      nlinarith
    nlinarith

private lemma expDecayPoly_one_le_of_ge_three {k : ℕ} (hk : 3 ≤ k) :
    expDecayPoly (Real.log 2) k 1 ≤ 2 * (k : ℝ) ^ k - 1 := by
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinv_le : (Real.log 2)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ hlog2_pos (by norm_num)]
    linarith
  by_cases hk3 : k = 3
  · subst hk3
    unfold expDecayPoly
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, one_pow, mul_one, zero_add]
    have h1 : (Real.log 2) ^ 1 ≥ 2 / 3 := by linarith
    have h2 : (Real.log 2) ^ 2 ≥ (2 / 3) ^ 2 := pow_le_pow_left₀ (by norm_num) hlog2.le 2
    have h3 : (Real.log 2) ^ 3 ≥ (2 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog2.le 3
    have hd1 : (6 : ℝ) / (2 * (Real.log 2) ^ 1) ≤ 6 / (2 * (2 / 3)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hd2 : (6 : ℝ) / (1 * (Real.log 2) ^ 2) ≤ 6 / (1 * (2 / 3) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hd3 : (6 : ℝ) / (1 * (Real.log 2) ^ 3) ≤ 6 / (1 * (2 / 3) ^ 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    norm_num at hd1 hd2 hd3 ⊢
    linarith
  · have hk4 : 4 ≤ k := by omega
    unfold expDecayPoly
    have hterm : ∀ j ∈ Finset.range k,
        ((k.factorial : ℝ) / ((j.factorial : ℝ) * (Real.log 2) ^ (k - j))) * (1 : ℝ) ^ j ≤
          (k.factorial : ℝ) * ((3 : ℝ) / 2) ^ k * ((2 : ℝ) / 3) ^ j := by
      intro j hj
      have hjk : j ≤ k := (Finset.mem_range.1 hj).le
      have hjf : (1 : ℝ) ≤ j.factorial := Nat.one_le_cast.2 (Nat.factorial_pos j)
      have hpow : ((Real.log 2) ^ (k - j))⁻¹ ≤ ((3 : ℝ) / 2) ^ (k - j) := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hinv_le (k - j)
      rw [one_pow, mul_one, div_eq_mul_inv, mul_inv]
      have h1 : (j.factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hjf
      have h2 : ((3 : ℝ) / 2) ^ (k - j) = ((3 : ℝ) / 2) ^ k * ((2 : ℝ) / 3) ^ j := by
        have hprod : ((3 : ℝ) / 2) ^ (k - j) * ((3 : ℝ) / 2) ^ j = ((3 : ℝ) / 2) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hjk]
        have hinv_j : ((3 : ℝ) / 2) ^ j * ((2 : ℝ) / 3) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        calc ((3 : ℝ) / 2) ^ (k - j)
          _ = ((3 : ℝ) / 2) ^ (k - j) * (((3 : ℝ) / 2) ^ j * ((2 : ℝ) / 3) ^ j) := by
              rw [hinv_j, mul_one]
          _ = (((3 : ℝ) / 2) ^ (k - j) * ((3 : ℝ) / 2) ^ j) * ((2 : ℝ) / 3) ^ j := by ring
          _ = ((3 : ℝ) / 2) ^ k * ((2 : ℝ) / 3) ^ j := by rw [hprod]
      calc (k.factorial : ℝ) * ((j.factorial : ℝ)⁻¹ * ((Real.log 2) ^ (k - j))⁻¹)
        _ ≤ (k.factorial : ℝ) * (1 * ((3 : ℝ) / 2) ^ (k - j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 hpow (by positivity) zero_le_one)
              (by positivity)
        _ = (k.factorial : ℝ) * ((3 : ℝ) / 2) ^ k * ((2 : ℝ) / 3) ^ j := by rw [one_mul, h2]; ring
    have hgeom : (∑ j ∈ Finset.range k, ((2 : ℝ) / 3) ^ j) ≤ 3 := by
      rw [geom_sum_eq (by norm_num : ((2 : ℝ) / 3) ≠ 1)]
      have hnn : 0 ≤ ((2 : ℝ) / 3) ^ k := by positivity
      have hden : ((2 : ℝ) / 3 - 1) = -1 / 3 := by norm_num
      rw [hden]
      linarith
    calc ∑ j ∈ Finset.range k,
          ((k.factorial : ℝ) / ((j.factorial : ℝ) * (Real.log 2) ^ (k - j))) * (1 : ℝ) ^ j
      _ ≤ ∑ j ∈ Finset.range k, (k.factorial : ℝ) * ((3 : ℝ) / 2) ^ k * ((2 : ℝ) / 3) ^ j :=
          Finset.sum_le_sum hterm
      _ = (k.factorial : ℝ) * ((3 : ℝ) / 2) ^ k * ∑ j ∈ Finset.range k, ((2 : ℝ) / 3) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (k.factorial : ℝ) * ((3 : ℝ) / 2) ^ k * 3 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 3 * (k.factorial : ℝ) * ((3 : ℝ) / 2) ^ k := by ring
      _ ≤ 2 * (k : ℝ) ^ k - 1 := three_mul_fac_mul_three_halves_pow_le k hk4

private lemma lintegral_Ioi_one_tail_le (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ≥0∞) * (∫⁻ u in Ioi (1 : ℝ),
        ENNReal.ofReal (((2 : ℝ) ^ u - 1)⁻¹ * u ^ (k - 1))) ≤
      ENNReal.ofReal (2 * (k : ℝ) ^ k - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hpush :
      (k : ℝ≥0∞) * (∫⁻ u in Ioi (1 : ℝ),
        ENNReal.ofReal (((2 : ℝ) ^ u - 1)⁻¹ * u ^ (k - 1))) =
        ∫⁻ u in Ioi (1 : ℝ),
          ENNReal.ofReal ((k : ℝ) * u ^ (k - 1) * ((2 : ℝ) ^ u - 1)⁻¹) := by
    rw [← ENNReal.ofReal_natCast, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu1 : 1 < u := mem_Ioi.1 hu
    have hsub : 0 < (2 : ℝ) ^ u - 1 :=
      sub_pos.2 (Real.one_lt_rpow one_lt_two (zero_lt_one.trans hu1))
    have hpow : 0 ≤ u ^ (k - 1) := pow_nonneg (zero_le_one.trans hu1.le) _
    rw [← ENNReal.ofReal_mul hk_pos.le]
    congr 1; ring
  rw [hpush]
  by_cases hk1 : k = 1
  · subst hk1
    obtain ⟨hint, hval⟩ := integrableOn_and_integral_Ioi_inv_two_rpow_sub_one
    have hnn : ∀ᵐ u ∂volume.restrict (Ioi (1 : ℝ)), 0 ≤ ((2 : ℝ) ^ u - 1)⁻¹ :=
      (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
        inv_nonneg.2 (sub_pos.2 (Real.one_lt_rpow one_lt_two (zero_lt_one.trans (mem_Ioi.1 hu)))).le
    have heq :
        (∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal ((1 : ℝ) * u ^ 0 * ((2 : ℝ) ^ u - 1)⁻¹)) =
          ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (((2 : ℝ) ^ u - 1)⁻¹) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp
    simp only [Nat.cast_one, Nat.sub_self]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]
    norm_num
  · by_cases hk2 : k = 2
    · subst hk2
      have hsplit : Ioi (1 : ℝ) = Ioc 1 2 ∪ Ioi 2 := by
        ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
        exact ⟨fun h ↦ (le_or_gt x 2).imp (fun h2 ↦ ⟨h, h2⟩) id,
          fun h ↦ h.elim And.left (fun h2 ↦ by linarith)⟩
      rw [hsplit, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
      have hint1 : IntegrableOn (fun u : ℝ ↦ (2 : ℝ) * u * (2 : ℝ) ^ (-u)) (Ioi 1) := by
        simpa using integrableOn_Ioi_pow_mul_two_rpow_neg (k := 2) (by omega) zero_le_one
      have hint2 : IntegrableOn (fun u : ℝ ↦ (2 : ℝ) * u * (2 : ℝ) ^ (-u)) (Ioi 2) := by
        simpa using integrableOn_Ioi_pow_mul_two_rpow_neg (k := 2) (by omega) zero_le_two
      have hint_ioc : IntegrableOn (fun u : ℝ ↦ (2 : ℝ) * u * (2 : ℝ) ^ (-u)) (Ioc 1 2) :=
        hint1.mono_set Ioc_subset_Ioi_self
      have hpt_ioc : ∀ u ∈ Ioc (1 : ℝ) 2,
          ((2 : ℕ) : ℝ) * u ^ (2 - 1) * ((2 : ℝ) ^ u - 1)⁻¹ ≤
            2 * ((2 : ℝ) * u * (2 : ℝ) ^ (-u)) := fun u hu ↦ by
        have hu1 : 1 < u := (mem_Ioc.1 hu).1
        have hge := two_rpow_sub_one_ge_half hu1.le
        have hpos_half : 0 < (2 : ℝ) ^ (u - 1) := Real.rpow_pos_of_pos zero_lt_two _
        have hinv_le : ((2 : ℝ) ^ u - 1)⁻¹ ≤ 2 * (2 : ℝ) ^ (-u) := by
          refine (inv_anti₀ hpos_half hge).trans_eq ?_
          rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg_one,
            Real.rpow_neg zero_le_two]
          ring
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 2 * u)
      have hpt_ioi : ∀ u ∈ Ioi (2 : ℝ),
          ((2 : ℕ) : ℝ) * u ^ (2 - 1) * ((2 : ℝ) ^ u - 1)⁻¹ ≤
            (4 / 3 : ℝ) * ((2 : ℝ) * u * (2 : ℝ) ^ (-u)) := fun u hu ↦ by
        have hu2 : 2 < u := mem_Ioi.1 hu
        have hge4 : (4 : ℝ) ≤ (2 : ℝ) ^ u := by
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le one_le_two hu2.le
        have hsub_ge : (3 / 4 : ℝ) * (2 : ℝ) ^ u ≤ (2 : ℝ) ^ u - 1 := by linarith
        have hinv_le : ((2 : ℝ) ^ u - 1)⁻¹ ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ (-u) := by
          rw [Real.rpow_neg zero_le_two]
          have hpos4 : 0 < (3 / 4 : ℝ) * (2 : ℝ) ^ u := by positivity
          exact (inv_anti₀ hpos4 hsub_ge).trans_eq (by field_simp)
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 2 * u)
      have hl1 :
          (∫⁻ u in Ioc (1 : ℝ) 2,
              ENNReal.ofReal (((2 : ℕ) : ℝ) * u ^ (2 - 1) * ((2 : ℝ) ^ u - 1)⁻¹)) ≤
            ENNReal.ofReal (2 * ∫ u in Ioc (1 : ℝ) 2, (2 : ℝ) * u * (2 : ℝ) ^ (-u)) := by
        rw [← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hint_ioc.const_mul 2)
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
              have : 0 ≤ u := zero_le_one.trans (mem_Ioc.1 hu).1.le; positivity)]
        exact setLIntegral_mono (by fun_prop) fun u hu ↦ ENNReal.ofReal_le_ofReal (hpt_ioc u hu)
      have hl2 :
          (∫⁻ u in Ioi (2 : ℝ),
              ENNReal.ofReal (((2 : ℕ) : ℝ) * u ^ (2 - 1) * ((2 : ℝ) ^ u - 1)⁻¹)) ≤
            ENNReal.ofReal
              ((4 / 3 : ℝ) * ∫ u in Ioi (2 : ℝ), (2 : ℝ) * u * (2 : ℝ) ^ (-u)) := by
        rw [← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hint2.const_mul (4 / 3))
            ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
              have : 0 ≤ u := zero_le_two.trans (mem_Ioi.1 hu).le; positivity)]
        exact setLIntegral_mono (by fun_prop) fun u hu ↦ ENNReal.ofReal_le_ofReal (hpt_ioi u hu)
      have hioc_nn : 0 ≤ ∫ u in Ioc (1 : ℝ) 2, (2 : ℝ) * u * (2 : ℝ) ^ (-u) :=
        setIntegral_nonneg measurableSet_Ioc fun u hu ↦ by
          have : 0 ≤ u := zero_le_one.trans (mem_Ioc.1 hu).1.le; positivity
      have hioi_nn : 0 ≤ ∫ u in Ioi (2 : ℝ), (2 : ℝ) * u * (2 : ℝ) ^ (-u) :=
        setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
          have : 0 ≤ u := zero_le_two.trans (mem_Ioi.1 hu).le; positivity
      refine (add_le_add hl1 hl2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hunion_int :
          ∫ u in Ioi (1 : ℝ), (2 : ℝ) * u * (2 : ℝ) ^ (-u) =
            (∫ u in Ioc (1 : ℝ) 2, (2 : ℝ) * u * (2 : ℝ) ^ (-u)) +
              ∫ u in Ioi (2 : ℝ), (2 : ℝ) * u * (2 : ℝ) ^ (-u) := by
        conv_lhs => rw [hsplit]
        exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc hint2
      have hval1 := integral_Ioi_pow_mul_two_rpow_neg (k := 2) (by omega) zero_le_one
      have hval2 := integral_Ioi_pow_mul_two_rpow_neg (k := 2) (by omega) zero_le_two
      unfold expDecayPoly at hval1 hval2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hval1 hval2
      norm_num [Nat.factorial] at hval1 hval2
      have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_sq : (4 : ℝ) / 9 < (Real.log 2) ^ 2 := by nlinarith
      have hd1 : (2 : ℝ) / (Real.log 2) ^ 2 ≤ 9 / 2 :=
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2_sq.le).trans_eq (by norm_num)
      have hd2 : (2 : ℝ) / Real.log 2 ≤ 3 :=
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2.le).trans_eq (by norm_num)
      norm_num
      linarith
    · have hk3 : 3 ≤ k := by omega
      have hint_k := integrableOn_Ioi_pow_mul_two_rpow_neg hk zero_le_one
      have hpt : ∀ u ∈ Ioi (1 : ℝ),
          (k : ℝ) * u ^ (k - 1) * ((2 : ℝ) ^ u - 1)⁻¹ ≤
            2 * ((k : ℝ) * u ^ (k - 1) * (2 : ℝ) ^ (-u)) := fun u hu ↦ by
        have hu1 : 1 < u := mem_Ioi.1 hu
        have hge := two_rpow_sub_one_ge_half hu1.le
        have hpos_half : 0 < (2 : ℝ) ^ (u - 1) := Real.rpow_pos_of_pos zero_lt_two _
        have hinv_le : ((2 : ℝ) ^ u - 1)⁻¹ ≤ 2 * (2 : ℝ) ^ (-u) := by
          refine (inv_anti₀ hpos_half hge).trans_eq ?_
          rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg_one,
            Real.rpow_neg zero_le_two]
          ring
        have hfac_nn : 0 ≤ (k : ℝ) * u ^ (k - 1) := by
          have : 0 ≤ u := zero_le_one.trans hu1.le; positivity
        exact (mul_le_mul_of_nonneg_left hinv_le hfac_nn).trans_eq (by ring)
      have hnn_rhs : ∀ᵐ u ∂volume.restrict (Ioi (1 : ℝ)),
          0 ≤ 2 * ((k : ℝ) * u ^ (k - 1) * (2 : ℝ) ^ (-u)) :=
        (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
          have : 0 ≤ u := zero_le_one.trans (mem_Ioi.1 hu).le; positivity
      have hlint_le :
          (∫⁻ u in Ioi (1 : ℝ),
              ENNReal.ofReal ((k : ℝ) * u ^ (k - 1) * ((2 : ℝ) ^ u - 1)⁻¹)) ≤
            ENNReal.ofReal (∫ u in Ioi (1 : ℝ),
              2 * ((k : ℝ) * u ^ (k - 1) * (2 : ℝ) ^ (-u))) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint_k.const_mul 2) hnn_rhs]
        exact setLIntegral_mono (by fun_prop) fun u hu ↦ ENNReal.ofReal_le_ofReal (hpt u hu)
      refine hlint_le.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [integral_const_mul, integral_Ioi_pow_mul_two_rpow_neg hk zero_le_one,
        show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num]
      linarith [expDecayPoly_one_le_of_ge_three hk3]

/-- **Uniform Empirical Subgaussian Proxy Theorem** (Mena and Niles-Weed 2019, Lemmas 2 and 4):
given an i.i.d. sequence `X : ℕ → Ω → EuclideanSpace ℝ (Fin d)` whose marginal `P`
satisfies `IsEuclideanSubgaussian σ P`, there exists a random variable `σ_tilde : Ω → ℝ` such that
`σ ≤ σ_tilde ω` everywhere, `P` and every empirical measure
`TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n` (`n : ℕ`) satisfy
`IsEuclideanSubgaussian (σ_tilde ω)` almost surely, and
`∫ ω, σ_tilde ω ^ (2 * k) ∂μ ≤ 2 * k ^ k * σ ^ (2 * k)` for every `k : ℕ`. -/
theorem exists_empiricalEuclideanSubgaussian_proxy {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] {σ : ℝ}
    (hP : IsEuclideanSubgaussian σ P) {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hX_law : ∀ i, HasLaw (X i) P μ) :
    ∃ σ_tilde : Ω → ℝ,
      Measurable σ_tilde ∧
      (∀ ω, σ ≤ σ_tilde ω) ∧
      (∀ᵐ ω ∂μ, IsEuclideanSubgaussian (σ_tilde ω) P ∧
        ∀ n : ℕ, IsEuclideanSubgaussian (σ_tilde ω)
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ k : ℕ, Integrable (fun ω ↦ σ_tilde ω ^ (2 * k)) μ ∧
        ∫ ω, σ_tilde ω ^ (2 * k) ∂μ ≤ 2 * (k : ℝ) ^ k * σ ^ (2 * k) := by
  have hσ := hP.sigma_pos
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) - 1
  have hg_meas : Measurable g := by fun_prop
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hg_lint : ∫⁻ x, ENNReal.ofReal (g x) ∂P ≤ 1 := by
    have hint_g : Integrable g P := hP.integrable_exp.sub (integrable_const 1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hg_nn)]
    have hle : ∫ x, g x ∂P ≤ 1 := by
      rw [integral_sub hP.integrable_exp (integrable_const 1), integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      linarith [hP.integral_exp_le]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one
  let avgG (n : ℕ) (ω : Ω) : ℝ :=
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g (X i ω)
  have havg_meas : ∀ n, Measurable (avgG n) := fun n ↦
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hg_meas.comp (hX_meas i))
  have havg_nn : ∀ n ω, 0 ≤ avgG n ω := fun n ω ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hg_nn (X i ω))
  let supG : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (avgG n ω)
  have hsup_meas : Measurable supG := Measurable.iSup fun n ↦ (havg_meas n).ennreal_ofReal
  have htail_gt : ∀ a : ℝ, 0 < a → μ {ω | ENNReal.ofReal a < supG ω} ≤ ENNReal.ofReal a⁻¹ := by
    intro a ha
    let E (N : ℕ) : Set Ω := {ω | ∃ n ≤ N, a < avgG n ω}
    have hE_mono : Monotone E := fun N₁ N₂ h12 ω ⟨n, hn, hgt⟩ ↦ ⟨n, hn.trans h12, hgt⟩
    have hE_union : {ω | ENNReal.ofReal a < supG ω} = ⋃ N : ℕ, E N := by
      ext ω; simp only [supG, lt_iSup_iff, mem_ofPred_eq, mem_iUnion, E]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, n, le_rfl, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).1 hn⟩,
        fun ⟨_, n, _, hn⟩ ↦ ⟨n, (ENNReal.ofReal_lt_ofReal_iff (ha.trans hn)).2 hn⟩⟩
    rw [hE_union, hE_mono.measure_iUnion]
    refine iSup_le fun N ↦ ?_
    let W : Fin (N + 1) → Ω → ℝ := fun i ω ↦ g (X i.val ω)
    have hW_meas : ∀ i, Measurable (W i) := fun i ↦ hg_meas.comp (hX_meas i.val)
    have hW_indep : iIndepFun W μ :=
      hX_indep.precomp Fin.val_injective |>.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hW_law : ∀ i, HasLaw (W i) (P.map g) μ := fun i ↦
      ⟨(hW_meas i).aemeasurable, by
        dsimp only [W]
        rw [← Function.comp_def, ← Measure.map_map hg_meas (hX_meas i.val), (hX_law i.val).map_eq]⟩
    have : IsProbabilityMeasure (P.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).2 inferInstance
    have hpi_law : HasLaw (fun ω (i : Fin (N + 1)) ↦ W i ω)
        (Measure.pi fun _ : Fin (N + 1) ↦ P.map g) μ := hW_indep.hasLaw_pi hW_law
    have hE_eq : E N = (fun ω (i : Fin (N + 1)) ↦ W i ω) ⁻¹'
        {w : Fin (N + 1) → ℝ | ∃ n : Fin (N + 1), a < prefixAvg w n} := by
      ext ω; simp only [E, mem_ofPred_eq, mem_preimage]
      have havg_eq : ∀ n : Fin (N + 1),
          prefixAvg (fun i : Fin (N + 1) ↦ W i ω) n = avgG n.val ω := fun n ↦ by
        dsimp only [prefixAvg, avgG, W]; congr 1; rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (i : Fin (N + 1)) _ ↦ i.val)
          (fun i hi ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hi).2))
          (fun i₁ _ i₂ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, (Finset.mem_range.1 hk).trans_le n.isLt⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.1 hk)⟩,
            rfl⟩) (fun _ _ ↦ rfl)
      exact ⟨fun ⟨n, hnN, hgt⟩ ↦ ⟨⟨n, Nat.lt_succ_of_le hnN⟩, by rw [havg_eq]; exact hgt⟩,
        fun ⟨n, hgt⟩ ↦ ⟨n.val, Nat.le_of_lt_succ n.isLt, by rw [← havg_eq]; exact hgt⟩⟩
    have hset_meas :
        MeasurableSet {w : Fin (N + 1) → ℝ | ∃ n : Fin (N + 1), a < prefixAvg w n} := by
      rw [← iUnion_lastExceedEvent a]; exact MeasurableSet.iUnion (measurableSet_lastExceedEvent a)
    have hnn_map : ∀ᵐ u ∂P.map g, 0 ≤ u :=
      ae_map_iff hg_meas.aemeasurable measurableSet_Ici |>.2 (ae_of_all _ hg_nn)
    have hlint_map : ∫⁻ u, ENNReal.ofReal u ∂P.map g ≤ 1 := by
      rw [lintegral_map (by fun_prop) hg_meas]; exact hg_lint
    have hmax := (measure_exists_prefixAvg_gt_le (N := N) (P.map g) hnn_map a).trans hlint_map
    have hmeas_eq : μ (E N) = (Measure.pi fun _ : Fin (N + 1) ↦ P.map g)
        {w : Fin (N + 1) → ℝ | ∃ n : Fin (N + 1), a < prefixAvg w n} := by
      rw [hE_eq, ← Measure.map_apply (measurable_pi_iff.2 hW_meas) hset_meas, hpi_law.map_eq]
    rw [hmeas_eq, ENNReal.ofReal_inv_of_pos ha]
    have hmul := mul_le_mul_of_nonneg_left hmax (bot_le : 0 ≤ (ENNReal.ofReal a)⁻¹)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top,
      one_mul, mul_one] at hmul
  have hsup_lt_top : ∀ᵐ ω ∂μ, supG ω ≠ ⊤ := by
    rw [ae_iff]
    by_contra hpos
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hpos
    have hm1 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos m)
    have hsub : {ω | ¬supG ω ≠ ⊤} ⊆ {ω | ENNReal.ofReal (m + 1 : ℕ) < supG ω} := fun ω hω ↦ by
      simp only [mem_ofPred_eq, Classical.not_not] at hω ⊢
      rw [hω]; exact ENNReal.ofReal_lt_top
    have hle := (measure_mono hsub).trans (htail_gt (m + 1 : ℕ) hm1)
    have hinv : ENNReal.ofReal ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ((m : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hm1, ENNReal.ofReal_natCast]
      exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.le_succ m))
    exact not_lt_of_ge (hle.trans hinv) hm
  let tRatio : Ω → ℝ := fun ω ↦
    if supG ω = ⊤ then 1 else max 1 (Real.log (1 + (supG ω).toReal) / Real.log 2)
  have ht_meas : Measurable tRatio :=
    Measurable.ite (measurableSet_eq_fun hsup_meas measurable_const) measurable_const
      (measurable_const.max (((measurable_const.add hsup_meas.ennreal_toReal).log).div_const _))
  have ht_ge_one : ∀ ω, 1 ≤ tRatio ω := fun ω ↦ by
    dsimp only [tRatio]; split_ifs with _
    · exact le_rfl
    · exact le_max_left _ _
  let σ_tilde : Ω → ℝ := fun ω ↦ σ * Real.sqrt (tRatio ω)
  have hσt_meas : Measurable σ_tilde := (ht_meas.sqrt).const_mul σ
  have hσt_ge : ∀ ω, σ ≤ σ_tilde ω := fun ω ↦ by
    dsimp only [σ_tilde]
    exact le_mul_of_one_le_right hσ.le (Real.one_le_sqrt.2 (ht_ge_one ω))
  have hae_subg : ∀ᵐ ω ∂μ, IsEuclideanSubgaussian (σ_tilde ω) P ∧
      ∀ n : ℕ, IsEuclideanSubgaussian (σ_tilde ω)
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin d))) := by
    filter_upwards [hsup_lt_top] with ω hfin
    refine ⟨hP.mono (hσt_ge ω), fun n ↦ ?_⟩
    have hσt_pos : 0 < σ_tilde ω := hσ.trans_le (hσt_ge ω)
    rw [isEuclideanSubgaussian_iff_lintegral]
    refine ⟨hσt_pos, ?_⟩
    rw [TauCeti.Probability.lintegral_empiricalMeasure (by fun_prop)]
    have ht_pos : 0 < tRatio ω := zero_lt_one.trans_le (ht_ge_one ω)
    have hσt_sq : (σ_tilde ω) ^ 2 = σ ^ 2 * tRatio ω := by
      dsimp only [σ_tilde]
      rw [mul_pow, Real.sq_sqrt ht_pos.le]
    have hlog_le : Real.log (1 + (supG ω).toReal) / Real.log 2 ≤ tRatio ω := by
      simp only [tRatio, hfin, ↓reduceIte]; exact le_max_right _ _
    have hM_le : 1 + (supG ω).toReal ≤ (2 : ℝ) ^ (tRatio ω) := by
      have h1 := (div_le_iff₀ (Real.log_pos one_lt_two)).1 hlog_le
      rw [Real.rpow_def_of_pos zero_lt_two]
      have hpos1 : 0 < 1 + (supG ω).toReal := by positivity
      calc 1 + (supG ω).toReal
        _ = Real.exp (Real.log (1 + (supG ω).toReal)) := (Real.exp_log hpos1).symm
        _ ≤ Real.exp (Real.log 2 * tRatio ω) := Real.exp_le_exp.2 (by linarith)
    have havg_le_sup : avgG n ω ≤ (supG ω).toReal := by
      have hle : ENNReal.ofReal (avgG n ω) ≤ supG ω := le_iSup (fun m ↦ ENNReal.ofReal (avgG m ω)) n
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle
    let u (i : ℕ) : ℝ := Real.exp (‖X i ω‖ ^ 2 / (2 * (d : ℝ) * (σ_tilde ω) ^ 2))
    have hu_nn : ∀ i ∈ Finset.range (n + 1), 0 ≤ u i := fun _ _ ↦ Real.exp_nonneg _
    have hu_pow : ∀ i, u i ^ tRatio ω = Real.exp (‖X i ω‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) := fun i ↦ by
      dsimp only [u]
      rw [← Real.exp_mul, hσt_sq]
      congr 1
      field_simp [ht_pos.ne']
    let w : ℕ → ℝ := fun _ ↦ ((n + 1 : ℕ) : ℝ)⁻¹
    have hw_nn : ∀ i ∈ Finset.range (n + 1), 0 ≤ w i := fun _ _ ↦ by positivity
    have hw_sum : ∑ i ∈ Finset.range (n + 1), w i = 1 := by
      simp only [w, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
    have hjen := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.range (n + 1)) w u
      hw_nn hw_sum hu_nn (ht_ge_one ω)
    have hrhs_le : ∑ i ∈ Finset.range (n + 1), w i * u i ^ tRatio ω ≤ (2 : ℝ) ^ tRatio ω := by
      have heq_avg : ∑ i ∈ Finset.range (n + 1), w i * u i ^ tRatio ω = 1 + avgG n ω := by
        simp only [w, hu_pow, avgG, g, ← Finset.mul_sum]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          mul_sub, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))]
        ring
      linarith
    have hmean_le : ∑ i ∈ Finset.range (n + 1), w i * u i ≤ 2 := by
      have h1 := hjen.trans hrhs_le
      have hmean_nn : 0 ≤ ∑ i ∈ Finset.range (n + 1), w i * u i :=
        Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (hu_nn i hi)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hmean_nn _) h1 (inv_nonneg.2 ht_pos.le)
      rw [← Real.rpow_mul hmean_nn, ← Real.rpow_mul zero_le_two,
        mul_inv_cancel₀ ht_pos.ne', Real.rpow_one, Real.rpow_one] at h2
      exact h2
    have hsum_enn :
        ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (u i) =
          ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), w i * u i) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (hu_nn i hi),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ENNReal.ofReal_mul (hw_nn i hi)]
      congr 1
      dsimp only [w]
      rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Nat.succ_pos n)), ENNReal.ofReal_natCast]
    change ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (u i) ≤ 2
    rw [hsum_enn]
    exact (ENNReal.ofReal_le_ofReal hmean_le).trans_eq (by norm_num)
  refine ⟨σ_tilde, hσt_meas, hσt_ge, hae_subg, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [mul_zero, pow_zero, integrable_const, integral_const, probReal_univ, smul_eq_mul,
      one_mul, true_and]
    norm_num
  · have hpow_eq : ∀ ω, σ_tilde ω ^ (2 * k) = σ ^ (2 * k) * (tRatio ω) ^ (k : ℝ) := fun ω ↦ by
      dsimp only [σ_tilde]
      rw [pow_mul, mul_pow, Real.sq_sqrt (zero_lt_one.trans_le (ht_ge_one ω)).le, mul_pow,
        ← pow_mul, Real.rpow_natCast]
    have ht_tail : ∀ u > (1 : ℝ),
        μ {ω | u ≤ tRatio ω} ≤ ENNReal.ofReal (((2 : ℝ) ^ u - 1)⁻¹) := by
      intro u hu
      have hsub_pos : 0 < (2 : ℝ) ^ u - 1 :=
        sub_pos.2 (Real.one_lt_rpow one_lt_two (zero_lt_one.trans hu))
      have hfor_a : ∀ a : ℝ, 0 < a → a < (2 : ℝ) ^ u - 1 →
          μ {ω | u ≤ tRatio ω} ≤ ENNReal.ofReal a⁻¹ := by
        intro a ha ha_lt
        have hsub : {ω | u ≤ tRatio ω} ⊆ {ω | ENNReal.ofReal a < supG ω} := by
          intro ω hω
          by_cases htop : supG ω = ⊤
          · simp [htop]
          · simp only [mem_ofPred_eq, tRatio, htop, ↓reduceIte] at hω
            have hlog_ge : u ≤ Real.log (1 + (supG ω).toReal) / Real.log 2 := by
              rcases max_choice 1 (Real.log (1 + (supG ω).toReal) / Real.log 2) with hmax | hmax <;>
                linarith
            have hmul := (le_div_iff₀ (Real.log_pos one_lt_two)).1 hlog_ge
            have hexp_le : (2 : ℝ) ^ u ≤ 1 + (supG ω).toReal := by
              rw [Real.rpow_def_of_pos zero_lt_two]
              have h1 : 0 < 1 + (supG ω).toReal := by positivity
              calc Real.exp (Real.log 2 * u)
                _ ≤ Real.exp (Real.log (1 + (supG ω).toReal)) := Real.exp_le_exp.2 (by linarith)
                _ = 1 + (supG ω).toReal := Real.exp_log h1
            have ha_lt_sup : a < (supG ω).toReal := by linarith
            exact (ENNReal.ofReal_lt_iff_lt_toReal ha.le htop).2 ha_lt_sup
        exact (measure_mono hsub).trans (htail_gt a ha)
      have htend : Tendsto (fun m : ℕ ↦
          ENNReal.ofReal (((1 - ((m + 2 : ℕ) : ℝ)⁻¹) * ((2 : ℝ) ^ u - 1))⁻¹))
          atTop (𝓝 (ENNReal.ofReal (((2 : ℝ) ^ u - 1)⁻¹))) := by
        refine ENNReal.tendsto_ofReal (Tendsto.inv₀ ?_ hsub_pos.ne')
        have hinv0 : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
          have heq_fn : (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹) = fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹ := by
            ext m; push_cast; rfl
          rw [heq_fn]
          exact tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0).mul_const ((2 : ℝ) ^ u - 1)
      refine ge_of_tendsto htend (Eventually.of_forall fun m ↦ hfor_a _ ?_ ?_)
      · have hlt1 : ((m + 2 : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega))
        exact mul_pos (sub_pos.2 hlt1) hsub_pos
      · have hpos_inv : 0 < ((m + 2 : ℕ) : ℝ)⁻¹ := by positivity
        nlinarith
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hlint_t : ∫⁻ ω, ENNReal.ofReal (tRatio ω ^ (k : ℝ)) ∂μ ≤
        ENNReal.ofReal (2 * (k : ℝ) ^ k) := by
      rw [lintegral_rpow_eq_lintegral_meas_le_mul μ
        (ae_of_all _ fun ω ↦ zero_le_one.trans (ht_ge_one ω)) ht_meas.aemeasurable hk_pos]
      have hsplit_set : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
        ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
        exact ⟨fun h ↦ (le_or_gt x 1).imp (fun h1 ↦ ⟨h, h1⟩) id,
          fun h ↦ h.elim And.left (fun h1 ↦ by linarith)⟩
      rw [hsplit_set, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, mul_add]
      have hpart1 : ENNReal.ofReal (k : ℝ) *
          (∫⁻ t in Ioc (0 : ℝ) 1, μ {a | t ≤ tRatio a} * ENNReal.ofReal (t ^ ((k : ℝ) - 1))) ≤
          1 := by
        have hle1 : (∫⁻ t in Ioc (0 : ℝ) 1,
            μ {a | t ≤ tRatio a} * ENNReal.ofReal (t ^ ((k : ℝ) - 1))) ≤
            ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ ((k : ℝ) - 1)) :=
          setLIntegral_mono (by fun_prop) fun t _ ↦ by
            have hm1 : μ {a | t ≤ tRatio a} ≤ 1 := prob_le_one
            simpa using mul_le_mul_of_nonneg_right hm1 bot_le
        refine (mul_le_mul_of_nonneg_left hle1 bot_le).trans ?_
        have hint_pow : IntegrableOn (fun t : ℝ ↦ t ^ (k - 1)) (Ioc (0 : ℝ) 1) :=
          (continuous_pow (k - 1)).integrableOn_Ioc
        have hcongr_pow : EqOn (fun t : ℝ ↦ ENNReal.ofReal (t ^ ((k : ℝ) - 1)))
            (fun t : ℝ ↦ ENNReal.ofReal (t ^ (k - 1))) (Ioc 0 1) := fun t _ ↦ by
          dsimp only; congr 1
          rw [← Real.rpow_natCast t (k - 1), Nat.cast_sub hk, Nat.cast_one]
        rw [setLIntegral_congr_fun measurableSet_Ioc hcongr_pow,
          ← ofReal_integral_eq_lintegral_ofReal hint_pow
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ pow_nonneg (mem_Ioc.1 ht).1.le _),
          ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
        have hval_int : (1 ^ (k - 1 + 1) - (0 : ℝ) ^ (k - 1 + 1)) / ((k - 1 : ℕ) + 1 : ℝ) =
            (k : ℝ)⁻¹ := by
          rw [Nat.sub_add_cancel hk, one_pow, zero_pow hk.ne', Nat.cast_sub hk, Nat.cast_one]; ring
        rw [hval_int, ← ENNReal.ofReal_mul hk_pos.le, mul_inv_cancel₀ hk_pos.ne',
          ENNReal.ofReal_one]
      have hpart2 : ENNReal.ofReal (k : ℝ) *
          (∫⁻ t in Ioi (1 : ℝ), μ {a | t ≤ tRatio a} * ENNReal.ofReal (t ^ ((k : ℝ) - 1))) ≤
          ENNReal.ofReal (2 * (k : ℝ) ^ k - 1) := by
        rw [ENNReal.ofReal_natCast]
        refine (mul_le_mul_of_nonneg_left
          (setLIntegral_mono (by fun_prop) fun u hu ↦ ?_) bot_le).trans
          (lintegral_Ioi_one_tail_le k hk)
        have hu1 : 1 < u := mem_Ioi.1 hu
        have hsub : 0 < (2 : ℝ) ^ u - 1 :=
          sub_pos.2 (Real.one_lt_rpow one_lt_two (zero_lt_one.trans hu1))
        have hpow_eq_u : u ^ ((k : ℝ) - 1) = u ^ (k - 1) := by
          rw [← Real.rpow_natCast u (k - 1), Nat.cast_sub hk, Nat.cast_one]
        rw [hpow_eq_u, ENNReal.ofReal_mul (inv_nonneg.2 hsub.le)]
        exact mul_le_mul_of_nonneg_right (ht_tail u hu1) bot_le
      calc ENNReal.ofReal (k : ℝ) *
            (∫⁻ t in Ioc 0 1, μ {a | t ≤ tRatio a} * ENNReal.ofReal (t ^ ((k : ℝ) - 1))) +
          ENNReal.ofReal (k : ℝ) *
            (∫⁻ t in Ioi 1, μ {a | t ≤ tRatio a} * ENNReal.ofReal (t ^ ((k : ℝ) - 1)))
        _ ≤ 1 + ENNReal.ofReal (2 * (k : ℝ) ^ k - 1) := add_le_add hpart1 hpart2
        _ = ENNReal.ofReal (2 * (k : ℝ) ^ k) := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hk)
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
            congr 1; ring
    have ht_int : Integrable (fun ω ↦ (tRatio ω) ^ (k : ℝ)) μ := by
      refine ⟨(ht_meas.pow_const (k : ℝ)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      have heq : (∫⁻ ω, ‖(tRatio ω) ^ (k : ℝ)‖ₑ ∂μ) =
          ∫⁻ ω, ENNReal.ofReal ((tRatio ω) ^ (k : ℝ)) ∂μ :=
        lintegral_congr fun ω ↦ by
          rw [← ofReal_norm,
            Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (ht_ge_one ω)) _)]
      rw [heq]
      exact hlint_t.trans_lt ENNReal.ofReal_lt_top
    have hint_σt : Integrable (fun ω ↦ σ_tilde ω ^ (2 * k)) μ := by
      simp_rw [hpow_eq]
      exact ht_int.const_mul (σ ^ (2 * k))
    refine ⟨hint_σt, ?_⟩
    simp_rw [hpow_eq]
    rw [integral_const_mul]
    have ht_le : ∫ ω, (tRatio ω) ^ (k : ℝ) ∂μ ≤ 2 * (k : ℝ) ^ k := by
      have hof := ofReal_integral_eq_lintegral_ofReal ht_int
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (zero_le_one.trans (ht_ge_one ω)) _)
      rw [← hof] at hlint_t
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlint_t
    calc σ ^ (2 * k) * ∫ ω, (tRatio ω) ^ (k : ℝ) ∂μ
      _ ≤ σ ^ (2 * k) * (2 * (k : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ht_le (pow_nonneg hσ.le _)
      _ = 2 * (k : ℝ) ^ k * σ ^ (2 * k) := by ring

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- The Dirac mass at the origin in `EuclideanSpace ℝ (Fin d)` is `σ`-subgaussian for every
`σ > 0`. -/
theorem isEuclideanSubgaussian_dirac_zero {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    IsEuclideanSubgaussian σ (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := by
  rw [isEuclideanSubgaussian_iff_lintegral]
  refine ⟨hσ, ?_⟩
  rw [lintegral_dirac' _ (by fun_prop)]
  simp

/-- Sharpness of `0 < σ`: no measure satisfies `IsEuclideanSubgaussian σ P` when `σ ≤ 0`. -/
theorem not_isEuclideanSubgaussian_of_nonpos {d : ℕ} {σ : ℝ} (hσ : σ ≤ 0)
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    ¬IsEuclideanSubgaussian σ P :=
  fun h ↦ not_lt_of_ge hσ h.sigma_pos

/-- Explicit non-Dirac sharpness witness on `EuclideanSpace ℝ (Fin 1)`: the two-point probability
measure `(1/2) δ_0 + (1/2) δ_{√(2 log 3) e_0}` satisfies `IsEuclideanSubgaussian 1 P` with exact
quadratic-exponential expectation `2`, and fails `IsEuclideanSubgaussian σ P` for every
`0 < σ < 1`. -/
theorem exists_isEuclideanSubgaussian_sharp_twoPoint :
    ∃ P : Measure (EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧
      IsEuclideanSubgaussian 1 P ∧
      ∫ x, Real.exp (‖x‖ ^ 2 / (2 * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2)) ∂P = 2 ∧
      ∀ σ : ℝ, σ < 1 → ¬IsEuclideanSubgaussian σ P := by
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.sqrt (2 * Real.log 3))
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac x₁
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx₁_sq : ‖x₁‖ ^ 2 = 2 * Real.log 3 := by
    dsimp only [x₁, EuclideanSpace.single]
    rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hP_prob : IsProbabilityMeasure P := by
    constructor; dsimp only [P]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.coe_add]; norm_num
  have hlint_eq : ∀ σ : ℝ, 0 < σ →
      ∫⁻ x, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / (2 * ((1 : ℕ) : ℝ) * σ ^ 2))) ∂P =
        ENNReal.ofReal ((1 + (3 : ℝ) ^ (1 / σ ^ 2)) / 2) := by
    intro σ hσ; dsimp only [P]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero, ENNReal.ofReal_one, smul_eq_mul, mul_one, hx₁_sq, Nat.cast_one]
    have hexp : Real.exp (2 * Real.log 3 / (2 * σ ^ 2)) = (3 : ℝ) ^ (1 / σ ^ 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]; congr 1; field_simp [hσ.ne']
    rw [hexp]
    have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    congr 1; ring
  have hsub1 : IsEuclideanSubgaussian 1 P := by
    rw [isEuclideanSubgaussian_iff_lintegral, hlint_eq 1 zero_lt_one]
    refine ⟨zero_lt_one, ?_⟩
    norm_num
  have hint_eq : ∫ x, Real.exp (‖x‖ ^ 2 / (2 * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2)) ∂P = 2 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hsub1.integrable_exp
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    rw [hlint_eq 1 zero_lt_one] at hof
    have hnn : 0 ≤ ∫ x, Real.exp (‖x‖ ^ 2 / (2 * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2)) ∂P :=
      integral_nonneg fun _ ↦ Real.exp_nonneg _
    have h2 : ENNReal.ofReal (∫ x, Real.exp (‖x‖ ^ 2 / (2 * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2)) ∂P) =
        ENNReal.ofReal 2 := hof.trans (by norm_num)
    exact (ENNReal.ofReal_eq_ofReal_iff hnn zero_le_two).1 h2
  refine ⟨P, hP_prob, hsub1, hint_eq, fun σ hσ1 hsub ↦ ?_⟩
  have hσ_pos := hsub.sigma_pos
  rw [isEuclideanSubgaussian_iff_lintegral, hlint_eq σ hσ_pos] at hsub
  have hsq_lt : σ ^ 2 < 1 := by nlinarith
  have hgt1 : 1 < 1 / σ ^ 2 := (one_lt_div (sq_pos_of_pos hσ_pos)).2 hsq_lt
  have hgt3 : (3 : ℝ) < (3 : ℝ) ^ (1 / σ ^ 2) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hgt1
  have hgt2 : (2 : ℝ) < (1 + (3 : ℝ) ^ (1 / σ ^ 2)) / 2 := by linarith
  have hlt_enn : (2 : ℝ≥0∞) < ENNReal.ofReal ((1 + (3 : ℝ) ^ (1 / σ ^ 2)) / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hgt2
  exact not_lt_of_ge hsub.2 hlt_enn

end ProbabilityTheory
