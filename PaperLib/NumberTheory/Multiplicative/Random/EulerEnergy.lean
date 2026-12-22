module

public import PaperLib.NumberTheory.Multiplicative.Random.EulerProduct
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Parseval Smooth Energy, Mean-One Critical-Chaos Martingale, and Local Energies

Whole-line smooth energy $\mathcal{E}_y$, discrete series expansion, Parseval's Dirichlet-series
identity, the mean-one critical-chaos martingale $Z_y = \mathcal{E}_y / C_f(y)$ with its
prime-jump bound $Z_p \le 6 Z_{p-1}$ and concave moment bound $\mathbb{E}[Z_y^q] \le 1$,
local and punctured local Euler energies, the critical-chaos scale $D_q(y)$, and the critical-chaos
law of the iterated logarithm conjecture for Steinhaus random multiplicative functions.

## Main declarations

- `RandomMultiplicative.smoothEnergy`, `RandomMultiplicative.smoothEnergy_eq_tsum_inv_mul_succ`,
  `RandomMultiplicative.IsRandomMultiplicative.smoothEnergy_eq_spectral_integral`.
- `RandomMultiplicative.criticalEnergy`,
  `RandomMultiplicative.IsRandomMultiplicative.integral_criticalEnergy_eq_one`,
  `RandomMultiplicative.IsRandomMultiplicative.condExp_criticalEnergy_prime_strictPrimeSigma`,
  `RandomMultiplicative.IsRandomMultiplicative.condExp_criticalEnergy_primeSigma`,
  `RandomMultiplicative.IsRandomMultiplicative.criticalEnergy_prime_le_mul_pred`,
  `RandomMultiplicative.IsRandomMultiplicative.integral_criticalEnergy_rpow_le_one`.
- `RandomMultiplicative.localEulerEnergy`, `RandomMultiplicative.puncturedLocalEulerEnergy`,
  `RandomMultiplicative.criticalChaosScale`,
  `RandomMultiplicative.SteinhausCriticalChaosLILConjecture`.

## References

* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal Real FourierTransform

namespace RandomMultiplicative

private lemma norm_natCast_cpow_neg {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]

private lemma primesLE_prime_eq_insert {p : ℕ} (hp : p.Prime) :
    Nat.primesLE p = insert p (Nat.primesLE (p - 1)) := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  conv_lhs => rw [← hp1, Nat.primesLE_succ]; rw [hp1, ite_eq_left_iff.mpr fun h ↦ (h hp).elim]

private lemma notMem_primesLE_pred {p : ℕ} (hp : p.Prime) : p ∉ Nat.primesLE (p - 1) := by
  rw [Nat.mem_primesLE]; have := hp.one_le; omega

/-! ### 3. Whole-Line Smooth Energy and Parseval's Identity -/

section SmoothEnergy
variable {Ω : Type*}

/-- Whole-line $L^2(dz / z^2)$ smooth energy $\int_0^\infty \|\Psi_f(z, y)(\omega)\|^2 dz / z^2$. -/
def smoothEnergy (f : ℕ → Ω → ℂ) (y : ℝ) (ω : Ω) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), ‖smoothSum f z y ω‖ ^ 2 / z ^ 2

theorem smoothEnergy_def (f : ℕ → Ω → ℂ) (y : ℝ) (ω : Ω) :
    smoothEnergy f y ω = ∫ z in Set.Ioi (0 : ℝ), ‖smoothSum f z y ω‖ ^ 2 / z ^ 2 := by rfl

@[simp] theorem smoothEnergy_apply (f : ℕ → Ω → ℂ) (y : ℝ) (ω : Ω) :
    smoothEnergy f y ω = ∫ z in Set.Ioi (0 : ℝ), ‖smoothSum f z y ω‖ ^ 2 / z ^ 2 := by rfl

theorem smoothEnergy_nonneg (f : ℕ → Ω → ℂ) (y : ℝ) (ω : Ω) : 0 ≤ smoothEnergy f y ω :=
  integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Invariance of `smoothEnergy` under replacing $y \ge 0$ by $\lfloor y \rfloor_+$. -/
theorem smoothEnergy_eq_floor (f : ℕ → Ω → ℂ) {y : ℝ} (hy : 0 ≤ y) (ω : Ω) :
    smoothEnergy f y ω = smoothEnergy f (⌊y⌋₊ : ℝ) ω :=
  setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [smoothSum_eq_floor_right f z hy ω]

/-- Invariance of `smoothEnergy` across prime-free intervals $(y_1, y_2]$ for $1 \le y_1$. -/
theorem smoothEnergy_eq_of_no_prime (f : ℕ → Ω → ℂ) {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁) (hy₁₂ : y₁ ≤ y₂)
    (hno : ∀ p : ℕ, p.Prime → y₁ < (p : ℝ) → y₂ < (p : ℝ)) (ω : Ω) :
    smoothEnergy f y₁ ω = smoothEnergy f y₂ ω :=
  setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
    rw [smoothSum_eq_of_no_prime f z hy₁ hy₁₂ hno ω]

private lemma measurable_z_smoothSum (f : ℕ → Ω → ℂ) (y : ℝ) (ω : Ω) :
    Measurable (fun z : ℝ ↦ smoothSum f z y ω) := by
  have heq : (fun z : ℝ ↦ smoothSum f z y ω) =
      (fun k : ℕ ↦ ∑ n ∈ (Finset.Icc 1 k).filter (fun n ↦ (largestPrimeFactor n : ℝ) ≤ y),
        f n ω) ∘ Nat.floor := funext fun z ↦ smoothSum_def f z y ω
  rw [heq]
  exact Measurable.of_discrete.comp (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)

private lemma card_smoothUpToReal_le_rpow_quarter {z y : ℝ} (hz : 1 ≤ z) (hy : 1 ≤ y) :
    ((Nat.smoothUpToReal z y).card : ℝ) ≤
      (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹) * z ^ (1 / 4 : ℝ) := by
  have hz0 : 0 ≤ z := by linarith
  have h1 : ((Nat.smoothUpToReal z y).card : ℝ) = ∑ _n ∈ Nat.smoothUpToReal z y, (1 : ℝ) := by
    simp
  rw [h1]
  have hle : ∑ _n ∈ Nat.smoothUpToReal z y, (1 : ℝ) ≤
      z ^ (1 / 4 : ℝ) * ∑ n ∈ Nat.smoothUpToReal z y, (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    obtain ⟨⟨hn1, hnz⟩, _⟩ := Nat.mem_smoothUpToReal.mp hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ z ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hn_pos.le ((Nat.le_floor_iff hz0).mp hnz) (by norm_num)
    calc (1 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ z ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn_pos.le _)
  have hprod := Nat.sum_smoothUpToReal_rpow_neg_le_prod (X := z) (z := y) (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 4)
  calc ∑ _n ∈ Nat.smoothUpToReal z y, (1 : ℝ)
      ≤ z ^ (1 / 4 : ℝ) * ∑ n ∈ Nat.smoothUpToReal z y, (n : ℝ) ^ (-(1 / 4 : ℝ)) := hle
    _ ≤ z ^ (1 / 4 : ℝ) * ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hz0 _)
    _ = (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹) * z ^ (1 / 4 : ℝ) :=
        mul_comm _ _

private lemma norm_smoothSum_le_rpow_quarter {f : ℕ → Ω → ℂ} {z y : ℝ} (hz : 1 ≤ z) (hy : 1 ≤ y)
    {ω : Ω} (hnorm : ∀ n, ‖f n ω‖ ≤ 1) :
    ‖smoothSum f z y ω‖ ≤
      (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹) * z ^ (1 / 4 : ℝ) := by
  rw [smoothSum_eq_sum_smoothUpToReal f z hy ω]
  calc ‖∑ n ∈ Nat.smoothUpToReal z y, f n ω‖
      ≤ ∑ n ∈ Nat.smoothUpToReal z y, ‖f n ω‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Nat.smoothUpToReal z y, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hnorm n
    _ = ((Nat.smoothUpToReal z y).card : ℝ) := by simp
    _ ≤ _ := card_smoothUpToReal_le_rpow_quarter hz hy

private lemma integrableOn_Ici_one_rpow_neg_three_halves :
    IntegrableOn (fun z : ℝ ↦ z ^ (-(3 / 2 : ℝ))) (Set.Ici 1) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one)

private lemma integrableOn_smoothEnergy_integrand {f : ℕ → Ω → ℂ} {y : ℝ} (hy : 1 ≤ y)
    {ω : Ω} (hnorm : ∀ n, ‖f n ω‖ ≤ 1) :
    IntegrableOn (fun z : ℝ ↦ ‖smoothSum f z y ω‖ ^ 2 / z ^ 2) (Set.Ioi 0) := by
  set C := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹
  let dom : ℝ → ℝ := Set.Ici (1 : ℝ) |>.indicator (fun z ↦ C ^ 2 * z ^ (-(3 / 2 : ℝ)))
  have hdom_int : IntegrableOn dom (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun z : ℝ ↦ C ^ 2 * z ^ (-(3 / 2 : ℝ))) (Set.Ici 1) :=
      integrableOn_Ici_one_rpow_neg_three_halves.const_mul (C ^ 2)
    have h2 : Integrable dom volume := (integrable_indicator_iff measurableSet_Ici).mpr h1
    exact h2.integrableOn
  have hm : Measurable (fun z : ℝ ↦ ‖smoothSum f z y ω‖ ^ 2 / z ^ 2) :=
    (((measurable_z_smoothSum f y ω).norm.pow_const 2).div (measurable_id.pow_const 2))
  refine hdom_int.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  by_cases hz1 : 1 ≤ z
  · simp only [dom, Set.indicator_of_mem (Set.mem_Ici.mpr hz1)]
    have hns := norm_smoothSum_le_rpow_quarter hz1 hy hnorm
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
    calc ‖smoothSum f z y ω‖ ^ 2 / z ^ 2
        ≤ (C * z ^ (1 / 4 : ℝ)) ^ 2 / z ^ 2 := by gcongr
      _ = C ^ 2 * ((z ^ (1 / 4 : ℝ)) ^ 2 * (z ^ 2)⁻¹) := by ring
      _ = C ^ 2 * z ^ (-(3 / 2 : ℝ)) := by
          congr 1
          rw [← Real.rpow_natCast (z ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hz_pos.le,
            ← Real.rpow_natCast z 2, ← Real.rpow_neg hz_pos.le, ← Real.rpow_add hz_pos]
          norm_num
  · push Not at hz1
    rw [smoothSum_of_lt_one f hz1 y ω]
    simp [dom, Set.indicator_of_notMem (show z ∉ Set.Ici (1 : ℝ) by simpa using hz1)]

private lemma integral_Ico_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫ z in Set.Ico a (a + 1), (1 / z ^ 2) = 1 / (a * (a + 1)) := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)]
  have hderiv : ∀ x ∈ Set.uIcc a (a + 1), HasDerivAt (fun z : ℝ ↦ -z⁻¹) (1 / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    convert (hasDerivAt_inv hx_pos.ne').neg using 1
    ring
  have hint : IntervalIntegrable (fun z : ℝ ↦ 1 / z ^ 2) volume a (a + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)]
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    exact (continuousAt_const.div (continuous_id.pow 2).continuousAt (pow_ne_zero 2 hx_pos.ne'))
      |>.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha1 : a + 1 ≠ 0 := by linarith
  field_simp [ha.ne', ha1]
  ring

private lemma integral_Ici_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫ z in Set.Ici a, (1 / z ^ 2) = 1 / a := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have heq : Set.EqOn (fun z : ℝ ↦ 1 / z ^ 2) (fun z : ℝ ↦ z ^ (-2 : ℝ)) (Set.Ioi a) := by
    intro z hz
    have hz_pos : 0 < z := ha.trans hz
    dsimp only
    rw [one_div, Real.rpow_neg hz_pos.le, Real.rpow_two]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
  norm_num
  rw [Real.rpow_neg_one]

variable [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}

/-- Integrability of $z \mapsto \|\Psi_f(z, y)(\omega)\|^2 / z^2$ on $(0, \infty)$ for $y \ge 1$. -/
theorem IsRandomMultiplicative.integrableOn_smoothSum_sq_div_sq
    (hf : IsRandomMultiplicative μ f) {y : ℝ} (hy : 1 ≤ y) (ω : Ω) :
    IntegrableOn (fun z : ℝ ↦ ‖smoothSum f z y ω‖ ^ 2 / z ^ 2) (Set.Ioi 0) :=
  integrableOn_smoothEnergy_integrand hy (fun n ↦ hf.norm_le_one n ω)

omit [MeasurableSpace Ω] in
/-- **Discrete expansion of the smooth energy:** for $y \ge 1$,
$\mathcal{E}_y(\omega) = \sum_{n=0}^\infty \frac{\|\Psi_f(n+1, y)(\omega)\|^2}{(n+1)(n+2)}$. -/
theorem smoothEnergy_eq_tsum_inv_mul_succ {f : ℕ → Ω → ℂ} {y : ℝ} (hy : 1 ≤ y) {ω : Ω}
    (hnorm : ∀ n, ‖f n ω‖ ≤ 1) :
    smoothEnergy f y ω =
      ∑' k : ℕ, ‖smoothSum f ((k + 1 : ℕ) : ℝ) y ω‖ ^ 2 /
        (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
  rw [smoothEnergy_def]
  have hint := integrableOn_smoothEnergy_integrand hy hnorm
  have hunion0 : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) := by
    ext z; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun hz ↦ (lt_or_ge z 1).elim (fun h ↦ Or.inl ⟨hz, h⟩) Or.inr,
      fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h1 ↦ zero_lt_one.trans_le h1)⟩
  have hdisj0 : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  rw [hunion0, setIntegral_union hdisj0 measurableSet_Ici
    (hint.mono_set (by rw [hunion0]; exact Set.subset_union_left))
    (hint.mono_set (by rw [hunion0]; exact Set.subset_union_right))]
  have hzero : ∫ z in Set.Ioo (0 : ℝ) 1, ‖smoothSum f z y ω‖ ^ 2 / z ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [smoothSum_of_lt_one f hz.2 y ω]; simp
  rw [hzero, zero_add]
  let S : ℕ → Set ℝ := fun k ↦ Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)
  have hIci_eq : Set.Ici (1 : ℝ) = ⋃ k : ℕ, S k := by
    ext z; simp only [Set.mem_Ici, Set.mem_iUnion, S, Set.mem_Ico]
    constructor
    · intro hz1
      have hfl1 : 1 ≤ ⌊z⌋₊ := (Nat.one_le_floor_iff z).mpr hz1
      refine ⟨⌊z⌋₊ - 1, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hfl1]; exact Nat.floor_le (zero_le_one.trans hz1)
      · have h2 : ⌊z⌋₊ - 1 + 2 = ⌊z⌋₊ + 1 := by omega
        rw [h2, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one z
    · rintro ⟨k, hk1, _⟩
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact this.trans hk1
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦ by
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ j + 1)
      linarith [hzi.2, hzj.1]
    · exact hij rfl
    · have : ((j + 2 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ i + 1)
      linarith [hzj.2, hzi.1]
  have hint_Ici : IntegrableOn (fun z : ℝ ↦ ‖smoothSum f z y ω‖ ^ 2 / z ^ 2) (⋃ k : ℕ, S k) := by
    rw [← hIci_eq]
    exact hint.mono_set (fun z hz ↦ zero_lt_one.trans_le hz)
  rw [hIci_eq, MeasureTheory.integral_iUnion (fun _ ↦ measurableSet_Ico) hS_disj hint_Ici]
  refine tsum_congr fun k ↦ ?_
  rw [show Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) =
      Set.Ico ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1) by congr 1; push_cast; ring]
  have hcongr : Set.EqOn (fun z : ℝ ↦ ‖smoothSum f z y ω‖ ^ 2 / z ^ 2)
      (fun z : ℝ ↦ ‖smoothSum f ((k + 1 : ℕ) : ℝ) y ω‖ ^ 2 * (1 / z ^ 2))
      (Set.Ico ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) := fun z hz ↦ by
    dsimp only
    rw [smoothSum_eq_nat_of_mem_Ico f hz y ω, div_eq_mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, integral_const_mul,
    integral_Ico_inv_sq (by positivity), div_eq_mul_one_div]
  congr 2
  push_cast
  ring

/-- Normalization $\mathcal{E}_1(\omega) = 1$ in either random multiplicative model. -/
theorem IsRandomMultiplicative.smoothEnergy_one (hf : IsRandomMultiplicative μ f) (ω : Ω) :
    smoothEnergy f 1 ω = 1 := by
  rw [smoothEnergy_eq_tsum_inv_mul_succ le_rfl (fun n ↦ hf.norm_le_one n ω)]
  have hterm : ∀ k : ℕ, ‖smoothSum f ((k + 1 : ℕ) : ℝ) 1 ω‖ ^ 2 = 1 := fun k ↦ by
    rw [smoothSum_def, Nat.floor_natCast]
    have hfilt : (Finset.Icc 1 (k + 1)).filter (fun n ↦ (largestPrimeFactor n : ℝ) ≤ 1) = {1} := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hn1, _⟩, hle⟩
        by_contra hne
        have hp := prime_largestPrimeFactor (show 2 ≤ n by omega)
        have : (2 : ℝ) ≤ (largestPrimeFactor n : ℝ) := by exact_mod_cast hp.two_le
        linarith
      · rintro rfl; simp [largestPrimeFactor_one]
    rw [hfilt, Finset.sum_singleton, hf.apply_one ω]; simp
  simp_rw [hterm]
  have htelesc : ∀ k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) =
      1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := fun k ↦ by
    have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]; push_cast; ring
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hsum_eq : ∀ N : ℕ, ∑ k ∈ Finset.range N,
        1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) = 1 - 1 / ((N + 1 : ℕ) : ℝ) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, htelesc]
        push_cast; ring
    simp_rw [hsum_eq]
    have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.sub hinv
  exact ((hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) 1).mpr htend).tsum_eq

private lemma integrable_inv_quarter_add_sq :
    Integrable (fun t : ℝ ↦ ((1 / 4 : ℝ) + t ^ 2)⁻¹) := by
  have heq : (fun t : ℝ ↦ ((1 / 4 : ℝ) + t ^ 2)⁻¹) = fun t ↦ 4 * (1 + (2 * t) ^ 2)⁻¹ := by
    ext t; have hpos : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
    have hpos2 : (0 : ℝ) < 1 + (2 * t) ^ 2 := by positivity
    field_simp [hpos.ne', hpos2.ne']; ring
  rw [heq]
  exact (integrable_inv_one_add_mul_sq two_ne_zero).const_mul 4

private lemma integrable_cexp_neg_abs_div_two :
    Integrable (fun x : ℝ ↦ Complex.ofReal (Real.exp (-|x| / 2))) := by
  let g : ℝ → ℂ := fun x ↦ Complex.ofReal (Real.exp (-|x| / 2))
  have hg_cont : Continuous g := by fun_prop
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrable_norm_iff hg_cont.aestronglyMeasurable).mp ?_
    refine (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).congr_fun (fun x hx ↦ ?_)
      measurableSet_Iic
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_nonpos hx]
    ring_nf
  · refine (integrable_norm_iff hg_cont.aestronglyMeasurable).mp ?_
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos hx]
    ring_nf

private lemma fourier_laplace_half (w : ℝ) :
    𝓕 (fun x : ℝ ↦ Complex.ofReal (Real.exp (-|x| / 2))) w =
      ((1 / 4 : ℂ) + (2 * ↑Real.pi * ↑w) ^ 2)⁻¹ := by
  let g : ℝ → ℂ := fun x ↦ Complex.ofReal (Real.exp (-|x| / 2))
  have hg_int : Integrable g := integrable_cexp_neg_abs_div_two
  rw [Real.fourier_eq']
  have hint_prod : Integrable (fun v : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ v w) * Complex.I) • g v) := by
    refine hg_int.norm.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun v ↦ ?_)
    · simp only [RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul]; dsimp [g]; fun_prop
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_prod.integrableOn hint_prod.integrableOn]
  set a_neg : ℂ := (1 / 2 : ℂ) - 2 * ↑Real.pi * ↑w * Complex.I
  set a_pos : ℂ := -(1 / 2 : ℂ) - 2 * ↑Real.pi * ↑w * Complex.I
  have ha_neg_re : 0 < a_neg.re := by simp [a_neg]
  have ha_pos_re : a_pos.re < 0 := by simp [a_pos]
  have hIic : (∫ v in Set.Iic (0 : ℝ),
      Complex.exp (↑(-2 * Real.pi * inner ℝ v w) * Complex.I) • g v) = 1 / a_neg := by
    have hcongr : Set.EqOn
        (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ v w) * Complex.I) • g v)
        (fun v : ℝ ↦ Complex.exp (a_neg * ↑v)) (Set.Iic 0) := fun v hv ↦ by
      dsimp only [g, a_neg]
      simp only [smul_eq_mul, abs_of_nonpos hv, RCLike.inner_apply, RCLike.conj_to_real,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_exp_mul_complex_Iic ha_neg_re 0]
    simp
  have hIoi : (∫ v in Set.Ioi (0 : ℝ),
      Complex.exp (↑(-2 * Real.pi * inner ℝ v w) * Complex.I) • g v) = -1 / a_pos := by
    have hcongr : Set.EqOn
        (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ v w) * Complex.I) • g v)
        (fun v : ℝ ↦ Complex.exp (a_pos * ↑v)) (Set.Ioi 0) := fun v hv ↦ by
      dsimp only [g, a_pos]
      simp only [smul_eq_mul, abs_of_pos hv, RCLike.inner_apply, RCLike.conj_to_real,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_exp_mul_complex_Ioi ha_pos_re 0]
    simp
  rw [hIic, hIoi]
  have hne1 : a_neg ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha_neg_re; linarith
  have hne2 : a_pos ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha_pos_re; linarith
  have hden : ((1 / 4 : ℂ) + (2 * ↑Real.pi * ↑w) ^ 2) = -a_neg * a_pos := by
    dsimp [a_neg, a_pos]
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (w : ℂ) ^ 2) * Complex.I_sq
  rw [hden]
  field_simp [hne1, hne2]
  dsimp [a_neg, a_pos]
  ring

private lemma integral_cexp_div_quarter_add_sq (a : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) / ((1 / 4 : ℂ) + (t : ℂ) ^ 2)) =
      Complex.ofReal (Real.exp (-|a| / 2)) := by
  let g : ℝ → ℂ := fun x ↦ Complex.ofReal (Real.exp (-|x| / 2))
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g := integrable_cexp_neg_abs_div_two
  have hFg_eq : 𝓕 g = fun w : ℝ ↦ ((1 / 4 : ℂ) + (2 * ↑Real.pi * ↑w) ^ 2)⁻¹ :=
    funext fourier_laplace_half
  have hFg_int : Integrable (𝓕 g) := by
    rw [hFg_eq]
    have hmeas : AEStronglyMeasurable
        (fun w : ℝ ↦ ((1 / 4 : ℂ) + (2 * ↑Real.pi * ↑w) ^ 2)⁻¹) volume := by
      refine Continuous.aestronglyMeasurable ?_
      refine Continuous.inv₀ (by fun_prop) fun w h0 ↦ ?_
      have hre := congrArg Complex.re h0
      simp [sq] at hre
      nlinarith [sq_nonneg (2 * Real.pi * w)]
    refine (integrable_norm_iff hmeas).mp ?_
    have hnorm_eq : (fun w : ℝ ↦ ‖((1 / 4 : ℂ) + (2 * ↑Real.pi * ↑w) ^ 2)⁻¹‖) =
        fun w ↦ 4 * (1 + (4 * Real.pi * w) ^ 2)⁻¹ := by
      ext w
      have hcast : ((1 / 4 : ℂ) + (2 * ↑Real.pi * ↑w) ^ 2) =
          Complex.ofReal (1 / 4 + (2 * Real.pi * w) ^ 2) := by push_cast; ring
      have hpos1 : (0 : ℝ) < 1 / 4 + (2 * Real.pi * w) ^ 2 := by positivity
      have hpos2 : (0 : ℝ) < 1 + (4 * Real.pi * w) ^ 2 := by positivity
      rw [hcast, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos1.le]
      field_simp [hpos1.ne', hpos2.ne']; ring
    rw [hnorm_eq]
    exact (integrable_inv_one_add_mul_sq (by positivity : 4 * Real.pi ≠ 0)).const_mul 4
  have hinv := congr_fun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) a
  rw [Real.fourierInv_eq', hFg_eq] at hinv
  have hsub := Measure.integral_comp_mul_left
    (fun w : ℝ ↦ Complex.exp (↑(2 * Real.pi * inner ℝ w a) * Complex.I) •
      ((1 / 4 : ℂ) + (2 * ↑Real.pi * ↑w) ^ 2)⁻¹) ((2 * Real.pi)⁻¹)
  have hpi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [inv_inv, abs_of_pos hpi_pos, Complex.real_smul] at hsub
  dsimp only [g] at hinv
  have hcancel : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]; norm_cast; exact one_div_mul_cancel hpi_pos.ne'
  rw [← hinv]
  have hmul_sub := congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·) hsub
  rw [← mul_assoc, hcancel, one_mul] at hmul_sub
  rw [← hmul_sub]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real, div_eq_mul_inv]
  have h1 : 2 * Real.pi * (a * ((2 * Real.pi)⁻¹ * t)) = a * t := by
    field_simp [hpi_pos.ne']
  have h2 : (2 : ℂ) * ↑Real.pi * ↑((2 * Real.pi)⁻¹ * t) = (t : ℂ) := by
    push_cast
    have hpi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi_pos.ne'
    field_simp [hpi_c]
  rw [h1, h2]
  congr 2
  push_cast
  ring

private lemma dirichlet_kernel_eval {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-|Real.log ((n : ℝ) / (m : ℝ))| / 2) : ℝ) : ℂ) =
      1 / ((max m n : ℕ) : ℂ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  suffices hreal : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-|Real.log ((n : ℝ) / (m : ℝ))| / 2) = 1 / ((max m n : ℕ) : ℝ) by
    rw [hreal, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  rcases le_total m n with hmn | hnm
  · have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / (m : ℝ)) :=
      Real.log_nonneg ((one_le_div hm_pos).mpr hmn_r)
    rw [max_eq_right hmn, abs_of_nonneg hlog_nn, Real.log_div hn_pos.ne' hm_pos.ne']
    have hexp : Real.exp (-(Real.log (n : ℝ) - Real.log (m : ℝ)) / 2) =
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
      congr 1; ring
    rw [hexp]
    calc (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ))
        = ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ)) *
            ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 1 * (n : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hm_pos, ← Real.rpow_add hn_pos]; norm_num
      _ = 1 / (n : ℝ) := by rw [one_mul, Real.rpow_neg_one, one_div]
  · have hnm_r : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hlog_np : Real.log ((n : ℝ) / (m : ℝ)) ≤ 0 :=
      Real.log_nonpos (div_nonneg hn_pos.le hm_pos.le) ((div_le_one hm_pos).mpr hnm_r)
    rw [max_eq_left hnm, abs_of_nonpos hlog_np, neg_neg, Real.log_div hn_pos.ne' hm_pos.ne']
    have hexp : Real.exp ((Real.log (n : ℝ) - Real.log (m : ℝ)) / 2) =
        (n : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
      congr 1; ring
    rw [hexp]
    calc (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((n : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)))
        = ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) *
            ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 1 * (m : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hm_pos]; norm_num
      _ = 1 / (m : ℝ) := by rw [one_mul, Real.rpow_neg_one, one_div]

/-- **Parseval's identity for truncated random Euler products:** for $y \ge 1$,
$\mathcal{E}_y(\omega) = \frac{1}{2\pi} \int_{\mathbb{R}}
\left\|\frac{F_y(1/2 + it)(\omega)}{1/2 + it}\right\|^2 \, dt$. -/
theorem IsRandomMultiplicative.smoothEnergy_eq_spectral_integral
    (hf : IsRandomMultiplicative μ f) {y : ℝ} (hy : 1 ≤ y) (ω : Ω) :
    smoothEnergy f y ω =
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
          ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  let S : ℕ → Finset ℕ := fun N ↦ Nat.smoothUpToReal (N : ℝ) y
  let s_t : ℝ → ℂ := fun t ↦ (1 / 2 : ℝ) + (t : ℂ) * Complex.I
  have hden_sq : ∀ t : ℝ, ‖s_t t‖ ^ 2 = (1 / 4 : ℝ) + t ^ 2 := fun t ↦ by
    dsimp [s_t]
    rw [← Complex.normSq_eq_norm_sq]
    have hre : ((1 / 2 : ℝ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    have him : ((1 / 2 : ℝ) + (t : ℂ) * Complex.I).im = t := by simp
    rw [Complex.normSq_apply, hre, him]; ring
  let D : ℕ → ℂ := fun N ↦
    ∑ m ∈ S N, ∑ n ∈ S N, f m ω * starRingEnd ℂ (f n ω) * (1 / ((max m n : ℕ) : ℂ))
  -- 1. Finite Parseval on the physical side
  let phys : ℕ → ℝ := fun N ↦
    ∫ z in Set.Ioi (0 : ℝ),
      ‖∑ n ∈ S N, if (n : ℝ) ≤ z then f n ω else 0‖ ^ 2 / z ^ 2
  have hphys_eq : ∀ N : ℕ, Complex.ofReal (phys N) = D N := fun N ↦ by
    dsimp only [phys]
    rw [← integral_complex_ofReal]
    have hexp_z : ∀ z : ℝ, 0 < z →
        Complex.ofReal (‖∑ n ∈ S N, if (n : ℝ) ≤ z then f n ω else 0‖ ^ 2 / z ^ 2) =
        ∑ m ∈ S N, ∑ n ∈ S N,
          (f m ω * starRingEnd ℂ (f n ω)) *
            Complex.ofReal (Set.Ici ((max m n : ℕ) : ℝ) |>.indicator (fun u ↦ 1 / u ^ 2) z) := by
      intro z _
      rw [Complex.ofReal_div, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        _root_.map_sum, Finset.sum_mul_sum, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hmn : (m : ℝ) ≤ z ∧ (n : ℝ) ≤ z
      · have hmax : ((max m n : ℕ) : ℝ) ≤ z := by
          rw [Nat.cast_max]; exact max_le hmn.1 hmn.2
        simp only [hmn.1, hmn.2, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ici.mpr hmax)]
        rw [Complex.ofReal_div, Complex.ofReal_one]; ring
      · have hmax : ¬ ((max m n : ℕ) : ℝ) ≤ z := fun hc ↦
          hmn (by rw [Nat.cast_max, max_le_iff] at hc; exact hc)
        rw [Set.indicator_of_notMem (show z ∉ Set.Ici _ by simpa using hmax)]
        rcases not_and_or.mp hmn with hm | hn
        · simp [hm]
        · simp [hn]
    have hint_pair : ∀ m ∈ S N, ∀ n ∈ S N, IntegrableOn (fun z : ℝ ↦
        (f m ω * starRingEnd ℂ (f n ω)) *
          Complex.ofReal (Set.Ici ((max m n : ℕ) : ℝ) |>.indicator (fun u ↦ 1 / u ^ 2) z))
        (Set.Ioi 0) := by
      intro m hm n _
      have hm1 : 1 ≤ m := (Nat.mem_smoothUpToReal.mp hm).1.1
      have hmax_pos : (0 : ℝ) < ((max m n : ℕ) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (hm1.trans (le_max_left m n))
      have hind_int : Integrable (Set.Ici ((max m n : ℕ) : ℝ) |>.indicator
          (fun u : ℝ ↦ 1 / u ^ 2)) volume := by
        rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
        refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hmax_pos).congr_fun
          (fun u hu ↦ ?_) measurableSet_Ioi
        dsimp only; rw [Real.rpow_neg (hmax_pos.trans hu).le, Real.rpow_two, one_div]
      exact (Complex.ofRealCLM.integrable_comp hind_int).integrableOn.const_mul _
    rw [setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ hexp_z z hz,
      integral_finsetSum (S N) fun m hm ↦ integrable_finsetSum (S N) fun n hn ↦ hint_pair m hm n hn]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_finsetSum (S N) fun n hn ↦ hint_pair m hm n hn]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hm1 : 1 ≤ m := (Nat.mem_smoothUpToReal.mp hm).1.1
    have hmax_pos : (0 : ℝ) < ((max m n : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (hm1.trans (le_max_left m n))
    rw [integral_complex_ofReal, show (1 / ((max m n : ℕ) : ℂ)) =
      Complex.ofReal (1 / ((max m n : ℕ) : ℝ)) by
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]]
    congr 1
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici ((max m n : ℕ) : ℝ) = Set.Ici ((max m n : ℕ) : ℝ) :=
      Set.inter_eq_right.mpr fun u hu ↦ Set.mem_Ioi.mpr (hmax_pos.trans_le (Set.mem_Ici.mp hu))
    rw [setIntegral_indicator measurableSet_Ici, hinter, integral_Ici_inv_sq hmax_pos]
  -- 2. Finite Parseval on the spectral side
  let spec : ℕ → ℝ := fun N ↦
    (1 / (2 * Real.pi)) * ∫ t : ℝ,
      ‖(∑ n ∈ S N, (n : ℂ) ^ (-s_t t) * f n ω) / s_t t‖ ^ 2
  have hspec_eq : ∀ N : ℕ, Complex.ofReal (spec N) = D N := fun N ↦ by
    dsimp only [spec]
    rw [Complex.ofReal_mul, ← integral_complex_ofReal]
    have hexp_t : ∀ t : ℝ,
        Complex.ofReal (‖(∑ n ∈ S N, (n : ℂ) ^ (-s_t t) * f n ω) / s_t t‖ ^ 2) =
        ∑ m ∈ S N, ∑ n ∈ S N,
          (f m ω * starRingEnd ℂ (f n ω)) *
            Complex.ofReal ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (Complex.exp (Complex.I * (Real.log ((n : ℝ) / (m : ℝ)) : ℂ) * (t : ℂ)) /
              ((1 / 4 : ℂ) + (t : ℂ) ^ 2)) := by
      intro t
      rw [norm_div, div_pow, hden_sq t, Complex.ofReal_div,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        _root_.map_sum, Finset.sum_mul_sum, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hm1 : 1 ≤ m := (Nat.mem_smoothUpToReal.mp hm).1.1
      have hn1 : 1 ≤ n := (Nat.mem_smoothUpToReal.mp hn).1.1
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hpow_m : ((m : ℂ) ^ (-s_t t)) =
          Complex.ofReal ((m : ℝ) ^ (-(1 / 2 : ℝ))) *
            Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.ofReal_natCast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm_pos.ne'),
          ← Complex.ofReal_log hm_pos.le, Real.rpow_def_of_pos hm_pos, Complex.ofReal_exp,
          ← Complex.exp_add]
        congr 1; dsimp [s_t]; push_cast; ring
      have hpow_n : starRingEnd ℂ ((n : ℂ) ^ (-s_t t)) =
          Complex.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
            Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.ofReal_natCast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.ofReal_log hn_pos.le, ← Complex.exp_conj,
          Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; dsimp [s_t]
        simp only [map_mul, map_neg, map_add, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      have hexp_merge : Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) =
          Complex.exp (Complex.I * (Real.log ((n : ℝ) / (m : ℝ)) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add, Real.log_div hn_pos.ne' hm_pos.ne']
        congr 1; push_cast; ring
      have hden_cast : Complex.ofReal ((1 / 4 : ℝ) + t ^ 2) = (1 / 4 : ℂ) + (t : ℂ) ^ 2 := by
        push_cast; ring
      rw [map_mul, hden_cast, hpow_m, hpow_n, Complex.ofReal_mul]
      calc (Complex.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
              Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) *
              starRingEnd ℂ (f n ω)) *
            (Complex.ofReal ((m : ℝ) ^ (-(1 / 2 : ℝ))) *
              Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) * f m ω) /
            ((1 / 4 : ℂ) + (t : ℂ) ^ 2)
          = (f m ω * starRingEnd ℂ (f n ω)) *
              (Complex.ofReal ((m : ℝ) ^ (-(1 / 2 : ℝ))) *
                Complex.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ)))) *
              ((Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
                Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))) /
                ((1 / 4 : ℂ) + (t : ℂ) ^ 2)) := by ring
        _ = _ := by rw [hexp_merge]
    simp_rw [hexp_t]
    have hint_term : ∀ m ∈ S N, ∀ n ∈ S N, Integrable (fun t : ℝ ↦
        (f m ω * starRingEnd ℂ (f n ω)) *
          Complex.ofReal ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          (Complex.exp (Complex.I * (Real.log ((n : ℝ) / (m : ℝ)) : ℂ) * (t : ℂ)) /
            ((1 / 4 : ℂ) + (t : ℂ) ^ 2))) := by
      intro m _ n _
      refine Integrable.const_mul ?_ _
      set a := Real.log ((n : ℝ) / (m : ℝ))
      have hm : AEStronglyMeasurable (fun t : ℝ ↦
          Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) / ((1 / 4 : ℂ) + (t : ℂ) ^ 2)) volume := by
        refine Continuous.aestronglyMeasurable
          (Continuous.div (by fun_prop) (by fun_prop) fun t h0 ↦ ?_)
        have hre := congrArg Complex.re h0
        simp [sq] at hre
        nlinarith [sq_nonneg t]
      refine (integrable_norm_iff hm).mp (integrable_inv_quarter_add_sq.congr <|
        Eventually.of_forall fun t ↦ ?_)
      dsimp only
      have hexp_norm : ‖Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))‖ = 1 := by
        rw [show Complex.I * (a : ℂ) * (t : ℂ) = ((a * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hden_norm : ‖(1 / 4 : ℂ) + (t : ℂ) ^ 2‖ = (1 / 4 : ℝ) + t ^ 2 := by
        have hcast : (1 / 4 : ℂ) + (t : ℂ) ^ 2 = Complex.ofReal (1 / 4 + t ^ 2) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [norm_div, hexp_norm, hden_norm]; ring
    rw [integral_finsetSum (S N) fun m hm ↦
        integrable_finsetSum (S N) fun n hn ↦ hint_term m hm n hn,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_finsetSum (S N) fun n hn ↦ hint_term m hm n hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [integral_const_mul, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ), mul_assoc,
      integral_cexp_div_quarter_add_sq]
    rw [mul_assoc, ← Complex.ofReal_mul,
      dirichlet_kernel_eval (Nat.mem_smoothUpToReal.mp hm).1.1 (Nat.mem_smoothUpToReal.mp hn).1.1]
  have hphys_eq_spec : ∀ N : ℕ, phys N = spec N := fun N ↦
    Complex.ofReal_injective ((hphys_eq N).trans (hspec_eq N).symm)
  -- 3. Dominated convergence N → ∞ on both sides
  have hlim_phys : Tendsto phys atTop (𝓝 (smoothEnergy f y ω)) := by
    rw [smoothEnergy_def]
    set C := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹
    let dom : ℝ → ℝ := Set.Ici (1 : ℝ) |>.indicator (fun z ↦ C ^ 2 * z ^ (-(3 / 2 : ℝ)))
    have hdom_int : IntegrableOn dom (Set.Ioi 0) := by
      have h1 : IntegrableOn (fun z : ℝ ↦ C ^ 2 * z ^ (-(3 / 2 : ℝ))) (Set.Ici 1) :=
        integrableOn_Ici_one_rpow_neg_three_halves.const_mul (C ^ 2)
      exact ((integrable_indicator_iff measurableSet_Ici).mpr h1).integrableOn
    refine tendsto_integral_of_dominated_convergence dom (fun N ↦ ?_) hdom_int (fun N ↦ ?_) ?_
    · have hm : Measurable (fun z : ℝ ↦
          ‖∑ n ∈ S N, if (n : ℝ) ≤ z then f n ω else 0‖ ^ 2 / z ^ 2) :=
        ((Finset.measurable_sum (S N) fun n _ ↦
          measurable_const.ite measurableSet_Ici measurable_const).norm.pow_const 2).div
          (measurable_id.pow_const 2)
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      by_cases hz1 : 1 ≤ z
      · simp only [dom, Set.indicator_of_mem (Set.mem_Ici.mpr hz1)]
        have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
        have hsub : (S N).filter (fun n : ℕ ↦ (n : ℝ) ≤ z) ⊆ Nat.smoothUpToReal z y := fun n hn ↦ by
          obtain ⟨hnS, hnz⟩ := Finset.mem_filter.mp hn
          obtain ⟨⟨hn1, _⟩, hnp⟩ := Nat.mem_smoothUpToReal.mp hnS
          exact Nat.mem_smoothUpToReal.mpr ⟨⟨hn1, (Nat.le_floor_iff hz_pos.le).mpr hnz⟩, hnp⟩
        have hns : ‖∑ n ∈ S N, if (n : ℝ) ≤ z then f n ω else 0‖ ≤ C * z ^ (1 / 4 : ℝ) := by
          rw [← Finset.sum_filter]
          calc ‖∑ n ∈ (S N).filter (fun n : ℕ ↦ (n : ℝ) ≤ z), f n ω‖
              ≤ ∑ n ∈ (S N).filter (fun n : ℕ ↦ (n : ℝ) ≤ z), ‖f n ω‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ (S N).filter (fun n : ℕ ↦ (n : ℝ) ≤ z), (1 : ℝ) :=
                Finset.sum_le_sum fun n _ ↦ hf.norm_le_one n ω
            _ = (((S N).filter (fun n : ℕ ↦ (n : ℝ) ≤ z)).card : ℝ) := by simp
            _ ≤ ((Nat.smoothUpToReal z y).card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card hsub)
            _ ≤ C * z ^ (1 / 4 : ℝ) := card_smoothUpToReal_le_rpow_quarter hz1 hy
        calc ‖∑ n ∈ S N, if (n : ℝ) ≤ z then f n ω else 0‖ ^ 2 / z ^ 2
            ≤ (C * z ^ (1 / 4 : ℝ)) ^ 2 / z ^ 2 := by gcongr
          _ = C ^ 2 * ((z ^ (1 / 4 : ℝ)) ^ 2 * (z ^ 2)⁻¹) := by ring
          _ = C ^ 2 * z ^ (-(3 / 2 : ℝ)) := by
              congr 1
              rw [← Real.rpow_natCast (z ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hz_pos.le,
                ← Real.rpow_natCast z 2, ← Real.rpow_neg hz_pos.le, ← Real.rpow_add hz_pos]
              norm_num
      · push Not at hz1
        have hzero : (∑ n ∈ S N, if (n : ℝ) ≤ z then f n ω else 0) = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (Nat.mem_smoothUpToReal.mp hn).1.1
            exact ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt ( hz1.trans_le hn1) hle).elim
        simp [dom, Set.indicator_of_notMem (show z ∉ Set.Ici (1 : ℝ) by simpa using hz1), hzero]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌊z⌋₊] with N hN
      have heq_sum : (∑ n ∈ S N, if (n : ℝ) ≤ z then f n ω else 0) = smoothSum f z y ω := by
        rw [← Finset.sum_filter, smoothSum_eq_sum_smoothUpToReal f z hy ω]
        congr 1; ext n
        simp only [S, Finset.mem_filter, Nat.mem_smoothUpToReal, Nat.floor_natCast]
        refine ⟨fun ⟨⟨⟨hn1, _⟩, hnp⟩, hnz⟩ ↦
          ⟨⟨hn1, (Nat.le_floor_iff hz.le).mpr hnz⟩, hnp⟩, fun ⟨⟨hn1, hnz⟩, hnp⟩ ↦ ?_⟩
        exact ⟨⟨⟨hn1, hnz.trans hN⟩, hnp⟩, (Nat.le_floor_iff hz.le).mp hnz⟩
      rw [heq_sum]
  have hlim_spec : Tendsto spec atTop (𝓝 ((1 / (2 * Real.pi)) * ∫ t : ℝ,
      ‖eulerProd f y (s_t t) ω / s_t t‖ ^ 2)) := by
    refine Tendsto.const_mul _ ?_
    set M := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    refine tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ M ^ 2 * ((1 / 4 : ℝ) + t ^ 2)⁻¹) (fun N ↦ ?_)
      (integrable_inv_quarter_add_sq.const_mul (M ^ 2)) (fun N ↦ ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine ((Continuous.div ?_ (by fun_prop) fun t ↦ ?_).norm.pow 2)
      · refine continuous_finsetSum (S N) fun n hn ↦ Continuous.mul ?_ continuous_const
        have hn1 : 1 ≤ n := (Nat.mem_smoothUpToReal.mp hn).1.1
        have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hfun : (fun t : ℝ ↦ (n : ℂ) ^ (-s_t t)) =
            fun t ↦ Complex.exp (Complex.log (n : ℂ) * (-s_t t)) :=
          funext fun t ↦ Complex.cpow_def_of_ne_zero hn0 (-s_t t)
        rw [hfun]; fun_prop
      · intro h0
        have := congrArg Complex.re h0
        simp [s_t] at this
    · refine Eventually.of_forall fun t ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_div, div_pow, hden_sq t, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by positivity))
      have hle : ‖∑ n ∈ S N, (n : ℂ) ^ (-s_t t) * f n ω‖ ≤ M := by
        calc ‖∑ n ∈ S N, (n : ℂ) ^ (-s_t t) * f n ω‖
            ≤ ∑ n ∈ S N, ‖(n : ℂ) ^ (-s_t t) * f n ω‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ S N, (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hn1 : 1 ≤ n := (Nat.mem_smoothUpToReal.mp hn).1.1
              have hs_re : (s_t t).re = 1 / 2 := by simp [s_t]
              rw [norm_mul, norm_natCast_cpow_neg hn1, hs_re]
              exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg n) _)
                (hf.norm_le_one n ω)
          _ ≤ M := Nat.sum_smoothUpToReal_rpow_neg_le_prod (by linarith) (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · refine Eventually.of_forall fun t ↦ ?_
      have hs_pos : 0 < (s_t t).re := by simp [s_t]
      have htend := hf.tendsto_partial_eulerProd hy hs_pos ω
      exact (((htend.div_const (s_t t)).norm).pow 2)
  have hlim_spec' : Tendsto phys atTop (𝓝 ((1 / (2 * Real.pi)) * ∫ t : ℝ,
      ‖eulerProd f y (s_t t) ω / s_t t‖ ^ 2)) :=
    hlim_spec.congr fun N ↦ (hphys_eq_spec N).symm
  exact tendsto_nhds_unique hlim_phys hlim_spec'

end SmoothEnergy

/-! ### 4. Mean-One Critical-Chaos Martingale `criticalEnergy` -/

section CriticalEnergy

private lemma measurable_smoothEnergy_aux {Ω : Type*} {m : MeasurableSpace Ω}
    {f : ℕ → Ω → ℂ} {y : ℝ} (hy : 1 ≤ y) (hnorm : ∀ n ω, ‖f n ω‖ ≤ 1)
    (hm : ∀ k : ℕ, @Measurable Ω ℂ m _ (smoothSum f ((k + 1 : ℕ) : ℝ) y)) :
    @Measurable Ω ℝ m _ (smoothEnergy f y) := by
  let _ : MeasurableSpace Ω := m
  let g : ℕ → Ω → ℝ := fun k ω ↦
    ‖smoothSum f ((k + 1 : ℕ) : ℝ) y ω‖ ^ 2 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
    (((hm k).norm).pow_const 2).div_const _
  have htend : ∀ ω : Ω, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g k ω) atTop
      (𝓝 (smoothEnergy f y ω)) := fun ω ↦ by
    rw [smoothEnergy_eq_tsum_inv_mul_succ hy (fun n ↦ hnorm n ω)]
    have hs : Summable (fun k : ℕ ↦ g k ω) := by
      set C := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (((Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).comp_injective
          (add_left_injective 1)).mul_left (C ^ 2))
      dsimp only [g, Function.comp_apply]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hns := norm_smoothSum_le_rpow_quarter hk1 hy (fun n ↦ hnorm n ω)
      have hden : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by
        have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
        nlinarith
      calc ‖smoothSum f ((k + 1 : ℕ) : ℝ) y ω‖ ^ 2 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))
          ≤ (C * ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hns 2)
              (by positivity) hden
        _ = C ^ 2 * ((((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by ring
        _ = C ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hk_pos.le,
              ← Real.rpow_natCast _ 2, ← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos]
            norm_num
    exact hs.hasSum.tendsto_sum_nat
  exact measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum _ fun k _ ↦ hg_meas k)
    (tendsto_pi_nhds.mpr htend)

private lemma measurable_norm_sq_indicator_aux {Ω : Type*} {m : MeasurableSpace Ω}
    {g : Ω → ℂ} {B : Set Ω} (hg : @Measurable Ω ℂ m _ g) (hB : MeasurableSet[m] B) :
    @Measurable Ω ℝ m _ (B.indicator fun ω ↦ ‖g ω‖ ^ 2) := by
  let _ : MeasurableSpace Ω := m
  exact ((hg.norm).pow_const 2).indicator hB

private lemma indepFun_of_indep_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {m₁ m₂ : MeasurableSpace Ω} (hind : Indep m₁ m₂ μ)
    (hX : MeasurableSpace.comap X inferInstance ≤ m₁)
    (hY : MeasurableSpace.comap Y inferInstance ≤ m₂) : IndepFun X Y μ := by
  rw [IndepFun_iff_Indep]; rw [Indep_iff] at hind ⊢
  exact fun t₁ t₂ ht₁ ht₂ ↦ hind t₁ t₂ (hX t₁ ht₁) (hY t₂ ht₂)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Normalized whole-line critical-chaos energy $Z_y(\omega) = \mathcal{E}_y(\omega) / C_f(y)$. -/
def criticalEnergy (μ : Measure Ω) (f : ℕ → Ω → ℂ) (y : ℝ) (ω : Ω) : ℝ :=
  smoothEnergy f y ω / eulerMeanSq μ f y

theorem criticalEnergy_def (μ : Measure Ω) (f : ℕ → Ω → ℂ) (y : ℝ) (ω : Ω) :
    criticalEnergy μ f y ω = smoothEnergy f y ω / eulerMeanSq μ f y := by rfl

@[simp] theorem criticalEnergy_apply (μ : Measure Ω) (f : ℕ → Ω → ℂ) (y : ℝ) (ω : Ω) :
    criticalEnergy μ f y ω = smoothEnergy f y ω / eulerMeanSq μ f y := by rfl

theorem criticalEnergy_nonneg (μ : Measure Ω) (f : ℕ → Ω → ℂ) (y : ℝ) (ω : Ω) :
    0 ≤ criticalEnergy μ f y ω := div_nonneg (smoothEnergy_nonneg f y ω) (eulerMeanSq_nonneg μ f y)

variable {μ : Measure Ω} {f : ℕ → Ω → ℂ}

/-- Normalization $Z_1(\omega) = 1$ in either random multiplicative model. -/
theorem IsRandomMultiplicative.criticalEnergy_one (hf : IsRandomMultiplicative μ f) (ω : Ω) :
    criticalEnergy μ f 1 ω = 1 := by
  rw [criticalEnergy_def, hf.smoothEnergy_one ω, hf.eulerMeanSq_one, div_one]

/-- Step constancy of `criticalEnergy` under replacing $y \ge 1$ by $\lfloor y \rfloor_+$. -/
theorem IsRandomMultiplicative.criticalEnergy_eq_floor (hf : IsRandomMultiplicative μ f)
    {y : ℝ} (hy : 1 ≤ y) (ω : Ω) :
    criticalEnergy μ f y ω = criticalEnergy μ f (⌊y⌋₊ : ℝ) ω := by
  have hno : ∀ p : ℕ, p.Prime → (⌊y⌋₊ : ℝ) < (p : ℝ) → y < (p : ℝ) := fun p _ hlt ↦ by
    have hp_gt : ⌊y⌋₊ < p := Nat.cast_lt.mp hlt
    exact (Nat.lt_floor_add_one y).trans_le (by exact_mod_cast (show ⌊y⌋₊ + 1 ≤ p by omega))
  have hfl1 : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff y).mpr hy
  rw [criticalEnergy_def, criticalEnergy_def, smoothEnergy_eq_floor f (by linarith) ω,
    hf.eulerMeanSq_eq_of_no_prime hfl1 (Nat.floor_le (by linarith)) hno]

/-- Step constancy of `criticalEnergy` across prime-free intervals $(y_1, y_2]$ for $1 \le y_1$. -/
theorem IsRandomMultiplicative.criticalEnergy_eq_of_no_prime (hf : IsRandomMultiplicative μ f)
    {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁) (hy₁₂ : y₁ ≤ y₂)
    (hno : ∀ p : ℕ, p.Prime → y₁ < (p : ℝ) → y₂ < (p : ℝ)) (ω : Ω) :
    criticalEnergy μ f y₁ ω = criticalEnergy μ f y₂ ω := by
  rw [criticalEnergy_def, criticalEnergy_def, smoothEnergy_eq_of_no_prime f hy₁ hy₁₂ hno ω,
    hf.eulerMeanSq_eq_of_no_prime hy₁ hy₁₂ hno]

/-- $\mathcal{F}_y$-measurability of `smoothEnergy f y` for $y \ge 1$. -/
theorem IsRandomMultiplicative.measurable_smoothEnergy_primeSigma
    (hf : IsRandomMultiplicative μ f) {y : ℝ} (hy : 1 ≤ y) :
    Measurable[primeSigma f y] (smoothEnergy f y) :=
  measurable_smoothEnergy_aux hy hf.norm_le_one fun k ↦
    hf.measurable_smoothSum_primeSigma ((k + 1 : ℕ) : ℝ) y

/-- $\mathcal{F}_y$-measurability of `criticalEnergy μ f y` for $y \ge 1$. -/
theorem IsRandomMultiplicative.measurable_criticalEnergy_primeSigma
    (hf : IsRandomMultiplicative μ f) {y : ℝ} (hy : 1 ≤ y) :
    Measurable[primeSigma f y] (criticalEnergy μ f y) :=
  (hf.measurable_smoothEnergy_primeSigma hy).div_const _

private lemma spectral_integrable (hf : IsRandomMultiplicative μ f) {y : ℝ} (hy : 1 ≤ y) (ω : Ω) :
    Integrable (fun t : ℝ ↦
      ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
        ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
  set M := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hcpow_cont : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
      Continuous (fun t : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) := fun p hp ↦ by
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
    have hpow : (fun t : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ ↦ Complex.exp (Complex.log (p : ℂ) * (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) :=
      funext fun t ↦ Complex.cpow_def_of_ne_zero hp0 _
    rw [hpow]; fun_prop
  have hm : AEStronglyMeasurable (fun t : ℝ ↦
      ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
        ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2) volume := by
    refine Continuous.aestronglyMeasurable ((Continuous.div ?_ (by fun_prop) fun t ↦ ?_).norm.pow 2)
    · rcases isRandomMultiplicative_iff.mp hf with hS | hR
      · have heq : (fun t : ℝ ↦ eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω) =
            fun t : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊y⌋₊,
              (1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹ :=
          funext fun t ↦
            hS.eulerProd_eq_prod hy (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω
        rw [heq]
        refine continuous_finsetProd _ fun p hp ↦
          Continuous.inv₀ (continuous_const.sub (continuous_const.mul (hcpow_cont p hp)))
            fun t h0 ↦ ?_
        have hp_p := (Nat.mem_primesLE.mp hp).2
        have hnorm1 : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ < 1 := by
          rw [norm_mul, hS.norm_prime hp_p ω, one_mul, norm_natCast_cpow_neg hp_p.one_le]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp_p.one_lt) (by norm_num)
        have heq1 : f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)) = 1 :=
          (sub_eq_zero.mp h0).symm
        rw [heq1, norm_one] at hnorm1
        exact lt_irrefl 1 hnorm1
      · have heq : (fun t : ℝ ↦ eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω) =
            fun t : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊y⌋₊,
              (1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) :=
          funext fun t ↦ hR.eulerProd_eq_prod hy _ ω
        rw [heq]
        exact continuous_finsetProd _ fun p hp ↦
          continuous_const.add (continuous_const.mul (hcpow_cont p hp))
    · intro h0; have := congrArg Complex.re h0; simp at this
  refine (integrable_inv_quarter_add_sq.const_mul (M ^ 2)).mono' hm
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_div, div_pow]
  have hden : ‖((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2 = (1 / 4 : ℝ) + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hden, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by positivity))
  have hle := hf.norm_eulerProd_le_prod hy (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω
  have hs_re : ((1 / 2 : ℝ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
  rw [hs_re] at hle
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Pointwise prime-jump bound:** for every prime $p$, $Z_p(\omega) \le 6 Z_{p-1}(\omega)$. -/
theorem IsRandomMultiplicative.criticalEnergy_prime_le_mul_pred
    (hf : IsRandomMultiplicative μ f) {p : ℕ} (hp : p.Prime) (ω : Ω) :
    criticalEnergy μ f (p : ℝ) ω ≤ 6 * criticalEnergy μ f ((p - 1 : ℕ) : ℝ) ω := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hpred1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ p - 1 by have := hp.two_le; omega)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  rw [criticalEnergy_def, criticalEnergy_def,
    hf.smoothEnergy_eq_spectral_integral hp1 ω, hf.smoothEnergy_eq_spectral_integral hpred1 ω]
  have hCf_pos := hf.eulerMeanSq_pos hp1
  have hCf_pred_pos := hf.eulerMeanSq_pos hpred1
  have hratio_le : ∀ t : ℝ,
      ‖eulerProd f (p : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
          ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2 / eulerMeanSq μ f (p : ℝ) ≤
        6 * (‖eulerProd f ((p - 1 : ℕ) : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
          ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2 / eulerMeanSq μ f ((p - 1 : ℕ) : ℝ)) := by
    intro t
    set s : ℂ := (1 / 2 : ℝ) + (t : ℂ) * Complex.I
    have hs_re : s.re = 1 / 2 := by simp [s]
    have hs_pos : 0 < s.re := by linarith
    rcases isRandomMultiplicative_iff.mp hf with hS | hR
    · rw [hS.eulerProd_prime_eq_mul_pred hp hs_pos ω, mul_div_assoc, norm_mul, mul_pow]
      have hCf_step : eulerMeanSq μ f (p : ℝ) =
          (1 - 1 / (p : ℝ))⁻¹ * eulerMeanSq μ f ((p - 1 : ℕ) : ℝ) := by
        rw [hS.eulerMeanSq_eq_prod hp1, hS.eulerMeanSq_eq_prod hpred1,
          Nat.floor_natCast, Nat.floor_natCast, primesLE_prime_eq_insert hp,
          Finset.prod_insert (notMem_primesLE_pred hp)]
      rw [hCf_step, div_mul_eq_div_div_swap]
      set A := ‖eulerProd f ((p - 1 : ℕ) : ℝ) s ω / s‖ ^ 2 / eulerMeanSq μ f ((p - 1 : ℕ) : ℝ)
      have hA_nn : 0 ≤ A := div_nonneg (sq_nonneg _) hCf_pred_pos.le
      suffices hfac : ‖(1 - f p ω * (p : ℂ) ^ (-s))⁻¹‖ ^ 2 / (1 - 1 / (p : ℝ))⁻¹ ≤ 6 by
        calc ‖(1 - f p ω * (p : ℂ) ^ (-s))⁻¹‖ ^ 2 *
              ‖eulerProd f ((p - 1 : ℕ) : ℝ) s ω / s‖ ^ 2 / eulerMeanSq μ f ((p - 1 : ℕ) : ℝ) /
              (1 - 1 / (p : ℝ))⁻¹
            = (‖(1 - f p ω * (p : ℂ) ^ (-s))⁻¹‖ ^ 2 / (1 - 1 / (p : ℝ))⁻¹) * A := by
                dsimp [A]; ring
          _ ≤ 6 * A := mul_le_mul_of_nonneg_right hfac hA_nn
      set r := (p : ℝ) ^ (-(1 / 2 : ℝ))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
      have hr_sq : r ^ 2 = 1 / (p : ℝ) := by
        dsimp [r]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg p)]
        norm_num; rw [Real.rpow_neg_one]
      have hr_le : r ≤ Real.sqrt 2 / 2 := by
        have hr_inv : r = 1 / Real.sqrt (p : ℝ) := by
          dsimp [r]; rw [Real.rpow_neg (Nat.cast_nonneg p), ← Real.sqrt_eq_rpow, one_div]
        have hsqrt2 : Real.sqrt 2 ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hp2
        have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
        rw [hr_inv, div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) two_pos]
        nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
      have hsqrt2_lt : Real.sqrt 2 < 17 / 12 := by
        nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hr_lt1 : r < 1 := by linarith
      have htri : 1 - r ≤ ‖1 - f p ω * (p : ℂ) ^ (-s)‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (f p ω * (p : ℂ) ^ (-s))
        rw [norm_one, norm_mul, hS.norm_prime hp ω, one_mul,
          norm_natCast_cpow_neg hp.one_le, hs_re] at h1
        exact h1
      have hinv_le : ‖(1 - f p ω * (p : ℂ) ^ (-s))⁻¹‖ ≤ (1 - r)⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ (sub_pos.mpr hr_lt1) htri
      have hsq_le : ‖(1 - f p ω * (p : ℂ) ^ (-s))⁻¹‖ ^ 2 ≤ ((1 - r)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hinv_le 2
      have hsub_pos : 0 < 1 - 1 / (p : ℝ) := by rw [← hr_sq]; nlinarith
      rw [div_inv_eq_mul]
      calc ‖(1 - f p ω * (p : ℂ) ^ (-s))⁻¹‖ ^ 2 * (1 - 1 / (p : ℝ))
          ≤ ((1 - r)⁻¹) ^ 2 * (1 - r ^ 2) := by
              rw [← hr_sq]
              exact mul_le_mul_of_nonneg_right hsq_le (by rw [hr_sq]; exact hsub_pos.le)
        _ = (1 + r) / (1 - r) := by
            have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt1).ne'
            field_simp [h1r]; ring
        _ ≤ 6 := by
            rw [div_le_iff₀ (sub_pos.mpr hr_lt1)]
            linarith
    · rw [hR.eulerProd_prime_eq_mul_pred hp s ω, mul_div_assoc, norm_mul, mul_pow]
      have hCf_step : eulerMeanSq μ f (p : ℝ) =
          (1 + 1 / (p : ℝ)) * eulerMeanSq μ f ((p - 1 : ℕ) : ℝ) := by
        rw [hR.eulerMeanSq_eq_prod hp1, hR.eulerMeanSq_eq_prod hpred1,
          Nat.floor_natCast, Nat.floor_natCast, primesLE_prime_eq_insert hp,
          Finset.prod_insert (notMem_primesLE_pred hp)]
      rw [hCf_step]
      set A := ‖eulerProd f ((p - 1 : ℕ) : ℝ) s ω / s‖ ^ 2 / eulerMeanSq μ f ((p - 1 : ℕ) : ℝ)
      have hA_nn : 0 ≤ A := div_nonneg (sq_nonneg _) hCf_pred_pos.le
      suffices hfac : ‖1 + f p ω * (p : ℂ) ^ (-s)‖ ^ 2 / (1 + 1 / (p : ℝ)) ≤ 6 by
        calc ‖1 + f p ω * (p : ℂ) ^ (-s)‖ ^ 2 *
              ‖eulerProd f ((p - 1 : ℕ) : ℝ) s ω / s‖ ^ 2 /
              ((1 + 1 / (p : ℝ)) * eulerMeanSq μ f ((p - 1 : ℕ) : ℝ))
            = (‖1 + f p ω * (p : ℂ) ^ (-s)‖ ^ 2 / (1 + 1 / (p : ℝ))) * A := by
                dsimp [A]
                have hp_add_ne : (1 : ℝ) + 1 / (p : ℝ) ≠ 0 := by positivity
                field_simp [hp_add_ne, hCf_pred_pos.ne']
          _ ≤ 6 * A := mul_le_mul_of_nonneg_right hfac hA_nn
      have hnorm_le2 : ‖1 + f p ω * (p : ℂ) ^ (-s)‖ ≤ 2 := by
        calc ‖1 + f p ω * (p : ℂ) ^ (-s)‖
            ≤ ‖(1 : ℂ)‖ + ‖f p ω * (p : ℂ) ^ (-s)‖ := norm_add_le _ _
          _ = 1 + (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [norm_one, norm_mul, hR.norm_prime hp ω, one_mul,
                norm_natCast_cpow_neg hp.one_le, hs_re]
          _ ≤ 2 := by
              have : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
              linarith
      have hsq_le4 : ‖1 + f p ω * (p : ℂ) ^ (-s)‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (1 + f p ω * (p : ℂ) ^ (-s))]
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
  have hint_p := (spectral_integrable hf hp1 ω).div_const (eulerMeanSq μ f (p : ℝ))
  have hint_pred := ((spectral_integrable hf hpred1 ω).div_const
    (eulerMeanSq μ f ((p - 1 : ℕ) : ℝ))).const_mul 6
  have hint_le := integral_mono hint_p hint_pred hratio_le
  rw [integral_div, integral_const_mul, integral_div] at hint_le
  have hpi_nn : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  calc 1 / (2 * Real.pi) * (∫ t : ℝ,
        ‖eulerProd f (p : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
          ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2) / eulerMeanSq μ f (p : ℝ)
      = (1 / (2 * Real.pi)) *
          ((∫ t : ℝ, ‖eulerProd f (p : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
            ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2) / eulerMeanSq μ f (p : ℝ)) :=
          mul_div_assoc _ _ _
    _ ≤ (1 / (2 * Real.pi)) *
          (6 * ((∫ t : ℝ, ‖eulerProd f ((p - 1 : ℕ) : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
            ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2) /
            eulerMeanSq μ f ((p - 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left hint_le hpi_nn
    _ = 6 * (1 / (2 * Real.pi) * (∫ t : ℝ,
          ‖eulerProd f ((p - 1 : ℕ) : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
            ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2) /
          eulerMeanSq μ f ((p - 1 : ℕ) : ℝ)) := by ring

private lemma criticalEnergy_le_six_pow_floor (hf : IsRandomMultiplicative μ f) {y : ℝ}
    (hy : 1 ≤ y) (ω : Ω) :
    criticalEnergy μ f y ω ≤ (6 : ℝ) ^ ⌊y⌋₊ := by
  rw [hf.criticalEnergy_eq_floor hy ω]
  have hN1 : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr hy
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hN1
  rw [hd]; clear hd
  induction d with
  | zero =>
    rw [Nat.add_zero, Nat.cast_one, hf.criticalEnergy_one ω]; norm_num
  | succ d ih =>
    set m := 1 + (d + 1)
    by_cases hm : m.Prime
    · have hpred : m - 1 = 1 + d := by omega
      calc criticalEnergy μ f (m : ℝ) ω
          ≤ 6 * criticalEnergy μ f ((m - 1 : ℕ) : ℝ) ω := hf.criticalEnergy_prime_le_mul_pred hm ω
        _ ≤ 6 * (6 : ℝ) ^ (1 + d) := by rw [hpred]; gcongr
        _ = (6 : ℝ) ^ m := by dsimp [m]; ring
    · have hno : ∀ p : ℕ, p.Prime → ((1 + d : ℕ) : ℝ) < (p : ℝ) → (m : ℝ) < (p : ℝ) := by
        intro p hp hgt
        have hp_gt : 1 + d < p := Nat.cast_lt.mp hgt
        have hne : p ≠ m := fun hc ↦ hm (hc ▸ hp)
        exact_mod_cast (show m < p by omega)
      rw [← hf.criticalEnergy_eq_of_no_prime (by exact_mod_cast (show 1 ≤ 1 + d by omega))
        (by exact_mod_cast (show 1 + d ≤ m by omega)) hno ω]
      exact ih.trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Integrability of `criticalEnergy μ f y` for $y \ge 1$. -/
theorem IsRandomMultiplicative.integrable_criticalEnergy (hf : IsRandomMultiplicative μ f)
    {y : ℝ} (hy : 1 ≤ y) :
    Integrable (criticalEnergy μ f y) μ := by
  have := hf.isProbabilityMeasure
  have hm : Measurable (criticalEnergy μ f y) :=
    (hf.measurable_criticalEnergy_primeSigma hy).mono (primeSigma_le hf.measurable y) le_rfl
  exact Integrable.of_bound hm.aestronglyMeasurable ((6 : ℝ) ^ ⌊y⌋₊)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (criticalEnergy_nonneg μ f y ω)]
      exact criticalEnergy_le_six_pow_floor hf hy ω)

private lemma setIntegral_norm_eulerProd_sq_prime_eq (hf : IsRandomMultiplicative μ f)
    {p : ℕ} (hp : p.Prime) {A : Set Ω} (hA : MeasurableSet[strictPrimeSigma f p] A) (t : ℝ) :
    (∫ ω in A, ‖eulerProd f (p : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ) =
      (eulerMeanSq μ f (p : ℝ) / eulerMeanSq μ f ((p - 1 : ℕ) : ℝ)) *
        ∫ ω in A, ‖eulerProd f ((p - 1 : ℕ) : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ := by
  classical
  have := hf.isProbabilityMeasure
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hpred1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ p - 1 by have := hp.two_le; omega)
  set s : ℂ := (1 / 2 : ℝ) + (t : ℂ) * Complex.I
  have hs_pos : 0 < s.re := by simp [s]
  let ψ : ℂ → ℝ := fun z ↦
    if IsSteinhausRandomMult μ f then ‖(1 - z * (p : ℂ) ^ (-s))⁻¹‖ ^ 2
    else ‖1 + z * (p : ℂ) ^ (-s)‖ ^ 2
  have hψ_meas : Measurable ψ := by
    by_cases hS : IsSteinhausRandomMult μ f
    · simp only [ψ, hS, ↓reduceIte]
      exact (((measurable_const.sub (measurable_id.mul_const _)).inv).norm).pow_const 2
    · simp only [ψ, hS, ↓reduceIte]
      exact ((measurable_const.add (measurable_id.mul_const _)).norm).pow_const 2
  have hfact : ∀ ω : Ω, ‖eulerProd f (p : ℝ) s ω‖ ^ 2 =
      ψ (f p ω) * ‖eulerProd f ((p - 1 : ℕ) : ℝ) s ω‖ ^ 2 := fun ω ↦ by
    by_cases hS : IsSteinhausRandomMult μ f
    · simp only [ψ, hS, ↓reduceIte]
      rw [hS.eulerProd_prime_eq_mul_pred hp hs_pos ω, norm_mul, mul_pow]
    · have hR : IsRademacherRandomMult μ f := (isRandomMultiplicative_iff.mp hf).resolve_left hS
      simp only [ψ, hS, ↓reduceIte]
      rw [hR.eulerProd_prime_eq_mul_pred hp s ω, norm_mul, mul_pow]
  have hindep_B : ∀ B : Set Ω, MeasurableSet[strictPrimeSigma f p] B →
      (∫ ω in B, ‖eulerProd f (p : ℝ) s ω‖ ^ 2 ∂μ) =
        (∫ ω, ψ (f p ω) ∂μ) * ∫ ω in B, ‖eulerProd f ((p - 1 : ℕ) : ℝ) s ω‖ ^ 2 ∂μ := by
    intro B hB
    have hB_m : MeasurableSet B := strictPrimeSigma_le hf.measurable p B hB
    let X : Ω → ℝ := fun ω ↦ ψ (f p ω)
    let Y : Ω → ℝ := B.indicator (fun ω ↦ ‖eulerProd f ((p - 1 : ℕ) : ℝ) s ω‖ ^ 2)
    have hX_comap : @Measurable Ω ℝ (MeasurableSpace.comap (f p) inferInstance) _ X :=
      hψ_meas.comp (Measurable.of_comap_le le_rfl)
    have hY_strict : @Measurable Ω ℝ (strictPrimeSigma f p) _ Y := by
      rw [strictPrimeSigma_eq_primeSigma_pred f hp.one_le] at hB ⊢
      exact measurable_norm_sq_indicator_aux (hf.measurable_eulerProd_primeSigma hpred1 hs_pos) hB
    have hind_XY : IndepFun X Y μ :=
      indepFun_of_indep_aux (hf.indep_comap_prime_strictPrimeSigma hp)
        hX_comap.comap_le hY_strict.comap_le
    have hX_meas : Measurable X := hψ_meas.comp (hf.measurable p)
    have hY_meas : Measurable Y := hY_strict.mono (strictPrimeSigma_le hf.measurable p) le_rfl
    have heq_int : (∫ ω in B, ‖eulerProd f (p : ℝ) s ω‖ ^ 2 ∂μ) = ∫ ω, X ω * Y ω ∂μ := by
      rw [← integral_indicator hB_m]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ B
      · simp only [X, Y, Set.indicator_of_mem hω, hfact ω]
      · simp only [X, Y, Set.indicator_of_notMem hω, mul_zero]
    rw [heq_int, hind_XY.integral_fun_mul_eq_mul_integral hX_meas.aestronglyMeasurable
      hY_meas.aestronglyMeasurable, integral_indicator hB_m]
  have huniv := hindep_B Set.univ (@MeasurableSet.univ Ω (strictPrimeSigma f p))
  rw [Measure.restrict_univ, hf.integral_norm_eulerProd_sq_eq_eulerMeanSq hp1 t,
    hf.integral_norm_eulerProd_sq_eq_eulerMeanSq hpred1 t] at huniv
  have hCf_pred_pos := hf.eulerMeanSq_pos hpred1
  have hψ_int_eq : (∫ ω, ψ (f p ω) ∂μ) =
      eulerMeanSq μ f (p : ℝ) / eulerMeanSq μ f ((p - 1 : ℕ) : ℝ) :=
    (eq_div_iff hCf_pred_pos.ne').mpr huniv.symm
  rw [hindep_B A hA, hψ_int_eq]

/-- **One-step critical-energy martingale identity:** for every prime $p$,
$\mathbb{E}[Z_p \mid \mathcal{F}_{p^-}] = Z_{p - 1}$ almost everywhere. -/
theorem IsRandomMultiplicative.condExp_criticalEnergy_prime_strictPrimeSigma
    (hf : IsRandomMultiplicative μ f) {p : ℕ} (hp : p.Prime) :
    μ[criticalEnergy μ f (p : ℝ) | strictPrimeSigma f p] =ᵐ[μ]
      criticalEnergy μ f ((p - 1 : ℕ) : ℝ) := by
  have := hf.isProbabilityMeasure
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hpred1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ p - 1 by have := hp.two_le; omega)
  have hm_pred : StronglyMeasurable[strictPrimeSigma f p]
      (criticalEnergy μ f ((p - 1 : ℕ) : ℝ)) := by
    rw [strictPrimeSigma_eq_primeSigma_pred f hp.one_le]
    exact (hf.measurable_criticalEnergy_primeSigma hpred1).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq (strictPrimeSigma_le hf.measurable p)
    (hf.integrable_criticalEnergy hp1)
    (fun _ _ _ ↦ (hf.integrable_criticalEnergy hpred1).integrableOn)
    (fun A hA _ ↦ ?_) hm_pred.aestronglyMeasurable).symm
  have hswap : ∀ y : ℝ, 1 ≤ y →
      (∫ ω in A, smoothEnergy f y ω ∂μ) =
        (1 / (2 * Real.pi)) * ∫ t : ℝ,
          ((∫ ω in A, ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ) /
            ((1 / 4 : ℝ) + t ^ 2)) := by
    intro y hy
    simp_rw [hf.smoothEnergy_eq_spectral_integral hy]
    rw [integral_const_mul]
    congr 1
    let ν := μ.restrict A
    let G : Ω × ℝ → ℝ := fun p_ωt ↦
      ‖eulerProd f y ((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I) p_ωt.1‖ ^ 2 /
        ((1 / 4 : ℝ) + p_ωt.2 ^ 2)
    have hG_eq : ∀ (ω : Ω) (t : ℝ),
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
          ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2 = G (ω, t) := fun ω t ↦ by
      dsimp [G]
      rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq ((1 / 2 : ℝ) + _), Complex.normSq_apply]
      simp; ring
    simp_rw [hG_eq]
    have hterm_meas : ∀ q ∈ Nat.primesLE ⌊y⌋₊, Measurable (fun p_ωt : Ω × ℝ ↦
        f q p_ωt.1 * (q : ℂ) ^ (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I))) := fun q hq ↦ by
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.ne_zero
      have hpow : (fun p_ωt : Ω × ℝ ↦
          f q p_ωt.1 * (q : ℂ) ^ (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I))) =
          fun p_ωt ↦ f q p_ωt.1 * Complex.exp (Complex.log (q : ℂ) *
            (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I))) :=
        funext fun _ ↦ by rw [Complex.cpow_def_of_ne_zero hq0]
      rw [hpow]
      exact ((hf.measurable q).comp measurable_fst).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul ((measurable_const.add
            ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul_const _)).neg)))
    have hG_meas : Measurable G := by
      rcases isRandomMultiplicative_iff.mp hf with hS | hR
      · have heq : G = fun p_ωt : Ω × ℝ ↦
            ‖∏ q ∈ Nat.primesLE ⌊y⌋₊,
              (1 - f q p_ωt.1 * (q : ℂ) ^ (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I)))⁻¹‖ ^ 2 /
              ((1 / 4 : ℝ) + p_ωt.2 ^ 2) :=
          funext fun ⟨ω, t⟩ ↦ by
            dsimp [G]
            rw [hS.eulerProd_eq_prod hy (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω]
        rw [heq]
        exact (((Finset.measurable_prod _ fun q hq ↦
          (measurable_const.sub (hterm_meas q hq)).inv).norm).pow_const 2).div
          (measurable_const.add (measurable_snd.pow_const 2))
      · have heq : G = fun p_ωt : Ω × ℝ ↦
            ‖∏ q ∈ Nat.primesLE ⌊y⌋₊,
              (1 + f q p_ωt.1 * (q : ℂ) ^ (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I)))‖ ^ 2 /
              ((1 / 4 : ℝ) + p_ωt.2 ^ 2) :=
          funext fun ⟨ω, t⟩ ↦ by dsimp [G]; rw [hR.eulerProd_eq_prod hy _ ω]
        rw [heq]
        exact (((Finset.measurable_prod _ fun q hq ↦
          measurable_const.add (hterm_meas q hq)).norm).pow_const 2).div
          (measurable_const.add (measurable_snd.pow_const 2))
    set M := ∏ q ∈ Nat.primesLE ⌊y⌋₊, (1 - (q : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    have hdom_prod : Integrable (fun p_ωt : Ω × ℝ ↦ M ^ 2 * ((1 / 4 : ℝ) + p_ωt.2 ^ 2)⁻¹)
        (ν.prod volume) :=
      (integrable_const (M ^ 2)).mul_prod integrable_inv_quarter_add_sq
    have hG_int : Integrable G (ν.prod volume) := by
      refine hdom_prod.mono' hG_meas.aestronglyMeasurable (Eventually.of_forall fun p_ωt ↦ ?_)
      have hnn : 0 ≤ G p_ωt := div_nonneg (sq_nonneg _) (by positivity)
      rw [Real.norm_of_nonneg hnn]
      dsimp only [G]
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by positivity))
      have hle := hf.norm_eulerProd_le_prod hy
        (s := (1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I) (by simp) p_ωt.1
      have hs_re : ((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I).re = 1 / 2 := by simp
      rw [hs_re] at hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [MeasureTheory.integral_integral_swap hG_int]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp [G, ν]
    rw [integral_div]
  simp only [criticalEnergy_def, integral_div]
  rw [hswap (p : ℝ) hp1, hswap ((p - 1 : ℕ) : ℝ) hpred1]
  have hCf_p := (hf.eulerMeanSq_pos hp1).ne'
  have hCf_pred := (hf.eulerMeanSq_pos hpred1).ne'
  simp_rw [setIntegral_norm_eulerProd_sq_prime_eq hf hp hA]
  set I_int := ∫ t : ℝ, (∫ ω in A, ‖eulerProd f ((p - 1 : ℕ) : ℝ)
    ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ) / ((1 / 4 : ℝ) + t ^ 2)
  have hpull : (∫ t : ℝ, (eulerMeanSq μ f (p : ℝ) / eulerMeanSq μ f ((p - 1 : ℕ) : ℝ)) *
        (∫ ω in A, ‖eulerProd f ((p - 1 : ℕ) : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ) /
        ((1 / 4 : ℝ) + t ^ 2)) =
      (eulerMeanSq μ f (p : ℝ) / eulerMeanSq μ f ((p - 1 : ℕ) : ℝ)) * I_int := by
    simp_rw [mul_div_assoc]
    exact integral_const_mul _ _
  rw [hpull]
  field_simp [hCf_p, hCf_pred]

/-- **Continuous-time $(\mathcal{F}_y)$-martingale property of `criticalEnergy`:** for
$1 \le u \le y$, $\mathbb{E}[Z_y \mid \mathcal{F}_u] = Z_u$ almost everywhere. -/
theorem IsRandomMultiplicative.condExp_criticalEnergy_primeSigma
    (hf : IsRandomMultiplicative μ f) {u y : ℝ} (hu : 1 ≤ u) (huy : u ≤ y) :
    μ[criticalEnergy μ f y | primeSigma f u] =ᵐ[μ] criticalEnergy μ f u := by
  have := hf.isProbabilityMeasure
  have hu_sig : primeSigma f u = primeSigma f (⌊u⌋₊ : ℝ) :=
    (primeSigma_eq_of_no_prime f (Nat.floor_le (by linarith)) fun p _ hlt ↦ by
      have hp_gt : ⌊u⌋₊ < p := Nat.cast_lt.mp hlt
      exact (Nat.lt_floor_add_one u).trans_le
        (by exact_mod_cast (show ⌊u⌋₊ + 1 ≤ p by omega))).symm
  rw [hu_sig,
    show criticalEnergy μ f y = criticalEnergy μ f (⌊y⌋₊ : ℝ) from
      funext (hf.criticalEnergy_eq_floor (hu.trans huy)),
    show criticalEnergy μ f u = criticalEnergy μ f (⌊u⌋₊ : ℝ) from
      funext (hf.criticalEnergy_eq_floor hu)]
  set U := ⌊u⌋₊
  have hU1 : 1 ≤ U := (Nat.one_le_floor_iff u).mpr hu
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.floor_mono huy : U ≤ ⌊y⌋₊)
  rw [hd]; clear hd
  induction d with
  | zero =>
    rw [Nat.add_zero]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (primeSigma_le hf.measurable _)
      (hf.measurable_criticalEnergy_primeSigma (by exact_mod_cast hU1)).stronglyMeasurable
      (hf.integrable_criticalEnergy (by exact_mod_cast hU1)))
  | succ d ih =>
    set p := U + (d + 1)
    by_cases hp : p.Prime
    · have hle_sig : primeSigma f (U : ℝ) ≤ strictPrimeSigma f p := by
        rw [strictPrimeSigma_eq_primeSigma_pred f (by omega)]
        exact primeSigma_mono f (Nat.cast_le.mpr (by omega))
      have htower := condExp_condExp_of_le hle_sig (strictPrimeSigma_le hf.measurable p)
        (f := criticalEnergy μ f (p : ℝ)) (μ := μ)
      have hpred : p - 1 = U + d := by omega
      refine htower.symm.trans ((condExp_congr_ae
        (hf.condExp_criticalEnergy_prime_strictPrimeSigma hp)).trans ?_)
      rw [hpred]; exact ih
    · have heq : criticalEnergy μ f (p : ℝ) = criticalEnergy μ f ((U + d : ℕ) : ℝ) :=
        (funext (hf.criticalEnergy_eq_of_no_prime (by exact_mod_cast (show 1 ≤ U + d by omega))
          (by exact_mod_cast (show U + d ≤ p by omega))
          (fun q hq hgt ↦ by
            have := Nat.cast_lt.mp hgt
            have : q ≠ p := fun hc ↦ hp (hc ▸ hq)
            exact_mod_cast (show p < q by omega)))).symm
      rw [heq]; exact ih

/-- **Mean-one normalization:** for all $y \ge 1$, $\mathbb{E}[Z_y] = 1$. -/
theorem IsRandomMultiplicative.integral_criticalEnergy_eq_one
    (hf : IsRandomMultiplicative μ f) {y : ℝ} (hy : 1 ≤ y) :
    ∫ ω, criticalEnergy μ f y ω ∂μ = 1 := by
  have := hf.isProbabilityMeasure
  calc ∫ ω, criticalEnergy μ f y ω ∂μ
      = ∫ ω, μ[criticalEnergy μ f y | primeSigma f 1] ω ∂μ :=
        (integral_condExp (primeSigma_le hf.measurable 1)).symm
    _ = ∫ ω, criticalEnergy μ f 1 ω ∂μ :=
        integral_congr_ae (hf.condExp_criticalEnergy_primeSigma le_rfl hy)
    _ = ∫ _ω, (1 : ℝ) ∂μ := integral_congr_ae (Eventually.of_forall hf.criticalEnergy_one)
    _ = 1 := by simp

/-- **Concave fractional moment bound:** for $y \ge 1$ and $0 \le q \le 1$,
$\mathbb{E}[Z_y^q] \le 1$. -/
theorem IsRandomMultiplicative.integral_criticalEnergy_rpow_le_one
    (hf : IsRandomMultiplicative μ f) {y q : ℝ} (hy : 1 ≤ y) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ ω, (criticalEnergy μ f y ω) ^ q ∂μ ≤ 1 := by
  have := hf.isProbabilityMeasure
  have hpt : ∀ ω : Ω, (criticalEnergy μ f y ω) ^ q ≤ q * criticalEnergy μ f y ω + (1 - q) :=
    fun ω ↦ by
      simpa using Real.geom_mean_le_arith_mean2_weighted hq0 (sub_nonneg.mpr hq1)
        (criticalEnergy_nonneg μ f y ω) zero_le_one (by ring)
  have hm : Measurable (fun ω ↦ (criticalEnergy μ f y ω) ^ q) :=
    ((hf.measurable_criticalEnergy_primeSigma hy).mono (primeSigma_le hf.measurable y)
      le_rfl).pow_const q
  have hmaj := (hf.integrable_criticalEnergy hy).const_mul q |>.add (integrable_const (1 - q))
  have hint_q : Integrable (fun ω ↦ (criticalEnergy μ f y ω) ^ q) μ :=
    hmaj.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (criticalEnergy_nonneg μ f y ω) q)]; exact hpt ω)
  calc ∫ ω, (criticalEnergy μ f y ω) ^ q ∂μ
      ≤ ∫ ω, (q * criticalEnergy μ f y ω + (1 - q)) ∂μ := integral_mono hint_q hmaj hpt
    _ = q * (∫ ω, criticalEnergy μ f y ω ∂μ) + (1 - q) := by
        rw [integral_add ((hf.integrable_criticalEnergy hy).const_mul q) (integrable_const (1 - q)),
          integral_const_mul, integral_const]; simp
    _ = 1 := by rw [hf.integral_criticalEnergy_eq_one hy]; ring

end CriticalEnergy

/-! ### 5. Local Euler Energies, Critical-Chaos Scale, and the Steinhaus LIL Conjecture -/
section LocalEnergiesAndChaos
variable {Ω : Type*}

/-- Local Euler-product energy on $I_N = [N - 1/2, N + 1/2]$. -/
def localEulerEnergy (f : ℕ → Ω → ℂ) (y : ℝ) (N : ℤ) (ω : Ω) : ℝ :=
  (1 / Real.log y) * ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
    ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2

theorem localEulerEnergy_def (f : ℕ → Ω → ℂ) (y : ℝ) (N : ℤ) (ω : Ω) :
    localEulerEnergy f y N ω = (1 / Real.log y) *
      ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 := by rfl

@[simp] theorem localEulerEnergy_apply (f : ℕ → Ω → ℂ) (y : ℝ) (N : ℤ) (ω : Ω) :
    localEulerEnergy f y N ω = (1 / Real.log y) *
      ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 := by rfl

theorem localEulerEnergy_nonneg (f : ℕ → Ω → ℂ) {y : ℝ} (hy : 1 ≤ y) (N : ℤ) (ω : Ω) :
    0 ≤ localEulerEnergy f y N ω :=
  mul_nonneg (one_div_nonneg.mpr (Real.log_nonneg hy)) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Punctured local Euler-product energy on $I_N \cap \{|t| > (\log \log y)^{-1/2}\}$. -/
def puncturedLocalEulerEnergy (f : ℕ → Ω → ℂ) (y : ℝ) (N : ℤ) (ω : Ω) : ℝ :=
  (1 / Real.log y) * ∫ t in {t : ℝ | t ∈ Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ∧
      (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < |t|},
    ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2

theorem puncturedLocalEulerEnergy_def (f : ℕ → Ω → ℂ) (y : ℝ) (N : ℤ) (ω : Ω) :
    puncturedLocalEulerEnergy f y N ω = (1 / Real.log y) *
      ∫ t in {t : ℝ | t ∈ Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ∧
        (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < |t|},
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 := by rfl

@[simp] theorem puncturedLocalEulerEnergy_apply (f : ℕ → Ω → ℂ) (y : ℝ) (N : ℤ) (ω : Ω) :
    puncturedLocalEulerEnergy f y N ω = (1 / Real.log y) *
      ∫ t in {t : ℝ | t ∈ Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ∧
        (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < |t|},
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 := by rfl

theorem puncturedLocalEulerEnergy_nonneg (f : ℕ → Ω → ℂ) {y : ℝ} (hy : 1 ≤ y) (N : ℤ) (ω : Ω) :
    0 ≤ puncturedLocalEulerEnergy f y N ω :=
  mul_nonneg (one_div_nonneg.mpr (Real.log_nonneg hy)) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Critical-chaos moment scale $D_q(y) = \min(1, ((1 - q) \sqrt{\log \log y})^{-1})$. -/
def criticalChaosScale (q y : ℝ) : ℝ :=
  min 1 (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y))))

theorem criticalChaosScale_def (q y : ℝ) :
    criticalChaosScale q y = min 1 (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) := by rfl

@[simp] theorem criticalChaosScale_apply (q y : ℝ) :
    criticalChaosScale q y = min 1 (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) := by rfl

/-- Upper bound $D_q(y) \le 1$ for all $q, y \in \mathbb{R}$. -/
theorem criticalChaosScale_le_one (q y : ℝ) : criticalChaosScale q y ≤ 1 := min_le_left _ _

/-- Strict positivity $0 < D_q(y)$ for $q < 1$ and $y > e$ (so $\log \log y > 0$). -/
theorem criticalChaosScale_pos {q y : ℝ} (hq : q < 1) (hy : Real.exp 1 < y) :
    0 < criticalChaosScale q y := by
  rw [criticalChaosScale_def, lt_min_iff]
  have hlog2 : 0 < Real.log (Real.log y) :=
    Real.log_pos ((Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hy)).mpr hy)
  have hq_sub : 0 < 1 - q := sub_pos.mpr hq
  exact ⟨zero_lt_one, by positivity⟩

/-- **Critical-chaos law of the iterated logarithm conjecture for Steinhaus random multiplicative
functions:** existence of $V_\infty > 0$ a.s. with $\sqrt{\log \log y}\, Z_y \to V_\infty$ in
probability and $\limsup_{x \to \infty} \|M_f(x)\| / (\sqrt{x} (\log \log x)^{1/4}) =
\sqrt{V_\infty}$ a.s. -/
def SteinhausCriticalChaosLILConjecture [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℂ) : Prop :=
  ∃ V_infty : Ω → ℝ, Measurable V_infty ∧ (∀ᵐ ω ∂μ, 0 < V_infty ω) ∧
    TendstoInMeasure μ (fun y : ℝ ↦ fun ω ↦
      Real.sqrt (Real.log (Real.log y)) * criticalEnergy μ f y ω) atTop V_infty ∧
    ∀ᵐ ω ∂μ, Filter.limsup (fun x : ℝ ↦ (((‖partialSum f x ω‖ /
      (Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ)) : ℝ) : EReal))) atTop =
      ((Real.sqrt (V_infty ω) : ℝ) : EReal)

theorem steinhausCriticalChaosLILConjecture_def [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℂ) :
    SteinhausCriticalChaosLILConjecture μ f =
      (∃ V_infty : Ω → ℝ, Measurable V_infty ∧ (∀ᵐ ω ∂μ, 0 < V_infty ω) ∧
        TendstoInMeasure μ (fun y : ℝ ↦ fun ω ↦
          Real.sqrt (Real.log (Real.log y)) * criticalEnergy μ f y ω) atTop V_infty ∧
        ∀ᵐ ω ∂μ, Filter.limsup (fun x : ℝ ↦ (((‖partialSum f x ω‖ /
          (Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ)) : ℝ) : EReal))) atTop =
          ((Real.sqrt (V_infty ω) : ℝ) : EReal)) := by rfl

@[simp] theorem steinhausCriticalChaosLILConjecture_iff [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} :
    SteinhausCriticalChaosLILConjecture μ f ↔
      ∃ V_infty : Ω → ℝ, Measurable V_infty ∧ (∀ᵐ ω ∂μ, 0 < V_infty ω) ∧
        TendstoInMeasure μ (fun y : ℝ ↦ fun ω ↦
          Real.sqrt (Real.log (Real.log y)) * criticalEnergy μ f y ω) atTop V_infty ∧
        ∀ᵐ ω ∂μ, Filter.limsup (fun x : ℝ ↦ (((‖partialSum f x ω‖ /
          (Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ)) : ℝ) : EReal))) atTop =
          ((Real.sqrt (V_infty ω) : ℝ) : EReal) := by rfl

end LocalEnergiesAndChaos

end RandomMultiplicative

end

end
