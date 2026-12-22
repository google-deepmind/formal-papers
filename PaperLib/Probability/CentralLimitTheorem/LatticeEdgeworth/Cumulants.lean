module

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
public import PaperLib.Probability.Moments.Cumulant

import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Lattice Laws, Maximal Span, Integration by Parts, and Moment Cumulants

This module develops the Fourier-analytic and cumulant infrastructure required for lattice Edgeworth
expansions and quantitative lattice local central limit theorems:

1. **Lattice laws and maximal span**: `ProbabilityTheory.IsLatticeLaw`, periodicity of
   characteristic functions along `2π / h`, preservation under affine pushforwards and `n`-fold
   sums, `ProbabilityTheory.IsMaximalLatticeSpan`, coprime-support sufficiency criteria, strict
   sub-unit bound `‖charFun μ t‖ < 1` on `0 < |t| < 2π / h`, uniform compact contraction on
   `[ε, π / h]`, and strict positivity of variance.
2. **Compact lattice Fourier inversion and `s`-fold integration by parts**: exact Fourier inversion
   for lattice point masses `(ν.real {a' + k * δ} : ℂ)` on `[-π / δ, π / δ]`, `C^m` regularity and
   uniform `iteratedDeriv` moment bounds for `charFun`, period invariance of
   `iteratedDeriv r (charFun ν)`, and the `m`-fold integration-by-parts identity relating
   `(I * (a' + k * δ))^m * ν.real {a' + k * δ}` to the integral of `exp(-I u (a' + k * δ))`
   against `iteratedDeriv m (charFun ν)`.
3. **Moment-defined cumulants and `C^s` log-characteristic Taylor expansion**: recursive moment
   cumulants `ProbabilityTheory.measureMomentCumulant`, explicit low-order formulas through order
   four, identification with `ProbabilityTheory.cumulant` when
   `0 ∈ interior (integrableExpSet id μ)`, local `C^s` smoothness and derivative evaluation of
   `t ↦ Complex.log (charFun μ t)` at `0`, and the order-`s` little-`o` Taylor expansion of
   `Complex.log (charFun μ t)`.
4. **Concrete Rademacher witness**: maximal span `2` at shift `-1`, strict sub-unit characteristic
   bound on `(0, π)`, and orders `1`–`4` of `measureMomentCumulant` on
   `TauCeti.Probability.rademacherMeasure`.

## Main declarations

* `ProbabilityTheory.IsLatticeLaw`, `ProbabilityTheory.isLatticeLaw_def`,
  `ProbabilityTheory.isLatticeLaw_iff`, `ProbabilityTheory.IsLatticeLaw.pos_span`,
  `ProbabilityTheory.IsLatticeLaw.ae_mem_range`,
  `ProbabilityTheory.IsLatticeLaw.mem_range_of_measure_singleton_ne_zero`,
  `ProbabilityTheory.IsLatticeLaw.hasSum_measureReal_singleton`,
  `ProbabilityTheory.IsLatticeLaw.tsum_measureReal_singleton_eq_one`,
  `ProbabilityTheory.IsLatticeLaw.charFun_eq_tsum`,
  `ProbabilityTheory.IsLatticeLaw.charFun_add_period`,
  `ProbabilityTheory.IsLatticeLaw.norm_charFun_add_period`,
  `ProbabilityTheory.IsLatticeLaw.map_affine`, `ProbabilityTheory.IsLatticeLaw.map_sub_div`,
  `ProbabilityTheory.IsLatticeLaw.map_inv_sqrt_mul_sub`,
  `ProbabilityTheory.IsLatticeLaw.map_sum_fin'`, `ProbabilityTheory.IsLatticeLaw.map_sum_fin`,
  `ProbabilityTheory.IsLatticeLaw.map_inv_sqrt_mul_sum_fin_sub`,
  `ProbabilityTheory.iIndepFun.charFun_map_sum_fin_eq_pow`.
* `ProbabilityTheory.IsMaximalLatticeSpan`, `ProbabilityTheory.isMaximalLatticeSpan_def`,
  `ProbabilityTheory.isMaximalLatticeSpan_iff`,
  `ProbabilityTheory.IsMaximalLatticeSpan.isLatticeLaw`,
  `ProbabilityTheory.IsMaximalLatticeSpan.le_span`,
  `ProbabilityTheory.IsMaximalLatticeSpan.map_affine`,
  `ProbabilityTheory.isMaximalLatticeSpan_of_support_gcd_one`,
  `ProbabilityTheory.isMaximalLatticeSpan_of_support_consecutive`,
  `ProbabilityTheory.IsMaximalLatticeSpan.norm_charFun_lt_one`,
  `ProbabilityTheory.IsMaximalLatticeSpan.exists_norm_charFun_le_of_lt`,
  `ProbabilityTheory.IsMaximalLatticeSpan.exists_norm_charFun_le`,
  `ProbabilityTheory.IsMaximalLatticeSpan.variance_pos`.
* `IsLatticeLaw.ofReal_measureReal_singleton_eq_inv_two_pi_mul_setIntegral_Icc_charFun`,
  `IsLatticeLaw.ofReal_measureReal_singleton_eq_inv_two_pi_mul_intervalIntegral_charFun`,
  `ProbabilityTheory.contDiff_charFun_of_integrable_abs_pow`,
  `ProbabilityTheory.norm_iteratedDeriv_charFun_le`,
  `ProbabilityTheory.IsLatticeLaw.iteratedDeriv_charFun_add_period`,
  `ProbabilityTheory.IsLatticeLaw.periodic_cexp_mul_iteratedDeriv_charFun`,
  `IsLatticeLaw.mul_measureReal_singleton_eq_intervalIntegral_iteratedDeriv_charFun`,
  `IsLatticeLaw.mul_measureReal_singleton_eq_setIntegral_Icc_iteratedDeriv_charFun`.
* `ProbabilityTheory.measureMomentCumulant`, `ProbabilityTheory.measureMomentCumulant_zero`,
  `ProbabilityTheory.measureMomentCumulant_succ`, `ProbabilityTheory.measureMomentCumulant_one`,
  `ProbabilityTheory.measureMomentCumulant_two`, `ProbabilityTheory.measureMomentCumulant_three`,
  `ProbabilityTheory.measureMomentCumulant_four`,
  `ProbabilityTheory.measureMomentCumulant_eq_cumulant`,
  `ProbabilityTheory.contDiffAt_clog_charFun_zero`,
  `ProbabilityTheory.iteratedDeriv_clog_charFun_zero`,
  `ProbabilityTheory.clog_charFun_sub_sum_isLittleO`.
* `ProbabilityTheory.isMaximalLatticeSpan_rademacherMeasure`,
  `ProbabilityTheory.rademacherMeasure_lattice_witness`.

## References

* Zhen Fu, Jiange Li, *Central limit theorem in Rényi divergence for lattice random variables*,
  arXiv:2608.16144 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Lattice Laws and Maximal Span -/

/-- A Borel measure `μ` on `ℝ` is a *lattice law* with shift `a` and span `h` if `0 < h` and `μ`
is concentrated on `{a + k * h | k : ℤ}`. -/
def IsLatticeLaw (μ : Measure ℝ) (a h : ℝ) : Prop :=
  0 < h ∧ μ (Set.range fun k : ℤ ↦ a + (k : ℝ) * h)ᶜ = 0

/-- Definitional unfolding of `ProbabilityTheory.IsLatticeLaw`. -/
theorem isLatticeLaw_def (μ : Measure ℝ) (a h : ℝ) :
    IsLatticeLaw μ a h = (0 < h ∧ μ (Set.range fun k : ℤ ↦ a + (k : ℝ) * h)ᶜ = 0) := by rfl

/-- Characterization of `ProbabilityTheory.IsLatticeLaw`. -/
@[simp, grind =]
theorem isLatticeLaw_iff (μ : Measure ℝ) (a h : ℝ) :
    IsLatticeLaw μ a h ↔ 0 < h ∧ μ (Set.range fun k : ℤ ↦ a + (k : ℝ) * h)ᶜ = 0 := by rfl

/-- The lattice span `h` of a lattice law is strictly positive. -/
theorem IsLatticeLaw.pos_span {μ : Measure ℝ} {a h : ℝ} (hμ : IsLatticeLaw μ a h) : 0 < h :=
  hμ.1

/-- Almost every point under a lattice law lies in the lattice `a + ℤ * h`. -/
theorem IsLatticeLaw.ae_mem_range {μ : Measure ℝ} {a h : ℝ} (hμ : IsLatticeLaw μ a h) :
    ∀ᵐ x ∂μ, x ∈ Set.range fun k : ℤ ↦ a + (k : ℝ) * h :=
  ae_iff.mpr hμ.2

/-- Any point with nonzero `μ`-measure under a lattice law lies on the lattice `a + ℤ * h`. -/
theorem IsLatticeLaw.mem_range_of_measure_singleton_ne_zero {μ : Measure ℝ} {a h x : ℝ}
    (hμ : IsLatticeLaw μ a h) (hx : μ {x} ≠ 0) :
    x ∈ Set.range fun k : ℤ ↦ a + (k : ℝ) * h := by
  by_contra hnot
  exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hμ.2)

private lemma injective_lattice_map {a h : ℝ} (hh : 0 < h) :
    Function.Injective (fun k : ℤ ↦ a + (k : ℝ) * h) := by
  intro k₁ k₂ hk
  exact Int.cast_injective (mul_right_cancel₀ hh.ne' (add_left_cancel hk))

/-- For a finite lattice measure `μ` on `a + ℤ * h`, the point masses `μ.real {a + k * h}` are
summable with sum `μ.real Set.univ`. -/
theorem IsLatticeLaw.hasSum_measureReal_singleton {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a h : ℝ} (hμ : IsLatticeLaw μ a h) :
    HasSum (fun k : ℤ ↦ μ.real {a + (k : ℝ) * h}) (μ.real Set.univ) := by
  let f : ℤ → ℝ := fun k ↦ a + (k : ℝ) * h
  have hinj := injective_lattice_map (a := a) hμ.pos_span
  have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint ({f k₁} : Set ℝ) ({f k₂} : Set ℝ) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (hinj.ne hne)
  have hr_meas : MeasurableSet (Set.range f) := (Set.countable_range f).measurableSet
  have hsum := MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_singleton _) hdisj
    (integrable_const (1 : ℝ) (μ := μ)).integrableOn
  rw [← Set.range_eq_iUnion] at hsum
  have hint_eq : ∫ x in Set.range f, (1 : ℝ) ∂μ = μ.real Set.univ := by
    have hcompl : ∫ x in (Set.range f)ᶜ, (1 : ℝ) ∂μ = 0 := by
      simp only [f, Measure.restrict_eq_zero.mpr hμ.2, integral_zero_measure]
    have hadd := MeasureTheory.integral_add_compl hr_meas (integrable_const (1 : ℝ) (μ := μ))
    rw [hcompl, add_zero] at hadd
    rw [hadd, integral_const, smul_eq_mul, mul_one]
  rw [hint_eq] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [MeasureTheory.integral_singleton, smul_eq_mul, mul_one]

/-- Under a probability lattice law `μ` on `a + ℤ * h`, the lattice point masses sum to `1`. -/
theorem IsLatticeLaw.tsum_measureReal_singleton_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a h : ℝ} (hμ : IsLatticeLaw μ a h) :
    ∑' k : ℤ, μ.real {a + (k : ℝ) * h} = 1 := by
  simpa using hμ.hasSum_measureReal_singleton.tsum_eq

/-- Fourier series expansion of the characteristic function of a finite lattice law. -/
theorem IsLatticeLaw.charFun_eq_tsum {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a h : ℝ} (hμ : IsLatticeLaw μ a h) (t : ℝ) :
    charFun μ t =
      ∑' k : ℤ, (μ.real {a + (k : ℝ) * h} : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ)) := by
  let f : ℤ → ℝ := fun k ↦ a + (k : ℝ) * h
  let g : ℝ → ℂ := fun x ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have hinj := injective_lattice_map (a := a) hμ.pos_span
  have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint ({f k₁} : Set ℝ) ({f k₂} : Set ℝ) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (hinj.ne hne)
  have hr_meas : MeasurableSet (Set.range f) := (Set.countable_range f).measurableSet
  have hg_int : Integrable g μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)
    have heq : (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show g x = Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) by simp [g, heq],
      Complex.norm_exp_ofReal_mul_I]
  have hsum := MeasureTheory.integral_iUnion (fun _ ↦ measurableSet_singleton _) hdisj
    hg_int.integrableOn
  rw [← Set.range_eq_iUnion] at hsum
  have hadd := MeasureTheory.integral_add_compl hr_meas hg_int
  have hcompl : ∫ x in (Set.range f)ᶜ, g x ∂μ = 0 := by
    simp only [f, Measure.restrict_eq_zero.mpr hμ.2, integral_zero_measure]
  rw [hcompl, add_zero] at hadd
  rw [charFun_apply_real, ← hadd, hsum]
  refine tsum_congr fun k ↦ ?_
  rw [MeasureTheory.integral_singleton, Complex.real_smul]
  dsimp only [g, f]
  congr 2; ring

/-- Dual-period phase shift identity for the characteristic function of a lattice law on
`a + ℤ * h`: `φ(t + 2π / h) = exp (2π i a / h) · φ(t)`. -/
theorem IsLatticeLaw.charFun_add_period {μ : Measure ℝ} {a h : ℝ}
    (hμ : IsLatticeLaw μ a h) (t : ℝ) :
    charFun μ (t + 2 * Real.pi / h) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (h : ℂ)) * charFun μ t := by
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.pos_span.ne'
  rw [charFun_apply_real, charFun_apply_real, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hμ.ae_mem_range] with x hx
  rcases hx with ⟨k, rfl⟩
  have harg : ((t + 2 * Real.pi / h : ℝ) : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ) * Complex.I =
      (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (h : ℂ) +
        (t : ℂ) * ((a + (k : ℝ) * h : ℝ) : ℂ) * Complex.I) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hh_ne]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

/-- Periodicity of `‖charFun μ‖` with period `2π / h` for a lattice law on `a + ℤ * h`. -/
theorem IsLatticeLaw.norm_charFun_add_period {μ : Measure ℝ} {a h : ℝ}
    (hμ : IsLatticeLaw μ a h) (t : ℝ) :
    ‖charFun μ (t + 2 * Real.pi / h)‖ = ‖charFun μ t‖ := by
  rw [hμ.charFun_add_period, norm_mul]
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (h : ℂ))‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (h : ℂ) =
        ((2 * Real.pi * a / h : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, one_mul]

/-- Preservation of `IsLatticeLaw` under strictly positive affine maps `x ↦ s * x + c`. -/
theorem IsLatticeLaw.map_affine {μ : Measure ℝ} {a h s : ℝ} (hs : 0 < s) (c : ℝ)
    (hμ : IsLatticeLaw μ a h) :
    IsLatticeLaw (μ.map (fun x ↦ s * x + c)) (s * a + c) (s * h) := by
  refine ⟨mul_pos hs hμ.pos_span, ?_⟩
  have hR'_meas : MeasurableSet (Set.range fun k : ℤ ↦ (s * a + c) + (k : ℝ) * (s * h)) :=
    (Set.countable_range _).measurableSet
  rw [Measure.map_apply (by fun_prop) hR'_meas.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hμ.2
  rintro ⟨k, rfl⟩
  exact hx ⟨k, by ring⟩

/-- Preservation of `IsLatticeLaw` under centering and positive rescaling `x ↦ (x - c) / s`. -/
theorem IsLatticeLaw.map_sub_div {μ : Measure ℝ} {a h c s : ℝ} (hs : 0 < s)
    (hμ : IsLatticeLaw μ a h) :
    IsLatticeLaw (μ.map (fun x ↦ (x - c) / s)) ((a - c) / s) (h / s) := by
  have hfun : (fun x : ℝ ↦ (x - c) / s) = fun x ↦ s⁻¹ * x + (-c / s) := by ext x; ring
  rw [hfun]
  convert hμ.map_affine (inv_pos.mpr hs) (-c / s) using 1 <;> ring

/-- Preservation of `IsLatticeLaw` under centering and rescaling by `n ^ (-(1 / 2 : ℝ))` for
`0 < n`. -/
theorem IsLatticeLaw.map_inv_sqrt_mul_sub {μ : Measure ℝ} {a h c : ℝ} {n : ℕ} (hn : 0 < n)
    (hμ : IsLatticeLaw μ a h) :
    IsLatticeLaw (μ.map (fun x ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (x - c)))
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (a - c)) ((n : ℝ) ^ (-(1 / 2 : ℝ)) * h) := by
  have hs : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hfun : (fun x : ℝ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (x - c)) =
      fun x ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * x + (-((n : ℝ) ^ (-(1 / 2 : ℝ)) * c)) := by
    ext x; ring
  rw [hfun]
  have haff := hμ.map_affine hs (-((n : ℝ) ^ (-(1 / 2 : ℝ)) * c))
  simpa only [← mul_sub, ← sub_eq_add_neg] using haff

/-- Preservation of `IsLatticeLaw` under finite `Fin n`-indexed sums of random variables with
common lattice span `h` and potentially varying shifts `a i`. -/
theorem IsLatticeLaw.map_sum_fin' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) {a : Fin n → ℝ} {h : ℝ} (hh : 0 < h)
    (hL : ∀ i, IsLatticeLaw (P.map (X i)) (a i) h) :
    IsLatticeLaw (P.map (fun ω ↦ ∑ i : Fin n, X i ω)) (∑ i : Fin n, a i) h := by
  refine ⟨hh, ?_⟩
  let R : Set ℝ := Set.range fun k : ℤ ↦ (∑ i : Fin n, a i) + (k : ℝ) * h
  have hR_meas : MeasurableSet R := (Set.countable_range _).measurableSet
  have hae_i : ∀ i : Fin n, ∀ᵐ ω ∂P, X i ω ∈ Set.range fun k : ℤ ↦ a i + (k : ℝ) * h := fun i ↦ by
    have hR_i : MeasurableSet (Set.range fun k : ℤ ↦ a i + (k : ℝ) * h) :=
      (Set.countable_range _).measurableSet
    exact (ae_map_iff (hX i) hR_i).mp (hL i).ae_mem_range
  have hae_sum : ∀ᵐ ω ∂P, (∑ i : Fin n, X i ω) ∈ R := by
    filter_upwards [ae_all_iff.mpr hae_i] with ω hω
    choose k hk using hω
    refine ⟨∑ i : Fin n, k i, ?_⟩
    simp only [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hk i
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX i
  exact ae_iff.mp ((ae_map_iff hS_meas hR_meas).mpr hae_sum)

/-- Preservation of `IsLatticeLaw` under finite `Fin n`-indexed sums of random variables sharing a
common lattice `a + ℤ * h`. -/
theorem IsLatticeLaw.map_sum_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) {a h : ℝ} (hh : 0 < h)
    (hL : ∀ i, IsLatticeLaw (P.map (X i)) a h) :
    IsLatticeLaw (P.map (fun ω ↦ ∑ i : Fin n, X i ω)) ((n : ℝ) * a) h := by
  simpa using IsLatticeLaw.map_sum_fin' hX hh hL

/-- Preservation of `IsLatticeLaw` under centering and `n⁻¹/²`-rescaling of a `Fin n`-indexed sum
`(n : ℝ) ^ (-(1 / 2 : ℝ)) * (∑ i, X i ω - (n : ℝ) * m)` for `0 < n`. -/
theorem IsLatticeLaw.map_inv_sqrt_mul_sum_fin_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) {a h : ℝ}
    (hL : ∀ i, IsLatticeLaw (P.map (X i)) a h) (m : ℝ) :
    IsLatticeLaw
      (P.map (fun ω ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((∑ i : Fin n, X i ω) - (n : ℝ) * m)))
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * a - (n : ℝ) * m))
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) * h) := by
  have hsum := IsLatticeLaw.map_sum_fin hX (hL ⟨0, hn⟩).pos_span hL
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX i
  have hcomp : (fun ω ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((∑ i : Fin n, X i ω) - (n : ℝ) * m)) =
      (fun x : ℝ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (x - (n : ℝ) * m)) ∘
        (fun ω ↦ ∑ i : Fin n, X i ω) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hS_meas]
  exact hsum.map_inv_sqrt_mul_sub hn

/-- Characteristic function factorization for `Fin n`-indexed mutually independent identically
distributed random variables. -/
theorem iIndepFun.charFun_map_sum_fin_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ i : Fin n, X i ω)) t = (charFun μ t) ^ n := by
  have hprod := congrFun (h_indep.charFun_map_fun_sum_eq_prod hX) t
  rw [hprod, Finset.prod_apply]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), charFun (P.map (X i)) t = charFun μ t :=
    fun i _ ↦ by rw [h_law i]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_fin]

/-- A lattice law `IsLatticeLaw μ a h` has *maximal span* `h` if every lattice representation
`IsLatticeLaw μ a' h'` satisfies `h' ≤ h`. -/
def IsMaximalLatticeSpan (μ : Measure ℝ) (a h : ℝ) : Prop :=
  IsLatticeLaw μ a h ∧ ∀ a' h' : ℝ, IsLatticeLaw μ a' h' → h' ≤ h

/-- Definitional unfolding of `ProbabilityTheory.IsMaximalLatticeSpan`. -/
theorem isMaximalLatticeSpan_def (μ : Measure ℝ) (a h : ℝ) :
    IsMaximalLatticeSpan μ a h =
      (IsLatticeLaw μ a h ∧ ∀ a' h' : ℝ, IsLatticeLaw μ a' h' → h' ≤ h) := by rfl

/-- Characterization of `ProbabilityTheory.IsMaximalLatticeSpan`. -/
@[simp, grind =]
theorem isMaximalLatticeSpan_iff (μ : Measure ℝ) (a h : ℝ) :
    IsMaximalLatticeSpan μ a h ↔
      IsLatticeLaw μ a h ∧ ∀ a' h' : ℝ, IsLatticeLaw μ a' h' → h' ≤ h := by rfl

/-- Extracting the underlying `IsLatticeLaw` from `IsMaximalLatticeSpan`. -/
theorem IsMaximalLatticeSpan.isLatticeLaw {μ : Measure ℝ} {a h : ℝ}
    (hmax : IsMaximalLatticeSpan μ a h) : IsLatticeLaw μ a h :=
  hmax.1

/-- Every alternative lattice span of `μ` is bounded above by a maximal span `h`. -/
theorem IsMaximalLatticeSpan.le_span {μ : Measure ℝ} {a h a' h' : ℝ}
    (hmax : IsMaximalLatticeSpan μ a h) (hlat : IsLatticeLaw μ a' h') : h' ≤ h :=
  hmax.2 a' h' hlat

/-- Preservation of `IsMaximalLatticeSpan` under strictly positive affine maps `x ↦ s * x + c`. -/
theorem IsMaximalLatticeSpan.map_affine {μ : Measure ℝ} {a h s : ℝ} (hs : 0 < s) (c : ℝ)
    (hmax : IsMaximalLatticeSpan μ a h) :
    IsMaximalLatticeSpan (μ.map (fun x ↦ s * x + c)) (s * a + c) (s * h) := by
  refine ⟨hmax.isLatticeLaw.map_affine hs c, fun a' h' hlat' ↦ ?_⟩
  have hcomp : (fun y : ℝ ↦ s⁻¹ * y + (-s⁻¹ * c)) ∘ (fun x : ℝ ↦ s * x + c) = id := by
    ext x; simp only [Function.comp_apply, id_eq]; field_simp [hs.ne']; ring
  have hlat := hlat'.map_affine (inv_pos.mpr hs) (-s⁻¹ * c)
  rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp, Measure.map_id] at hlat
  exact le_of_eq_of_le (by field_simp [hs.ne'])
    (mul_le_mul_of_nonneg_left (hmax.le_span hlat) hs.le)

/-- Coprime-support sufficiency criterion for `IsMaximalLatticeSpan`: if `IsLatticeLaw μ a h` and
three lattice points `a + k₀ * h`, `a + k₁ * h`, `a + k₂ * h` have positive measure with
`IsCoprime (k₁ - k₀) (k₂ - k₀)`, then `h` is the maximal lattice span of `μ`. -/
theorem isMaximalLatticeSpan_of_support_gcd_one {μ : Measure ℝ} {a h : ℝ}
    (hμ : IsLatticeLaw μ a h) {k₀ k₁ k₂ : ℤ}
    (h0 : μ {a + (k₀ : ℝ) * h} ≠ 0) (h1 : μ {a + (k₁ : ℝ) * h} ≠ 0)
    (h2 : μ {a + (k₂ : ℝ) * h} ≠ 0) (hcop : IsCoprime (k₁ - k₀) (k₂ - k₀)) :
    IsMaximalLatticeSpan μ a h := by
  refine ⟨hμ, fun a' h' hlat' ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := hlat'.mem_range_of_measure_singleton_ne_zero h0
  obtain ⟨m₁, hm₁⟩ := hlat'.mem_range_of_measure_singleton_ne_zero h1
  obtain ⟨m₂, hm₂⟩ := hlat'.mem_range_of_measure_singleton_ne_zero h2
  obtain ⟨u, v, huv⟩ := hcop
  let M : ℤ := u * (m₁ - m₀) + v * (m₂ - m₀)
  have hEq : (M : ℝ) * h' = h := by
    have hdiff1 : ((m₁ : ℝ) - m₀) * h' = ((k₁ : ℝ) - k₀) * h := by linarith [hm₀, hm₁]
    have hdiff2 : ((m₂ : ℝ) - m₀) * h' = ((k₂ : ℝ) - k₀) * h := by linarith [hm₀, hm₂]
    have hlin : ((u : ℝ) * ((m₁ : ℝ) - m₀) * h' + (v : ℝ) * ((m₂ : ℝ) - m₀) * h') =
        ((u : ℝ) * ((k₁ : ℝ) - k₀) + (v : ℝ) * ((k₂ : ℝ) - k₀)) * h := by
      rw [mul_assoc (u : ℝ) _ h', hdiff1, mul_assoc (v : ℝ) _ h', hdiff2]; ring
    have huvR : (u : ℝ) * ((k₁ : ℝ) - k₀) + (v : ℝ) * ((k₂ : ℝ) - k₀) = 1 := by
      exact_mod_cast huv
    rw [huvR, one_mul] at hlin
    dsimp only [M]
    push_cast
    linarith
  have hM_pos : 0 < M := by
    by_contra hle
    push Not at hle
    have hle0 : (M : ℝ) * h' ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) hlat'.pos_span.le
    linarith [hμ.pos_span]
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ M by omega)
  calc h' = 1 * h' := (one_mul h').symm
    _ ≤ (M : ℝ) * h' := mul_le_mul_of_nonneg_right hM_ge_one hlat'.pos_span.le
    _ = h := hEq

/-- Two-point consecutive sufficiency criterion for `IsMaximalLatticeSpan`: if `IsLatticeLaw μ a h`
and two consecutive lattice points `a + k₀ * h` and `a + (k₀ + 1) * h` have positive measure, then
`h` is the maximal lattice span of `μ`. -/
theorem isMaximalLatticeSpan_of_support_consecutive {μ : Measure ℝ} {a h : ℝ}
    (hμ : IsLatticeLaw μ a h) {k₀ : ℤ}
    (h0 : μ {a + (k₀ : ℝ) * h} ≠ 0) (h1 : μ {a + ((k₀ : ℝ) + 1) * h} ≠ 0) :
    IsMaximalLatticeSpan μ a h := by
  have h1' : μ {a + ((k₀ + 1 : ℤ) : ℝ) * h} ≠ 0 := by simpa using h1
  refine isMaximalLatticeSpan_of_support_gcd_one hμ h0 h1' h0 ?_
  simpa using (isCoprime_one_left : IsCoprime (1 : ℤ) 0)

/-- **Strict sub-unit period bound**: for a probability lattice law `μ` with maximal span `h`,
`‖charFun μ t‖ < 1` for every `t ≠ 0` with `|t| < 2π / h`. -/
theorem IsMaximalLatticeSpan.norm_charFun_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < 2 * Real.pi / h) :
    ‖charFun μ t‖ < 1 := by
  refine lt_of_le_of_ne (norm_charFun_le_one t) ?_
  intro hnorm1
  let θ : ℝ := Complex.arg (charFun μ t)
  have hphase : Complex.exp ((θ : ℂ) * Complex.I) = charFun μ t := by
    have h := Complex.norm_mul_exp_arg_mul_I (charFun μ t)
    rwa [hnorm1, Complex.ofReal_one, one_mul] at h
  have hcexp_one : (1 : ℂ) = Complex.exp (-(θ : ℂ) * Complex.I) * charFun μ t := by
    rw [← hphase, ← Complex.exp_add]; simp
  have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ((t * x - θ : ℝ) : ℂ))) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hchar_int : (1 : ℂ) =
      ∫ x : ℝ, Complex.exp (Complex.I * ((t * x - θ : ℝ) : ℂ)) ∂μ := by
    rw [hcexp_one, charFun_apply_real, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hre : (1 : ℝ) = ∫ x : ℝ, Real.cos (t * x - θ) ∂μ := by
    have h0 := congrArg Complex.re hchar_int
    rw [Complex.one_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_exp] at h0
    refine h0.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only [Complex.reCLM_apply]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hint_cos : Integrable (fun x : ℝ ↦ Real.cos (t * x - θ)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hdiff0 : ∫ x : ℝ, (1 - Real.cos (t * x - θ)) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) hint_cos, integral_const, probReal_univ, one_smul, ← hre,
      sub_self]
  have hae_cos : ∀ᵐ x ∂μ, Real.cos (t * x - θ) = 1 := by
    have h0 := (integral_eq_zero_iff_of_nonneg
      (fun x ↦ sub_nonneg.mpr (Real.cos_le_one _))
      ((integrable_const 1).sub hint_cos)).mp hdiff0
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp hx |>.symm
  let h' : ℝ := 2 * Real.pi / |t|
  have hh'_pos : 0 < h' := div_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr ht0)
  have hlat' : IsLatticeLaw μ (θ / t) h' := by
    refine ⟨hh'_pos, ae_iff.mp ?_⟩
    filter_upwards [hae_cos] with x hx
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (t * x - θ)).mp hx
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · refine ⟨-k, ?_⟩
      dsimp only [h']; rw [abs_of_neg ht_neg, Int.cast_neg]; field_simp [ht0]; linarith
    · refine ⟨k, ?_⟩
      dsimp only [h']; rw [abs_of_pos ht_pos]; field_simp [ht0]; linarith
  have hle' : 2 * Real.pi / h ≤ |t| :=
    (div_le_iff₀ hmax.isLatticeLaw.pos_span).mpr
      ((div_le_iff₀ (abs_pos.mpr ht0)).mp (hmax.le_span hlat') |>.trans_eq (mul_comm h |t|))
  exact not_le.mpr ht hle'

/-- Compact uniform sub-unit contraction of `‖charFun μ t‖` on `ε ≤ |t| ≤ M` for any `0 < ε` and
`M < 2π / h`. -/
theorem IsMaximalLatticeSpan.exists_norm_charFun_le_of_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a h ε M : ℝ} (hmax : IsMaximalLatticeSpan μ a h) (hε : 0 < ε) (hM : M < 2 * Real.pi / h) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℝ, ε ≤ |t| → |t| ≤ M → ‖charFun μ t‖ ≤ ρ := by
  by_cases hle : ε ≤ M
  · obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨ε, le_rfl, hle⟩
      (continuous_charFun (μ := μ)).norm.continuousOn
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hε ht₀_mem.1
    have ht₀_lt : |t₀| < 2 * Real.pi / h := by
      rw [abs_of_pos ht₀_pos]
      exact ht₀_mem.2.trans_lt hM
    refine ⟨‖charFun μ t₀‖, ⟨norm_nonneg _, hmax.norm_charFun_lt_one ht₀_pos.ne' ht₀_lt⟩,
      fun t ht1 ht2 ↦ ?_⟩
    have hnorm_abs : ‖charFun μ t‖ = ‖charFun μ |t|‖ := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, charFun_neg, RCLike.norm_conj]
    rw [hnorm_abs]
    exact ht₀_max ⟨ht1, ht2⟩
  · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, fun t ht1 ht2 ↦ False.elim (hle (ht1.trans ht2))⟩

/-- Compact uniform sub-unit contraction of `‖charFun μ t‖` on `ε ≤ |t| ≤ π / h` for `0 < ε`. -/
theorem IsMaximalLatticeSpan.exists_norm_charFun_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a h ε : ℝ} (hmax : IsMaximalLatticeSpan μ a h) (hε : 0 < ε) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℝ, ε ≤ |t| → |t| ≤ Real.pi / h → ‖charFun μ t‖ ≤ ρ :=
  hmax.exists_norm_charFun_le_of_lt hε
    (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hmax.isLatticeLaw.pos_span)

/-- Every square-integrable probability lattice law with a maximal span has positive variance. -/
theorem IsMaximalLatticeSpan.variance_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h) (hmem : MemLp id 2 μ) :
    0 < variance id μ := by
  refine lt_of_le_of_ne (variance_nonneg id μ) fun hvar0 ↦ ?_
  have hlat : IsLatticeLaw μ (∫ x : ℝ, x ∂μ) (h + 1) := by
    refine ⟨by linarith [hmax.isLatticeLaw.pos_span], ae_iff.mp ?_⟩
    filter_upwards [ae_eq_integral_of_variance_eq_zero hmem hvar0.symm] with x hx
    exact ⟨0, by simpa using hx.symm⟩
  linarith [hmax.le_span hlat]

/-! ### 2. Compact Lattice Fourier Inversion and `s`-Fold Integration by Parts -/

/-- Compact Fourier inversion on `Set.Icc (-π / δ) (π / δ)` for point masses of a finite lattice
law `IsLatticeLaw ν a' δ`. -/
theorem IsLatticeLaw.ofReal_measureReal_singleton_eq_inv_two_pi_mul_setIntegral_Icc_charFun
    {ν : Measure ℝ} [IsFiniteMeasure ν] {a' δ : ℝ} (hν : IsLatticeLaw ν a' δ) (k : ℤ) :
    (ν.real {a' + (k : ℝ) * δ} : ℂ) =
      (δ / (2 * Real.pi) : ℂ) *
        ∫ u in Set.Icc (-Real.pi / δ) (Real.pi / δ),
          Complex.exp (-Complex.I * (u : ℂ) * ((a' + (k : ℝ) * δ : ℝ) : ℂ)) * charFun ν u := by
  have hδ_pos : 0 < δ := hν.pos_span
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  have hδC_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_ne
  let I : Set ℝ := Set.Icc (-Real.pi / δ) (Real.pi / δ)
  let μI : Measure ℝ := volume.restrict I
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let x₀ : ℝ := a' + (k : ℝ) * δ
  let F : ℝ → ℝ → ℂ := fun u y ↦
    Complex.exp (-Complex.I * (u : ℂ) * (x₀ : ℂ)) * Complex.exp ((u : ℂ) * (y : ℂ) * Complex.I)
  have hF_int : Integrable (Function.uncurry F) (μI.prod ν) := by
    refine Integrable.of_bound (by fun_prop : Measurable (Function.uncurry F)).aestronglyMeasurable
      1 (ae_of_all _ fun p ↦ ?_)
    have heq1 : -Complex.I * (p.1 : ℂ) * (x₀ : ℂ) = ((-(p.1 * x₀) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have heq2 : (p.1 : ℂ) * (p.2 : ℂ) * Complex.I = ((p.1 * p.2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [Function.uncurry, F]
    rw [norm_mul, heq1, heq2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hleft : ∀ u : ℝ,
      Complex.exp (-Complex.I * (u : ℂ) * (x₀ : ℂ)) * charFun ν u = ∫ y : ℝ, F u y ∂ν :=
    fun u ↦ by rw [charFun_apply_real, ← integral_const_mul]
  have hright : ∀ᵐ y ∂ν,
      ∫ u : ℝ, F u y ∂μI = ({x₀} : Set ℝ).indicator (fun _ ↦ (2 * Real.pi / δ : ℂ)) y := by
    filter_upwards [hν.ae_mem_range] with y hy
    rcases hy with ⟨m, rfl⟩
    change ∫ u in I, F u (a' + (m : ℝ) * δ) = _
    have hint_eq : ∫ u in I, F u (a' + (m : ℝ) * δ) =
        ∫ u in (-Real.pi / δ)..(Real.pi / δ),
          Complex.exp (Complex.I * ((δ * u : ℝ) : ℂ) * ((m - k : ℤ) : ℂ)) := by
      have hle : -Real.pi / δ ≤ Real.pi / δ :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hδ_pos.le
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [F, x₀]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((m - k : ℤ) : ℂ)))
      (a := -Real.pi / δ) (b := Real.pi / δ) hδ_ne
    rw [show δ * (-Real.pi / δ) = -Real.pi by field_simp [hδ_ne],
      show δ * (Real.pi / δ) = Real.pi by field_simp [hδ_ne]] at hcomp
    rw [hint_eq, hcomp, intervalIntegral_cexp_I_mul_intCast (m - k), Complex.real_smul]
    by_cases hmk : m = k
    · subst hmk
      have hmem : a' + (m : ℝ) * δ ∈ ({x₀} : Set ℝ) := by simp [x₀]
      simp only [sub_self, ↓reduceIte, Set.indicator_of_mem hmem]
      push_cast; field_simp [hδC_ne]
    · have hx_nmem : a' + (m : ℝ) * δ ∉ ({x₀} : Set ℝ) :=
        fun hmem ↦ hmk (injective_lattice_map hδ_pos hmem)
      simp [sub_ne_zero.mpr hmk, hx_nmem]
  have hEq :
      ∫ u in I, Complex.exp (-Complex.I * (u : ℂ) * (x₀ : ℂ)) * charFun ν u =
        (ν.real {x₀} : ℂ) * (2 * Real.pi / δ : ℂ) := by
    calc ∫ u in I, Complex.exp (-Complex.I * (u : ℂ) * (x₀ : ℂ)) * charFun ν u
        = ∫ u, ∫ y, F u y ∂ν ∂μI := by simp_rw [hleft]; rfl
      _ = ∫ y, ∫ u, F u y ∂μI ∂ν := hswap
      _ = ∫ y, ({x₀} : Set ℝ).indicator (fun _ ↦ (2 * Real.pi / δ : ℂ)) y ∂ν :=
          integral_congr_ae hright
      _ = (ν.real {x₀} : ℂ) * (2 * Real.pi / δ : ℂ) := by
          rw [integral_indicator (measurableSet_singleton x₀), setIntegral_const, Complex.real_smul]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hEq]
  change (ν.real {x₀} : ℂ) = _
  field_simp [hδC_ne, h2pi_ne]

/-- Compact Fourier inversion on `(-π / δ)..(π / δ)` for point masses of a finite lattice law
`IsLatticeLaw ν a' δ`. -/
theorem IsLatticeLaw.ofReal_measureReal_singleton_eq_inv_two_pi_mul_intervalIntegral_charFun
    {ν : Measure ℝ} [IsFiniteMeasure ν] {a' δ : ℝ} (hν : IsLatticeLaw ν a' δ) (k : ℤ) :
    (ν.real {a' + (k : ℝ) * δ} : ℂ) =
      (δ / (2 * Real.pi) : ℂ) *
        ∫ u in (-Real.pi / δ)..(Real.pi / δ),
          Complex.exp (-Complex.I * (u : ℂ) * ((a' + (k : ℝ) * δ : ℝ) : ℂ)) * charFun ν u := by
  have hle : -Real.pi / δ ≤ Real.pi / δ :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hν.pos_span.le
  rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact hν.ofReal_measureReal_singleton_eq_inv_two_pi_mul_setIntegral_Icc_charFun k

/-- If `x ↦ |x| ^ m` is `μ`-integrable on a finite Borel measure `μ` on `ℝ`, then `charFun μ` is
`C^m`. -/
theorem contDiff_charFun_of_integrable_abs_pow {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) :
    ContDiff ℝ m (charFun μ) :=
  contDiff_charFun (memLp_id_of_integrable_abs_pow hint)

/-- Uniform bound on `iteratedDeriv r (charFun μ) u` by the `r`-th absolute moment `∫ x, |x| ^ r ∂μ`
when `r ≤ m` and `x ↦ |x| ^ m` is `μ`-integrable. -/
theorem norm_iteratedDeriv_charFun_le {μ : Measure ℝ} [IsFiniteMeasure μ] {r m : ℕ}
    (hr : r ≤ m) (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) (u : ℝ) :
    ‖iteratedDeriv r (charFun μ) u‖ ≤ ∫ x : ℝ, |x| ^ r ∂μ := by
  have hmem : MemLp id r μ :=
    (memLp_id_of_integrable_abs_pow hint).mono_exponent (by exact_mod_cast hr)
  rw [MeasureTheory.iteratedDeriv_charFun hmem, norm_mul, norm_pow, Complex.norm_I, one_pow,
    one_mul]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  have heq : (u : ℂ) * (x : ℂ) * Complex.I = ((u * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  dsimp only
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, heq, Complex.norm_exp_ofReal_mul_I,
    mul_one]

/-- Dual-period phase shift identity for `iteratedDeriv r (charFun ν)` under `IsLatticeLaw ν a' δ`.
-/
theorem IsLatticeLaw.iteratedDeriv_charFun_add_period {ν : Measure ℝ} {a' δ : ℝ}
    (hν : IsLatticeLaw ν a' δ) (r : ℕ) (u : ℝ) :
    iteratedDeriv r (charFun ν) (u + 2 * Real.pi / δ) =
      Complex.exp (2 * Real.pi * Complex.I * (a' : ℂ) / (δ : ℂ)) *
        iteratedDeriv r (charFun ν) u := by
  have hfun : (fun t : ℝ ↦ charFun ν (t + 2 * Real.pi / δ)) =
      fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (a' : ℂ) / (δ : ℂ)) * charFun ν t :=
    funext hν.charFun_add_period
  have hder := congrFun (congrArg (iteratedDeriv r) hfun) u
  rwa [iteratedDeriv_comp_add_const, iteratedDeriv_const_mul_field] at hder

/-- The integrand `u ↦ exp (-I u (a' + k δ)) * iteratedDeriv r (charFun ν) u` is `2π / δ`-periodic
under `IsLatticeLaw ν a' δ`. -/
theorem IsLatticeLaw.periodic_cexp_mul_iteratedDeriv_charFun {ν : Measure ℝ} {a' δ : ℝ}
    (hν : IsLatticeLaw ν a' δ) (k : ℤ) (r : ℕ) :
    Function.Periodic
      (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) * ((a' + (k : ℝ) * δ : ℝ) : ℂ)) *
        iteratedDeriv r (charFun ν) u)
      (2 * Real.pi / δ) := by
  intro u
  dsimp only
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.pos_span.ne'
  rw [hν.iteratedDeriv_charFun_add_period]
  have harg : -Complex.I * ((u + 2 * Real.pi / δ : ℝ) : ℂ) * ((a' + (k : ℝ) * δ : ℝ) : ℂ) =
      (-Complex.I * (u : ℂ) * ((a' + (k : ℝ) * δ : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (a' : ℂ) / (δ : ℂ)) +
        (-k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hδ_ne]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    sub_eq_add_neg, Complex.exp_add]
  rw [mul_assoc (Complex.exp (-Complex.I * (u : ℂ) * ((a' + (k : ℝ) * δ : ℝ) : ℂ))),
    ← mul_assoc (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a' : ℂ) / (δ : ℂ)))),
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- **`m`-fold lattice integration by parts**: under `IsLatticeLaw ν a' δ` and `|·|^m ∈ L¹(ν)`,
multiplying the lattice point mass by `(I * (a' + k δ)) ^ m` corresponds to integrating
`exp (-I u (a' + k δ))` against `iteratedDeriv m (charFun ν) u` over `(-π / δ)..(π / δ)`. -/
theorem IsLatticeLaw.mul_measureReal_singleton_eq_intervalIntegral_iteratedDeriv_charFun
    {ν : Measure ℝ} [IsFiniteMeasure ν] {a' δ : ℝ} (hν : IsLatticeLaw ν a' δ) {m : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ m) ν) (k : ℤ) :
    (Complex.I * ((a' + (k : ℝ) * δ : ℝ) : ℂ)) ^ m * (ν.real {a' + (k : ℝ) * δ} : ℂ) =
      (δ / (2 * Real.pi) : ℂ) *
        ∫ u in (-Real.pi / δ)..(Real.pi / δ),
          Complex.exp (-Complex.I * (u : ℂ) * ((a' + (k : ℝ) * δ : ℝ) : ℂ)) *
            iteratedDeriv m (charFun ν) u := by
  have hcont : ContDiff ℝ m (charFun ν) := contDiff_charFun_of_integrable_abs_pow hint
  let x₀ : ℂ := ((a' + (k : ℝ) * δ : ℝ) : ℂ)
  let E : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (u : ℂ) * x₀)
  have hrec : ∀ r ≤ m,
      (Complex.I * x₀) ^ r * (ν.real {a' + (k : ℝ) * δ} : ℂ) =
        (δ / (2 * Real.pi) : ℂ) *
          ∫ u in (-Real.pi / δ)..(Real.pi / δ), E u * iteratedDeriv r (charFun ν) u := by
    intro r
    induction r with
    | zero =>
      intro _
      simpa [E, x₀] using
        hν.ofReal_measureReal_singleton_eq_inv_two_pi_mul_intervalIntegral_charFun k
    | succ r ih =>
      intro hr1
      have hδ_ne : δ ≠ 0 := hν.pos_span.ne'
      have hb : Real.pi / δ = -Real.pi / δ + 2 * Real.pi / δ := by field_simp [hδ_ne]; ring
      have hE_deriv : ∀ u ∈ Set.uIcc (-Real.pi / δ) (Real.pi / δ),
          HasDerivAt E ((-Complex.I * x₀) * E u) u := by
        intro u _
        have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ) * x₀) (-Complex.I * x₀) u := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-Complex.I)).mul_const x₀
        simpa [E, mul_comm] using hlin.cexp
      have hdiff_r : Differentiable ℝ (iteratedDeriv r (charFun ν)) :=
        hcont.differentiable_iteratedDeriv r (Nat.cast_lt.mpr (by omega))
      have hg_deriv : ∀ u ∈ Set.uIcc (-Real.pi / δ) (Real.pi / δ),
          HasDerivAt (iteratedDeriv r (charFun ν)) (iteratedDeriv (r + 1) (charFun ν) u) u :=
        fun u _ ↦ by rw [iteratedDeriv_succ]; exact (hdiff_r u).hasDerivAt
      have hE'_int : IntervalIntegrable (fun u : ℝ ↦ (-Complex.I * x₀) * E u) volume
          (-Real.pi / δ) (Real.pi / δ) := Continuous.intervalIntegrable (by fun_prop) _ _
      have hg'_int : IntervalIntegrable (iteratedDeriv (r + 1) (charFun ν)) volume
          (-Real.pi / δ) (Real.pi / δ) :=
        (hcont.continuous_iteratedDeriv (r + 1) (Nat.cast_le.mpr hr1)).intervalIntegrable _ _
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        hE_deriv hg_deriv hE'_int hg'_int
      have hper : E (Real.pi / δ) * iteratedDeriv r (charFun ν) (Real.pi / δ) =
          E (-Real.pi / δ) * iteratedDeriv r (charFun ν) (-Real.pi / δ) := by
        rw [hb]
        exact hν.periodic_cexp_mul_iteratedDeriv_charFun k r (-Real.pi / δ)
      rw [hper, sub_self, zero_sub] at hibp
      have hint_mul :
          ∫ u in (-Real.pi / δ)..(Real.pi / δ), (-Complex.I * x₀) * E u *
              iteratedDeriv r (charFun ν) u =
            (-Complex.I * x₀) *
              ∫ u in (-Real.pi / δ)..(Real.pi / δ), E u * iteratedDeriv r (charFun ν) u := by
        simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      rw [hint_mul] at hibp
      have hstep' :
          (δ / (2 * Real.pi) : ℂ) *
              ∫ u in (-Real.pi / δ)..(Real.pi / δ), E u * iteratedDeriv (r + 1) (charFun ν) u =
            (Complex.I * x₀) * ((δ / (2 * Real.pi) : ℂ) *
              ∫ u in (-Real.pi / δ)..(Real.pi / δ), E u * iteratedDeriv r (charFun ν) u) := by
        rw [hibp]; ring
      rw [hstep', ← ih (by omega), ← mul_assoc, ← pow_succ']
  exact hrec m le_rfl

/-- `Set.Icc (-π / δ) (π / δ)` form of
`IsLatticeLaw.mul_measureReal_singleton_eq_intervalIntegral_iteratedDeriv_charFun`. -/
theorem IsLatticeLaw.mul_measureReal_singleton_eq_setIntegral_Icc_iteratedDeriv_charFun
    {ν : Measure ℝ} [IsFiniteMeasure ν] {a' δ : ℝ} (hν : IsLatticeLaw ν a' δ) {m : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ m) ν) (k : ℤ) :
    (Complex.I * ((a' + (k : ℝ) * δ : ℝ) : ℂ)) ^ m * (ν.real {a' + (k : ℝ) * δ} : ℂ) =
      (δ / (2 * Real.pi) : ℂ) *
        ∫ u in Set.Icc (-Real.pi / δ) (Real.pi / δ),
          Complex.exp (-Complex.I * (u : ℂ) * ((a' + (k : ℝ) * δ : ℝ) : ℂ)) *
            iteratedDeriv m (charFun ν) u := by
  have hle : -Real.pi / δ ≤ Real.pi / δ :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hν.pos_span.le
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  exact hν.mul_measureReal_singleton_eq_intervalIntegral_iteratedDeriv_charFun hint k

/-! ### 3. Moment-Defined Cumulants and `C^s` Log-Characteristic Taylor Expansion -/

/-- The `n`-th moment-defined cumulant of a measure `μ` on `ℝ`, defined recursively from the
raw moments `moment id · μ` via the logarithmic Leibniz recursion:
`κ_{n+1} = m_{n+1} - ∑_{k < n} (n choose k) m_{n-k} κ_{k+1}`. -/
noncomputable def measureMomentCumulant (μ : Measure ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    moment id (n + 1) μ -
      ∑ k ∈ (Finset.range n).attach,
        (n.choose k.val : ℝ) * moment id (n - k.val) μ * measureMomentCumulant μ (k.val + 1)
termination_by n => n
decreasing_by exact Nat.succ_lt_succ (Finset.mem_range.mp k.property)

/-- The zeroth moment cumulant vanishes identically. -/
@[simp]
theorem measureMomentCumulant_zero (μ : Measure ℝ) : measureMomentCumulant μ 0 = 0 := by
  simp [measureMomentCumulant]

/-- Step recurrence for `ProbabilityTheory.measureMomentCumulant`. -/
theorem measureMomentCumulant_succ (μ : Measure ℝ) (n : ℕ) :
    measureMomentCumulant μ (n + 1) = moment id (n + 1) μ -
      ∑ k ∈ Finset.range n,
        (n.choose k : ℝ) * moment id (n - k) μ * measureMomentCumulant μ (k + 1) := by
  rw [measureMomentCumulant]
  simp [Finset.sum_attach (Finset.range n)
    (fun k ↦ (n.choose k : ℝ) * moment id (n - k) μ * measureMomentCumulant μ (k + 1))]

/-- The first moment cumulant equals the first raw moment `moment id 1 μ`. -/
@[simp]
theorem measureMomentCumulant_one (μ : Measure ℝ) : measureMomentCumulant μ 1 = moment id 1 μ := by
  rw [measureMomentCumulant_succ]; simp

/-- The second moment cumulant equals `moment id 2 μ - moment id 1 μ ^ 2`. -/
theorem measureMomentCumulant_two (μ : Measure ℝ) :
    measureMomentCumulant μ 2 = moment id 2 μ - moment id 1 μ ^ 2 := by
  rw [measureMomentCumulant_succ, Finset.sum_range_one]; norm_num; ring

/-- The third moment cumulant equals
`moment id 3 μ - 3 * moment id 2 μ * moment id 1 μ + 2 * moment id 1 μ ^ 3`. -/
theorem measureMomentCumulant_three (μ : Measure ℝ) :
    measureMomentCumulant μ 3 =
      moment id 3 μ - 3 * moment id 2 μ * moment id 1 μ + 2 * moment id 1 μ ^ 3 := by
  rw [measureMomentCumulant_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num; rw [measureMomentCumulant_two]; ring

/-- The fourth moment cumulant in raw moments. -/
theorem measureMomentCumulant_four (μ : Measure ℝ) :
    measureMomentCumulant μ 4 =
      moment id 4 μ - 4 * moment id 3 μ * moment id 1 μ - 3 * moment id 2 μ ^ 2 +
        12 * moment id 2 μ * moment id 1 μ ^ 2 - 6 * moment id 1 μ ^ 4 := by
  rw [measureMomentCumulant_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num; rw [measureMomentCumulant_two, measureMomentCumulant_three]; ring

/-- When `0` lies in the interior of `integrableExpSet id μ` on a probability measure `μ`, the
moment-defined cumulants agree with the classical MGF-defined cumulants `cumulant id n μ` for
every order `n`. -/
theorem measureMomentCumulant_eq_cumulant {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : 0 ∈ interior (integrableExpSet id μ)) (n : ℕ) :
    measureMomentCumulant μ n = cumulant id n μ := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ n =>
      have hrec := moment_succ_eq_sum_moment_mul_cumulant hμ n
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, tsub_self, one_mul,
        show moment id 0 μ = 1 by simp [moment_def], one_mul] at hrec
      have hsum : ∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * moment id (n - k) μ * cumulant id (k + 1) μ =
          ∑ k ∈ Finset.range n,
            (n.choose k : ℝ) * moment id (n - k) μ * measureMomentCumulant μ (k + 1) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [ih (k + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hk))]
      rw [measureMomentCumulant_succ, hrec, hsum]; ring

private lemma exists_ball_re_charFun_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball (0 : ℝ) r, 0 < (charFun μ t).re := by
  have hcont : Continuous (fun t : ℝ ↦ (charFun μ t).re) :=
    Complex.continuous_re.comp continuous_charFun
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (charFun μ t).re :=
    hcont.continuousAt.eventually (lt_mem_nhds (by simp : 0 < (charFun μ 0).re))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨r, hr, fun t ht ↦ hball ht⟩

private lemma exists_ball_contDiffOn_clog_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ) :
    ∃ r : ℝ, 0 < r ∧ (∀ t ∈ Metric.ball (0 : ℝ) r, 0 < (charFun μ t).re) ∧
      ContDiffOn ℝ s (fun t ↦ Complex.log (charFun μ t)) (Metric.ball (0 : ℝ) r) := by
  obtain ⟨r, hr, hpos⟩ := exists_ball_re_charFun_pos (μ := μ)
  have hφ : ContDiff ℝ s (charFun μ) := contDiff_charFun_of_integrable_abs_pow hint
  refine ⟨r, hr, hpos, fun t ht ↦ ?_⟩
  have hslit : charFun μ t ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl (hpos t ht))
  have hlog : ContDiffAt ℝ s Complex.log (charFun μ t) :=
    (analyticAt_clog hslit).contDiffAt.restrict_scalars ℝ
  exact (hlog.comp t hφ.contDiffAt).contDiffWithinAt

/-- When `μ` is a probability measure with `|·|^s ∈ L¹(μ)`, the principal log-characteristic
function `t ↦ Complex.log (charFun μ t)` is `C^s` at `0`. -/
theorem contDiffAt_clog_charFun_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ) :
    ContDiffAt ℝ s (fun t ↦ Complex.log (charFun μ t)) 0 := by
  obtain ⟨r, hr, _, hcont⟩ := exists_ball_contDiffOn_clog_charFun hint
  exact hcont.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

/-- For `μ` a probability measure with `|·|^s ∈ L¹(μ)` and any `j ≤ s`, the `j`-th iterated
derivative of `t ↦ Complex.log (charFun μ t)` at `0` equals
`I ^ j * (measureMomentCumulant μ j : ℂ)`. -/
theorem iteratedDeriv_clog_charFun_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {s j : ℕ}
    (hjs : j ≤ s) (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ) :
    iteratedDeriv j (fun t ↦ Complex.log (charFun μ t)) 0 =
      Complex.I ^ j * (measureMomentCumulant μ j : ℂ) := by
  obtain ⟨r, hr, hpos, _⟩ := exists_ball_contDiffOn_clog_charFun hint
  have hφ : ContDiff ℝ s (charFun μ) := contDiff_charFun_of_integrable_abs_pow hint
  have hψ_at : ContDiffAt ℝ s (fun t ↦ Complex.log (charFun μ t)) 0 :=
    contDiffAt_clog_charFun_zero hint
  induction j using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ n =>
      have hn1_le : n + 1 ≤ s := hjs
      have hφ_diff : ∀ t ∈ Metric.ball (0 : ℝ) r,
          HasDerivAt (charFun μ) (deriv (charFun μ) t) t := fun t _ ↦
        (hφ.differentiable (by exact_mod_cast (by omega : s ≠ 0)) t).hasDerivAt
      have hev : deriv (charFun μ) =ᶠ[𝓝 0]
          fun t ↦ charFun μ t * deriv (fun u ↦ Complex.log (charFun μ u)) t := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with t ht
        have hslit : charFun μ t ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (.inl (hpos t ht))
        have hlog_deriv :
            HasDerivAt (fun u ↦ Complex.log (charFun μ u))
              (deriv (charFun μ) t / charFun μ t) t :=
          (hφ_diff t ht).clog_real hslit
        rw [hlog_deriv.deriv, mul_div_cancel₀ _ (Complex.slitPlane_ne_zero hslit)]
      have hφ_at : ContDiffAt ℝ n (charFun μ) 0 :=
        (hφ.of_le (by exact_mod_cast (by omega : n ≤ s))).contDiffAt
      have hψ'_at : ContDiffAt ℝ n (deriv (fun u ↦ Complex.log (charFun μ u))) 0 :=
        hψ_at.derivWithin (by exact_mod_cast hn1_le : (n : WithTop ℕ∞) + 1 ≤ s)
      have h1 : iteratedDeriv (n + 1) (charFun μ) 0 =
          iteratedDeriv n (fun t ↦ charFun μ t *
            deriv (fun u ↦ Complex.log (charFun μ u)) t) 0 := by
        rw [iteratedDeriv_succ']; exact hev.iteratedDeriv_eq n
      rw [iteratedDeriv_fun_mul hφ_at hψ'_at, ← Finset.sum_range_reflect] at h1
      simp only [Nat.add_sub_cancel] at h1
      have hLHS : iteratedDeriv (n + 1) (charFun μ) 0 =
          Complex.I ^ (n + 1) * ((moment id (n + 1) μ : ℝ) : ℂ) :=
        iteratedDeriv_charFun_zero_of_integrable_abs_pow hn1_le hint
      have hRHS_eq :
          (∑ k ∈ Finset.range (n + 1),
            ((n.choose (n - k) : ℂ) * iteratedDeriv (n - k) (charFun μ) 0 *
              iteratedDeriv (n - (n - k)) (deriv (fun u ↦ Complex.log (charFun μ u))) 0)) =
            (∑ k ∈ Finset.range n,
              (n.choose k : ℂ) * Complex.I ^ (n + 1) * ((moment id (n - k) μ : ℝ) : ℂ) *
                (measureMomentCumulant μ (k + 1) : ℂ)) +
              iteratedDeriv (n + 1) (fun u ↦ Complex.log (charFun μ u)) 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
        have h0 : iteratedDeriv 0 (charFun μ) 0 = 1 := by simp
        rw [h0, one_mul, ← iteratedDeriv_succ']
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := (Finset.mem_range.mp hk).le
        have hkn_lt : k + 1 < n + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
        rw [Nat.choose_symm hkn, Nat.sub_sub_self hkn, ← iteratedDeriv_succ',
          iteratedDeriv_charFun_zero_of_integrable_abs_pow (by omega) hint,
          ih (k + 1) hkn_lt (by omega)]
        have hpow : Complex.I ^ (n - k) * Complex.I ^ (k + 1) = Complex.I ^ (n + 1) := by
          rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
        have hm_eq : (∫ x : ℝ, x ^ (n - k) ∂μ) = moment id (n - k) μ := by simp [moment_def]
        rw [hm_eq, show (n.choose k : ℂ) * (Complex.I ^ (n - k) * ((moment id (n - k) μ : ℝ) : ℂ)) *
            (Complex.I ^ (k + 1) * (measureMomentCumulant μ (k + 1) : ℂ)) =
            (n.choose k : ℂ) * (Complex.I ^ (n - k) * Complex.I ^ (k + 1)) *
              ((moment id (n - k) μ : ℝ) : ℂ) * (measureMomentCumulant μ (k + 1) : ℂ) by ring, hpow]
      rw [hLHS, hRHS_eq] at h1
      have hsub : iteratedDeriv (n + 1) (fun u ↦ Complex.log (charFun μ u)) 0 =
          Complex.I ^ (n + 1) * ((moment id (n + 1) μ : ℝ) : ℂ) -
            ∑ k ∈ Finset.range n,
              (n.choose k : ℂ) * Complex.I ^ (n + 1) * ((moment id (n - k) μ : ℝ) : ℂ) *
                (measureMomentCumulant μ (k + 1) : ℂ) := eq_sub_of_add_eq' h1.symm
      rw [hsub, measureMomentCumulant_succ]
      push_cast; rw [mul_sub, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- **`C^s` log-characteristic Taylor expansion**: for a probability measure `μ` with
`x ↦ |x| ^ s` integrable, `Complex.log (charFun μ t)` admits the order-`s` Taylor expansion
`∑ j ∈ Finset.Icc 1 s, (measureMomentCumulant μ j / j!) * (I * t) ^ j + o(t ^ s)` as `t → 0`. -/
theorem clog_charFun_sub_sum_isLittleO {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ) :
    (fun t : ℝ ↦ Complex.log (charFun μ t) -
      ∑ j ∈ Finset.Icc 1 s,
        ((measureMomentCumulant μ j / (j.factorial : ℝ) : ℝ) : ℂ) *
          (Complex.I * (t : ℂ)) ^ j) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ s) := by
  obtain ⟨r, hr, _, hcont⟩ := exists_ball_contDiffOn_clog_charFun hint
  have hmem : Metric.ball (0 : ℝ) r ∈ 𝓝 (0 : ℝ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  have htay := taylor_isLittleO (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr) hcont
  rw [nhdsWithin_eq_nhds.mpr hmem] at htay
  have hpoly : ∀ t : ℝ,
      taylorWithinEval (fun u ↦ Complex.log (charFun μ u)) s (Metric.ball 0 r) 0 t =
        ∑ j ∈ Finset.Icc 1 s,
          ((measureMomentCumulant μ j / (j.factorial : ℝ) : ℝ) : ℂ) *
            (Complex.I * (t : ℂ)) ^ j := by
    intro t
    rw [taylor_within_apply, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos s),
      show Finset.Ico 1 s.succ = Finset.Icc 1 s from Finset.Ico_succ_right_eq_Icc 1 s]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, pow_zero, mul_one,
      iteratedDerivWithin_zero, charFun_zero, probReal_univ, Complex.ofReal_one, Complex.log_one,
      smul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjs : j ≤ s := (Finset.mem_Icc.mp hj).2
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr),
      iteratedDeriv_clog_charFun_zero hjs hint, Complex.real_smul]
    push_cast; rw [mul_pow]; ring
  simpa only [hpoly, sub_zero] using htay

/-! ### 4. Concrete `[Nontrivial]` Rademacher Witness -/

/-- The symmetric Rademacher measure `rademacherMeasure` is a lattice law with shift `-1` and
maximal span `2`. -/
theorem isMaximalLatticeSpan_rademacherMeasure :
    IsMaximalLatticeSpan TauCeti.Probability.rademacherMeasure (-1) 2 := by
  have hlat : IsLatticeLaw TauCeti.Probability.rademacherMeasure (-1) 2 := by
    refine ⟨by norm_num, ?_⟩
    rw [TauCeti.Probability.rademacherMeasure_eq]
    have hm1 : (-1 : ℝ) ∈ Set.range fun k : ℤ ↦ (-1 : ℝ) + (k : ℝ) * 2 := ⟨0, by norm_num⟩
    have hp1 : (1 : ℝ) ∈ Set.range fun k : ℤ ↦ (-1 : ℝ) + (k : ℝ) * 2 := ⟨1, by norm_num⟩
    simp [hm1, hp1]
  refine isMaximalLatticeSpan_of_support_consecutive hlat (k₀ := 0) ?_ ?_
  · simp
  · norm_num

/-- Concrete `[Nontrivial]` witness on `TauCeti.Probability.rademacherMeasure`: maximal lattice
span `2` at shift `-1`, strict sub-unit characteristic bound on `(0, π)`, and orders `1`–`4` of
`measureMomentCumulant` matching `(0, 1, 0, -2)`. -/
theorem rademacherMeasure_lattice_witness :
    Nontrivial ℝ ∧
      IsMaximalLatticeSpan TauCeti.Probability.rademacherMeasure (-1) 2 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) Real.pi,
        ‖charFun TauCeti.Probability.rademacherMeasure t‖ < 1) ∧
      measureMomentCumulant TauCeti.Probability.rademacherMeasure 1 = 0 ∧
      measureMomentCumulant TauCeti.Probability.rademacherMeasure 2 = 1 ∧
      measureMomentCumulant TauCeti.Probability.rademacherMeasure 3 = 0 ∧
      measureMomentCumulant TauCeti.Probability.rademacherMeasure 4 = -2 := by
  have hmax := isMaximalLatticeSpan_rademacherMeasure
  have hm1 : moment id 1 TauCeti.Probability.rademacherMeasure = 0 := by simp [moment_def]
  have hm2 : moment id 2 TauCeti.Probability.rademacherMeasure = 1 := by simp [moment_def]
  have hm3 : moment id 3 TauCeti.Probability.rademacherMeasure = 0 := by
    rw [moment_def]
    exact (TauCeti.Probability.integral_pow_rademacherMeasure 3).trans (ite_eq_right (by decide))
  have hm4 : moment id 4 TauCeti.Probability.rademacherMeasure = 1 := by
    rw [moment_def]
    exact (TauCeti.Probability.integral_pow_rademacherMeasure 4).trans (ite_eq_left (by decide))
  refine ⟨inferInstance, hmax, fun t ht ↦ ?_, ?_, ?_, ?_, ?_⟩
  · refine hmax.norm_charFun_lt_one ht.1.ne' ?_
    rw [abs_of_pos ht.1]; linarith [ht.2]
  · simp [hm1]
  · rw [measureMomentCumulant_two, hm1, hm2]; norm_num
  · rw [measureMomentCumulant_three, hm1, hm2, hm3]; norm_num
  · rw [measureMomentCumulant_four, hm1, hm2, hm3, hm4]; norm_num

end ProbabilityTheory
