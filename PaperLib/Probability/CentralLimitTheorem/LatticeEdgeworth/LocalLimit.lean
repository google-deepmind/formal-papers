module

public import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Cumulants
public import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Edgeworth
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.FourierApproximation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Quantitative Lattice Edgeworth Local Central Limit Theorem

This module proves the Bhattacharya–Ranga Rao quantitative lattice local central limit theorem
(Theorem 22.1) with `(1 + |x_{n,k}| ^ s)` polynomial spatial weights and `o(n ^ (-(s - 1) / 2))`
remainder for standardized independent identically distributed lattice random variables possessing
`s ≥ 2` absolute moments.

## Main declarations

* `ProbabilityTheory.bddAbove_range_latticeEdgeworth_discrepancy`: uniform spatial boundedness of
  `(1 + |x| ^ s) * |ν.real {x} - δ * edgeworthDensity γ s n x|` over `x = a' + k * δ` (`k : ℤ`)
  for any finite lattice law `ν` with `C^s` characteristic function.
* `ProbabilityTheory.latticeEdgeworth_localCLT_of_charFun_eq_pow`: core Fourier-analytic theorem
  for any sequence of lattice probability laws matching `(charFun μ (u / √n)) ^ n`.
* `ProbabilityTheory.latticeEdgeworth_localCLT`: quantitative lattice Edgeworth local CLT for
  i.i.d. random variables `X : ℕ → Ω → ℝ` with standardized maximal-span lattice law `μ`.
* `ProbabilityTheory.latticeEdgeworth_localCLT_pi`: product-measure specialization on
  `Measure.pi (fun _ : Fin n ↦ μ)`.
* `ProbabilityTheory.latticeEdgeworth_localCLT_forall_eventually`: `∀ η > 0, ∃ N, ∀ n ≥ N, ∀ k`
  quantitative form of the `o(n ^ (-(s - 1) / 2))` remainder.
* `ProbabilityTheory.rademacherMeasure_edgeworth_localCLT_witness`: concrete `[Nontrivial]`
  order-`3` Edgeworth local CLT witness on `TauCeti.Probability.rademacherMeasure`.

## References

* Zhen Fu, Jiange Li, *Central limit theorem in Rényi divergence for lattice random variables*,
  arXiv:2608.16144 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Nat Topology

namespace ProbabilityTheory

/-! ### 1. Integration by Parts and Uniform Pointwise Fourier Discrepancy -/

private lemma lattice_ibp_of_contDiff {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a' δ : ℝ} (hν : IsLatticeLaw ν a' δ) {m : ℕ}
    (hcont : ContDiff ℝ m (charFun ν)) (k : ℤ) :
    (Complex.I * ((a' + (k : ℝ) * δ : ℝ) : ℂ)) ^ m * (ν.real {a' + (k : ℝ) * δ} : ℂ) =
      (δ / (2 * Real.pi) : ℂ) *
        ∫ u in Set.Icc (-Real.pi / δ) (Real.pi / δ),
          Complex.exp (-Complex.I * (u : ℂ) * ((a' + (k : ℝ) * δ : ℝ) : ℂ)) *
            iteratedDeriv m (charFun ν) u := by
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
          HasDerivAt E ((-Complex.I * x₀) * E u) u := fun u _ ↦ by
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
  have hle : -Real.pi / δ ≤ Real.pi / δ :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hν.pos_span.le
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  exact hrec m le_rfl

private lemma lattice_edgeworth_pow_mul_diff_le
    {ν : Measure ℝ} [IsFiniteMeasure ν] {a' δ : ℝ} (hν : IsLatticeLaw ν a' δ)
    (γ : ℕ → ℝ) (s n : ℕ) {m : ℕ} (hcont : ContDiff ℝ m (charFun ν)) (k : ℤ) :
    let x : ℝ := a' + (k : ℝ) * δ
    let I : Set ℝ := Set.Icc (-Real.pi / δ) (Real.pi / δ)
    |x| ^ m * |ν.real {x} - δ * edgeworthDensity γ s n x| ≤
      (δ / (2 * Real.pi)) *
        ((∫ u in I, ‖iteratedDeriv m (charFun ν) u -
            iteratedDeriv m (edgeworthCharFun γ s n) u‖) +
          ∫ u in Iᶜ, ‖iteratedDeriv m (edgeworthCharFun γ s n) u‖) := by
  intro x I
  let E : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ))
  have hE_norm : ∀ u : ℝ, ‖E u‖ = 1 := fun u ↦ by
    have heq : -Complex.I * (u : ℂ) * (x : ℂ) = ((-(u * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [E]
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hf_int_I : IntegrableOn (fun u : ℝ ↦ E u * iteratedDeriv m (charFun ν) u) I := by
    have hc : Continuous (fun u : ℝ ↦ E u * iteratedDeriv m (charFun ν) u) :=
      (by fun_prop : Continuous E).mul (hcont.continuous_iteratedDeriv m le_rfl)
    exact hc.continuousOn.integrableOn_Icc
  have hg_cd : ContDiff ℝ m (edgeworthCharFun γ s n) :=
    (contDiff_edgeworthCharFun γ s n).of_le le_top
  have hg_int_all : Integrable (fun u : ℝ ↦ E u * iteratedDeriv m (edgeworthCharFun γ s n) u) := by
    refine (integrable_iteratedDeriv_edgeworthCharFun γ s n m).norm.mono'
      (((by fun_prop : Continuous E).mul
        (hg_cd.continuous_iteratedDeriv m le_rfl)).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, hE_norm u, one_mul]
  have hg_int_I :
      IntegrableOn (fun u : ℝ ↦ E u * iteratedDeriv m (edgeworthCharFun γ s n) u) I :=
    hg_int_all.integrableOn
  have hid₁ : (Complex.I * (x : ℂ)) ^ m * (ν.real {x} : ℂ) =
      (δ / (2 * Real.pi) : ℂ) * ∫ u in I, E u * iteratedDeriv m (charFun ν) u :=
    lattice_ibp_of_contDiff hν hcont k
  have hid₂ : (Complex.I * (x : ℂ)) ^ m * ((δ : ℂ) * (edgeworthDensity γ s n x : ℂ)) =
      (δ / (2 * Real.pi) : ℂ) *
        ((∫ u in I, E u * iteratedDeriv m (edgeworthCharFun γ s n) u) +
          ∫ u in Iᶜ, E u * iteratedDeriv m (edgeworthCharFun γ s n) u) := by
    have hedge := integral_iteratedDeriv_edgeworthCharFun γ s n m x
    have hsplit := MeasureTheory.integral_add_compl (s := I) measurableSet_Icc hg_int_all
    have hsplit' : ∫ u : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) *
          iteratedDeriv m (edgeworthCharFun γ s n) u =
        (∫ u in I, E u * iteratedDeriv m (edgeworthCharFun γ s n) u) +
          ∫ u in Iᶜ, E u * iteratedDeriv m (edgeworthCharFun γ s n) u := hsplit.symm
    calc (Complex.I * (x : ℂ)) ^ m * ((δ : ℂ) * (edgeworthDensity γ s n x : ℂ))
        = (δ : ℂ) * ((Complex.I * (x : ℂ)) ^ m * (edgeworthDensity γ s n x : ℂ)) := by ring
      _ = (δ : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ *
            ∫ u : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) *
              iteratedDeriv m (edgeworthCharFun γ s n) u) := by rw [hedge]
      _ = (δ / (2 * Real.pi) : ℂ) *
            ((∫ u in I, E u * iteratedDeriv m (edgeworthCharFun γ s n) u) +
              ∫ u in Iᶜ, E u * iteratedDeriv m (edgeworthCharFun γ s n) u) := by
          rw [hsplit', ← mul_assoc]; ring
  have hdiff_id : (Complex.I * (x : ℂ)) ^ m *
        ((ν.real {x} : ℂ) - (δ : ℂ) * (edgeworthDensity γ s n x : ℂ)) =
      (δ / (2 * Real.pi) : ℂ) *
        ((∫ u in I, E u * (iteratedDeriv m (charFun ν) u -
            iteratedDeriv m (edgeworthCharFun γ s n) u)) -
          ∫ u in Iᶜ, E u * iteratedDeriv m (edgeworthCharFun γ s n) u) := by
    have hsub_int :
        (∫ u in I, E u * iteratedDeriv m (charFun ν) u) -
          ∫ u in I, E u * iteratedDeriv m (edgeworthCharFun γ s n) u =
          ∫ u in I, E u * (iteratedDeriv m (charFun ν) u -
            iteratedDeriv m (edgeworthCharFun γ s n) u) := by
      rw [← integral_sub hf_int_I hg_int_I]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
      ring
    calc (Complex.I * (x : ℂ)) ^ m *
          ((ν.real {x} : ℂ) - (δ : ℂ) * (edgeworthDensity γ s n x : ℂ))
        = (Complex.I * (x : ℂ)) ^ m * (ν.real {x} : ℂ) -
            (Complex.I * (x : ℂ)) ^ m * ((δ : ℂ) * (edgeworthDensity γ s n x : ℂ)) := by ring
      _ = (δ / (2 * Real.pi) : ℂ) *
            (((∫ u in I, E u * iteratedDeriv m (charFun ν) u) -
                ∫ u in I, E u * iteratedDeriv m (edgeworthCharFun γ s n) u) -
              ∫ u in Iᶜ, E u * iteratedDeriv m (edgeworthCharFun γ s n) u) := by
          rw [hid₁, hid₂]; ring
      _ = _ := by rw [hsub_int]
  have hnorm_lhs :
      ‖(Complex.I * (x : ℂ)) ^ m *
          ((ν.real {x} : ℂ) - (δ : ℂ) * (edgeworthDensity γ s n x : ℂ))‖ =
        |x| ^ m * |ν.real {x} - δ * edgeworthDensity γ s n x| := by
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    rw [show (ν.real {x} : ℂ) - (δ : ℂ) * (edgeworthDensity γ s n x : ℂ) =
      ((ν.real {x} - δ * edgeworthDensity γ s n x : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  have hpref : ‖(δ / (2 * Real.pi : ℝ) : ℂ)‖ = δ / (2 * Real.pi) := by
    rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hν.pos_span.le (by positivity))]
  have h1 : ‖∫ u in I, E u * (iteratedDeriv m (charFun ν) u -
        iteratedDeriv m (edgeworthCharFun γ s n) u)‖ ≤
      ∫ u in I, ‖iteratedDeriv m (charFun ν) u - iteratedDeriv m (edgeworthCharFun γ s n) u‖ := by
    calc ‖∫ u in I, E u * (iteratedDeriv m (charFun ν) u -
            iteratedDeriv m (edgeworthCharFun γ s n) u)‖
        ≤ ∫ u in I, ‖E u * (iteratedDeriv m (charFun ν) u -
            iteratedDeriv m (edgeworthCharFun γ s n) u)‖ := norm_integral_le_integral_norm _
      _ = ∫ u in I, ‖iteratedDeriv m (charFun ν) u -
            iteratedDeriv m (edgeworthCharFun γ s n) u‖ :=
          setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by rw [norm_mul, hE_norm u, one_mul]
  have h2 : ‖∫ u in Iᶜ, E u * iteratedDeriv m (edgeworthCharFun γ s n) u‖ ≤
      ∫ u in Iᶜ, ‖iteratedDeriv m (edgeworthCharFun γ s n) u‖ := by
    calc ‖∫ u in Iᶜ, E u * iteratedDeriv m (edgeworthCharFun γ s n) u‖
        ≤ ∫ u in Iᶜ, ‖E u * iteratedDeriv m (edgeworthCharFun γ s n) u‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ u in Iᶜ, ‖iteratedDeriv m (edgeworthCharFun γ s n) u‖ :=
          setIntegral_congr_fun measurableSet_Icc.compl fun u _ ↦ by
            rw [norm_mul, hE_norm u, one_mul]
  calc |x| ^ m * |ν.real {x} - δ * edgeworthDensity γ s n x|
      = ‖(δ / (2 * Real.pi) : ℂ) *
          ((∫ u in I, E u * (iteratedDeriv m (charFun ν) u -
              iteratedDeriv m (edgeworthCharFun γ s n) u)) -
            ∫ u in Iᶜ, E u * iteratedDeriv m (edgeworthCharFun γ s n) u)‖ := by
        rw [← hnorm_lhs, hdiff_id]
    _ = (δ / (2 * Real.pi)) *
          ‖(∫ u in I, E u * (iteratedDeriv m (charFun ν) u -
              iteratedDeriv m (edgeworthCharFun γ s n) u)) -
            ∫ u in Iᶜ, E u * iteratedDeriv m (edgeworthCharFun γ s n) u‖ := by
        rw [norm_mul, ← hpref]; push_cast; rfl
    _ ≤ (δ / (2 * Real.pi)) *
          (‖∫ u in I, E u * (iteratedDeriv m (charFun ν) u -
              iteratedDeriv m (edgeworthCharFun γ s n) u)‖ +
            ‖∫ u in Iᶜ, E u * iteratedDeriv m (edgeworthCharFun γ s n) u‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _)
          (div_nonneg hν.pos_span.le (by positivity))
    _ ≤ (δ / (2 * Real.pi)) *
          ((∫ u in I, ‖iteratedDeriv m (charFun ν) u -
              iteratedDeriv m (edgeworthCharFun γ s n) u‖) +
            ∫ u in Iᶜ, ‖iteratedDeriv m (edgeworthCharFun γ s n) u‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2)
          (div_nonneg hν.pos_span.le (by positivity))

private lemma lattice_edgeworth_weighted_diff_le
    {ν : Measure ℝ} [IsFiniteMeasure ν] {a' δ : ℝ} (hν : IsLatticeLaw ν a' δ)
    (γ : ℕ → ℝ) (s n : ℕ) (hcont : ContDiff ℝ s (charFun ν)) (k : ℤ) :
    let x : ℝ := a' + (k : ℝ) * δ
    let I : Set ℝ := Set.Icc (-Real.pi / δ) (Real.pi / δ)
    (1 + |x| ^ s) * |ν.real {x} - δ * edgeworthDensity γ s n x| ≤
      (δ / (2 * Real.pi)) *
        (((∫ u in I, ‖iteratedDeriv 0 (charFun ν) u -
            iteratedDeriv 0 (edgeworthCharFun γ s n) u‖) +
          ∫ u in Iᶜ, ‖iteratedDeriv 0 (edgeworthCharFun γ s n) u‖) +
         ((∫ u in I, ‖iteratedDeriv s (charFun ν) u -
            iteratedDeriv s (edgeworthCharFun γ s n) u‖) +
          ∫ u in Iᶜ, ‖iteratedDeriv s (edgeworthCharFun γ s n) u‖)) := by
  intro x I
  have h0 := lattice_edgeworth_pow_mul_diff_le hν γ s n (m := 0) (hcont.of_le (by simp)) k
  have hs := lattice_edgeworth_pow_mul_diff_le hν γ s n hcont k
  dsimp only at h0 hs
  rw [pow_zero, one_mul] at h0
  calc (1 + |x| ^ s) * |ν.real {x} - δ * edgeworthDensity γ s n x|
      = |ν.real {x} - δ * edgeworthDensity γ s n x| +
          |x| ^ s * |ν.real {x} - δ * edgeworthDensity γ s n x| := by ring
    _ ≤ (δ / (2 * Real.pi)) *
          ((∫ u in I, ‖iteratedDeriv 0 (charFun ν) u -
              iteratedDeriv 0 (edgeworthCharFun γ s n) u‖) +
            ∫ u in Iᶜ, ‖iteratedDeriv 0 (edgeworthCharFun γ s n) u‖) +
          (δ / (2 * Real.pi)) *
          ((∫ u in I, ‖iteratedDeriv s (charFun ν) u -
              iteratedDeriv s (edgeworthCharFun γ s n) u‖) +
            ∫ u in Iᶜ, ‖iteratedDeriv s (edgeworthCharFun γ s n) u‖) := add_le_add h0 hs
    _ = _ := by ring

/-- Uniform spatial boundedness of `(1 + |x| ^ s) * |ν.real {x} - δ * edgeworthDensity γ s n x|`
over `x = a' + k * δ` (`k : ℤ`) for any finite lattice law `ν` with `C^s` characteristic function.
-/
theorem bddAbove_range_latticeEdgeworth_discrepancy
    {ν : Measure ℝ} [IsFiniteMeasure ν] {a' δ : ℝ} (hν : IsLatticeLaw ν a' δ)
    (γ : ℕ → ℝ) {s n : ℕ} (hcont : ContDiff ℝ s (charFun ν)) :
    BddAbove (Set.range fun k : ℤ ↦
      let x : ℝ := a' + (k : ℝ) * δ
      (1 + |x| ^ s) * |ν.real {x} - δ * edgeworthDensity γ s n x|) := by
  let I : Set ℝ := Set.Icc (-Real.pi / δ) (Real.pi / δ)
  refine ⟨(δ / (2 * Real.pi)) *
    (((∫ u in I, ‖iteratedDeriv 0 (charFun ν) u -
        iteratedDeriv 0 (edgeworthCharFun γ s n) u‖) +
      ∫ u in Iᶜ, ‖iteratedDeriv 0 (edgeworthCharFun γ s n) u‖) +
     ((∫ u in I, ‖iteratedDeriv s (charFun ν) u -
        iteratedDeriv s (edgeworthCharFun γ s n) u‖) +
      ∫ u in Iᶜ, ‖iteratedDeriv s (edgeworthCharFun γ s n) u‖)), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact lattice_edgeworth_weighted_diff_le hν γ s n hcont k

/-! ### 2. Quantitative Lattice Edgeworth Local Central Limit Theorem -/

/-- **Bhattacharya–Ranga Rao lattice Edgeworth local CLT** (characteristic-power formulation): for
any sequence of finite lattice laws `ν n` on `(n * a + ℤ * h) / √n` matching
`(charFun μ (u / √n)) ^ n`, the `(1 + |x_{n,k}| ^ s)` weighted density discrepancy is
`o(n ^ (-(s - 1) / 2))` uniformly in `k : ℤ`. -/
theorem latticeEdgeworth_localCLT_of_charFun_eq_pow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h) {s : ℕ} (hs : 2 ≤ s)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (ν : ℕ → Measure ℝ) (hfin : ∀ n : ℕ, 1 ≤ n → IsFiniteMeasure (ν n))
    (hlat : ∀ n : ℕ, 1 ≤ n →
      IsLatticeLaw (ν n) ((n : ℝ) * a / Real.sqrt n) (h / Real.sqrt n))
    (hchar : ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, charFun (ν n) u = (charFun μ (u / Real.sqrt n)) ^ n) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 1) / 2) *
        ⨆ k : ℤ,
          let x : ℝ := ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n
          (1 + |x| ^ s) *
            |(ν n).real {x} - (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n x|)
      atTop (𝓝 0) := by
  let D : ℕ → ℕ → ℝ := fun m n ↦
    (∫ u in Set.Icc (-(Real.pi * Real.sqrt n / h)) (Real.pi * Real.sqrt n / h),
      ‖iteratedDeriv m (fun y : ℝ ↦ (charFun μ (y / Real.sqrt n)) ^ n) u -
        iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖) +
    ∫ u in (Set.Icc (-(Real.pi * Real.sqrt n / h)) (Real.pi * Real.sqrt n / h))ᶜ,
      ‖iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖
  have hlim0 := tendsto_lattice_edgeworth_fourier_l1 hmax hs (Nat.zero_le s) hint hmean hvar
  have hlims := tendsto_lattice_edgeworth_fourier_l1 hmax hs le_rfl hint hmean hvar
  have hlim_sum : Tendsto (fun n : ℕ ↦ (h / (2 * Real.pi)) *
      ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * D 0 n + (n : ℝ) ^ (((s : ℝ) - 2) / 2) * D s n))
      atTop (𝓝 0) := by
    simpa [D] using ((hlim0.add hlims).const_mul (h / (2 * Real.pi)))
  have hφ : ContDiff ℝ s (charFun μ) := contDiff_charFun_of_integrable_abs_pow hint
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have : IsFiniteMeasure (ν n) := hfin n hn
    have hcont_ν : ContDiff ℝ s (charFun (ν n)) := by
      rw [funext (hchar n hn)]
      exact (hφ.comp (contDiff_id.div_const _)).pow n
    have hbdd := bddAbove_range_latticeEdgeworth_discrepancy (hlat n hn) (measureMomentCumulant μ)
      (n := n) hcont_ν
    have hbdd' : BddAbove (Set.range fun k : ℤ ↦
        let x : ℝ := ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n
        (1 + |x| ^ s) *
          |(ν n).real {x} -
            (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n x|) := by
      simpa only [add_div, mul_div_assoc] using hbdd
    have hsup_nn : 0 ≤ ⨆ k : ℤ,
        let x : ℝ := ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n
        (1 + |x| ^ s) *
          |(ν n).real {x} - (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n x| :=
      le_ciSup_of_le hbdd' 0 (mul_nonneg (by positivity) (abs_nonneg _))
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hsup_nn
  · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have : IsFiniteMeasure (ν n) := hfin n hn
    have hcont_ν : ContDiff ℝ s (charFun (ν n)) := by
      rw [funext (hchar n hn)]
      exact (hφ.comp (contDiff_id.div_const _)).pow n
    have hh_pos : 0 < h := hmax.isLatticeLaw.pos_span
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hI_eq : Set.Icc (-Real.pi / (h / Real.sqrt n)) (Real.pi / (h / Real.sqrt n)) =
        Set.Icc (-(Real.pi * Real.sqrt n / h)) (Real.pi * Real.sqrt n / h) := by
      congr 1 <;> field_simp [hh_pos.ne', hn_pos.ne']
    have hsup_le : (⨆ k : ℤ,
          let x : ℝ := ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n
          (1 + |x| ^ s) *
            |(ν n).real {x} -
              (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n x|) ≤
        (h / Real.sqrt n / (2 * Real.pi)) * (D 0 n + D s n) := by
      refine ciSup_le fun k ↦ ?_
      have hbd :=
        lattice_edgeworth_weighted_diff_le (hlat n hn) (measureMomentCumulant μ) s n hcont_ν k
      have hxk : (n : ℝ) * a / Real.sqrt n + (k : ℝ) * (h / Real.sqrt n) =
          ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n := by ring
      rw [hxk, hI_eq, funext (hchar n hn)] at hbd
      exact hbd
    have hpow_comb : (n : ℝ) ^ (((s : ℝ) - 1) / 2) * (h / Real.sqrt n / (2 * Real.pi)) =
        (h / (2 * Real.pi)) * (n : ℝ) ^ (((s : ℝ) - 2) / 2) := by
      have h1 : (n : ℝ) ^ (((s : ℝ) - 1) / 2) * (Real.sqrt n)⁻¹ =
          (n : ℝ) ^ (((s : ℝ) - 2) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg n),
          ← Real.rpow_add (Nat.cast_pos.mpr hn)]
        congr 1; ring
      calc (n : ℝ) ^ (((s : ℝ) - 1) / 2) * (h / Real.sqrt n / (2 * Real.pi))
          = (h / (2 * Real.pi)) * ((n : ℝ) ^ (((s : ℝ) - 1) / 2) * (Real.sqrt n)⁻¹) := by ring
        _ = (h / (2 * Real.pi)) * (n : ℝ) ^ (((s : ℝ) - 2) / 2) := by rw [h1]
    calc (n : ℝ) ^ (((s : ℝ) - 1) / 2) *
          (⨆ k : ℤ,
            let x : ℝ := ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n
            (1 + |x| ^ s) *
              |(ν n).real {x} -
                (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n x|)
        ≤ (n : ℝ) ^ (((s : ℝ) - 1) / 2) *
            ((h / Real.sqrt n / (2 * Real.pi)) * (D 0 n + D s n)) :=
          mul_le_mul_of_nonneg_left hsup_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ((n : ℝ) ^ (((s : ℝ) - 1) / 2) * (h / Real.sqrt n / (2 * Real.pi))) *
            (D 0 n + D s n) := by ring
      _ = (h / (2 * Real.pi)) *
            ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * D 0 n + (n : ℝ) ^ (((s : ℝ) - 2) / 2) * D s n) := by
          rw [hpow_comb]; ring

private lemma aemeasurable_sum_range_div_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n) P :=
  (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _

private lemma map_sum_range_div_sqrt_real_singleton {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) (x : ℝ) :
    (P.map (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n)).real {x} =
      P.real {ω | (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n = x} := by
  simp only [Measure.real_def]
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_sum_range_div_sqrt hX n)
    (measurableSet_singleton x)]
  rfl

private lemma charFun_map_sum_fin_div_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (u : ℝ) :
    charFun (P.map (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n)) u =
      (charFun μ (u / Real.sqrt n)) ^ n := by
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, X i ω
  have hS : AEMeasurable S P := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX i
  have hSn : AEMeasurable (fun ω ↦ S ω / Real.sqrt n) P := hS.div_const _
  have hc : Continuous fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) := by fun_prop
  have hc' :
      Continuous fun x : ℝ ↦ Complex.exp (((u / Real.sqrt n : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    fun_prop
  rw [charFun_apply_real, integral_map hSn hc.aestronglyMeasurable,
    ← h_indep.charFun_map_sum_fin_eq_pow hX h_law, charFun_apply_real,
    integral_map hS hc'.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [S]
  congr 1; push_cast; ring

private lemma isLatticeLaw_map_sum_fin_div_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h) :
    IsLatticeLaw (P.map (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n))
      ((n : ℝ) * a / Real.sqrt n) (h / Real.sqrt n) := by
  have hres := IsLatticeLaw.map_inv_sqrt_mul_sum_fin_sub hn hX (fun i ↦ by rw [h_law i]; exact hlat)
    0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfun : (fun ω ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((∑ i : Fin n, X i ω) - (n : ℝ) * 0)) =
      fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n := by
    ext ω; rw [mul_zero, sub_zero, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_inv_mul]
  have ha' : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * a - (n : ℝ) * 0) =
      (n : ℝ) * a / Real.sqrt n := by
    rw [mul_zero, sub_zero, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_inv_mul]
  have hh' : (n : ℝ) ^ (-(1 / 2 : ℝ)) * h = h / Real.sqrt n := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_inv_mul]
  simpa only [hfun, ha', hh'] using hres

/-- **Bhattacharya–Ranga Rao quantitative lattice Edgeworth local central limit theorem**: for an
i.i.d. sequence `X : ℕ → Ω → ℝ` with standardized maximal-span lattice law `μ` and finite `s`-th
absolute moment (`s ≥ 2`),
`n ^ ((s - 1) / 2) * ⨆ k : ℤ, (1 + |x_{n,k}| ^ s) * |P(S_n = x_{n,k}) - (h/√n) q_{s,n}(x_{n,k})|`
converges to `0`. -/
theorem latticeEdgeworth_localCLT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h) {s : ℕ} (hs : 2 ≤ s)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 1) / 2) *
        ⨆ k : ℤ,
          let x : ℝ := ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n
          (1 + |x| ^ s) *
            |P.real {ω | (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n = x} -
              (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n x|)
      atTop (𝓝 0) := by
  let ν : ℕ → Measure ℝ := fun n ↦ P.map (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n)
  have hcore := latticeEdgeworth_localCLT_of_charFun_eq_pow hmax hs hint hmean hvar ν
    (fun n _ ↦ inferInstance)
    (fun n hn ↦ by
      have hrew : (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n) =
          fun ω ↦ (∑ i : Fin n, X (i : ℕ) ω) / Real.sqrt n := by
        ext ω; congr 1; exact (Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) n).symm
      have hlat0 := isLatticeLaw_map_sum_fin_div_sqrt hn (fun i : Fin n ↦ hX i)
        (fun i : Fin n ↦ h_law i) hmax.isLatticeLaw
      simpa only [ν, hrew] using hlat0)
    (fun n _ u ↦ by
      have hrew : (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n) =
          fun ω ↦ (∑ i : Fin n, X (i : ℕ) ω) / Real.sqrt n := by
        ext ω; congr 1; exact (Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) n).symm
      have hc0 := charFun_map_sum_fin_div_sqrt (n := n) (h_indep.precomp Fin.val_injective)
        (fun i : Fin n ↦ hX i) (fun i : Fin n ↦ h_law i) u
      simpa only [ν, hrew] using hc0)
  refine hcore.congr fun n ↦ ?_
  congr 2; ext k; dsimp only
  rw [map_sum_range_div_sqrt_real_singleton hX n]

/-- Product-measure specialization of `ProbabilityTheory.latticeEdgeworth_localCLT` on
`Measure.pi (fun _ : Fin n ↦ μ)`. -/
theorem latticeEdgeworth_localCLT_pi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h) {s : ℕ} (hs : 2 ≤ s)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 1) / 2) *
        ⨆ k : ℤ,
          let x : ℝ := ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n
          (1 + |x| ^ s) *
            |(Measure.pi fun _ : Fin n ↦ μ).real
                {ω | (∑ i : Fin n, ω i) / Real.sqrt n = x} -
              (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n x|)
      atTop (𝓝 0) := by
  let P : ∀ n : ℕ, Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ μ
  let ν : ℕ → Measure ℝ := fun n ↦ (P n).map (fun ω ↦ (∑ i : Fin n, ω i) / Real.sqrt n)
  have hS : ∀ n : ℕ, Measurable (fun ω : Fin n → ℝ ↦ (∑ i : Fin n, ω i) / Real.sqrt n) :=
    fun n ↦ (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).div_const _
  have hlaw_coord : ∀ n (i : Fin n), (P n).map (fun ω ↦ ω i) = μ := fun n i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
  have hind : ∀ n, iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) ↦ ω i) (P n) := fun n ↦
    iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hcore := latticeEdgeworth_localCLT_of_charFun_eq_pow hmax hs hint hmean hvar ν
    (fun n _ ↦ inferInstance)
    (fun n hn ↦ isLatticeLaw_map_sum_fin_div_sqrt hn
      (fun i ↦ (measurable_pi_apply i).aemeasurable) (hlaw_coord n) hmax.isLatticeLaw)
    (fun n _ u ↦ charFun_map_sum_fin_div_sqrt (hind n)
      (fun i ↦ (measurable_pi_apply i).aemeasurable) (hlaw_coord n) u)
  refine hcore.congr fun n ↦ ?_
  congr 2; ext k; dsimp only
  simp only [Measure.real_def, ν]
  rw [Measure.map_apply (hS n) (measurableSet_singleton _)]
  rfl

/-- Quantitative `∀ η > 0, ∃ N, ∀ n ≥ N, ∀ k` formulation of
`ProbabilityTheory.latticeEdgeworth_localCLT`. -/
theorem latticeEdgeworth_localCLT_forall_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h) {s : ℕ} (hs : 2 ≤ s)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℤ,
      let x : ℝ := ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n
      (n : ℝ) ^ (((s : ℝ) - 1) / 2) * ((1 + |x| ^ s) *
        |P.real {ω | (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n = x} -
          (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n x|) < η := by
  intro η hη
  have hlim := Metric.tendsto_atTop.mp
    (latticeEdgeworth_localCLT h_indep hX h_law hmax hs hint hmean hvar) η hη
  obtain ⟨N₀, hN₀⟩ := hlim
  refine ⟨max N₀ 1, fun n hn k ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  let νn : Measure ℝ := P.map (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n)
  have : IsProbabilityMeasure νn := inferInstance
  have hlat_n : IsLatticeLaw νn ((n : ℝ) * a / Real.sqrt n) (h / Real.sqrt n) := by
    have hrew : (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n) =
        fun ω ↦ (∑ i : Fin n, X (i : ℕ) ω) / Real.sqrt n := by
      ext ω; congr 1; exact (Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) n).symm
    have hlat0 := isLatticeLaw_map_sum_fin_div_sqrt hn1 (fun i : Fin n ↦ hX i)
      (fun i : Fin n ↦ h_law i) hmax.isLatticeLaw
    simpa only [νn, hrew] using hlat0
  have hchar_n : ContDiff ℝ s (charFun νn) := by
    have hrew : (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n) =
        fun ω ↦ (∑ i : Fin n, X (i : ℕ) ω) / Real.sqrt n := by
      ext ω; congr 1; exact (Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) n).symm
    have hcf : charFun νn = fun u : ℝ ↦ (charFun μ (u / Real.sqrt n)) ^ n := by
      ext u
      have hc0 := charFun_map_sum_fin_div_sqrt (n := n) (h_indep.precomp Fin.val_injective)
        (fun i : Fin n ↦ hX i) (fun i : Fin n ↦ h_law i) u
      simpa only [νn, hrew] using hc0
    rw [hcf]
    exact ((contDiff_charFun_of_integrable_abs_pow hint).comp (contDiff_id.div_const _)).pow n
  have hbdd : BddAbove (Set.range fun j : ℤ ↦
      let x : ℝ := ((n : ℝ) * a + (j : ℝ) * h) / Real.sqrt n
      (1 + |x| ^ s) *
        |P.real {ω | (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n = x} -
          (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n x|) := by
    have h1 := bddAbove_range_latticeEdgeworth_discrepancy hlat_n (measureMomentCumulant μ) (n := n)
      hchar_n
    simpa only [νn, map_sum_range_div_sqrt_real_singleton hX n, add_div, mul_div_assoc] using
      h1
  have hle_sup : (1 + |((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n| ^ s) *
        |P.real {ω | (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n =
            ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n} -
          (h / Real.sqrt n) *
            edgeworthDensity (measureMomentCumulant μ) s n
              (((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n)| ≤
      ⨆ j : ℤ,
        let x : ℝ := ((n : ℝ) * a + (j : ℝ) * h) / Real.sqrt n
        (1 + |x| ^ s) *
          |P.real {ω | (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n = x} -
            (h / Real.sqrt n) * edgeworthDensity (measureMomentCumulant μ) s n x| :=
    le_ciSup hbdd k
  have hdist := hN₀ n hn0
  rw [Real.dist_eq, sub_zero] at hdist
  exact (mul_le_mul_of_nonneg_left hle_sup (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_lt
    ((le_abs_self _).trans_lt hdist)

/-! ### 3. Concrete `[Nontrivial]` Rademacher Order-`3` Local CLT Witness -/

/-- Concrete `[Nontrivial]` order-`3` Edgeworth local CLT witness on
`TauCeti.Probability.rademacherMeasure` with shift `-1`, maximal span `2`, and quantitative
`o(n⁻¹)` uniform discrepancy. -/
theorem rademacherMeasure_edgeworth_localCLT_witness :
    Nontrivial ℝ ∧
      IsMaximalLatticeSpan TauCeti.Probability.rademacherMeasure (-1) 2 ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) *
        ⨆ k : ℤ,
          let x : ℝ := ((n : ℝ) * (-1 : ℝ) + (k : ℝ) * 2) / Real.sqrt n
          (1 + |x| ^ 3) *
            |(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).real
                {ω | (∑ i : Fin n, ω i) / Real.sqrt n = x} -
              (2 / Real.sqrt n) *
                edgeworthDensity
                  (measureMomentCumulant TauCeti.Probability.rademacherMeasure) 3 n x|)
        atTop (𝓝 0) := by
  have hmax := isMaximalLatticeSpan_rademacherMeasure
  have hint : Integrable (fun x : ℝ ↦ |x| ^ 3) TauCeti.Probability.rademacherMeasure :=
    TauCeti.Probability.integrable_rademacherMeasure _
  have hmean : ∫ x : ℝ, x ∂TauCeti.Probability.rademacherMeasure = 0 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have hvar : ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have hclt := latticeEdgeworth_localCLT_pi hmax (s := 3) (by norm_num) hint hmean hvar
  refine ⟨inferInstance, hmax, ?_⟩
  simpa only [show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num, Real.rpow_one] using hclt

end ProbabilityTheory
