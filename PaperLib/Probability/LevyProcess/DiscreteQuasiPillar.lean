module

public import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisibleExt

import PaperLib.Analysis.Fourier.WienerAlgebraLog
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# Discrete Quasi-Infinitely Divisible Distributions: Lattice Criterion and Sharpness

This module establishes the Fourier-analytic lattice criterion for discrete quasi-infinitely
divisible Borel probability measures on $\mathbb{R}$ under standard Lean axioms. We prove the
Lindner–Pan–Sato nonvanishing criterion on nondegenerate real lattices $a + b\mathbb{Z}$ ($b > 0$)
via the Bohr–Wiener–Lévy winding-logarithm factorization on `DiscreteConvolution.WienerAlgebra` and
compound Poisson realization of signed summable jump measures, deduce its uniform modulus lower
bound formulation, and prove a sharpness counterexample on `gammaMeasure 1 1` when discreteness is
omitted.

## Main declarations

* `ProbabilityTheory.isQuasiInfinitelyDivisible_lattice_iff`: Lindner–Pan–Sato lattice criterion
  under standard Lean axioms (`IsConvQuasiInfinitelyDivisible μ ↔ ∀ t : ℝ, charFun μ t ≠ 0`).
* `ProbabilityTheory.isQuasiInfinitelyDivisible_lattice_iff_exists_pos_le_norm_charFun`: uniform
  lower bound formulation on nondegenerate lattices under standard Lean axioms.
* `ProbabilityTheory.not_exists_pos_le_norm_charFun_gammaMeasure_one_one`: sharpness witness
  showing that `gammaMeasure 1 1` is quasi-infinitely divisible with characteristic function
  decaying to $0$ at infinity when discreteness is dropped.

## References

* Alexey Khartov, *Denseness in total variation and the class of rational-infinitely divisible
  distributions*, arXiv:2510.24219 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Part 1: Lattice criterion, proved base case, and sharpness under standard Lean axioms -/

section LatticeAndSharpness

private lemma isProbabilityMeasure_sum_int_dirac {f : ℤ → ℝ} {x : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hsum : HasSum f 1) :
    IsProbabilityMeasure (Measure.sum fun k : ℤ ↦ ENNReal.ofReal (f k) • Measure.dirac (x k)) := by
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_tsum_of_nonneg hf hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one]

private lemma charFun_sum_int_dirac {f : ℤ → ℝ} {x : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hsum : HasSum f 1) (t : ℝ) :
    charFun (Measure.sum fun k : ℤ ↦ ENNReal.ofReal (f k) • Measure.dirac (x k)) t =
      ∑' k : ℤ, (f k : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x k : ℂ)) := by
  let μ := Measure.sum fun k : ℤ ↦ ENNReal.ofReal (f k) • Measure.dirac (x k)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_sum_int_dirac hf hsum
  rw [charFun_apply_real, integral_sum_measure (Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun _ ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]))]
  refine tsum_congr fun k ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hf k), Complex.real_smul]
  congr 2; ring

private lemma lattice_point_injective {a b : ℝ} (hb : 0 < b) :
    Function.Injective (fun k : ℤ ↦ a + b * (k : ℝ)) := by
  intro j k hjk
  exact Int.cast_injective (mul_left_cancel₀ hb.ne' (add_left_cancel hjk))

private lemma measure_eq_sum_lattice_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hb : 0 < b) (hlat : μ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0) :
    HasSum (fun k : ℤ ↦ μ.real {a + b * (k : ℝ)}) 1 ∧
      μ = Measure.sum fun k : ℤ ↦
        ENNReal.ofReal (μ.real {a + b * (k : ℝ)}) • Measure.dirac (a + b * (k : ℝ)) := by
  set L : Set ℝ := {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}
  have hL_eq : L = ⋃ k : ℤ, ({a + b * (k : ℝ)} : Set ℝ) := by
    ext x; simp [L, eq_comm]
  have hdisj : Pairwise (Disjoint on fun k : ℤ ↦ ({a + b * (k : ℝ)} : Set ℝ)) := by
    intro j k hjk
    simp [(lattice_point_injective hb).ne hjk]
  have hmeas_eq : ∀ s : Set ℝ, MeasurableSet s →
      μ s = ∑' k : ℤ, ENNReal.ofReal (μ.real {a + b * (k : ℝ)}) *
        Measure.dirac (a + b * (k : ℝ)) s := by
    intro s hs
    have hsL : μ s = μ (s ∩ L) := by
      have hdiff : μ (s \ L) = 0 := measure_mono_null (sdiff_subset_compl s L) hlat
      rw [← measure_inter_add_sdiff s
        (hL_eq ▸ MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _), hdiff, add_zero]
    have hunion : s ∩ L = ⋃ k : ℤ, s ∩ {a + b * (k : ℝ)} := by
      rw [hL_eq, Set.inter_iUnion]
    have hdisj_s : Pairwise (Disjoint on fun k : ℤ ↦ s ∩ {a + b * (k : ℝ)}) :=
      fun j k hjk ↦ (hdisj hjk).mono Set.inter_subset_right Set.inter_subset_right
    rw [hsL, hunion, measure_iUnion hdisj_s (fun _ ↦ hs.inter (measurableSet_singleton _))]
    refine tsum_congr fun k ↦ ?_
    by_cases hxk : a + b * (k : ℝ) ∈ s
    · have hinter : s ∩ {a + b * (k : ℝ)} = {a + b * (k : ℝ)} :=
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxk)
      rw [hinter, Measure.dirac_apply' _ hs, Set.indicator_of_mem hxk, Pi.one_apply, mul_one,
        Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    · have hinter : s ∩ {a + b * (k : ℝ)} = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr hxk)
      rw [hinter, measure_empty, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hxk, mul_zero]
  have hmu_eq : μ = Measure.sum fun k : ℤ ↦
      ENNReal.ofReal (μ.real {a + b * (k : ℝ)}) • Measure.dirac (a + b * (k : ℝ)) := by
    ext s hs
    rw [hmeas_eq s hs, Measure.sum_apply _ hs]
    simp only [smul_apply, smul_eq_mul]
  have htsum_enn : (∑' k : ℤ, μ {a + b * (k : ℝ)}) = 1 := by
    have huniv := hmeas_eq Set.univ MeasurableSet.univ
    rw [measure_univ] at huniv
    refine (tsum_congr fun k ↦ ?_).trans huniv.symm
    rw [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hsum_real : Summable (fun k : ℤ ↦ μ.real {a + b * (k : ℝ)}) := by
    simpa [Measure.real] using ENNReal.summable_toReal (f := fun k : ℤ ↦ μ {a + b * (k : ℝ)})
      (by rw [htsum_enn]; exact ENNReal.one_ne_top)
  have htsum_real : (∑' k : ℤ, μ.real {a + b * (k : ℝ)}) = 1 := by
    simp only [Measure.real]
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _), htsum_enn, ENNReal.toReal_one]
  exact ⟨htsum_real ▸ hsum_real.hasSum, hmu_eq⟩

private lemma exists_wiener_of_lattice {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hb : 0 < b) (hlat : μ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0) :
    ∃ w : DiscreteConvolution.WienerAlgebra,
      (∀ k : ℤ, (w.coeff k).im = 0) ∧
      DiscreteConvolution.fourierEvalAlgHom 0 w = 1 ∧
      ∀ t : ℝ, charFun μ t =
        Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) *
          DiscreteConvolution.fourierEvalAlgHom (b * t) w := by
  obtain ⟨hsum, hmu_eq⟩ := measure_eq_sum_lattice_dirac hb hlat
  let p : ℤ → ℝ := fun k ↦ μ.real {a + b * (k : ℝ)}
  have hp_nn : ∀ k : ℤ, 0 ≤ p k := fun _ ↦ measureReal_nonneg
  have hw_sum : Summable fun k : ℤ ↦
      ‖(p k : ℂ)‖ * DiscreteConvolution.WeightedAddLpOneAlgebra.expAbsWeight 1 k := by
    refine hsum.summable.congr fun k ↦ ?_
    rw [DiscreteConvolution.expAbsWeight_one_apply, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hp_nn k)]
  let w : DiscreteConvolution.WienerAlgebra :=
    DiscreteConvolution.WeightedAddLpOneAlgebra.ofCoeff (fun k : ℤ ↦ (p k : ℂ)) hw_sum
  have hw_coeff : ∀ k : ℤ, w.coeff k = (p k : ℂ) := fun k ↦
    DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_ofCoeff _ hw_sum k
  have hcf : ∀ t : ℝ, charFun μ t =
      Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) *
        DiscreteConvolution.fourierEvalAlgHom (b * t) w := by
    intro t
    have hsum_cf := charFun_sum_int_dirac hp_nn hsum t (x := fun k : ℤ ↦ a + b * (k : ℝ))
    rw [← hmu_eq] at hsum_cf
    rw [hsum_cf, DiscreteConvolution.fourierEvalAlgHom_apply, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hw_coeff k, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hw0 : DiscreteConvolution.fourierEvalAlgHom 0 w = 1 := by
    have h0 := hcf 0
    rw [charFun_zero] at h0
    simpa [Measure.real] using h0.symm
  exact ⟨w, fun k ↦ by rw [hw_coeff k, Complex.ofReal_im], hw0, hcf⟩

private lemma summable_mul_cexp_sub_one {w : ℤ → ℝ} (hw : Summable fun k : ℤ ↦ |w k|)
    (b t : ℝ) :
    Summable fun k : ℤ ↦
      (w k : ℂ) * (Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) - 1) := by
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hw.mul_left 2)
  have hexp : ‖Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 1 + 1 := by
          rw [show Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ) =
              ((b * (k : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm 2]
  exact mul_le_mul_of_nonneg_left hexp (abs_nonneg _)

private lemma exists_infinitelyDivisible_lattice_jump {w : ℤ → ℝ} (hw_nn : ∀ k : ℤ, 0 ≤ w k)
    (hw_sum : Summable w) (b : ℝ) :
    ∃ ρ : Measure ℝ, IsInfinitelyDivisible ρ ∧ ∀ t : ℝ,
      charFun ρ t = Complex.exp (∑' k : ℤ,
        (w k : ℂ) * (Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) - 1)) := by
  set R : ℝ := ∑' k : ℤ, w k
  have hR_nn : 0 ≤ R := tsum_nonneg hw_nn
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · refine ⟨Measure.dirac 0, isInfinitelyDivisible_dirac_zero, fun t ↦ ?_⟩
    have hw_zero : ∀ k : ℤ, w k = 0 := fun k ↦
      le_antisymm (hR0 ▸ hw_sum.le_tsum k fun j _ ↦ hw_nn j) (hw_nn k)
    simp [charFun_dirac, hw_zero]
  · let q : ℤ → ℝ := fun k ↦ w k / R
    have hq_nn : ∀ k : ℤ, 0 ≤ q k := fun k ↦ div_nonneg (hw_nn k) hR_pos.le
    have hq_sum : HasSum q 1 := by
      have hdiv : HasSum q (R / R) := hw_sum.hasSum.div_const R
      rwa [div_self hR_pos.ne'] at hdiv
    let ν : Measure ℝ :=
      Measure.sum fun k : ℤ ↦ ENNReal.ofReal (q k) • Measure.dirac (b * (k : ℝ))
    let : IsProbabilityMeasure ν := isProbabilityMeasure_sum_int_dirac hq_nn hq_sum
    refine ⟨TauCeti.Probability.compoundPoissonMeasure R.toNNReal ν,
      isInfinitelyDivisible_compoundPoisson R.toNNReal ν, fun t ↦ ?_⟩
    rw [TauCeti.Probability.charFun_compoundPoissonMeasure, Real.coe_toNNReal R hR_pos.le,
      charFun_sum_int_dirac hq_nn hq_sum t]
    have hq_c : HasSum (fun k : ℤ ↦ (q k : ℂ)) 1 := by
      simpa using (Complex.ofRealCLM.hasSum hq_sum)
    have hexp_sum : Summable fun k : ℤ ↦
        (q k : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((b * (k : ℝ) : ℝ) : ℂ)) := by
      refine Summable.of_norm <| hq_sum.summable.congr fun k ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq_nn k),
        show Complex.I * (t : ℂ) * ((b * (k : ℝ) : ℝ) : ℂ) =
          ((t * (b * (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsub :
        (∑' k : ℤ, (q k : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((b * (k : ℝ) : ℝ) : ℂ))) - 1 =
          ∑' k : ℤ, (q k : ℂ) *
            (Complex.exp (Complex.I * (t : ℂ) * ((b * (k : ℝ) : ℝ) : ℂ)) - 1) := by
      simp_rw [mul_sub, mul_one]
      rw [hexp_sum.tsum_sub hq_c.summable, hq_c.tsum_eq]
    congr 1
    rw [hsub, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
    have hqk : (q k : ℂ) = (w k : ℂ) / (R : ℂ) := by simp [q, Complex.ofReal_div]
    have hexp_eq : Complex.exp (Complex.I * (t : ℂ) * ((b * (k : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
      congr 1; ring
    rw [hqk, hexp_eq]
    field_simp [hRc]

/-- **Lindner–Pan–Sato lattice criterion**: a Borel probability measure $\mu$ on $\mathbb{R}$
concentrated on a nondegenerate lattice $a + b\mathbb{Z}$ ($b > 0$) is quasi-infinitely divisible
if and only if its characteristic function vanishes nowhere on $\mathbb{R}$. -/
theorem isQuasiInfinitelyDivisible_lattice_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hb : 0 < b) (hlat : μ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0) :
    IsConvQuasiInfinitelyDivisible μ ↔ ∀ t : ℝ, charFun μ t ≠ 0 := by
  refine ⟨fun hμ t ↦ hμ.charFun_real_ne_zero t, fun hne ↦ ?_⟩
  obtain ⟨w_p, hw_re, hw_zero, hcf_w⟩ := exists_wiener_of_lattice hb hlat
  have hw_ne : ∀ θ : ℝ, DiscreteConvolution.fourierEvalAlgHom θ w_p ≠ 0 := by
    intro θ
    have hθ := hne (θ / b)
    rw [hcf_w (θ / b), mul_div_cancel₀ θ hb.ne'] at hθ
    exact right_ne_zero_of_mul hθ
  obtain ⟨m, c, -, hc_abs, hc_eval⟩ :=
    DiscreteConvolution.exists_winding_and_real_log_of_fourierEval_ne_zero hw_re hw_zero hw_ne
  let cPos : ℤ → ℝ := fun k ↦ max (c k) 0
  let cNeg : ℤ → ℝ := fun k ↦ max (-c k) 0
  have hcPos_nn : ∀ k : ℤ, 0 ≤ cPos k := fun _ ↦ le_max_right _ _
  have hcNeg_nn : ∀ k : ℤ, 0 ≤ cNeg k := fun _ ↦ le_max_right _ _
  have hcPos_sum : Summable cPos :=
    Summable.of_nonneg_of_le hcPos_nn (fun k ↦ max_le (le_abs_self _) (abs_nonneg _)) hc_abs
  have hcNeg_sum : Summable cNeg :=
    Summable.of_nonneg_of_le hcNeg_nn (fun k ↦ max_le (neg_le_abs _) (abs_nonneg _)) hc_abs
  obtain ⟨ρ₁, hρ₁, hρ₁_cf⟩ := exists_infinitelyDivisible_lattice_jump hcPos_nn hcPos_sum b
  obtain ⟨μ₂, hμ₂, hμ₂_cf⟩ := exists_infinitelyDivisible_lattice_jump hcNeg_nn hcNeg_sum b
  let d : ℝ := a + b * (m : ℝ)
  let μ₁ : Measure ℝ := Measure.dirac d ∗ ρ₁
  have hμ₁ : IsInfinitelyDivisible μ₁ := (isInfinitelyDivisible_dirac_of_module d).conv hρ₁
  let := hρ₁.isProbabilityMeasure
  let := hμ₂.isProbabilityMeasure
  rw [isConvQuasiInfinitelyDivisible_iff]
  refine ⟨inferInstance, μ₁, μ₂, hμ₁, hμ₂, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  have hsum_c : Summable fun k : ℤ ↦
      (c k : ℂ) * (Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) - 1) :=
    summable_mul_cexp_sub_one hc_abs b t
  have hsum_neg : Summable fun k : ℤ ↦
      (cNeg k : ℂ) * (Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) - 1) :=
    summable_mul_cexp_sub_one (hcNeg_sum.congr fun k ↦ (abs_of_nonneg (hcNeg_nn k)).symm) b t
  have hadd_tsum :
      (∑' k : ℤ, (c k : ℂ) * (Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) - 1)) +
      (∑' k : ℤ, (cNeg k : ℂ) *
        (Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) - 1)) =
      ∑' k : ℤ, (cPos k : ℂ) *
        (Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) - 1) := by
    rw [← hsum_c.tsum_add hsum_neg]
    refine tsum_congr fun k ↦ ?_
    have hsplit : c k + cNeg k = cPos k := by
      dsimp only [cPos, cNeg]
      rcases le_total 0 (c k) with hk | hk
      · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), add_zero]
      · rw [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk), add_neg_cancel]
    rw [← add_mul, ← Complex.ofReal_add, hsplit]
  have hcf_mu : charFun μ t =
      Complex.exp (Complex.I * (d : ℂ) * (t : ℂ) +
        ∑' k : ℤ, (c k : ℂ) *
          (Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) - 1)) := by
    rw [hcf_w t, hc_eval (b * t), ← Complex.exp_add]
    congr 1
    have hlin : Complex.I * (a : ℂ) * (t : ℂ) + Complex.I * (m : ℂ) * ((b * t : ℝ) : ℂ) =
        Complex.I * (d : ℂ) * (t : ℂ) := by
      dsimp only [d]; push_cast; ring
    have hser : (∑' k : ℤ, (c k : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * ((b * t : ℝ) : ℂ)) - 1)) =
        ∑' k : ℤ, (c k : ℂ) *
          (Complex.exp (Complex.I * ((b * (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) - 1) := by
      refine tsum_congr fun k ↦ ?_
      congr 3; push_cast; ring
    rw [← add_assoc, hlin, hser]
  have hdirac_cf : charFun (Measure.dirac d) t = Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) := by
    rw [charFun_dirac]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [charFun_conv, hcf_mu, hμ₂_cf t, ← Complex.exp_add, add_assoc, hadd_tsum, Complex.exp_add,
    ← hdirac_cf, ← hρ₁_cf t, ← charFun_conv]

/-- **Proved lattice base case of the discrete uniform-modulus criterion**: for a Borel probability
measure $\mu$ on $\mathbb{R}$ concentrated on $a + b\mathbb{Z}$ ($b > 0$), $\mu$ is
quasi-infinitely divisible if and only if $\|\widehat{\mu}(t)\|$ is uniformly bounded away from
zero on $\mathbb{R}$. -/
theorem isQuasiInfinitelyDivisible_lattice_iff_exists_pos_le_norm_charFun
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} (hb : 0 < b)
    (hlat : μ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0) :
    IsConvQuasiInfinitelyDivisible μ ↔ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, c ≤ ‖charFun μ t‖ := by
  rw [isQuasiInfinitelyDivisible_lattice_iff hb hlat]
  refine ⟨fun hne ↦ ?_, fun ⟨c, hc, hle⟩ t h0 ↦ by
    have h := hle t
    rw [h0, norm_zero] at h
    linarith⟩
  obtain ⟨w_p, -, -, hcf_w⟩ := exists_wiener_of_lattice hb hlat
  have hnorm_eq : ∀ t : ℝ,
      ‖charFun μ t‖ = ‖DiscreteConvolution.fourierEvalAlgHom (b * t) w_p‖ := fun t ↦ by
    rw [hcf_w t, norm_mul, show Complex.I * (a : ℂ) * (t : ℂ) =
      ((a * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  let g : ℝ → ℝ := fun θ ↦ ‖DiscreteConvolution.fourierEvalAlgHom θ w_p‖
  have hg_cont : Continuous g := (DiscreteConvolution.continuous_fourierEvalAlgHom_left w_p).norm
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp [g, DiscreteConvolution.fourierEvalAlgHom_add_two_pi]
  obtain ⟨θ₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩ hg_cont.continuousOn
  have hg_pos : 0 < g θ₀ := by
    have hbt : b * (θ₀ / b) = θ₀ := mul_div_cancel₀ θ₀ hb.ne'
    have h0 : 0 < ‖charFun μ (θ₀ / b)‖ := norm_pos_iff.mpr (hne (θ₀ / b))
    rwa [hnorm_eq (θ₀ / b), hbt] at h0
  refine ⟨g θ₀, hg_pos, fun t ↦ ?_⟩
  obtain ⟨θ', hθ'_mem, hθ'_eq⟩ := hg_per.exists_mem_Ico₀ Real.two_pi_pos (b * t)
  rw [hnorm_eq t, show ‖DiscreteConvolution.fourierEvalAlgHom (b * t) w_p‖ = g (b * t) from rfl,
    hθ'_eq]
  exact hmin (Set.Ico_subset_Icc_self hθ'_mem)

/-- **Sharpness when discreteness is dropped**: the standard exponential law `gammaMeasure 1 1` is
quasi-infinitely divisible, yet its characteristic function is not bounded away from zero on
$\mathbb{R}$. -/
theorem not_exists_pos_le_norm_charFun_gammaMeasure_one_one :
    IsConvQuasiInfinitelyDivisible (gammaMeasure 1 1) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, c ≤ ‖charFun (gammaMeasure 1 1) t‖ := by
  refine ⟨(isInfinitelyDivisible_gammaMeasure zero_lt_one
    zero_lt_one).isConvQuasiInfinitelyDivisible, ?_⟩
  rintro ⟨c, hc, hle⟩
  let t : ℝ := 2 / c
  have ht : 0 < t := div_pos zero_lt_two hc
  have hcf := hle t
  rw [TauCeti.Probability.charFun_gammaMeasure zero_lt_one zero_lt_one t, Complex.ofReal_one,
    div_one, Complex.cpow_neg_one, norm_inv, inv_eq_one_div] at hcf
  have him : t ≤ ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ := by
    have h := Complex.abs_im_le_norm ((1 : ℂ) - Complex.I * (t : ℂ))
    simpa [abs_of_pos ht] using h
  have hlt : 1 / ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ ≤ c / 2 := by
    calc 1 / ‖(1 : ℂ) - Complex.I * (t : ℂ)‖
        ≤ 1 / t := one_div_le_one_div_of_le ht him
      _ = c / 2 := by dsimp [t]; field_simp [hc.ne']
  linarith

end LatticeAndSharpness

end ProbabilityTheory
