module

public import PaperLib.Probability.Concentration.HilbertPinelis

/-!
# Pinelis–Hoeffding Concentration Inequality in Hilbert Spaces

This compatibility module re-exports `PaperLib.Probability.Concentration.HilbertPinelis` (which
provides `ProbabilityTheory.iIndepFun.integral_cosh_norm_sum_le_of_norm_le`,
`ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_of_norm_le`, and
`ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_le_of_norm_le`) and provides the degenerate
zero-summand base case for independent Hilbert-space sums.

## Main declarations

- `ProbabilityTheory.iIndepFun.integral_cosh_norm_sum_eq_one_of_ae_eq_zero`: exact unit identity
  when all summands vanish almost surely.

## References

* Fouad Maouche, *An hybrid deterministic-stochastic iterative procedure to solve the heat
  equation*, arXiv:2210.02536 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory

namespace ProbabilityTheory

/-- **Zero-summand base case**: when every `Y i` vanishes almost surely for `i ∈ s`, the
hyperbolic cosine moment generating function equals `1` identically in `lam`. -/
theorem iIndepFun.integral_cosh_norm_sum_eq_one_of_ae_eq_zero
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [MeasurableSpace H]
    {P : Measure Ω} {Y : ι → Ω → H} {s : Finset ι}
    (h_indep : iIndepFun Y P) (h_zero : ∀ i ∈ s, ∀ᵐ ω ∂P, Y i ω = 0) (lam : ℝ) :
    ∫ ω, Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖) ∂P = 1 := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_ae : (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    have h_sum_zero : ∀ᵐ ω ∂P, ∑ i ∈ s, Y i ω = 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        filter_upwards [h_zero a (Finset.mem_insert_self a u),
          ih fun i hi ↦ h_zero i (Finset.mem_insert_of_mem hi)] with ω h1 h2
        rw [Finset.sum_insert ha, h1, h2, add_zero]
    filter_upwards [h_sum_zero] with ω hω
    simp [hω]
  rw [integral_congr_ae h_ae, integral_const, smul_eq_mul, probReal_univ, one_mul]

end ProbabilityTheory
