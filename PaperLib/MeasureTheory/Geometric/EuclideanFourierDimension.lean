module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.MeasureTheory.Geometric.FourierDimension
public import PaperLib.Probability.StochasticProcess.EuclideanGraph
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.RieszFourierEnergy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Euclidean Fourier Dimension and Continuous Graph Upper Bounds

This module defines the Euclidean Fourier dimension `MeasureTheory.euclideanFourierDim` of subsets
of `EuclideanSpace ℝ (Fin d)` via polynomial decay of the `2π`-normalized measure Fourier
transform `MeasureTheory.fourierMeasure`, develops its basic properties and Hausdorff dimension
comparison, bridges the 1-dimensional case to `MeasureTheory.fourierDim` on closed sets, and
proves the Fraser–Orponen–Sahlsten upper bound `euclideanFourierDim (graph f) ≤ 1` for graphs of
continuous functions on compact intervals.

## Main declarations

* `MeasureTheory.euclideanFourierDim`, `MeasureTheory.euclideanFourierDim_def`: Fourier dimension
  of `E : Set (EuclideanSpace ℝ (Fin d))`.
* `MeasureTheory.euclideanFourierDim_nonneg`, `MeasureTheory.euclideanFourierDim_le_dim`,
  `MeasureTheory.euclideanFourierDim_empty`, `MeasureTheory.euclideanFourierDim_mono`,
  `MeasureTheory.le_euclideanFourierDim_of_decay`,
  `MeasureTheory.le_euclideanFourierDim_of_norm_decay`,
  `MeasureTheory.le_euclideanFourierDim_of_support_decay`: basic API and decay criteria.
* `MeasureTheory.ennreal_ofReal_euclideanFourierDim_le_dimH`: comparison inequality
  `ENNReal.ofReal (euclideanFourierDim E) ≤ dimH E`.
* `MeasureTheory.euclideanFourierDim_fin_one_eq_fourierDim`: equivalence with `fourierDim` on
  closed subsets of `ℝ`.
* `MeasureTheory.euclideanFourierDim_singleton_eq_zero`,
  `MeasureTheory.euclideanFourierDim_hyperplane_eq_zero`: vanishing on singletons and affine
  hyperplanes.
* `MeasureTheory.euclideanFourierDim_graph_le_one`: the Fraser–Orponen–Sahlsten theorem that the
  graph of any continuous function `f : ℝ → ℝ` on `[a, b]` has Euclidean Fourier dimension at most
  `1` in `ℝ²`.

## Literature

* J. M. Fraser, T. Orponen, and T. Sahlsten, *On Fourier analytic properties of graphs*,
  Int. Math. Res. Not. IMRN (2014), no. 10, 2730–2745.
* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge Univ. Press (2015), §3.6.

## References

* Cheuk Yin Lee, Samy Tindel, *On the Fourier dimension of fractional Brownian graphs*,
  arXiv:2510.09818 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology InnerProductSpace RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Euclidean Fourier Dimension and Basic API -/

section Definitions

private def fourierDecayExponents {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {β : ℝ | 0 ≤ β ∧ β ≤ (d : ℝ) ∧
    ∃ (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (C : ℝ), 0 < C ∧
      (μ : Measure (EuclideanSpace ℝ (Fin d))) Eᶜ = 0 ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) ξ‖ ≤
          C * (1 + ‖ξ‖) ^ (-β / 2)}

private lemma fourierDecayExponents_bddAbove {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) : BddAbove (fourierDecayExponents E) :=
  ⟨(d : ℝ), fun _ h ↦ h.2.1⟩

/-- The Fourier dimension of a subset `E : Set (EuclideanSpace ℝ (Fin d))`, defined as the
supremum of `β ∈ [0, d]` for which `E` concentrates a Borel probability measure `μ` satisfying
`‖fourierMeasure μ ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-β / 2)` for all `ξ`. -/
noncomputable def euclideanFourierDim {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (fourierDecayExponents E)

/-- Definitional unfolding of `MeasureTheory.euclideanFourierDim`. -/
theorem euclideanFourierDim_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanFourierDim E =
      sSup {β : ℝ | 0 ≤ β ∧ β ≤ (d : ℝ) ∧
        ∃ (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (C : ℝ), 0 < C ∧
          (μ : Measure (EuclideanSpace ℝ (Fin d))) Eᶜ = 0 ∧
          ∀ ξ : EuclideanSpace ℝ (Fin d),
            ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) ξ‖ ≤
              C * (1 + ‖ξ‖) ^ (-β / 2)} := by
  rfl

private lemma euclideanFourierDim_eq_sSup {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanFourierDim E = sSup (fourierDecayExponents E) := rfl

/-- The Euclidean Fourier dimension of any set is nonnegative. -/
theorem euclideanFourierDim_nonneg {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ euclideanFourierDim E := by
  rw [euclideanFourierDim_eq_sSup]
  by_cases hne : (fourierDecayExponents E).Nonempty
  · obtain ⟨β, hβ⟩ := hne
    exact hβ.1.trans (le_csSup (fourierDecayExponents_bddAbove E) hβ)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- The Euclidean Fourier dimension of any subset of `EuclideanSpace ℝ (Fin d)` is at most `d`. -/
theorem euclideanFourierDim_le_dim {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanFourierDim E ≤ (d : ℝ) := by
  rw [euclideanFourierDim_eq_sSup]
  by_cases hne : (fourierDecayExponents E).Nonempty
  · exact csSup_le hne fun _ h ↦ h.2.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Nat.cast_nonneg d

/-- The empty set has Euclidean Fourier dimension `0`. -/
@[simp]
theorem euclideanFourierDim_empty {d : ℕ} :
    euclideanFourierDim (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hempty : fourierDecayExponents (∅ : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
    ext β
    simp only [fourierDecayExponents, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and, not_exists]
    intro _ _ μ _ _ hcompl _
    rw [Set.compl_empty, measure_univ] at hcompl
    exact one_ne_zero hcompl
  rw [euclideanFourierDim_eq_sSup, hempty, Real.sSup_empty]

/-- Euclidean Fourier dimension is monotone under set inclusion. -/
theorem euclideanFourierDim_mono {d : ℕ} {E F : Set (EuclideanSpace ℝ (Fin d))}
    (hEF : E ⊆ F) : euclideanFourierDim E ≤ euclideanFourierDim F := by
  rw [euclideanFourierDim_eq_sSup, euclideanFourierDim_eq_sSup]
  by_cases hne : (fourierDecayExponents E).Nonempty
  · refine csSup_le hne fun β hβ ↦ le_csSup (fourierDecayExponents_bddAbove F) ?_
    obtain ⟨hβ0, hβd, μ, C, hC, hE, hdec⟩ := hβ
    exact ⟨hβ0, hβd, μ, C, hC, measure_mono_null (Set.compl_subset_compl.mpr hEF) hE, hdec⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact euclideanFourierDim_nonneg F

/-- Criterion for a lower bound on `euclideanFourierDim E` from a concentrated probability measure
with power-law Fourier decay against `(1 + ‖ξ‖) ^ (-β / 2)`. -/
theorem le_euclideanFourierDim_of_decay {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {β : ℝ} (hβ0 : 0 ≤ β) (hβd : β ≤ (d : ℝ))
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hE : (μ : Measure (EuclideanSpace ℝ (Fin d))) Eᶜ = 0)
    {C : ℝ} (hC : 0 < C)
    (hdec : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) ξ‖ ≤
        C * (1 + ‖ξ‖) ^ (-β / 2)) :
    β ≤ euclideanFourierDim E := by
  rw [euclideanFourierDim_eq_sSup]
  exact le_csSup (fourierDecayExponents_bddAbove E) ⟨hβ0, hβd, μ, C, hC, hE, hdec⟩

/-- Criterion for a lower bound on `euclideanFourierDim E` from homogeneous decay
`‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)` for `ξ ≠ 0`. -/
theorem le_euclideanFourierDim_of_norm_decay {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {β : ℝ} (hβ0 : 0 ≤ β) (hβd : β ≤ (d : ℝ))
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hE : (μ : Measure (EuclideanSpace ℝ (Fin d))) Eᶜ = 0)
    {C : ℝ}
    (hdec : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)) :
    β ≤ euclideanFourierDim E := by
  let C' : ℝ := max ((2 : ℝ) ^ (β / 2)) (C * (2 : ℝ) ^ (β / 2))
  have hC'_pos : 0 < C' := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) (le_max_left _ _)
  refine le_euclideanFourierDim_of_decay hβ0 hβd hE hC'_pos fun ξ ↦ ?_
  by_cases hξ : ‖ξ‖ ≤ 1
  · have h1 : ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) ξ‖ ≤ 1 :=
      norm_fourierMeasure_le_one (μ : Measure (EuclideanSpace ℝ (Fin d))) ξ
    have h2 : (2 : ℝ) ^ (-β / 2) ≤ (1 + ‖ξ‖) ^ (-β / 2) := by
      have hpos : 0 < 1 + ‖ξ‖ := by positivity
      rw [show (-β / 2 : ℝ) = -(β / 2) by ring, Real.rpow_neg two_pos.le,
        Real.rpow_neg hpos.le]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow hpos.le (by linarith) (by positivity))
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (β / 2) * (1 + ‖ξ‖) ^ (-β / 2) := by
      calc (1 : ℝ)
          = (2 : ℝ) ^ (β / 2) * (2 : ℝ) ^ (-β / 2) := by
            rw [← Real.rpow_add two_pos, show β / 2 + -β / 2 = 0 by ring, Real.rpow_zero]
        _ ≤ (2 : ℝ) ^ (β / 2) * (1 + ‖ξ‖) ^ (-β / 2) := by gcongr
    have h4 : (2 : ℝ) ^ (β / 2) ≤ C' := le_max_left _ _
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (by positivity) _)))
  · push Not at hξ
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hξ
      linarith
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
    have h1 := hdec ξ hξ_ne
    by_cases hC0 : C ≤ 0
    · have hle0 : C * ‖ξ‖ ^ (-β / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hξ_pos.le _)
      exact h1.trans (hle0.trans (mul_nonneg hC'_pos.le (Real.rpow_nonneg (by positivity) _)))
    · push Not at hC0
      have h1_le : 1 + ‖ξ‖ ≤ 2 * ‖ξ‖ := by linarith
      have hrpow : ‖ξ‖ ^ (-β / 2) ≤ (2 : ℝ) ^ (β / 2) * (1 + ‖ξ‖) ^ (-β / 2) := by
        have hpos : 0 < 1 + ‖ξ‖ := by positivity
        have hpow : (1 + ‖ξ‖) ^ (β / 2) ≤ (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (β / 2) := by
          rw [← Real.mul_rpow two_pos.le hξ_pos.le]
          exact Real.rpow_le_rpow hpos.le h1_le (by positivity)
        rw [show (-β / 2 : ℝ) = -(β / 2) by ring, Real.rpow_neg hξ_pos.le,
          Real.rpow_neg hpos.le, inv_le_iff_one_le_mul₀ (by positivity)]
        calc (1 : ℝ)
            = (1 + ‖ξ‖) ^ (β / 2) * ((1 + ‖ξ‖) ^ (β / 2))⁻¹ :=
              (mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos _).ne').symm
          _ ≤ ((2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (β / 2)) * ((1 + ‖ξ‖) ^ (β / 2))⁻¹ := by gcongr
          _ = (2 : ℝ) ^ (β / 2) * ((1 + ‖ξ‖) ^ (β / 2))⁻¹ * ‖ξ‖ ^ (β / 2) := by ring
      have hC_le : C * (2 : ℝ) ^ (β / 2) ≤ C' := le_max_right _ _
      calc ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) ξ‖
          ≤ C * ‖ξ‖ ^ (-β / 2) := h1
        _ ≤ C * ((2 : ℝ) ^ (β / 2) * (1 + ‖ξ‖) ^ (-β / 2)) := by gcongr
        _ = (C * (2 : ℝ) ^ (β / 2)) * (1 + ‖ξ‖) ^ (-β / 2) := by ring
        _ ≤ C' * (1 + ‖ξ‖) ^ (-β / 2) :=
            mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (by positivity) _)

/-- Criterion for a lower bound on `euclideanFourierDim E` from topological support inclusion
`(μ : Measure _).support ⊆ E`. -/
theorem le_euclideanFourierDim_of_support_decay {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {β : ℝ} (hβ0 : 0 ≤ β) (hβd : β ≤ (d : ℝ))
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hsupp : (μ : Measure (EuclideanSpace ℝ (Fin d))).support ⊆ E)
    {C : ℝ} (hC : 0 < C)
    (hdec : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) ξ‖ ≤
        C * (1 + ‖ξ‖) ^ (-β / 2)) :
    β ≤ euclideanFourierDim E := by
  have hE : (μ : Measure (EuclideanSpace ℝ (Fin d))) Eᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsupp)
      (Measure.measure_compl_support (μ := (μ : Measure (EuclideanSpace ℝ (Fin d)))))
  exact le_euclideanFourierDim_of_decay hβ0 hβd hE hC hdec

end Definitions

/-! ### 2. Comparison with Hausdorff Dimension -/

section HausdorffComparison

/-- For every subset `E : Set (EuclideanSpace ℝ (Fin d))`, the Euclidean Fourier dimension never
exceeds the Hausdorff dimension: `ENNReal.ofReal (euclideanFourierDim E) ≤ dimH E`. -/
theorem ennreal_ofReal_euclideanFourierDim_le_dimH {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal (euclideanFourierDim E) ≤ dimH E := by
  by_cases h0 : euclideanFourierDim E ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr h0]
    exact zero_le
  push Not at h0
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hle_eps : euclideanFourierDim E ≤ (ε : ℝ)
  · calc ENNReal.ofReal (euclideanFourierDim E)
        ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hle_eps
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ dimH E + ε := le_add_self
  push Not at hle_eps
  set s : ℝ := euclideanFourierDim E - (ε : ℝ)
  have hs0 : 0 < s := sub_pos.mpr hle_eps
  have hs_lt : s < euclideanFourierDim E := sub_lt_self _ (NNReal.coe_pos.mpr hε)
  have hne : (fourierDecayExponents E).Nonempty := by
    by_contra hempty
    have h0' : 0 < sSup (fourierDecayExponents E) := euclideanFourierDim_eq_sSup E ▸ h0
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at h0'
    exact lt_irrefl 0 h0'
  obtain ⟨β, hβmem, hsβ⟩ :=
    (lt_csSup_iff (fourierDecayExponents_bddAbove E) hne).mp
      (euclideanFourierDim_eq_sSup E ▸ hs_lt)
  obtain ⟨hβ0, hβd, μ, C, hC, hE, hdec⟩ := hβmem
  have hdecay_out : ∀ ξ : EuclideanSpace ℝ (Fin d), 1 < ‖ξ‖ →
      ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2) := by
    intro ξ hξ
    refine (hdec ξ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have hξ_pos : 0 < ‖ξ‖ := zero_lt_one.trans hξ
    rw [show (-β / 2 : ℝ) = -(β / 2) by ring, Real.rpow_neg (by positivity),
      Real.rpow_neg hξ_pos.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hξ_pos.le (by linarith) (by positivity))
  have hμ0 : (μ : Measure (EuclideanSpace ℝ (Fin d))) Set.univ ≠ 0 := by simp
  have hdim_min : ENNReal.ofReal (min (d : ℝ) β) ≤ dimH E :=
    ofReal_min_le_dimH_of_fourierMeasure_decay hβ0 one_pos hμ0 hE hdecay_out
  rw [min_eq_right hβd] at hdim_min
  have hs_le_dim : ENNReal.ofReal s ≤ dimH E :=
    (ENNReal.ofReal_le_ofReal hsβ.le).trans hdim_min
  calc ENNReal.ofReal (euclideanFourierDim E)
      = ENNReal.ofReal (s + (ε : ℝ)) := by congr 1; simp [s]
    _ = ENNReal.ofReal s + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add hs0.le ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ ≤ dimH E + ε := add_le_add hs_le_dim le_rfl

end HausdorffComparison

/-! ### 3. Equivalence with `fourierDim` on `ℝ` for Closed Sets -/

section FinOneEquivalence

private noncomputable def realEquivFinOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := by
    ext i
    fin_cases i
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' r := by
    simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl

private lemma realEquivFinOne_inner (ξ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    ⟪ξ, realEquivFinOne x⟫_ℝ = x * ξ 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
  rfl

private lemma realEquivFinOne_symm_inner (η : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    ⟪realEquivFinOne η, y⟫_ℝ = realEquivFinOne.symm y * η := by
  rw [real_inner_comm, realEquivFinOne_inner]
  change η * y 0 = y 0 * η
  ring

/-- On any closed subset `E : Set ℝ`, the 1-dimensional Euclidean Fourier dimension of its
canonical image in `EuclideanSpace ℝ (Fin 1)` equals `fourierDim E`. -/
theorem euclideanFourierDim_fin_one_eq_fourierDim {E : Set ℝ} (hE : IsClosed E) :
    euclideanFourierDim ((fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) '' E) =
      fourierDim E := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := realEquivFinOne
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := realEquivFinOne.symm
  have hE_img : (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) '' E = φ '' E := rfl
  have hφ_closed : IsClosed (φ '' E) := realEquivFinOne.toHomeomorph.isClosed_image.mpr hE
  have hpre_φ : φ ⁻¹' (φ '' E)ᶜ = Eᶜ := by
    ext x
    simp [φ, Set.mem_preimage, Set.mem_compl_iff]
  have hpre_ψ : ψ ⁻¹' Eᶜ = (φ '' E)ᶜ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image, ψ, φ]
    constructor
    · rintro hy ⟨x, hx, rfl⟩
      exact hy (by simpa [realEquivFinOne.left_inv] using hx)
    · intro hy hmem
      exact hy ⟨ψ y, hmem, realEquivFinOne.right_inv y⟩
  rw [hE_img]
  refine le_antisymm ?_ ?_
  · rw [euclideanFourierDim_eq_sSup]
    by_cases hne : (fourierDecayExponents (φ '' E)).Nonempty
    · refine csSup_le hne fun β hβ ↦ ?_
      obtain ⟨hβ0, hβ1, ν, C, hC, hνE, hdec⟩ := hβ
      have hψ_cont : Continuous ψ := realEquivFinOne.symm.continuous
      let μ : ProbabilityMeasure ℝ := ν.map ψ
      have hμ_compl : (μ : Measure ℝ) Eᶜ = 0 := by
        rw [ProbabilityMeasure.toMeasure_map,
          Measure.map_apply hψ_cont.measurable hE.isOpen_compl.measurableSet, hpre_ψ, hνE]
      have hμ_supp : (μ : Measure ℝ).support ⊆ E :=
        Measure.support_subset_of_isClosed hE (mem_ae_iff.mpr hμ_compl)
      refine le_fourierDim_of_decay hβ0 (by simpa using hβ1) hμ_supp hC fun η ↦ ?_
      have hfour : realMeasureFourier (μ : Measure ℝ) η =
          fourierMeasure (ν : Measure (EuclideanSpace ℝ (Fin 1))) (φ η) := by
        rw [realMeasureFourier_def, fourierMeasure_def]
        rw [ProbabilityMeasure.toMeasure_map,
          integral_map hψ_cont.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [expChar_def, φ, ψ]
        rw [realEquivFinOne_symm_inner]
        congr 1
        push_cast
        ring
      have hnorm : ‖φ η‖ = |η| := by
        dsimp only [φ]
        rw [realEquivFinOne.norm_map, Real.norm_eq_abs]
      rw [hfour, ← hnorm]
      exact hdec (φ η)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact fourierDim_nonneg E
  · rw [fourierDim_def]
    set S₀ := {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
      (μ : Measure ℝ).support ⊆ E ∧
      ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)}
    by_cases hne : S₀.Nonempty
    · refine csSup_le hne fun β hβ ↦ ?_
      obtain ⟨hβ0, hβ1, μ, C, hC, hsupp, hdec⟩ := hβ
      have hφ_cont : Continuous φ := realEquivFinOne.continuous
      let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) := μ.map φ
      have hμ_compl : (μ : Measure ℝ) Eᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr hsupp)
          (Measure.measure_compl_support (μ := (μ : Measure ℝ)))
      have hν_compl : (ν : Measure (EuclideanSpace ℝ (Fin 1))) (φ '' E)ᶜ = 0 := by
        rw [ProbabilityMeasure.toMeasure_map,
          Measure.map_apply hφ_cont.measurable hφ_closed.isOpen_compl.measurableSet, hpre_φ,
          hμ_compl]
      refine le_euclideanFourierDim_of_decay hβ0 (by simpa using hβ1) hν_compl hC fun ξ ↦ ?_
      have hfour : fourierMeasure (ν : Measure (EuclideanSpace ℝ (Fin 1))) ξ =
          realMeasureFourier (μ : Measure ℝ) (ξ 0) := by
        rw [fourierMeasure_def, realMeasureFourier_def]
        change ∫ y, expChar ξ y ∂ν.toMeasure = _
        rw [ProbabilityMeasure.toMeasure_map,
          integral_map hφ_cont.aemeasurable (measurable_expChar ξ).aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [expChar_def, φ]
        rw [realEquivFinOne_inner]
        congr 1
        push_cast
        ring
      have hnorm : ‖ξ‖ = |ξ 0| := by
        have h := realEquivFinOne.symm.norm_map ξ
        rw [← h, Real.norm_eq_abs]
        rfl
      rw [hfour, hnorm]
      exact hdec (ξ 0)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact euclideanFourierDim_nonneg _

end FinOneEquivalence

/-! ### 4. Singletons and Hyperplanes -/

section Witnesses

/-- Every singleton in `EuclideanSpace ℝ (Fin d)` has Euclidean Fourier dimension `0`. -/
theorem euclideanFourierDim_singleton_eq_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanFourierDim ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  refine le_antisymm ?_ (euclideanFourierDim_nonneg _)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simpa using euclideanFourierDim_le_dim ({x} : Set (EuclideanSpace ℝ (Fin 0)))
  rw [euclideanFourierDim_eq_sSup]
  by_cases hne : (fourierDecayExponents ({x} : Set (EuclideanSpace ℝ (Fin d)))).Nonempty
  · refine csSup_le hne fun β hβ ↦ ?_
    obtain ⟨_, _, μ, C, _, hμx, hdec⟩ := hβ
    by_contra! hβ_pos
    have hae : ∀ᵐ y ∂(μ : Measure (EuclideanSpace ℝ (Fin d))), y = x := ae_iff.mpr hμx
    let i₀ : Fin d := ⟨0, hd_pos⟩
    let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
    have hv_norm : ‖v‖ = 1 := by simp [v]
    have hnorm1 : ∀ t : ℝ,
        ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) (t • v)‖ = 1 := fun t ↦ by
      rw [fourierMeasure_def]
      have hint_eq : (∫ y, expChar (t • v) y ∂(μ : Measure (EuclideanSpace ℝ (Fin d)))) =
          expChar (t • v) x := by
        calc (∫ y, expChar (t • v) y ∂(μ : Measure (EuclideanSpace ℝ (Fin d))))
            = ∫ _, expChar (t • v) x ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) :=
              integral_congr_ae (hae.mono fun y hy ↦ by rw [hy])
          _ = expChar (t • v) x := by rw [integral_const]; simp
      rw [hint_eq, norm_expChar]
    have htend : Tendsto (fun t : ℝ ↦ C * (1 + |t|) ^ (-β / 2)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ 1 + |t|) atTop atTop :=
        Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr
          ⟨|B|, fun t ht ↦ by linarith [le_abs_self t, le_abs_self B]⟩
      have hpow : Tendsto (fun t : ℝ ↦ (1 + |t|) ^ (-(β / 2))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < β / 2)).comp hlin
      simpa [neg_div] using hpow.const_mul C
    obtain ⟨t, ht⟩ := (htend.eventually (gt_mem_nhds one_half_pos)).exists
    have hnorm_tv : ‖t • v‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
    have hle := hdec (t • v)
    rw [hnorm1 t, hnorm_tv] at hle
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Every affine hyperplane `{x | ⟪v, x⟫_ℝ = c}` (`v ≠ 0`) has Euclidean Fourier dimension `0`. -/
theorem euclideanFourierDim_hyperplane_eq_zero {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) (c : ℝ) :
    euclideanFourierDim {x : EuclideanSpace ℝ (Fin d) | ⟪v, x⟫_ℝ = c} = 0 := by
  refine le_antisymm ?_ (euclideanFourierDim_nonneg _)
  rw [euclideanFourierDim_eq_sSup]
  set E : Set (EuclideanSpace ℝ (Fin d)) := {x | ⟪v, x⟫_ℝ = c}
  by_cases hne : (fourierDecayExponents E).Nonempty
  · refine csSup_le hne fun β hβ ↦ ?_
    obtain ⟨_, _, μ, C, _, hμE, hdec⟩ := hβ
    by_contra! hβ_pos
    have hae : ∀ᵐ x ∂(μ : Measure (EuclideanSpace ℝ (Fin d))), ⟪v, x⟫_ℝ = c := ae_iff.mpr hμE
    have hnorm1 : ∀ t : ℝ,
        ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) (t • v)‖ = 1 := fun t ↦ by
      rw [fourierMeasure_def]
      let w : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((t * c : ℝ) : ℂ))
      have hint_eq : ∫ x, expChar (t • v) x ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) = w := by
        have hconst : (fun x ↦ expChar (t • v) x) =ᵐ[(μ : Measure (EuclideanSpace ℝ (Fin d)))]
            fun _ ↦ w := hae.mono fun x hx ↦ by
          dsimp only [expChar_def, w]
          rw [inner_smul_left, hx]
          congr 1
        rw [integral_congr_ae hconst, integral_const]
        simp
      have hwnorm : ‖w‖ = 1 := by
        dsimp only [w]
        rw [show -(2 * (Real.pi : ℂ) * Complex.I) * ((t * c : ℝ) : ℂ) =
          ((-(2 * Real.pi * (t * c)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hint_eq, hwnorm]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have htend : Tendsto (fun t : ℝ ↦ C * (1 + |t| * ‖v‖) ^ (-β / 2)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ 1 + |t| * ‖v‖) atTop atTop :=
        Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr
          ⟨|B| / ‖v‖, fun t ht ↦ by
            have h1 : |B| ≤ |t| * ‖v‖ := by
              calc |B| = (|B| / ‖v‖) * ‖v‖ := (div_mul_cancel₀ _ hv_pos.ne').symm
                _ ≤ t * ‖v‖ := mul_le_mul_of_nonneg_right ht hv_pos.le
                _ ≤ |t| * ‖v‖ := mul_le_mul_of_nonneg_right (le_abs_self t) hv_pos.le
            linarith [le_abs_self B]⟩
      have hpow : Tendsto (fun t : ℝ ↦ (1 + |t| * ‖v‖) ^ (-(β / 2))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < β / 2)).comp hlin
      simpa [neg_div] using hpow.const_mul C
    obtain ⟨t, ht⟩ := (htend.eventually (gt_mem_nhds one_half_pos)).exists
    have hle := hdec (t • v)
    rw [hnorm1 t, norm_smul, Real.norm_eq_abs] at hle
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

end Witnesses

/-! ### 5. Fraser–Orponen–Sahlsten Continuous Graph Upper Bound -/

section ContinuousGraphUpperBound

private noncomputable def equivEuclideanFinTwoProd :
    EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ))

private lemma measurePreserving_equivEuclideanFinTwoProd :
    MeasurePreserving equivEuclideanFinTwoProd volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_piFinTwo (fun _ ↦ ℝ))

private lemma equivEuclideanFinTwoProd_apply_fst (ξ : EuclideanSpace ℝ (Fin 2)) :
    (equivEuclideanFinTwoProd ξ).1 = ξ 0 := rfl

private lemma equivEuclideanFinTwoProd_apply_snd (ξ : EuclideanSpace ℝ (Fin 2)) :
    (equivEuclideanFinTwoProd ξ).2 = ξ 1 := rfl

private lemma equivEuclideanFinTwoProd_symm_zero (x y : ℝ) :
    (equivEuclideanFinTwoProd.symm (x, y)) 0 = x := by
  simp [equivEuclideanFinTwoProd]

private lemma equivEuclideanFinTwoProd_symm_one (x y : ℝ) :
    (equivEuclideanFinTwoProd.symm (x, y)) 1 = y := by
  simp [equivEuclideanFinTwoProd]

private lemma real_integral_eq_abs_mul_integral_mul_left (f : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) :
    (∫ x : ℝ, f x) = |a| * ∫ u : ℝ, f (a * u) := by
  have hcomp := Measure.integral_comp_mul_left f a
  rw [abs_inv, smul_eq_mul] at hcomp
  have ha' : |a| ≠ 0 := abs_ne_zero.mpr ha
  calc (∫ x : ℝ, f x) = |a| * (|a|⁻¹ * ∫ x : ℝ, f x) := by field_simp [ha']
    _ = |a| * ∫ u : ℝ, f (a * u) := by rw [← hcomp]

private lemma lintegral_comp_inv_mul_left {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x : ℝ, g (c⁻¹ * x) = ENNReal.ofReal c * ∫⁻ s : ℝ, g s := by
  have hmap : Measure.map (c⁻¹ * ·) (volume : Measure ℝ) = ENNReal.ofReal c • volume := by
    rw [Real.map_volume_mul_left (inv_pos.mpr hc).ne', inv_inv, abs_of_pos hc]
  rw [← lintegral_map hg (measurable_const_mul c⁻¹), hmap, lintegral_smul_measure, smul_eq_mul]

private lemma integrable_gaussian_real {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) volume := by
  have h0 := integrable_cexp_quadratic (b := (c : ℂ)) (by simpa using hc) 0 0
  have heq : (fun x : ℝ ↦ ‖Complex.exp (-(c : ℂ) * (x : ℂ) ^ 2 + 0 * x + 0)‖) =
      fun x : ℝ ↦ Real.exp (-c * x ^ 2) := by
    ext x
    rw [add_zero, zero_mul, add_zero, show -(c : ℂ) * (x : ℂ) ^ 2 =
      ((-c * x ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
  exact heq ▸ h0.norm

private lemma integrable_prod_charFun_gaussian
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Integrable (fun p : ℝ × ℝ ↦
      ‖charFun μ (L (equivEuclideanFinTwoProd.symm p))‖ ^ 2 *
        Real.exp (-(c₁ * p.1 ^ 2 + c₂ * p.2 ^ 2))) volume := by
  have heq_cont : Continuous (equivEuclideanFinTwoProd.symm : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (Homeomorph.piFinTwo (fun _ ↦ ℝ)).symm.continuous
  have hchar_cont : Continuous fun p : ℝ × ℝ ↦
      ‖charFun μ (L (equivEuclideanFinTwoProd.symm p))‖ ^ 2 :=
    ((continuous_charFun (μ := μ)).comp (L.continuous.comp heq_cont)).norm.pow 2
  have hexp_cont : Continuous fun p : ℝ × ℝ ↦
      Real.exp (-(c₁ * p.1 ^ 2 + c₂ * p.2 ^ 2)) :=
    Real.continuous_exp.comp (Continuous.neg
      ((continuous_const.mul (continuous_fst.pow 2)).add
        (continuous_const.mul (continuous_snd.pow 2))))
  refine ((integrable_gaussian_real hc₁).mul_prod (integrable_gaussian_real hc₂)).mono'
    (hchar_cont.mul hexp_cont).aestronglyMeasurable (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have h1 : ‖charFun μ (L (equivEuclideanFinTwoProd.symm (x, y)))‖ ^ 2 ≤ 1 := by
    have := norm_charFun_le_one (μ := μ) (L (equivEuclideanFinTwoProd.symm (x, y)))
    nlinarith [norm_nonneg (charFun μ (L (equivEuclideanFinTwoProd.symm (x, y))))]
  calc ‖charFun μ (L (equivEuclideanFinTwoProd.symm (x, y)))‖ ^ 2 *
        Real.exp (-(c₁ * x ^ 2 + c₂ * y ^ 2))
      ≤ 1 * Real.exp (-(c₁ * x ^ 2 + c₂ * y ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-c₁ * x ^ 2) * Real.exp (-c₂ * y ^ 2) := by
        rw [one_mul, ← Real.exp_add]; congr 1; ring

private noncomputable def anisotropicScaleCLM (δ₁ δ₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toLinearMap :=
      { toFun := fun z ↦
          WithLp.toLp 2 (fun i : Fin 2 ↦
            if i = 0 then Real.sqrt Real.pi / δ₁ * z 0 else Real.sqrt Real.pi / δ₂ * z 1)
        map_add' := fun z w ↦ by
          ext i
          fin_cases i <;> simp [mul_add]
        map_smul' := fun r z ↦ by
          ext i
          fin_cases i <;> simp [mul_left_comm] }
    cont := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
      · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) }

private lemma anisotropicScaleCLM_zero (δ₁ δ₂ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    anisotropicScaleCLM δ₁ δ₂ z 0 = Real.sqrt Real.pi / δ₁ * z 0 :=
  rfl

private lemma anisotropicScaleCLM_one (δ₁ δ₂ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    anisotropicScaleCLM δ₁ δ₂ z 1 = Real.sqrt Real.pi / δ₂ * z 1 := by
  simp [anisotropicScaleCLM]

private lemma inner_anisotropicScaleCLM (δ₁ δ₂ : ℝ) (x η : EuclideanSpace ℝ (Fin 2)) :
    ⟪anisotropicScaleCLM δ₁ δ₂ x, η⟫_ℝ = ⟪x, anisotropicScaleCLM δ₁ δ₂ η⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [anisotropicScaleCLM_zero, anisotropicScaleCLM_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma anisotropicScaleCLM_phys_eq
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (δ₁ δ₂ : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ∫ y : EuclideanSpace ℝ (Fin 2),
      Real.exp (-‖x - y‖ ^ 2 / (4 * (1 / 4 : ℝ))) ∂(μ.map (anisotropicScaleCLM δ₁ δ₂))
        ∂(μ.map (anisotropicScaleCLM δ₁ δ₂))) =
    ∫ z : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
      Real.exp (-Real.pi * (z 0 - w 0) ^ 2 / δ₁ ^ 2 -
        Real.pi * (z 1 - w 1) ^ 2 / δ₂ ^ 2) ∂μ ∂μ := by
  let T := anisotropicScaleCLM δ₁ δ₂
  change (∫ x : EuclideanSpace ℝ (Fin 2), ∫ y : EuclideanSpace ℝ (Fin 2),
      Real.exp (-‖x - y‖ ^ 2 / (4 * (1 / 4 : ℝ))) ∂(μ.map T) ∂(μ.map T)) = _
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∫ y : EuclideanSpace ℝ (Fin 2),
        Real.exp (-‖x - y‖ ^ 2 / (4 * (1 / 4 : ℝ))) ∂(μ.map T)) =
      ∫ w : EuclideanSpace ℝ (Fin 2), Real.exp (-‖x - T w‖ ^ 2 / (4 * (1 / 4 : ℝ))) ∂μ :=
    fun x ↦ integral_map T.continuous.aemeasurable
      (Real.continuous_exp.comp (Continuous.div_const
        (Continuous.neg ((continuous_const.sub continuous_id).norm.pow 2)) _)).aestronglyMeasurable
  simp_rw [hinner]
  have houter_cont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∫ w : EuclideanSpace ℝ (Fin 2), Real.exp (-‖x - T w‖ ^ 2 / (4 * (1 / 4 : ℝ))) ∂μ := by
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun x ↦ (Real.continuous_exp.comp (Continuous.div_const
        (Continuous.neg ((continuous_const.sub T.continuous).norm.pow 2)) _)).aestronglyMeasurable)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
      (integrable_const 1)
      (Eventually.of_forall fun w ↦ Real.continuous_exp.comp (Continuous.div_const
        (Continuous.neg ((continuous_id.sub continuous_const).norm.pow 2)) _))
  rw [integral_map T.continuous.aemeasurable houter_cont.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z ↦
    integral_congr_ae (Eventually.of_forall fun w ↦ ?_))
  dsimp only
  congr 1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, T, anisotropicScaleCLM_zero, anisotropicScaleCLM_one,
    Real.norm_eq_abs, sq_abs]
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [show (4 * (1 / 4 : ℝ)) = 1 by norm_num, div_one]
  calc -((Real.sqrt Real.pi / δ₁ * z 0 - Real.sqrt Real.pi / δ₁ * w 0) ^ 2 +
          (Real.sqrt Real.pi / δ₂ * z 1 - Real.sqrt Real.pi / δ₂ * w 1) ^ 2)
      = -(Real.sqrt Real.pi ^ 2 * (z 0 - w 0) ^ 2 / δ₁ ^ 2 +
          Real.sqrt Real.pi ^ 2 * (z 1 - w 1) ^ 2 / δ₂ ^ 2) := by ring
    _ = -Real.pi * (z 0 - w 0) ^ 2 / δ₁ ^ 2 - Real.pi * (z 1 - w 1) ^ 2 / δ₂ ^ 2 := by
        rw [hsqpi]; ring

private lemma anisotropicScaleCLM_freq_eq
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    (∫ η : EuclideanSpace ℝ (Fin 2),
      ‖charFun (μ.map (anisotropicScaleCLM δ₁ δ₂)) η‖ ^ 2 *
        Real.exp (-(1 / 4 : ℝ) * ‖η‖ ^ 2)) =
    (4 * Real.pi * (δ₁ * δ₂)) * ∫ ξ : EuclideanSpace ℝ (Fin 2),
      ‖fourierMeasure μ ξ‖ ^ 2 *
        Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2)) := by
  let T := anisotropicScaleCLM δ₁ δ₂
  have hchar_map : ∀ η : EuclideanSpace ℝ (Fin 2),
      charFun (μ.map T) η = charFun μ (T η) := fun η ↦ by
    rw [charFun_apply, charFun_apply]
    change ∫ y, Complex.exp ((⟪y, η⟫_ℝ : ℂ) * Complex.I) ∂(μ.map T) = _
    have hint_meas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp ((⟪y, η⟫_ℝ : ℂ) * Complex.I))
        (μ.map T) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    rw [integral_map T.continuous.aemeasurable hint_meas]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [inner_anisotropicScaleCLM])
  let G : ℝ × ℝ → ℝ := fun p ↦
    ‖charFun μ (T (equivEuclideanFinTwoProd.symm p))‖ ^ 2 *
      Real.exp (-((1 / 4 : ℝ) * p.1 ^ 2 + (1 / 4 : ℝ) * p.2 ^ 2))
  have hG_int : Integrable G volume :=
    integrable_prod_charFun_gaussian μ T (by norm_num) (by norm_num)
  let a₁ : ℝ := -2 * Real.sqrt Real.pi * δ₁
  let a₂ : ℝ := -2 * Real.sqrt Real.pi * δ₂
  have ha₁_abs : |a₁| = 2 * Real.sqrt Real.pi * δ₁ := by
    dsimp only [a₁]
    rw [show -2 * Real.sqrt Real.pi * δ₁ = -(2 * Real.sqrt Real.pi * δ₁) by ring, abs_neg,
      abs_of_pos (by positivity)]
  have ha₂_abs : |a₂| = 2 * Real.sqrt Real.pi * δ₂ := by
    dsimp only [a₂]
    rw [show -2 * Real.sqrt Real.pi * δ₂ = -(2 * Real.sqrt Real.pi * δ₂) by ring, abs_neg,
      abs_of_pos (by positivity)]
  have ha₁_ne : a₁ ≠ 0 := by simp [a₁, Real.sqrt_ne_zero'.mpr Real.pi_pos, hδ₁.ne']
  have ha₂_ne : a₂ ≠ 0 := by simp [a₂, Real.sqrt_ne_zero'.mpr Real.pi_pos, hδ₂.ne']
  have hT_scale : ∀ ξ₀ ξ₁ : ℝ,
      T (equivEuclideanFinTwoProd.symm (a₁ * ξ₀, a₂ * ξ₁)) =
        -(2 * Real.pi) • equivEuclideanFinTwoProd.symm (ξ₀, ξ₁) := fun ξ₀ ξ₁ ↦ by
    ext i
    fin_cases i
    · change (anisotropicScaleCLM δ₁ δ₂ (equivEuclideanFinTwoProd.symm (a₁ * ξ₀, a₂ * ξ₁))) 0 =
        (-(2 * Real.pi) • equivEuclideanFinTwoProd.symm (ξ₀, ξ₁)) 0
      rw [anisotropicScaleCLM_zero, equivEuclideanFinTwoProd_symm_zero, PiLp.smul_apply,
        smul_eq_mul, equivEuclideanFinTwoProd_symm_zero]
      dsimp only [a₁]
      field_simp [hδ₁.ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring
    · change (anisotropicScaleCLM δ₁ δ₂ (equivEuclideanFinTwoProd.symm (a₁ * ξ₀, a₂ * ξ₁))) 1 =
        (-(2 * Real.pi) • equivEuclideanFinTwoProd.symm (ξ₀, ξ₁)) 1
      rw [anisotropicScaleCLM_one, equivEuclideanFinTwoProd_symm_one, PiLp.smul_apply,
        smul_eq_mul, equivEuclideanFinTwoProd_symm_one]
      dsimp only [a₂]
      field_simp [hδ₂.ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -(2 * Real.pi) • ContinuousLinearMap.id ℝ _
  let H : ℝ × ℝ → ℝ := fun p ↦
    ‖charFun μ (L₀ (equivEuclideanFinTwoProd.symm p))‖ ^ 2 *
      Real.exp (-((Real.pi * δ₁ ^ 2) * p.1 ^ 2 + (Real.pi * δ₂ ^ 2) * p.2 ^ 2))
  have hG_eq_H : ∀ ξ₀ ξ₁ : ℝ, G (a₁ * ξ₀, a₂ * ξ₁) = H (ξ₀, ξ₁) := fun ξ₀ ξ₁ ↦ by
    dsimp only [G, H, L₀]
    rw [hT_scale, smul_apply, ContinuousLinearMap.id_apply]
    congr 2
    dsimp only [a₁, a₂]
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    calc -((1 / 4 : ℝ) * (-2 * Real.sqrt Real.pi * δ₁ * ξ₀) ^ 2 +
            (1 / 4 : ℝ) * (-2 * Real.sqrt Real.pi * δ₂ * ξ₁) ^ 2)
        = -(Real.sqrt Real.pi ^ 2 * (δ₁ ^ 2 * ξ₀ ^ 2 + δ₂ ^ 2 * ξ₁ ^ 2)) := by ring
      _ = -((Real.pi * δ₁ ^ 2) * ξ₀ ^ 2 + (Real.pi * δ₂ ^ 2) * ξ₁ ^ 2) := by rw [hsq]; ring
  have hH_int : Integrable H volume :=
    integrable_prod_charFun_gaussian μ L₀
      (mul_pos Real.pi_pos (sq_pos_of_pos hδ₁)) (mul_pos Real.pi_pos (sq_pos_of_pos hδ₂))
  have h1 : (∫ η : EuclideanSpace ℝ (Fin 2),
        ‖charFun (μ.map T) η‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖η‖ ^ 2)) =
      ∫ p : ℝ × ℝ, G p := by
    rw [← measurePreserving_equivEuclideanFinTwoProd.map_eq, integral_map_equiv]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [G]
    rw [hchar_map, equivEuclideanFinTwoProd.symm_apply_apply, equivEuclideanFinTwoProd_apply_fst,
      equivEuclideanFinTwoProd_apply_snd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    congr 2; ring
  have h2 : (∫ p : ℝ × ℝ, G p) = (4 * Real.pi * (δ₁ * δ₂)) * ∫ p : ℝ × ℝ, H p := by
    rw [Measure.volume_eq_prod] at hG_int hH_int ⊢
    rw [integral_prod G hG_int, integral_prod H hH_int]
    simp_rw [real_integral_eq_abs_mul_integral_mul_left (fun y ↦ G (_, y)) ha₂_ne,
      integral_const_mul]
    rw [real_integral_eq_abs_mul_integral_mul_left (fun x ↦ ∫ ξ₁ : ℝ, G (x, a₂ * ξ₁)) ha₁_ne,
      ha₁_abs, ha₂_abs]
    have hsub : (∫ ξ₀ : ℝ, ∫ ξ₁ : ℝ, G (a₁ * ξ₀, a₂ * ξ₁)) =
        ∫ ξ₀ : ℝ, ∫ ξ₁ : ℝ, H (ξ₀, ξ₁) :=
      integral_congr_ae (Eventually.of_forall fun ξ₀ ↦
        integral_congr_ae (Eventually.of_forall fun ξ₁ ↦ hG_eq_H ξ₀ ξ₁))
    rw [hsub]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc (2 * Real.sqrt Real.pi * δ₂) * ((2 * Real.sqrt Real.pi * δ₁) *
          ∫ ξ₀ : ℝ, ∫ ξ₁ : ℝ, H (ξ₀, ξ₁))
        = (4 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * (δ₁ * δ₂)) *
          ∫ ξ₀ : ℝ, ∫ ξ₁ : ℝ, H (ξ₀, ξ₁) := by ring
      _ = (4 * Real.pi * (δ₁ * δ₂)) * ∫ ξ₀ : ℝ, ∫ ξ₁ : ℝ, H (ξ₀, ξ₁) := by rw [hsq]
  have h3 : (∫ p : ℝ × ℝ, H p) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖fourierMeasure μ ξ‖ ^ 2 *
        Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2)) := by
    rw [← measurePreserving_equivEuclideanFinTwoProd.map_eq, integral_map_equiv]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [H, L₀]
    rw [smul_apply, ContinuousLinearMap.id_apply, equivEuclideanFinTwoProd.symm_apply_apply,
      ← fourierMeasure_eq_charFun, equivEuclideanFinTwoProd_apply_fst,
      equivEuclideanFinTwoProd_apply_snd]
    congr 2; ring
  rw [h1, h2, h3]

/-- Anisotropic 2D Gaussian heat-kernel Plancherel identity obtained by pushing `μ` forward
under the coordinate rescaling `(z₀, z₁) ↦ (√π z₀ / δ₁, √π z₁ / δ₂)` and applying
`integral_charFun_norm_sq_mul_exp_eq` at `t = 1 / 4`. -/
private lemma integral_anisotropic_gaussian_fourier_eq
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    (∫ z : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
        Real.exp (-Real.pi * (z 0 - w 0) ^ 2 / δ₁ ^ 2 -
          Real.pi * (z 1 - w 1) ^ 2 / δ₂ ^ 2) ∂μ ∂μ) =
      (δ₁ * δ₂) * ∫ ξ : EuclideanSpace ℝ (Fin 2),
        ‖fourierMeasure μ ξ‖ ^ 2 *
          Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2)) := by
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := μ.map (anisotropicScaleCLM δ₁ δ₂)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (anisotropicScaleCLM δ₁ δ₂).continuous.aemeasurable).mpr inferInstance
  have hpl := integral_charFun_norm_sq_mul_exp_eq ν (t := (1 / 4 : ℝ)) (by norm_num)
  have hpref : (Real.pi / (1 / 4 : ℝ)) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) =
      4 * Real.pi := by
    rw [finrank_euclideanSpace_fin]; norm_num; ring
  rw [hpref] at hpl
  have hmul : (4 * Real.pi) *
      (∫ z : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
        Real.exp (-Real.pi * (z 0 - w 0) ^ 2 / δ₁ ^ 2 -
          Real.pi * (z 1 - w 1) ^ 2 / δ₂ ^ 2) ∂μ ∂μ) =
      (4 * Real.pi) * ((δ₁ * δ₂) * ∫ ξ : EuclideanSpace ℝ (Fin 2),
        ‖fourierMeasure μ ξ‖ ^ 2 *
          Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2))) := by
    calc (4 * Real.pi) *
          (∫ z : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
            Real.exp (-Real.pi * (z 0 - w 0) ^ 2 / δ₁ ^ 2 -
              Real.pi * (z 1 - w 1) ^ 2 / δ₂ ^ 2) ∂μ ∂μ)
        = (4 * Real.pi) * ∫ x : EuclideanSpace ℝ (Fin 2), ∫ y : EuclideanSpace ℝ (Fin 2),
            Real.exp (-‖x - y‖ ^ 2 / (4 * (1 / 4 : ℝ))) ∂ν ∂ν := by
            rw [anisotropicScaleCLM_phys_eq]
      _ = ∫ η : EuclideanSpace ℝ (Fin 2),
            ‖charFun ν η‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖η‖ ^ 2) := hpl.symm
      _ = (4 * Real.pi * (δ₁ * δ₂)) * ∫ ξ : EuclideanSpace ℝ (Fin 2),
            ‖fourierMeasure μ ξ‖ ^ 2 *
              Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2)) :=
            anisotropicScaleCLM_freq_eq μ hδ₁ hδ₂
      _ = (4 * Real.pi) * ((δ₁ * δ₂) * ∫ ξ : EuclideanSpace ℝ (Fin 2),
            ‖fourierMeasure μ ξ‖ ^ 2 *
              Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2))) := by rw [mul_assoc]
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) hmul

private lemma lintegral_one_add_sq_rpow_lt_top {β : ℝ} (hβ : 1 < β) :
    ∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-β / 2)) < ⊤ := by
  let S₁ : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hS₁ : MeasurableSet S₁ := measurableSet_Icc
  rw [← lintegral_add_compl _ hS₁]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hbd : ∫⁻ s in S₁, ENNReal.ofReal ((1 + s ^ 2) ^ (-β / 2)) ≤ ∫⁻ _ in S₁, (1 : ℝ≥0∞) := by
      refine setLIntegral_mono' hS₁ fun s _ ↦ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ?_
      rw [show (-β / 2 : ℝ) = -(β / 2) by ring, Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀
        (Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg s)) (by positivity))
    refine hbd.trans_lt ?_
    rw [setLIntegral_const, one_mul, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  · have hcompl : S₁ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
      ext x
      simp only [S₁, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]
    have hbd : ∫⁻ s in S₁ᶜ, ENNReal.ofReal ((1 + s ^ 2) ^ (-β / 2)) ≤
        ∫⁻ s in S₁ᶜ, ENNReal.ofReal (|s| ^ (-β)) := by
      refine setLIntegral_mono' hS₁.compl fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
      have hs1 : 1 < |s| := by
        rw [hcompl] at hs
        rcases hs with h | h
        · rw [abs_of_neg (by linarith [Set.mem_Iio.mp h])]; linarith [Set.mem_Iio.mp h]
        · rw [abs_of_pos (by linarith [Set.mem_Ioi.mp h])]; exact Set.mem_Ioi.mp h
      have hs_pos : 0 < |s| := zero_lt_one.trans hs1
      have hsq : |s| ^ 2 ≤ 1 + s ^ 2 := by rw [sq_abs]; linarith
      rw [show (-β / 2 : ℝ) = -(β / 2) by ring, Real.rpow_neg (by positivity),
        Real.rpow_neg hs_pos.le]
      refine inv_anti₀ (by positivity) ?_
      calc |s| ^ β = (|s| ^ (2 : ℝ)) ^ (β / 2) := by
            rw [← Real.rpow_mul hs_pos.le]; congr 1; ring
        _ = (|s| ^ 2) ^ (β / 2) := by rw [Real.rpow_two]
        _ ≤ (1 + s ^ 2) ^ (β / 2) := Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)
    have hint1 : IntegrableOn (fun s : ℝ ↦ s ^ (-β)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
    have hpos : ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (|s| ^ (-β)) < ⊤ := by
      have hcon : ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (|s| ^ (-β)) =
          ∫⁻ s in Set.Ioi (1 : ℝ), ‖s ^ (-β)‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        rw [abs_of_pos (zero_lt_one.trans hs), ← ofReal_norm,
          Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hs).le _)]
      exact hcon ▸ hint1.2
    have hneg : ∫⁻ s in Set.Iio (-1 : ℝ), ENNReal.ofReal (|s| ^ (-β)) < ⊤ := by
      have hpre : Neg.neg ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
        constructor <;> intro h <;> linarith
      have hmap : Measure.map Neg.neg (volume.restrict (Set.Iio (-1 : ℝ))) =
          volume.restrict (Set.Ioi 1) := by
        rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Ioi,
          Measure.map_neg_eq_self]
      rw [← hmap, lintegral_map (continuous_abs.measurable.pow_const _).ennreal_ofReal
        measurable_neg] at hpos
      simpa only [Function.comp_apply, abs_neg] using hpos
    refine hbd.trans_lt ?_
    rw [hcompl]
    exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hneg, hpos⟩)

private lemma lintegral_abs_rpow_mul_exp_lt_top {β : ℝ} (hβ1 : 1 ≤ β) (hβ2 : β < 2) :
    ∫⁻ u : ℝ, ENNReal.ofReal (|u| ^ (1 - β) * Real.exp (-Real.pi * u ^ 2)) < ⊤ := by
  let S₁ : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hS₁ : MeasurableSet S₁ := measurableSet_Icc
  rw [← lintegral_add_compl _ hS₁]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hbd : ∫⁻ u in S₁, ENNReal.ofReal (|u| ^ (1 - β) * Real.exp (-Real.pi * u ^ 2)) ≤
        ∫⁻ u in S₁, ENNReal.ofReal (|u| ^ (1 - β)) := by
      refine setLIntegral_mono' hS₁ fun u _ ↦ ENNReal.ofReal_le_ofReal ?_
      exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg u]))
    have hint01 : IntegrableOn (fun u : ℝ ↦ u ^ (1 - β)) (Set.Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    have h01 : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|u| ^ (1 - β)) < ⊤ := by
      have hcon : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|u| ^ (1 - β)) =
          ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖u ^ (1 - β)‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [abs_of_pos hu.1, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
      exact hcon ▸ hint01.2
    have hneg01 : ∫⁻ u in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal (|u| ^ (1 - β)) < ⊤ := by
      have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
      have hmap : Measure.map Neg.neg (volume.restrict (Set.Ioo (-1 : ℝ) 0)) =
          volume.restrict (Set.Ioo 0 1) := by
        rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Ioo,
          Measure.map_neg_eq_self]
      rw [← hmap, lintegral_map (continuous_abs.measurable.pow_const _).ennreal_ofReal
        measurable_neg] at h01
      simpa only [Function.comp_apply, abs_neg] using h01
    have hcov : S₁ ⊆ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 ∪ {(-1 : ℝ), 0, 1} := by
      intro x hx
      rcases eq_or_ne x (-1) with rfl | h1; · exact Or.inr (by simp)
      rcases eq_or_ne x 0 with rfl | h0; · exact Or.inr (by simp)
      rcases eq_or_ne x 1 with rfl | h2; · exact Or.inr (by simp)
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · exact Or.inl (Or.inl ⟨lt_of_le_of_ne hx.1 h1.symm, hneg⟩)
      · exact Or.inl (Or.inr ⟨hpos, lt_of_le_of_ne hx.2 h2⟩)
    have hfin : ∫⁻ u in ({(-1 : ℝ), 0, 1} : Set ℝ), ENNReal.ofReal (|u| ^ (1 - β)) = 0 := by
      rw [Measure.restrict_eq_zero.mpr (Set.Finite.measure_zero (Set.toFinite _) volume),
        lintegral_zero_measure]
    refine hbd.trans_lt ((lintegral_mono_set hcov).trans_lt ?_)
    refine (lintegral_union_le _ _ _).trans_lt ?_
    rw [hfin, add_zero]
    exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hneg01, h01⟩)
  · have hbd : ∫⁻ u in S₁ᶜ, ENNReal.ofReal (|u| ^ (1 - β) * Real.exp (-Real.pi * u ^ 2)) ≤
        ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-Real.pi * u ^ 2)) := by
      refine (setLIntegral_mono' hS₁.compl fun u hu ↦ ENNReal.ofReal_le_ofReal ?_).trans
        (setLIntegral_le_lintegral _ _)
      have hu1 : 1 < |u| := by
        simp only [S₁, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu
        rcases hu with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h
      have hpow1 : |u| ^ (1 - β) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hu1.le (sub_nonpos.mpr hβ1)
        rwa [Real.one_rpow] at h
      exact mul_le_of_le_one_left (Real.exp_pos _).le hpow1
    have hcon : (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-Real.pi * u ^ 2))) =
        ∫⁻ u : ℝ, ‖Real.exp (-Real.pi * u ^ 2)‖ₑ := by
      refine lintegral_congr fun u ↦ ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hbd.trans_lt (hcon ▸ (integrable_gaussian_real Real.pi_pos).2)

private lemma anisotropic_gaussian_fourier_upper_bound
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    {C β β' δ₁ δ₂ : ℝ} (hC : 0 < C) (hβ'1 : 1 < β') (hβ'β : β' ≤ β)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hdec : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ‖fourierMeasure μ ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-β / 2)) :
    ENNReal.ofReal (δ₂ * ∫ ξ : EuclideanSpace ℝ (Fin 2),
        ‖fourierMeasure μ ξ‖ ^ 2 *
          Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2))) ≤
      ENNReal.ofReal (C ^ 2 * δ₂ ^ (β' - 1)) *
        (∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-β' / 2))) *
        (∫⁻ u : ℝ, ENNReal.ofReal (|u| ^ (1 - β') * Real.exp (-Real.pi * u ^ 2))) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    ‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2))
  have hF_nn : 0 ≤ᵐ[volume] F :=
    Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hF_int : Integrable F volume := by
    let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      -(2 * Real.pi) • ContinuousLinearMap.id ℝ _
    have hH_int := integrable_prod_charFun_gaussian μ L₀
      (mul_pos Real.pi_pos (sq_pos_of_pos hδ₁)) (mul_pos Real.pi_pos (sq_pos_of_pos hδ₂))
    have hmap_int := (measurePreserving_equivEuclideanFinTwoProd.integrable_comp_emb
      equivEuclideanFinTwoProd.measurableEmbedding).mpr hH_int
    refine hmap_int.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F, L₀, Function.comp_apply]
    rw [smul_apply, ContinuousLinearMap.id_apply, equivEuclideanFinTwoProd.symm_apply_apply,
      ← fourierMeasure_eq_charFun, equivEuclideanFinTwoProd_apply_fst,
      equivEuclideanFinTwoProd_apply_snd]
    congr 2; ring
  rw [ENNReal.ofReal_mul hδ₂.le, ofReal_integral_eq_lintegral_ofReal hF_int hF_nn]
  have hae_ne0 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2) ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    have hset : {ξ : EuclideanSpace ℝ (Fin 2) | ¬ ξ ≠ 0} = {0} := by ext ξ; simp
    rw [hset]
    exact measure_singleton 0
  have hle_lint :
      ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (F ξ) ≤
      ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (C ^ 2 *
        (ξ 0 ^ 2 + ξ 1 ^ 2) ^ (-β' / 2) * Real.exp (-Real.pi * δ₂ ^ 2 * ξ 1 ^ 2)) := by
    refine lintegral_mono_ae (hae_ne0.mono fun ξ hξ ↦ ENNReal.ofReal_le_ofReal ?_)
    dsimp only [F]
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hξ_sq : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hdec' : ‖fourierMeasure μ ξ‖ ^ 2 ≤ C ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) ^ (-β' / 2) := by
      have h1 : ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β' / 2) := by
        refine (hdec ξ).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        have h1ξ : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
        have hstep1 : (1 + ‖ξ‖) ^ (-β / 2) ≤ (1 + ‖ξ‖) ^ (-β' / 2) :=
          Real.rpow_le_rpow_of_exponent_le h1ξ (by linarith)
        have hstep2 : (1 + ‖ξ‖) ^ (-β' / 2) ≤ ‖ξ‖ ^ (-β' / 2) := by
          rw [show (-β' / 2 : ℝ) = -(β' / 2) by ring, Real.rpow_neg (by positivity),
            Real.rpow_neg hξ_pos.le]
          exact inv_anti₀ (by positivity)
            (Real.rpow_le_rpow hξ_pos.le (by linarith) (by positivity))
        exact hstep1.trans hstep2
      calc ‖fourierMeasure μ ξ‖ ^ 2
          ≤ (C * ‖ξ‖ ^ (-β' / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C ^ 2 * (‖ξ‖ ^ (-β' / 2)) ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]
        _ = C ^ 2 * ‖ξ‖ ^ (-β') := by rw [← Real.rpow_mul hξ_pos.le]; ring_nf
        _ = C ^ 2 * (‖ξ‖ ^ (2 : ℝ)) ^ (-β' / 2) := by
            rw [← Real.rpow_mul hξ_pos.le]; congr 2; ring
        _ = C ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) ^ (-β' / 2) := by rw [Real.rpow_two, hξ_sq]
    have hexp_le : Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2)) ≤
        Real.exp (-Real.pi * δ₂ ^ 2 * ξ 1 ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h0 : 0 ≤ Real.pi * δ₁ ^ 2 * ξ 0 ^ 2 := by positivity
      linarith
    exact mul_le_mul hdec' hexp_le (Real.exp_pos _).le (by positivity)
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (C ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (-β' / 2) *
      Real.exp (-Real.pi * δ₂ ^ 2 * p.2 ^ 2))
  have hG_meas : Measurable G :=
    ((measurable_const.mul
      (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).pow_const _)).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_snd.pow_const 2)))).ennreal_ofReal
  have hmap_prod :
      (∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (C ^ 2 *
        (ξ 0 ^ 2 + ξ 1 ^ 2) ^ (-β' / 2) * Real.exp (-Real.pi * δ₂ ^ 2 * ξ 1 ^ 2))) =
      ∫⁻ y : ℝ, ∫⁻ x : ℝ, G (x, y) := by
    have h1 :
        (∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (C ^ 2 *
          (ξ 0 ^ 2 + ξ 1 ^ 2) ^ (-β' / 2) * Real.exp (-Real.pi * δ₂ ^ 2 * ξ 1 ^ 2))) =
        ∫⁻ p : ℝ × ℝ, G p := by
      rw [← measurePreserving_equivEuclideanFinTwoProd.map_eq, lintegral_map hG_meas
        equivEuclideanFinTwoProd.measurable]
      exact lintegral_congr fun ξ ↦ by
        dsimp only [G]
        rw [equivEuclideanFinTwoProd_apply_fst, equivEuclideanFinTwoProd_apply_snd]
    rw [h1, Measure.volume_eq_prod, lintegral_prod_symm G hG_meas.aemeasurable]
  let J : ℝ≥0∞ := ∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-β' / 2))
  let I : ℝ≥0∞ := ∫⁻ u : ℝ, ENNReal.ofReal (|u| ^ (1 - β') * Real.exp (-Real.pi * u ^ 2))
  have hae_y : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff]
    have : {y : ℝ | ¬ y ≠ 0} = {0} := by ext y; simp
    rw [this, measure_singleton]
  have hinner_eq : ∀ᵐ y : ℝ ∂volume,
      (∫⁻ x : ℝ, G (x, y)) =
        ENNReal.ofReal (C ^ 2) * J *
          ENNReal.ofReal (|y| ^ (1 - β') * Real.exp (-Real.pi * δ₂ ^ 2 * y ^ 2)) := by
    refine hae_y.mono fun y hy ↦ ?_
    have hy_pos : 0 < |y| := abs_pos.mpr hy
    have hpull : (∫⁻ x : ℝ, G (x, y)) =
        ENNReal.ofReal (C ^ 2 * Real.exp (-Real.pi * δ₂ ^ 2 * y ^ 2)) *
          ∫⁻ x : ℝ, ENNReal.ofReal ((x ^ 2 + y ^ 2) ^ (-β' / 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x ↦ by
        dsimp only [G]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hscale_x : (∫⁻ x : ℝ, ENNReal.ofReal ((x ^ 2 + y ^ 2) ^ (-β' / 2))) =
        ENNReal.ofReal (|y| ^ (1 - β')) * J := by
      have heq_x : (fun x : ℝ ↦ ENNReal.ofReal ((x ^ 2 + y ^ 2) ^ (-β' / 2))) =
          fun x : ℝ ↦ ENNReal.ofReal (|y| ^ (-β')) *
            ENNReal.ofReal ((1 + (|y|⁻¹ * x) ^ 2) ^ (-β' / 2)) := by
        ext x
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _)]
        congr 1
        have hfac : x ^ 2 + y ^ 2 = |y| ^ 2 * (1 + (|y|⁻¹ * x) ^ 2) := by
          rw [mul_add, mul_one, mul_pow, inv_pow, sq_abs]; field_simp [hy]; ring
        rw [hfac, Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_two |y|,
          ← Real.rpow_mul hy_pos.le]
        congr 2; ring
      have hg_meas : Measurable fun s : ℝ ↦ ENNReal.ofReal ((1 + s ^ 2) ^ (-β' / 2)) :=
        ((measurable_const.add (measurable_id.pow_const 2)).pow_const _).ennreal_ofReal
      rw [heq_x, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_comp_inv_mul_left hy_pos hg_meas, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _)]
      congr 2
      calc |y| ^ (-β') * |y| = |y| ^ (-β') * |y| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = |y| ^ (1 - β') := by rw [← Real.rpow_add hy_pos]; congr 1; ring
    rw [hpull, hscale_x, mul_assoc, mul_comm (ENNReal.ofReal (|y| ^ (1 - β'))),
      ← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul (sq_nonneg C),
      mul_assoc (ENNReal.ofReal (C ^ 2)), mul_comm (ENNReal.ofReal (Real.exp _)) J,
      ← mul_assoc (ENNReal.ofReal (C ^ 2)), mul_assoc _ (ENNReal.ofReal (Real.exp _)),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _)]
  have houter_eq : (∫⁻ y : ℝ, ∫⁻ x : ℝ, G (x, y)) =
      ENNReal.ofReal (C ^ 2) * J * (ENNReal.ofReal (δ₂ ^ (β' - 2)) * I) := by
    rw [lintegral_congr_ae hinner_eq, lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_one_add_sq_rpow_lt_top hβ'1).ne)]
    congr 1
    have hrew : (fun y : ℝ ↦
          ENNReal.ofReal (|y| ^ (1 - β') * Real.exp (-Real.pi * δ₂ ^ 2 * y ^ 2))) =
        fun y : ℝ ↦ ENNReal.ofReal (δ₂ ^ (β' - 1)) *
          ENNReal.ofReal (|δ₂ * y| ^ (1 - β') * Real.exp (-Real.pi * (δ₂ * y) ^ 2)) := by
      ext y
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hδ₂.le _)]
      congr 1
      have habs : |y| ^ (1 - β') = δ₂ ^ (β' - 1) * |δ₂ * y| ^ (1 - β') := by
        rw [abs_mul, abs_of_pos hδ₂, Real.mul_rpow hδ₂.le (abs_nonneg y), ← mul_assoc,
          ← Real.rpow_add hδ₂, show β' - 1 + (1 - β') = 0 by ring, Real.rpow_zero, one_mul]
      rw [habs, mul_assoc]
      congr 2; ring
    have hg_meas : Measurable
        fun u : ℝ ↦ ENNReal.ofReal (|u| ^ (1 - β') * Real.exp (-Real.pi * u ^ 2)) :=
      ((continuous_abs.measurable.pow_const _).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_id.pow_const 2)))).ennreal_ofReal
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hcomp := lintegral_comp_inv_mul_left (inv_pos.mpr hδ₂) hg_meas
    rw [inv_inv] at hcomp
    rw [hcomp, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ₂.le _)]
    congr 2
    calc δ₂ ^ (β' - 1) * δ₂⁻¹ = δ₂ ^ (β' - 1) * δ₂ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ = δ₂ ^ (β' - 2) := by rw [← Real.rpow_add hδ₂]; congr 1; ring
  have hpow_mul : δ₂ * δ₂ ^ (β' - 2) = δ₂ ^ (β' - 1) := by
    calc δ₂ * δ₂ ^ (β' - 2) = δ₂ ^ (1 : ℝ) * δ₂ ^ (β' - 2) := by rw [Real.rpow_one]
      _ = δ₂ ^ (β' - 1) := by rw [← Real.rpow_add hδ₂]; congr 1; ring
  calc ENNReal.ofReal δ₂ * ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (F ξ)
      ≤ ENNReal.ofReal δ₂ *
          ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (C ^ 2 *
            (ξ 0 ^ 2 + ξ 1 ^ 2) ^ (-β' / 2) * Real.exp (-Real.pi * δ₂ ^ 2 * ξ 1 ^ 2)) :=
        mul_le_mul_right hle_lint _
    _ = ENNReal.ofReal δ₂ *
          (ENNReal.ofReal (C ^ 2) * J * (ENNReal.ofReal (δ₂ ^ (β' - 2)) * I)) := by
        rw [hmap_prod, houter_eq]
    _ = (ENNReal.ofReal (C ^ 2) * (ENNReal.ofReal δ₂ * ENNReal.ofReal (δ₂ ^ (β' - 2)))) *
          J * I := by ring
    _ = ENNReal.ofReal (C ^ 2 * δ₂ ^ (β' - 1)) * J * I := by
        rw [← ENNReal.ofReal_mul hδ₂.le, hpow_mul, ← ENNReal.ofReal_mul (sq_nonneg C)]

private lemma anisotropic_gaussian_graph_lower_bound {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hμG : μ (euclideanGraphSet (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f t))
      (Set.Icc a b))ᶜ = 0)
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧
      Real.exp (-2 * Real.pi) / (b - a) ≤
        (1 / δ₁) * ∫ z : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
          Real.exp (-Real.pi * (z 0 - w 0) ^ 2 / δ₁ ^ 2 -
            Real.pi * (z 1 - w 1) ^ 2 / δ₂ ^ 2) ∂μ ∂μ := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ euclideanGraphPt t (WithLp.toLp 2 (fun _ : Fin 1 ↦ f t))
  let G : Set (EuclideanSpace ℝ (Fin 2)) :=
    euclideanGraphSet (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f t)) (Set.Icc a b)
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    continuous_euclideanGraphPt.comp_continuousOn <| continuousOn_id.prodMk <|
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun _ ↦ hf)
  have hG_meas : MeasurableSet G :=
    (isCompact_Icc.image_of_continuousOn hφ_cont).isClosed.measurableSet
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) δ₂ hδ₂
  have hba : 0 < b - a := sub_pos.mpr hab
  let N : ℕ := ⌈(b - a) / η⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let δ₁ : ℝ := (b - a) / N
  have hδ₁_pos : 0 < δ₁ := div_pos hba hN_real_pos
  have hδ₁_lt_η : δ₁ < η := by
    have h2 : (b - a) / η < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.le_ceil ((b - a) / η)]
    exact (div_lt_iff₀ hN_real_pos).mpr <| by
      calc b - a = ((b - a) / η) * η := (div_mul_cancel₀ _ hη.ne').symm
        _ < (N : ℝ) * η := mul_lt_mul_of_pos_right h2 hη
        _ = η * N := mul_comm _ _
  have hδ₁_end : a + (N : ℝ) * δ₁ = b := by
    dsimp only [δ₁]; rw [mul_div_cancel₀ _ hN_real_pos.ne']; ring
  let I : Fin N → Set ℝ := fun k ↦
    if (k : ℕ) + 1 = N then Set.Icc (a + (k : ℝ) * δ₁) b
    else Set.Ico (a + (k : ℝ) * δ₁) (a + ((k : ℝ) + 1) * δ₁)
  have hI_meas : ∀ k : Fin N, MeasurableSet (I k) := fun k ↦ by
    dsimp only [I]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
  have hI_sub_width : ∀ k : Fin N,
      I k ⊆ Set.Icc (a + (k : ℝ) * δ₁) (a + ((k : ℝ) + 1) * δ₁) := fun k t ht ↦ by
    dsimp only [I] at ht
    split_ifs at ht with hk
    · have hN_k : (k : ℝ) + 1 = N := by exact_mod_cast hk
      exact ⟨ht.1, ht.2.trans_eq (by rw [hN_k, hδ₁_end])⟩
    · exact ⟨ht.1, ht.2.le⟩
  have hI_disj : Pairwise fun j k ↦ Disjoint (I j) (I k) := fun j k hjk ↦
    Set.disjoint_left.mpr fun t htj htk ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
      · have hj_ne : (j : ℕ) + 1 ≠ N := Nat.ne_of_lt (lt_of_le_of_lt hlt k.isLt)
        dsimp only [I] at htj htk
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne] at htj
        have htk_lo : a + (k : ℝ) * δ₁ ≤ t := by split_ifs at htk <;> exact htk.1
        have hjk_le : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        linarith [htj.2, htk_lo, show a + ((j : ℝ) + 1) * δ₁ ≤ a + (k : ℝ) * δ₁ by gcongr]
      · have hk_ne : (k : ℕ) + 1 ≠ N := Nat.ne_of_lt (lt_of_le_of_lt hgt j.isLt)
        dsimp only [I] at htj htk
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne] at htk
        have htj_lo : a + (j : ℝ) * δ₁ ≤ t := by split_ifs at htj <;> exact htj.1
        have hkj_le : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
        linarith [htk.2, htj_lo, show a + ((k : ℝ) + 1) * δ₁ ≤ a + (j : ℝ) * δ₁ by gcongr]
  have hI_cov : Set.Icc a b ⊆ ⋃ k : Fin N, I k := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with htb | hlt
    · rw [htb]
      refine Set.mem_iUnion.mpr ⟨⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩, ?_⟩
      dsimp only [I]
      have hk1 : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h]
      have hcast : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      exact ⟨by calc a + ((N - 1 : ℕ) : ℝ) * δ₁ ≤ a + (N : ℝ) * δ₁ := by gcongr
        _ = b := hδ₁_end, le_rfl⟩
    · let m : ℕ := ⌊(t - a) / δ₁⌋₊
      have hm_lt : m < N := Nat.cast_lt.mp <|
        calc (m : ℝ) ≤ (t - a) / δ₁ := Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hδ₁_pos.le)
          _ < (b - a) / δ₁ := div_lt_div_of_pos_right (sub_lt_sub_right hlt a) hδ₁_pos
          _ = N := by dsimp only [δ₁]; field_simp [hba.ne']
      refine Set.mem_iUnion.mpr ⟨⟨m, hm_lt⟩, ?_⟩
      have hlo : a + (m : ℝ) * δ₁ ≤ t := by
        have hfl := (le_div_iff₀ hδ₁_pos).mp
          (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hδ₁_pos.le))
        linarith
      have hhi : t < a + ((m : ℝ) + 1) * δ₁ := by
        have hfl := (div_lt_iff₀ hδ₁_pos).mp (Nat.lt_floor_add_one ((t - a) / δ₁))
        linarith
      dsimp only [I]
      split_ifs <;> [exact ⟨hlo, hlt.le⟩; exact ⟨hlo, hhi⟩]
  let A : Fin N → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ G ∩ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ⁻¹' I k
  have hA_meas : ∀ k : Fin N, MeasurableSet (A k) := fun k ↦
    hG_meas.inter ((EuclideanSpace.proj 0).continuous.measurable (hI_meas k))
  have hA_disj : Pairwise fun j k ↦ Disjoint (A j) (A k) := fun j k hjk ↦
    (hI_disj hjk).preimage (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) |>.mono
      Set.inter_subset_right Set.inter_subset_right
  have hG_cov : G ⊆ ⋃ k : Fin N, A k := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hI_cov ht)
    exact Set.mem_iUnion.mpr ⟨k, ⟨t, ht, rfl⟩, by simpa [φ, euclideanGraphPt_zero] using hk⟩
  have hμ_G : μ G = 1 := by
    have hadd := measure_add_measure_compl (μ := μ) hG_meas
    rwa [hμG, add_zero, measure_univ] at hadd
  have hsum_ge_one : 1 ≤ ∑ k : Fin N, μ.real (A k) := by
    have hle : μ G ≤ μ (⋃ k : Fin N, A k) := measure_mono hG_cov
    rw [hμ_G, measure_iUnion hA_disj hA_meas, tsum_fintype] at hle
    have hne : (∑ k : Fin N, μ (A k)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      calc (∑ k : Fin N, μ (A k)) = μ (⋃ k : Fin N, A k) := by
            rw [measure_iUnion hA_disj hA_meas, tsum_fintype]
        _ ≤ 1 := prob_le_one
    have hto : (1 : ℝ) ≤ (∑ k : Fin N, μ (A k)).toReal :=
      ENNReal.toReal_one ▸ ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_sum fun k _ ↦ measure_ne_top μ (A k)] at hto
  have hcs : (1 : ℝ) / N ≤ ∑ k : Fin N, (μ.real (A k)) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun k ↦ μ.real (A k))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have hsq : (1 : ℝ) ≤ (N : ℝ) * ∑ k : Fin N, (μ.real (A k)) ^ 2 :=
      ((one_pow 2 : (1 : ℝ) ^ 2 = 1) ▸ pow_le_pow_left₀ zero_le_one hsum_ge_one 2).trans h1
    exact (div_le_iff₀ hN_real_pos).mpr (by linarith)
  let K : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    Real.exp (-Real.pi * (p.1 0 - p.2 0) ^ 2 / δ₁ ^ 2 -
      Real.pi * (p.1 1 - p.2 1) ^ 2 / δ₂ ^ 2)
  have hK_nn : ∀ p, 0 ≤ K p := fun p ↦ (Real.exp_pos _).le
  have hK_cont : Continuous K := Real.continuous_exp.comp <| Continuous.sub
    ((continuous_const.mul (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
      continuous_fst |>.sub ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
      continuous_snd)).pow 2)).div_const _)
    ((continuous_const.mul (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
      continuous_fst |>.sub ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
      continuous_snd)).pow 2)).div_const _)
  have hK_int : Integrable K (μ.prod μ) :=
    Integrable.of_bound hK_cont.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      dsimp only [K]; rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
        neg_mul, neg_div]
      linarith [show 0 ≤ Real.pi * (p.1 0 - p.2 0) ^ 2 / δ₁ ^ 2 by positivity,
        show 0 ≤ Real.pi * (p.1 1 - p.2 1) ^ 2 / δ₂ ^ 2 by positivity])
  have hK_lower : ∀ k : Fin N, ∀ z ∈ A k, ∀ w ∈ A k, Real.exp (-2 * Real.pi) ≤ K (z, w) := by
    rintro k _ ⟨⟨t, ht, rfl⟩, hzI⟩ _ ⟨⟨s, hs, rfl⟩, hwI⟩
    have htW := hI_sub_width k (by simpa [φ, euclideanGraphPt_zero] using hzI)
    have hsW := hI_sub_width k (by simpa [φ, euclideanGraphPt_zero] using hwI)
    have hts_abs : |t - s| ≤ δ₁ :=
      abs_le.mpr ⟨by linarith [htW.1, hsW.2], by linarith [htW.2, hsW.1]⟩
    have hfts : |f t - f s| ≤ δ₂ :=
      (hosc t ht s hs (Real.dist_eq t s ▸ hts_abs.trans_lt hδ₁_lt_η)).le
    have h0_sq : (φ t 0 - φ s 0) ^ 2 / δ₁ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hδ₁_pos)).mpr <| by
      simpa [φ, euclideanGraphPt_zero, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hts_abs 2
    have h1_sq : (φ t 1 - φ s 1) ^ 2 / δ₂ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hδ₂)).mpr <| by
      have h1_val : φ t 1 = f t := rfl
      have h2_val : φ s 1 = f s := rfl
      rw [h1_val, h2_val, ← sq_abs (f t - f s)]
      exact pow_le_pow_left₀ (abs_nonneg _) hfts 2
    change Real.exp (-2 * Real.pi) ≤
      Real.exp (-Real.pi * (φ t 0 - φ s 0) ^ 2 / δ₁ ^ 2 -
        Real.pi * (φ t 1 - φ s 1) ^ 2 / δ₂ ^ 2)
    refine Real.exp_le_exp.mpr ?_
    calc -2 * Real.pi = -Real.pi * 2 := by ring
      _ ≤ -Real.pi * ((φ t 0 - φ s 0) ^ 2 / δ₁ ^ 2 + (φ t 1 - φ s 1) ^ 2 / δ₂ ^ 2) :=
          mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr Real.pi_pos.le)
      _ = -Real.pi * (φ t 0 - φ s 0) ^ 2 / δ₁ ^ 2 -
            Real.pi * (φ t 1 - φ s 1) ^ 2 / δ₂ ^ 2 := by ring
  let B : Fin N → Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := fun k ↦ A k ×ˢ A k
  have hB_meas : ∀ k : Fin N, MeasurableSet (B k) := fun k ↦ (hA_meas k).prod (hA_meas k)
  have hB_disj : Pairwise fun j k ↦ Disjoint (B j) (B k) := fun j k hjk ↦
    Set.disjoint_left.mpr fun _ hpj hpk ↦ (Set.disjoint_left.mp (hA_disj hjk)) hpj.1 hpk.1
  have hsum_prod : (∑ k : Fin N, ∫ p in B k, K p ∂(μ.prod μ)) ≤ ∫ p, K p ∂(μ.prod μ) := by
    rw [← integral_biUnion_finset (Finset.univ : Finset (Fin N))
      (fun k _ ↦ hB_meas k) (fun j _ k _ hjk ↦ hB_disj hjk) (fun k _ ↦ hK_int.integrableOn)]
    exact setIntegral_le_integral hK_int (Eventually.of_forall hK_nn)
  have hterm_lower : ∀ k : Fin N,
      Real.exp (-2 * Real.pi) * (μ.real (A k)) ^ 2 ≤ ∫ p in B k, K p ∂(μ.prod μ) := fun k ↦ by
    have hprod_real : (μ.prod μ).real (B k) = (μ.real (A k)) ^ 2 := by
      simp only [B, Measure.real, Measure.prod_prod, ENNReal.toReal_mul, sq]
    calc Real.exp (-2 * Real.pi) * (μ.real (A k)) ^ 2
        = ∫ _ in B k, Real.exp (-2 * Real.pi) ∂(μ.prod μ) := by
          rw [← hprod_real, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ p in B k, K p ∂(μ.prod μ) :=
          setIntegral_mono_on integrableOn_const hK_int.integrableOn (hB_meas k) fun p hp ↦
            hK_lower k p.1 hp.1 p.2 hp.2
  have hdouble_lower : Real.exp (-2 * Real.pi) / N ≤
      ∫ z : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2), K (z, w) ∂μ ∂μ := by
    rw [← integral_prod K hK_int]
    calc Real.exp (-2 * Real.pi) / N
        = Real.exp (-2 * Real.pi) * (1 / N) := by ring
      _ ≤ Real.exp (-2 * Real.pi) * ∑ k : Fin N, (μ.real (A k)) ^ 2 :=
          mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
      _ = ∑ k : Fin N, Real.exp (-2 * Real.pi) * (μ.real (A k)) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin N, ∫ p in B k, K p ∂(μ.prod μ) := Finset.sum_le_sum fun k _ ↦ hterm_lower k
      _ ≤ ∫ p, K p ∂(μ.prod μ) := hsum_prod
  refine ⟨δ₁, hδ₁_pos, ?_⟩
  have hratio : Real.exp (-2 * Real.pi) / (b - a) = (1 / δ₁) * (Real.exp (-2 * Real.pi) / N) := by
    dsimp only [δ₁]; field_simp [hba.ne', hN_real_pos.ne']
  exact hratio ▸ mul_le_mul_of_nonneg_left hdouble_lower (one_div_nonneg.mpr hδ₁_pos.le)

/-- **Fraser–Orponen–Sahlsten theorem**: the graph in `ℝ²` of any continuous function
`f : ℝ → ℝ` on a compact interval `[a, b]` (`a ≤ b`) has Euclidean Fourier dimension at most `1`. -/
theorem euclideanFourierDim_graph_le_one {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    euclideanFourierDim
      (euclideanGraphSet (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f t)) (Set.Icc a b)) ≤ 1 := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Set.Icc_self, euclideanGraphSet_singleton, euclideanFourierDim_singleton_eq_zero]
    exact zero_le_one
  rw [euclideanFourierDim_eq_sSup]
  set G := euclideanGraphSet (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f t)) (Set.Icc a b)
  by_cases hne : (fourierDecayExponents G).Nonempty
  · refine csSup_le hne fun β hβ ↦ ?_
    obtain ⟨_, _, μ, C, hC, hμG, hdec⟩ := hβ
    by_contra! hβ1
    let β' : ℝ := min β (3 / 2)
    have hβ'1 : 1 < β' := lt_min hβ1 (by norm_num)
    have hβ'2 : β' < 2 := (min_le_right β (3 / 2)).trans_lt (by norm_num)
    have hβ'β : β' ≤ β := min_le_left _ _
    let J : ℝ≥0∞ := ∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-β' / 2))
    let I : ℝ≥0∞ := ∫⁻ u : ℝ, ENNReal.ofReal (|u| ^ (1 - β') * Real.exp (-Real.pi * u ^ 2))
    let M : ℝ≥0∞ := ENNReal.ofReal (C ^ 2) * J * I + 1
    have hM_lt : M < ⊤ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_one_add_sq_rpow_lt_top hβ'1))
        (lintegral_abs_rpow_mul_exp_lt_top hβ'1.le hβ'2), ENNReal.one_lt_top⟩
    have hM_pos : 0 < M.toReal := by
      have h1r : (1 : ℝ) ≤ M.toReal :=
        ENNReal.toReal_one ▸ ENNReal.toReal_mono hM_lt.ne (le_add_self : (1 : ℝ≥0∞) ≤ M)
      linarith
    let L : ℝ := Real.exp (-2 * Real.pi) / (b - a)
    have hL_pos : 0 < L := div_pos (Real.exp_pos _) (sub_pos.mpr hlt)
    let δ₂ : ℝ := (L / (2 * M.toReal)) ^ (1 / (β' - 1))
    have hδ₂_pos : 0 < δ₂ := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨δ₁, hδ₁_pos, hlower⟩ :=
      anisotropic_gaussian_graph_lower_bound hlt hf
        (μ : Measure (EuclideanSpace ℝ (Fin 2))) hμG hδ₂_pos
    have hpl := integral_anisotropic_gaussian_fourier_eq
      (μ : Measure (EuclideanSpace ℝ (Fin 2))) hδ₁_pos hδ₂_pos
    have hcomb : L ≤ δ₂ * ∫ ξ : EuclideanSpace ℝ (Fin 2),
        ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin 2))) ξ‖ ^ 2 *
          Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2)) := by
      calc L ≤ (1 / δ₁) * ∫ z : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
              Real.exp (-Real.pi * (z 0 - w 0) ^ 2 / δ₁ ^ 2 -
                Real.pi * (z 1 - w 1) ^ 2 / δ₂ ^ 2) ∂(μ : Measure _) ∂(μ : Measure _) := hlower
        _ = (1 / δ₁) * ((δ₁ * δ₂) * ∫ ξ : EuclideanSpace ℝ (Fin 2),
              ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin 2))) ξ‖ ^ 2 *
                Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2))) := by rw [hpl]
        _ = _ := by field_simp [hδ₁_pos.ne']
    have henn : ENNReal.ofReal L ≤ ENNReal.ofReal (δ₂ ^ (β' - 1)) * M := by
      calc ENNReal.ofReal L
          ≤ ENNReal.ofReal (δ₂ * ∫ ξ : EuclideanSpace ℝ (Fin 2),
              ‖fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin 2))) ξ‖ ^ 2 *
                Real.exp (-Real.pi * (δ₁ ^ 2 * ξ 0 ^ 2 + δ₂ ^ 2 * ξ 1 ^ 2))) :=
            ENNReal.ofReal_le_ofReal hcomb
        _ ≤ ENNReal.ofReal (C ^ 2 * δ₂ ^ (β' - 1)) * J * I :=
            anisotropic_gaussian_fourier_upper_bound
              (μ : Measure (EuclideanSpace ℝ (Fin 2))) hC hβ'1 hβ'β hδ₁_pos hδ₂_pos hdec
        _ = ENNReal.ofReal (δ₂ ^ (β' - 1)) * (ENNReal.ofReal (C ^ 2) * J * I) := by
            rw [ENNReal.ofReal_mul (sq_nonneg C)]; ring
        _ ≤ ENNReal.ofReal (δ₂ ^ (β' - 1)) * M := by gcongr; exact le_self_add
    have hreal : L ≤ δ₂ ^ (β' - 1) * M.toReal := by
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_lt.ne) henn
      rwa [ENNReal.toReal_ofReal hL_pos.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hδ₂_pos.le _)] at hto
    have hpow_eq : δ₂ ^ (β' - 1) = L / (2 * M.toReal) := by
      dsimp only [δ₂]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hβ'1).ne', Real.rpow_one]
    have hhalf : L ≤ L / 2 := by
      calc L ≤ (L / (2 * M.toReal)) * M.toReal := hpow_eq ▸ hreal
        _ = L / 2 := by field_simp [hM_pos.ne']
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

end ContinuousGraphUpperBound

end MeasureTheory
