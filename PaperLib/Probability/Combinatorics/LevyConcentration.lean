module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Paul Lévy's Concentration Function and Uniform CDF Discretization

This module develops Paul Lévy's concentration function on real Borel measures and real random
variables, its open- and closed-interval variants and integer-lattice bridge, invariance and
sublinearity properties under affine maps, convolutions, and mixtures, and the uniform quantile
discretization and hybrid product-sum telescoping estimates reducing anti-concentration bounds for
sums of independent real random variables to finitely supported rational-mass laws.

## Main declarations

- `ProbabilityTheory.levyConcMeasure`, `ProbabilityTheory.levyConcHalfOpen`,
  `ProbabilityTheory.levyConcOpenMeasure`, `ProbabilityTheory.levyConcOpen`,
  `ProbabilityTheory.levyConcClosedMeasure`, `ProbabilityTheory.levyConcClosed`:
  half-open `(x, x + h]`, open `(x, x + h)`, and closed `[x, x + h]` concentration functions on
  `Measure ℝ` and on real random variables `X : Ω → ℝ`.
- `ProbabilityTheory.levyConcOpenMeasure_le_levyConcMeasure`,
  `ProbabilityTheory.levyConcMeasure_le_levyConcClosedMeasure`,
  `ProbabilityTheory.levyConcOpenMeasure_eq_iSup`,
  `ProbabilityTheory.levyConcOpenMeasure_le_of_forall_lt`,
  `ProbabilityTheory.levyConcClosedMeasure_le_levyConcMeasure_add`,
  `ProbabilityTheory.levyConcClosedMeasure_le_of_forall_pos`,
  `ProbabilityTheory.levyConcOpenMeasure_map_intCast_eq`,
  `ProbabilityTheory.levyConcOpen_intCast_eq`: interval-endpoint comparisons, one-sided scale
  approximations, and exact coincidence of open and half-open concentration at integer scales for
  `ℤ`-supported laws.
- `ProbabilityTheory.levyConcMeasure_of_nonpos`, `ProbabilityTheory.levyConcMeasure_nonneg`,
  `ProbabilityTheory.levyConcMeasure_le_one`, `ProbabilityTheory.levyConcMeasure_pos`,
  `ProbabilityTheory.levyConcMeasure_mono`, `ProbabilityTheory.levyConcMeasure_map_add_const`,
  `ProbabilityTheory.levyConcMeasure_map_const_add`, `ProbabilityTheory.levyConcMeasure_map_neg`,
  `ProbabilityTheory.levyConcMeasure_map_const_mul`, `ProbabilityTheory.levyConcHalfOpen_const_mul`,
  `ProbabilityTheory.levyConcMeasure_conv_le_left`,
  `ProbabilityTheory.levyConcMeasure_conv_le_right`,
  `ProbabilityTheory.levyConcMeasure_finsetSum_smul_le`: positivity, monotonicity, translation and
  reflection invariance, positive rescaling, convolution contraction, and finite-mixture
  sublinearity.
- `ProbabilityTheory.discretizeLaw`, `ProbabilityTheory.isProbabilityMeasure_discretizeLaw`,
  `ProbabilityTheory.exists_finset_support_discretizeLaw`,
  `ProbabilityTheory.abs_cdf_discretizeLaw_sub_le`,
  `ProbabilityTheory.abs_discretizeLaw_real_Ioc_sub_le`,
  `ProbabilityTheory.abs_levyConcMeasure_discretizeLaw_sub_le`: uniform `m`-point quantile
  discretization of a real probability measure with `1 / m` Kolmogorov CDF error and `2 / m`
  interval and concentration error.
- `ProbabilityTheory.abs_pi_sum_Ioc_sub_le`, `ProbabilityTheory.abs_levyConcHalfOpen_sum_pi_sub_le`,
  `ProbabilityTheory.map_sum_eq_map_sum_pi`,
  `ProbabilityTheory.levyConcHalfOpen_sum_eq_levyConcHalfOpen_sum_pi`,
  `ProbabilityTheory.abs_levyConcHalfOpen_sum_discretizeLaw_sub_le`: hybrid telescoping stability
  for sums under finite product measures and pushforward identification for independent summands.
- `ProbabilityTheory.levyConcMeasure_twoPoint_zero_three_witness`,
  `ProbabilityTheory.discretizeLaw_twoPoint_zero_three_witness`: concrete `[Nontrivial]` witnesses
  for `levyConcMeasure`, `levyConcClosedMeasure`, and `discretizeLaw`.

## References

* Tomas Juškevičius, *The sharp form of the Kolmogorov--Rogozin inequality and a conjecture of
  Leader--Radcliffe*, arXiv:2201.09861 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal Finset Topology

/-! ### Paul Lévy's concentration function and open/closed interval variants -/

section Definitions

/-- Paul Lévy's concentration function of a Borel measure `μ` on `ℝ` at scale `h`, defined as
`⨆ x : ℝ, μ.real (Set.Ioc x (x + h))`. -/
noncomputable def levyConcMeasure (μ : Measure ℝ) (h : ℝ) : ℝ :=
  ⨆ x : ℝ, μ.real (Set.Ioc x (x + h))

/-- Definitional unfolding of `ProbabilityTheory.levyConcMeasure`. -/
theorem levyConcMeasure_def (μ : Measure ℝ) (h : ℝ) :
    levyConcMeasure μ h = ⨆ x : ℝ, μ.real (Set.Ioc x (x + h)) := rfl

/-- Representation of `ProbabilityTheory.levyConcMeasure` as `sSup` over the range of half-open
interval masses. -/
theorem levyConcMeasure_eq_sSup_range (μ : Measure ℝ) (h : ℝ) :
    levyConcMeasure μ h = sSup (Set.range fun x : ℝ ↦ μ.real (Set.Ioc x (x + h))) := rfl

/-- For a finite Borel measure `μ` on `ℝ`, `x ↦ μ.real (Set.Ioc x (x + h))` is bounded above. -/
theorem bddAbove_range_measureReal_Ioc (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) :
    BddAbove (Set.range fun x : ℝ ↦ μ.real (Set.Ioc x (x + h))) :=
  ⟨μ.real Set.univ, by rintro _ ⟨x, rfl⟩; exact measureReal_mono (Set.subset_univ _)⟩

/-- Every half-open interval `(x, x + h]` has real `μ`-mass at most `levyConcMeasure μ h`. -/
theorem measureReal_Ioc_le_levyConcMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (h x : ℝ) :
    μ.real (Set.Ioc x (x + h)) ≤ levyConcMeasure μ h :=
  le_ciSup (bddAbove_range_measureReal_Ioc μ h) x

/-- Upper-bound characterization of `ProbabilityTheory.levyConcMeasure` for finite measures. -/
theorem levyConcMeasure_le_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {h c : ℝ} :
    levyConcMeasure μ h ≤ c ↔ ∀ x : ℝ, μ.real (Set.Ioc x (x + h)) ≤ c :=
  ciSup_le_iff (bddAbove_range_measureReal_Ioc μ h)

/-- Paul Lévy's concentration function of a real random variable `X : Ω → ℝ` under `P` at scale
`h`, defined as `levyConcMeasure (P.map X) h`. -/
noncomputable def levyConcHalfOpen {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (h : ℝ) : ℝ :=
  levyConcMeasure (P.map X) h

/-- Definitional unfolding of `ProbabilityTheory.levyConcHalfOpen`. -/
theorem levyConcHalfOpen_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (h : ℝ) :
    levyConcHalfOpen X P h = levyConcMeasure (P.map X) h := rfl

/-- Event-probability supremum representation of `ProbabilityTheory.levyConcHalfOpen`. -/
theorem levyConcHalfOpen_eq_ciSup {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    (hX : AEMeasurable X P) (h : ℝ) :
    levyConcHalfOpen X P h = ⨆ x : ℝ, P.real {ω | X ω ∈ Set.Ioc x (x + h)} := by
  rw [levyConcHalfOpen_def, levyConcMeasure_def]
  congr 1 with x
  exact map_measureReal_apply_of_aemeasurable hX measurableSet_Ioc

/-- Pointwise half-open interval bound for `ProbabilityTheory.levyConcHalfOpen`. -/
theorem probReal_Ioc_le_levyConcHalfOpen {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (h x : ℝ) :
    P.real {ω | X ω ∈ Set.Ioc x (x + h)} ≤ levyConcHalfOpen X P h := by
  change P.real (X ⁻¹' Set.Ioc x (x + h)) ≤ levyConcHalfOpen X P h
  rw [← map_measureReal_apply_of_aemeasurable hX measurableSet_Ioc]
  exact measureReal_Ioc_le_levyConcMeasure (P.map X) h x

/-- Upper-bound characterization of `ProbabilityTheory.levyConcHalfOpen`. -/
theorem levyConcHalfOpen_le_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) {h c : ℝ} :
    levyConcHalfOpen X P h ≤ c ↔ ∀ x : ℝ, P.real {ω | X ω ∈ Set.Ioc x (x + h)} ≤ c := by
  rw [levyConcHalfOpen_def, levyConcMeasure_le_iff]
  refine forall_congr' fun x ↦ ?_
  rw [map_measureReal_apply_of_aemeasurable hX measurableSet_Ioc]
  rfl

/-- Open-interval concentration function of `μ : Measure ℝ` at scale `h`, defined as
`⨆ x : ℝ, μ.real (Set.Ioo x (x + h))`. -/
noncomputable def levyConcOpenMeasure (μ : Measure ℝ) (h : ℝ) : ℝ :=
  ⨆ x : ℝ, μ.real (Set.Ioo x (x + h))

/-- Definitional unfolding of `ProbabilityTheory.levyConcOpenMeasure`. -/
theorem levyConcOpenMeasure_def (μ : Measure ℝ) (h : ℝ) :
    levyConcOpenMeasure μ h = ⨆ x : ℝ, μ.real (Set.Ioo x (x + h)) := rfl

/-- For a finite Borel measure `μ` on `ℝ`, `x ↦ μ.real (Set.Ioo x (x + h))` is bounded above. -/
theorem bddAbove_range_measureReal_Ioo (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) :
    BddAbove (Set.range fun x : ℝ ↦ μ.real (Set.Ioo x (x + h))) :=
  ⟨μ.real Set.univ, by rintro _ ⟨x, rfl⟩; exact measureReal_mono (Set.subset_univ _)⟩

/-- Every open interval `(x, x + h)` has real `μ`-mass at most `levyConcOpenMeasure μ h`. -/
theorem measureReal_Ioo_le_levyConcOpenMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (h x : ℝ) :
    μ.real (Set.Ioo x (x + h)) ≤ levyConcOpenMeasure μ h :=
  le_ciSup (bddAbove_range_measureReal_Ioo μ h) x

/-- Upper-bound characterization of `ProbabilityTheory.levyConcOpenMeasure` for finite measures. -/
theorem levyConcOpenMeasure_le_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {h c : ℝ} :
    levyConcOpenMeasure μ h ≤ c ↔ ∀ x : ℝ, μ.real (Set.Ioo x (x + h)) ≤ c :=
  ciSup_le_iff (bddAbove_range_measureReal_Ioo μ h)

/-- Open-interval concentration function of a real random variable `X : Ω → ℝ` under `P`. -/
noncomputable def levyConcOpen {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (h : ℝ) : ℝ :=
  levyConcOpenMeasure (P.map X) h

/-- Definitional unfolding of `ProbabilityTheory.levyConcOpen`. -/
theorem levyConcOpen_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (h : ℝ) :
    levyConcOpen X P h = levyConcOpenMeasure (P.map X) h := rfl

/-- Event-probability supremum representation of `ProbabilityTheory.levyConcOpen`. -/
theorem levyConcOpen_eq_ciSup {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    (hX : AEMeasurable X P) (h : ℝ) :
    levyConcOpen X P h = ⨆ x : ℝ, P.real {ω | X ω ∈ Set.Ioo x (x + h)} := by
  rw [levyConcOpen_def, levyConcOpenMeasure_def]
  congr 1 with x
  exact map_measureReal_apply_of_aemeasurable hX measurableSet_Ioo

/-- Pointwise open-interval bound for `ProbabilityTheory.levyConcOpen`. -/
theorem probReal_Ioo_le_levyConcOpen {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (h x : ℝ) :
    P.real {ω | X ω ∈ Set.Ioo x (x + h)} ≤ levyConcOpen X P h := by
  change P.real (X ⁻¹' Set.Ioo x (x + h)) ≤ levyConcOpen X P h
  rw [← map_measureReal_apply_of_aemeasurable hX measurableSet_Ioo]
  exact measureReal_Ioo_le_levyConcOpenMeasure (P.map X) h x

/-- Upper-bound characterization of `ProbabilityTheory.levyConcOpen`. -/
theorem levyConcOpen_le_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) {h c : ℝ} :
    levyConcOpen X P h ≤ c ↔ ∀ x : ℝ, P.real {ω | X ω ∈ Set.Ioo x (x + h)} ≤ c := by
  rw [levyConcOpen_def, levyConcOpenMeasure_le_iff]
  refine forall_congr' fun x ↦ ?_
  rw [map_measureReal_apply_of_aemeasurable hX measurableSet_Ioo]
  rfl

/-- Closed-interval concentration function of `μ : Measure ℝ` at scale `h`, defined as
`⨆ x : ℝ, μ.real (Set.Icc x (x + h))`. -/
noncomputable def levyConcClosedMeasure (μ : Measure ℝ) (h : ℝ) : ℝ :=
  ⨆ x : ℝ, μ.real (Set.Icc x (x + h))

/-- Definitional unfolding of `ProbabilityTheory.levyConcClosedMeasure`. -/
theorem levyConcClosedMeasure_def (μ : Measure ℝ) (h : ℝ) :
    levyConcClosedMeasure μ h = ⨆ x : ℝ, μ.real (Set.Icc x (x + h)) := rfl

/-- For a finite Borel measure `μ` on `ℝ`, `x ↦ μ.real (Set.Icc x (x + h))` is bounded above. -/
theorem bddAbove_range_measureReal_Icc (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) :
    BddAbove (Set.range fun x : ℝ ↦ μ.real (Set.Icc x (x + h))) :=
  ⟨μ.real Set.univ, by rintro _ ⟨x, rfl⟩; exact measureReal_mono (Set.subset_univ _)⟩

/-- Every closed interval `[x, x + h]` has real `μ`-mass at most `levyConcClosedMeasure μ h`. -/
theorem measureReal_Icc_le_levyConcClosedMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (h x : ℝ) :
    μ.real (Set.Icc x (x + h)) ≤ levyConcClosedMeasure μ h :=
  le_ciSup (bddAbove_range_measureReal_Icc μ h) x

/-- Upper-bound characterization of `ProbabilityTheory.levyConcClosedMeasure` for finite
measures. -/
theorem levyConcClosedMeasure_le_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {h c : ℝ} :
    levyConcClosedMeasure μ h ≤ c ↔ ∀ x : ℝ, μ.real (Set.Icc x (x + h)) ≤ c :=
  ciSup_le_iff (bddAbove_range_measureReal_Icc μ h)

/-- Closed-interval concentration function of a real random variable `X : Ω → ℝ` under `P`. -/
noncomputable def levyConcClosed {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (h : ℝ) : ℝ :=
  levyConcClosedMeasure (P.map X) h

/-- Definitional unfolding of `ProbabilityTheory.levyConcClosed`. -/
theorem levyConcClosed_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (h : ℝ) :
    levyConcClosed X P h = levyConcClosedMeasure (P.map X) h := rfl

/-- Event-probability supremum representation of `ProbabilityTheory.levyConcClosed`. -/
theorem levyConcClosed_eq_ciSup {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    (hX : AEMeasurable X P) (h : ℝ) :
    levyConcClosed X P h = ⨆ x : ℝ, P.real {ω | X ω ∈ Set.Icc x (x + h)} := by
  rw [levyConcClosed_def, levyConcClosedMeasure_def]
  congr 1 with x
  exact map_measureReal_apply_of_aemeasurable hX measurableSet_Icc

/-- Pointwise closed-interval bound for `ProbabilityTheory.levyConcClosed`. -/
theorem probReal_Icc_le_levyConcClosed {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (h x : ℝ) :
    P.real {ω | X ω ∈ Set.Icc x (x + h)} ≤ levyConcClosed X P h := by
  change P.real (X ⁻¹' Set.Icc x (x + h)) ≤ levyConcClosed X P h
  rw [← map_measureReal_apply_of_aemeasurable hX measurableSet_Icc]
  exact measureReal_Icc_le_levyConcClosedMeasure (P.map X) h x

/-- Upper-bound characterization of `ProbabilityTheory.levyConcClosed`. -/
theorem levyConcClosed_le_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) {h c : ℝ} :
    levyConcClosed X P h ≤ c ↔ ∀ x : ℝ, P.real {ω | X ω ∈ Set.Icc x (x + h)} ≤ c := by
  rw [levyConcClosed_def, levyConcClosedMeasure_le_iff]
  refine forall_congr' fun x ↦ ?_
  rw [map_measureReal_apply_of_aemeasurable hX measurableSet_Icc]
  rfl

end Definitions

/-! ### Interval comparisons, endpoint approximations, and the integer-lattice bridge -/

section IntervalBridges

/-- The open-interval concentration function does not exceed the half-open concentration
function. -/
theorem levyConcOpenMeasure_le_levyConcMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) :
    levyConcOpenMeasure μ h ≤ levyConcMeasure μ h :=
  (levyConcOpenMeasure_le_iff μ).mpr fun x ↦
    (measureReal_mono Set.Ioo_subset_Ioc_self).trans (measureReal_Ioc_le_levyConcMeasure μ h x)

/-- Random-variable form of `levyConcOpenMeasure_le_levyConcMeasure`. -/
theorem levyConcOpen_le_levyConcHalfOpen {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (h : ℝ) :
    levyConcOpen X P h ≤ levyConcHalfOpen X P h :=
  levyConcOpenMeasure_le_levyConcMeasure (P.map X) h

/-- The half-open concentration function does not exceed the closed-interval concentration
function. -/
theorem levyConcMeasure_le_levyConcClosedMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) :
    levyConcMeasure μ h ≤ levyConcClosedMeasure μ h :=
  (levyConcMeasure_le_iff μ).mpr fun x ↦
    (measureReal_mono Set.Ioc_subset_Icc_self).trans
      (measureReal_Icc_le_levyConcClosedMeasure μ h x)

/-- Random-variable form of `levyConcMeasure_le_levyConcClosedMeasure`. -/
theorem levyConcHalfOpen_le_levyConcClosed {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) [IsFiniteMeasure P] (h : ℝ) :
    levyConcHalfOpen X P h ≤ levyConcClosed X P h :=
  levyConcMeasure_le_levyConcClosedMeasure (P.map X) h

private lemma iUnion_Ioc_sub_div_eq_Ioo (x : ℝ) {h : ℝ} (hh : 0 < h) :
    (⋃ n : ℕ, Set.Ioc x (x + (h - h / (n + 2 : ℝ)))) = Set.Ioo x (x + h) := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
  constructor
  · rintro ⟨n, hxy, hyn⟩
    have hpos : 0 < h / (n + 2 : ℝ) := by positivity
    exact ⟨hxy, by linarith⟩
  · rintro ⟨hxy, hyh⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (h / (x + h - y))
    refine ⟨n, hxy, ?_⟩
    have hsub : 0 < x + h - y := by linarith
    have hn' : h / (x + h - y) < (n + 2 : ℝ) := by linarith
    have hdiv : h / (n + 2 : ℝ) < x + h - y := (div_lt_iff₀ (by positivity)).mpr
      ((div_lt_iff₀ hsub).mp hn' |>.trans_eq (mul_comm _ _))
    linarith

/-- If `levyConcMeasure μ (h - δ) ≤ c` for all `δ ∈ (0, h)` and `0 ≤ c`, then
`levyConcOpenMeasure μ h ≤ c`. -/
theorem levyConcOpenMeasure_le_of_forall_lt (μ : Measure ℝ) [IsFiniteMeasure μ] {h c : ℝ}
    (hc : 0 ≤ c) (hδ : ∀ δ ∈ Set.Ioo 0 h, levyConcMeasure μ (h - δ) ≤ c) :
    levyConcOpenMeasure μ h ≤ c := by
  rw [levyConcOpenMeasure_le_iff]
  intro x
  rcases le_or_gt h 0 with hh | hh
  · rw [Set.Ioo_eq_empty (not_lt.mpr (by linarith)), measureReal_empty]
    exact hc
  · let s : ℕ → Set ℝ := fun n ↦ Set.Ioc x (x + (h - h / (n + 2 : ℝ)))
    have hmono : Monotone s := fun m n hmn ↦ Set.Ioc_subset_Ioc_right <| by
      have hm_le : (m + 2 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 2
      have hdiv : h / (n + 2 : ℝ) ≤ h / (m + 2 : ℝ) :=
        div_le_div_of_nonneg_left hh.le (by positivity) hm_le
      linarith
    rw [← iUnion_Ioc_sub_div_eq_Ioo x hh, measureReal_def, hmono.measure_iUnion]
    refine ENNReal.toReal_le_of_le_ofReal hc (iSup_le fun n ↦ ?_)
    have hmem : h / (n + 2 : ℝ) ∈ Set.Ioo 0 h := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hreal : μ.real (s n) ≤ c :=
      (measureReal_Ioc_le_levyConcMeasure μ _ x).trans (hδ _ hmem)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (s n))]
    exact ENNReal.ofReal_le_ofReal hreal

/-- For `0 < h` and a finite Borel measure `μ` on `ℝ`, the open-interval concentration at scale `h`
is the supremum of half-open concentrations at strictly smaller scales `h - δ` (`0 < δ < h`). -/
theorem levyConcOpenMeasure_eq_iSup (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    levyConcOpenMeasure μ h = ⨆ δ : {δ : ℝ // 0 < δ ∧ δ < h}, levyConcMeasure μ (h - δ.val) := by
  have hne : Nonempty {δ : ℝ // 0 < δ ∧ δ < h} := ⟨⟨h / 2, by linarith, by linarith⟩⟩
  have hbdd :
      BddAbove (Set.range fun δ : {δ : ℝ // 0 < δ ∧ δ < h} ↦ levyConcMeasure μ (h - δ.val)) :=
    ⟨μ.real Set.univ, by
      rintro _ ⟨δ, rfl⟩
      exact (levyConcMeasure_le_iff μ).mpr fun x ↦ measureReal_mono (Set.subset_univ _)⟩
  refine le_antisymm ?_ ?_
  · have hc0 : 0 ≤ ⨆ δ : {δ : ℝ // 0 < δ ∧ δ < h}, levyConcMeasure μ (h - δ.val) :=
      (measureReal_nonneg.trans (measureReal_Ioc_le_levyConcMeasure μ (h - h / 2) 0)).trans
        (le_ciSup hbdd ⟨h / 2, by linarith, by linarith⟩)
    exact levyConcOpenMeasure_le_of_forall_lt μ hc0 fun δ hδ ↦
      le_ciSup hbdd ⟨δ, hδ.1, hδ.2⟩
  · refine ciSup_le fun δ ↦ (levyConcMeasure_le_iff μ).mpr fun x ↦ ?_
    have hsub : Set.Ioc x (x + (h - δ.val)) ⊆ Set.Ioo x (x + h) := fun y hy ↦
      ⟨hy.1, hy.2.trans_lt (by linarith [δ.property.1])⟩
    exact (measureReal_mono hsub).trans (measureReal_Ioo_le_levyConcOpenMeasure μ h x)

/-- Enlarging any closed interval `[x, x + h]` to `(x - ε, x + h]` bounds the closed-interval
concentration function by `levyConcMeasure μ (h + ε)` for every `ε > 0`. -/
theorem levyConcClosedMeasure_le_levyConcMeasure_add (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    levyConcClosedMeasure μ h ≤ levyConcMeasure μ (h + ε) := by
  refine (levyConcClosedMeasure_le_iff μ).mpr fun x ↦ ?_
  have hsub : Set.Icc x (x + h) ⊆ Set.Ioc (x - ε) ((x - ε) + (h + ε)) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact (measureReal_mono hsub).trans (measureReal_Ioc_le_levyConcMeasure μ (h + ε) (x - ε))

/-- If `levyConcMeasure μ (h + ε) ≤ c` for every `ε > 0`, then `levyConcClosedMeasure μ h ≤ c`. -/
theorem levyConcClosedMeasure_le_of_forall_pos (μ : Measure ℝ) [IsFiniteMeasure μ] {h c : ℝ}
    (hc : ∀ ε > 0, levyConcMeasure μ (h + ε) ≤ c) :
    levyConcClosedMeasure μ h ≤ c :=
  (levyConcClosedMeasure_le_levyConcMeasure_add μ h zero_lt_one).trans (hc 1 zero_lt_one)

private lemma preimage_intCast_Ioc_eq_Ioo (x : ℝ) (m : ℕ) :
    (Int.cast : ℤ → ℝ) ⁻¹' Set.Ioc x (x + (m : ℝ)) =
      (Int.cast : ℤ → ℝ) ⁻¹' Set.Ioo ((⌊x⌋ : ℝ) + 1 / 2) ((⌊x⌋ : ℝ) + 1 / 2 + (m : ℝ)) := by
  ext k
  simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioo]
  constructor
  · rintro ⟨hxk, hkxm⟩
    have hfk : ⌊x⌋ < k := by
      by_contra! hle
      have hcast : (k : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr hle
      linarith [Int.floor_le x]
    have hkfm : k ≤ ⌊x⌋ + (m : ℤ) := by
      have hsub : ((k - (m : ℤ) : ℤ) : ℝ) ≤ x := by push_cast; linarith
      linarith [Int.le_floor.mpr hsub]
    have hfk1 : (⌊x⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hfk
    have hkfm' : (k : ℝ) ≤ (⌊x⌋ : ℝ) + (m : ℝ) := by exact_mod_cast hkfm
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hleft, hright⟩
    have hlt_k : (⌊x⌋ : ℝ) < (k : ℝ) := by linarith
    have hfk : ⌊x⌋ < k := Int.cast_lt.mp hlt_k
    have hkfm : k ≤ ⌊x⌋ + (m : ℤ) := by
      by_contra! hlt
      have hle : (⌊x⌋ : ℝ) + (m : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith
    have hfk1 : (⌊x⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hfk
    have hkfm' : (k : ℝ) ≤ (⌊x⌋ : ℝ) + (m : ℝ) := by exact_mod_cast hkfm
    exact ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩

/-- For any finite measure `ν` on `ℤ` pushed forward to `ℝ` and any integer scale `m : ℕ`, the
open-interval concentration function coincides with the half-open concentration function. -/
theorem levyConcOpenMeasure_map_intCast_eq (ν : Measure ℤ) [IsFiniteMeasure ν] (m : ℕ) :
    levyConcOpenMeasure (ν.map (Int.cast : ℤ → ℝ)) (m : ℝ) =
      levyConcMeasure (ν.map (Int.cast : ℤ → ℝ)) (m : ℝ) := by
  refine le_antisymm (levyConcOpenMeasure_le_levyConcMeasure _ _) ?_
  refine (levyConcMeasure_le_iff _).mpr fun x ↦ ?_
  have hm_cast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  rw [map_measureReal_apply hm_cast measurableSet_Ioc, preimage_intCast_Ioc_eq_Ioo x m,
    ← map_measureReal_apply hm_cast measurableSet_Ioo]
  exact measureReal_Ioo_le_levyConcOpenMeasure _ (m : ℝ) ((⌊x⌋ : ℝ) + 1 / 2)

/-- For any `ℤ`-valued random variable `Z` on a finite measure space and any `m : ℕ`, the
open-interval and half-open concentration functions of `(Z ω : ℝ)` at scale `m` are equal. -/
theorem levyConcOpen_intCast_eq {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℤ} {P : Measure Ω}
    [IsFiniteMeasure P] (hZ : AEMeasurable Z P) (m : ℕ) :
    levyConcOpen (fun ω ↦ (Z ω : ℝ)) P (m : ℝ) =
      levyConcHalfOpen (fun ω ↦ (Z ω : ℝ)) P (m : ℝ) := by
  have hmap : P.map ((Int.cast : ℤ → ℝ) ∘ Z) = (P.map Z).map (Int.cast : ℤ → ℝ) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable hZ).symm
  change levyConcOpen ((Int.cast : ℤ → ℝ) ∘ Z) P (m : ℝ) =
    levyConcHalfOpen ((Int.cast : ℤ → ℝ) ∘ Z) P (m : ℝ)
  rw [levyConcOpen_def, levyConcHalfOpen_def, hmap]
  exact levyConcOpenMeasure_map_intCast_eq (P.map Z) m

end IntervalBridges

/-! ### Positivity, monotonicity, affine rescaling, convolution, and mixture sublinearity -/

section BasicProperties

/-- At any nonpositive scale `h ≤ 0`, `levyConcMeasure μ h` vanishes. -/
theorem levyConcMeasure_of_nonpos (μ : Measure ℝ) {h : ℝ} (hh : h ≤ 0) :
    levyConcMeasure μ h = 0 := by
  rw [levyConcMeasure_def]
  have hzero : ∀ x : ℝ, μ.real (Set.Ioc x (x + h)) = 0 := fun x ↦ by
    rw [Set.Ioc_eq_empty (not_lt.mpr (by linarith)), measureReal_empty]
  simp [hzero]

/-- At scale `0`, `levyConcMeasure μ 0` is `0`. -/
@[simp, grind =]
theorem levyConcMeasure_zero (μ : Measure ℝ) : levyConcMeasure μ 0 = 0 :=
  levyConcMeasure_of_nonpos μ le_rfl

/-- The concentration function of the zero measure vanishes at every scale. -/
@[simp, grind =]
theorem levyConcMeasure_zero_measure (h : ℝ) : levyConcMeasure 0 h = 0 := by
  simp [levyConcMeasure_def]

/-- At any nonpositive scale `h ≤ 0`, `levyConcHalfOpen X P h` vanishes. -/
theorem levyConcHalfOpen_of_nonpos {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    {h : ℝ} (hh : h ≤ 0) : levyConcHalfOpen X P h = 0 :=
  levyConcMeasure_of_nonpos (P.map X) hh

/-- At scale `0`, `levyConcHalfOpen X P 0` is `0`. -/
@[simp, grind =]
theorem levyConcHalfOpen_zero {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    levyConcHalfOpen X P 0 = 0 :=
  levyConcHalfOpen_of_nonpos X P le_rfl

/-- `levyConcMeasure μ h` is nonnegative for every Borel measure `μ` and scale `h`. -/
theorem levyConcMeasure_nonneg (μ : Measure ℝ) (h : ℝ) : 0 ≤ levyConcMeasure μ h := by
  rw [levyConcMeasure_eq_sSup_range]
  by_cases hbdd : BddAbove (Set.range fun x : ℝ ↦ μ.real (Set.Ioc x (x + h)))
  · exact measureReal_nonneg.trans (le_csSup hbdd ⟨0, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- `levyConcHalfOpen X P h` is nonnegative for every `X`, `P`, and `h`. -/
theorem levyConcHalfOpen_nonneg {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (h : ℝ) : 0 ≤ levyConcHalfOpen X P h :=
  levyConcMeasure_nonneg (P.map X) h

/-- For a probability measure `μ` on `ℝ`, `levyConcMeasure μ h ≤ 1`. -/
theorem levyConcMeasure_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) :
    levyConcMeasure μ h ≤ 1 :=
  (levyConcMeasure_le_iff μ).mpr fun _ ↦ measureReal_le_one

/-- For a probability measure `μ` on `ℝ`, `levyConcMeasure μ h` lies in `[0, 1]`. -/
theorem levyConcMeasure_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) :
    levyConcMeasure μ h ∈ Set.Icc 0 1 :=
  ⟨levyConcMeasure_nonneg μ h, levyConcMeasure_le_one μ h⟩

/-- On a probability space, `levyConcHalfOpen X P h ≤ 1`. -/
theorem levyConcHalfOpen_le_one {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (h : ℝ) :
    levyConcHalfOpen X P h ≤ 1 :=
  levyConcMeasure_le_one (P.map X) h

/-- On a probability space, `levyConcHalfOpen X P h` lies in `[0, 1]`. -/
theorem levyConcHalfOpen_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (h : ℝ) :
    levyConcHalfOpen X P h ∈ Set.Icc 0 1 :=
  ⟨levyConcHalfOpen_nonneg X P h, levyConcHalfOpen_le_one X P h⟩

/-- **Strict positivity of Paul Lévy's concentration function**: for every probability measure `μ`
on `ℝ` and strictly positive scale `0 < h`, `0 < levyConcMeasure μ h`. -/
theorem levyConcMeasure_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {h : ℝ} (hh : 0 < h) :
    0 < levyConcMeasure μ h := by
  by_contra! hle
  have hzero_real : ∀ x : ℝ, μ.real (Set.Ioc x (x + h)) = 0 := fun x ↦
    le_antisymm (((levyConcMeasure_le_iff μ).mp hle) x) measureReal_nonneg
  have hzero : ∀ n : ℤ, μ (Set.Ioc ((n : ℝ) * h) ((n : ℝ) * h + h)) = 0 := fun n ↦
    (measureReal_eq_zero_iff (μ := μ)).mp (hzero_real ((n : ℝ) * h))
  have hcover : (⋃ n : ℤ, Set.Ioc ((n : ℝ) * h) ((n : ℝ) * h + h)) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    refine ⟨⌈y / h⌉ - 1, ?_, ?_⟩
    · have hlt : ((⌈y / h⌉ : ℝ) - 1) < y / h := by linarith [Int.ceil_lt_add_one (y / h)]
      have hmul := (lt_div_iff₀ hh).mp hlt
      push_cast; linarith
    · have hle_ceil : y / h ≤ (⌈y / h⌉ : ℝ) := Int.le_ceil (y / h)
      have hmul := (div_le_iff₀ hh).mp hle_ceil
      push_cast; linarith
  have huniv : μ Set.univ = 0 := hcover ▸ measure_iUnion_null hzero
  exact one_ne_zero (measure_univ (μ := μ) ▸ huniv)

/-- On a probability space, for every strictly positive scale `0 < h`,
`0 < levyConcHalfOpen X P h`. -/
theorem levyConcHalfOpen_pos {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] {h : ℝ} (hh : 0 < h) :
    0 < levyConcHalfOpen X P h :=
  levyConcMeasure_pos (P.map X) hh

/-- Exact concentration function of `Measure.dirac a`: `1` for `0 < h` and `0` for `h ≤ 0`. -/
@[simp, grind =]
theorem levyConcMeasure_dirac (a h : ℝ) :
    levyConcMeasure (Measure.dirac a) h = if 0 < h then 1 else 0 := by
  split_ifs with hh
  · refine le_antisymm (levyConcMeasure_le_one (Measure.dirac a) h) ?_
    have hmem : a ∈ Set.Ioc (a - h / 2) ((a - h / 2) + h) := ⟨by linarith, by linarith⟩
    have hmass : (Measure.dirac a).real (Set.Ioc (a - h / 2) ((a - h / 2) + h)) = 1 := by
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_of_mem hmem]
    exact hmass ▸ measureReal_Ioc_le_levyConcMeasure (Measure.dirac a) h (a - h / 2)
  · exact levyConcMeasure_of_nonpos (Measure.dirac a) (not_lt.mp hh)

/-- Monotonicity of `levyConcMeasure μ` with respect to the interval length `h`. -/
theorem levyConcMeasure_mono (μ : Measure ℝ) [IsFiniteMeasure μ] {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    levyConcMeasure μ h₁ ≤ levyConcMeasure μ h₂ :=
  (levyConcMeasure_le_iff μ).mpr fun x ↦
    (measureReal_mono (Set.Ioc_subset_Ioc_right (by linarith))).trans
      (measureReal_Ioc_le_levyConcMeasure μ h₂ x)

/-- Monotonicity of `levyConcHalfOpen X P` with respect to the interval length `h`. -/
theorem levyConcHalfOpen_mono {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    levyConcHalfOpen X P h₁ ≤ levyConcHalfOpen X P h₂ :=
  levyConcMeasure_mono (P.map X) hh

/-- Right-translation invariance of `levyConcMeasure`. -/
@[simp]
theorem levyConcMeasure_map_add_const (μ : Measure ℝ) (c h : ℝ) :
    levyConcMeasure (μ.map (fun x ↦ x + c)) h = levyConcMeasure μ h := by
  rw [levyConcMeasure_def, levyConcMeasure_def]
  have hpre : ∀ x : ℝ, (fun y ↦ y + c) ⁻¹' Set.Ioc x (x + h) = Set.Ioc (x - c) (x - c + h) := by
    intro x; ext y; simp only [Set.mem_preimage, Set.mem_Ioc]
    exact ⟨fun hy ↦ ⟨by linarith, by linarith⟩, fun hy ↦ ⟨by linarith, by linarith⟩⟩
  simp_rw [map_measureReal_apply (measurable_add_const c) measurableSet_Ioc, hpre]
  exact (Equiv.subRight c).iSup_comp (g := fun z : ℝ ↦ μ.real (Set.Ioc z (z + h)))

/-- Left-translation invariance of `levyConcMeasure`. -/
@[simp]
theorem levyConcMeasure_map_const_add (μ : Measure ℝ) (c h : ℝ) :
    levyConcMeasure (μ.map (fun x ↦ c + x)) h = levyConcMeasure μ h := by
  have heq : (fun x : ℝ ↦ c + x) = (fun x : ℝ ↦ x + c) := funext fun x ↦ add_comm c x
  rw [heq, levyConcMeasure_map_add_const]

/-- Right-translation invariance of `levyConcHalfOpen`. -/
theorem levyConcHalfOpen_add_const {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    (hX : AEMeasurable X P) (c h : ℝ) :
    levyConcHalfOpen (fun ω ↦ X ω + c) P h = levyConcHalfOpen X P h := by
  change levyConcHalfOpen ((fun x : ℝ ↦ x + c) ∘ X) P h = levyConcHalfOpen X P h
  rw [levyConcHalfOpen_def,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_add_const c).aemeasurable hX,
    levyConcMeasure_map_add_const, ← levyConcHalfOpen_def]

/-- Left-translation invariance of `levyConcHalfOpen`. -/
theorem levyConcHalfOpen_const_add {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    (hX : AEMeasurable X P) (c h : ℝ) :
    levyConcHalfOpen (fun ω ↦ c + X ω) P h = levyConcHalfOpen X P h := by
  have heq : (fun ω ↦ c + X ω) = (fun ω ↦ X ω + c) := funext fun ω ↦ add_comm c (X ω)
  rw [heq, levyConcHalfOpen_add_const hX]

private lemma levyConcMeasure_map_neg_le (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) :
    levyConcMeasure (μ.map Neg.neg) h ≤ levyConcMeasure μ h := by
  rcases le_or_gt h 0 with hh | hh
  · rw [levyConcMeasure_of_nonpos _ hh]
    exact levyConcMeasure_nonneg μ h
  · refine (levyConcMeasure_le_iff _).mpr fun x ↦ ?_
    rw [map_measureReal_apply measurable_neg measurableSet_Ioc]
    have hpre : Neg.neg ⁻¹' Set.Ioc x (x + h) = Set.Ico (-(x + h)) (-(x + h) + h) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      exact ⟨fun hy ↦ ⟨by linarith, by linarith⟩, fun hy ↦ ⟨by linarith, by linarith⟩⟩
    rw [hpre]
    let z : ℝ := -(x + h)
    let s : ℕ → Set ℝ := fun n ↦ Set.Icc z (z + h - h / (n + 2 : ℝ))
    have hmono : Monotone s := fun m n hmn ↦ Set.Icc_subset_Icc_right <| by
      have hm_le : (m + 2 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 2
      have hdiv : h / (n + 2 : ℝ) ≤ h / (m + 2 : ℝ) :=
        div_le_div_of_nonneg_left hh.le (by positivity) hm_le
      linarith
    have hunion : (⋃ n : ℕ, s n) = Set.Ico z (z + h) := by
      ext y; simp only [s, Set.mem_iUnion, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨n, hzy, hyn⟩
        have hpos : 0 < h / (n + 2 : ℝ) := by positivity
        exact ⟨hzy, by linarith⟩
      · rintro ⟨hzy, hyh⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (h / (z + h - y))
        refine ⟨n, hzy, ?_⟩
        have hsub : 0 < z + h - y := by linarith
        have hn' : h / (z + h - y) < (n + 2 : ℝ) := by linarith
        have hdiv : h / (n + 2 : ℝ) < z + h - y := (div_lt_iff₀ (by positivity)).mpr
          ((div_lt_iff₀ hsub).mp hn' |>.trans_eq (mul_comm _ _))
        linarith
    rw [← hunion, measureReal_def, hmono.measure_iUnion]
    refine ENNReal.toReal_le_of_le_ofReal (levyConcMeasure_nonneg μ h) (iSup_le fun n ↦ ?_)
    let δ : ℝ := h / (n + 2 : ℝ)
    have hδ : 0 < δ := by positivity
    have hsub : s n ⊆ Set.Ioc (z - δ) ((z - δ) + h) := fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hreal : μ.real (s n) ≤ levyConcMeasure μ h :=
      (measureReal_mono hsub).trans (measureReal_Ioc_le_levyConcMeasure μ h (z - δ))
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (s n))]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Reflection invariance of `levyConcMeasure` for finite Borel measures on `ℝ`. -/
@[simp]
theorem levyConcMeasure_map_neg (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) :
    levyConcMeasure (μ.map Neg.neg) h = levyConcMeasure μ h := by
  refine le_antisymm (levyConcMeasure_map_neg_le μ h) ?_
  have hinvol : (μ.map Neg.neg).map Neg.neg = μ := by
    rw [Measure.map_map measurable_neg measurable_neg]
    simp
  simpa [hinvol] using levyConcMeasure_map_neg_le (μ.map Neg.neg) h

/-- Reflection invariance of `levyConcHalfOpen` on a finite measure space. -/
theorem levyConcHalfOpen_neg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (h : ℝ) :
    levyConcHalfOpen (fun ω ↦ -X ω) P h = levyConcHalfOpen X P h := by
  change levyConcHalfOpen (Neg.neg ∘ X) P h = levyConcHalfOpen X P h
  rw [levyConcHalfOpen_def, ← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX,
    levyConcMeasure_map_neg, ← levyConcHalfOpen_def]

/-- Positive scalar rescaling of `levyConcMeasure`: for `0 < a`, pushing `μ` forward along
`x ↦ a * x` rescales the interval length by `1 / a`. -/
theorem levyConcMeasure_map_const_mul (μ : Measure ℝ) {a : ℝ} (ha : 0 < a) (h : ℝ) :
    levyConcMeasure (μ.map (fun x ↦ a * x)) h = levyConcMeasure μ (h / a) := by
  rw [levyConcMeasure_def, levyConcMeasure_def]
  have hpre :
      ∀ x : ℝ, (fun y ↦ a * y) ⁻¹' Set.Ioc x (x + h) = Set.Ioc (x / a) (x / a + h / a) := by
    intro x; ext y
    simp only [Set.mem_preimage, Set.mem_Ioc, ← div_lt_iff₀' ha, ← le_div_iff₀' ha, add_div]
  simp_rw [map_measureReal_apply (measurable_const_mul a) measurableSet_Ioc, hpre]
  let e : ℝ ≃ ℝ :=
    { toFun := fun x ↦ x / a
      invFun := fun y ↦ a * y
      left_inv := fun x ↦ mul_div_cancel₀ x ha.ne'
      right_inv := fun y ↦ mul_div_cancel_left₀ y ha.ne' }
  exact e.iSup_comp (g := fun z : ℝ ↦ μ.real (Set.Ioc z (z + h / a)))

/-- Positive scalar rescaling of `levyConcHalfOpen`: for `0 < a` and `AEMeasurable X P`,
`levyConcHalfOpen (fun ω ↦ a * X ω) P h = levyConcHalfOpen X P (h / a)`. -/
theorem levyConcHalfOpen_const_mul {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    (hX : AEMeasurable X P) {a : ℝ} (ha : 0 < a) (h : ℝ) :
    levyConcHalfOpen (fun ω ↦ a * X ω) P h = levyConcHalfOpen X P (h / a) := by
  change levyConcHalfOpen ((fun x : ℝ ↦ a * x) ∘ X) P h = levyConcHalfOpen X P (h / a)
  rw [levyConcHalfOpen_def,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul a).aemeasurable hX,
    levyConcMeasure_map_const_mul _ ha, ← levyConcHalfOpen_def]

/-- Convolution contraction on the right: convolving a probability measure `ν` with `μ` cannot
increase `levyConcMeasure ν h`. -/
theorem levyConcMeasure_conv_le_right (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ℝ) :
    levyConcMeasure (μ ∗ ν) h ≤ levyConcMeasure ν h := by
  rcases le_or_gt h 0 with hh | hh
  · rw [levyConcMeasure_of_nonpos _ hh]
    exact levyConcMeasure_nonneg ν h
  · refine (levyConcMeasure_le_iff (μ ∗ ν)).mpr fun x ↦ ?_
    have hle : x ≤ x + h := by linarith
    rw [(μ ∗ ν).measureReal_Ioc_eq_cdf_sub hle, μ.cdf_conv ν (x + h), μ.cdf_conv ν x]
    have hint₁ : Integrable (fun y ↦ cdf ν (x + h - y)) μ :=
      (ν.memLp_cdf_comp (μ := μ) (measurable_const_sub (x + h)).aemeasurable 1).integrable le_rfl
    have hint₂ : Integrable (fun y ↦ cdf ν (x - y)) μ :=
      (ν.memLp_cdf_comp (μ := μ) (measurable_const_sub x).aemeasurable 1).integrable le_rfl
    rw [← integral_sub hint₁ hint₂]
    have hpoint : ∀ y : ℝ, cdf ν (x + h - y) - cdf ν (x - y) ≤ levyConcMeasure ν h := fun y ↦ by
      have hy : x + h - y = (x - y) + h := by ring
      rw [hy, ← ν.measureReal_Ioc_eq_cdf_sub (by linarith)]
      exact measureReal_Ioc_le_levyConcMeasure ν h (x - y)
    calc ∫ y, (cdf ν (x + h - y) - cdf ν (x - y)) ∂μ
      _ ≤ ∫ _, levyConcMeasure ν h ∂μ :=
        integral_mono (hint₁.sub hint₂) (integrable_const _) hpoint
      _ = levyConcMeasure ν h := by simp

/-- Convolution contraction on the left: convolving `μ` with a probability measure `ν` cannot
increase `levyConcMeasure μ h`. -/
theorem levyConcMeasure_conv_le_left (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ℝ) :
    levyConcMeasure (μ ∗ ν) h ≤ levyConcMeasure μ h := by
  rw [Measure.conv_comm μ ν]
  exact levyConcMeasure_conv_le_right ν μ h

/-- Adding an independent random variable `Y` cannot increase the Lévy concentration of `X`. -/
theorem levyConcHalfOpen_add_le_left {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hindep : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (h : ℝ) :
    levyConcHalfOpen (fun ω ↦ X ω + Y ω) P h ≤ levyConcHalfOpen X P h := by
  have hlaw : HasLaw (fun ω ↦ X ω + Y ω) ((P.map X) ∗ (P.map Y)) P :=
    hindep.hasLaw_fun_add ⟨hX, rfl⟩ ⟨hY, rfl⟩
  rw [levyConcHalfOpen_def, hlaw.map_eq, levyConcHalfOpen_def]
  exact levyConcMeasure_conv_le_left (P.map X) (P.map Y) h

/-- Adding an independent random variable `X` cannot increase the Lévy concentration of `Y`. -/
theorem levyConcHalfOpen_add_le_right {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hindep : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (h : ℝ) :
    levyConcHalfOpen (fun ω ↦ X ω + Y ω) P h ≤ levyConcHalfOpen Y P h := by
  have hlaw : HasLaw (fun ω ↦ X ω + Y ω) ((P.map X) ∗ (P.map Y)) P :=
    hindep.hasLaw_fun_add ⟨hX, rfl⟩ ⟨hY, rfl⟩
  rw [levyConcHalfOpen_def, hlaw.map_eq, levyConcHalfOpen_def]
  exact levyConcMeasure_conv_le_right (P.map X) (P.map Y) h

/-- Finite-mixture sublinearity of `levyConcMeasure`: for nonnegative weights `w i` (`i ∈ s`) and
finite measures `μ i`, the concentration of `∑ i ∈ s, ENNReal.ofReal (w i) • μ i` is at most
`∑ i ∈ s, w i * levyConcMeasure (μ i) h`. -/
theorem levyConcMeasure_finsetSum_smul_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (h : ℝ) :
    levyConcMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • μ i) h ≤
      ∑ i ∈ s, w i * levyConcMeasure (μ i) h := by
  let ν : Measure ℝ := ∑ i ∈ s, ENNReal.ofReal (w i) • μ i
  have hfin : IsFiniteMeasure ν :=
    ⟨by
      simp only [ν, _root_.sum_apply, smul_apply, smul_eq_mul]
      exact ENNReal.sum_lt_top.mpr fun i _ ↦
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μ i) Set.univ)⟩
  refine (levyConcMeasure_le_iff ν).mpr fun x ↦ ?_
  let E : Set ℝ := Set.Ioc x (x + h)
  have hval : ν.real E = ∑ i ∈ s, w i * (μ i).real E := by
    rw [measureReal_def]
    simp only [ν, _root_.sum_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum fun i _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (μ i) E)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i hi), ← measureReal_def]
  rw [hval]
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (measureReal_Ioc_le_levyConcMeasure (μ i) h x) (hw i hi)

end BasicProperties

/-! ### Uniform quantile discretization and hybrid sum telescoping -/

section Discretization

/-- Uniform `m`-point quantile discretization of a Borel measure `μ` on `ℝ`, obtained by pushing
the uniform measure on `Fin m` forward along `k ↦ μ.quantile (((k : ℝ) + 1) / ((m : ℝ) + 1))`. -/
noncomputable def discretizeLaw (μ : Measure ℝ) (m : ℕ) : Measure ℝ :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).map
    (fun k : Fin m ↦ μ.quantile (((k : ℝ) + 1) / ((m : ℝ) + 1)))

/-- Definitional unfolding of `ProbabilityTheory.discretizeLaw`. -/
theorem discretizeLaw_def (μ : Measure ℝ) (m : ℕ) :
    discretizeLaw μ m =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).map
        (fun k : Fin m ↦ μ.quantile (((k : ℝ) + 1) / ((m : ℝ) + 1))) := rfl

/-- Explicit normalized Dirac-sum representation of `ProbabilityTheory.discretizeLaw`. -/
theorem discretizeLaw_eq_smul_sum_dirac (μ : Measure ℝ) (m : ℕ) :
    discretizeLaw μ m =
      (m : ℝ≥0∞)⁻¹ •
        ∑ k : Fin m, Measure.dirac (μ.quantile (((k : ℝ) + 1) / ((m : ℝ) + 1))) := by
  ext t ht
  simp [discretizeLaw_def, Measure.uniformOfFinset, Measure.map_apply (measurable_of_finite _) ht,
    _root_.sum_apply, smul_apply, Measure.dirac_apply' _ ht, Finset.mul_sum]
  rfl

/-- For nonzero `m`, `ProbabilityTheory.discretizeLaw μ m` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureDiscretizeLaw (μ : Measure ℝ) (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (discretizeLaw μ m) := by
  rw [discretizeLaw_def]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  infer_instance

/-- For `1 ≤ m`, `ProbabilityTheory.discretizeLaw μ m` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_discretizeLaw (μ : Measure ℝ) {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (discretizeLaw μ m) := by
  have : NeZero m := ⟨by omega⟩
  infer_instance

/-- Exact counting formula for the real `discretizeLaw μ m`-mass of any measurable set `t ⊆ ℝ`. -/
theorem discretizeLaw_real_apply (μ : Measure ℝ) (m : ℕ) {t : Set ℝ} (ht : MeasurableSet t) :
    (discretizeLaw μ m).real t =
      ({k : Fin m | μ.quantile (((k : ℝ) + 1) / ((m : ℝ) + 1)) ∈ t}.ncard : ℝ) / (m : ℝ) := by
  classical
  rw [discretizeLaw_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.measureReal_map_uniformOn_finset_apply _ _ ht, Finset.card_univ, Fintype.card_fin]
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext k
  simp

/-- For `1 ≤ m`, `discretizeLaw μ m` is concentrated on a finite set `S : Finset ℝ` whose atoms all
carry rational probabilities `c / m` (`c : ℕ`). -/
theorem exists_finset_support_discretizeLaw (μ : Measure ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ S : Finset ℝ, (discretizeLaw μ m) (S : Set ℝ)ᶜ = 0 ∧
      ∀ y ∈ S, ∃ c : ℕ, (discretizeLaw μ m).real {y} = (c : ℝ) / (m : ℝ) := by
  classical
  have _ : IsProbabilityMeasure (discretizeLaw μ m) := isProbabilityMeasure_discretizeLaw μ hm
  let q : Fin m → ℝ := fun k ↦ μ.quantile (((k : ℝ) + 1) / ((m : ℝ) + 1))
  let S : Finset ℝ := Finset.univ.image q
  refine ⟨S, ?_, ?_⟩
  · rw [discretizeLaw_def, Measure.map_apply (measurable_of_finite q) S.measurableSet.compl]
    have hpre : q ⁻¹' (S : Set ℝ)ᶜ = ∅ := by ext k; simp [S, q]
    rw [hpre, measure_empty]
  · intro y _
    refine ⟨{k : Fin m | q k = y}.ncard, ?_⟩
    simpa [q] using discretizeLaw_real_apply μ m (measurableSet_singleton y)

private lemma card_fin_filter_lt_eq_min (m r : ℕ) :
    (Finset.univ.filter fun k : Fin m ↦ k.val < r).card = min m r := by
  have himg : (Finset.univ.filter fun k : Fin m ↦ k.val < r).image Fin.val =
      Finset.range (min m r) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      lt_min_iff]
    exact ⟨by rintro ⟨k, hkr, rfl⟩; exact ⟨k.isLt, hkr⟩, fun ⟨hjm, hjr⟩ ↦ ⟨⟨j, hjm⟩, hjr, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- **Uniform Kolmogorov CDF approximation**: for every measure `μ` on `ℝ`, integer `m ≥ 1`, and
cutoff `t ∈ ℝ`, `|cdf (discretizeLaw μ m) t - cdf μ t| ≤ 1 / m`. -/
theorem abs_cdf_discretizeLaw_sub_le (μ : Measure ℝ) {m : ℕ}
    (hm : 1 ≤ m) (t : ℝ) :
    |cdf (discretizeLaw μ m) t - cdf μ t| ≤ 1 / (m : ℝ) := by
  classical
  have _ : IsProbabilityMeasure (discretizeLaw μ m) := isProbabilityMeasure_discretizeLaw μ hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hF0 : 0 ≤ cdf μ t := cdf_nonneg μ t
  have hF1 : cdf μ t ≤ 1 := cdf_le_one μ t
  let r : ℕ := ⌊((m : ℝ) + 1) * cdf μ t⌋₊
  have hr_nonneg : 0 ≤ ((m : ℝ) + 1) * cdf μ t := by positivity
  rw [cdf_eq_real (discretizeLaw μ m), discretizeLaw_real_apply μ m measurableSet_Iic]
  have hncard : {k : Fin m | μ.quantile (((k : ℝ) + 1) / ((m : ℝ) + 1)) ∈ Set.Iic t}.ncard =
      min m r := by
    rw [← card_fin_filter_lt_eq_min m r, ← Set.ncard_coe_finset]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hk0 : 0 < ((k : ℝ) + 1) / ((m : ℝ) + 1) := by positivity
    have hk1 : ((k : ℝ) + 1) / ((m : ℝ) + 1) < 1 := by
      rw [div_lt_one hm1_pos]
      have hklt : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr k.isLt
      linarith
    rw [μ.quantile_le_iff hk0 hk1, div_le_iff₀' hm1_pos]
    have hnat : (k : ℝ) + 1 = ((k.val + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hnat, ← Nat.le_floor_iff hr_nonneg]
    exact Nat.succ_le_iff
  rw [hncard]
  rcases le_or_gt m r with hmr | hrm
  · rw [min_eq_left hmr, div_self hm_pos.ne']
    have hmr_real : (m : ℝ) ≤ ((m : ℝ) + 1) * cdf μ t :=
      (Nat.cast_le.mpr hmr).trans (Nat.floor_le hr_nonneg)
    rw [abs_of_nonneg (by linarith), le_div_iff₀ hm_pos]
    nlinarith
  · rw [min_eq_right hrm.le]
    have hr_le : (r : ℝ) ≤ ((m : ℝ) + 1) * cdf μ t := Nat.floor_le hr_nonneg
    have hr_lt : ((m : ℝ) + 1) * cdf μ t < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have heq : (r : ℝ) / (m : ℝ) - cdf μ t = ((r : ℝ) - (m : ℝ) * cdf μ t) / (m : ℝ) := by
      field_simp
    rw [heq, abs_div, abs_of_pos hm_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hm_pos.le

/-- **Uniform half-open interval approximation**: for every probability measure `μ` on `ℝ`,
`m ≥ 1`, and `x, h ∈ ℝ`,
`|(discretizeLaw μ m).real (Set.Ioc x (x + h)) - μ.real (Set.Ioc x (x + h))| ≤ 2 / m`. -/
theorem abs_discretizeLaw_real_Ioc_sub_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 1 ≤ m) (x h : ℝ) :
    |(discretizeLaw μ m).real (Set.Ioc x (x + h)) - μ.real (Set.Ioc x (x + h))| ≤
      2 / (m : ℝ) := by
  have _ : IsProbabilityMeasure (discretizeLaw μ m) := isProbabilityMeasure_discretizeLaw μ hm
  rcases lt_or_ge h 0 with hh | hh
  · rw [Set.Ioc_eq_empty (not_lt.mpr (by linarith)), measureReal_empty, measureReal_empty, sub_self,
      abs_zero]
    positivity
  · have hle : x ≤ x + h := by linarith
    rw [(discretizeLaw μ m).measureReal_Ioc_eq_cdf_sub hle, μ.measureReal_Ioc_eq_cdf_sub hle]
    have h1 := abs_cdf_discretizeLaw_sub_le μ hm (x + h)
    have h2 := abs_cdf_discretizeLaw_sub_le μ hm x
    have hsplit : (cdf (discretizeLaw μ m) (x + h) - cdf (discretizeLaw μ m) x) -
        (cdf μ (x + h) - cdf μ x) =
        (cdf (discretizeLaw μ m) (x + h) - cdf μ (x + h)) -
          (cdf (discretizeLaw μ m) x - cdf μ x) := by ring
    rw [hsplit]
    calc |(cdf (discretizeLaw μ m) (x + h) - cdf μ (x + h)) -
            (cdf (discretizeLaw μ m) x - cdf μ x)|
      _ ≤ |cdf (discretizeLaw μ m) (x + h) - cdf μ (x + h)| +
            |cdf (discretizeLaw μ m) x - cdf μ x| := abs_sub _ _
      _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) := add_le_add h1 h2
      _ = 2 / (m : ℝ) := by ring

/-- Pointwise interval-mass stability implies stability of `levyConcMeasure`. -/
theorem abs_levyConcMeasure_sub_le_of_forall (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {h δ : ℝ}
    (hbound : ∀ x : ℝ, |μ.real (Set.Ioc x (x + h)) - ν.real (Set.Ioc x (x + h))| ≤ δ) :
    |levyConcMeasure μ h - levyConcMeasure ν h| ≤ δ := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, levyConcMeasure_le_iff]
    intro x
    linarith [(abs_sub_le_iff.mp (hbound x)).1, measureReal_Ioc_le_levyConcMeasure ν h x]
  · rw [sub_le_iff_le_add, levyConcMeasure_le_iff]
    intro x
    linarith [(abs_sub_le_iff.mp (hbound x)).2, measureReal_Ioc_le_levyConcMeasure μ h x]

/-- **Concentration approximation for `discretizeLaw`**: for every probability measure `μ` on `ℝ`,
`m ≥ 1`, and scale `h ∈ ℝ`,
`|levyConcMeasure (discretizeLaw μ m) h - levyConcMeasure μ h| ≤ 2 / m`. -/
theorem abs_levyConcMeasure_discretizeLaw_sub_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 1 ≤ m) (h : ℝ) :
    |levyConcMeasure (discretizeLaw μ m) h - levyConcMeasure μ h| ≤ 2 / (m : ℝ) := by
  have _ : IsProbabilityMeasure (discretizeLaw μ m) := isProbabilityMeasure_discretizeLaw μ hm
  exact abs_levyConcMeasure_sub_le_of_forall (discretizeLaw μ m) μ
    (fun x ↦ abs_discretizeLaw_real_Ioc_sub_le μ hm x h)

end Discretization

section HybridTelescoping

private lemma pi_sum_Ioc_eq_prod_succ {n : ℕ} (ρ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] (x h : ℝ) :
    (Measure.pi ρ).real {z : Fin (n + 1) → ℝ | (∑ i, z i) ∈ Set.Ioc x (x + h)} =
      ((ρ 0).prod (Measure.pi fun j : Fin n ↦ ρ j.succ)).real
        {p : ℝ × (Fin n → ℝ) | p.1 + (∑ j, p.2 j) ∈ Set.Ioc x (x + h)} := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp := (measurePreserving_piFinSuccAbove ρ 0).symm
  have hset : e.symm ⁻¹' {z : Fin (n + 1) → ℝ | (∑ i, z i) ∈ Set.Ioc x (x + h)} =
      {p : ℝ × (Fin n → ℝ) | p.1 + (∑ j, p.2 j) ∈ Set.Ioc x (x + h)} := by
    ext ⟨z₀, w⟩
    simp [e, Fin.sum_univ_succ]
  have hmE : MeasurableSet {z : Fin (n + 1) → ℝ | (∑ i, z i) ∈ Set.Ioc x (x + h)} :=
    measurableSet_Ioc.preimage (by fun_prop)
  rw [measureReal_def, ← hmp.measure_preimage hmE.nullMeasurableSet, hset, ← measureReal_def]
  simp only [Fin.zero_succAbove]

/-- **Hybrid product-sum telescoping**: if `μ, ν : Fin n → Measure ℝ` are probability measures with
`|(μ i).real (x, x + h] - (ν i).real (x, x + h]| ≤ δ` uniformly in `i` and `x`, then the sum of
coordinates under `Measure.pi μ` and `Measure.pi ν` differs in probability on `(x, x + h]` by at
most `n * δ`. -/
theorem abs_pi_sum_Ioc_sub_le {n : ℕ} (μ ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] {h δ : ℝ}
    (hbound : ∀ i x, |(μ i).real (Set.Ioc x (x + h)) - (ν i).real (Set.Ioc x (x + h))| ≤ δ)
    (x : ℝ) :
    |(Measure.pi μ).real {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc x (x + h)} -
        (Measure.pi ν).real {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc x (x + h)}| ≤
      (n : ℝ) * δ := by
  induction n generalizing x with
  | zero =>
    by_cases h0 : x < 0 ∧ 0 ≤ x + h <;> simp [h0]
  | succ n ih =>
    rw [pi_sum_Ioc_eq_prod_succ μ x h, pi_sum_Ioc_eq_prod_succ ν x h]
    let Pμ : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n ↦ μ j.succ
    let Pν : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n ↦ ν j.succ
    let E : Set (ℝ × (Fin n → ℝ)) :=
      {p : ℝ × (Fin n → ℝ) | p.1 + (∑ j, p.2 j) ∈ Set.Ioc x (x + h)}
    have hmE : MeasurableSet E := measurableSet_Ioc.preimage (by fun_prop)
    let f : ℝ × (Fin n → ℝ) → ℝ := E.indicator 1
    have hf_μPμ : Integrable f ((μ 0).prod Pμ) := (integrable_const (1 : ℝ)).indicator hmE
    have hf_νPμ : Integrable f ((ν 0).prod Pμ) := (integrable_const (1 : ℝ)).indicator hmE
    have hf_νPν : Integrable f ((ν 0).prod Pν) := (integrable_const (1 : ℝ)).indicator hmE
    have hslice_right : ∀ (α : Measure ℝ) [IsProbabilityMeasure α] (w : Fin n → ℝ),
        ∫ z₀, f (z₀, w) ∂α =
          α.real (Set.Ioc (x - ∑ j, w j) ((x - ∑ j, w j) + h)) := by
      intro α _ w
      have hfw : (fun z₀ : ℝ ↦ f (z₀, w)) =
          (Set.Ioc (x - ∑ j, w j) ((x - ∑ j, w j) + h)).indicator (1 : ℝ → ℝ) := by
        ext z₀
        simp only [f, E, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, Set.mem_Ioc]
        congr 1
        exact propext ⟨fun h1 ↦ ⟨by linarith [h1.1], by linarith [h1.2]⟩,
          fun h1 ↦ ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
      rw [hfw, integral_indicator_one measurableSet_Ioc]
    have hslice_left : ∀ (β : Measure (Fin n → ℝ)) [IsProbabilityMeasure β] (z₀ : ℝ),
        ∫ w, f (z₀, w) ∂β =
          β.real {w : Fin n → ℝ | (∑ j, w j) ∈ Set.Ioc (x - z₀) ((x - z₀) + h)} := by
      intro β _ z₀
      have hmS : MeasurableSet {w : Fin n → ℝ | (∑ j, w j) ∈ Set.Ioc (x - z₀) ((x - z₀) + h)} :=
        measurableSet_Ioc.preimage (by fun_prop)
      have hfz : (fun w : Fin n → ℝ ↦ f (z₀, w)) =
          ({w : Fin n → ℝ | (∑ j, w j) ∈ Set.Ioc (x - z₀) ((x - z₀) + h)}).indicator 1 := by
        ext w
        simp only [f, E, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, Set.mem_Ioc]
        congr 1
        exact propext ⟨fun h1 ↦ ⟨by linarith [h1.1], by linarith [h1.2]⟩,
          fun h1 ↦ ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
      rw [hfz, integral_indicator_one hmS]
    have hstep1 : |((μ 0).prod Pμ).real E - ((ν 0).prod Pμ).real E| ≤ δ := by
      rw [← integral_indicator_one hmE, ← integral_indicator_one hmE]
      change |∫ p, f p ∂((μ 0).prod Pμ) - ∫ p, f p ∂((ν 0).prod Pμ)| ≤ δ
      rw [integral_prod_symm f hf_μPμ, integral_prod_symm f hf_νPμ,
        ← integral_sub hf_μPμ.integral_prod_right hf_νPμ.integral_prod_right]
      rw [← Real.norm_eq_abs]
      calc ‖∫ w, (∫ z₀, f (z₀, w) ∂μ 0 - ∫ z₀, f (z₀, w) ∂ν 0) ∂Pμ‖
        _ ≤ ∫ w, ‖∫ z₀, f (z₀, w) ∂μ 0 - ∫ z₀, f (z₀, w) ∂ν 0‖ ∂Pμ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _, δ ∂Pμ := by
          refine integral_mono (hf_μPμ.integral_prod_right.sub hf_νPμ.integral_prod_right).norm
            (integrable_const δ) fun w ↦ ?_
          rw [Real.norm_eq_abs, hslice_right (μ 0) w, hslice_right (ν 0) w]
          exact hbound 0 (x - ∑ j, w j)
        _ = δ := by simp
    have hstep2 : |((ν 0).prod Pμ).real E - ((ν 0).prod Pν).real E| ≤ (n : ℝ) * δ := by
      rw [← integral_indicator_one hmE, ← integral_indicator_one hmE]
      change |∫ p, f p ∂((ν 0).prod Pμ) - ∫ p, f p ∂((ν 0).prod Pν)| ≤ (n : ℝ) * δ
      rw [integral_prod f hf_νPμ, integral_prod f hf_νPν,
        ← integral_sub hf_νPμ.integral_prod_left hf_νPν.integral_prod_left, ← Real.norm_eq_abs]
      calc ‖∫ z₀, (∫ w, f (z₀, w) ∂Pμ - ∫ w, f (z₀, w) ∂Pν) ∂ν 0‖
        _ ≤ ∫ z₀, ‖∫ w, f (z₀, w) ∂Pμ - ∫ w, f (z₀, w) ∂Pν‖ ∂ν 0 :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _, (n : ℝ) * δ ∂ν 0 := by
          refine integral_mono (hf_νPμ.integral_prod_left.sub hf_νPν.integral_prod_left).norm
            (integrable_const _) fun z₀ ↦ ?_
          rw [Real.norm_eq_abs, hslice_left Pμ z₀, hslice_left Pν z₀]
          exact ih (fun j ↦ μ j.succ) (fun j ↦ ν j.succ) (fun j y ↦ hbound j.succ y) (x - z₀)
        _ = (n : ℝ) * δ := by simp
    calc |((μ 0).prod Pμ).real E - ((ν 0).prod Pν).real E|
      _ ≤ |((μ 0).prod Pμ).real E - ((ν 0).prod Pμ).real E| +
            |((ν 0).prod Pμ).real E - ((ν 0).prod Pν).real E| := abs_sub_le _ _ _
      _ ≤ δ + (n : ℝ) * δ := add_le_add hstep1 hstep2
      _ = ((n + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- **Concentration stability for product sums**: under the hypotheses of `abs_pi_sum_Ioc_sub_le`,
the Lévy concentrations of `∑ i, z i` under `Measure.pi μ` and `Measure.pi ν` differ by at most
`n * δ`. -/
theorem abs_levyConcHalfOpen_sum_pi_sub_le {n : ℕ} (μ ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] {h δ : ℝ}
    (hbound : ∀ i x, |(μ i).real (Set.Ioc x (x + h)) - (ν i).real (Set.Ioc x (x + h))| ≤ δ) :
    |levyConcHalfOpen (fun z : Fin n → ℝ ↦ ∑ i, z i) (Measure.pi μ) h -
        levyConcHalfOpen (fun z : Fin n → ℝ ↦ ∑ i, z i) (Measure.pi ν) h| ≤
      (n : ℝ) * δ := by
  rw [levyConcHalfOpen_def, levyConcHalfOpen_def]
  have hm : Measurable (fun z : Fin n → ℝ ↦ ∑ i, z i) := by fun_prop
  refine abs_levyConcMeasure_sub_le_of_forall _ _ fun x ↦ ?_
  rw [map_measureReal_apply hm measurableSet_Ioc, map_measureReal_apply hm measurableSet_Ioc]
  exact abs_pi_sum_Ioc_sub_le μ ν hbound x

/-- For mutually independent real random variables `X i : Ω → ℝ` indexed by a finite type `ι`, the
law of `∑ i, X i` equals the law of the coordinate sum under `Measure.pi (fun i ↦ P.map (X i))`. -/
theorem map_sum_eq_map_sum_pi {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) :
    P.map (fun ω ↦ ∑ i, X i ω) =
      (Measure.pi (fun i ↦ P.map (X i))).map (fun z ↦ ∑ i, z i) := by
  rw [← hindep.map_fun_eq_pi_map hX,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (.of_eval hX)]
  rfl

/-- For mutually independent real random variables `X i : Ω → ℝ` indexed by a finite type `ι`,
`levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h` depends only on the marginal laws `P.map (X i)`. -/
theorem levyConcHalfOpen_sum_eq_levyConcHalfOpen_sum_pi {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (h : ℝ) :
    levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h =
      levyConcHalfOpen (fun z ↦ ∑ i, z i) (Measure.pi (fun i ↦ P.map (X i))) h := by
  rw [levyConcHalfOpen_def, levyConcHalfOpen_def, map_sum_eq_map_sum_pi hindep hX]

/-- Discretizing each factor of `Measure.pi μ` at level `m ≥ 1` perturbs every half-open interval
probability of `∑ i : Fin n, z i` by at most `2 * n / m`. -/
theorem abs_pi_sum_discretizeLaw_Ioc_sub_le {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {m : ℕ} (hm : 1 ≤ m) (x h : ℝ) :
    |(Measure.pi (fun i ↦ discretizeLaw (μ i) m)).real
          {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc x (x + h)} -
        (Measure.pi μ).real {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc x (x + h)}| ≤
      2 * (n : ℝ) / (m : ℝ) := by
  have _ : ∀ i, IsProbabilityMeasure (discretizeLaw (μ i) m) :=
    fun i ↦ isProbabilityMeasure_discretizeLaw (μ i) hm
  have htele := abs_pi_sum_Ioc_sub_le (fun i ↦ discretizeLaw (μ i) m) μ
    (fun i y ↦ abs_discretizeLaw_real_Ioc_sub_le (μ i) hm y h) x
  linarith [show (n : ℝ) * (2 / (m : ℝ)) = 2 * (n : ℝ) / (m : ℝ) by ring]

/-- Discretizing each factor of `Measure.pi μ` at level `m ≥ 1` perturbs the Lévy concentration
function of `∑ i : Fin n, z i` by at most `2 * n / m`. -/
theorem abs_levyConcHalfOpen_sum_discretizeLaw_sub_le {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {m : ℕ} (hm : 1 ≤ m) (h : ℝ) :
    |levyConcHalfOpen (fun z : Fin n → ℝ ↦ ∑ i, z i)
          (Measure.pi (fun i ↦ discretizeLaw (μ i) m)) h -
        levyConcHalfOpen (fun z : Fin n → ℝ ↦ ∑ i, z i) (Measure.pi μ) h| ≤
      2 * (n : ℝ) / (m : ℝ) := by
  have _ : ∀ i, IsProbabilityMeasure (discretizeLaw (μ i) m) :=
    fun i ↦ isProbabilityMeasure_discretizeLaw (μ i) hm
  have htele := abs_levyConcHalfOpen_sum_pi_sub_le (fun i ↦ discretizeLaw (μ i) m) μ
    (h := h) (fun i y ↦ abs_discretizeLaw_real_Ioc_sub_le (μ i) hm y h)
  linarith [show (n : ℝ) * (2 / (m : ℝ)) = 2 * (n : ℝ) / (m : ℝ) by ring]

end HybridTelescoping

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

private lemma uniformOfFinset_zero_three_real {s : Set ℝ} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] :
    (Measure.uniformOfFinset ({0, 3} : Finset ℝ)).real s =
      ((if (0 : ℝ) ∈ s then (1 : ℝ) else 0) + (if (3 : ℝ) ∈ s then (1 : ℝ) else 0)) / 2 := by
  have hcard : ({0, 3} : Finset ℝ).card = 2 := by norm_num
  have h03 : (0 : ℝ) ≠ 3 := by norm_num
  rw [measureReal_def, Measure.uniformOfFinset, hcard, _root_.sum_apply, Finset.sum_pair h03]
  simp only [smul_apply, Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply,
    smul_eq_mul, Nat.cast_ofNat]
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h3 : (3 : ℝ) ∈ s
  · simp only [h0, h3, ↓reduceIte, mul_one, ENNReal.inv_two_add_inv_two, ENNReal.toReal_one]
    norm_num
  · simp only [h0, h3, ↓reduceIte, mul_one, mul_zero, add_zero, ENNReal.toReal_inv]
    norm_num
  · simp only [h0, h3, ↓reduceIte, mul_zero, mul_one, zero_add, ENNReal.toReal_inv]
    norm_num
  · simp only [h0, h3, ↓reduceIte, mul_zero, add_zero, ENNReal.toReal_zero]
    norm_num

private lemma isProbabilityMeasure_uniformOfFinset_zero_three :
    IsProbabilityMeasure (Measure.uniformOfFinset ({0, 3} : Finset ℝ)) := by
  constructor
  have h03 : (0 : ℝ) ≠ 3 := by norm_num
  have hcard : ({0, 3} : Finset ℝ).card = 2 := by norm_num
  simp [Measure.uniformOfFinset, hcard, smul_apply, Finset.sum_pair h03,
    ENNReal.inv_two_add_inv_two]

/-- Concrete `[Nontrivial]` witness comparing the two-point uniform law on `{0, 3}` with
`Measure.dirac 0`: at scale `h = 2`, `levyConcMeasure` is `1 / 2` on `{0, 3}` versus `1` on
`Measure.dirac 0`, while at scale `h = 3` the half-open concentration on `{0, 3}` is `1 / 2`
whereas the closed-interval concentration is `1`. -/
theorem levyConcMeasure_twoPoint_zero_three_witness :
    let μ := Measure.uniformOfFinset ({0, 3} : Finset ℝ)
    levyConcMeasure μ 2 = 1 / 2 ∧
      levyConcMeasure (Measure.dirac (0 : ℝ)) 2 = 1 ∧
      levyConcMeasure μ 3 = 1 / 2 ∧
      levyConcClosedMeasure μ 3 = 1 := by
  classical
  intro μ
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_zero_three
  have hμ2 : levyConcMeasure μ 2 = 1 / 2 := by
    refine le_antisymm ((levyConcMeasure_le_iff μ).mpr fun x ↦ ?_) ?_
    · rw [uniformOfFinset_zero_three_real measurableSet_Ioc]
      by_cases h0 : (0 : ℝ) ∈ Set.Ioc x (x + 2)
      · have h3 : (3 : ℝ) ∉ Set.Ioc x (x + 2) := fun h3 ↦ by linarith [h0.1, h3.2]
        simp [h0, h3]
      · by_cases h3 : (3 : ℝ) ∈ Set.Ioc x (x + 2) <;> simp [h0, h3]
    · have hval : μ.real (Set.Ioc (-1 : ℝ) (-1 + 2)) = 1 / 2 := by
        rw [uniformOfFinset_zero_three_real measurableSet_Ioc]
        norm_num
      exact hval ▸ measureReal_Ioc_le_levyConcMeasure μ 2 (-1)
  have hdirac : levyConcMeasure (Measure.dirac (0 : ℝ)) 2 = 1 := by simp
  have hμ3 : levyConcMeasure μ 3 = 1 / 2 := by
    refine le_antisymm ((levyConcMeasure_le_iff μ).mpr fun x ↦ ?_) ?_
    · rw [uniformOfFinset_zero_three_real measurableSet_Ioc]
      by_cases h0 : (0 : ℝ) ∈ Set.Ioc x (x + 3)
      · have h3 : (3 : ℝ) ∉ Set.Ioc x (x + 3) := fun h3 ↦ by linarith [h0.1, h3.2]
        simp [h0, h3]
      · by_cases h3 : (3 : ℝ) ∈ Set.Ioc x (x + 3) <;> simp [h0, h3]
    · exact hμ2 ▸ levyConcMeasure_mono μ (by norm_num : (2 : ℝ) ≤ 3)
  have hclosed3 : levyConcClosedMeasure μ 3 = 1 := by
    refine le_antisymm ((levyConcClosedMeasure_le_iff μ).mpr fun _ ↦ measureReal_le_one) ?_
    have hval : μ.real (Set.Icc (0 : ℝ) (0 + 3)) = 1 := by
      rw [uniformOfFinset_zero_three_real measurableSet_Icc]
      norm_num
    exact hval ▸ measureReal_Icc_le_levyConcClosedMeasure μ 3 0
  exact ⟨hμ2, hdirac, hμ3, hclosed3⟩

/-- Concrete `[Nontrivial]` witness at `m = 2`: `discretizeLaw` recovers the two-point uniform law
on `{0, 3}` identically, with `levyConcMeasure (discretizeLaw μ 2) 2 = 1 / 2`. -/
theorem discretizeLaw_twoPoint_zero_three_witness :
    let μ := Measure.uniformOfFinset ({0, 3} : Finset ℝ)
    discretizeLaw μ 2 = μ ∧ levyConcMeasure (discretizeLaw μ 2) 2 = 1 / 2 := by
  classical
  intro μ
  have h03 : (0 : ℝ) ≠ 3 := by norm_num
  have hcard : ({0, 3} : Finset ℝ).card = 2 := by norm_num
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_zero_three
  have hcdf : ∀ t : ℝ, cdf μ t =
      ((if (0 : ℝ) ≤ t then (1 : ℝ) else 0) + (if (3 : ℝ) ≤ t then (1 : ℝ) else 0)) / 2 := by
    intro t
    rw [cdf_eq_real, uniformOfFinset_zero_three_real measurableSet_Iic]
    simp
  have hq13 : μ.quantile (1 / 3) = 0 := by
    refine eq_of_forall_ge_iff fun t ↦ ?_
    rw [μ.quantile_le_iff (by norm_num) (by norm_num), hcdf t]
    by_cases ht0 : (0 : ℝ) ≤ t
    · by_cases ht3 : (3 : ℝ) ≤ t <;> simp only [ht0, ht3, ↓reduceIte] <;> norm_num
    · have ht3 : ¬ (3 : ℝ) ≤ t := by linarith
      simp only [ht0, ht3, ↓reduceIte]
      norm_num
  have hq23 : μ.quantile (2 / 3) = 3 := by
    refine eq_of_forall_ge_iff fun t ↦ ?_
    rw [μ.quantile_le_iff (by norm_num) (by norm_num), hcdf t]
    by_cases ht3 : (3 : ℝ) ≤ t
    · have ht0 : (0 : ℝ) ≤ t := by linarith
      simp only [ht0, ht3, ↓reduceIte]
      norm_num
    · by_cases ht0 : (0 : ℝ) ≤ t <;> simp only [ht0, ht3, ↓reduceIte] <;> norm_num
  have hdisc : discretizeLaw μ 2 = μ := by
    rw [discretizeLaw_eq_smul_sum_dirac, Fin.sum_univ_two]
    have h0 : (((0 : Fin 2) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 1) = 1 / 3 := by push_cast; norm_num
    have h1 : (((1 : Fin 2) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by push_cast; norm_num
    rw [h0, h1, hq13, hq23]
    simp [μ, Measure.uniformOfFinset, hcard, Finset.sum_pair h03, smul_add]
  exact ⟨hdisc, hdisc.symm ▸ levyConcMeasure_twoPoint_zero_three_witness.1⟩

end Witnesses

end ProbabilityTheory
