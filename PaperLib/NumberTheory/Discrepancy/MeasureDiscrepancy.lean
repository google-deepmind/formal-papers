module

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import PaperLib.Probability.Permuton.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Real

/-!
# Measure-Theoretic Closed-Box Discrepancy, Bridges, and Quantile Bounds

Closed-box measure-theoretic star and rectangular discrepancies `measureStarDiscrepancy` and
`measureRectDiscrepancy` for Borel measures on $\mathbb{R}^d$, developed in Lean with standard
axioms:

* **Empirical and unit-cube measures**: normalized empirical measure `empiricalPointMeasure` of an
  $N$-point configuration $\mathcal{P} : \mathrm{Fin}\,N \to \alpha$ and product uniform measure
  `unitCubeMeasure` on $[0, 1]^d$, with probability-measure instances, support properties, and
  closed-box volume formulas.
* **Measure-theoretic star and rectangular discrepancies**: supremum definitions over closed
  anchored boxes $[\mathbf{0}, \mathbf{t}]$ ($\mathbf{t} \in [0, 1]^d$) and closed axis-aligned
  boxes $[\mathbf{x}, \mathbf{y}]$ ($\mathbf{x}, \mathbf{y} \in [0, 1]^d$, $x_i \le y_i$),
  boundedness above, pseudometric properties, and the $2^d$ inclusion-exclusion equivalence valid
  even in the presence of atoms.
* **Bridges to geometric discrepancy, Halton prefixes, and Hammersley point sets**: inequality
  $D_N^*(\mathcal{P}) / N \le D^*(\mu_{\mathcal{P}}, \mu_{[0, 1]^d})$ for arbitrary configurations,
  exact equality when $\mathcal{P} \subset [0, 1)^d$, Halton sequence bounds in all dimensions, and
  Hammersley $O_d((\log N)^{d - 1} / N)$ bounds (giving $O(\log N / N)$ in dimension $d = 2$).
* **Planar $\mathbb{R} \times \mathbb{R}$ bridges**: pushforward/pullback lemmas along
  `MeasurableEquiv.finTwoArrow` connecting $\mathrm{Fin}\,2 \to \mathbb{R}$ discrepancy with closed
  rectangles $[a_1, b_1] \times [a_2, b_2] \subseteq [0, 1]^2$ and bivariate permutons.
* **One-dimensional quantile bound and sharpness witnesses**: unconditional $1 / (2N) \le 1 / N$
  quantile upper bound for every Borel probability measure supported on $[0, 1]$, together with
  $N = 1$ and out-of-cube Dirac sharpness witnesses.

## Main declarations

* `NumberTheory.Discrepancy.empiricalPointMeasure`, `NumberTheory.Discrepancy.unitCubeMeasure`:
  empirical point-set measure and $d$-dimensional unit-cube uniform measure.
* `NumberTheory.Discrepancy.measureStarDiscrepancy`,
  `NumberTheory.Discrepancy.measureRectDiscrepancy`: closed-box star and rectangular discrepancies
  between Borel measures on $\mathbb{R}^d$.
* `NumberTheory.Discrepancy.measureStarDiscrepancy_le_measureRectDiscrepancy`,
  `NumberTheory.Discrepancy.measureRectDiscrepancy_le_two_pow_mul_star`:
  equivalence $D^*(\mu, \nu) \le D^{\mathrm{rect}}(\mu, \nu) \le 2^d D^*(\mu, \nu)$ for arbitrary
  finite Borel measures (including measures with atoms).
* `NumberTheory.Discrepancy.linfStarDiscrepancy_div_le_measureStarDiscrepancy`,
  `NumberTheory.Discrepancy.measureStarDiscrepancy_empiricalPointMeasure_unitCubeMeasure`,
  `NumberTheory.Discrepancy.exists_measureStarDiscrepancy_halton_le`,
  `NumberTheory.Discrepancy.hammersleyPointSet`,
  `NumberTheory.Discrepancy.exists_measureStarDiscrepancy_hammersley_le`,
  `NumberTheory.Discrepancy.exists_measureStarDiscrepancy_unitCubeMeasure_two_le`:
  bridges to `linfStarDiscrepancy`, Halton prefixes, and Hammersley point sets.
* `NumberTheory.Discrepancy.exists_measureStarDiscrepancy_dim_one_le`,
  `NumberTheory.Discrepancy.half_le_measureStarDiscrepancy_singleton_one`,
  `NumberTheory.Discrepancy.measureStarDiscrepancy_empiricalPointMeasure_dirac_neg_one`:
  one-dimensional generalized-quantile upper bound and hypothesis-sharpness witnesses in Lean with
  standard axioms.

## References

* Balázs Maga, *On the approximation of permutons*, arXiv:2605.02298 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Topology

namespace NumberTheory.Discrepancy

/-! ### 1. Empirical Point Measures and Unit-Cube Uniform Measure -/

/-- Normalized empirical measure $\mu_{\mathcal{P}} = N^{-1} \sum_{k : \mathrm{Fin}\,N}
\delta_{P_k}$ associated with an $N$-point configuration `P : Fin N → α` (evaluating to `0` when
`N = 0`). -/
noncomputable def empiricalPointMeasure {α : Type*} [MeasurableSpace α] {N : ℕ}
    (P : Fin N → α) : Measure α :=
  (N : ℝ≥0∞)⁻¹ • ∑ k : Fin N, Measure.dirac (P k)

/-- Definitional unfolding of `empiricalPointMeasure`. -/
theorem empiricalPointMeasure_def {α : Type*} [MeasurableSpace α] {N : ℕ} (P : Fin N → α) :
    empiricalPointMeasure P = (N : ℝ≥0∞)⁻¹ • ∑ k : Fin N, Measure.dirac (P k) := rfl

/-- At `N = 0`, `empiricalPointMeasure P` is the zero measure. -/
@[simp, grind =]
theorem empiricalPointMeasure_zero {α : Type*} [MeasurableSpace α] (P : Fin 0 → α) :
    empiricalPointMeasure P = 0 := by
  simp [empiricalPointMeasure_def]

/-- Evaluation of `empiricalPointMeasure P` on a measurable set `s`. -/
@[simp, grind =]
theorem empiricalPointMeasure_apply {α : Type*} [MeasurableSpace α] {N : ℕ}
    (P : Fin N → α) {s : Set α} (hs : MeasurableSet s)
    [DecidablePred fun k : Fin N ↦ P k ∈ s] :
    empiricalPointMeasure P s =
      (N : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun k ↦ P k ∈ s).card : ℝ≥0∞) := by
  have hsum : ∀ F : Finset (Fin N),
      (∑ k ∈ F, Measure.dirac (P k)) s = ((F.filter fun k ↦ P k ∈ s).card : ℝ≥0∞) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert k F hk ih =>
      rw [Finset.sum_insert hk, add_apply, Measure.dirac_apply' (P k) hs, ih,
        Finset.filter_insert]
      by_cases hks : P k ∈ s
      · simp [hks, hk, add_comm]
      · simp [hks]
  rw [empiricalPointMeasure_def, smul_apply, smul_eq_mul, hsum]

/-- Every `empiricalPointMeasure P` is a finite measure. -/
instance instIsFiniteMeasureEmpiricalPointMeasure {α : Type*} [MeasurableSpace α] {N : ℕ}
    (P : Fin N → α) : IsFiniteMeasure (empiricalPointMeasure P) where
  measure_univ_lt_top := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · rw [empiricalPointMeasure_apply P MeasurableSet.univ]
      simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N)]

/-- For `N ≠ 0` (`[NeZero N]`), `empiricalPointMeasure P` is a probability measure. -/
instance instIsProbabilityMeasureEmpiricalPointMeasure {α : Type*} [MeasurableSpace α] {N : ℕ}
    [NeZero N] (P : Fin N → α) : IsProbabilityMeasure (empiricalPointMeasure P) where
  measure_univ := by
    rw [empiricalPointMeasure_apply P MeasurableSet.univ]
    simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)]

/-- Real-valued evaluation of `empiricalPointMeasure P` on a measurable set `s`. -/
@[simp, grind =]
theorem empiricalPointMeasure_real_apply {α : Type*} [MeasurableSpace α] {N : ℕ}
    (P : Fin N → α) {s : Set α} (hs : MeasurableSet s)
    [DecidablePred fun k : Fin N ↦ P k ∈ s] :
    (empiricalPointMeasure P).real s =
      ((Finset.univ.filter fun k ↦ P k ∈ s).card : ℝ) / (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [measureReal_def, empiricalPointMeasure_apply P hs, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Decidability-free real evaluation of `empiricalPointMeasure P` on `Fin d → ℝ` via
`pointCount`. -/
theorem empiricalPointMeasure_real_eq_pointCount_div {d N : ℕ}
    (P : Fin N → Fin d → ℝ) {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) :
    (empiricalPointMeasure P).real s = (pointCount P s : ℝ) / (N : ℝ) := by
  classical
  rw [empiricalPointMeasure_real_apply P hs, pointCount_eq_card_filter]

/-- Reindexing `P` along `e : Fin M ≃ Fin N` preserves `empiricalPointMeasure`. -/
theorem empiricalPointMeasure_comp_equiv {α : Type*} [MeasurableSpace α] {M N : ℕ}
    (P : Fin N → α) (e : Fin M ≃ Fin N) :
    empiricalPointMeasure (P ∘ e) = empiricalPointMeasure P := by
  have hMN : M = N := Fintype.card_fin M ▸ Fintype.card_fin N ▸ Fintype.card_congr e
  ext s hs
  classical
  rw [empiricalPointMeasure_apply _ hs, empiricalPointMeasure_apply _ hs]
  congr 1
  · rw [hMN]
  · congr 1
    exact Finset.card_bij (fun k _ ↦ e k)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (Finset.mem_filter.mp hj).2⟩, e.apply_symm_apply j⟩)

/-- Pushing `empiricalPointMeasure P` forward along a measurable map `f` yields
`empiricalPointMeasure (f ∘ P)`. -/
theorem empiricalPointMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {N : ℕ}
    (P : Fin N → α) {f : α → β} (hf : Measurable f) :
    (empiricalPointMeasure P).map f = empiricalPointMeasure (f ∘ P) := by
  ext s hs
  classical
  rw [Measure.map_apply hf hs, empiricalPointMeasure_apply P (hf hs),
    empiricalPointMeasure_apply (f ∘ P) hs]
  rfl

/-- If every point of `P` lies in a measurable set `s`, then `empiricalPointMeasure P` assigns
measure zero to `sᶜ`. -/
theorem empiricalPointMeasure_compl_eq_zero {α : Type*} [MeasurableSpace α] {N : ℕ}
    {P : Fin N → α} {s : Set α} (hs : MeasurableSet s) (hP : ∀ k, P k ∈ s) :
    empiricalPointMeasure P sᶜ = 0 := by
  classical
  rw [empiricalPointMeasure_apply P hs.compl]
  have hempty : (Finset.univ.filter fun k : Fin N ↦ P k ∈ sᶜ) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k _ hk ↦ hk (hP k)
  rw [hempty]
  simp

/-- When every point of `P` lies in `[0, 1]^d`, `empiricalPointMeasure P` vanishes outside
`[0, 1]^d`. -/
theorem empiricalPointMeasure_compl_Icc {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    empiricalPointMeasure P (Set.Icc (0 : Fin d → ℝ) 1)ᶜ = 0 :=
  empiricalPointMeasure_compl_eq_zero isClosed_Icc.measurableSet hP

/-- Standard uniform Borel probability measure on $[0, 1]^d$, defined as the $d$-fold product of
`ProbabilityTheory.unitUniformMeasure`. -/
noncomputable def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ ProbabilityTheory.unitUniformMeasure

/-- Definitional unfolding of `unitCubeMeasure`. -/
theorem unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d = Measure.pi fun _ : Fin d ↦ ProbabilityTheory.unitUniformMeasure := rfl

/-- `unitCubeMeasure d` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureUnitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) := by
  rw [unitCubeMeasure_def]; infer_instance

private lemma Icc_pi_eq_univ_pi {d : ℕ} (x y : Fin d → ℝ) :
    Set.Icc x y = Set.pi Set.univ fun i : Fin d ↦ Set.Icc (x i) (y i) := by
  ext z; simp [Set.mem_Icc, Pi.le_def]

/-- `unitCubeMeasure d` coincides with Lebesgue measure restricted to `[0, 1]^d`. -/
theorem unitCubeMeasure_eq_restrict_Icc (d : ℕ) :
    unitCubeMeasure d = volume.restrict (Set.Icc (0 : Fin d → ℝ) 1) := by
  rw [unitCubeMeasure_def, Icc_pi_eq_univ_pi]
  simp_rw [ProbabilityTheory.unitUniformMeasure_def]
  exact (Measure.restrict_pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ))
    (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)).symm

/-- `unitCubeMeasure d` assigns measure zero to the complement of `[0, 1]^d`. -/
@[simp, grind =]
theorem unitCubeMeasure_compl_Icc (d : ℕ) :
    unitCubeMeasure d (Set.Icc (0 : Fin d → ℝ) 1)ᶜ = 0 := by
  rw [unitCubeMeasure_eq_restrict_Icc, Measure.restrict_apply isClosed_Icc.measurableSet.compl,
    Set.compl_inter_self, measure_empty]

/-- `unitCubeMeasure d` assigns measure `1` to the half-open unit cube
`PaperLib.MeasureTheory.unitCube d`.
-/
theorem unitCubeMeasure_unitCube (d : ℕ) :
    unitCubeMeasure d (PaperLib.MeasureTheory.unitCube d) = 1 := by
  rw [unitCubeMeasure_def, PaperLib.MeasureTheory.unitCube_def, Measure.pi_pi]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [ProbabilityTheory.unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr Set.Ico_subset_Icc_self, Real.volume_Ico]
  norm_num

/-- `unitCubeMeasure d` assigns measure zero to `(PaperLib.MeasureTheory.unitCube d)ᶜ`. -/
theorem unitCubeMeasure_compl_unitCube (d : ℕ) :
    unitCubeMeasure d (PaperLib.MeasureTheory.unitCube d)ᶜ = 0 := by
  rw [prob_compl_eq_zero_iff (measurableSet_unitCube d), unitCubeMeasure_unitCube]

/-- On any subset `B ⊆ [0, 1]^d`, `(unitCubeMeasure d).real B = volume.real B`. -/
theorem unitCubeMeasure_real_eq_volume_real_of_subset_Icc {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ⊆ Set.Icc (0 : Fin d → ℝ) 1) :
    (unitCubeMeasure d).real B = volume.real B := by
  rw [measureReal_def, measureReal_def, unitCubeMeasure_eq_restrict_Icc,
    Measure.restrict_apply' isClosed_Icc.measurableSet, Set.inter_eq_left.mpr hB]

/-- Real-valued `unitCubeMeasure d` volume of a closed box `Set.Icc x y` inside `[0, 1]^d`. -/
theorem unitCubeMeasure_real_Icc {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) :
    (unitCubeMeasure d).real (Set.Icc x y) = ∏ i : Fin d, (y i - x i) := by
  rw [measureReal_def, unitCubeMeasure_def, Icc_pi_eq_univ_pi, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hx0 : 0 ≤ x i := hx.1 i
  have hy1 : y i ≤ 1 := hy.2 i
  rw [ProbabilityTheory.unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc hx0 hy1), Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hxy i))]

/-- Real-valued `unitCubeMeasure d` volume of a closed anchored box `Set.Icc 0 t` for
`t ∈ [0, 1]^d`. -/
@[simp, grind =]
theorem unitCubeMeasure_real_Icc_zero {d : ℕ} {t : Fin d → ℝ}
    (ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    (unitCubeMeasure d).real (Set.Icc 0 t) = ∏ i : Fin d, t i := by
  simpa using unitCubeMeasure_real_Icc ⟨le_rfl, fun _ ↦ zero_le_one⟩ ht (fun i ↦ ht.1 i)

/-! ### 2. Closed-Box Measure-Theoretic Star and Rectangular Discrepancies -/

/-- Closed-box measure-theoretic star discrepancy
$D^*(\mu, \nu) = \sup_{\mathbf{t} \in [0, 1]^d} |\mu([\mathbf{0}, \mathbf{t}]) -
\nu([\mathbf{0}, \mathbf{t}])|$ between Borel measures on $\mathbb{R}^d$. -/
noncomputable def measureStarDiscrepancy {d : ℕ} (μ ν : Measure (Fin d → ℝ)) : ℝ :=
  sSup ((fun t ↦ |μ.real (Set.Icc 0 t) - ν.real (Set.Icc 0 t)|) '' Set.Icc (0 : Fin d → ℝ) 1)

/-- Definitional unfolding of `measureStarDiscrepancy`. -/
theorem measureStarDiscrepancy_def {d : ℕ} (μ ν : Measure (Fin d → ℝ)) :
    measureStarDiscrepancy μ ν =
      sSup ((fun t ↦ |μ.real (Set.Icc 0 t) - ν.real (Set.Icc 0 t)|) ''
        Set.Icc (0 : Fin d → ℝ) 1) := rfl

/-- Closed-box measure-theoretic rectangular (extreme) discrepancy
$D^{\mathrm{rect}}(\mu, \nu) = \sup_{\mathbf{x}, \mathbf{y} \in [0, 1]^d,\, x_i \le y_i}
|\mu([\mathbf{x}, \mathbf{y}]) - \nu([\mathbf{x}, \mathbf{y}])|$. -/
noncomputable def measureRectDiscrepancy {d : ℕ} (μ ν : Measure (Fin d → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
    (∀ i, x i ≤ y i) ∧ r = |μ.real (Set.Icc x y) - ν.real (Set.Icc x y)|}

/-- Definitional unfolding of `measureRectDiscrepancy`. -/
theorem measureRectDiscrepancy_def {d : ℕ} (μ ν : Measure (Fin d → ℝ)) :
    measureRectDiscrepancy μ ν =
      sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
        (∀ i, x i ≤ y i) ∧ r = |μ.real (Set.Icc x y) - ν.real (Set.Icc x y)|} := rfl

private lemma abs_measureReal_sub_le_max_univ {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Set α) :
    |μ.real s - ν.real s| ≤ max (μ.real Set.univ) (ν.real Set.univ) := by
  have hμ0 : 0 ≤ μ.real s := measureReal_nonneg
  have hν0 : 0 ≤ ν.real s := measureReal_nonneg
  have hμ1 : μ.real s ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ s)
  have hν1 : ν.real s ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ s)
  rw [abs_le]
  exact ⟨by linarith [le_max_right (μ.real Set.univ) (ν.real Set.univ)],
    by linarith [le_max_left (μ.real Set.univ) (ν.real Set.univ)]⟩

/-- Boundedness above of the supremum set defining `measureStarDiscrepancy`. -/
theorem bddAbove_measureStarDiscrepancy {d : ℕ} (μ ν : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove ((fun t ↦ |μ.real (Set.Icc 0 t) - ν.real (Set.Icc 0 t)|) ''
      Set.Icc (0 : Fin d → ℝ) 1) := by
  refine ⟨max (μ.real Set.univ) (ν.real Set.univ), ?_⟩
  rintro _ ⟨t, _, rfl⟩
  exact abs_measureReal_sub_le_max_univ μ ν (Set.Icc 0 t)

/-- Boundedness above of the supremum set defining `measureRectDiscrepancy`. -/
theorem bddAbove_measureRectDiscrepancy {d : ℕ} (μ ν : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      (∀ i, x i ≤ y i) ∧ r = |μ.real (Set.Icc x y) - ν.real (Set.Icc x y)|} := by
  refine ⟨max (μ.real Set.univ) (ν.real Set.univ), ?_⟩
  rintro _ ⟨x, _, y, _, _, rfl⟩
  exact abs_measureReal_sub_le_max_univ μ ν (Set.Icc x y)

/-- Pointwise anchored closed-box bound by `measureStarDiscrepancy`. -/
theorem abs_measureReal_Icc_zero_sub_le_measureStarDiscrepancy {d : ℕ}
    (μ ν : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {t : Fin d → ℝ} (ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    |μ.real (Set.Icc 0 t) - ν.real (Set.Icc 0 t)| ≤ measureStarDiscrepancy μ ν :=
  le_csSup (bddAbove_measureStarDiscrepancy μ ν) ⟨t, ht, rfl⟩

/-- Pointwise closed-rectangle bound by `measureRectDiscrepancy`. -/
theorem abs_measureReal_Icc_sub_le_measureRectDiscrepancy {d : ℕ}
    (μ ν : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {x y : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) :
    |μ.real (Set.Icc x y) - ν.real (Set.Icc x y)| ≤ measureRectDiscrepancy μ ν :=
  le_csSup (bddAbove_measureRectDiscrepancy μ ν) ⟨x, hx, y, hy, hxy, rfl⟩

/-- Nonnegativity of `measureStarDiscrepancy`. -/
theorem measureStarDiscrepancy_nonneg {d : ℕ} (μ ν : Measure (Fin d → ℝ)) :
    0 ≤ measureStarDiscrepancy μ ν := by
  rw [measureStarDiscrepancy_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, rfl⟩
  exact abs_nonneg _

/-- Nonnegativity of `measureRectDiscrepancy`. -/
theorem measureRectDiscrepancy_nonneg {d : ℕ} (μ ν : Measure (Fin d → ℝ)) :
    0 ≤ measureRectDiscrepancy μ ν := by
  rw [measureRectDiscrepancy_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, _, rfl⟩
  exact abs_nonneg _

/-- Self-discrepancy vanishes for `measureStarDiscrepancy`. -/
@[simp, grind =]
theorem measureStarDiscrepancy_self {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    measureStarDiscrepancy μ μ = 0 := by
  rw [measureStarDiscrepancy_def]
  have himg : ((fun t ↦ |μ.real (Set.Icc 0 t) - μ.real (Set.Icc 0 t)|) ''
      Set.Icc (0 : Fin d → ℝ) 1) = {0} := by
    ext r
    simp only [Set.mem_image, sub_self, abs_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, hr.symm⟩⟩
  rw [himg, csSup_singleton]

/-- Self-discrepancy vanishes for `measureRectDiscrepancy`. -/
@[simp, grind =]
theorem measureRectDiscrepancy_self {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    measureRectDiscrepancy μ μ = 0 := by
  rw [measureRectDiscrepancy_def]
  have hset : {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      (∀ i, x i ≤ y i) ∧ r = |μ.real (Set.Icc x y) - μ.real (Set.Icc x y)|} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, _, _, hr⟩ ↦ hr,
      fun hr ↦ ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩,
        fun _ ↦ le_rfl, hr⟩⟩
  rw [hset, csSup_singleton]

/-- Symmetry of `measureStarDiscrepancy`. -/
theorem measureStarDiscrepancy_comm {d : ℕ} (μ ν : Measure (Fin d → ℝ)) :
    measureStarDiscrepancy μ ν = measureStarDiscrepancy ν μ := by
  simp_rw [measureStarDiscrepancy_def, abs_sub_comm]

/-- Symmetry of `measureRectDiscrepancy`. -/
theorem measureRectDiscrepancy_comm {d : ℕ} (μ ν : Measure (Fin d → ℝ)) :
    measureRectDiscrepancy μ ν = measureRectDiscrepancy ν μ := by
  simp_rw [measureRectDiscrepancy_def, abs_sub_comm]

/-- Triangle inequality for `measureStarDiscrepancy`. -/
theorem measureStarDiscrepancy_triangle {d : ℕ} (μ ν ρ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    measureStarDiscrepancy μ ρ ≤ measureStarDiscrepancy μ ν + measureStarDiscrepancy ν ρ := by
  rw [measureStarDiscrepancy_def]
  refine csSup_le ⟨|μ.real (Set.Icc 0 0) - ρ.real (Set.Icc 0 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  calc |μ.real (Set.Icc 0 t) - ρ.real (Set.Icc 0 t)|
      ≤ |μ.real (Set.Icc 0 t) - ν.real (Set.Icc 0 t)| +
          |ν.real (Set.Icc 0 t) - ρ.real (Set.Icc 0 t)| :=
        abs_sub_le _ _ _
    _ ≤ measureStarDiscrepancy μ ν + measureStarDiscrepancy ν ρ :=
        add_le_add (abs_measureReal_Icc_zero_sub_le_measureStarDiscrepancy μ ν ht)
          (abs_measureReal_Icc_zero_sub_le_measureStarDiscrepancy ν ρ ht)

/-- Triangle inequality for `measureRectDiscrepancy`. -/
theorem measureRectDiscrepancy_triangle {d : ℕ} (μ ν ρ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    measureRectDiscrepancy μ ρ ≤ measureRectDiscrepancy μ ν + measureRectDiscrepancy ν ρ := by
  rw [measureRectDiscrepancy_def]
  refine csSup_le ⟨|μ.real (Set.Icc 0 0) - ρ.real (Set.Icc 0 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  calc |μ.real (Set.Icc x y) - ρ.real (Set.Icc x y)|
      ≤ |μ.real (Set.Icc x y) - ν.real (Set.Icc x y)| +
          |ν.real (Set.Icc x y) - ρ.real (Set.Icc x y)| :=
        abs_sub_le _ _ _
    _ ≤ measureRectDiscrepancy μ ν + measureRectDiscrepancy ν ρ :=
        add_le_add (abs_measureReal_Icc_sub_le_measureRectDiscrepancy μ ν hx hy hxy)
          (abs_measureReal_Icc_sub_le_measureRectDiscrepancy ν ρ hx hy hxy)

/-- For probability measures `μ` and `ν`, `measureRectDiscrepancy μ ν ≤ 1`. -/
theorem measureRectDiscrepancy_le_one {d : ℕ} (μ ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    measureRectDiscrepancy μ ν ≤ 1 := by
  rw [measureRectDiscrepancy_def]
  refine csSup_le ⟨|μ.real (Set.Icc 0 0) - ν.real (Set.Icc 0 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, _, y, _, _, rfl⟩
  simpa using abs_measureReal_sub_le_max_univ μ ν (Set.Icc x y)

/-- For probability measures `μ` and `ν`, `measureStarDiscrepancy μ ν ≤ 1`. -/
theorem measureStarDiscrepancy_le_one {d : ℕ} (μ ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    measureStarDiscrepancy μ ν ≤ 1 := by
  rw [measureStarDiscrepancy_def]
  refine csSup_le ⟨|μ.real (Set.Icc 0 0) - ν.real (Set.Icc 0 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, _, rfl⟩
  simpa using abs_measureReal_sub_le_max_univ μ ν (Set.Icc 0 t)

/-! ### 3. Inclusion-Exclusion Equivalence (Valid Even With Atoms) -/

/-- Closed-box star discrepancy never exceeds closed-box rectangular discrepancy. -/
theorem measureStarDiscrepancy_le_measureRectDiscrepancy {d : ℕ} (μ ν : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    measureStarDiscrepancy μ ν ≤ measureRectDiscrepancy μ ν := by
  rw [measureStarDiscrepancy_def]
  refine csSup_le ⟨|μ.real (Set.Icc 0 0) - ν.real (Set.Icc 0 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact abs_measureReal_Icc_sub_le_measureRectDiscrepancy μ ν
    ⟨le_rfl, fun _ ↦ zero_le_one⟩ ht (fun i ↦ ht.1 i)

private lemma prod_sub_eq_sum_powerset_fin {d : ℕ} (a b : Fin d → ℝ) :
    ∏ i : Fin d, (b i - a i) =
      ∑ s : Finset (Fin d), (-1 : ℝ) ^ (Finset.univ \ s).card *
        ∏ i : Fin d, if i ∈ s then b i else a i := by
  rw [show ∏ i : Fin d, (b i - a i) =
        ∏ i ∈ (Finset.univ : Finset (Fin d)), (b i + (-a i)) from
      Finset.prod_congr rfl fun _ _ ↦ sub_eq_add_neg _ _, Finset.prod_add,
    show (Finset.univ : Finset (Fin d)).powerset = Finset.univ by ext; simp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_neg, ← mul_assoc, mul_comm (∏ i ∈ s, b i), mul_assoc]
  congr 1; symm; rw [Finset.prod_ite]; congr 1 <;>
    exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl

private lemma indicator_univ_pi_eq_prod {d : ℕ} (s : Fin d → Set ℝ) (z : Fin d → ℝ) :
    (Set.pi Set.univ s).indicator (1 : (Fin d → ℝ) → ℝ) z =
      ∏ i : Fin d, (s i).indicator (1 : ℝ → ℝ) (z i) := by
  by_cases h : z ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Set.indicator_of_mem (h i (Set.mem_univ i)), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem h]
    obtain ⟨i, hi⟩ : ∃ i, z i ∉ s i := by simpa [Set.mem_pi] using h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm

private lemma indicator_Ioc_eq_sub_indicator_Icc {a b u : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    (Set.Ioc a b).indicator (1 : ℝ → ℝ) u =
      (Set.Icc 0 b).indicator (1 : ℝ → ℝ) u - (Set.Icc 0 a).indicator (1 : ℝ → ℝ) u := by
  by_cases hu0 : 0 ≤ u
  · by_cases hua : u ≤ a
    · have hub : u ≤ b := hua.trans hab
      simp [Set.mem_Ioc, Set.mem_Icc, hu0, hua, hub, not_lt.mpr hua]
    · push Not at hua
      by_cases hub : u ≤ b <;>
        simp [Set.mem_Ioc, Set.mem_Icc, hu0, hua, hub, not_le.mpr hua]
  · have hna : ¬ a < u := fun h ↦ hu0 (ha0.trans h.le)
    simp [Set.mem_Ioc, Set.mem_Icc, hu0, hna]

private lemma tendsto_measureReal_iInter {α : Type*} [MeasurableSpace α] (η : Measure α)
    [IsFiniteMeasure η] {B : ℕ → Set α} (hB_meas : ∀ m, MeasurableSet (B m))
    (hB_anti : Antitone B) :
    Tendsto (fun m ↦ η.real (B m)) atTop (𝓝 (η.real (⋂ m, B m))) := by
  simp_rw [measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top η _)).comp
    (MeasureTheory.tendsto_measure_iInter_atTop (fun m ↦ (hB_meas m).nullMeasurableSet)
      hB_anti ⟨0, measure_ne_top η (B 0)⟩)

/-- **Inclusion-exclusion bound for closed-box measure discrepancy** (valid for arbitrary finite
Borel measures `μ` and `ν`, even when `μ` or `ν` has atoms):
$D^{\mathrm{rect}}(\mu, \nu) \le 2^d D^*(\mu, \nu)$. -/
theorem measureRectDiscrepancy_le_two_pow_mul_star {d : ℕ} (μ ν : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    measureRectDiscrepancy μ ν ≤ (2 : ℝ) ^ d * measureStarDiscrepancy μ ν := by
  classical
  rw [measureRectDiscrepancy_def]
  refine csSup_le ⟨|μ.real (Set.Icc 0 0) - ν.real (Set.Icc 0 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  let a (i : Fin d) (m : ℕ) : ℝ := max 0 (x i - 1 / ((m : ℝ) + 1))
  let J (i : Fin d) (m : ℕ) : Set ℝ :=
    if x i = 0 then Set.Icc 0 (y i) else Set.Ioc (a i m) (y i)
  let B (m : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ J i m
  have ha0 (i : Fin d) (m : ℕ) : 0 ≤ a i m := le_max_left 0 _
  have hay (i : Fin d) (m : ℕ) : a i m ≤ y i := by
    refine max_le ((hx.1 i).trans (hxy i)) ?_
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith [hxy i]
  have hB_meas (m : ℕ) : MeasurableSet (B m) := by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    dsimp only [J]
    split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ioc]
  have hB_anti : Antitone B := fun m₁ m₂ hm z hz i _ ↦ by
    have hzi := hz i (Set.mem_univ i)
    by_cases hxi : x i = 0
    · simpa only [J, hxi, ↓reduceIte] using hzi
    · simp only [J, hxi, ↓reduceIte] at hzi ⊢
      have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      have ha_le : a i m₁ ≤ a i m₂ := max_le_max le_rfl (by linarith)
      exact ⟨ha_le.trans_lt hzi.1, hzi.2⟩
  have hB_inter : (⋂ m : ℕ, B m) = Set.Icc x y := by
    ext z
    rw [Set.mem_iInter, Icc_pi_eq_univ_pi, Set.mem_univ_pi]
    simp only [B, Set.mem_univ_pi]
    refine ⟨fun hz i ↦ ?_, fun hz m i ↦ ?_⟩
    · by_cases hxi : x i = 0
      · simpa [J, hxi] using hz 0 i
      · have hpos : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hxi)
        have hhi : z i ≤ y i := (by simpa [J, hxi] using hz 0 i : z i ∈ Set.Ioc _ _).2
        refine ⟨le_of_not_gt fun hlt ↦ ?_, hhi⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / (x i - z i))
        have hdiff_pos : 0 < x i - z i := sub_pos.mpr hlt
        have hm1 : 1 / ((m : ℝ) + 1) < x i - z i := by
          rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hdiff_pos]
          linarith
        have hzm : a i m < z i := (by simpa [J, hxi] using hz m i : z i ∈ Set.Ioc _ _).1
        have hle : x i - 1 / ((m : ℝ) + 1) ≤ a i m := le_max_right 0 _
        linarith
    · have hzi := hz i
      dsimp only [J]
      split_ifs with hxi
      · simpa [hxi] using hzi
      · have hpos : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hxi)
        have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        exact ⟨max_lt (hpos.trans_le hzi.1) (by linarith [hzi.1]), hzi.2⟩
  let S_valid : Finset (Finset (Fin d)) :=
    Finset.univ.filter fun s ↦ ∀ i : Fin d, x i = 0 → i ∈ s
  let corner (m : ℕ) (s : Finset (Fin d)) : Fin d → ℝ :=
    fun i ↦ if i ∈ s then y i else a i m
  have hcorner_mem (m : ℕ) (s : Finset (Fin d)) :
      corner m s ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ by dsimp only [corner]; split_ifs <;> [exact hy.1 i; exact ha0 i m],
     fun i ↦ by dsimp only [corner]; split_ifs <;> [exact hy.2 i; exact (hay i m).trans (hy.2 i)]⟩
  have hind_eq (m : ℕ) (z : Fin d → ℝ) :
      (B m).indicator (1 : (Fin d → ℝ) → ℝ) z =
        ∑ s ∈ S_valid, (-1 : ℝ) ^ (Finset.univ \ s).card *
          (Set.Icc 0 (corner m s)).indicator (1 : (Fin d → ℝ) → ℝ) z := by
    let f (i : Fin d) : ℝ := (Set.Icc 0 (y i)).indicator (1 : ℝ → ℝ) (z i)
    let g (i : Fin d) : ℝ :=
      if x i = 0 then 0 else (Set.Icc 0 (a i m)).indicator (1 : ℝ → ℝ) (z i)
    have hfg (i : Fin d) : (J i m).indicator (1 : ℝ → ℝ) (z i) = f i - g i := by
      dsimp only [J, f, g]
      split_ifs with hxi
      · ring
      · exact indicator_Ioc_eq_sub_indicator_Icc (ha0 i m) (hay i m)
    have hS_sub : S_valid ⊆ Finset.univ := Finset.subset_univ _
    rw [indicator_univ_pi_eq_prod, Finset.prod_congr rfl fun i _ ↦ hfg i,
      prod_sub_eq_sum_powerset_fin, ← Finset.sum_subset hS_sub]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_val := (Finset.mem_filter.mp hs).2
      congr 1
      rw [Icc_pi_eq_univ_pi, indicator_univ_pi_eq_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [f, g, corner]
      by_cases his : i ∈ s
      · simp [his]
      · have hxi : x i ≠ 0 := fun h0 ↦ his (hs_val i h0)
        simp [his, hxi]
    · intro s _ hs_not
      have hex : ∃ i : Fin d, x i = 0 ∧ i ∉ s := by
        by_contra hall; push Not at hall
        exact hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hall⟩)
      obtain ⟨i₀, hx0, hi₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀), mul_zero]
      simp [g, hi₀, hx0]
  have hmeas_sum (η : Measure (Fin d → ℝ)) [IsFiniteMeasure η] (m : ℕ) :
      η.real (B m) = ∑ s ∈ S_valid, (-1 : ℝ) ^ (Finset.univ \ s).card *
        η.real (Set.Icc 0 (corner m s)) := by
    have hint_s (s : Finset (Fin d)) :
        Integrable ((Set.Icc 0 (corner m s)).indicator (1 : (Fin d → ℝ) → ℝ)) η :=
      (integrable_indicator_iff isClosed_Icc.measurableSet).mpr
        (integrableOn_const (hs := measure_ne_top η _))
    rw [← integral_indicator_one (hB_meas m)]
    simp_rw [hind_eq m]
    rw [integral_finsetSum S_valid fun s _ ↦ (hint_s s).const_mul _]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul, integral_indicator_one isClosed_Icc.measurableSet]
  have hbound_m (m : ℕ) :
      |μ.real (B m) - ν.real (B m)| ≤ (2 : ℝ) ^ d * measureStarDiscrepancy μ ν := by
    rw [hmeas_sum μ m, hmeas_sum ν m, ← Finset.sum_sub_distrib]
    calc |∑ s ∈ S_valid, ((-1 : ℝ) ^ (Finset.univ \ s).card * μ.real (Set.Icc 0 (corner m s)) -
            (-1 : ℝ) ^ (Finset.univ \ s).card * ν.real (Set.Icc 0 (corner m s)))|
        = |∑ s ∈ S_valid, (-1 : ℝ) ^ (Finset.univ \ s).card *
            (μ.real (Set.Icc 0 (corner m s)) - ν.real (Set.Icc 0 (corner m s)))| := by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
      _ ≤ ∑ s ∈ S_valid, |(-1 : ℝ) ^ (Finset.univ \ s).card *
            (μ.real (Set.Icc 0 (corner m s)) - ν.real (Set.Icc 0 (corner m s)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s ∈ S_valid, |μ.real (Set.Icc 0 (corner m s)) - ν.real (Set.Icc 0 (corner m s))| :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ _s ∈ S_valid, measureStarDiscrepancy μ ν :=
          Finset.sum_le_sum fun s _ ↦
            abs_measureReal_Icc_zero_sub_le_measureStarDiscrepancy μ ν (hcorner_mem m s)
      _ = (S_valid.card : ℝ) * measureStarDiscrepancy μ ν := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ d * measureStarDiscrepancy μ ν := by
          refine mul_le_mul_of_nonneg_right ?_ (measureStarDiscrepancy_nonneg μ ν)
          have hcard : S_valid.card ≤ 2 ^ d :=
            (Finset.card_le_card (Finset.subset_univ S_valid)).trans_eq
              (by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin])
          exact_mod_cast hcard
  have htend : Tendsto (fun m ↦ |μ.real (B m) - ν.real (B m)|) atTop
      (𝓝 |μ.real (Set.Icc x y) - ν.real (Set.Icc x y)|) := by
    rw [← hB_inter]
    exact ((tendsto_measureReal_iInter μ hB_meas hB_anti).sub
      (tendsto_measureReal_iInter ν hB_meas hB_anti)).abs
  exact le_of_tendsto' htend hbound_m

/-! ### 4. Bridges to `linfStarDiscrepancy`, Halton Sequences, and Hammersley Point Sets -/

private lemma tendsto_measureReal_iUnion {α : Type*} [MeasurableSpace α] (η : Measure α)
    [IsFiniteMeasure η] {B : ℕ → Set α} (hB_mono : Monotone B) :
    Tendsto (fun m ↦ η.real (B m)) atTop (𝓝 (η.real (⋃ m, B m))) := by
  simp_rw [measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top η _)).comp
    (MeasureTheory.tendsto_measure_iUnion_atTop hB_mono)

/-- For any configuration `P : Fin N → Fin d → ℝ` with `1 ≤ N`, the normalized half-open star
discrepancy `linfStarDiscrepancy P / N` is bounded above by the closed-box measure star discrepancy
`measureStarDiscrepancy (empiricalPointMeasure P) (unitCubeMeasure d)`. -/
theorem linfStarDiscrepancy_div_le_measureStarDiscrepancy {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (hN : 1 ≤ N) :
    linfStarDiscrepancy P / (N : ℝ) ≤
      measureStarDiscrepancy (empiricalPointMeasure P) (unitCubeMeasure d) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [div_le_iff₀ hNpos, linfStarDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  by_cases hzero : ∃ i : Fin d, t i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hemp : axisBox 0 t = ∅ := by
      ext z; simp only [mem_axisBox, Pi.zero_apply, Set.mem_Ico, Set.mem_empty_iff_false, iff_false,
        not_forall]
      exact ⟨i₀, fun h ↦ by linarith [h.1, h.2]⟩
    rw [hemp, localDiscrepancy_empty, abs_zero]
    exact mul_nonneg (measureStarDiscrepancy_nonneg _ _) hNpos.le
  · push Not at hzero
    have ht_pos (i : Fin d) : 0 < t i := lt_of_le_of_ne (ht.1 i) (Ne.symm (hzero i))
    let w (m : ℕ) : Fin d → ℝ := fun i ↦ max 0 (t i - 1 / ((m : ℝ) + 1))
    have hw_mem (m : ℕ) : w m ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
      ⟨fun _ ↦ le_max_left 0 _, fun i ↦ max_le zero_le_one (by
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith [ht.2 i])⟩
    have hw_mono : Monotone fun m ↦ Set.Icc (0 : Fin d → ℝ) (w m) := fun m₁ m₂ hm z hz ↦ by
      refine ⟨hz.1, fun i ↦ (hz.2 i).trans ?_⟩
      have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      exact max_le_max le_rfl (by linarith)
    have hw_union : (⋃ m : ℕ, Set.Icc (0 : Fin d → ℝ) (w m)) = axisBox 0 t := by
      ext z
      rw [Set.mem_iUnion, mem_axisBox]
      refine ⟨fun ⟨m, hm⟩ i ↦ ?_, fun hz ↦ ?_⟩
      · have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        exact ⟨hm.1 i, (hm.2 i).trans_lt (max_lt (ht_pos i) (by linarith))⟩
      · choose M_i hM_i using fun i : Fin d ↦ exists_nat_gt (1 / (t i - z i))
        let M : ℕ := Finset.univ.sup M_i
        refine ⟨M, fun i ↦ (hz i).1, fun i ↦ ?_⟩
        have hdiff_pos : 0 < t i - z i := sub_pos.mpr (hz i).2
        have hle_M : (M_i i : ℝ) ≤ (M : ℝ) := by exact_mod_cast Finset.le_sup (Finset.mem_univ i)
        have hlt_M : 1 / ((M : ℝ) + 1) < t i - z i := by
          rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hdiff_pos]
          linarith [hM_i i]
        exact (by linarith : z i ≤ t i - 1 / ((M : ℝ) + 1)).trans (le_max_right 0 _)
    have hsub_axis : axisBox 0 t ⊆ Set.Icc (0 : Fin d → ℝ) 1 := fun z hz ↦
      ⟨fun i ↦ (mem_axisBox.mp hz i).1,
       fun i ↦ ((mem_axisBox.mp hz i).2.le).trans (ht.2 i)⟩
    have hlim_eq :
        |(empiricalPointMeasure P).real (axisBox 0 t) - (unitCubeMeasure d).real (axisBox 0 t)| =
          |localDiscrepancy P (axisBox 0 t)| / (N : ℝ) := by
      rw [empiricalPointMeasure_real_eq_pointCount_div P (measurableSet_axisBox 0 t),
        unitCubeMeasure_real_eq_volume_real_of_subset_Icc hsub_axis, localDiscrepancy_def,
        show (pointCount P (axisBox 0 t) : ℝ) / (N : ℝ) - volume.real (axisBox 0 t) =
          ((pointCount P (axisBox 0 t) : ℝ) - (N : ℝ) * volume.real (axisBox 0 t)) / (N : ℝ) by
          field_simp [hNpos.ne'],
        abs_div, abs_of_pos hNpos]
    rw [← div_le_iff₀ hNpos, ← hlim_eq]
    have htend :
        Tendsto (fun m ↦ |(empiricalPointMeasure P).real (Set.Icc 0 (w m)) -
            (unitCubeMeasure d).real (Set.Icc 0 (w m))|) atTop
          (𝓝 |(empiricalPointMeasure P).real (axisBox 0 t) -
            (unitCubeMeasure d).real (axisBox 0 t)|) := by
      rw [← hw_union]
      exact ((tendsto_measureReal_iUnion (empiricalPointMeasure P) hw_mono).sub
        (tendsto_measureReal_iUnion (unitCubeMeasure d) hw_mono)).abs
    exact le_of_tendsto' htend fun m ↦
      abs_measureReal_Icc_zero_sub_le_measureStarDiscrepancy _ _ (hw_mem m)

/-- **Exact bridge between closed-box measure star discrepancy and `linfStarDiscrepancy`**: when
`1 ≤ N` and every point of `P` lies in `PaperLib.MeasureTheory.unitCube d` ($[0, 1)^d$),
$D^*(\mu_{\mathcal{P}}, \mu_{[0, 1]^d}) = D_N^*(\mathcal{P}) / N$. -/
theorem measureStarDiscrepancy_empiricalPointMeasure_unitCubeMeasure {d N : ℕ}
    {P : Fin N → Fin d → ℝ} (hN : 1 ≤ N) (hP : ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) :
    measureStarDiscrepancy (empiricalPointMeasure P) (unitCubeMeasure d) =
      linfStarDiscrepancy P / (N : ℝ) := by
  refine le_antisymm ?_ (linfStarDiscrepancy_div_le_measureStarDiscrepancy P hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [measureStarDiscrepancy_def]
  refine csSup_le ⟨|(empiricalPointMeasure P).real (Set.Icc 0 0) -
      (unitCubeMeasure d).real (Set.Icc 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  let u (m : ℕ) : Fin d → ℝ := fun i ↦ min 1 (t i + 1 / ((m : ℝ) + 1))
  have hu_mem (m : ℕ) : u m ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ le_min zero_le_one (by have : (0 : ℝ) ≤ t i := ht.1 i; positivity),
     fun _ ↦ min_le_left 1 _⟩
  have hu_anti : Antitone fun m ↦ axisBox 0 (u m) := fun m₁ m₂ hm z hz ↦ by
    rw [mem_axisBox] at hz ⊢
    refine fun i ↦ ⟨(hz i).1, (hz i).2.trans_le ?_⟩
    have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact min_le_min le_rfl (by linarith)
  have hu_inter : (⋂ m : ℕ, axisBox 0 (u m)) = Set.Icc 0 t ∩ PaperLib.MeasureTheory.unitCube d := by
    ext z
    rw [Set.mem_iInter, Set.mem_inter_iff, PaperLib.MeasureTheory.mem_unitCube]
    refine ⟨fun hz ↦ ⟨⟨fun i ↦ (mem_axisBox.mp (hz 0) i).1, fun i ↦ ?_⟩, fun i ↦ ?_⟩,
      fun ⟨hzt, hzu⟩ m ↦ mem_axisBox.mpr fun i ↦ ⟨(hzu i).1, ?_⟩⟩
    · refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (z i - t i))
      have hdiff_pos : 0 < z i - t i := sub_pos.mpr hlt
      have hm1 : 1 / ((m : ℝ) + 1) < z i - t i := by
        rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hdiff_pos]
        linarith
      have hzm : z i < u m i := (mem_axisBox.mp (hz m) i).2
      have hle : u m i ≤ t i + 1 / ((m : ℝ) + 1) := min_le_right 1 _
      linarith
    · exact ⟨(mem_axisBox.mp (hz 0) i).1, (mem_axisBox.mp (hz 0) i).2.trans_le (min_le_left 1 _)⟩
    · have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact lt_min (hzu i).2 (by linarith [hzt.2 i])
  have hemp_inter :
      (empiricalPointMeasure P).real (Set.Icc 0 t ∩ PaperLib.MeasureTheory.unitCube d) =
        (empiricalPointMeasure P).real (Set.Icc 0 t) := by
    rw [empiricalPointMeasure_real_eq_pointCount_div P
        (isClosed_Icc.measurableSet.inter (PaperLib.MeasureTheory.measurableSet_unitCube d)),
      empiricalPointMeasure_real_eq_pointCount_div P isClosed_Icc.measurableSet,
      cast_pointCount_eq_sum_indicator, cast_pointCount_eq_sum_indicator]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : P k ∈ Set.Icc (0 : Fin d → ℝ) t <;> simp [hk, hP k]
  have hcube_inter :
      (unitCubeMeasure d).real (Set.Icc 0 t ∩ PaperLib.MeasureTheory.unitCube d) =
        (unitCubeMeasure d).real (Set.Icc 0 t) := by
    rw [measureReal_def, measureReal_def,
      MeasureTheory.measure_inter_conull (unitCubeMeasure_compl_unitCube d)]
  have hbound_m (m : ℕ) :
      |(empiricalPointMeasure P).real (axisBox 0 (u m)) -
          (unitCubeMeasure d).real (axisBox 0 (u m))| ≤
        linfStarDiscrepancy P / (N : ℝ) := by
    have hsub_u : axisBox 0 (u m) ⊆ Set.Icc (0 : Fin d → ℝ) 1 := fun z hz ↦
      ⟨fun i ↦ (mem_axisBox.mp hz i).1,
       fun i ↦ ((mem_axisBox.mp hz i).2.le).trans ((hu_mem m).2 i)⟩
    rw [empiricalPointMeasure_real_eq_pointCount_div P (measurableSet_axisBox 0 (u m)),
      unitCubeMeasure_real_eq_volume_real_of_subset_Icc hsub_u,
      show (pointCount P (axisBox 0 (u m)) : ℝ) / (N : ℝ) - volume.real (axisBox 0 (u m)) =
        localDiscrepancy P (axisBox 0 (u m)) / (N : ℝ) by
        rw [localDiscrepancy_def]; field_simp [hNpos.ne'],
      abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right
      (abs_localDiscrepancy_le_linfStarDiscrepancy P (hu_mem m)) hNpos.le
  have htend :
      Tendsto (fun m ↦ |(empiricalPointMeasure P).real (axisBox 0 (u m)) -
          (unitCubeMeasure d).real (axisBox 0 (u m))|) atTop
        (𝓝 |(empiricalPointMeasure P).real (Set.Icc 0 t) -
          (unitCubeMeasure d).real (Set.Icc 0 t)|) := by
    rw [← hemp_inter, ← hcube_inter, ← hu_inter]
    exact ((tendsto_measureReal_iInter (empiricalPointMeasure P)
      (fun m ↦ measurableSet_axisBox 0 (u m)) hu_anti).sub
      (tendsto_measureReal_iInter (unitCubeMeasure d)
        (fun m ↦ measurableSet_axisBox 0 (u m)) hu_anti)).abs
  exact le_of_tendsto' htend hbound_m

/-- Sequence-prefix specialization of `measureStarDiscrepancy_empiricalPointMeasure_unitCubeMeasure`
for sequences in `[0, 1)^d`. -/
theorem measureStarDiscrepancy_seqPrefix_unitCubeMeasure {d N : ℕ} {ω : ℕ → Fin d → ℝ}
    (hN : 1 ≤ N) (hω : ∀ j, ω j ∈ PaperLib.MeasureTheory.unitCube d) :
    measureStarDiscrepancy (empiricalPointMeasure (seqPrefix ω N)) (unitCubeMeasure d) =
      seqStarDiscrepancy ω N :=
  measureStarDiscrepancy_empiricalPointMeasure_unitCubeMeasure hN fun k ↦ hω (k.val + 1)

/-- Halton sequence upper bound for closed-box measure star discrepancy: in every dimension `d`,
there exists `C > 0` such that the $N$-point Halton prefix achieves
$D^*(\mu_{\mathrm{Halton}_{d, N}}, \mu_{[0, 1]^d}) \le C (\log N)^d / N$ for all $N \ge 2$. -/
theorem exists_measureStarDiscrepancy_halton_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      measureStarDiscrepancy (empiricalPointMeasure (seqPrefix (haltonSeq d) N))
          (unitCubeMeasure d) ≤
        C * (Real.log (N : ℝ)) ^ d / (N : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_seqStarDiscrepancy_haltonSeq_le d
  refine ⟨C, hC, fun N hN ↦ ?_⟩
  rw [measureStarDiscrepancy_seqPrefix_unitCubeMeasure (by omega) (haltonSeq_mem_unitCube d)]
  exact hbound N hN

/-- The $N$-point **Hammersley configuration** in dimension $d + 1$, pairing the equispaced first
coordinate $k / N$ with the $d$-dimensional Halton point `haltonSeq d (k + 1)` on the remaining
coordinates. -/
noncomputable def hammersleyPointSet (d N : ℕ) : Fin N → Fin (d + 1) → ℝ :=
  fun k ↦ Fin.cons ((k.val : ℝ) / (N : ℝ)) (haltonSeq d (k.val + 1))

/-- Definitional unfolding of `hammersleyPointSet`. -/
theorem hammersleyPointSet_def (d N : ℕ) :
    hammersleyPointSet d N =
      fun k ↦ Fin.cons ((k.val : ℝ) / (N : ℝ)) (haltonSeq d (k.val + 1)) := rfl

/-- Coordinate evaluation of `hammersleyPointSet` at `0`. -/
@[simp, grind =]
theorem hammersleyPointSet_zero (d N : ℕ) (k : Fin N) :
    hammersleyPointSet d N k 0 = (k.val : ℝ) / (N : ℝ) := rfl

/-- Coordinate evaluation of `hammersleyPointSet` at `i.succ`. -/
@[simp, grind =]
theorem hammersleyPointSet_succ (d N : ℕ) (k : Fin N) (i : Fin d) :
    hammersleyPointSet d N k i.succ = haltonSeq d (k.val + 1) i := rfl

/-- Every point of `hammersleyPointSet d N` belongs to `PaperLib.MeasureTheory.unitCube (d + 1)`. -/
theorem hammersleyPointSet_mem_unitCube (d N : ℕ) (k : Fin N) :
    hammersleyPointSet d N k ∈ PaperLib.MeasureTheory.unitCube (d + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
  rw [PaperLib.MeasureTheory.mem_unitCube]
  refine Fin.cases ?_ (fun i ↦ ?_)
  · rw [hammersleyPointSet_zero]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
      (div_lt_one hNpos).mpr (by exact_mod_cast k.isLt)⟩
  · rw [hammersleyPointSet_succ]
    exact PaperLib.MeasureTheory.mem_unitCube.mp (haltonSeq_mem_unitCube d (k.val + 1)) i

/-- Every point of `hammersleyPointSet d N` belongs to `Set.Icc 0 1`. -/
theorem hammersleyPointSet_mem_Icc (d N : ℕ) (k : Fin N) :
    hammersleyPointSet d N k ∈ Set.Icc (0 : Fin (d + 1) → ℝ) 1 := by
  have h := PaperLib.MeasureTheory.mem_unitCube.mp (hammersleyPointSet_mem_unitCube d N k)
  exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.le⟩

/-- **Hammersley upper bound for closed-box measure star discrepancy**: in every dimension `d ≥ 1`,
there exists `C > 0` such that for every `N ≥ 2`, an explicit $N$-point Hammersley configuration in
`[0, 1]^d` achieves $D^*(\mu_{\mathcal{P}}, \mu_{[0, 1]^d}) \le C (\log N)^{d - 1} / N$. -/
theorem exists_measureStarDiscrepancy_hammersley_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∃ P : Fin N → Fin d → ℝ,
        (∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
        measureStarDiscrepancy (empiricalPointMeasure P) (unitCubeMeasure d) ≤
          C * (Real.log (N : ℝ)) ^ (d - 1) / (N : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨C₀, hC₀_pos, hhalton⟩ := exists_seqStarDiscrepancy_haltonSeq_le m
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := C₀ + 2 / (Real.log 2) ^ m
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N hN ↦ ⟨hammersleyPointSet m N, hammersleyPointSet_mem_Icc m N, ?_⟩⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  rw [measureStarDiscrepancy_empiricalPointMeasure_unitCubeMeasure hN1
    (hammersleyPointSet_mem_unitCube m N)]
  refine (div_le_div_of_nonneg_right ?_ hNpos.le)
  rw [linfStarDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy (hammersleyPointSet m N) (axisBox 0 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  let t' : Fin m → ℝ := fun i ↦ t i.succ
  have ht'_mem : t' ∈ Set.Icc (0 : Fin m → ℝ) 1 := ⟨fun i ↦ ht.1 i.succ, fun i ↦ ht.2 i.succ⟩
  let M : ℕ := ⌈(N : ℝ) * t 0⌉₊
  have hNt0_nonneg : 0 ≤ (N : ℝ) * t 0 := mul_nonneg hNpos.le (ht.1 0)
  have hM_le_N : M ≤ N := by
    have hle : (N : ℝ) * t 0 ≤ (N : ℝ) :=
      (mul_le_mul_of_nonneg_left (ht.2 0) hNpos.le).trans_eq (mul_one _)
    exact Nat.ceil_le.mpr hle
  have hcnt : pointCount (hammersleyPointSet m N) (axisBox 0 t) =
      pointCount (seqPrefix (haltonSeq m) M) (axisBox 0 t') := by
    classical
    rw [pointCount_eq_card_filter, pointCount_eq_card_filter]
    refine Finset.card_bij (fun (k : Fin N) hk ↦ (⟨k.val, ?_⟩ : Fin M))
      (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
    · have hk0 := (mem_axisBox.mp (Finset.mem_filter.mp hk).2) 0
      rw [hammersleyPointSet_zero, Pi.zero_apply, Set.mem_Ico, div_lt_iff₀ hNpos] at hk0
      exact Nat.lt_ceil.mpr (by linarith [hk0.2])
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, mem_axisBox.mpr fun i ↦ ?_⟩
      simpa [seqPrefix_apply, hammersleyPointSet_succ, t'] using mem_axisBox.mp hk.2 i.succ
    · rw [Finset.mem_filter] at hj
      refine ⟨⟨j.val, j.isLt.trans_le hM_le_N⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Fin.ext rfl⟩
      refine mem_axisBox.mpr (Fin.cases ?_ fun i ↦ ?_)
      · simp only [hammersleyPointSet_zero, Pi.zero_apply, Set.mem_Ico]
        exact ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
          (div_lt_iff₀ hNpos).mpr (by linarith [Nat.lt_ceil.mp j.isLt])⟩
      · simpa [seqPrefix_apply, hammersleyPointSet_succ, t'] using mem_axisBox.mp hj.2 i
  have hvol : volume.real (axisBox 0 t) = t 0 * volume.real (axisBox 0 t') := by
    rw [volume_real_axisBox_zero (fun i ↦ ht.1 i),
      volume_real_axisBox_zero (fun i ↦ ht'_mem.1 i), Fin.prod_univ_succ]
  have hloc_split :
      localDiscrepancy (hammersleyPointSet m N) (axisBox 0 t) =
        localDiscrepancy (seqPrefix (haltonSeq m) M) (axisBox 0 t') +
          ((M : ℝ) - (N : ℝ) * t 0) * volume.real (axisBox 0 t') := by
    rw [localDiscrepancy_def, localDiscrepancy_def, hcnt, hvol]
    ring
  have hrem_le : |((M : ℝ) - (N : ℝ) * t 0) * volume.real (axisBox 0 t')| ≤ 1 := by
    have hM_ge : (N : ℝ) * t 0 ≤ (M : ℝ) := Nat.le_ceil _
    have hM_lt : (M : ℝ) < (N : ℝ) * t 0 + 1 := Nat.ceil_lt_add_one hNt0_nonneg
    have hvol_nn : 0 ≤ volume.real (axisBox 0 t') := measureReal_nonneg
    have hvol_le1 : volume.real (axisBox 0 t') ≤ 1 := by
      rw [volume_real_axisBox_zero (fun i ↦ ht'_mem.1 i)]
      exact Finset.prod_le_one₀ (fun i _ ↦ ht'_mem.1 i) (fun i _ ↦ ht'_mem.2 i)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hM_ge), abs_of_nonneg hvol_nn]
    nlinarith
  have hmain_le :
      |localDiscrepancy (seqPrefix (haltonSeq m) M) (axisBox 0 t')| ≤
        C₀ * (Real.log (N : ℝ)) ^ m + 1 := by
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    rcases lt_or_ge M 2 with hM_small | hM2
    · have hle_M : |localDiscrepancy (seqPrefix (haltonSeq m) M) (axisBox 0 t')| ≤ (M : ℝ) :=
        (abs_localDiscrepancy_le_linfStarDiscrepancy _ ht'_mem).trans
          (linfStarDiscrepancy_le_card _)
      have hM_le1 : (M : ℝ) ≤ 1 := by exact_mod_cast (show M ≤ 1 by omega)
      have hnonneg : 0 ≤ C₀ * (Real.log (N : ℝ)) ^ m := by positivity
      linarith
    · have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hseq := hhalton M hM2
      rw [seqStarDiscrepancy_def, div_le_div_iff_of_pos_right hMpos] at hseq
      have hlog_mono : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hMpos (by exact_mod_cast hM_le_N)
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
      have hpow : (Real.log (M : ℝ)) ^ m ≤ (Real.log (N : ℝ)) ^ m :=
        pow_le_pow_left₀ hlogM_nn hlog_mono m
      have h1 : |localDiscrepancy (seqPrefix (haltonSeq m) M) (axisBox 0 t')| ≤
          C₀ * (Real.log (N : ℝ)) ^ m :=
        (abs_localDiscrepancy_le_linfStarDiscrepancy _ ht'_mem).trans
          (hseq.trans (mul_le_mul_of_nonneg_left hpow hC₀_pos.le))
      linarith
  have htwo_le : (2 : ℝ) ≤ (2 / (Real.log 2) ^ m) * (Real.log (N : ℝ)) ^ m := by
    have h1_le : 1 ≤ Real.log (N : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast hN))
    have hpow1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ m / (Real.log 2) ^ m := by
      simpa [div_pow] using one_le_pow₀ (n := m) h1_le
    calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * ((Real.log (N : ℝ)) ^ m / (Real.log 2) ^ m) :=
          mul_le_mul_of_nonneg_left hpow1 zero_le_two
      _ = (2 / (Real.log 2) ^ m) * (Real.log (N : ℝ)) ^ m := by ring
  dsimp only
  calc |localDiscrepancy (hammersleyPointSet m N) (axisBox 0 t)|
      ≤ |localDiscrepancy (seqPrefix (haltonSeq m) M) (axisBox 0 t')| +
          |((M : ℝ) - (N : ℝ) * t 0) * volume.real (axisBox 0 t')| := by
        rw [hloc_split]; exact abs_add_le _ _
    _ ≤ (C₀ * (Real.log (N : ℝ)) ^ m + 1) + 1 := add_le_add hmain_le hrem_le
    _ ≤ C * (Real.log (N : ℝ)) ^ m := by dsimp only [C]; linarith

/-- **Two-dimensional $O(\log N / N)$ upper bound for `unitCubeMeasure 2`**: for every `N ≥ 2`, the
planar Hammersley configuration achieves closed-box measure star discrepancy at most
$C \log N / N$. -/
theorem exists_measureStarDiscrepancy_unitCubeMeasure_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∃ P : Fin N → Fin 2 → ℝ,
        (∀ k, P k ∈ Set.Icc (0 : Fin 2 → ℝ) 1) ∧
        measureStarDiscrepancy (empiricalPointMeasure P) (unitCubeMeasure 2) ≤
          C * Real.log (N : ℝ) / (N : ℝ) := by
  simpa using exists_measureStarDiscrepancy_hammersley_le 2 (by decide)

/-! ### 5. Planar `ℝ × ℝ` Bridges Along `MeasurableEquiv.finTwoArrow` -/

/-- Pullback of a closed box `Set.Icc x y` on `Fin 2 → ℝ` along `MeasurableEquiv.finTwoArrow.symm`
is the planar closed rectangle `Set.Icc (x 0) (y 0) ×ˢ Set.Icc (x 1) (y 1)`. -/
@[grind =]
theorem preimage_finTwoArrow_symm_Icc (x y : Fin 2 → ℝ) :
    MeasurableEquiv.finTwoArrow.symm ⁻¹' Set.Icc x y =
      Set.Icc (x 0) (y 0) ×ˢ Set.Icc (x 1) (y 1) := by
  ext ⟨u, v⟩
  simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_prod, Pi.le_def,
    MeasurableEquiv.finTwoArrow_symm_apply]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa using hlo 0
  · simpa using hhi 0
  · simpa using hlo 1
  · simpa using hhi 1
  · exact Fin.forall_fin_two.mpr ⟨by simpa using hu0, by simpa using hv0⟩
  · exact Fin.forall_fin_two.mpr ⟨by simpa using hu1, by simpa using hv1⟩

/-- Real measure of `Set.Icc x y` under `μ.map MeasurableEquiv.finTwoArrow.symm` for a planar
measure `μ : Measure (ℝ × ℝ)`. -/
@[grind =]
theorem map_finTwoArrow_symm_real_Icc (μ : Measure (ℝ × ℝ)) (x y : Fin 2 → ℝ) :
    (μ.map MeasurableEquiv.finTwoArrow.symm).real (Set.Icc x y) =
      μ.real (Set.Icc (x 0) (y 0) ×ˢ Set.Icc (x 1) (y 1)) := by
  rw [measureReal_def, Measure.map_apply MeasurableEquiv.finTwoArrow.symm.measurable
    isClosed_Icc.measurableSet, preimage_finTwoArrow_symm_Icc, ← measureReal_def]

/-- If a planar measure `μ` vanishes outside `[0, 1] × [0, 1]`, its pullback to `Fin 2 → ℝ`
vanishes outside `Set.Icc 0 1`. -/
theorem map_finTwoArrow_symm_compl_Icc {μ : Measure (ℝ × ℝ)}
    (hμ : μ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    (μ.map MeasurableEquiv.finTwoArrow.symm) (Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ = 0 := by
  rw [Measure.map_apply MeasurableEquiv.finTwoArrow.symm.measurable
    isClosed_Icc.measurableSet.compl, Set.preimage_compl, preimage_finTwoArrow_symm_Icc]
  exact hμ

/-- Pushing `unitCubeMeasure 2` forward along `MeasurableEquiv.finTwoArrow` yields the independent
product uniform law `unitUniformMeasure.prod unitUniformMeasure` on `ℝ × ℝ`. -/
theorem map_finTwoArrow_unitCubeMeasure :
    (unitCubeMeasure 2).map MeasurableEquiv.finTwoArrow =
      ProbabilityTheory.unitUniformMeasure.prod ProbabilityTheory.unitUniformMeasure := by
  rw [unitCubeMeasure_def]
  exact (measurePreserving_finTwoArrow ProbabilityTheory.unitUniformMeasure).map_eq

/-- Pulling `unitUniformMeasure.prod unitUniformMeasure` back along
`MeasurableEquiv.finTwoArrow.symm` yields `unitCubeMeasure 2`. -/
theorem map_finTwoArrow_symm_prod_unitUniformMeasure :
    (ProbabilityTheory.unitUniformMeasure.prod ProbabilityTheory.unitUniformMeasure).map
        MeasurableEquiv.finTwoArrow.symm =
      unitCubeMeasure 2 := by
  rw [← map_finTwoArrow_unitCubeMeasure,
    Measure.map_map MeasurableEquiv.finTwoArrow.symm.measurable
      MeasurableEquiv.finTwoArrow.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id]

/-- Planar closed-rectangle discrepancy bound via `measureRectDiscrepancy` on `Fin 2 → ℝ`. -/
theorem abs_planar_measureReal_Icc_prod_sub_le {μ ν : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1)
    (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) :
    |μ.real (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) - ν.real (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)| ≤
      measureRectDiscrepancy (μ.map MeasurableEquiv.finTwoArrow.symm)
        (ν.map MeasurableEquiv.finTwoArrow.symm) := by
  let x : Fin 2 → ℝ := ![a₁, a₂]
  let y : Fin 2 → ℝ := ![b₁, b₂]
  have hx : x ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    ⟨Fin.forall_fin_two.mpr ⟨ha₁.1, ha₂.1⟩, Fin.forall_fin_two.mpr ⟨ha₁.2, ha₂.2⟩⟩
  have hy : y ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    ⟨Fin.forall_fin_two.mpr ⟨hb₁.1, hb₂.1⟩, Fin.forall_fin_two.mpr ⟨hb₁.2, hb₂.2⟩⟩
  have hxy : ∀ i, x i ≤ y i := Fin.forall_fin_two.mpr ⟨hab₁, hab₂⟩
  have h := abs_measureReal_Icc_sub_le_measureRectDiscrepancy
    (μ.map MeasurableEquiv.finTwoArrow.symm) (ν.map MeasurableEquiv.finTwoArrow.symm) hx hy hxy
  rw [map_finTwoArrow_symm_real_Icc, map_finTwoArrow_symm_real_Icc] at h
  exact h

/-! ### 6. One-Dimensional Quantile Bound and Sharpness Witnesses -/

/-- **One-dimensional midpoint-quantile upper bound** (`1 / (2N)`): for every Borel probability
measure `μ` on `Fin 1 → ℝ` supported on `[0, 1]` and every `N ≥ 1`, there exists an $N$-point
configuration `P : Fin N → Fin 1 → ℝ` in `[0, 1]` with
$D^*(\mu_{\mathcal{P}}, \mu) \le 1 / (2N)$. -/
theorem exists_measureStarDiscrepancy_dim_one_le_one_div_two_mul
    (μ : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : Fin 1 → ℝ) 1)ᶜ = 0) {N : ℕ} (hN : 1 ≤ N) :
    ∃ P : Fin N → Fin 1 → ℝ,
      (∀ k, P k ∈ Set.Icc (0 : Fin 1 → ℝ) 1) ∧
      measureStarDiscrepancy (empiricalPointMeasure P) μ ≤ 1 / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let F (u : ℝ) : ℝ := μ.real (Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ u))
  have hF_mono : Monotone F := fun u₁ u₂ hu ↦
    measureReal_mono fun z hz ↦ ⟨hz.1, fun i ↦ by
      rw [Subsingleton.elim i 0]; exact (hz.2 0).trans hu⟩
  have hF_one : F 1 = 1 := by
    have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) = (1 : Fin 1 → ℝ) := rfl
    have hadd := measure_add_measure_compl (μ := μ) (s := Set.Icc (0 : Fin 1 → ℝ) 1)
      isClosed_Icc.measurableSet
    rw [hμ, add_zero, measure_univ] at hadd
    simp [F, h1, measureReal_def, hadd]
  have hF_right (q : ℝ) :
      Tendsto (fun m : ℕ ↦ F (q + 1 / ((m : ℝ) + 1))) atTop (𝓝 (F q)) := by
    let A (m : ℕ) : Set (Fin 1 → ℝ) :=
      Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ q + 1 / ((m : ℝ) + 1))
    have hA_anti : Antitone A := fun m₁ m₂ hm z hz ↦ by
      refine ⟨hz.1, fun i ↦ ?_⟩
      rw [Subsingleton.elim i 0]
      have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      have hz0 : z 0 ≤ q + 1 / ((m₂ : ℝ) + 1) := hz.2 0
      linarith
    have hA_inter : (⋂ m : ℕ, A m) = Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ q) := by
      ext z
      rw [Set.mem_iInter]
      refine ⟨fun hz ↦ ⟨(hz 0).1, fun i ↦ ?_⟩, fun hz m ↦ ⟨hz.1, fun i ↦ ?_⟩⟩
      · rw [Subsingleton.elim i 0]
        refine le_of_not_gt fun (hlt : q < z 0) ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / (z 0 - q))
        have hdiff : 0 < z 0 - q := sub_pos.mpr hlt
        have hm1 : 1 / ((m : ℝ) + 1) < z 0 - q := by
          rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hdiff]
          linarith
        have hzm : z 0 ≤ q + 1 / ((m : ℝ) + 1) := (hz m).2 0
        linarith
      · rw [Subsingleton.elim i 0]
        have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        have hz0 : z 0 ≤ q := hz.2 0
        linarith
    simpa only [F, ← hA_inter] using
      tendsto_measureReal_iInter μ (fun _ ↦ isClosed_Icc.measurableSet) hA_anti
  let p (k : Fin N) : ℝ := ((k.val : ℝ) + 1 / 2) / (N : ℝ)
  let S (k : Fin N) : Set ℝ := {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ p k ≤ F u}
  let q (k : Fin N) : ℝ := sInf (S k)
  have hp_le_one (k : Fin N) : p k ≤ 1 := by
    dsimp only [p]
    rw [div_le_one hNpos]
    have hk_lt : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
    linarith
  have hS_one (k : Fin N) : (1 : ℝ) ∈ S k :=
    ⟨⟨zero_le_one, le_rfl⟩, (hp_le_one k).trans_eq hF_one.symm⟩
  have hS_bdd (k : Fin N) : BddBelow (S k) := ⟨0, fun _ hu ↦ hu.1.1⟩
  have hq_mem (k : Fin N) : q k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csInf ⟨1, hS_one k⟩ fun _ hu ↦ hu.1.1, csInf_le (hS_bdd k) (hS_one k)⟩
  have hp_le_Fq (k : Fin N) : p k ≤ F (q k) := by
    refine ge_of_tendsto (hF_right (q k)) (Eventually.of_forall fun m ↦ ?_)
    have hlt : q k < q k + 1 / ((m : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt ⟨1, hS_one k⟩ hlt
    exact huS.2.trans (hF_mono hu_lt.le)
  have hgalois (k : Fin N) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      q k ≤ u ↔ p k ≤ F u :=
    ⟨fun hqu ↦ (hp_le_Fq k).trans (hF_mono hqu), fun hpu ↦ csInf_le (hS_bdd k) ⟨hu, hpu⟩⟩
  let P : Fin N → Fin 1 → ℝ := fun k _ ↦ q k
  refine ⟨P, fun k ↦ ⟨fun _ ↦ (hq_mem k).1, fun _ ↦ (hq_mem k).2⟩, ?_⟩
  rw [measureStarDiscrepancy_def]
  refine csSup_le ⟨|(empiricalPointMeasure P).real (Set.Icc 0 0) - μ.real (Set.Icc 0 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  have ht_eq : t = (fun _ : Fin 1 ↦ t 0) := funext fun i ↦ congrArg t (Subsingleton.elim i 0)
  have ht0_mem : t 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1 0, ht.2 0⟩
  let x : ℝ := (N : ℝ) * F (t 0)
  have hx0 : 0 ≤ x := mul_nonneg hNpos.le measureReal_nonneg
  have hxN : x ≤ (N : ℝ) := by
    have hFt_le : F (t 0) ≤ 1 := (hF_mono ht0_mem.2).trans_eq hF_one
    exact (mul_le_mul_of_nonneg_left hFt_le hNpos.le).trans_eq (mul_one _)
  let M : ℕ := ⌊x + 1 / 2⌋₊
  have hM_le_N : M ≤ N := by
    have hlt : M < N + 1 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
    omega
  have hcnt_eq :
      pointCount P (Set.Icc (0 : Fin 1 → ℝ) t) = M := by
    classical
    rw [pointCount_eq_card_filter]
    have hmem_iff (k : Fin N) : P k ∈ Set.Icc (0 : Fin 1 → ℝ) t ↔ k.val < M := by
      have hPk : P k ∈ Set.Icc (0 : Fin 1 → ℝ) t ↔ q k ≤ t 0 := by
        simp only [P, Set.mem_Icc, Pi.zero_apply, Pi.le_def, Fin.forall_fin_one]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hq_mem k).1, h⟩⟩
      have hstep : (k.val : ℝ) + 1 / 2 ≤ F (t 0) * (N : ℝ) ↔
          ((k.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) * F (t 0) + 1 / 2 :=
        ⟨fun h ↦ by push_cast; linarith, fun h ↦ by push_cast at h; linarith⟩
      rw [hPk, hgalois k ht0_mem]
      dsimp only [p, M, x]
      rw [div_le_iff₀ hNpos, hstep, ← Nat.le_floor_iff (by linarith)]
      omega
    rw [Finset.filter_congr fun k _ ↦ hmem_iff k]
    refine Eq.trans (Finset.card_bij (fun (k : Fin N) _ ↦ k.val)
      (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hM_le_N⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩))
      (Finset.card_range M)
  have hM_lo : x - 1 / 2 < (M : ℝ) := by
    have h := Nat.lt_floor_add_one (x + 1 / 2)
    dsimp only [M]; linarith
  have hM_hi : (M : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  rw [empiricalPointMeasure_real_eq_pointCount_div P isClosed_Icc.measurableSet, hcnt_eq,
    show μ.real (Set.Icc 0 t) = F (t 0) by conv_lhs => rw [ht_eq],
    show (M : ℝ) / (N : ℝ) - F (t 0) = ((M : ℝ) - x) / (N : ℝ) by
      dsimp only [x]; field_simp [hNpos.ne'],
    abs_div, abs_of_pos hNpos, show (1 : ℝ) / (2 * (N : ℝ)) = (1 / 2) / (N : ℝ) by ring]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hNpos.le

/-- **One-dimensional quantile upper bound** (`1 / N`): for every Borel probability measure `μ` on
`Fin 1 → ℝ` supported on `[0, 1]` and every `N ≥ 1`, there exists an $N$-point configuration `P` in
`[0, 1]` with $D^*(\mu_{\mathcal{P}}, \mu) \le 1 / N$. -/
theorem exists_measureStarDiscrepancy_dim_one_le
    (μ : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : Fin 1 → ℝ) 1)ᶜ = 0) {N : ℕ} (hN : 1 ≤ N) :
    ∃ P : Fin N → Fin 1 → ℝ,
      (∀ k, P k ∈ Set.Icc (0 : Fin 1 → ℝ) 1) ∧
      measureStarDiscrepancy (empiricalPointMeasure P) μ ≤ 1 / (N : ℝ) := by
  obtain ⟨P, hP, hdisc⟩ := exists_measureStarDiscrepancy_dim_one_le_one_div_two_mul μ hμ hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨P, hP, hdisc.trans ?_⟩
  exact one_div_le_one_div_of_le hNpos (by linarith)

/-- **Singleton lower bound (`N = 1` sharpness)**: in every dimension `d ≥ 1`, every single-point
configuration `fun _ : Fin 1 ↦ x` has closed-box star discrepancy at least `1 / 2` from
`unitCubeMeasure d`. -/
theorem half_le_measureStarDiscrepancy_singleton {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    (1 : ℝ) / 2 ≤ measureStarDiscrepancy (empiricalPointMeasure (fun _ : Fin 1 ↦ x))
      (unitCubeMeasure d) := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let t : Fin d → ℝ := Function.update (1 : Fin d → ℝ) i₀ (1 / 2)
  have ht_mem : t ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases eq_or_ne i i₀ with rfl | hi <;> [norm_num [t]; simp [t, hi]]
    · rcases eq_or_ne i i₀ with rfl | hi <;> [norm_num [t]; simp [t, hi]]
  have hvol : (unitCubeMeasure d).real (Set.Icc 0 t) = 1 / 2 := by
    rw [unitCubeMeasure_real_Icc_zero ht_mem,
      ← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, t i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [t, Finset.ne_of_mem_erase hi]
    rw [hrest, mul_one]; simp [t]
  have hle := abs_measureReal_Icc_zero_sub_le_measureStarDiscrepancy
    (empiricalPointMeasure (fun _ : Fin 1 ↦ x)) (unitCubeMeasure d) ht_mem
  rw [hvol, empiricalPointMeasure_real_apply _ isClosed_Icc.measurableSet] at hle
  by_cases hx : x ∈ Set.Icc (0 : Fin d → ℝ) t
  · have hflt : (Finset.univ.filter fun _ : Fin 1 ↦ x ∈ Set.Icc 0 t) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ ↦ hx
    rw [hflt, Finset.card_univ, Fintype.card_fin] at hle
    norm_num at hle
    exact hle
  · have hflt : (Finset.univ.filter fun _ : Fin 1 ↦ x ∈ Set.Icc 0 t) = ∅ :=
      Finset.filter_false_of_mem fun _ _ ↦ hx
    rw [hflt, Finset.card_empty] at hle
    norm_num at hle
    exact hle

/-- One-dimensional specialization of `half_le_measureStarDiscrepancy_singleton`: at `N = 1`,
`Real.log 1 = 0`, whereas every single point `x : Fin 1 → ℝ` has star discrepancy at least `1 / 2`
against `unitCubeMeasure 1`. -/
theorem half_le_measureStarDiscrepancy_singleton_one (x : Fin 1 → ℝ) :
    (1 : ℝ) / 2 ≤ measureStarDiscrepancy (empiricalPointMeasure (fun _ : Fin 1 ↦ x))
      (unitCubeMeasure 1) :=
  half_le_measureStarDiscrepancy_singleton le_rfl x

/-- **Support-in-$[0, 1]^d$ sharpness witness**: for `μ = Measure.dirac (fun _ ↦ -1)` in any
dimension `d ≥ 1`, every $N$-point configuration `P` (`1 ≤ N`) supported in `[0, 1]^d` has closed-
box measure star discrepancy `1` against `μ`. -/
theorem measureStarDiscrepancy_empiricalPointMeasure_dirac_neg_one {d N : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N) {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    measureStarDiscrepancy (empiricalPointMeasure P)
      (Measure.dirac (fun _ : Fin d ↦ (-1 : ℝ))) = 1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  refine le_antisymm (measureStarDiscrepancy_le_one _ _) ?_
  have hle := abs_measureReal_Icc_zero_sub_le_measureStarDiscrepancy
    (empiricalPointMeasure P) (Measure.dirac (fun _ : Fin d ↦ (-1 : ℝ)))
    (t := (1 : Fin d → ℝ)) ⟨fun _ ↦ zero_le_one, le_rfl⟩
  have hemp : (empiricalPointMeasure P).real (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
    rw [empiricalPointMeasure_real_apply P isClosed_Icc.measurableSet,
      Finset.filter_true_of_mem fun k _ ↦ hP k, Finset.card_univ, Fintype.card_fin,
      div_self (by exact_mod_cast (NeZero.ne N))]
  have hnotMem : (fun _ : Fin d ↦ (-1 : ℝ)) ∉ Set.Icc (0 : Fin d → ℝ) 1 := by
    intro hmem
    have h0 := hmem.1 ⟨0, hd⟩
    norm_num at h0
  have hdirac :
      (Measure.dirac (fun _ : Fin d ↦ (-1 : ℝ))).real (Set.Icc (0 : Fin d → ℝ) 1) = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ isClosed_Icc.measurableSet,
      Set.indicator_of_notMem hnotMem, ENNReal.toReal_zero]
  rw [hemp, hdirac, sub_zero, abs_one] at hle
  exact hle

end NumberTheory.Discrepancy
