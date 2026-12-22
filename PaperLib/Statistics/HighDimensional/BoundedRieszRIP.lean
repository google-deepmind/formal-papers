module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import PaperLib.Probability.EmpiricalProcess.Bousquet
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import PaperLib.Statistics.HighDimensional.BoundedRieszChaining

/-!
# Restricted Isometry Property for Continuous Bounded Riesz Systems

Uniform quadratic empirical-to-population deviation bounds (restricted isometry properties) for
heavy-weight bounded random vectors $X : \Omega \to I \to \mathbb{R}$ satisfying $|X_j| \le w_j$
almost surely on a finite nonempty index set $I$, without the $\log m$ oversampling factor,
following Brugiapaglia, Dirksen, Jung, and Rauhut (*Appl. Comput. Harmon. Anal.* **53** (2021),
231–269, Theorem 2.13).

## Main declarations

- `ProbabilityTheory.weightedL1Ball`: the weighted $\ell^1$–$\ell^2$ ball
  $\{z : I \to \mathbb{R} \mid \|z\|_2^2 \le 1 \wedge \sum_{j \in I} w_j |z_j| \le \sqrt{k}\}$.
- `ProbabilityTheory.rieszLinearSecondMoment`, `ProbabilityTheory.rieszSupSecondMoment`,
  `ProbabilityTheory.rieszEmpiricalSecondMoment`, `ProbabilityTheory.boundedRieszRIPEvent`.
- `ProbabilityTheory.sparseSupport_subset_weightedL1Ball`,
  `ProbabilityTheory.measurableSet_boundedRieszRIPEvent`,
  `ProbabilityTheory.boundedRieszRIPEvent_zero`,
  `ProbabilityTheory.not_bounded_riesz_rip_without_sample_size`,
  `ProbabilityTheory.not_bounded_riesz_rip_of_unbounded`.
- `ProbabilityTheory.bounded_riesz_system_rip`,
  `ProbabilityTheory.bounded_riesz_system_rip_complement`,
  `ProbabilityTheory.bounded_riesz_system_rip_ball`,
  `ProbabilityTheory.bounded_riesz_system_rip_of_isotropic`.

## References

* Ben Adcock, Simone Brugiapaglia, Xuemeng Wang, *Into the danger zone: stable extrapolation in
  high-dimensional function and operator learning*, arXiv:2609.36709 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Weighted $\ell^1$–$\ell^2$ Balls and Quadratic Deviation Events -/

section Definitions

/-- Weighted $\ell^1$–$\ell^2$ ball $\{z : I \to \mathbb{R} \mid \sum_{j \in I} z_j^2 \le 1
\wedge \sum_{j \in I} w_j |z_j| \le \sqrt{k}\}$ on a finite index type $I$. -/
@[expose] def weightedL1Ball {I : Type*} [Fintype I] (w : I → ℝ) (k : ℝ) : Set (I → ℝ) :=
  {z | (∑ j : I, z j ^ 2) ≤ 1 ∧ (∑ j : I, w j * |z j|) ≤ Real.sqrt k}

lemma weightedL1Ball_def {I : Type*} [Fintype I] (w : I → ℝ) (k : ℝ) :
    weightedL1Ball w k =
      {z | (∑ j : I, z j ^ 2) ≤ 1 ∧ (∑ j : I, w j * |z j|) ≤ Real.sqrt k} := rfl

@[simp] theorem mem_weightedL1Ball_iff {I : Type*} [Fintype I] {w : I → ℝ} {k : ℝ}
    {z : I → ℝ} :
    z ∈ weightedL1Ball w k ↔
      (∑ j : I, z j ^ 2) ≤ 1 ∧ (∑ j : I, w j * |z j|) ≤ Real.sqrt k := Iff.rfl

/-- Population second moment $\mathbb{E}[\langle X, z \rangle^2]$ of the linear functional
$z \mapsto \sum_{j \in I} z_j X_j$. -/
@[expose] noncomputable def rieszLinearSecondMoment {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Fintype I] (X : Ω → I → ℝ) (z : I → ℝ) : ℝ :=
  ∫ x, (∑ j : I, z j * X x j) ^ 2 ∂μ

/-- Population supremum second moment $M_T = \sup_{z \in T} \mathbb{E}[\langle X, z \rangle^2]$
over a subset $T \subseteq \mathbb{R}^I$. -/
@[expose] noncomputable def rieszSupSecondMoment {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype I] (X : Ω → I → ℝ) (T : Set (I → ℝ)) : ℝ :=
  ⨆ z : T, rieszLinearSecondMoment μ X z.val

/-- Sample empirical second moment $\frac{1}{m} \sum_{i=1}^m \langle X(\omega_i), z \rangle^2$. -/
@[expose] noncomputable def rieszEmpiricalSecondMoment {Ω I : Type*} [Fintype I] (X : Ω → I → ℝ)
    {m : ℕ} (ω : Fin m → Ω) (z : I → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : I, z j * X (ω i) j) ^ 2

/-- Good event that the empirical second moment stays uniformly within
$c_1 \delta (1 + M_T)$ of the population second moment across all $z \in T$. -/
@[expose] def boundedRieszRIPEvent {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype I]
    (X : Ω → I → ℝ) (T : Set (I → ℝ)) (m : ℕ) (δ c₁ : ℝ) : Set (Fin m → Ω) :=
  {ω | ∀ z ∈ T,
    |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z| ≤
      c₁ * δ * (1 + rieszSupSecondMoment μ X T)}

lemma boundedRieszRIPEvent_def {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype I]
    (X : Ω → I → ℝ) (T : Set (I → ℝ)) (m : ℕ) (δ c₁ : ℝ) :
    boundedRieszRIPEvent μ X T m δ c₁ =
      {ω | ∀ z ∈ T,
        |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z| ≤
          c₁ * δ * (1 + rieszSupSecondMoment μ X T)} := rfl

theorem mem_boundedRieszRIPEvent_iff {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] {X : Ω → I → ℝ} {T : Set (I → ℝ)} {m : ℕ} {δ c₁ : ℝ} {ω : Fin m → Ω} :
    ω ∈ boundedRieszRIPEvent μ X T m δ c₁ ↔
      ∀ z ∈ T, |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z| ≤
        c₁ * δ * (1 + rieszSupSecondMoment μ X T) := Iff.rfl

end Definitions

/-! ### 2. Structural Properties, Moment Bounds, and Measurability -/

section Properties

/-- The zero vector belongs to `weightedL1Ball w k` for every $w$ and $k$. -/
theorem zero_mem_weightedL1Ball {I : Type*} [Fintype I] (w : I → ℝ) (k : ℝ) :
    (0 : I → ℝ) ∈ weightedL1Ball w k := by
  simp [weightedL1Ball_def, Real.sqrt_nonneg k]

/-- Nonemptiness of `weightedL1Ball w k` for every $w$ and $k$. -/
theorem weightedL1Ball_nonempty {I : Type*} [Fintype I] (w : I → ℝ) (k : ℝ) :
    (weightedL1Ball w k).Nonempty := ⟨0, zero_mem_weightedL1Ball w k⟩

/-- Cauchy–Schwarz inclusion: every vector $z : I \to \mathbb{R}$ with $\|z\|_2^2 \le 1$ and
weighted support size $\sum_{j \in \mathrm{supp}(z)} w_j^2 \le k$ lies in
`weightedL1Ball w k`. -/
theorem sparseSupport_subset_weightedL1Ball {I : Type*} [Fintype I] (w : I → ℝ) (k : ℝ)
    (hk : 0 ≤ k) :
    {z : I → ℝ | (∑ j : I, z j ^ 2) ≤ 1 ∧
        (∑ j ∈ Finset.univ.filter (fun j : I ↦ z j ≠ 0), w j ^ 2) ≤ k} ⊆
      weightedL1Ball w k := by
  intro z ⟨hz2, hzw⟩
  refine ⟨hz2, ?_⟩
  let S : Finset I := Finset.univ.filter (fun j : I ↦ z j ≠ 0)
  have hsum_eq : ∑ j : I, w j * |z j| = ∑ j ∈ S, w j * |z j| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : I ↦ z j ≠ 0)
      (fun j ↦ w j * |z j|)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : I ↦ ¬ z j ≠ 0), w j * |z j| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hzj : z j = 0 := by simpa using (Finset.mem_filter.mp hj).2
        simp [hzj]
    rw [hzero, add_zero]
  have hcs : (∑ j ∈ S, w j * |z j|) ^ 2 ≤ (∑ j ∈ S, w j ^ 2) * ∑ j ∈ S, |z j| ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S w (fun j ↦ |z j|)
  have hzS_le : ∑ j ∈ S, |z j| ^ 2 ≤ ∑ j : I, z j ^ 2 := by
    simp_rw [sq_abs]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (z j)
  have hsq_le : (∑ j : I, w j * |z j|) ^ 2 ≤ k := by
    rw [hsum_eq]
    calc (∑ j ∈ S, w j * |z j|) ^ 2
      _ ≤ (∑ j ∈ S, w j ^ 2) * ∑ j ∈ S, |z j| ^ 2 := hcs
      _ ≤ k * 1 := mul_le_mul hzw (hzS_le.trans hz2)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hk
      _ = k := mul_one k
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Nonnegativity of `rieszLinearSecondMoment`. -/
theorem rieszLinearSecondMoment_nonneg {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype I] (X : Ω → I → ℝ) (z : I → ℝ) :
    0 ≤ rieszLinearSecondMoment μ X z :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `rieszEmpiricalSecondMoment`. -/
theorem rieszEmpiricalSecondMoment_nonneg {Ω I : Type*} [Fintype I] (X : Ω → I → ℝ)
    {m : ℕ} (ω : Fin m → Ω) (z : I → ℝ) :
    0 ≤ rieszEmpiricalSecondMoment X ω z :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On a probability space $(\Omega, \mu)$, if $|X(\omega)_j| \le w_j$ almost surely for
each $j \in I$ and $z \in \mathrm{weightedL1Ball}\,w\,k$ (with $k \ge 0$), then
$\mathbb{E}[\langle X, z \rangle^2] \le k$. -/
theorem rieszLinearSecondMoment_le_of_mem_weightedL1Ball {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype I] {w : I → ℝ} {X : Ω → I → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∀ j : I, ∀ᵐ ω ∂μ, |X ω j| ≤ w j) {k : ℝ}
    (hk : 0 ≤ k) {z : I → ℝ} (hz : z ∈ weightedL1Ball w k) :
    rieszLinearSecondMoment μ X z ≤ k := by
  have hae_all : ∀ᵐ x ∂μ, ∀ j : I, |X x j| ≤ w j := (ae_all_iff).mpr hX_bdd
  have hpt : ∀ᵐ x ∂μ, (∑ j : I, z j * X x j) ^ 2 ≤ k := hae_all.mono fun x hx ↦ by
    have hsum_le : |∑ j : I, z j * X x j| ≤ ∑ j : I, w j * |z j| := by
      calc |∑ j : I, z j * X x j|
        _ ≤ ∑ j : I, |z j * X x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : I, |z j| * |X x j| := by simp_rw [abs_mul]
        _ ≤ ∑ j : I, |z j| * w j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
        _ = ∑ j : I, w j * |z j| := by simp_rw [mul_comm]
    have hle_sqrt : |∑ j : I, z j * X x j| ≤ Real.sqrt k := hsum_le.trans hz.2
    calc (∑ j : I, z j * X x j) ^ 2
      _ = |∑ j : I, z j * X x j| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle_sqrt 2
      _ = k := Real.sq_sqrt hk
  have hint_meas : AEMeasurable (fun x ↦ (∑ j : I, z j * X x j) ^ 2) μ :=
    ((Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp hX_meas).const_mul (z j)).pow_const 2).aemeasurable
  have hint : Integrable (fun x ↦ (∑ j : I, z j * X x j) ^ 2) μ :=
    Integrable.of_mem_Icc 0 k hint_meas (hpt.mono fun x hx ↦ ⟨sq_nonneg _, hx⟩)
  calc rieszLinearSecondMoment μ X z
    _ ≤ ∫ _x : Ω, k ∂μ := integral_mono_ae hint (integrable_const k) hpt
    _ = k := by simp [integral_const, probReal_univ]

/-- Upper bound on the population supremum second moment `rieszSupSecondMoment` over any subset
$T \subseteq \mathrm{weightedL1Ball}\,w\,k$. -/
theorem rieszSupSecondMoment_le {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype I] {w : I → ℝ} {X : Ω → I → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∀ j : I, ∀ᵐ ω ∂μ, |X ω j| ≤ w j) {k : ℝ}
    (hk : 0 ≤ k) {T : Set (I → ℝ)} (hT_sub : T ⊆ weightedL1Ball w k) :
    rieszSupSecondMoment μ X T ≤ k := by
  by_cases hT_ne : T.Nonempty
  · have _ : Nonempty T := hT_ne.to_subtype
    exact ciSup_le fun z ↦
      rieszLinearSecondMoment_le_of_mem_weightedL1Ball hX_meas hX_bdd hk (hT_sub z.property)
  · rw [Set.not_nonempty_iff_eq_empty] at hT_ne
    subst hT_ne
    have h0 : rieszSupSecondMoment μ X (∅ : Set (I → ℝ)) = 0 := by
      simp [rieszSupSecondMoment]
    rw [h0]
    exact hk

/-- Nonnegativity of `rieszSupSecondMoment` over any subset
$T \subseteq \mathrm{weightedL1Ball}\,w\,k$. -/
theorem rieszSupSecondMoment_nonneg {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype I] {w : I → ℝ} {X : Ω → I → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∀ j : I, ∀ᵐ ω ∂μ, |X ω j| ≤ w j) {k : ℝ}
    (hk : 0 ≤ k) {T : Set (I → ℝ)} (hT_sub : T ⊆ weightedL1Ball w k) :
    0 ≤ rieszSupSecondMoment μ X T := by
  by_cases hT_ne : T.Nonempty
  · have _ : Nonempty T := hT_ne.to_subtype
    have hbdd : BddAbove (range fun z : T ↦ rieszLinearSecondMoment μ X z.val) :=
      ⟨k, by rintro _ ⟨z, rfl⟩; exact
        rieszLinearSecondMoment_le_of_mem_weightedL1Ball hX_meas hX_bdd hk (hT_sub z.property)⟩
    obtain ⟨z₀, hz₀⟩ := hT_ne
    exact (rieszLinearSecondMoment_nonneg μ X z₀).trans (le_ciSup hbdd ⟨z₀, hz₀⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hT_ne
    subst hT_ne
    simp [rieszSupSecondMoment]

private lemma integrable_coord_mul {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : I → ℝ} {X : Ω → I → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∀ j : I, ∀ᵐ ω ∂μ, |X ω j| ≤ w j) (j l : I) :
    Integrable (fun x ↦ X x j * X x l) μ := by
  have hmeas : AEMeasurable (fun x ↦ X x j * X x l) μ :=
    (((measurable_pi_apply j).comp hX_meas).mul
      ((measurable_pi_apply l).comp hX_meas)).aemeasurable
  have hpt : ∀ᵐ x ∂μ, X x j * X x l ∈ Set.Icc (-(|w j * w l|)) (|w j * w l|) :=
    ((hX_bdd j).and (hX_bdd l)).mono fun x ⟨hj, hl⟩ ↦ by
      have hab : |X x j * X x l| ≤ |w j * w l| := by
        rw [abs_mul]
        exact (mul_le_mul hj hl (abs_nonneg _) (le_trans (abs_nonneg _) hj)).trans
          (le_abs_self _)
      exact abs_le.mp hab
  exact Integrable.of_mem_Icc (-|w j * w l|) (|w j * w l|) hmeas hpt

private lemma continuous_rieszLinearSecondMoment {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype I] {w : I → ℝ} {X : Ω → I → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∀ j : I, ∀ᵐ ω ∂μ, |X ω j| ≤ w j) :
    Continuous (rieszLinearSecondMoment μ X) := by
  let C : I → I → ℝ := fun j l ↦ ∫ x, X x j * X x l ∂μ
  have h_eq : ∀ z : I → ℝ,
      rieszLinearSecondMoment μ X z = ∑ j : I, ∑ l : I, (z j * z l) * C j l := fun z ↦ by
    have hfun : (fun x ↦ (∑ j : I, z j * X x j) ^ 2) =
        fun x ↦ ∑ j : I, ∑ l : I, (z j * z l) * (X x j * X x l) := by
      ext x
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    dsimp only [rieszLinearSecondMoment]
    rw [hfun, integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦
        (integrable_coord_mul hX_meas hX_bdd j l).const_mul (z j * z l)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦
      (integrable_coord_mul hX_meas hX_bdd j l).const_mul (z j * z l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact integral_const_mul (z j * z l) (fun x ↦ X x j * X x l)
  rw [show rieszLinearSecondMoment μ X = fun z : I → ℝ ↦
      ∑ j : I, ∑ l : I, (z j * z l) * C j l from funext h_eq]
  fun_prop

private lemma continuous_rieszEmpiricalSecondMoment {Ω I : Type*} [Fintype I] (X : Ω → I → ℝ)
    {m : ℕ} (ω : Fin m → Ω) :
    Continuous (rieszEmpiricalSecondMoment X ω) := by
  change Continuous fun z : I → ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : I, z j * X (ω i) j) ^ 2
  fun_prop

/-- Measurability of `boundedRieszRIPEvent` in the sample $\omega : \mathrm{Fin}\,m \to \Omega$
for every subset $T \subseteq \mathbb{R}^I$, proved by separability of $T \subseteq \mathbb{R}^I$
and continuity of $z \mapsto \text{discrepancy}(\omega, z)$. -/
theorem measurableSet_boundedRieszRIPEvent {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype I] {w : I → ℝ} {X : Ω → I → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∀ j : I, ∀ᵐ ω ∂μ, |X ω j| ≤ w j)
    (T : Set (I → ℝ)) (m : ℕ) (δ c₁ : ℝ) :
    MeasurableSet (boundedRieszRIPEvent μ X T m δ c₁) := by
  have hcont_pop : Continuous (rieszLinearSecondMoment μ X) :=
    continuous_rieszLinearSecondMoment hX_meas hX_bdd
  obtain ⟨D, hD_count, hD_sub, hT_clos⟩ := TopologicalSpace.exists_countable_dense_subset T
  set r : ℝ := c₁ * δ * (1 + rieszSupSecondMoment μ X T)
  have hevent_eq : boundedRieszRIPEvent μ X T m δ c₁ =
      ⋂ z ∈ D, {ω : Fin m → Ω |
        |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z| ≤ r} := by
    ext ω
    simp only [mem_boundedRieszRIPEvent_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h z hzD
      exact h z (hD_sub hzD)
    · intro h z hzT
      have hcont : Continuous (fun z' : I → ℝ ↦
          |rieszEmpiricalSecondMoment X ω z' - rieszLinearSecondMoment μ X z'|) :=
        ((continuous_rieszEmpiricalSecondMoment X ω).sub hcont_pop).abs
      have hsub : D ⊆ {z' : I → ℝ |
          |rieszEmpiricalSecondMoment X ω z' - rieszLinearSecondMoment μ X z'| ≤ r} :=
        fun z' hz' ↦ h z' hz'
      have hclos : IsClosed {z' : I → ℝ |
          |rieszEmpiricalSecondMoment X ω z' - rieszLinearSecondMoment μ X z'| ≤ r} :=
        isClosed_Iic.preimage hcont
      exact closure_minimal hsub hclos (hT_clos hzT)
  rw [hevent_eq]
  refine MeasurableSet.biInter hD_count fun z _ ↦ ?_
  have hmeas_emp : Measurable (fun ω : Fin m → Ω ↦ rieszEmpiricalSecondMoment X ω z) := by
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
    refine (Finset.measurable_sum _ fun j _ ↦ ?_).pow_const 2
    exact (((measurable_pi_apply j).comp hX_meas).comp (measurable_pi_apply i)).const_mul (z j)
  exact measurableSet_Iic.preimage (continuous_abs.measurable.comp (hmeas_emp.sub measurable_const))

end Properties

/-! ### 3. Base Case and Sharpness Witnesses Under Standard Lean Axioms -/

section BaseAndSharpness

/-- Base case under standard Lean axioms: when $X = 0$ identically and $0 \le c_1 \delta$, the
good deviation event `boundedRieszRIPEvent` equals `Set.univ`, so its product probability is $1$. -/
theorem boundedRieszRIPEvent_zero {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype I] (T : Set (I → ℝ)) (m : ℕ) {δ c₁ : ℝ}
    (hcδ : 0 ≤ c₁ * δ) :
    boundedRieszRIPEvent μ (0 : Ω → I → ℝ) T m δ c₁ = Set.univ ∧
      (Measure.pi (fun _ : Fin m ↦ μ)).real
        (boundedRieszRIPEvent μ (0 : Ω → I → ℝ) T m δ c₁) = 1 := by
  have heq : boundedRieszRIPEvent μ (0 : Ω → I → ℝ) T m δ c₁ = Set.univ := by
    ext ω
    simp only [mem_boundedRieszRIPEvent_iff, Set.mem_univ, iff_true]
    intro z _
    have hemp : rieszEmpiricalSecondMoment (0 : Ω → I → ℝ) ω z = 0 := by
      simp [rieszEmpiricalSecondMoment]
    have hpop : rieszLinearSecondMoment μ (0 : Ω → I → ℝ) z = 0 := by
      simp [rieszLinearSecondMoment]
    have hsup : 0 ≤ rieszSupSecondMoment μ (0 : Ω → I → ℝ) T :=
      Real.iSup_nonneg fun z' ↦ rieszLinearSecondMoment_nonneg μ (0 : Ω → I → ℝ) z'.val
    rw [hemp, hpop, sub_zero, abs_zero]
    exact mul_nonneg hcδ (by linarith)
  exact ⟨heq, by rw [heq, probReal_univ]⟩

/-- Sharpness witness for the sample-size condition: on `I = Fin 2` with unit-norm isotropic
coordinate vector $X(\omega)_j = \sqrt{2}\,\mathbf{1}_{\omega = j}$ under the uniform measure on
`Fin 2` and weights $w = 2$, taking $m = 1$ yields
$\mu^{\otimes 1}(\mathrm{boundedRieszRIPEvent}) = 0$ for every threshold satisfying
$c_1 \delta (1 + M) < 1$ (e.g. $c_1 \delta < 1 / 2$). -/
theorem not_bounded_riesz_rip_without_sample_size :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ) (w : Fin 2 → ℝ)
      (X : Fin 2 → Fin 2 → ℝ),
      (∀ j : Fin 2, 1 ≤ w j) ∧
      Measurable X ∧
      (∀ j : Fin 2, ∀ᵐ ω ∂μ, |X ω j| ≤ w j) ∧
      (∀ z : Fin 2 → ℝ, rieszLinearSecondMoment μ X z = ∑ j : Fin 2, z j ^ 2) ∧
      ∀ {c₁ δ : ℝ}, 0 ≤ c₁ * δ → c₁ * δ < 1 / 2 →
        (Measure.pi (fun _ : Fin 1 ↦ μ)).real
          (boundedRieszRIPEvent μ X (weightedL1Ball w 4) 1 δ c₁) = 0 := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  have hsum : ∑ _i : Fin 2, (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [Fin.sum_univ_two, ← one_div]; exact ENNReal.add_halves 1
  let p : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹) hsum
  let μ : Measure (Fin 2) := p.toMeasure
  have _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure p
  let w : Fin 2 → ℝ := fun _ ↦ 2
  let X : Fin 2 → Fin 2 → ℝ := fun ω j ↦ if ω = j then Real.sqrt 2 else 0
  have hX_bdd : ∀ j ω, |X ω j| ≤ w j := fun j ω ↦ by
    dsimp only [X, w]
    split_ifs
    · rw [abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    · norm_num
  have hiso : ∀ z : Fin 2 → ℝ,
      rieszLinearSecondMoment μ X z = ∑ j : Fin 2, z j ^ 2 := fun z ↦ by
    dsimp only [rieszLinearSecondMoment, μ]
    rw [PMF.integral_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat, X,
      Fin.sum_univ_two, smul_eq_mul]
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [↓reduceIte, h01, h10, mul_zero, add_zero, zero_add, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  refine ⟨μ, inferInstance, w, X, fun _ ↦ by norm_num, measurable_of_finite X,
    fun j ↦ ae_of_all μ (hX_bdd j), hiso, ?_⟩
  intro c₁ δ hcδ hlt
  have hsup : rieszSupSecondMoment μ X (weightedL1Ball w 4) ≤ 1 :=
    Real.iSup_le (fun z ↦ by rw [hiso z.val]; exact z.property.1) zero_le_one
  have hev_empty : boundedRieszRIPEvent μ X (weightedL1Ball w 4) 1 δ c₁ = ∅ := by
    ext ω
    simp only [mem_boundedRieszRIPEvent_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    let j₁ : Fin 2 := if ω 0 = 0 then 1 else 0
    have hj₁_ne : ω 0 ≠ j₁ := by
      dsimp only [j₁]; split_ifs with h <;> simp [h]
    have hj₁_cases : j₁ = 0 ∨ j₁ = 1 := by
      dsimp only [j₁]; split_ifs <;> simp
    let z : Fin 2 → ℝ := Pi.single j₁ 1
    have hz_ball : z ∈ weightedL1Ball w 4 := by
      rw [mem_weightedL1Ball_iff, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rcases hj₁_cases with h | h <;> simp [z, h, Fin.sum_univ_two, Pi.single_apply, w]
    refine ⟨z, hz_ball, ?_⟩
    have hemp : rieszEmpiricalSecondMoment X ω z = 0 := by
      dsimp only [rieszEmpiricalSecondMoment, X]
      rw [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
      have hzero : ∑ j : Fin 2, z j * (if ω 0 = j then Real.sqrt 2 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          by_cases hj : j = j₁
          · subst hj; simp [hj₁_ne]
          · simp [z, Pi.single_eq_of_ne hj]
      rw [hzero]; norm_num
    have hpop : rieszLinearSecondMoment μ X z = 1 := by
      rw [hiso z, Fin.sum_univ_two]
      rcases hj₁_cases with h | h <;> simp [z, h]
    rw [hemp, hpop, zero_sub, abs_neg, abs_one]
    have hM_nn : 0 ≤ rieszSupSecondMoment μ X (weightedL1Ball w 4) :=
      Real.iSup_nonneg fun z' ↦ rieszLinearSecondMoment_nonneg μ X z'.val
    nlinarith
  rw [hev_empty, measureReal_empty]

/-- Sharpness witness for uniform boundedness $|X(\omega)_j| \le w_j$: without the pointwise
bound, for every $m \ge 1$ and every threshold $c_1 \delta (1 + M) < 1$, there exists a
probability space $(\Omega, \mu)$ and unit-second-moment $X$ on $I = \mathrm{Fin}\,1$
such that `boundedRieszRIPEvent` has probability $> 1 / 2$ of failing (i.e. good-event probability
$< 1 / 2$), regardless of how large $m$ is. -/
theorem not_bounded_riesz_rip_of_unbounded :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {c₁ δ : ℝ}, 0 ≤ c₁ * δ → c₁ * δ < 1 / 2 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Ω → Fin 1 → ℝ),
        Measurable X ∧
        (∀ z : Fin 1 → ℝ, rieszLinearSecondMoment μ X z = z 0 ^ 2) ∧
        (Measure.pi (fun _ : Fin m ↦ μ)).real
          (boundedRieszRIPEvent μ X (weightedL1Ball (fun _ : Fin 1 ↦ (1 : ℝ)) 1) m δ c₁) <
            1 / 2 := by
  intro m hm c₁ δ hcδ hlt
  let N : ℕ := 2 * m + 1
  have hN_pos : (0 : ℝ) < N + 1 := by positivity
  let _ : MeasurableSpace (Fin (N + 1)) := ⊤
  have hsum : ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top (N + 1))
  let p : PMF (Fin (N + 1)) :=
    PMF.ofFintype (fun _ : Fin (N + 1) ↦ (((N + 1 : ℕ) : ℝ≥0∞))⁻¹) hsum
  let μ : Measure (Fin (N + 1)) := p.toMeasure
  have _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure p
  let X : Fin (N + 1) → Fin 1 → ℝ := fun ω _ ↦ if ω = 0 then Real.sqrt (N + 1) else 0
  have hiso : ∀ z : Fin 1 → ℝ, rieszLinearSecondMoment μ X z = z 0 ^ 2 := fun z ↦ by
    dsimp only [rieszLinearSecondMoment, μ]
    rw [PMF.integral_eq_sum]
    simp only [Fin.sum_univ_one, p, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, X]
    rw [Finset.sum_eq_single (0 : Fin (N + 1))]
    · simp only [↓reduceIte, mul_pow, Real.sq_sqrt hN_pos.le, Nat.cast_add, Nat.cast_one]
      field_simp [hN_pos.ne']
    · intro b _ hb; simp [hb]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  refine ⟨Fin (N + 1), inferInstance, μ, inferInstance, X, measurable_of_finite X, hiso, ?_⟩
  let z₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hz₁ : z₁ ∈ weightedL1Ball (fun _ : Fin 1 ↦ (1 : ℝ)) 1 := by
    simp [weightedL1Ball, z₁]
  have hsup_le : rieszSupSecondMoment μ X (weightedL1Ball (fun _ : Fin 1 ↦ (1 : ℝ)) 1) ≤ 1 :=
    Real.iSup_le (fun z ↦ by rw [hiso z.val]; simpa [Fin.sum_univ_one] using z.property.1)
        zero_le_one
  have hsup_nn : 0 ≤ rieszSupSecondMoment μ X (weightedL1Ball (fun _ : Fin 1 ↦ (1 : ℝ)) 1) :=
    Real.iSup_nonneg fun z ↦ rieszLinearSecondMoment_nonneg μ X z.val
  let Bad : Set (Fin m → Fin (N + 1)) := {ω | ∀ i : Fin m, ω i ≠ 0}
  have hsub :
      boundedRieszRIPEvent μ X (weightedL1Ball (fun _ : Fin 1 ↦ (1 : ℝ)) 1) m δ c₁ ⊆ Badᶜ := by
    intro ω hω hbad
    have hbd := hω z₁ hz₁
    have hemp : rieszEmpiricalSecondMoment X ω z₁ = 0 := by
      dsimp only [rieszEmpiricalSecondMoment, X, z₁]
      have hsum0 : ∑ i : Fin m, (∑ _j : Fin 1, (1 : ℝ) *
          (if ω i = 0 then Real.sqrt (N + 1) else 0)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hbad i]
      rw [hsum0, mul_zero]
    have hpop : rieszLinearSecondMoment μ X z₁ = 1 := by
      rw [hiso z₁]; simp [z₁]
    rw [hemp, hpop, zero_sub, abs_neg, abs_one] at hbd
    nlinarith
  have hbad_eq : Bad = Set.univ.pi (fun _ : Fin m ↦ ({(0 : Fin (N + 1))}ᶜ)) := by
    ext ω; simp [Bad]
  have hsingle0 : μ {(0 : Fin (N + 1))} = (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    simp [μ, p]
  have hcomp0 : (μ {(0 : Fin (N + 1))}ᶜ).toReal = 1 - ((N + 1 : ℝ))⁻¹ := by
    rw [← measureReal_def, probReal_compl_eq_one_sub (measurableSet_singleton _), measureReal_def,
      hsingle0, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
  have hpi_bad : (Measure.pi (fun _ : Fin m ↦ μ)).real Bad =
      (1 - ((N + 1 : ℝ))⁻¹) ^ m := by
    rw [measureReal_def, hbad_eq, Measure.pi_pi]
    simp [hcomp0]
  have hbern : 1 + (m : ℝ) * (-((N + 1 : ℝ))⁻¹) ≤ (1 + (-((N + 1 : ℝ))⁻¹)) ^ m := by
    refine one_add_mul_le_pow ?_ m
    have h1 : ((N + 1 : ℝ))⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; linarith
    linarith
  have hgt_half : (1 / 2 : ℝ) < (Measure.pi (fun _ : Fin m ↦ μ)).real Bad := by
    rw [hpi_bad]
    have hmN : (m : ℝ) * ((N + 1 : ℝ))⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hN_pos]
      have hN_def : (N : ℝ) = 2 * m + 1 := by dsimp only [N]; norm_cast
      linarith
    have hbern' : 1 - (m : ℝ) * ((N + 1 : ℝ))⁻¹ ≤ (1 - ((N + 1 : ℝ))⁻¹) ^ m := by
      linarith [show (1 - ((N + 1 : ℝ))⁻¹) ^ m = (1 + (-((N + 1 : ℝ))⁻¹)) ^ m by ring_nf]
    linarith
  have hcompl_le : (Measure.pi (fun _ : Fin m ↦ μ)).real
      (boundedRieszRIPEvent μ X (weightedL1Ball (fun _ : Fin 1 ↦ (1 : ℝ)) 1) m δ c₁) ≤
      1 - (Measure.pi (fun _ : Fin m ↦ μ)).real Bad := by
    have hmono := measureReal_mono (μ := Measure.pi (fun _ : Fin m ↦ μ)) hsub
    have hmeas_bad : MeasurableSet Bad := by
      rw [hbad_eq]
      exact MeasurableSet.univ_pi fun _ ↦ (measurableSet_singleton _).compl
    rwa [probReal_compl_eq_one_sub hmeas_bad] at hmono
  linarith

end BaseAndSharpness

/-! ### 4. Main Restricted Isometry Theorem and Corollaries -/

section MainTheorem

private lemma finite_expect_discrepancy_le {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype I] [Nonempty I]
    {X : Ω → I → ℝ} (hX_meas : Measurable X) (hX_le : ∀ x j, |X x j| ≤ 1)
    {k : ℝ} (hk : 1 ≤ k) {F : Finset (I → ℝ)} (hF : F.Nonempty)
    (hF_l1 : ∀ z ∈ F, (∑ j : I, |z j|) ≤ Real.sqrt k)
    (hF_mom : ∀ z ∈ F, rieszLinearSecondMoment μ X z ≤ 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 24) {m : ℕ}
    (hm : 25600000000 * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card I) *
      (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 ≤ m) :
    ∫ ω, (F.sup' hF fun z ↦
        |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z|)
        ∂Measure.pi (fun _ : Fin m ↦ μ) ≤ 14 * δ := by
  have hδ_half : δ ≤ 1 / 2 := by linarith
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hlogN_ge : 1 ≤ Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by
    have hcard : (1 : ℝ) ≤ (Fintype.card I : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (Fintype.card I : ℝ)) :=
          Real.log_le_log (Real.exp_pos 1) (le_mul_of_one_le_right (Real.exp_pos 1).le hcard)
  have h1δ_ge : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have hkδ_ge : 2 ≤ k / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog1δ_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ) :=
    hlog2_gt.le.trans (Real.log_le_log two_pos h1δ_ge)
  have hlogkδ_ge : (1 / 2 : ℝ) ≤ Real.log (k / δ) :=
    hlog2_gt.le.trans (Real.log_le_log two_pos hkδ_ge)
  have hlog1δ_pos : 0 < Real.log (1 / δ) := by linarith
  have hlogkδ_pos : 0 < Real.log (k / δ) := by linarith
  have hm_pos_real : (0 : ℝ) < m := by
    have hpos : 0 < 25600000000 * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card I) *
        (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 := by
      have hlogN_pos : 0 < Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by linarith
      positivity
    exact lt_of_lt_of_le hpos hm
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  let B : ℝ := Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
    Real.log (k / δ) * Real.log (1 / δ)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hB_le : B ≤ δ / 160000 := by
    have hsq : B ^ 2 ≤ (δ / 160000) ^ 2 := by
      have hB2 : B ^ 2 = (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
          (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 := by
        dsimp only [B]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      rw [hB2]
      have hm' : 25600000000 * (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
          (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2) ≤ (m : ℝ) * δ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hm (sq_nonneg δ)
        have hinv : δ⁻¹ ^ 2 * δ ^ 2 = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hδ_pos.ne', one_pow]
        calc 25600000000 * (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
                (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2)
            = 25600000000 * (δ⁻¹ ^ 2 * δ ^ 2) * k *
                Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
                (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 := by rw [hinv]; ring
          _ = 25600000000 * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
                (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 * δ ^ 2 := by ring
          _ ≤ (m : ℝ) * δ ^ 2 := h1
      have hdiv := div_le_div_of_nonneg_right hm' (by positivity : (0 : ℝ) ≤ 25600000000 * (m : ℝ))
      calc (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
              (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2
          = 25600000000 * (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
              (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2) / (25600000000 * (m : ℝ)) := by
            field_simp [hm_pos_real.ne']
        _ ≤ (m : ℝ) * δ ^ 2 / (25600000000 * (m : ℝ)) := hdiv
        _ = (δ / 160000) ^ 2 := by field_simp [hm_pos_real.ne']; norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  have hsqrt_le_4B : Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) ≤
      4 * B := by
    have hprod : (1 / 4 : ℝ) ≤ Real.log (k / δ) * Real.log (1 / δ) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hprod
      (Real.sqrt_nonneg (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)))
    dsimp only [B]; linarith
  let _ := Classical.decEq (Ω → ℝ)
  let φ : (I → ℝ) → (Ω → ℝ) := fun z x ↦ (∑ j : I, z j * X x j) ^ 2
  let ℱ : Finset (Ω → ℝ) := F.image φ
  have hℱ_ne : ℱ.Nonempty := hF.image φ
  have hφ_meas : ∀ z : I → ℝ, Measurable (φ z) := fun z ↦
    (Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp hX_meas).const_mul (z j)).pow_const 2
  have hφ_le : ∀ z ∈ F, ∀ x : Ω, 0 ≤ φ z x ∧ φ z x ≤ k := fun z hz x ↦ by
    refine ⟨sq_nonneg _, ?_⟩
    have habs : |∑ j : I, z j * X x j| ≤ Real.sqrt k := by
      calc |∑ j : I, z j * X x j|
          ≤ ∑ j : I, |z j * X x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : I, |z j| := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hX_le x j)
        _ ≤ Real.sqrt k := hF_l1 z hz
    calc (∑ j : I, z j * X x j) ^ 2
        = |∑ j : I, z j * X x j| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = k := Real.sq_sqrt hk_pos.le
  have hℱ_meas : ∀ f ∈ ℱ, Measurable f := fun f hf ↦ by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hf
    exact hφ_meas z
  have hℱ_int : ∀ f ∈ ℱ, Integrable f μ := fun f hf ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
    exact Integrable.of_mem_Icc 0 k (hφ_meas z).aemeasurable (ae_of_all _ (hφ_le z hz))
  let μPi : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m ↦ μ)
  let ZF : (Fin m → Ω) → ℝ := fun ω ↦
    F.sup' hF fun z ↦ |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z|
  have hZF_eq : ∀ ω : Fin m → Ω,
      empiricalSupDiscrepancy μ (ℱ : Set (Ω → ℝ)) ω = ZF ω := fun ω ↦ by
    rw [empiricalSupDiscrepancy_coe_finset_eq_sup' μ hℱ_ne ω, Finset.sup'_image]
    refine Finset.sup'_congr hF rfl fun z _ ↦ ?_
    dsimp only [Function.comp_apply, rieszEmpiricalSecondMoment, rieszLinearSecondMoment, φ]
    rw [empiricalExpectation_def, Fintype.card_fin]
  have hZF_int : Integrable ZF μPi := by
    have h := integrable_empiricalSupDiscrepancy_finset (κ := Fin m) μ hℱ_meas hℱ_int
    exact h.congr (ae_of_all _ hZF_eq)
  have hrad_int : Integrable (absEmpiricalRademacherComplexity (κ := Fin m) (ℱ : Set (Ω → ℝ)))
      μPi :=
    integrable_absEmpiricalRademacherComplexity_finset (κ := Fin m) μ hℱ_meas hℱ_int
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hsym := integral_empiricalSupDiscrepancy_finset_le (κ := Fin m) μ hℱ_ne hℱ_meas hℱ_int
  have hrad_pt : ∀ ω : Fin m → Ω,
      absEmpiricalRademacherComplexity (κ := Fin m) (ℱ : Set (Ω → ℝ)) ω ≤
        (7 / 2 : ℝ) * δ + (1 / 4 : ℝ) * ZF ω := fun ω ↦ by
    have hrad_eq : absEmpiricalRademacherComplexity (κ := Fin m) (ℱ : Set (Ω → ℝ)) ω =
        𝔼 ε : Fin m → ℤˣ, F.sup' hF fun z ↦
          |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * (∑ j : I, z j * X (ω i) j) ^ 2| := by
      rw [absEmpiricalRademacherComplexity_def]
      refine Finset.expect_congr (by ext ε; simp) fun ε _ ↦ ?_
      have hsSup : sSup ((fun f : Ω → ℝ ↦
            |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * f (ω i)|) ''
            (ℱ : Set (Ω → ℝ))) =
          ℱ.sup' hℱ_ne fun f : Ω → ℝ ↦
            |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * f (ω i)| :=
        (Finset.sup'_eq_csSup_image ℱ hℱ_ne _).symm
      rw [hsSup, Finset.sup'_image]
      refine Finset.sup'_congr hF rfl fun z _ ↦ ?_
      dsimp only [Function.comp_apply, φ]
      rw [Fintype.card_fin]
    rw [hrad_eq]
    have hchain := PaperLib.expect_sup'_abs_sum_rademacher_quad_le hm_pos
      (X := fun i j ↦ X (ω i) j) (fun i j ↦ hX_le (ω i) j) hk hF hF_l1 hδ_pos hδ_half
    dsimp only at hchain
    let Rtilde : ℝ := max 1 (F.sup' hF fun z ↦
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : I, z j * X (ω i) j) ^ 2))
    have hZF_nn : 0 ≤ ZF ω := by
      obtain ⟨z₀, hz₀⟩ := hF
      exact (abs_nonneg _).trans (Finset.le_sup' (f := fun z : I → ℝ ↦
        |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z|) hz₀)
    have hR2_le : Rtilde ^ 2 ≤ 1 + ZF ω := by
      have hR_le_sqrt : Rtilde ≤ Real.sqrt (1 + ZF ω) := by
        refine max_le ?_ (Finset.sup'_le hF _ fun z hz ↦ ?_)
        · exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
        · refine Real.sqrt_le_sqrt ?_
          have hz_disc : |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z| ≤
              ZF ω :=
            Finset.le_sup' (f := fun w : I → ℝ ↦
              |rieszEmpiricalSecondMoment X ω w - rieszLinearSecondMoment μ X w|) hz
          have hz_mom := hF_mom z hz
          have hz_abs := (abs_le.mp hz_disc).2
          change rieszEmpiricalSecondMoment X ω z ≤ 1 + ZF ω
          linarith
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Rtilde) hR_le_sqrt 2
      rwa [Real.sq_sqrt (by linarith)] at hsq
    have hR_le_lin : Rtilde ≤ 1 + ZF ω / 2 := by
      have hsq : Rtilde ^ 2 ≤ (1 + ZF ω / 2) ^ 2 := by
        have : (1 + ZF ω / 2) ^ 2 = 1 + ZF ω + (ZF ω) ^ 2 / 4 := by ring
        nlinarith [sq_nonneg (ZF ω)]
      exact le_of_sq_le_sq hsq (by linarith)
    have h1 : 12 * Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) ≤
        48 * B := by linarith
    have h2 : 3 * δ * Rtilde ^ 2 ≤ 3 * δ * (1 + ZF ω) :=
      mul_le_mul_of_nonneg_left hR2_le (by positivity)
    have h3 : 34000 * Rtilde *
          Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
          Real.log (k / δ) * Real.log (1 / δ) ≤ 34000 * (1 + ZF ω / 2) * B := by
      have hrew : 34000 * Rtilde *
            Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
            Real.log (k / δ) * Real.log (1 / δ) = 34000 * Rtilde * B := by
        dsimp only [B]; ring
      rw [hrew]
      nlinarith
    have hchain' : (𝔼 ε : Fin m → ℤˣ, F.sup' hF fun z ↦
          |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * (∑ j : I, z j * X (ω i) j) ^ 2|) ≤
        48 * B + 3 * δ * (1 + ZF ω) + 34000 * (1 + ZF ω / 2) * B := by
      have hchain_eq : 12 * Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) +
            3 * δ * Rtilde ^ 2 +
            34000 * Rtilde *
              Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
              Real.log (k / δ) * Real.log (1 / δ) ≤
          48 * B + 3 * δ * (1 + ZF ω) + 34000 * (1 + ZF ω / 2) * B := by linarith
      exact hchain.trans hchain_eq
    have hfinal : 48 * B + 3 * δ * (1 + ZF ω) + 34000 * (1 + ZF ω / 2) * B ≤
        (7 / 2 : ℝ) * δ + (1 / 4 : ℝ) * ZF ω := by
      have hcoeff : 3 * δ + 17000 * B ≤ 1 / 4 := by linarith
      have hconst : 34048 * B + 3 * δ ≤ (7 / 2 : ℝ) * δ := by linarith
      nlinarith
    exact hchain'.trans hfinal
  have hE_le : ∫ ω, ZF ω ∂μPi ≤ 2 * ((7 / 2 : ℝ) * δ + (1 / 4 : ℝ) * ∫ ω, ZF ω ∂μPi) := by
    have hlhs : ∫ ω, ZF ω ∂μPi = ∫ ω, empiricalSupDiscrepancy μ (ℱ : Set (Ω → ℝ)) ω ∂μPi :=
      integral_congr_ae (ae_of_all _ fun ω ↦ (hZF_eq ω).symm)
    have hrhs_int : Integrable (fun ω ↦ (7 / 2 : ℝ) * δ + (1 / 4 : ℝ) * ZF ω) μPi :=
      (integrable_const _).add (hZF_int.const_mul _)
    calc ∫ ω, ZF ω ∂μPi
        = ∫ ω, empiricalSupDiscrepancy μ (ℱ : Set (Ω → ℝ)) ω ∂μPi := hlhs
      _ ≤ 2 * absPopulationRademacherComplexity (Fin m) μ (ℱ : Set (Ω → ℝ)) := hsym
      _ = 2 * ∫ ω, absEmpiricalRademacherComplexity (κ := Fin m) (ℱ : Set (Ω → ℝ)) ω ∂μPi := by
          rw [absPopulationRademacherComplexity_def]
      _ ≤ 2 * ∫ ω, ((7 / 2 : ℝ) * δ + (1 / 4 : ℝ) * ZF ω) ∂μPi :=
          mul_le_mul_of_nonneg_left (integral_mono hrad_int hrhs_int hrad_pt) zero_le_two
      _ = 2 * ((7 / 2 : ℝ) * δ + (1 / 4 : ℝ) * ∫ ω, ZF ω ∂μPi) := by
          rw [integral_add (integrable_const _) (hZF_int.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
  linarith

private lemma bounded_riesz_system_rip_normalized {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype I] [Nonempty I]
    {X : Ω → I → ℝ} (hX_meas : Measurable X) (hX_le : ∀ x j, |X x j| ≤ 1)
    {k : ℝ} (hk : 1 ≤ k) {T : Set (I → ℝ)} (hT_ne : T.Nonempty)
    (hT_l1 : ∀ z ∈ T, (∑ j : I, |z j|) ≤ Real.sqrt k)
    (hT_mom : ∀ z ∈ T, rieszLinearSecondMoment μ X z ≤ 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 24) {m : ℕ}
    (hm : 25600000000 * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card I) *
      (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 ≤ m) :
    1 - 2 * Real.exp (-(1 / 5 : ℝ) * δ ^ 2 * m / k) ≤
      (Measure.pi (fun _ : Fin m ↦ μ)).real
        {ω | ∀ z ∈ T, |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z| ≤
          15 * δ} := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hm_pos_real : (0 : ℝ) < m := by
    have hcard : (1 : ℝ) ≤ (Fintype.card I : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have hlogN : 1 ≤ Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 * (Fintype.card I : ℝ)) :=
            Real.log_le_log (Real.exp_pos 1) (le_mul_of_one_le_right (Real.exp_pos 1).le hcard)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1δ : 0 < Real.log (1 / δ) := by
      have : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
      linarith [hlog2.trans_le (Real.log_le_log two_pos this)]
    have hkδ : 0 < Real.log (k / δ) := by
      have : (2 : ℝ) ≤ k / δ := by rw [le_div_iff₀ hδ_pos]; linarith
      linarith [hlog2.trans_le (Real.log_le_log two_pos this)]
    have hpos : 0 < 25600000000 * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card I) *
        (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 := by
      have hlogN_pos : 0 < Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by linarith
      positivity
    exact lt_of_lt_of_le hpos hm
  obtain ⟨D, hD_count, hD_sub, hT_clos⟩ := TopologicalSpace.exists_countable_dense_subset T
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hT_clos
    obtain ⟨z₀, hz₀⟩ := hT_ne
    exact Set.notMem_empty z₀ (hT_clos hz₀)
  have _ : Countable D := hD_count.to_subtype
  have _ : Nonempty D := hD_ne.to_subtype
  let μPi : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m ↦ μ)
  let f : D → Ω → ℝ := fun z x ↦ (∑ j : I, z.val j * X x j) ^ 2 - rieszLinearSecondMoment μ X z.val
  have hX_bdd_one : ∀ j : I, ∀ᵐ x ∂μ, |X x j| ≤ (1 : ℝ) := fun j ↦ ae_of_all _ fun x ↦ hX_le x j
  have hquad_le : ∀ z : D, ∀ x : Ω, 0 ≤ (∑ j : I, z.val j * X x j) ^ 2 ∧
      (∑ j : I, z.val j * X x j) ^ 2 ≤ k := fun z x ↦ by
    refine ⟨sq_nonneg _, ?_⟩
    have habs : |∑ j : I, z.val j * X x j| ≤ Real.sqrt k := by
      calc |∑ j : I, z.val j * X x j|
          ≤ ∑ j : I, |z.val j * X x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : I, |z.val j| := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hX_le x j)
        _ ≤ Real.sqrt k := hT_l1 z.val (hD_sub z.property)
    calc (∑ j : I, z.val j * X x j) ^ 2
        = |∑ j : I, z.val j * X x j| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = k := Real.sq_sqrt hk_pos.le
  have hf_meas : ∀ z : D, Measurable (f z) := fun z ↦
    ((Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp hX_meas).const_mul (z.val j)).pow_const 2).sub measurable_const
  have hf_bound : ∀ z : D, ∀ x : Ω, |f z x| ≤ k := fun z x ↦ by
    have hq := hquad_le z x
    have hmom_nn : 0 ≤ rieszLinearSecondMoment μ X z.val := rieszLinearSecondMoment_nonneg μ X z.val
    have hmom_le : rieszLinearSecondMoment μ X z.val ≤ 1 := hT_mom z.val (hD_sub z.property)
    dsimp only [f]
    rw [abs_le]
    constructor <;> linarith
  have hf_int_μ : ∀ z : D, Integrable (fun x ↦ (∑ j : I, z.val j * X x j) ^ 2) μ := fun z ↦
    Integrable.of_mem_Icc 0 k
      ((Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp hX_meas).const_mul (z.val j)).pow_const 2).aemeasurable
      (ae_of_all _ (hquad_le z))
  have hf_mean : ∀ z : D, ∀ i : Fin m, ∫ ω, f z (ω i) ∂μPi = 0 := fun z i ↦ by
    have hmap : Measure.map (Function.eval i) μPi = μ :=
      (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq
    have hmp : ∫ ω, f z (ω i) ∂μPi = ∫ x, f z x ∂μ := by
      have h1 := integral_map (μ := μPi) (measurable_pi_apply i).aemeasurable
        (by rw [hmap]; exact (hf_meas z).aestronglyMeasurable)
      rw [hmap] at h1
      exact h1.symm
    rw [hmp]
    dsimp only [f]
    rw [integral_sub (hf_int_μ z) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hvar_le : ∀ z : D, ∑ i : Fin m, ∫ ω, (f z (ω i)) ^ 2 ∂μPi ≤ (m : ℝ) * k := fun z ↦ by
    have hterm : ∀ i : Fin m, ∫ ω, (f z (ω i)) ^ 2 ∂μPi ≤ k := fun i ↦ by
      have hmap : Measure.map (Function.eval i) μPi = μ :=
        (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq
      have hmp : ∫ ω, (f z (ω i)) ^ 2 ∂μPi = ∫ x, (f z x) ^ 2 ∂μ := by
        have h1 := integral_map (μ := μPi) (measurable_pi_apply i).aemeasurable
          (by rw [hmap]; exact ((hf_meas z).pow_const 2).aestronglyMeasurable)
        rw [hmap] at h1
        exact h1.symm
      rw [hmp]
      let b : ℝ := rieszLinearSecondMoment μ X z.val
      have hb_nn : 0 ≤ b := rieszLinearSecondMoment_nonneg μ X z.val
      have hb_le : b ≤ 1 := hT_mom z.val (hD_sub z.property)
      have hpt : ∀ x : Ω, (f z x) ^ 2 ≤ (k - 2 * b) * (∑ j : I, z.val j * X x j) ^ 2 + b ^ 2 := by
        intro x
        have hq := hquad_le z x
        dsimp only [f, b]
        nlinarith [hq.1, hq.2]
      have hint1 : Integrable (fun x ↦ (f z x) ^ 2) μ :=
        Integrable.of_mem_Icc 0 (k ^ 2) ((hf_meas z).pow_const 2).aemeasurable
          (ae_of_all _ fun x ↦ ⟨sq_nonneg _, by
            have := pow_le_pow_left₀ (abs_nonneg _) (hf_bound z x) 2
            rwa [sq_abs] at this⟩)
      have hint2 : Integrable (fun x ↦ (k - 2 * b) * (∑ j : I, z.val j * X x j) ^ 2 + b ^ 2) μ :=
        ((hf_int_μ z).const_mul _).add (integrable_const _)
      calc ∫ x, (f z x) ^ 2 ∂μ
          ≤ ∫ x, ((k - 2 * b) * (∑ j : I, z.val j * X x j) ^ 2 + b ^ 2) ∂μ :=
            integral_mono hint1 hint2 hpt
        _ = (k - 2 * b) * b + b ^ 2 := by
            rw [integral_add ((hf_int_μ z).const_mul _) (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
            rfl
        _ = k * b - b ^ 2 := by ring
        _ ≤ k := by nlinarith [sq_nonneg b]
    calc ∑ i : Fin m, ∫ ω, (f z (ω i)) ^ 2 ∂μPi
        ≤ ∑ _i : Fin m, k := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (m : ℝ) * k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let Zsum : (Fin m → Ω) → ℝ := fun ω ↦ ⨆ z : D, |∑ i : Fin m, f z (ω i)|
  let ZD : (Fin m → Ω) → ℝ := fun ω ↦
    ⨆ z : D, |rieszEmpiricalSecondMoment X ω z.val - rieszLinearSecondMoment μ X z.val|
  have hsum_eq : ∀ ω : Fin m → Ω, ∀ z : D,
      |∑ i : Fin m, f z (ω i)| =
        (m : ℝ) * |rieszEmpiricalSecondMoment X ω z.val - rieszLinearSecondMoment μ X z.val| := by
    intro ω z
    have h1 : ∑ i : Fin m, f z (ω i) =
        (m : ℝ) * (rieszEmpiricalSecondMoment X ω z.val - rieszLinearSecondMoment μ X z.val) := by
      dsimp only [f, rieszEmpiricalSecondMoment]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hm_pos_real.ne', one_mul]
    rw [h1, abs_mul, abs_of_nonneg hm_pos_real.le]
  have hZsum_eq : ∀ ω : Fin m → Ω, Zsum ω = (m : ℝ) * ZD ω := fun ω ↦ by
    dsimp only [Zsum, ZD]
    simp_rw [hsum_eq ω]
    have hbdd_D : BddAbove (Set.range fun z : D ↦
        |rieszEmpiricalSecondMoment X ω z.val - rieszLinearSecondMoment μ X z.val|) :=
      ⟨k, by
        rintro _ ⟨z, rfl⟩
        have h1 : |∑ i : Fin m, f z (ω i)| ≤ (m : ℝ) * k :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ ↦ hf_bound z (ω i)).trans_eq (by simp))
        rw [hsum_eq ω z] at h1
        exact le_of_mul_le_mul_left h1 hm_pos_real⟩
    have hbdd_m : BddAbove (Set.range fun z : D ↦
        (m : ℝ) * |rieszEmpiricalSecondMoment X ω z.val - rieszLinearSecondMoment μ X z.val|) :=
      ⟨(m : ℝ) * k, by
        rintro _ ⟨z, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_ciSup hbdd_D z |>.trans (ciSup_le fun w ↦ by
          have h1 : |∑ i : Fin m, f w (ω i)| ≤ (m : ℝ) * k :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun i _ ↦ hf_bound w (ω i)).trans_eq (by simp))
          rw [hsum_eq ω w] at h1
          exact le_of_mul_le_mul_left h1 hm_pos_real)) hm_pos_real.le⟩
    refine le_antisymm (ciSup_le fun z ↦ mul_le_mul_of_nonneg_left (le_ciSup hbdd_D z)
      hm_pos_real.le) ?_
    rw [← le_div_iff₀' hm_pos_real]
    refine ciSup_le fun z ↦ ?_
    rw [le_div_iff₀' hm_pos_real]
    exact le_ciSup hbdd_m z
  have hEZD_le : ∫ ω, ZD ω ∂μPi ≤ 14 * δ := by
    obtain ⟨g, hg_range⟩ := hD_count.exists_eq_range hD_ne
    let _ := Classical.decEq (I → ℝ)
    let Fn : ℕ → Finset (I → ℝ) := fun n ↦ (Finset.range (n + 1)).image g
    have hFn_ne : ∀ n, (Fn n).Nonempty := fun n ↦
      Finset.Nonempty.image Finset.nonempty_range_add_one g
    have hFn_sub : ∀ n, ∀ z ∈ Fn n, z ∈ D := fun n z hz ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      rw [hg_range]; exact Set.mem_range_self j
    let Zn : ℕ → (Fin m → Ω) → ℝ := fun n ω ↦
      (Fn n).sup' (hFn_ne n) fun z ↦
        |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z|
    have hZn_le : ∀ n, ∫ ω, Zn n ω ∂μPi ≤ 14 * δ := fun n ↦
      finite_expect_discrepancy_le hX_meas hX_le hk (hFn_ne n)
        (fun z hz ↦ hT_l1 z (hD_sub (hFn_sub n z hz)))
        (fun z hz ↦ hT_mom z (hD_sub (hFn_sub n z hz))) hδ_pos hδ_lt hm
    have hZn_meas : ∀ n, AEStronglyMeasurable (Zn n) μPi := fun n ↦ by
      have hm_z : ∀ z : I → ℝ, Measurable (fun ω : Fin m → Ω ↦
          |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z|) := fun z ↦ by
        have hemp : Measurable (fun ω : Fin m → Ω ↦ rieszEmpiricalSecondMoment X ω z) :=
          Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦
            (Finset.measurable_sum _ fun j _ ↦
              (((measurable_pi_apply j).comp hX_meas).comp (measurable_pi_apply i)).const_mul
                (z j)).pow_const 2) _
        exact continuous_abs.measurable.comp (hemp.sub measurable_const)
      have hEq : Zn n = (Fn n).sup' (hFn_ne n) fun z ω ↦
          |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z| := by
        ext ω
        simp [Zn, Finset.sup'_apply]
      rw [hEq]
      exact (Finset.measurable_sup' (hFn_ne n) fun z _ ↦ hm_z z).aestronglyMeasurable
    have hZn_bound : ∀ n, ∀ᵐ ω ∂μPi, ‖Zn n ω‖ ≤ k := fun n ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · refine Finset.sup'_le (hFn_ne n) _ fun z hz ↦ ?_
        have hzD : z ∈ D := hFn_sub n z hz
        have h1 : |∑ i : Fin m, f ⟨z, hzD⟩ (ω i)| ≤ (m : ℝ) * k :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ ↦ hf_bound ⟨z, hzD⟩ (ω i)).trans_eq (by simp))
        rw [hsum_eq ω ⟨z, hzD⟩] at h1
        exact le_of_mul_le_mul_left h1 hm_pos_real
      · obtain ⟨z₀, hz₀⟩ := hFn_ne n
        exact (abs_nonneg _).trans (Finset.le_sup' (f := fun z : I → ℝ ↦
          |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z|) hz₀)
    have hZn_tendsto : ∀ᵐ ω ∂μPi, Tendsto (fun n ↦ Zn n ω) atTop (𝓝 (ZD ω)) :=
      ae_of_all _ fun ω ↦ by
        have hmono : Monotone (fun n ↦ Zn n ω) := fun a b hab ↦
          Finset.sup'_le (hFn_ne a) _ fun z hz ↦
            Finset.le_sup' (f := fun w : I → ℝ ↦
              |rieszEmpiricalSecondMoment X ω w - rieszLinearSecondMoment μ X w|)
              (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hab 1)) hz)
        have hbdd_n : BddAbove (Set.range fun n ↦ Zn n ω) := ⟨k, by
          rintro _ ⟨n, rfl⟩
          refine Finset.sup'_le (hFn_ne n) _ fun z hz ↦ ?_
          have hzD : z ∈ D := hFn_sub n z hz
          have h1 : |∑ i : Fin m, f ⟨z, hzD⟩ (ω i)| ≤ (m : ℝ) * k :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun i _ ↦ hf_bound ⟨z, hzD⟩ (ω i)).trans_eq (by simp))
          rw [hsum_eq ω ⟨z, hzD⟩] at h1
          exact le_of_mul_le_mul_left h1 hm_pos_real⟩
        have hsup_eq : (⨆ n, Zn n ω) = ZD ω := by
          have hbdd_D : BddAbove (Set.range fun z : D ↦
              |rieszEmpiricalSecondMoment X ω z.val - rieszLinearSecondMoment μ X z.val|) :=
            ⟨k, by
              rintro _ ⟨z, rfl⟩
              have h1 : |∑ i : Fin m, f z (ω i)| ≤ (m : ℝ) * k :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  ((Finset.sum_le_sum fun i _ ↦ hf_bound z (ω i)).trans_eq (by simp))
              rw [hsum_eq ω z] at h1
              exact le_of_mul_le_mul_left h1 hm_pos_real⟩
          refine le_antisymm (ciSup_le fun n ↦ Finset.sup'_le (hFn_ne n) _ fun z hz ↦
              le_ciSup hbdd_D ⟨z, hFn_sub n z hz⟩) (ciSup_le fun z ↦ ?_)
          have hz_range : z.val ∈ Set.range g := hg_range ▸ z.property
          obtain ⟨n, hn⟩ := hz_range
          have hmem : z.val ∈ Fn n :=
            Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩
          exact (Finset.le_sup' (f := fun w : I → ℝ ↦
            |rieszEmpiricalSecondMoment X ω w - rieszLinearSecondMoment μ X w|) hmem).trans
            (le_ciSup hbdd_n n)
        rw [← hsup_eq]
        exact tendsto_atTop_ciSup hmono hbdd_n
    have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ k) hZn_meas
      (integrable_const k) hZn_bound hZn_tendsto
    exact le_of_tendsto htend (Eventually.of_forall hZn_le)
  have hEZsum_le : ∫ ω, Zsum ω ∂μPi ≤ 14 * (m : ℝ) * δ := by
    have heq : ∫ ω, Zsum ω ∂μPi = (m : ℝ) * ∫ ω, ZD ω ∂μPi := by
      rw [show Zsum = fun ω ↦ (m : ℝ) * ZD ω from funext hZsum_eq, integral_const_mul]
    rw [heq]
    nlinarith
  have hEZsum_nn : 0 ≤ ∫ ω, Zsum ω ∂μPi :=
    integral_nonneg fun ω ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have h_indep : iIndepFun (fun i (ω : Fin m → Ω) ↦ ω i) μPi :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hbousq := measureReal_iSup_abs_sum_ge_le_bousquet (μ := μPi)
    (X := fun i (ω : Fin m → Ω) ↦ ω i) (fun i ↦ measurable_pi_apply i) h_indep
    hf_meas hk_pos.le hf_bound hf_mean (t := (m : ℝ) * δ) (by positivity)
  dsimp only at hbousq
  let σsq : ℝ := ⨆ z : D, ∑ i : Fin m, ∫ ω, (f z (ω i)) ^ 2 ∂μPi
  have hσsq_nn : 0 ≤ σsq := Real.iSup_nonneg fun z ↦
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hσsq_le : σsq ≤ (m : ℝ) * k := ciSup_le hvar_le
  have hdenom_pos : 0 < 2 * (σsq + 2 * k * ∫ ω, Zsum ω ∂μPi) +
      (2 / 3 : ℝ) * k * ((m : ℝ) * δ) := by positivity
  have hdenom_le : 2 * (σsq + 2 * k * ∫ ω, Zsum ω ∂μPi) + (2 / 3 : ℝ) * k * ((m : ℝ) * δ) ≤
      5 * (m : ℝ) * k := by
    have h1 : 2 * (σsq + 2 * k * ∫ ω, Zsum ω ∂μPi) + (2 / 3 : ℝ) * k * ((m : ℝ) * δ) ≤
        2 * ((m : ℝ) * k + 2 * k * (14 * (m : ℝ) * δ)) + (2 / 3 : ℝ) * k * ((m : ℝ) * δ) := by
      nlinarith
    have h2 : 2 * ((m : ℝ) * k + 2 * k * (14 * (m : ℝ) * δ)) + (2 / 3 : ℝ) * k * ((m : ℝ) * δ) =
        (m : ℝ) * k * (2 + (170 / 3 : ℝ) * δ) := by ring
    have h3 : 2 + (170 / 3 : ℝ) * δ ≤ 5 := by linarith
    have hmk_nn : 0 ≤ (m : ℝ) * k := by positivity
    nlinarith
  have hexp_le : Real.exp (-(((m : ℝ) * δ) ^ 2 /
        (2 * (σsq + 2 * k * ∫ ω, Zsum ω ∂μPi) + (2 / 3 : ℝ) * k * ((m : ℝ) * δ)))) ≤
      Real.exp (-(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : ((m : ℝ) * δ) ^ 2 / (5 * (m : ℝ) * k) ≤
        ((m : ℝ) * δ) ^ 2 /
          (2 * (σsq + 2 * k * ∫ ω, Zsum ω ∂μPi) + (2 / 3 : ℝ) * k * ((m : ℝ) * δ)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos hdenom_le
    have hsimp : ((m : ℝ) * δ) ^ 2 / (5 * (m : ℝ) * k) = (1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k := by
      field_simp [hm_pos_real.ne', hk_pos.ne']
    have hneg : -(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k = -((1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k) := by
      ring
    linarith
  let Good : Set (Fin m → Ω) :=
    {ω | ∀ z ∈ T, |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z| ≤ 15 * δ}
  have hGood_meas : MeasurableSet Good := by
    have hcont_pop := continuous_rieszLinearSecondMoment hX_meas hX_bdd_one
    have heq : Good = ⋂ z ∈ D, {ω : Fin m → Ω |
        |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z| ≤ 15 * δ} := by
      ext ω
      simp only [Good, Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h z hz ↦ h z (hD_sub hz), fun h z hz ↦ ?_⟩
      have hcont : Continuous (fun z' : I → ℝ ↦
          |rieszEmpiricalSecondMoment X ω z' - rieszLinearSecondMoment μ X z'|) :=
        ((continuous_rieszEmpiricalSecondMoment X ω).sub hcont_pop).abs
      exact closure_minimal (fun z' hz' ↦ h z' hz') (isClosed_Iic.preimage hcont) (hT_clos hz)
    rw [heq]
    refine MeasurableSet.biInter hD_count fun z _ ↦ ?_
    have hemp : Measurable (fun ω : Fin m → Ω ↦ rieszEmpiricalSecondMoment X ω z) :=
      Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦
        (Finset.measurable_sum _ fun j _ ↦
          (((measurable_pi_apply j).comp hX_meas).comp (measurable_pi_apply i)).const_mul
            (z j)).pow_const 2) _
    exact measurableSet_Iic.preimage (continuous_abs.measurable.comp (hemp.sub measurable_const))
  have hcompl_sub : Goodᶜ ⊆ {ω | ∫ ω', Zsum ω' ∂μPi + (m : ℝ) * δ ≤ Zsum ω} := by
    intro ω hω
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨z, hzT, hgt⟩ := hω
    have hcont : Continuous (fun z' : I → ℝ ↦
        |rieszEmpiricalSecondMoment X ω z' - rieszLinearSecondMoment μ X z'|) :=
      ((continuous_rieszEmpiricalSecondMoment X ω).sub
        (continuous_rieszLinearSecondMoment hX_meas hX_bdd_one)).abs
    have hnot_le : ¬ ∀ z' ∈ D,
        |rieszEmpiricalSecondMoment X ω z' - rieszLinearSecondMoment μ X z'| ≤ 15 * δ := by
      intro hall
      have hle : |rieszEmpiricalSecondMoment X ω z - rieszLinearSecondMoment μ X z| ≤ 15 * δ :=
        closure_minimal (fun z' hz' ↦ hall z' hz') (isClosed_Iic.preimage hcont) (hT_clos hzT)
      linarith
    push Not at hnot_le
    obtain ⟨z', hz'D, hgt'⟩ := hnot_le
    have hbdd_sum : BddAbove (Set.range fun w : D ↦ |∑ i : Fin m, f w (ω i)|) :=
      ⟨(m : ℝ) * k, by
        rintro _ ⟨w, rfl⟩
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ hf_bound w (ω i)).trans_eq (by simp))⟩
    have hlt_Z : (m : ℝ) * (15 * δ) < Zsum ω := by
      calc (m : ℝ) * (15 * δ)
          < (m : ℝ) * |rieszEmpiricalSecondMoment X ω z' - rieszLinearSecondMoment μ X z'| :=
            mul_lt_mul_of_pos_left hgt' hm_pos_real
        _ = |∑ i : Fin m, f ⟨z', hz'D⟩ (ω i)| := (hsum_eq ω ⟨z', hz'D⟩).symm
        _ ≤ Zsum ω := le_ciSup hbdd_sum ⟨z', hz'D⟩
    change ∫ ω', Zsum ω' ∂μPi + (m : ℝ) * δ ≤ Zsum ω
    linarith
  have hcompl_le : μPi.real Goodᶜ ≤ 2 * Real.exp (-(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k) := by
    calc μPi.real Goodᶜ
        ≤ μPi.real {ω | ∫ ω', Zsum ω' ∂μPi + (m : ℝ) * δ ≤ Zsum ω} :=
          measureReal_mono hcompl_sub
      _ ≤ Real.exp (-(((m : ℝ) * δ) ^ 2 /
            (2 * (σsq + 2 * k * ∫ ω, Zsum ω ∂μPi) + (2 / 3 : ℝ) * k * ((m : ℝ) * δ)))) := hbousq
      _ ≤ Real.exp (-(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k) := hexp_le
      _ ≤ 2 * Real.exp (-(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k) := by
          linarith [Real.exp_pos (-(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k)]
  rw [probReal_compl_eq_one_sub hGood_meas] at hcompl_le
  linarith

/-- **Quadratic empirical-to-population deviation bound for bounded Riesz systems**
(Brugiapaglia, Dirksen, Jung, and Rauhut, *Appl. Comput. Harmon. Anal.* **53** (2021),
231–269, Theorem 2.13): there exist universal positive constants $\kappa, c_0, c_1, c_2 > 0$ such
that for every probability space $(\Omega, \mu)$, every nonempty finite index type $I$,
weights $w_j \ge 1$, measurable vector $X : \Omega \to I \to \mathbb{R}$ with
$|X(\omega)_j| \le w_j$ $\mu$-almost surely, sparsity level $k \ge 1$, nonempty subset
$T \subseteq \mathrm{weightedL1Ball}\,w\,k$, $\delta \in (0, 1 / 2]$ with $\delta < \kappa$, and
sample count $m \ge c_0 \delta^{-2} k \log(e |I|) \log^2(k / \delta) \log^2(1 / \delta)$, the good
uniform deviation event `boundedRieszRIPEvent μ X T m δ c₁` has $\mu^{\otimes m}$-probability at
least $1 - 2 \exp(-c_2 \delta^2 m / k)$. -/
theorem bounded_riesz_system_rip.{u, v} :
    ∃ κ c₀ c₁ c₂ : ℝ, 0 < κ ∧ 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {Ω : Type u} {I : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        [Fintype I] [Nonempty I] {w : I → ℝ}, (∀ j : I, 1 ≤ w j) →
        ∀ {X : Ω → I → ℝ}, Measurable X → (∀ j : I, ∀ᵐ ω ∂μ, |X ω j| ≤ w j) →
        ∀ {k : ℝ}, 1 ≤ k → ∀ {T : Set (I → ℝ)}, T.Nonempty → T ⊆ weightedL1Ball w k →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → δ < κ → ∀ {m : ℕ},
        c₀ * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card I) *
          (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 ≤ m →
        1 - 2 * Real.exp (-c₂ * δ ^ 2 * m / k) ≤
          (Measure.pi (fun _ : Fin m ↦ μ)).real (boundedRieszRIPEvent μ X T m δ c₁) := by
  refine ⟨1 / 24, 25600000000, 15, 1 / 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro Ω I _ μ _ _ _ w hw X hX_meas hX_bdd k hk T hT_ne hT_sub δ hδ_pos _hδ_half hδ_lt m hm
  have hw_pos : ∀ j : I, 0 < w j := fun j ↦ lt_of_lt_of_le zero_lt_one (hw j)
  let X' : Ω → I → ℝ := fun x j ↦ max (-1) (min 1 (X x j / w j))
  have hX'_meas : Measurable X' := measurable_pi_iff.mpr fun j ↦
    measurable_const.max (measurable_const.min
      (((measurable_pi_apply j).comp hX_meas).div_const (w j)))
  have hX'_le : ∀ x j, |X' x j| ≤ 1 := fun x j ↦ by
    dsimp only [X']
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hX'_bdd_one : ∀ j : I, ∀ᵐ x ∂μ, |X' x j| ≤ (1 : ℝ) := fun j ↦ ae_of_all _ fun x ↦ hX'_le x j
  have hX'_ae : ∀ᵐ x ∂μ, ∀ j : I, w j * X' x j = X x j :=
    (ae_all_iff.mpr hX_bdd).mono fun x hx j ↦ by
      have hdiv : |X x j / w j| ≤ 1 := by
        rw [abs_div, abs_of_pos (hw_pos j), div_le_one (hw_pos j)]
        exact hx j
      have hbounds := abs_le.mp hdiv
      dsimp only [X']
      rw [min_eq_right hbounds.2, max_eq_right hbounds.1, mul_div_cancel₀ _ (hw_pos j).ne']
  let scaleW : (I → ℝ) → (I → ℝ) := fun z j ↦ w j * z j
  let T' : Set (I → ℝ) := scaleW '' T
  have hT'_ne : T'.Nonempty := hT_ne.image scaleW
  have hT'_l1 : ∀ z' ∈ T', (∑ j : I, |z' j|) ≤ Real.sqrt k := fun z' hz' ↦ by
    obtain ⟨z, hz, rfl⟩ := hz'
    have hsum : ∑ j : I, |scaleW z j| = ∑ j : I, w j * |z j| :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [scaleW]; rw [abs_mul, abs_of_pos (hw_pos j)]
    rw [hsum]
    exact (hT_sub hz).2
  have hpop_eq : ∀ z : I → ℝ,
      rieszLinearSecondMoment μ X' (scaleW z) = rieszLinearSecondMoment μ X z := fun z ↦
    integral_congr_ae (hX'_ae.mono fun x hx ↦ by
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [scaleW]
      rw [mul_comm (w j) (z j), mul_assoc, hx j])
  have hsup_eq : rieszSupSecondMoment μ X' T' = rieszSupSecondMoment μ X T := by
    have _ : Nonempty T := hT_ne.to_subtype
    have _ : Nonempty T' := hT'_ne.to_subtype
    have hbdd_T : BddAbove (Set.range fun z : T ↦ rieszLinearSecondMoment μ X z.val) :=
      ⟨k, by
        rintro _ ⟨z, rfl⟩
        exact rieszLinearSecondMoment_le_of_mem_weightedL1Ball hX_meas hX_bdd (by linarith)
          (hT_sub z.property)⟩
    have hbdd_T' : BddAbove (Set.range fun z' : T' ↦ rieszLinearSecondMoment μ X' z'.val) :=
      ⟨k, by
        rintro _ ⟨⟨z', hz'⟩, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hz'
        change rieszLinearSecondMoment μ X' (scaleW z) ≤ k
        rw [hpop_eq z]
        exact rieszLinearSecondMoment_le_of_mem_weightedL1Ball hX_meas hX_bdd (by linarith)
          (hT_sub hz)⟩
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun z' ↦ ?_
      obtain ⟨z, hz, hz_eq⟩ := z'.property
      rw [← hz_eq, hpop_eq z]
      exact le_ciSup hbdd_T ⟨z, hz⟩
    · refine ciSup_le fun z ↦ ?_
      rw [← hpop_eq z.val]
      exact le_ciSup hbdd_T' ⟨scaleW z.val, ⟨z.val, z.property, rfl⟩⟩
  let μPi : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m ↦ μ)
  have hπ_ae : ∀ᵐ ω ∂μPi, ∀ i : Fin m, ∀ j : I, w j * X' (ω i) j = X (ω i) j :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin m ↦ μ) i).quasiMeasurePreserving.ae hX'_ae
  have hev_ae : (boundedRieszRIPEvent μ X T m δ 15 : Set (Fin m → Ω)) =ᵐ[μPi]
      boundedRieszRIPEvent μ X' T' m δ 15 := by
    filter_upwards [hπ_ae] with ω hω
    simp only [mem_boundedRieszRIPEvent_iff, hsup_eq]
    have hemp_eq : ∀ z : I → ℝ,
        rieszEmpiricalSecondMoment X' ω (scaleW z) = rieszEmpiricalSecondMoment X ω z := fun z ↦ by
      dsimp only [rieszEmpiricalSecondMoment]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [scaleW]
      rw [mul_comm (w j) (z j), mul_assoc, hω i j]
    constructor
    · rintro h _ ⟨z, hz, rfl⟩
      rw [hemp_eq z, hpop_eq z]
      exact h z hz
    · intro h z hz
      rw [← hemp_eq z, ← hpop_eq z]
      exact h (scaleW z) ⟨z, hz, rfl⟩
  have hprob_eq : μPi.real (boundedRieszRIPEvent μ X T m δ 15) =
      μPi.real (boundedRieszRIPEvent μ X' T' m δ 15) := by
    rw [measureReal_def, measureReal_def, measure_congr hev_ae]
  rw [show (-((1 / 5 : ℝ)) * δ ^ 2 * (m : ℝ) / k) = -(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k by ring]
  rw [hprob_eq]
  have hMT_nn : 0 ≤ rieszSupSecondMoment μ X' T' := by
    rw [hsup_eq]
    exact rieszSupSecondMoment_nonneg hX_meas hX_bdd (by linarith) hT_sub
  have hMT_le : rieszSupSecondMoment μ X' T' ≤ k := by
    rw [hsup_eq]
    exact rieszSupSecondMoment_le hX_meas hX_bdd (by linarith) hT_sub
  let α : ℝ := max 1 (rieszSupSecondMoment μ X' T')
  have hα_ge : 1 ≤ α := le_max_left _ _
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge
  have hα_le_k : α ≤ k := max_le hk hMT_le
  let k' : ℝ := k / α
  have hk'_ge : 1 ≤ k' := (one_le_div hα_pos).mpr hα_le_k
  have hk'_le : k' ≤ k := div_le_self (by linarith) hα_ge
  have hk'_pos : 0 < k' := lt_of_lt_of_le zero_lt_one hk'_ge
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  let sα : ℝ := (Real.sqrt α)⁻¹
  have hsα_pos : 0 < sα := inv_pos.mpr (Real.sqrt_pos.mpr hα_pos)
  let T'' : Set (I → ℝ) := (fun z' j ↦ sα * z' j) '' T'
  have hT''_ne : T''.Nonempty := hT'_ne.image _
  have hT''_l1 : ∀ z'' ∈ T'', (∑ j : I, |z'' j|) ≤ Real.sqrt k' := fun z'' hz'' ↦ by
    obtain ⟨z', hz', rfl⟩ := hz''
    calc ∑ j : I, |sα * z' j|
        = sα * ∑ j : I, |z' j| := by
          simp_rw [abs_mul, abs_of_pos hsα_pos, ← Finset.mul_sum]
      _ ≤ sα * Real.sqrt k := mul_le_mul_of_nonneg_left (hT'_l1 z' hz') hsα_pos.le
      _ = Real.sqrt k' := by
          dsimp only [sα, k']
          rw [Real.sqrt_div hk_pos.le, inv_mul_eq_div]
  have hpop_scale : ∀ z' : I → ℝ,
      rieszLinearSecondMoment μ X' (fun j ↦ sα * z' j) =
        α⁻¹ * rieszLinearSecondMoment μ X' z' := fun z' ↦ by
    dsimp only [rieszLinearSecondMoment]
    have hfun : (fun x ↦ (∑ j : I, sα * z' j * X' x j) ^ 2) =
        fun x ↦ α⁻¹ * (∑ j : I, z' j * X' x j) ^ 2 := by
      ext x
      have hsum : ∑ j : I, sα * z' j * X' x j = sα * ∑ j : I, z' j * X' x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum, mul_pow]
      dsimp only [sα]
      rw [inv_pow, Real.sq_sqrt hα_pos.le]
    rw [hfun, integral_const_mul]
  have hT''_mom : ∀ z'' ∈ T'', rieszLinearSecondMoment μ X' z'' ≤ 1 := fun z'' hz'' ↦ by
    obtain ⟨z', hz', rfl⟩ := hz''
    rw [hpop_scale z']
    have hbdd_T' : BddAbove (Set.range fun w : T' ↦ rieszLinearSecondMoment μ X' w.val) :=
      ⟨k, by
        rintro _ ⟨⟨w, hw'⟩, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hw'
        change rieszLinearSecondMoment μ X' (scaleW z) ≤ k
        rw [hpop_eq z]
        exact rieszLinearSecondMoment_le_of_mem_weightedL1Ball hX_meas hX_bdd (by linarith)
          (hT_sub hz)⟩
    have hz'_le : rieszLinearSecondMoment μ X' z' ≤ α :=
      (le_ciSup hbdd_T' ⟨z', hz'⟩).trans (le_max_right _ _)
    calc α⁻¹ * rieszLinearSecondMoment μ X' z'
        ≤ α⁻¹ * α := mul_le_mul_of_nonneg_left hz'_le (inv_nonneg.mpr hα_pos.le)
      _ = 1 := inv_mul_cancel₀ hα_pos.ne'
  have hm' : 25600000000 * δ⁻¹ ^ 2 * k' * Real.log (Real.exp 1 * Fintype.card I) *
      (Real.log (k' / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 ≤ m := by
    have hlogN_nn : 0 ≤ Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by
      have hcard : (1 : ℝ) ≤ (Fintype.card I : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have hlog_le : Real.log (k' / δ) ≤ Real.log (k / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hk'_le hδ_pos.le)
    have hlog_nn : 0 ≤ Real.log (k' / δ) := Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith))
    have hsq_le : (Real.log (k' / δ)) ^ 2 ≤ (Real.log (k / δ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hprod_le : k' * (Real.log (k' / δ)) ^ 2 ≤ k * (Real.log (k / δ)) ^ 2 :=
      mul_le_mul hk'_le hsq_le (sq_nonneg _) hk_pos.le
    have hrew1 : 25600000000 * δ⁻¹ ^ 2 * k' * Real.log (Real.exp 1 * Fintype.card I) *
        (Real.log (k' / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 =
        (25600000000 * δ⁻¹ ^ 2 * Real.log (Real.exp 1 * Fintype.card I) *
          (Real.log (1 / δ)) ^ 2) * (k' * (Real.log (k' / δ)) ^ 2) := by ring
    have hrew2 : 25600000000 * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card I) *
        (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 =
        (25600000000 * δ⁻¹ ^ 2 * Real.log (Real.exp 1 * Fintype.card I) *
          (Real.log (1 / δ)) ^ 2) * (k * (Real.log (k / δ)) ^ 2) := by ring
    rw [hrew1]
    exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans (hrew2 ▸ hm)
  have hnorm := bounded_riesz_system_rip_normalized hX'_meas hX'_le hk'_ge hT''_ne hT''_l1
    hT''_mom hδ_pos hδ_lt hm'
  have hexp_mono : 1 - 2 * Real.exp (-(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k) ≤
      1 - 2 * Real.exp (-(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k') := by
    have hdiv : (1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k ≤ (1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k' :=
      div_le_div_of_nonneg_left (by positivity) hk'_pos hk'_le
    have hexp : Real.exp (-(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k') ≤
        Real.exp (-(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k) :=
      Real.exp_le_exp.mpr (by
        have h1 : -(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k' = -((1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k') := by
          ring
        have h2 : -(1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k = -((1 / 5 : ℝ) * δ ^ 2 * (m : ℝ) / k) := by
          ring
        linarith)
    linarith
  have hsub_ev : {ω | ∀ z'' ∈ T'',
      |rieszEmpiricalSecondMoment X' ω z'' - rieszLinearSecondMoment μ X' z''| ≤ 15 * δ} ⊆
      boundedRieszRIPEvent μ X' T' m δ 15 := by
    intro ω hω z' hz'
    have hbd := hω (fun j ↦ sα * z' j) ⟨z', hz', rfl⟩
    have hemp_scale : rieszEmpiricalSecondMoment X' ω (fun j ↦ sα * z' j) =
        α⁻¹ * rieszEmpiricalSecondMoment X' ω z' := by
      dsimp only [rieszEmpiricalSecondMoment]
      have hsum : ∑ i : Fin m, (∑ j : I, sα * z' j * X' (ω i) j) ^ 2 =
          α⁻¹ * ∑ i : Fin m, (∑ j : I, z' j * X' (ω i) j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hs : ∑ j : I, sα * z' j * X' (ω i) j = sα * ∑ j : I, z' j * X' (ω i) j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hs, mul_pow]
        dsimp only [sα]
        rw [inv_pow, Real.sq_sqrt hα_pos.le]
      rw [hsum]; ring
    rw [hemp_scale, hpop_scale z', ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hα_pos)] at hbd
    have hscaled : |rieszEmpiricalSecondMoment X' ω z' - rieszLinearSecondMoment μ X' z'| ≤
        15 * δ * α := by
      have h1 := mul_le_mul_of_nonneg_left hbd hα_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul, mul_comm α (15 * δ)] at h1
    have hα_le_sum : α ≤ 1 + rieszSupSecondMoment μ X' T' := max_le (by linarith) (by linarith)
    exact hscaled.trans (mul_le_mul_of_nonneg_left hα_le_sum (by positivity))
  exact hexp_mono.trans (hnorm.trans (measureReal_mono hsub_ev))

/-- Complement tail bound for `bounded_riesz_system_rip`: the failure probability
$\mu^{\otimes m}((\mathrm{boundedRieszRIPEvent}\,\mu\,X\,T\,m\,\delta\,c_1)^c)$
is at most $2 \exp(-c_2 \delta^2 m / k)$. -/
theorem bounded_riesz_system_rip_complement.{u, v} :
    ∃ κ c₀ c₁ c₂ : ℝ, 0 < κ ∧ 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {Ω : Type u} {I : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        [Fintype I] [Nonempty I] {w : I → ℝ}, (∀ j : I, 1 ≤ w j) →
        ∀ {X : Ω → I → ℝ}, Measurable X → (∀ j : I, ∀ᵐ ω ∂μ, |X ω j| ≤ w j) →
        ∀ {k : ℝ}, 1 ≤ k → ∀ {T : Set (I → ℝ)}, T.Nonempty → T ⊆ weightedL1Ball w k →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → δ < κ → ∀ {m : ℕ},
        c₀ * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card I) *
          (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 ≤ m →
        (Measure.pi (fun _ : Fin m ↦ μ)).real (boundedRieszRIPEvent μ X T m δ c₁)ᶜ ≤
          2 * Real.exp (-c₂ * δ ^ 2 * m / k) := by
  obtain ⟨κ, c₀, c₁, c₂, hκ, hc₀, hc₁, hc₂, hrip⟩ := bounded_riesz_system_rip.{u, v}
  refine ⟨κ, c₀, c₁, c₂, hκ, hc₀, hc₁, hc₂, ?_⟩
  intro Ω I _ μ _ _ _ w hw X hX_meas hX_bdd k hk T hT_ne hT_sub δ hδ_pos hδ_half hδ_lt m hm
  have hmeas := measurableSet_boundedRieszRIPEvent hX_meas hX_bdd T m δ c₁
  rw [probReal_compl_eq_one_sub hmeas]
  linarith [hrip hw hX_meas hX_bdd hk hT_ne hT_sub hδ_pos hδ_half hδ_lt hm]

/-- Full-ball specialization of `bounded_riesz_system_rip` on `T = weightedL1Ball w k`. -/
theorem bounded_riesz_system_rip_ball.{u, v} :
    ∃ κ c₀ c₁ c₂ : ℝ, 0 < κ ∧ 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {Ω : Type u} {I : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        [Fintype I] [Nonempty I] {w : I → ℝ}, (∀ j : I, 1 ≤ w j) →
        ∀ {X : Ω → I → ℝ}, Measurable X → (∀ j : I, ∀ᵐ ω ∂μ, |X ω j| ≤ w j) →
        ∀ {k : ℝ}, 1 ≤ k →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → δ < κ → ∀ {m : ℕ},
        c₀ * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card I) *
          (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 ≤ m →
        1 - 2 * Real.exp (-c₂ * δ ^ 2 * m / k) ≤
          (Measure.pi (fun _ : Fin m ↦ μ)).real
            (boundedRieszRIPEvent μ X (weightedL1Ball w k) m δ c₁) := by
  obtain ⟨κ, c₀, c₁, c₂, hκ, hc₀, hc₁, hc₂, hrip⟩ := bounded_riesz_system_rip.{u, v}
  refine ⟨κ, c₀, c₁, c₂, hκ, hc₀, hc₁, hc₂, ?_⟩
  intro Ω I _ μ _ _ _ w hw X hX_meas hX_bdd k hk δ hδ_pos hδ_half hδ_lt m hm
  exact hrip hw hX_meas hX_bdd hk (weightedL1Ball_nonempty w k) Subset.rfl hδ_pos hδ_half hδ_lt hm

/-- Isotropic sparse-vector specialization of `bounded_riesz_system_rip`: when
$\mathbb{E}[\langle X, z \rangle^2] = \|z\|_2^2$ for all $z$, on any nonempty subset $T$ of unit
$\ell^2$-vectors with weighted support $\sum_{j \in \mathrm{supp}(z)} w_j^2 \le k$, the empirical
quadratic form satisfies $1 - 2 c_1 \delta \le \frac{1}{m} \sum_{i=1}^m \langle X(\omega_i), z
\rangle^2$ simultaneously for all $z \in T$ with $\mu^{\otimes m}$-probability at least
$1 - 2 \exp(-c_2 \delta^2 m / k)$. -/
theorem bounded_riesz_system_rip_of_isotropic.{u, v} :
    ∃ κ c₀ c₁ c₂ : ℝ, 0 < κ ∧ 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {Ω : Type u} {I : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        [Fintype I] [Nonempty I] {w : I → ℝ}, (∀ j : I, 1 ≤ w j) →
        ∀ {X : Ω → I → ℝ}, Measurable X → (∀ j : I, ∀ᵐ ω ∂μ, |X ω j| ≤ w j) →
        (∀ z : I → ℝ, rieszLinearSecondMoment μ X z = ∑ j : I, z j ^ 2) →
        ∀ {k : ℝ}, 1 ≤ k → ∀ {T : Set (I → ℝ)}, T.Nonempty →
        T ⊆ {z : I → ℝ | (∑ j : I, z j ^ 2) = 1 ∧
          (∑ j ∈ Finset.univ.filter (fun j : I ↦ z j ≠ 0), w j ^ 2) ≤ k} →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → δ < κ → ∀ {m : ℕ},
        c₀ * δ⁻¹ ^ 2 * k * Real.log (Real.exp 1 * Fintype.card I) *
          (Real.log (k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 ≤ m →
        1 - 2 * Real.exp (-c₂ * δ ^ 2 * m / k) ≤
          (Measure.pi (fun _ : Fin m ↦ μ)).real
            {ω | ∀ z ∈ T, 1 - 2 * c₁ * δ ≤ rieszEmpiricalSecondMoment X ω z} := by
  obtain ⟨κ, c₀, c₁, c₂, hκ, hc₀, hc₁, hc₂, hrip⟩ := bounded_riesz_system_rip.{u, v}
  refine ⟨κ, c₀, c₁, c₂, hκ, hc₀, hc₁, hc₂, ?_⟩
  intro Ω I _ μ _ _ _ w hw X hX_meas hX_bdd hiso k hk T hT_ne hT_sub δ hδ_pos hδ_half hδ_lt m hm
  have hT_ball : T ⊆ weightedL1Ball w k := by
    refine Subset.trans ?_ (sparseSupport_subset_weightedL1Ball w k (by linarith))
    intro z hz
    have hzt := hT_sub hz
    exact ⟨hzt.1.le, hzt.2⟩
  have hprob := hrip hw hX_meas hX_bdd hk hT_ne hT_ball hδ_pos hδ_half hδ_lt hm
  have hsup_le : rieszSupSecondMoment μ X T ≤ 1 := by
    have _ : Nonempty T := hT_ne.to_subtype
    refine ciSup_le fun z ↦ ?_
    rw [hiso z.val]
    exact (hT_sub z.property).1.le
  have hsub_ev : boundedRieszRIPEvent μ X T m δ c₁ ⊆
      {ω | ∀ z ∈ T, 1 - 2 * c₁ * δ ≤ rieszEmpiricalSecondMoment X ω z} := by
    intro ω hω z hz
    have hbd := (abs_le.mp (hω z hz)).1
    have hpop : rieszLinearSecondMoment μ X z = 1 := by
      rw [hiso z]; exact (hT_sub hz).1
    have hdelta_nn : 0 ≤ c₁ * δ := mul_nonneg hc₁.le hδ_pos.le
    rw [hpop] at hbd
    nlinarith
  exact hprob.trans (measureReal_mono hsub_ev)

end MainTheorem

end ProbabilityTheory
