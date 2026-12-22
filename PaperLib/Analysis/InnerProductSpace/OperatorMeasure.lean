module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Positive Operator-Valued Measures on Complex Hilbert Spaces

This module defines positive operator-valued measures (POVMs) on a measurable space `X` acting on
a complex Hilbert space `H`, establishes positivity, self-adjointness, and countability theorems for
non-vanishing POVM elements on separable Hilbert spaces, constructs pushforward POVMs along
measurable maps and canonical POVMs from projection-valued measures and Hilbert bases, and provides
a concrete Borel `ℝ` witness contrasting separable `lp (fun _ : ℕ ↦ ℂ) 2` with non-separable
`lp (fun _ : ℝ ↦ ℂ) 2`.

## Main declarations

* `InnerProductSpace.PositiveOperatorMeasure`: structure of a positive operator-valued measure on
  `X` acting on `H`, assigning bounded operators `toFun S hS : H →L[ℂ] H` to measurable sets and
  Born probability measures `probMeasure ψ hψ` to unit vectors.
* `InnerProductSpace.PositiveOperatorMeasure.ext`,
  `InnerProductSpace.PositiveOperatorMeasure.inner_apply_re_eq`,
  `InnerProductSpace.PositiveOperatorMeasure.inner_apply_re_nonneg`,
  `InnerProductSpace.PositiveOperatorMeasure.inner_apply_re_le_one`,
  `InnerProductSpace.PositiveOperatorMeasure.inner_apply_im_eq_zero`,
  `InnerProductSpace.PositiveOperatorMeasure.exists_nonneg_inner_self`,
  `InnerProductSpace.PositiveOperatorMeasure.isPositive`,
  `InnerProductSpace.PositiveOperatorMeasure.isSelfAdjoint`,
  `InnerProductSpace.PositiveOperatorMeasure.exists_pos_re_inner_of_ne_zero`: extensionality,
  unit-vector Born-probability bounds, positivity, self-adjointness, and strict positivity of
  nonzero POVM effects.
* `InnerProductSpace.PositiveOperatorMeasure.countable_apply_ne_zero_of_pairwiseDisjoint`,
  `InnerProductSpace.PositiveOperatorMeasure.countable_inner_ne_zero_of_pairwiseDisjoint`,
  `InnerProductSpace.PositiveOperatorMeasure.countable_singleton_ne_zero`,
  `InnerProductSpace.PositiveOperatorMeasure.countable_inner_singleton_ne_zero`: countability of
  nonzero POVM effects and diagonal matrix elements on pairwise disjoint measurable families and
  measurable singletons.
* `InnerProductSpace.PositiveOperatorMeasure.map`,
  `InnerProductSpace.PositiveOperatorMeasure.map_apply`,
  `InnerProductSpace.PositiveOperatorMeasure.map_probMeasure`: measurable pushforward of a
  positive operator-valued measure.
* `TauCeti.ProjValMeasure.toPositiveOperatorMeasure`,
  `TauCeti.ProjValMeasure.toPositiveOperatorMeasure_apply`: canonical coercion of a
  projection-valued measure to a positive operator-valued measure.
* `HilbertBasis.projValMeasure`, `HilbertBasis.projValMeasure_proj`,
  `HilbertBasis.positiveOperatorMeasure`, `HilbertBasis.positiveOperatorMeasure_toFun`,
  `HilbertBasis.positiveOperatorMeasure_apply_basis_of_mem`,
  `HilbertBasis.positiveOperatorMeasure_apply_basis_of_notMem`,
  `HilbertBasis.inner_positiveOperatorMeasure_apply_basis_of_mem`: projection-valued and positive
  operator-valued measures associated to a Hilbert basis, with evaluation on basis vectors.
* `InnerProductSpace.PositiveOperatorMeasure.exists_borelReal_witness`: concrete Borel `ℝ` witness
  establishing countable singleton support on separable `lp (fun _ : ℕ ↦ ℂ) 2` together with an
  uncountable family of unit-diagonal singleton effects on `lp (fun _ : ℝ ↦ ℂ) 2`.

## References

* Miguel Gallego, *Hilbert space separability and the Einstein-Podolsky-Rosen state*,
  arXiv:2412.01897 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped ENNReal Function InnerProductSpace

/-! ### Positive Operator-Valued Measures and Positivity -/

namespace InnerProductSpace

/-- A **positive operator-valued measure** (POVM) on a measurable space `X` acting on a complex
Hilbert space `H`, assigning a bounded linear operator `toFun S hS` to each measurable set `S` and
a Born probability measure `probMeasure ψ hψ` to each unit vector `ψ`. -/
structure PositiveOperatorMeasure (X : Type*) [MeasurableSpace X] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The bounded linear operator assigned to each measurable set. -/
  toFun : ∀ S : Set X, MeasurableSet S → (H →L[ℂ] H)
  /-- The Born probability measure on `X` associated to each unit vector `ψ`. -/
  probMeasure : ∀ ψ : H, ‖ψ‖ = 1 → MeasureTheory.ProbabilityMeasure X
  /-- Compatibility between diagonal matrix elements on unit vectors and `probMeasure`. -/
  inner_apply_eq : ∀ (ψ : H) (hψ : ‖ψ‖ = 1) (S : Set X) (hS : MeasurableSet S),
    ⟪ψ, toFun S hS ψ⟫_ℂ = (((probMeasure ψ hψ : MeasureTheory.Measure X) S).toReal : ℂ)

namespace PositiveOperatorMeasure

section Normalize

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def unitNormalize (x : H) : H := (‖x‖⁻¹ : ℂ) • x

private lemma norm_unitNormalize {x : H} (hx : x ≠ 0) : ‖unitNormalize x‖ = 1 := by
  rw [unitNormalize, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

end Normalize

section Basic

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two positive operator-valued measures that agree on all measurable sets are equal. -/
@[ext]
theorem ext {E₁ E₂ : PositiveOperatorMeasure X H}
    (h : ∀ (S : Set X) (hS : MeasurableSet S), E₁.toFun S hS = E₂.toFun S hS) :
    E₁ = E₂ := by
  have hfun : E₁.toFun = E₂.toFun := funext fun S ↦ funext fun hS ↦ h S hS
  have hprob : E₁.probMeasure = E₂.probMeasure := by
    funext ψ hψ
    apply MeasureTheory.ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
    intro S hS
    have h1 := E₁.inner_apply_eq ψ hψ S hS
    have h2 := E₂.inner_apply_eq ψ hψ S hS
    rw [h S hS] at h1
    have hreal : ((E₁.probMeasure ψ hψ : MeasureTheory.Measure X) S).toReal =
        ((E₂.probMeasure ψ hψ : MeasureTheory.Measure X) S).toReal :=
      Complex.ofReal_injective (h1.symm.trans h2)
    exact (ENNReal.toReal_eq_toReal_iff'
      (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)).mp hreal
  cases E₁
  cases E₂
  simp only [mk.injEq]
  exact ⟨hfun, hprob⟩

/-- On a unit vector `ψ`, the real part of `⟪ψ, E.toFun S hS ψ⟫_ℂ` equals the Born probability
assigned to `S` by `E.probMeasure ψ hψ`. -/
@[simp]
theorem inner_apply_re_eq (E : PositiveOperatorMeasure X H)
    (ψ : H) (hψ : ‖ψ‖ = 1) (S : Set X) (hS : MeasurableSet S) :
    Complex.re ⟪ψ, E.toFun S hS ψ⟫_ℂ =
      ((E.probMeasure ψ hψ : MeasureTheory.Measure X) S).toReal := by
  rw [E.inner_apply_eq ψ hψ S hS, Complex.ofReal_re]

/-- On a unit vector `ψ`, the real part of `⟪ψ, E.toFun S hS ψ⟫_ℂ` is nonnegative. -/
theorem inner_apply_re_nonneg (E : PositiveOperatorMeasure X H)
    (ψ : H) (hψ : ‖ψ‖ = 1) (S : Set X) (hS : MeasurableSet S) :
    0 ≤ Complex.re ⟪ψ, E.toFun S hS ψ⟫_ℂ := by
  rw [E.inner_apply_re_eq ψ hψ S hS]
  exact ENNReal.toReal_nonneg

/-- On a unit vector `ψ`, the real part of `⟪ψ, E.toFun S hS ψ⟫_ℂ` is at most `1`. -/
theorem inner_apply_re_le_one (E : PositiveOperatorMeasure X H)
    (ψ : H) (hψ : ‖ψ‖ = 1) (S : Set X) (hS : MeasurableSet S) :
    Complex.re ⟪ψ, E.toFun S hS ψ⟫_ℂ ≤ 1 := by
  rw [E.inner_apply_re_eq ψ hψ S hS]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    simpa [ENNReal.ofReal_one] using
      MeasureTheory.prob_le_one (μ := (E.probMeasure ψ hψ : MeasureTheory.Measure X)) (s := S))

/-- On a unit vector `ψ`, the imaginary part of `⟪ψ, E.toFun S hS ψ⟫_ℂ` vanishes. -/
@[simp]
theorem inner_apply_im_eq_zero (E : PositiveOperatorMeasure X H)
    (ψ : H) (hψ : ‖ψ‖ = 1) (S : Set X) (hS : MeasurableSet S) :
    Complex.im ⟪ψ, E.toFun S hS ψ⟫_ℂ = 0 := by
  rw [E.inner_apply_eq ψ hψ S hS, Complex.ofReal_im]

private lemma inner_self_eq_unitNormalize (E : PositiveOperatorMeasure X H)
    (S : Set X) (hS : MeasurableSet S) {x : H} (hx : x ≠ 0) :
    ⟪x, E.toFun S hS x⟫_ℂ =
      ((‖x‖ ^ 2 *
        ((E.probMeasure (unitNormalize x) (norm_unitNormalize hx) : MeasureTheory.Measure X)
          S).toReal : ℝ) : ℂ) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hxu : x = (‖x‖ : ℂ) • unitNormalize x := by
    rw [unitNormalize, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hn,
      Complex.ofReal_one, one_smul]
  calc ⟪x, E.toFun S hS x⟫_ℂ
      = ⟪(‖x‖ : ℂ) • unitNormalize x, E.toFun S hS ((‖x‖ : ℂ) • unitNormalize x)⟫_ℂ := by
          conv_lhs => rw [hxu]
    _ = starRingEnd ℂ (‖x‖ : ℂ) *
          ((‖x‖ : ℂ) * ⟪unitNormalize x, E.toFun S hS (unitNormalize x)⟫_ℂ) := by
          rw [map_smul, inner_smul_left, inner_smul_right]
    _ = ((‖x‖ ^ 2 *
          ((E.probMeasure (unitNormalize x) (norm_unitNormalize hx) : MeasureTheory.Measure X)
            S).toReal : ℝ) : ℂ) := by
          rw [Complex.conj_ofReal,
            E.inner_apply_eq (unitNormalize x) (norm_unitNormalize hx) S hS]
          push_cast
          ring

/-- For every vector `x : H` and measurable set `S`, the diagonal matrix element
`⟪x, E.toFun S hS x⟫_ℂ` is a nonnegative real number. -/
theorem exists_nonneg_inner_self (E : PositiveOperatorMeasure X H)
    (S : Set X) (hS : MeasurableSet S) (x : H) :
    ∃ r : ℝ, 0 ≤ r ∧ ⟪x, E.toFun S hS x⟫_ℂ = (r : ℂ) := by
  by_cases hx : x = 0
  · refine ⟨0, le_rfl, ?_⟩
    simp [hx]
  · rw [E.inner_self_eq_unitNormalize S hS hx]
    exact ⟨_, mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg, rfl⟩

/-- Every operator `E.toFun S hS` in the range of a positive operator-valued measure is a
positive continuous linear operator. -/
theorem isPositive (E : PositiveOperatorMeasure X H) (S : Set X) (hS : MeasurableSet S) :
    (E.toFun S hS).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  obtain ⟨r, hr0, hr⟩ := E.exists_nonneg_inner_self S hS x
  have hinner : ⟪E.toFun S hS x, x⟫_ℂ = (r : ℂ) := by
    rw [← inner_conj_symm, hr, Complex.conj_ofReal]
  rw [hinner, RCLike.re_eq_complex_re, Complex.ofReal_re]
  exact ⟨rfl, hr0⟩

/-- Every operator `E.toFun S hS` in the range of a positive operator-valued measure is
self-adjoint. -/
theorem isSelfAdjoint (E : PositiveOperatorMeasure X H) (S : Set X) (hS : MeasurableSet S) :
    IsSelfAdjoint (E.toFun S hS) :=
  (E.isPositive S hS).isSelfAdjoint

/-- If `E.toFun S hS ≠ 0`, then there exists a vector `x : H` with strictly positive diagonal
matrix element `0 < Complex.re ⟪x, E.toFun S hS x⟫_ℂ`. -/
theorem exists_pos_re_inner_of_ne_zero (E : PositiveOperatorMeasure X H)
    (S : Set X) (hS : MeasurableSet S) (hne : E.toFun S hS ≠ 0) :
    ∃ x : H, 0 < Complex.re ⟪x, E.toFun S hS x⟫_ℂ := by
  by_contra! hle
  apply hne
  apply ContinuousLinearMap.eq_of_diagonal
  intro x
  obtain ⟨r, hr0, hr⟩ := E.exists_nonneg_inner_self S hS x
  have hrx : Complex.re ⟪x, E.toFun S hS x⟫_ℂ = r := by rw [hr, Complex.ofReal_re]
  have hr_zero : r = 0 := le_antisymm (hrx ▸ hle x) hr0
  simp [hr, hr_zero]

end Basic

end PositiveOperatorMeasure

end InnerProductSpace

/-! ### Countability of Non-Vanishing Effects -/

namespace InnerProductSpace.PositiveOperatorMeasure

section Countable

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma countable_singleton_pos (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) :
    {x : X | 0 < μ {x}}.Countable :=
  MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion hsingleton
    fun _ _ hxy ↦ Set.disjoint_singleton.mpr hxy

private lemma pos_probMeasure_of_inner_ne_zero (E : PositiveOperatorMeasure X H)
    {S : Set X} (hS : MeasurableSet S) {ψ : H} (hψ : ψ ≠ 0)
    (hne : ⟪ψ, E.toFun S hS ψ⟫_ℂ ≠ 0) :
    0 < (E.probMeasure (unitNormalize ψ) (norm_unitNormalize hψ) :
      MeasureTheory.Measure X) S := by
  rw [E.inner_self_eq_unitNormalize S hS hψ] at hne
  by_contra hle
  rw [not_lt, nonpos_iff_eq_zero] at hle
  apply hne
  simp [hle]

/-- For any fixed vector `ψ : H` and pairwise disjoint measurable family `f : ι → Set X`, at most
countably many indices `i` have nonzero diagonal matrix element `⟪ψ, E.toFun (f i) _ ψ⟫_ℂ`. -/
theorem countable_inner_ne_zero_of_pairwiseDisjoint (E : PositiveOperatorMeasure X H)
    {ι : Type*} (f : ι → Set X) (hf_meas : ∀ i, MeasurableSet (f i))
    (hf_disj : Pairwise (Disjoint on f)) (ψ : H) :
    {i : ι | ⟪ψ, E.toFun (f i) (hf_meas i) ψ⟫_ℂ ≠ 0}.Countable := by
  by_cases hψ : ψ = 0
  · simp [hψ]
  · let μ : MeasureTheory.Measure X :=
      (E.probMeasure (unitNormalize ψ) (norm_unitNormalize hψ) : MeasureTheory.Measure X)
    have hcnt : {i : ι | 0 < μ (f i)}.Countable :=
      MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion hf_meas hf_disj
    exact hcnt.mono fun i hi ↦ E.pos_probMeasure_of_inner_ne_zero (hf_meas i) hψ hi

/-- When `H` is separable, for any pairwise disjoint measurable family `f : ι → Set X`, at most
countably many indices `i` have nonzero operator `E.toFun (f i) (hf_meas i) ≠ 0`. -/
theorem countable_apply_ne_zero_of_pairwiseDisjoint (E : PositiveOperatorMeasure X H)
    [TopologicalSpace.SeparableSpace H] {ι : Type*} (f : ι → Set X)
    (hf_meas : ∀ i, MeasurableSet (f i)) (hf_disj : Pairwise (Disjoint on f)) :
    {i : ι | E.toFun (f i) (hf_meas i) ≠ 0}.Countable := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hsub : {i : ι | E.toFun (f i) (hf_meas i) ≠ 0} ⊆
      ⋃ d ∈ D, {i : ι | ⟪d, E.toFun (f i) (hf_meas i) d⟫_ℂ ≠ 0} := by
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    obtain ⟨x, hx⟩ := E.exists_pos_re_inner_of_ne_zero (f i) (hf_meas i) hi
    have hcont : Continuous fun y : H ↦ Complex.re ⟪y, E.toFun (f i) (hf_meas i) y⟫_ℂ :=
      Complex.continuous_re.comp (continuous_id.inner (E.toFun (f i) (hf_meas i)).continuous)
    have hopen : IsOpen {y : H | 0 < Complex.re ⟪y, E.toFun (f i) (hf_meas i) y⟫_ℂ} :=
      isOpen_lt continuous_const hcont
    obtain ⟨d, hd_open, hd_mem⟩ := hD_dense.inter_open_nonempty _ hopen ⟨x, hx⟩
    simp only [Set.mem_ofPred_eq] at hd_open
    refine Set.mem_iUnion₂.mpr ⟨d, hd_mem, ?_⟩
    simp only [Set.mem_ofPred_eq]
    intro hzero
    rw [hzero, Complex.zero_re] at hd_open
    exact lt_irrefl 0 hd_open
  exact Set.Countable.mono hsub (hD_cnt.biUnion fun d _ ↦
    E.countable_inner_ne_zero_of_pairwiseDisjoint f hf_meas hf_disj d)

/-- When `H` is separable and singletons in `X` are measurable, at most countably many points
`x : X` satisfy `E.toFun {x} (hsingleton x) ≠ 0`. -/
theorem countable_singleton_ne_zero (E : PositiveOperatorMeasure X H)
    [TopologicalSpace.SeparableSpace H]
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) :
    {x : X | E.toFun {x} (hsingleton x) ≠ 0}.Countable :=
  E.countable_apply_ne_zero_of_pairwiseDisjoint (fun x ↦ {x}) hsingleton
    fun _ _ hxy ↦ Set.disjoint_singleton.mpr hxy

/-- For any fixed vector `ψ : H` on a space with measurable singletons, at most countably many
points `x : X` satisfy `⟪ψ, E.toFun {x} (hsingleton x) ψ⟫_ℂ ≠ 0`. -/
theorem countable_inner_singleton_ne_zero (E : PositiveOperatorMeasure X H)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) (ψ : H) :
    {x : X | ⟪ψ, E.toFun {x} (hsingleton x) ψ⟫_ℂ ≠ 0}.Countable := by
  by_cases hψ : ψ = 0
  · simp [hψ]
  · let μ : MeasureTheory.Measure X :=
      (E.probMeasure (unitNormalize ψ) (norm_unitNormalize hψ) : MeasureTheory.Measure X)
    have hcnt : {x : X | 0 < μ {x}}.Countable :=
      countable_singleton_pos μ hsingleton
    exact hcnt.mono fun x hx ↦ E.pos_probMeasure_of_inner_ne_zero (hsingleton x) hψ hx

end Countable

/-! ### Pushforward Along Measurable Maps -/

section Map

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pushforward of a positive operator-valued measure along a measurable map `f : Y → X`. -/
noncomputable def map (E : PositiveOperatorMeasure Y H) (f : Y → X) (hf : Measurable f) :
    PositiveOperatorMeasure X H where
  toFun S hS := E.toFun (f ⁻¹' S) (hf hS)
  probMeasure ψ hψ := (E.probMeasure ψ hψ).map f
  inner_apply_eq ψ hψ S hS := by
    rw [(E.probMeasure ψ hψ).map_apply' hf.aemeasurable hS,
      E.inner_apply_eq ψ hψ (f ⁻¹' S) (hf hS)]

/-- Evaluating a pushforward positive operator-valued measure on a measurable set `S` evaluates
the original positive operator-valued measure on `f ⁻¹' S`. -/
@[simp]
theorem map_apply (E : PositiveOperatorMeasure Y H) (f : Y → X) (hf : Measurable f)
    (S : Set X) (hS : MeasurableSet S) :
    (E.map f hf).toFun S hS = E.toFun (f ⁻¹' S) (hf hS) := by
  rw [map]

/-- The Born probability measure of a pushforward positive operator-valued measure on a unit
vector `ψ` equals the pushforward of `E.probMeasure ψ hψ` along `f`. -/
@[simp]
theorem map_probMeasure (E : PositiveOperatorMeasure Y H) (f : Y → X) (hf : Measurable f)
    (ψ : H) (hψ : ‖ψ‖ = 1) :
    (E.map f hf).probMeasure ψ hψ = (E.probMeasure ψ hψ).map f := by
  rw [map]

end Map

end InnerProductSpace.PositiveOperatorMeasure

/-! ### Projection-Valued Measures and Hilbert Bases -/

namespace TauCeti.ProjValMeasure

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every projection-valued measure defines a positive operator-valued measure with the same
operators and diagonal Born probability measures. -/
noncomputable def toPositiveOperatorMeasure (P : TauCeti.ProjValMeasure X H) :
    InnerProductSpace.PositiveOperatorMeasure X H where
  toFun S hS := P.proj S hS
  probMeasure ψ hψ :=
    ⟨P.diag ψ, ⟨by
      have hnn : ‖ψ‖₊ = 1 := NNReal.eq hψ
      rw [P.diag_univ ψ, eNorm_eq_nnNorm, hnn, ENNReal.coe_one, one_pow]⟩⟩
  inner_apply_eq ψ _ S hS := P.inner_proj S hS ψ

/-- Evaluating the positive operator-valued measure associated to a projection-valued measure `P`
on a measurable set `S` returns `P.proj S hS`. -/
@[simp]
theorem toPositiveOperatorMeasure_apply (P : TauCeti.ProjValMeasure X H)
    (S : Set X) (hS : MeasurableSet S) :
    P.toPositiveOperatorMeasure.toFun S hS = P.proj S hS := by
  rw [toPositiveOperatorMeasure]

end TauCeti.ProjValMeasure

namespace HilbertBasis

section ClosedSpan

variable {X : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma closedSpan_starProjection_apply_of_mem (b : _root_.HilbertBasis X ℂ H)
    {S : Set X} {x : X} (hx : x ∈ S) :
    (ClosedSubmodule.mk (Submodule.span ℂ (b '' S)).topologicalClosure
      (Submodule.isClosed_topologicalClosure _) : Submodule ℂ H).starProjection (b x) = b x := by
  refine Submodule.starProjection_eq_self_iff.mpr ?_
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_image_of_mem b hx))

private lemma closedSpan_starProjection_apply_of_notMem (b : _root_.HilbertBasis X ℂ H)
    {S : Set X} {x : X} (hx : x ∉ S) :
    (ClosedSubmodule.mk (Submodule.span ℂ (b '' S)).topologicalClosure
      (Submodule.isClosed_topologicalClosure _) : Submodule ℂ H).starProjection (b x) = 0 := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) ?_
  rw [sub_zero, Submodule.mem_orthogonal]
  intro z hz
  have hle : (Submodule.span ℂ (b '' S)).topologicalClosure ≤ (innerSL ℂ (b x)).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (innerSL ℂ (b x)).isClosed_ker
    rintro _ ⟨y, hy, rfl⟩
    change (innerSL ℂ (b x)) (b y) = 0
    rw [innerSL_apply_apply]
    exact b.orthonormal.inner_eq_zero (fun hxy ↦ hx (hxy ▸ hy))
  exact inner_eq_zero_symm.mpr (hle hz)

end ClosedSpan

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The projection-valued measure on `X` associated to a Hilbert basis `b : HilbertBasis X ℂ H`,
assigning to each measurable set `S` the orthogonal projection onto the closed linear span of
`b '' S`. -/
noncomputable def projValMeasure (b : _root_.HilbertBasis X ℂ H) : TauCeti.ProjValMeasure X H where
  proj S _ :=
    (ClosedSubmodule.mk (Submodule.span ℂ (b '' S)).topologicalClosure
      (Submodule.isClosed_topologicalClosure _) : Submodule ℂ H).starProjection
  diag ψ := MeasureTheory.Measure.sum
    (fun x : X ↦ ENNReal.ofReal (‖⟪b x, ψ⟫_ℂ‖ ^ 2) • MeasureTheory.Measure.dirac x)
  diag_finite ψ := ⟨by
    rw [MeasureTheory.Measure.sum_apply _ MeasurableSet.univ]
    have hparseval : (∑' x : X,
        (ENNReal.ofReal (‖⟪b x, ψ⟫_ℂ‖ ^ 2) • MeasureTheory.Measure.dirac x) Set.univ) =
        ‖ψ‖ₑ ^ 2 := by
      simp_rw [FunLike.coe_smul, Pi.smul_apply, MeasureTheory.measure_univ,
        smul_eq_mul, mul_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      exact b.tsum_eNorm_inner_sq ψ
    rw [hparseval]
    exact ENNReal.pow_lt_top eNorm_lt_top⟩
  inner_proj S hS ψ := by
    classical
    let K : Submodule ℂ H :=
      ClosedSubmodule.mk (Submodule.span ℂ (b '' S)).topologicalClosure
        (Submodule.isClosed_topologicalClosure _)
    let P := K.starProjection
    have hP_self : ⟪ψ, P ψ⟫_ℂ = ((‖P ψ‖ ^ 2 : ℝ) : ℂ) := by
      have horth : ⟪ψ - P ψ, P ψ⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp
          (K.sub_starProjection_mem_orthogonal ψ (P ψ) (K.starProjection_apply_mem ψ))
      have hsplit : ⟪ψ, P ψ⟫_ℂ = ⟪P ψ, P ψ⟫_ℂ + ⟪ψ - P ψ, P ψ⟫_ℂ := by
        rw [← inner_add_left, add_sub_cancel]
      rw [hsplit, horth, add_zero, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have hcoord : ∀ x : X,
        ‖⟪b x, P ψ⟫_ℂ‖ ^ 2 = if x ∈ S then ‖⟪b x, ψ⟫_ℂ‖ ^ 2 else 0 := by
      intro x
      have hsymm : ⟪b x, P ψ⟫_ℂ = ⟪K.starProjection (b x), ψ⟫_ℂ :=
        (K.starProjection_isSymmetric (b x) ψ).symm
      rw [hsymm]
      by_cases hx : x ∈ S
      · have hmem : K.starProjection (b x) = b x := closedSpan_starProjection_apply_of_mem b hx
        rw [hmem]
        split_ifs
        rfl
      · have hnmem : K.starProjection (b x) = 0 := closedSpan_starProjection_apply_of_notMem b hx
        rw [hnmem, inner_zero_left, norm_zero, sq, mul_zero]
        split_ifs
        rfl
    have hnorm_sq : ‖P ψ‖ ^ 2 = ∑' x : X, if x ∈ S then ‖⟪b x, ψ⟫_ℂ‖ ^ 2 else 0 := by
      rw [← b.tsum_norm_inner_sq (P ψ)]
      exact tsum_congr hcoord
    have hs_meas : (MeasureTheory.Measure.sum (fun x : X ↦
        ENNReal.ofReal (‖⟪b x, ψ⟫_ℂ‖ ^ 2) • MeasureTheory.Measure.dirac x)) S =
        ENNReal.ofReal (∑' x : X, if x ∈ S then ‖⟪b x, ψ⟫_ℂ‖ ^ 2 else 0) := by
      rw [MeasureTheory.Measure.sum_apply _ hS]
      have hsumm : Summable (fun x : X ↦ if x ∈ S then ‖⟪b x, ψ⟫_ℂ‖ ^ 2 else 0) := by
        refine (b.summable_norm_inner_sq ψ).of_nonneg_of_le
          (fun x ↦ by split_ifs <;> positivity)
          (fun x ↦ by split_ifs <;> simp)
      rw [ENNReal.ofReal_tsum_of_nonneg (fun x ↦ by split_ifs <;> positivity) hsumm]
      refine tsum_congr fun x ↦ ?_
      rw [FunLike.coe_smul, Pi.smul_apply, MeasureTheory.Measure.dirac_apply' _ hS,
        smul_eq_mul]
      by_cases hx : x ∈ S <;> simp [hx]
    change ⟪ψ, P ψ⟫_ℂ = (((MeasureTheory.Measure.sum (fun x : X ↦
      ENNReal.ofReal (‖⟪b x, ψ⟫_ℂ‖ ^ 2) • MeasureTheory.Measure.dirac x)) S).toReal : ℂ)
    rw [hP_self, hs_meas, ENNReal.toReal_ofReal (tsum_nonneg fun x ↦ by split_ifs <;> positivity),
      hnorm_sq]
  proj_univ := by
    ext v
    simp only [ContinuousLinearMap.id_apply]
    refine Submodule.starProjection_eq_self_iff.mpr ?_
    have htop : (Submodule.span ℂ (b '' Set.univ)).topologicalClosure = ⊤ := by
      rw [Set.image_univ]
      exact b.dense_span
    change v ∈ (Submodule.span ℂ (b '' Set.univ)).topologicalClosure
    rw [htop]
    trivial
  proj_inter S₁ S₂ _ _ := by
    refine HilbertBasis.ext_inner_apply b b fun i j ↦ ?_
    change ⟪b i, (ClosedSubmodule.mk (Submodule.span ℂ (b '' S₁)).topologicalClosure
        (Submodule.isClosed_topologicalClosure _) : Submodule ℂ H).starProjection
        ((ClosedSubmodule.mk (Submodule.span ℂ (b '' S₂)).topologicalClosure
          (Submodule.isClosed_topologicalClosure _) : Submodule ℂ H).starProjection (b j))⟫_ℂ =
      ⟪b i, (ClosedSubmodule.mk (Submodule.span ℂ (b '' (S₁ ∩ S₂))).topologicalClosure
        (Submodule.isClosed_topologicalClosure _) : Submodule ℂ H).starProjection (b j)⟫_ℂ
    by_cases hj₂ : j ∈ S₂ <;> by_cases hj₁ : j ∈ S₁
    · have hj₁₂ : j ∈ S₁ ∩ S₂ := ⟨hj₁, hj₂⟩
      rw [closedSpan_starProjection_apply_of_mem b hj₂,
        closedSpan_starProjection_apply_of_mem b hj₁,
        closedSpan_starProjection_apply_of_mem b hj₁₂]
    · have hj₁₂ : j ∉ S₁ ∩ S₂ := fun h ↦ hj₁ h.1
      rw [closedSpan_starProjection_apply_of_mem b hj₂,
        closedSpan_starProjection_apply_of_notMem b hj₁,
        closedSpan_starProjection_apply_of_notMem b hj₁₂]
    · have hj₁₂ : j ∉ S₁ ∩ S₂ := fun h ↦ hj₂ h.2
      rw [closedSpan_starProjection_apply_of_notMem b hj₂, map_zero,
        closedSpan_starProjection_apply_of_notMem b hj₁₂]
    · have hj₁₂ : j ∉ S₁ ∩ S₂ := fun h ↦ hj₁ h.1
      rw [closedSpan_starProjection_apply_of_notMem b hj₂, map_zero,
        closedSpan_starProjection_apply_of_notMem b hj₁₂]

/-- Applying the projection-valued measure `b.projValMeasure` on a measurable set `S`
returns the orthogonal projection onto the closed span of `b '' S`. -/
@[simp]
theorem projValMeasure_proj (b : _root_.HilbertBasis X ℂ H) (S : Set X) (hS : MeasurableSet S) :
    b.projValMeasure.proj S hS =
      (ClosedSubmodule.mk (Submodule.span ℂ (b '' S)).topologicalClosure
        (Submodule.isClosed_topologicalClosure _) : Submodule ℂ H).starProjection := by
  rw [projValMeasure]

/-- The positive operator-valued measure on `X` associated to a Hilbert basis
`b : HilbertBasis X ℂ H`. -/
noncomputable def positiveOperatorMeasure (b : _root_.HilbertBasis X ℂ H) :
    InnerProductSpace.PositiveOperatorMeasure X H :=
  b.projValMeasure.toPositiveOperatorMeasure

/-- Evaluating `b.positiveOperatorMeasure` on a measurable set `S` returns
`b.projValMeasure.proj S hS`. -/
theorem positiveOperatorMeasure_toFun (b : _root_.HilbertBasis X ℂ H)
    (S : Set X) (hS : MeasurableSet S) :
    b.positiveOperatorMeasure.toFun S hS = b.projValMeasure.proj S hS := by
  rw [positiveOperatorMeasure, TauCeti.ProjValMeasure.toPositiveOperatorMeasure_apply]

/-- Applying `b.positiveOperatorMeasure` on a measurable set `S` to a basis vector `b x` with
`x ∈ S` returns `b x`. -/
@[simp]
theorem positiveOperatorMeasure_apply_basis_of_mem (b : _root_.HilbertBasis X ℂ H)
    {S : Set X} (hS : MeasurableSet S) {x : X} (hx : x ∈ S) :
    (b.positiveOperatorMeasure.toFun S hS) (b x) = b x := by
  rw [b.positiveOperatorMeasure_toFun S hS, b.projValMeasure_proj S hS]
  exact closedSpan_starProjection_apply_of_mem b hx

/-- Applying `b.positiveOperatorMeasure` on a measurable set `S` to a basis vector `b x` with
`x ∉ S` returns `0`. -/
@[simp]
theorem positiveOperatorMeasure_apply_basis_of_notMem (b : _root_.HilbertBasis X ℂ H)
    {S : Set X} (hS : MeasurableSet S) {x : X} (hx : x ∉ S) :
    (b.positiveOperatorMeasure.toFun S hS) (b x) = 0 := by
  rw [b.positiveOperatorMeasure_toFun S hS, b.projValMeasure_proj S hS]
  exact closedSpan_starProjection_apply_of_notMem b hx

/-- For `x ∈ S`, the diagonal matrix element of `b.positiveOperatorMeasure` at `b x` equals
`1`. -/
theorem inner_positiveOperatorMeasure_apply_basis_of_mem (b : _root_.HilbertBasis X ℂ H)
    {S : Set X} (hS : MeasurableSet S) {x : X} (hx : x ∈ S) :
    ⟪b x, (b.positiveOperatorMeasure.toFun S hS) (b x)⟫_ℂ = 1 := by
  rw [b.positiveOperatorMeasure_apply_basis_of_mem hS hx, inner_self_eq_norm_sq_to_K,
    b.orthonormal.norm_eq_one x]
  norm_num

end HilbertBasis

/-! ### Concrete Witness on Borel $\mathbb{R}$ -/

namespace InnerProductSpace.PositiveOperatorMeasure

/-- Concrete Borel `ℝ` witness: every positive operator-valued measure on `ℝ` acting on the
separable Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2` has at most countably many nonzero singleton
effects, whereas on `lp (fun _ : ℝ ↦ ℂ) 2` the canonical Hilbert basis induces a positive
operator-valued measure and unit vectors attaining unit diagonal matrix elements at every
singleton `{x}` simultaneously. -/
theorem exists_borelReal_witness :
    (∀ E : PositiveOperatorMeasure ℝ (lp (fun _ : ℕ ↦ ℂ) 2),
      {x : ℝ | E.toFun {x} (measurableSet_singleton (x := x)) ≠ 0}.Countable) ∧
    ∃ (E : PositiveOperatorMeasure ℝ (lp (fun _ : ℝ ↦ ℂ) 2))
      (ψ : ℝ → lp (fun _ : ℝ ↦ ℂ) 2),
      (∀ x : ℝ, ‖ψ x‖ = 1) ∧
      ∀ x : ℝ, ⟪ψ x, E.toFun {x} (measurableSet_singleton (x := x)) (ψ x)⟫_ℂ = 1 := by
  refine ⟨fun E ↦ ?_, ?_⟩
  · have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
      lp.separableSpace ENNReal.ofNat_ne_top
    exact E.countable_singleton_ne_zero fun x ↦ measurableSet_singleton (x := x)
  · let b : HilbertBasis ℝ ℂ (lp (fun _ : ℝ ↦ ℂ) 2) := default
    refine ⟨b.positiveOperatorMeasure, b, fun x ↦ b.orthonormal.norm_eq_one x, fun x ↦ ?_⟩
    exact b.inner_positiveOperatorMeasure_apply_basis_of_mem
      (measurableSet_singleton (x := x)) (Set.mem_singleton x)

end InnerProductSpace.PositiveOperatorMeasure
