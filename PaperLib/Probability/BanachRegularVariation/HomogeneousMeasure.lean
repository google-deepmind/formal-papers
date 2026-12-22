module

public import PaperLib.Probability.BanachRegularVariation.M0Convergence
public import Mathlib.MeasureTheory.Group.Pointwise
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Pareto
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Homogeneous Measures, Scaled Tail Measures, and $M_0$-Perturbation on Normed Spaces

This module develops homogeneous tail measures, scaled tail measures, and Slutsky-type
$M_0$-perturbation and uniqueness theorems on arbitrary real normed (and Banach) spaces, building
on `PaperLib.Probability.BanachRegularVariation.M0Convergence`:

1. **Measures homogeneous away from zero (`MeasureTheory.IsHomogeneousAwayFromZero`)**:
   scaling $\mu(t A) = t^{-\alpha} \mu(A)$ for $t > 0$ and measurable $A$ with $0 \notin A$,
   algebraic and punctured marginal stability on $E_1 \times E_2$, sphere/frontier nullity, and
   radial power-law scaling $\mu(\{x : r < \|x\|\}) = r^{-\alpha} \mu(\{x : 1 < \|x\|\})$.
2. **Scaled tail measures (`MeasureTheory.scaledTailMeasure`)**:
   $c \cdot (P \circ (b^{-1} X)^{-1})|_{\{0\}^c}$, measurability-guarded evaluation, finiteness
   away from zero, scaling equivariance, and punctured product marginals.
3. **Closed-set upper semicontinuity, uniqueness, and Slutsky $M_0$-perturbation**:
   closed-set upper semicontinuity (`TendstoM0.limsup_measure_le_of_isClosed_of_away`), Borel
   uniqueness (`TendstoM0.unique`), closed-set + radial Portmanteau sufficiency, and stability
   under convergent dilations and weights (`TendstoM0.smul_map_smul_of_tendsto`).
4. **Canonical Pareto tail measure and sharpness witnesses**:
   `ProbabilityTheory.paretoTailMeasure` on $\mathbb{R}$ vs. nonzero Dirac masses.

## References

* Mihyun Kim, Piotr Kokoszka, *Extremal correlation coefficient for functional data*,
  arXiv:2405.17318 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Topology

namespace MeasureTheory

section IsHomogeneousAwayFromZero
/-- A measure `μ` on a real normed space `E` is *homogeneous away from zero* of index `α` if
`μ (t • A) = ENNReal.ofReal (t ^ (-α)) * μ A` for all `t > 0` and measurable `A` with `0 ∉ A`. -/
def IsHomogeneousAwayFromZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ A : Set E, MeasurableSet A → (0 : E) ∉ A →
    μ (t • A) = ENNReal.ofReal (t ^ (-α)) * μ A

/-- Definitional unfolding of `MeasureTheory.IsHomogeneousAwayFromZero`. -/
theorem isHomogeneousAwayFromZero_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ) :
    IsHomogeneousAwayFromZero μ α = (∀ t : ℝ, 0 < t → ∀ A : Set E, MeasurableSet A →
      (0 : E) ∉ A → μ (t • A) = ENNReal.ofReal (t ^ (-α)) * μ A) := by rfl

/-- `simp` / `grind` characterization of `MeasureTheory.IsHomogeneousAwayFromZero`. -/
@[simp, grind =]
theorem isHomogeneousAwayFromZero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {α : ℝ} :
    IsHomogeneousAwayFromZero μ α ↔ ∀ t : ℝ, 0 < t → ∀ A : Set E, MeasurableSet A →
      (0 : E) ∉ A → μ (t • A) = ENNReal.ofReal (t ^ (-α)) * μ A := by rfl

section Basic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
/-- Homogeneity scaling on a measurable set not containing `0`. -/
theorem IsHomogeneousAwayFromZero.measure_smul_set {μ : Measure E} {α : ℝ}
    (hμ : IsHomogeneousAwayFromZero μ α) {t : ℝ} (ht : 0 < t) {A : Set E} (hA : MeasurableSet A)
    (h0 : (0 : E) ∉ A) : μ (t • A) = ENNReal.ofReal (t ^ (-α)) * μ A :=
  (isHomogeneousAwayFromZero_iff.mp hμ) t ht A hA h0

/-- Homogeneity scaling on arbitrary measurable sets when `μ` is finite away from zero. -/
theorem IsHomogeneousAwayFromZero.measure_smul_set_of_isFiniteAwayFromZero
    [MeasurableSingletonClass E] {μ : Measure E} {α : ℝ} (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) {t : ℝ} (ht : 0 < t) {A : Set E}
    (hA : MeasurableSet A) : μ (t • A) = ENNReal.ofReal (t ^ (-α)) * μ A := by
  by_cases h0 : (0 : E) ∈ A
  · have hsub1 : A ⊆ (A \ {0}) ∪ {0} := fun x hx ↦ by
      by_cases hx0 : x = 0; · exact Or.inr (mem_singleton_iff.mpr hx0)
      · exact Or.inl ⟨hx, hx0⟩
    have hμA : μ (A \ {0}) = μ A := le_antisymm (measure_mono Set.sdiff_subset)
      ((measure_mono hsub1).trans
        ((measure_union_le _ _).trans_eq (by rw [hfin.measure_singleton_zero, add_zero])))
    have hsub2 : t • A ⊆ t • (A \ {0}) ∪ {0} := fun _ ⟨x, hxA, hx_eq⟩ ↦ by
      by_cases hx0 : x = 0; · exact Or.inr (by simp [← hx_eq, hx0])
      · exact Or.inl ⟨x, ⟨hxA, hx0⟩, hx_eq⟩
    have hμtA : μ (t • A) = μ (t • (A \ {0})) := le_antisymm
      ((measure_mono hsub2).trans
        ((measure_union_le _ _).trans_eq (by rw [hfin.measure_singleton_zero, add_zero])))
      (measure_mono (smul_set_mono Set.sdiff_subset))
    rw [hμtA, hμ.measure_smul_set ht (hA.diff (measurableSet_singleton 0)) (fun h ↦ h.2 rfl), hμA]
  · exact hμ.measure_smul_set ht hA h0

/-- The zero measure is homogeneous away from zero of any index. -/
theorem IsHomogeneousAwayFromZero.zero (α : ℝ) : IsHomogeneousAwayFromZero (0 : Measure E) α :=
  isHomogeneousAwayFromZero_iff.mpr fun _ _ _ _ _ ↦ by simp

/-- Sums preserve `IsHomogeneousAwayFromZero` of the same index. -/
theorem IsHomogeneousAwayFromZero.add {μ ν : Measure E} {α : ℝ}
    (hμ : IsHomogeneousAwayFromZero μ α) (hν : IsHomogeneousAwayFromZero ν α) :
    IsHomogeneousAwayFromZero (μ + ν) α :=
  isHomogeneousAwayFromZero_iff.mpr fun t ht A hA h0 ↦ by
    simp only [add_apply, hμ.measure_smul_set ht hA h0, hν.measure_smul_set ht hA h0, mul_add]

/-- Scalar multiplication by any `c : ℝ≥0∞` preserves `IsHomogeneousAwayFromZero`. -/
theorem IsHomogeneousAwayFromZero.smul {μ : Measure E} {α : ℝ}
    (hμ : IsHomogeneousAwayFromZero μ α) (c : ℝ≥0∞) : IsHomogeneousAwayFromZero (c • μ) α :=
  isHomogeneousAwayFromZero_iff.mpr fun t ht A hA h0 ↦ by
    simp only [smul_apply, smul_eq_mul, hμ.measure_smul_set ht hA h0, mul_left_comm]
end Basic

section Marginals
private lemma preimage_fst_smul_set {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {t : ℝ} (ht : t ≠ 0) (A : Set E₁) :
    (Prod.fst : E₁ × E₂ → E₁) ⁻¹' (t • A) = t • ((Prod.fst : E₁ × E₂ → E₁) ⁻¹' A) := by
  ext p; constructor
  · rintro ⟨x, hx, htx⟩; refine ⟨(x, t⁻¹ • p.2), hx, ?_⟩; ext <;> simp [htx, ht]
  · rintro ⟨q, hq, rfl⟩; exact ⟨q.1, hq, rfl⟩

private lemma preimage_snd_smul_set {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {t : ℝ} (ht : t ≠ 0) (A : Set E₂) :
    (Prod.snd : E₁ × E₂ → E₂) ⁻¹' (t • A) = t • ((Prod.snd : E₁ × E₂ → E₂) ⁻¹' A) := by
  ext p; constructor
  · rintro ⟨y, hy, hty⟩; refine ⟨(t⁻¹ • p.1, y), hy, ?_⟩; ext <;> simp [hty, ht]
  · rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq, rfl⟩

/-- Punctured first-coordinate marginal pushforward preserves `IsHomogeneousAwayFromZero`. -/
theorem IsHomogeneousAwayFromZero.fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₁]
    [MeasurableConstSMul ℝ E₁] [MeasurableSpace E₂] {μ : Measure (E₁ × E₂)} {α : ℝ}
    (hμ : IsHomogeneousAwayFromZero μ α) :
    IsHomogeneousAwayFromZero ((μ.map Prod.fst).restrict ({0}ᶜ)) α := by
  refine isHomogeneousAwayFromZero_iff.mpr fun t ht A hA h0 ↦ ?_
  have htA : MeasurableSet (t • A) := hA.const_smul_of_ne_zero ht.ne'
  have ht0 : (0 : E₁) ∉ t • A := fun ⟨_, hx, htx⟩ ↦
    h0 (by rwa [(smul_eq_zero.mp htx).resolve_left ht.ne'] at hx)
  rw [Measure.restrict_apply htA, inter_eq_left.mpr (subset_compl_singleton_iff.mpr ht0),
    Measure.map_apply measurable_fst htA, Measure.restrict_apply hA,
    inter_eq_left.mpr (subset_compl_singleton_iff.mpr h0), Measure.map_apply measurable_fst hA,
    preimage_fst_smul_set ht.ne' A]
  exact hμ.measure_smul_set ht (hA.preimage measurable_fst) (fun h ↦ h0 h)

/-- Punctured second-coordinate marginal pushforward preserves `IsHomogeneousAwayFromZero`. -/
theorem IsHomogeneousAwayFromZero.snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₁] [MeasurableSpace E₂]
    [MeasurableConstSMul ℝ E₂] {μ : Measure (E₁ × E₂)} {α : ℝ}
    (hμ : IsHomogeneousAwayFromZero μ α) :
    IsHomogeneousAwayFromZero ((μ.map Prod.snd).restrict ({0}ᶜ)) α := by
  refine isHomogeneousAwayFromZero_iff.mpr fun t ht A hA h0 ↦ ?_
  have htA : MeasurableSet (t • A) := hA.const_smul_of_ne_zero ht.ne'
  have ht0 : (0 : E₂) ∉ t • A := fun ⟨_, hy, hty⟩ ↦
    h0 (by rwa [(smul_eq_zero.mp hty).resolve_left ht.ne'] at hy)
  rw [Measure.restrict_apply htA, inter_eq_left.mpr (subset_compl_singleton_iff.mpr ht0),
    Measure.map_apply measurable_snd htA, Measure.restrict_apply hA,
    inter_eq_left.mpr (subset_compl_singleton_iff.mpr h0), Measure.map_apply measurable_snd hA,
    preimage_snd_smul_set ht.ne' A]
  exact hμ.measure_smul_set ht (hA.preimage measurable_snd) (fun h ↦ h0 h)
end Marginals

section RadialHelpers
private lemma frontier_norm_gt_subset_sphere {E : Type*} [NormedAddCommGroup E] (s : ℝ) :
    frontier {x : E | s < ‖x‖} ⊆ Metric.sphere (0 : E) s := fun x hx ↦ by
  have hcl : closure {x : E | s < ‖x‖} ⊆ {x : E | s ≤ ‖x‖} :=
    closure_minimal (fun y (hy : s < ‖y‖) ↦ (hy.le : s ≤ ‖y‖))
      (isClosed_le continuous_const continuous_norm)
  have hint : interior {x : E | s < ‖x‖} = {x : E | s < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).interior_eq
  rw [mem_sphere_zero_iff_norm]
  exact le_antisymm (not_lt.mp (by simpa [hint] using hx.2)) (hcl hx.1)

private lemma measure_ge_eq_measure_gt_of_sphere_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {s : ℝ} (hs : μ (Metric.sphere (0 : E) s) = 0) :
    μ {x : E | s ≤ ‖x‖} = μ {x : E | s < ‖x‖} := by
  have hsub1 : {x : E | s < ‖x‖} ⊆ {x : E | s ≤ ‖x‖} := fun x (hx : s < ‖x‖) ↦ (hx.le : s ≤ ‖x‖)
  have hsub2 : {x : E | s ≤ ‖x‖} ⊆ {x : E | s < ‖x‖} ∪ Metric.sphere (0 : E) s :=
    fun x (hx : s ≤ ‖x‖) ↦ (eq_or_lt_of_le hx).elim
      (fun heq ↦ Or.inr (mem_sphere_zero_iff_norm.mpr heq.symm)) Or.inl
  exact le_antisymm
    ((measure_mono hsub2).trans ((measure_union_le _ _).trans_eq (by rw [hs, add_zero])))
    (measure_mono hsub1)

private lemma smul_sphere_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t r : ℝ} (ht : 0 < t) : t • Metric.sphere (0 : E) r = Metric.sphere (0 : E) (t * r) := by
  ext x; simp only [mem_smul_set, mem_sphere_zero_iff_norm]; constructor
  · rintro ⟨y, hy, rfl⟩; rw [norm_smul, Real.norm_of_nonneg ht.le, hy]
  · intro hx; refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' x⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), hx, inv_mul_cancel_left₀ ht.ne']

private lemma smul_norm_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t r : ℝ} (ht : 0 < t) : t • {x : E | r < ‖x‖} = {x : E | t * r < ‖x‖} := by
  ext x; simp only [mem_smul_set, mem_ofPred_eq]; constructor
  · rintro ⟨y, hy, rfl⟩; rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_lt_mul_of_pos_left hy ht
  · intro hx; refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' x⟩
    rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), lt_inv_mul_iff₀ ht]
end RadialHelpers

section Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]
/-- Every positive-radius sphere centered at `0` has measure zero under `μ`. -/
theorem IsHomogeneousAwayFromZero.sphere_measure_eq_zero {μ : Measure E} {α : ℝ}
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    {r : ℝ} (hr : 0 < r) : μ (Metric.sphere (0 : E) r) = 0 := by
  by_contra hne
  obtain ⟨s, ⟨hs0, _⟩, hs_zero⟩ := hfin.exists_sphere_measure_eq_zero le_rfl zero_lt_one
  have ht : 0 < s / r := div_pos hs0 hr
  have h0 : (0 : E) ∉ Metric.sphere (0 : E) r := by
    rw [mem_sphere_zero_iff_norm, norm_zero]; exact hr.ne
  have hsc : μ (Metric.sphere (0 : E) s) =
      ENNReal.ofReal ((s / r) ^ (-α)) * μ (Metric.sphere (0 : E) r) := by
    have hsm := hμ.measure_smul_set ht isClosed_sphere.measurableSet h0
    rwa [smul_sphere_zero ht, div_mul_cancel₀ _ hr.ne'] at hsm
  rw [hs_zero, eq_comm, mul_eq_zero] at hsc
  exact hsc.elim ((ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht (-α))).ne') hne

/-- The frontier of `{x : E | r ≤ ‖x‖}` has zero `μ`-measure for `r > 0`. -/
theorem IsHomogeneousAwayFromZero.measure_frontier_ge_eq_zero {μ : Measure E} {α : ℝ}
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    {r : ℝ} (hr : 0 < r) : μ (frontier {x : E | r ≤ ‖x‖}) = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (hμ.sphere_measure_eq_zero hfin hr)
  have hcl : closure {x : E | r ≤ ‖x‖} = {x : E | r ≤ ‖x‖} :=
    (isClosed_le continuous_const continuous_norm).closure_eq
  have hint : {x : E | r < ‖x‖} ⊆ interior {x : E | r ≤ ‖x‖} :=
    interior_maximal (fun x (h : r < ‖x‖) ↦ (h.le : r ≤ ‖x‖))
      (isOpen_lt continuous_const continuous_norm)
  rw [mem_sphere_zero_iff_norm]
  exact le_antisymm (not_lt.mp fun hlt ↦ hx.2 (hint hlt)) (by simpa [hcl] using hx.1)

/-- The frontier of `{x : E | r < ‖x‖}` has zero `μ`-measure for `r > 0`. -/
theorem IsHomogeneousAwayFromZero.measure_frontier_gt_eq_zero {μ : Measure E} {α : ℝ}
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    {r : ℝ} (hr : 0 < r) : μ (frontier {x : E | r < ‖x‖}) = 0 :=
  measure_mono_null (frontier_norm_gt_subset_sphere r) (hμ.sphere_measure_eq_zero hfin hr)

/-- Closed and open radial tail sets have equal measure for every threshold `r : ℝ`. -/
theorem IsHomogeneousAwayFromZero.measure_ge_eq_measure_gt {μ : Measure E} {α : ℝ}
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) (r : ℝ) :
    μ {x : E | r ≤ ‖x‖} = μ {x : E | r < ‖x‖} := by
  have hsub_gt : {x : E | r < ‖x‖} ⊆ {x : E | r ≤ ‖x‖} := fun x (h : r < ‖x‖) ↦ (h.le : r ≤ ‖x‖)
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact le_antisymm (measure_mono fun _ _ ↦ hr.trans_le (norm_nonneg _)) (measure_mono hsub_gt)
  · have hsub : {x : E | (0 : ℝ) ≤ ‖x‖} ⊆ {x : E | (0 : ℝ) < ‖x‖} ∪ {0} := fun x _ ↦ by
      by_cases hx0 : x = 0; · exact Or.inr (mem_singleton_iff.mpr hx0)
      · exact Or.inl (norm_pos_iff.mpr hx0)
    exact le_antisymm ((measure_mono hsub).trans
      ((measure_union_le _ _).trans_eq (by rw [hfin.measure_singleton_zero, add_zero])))
      (measure_mono hsub_gt)
  · exact measure_ge_eq_measure_gt_of_sphere_zero (hμ.sphere_measure_eq_zero hfin hr)

/-- Radial power-law scaling of `{x : E | r < ‖x‖}` for `r > 0`. -/
theorem IsHomogeneousAwayFromZero.measure_gt_eq_rpow_mul {μ : Measure E} {α : ℝ}
    (hμ : IsHomogeneousAwayFromZero μ α) {r : ℝ} (hr : 0 < r) :
    μ {x : E | r < ‖x‖} = ENNReal.ofReal (r ^ (-α)) * μ {x : E | 1 < ‖x‖} := by
  have hm : MeasurableSet {x : E | (1 : ℝ) < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hsc := hμ.measure_smul_set hr hm (by simp)
  rwa [smul_norm_gt hr, mul_one] at hsc

/-- A nonzero measure finite and homogeneous away from zero gives positive mass to `{1 < ‖x‖}`. -/
theorem IsHomogeneousAwayFromZero.measure_gt_one_pos {μ : Measure E} {α : ℝ}
    (hne : μ ≠ 0) (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) :
    0 < μ {x : E | 1 < ‖x‖} := by
  let A : ℕ → Set E := fun m ↦ {x : E | 1 / ((m : ℝ) + 1) < ‖x‖}
  have hunion : (⋃ m : ℕ, A m) = ({0} : Set E)ᶜ := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, A]
    refine ⟨fun ⟨m, hm⟩ hx0 ↦ ?_, fun hx0 ↦ exists_nat_one_div_lt (norm_pos_iff.mpr hx0)⟩
    rw [hx0, norm_zero] at hm; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  have hsub_u : (univ : Set E) ⊆ ({0} : Set E)ᶜ ∪ {0} := fun x _ ↦ by
    by_cases hx0 : x = 0; · exact Or.inr hx0
    · exact Or.inl hx0
  have hcompl_ne : μ ({0} : Set E)ᶜ ≠ 0 := fun hzero ↦ hne <| Measure.measure_univ_eq_zero.mp <|
    le_antisymm ((measure_mono hsub_u).trans
      ((measure_union_le _ _).trans_eq (by rw [hzero, hfin.measure_singleton_zero, add_zero])))
      bot_le
  have hex : ∃ m : ℕ, μ (A m) ≠ 0 := by
    by_contra hall; push Not at hall; exact hcompl_ne (hunion ▸ measure_iUnion_null hall)
  obtain ⟨m, hm⟩ := hex
  rw [show A m = {x : E | 1 / ((m : ℝ) + 1) < ‖x‖} from rfl,
    hμ.measure_gt_eq_rpow_mul (by positivity)] at hm
  exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul hm)
end Radial

section FiniteRadial
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
/-- A measure finite away from zero assigns finite mass to `{x : E | r < ‖x‖}` for `r > 0`. -/
theorem IsFiniteAwayFromZero.measure_gt_lt_top {μ : Measure E}
    (hfin : IsFiniteAwayFromZero μ) {r : ℝ} (hr : 0 < r) : μ {x : E | r < ‖x‖} < ∞ :=
  have hsub : {x : E | r < ‖x‖} ⊆ {x : E | r ≤ ‖x‖} := fun x (hx : r < ‖x‖) ↦ (hx.le : r ≤ ‖x‖)
  (measure_mono hsub).trans_lt (hfin.measure_ge_lt_top hr)

/-- A measure finite away from zero assigns finite mass to `{x : E | 1 < ‖x‖}`. -/
theorem IsFiniteAwayFromZero.measure_gt_one_lt_top {μ : Measure E}
    (hfin : IsFiniteAwayFromZero μ) : μ {x : E | 1 < ‖x‖} < ∞ := hfin.measure_gt_lt_top one_pos
end FiniteRadial
end IsHomogeneousAwayFromZero

section ScaledTailMeasure
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]
/-- The scaled tail measure `c • (P.map (fun ω ↦ b⁻¹ • X ω)).restrict ({0}ᶜ)`. -/
noncomputable def scaledTailMeasure (P : Measure Ω) (X : Ω → E) (c : ℝ≥0∞) (b : ℝ) : Measure E :=
  c • (P.map fun ω ↦ b⁻¹ • X ω).restrict ({0}ᶜ)

/-- Definitional unfolding of `MeasureTheory.scaledTailMeasure`. -/
theorem scaledTailMeasure_def (P : Measure Ω) (X : Ω → E) (c : ℝ≥0∞) (b : ℝ) :
    scaledTailMeasure P X c b = c • (P.map fun ω ↦ b⁻¹ • X ω).restrict ({0}ᶜ) := by rfl

/-- Any scaled tail measure assigns zero mass to `{0}` when singletons are measurable. -/
@[simp, grind =]
theorem scaledTailMeasure_apply_singleton_zero [MeasurableSingletonClass E]
    (P : Measure Ω) (X : Ω → E) (c : ℝ≥0∞) (b : ℝ) : scaledTailMeasure P X c b {0} = 0 := by
  rw [scaledTailMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton 0), inter_compl_self, measure_empty, mul_zero]

/-- Evaluation of `scaledTailMeasure` on a measurable set `A` when `b⁻¹ • X` is a.e. measurable. -/
theorem scaledTailMeasure_apply [MeasurableSingletonClass E] {P : Measure Ω} {X : Ω → E}
    {c : ℝ≥0∞} {b : ℝ} (hX : AEMeasurable (fun ω ↦ b⁻¹ • X ω) P) {A : Set E}
    (hA : MeasurableSet A) :
    scaledTailMeasure P X c b A = c * P ((fun ω ↦ b⁻¹ • X ω) ⁻¹' (A ∩ {0}ᶜ)) := by
  rw [scaledTailMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hA,
    Measure.map_apply_of_aemeasurable hX (hA.inter (measurableSet_singleton 0).compl)]

/-- Evaluation of `scaledTailMeasure` on a measurable set `A` not containing `0`. -/
theorem scaledTailMeasure_apply_of_notMem [MeasurableSingletonClass E] {P : Measure Ω} {X : Ω → E}
    {c : ℝ≥0∞} {b : ℝ} (hX : AEMeasurable (fun ω ↦ b⁻¹ • X ω) P) {A : Set E}
    (hA : MeasurableSet A) (h0 : (0 : E) ∉ A) :
    scaledTailMeasure P X c b A = c * P ((fun ω ↦ b⁻¹ • X ω) ⁻¹' A) := by
  rw [scaledTailMeasure_apply hX hA, inter_eq_left.mpr (subset_compl_singleton_iff.mpr h0)]

/-- For any finite measure `P` and finite weight `c ≠ ∞`, `scaledTailMeasure P X c b` is finite
away from zero. -/
theorem isFiniteAwayFromZero_scaledTailMeasure [OpensMeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → E) {c : ℝ≥0∞} (hc : c ≠ ∞) (b : ℝ) :
    IsFiniteAwayFromZero (scaledTailMeasure P X c b) := by
  refine ⟨scaledTailMeasure_apply_singleton_zero P X c b, fun r _ ↦ ?_⟩
  rw [scaledTailMeasure_def, smul_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top hc.lt_top
    (((Measure.restrict_apply_le _ _).trans (measure_mono (subset_univ _))).trans_lt ?_)
  by_cases hX : AEMeasurable (fun ω ↦ b⁻¹ • X ω) P
  · rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, preimage_univ]
    exact measure_lt_top P univ
  · by_cases hP0 : P = 0; · simp [hP0]
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hX hP0]; exact measure_lt_top _ univ

/-- Scaling `b` by `a ≠ 0` in `scaledTailMeasure` agrees with pushing forward by `(a⁻¹ • ·)`. -/
theorem scaledTailMeasure_eq_map_smul [MeasurableSingletonClass E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} {X : Ω → E} (c : ℝ≥0∞) {a : ℝ} (ha : a ≠ 0) {b : ℝ}
    (hX : AEMeasurable (fun ω ↦ b⁻¹ • X ω) P) :
    scaledTailMeasure P X c (a * b) = (scaledTailMeasure P X c b).map (fun x : E ↦ a⁻¹ • x) := by
  have hm_inv : Measurable (fun x : E ↦ a⁻¹ • x) := measurable_const_smul a⁻¹
  have hcomp : (fun ω ↦ (a * b)⁻¹ • X ω) = (fun x : E ↦ a⁻¹ • x) ∘ (fun ω ↦ b⁻¹ • X ω) := by
    ext ω; simp [smul_smul, mul_comm]
  have hpre : (fun x : E ↦ a⁻¹ • x) ⁻¹' ({0} : Set E)ᶜ = ({0} : Set E)ᶜ := by
    ext x; simp [inv_ne_zero ha]
  rw [scaledTailMeasure_def, scaledTailMeasure_def, Measure.map_smul c hm_inv.aemeasurable, hcomp]
  congr 1; ext A hA
  have hA_compl : MeasurableSet (A ∩ ({0} : Set E)ᶜ) := hA.inter (measurableSet_singleton 0).compl
  have hpre_inter : (fun x : E ↦ a⁻¹ • x) ⁻¹' A ∩ ({0} : Set E)ᶜ =
      (fun x : E ↦ a⁻¹ • x) ⁻¹' (A ∩ ({0} : Set E)ᶜ) := by rw [preimage_inter, hpre]
  rw [Measure.map_apply hm_inv hA, Measure.restrict_apply hA,
    Measure.restrict_apply (hm_inv hA), hpre_inter,
    Measure.map_apply_of_aemeasurable (hm_inv.comp_aemeasurable hX) hA_compl,
    Measure.map_apply_of_aemeasurable hX (hm_inv hA_compl), preimage_comp]
end ScaledTailMeasure

section ScaledTailMeasureMarginals
variable {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂]
/-- Punctured first-coordinate marginal pushforward of a scaled tail measure on `E₁ × E₂`. -/
theorem scaledTailMeasure_prod_map_fst_restrict [MeasurableSingletonClass E₁]
    [MeasurableConstSMul ℝ E₁] [MeasurableConstSMul ℝ E₂] {P : Measure Ω} {X : Ω → E₁}
    {Y : Ω → E₂} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (c : ℝ≥0∞) (b : ℝ) :
    ((scaledTailMeasure P (fun ω ↦ (X ω, Y ω)) c b).map Prod.fst).restrict ({0}ᶜ) =
      scaledTailMeasure P X c b := by
  have hXY : AEMeasurable (fun ω ↦ b⁻¹ • (X ω, Y ω)) P :=
    (hX.const_smul b⁻¹).prodMk (hY.const_smul b⁻¹)
  have hXb : AEMeasurable (fun ω ↦ b⁻¹ • X ω) P := hX.const_smul b⁻¹
  rw [scaledTailMeasure_def, scaledTailMeasure_def,
    Measure.map_smul c measurable_fst.aemeasurable, Measure.restrict_smul]
  congr 1; ext A hA
  have hA0 : MeasurableSet (A ∩ ({0} : Set E₁)ᶜ) := hA.inter (measurableSet_singleton 0).compl
  have hsub : (Prod.fst : E₁ × E₂ → E₁) ⁻¹' (A ∩ {0}ᶜ) ⊆ ({0} : Set (E₁ × E₂))ᶜ :=
    fun _ ⟨_, hp0⟩ hp_eq ↦ hp0 (congrArg Prod.fst hp_eq)
  rw [Measure.restrict_apply hA, Measure.map_apply measurable_fst hA0,
    Measure.restrict_apply (measurable_fst hA0), inter_eq_left.mpr hsub,
    Measure.map_apply_of_aemeasurable hXY (measurable_fst hA0),
    Measure.restrict_apply hA, Measure.map_apply_of_aemeasurable hXb hA0]; rfl

/-- Punctured second-coordinate marginal pushforward of a scaled tail measure on `E₁ × E₂`. -/
theorem scaledTailMeasure_prod_map_snd_restrict [MeasurableConstSMul ℝ E₁]
    [MeasurableSingletonClass E₂] [MeasurableConstSMul ℝ E₂] {P : Measure Ω} {X : Ω → E₁}
    {Y : Ω → E₂} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (c : ℝ≥0∞) (b : ℝ) :
    ((scaledTailMeasure P (fun ω ↦ (X ω, Y ω)) c b).map Prod.snd).restrict ({0}ᶜ) =
      scaledTailMeasure P Y c b := by
  have hXY : AEMeasurable (fun ω ↦ b⁻¹ • (X ω, Y ω)) P :=
    (hX.const_smul b⁻¹).prodMk (hY.const_smul b⁻¹)
  have hYb : AEMeasurable (fun ω ↦ b⁻¹ • Y ω) P := hY.const_smul b⁻¹
  rw [scaledTailMeasure_def, scaledTailMeasure_def,
    Measure.map_smul c measurable_snd.aemeasurable, Measure.restrict_smul]
  congr 1; ext A hA
  have hA0 : MeasurableSet (A ∩ ({0} : Set E₂)ᶜ) := hA.inter (measurableSet_singleton 0).compl
  have hsub : (Prod.snd : E₁ × E₂ → E₂) ⁻¹' (A ∩ {0}ᶜ) ⊆ ({0} : Set (E₁ × E₂))ᶜ :=
    fun _ ⟨_, hp0⟩ hp_eq ↦ hp0 (congrArg Prod.snd hp_eq)
  rw [Measure.restrict_apply hA, Measure.map_apply measurable_snd hA0,
    Measure.restrict_apply (measurable_snd hA0), inter_eq_left.mpr hsub,
    Measure.map_apply_of_aemeasurable hXY (measurable_snd hA0),
    Measure.restrict_apply hA, Measure.map_apply_of_aemeasurable hYb hA0]; rfl
end ScaledTailMeasureMarginals

section ClosedLimsupUniquenessAndSlutsky
private lemma limsup_le_add_of_eventually_le {ι : Type*} {l : Filter ι} {w u v : ι → ℝ≥0∞}
    {A B : ℝ≥0∞} (hw : ∀ᶠ i in l, w i ≤ u i + v i) (hu : l.limsup u ≤ A) (hv : l.limsup v ≤ B) :
    l.limsup w ≤ A + B := by
  rcases l.eq_or_neBot with rfl | _; · simp
  by_cases htop : A + B = ∞; · simp [htop]
  have hA : A ≠ ∞ := fun h ↦ htop (by simp [h])
  have hB : B ≠ ∞ := fun h ↦ htop (by simp [h])
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
  have hu' := eventually_lt_of_limsup_lt (hu.trans_lt (ENNReal.lt_add_right hA hε2.ne'))
  have hv' := eventually_lt_of_limsup_lt (hv.trans_lt (ENNReal.lt_add_right hB hε2.ne'))
  have hev : ∀ᶠ i in l, w i ≤ A + B + ε := by
    filter_upwards [hw, hu', hv'] with i hwi hui hvi
    calc w i ≤ (A + (ε : ℝ≥0∞) / 2) + (B + (ε : ℝ≥0∞) / 2) := hwi.trans (add_le_add hui.le hvi.le)
      _ = A + B + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ac_rfl
      _ = A + B + ε := by rw [ENNReal.add_halves]
  exact (limsup_le_limsup hev).trans_eq (limsup_const _)

private lemma norm_sub_le_of_mem_cthickening {E : Type*} [NormedAddCommGroup E] {F : Set E}
    {r δ : ℝ} (hδ : 0 ≤ δ) (hFr : ∀ y ∈ F, r ≤ ‖y‖) {x : E} (hx : x ∈ Metric.cthickening δ F) :
    r - δ ≤ ‖x‖ := by
  rcases F.eq_empty_or_nonempty with rfl | _; · simp at hx
  rw [Metric.mem_cthickening_iff] at hx
  have hle_all : ∀ η : ℝ, 0 < η → r - δ - η ≤ ‖x‖ := fun η hη ↦ by
    obtain ⟨y, hyF, hy_edist⟩ := Metric.infEDist_lt_iff.mp <|
      hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith : δ < δ + η))
    rw [edist_dist] at hy_edist
    have hy_dist : dist x y < δ + η := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hy_edist
    have h2 : ‖y‖ ≤ ‖x‖ + dist x y := by
      simpa [dist_eq_norm] using (show ‖y‖ ≤ ‖x‖ + ‖x - y‖ by
        simpa [sub_sub_cancel] using norm_sub_le x (x - y))
    linarith [hFr y hyF]
  by_contra hlt; push Not at hlt; linarith [hle_all ((r - δ - ‖x‖) / 2) (by linarith)]

/-- **Closed-set upper semicontinuity for $M_0$-convergence**: `limsup (μs i F) ≤ μ F` for closed
sets `F` bounded away from `0`. -/
theorem TendstoM0.limsup_measure_le_of_isClosed_of_away {ι E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μs : ι → Measure E} {l : Filter ι}
    {μ : Measure E} (h : TendstoM0 μs l μ) {F : Set E} (hF : IsClosed F)
    (hAway : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ F, r ≤ ‖x‖) : l.limsup (fun i ↦ μs i F) ≤ μ F := by
  rcases l.eq_or_neBot with rfl | _; · simp
  obtain ⟨r, hr, hFr⟩ := hAway
  have _ : SigmaFinite μ := h.1.sigmaFinite
  have hthick_away : ∀ δ : ℝ, 0 < δ → δ ≤ r / 2 →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ Metric.thickening δ F, r₀ ≤ ‖x‖ := fun δ hδ _ ↦
    ⟨r / 2, half_pos hr, fun x hx ↦ by
      linarith [norm_sub_le_of_mem_cthickening hδ.le hFr
        (Metric.thickening_subset_cthickening δ F hx)]⟩
  have htend := tendsto_measure_thickening_of_isClosed
    ⟨r / 2, half_pos hr, h.1.measure_ne_top_of_away (hthick_away (r / 2) (half_pos hr) le_rfl)⟩ hF
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hμF_lt ↦ ?_
  obtain ⟨s, hs_pos, hs_ball⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (tendsto_order.mp htend).2 (μ F + ε)
      (ENNReal.lt_add_right hμF_lt.ne (ENNReal.coe_pos.mpr hε).ne')
  obtain ⟨δ, ⟨hδ0, hδ_lt⟩, hfront⟩ :=
    exists_null_frontier_thickening μ F (lt_min hs_pos (half_pos hr))
  have hδ_dist : dist δ 0 < s := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδ_lt.trans_le (min_le_left _ _)
  have hlim_δ := h.tendsto_measure_of_null_frontier_of_away
    (hthick_away δ hδ0 (hδ_lt.le.trans (min_le_right _ _))) hfront
  calc l.limsup (fun i ↦ μs i F)
      ≤ l.limsup (fun i ↦ μs i (Metric.thickening δ F)) :=
        limsup_le_limsup (Eventually.of_forall fun _ ↦ measure_mono (self_subset_thickening hδ0 F))
    _ = μ (Metric.thickening δ F) := hlim_δ.limsup_eq
    _ ≤ μ F + ε := (hs_ball hδ_dist hδ0).le

/-- Borel measures finite away from zero agreeing on `VanishesNearZero` `E →ᵇ ℝ` integrals are
equal. -/
theorem eq_of_isFiniteAwayFromZero_of_forall_integral_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    (hμ : IsFiniteAwayFromZero μ) (hν : IsFiniteAwayFromZero ν)
    (hint : ∀ f : E →ᵇ ℝ, VanishesNearZero f → ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  have h1 : TendstoM0 (fun _ : ℕ ↦ μ) atTop ν :=
    ⟨hν, Eventually.of_forall fun _ ↦ hμ, fun f hf ↦ by simp [hint f hf]⟩
  have h2 : TendstoM0 (fun _ : ℕ ↦ ν) atTop μ :=
    ⟨hμ, Eventually.of_forall fun _ ↦ hν, fun f hf ↦ by simp [hint f hf]⟩
  have hclosed_eq : ∀ F : Set E, IsClosed F → (∃ r : ℝ, 0 < r ∧ ∀ x ∈ F, r ≤ ‖x‖) →
      μ F = ν F := fun F hF hAway ↦ le_antisymm
    ((limsup_const (f := (atTop : Filter ℕ)) (μ F)).symm.trans_le
      (h1.limsup_measure_le_of_isClosed_of_away hF hAway))
    ((limsup_const (f := (atTop : Filter ℕ)) (ν F)).symm.trans_le
      (h2.limsup_measure_le_of_isClosed_of_away hF hAway))
  let B : ℕ → Set E := fun k ↦ {x : E | 1 / ((k : ℝ) + 1) ≤ ‖x‖}
  have hB_closed : ∀ k, IsClosed (B k) := fun _ ↦ isClosed_le continuous_const continuous_norm
  have hrest : ∀ k : ℕ, μ.restrict (B k) = ν.restrict (B k) := fun k ↦ by
    have hAway_k : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B k, r ≤ ‖x‖ :=
      ⟨1 / ((k : ℝ) + 1), by positivity, fun _ hx ↦ hx⟩
    let _ : IsFiniteMeasure (μ.restrict (B k)) := hμ.isFiniteMeasure_restrict_away hAway_k
    let _ : IsFiniteMeasure (ν.restrict (B k)) := hν.isFiniteMeasure_restrict_away hAway_k
    refine ext_of_generate_finite {F : Set E | IsClosed F}
      (by rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed])
      isPiSystem_isClosed (fun F hF ↦ ?_) ?_
    · rw [Measure.restrict_apply hF.measurableSet, Measure.restrict_apply hF.measurableSet]
      exact hclosed_eq (F ∩ B k) (hF.inter (hB_closed k))
        ⟨1 / ((k : ℝ) + 1), by positivity, fun _ hx ↦ hx.2⟩
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact hclosed_eq (B k) (hB_closed k) hAway_k
  ext A hA
  have hB_mono : Monotone B := fun j k hjk _ (hx : 1 / ((j : ℝ) + 1) ≤ ‖_‖) ↦
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hjk 1)).trans hx
  have hA_decomp : A = (A ∩ {0}) ∪ (⋃ k : ℕ, A ∩ B k) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, B]
    refine ⟨fun hxA ↦ ?_, fun h ↦ h.elim (fun h ↦ h.1) fun ⟨_, hxA, _⟩ ↦ hxA⟩
    by_cases hx0 : x = 0; · exact Or.inl ⟨hxA, hx0⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx0); exact Or.inr ⟨k, hxA, hk.le⟩
  have hdisj : Disjoint (A ∩ {0}) (⋃ k : ℕ, A ∩ B k) := Set.disjoint_left.mpr fun x hx0 hxk ↦ by
    obtain ⟨k, _, hxk'⟩ := mem_iUnion.mp hxk
    change 1 / ((k : ℝ) + 1) ≤ ‖x‖ at hxk'; rw [hx0.2, norm_zero] at hxk'
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hmeas_u : MeasurableSet (⋃ k : ℕ, A ∩ B k) :=
    MeasurableSet.iUnion fun k ↦ hA.inter (hB_closed k).measurableSet
  have hmono_AB : Monotone (fun k ↦ A ∩ B k) :=
    fun _ _ hjk ↦ inter_subset_inter_right A (hB_mono hjk)
  rw [hA_decomp, measure_union hdisj hmeas_u, measure_union hdisj hmeas_u,
    measure_mono_null inter_subset_right hμ.measure_singleton_zero,
    measure_mono_null inter_subset_right hν.measure_singleton_zero,
    zero_add, zero_add, hmono_AB.measure_iUnion, hmono_AB.measure_iUnion]
  exact iSup_congr fun k ↦ by
    simpa only [Measure.restrict_apply hA] using congrArg (fun ρ : Measure E ↦ ρ A) (hrest k)

/-- **Uniqueness of $M_0$-limits** along any `NeBot` filter on a Borel normed group. -/
theorem TendstoM0.unique {ι E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μs : ι → Measure E} {l : Filter ι} [l.NeBot] {μ₁ μ₂ : Measure E}
    (h₁ : TendstoM0 μs l μ₁) (h₂ : TendstoM0 μs l μ₂) : μ₁ = μ₂ :=
  eq_of_isFiniteAwayFromZero_of_forall_integral_eq h₁.1 h₂.1 fun f hf ↦
    tendsto_nhds_unique (h₁.2.2 f hf) (h₂.2.2 f hf)

/-- Congruence of `TendstoM0` under eventual equality of the measure family along `l`. -/
theorem TendstoM0.congr {ι E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μs₁ μs₂ : ι → Measure E} {l : Filter ι} {μ : Measure E}
    (h : TendstoM0 μs₁ l μ) (heq : μs₁ =ᶠ[l] μs₂) : TendstoM0 μs₂ l μ :=
  ⟨h.1, h.2.1.mp (heq.mono fun _ h12 hfin ↦ h12 ▸ hfin),
    fun f hf ↦ (h.2.2 f hf).congr' (heq.mono fun _ h12 ↦ by rw [h12])⟩

/-- **Closed-set + radial Portmanteau criterion for $M_0$-convergence** along a countably
generated filter `l`. -/
theorem tendstoM0_of_limsup_isClosed_of_tendsto_norm_gt {ι E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → Measure E} {μ : Measure E} (hμ : IsFiniteAwayFromZero μ)
    (hμs : ∀ᶠ i in l, IsFiniteAwayFromZero (μs i))
    (hF : ∀ F : Set E, IsClosed F → (∃ r : ℝ, 0 < r ∧ ∀ x ∈ F, r ≤ ‖x‖) →
      l.limsup (fun i ↦ μs i F) ≤ μ F)
    (hB : ∀ s : ℝ, 0 < s → μ (Metric.sphere (0 : E) s) = 0 →
      Tendsto (fun i ↦ μs i {x : E | s < ‖x‖}) l (𝓝 (μ {x : E | s < ‖x‖}))) :
    TendstoM0 μs l μ := by
  refine tendstoM0_of_forall_continuitySet hμ hμs fun A _ hAway hfront ↦ ?_
  rcases l.eq_or_neBot with rfl | _; · exact tendsto_bot
  obtain ⟨r, hr, hAr⟩ := hAway
  have hcl_away : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ closure A, r₀ ≤ ‖x‖ :=
    ⟨r, hr, closure_minimal (t := {x : E | r ≤ ‖x‖}) (fun x hx ↦ hAr x hx)
      (isClosed_le continuous_const continuous_norm)⟩
  have hsub_cl : closure A ⊆ A ∪ frontier A := fun x hx ↦ by
    by_cases hxA : x ∈ A; · exact Or.inl hxA
    · exact Or.inr ⟨hx, fun hi ↦ hxA (interior_subset hi)⟩
  have hμ_cl : μ (closure A) = μ A := le_antisymm
    ((measure_mono hsub_cl).trans ((measure_union_le _ _).trans_eq (by rw [hfront, add_zero])))
    (measure_mono subset_closure)
  have hlimsup : l.limsup (fun i ↦ μs i A) ≤ μ A :=
    (limsup_le_limsup (Eventually.of_forall fun _ ↦ measure_mono subset_closure)).trans
      ((hF (closure A) isClosed_closure hcl_away).trans_eq hμ_cl)
  obtain ⟨s, ⟨hs0, hsr⟩, hs_sph⟩ := hμ.exists_sphere_measure_eq_zero le_rfl hr
  let B : Set E := {x : E | s < ‖x‖}; let K : Set E := {x : E | s ≤ ‖x‖}
  let F₁ : Set E := K \ interior A
  have hF₁_closed : IsClosed F₁ :=
    (isClosed_le continuous_const continuous_norm).sdiff isOpen_interior
  have hF₁_away : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ F₁, r₀ ≤ ‖x‖ := ⟨s, hs0, fun _ hx ↦ hx.1⟩
  have hAB : A ⊆ B := fun x hx ↦ hsr.trans_le (hAr x hx)
  have hBK : B ⊆ K := fun x (hx : s < ‖x‖) ↦ (hx.le : s ≤ ‖x‖)
  have hB_sub : B ⊆ F₁ ∪ A := fun x (hx : s < ‖x‖) ↦ by
    by_cases hxA : x ∈ A; · exact Or.inr hxA
    · exact Or.inl ⟨hx.le, fun hi ↦ hxA (interior_subset hi)⟩
  have hsub_int : A ⊆ interior A ∪ frontier A := fun x hx ↦ by
    by_cases hxi : x ∈ interior A; · exact Or.inl hxi
    · exact Or.inr ⟨subset_closure hx, hxi⟩
  have hμ_int : μ (interior A) = μ A := le_antisymm (measure_mono interior_subset)
    ((measure_mono hsub_int).trans ((measure_union_le _ _).trans_eq (by rw [hfront, add_zero])))
  have hμ_sum : μ F₁ + μ A = μ B := by
    rw [← hμ_int, ← measure_union disjoint_sdiff_self_left isOpen_interior.measurableSet,
      sdiff_union_of_subset (interior_subset.trans (hAB.trans hBK)),
      measure_ge_eq_measure_gt_of_sphere_zero hs_sph]
  have hμB_top : μ B ≠ ∞ := (hμ.measure_gt_lt_top hs0).ne
  have hμF₁_top : μ F₁ ≠ ∞ := (hμ.measure_lt_top_of_away hF₁_away).ne
  have hliminf : μ A ≤ l.liminf (fun i ↦ μs i A) := by
    by_cases hμB0 : μ B = 0; · rw [measure_mono_null hAB hμB0]; exact bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
    have hδ_pos : 0 < δ := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
    have hB_ev := (hB s hs0 hs_sph).eventually
      (Ioi_mem_nhds (ENNReal.sub_lt_self hμB_top hμB0 hδ_pos.ne'))
    have hF₁_ev := eventually_lt_of_limsup_lt
      ((hF F₁ hF₁_closed hF₁_away).trans_lt (ENNReal.lt_add_right hμF₁_top hδ_pos.ne'))
    have hev : ∀ᶠ i in l, μ A - ε ≤ μs i A := by
      filter_upwards [hB_ev, hF₁_ev] with i hBi hF₁i
      have hBi' : μ B ≤ μs i B + δ := tsub_le_iff_right.mp hBi.le
      have hsum_i : μs i B ≤ μs i F₁ + μs i A :=
        (measure_mono hB_sub).trans (measure_union_le _ _)
      have hchain : μ F₁ + μ A ≤ μ F₁ + (μs i A + ε) := by
        calc μ F₁ + μ A = μ B := hμ_sum
          _ ≤ μs i B + δ := hBi'
          _ ≤ μs i F₁ + μs i A + δ := by gcongr
          _ ≤ μ F₁ + δ + μs i A + δ := by gcongr
          _ = μ F₁ + (μs i A + (δ + δ)) := by ac_rfl
          _ = μ F₁ + (μs i A + ε) := by rw [ENNReal.add_halves]
      exact tsub_le_iff_right.mpr ((ENNReal.add_le_add_iff_left hμF₁_top).mp hchain)
    exact tsub_le_iff_right.mp
      ((liminf_const (f := l) (μ A - ε)).symm.trans_le (liminf_le_liminf hev))
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup

/-- Nonzero scalar dilation pushforward preserves `IsFiniteAwayFromZero`. -/
theorem IsFiniteAwayFromZero.map_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableConstSMul ℝ E]
    {μ : Measure E} (hμ : IsFiniteAwayFromZero μ) {a : ℝ} (ha : a ≠ 0) :
    IsFiniteAwayFromZero (μ.map (fun x : E ↦ a • x)) := by
  have hm : Measurable (fun x : E ↦ a • x) := measurable_const_smul a
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [Measure.map_apply hm (measurableSet_singleton 0)]
    have hpre : (fun x : E ↦ a • x) ⁻¹' {0} = {0} := by ext x; simp [ha]
    rw [hpre, hμ.measure_singleton_zero]
  · rw [Measure.map_apply hm (isClosed_le continuous_const continuous_norm).measurableSet]
    have hpre : (fun x : E ↦ a • x) ⁻¹' {x : E | r ≤ ‖x‖} = {x : E | r / |a| ≤ ‖x‖} := by
      ext x; simp [norm_smul, Real.norm_eq_abs, div_le_iff₀' (abs_pos.mpr ha)]
    rw [hpre]; exact hμ.measure_ge_lt_top (div_pos hr (abs_pos.mpr ha))

/-- Fixed nonzero scalar dilation pushforward preserves `TendstoM0`. -/
theorem TendstoM0.map_smul {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableConstSMul ℝ E]
    {μs : ι → Measure E} {l : Filter ι} {μ : Measure E} (h : TendstoM0 μs l μ)
    {a : ℝ} (ha : a ≠ 0) :
    TendstoM0 (fun i ↦ (μs i).map (fun x : E ↦ a • x)) l (μ.map (fun x : E ↦ a • x)) := by
  have hm : Measurable (fun x : E ↦ a • x) := measurable_const_smul a
  refine ⟨h.1.map_smul ha, h.2.1.mono fun _ hi ↦ hi.map_smul ha, fun f ⟨r, hr, hzero⟩ ↦ ?_⟩
  let g : E →ᵇ ℝ := f.compContinuous ⟨fun x : E ↦ a • x, continuous_const_smul a⟩
  have hg_van : VanishesNearZero g := ⟨r / |a|, div_pos hr (abs_pos.mpr ha), fun x hx ↦
    hzero (a • x) <| by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_left hx (abs_pos.mpr ha)).trans_eq
        (mul_div_cancel₀ r (abs_pos.mpr ha).ne')⟩
  have hint (ρ : Measure E) : ∫ x, f x ∂(ρ.map (fun x : E ↦ a • x)) = ∫ x, g x ∂ρ :=
    integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable
  simpa only [hint] using h.2.2 g hg_van

/-- Convergent scalar weight multiplication `ENNReal.ofReal (w i)` preserves `TendstoM0`. -/
theorem TendstoM0.smul_of_tendsto {ι E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μs : ι → Measure E} {l : Filter ι} {μ : Measure E} (h : TendstoM0 μs l μ)
    {w : ι → ℝ} {w₀ : ℝ} (hw : Tendsto w l (𝓝 w₀)) :
    TendstoM0 (fun i ↦ ENNReal.ofReal (w i) • μs i) l (ENNReal.ofReal w₀ • μ) := by
  refine ⟨h.1.smul ENNReal.ofReal_ne_top,
    h.2.1.mono fun _ hi ↦ hi.smul ENNReal.ofReal_ne_top, fun f hf ↦ ?_⟩
  have htoReal (t : ℝ) : (ENNReal.ofReal t).toReal = max t 0 := by
    by_cases ht : 0 ≤ t; · rw [ENNReal.toReal_ofReal ht, max_eq_left ht]
    · rw [ENNReal.ofReal_of_nonpos (not_le.mp ht).le, ENNReal.toReal_zero,
        max_eq_right (not_le.mp ht).le]
  have hw_tend : Tendsto (fun i ↦ (ENNReal.ofReal (w i)).toReal) l
      (𝓝 (ENNReal.ofReal w₀).toReal) := by
    simp_rw [htoReal]; exact (continuous_id.max continuous_const).continuousAt.tendsto.comp hw
  simpa only [integral_smul_measure, smul_eq_mul] using hw_tend.mul (h.2.2 f hf)

private theorem TendstoM0.map_smul_of_tendsto_one {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableConstSMul ℝ E]
    {l : Filter ι} [l.IsCountablyGenerated] {μs : ι → Measure E} {μ : Measure E}
    (h : TendstoM0 μs l μ) {a : ι → ℝ} (ha : Tendsto a l (𝓝 1)) :
    TendstoM0 (fun i ↦ (μs i).map (fun x : E ↦ a i • x)) l μ := by
  let νs : ι → Measure E := fun i ↦ (μs i).map (fun x : E ↦ a i • x)
  have ha_pos : ∀ᶠ i in l, 0 < a i := ha.eventually (Ioi_mem_nhds one_pos)
  have hνs_fin : ∀ᶠ i in l, IsFiniteAwayFromZero (νs i) := by
    filter_upwards [h.2.1, ha_pos] with i hi hai using hi.map_smul hai.ne'
  have hclosed_up : ∀ F : Set E, IsClosed F → (∃ r : ℝ, 0 < r ∧ ∀ x ∈ F, r ≤ ‖x‖) →
      l.limsup (fun i ↦ νs i F) ≤ μ F := fun F hF hAway ↦ by
    rcases l.eq_or_neBot with rfl | _; · simp
    obtain ⟨r, hr, hFr⟩ := hAway
    have hcth_away : ∀ δ : ℝ, 0 < δ → δ ≤ r / 2 →
        ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ Metric.cthickening δ F, r₀ ≤ ‖x‖ := fun δ hδ _ ↦
      ⟨r / 2, half_pos hr, fun x hx ↦ by linarith [norm_sub_le_of_mem_cthickening hδ.le hFr hx]⟩
    have htend_cth := tendsto_measure_cthickening_of_isClosed
      ⟨r / 2, half_pos hr, h.1.measure_ne_top_of_away (hcth_away (r / 2) (half_pos hr) le_rfl)⟩ hF
    let T : ℕ → Set E := fun k ↦ {z : E | (k : ℝ) + r + 1 ≤ ‖z‖}
    have hT_anti : Antitone T := fun j k hjk z (hz : (k : ℝ) + r + 1 ≤ ‖z‖) ↦
      show (j : ℝ) + r + 1 ≤ ‖z‖ by linarith [show (j : ℝ) ≤ k from Nat.cast_le.mpr hjk]
    have hT_empty : (⋂ k : ℕ, T k) = ∅ := by
      ext z; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, T]
      obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖; exact ⟨k, not_le.mpr (by linarith)⟩
    have hT_tend : Tendsto (fun k : ℕ ↦ μ (T k)) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop
        (fun k ↦ (isClosed_le continuous_const continuous_norm).nullMeasurableSet) hT_anti
        ⟨0, h.1.measure_ne_top_of_away ⟨r + 1, by positivity, fun _ hz ↦ by simpa [T] using hz⟩⟩
      rwa [hT_empty, measure_empty] at ht
    refine ENNReal.le_of_forall_pos_le_add fun η hη hμF_lt ↦ ?_
    let η' : ℝ≥0∞ := (η : ℝ≥0∞) / 2
    have hη' : 0 < η' := ENNReal.half_pos (ENNReal.coe_pos.mpr hη).ne'
    obtain ⟨k, hk⟩ := (hT_tend.eventually (Iio_mem_nhds hη')).exists
    let M : ℝ := (k : ℝ) + r + 1; have hM_pos : 0 < M := by positivity
    obtain ⟨s₀, hs₀_pos, hs₀_sub⟩ := Metric.mem_nhds_iff.mp
      (htend_cth (Iio_mem_nhds (ENNReal.lt_add_right hμF_lt.ne hη'.ne')))
    let δ : ℝ := min (s₀ / 2) (r / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hs₀_pos) (by positivity)
    have hδ_le : δ ≤ r / 2 := (min_le_right _ _).trans (by linarith)
    have hμ_cth : μ (Metric.cthickening δ F) ≤ μ F + η' := (hs₀_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hs₀_pos)).le
    have ha_close : ∀ᶠ i in l, |a i - 1| < δ / M :=
      (Metric.tendsto_nhds.mp ha) (δ / M) (div_pos hδ_pos hM_pos)
    have hev_bound : ∀ᶠ i in l, νs i F ≤ μs i (Metric.cthickening δ F) + μs i (T k) := by
      filter_upwards [ha_pos, ha_close] with i _ hdist
      dsimp only [νs]; rw [Measure.map_apply (measurable_const_smul (a i)) hF.measurableSet]
      have hsub : (fun x : E ↦ a i • x) ⁻¹' F ⊆ Metric.cthickening δ F ∪ T k := fun x hxF ↦ by
        by_cases hxM : M ≤ ‖x‖; · exact Or.inr hxM
        · left; rw [Metric.mem_cthickening_iff]
          refine (Metric.infEDist_le_edist_of_mem (show a i • x ∈ F from hxF)).trans ?_
          rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hδ_pos.le, dist_eq_norm,
            show x - a i • x = (1 - a i) • x by rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs, abs_sub_comm]
          exact (mul_le_mul hdist.le (not_le.mp hxM).le (norm_nonneg x)
            (div_pos hδ_pos hM_pos).le).trans_eq (div_mul_cancel₀ δ hM_pos.ne')
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have hlim1 := h.limsup_measure_le_of_isClosed_of_away Metric.isClosed_cthickening
      (hcth_away δ hδ_pos hδ_le)
    have hlim2 := h.limsup_measure_le_of_isClosed_of_away
      (isClosed_le continuous_const continuous_norm) ⟨M, hM_pos, fun _ hz ↦ hz⟩
    calc l.limsup (fun i ↦ νs i F)
        ≤ μ (Metric.cthickening δ F) + μ (T k) :=
          limsup_le_add_of_eventually_le hev_bound hlim1 hlim2
      _ ≤ (μ F + η') + η' := add_le_add hμ_cth hk.le
      _ = μ F + (η' + η') := by ac_rfl
      _ = μ F + η := by rw [ENNReal.add_halves]
  refine tendstoM0_of_limsup_isClosed_of_tendsto_norm_gt h.1 hνs_fin hclosed_up
    fun s hs hs_sph ↦ ?_
  rcases l.eq_or_neBot with rfl | _; · exact tendsto_bot
  have hs_sub : {x : E | s < ‖x‖} ⊆ {x : E | s ≤ ‖x‖} := fun x (hx : s < ‖x‖) ↦ (hx.le : s ≤ ‖x‖)
  have hlimsup : l.limsup (fun i ↦ νs i {x : E | s < ‖x‖}) ≤ μ {x : E | s < ‖x‖} :=
    (limsup_le_limsup (Eventually.of_forall fun _ ↦ measure_mono hs_sub)).trans
      ((hclosed_up {x : E | s ≤ ‖x‖} (isClosed_le continuous_const continuous_norm)
        ⟨s, hs, fun _ hx ↦ hx⟩).trans_eq (measure_ge_eq_measure_gt_of_sphere_zero hs_sph))
  have hν_eq : ∀ᶠ i in l, νs i {x : E | s < ‖x‖} = μs i {x : E | s / a i < ‖x‖} := by
    filter_upwards [ha_pos] with i hai
    dsimp only [νs]; rw [Measure.map_apply (measurable_const_smul (a i))
      (isOpen_lt continuous_const continuous_norm).measurableSet]
    congr 1; ext x; simp [norm_smul, Real.norm_of_nonneg hai.le, div_lt_iff₀' hai]
  have hdiv_tend : Tendsto (fun i ↦ s / a i) l (𝓝 s) := by
    have ht : Tendsto (fun i ↦ s / a i) l (𝓝 (s / 1)) := tendsto_const_nhds.div ha one_ne_zero
    rwa [div_one] at ht
  have hliminf : μ {x : E | s < ‖x‖} ≤ l.liminf (fun i ↦ νs i {x : E | s < ‖x‖}) := by
    let V : ℕ → Set E := fun m ↦ {x : E | s + 1 / ((m : ℝ) + 1) < ‖x‖}
    have hV_mono : Monotone V := fun j k hjk x (hx : s + 1 / ((j : ℝ) + 1) < ‖x‖) ↦ by
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
      exact (show s + 1 / ((k : ℝ) + 1) ≤ s + 1 / ((j : ℝ) + 1) by linarith).trans_lt hx
    have hV_union : (⋃ m : ℕ, V m) = {x : E | s < ‖x‖} := by
      ext x; simp only [mem_iUnion, mem_ofPred_eq, V]
      refine ⟨fun ⟨m, hm⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity],
        fun hsx ↦ let ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hsx); ⟨m, by linarith⟩⟩
    conv_lhs => rw [← hV_union, hV_mono.measure_iUnion]
    refine iSup_le fun m ↦ ?_
    obtain ⟨s₂, ⟨hs₂_gt, hs₂_lt⟩, hs₂_sph⟩ := h.1.exists_sphere_measure_eq_zero hs.le
      (lt_add_of_pos_right s (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity))
    have hs₂_tend := h.tendsto_measure_of_null_frontier_of_away
      ⟨s₂, hs.trans hs₂_gt, fun _ hx ↦ le_of_lt hx⟩
      (measure_mono_null (frontier_norm_gt_subset_sphere s₂) hs₂_sph)
    have hev_ge : ∀ᶠ i in l, μs i {x : E | s₂ < ‖x‖} ≤ νs i {x : E | s < ‖x‖} := by
      filter_upwards [hν_eq, hdiv_tend.eventually (Iio_mem_nhds hs₂_gt)] with i heqi hlti
      rw [heqi]; exact measure_mono fun x (hx : s₂ < ‖x‖) ↦ hlti.trans hx
    calc μ (V m)
        ≤ μ {x : E | s₂ < ‖x‖} := measure_mono fun x (hx : s + 1 / ((m : ℝ) + 1) < ‖x‖) ↦
            hs₂_lt.trans hx
      _ = l.liminf (fun i ↦ μs i {x : E | s₂ < ‖x‖}) := hs₂_tend.liminf_eq.symm
      _ ≤ l.liminf (fun i ↦ νs i {x : E | s < ‖x‖}) := liminf_le_liminf hev_ge
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup

/-- **Slutsky spatial dilation for $M_0$-convergence** under `a i → a₀ ≠ 0`. -/
theorem TendstoM0.map_smul_of_tendsto {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableConstSMul ℝ E]
    {l : Filter ι} [l.IsCountablyGenerated] {μs : ι → Measure E} {μ : Measure E}
    (h : TendstoM0 μs l μ) {a : ι → ℝ} {a₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) (ha₀ : a₀ ≠ 0) :
    TendstoM0 (fun i ↦ (μs i).map (fun x : E ↦ a i • x)) l (μ.map (fun x : E ↦ a₀ • x)) := by
  have hb : Tendsto (fun i ↦ a₀⁻¹ * a i) l (𝓝 1) := by
    simpa [inv_mul_cancel₀ ha₀] using ha.const_mul a₀⁻¹
  refine ((h.map_smul_of_tendsto_one hb).map_smul ha₀).congr (Eventually.of_forall fun i ↦ ?_)
  dsimp only; rw [Measure.map_map (measurable_const_smul a₀) (measurable_const_smul (a₀⁻¹ * a i))]
  congr 1; ext x; simp [smul_smul, mul_inv_cancel_left₀ ha₀]

/-- **Slutsky joint weight and spatial perturbation for $M_0$-convergence**. -/
theorem TendstoM0.smul_map_smul_of_tendsto {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableConstSMul ℝ E]
    {l : Filter ι} [l.IsCountablyGenerated] {μs : ι → Measure E} {μ : Measure E}
    (h : TendstoM0 μs l μ) {w : ι → ℝ} {w₀ : ℝ} (hw : Tendsto w l (𝓝 w₀))
    {a : ι → ℝ} {a₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) (ha₀ : a₀ ≠ 0) :
    TendstoM0 (fun i ↦ ENNReal.ofReal (w i) • (μs i).map (fun x : E ↦ a i • x)) l
      (ENNReal.ofReal w₀ • μ.map (fun x : E ↦ a₀ • x)) :=
  (h.map_smul_of_tendsto ha ha₀).smul_of_tendsto hw
end ClosedLimsupUniquenessAndSlutsky

section NegativeWitness
/-- A Dirac mass at `x₀ ≠ 0` is not homogeneous away from zero of any index `α : ℝ`. -/
theorem not_isHomogeneousAwayFromZero_dirac_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {x₀ : E} (hx₀ : x₀ ≠ 0) (α : ℝ) : ¬ IsHomogeneousAwayFromZero (Measure.dirac x₀) α := by
  intro hhom
  have hsc := hhom.measure_smul_set two_pos (measurableSet_singleton x₀) (by simp [hx₀.symm])
  have hnot_mem : x₀ ∉ ({(2 : ℝ) • x₀} : Set E) := by
    rw [mem_singleton_iff]; intro heq; have hnorm := congrArg norm heq
    rw [norm_smul, Real.norm_of_nonneg two_pos.le] at hnorm; linarith [norm_pos_iff.mpr hx₀]
  rw [Set.smul_set_singleton, Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_of_notMem hnot_mem, Measure.dirac_apply' _ (measurableSet_singleton x₀),
    indicator_of_mem (mem_singleton x₀), Pi.one_apply, mul_one] at hsc
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos (-α))).ne hsc
end NegativeWitness
end MeasureTheory

namespace ProbabilityTheory
section ParetoTailMeasure
/-- The canonical Pareto tail measure on `ℝ` of index `α`, supported on `(0, ∞)` with density
`x ↦ α * x ^ (-(α + 1))`. -/
noncomputable def paretoTailMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (α * x ^ (-(α + 1))) else 0

/-- Definitional unfolding of `ProbabilityTheory.paretoTailMeasure`. -/
theorem paretoTailMeasure_def (α : ℝ) : paretoTailMeasure α = volume.withDensity fun x : ℝ ↦
    if 0 < x then ENNReal.ofReal (α * x ^ (-(α + 1))) else 0 := by rfl

/-- `paretoTailMeasure α` assigns zero mass to `{0}`. -/
@[simp, grind =]
theorem paretoTailMeasure_apply_singleton_zero (α : ℝ) : paretoTailMeasure α {0} = 0 := by
  rw [paretoTailMeasure_def, withDensity_apply _ (measurableSet_singleton 0)]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

private lemma measurable_paretoTailDensity (α : ℝ) :
    Measurable fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (α * x ^ (-(α + 1))) else 0 :=
  Measurable.ite measurableSet_Ioi
    ((measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal) measurable_const

/-- For `r > 0` and `α > 0`, `paretoTailMeasure α (Set.Ici r) = ENNReal.ofReal (r ^ (-α))`. -/
theorem paretoTailMeasure_Ici {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    paretoTailMeasure α (Set.Ici r) = ENNReal.ofReal (r ^ (-α)) := by
  rw [paretoTailMeasure_def, withDensity_apply _ measurableSet_Ici]
  have hcongr : ∀ x ∈ Set.Ici r,
      (if 0 < x then ENNReal.ofReal (α * x ^ (-(α + 1))) else 0) =
        ENNReal.ofReal (r ^ (-α)) * paretoPDF r α x := fun x hx ↦ by
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (hr.trans_le hx)).elim), paretoPDF_of_le hx,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]; congr 1
    calc α * x ^ (-(α + 1)) = (r ^ (-α) * r ^ α) * (α * x ^ (-(α + 1))) := by
          rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = r ^ (-α) * (α * r ^ α * x ^ (-(α + 1))) := by ring
  have hint_eq : ∫⁻ x in Set.Ici r, paretoPDF r α x ∂volume = ∫⁻ x, paretoPDF r α x ∂volume := by
    have hcompl : ∫⁻ x in (Set.Ici r)ᶜ, paretoPDF r α x ∂volume = 0 := by
      simpa [compl_Ici] using lintegral_paretoPDF_of_le le_rfl (t := r) (r := α)
    have hadd := lintegral_add_compl (paretoPDF r α) (measurableSet_Ici (a := r)) (μ := volume)
    rwa [hcompl, add_zero] at hadd
  calc ∫⁻ x in Set.Ici r, if 0 < x then ENNReal.ofReal (α * x ^ (-(α + 1))) else 0 ∂volume
      = ∫⁻ x in Set.Ici r, ENNReal.ofReal (r ^ (-α)) * paretoPDF r α x ∂volume :=
        setLIntegral_congr_fun measurableSet_Ici hcongr
    _ = ENNReal.ofReal (r ^ (-α)) * ∫⁻ x in Set.Ici r, paretoPDF r α x ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (r ^ (-α)) := by rw [hint_eq, lintegral_paretoPDF_eq_one hr hα, mul_one]

/-- For `r > 0` and `α > 0`, `paretoTailMeasure α (Set.Ioi r) = ENNReal.ofReal (r ^ (-α))`. -/
theorem paretoTailMeasure_Ioi {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    paretoTailMeasure α (Set.Ioi r) = ENNReal.ofReal (r ^ (-α)) := by
  have hsing : paretoTailMeasure α {r} = 0 := by
    rw [paretoTailMeasure_def, withDensity_apply _ (measurableSet_singleton r)]
    exact setLIntegral_measure_zero _ _ Real.volume_singleton
  rw [← paretoTailMeasure_Ici hα hr, ← Set.Ioi_union_left,
    measure_union (disjoint_singleton_right.mpr self_notMem_Ioi) (measurableSet_singleton r),
    hsing, add_zero]

/-- For `α > 0`, `paretoTailMeasure α` is finite away from zero. -/
theorem isFiniteAwayFromZero_paretoTailMeasure {α : ℝ} (hα : 0 < α) :
    IsFiniteAwayFromZero (paretoTailMeasure α) := by
  refine ⟨paretoTailMeasure_apply_singleton_zero α, fun r hr ↦ ?_⟩
  have hsub : {x : ℝ | r ≤ ‖x‖} ⊆ Set.Iic (-r) ∪ Set.Ici r := fun x hx ↦ by
    rw [mem_ofPred_eq, Real.norm_eq_abs, le_abs] at hx
    exact hx.elim Or.inr fun h ↦ Or.inl (show x ≤ -r by linarith)
  have hneg : paretoTailMeasure α (Set.Iic (-r)) = 0 := by
    rw [paretoTailMeasure_def, withDensity_apply _ measurableSet_Iic]
    refine (setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_).trans lintegral_zero
    simp [not_lt.mpr (hx.trans (neg_nonpos.mpr hr.le))]
  calc paretoTailMeasure α {x : ℝ | r ≤ ‖x‖}
      ≤ paretoTailMeasure α (Set.Iic (-r)) + paretoTailMeasure α (Set.Ici r) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (r ^ (-α)) := by rw [hneg, zero_add, paretoTailMeasure_Ici hα hr]
    _ < ∞ := ENNReal.ofReal_lt_top

/-- For `α > 0`, `paretoTailMeasure α` is nonzero. -/
theorem paretoTailMeasure_ne_zero {α : ℝ} (hα : 0 < α) : paretoTailMeasure α ≠ 0 := fun h0 ↦ by
  have h1 := paretoTailMeasure_Ici hα one_pos
  rw [h0, FunLike.coe_zero, Pi.zero_apply, Real.one_rpow, ENNReal.ofReal_one] at h1
  exact zero_ne_one h1

/-- `paretoTailMeasure α` is homogeneous away from zero of index `α`. -/
theorem isHomogeneousAwayFromZero_paretoTailMeasure (α : ℝ) :
    IsHomogeneousAwayFromZero (paretoTailMeasure α) α := by
  refine isHomogeneousAwayFromZero_iff.mpr fun t ht A hA _ ↦ ?_
  have hm_mul : Measurable (fun x : ℝ ↦ t * x) := measurable_const_mul t
  have htA : MeasurableSet (t • A) := hA.const_smul_of_ne_zero ht.ne'
  have hvol : (volume : Measure ℝ) = ENNReal.ofReal t • Measure.map (t * ·) volume := by
    simpa [Real.norm_eq_abs, abs_of_pos ht] using (Real.smul_map_volume_mul_left ht.ne').symm
  have hpre : (fun x : ℝ ↦ t * x) ⁻¹' (t • A) = A := by
    ext x; simp only [mem_preimage, smul_eq_mul, mem_smul_set_iff_inv_smul_mem₀ ht.ne',
      inv_mul_cancel_left₀ ht.ne']
  rw [paretoTailMeasure_def, withDensity_apply _ htA, withDensity_apply _ hA]
  conv_lhs =>
    rw [hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      setLIntegral_map htA (measurable_paretoTailDensity α) hm_mul, hpre]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  by_cases hx : 0 < x
  · have htx : 0 < t * x := mul_pos ht hx
    have ht_pow : t * t ^ (-(α + 1)) = t ^ (-α) := by
      simpa [show (1 : ℝ) + -(α + 1) = -α by ring] using (Real.rpow_add ht 1 (-(α + 1))).symm
    rw [ite_eq_left_iff.mpr (fun h ↦ (h htx).elim), ite_eq_left_iff.mpr (fun h ↦ (h hx).elim),
      ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le (-α))]
    congr 1; rw [Real.mul_rpow ht.le hx.le]
    calc t * (α * (t ^ (-(α + 1)) * x ^ (-(α + 1))))
        = (t * t ^ (-(α + 1))) * (α * x ^ (-(α + 1))) := by ring
      _ = t ^ (-α) * (α * x ^ (-(α + 1))) := by rw [ht_pow]
  · simp [hx, not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp hx))]
end ParetoTailMeasure
end ProbabilityTheory
