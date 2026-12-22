module

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Dynamics.Ergodic.KroneckerDisintegration
public import PaperLib.Dynamics.Ergodic.KroneckerGenericPairs
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Three-Term Erdős Progressions and Doubling-Subgroup Kronecker Recurrence

This module develops topological three-term Erdős progressions `(x₀, x₁, x₂)` for group actions,
combinatorial extraction of infinite restricted sumsets `B ⊕ B`, doubling-subgroup Haar absolute
continuity on `MeasureTheory.AbelianKroneckerGroup α` when `[Γ : 2Γ] < ∞`, symmetric support of
Kronecker relative products, and the existence of shifted Erdős progressions returning to clopen
sets of positive measure:

1. **Three-term Erdős progressions and restricted sumsets** (`Dynamics.IsErdosProgression`,
   `Dynamics.IsErdosProgression.map`,
   `Dynamics.IsErdosProgression.exists_infinite_restrictedAdd_subset`):
   topological definition via simultaneous return of `(b +ᵥ x₀, b +ᵥ x₁)` outside arbitrary finite
   subsets of `Γ`, preservation under continuous equivariant maps, and recursive extraction of an
   infinite subset `B ⊆ Γ` sending `x₀` into any open neighborhood of `x₂` along `B ⊕ B`.
2. **Erdős progressions from generic pairs**
   (`MeasureTheory.isErdosProgression_of_isFolnerGeneric_mem_support`):
   in an infinite abelian group `Γ`, if `(y₀, y₁)` is Følner-generic for `ν` on `Y × Y` and
   `(y₁, y₂) ∈ ν.support`, then `(y₀, y₁, y₂)` is an Erdős progression.
3. **Doubling-subgroup Haar measure and three-point sum positivity**
   (`MeasureTheory.kroneckerTwoSubgroup`, `MeasureTheory.abelianKroneckerHaar_preimage_two_add`,
   `MeasureTheory.three_point_abelianKroneckerHaar_pos`):
   when `[Γ : 2Γ] < ∞`, the compact doubling subgroup `2K_α` has positive Haar measure, pushing
   `m_α` forward along `z ↦ 2z` yields normalized Haar measure on `2K_α`, and every positive-measure
   Borel set `D ⊆ K_α` with `2D ⊆ W` admits a positive-measure set of pairs `(z, z₁) ∈ D × D` with
   `z + z₁ ∈ W`.
4. **Symmetric relative-product support and shifted Erdős progressions**
   (`MeasureTheory.ae_exists_mem_support_kroneckerRelProd`,
   `MeasureTheory.exists_isErdosProgression_vadd_mem_of_finiteIndex`):
   combining the continuous Kronecker graph extension, generic pairs, doubling-coset selection, and
   symmetric relative-product support to produce `x₁, x₂ ∈ X` and `t ∈ Γ` with `t +ᵥ x₂ ∈ E₀` and
   `Dynamics.IsErdosProgression Γ a x₁ x₂`.

## Main declarations

- `Dynamics.IsErdosProgression`, `Dynamics.isErdosProgression_def`,
  `Dynamics.isErdosProgression_iff`, `Dynamics.IsErdosProgression.map`,
  `Dynamics.IsErdosProgression.exists_infinite_restrictedAdd_subset`
- `MeasureTheory.isErdosProgression_of_isFolnerGeneric_mem_support`
- `MeasureTheory.kroneckerTwoSubgroup`, `MeasureTheory.kroneckerTwoSubgroup_def`,
  `MeasureTheory.mem_kroneckerTwoSubgroup_iff`,
  `MeasureTheory.isCompact_kroneckerTwoSubgroup`,
  `MeasureTheory.measurableSet_kroneckerTwoSubgroup`,
  `MeasureTheory.abelianKroneckerHaar_kroneckerTwoSubgroup_pos`,
  `MeasureTheory.exists_coset_inter_pos_of_finiteIndex_two`,
  `MeasureTheory.abelianKroneckerHaar_preimage_two_add`,
  `MeasureTheory.three_point_abelianKroneckerHaar_pos`
- `MeasureTheory.ae_exists_mem_support_kroneckerRelProd`,
  `MeasureTheory.exists_isErdosProgression_vadd_mem_of_finiteIndex`

## References

* Shisheng Li, Yong Su, *Solutions to several problems on infinite sumset configurations*,
  arXiv:2610.39637 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2610.39637): https://github.com/daizisheng/kmrr25.
-/

public section

universe u

open Filter Finset Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Topological three-term Erdős progressions and restricted sumset extraction -/

namespace Dynamics

/-- A triple `(x₀, x₁, x₂)` in a topological space `X` equipped with an additive action of `Γ` is
a three-term **Erdős progression** if for every neighborhood `U₁ ∈ 𝓝 x₁`, every neighborhood
`U₂ ∈ 𝓝 x₂`, and every finite subset `F ⊆ Γ`, there exists `b ∈ Γ \ F` such that `b +ᵥ x₀ ∈ U₁`
and `b +ᵥ x₁ ∈ U₂`. -/
def IsErdosProgression (Γ : Type*) {X : Type*} [TopologicalSpace X] [VAdd Γ X]
    (x₀ x₁ x₂ : X) : Prop :=
  ∀ ⦃U₁ U₂ : Set X⦄, U₁ ∈ 𝓝 x₁ → U₂ ∈ 𝓝 x₂ → ∀ ⦃F : Set Γ⦄, F.Finite →
    ∃ b : Γ, b ∉ F ∧ b +ᵥ x₀ ∈ U₁ ∧ b +ᵥ x₁ ∈ U₂

/-- Definitional unfolding of `Dynamics.IsErdosProgression`. -/
theorem isErdosProgression_def (Γ : Type*) {X : Type*} [TopologicalSpace X] [VAdd Γ X]
    (x₀ x₁ x₂ : X) :
    IsErdosProgression Γ x₀ x₁ x₂ =
      (∀ ⦃U₁ U₂ : Set X⦄, U₁ ∈ 𝓝 x₁ → U₂ ∈ 𝓝 x₂ → ∀ ⦃F : Set Γ⦄, F.Finite →
        ∃ b : Γ, b ∉ F ∧ b +ᵥ x₀ ∈ U₁ ∧ b +ᵥ x₁ ∈ U₂) := by rfl

/-- Logical characterization of `Dynamics.IsErdosProgression`. -/
@[simp, grind =]
theorem isErdosProgression_iff {Γ X : Type*} [TopologicalSpace X] [VAdd Γ X] {x₀ x₁ x₂ : X} :
    IsErdosProgression Γ x₀ x₁ x₂ ↔
      ∀ ⦃U₁ U₂ : Set X⦄, U₁ ∈ 𝓝 x₁ → U₂ ∈ 𝓝 x₂ → ∀ ⦃F : Set Γ⦄, F.Finite →
        ∃ b : Γ, b ∉ F ∧ b +ᵥ x₀ ∈ U₁ ∧ b +ᵥ x₁ ∈ U₂ := by rfl

/-- Every continuous `Γ`-equivariant map preserves three-term Erdős progressions. -/
theorem IsErdosProgression.map {Γ X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    [VAdd Γ X] [VAdd Γ W] {x₀ x₁ x₂ : X} (h : IsErdosProgression Γ x₀ x₁ x₂) {f : X → W}
    (hf : Continuous f) (heqv : ∀ (b : Γ) (x : X), f (b +ᵥ x) = b +ᵥ f x) :
    IsErdosProgression Γ (f x₀) (f x₁) (f x₂) := by
  intro V₁ V₂ hV₁ hV₂ F hF
  obtain ⟨b, hbF, hb₁, hb₂⟩ := h (hf.continuousAt hV₁) (hf.continuousAt hV₂) hF
  exact ⟨b, hbF, by simpa only [Set.mem_preimage, heqv] using hb₁,
    by simpa only [Set.mem_preimage, heqv] using hb₂⟩

private noncomputable def erdosProgressionStep {Γ X : Type*} [AddCommGroup Γ]
    [TopologicalSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X] {x₀ x₁ x₂ : X}
    (h : IsErdosProgression Γ x₀ x₁ x₂) {U : Set X} (hU : IsOpen U) (hx₂ : x₂ ∈ U)
    (k : ℕ) (prev : ∀ j, j < k → {b : Γ // b +ᵥ x₁ ∈ U}) : {b : Γ // b +ᵥ x₁ ∈ U} :=
  let V₁ : Set X := ⋂ j : Fin k, {x : X | (prev j.val j.isLt).val +ᵥ x ∈ U}
  have hV₁_open : IsOpen V₁ :=
    isOpen_iInter_of_finite fun (_ : Fin k) ↦ hU.preimage (continuous_const_vadd _)
  have hx₁V₁ : x₁ ∈ V₁ := Set.mem_iInter.mpr fun j ↦ (prev j.val j.isLt).property
  have hex := h (hV₁_open.mem_nhds hx₁V₁) (hU.mem_nhds hx₂)
    (Set.finite_range fun j : Fin k ↦ (prev j.val j.isLt).val)
  ⟨Classical.choose hex, (Classical.choose_spec hex).2.2⟩

/-- **Restricted sumset extraction from an Erdős progression**: if `(x₀, x₁, x₂)` is a three-term
Erdős progression for a continuous action of an abelian group `Γ` on `X` and `U ⊆ X` is an open
neighborhood of `x₂`, then there exists an infinite subset `B ⊆ Γ` such that
`(b₁ + b₂) +ᵥ x₀ ∈ U` for all distinct `b₁, b₂ ∈ B`. -/
theorem IsErdosProgression.exists_infinite_restrictedAdd_subset {Γ X : Type*} [AddCommGroup Γ]
    [TopologicalSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X] {x₀ x₁ x₂ : X}
    (h : IsErdosProgression Γ x₀ x₁ x₂) {U : Set X} (hU : IsOpen U) (hx₂ : x₂ ∈ U) :
    ∃ B : Set Γ, B.Infinite ∧ Set.restrictedAdd B B ⊆ {g : Γ | g +ᵥ x₀ ∈ U} := by
  let seq : ℕ → {b : Γ // b +ᵥ x₁ ∈ U} :=
    Nat.lt_wfRel.wf.fix (erdosProgressionStep h hU hx₂)
  have hseq_eq : ∀ k : ℕ, seq k = erdosProgressionStep h hU hx₂ k (fun j _ ↦ seq j) :=
    fun k ↦ Nat.lt_wfRel.wf.fix_eq (erdosProgressionStep h hU hx₂) k
  have hstep : ∀ {i k : ℕ}, i < k →
      (seq k).val ≠ (seq i).val ∧ ((seq i).val + (seq k).val) +ᵥ x₀ ∈ U := fun {i k} hik ↦ by
    have heq := congrArg Subtype.val (hseq_eq k)
    dsimp only [erdosProgressionStep] at heq
    let V₁ : Set X := ⋂ j : Fin k, {x : X | (seq j.val).val +ᵥ x ∈ U}
    have hV₁_open : IsOpen V₁ :=
      isOpen_iInter_of_finite fun (_ : Fin k) ↦ hU.preimage (continuous_const_vadd _)
    have hx₁V₁ : x₁ ∈ V₁ := Set.mem_iInter.mpr fun j ↦ (seq j.val).property
    have hspec := Classical.choose_spec
      (h (hV₁_open.mem_nhds hx₁V₁) (hU.mem_nhds hx₂)
        (Set.finite_range (fun j : Fin k ↦ (seq j.val).val)))
    rw [heq]
    refine ⟨fun h_eq ↦ hspec.1 ⟨⟨i, hik⟩, h_eq.symm⟩, ?_⟩
    have hmem := Set.mem_iInter.mp hspec.2.1 ⟨i, hik⟩
    simpa only [Set.mem_ofPred_eq, add_vadd] using hmem
  have hinj : Function.Injective (fun k : ℕ ↦ (seq k).val) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij.symm (hstep hlt).1
    · rfl
    · exact absurd hij (hstep hgt).1
  refine ⟨Set.range (fun k : ℕ ↦ (seq k).val), Set.infinite_range_of_injective hinj, ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, rfl⟩
  have hij : i ≠ j := fun h0 ↦ hne (congrArg (fun k ↦ (seq k).val) h0)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hstep hlt).2
  · rw [Set.mem_ofPred_eq, add_comm]
    exact (hstep hgt).2

end Dynamics

/-! ### 2. Erdős progressions from generic pairs and measure support -/

namespace MeasureTheory

section FromGenericSupport

/-- In an infinite abelian group `Γ`, if `(y₀, y₁)` is Følner-generic for a finite Borel measure
`ν` on `Y × Y` along a Følner sequence `Ψ` and `(y₁, y₂) ∈ ν.support`, then `(y₀, y₁, y₂)` is a
three-term Erdős progression. -/
theorem isErdosProgression_of_isFolnerGeneric_mem_support {Γ Y : Type*} [AddCommGroup Γ]
    [Infinite Γ] [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction Γ Y] {ν : Measure (Y × Y)}
    [IsFiniteMeasure ν] {Ψ : ℕ → Finset Γ} (hΨ : AddCommGroup.IsFolnerSeq Ψ)
    {y₀ y₁ y₂ : Y} (hgen : IsFolnerGeneric ν Ψ (y₀, y₁)) (hsupp : (y₁, y₂) ∈ ν.support) :
    Dynamics.IsErdosProgression Γ y₀ y₁ y₂ := by
  classical
  let _ : MetricSpace (Y × Y) := TopologicalSpace.metrizableSpaceMetric (Y × Y)
  intro U₁ U₂ hU₁ hU₂ F hF
  obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp (prod_mem_nhds hU₁ hU₂)
  let φ : C(Y × Y, ℝ) :=
    ⟨fun p ↦ max 0 (1 - dist p (y₁, y₂) / r),
      continuous_const.max
        (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))⟩
  have hφ_nonneg : ∀ p, 0 ≤ φ p := fun _ ↦ le_max_left 0 _
  have hφ_le_one : ∀ p, φ p ≤ 1 := fun p ↦ by
    refine max_le zero_le_one ?_
    have hd : 0 ≤ dist p (y₁, y₂) / r := div_nonneg dist_nonneg hr.le
    linarith
  let B₂ : Set (Y × Y) := Metric.ball (y₁, y₂) (r / 2)
  have hB₂_pos : 0 < ν B₂ :=
    (Measure.mem_support_iff_forall _).mp hsupp B₂
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr)))
  have hB₂_real_pos : 0 < ν.real B₂ := ENNReal.toReal_pos hB₂_pos.ne' (measure_ne_top ν B₂)
  have hint_φ : Integrable (fun p ↦ φ p) ν :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_pos : 0 < ∫ p, φ p ∂ν := by
    have hlow : (1 / 2 : ℝ) * ν.real B₂ ≤ ∫ p, φ p ∂ν := by
      have h1 : (1 / 2 : ℝ) * ν.real B₂ = ∫ p, B₂.indicator (fun _ ↦ (1 / 2 : ℝ)) p ∂ν := by
        rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_comm]
      rw [h1]
      refine integral_mono ((integrable_const _).indicator Metric.isOpen_ball.measurableSet)
        hint_φ fun p ↦ ?_
      by_cases hp : p ∈ B₂
      · simp only [Set.indicator_of_mem hp]
        have hlt : dist p (y₁, y₂) < r / 2 := Metric.mem_ball.mp hp
        have hdiv : dist p (y₁, y₂) / r < 1 / 2 := by
          rw [div_lt_iff₀ hr]; linarith
        exact le_max_of_le_right (by linarith)
      · simp only [Set.indicator_of_notMem hp]
        exact hφ_nonneg p
    exact lt_of_lt_of_le (mul_pos (by positivity) hB₂_real_pos) hlow
  by_contra! hall
  have havg_le : ∀ N : ℕ,
      folnerSumAvg (Ψ N) (fun γ ↦ φ (γ +ᵥ (y₀, y₁))) ≤
        (hF.toFinset.card : ℝ) / ((Ψ N).card : ℝ) := fun N ↦ by
    have hc_pos : (0 : ℝ) < (Ψ N).card := Nat.cast_pos.mpr (hΨ.nonempty N).card_pos
    rw [folnerSumAvg_def, smul_eq_mul, inv_mul_eq_div, div_le_div_iff_of_pos_right hc_pos]
    have hzero_out : ∀ γ ∈ Ψ N, γ ∉ F → φ (γ +ᵥ (y₀, y₁)) = 0 := fun γ _ hγF ↦ by
      have hnot_prod : (γ +ᵥ y₀, γ +ᵥ y₁) ∉ U₁ ×ˢ U₂ := fun hp ↦
        absurd hp.2 (hall γ hγF hp.1)
      have hnot_ball : γ +ᵥ (y₀, y₁) ∉ Metric.ball (y₁, y₂) r := fun hb ↦
        hnot_prod (hball_sub hb)
      have hr_le : r ≤ dist (γ +ᵥ (y₀, y₁)) (y₁, y₂) :=
        not_lt.mp (Metric.mem_ball.not.mp hnot_ball)
      have hdiv_ge : 1 ≤ dist (γ +ᵥ (y₀, y₁)) (y₁, y₂) / r := (one_le_div hr).mpr hr_le
      exact max_eq_left (by linarith)
    calc ∑ γ ∈ Ψ N, φ (γ +ᵥ (y₀, y₁))
        = ∑ γ ∈ (Ψ N).filter (· ∈ F), φ (γ +ᵥ (y₀, y₁)) +
            ∑ γ ∈ (Ψ N).filter (· ∉ F), φ (γ +ᵥ (y₀, y₁)) :=
          (Finset.sum_filter_add_sum_filter_not (Ψ N) (· ∈ F) _).symm
      _ = ∑ γ ∈ (Ψ N).filter (· ∈ F), φ (γ +ᵥ (y₀, y₁)) := by
          rw [Finset.sum_eq_zero fun γ hγ ↦
            hzero_out γ (Finset.mem_of_mem_filter γ hγ) (Finset.mem_filter.mp hγ).2, add_zero]
      _ ≤ ∑ _γ ∈ (Ψ N).filter (· ∈ F), (1 : ℝ) :=
          Finset.sum_le_sum fun γ _ ↦ hφ_le_one _
      _ = (((Ψ N).filter (· ∈ F)).card : ℝ) := by simp
      _ ≤ (hF.toFinset.card : ℝ) := by
          exact_mod_cast Finset.card_le_card fun γ hγ ↦
            hF.mem_toFinset.mpr (Finset.mem_filter.mp hγ).2
  have hlim0 : Tendsto (fun N : ℕ ↦ (hF.toFinset.card : ℝ) / ((Ψ N).card : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hΨ.tendsto_card_atTop)
  have hle0 : ∫ p, φ p ∂ν ≤ 0 := le_of_tendsto_of_tendsto (hgen φ) hlim0 (.of_forall havg_le)
  linarith

end FromGenericSupport

/-! ### 3. Doubling-subgroup Haar measure and three-point sum positivity -/

section DoublingSubgroupHaar

variable {Γ : Type*} [AddCommGroup Γ]

/-- The doubling subgroup `2K_α = {z + z : z ∈ K_α}` of `AbelianKroneckerGroup α`. -/
def kroneckerTwoSubgroup (α : Γ →+ CountableTorus) : AddSubgroup (AbelianKroneckerGroup α) :=
  AddMonoidHom.range (nsmulAddMonoidHom 2)

/-- Definitional unfolding of `MeasureTheory.kroneckerTwoSubgroup`. -/
theorem kroneckerTwoSubgroup_def (α : Γ →+ CountableTorus) :
    kroneckerTwoSubgroup α = AddMonoidHom.range (nsmulAddMonoidHom 2) := by rfl

/-- Membership in `kroneckerTwoSubgroup α` holds if and only if the element is a double `z + z`. -/
@[simp, grind =]
theorem mem_kroneckerTwoSubgroup_iff {α : Γ →+ CountableTorus} {x : AbelianKroneckerGroup α} :
    x ∈ kroneckerTwoSubgroup α ↔ ∃ z : AbelianKroneckerGroup α, z + z = x := by
  simp only [kroneckerTwoSubgroup, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, two_nsmul]

/-- The doubling subgroup `kroneckerTwoSubgroup α` is compact in `AbelianKroneckerGroup α`. -/
theorem isCompact_kroneckerTwoSubgroup (α : Γ →+ CountableTorus) :
    IsCompact (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α)) := by
  have heq : (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α)) =
      Set.range (fun z : AbelianKroneckerGroup α ↦ z + z) := by ext x; simp
  rw [heq]
  exact isCompact_range (continuous_id.add continuous_id)

/-- The doubling subgroup `kroneckerTwoSubgroup α` is Borel measurable in
`AbelianKroneckerGroup α`. -/
theorem measurableSet_kroneckerTwoSubgroup (α : Γ →+ CountableTorus) :
    MeasurableSet (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α)) :=
  (isCompact_kroneckerTwoSubgroup α).isClosed.measurableSet

/-- When `[Γ : 2Γ] < ∞`, for every `z₀ : AbelianKroneckerGroup α` and every subset
`B ⊆ AbelianKroneckerGroup α` of positive Haar measure, some `t : Γ` satisfies
`0 < m_α (B ∩ ((α(t) - z₀) + 2K_α))`. -/
theorem exists_coset_inter_pos_of_finiteIndex_two
    [(AddMonoidHom.range (nsmulAddMonoidHom (α := Γ) 2)).FiniteIndex]
    (α : Γ →+ CountableTorus) (z₀ : AbelianKroneckerGroup α)
    {B : Set (AbelianKroneckerGroup α)} (hB : 0 < abelianKroneckerHaar α B) :
    ∃ t : Γ, 0 < abelianKroneckerHaar α
      (B ∩ (((abelianKroneckerHom α t - z₀) + ·) ''
        (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α)))) := by
  let G₂ : AddSubgroup Γ := AddMonoidHom.range (nsmulAddMonoidHom 2)
  have hQ : Finite (Γ ⧸ G₂) := AddSubgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Γ ⧸ G₂) := Fintype.ofFinite (Γ ⧸ G₂)
  choose r hr using QuotientAddGroup.mk_surjective (s := G₂)
  have hcov0 : (⋃ q : Γ ⧸ G₂, (abelianKroneckerHom α (r q) + ·) ''
      (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α))) = Set.univ := by
    have hcl : IsClosed (⋃ q : Γ ⧸ G₂, (abelianKroneckerHom α (r q) + ·) ''
        (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α))) :=
      isClosed_iUnion_of_finite fun q ↦
        ((isCompact_kroneckerTwoSubgroup α).image (continuous_const.add continuous_id)).isClosed
    have hsub : Set.range (abelianKroneckerHom α) ⊆
        ⋃ q : Γ ⧸ G₂, (abelianKroneckerHom α (r q) + ·) ''
          (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α)) := by
      rintro _ ⟨γ, rfl⟩
      let q : Γ ⧸ G₂ := γ
      have hdiff : -(r q) + γ ∈ G₂ := QuotientAddGroup.eq.mp (hr q)
      obtain ⟨g, hg⟩ := hdiff
      simp only [nsmulAddMonoidHom_apply, two_nsmul] at hg
      have hγ : γ = r q + (g + g) := by
        calc γ = r q + (-(r q) + γ) := by abel
          _ = r q + (g + g) := by rw [← hg]
      refine Set.mem_iUnion.mpr ⟨q, abelianKroneckerHom α g + abelianKroneckerHom α g,
        mem_kroneckerTwoSubgroup_iff.mpr ⟨abelianKroneckerHom α g, rfl⟩, ?_⟩
      rw [hγ, map_add, map_add]
    exact Set.eq_univ_of_univ_subset
      ((denseRange_abelianKroneckerHom α).closure_eq ▸ closure_minimal hsub hcl)
  have hcov : B = ⋃ q : Γ ⧸ G₂,
      B ∩ (((abelianKroneckerHom α (r q) - z₀) + ·) ''
        (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α))) := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe]
    refine ⟨fun hwB ↦ ?_, by rintro ⟨_, hwB, -⟩; exact hwB⟩
    have hmem : w + z₀ ∈ ⋃ q : Γ ⧸ G₂, (abelianKroneckerHom α (r q) + ·) ''
        (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α)) := by
      rw [hcov0]; trivial
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hmem
    rcases hq with ⟨h, hh, heq⟩
    dsimp only at heq
    exact ⟨q, hwB, h, hh, by
      calc (abelianKroneckerHom α (r q) - z₀) + h
          = (abelianKroneckerHom α (r q) + h) - z₀ := by abel
        _ = (w + z₀) - z₀ := by rw [heq]
        _ = w := by abel⟩
  by_contra! hall0
  have h0 : abelianKroneckerHaar α B = 0 := by
    rw [hcov]
    exact measure_iUnion_null fun q ↦ nonpos_iff_eq_zero.mp (hall0 (r q))
  exact hB.ne' h0

/-- When `[Γ : 2Γ] < ∞`, the doubling subgroup `kroneckerTwoSubgroup α` has strictly positive Haar
measure in `AbelianKroneckerGroup α`. -/
theorem abelianKroneckerHaar_kroneckerTwoSubgroup_pos
    [(AddMonoidHom.range (nsmulAddMonoidHom (α := Γ) 2)).FiniteIndex]
    (α : Γ →+ CountableTorus) :
    0 < abelianKroneckerHaar α (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α)) := by
  have huniv : 0 < abelianKroneckerHaar α Set.univ := by simp
  obtain ⟨t, ht⟩ := exists_coset_inter_pos_of_finiteIndex_two α 0 huniv
  rw [Set.univ_inter, sub_zero] at ht
  have himg : ((abelianKroneckerHom α t + ·) ''
      (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α))) =
      ((-abelianKroneckerHom α t) + ·) ⁻¹'
        (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α)) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨by rintro ⟨h, hh, rfl⟩; simpa using hh,
      fun hh ↦ ⟨-abelianKroneckerHom α t + x, hh, by abel⟩⟩
  rw [himg, ← Measure.map_apply (measurable_const_add _) (measurableSet_kroneckerTwoSubgroup α),
    map_add_left_abelianKroneckerHaar] at ht
  exact ht

/-- **Doubling-Subgroup Haar Preimage Identity**: when `[Γ : 2Γ] < ∞`, for every shift
`c : AbelianKroneckerGroup α` and Borel set `B ⊆ AbelianKroneckerGroup α`,
`m_α {z | (z + z) + c ∈ B} = (m_α (2K_α))⁻¹ * m_α (B ∩ (c + 2K_α))`. -/
theorem abelianKroneckerHaar_preimage_two_add
    [(AddMonoidHom.range (nsmulAddMonoidHom (α := Γ) 2)).FiniteIndex]
    (α : Γ →+ CountableTorus) (c : AbelianKroneckerGroup α)
    {B : Set (AbelianKroneckerGroup α)} (hB : MeasurableSet B) :
    abelianKroneckerHaar α {z : AbelianKroneckerGroup α | (z + z) + c ∈ B} =
      (abelianKroneckerHaar α (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α)))⁻¹ *
        abelianKroneckerHaar α
          (B ∩ ((c + ·) '' (kroneckerTwoSubgroup α : Set (AbelianKroneckerGroup α)))) := by
  let m := abelianKroneckerHaar α
  let H_sub := kroneckerTwoSubgroup α
  let H := ↥H_sub
  have _ : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H_sub : Set (AbelianKroneckerGroup α))
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp (isCompact_kroneckerTwoSubgroup α)
  have _ : BorelSpace H := Subtype.borelSpace _
  let mH : Measure H := Measure.addHaarMeasure ⊤
  have _ : mH.IsAddHaarMeasure := by
    change (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)).IsAddHaarMeasure
    infer_instance
  have _ : IsProbabilityMeasure mH :=
    ⟨by change Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts H) Set.univ = 1
        rw [← TopologicalSpace.PositiveCompacts.coe_top]
        exact Measure.addHaarMeasure_self⟩
  let σ' : AbelianKroneckerGroup α →+ H :=
    { toFun := fun z ↦ ⟨z + z, mem_kroneckerTwoSubgroup_iff.mpr ⟨z, rfl⟩⟩
      map_zero' := Subtype.ext (add_zero 0)
      map_add' := fun a b ↦ Subtype.ext
        (by change (a + b) + (a + b) = (a + a) + (b + b); abel) }
  have hσ'_cont : Continuous σ' := (continuous_id.add continuous_id).subtype_mk _
  have hσ'_surj : Function.Surjective σ' := fun ⟨x, hx⟩ ↦ by
    obtain ⟨z, hz⟩ := mem_kroneckerTwoSubgroup_iff.mp hx
    exact ⟨z, Subtype.ext hz⟩
  let ν₁ : Measure H := m.map σ'
  have _ : IsProbabilityMeasure ν₁ :=
    ⟨by rw [Measure.map_apply hσ'_cont.measurable MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  have hν₁_inv : ν₁.IsAddLeftInvariant := ⟨fun h ↦ by
    obtain ⟨w, rfl⟩ := hσ'_surj h
    ext E hE
    rw [Measure.map_apply (measurable_const_add _) hE,
      Measure.map_apply hσ'_cont.measurable ((measurable_const_add _) hE),
      Measure.map_apply hσ'_cont.measurable hE]
    have hpre : σ' ⁻¹' ((σ' w + ·) ⁻¹' E) = (w + ·) ⁻¹' (σ' ⁻¹' E) := by
      ext z; simp [← map_add]
    rw [hpre, ← Measure.map_apply (measurable_const_add w) (hσ'_cont.measurable hE),
      map_add_left_abelianKroneckerHaar]⟩
  have hν₁_eq : ν₁ = mH := by
    have hsmul := Measure.isAddLeftInvariant_eq_smul ν₁ mH
    let s : ℝ≥0 := Measure.addHaarScalarFactor ν₁ mH
    have hs1 : s = 1 := by
      have huniv := congrArg (fun μ' : Measure H ↦ μ' Set.univ) hsmul
      rw [measure_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
      exact ENNReal.coe_eq_one.mp huniv.symm
    rwa [show Measure.addHaarScalarFactor ν₁ mH = s from rfl, hs1, one_smul] at hsmul
  have hmH_pos : 0 < m (H_sub : Set (AbelianKroneckerGroup α)) :=
    abelianKroneckerHaar_kroneckerTwoSubgroup_pos α
  have hemb : MeasurableEmbedding (Subtype.val : H → AbelianKroneckerGroup α) :=
    MeasurableEmbedding.subtypeVal (measurableSet_kroneckerTwoSubgroup α)
  let ν₂ : Measure H := (m (H_sub : Set (AbelianKroneckerGroup α)))⁻¹ • m.comap Subtype.val
  have _ : IsProbabilityMeasure ν₂ := ⟨by
    rw [smul_apply, hemb.comap_apply, Subtype.coe_image_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hmH_pos.ne' (measure_ne_top m _)⟩
  have hν₂_inv : ν₂.IsAddLeftInvariant := ⟨fun h ↦ by
    ext E hE
    rw [Measure.map_apply (measurable_const_add h) hE, smul_apply, smul_apply,
      hemb.comap_apply, hemb.comap_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    have himg : Subtype.val '' ((h + ·) ⁻¹' E) = (h.val + ·) ⁻¹' (Subtype.val '' E) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨h + y, hy, rfl⟩
      · rintro ⟨e, he, hex⟩
        have hxH : x ∈ H_sub := by
          have heq : x = e.val - h.val := by rw [hex]; abel
          rw [heq]
          exact H_sub.sub_mem e.property h.property
        refine ⟨⟨x, hxH⟩, ?_, rfl⟩
        have hsum : h + ⟨x, hxH⟩ = e := Subtype.ext hex.symm
        rwa [hsum]
    rw [himg, ← Measure.map_apply (measurable_const_add h.val) (hemb.measurableSet_image.mpr hE),
      map_add_left_abelianKroneckerHaar]⟩
  have hν₂_eq : ν₂ = mH := by
    have hsmul := Measure.isAddLeftInvariant_eq_smul ν₂ mH
    let s : ℝ≥0 := Measure.addHaarScalarFactor ν₂ mH
    have hs1 : s = 1 := by
      have huniv := congrArg (fun μ' : Measure H ↦ μ' Set.univ) hsmul
      rw [measure_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
      exact ENNReal.coe_eq_one.mp huniv.symm
    rwa [show Measure.addHaarScalarFactor ν₂ mH = s from rfl, hs1, one_smul] at hsmul
  have h12 : ν₁ = ν₂ := hν₁_eq.trans hν₂_eq.symm
  let S : Set (AbelianKroneckerGroup α) := (· + c) ⁻¹' B
  have hSm : MeasurableSet S := hB.preimage (measurable_add_const c)
  have heval := congrArg (fun μ' : Measure H ↦ μ' (Subtype.val ⁻¹' S)) h12
  have hlhs : ν₁ (Subtype.val ⁻¹' S) = m {z : AbelianKroneckerGroup α | (z + z) + c ∈ B} :=
    Measure.map_apply hσ'_cont.measurable (hSm.preimage measurable_subtypeVal)
  have hrhs : ν₂ (Subtype.val ⁻¹' S) =
      (m (H_sub : Set (AbelianKroneckerGroup α)))⁻¹ *
        m (B ∩ ((c + ·) '' (H_sub : Set (AbelianKroneckerGroup α)))) := by
    rw [smul_apply, hemb.comap_apply, smul_eq_mul]
    congr 1
    have himg : (Subtype.val : H → _) '' ((Subtype.val : H → _) ⁻¹' S) = S ∩ (H_sub : Set _) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.property⟩, fun ⟨hxS, hxH⟩ ↦ ⟨⟨x, hxH⟩, hxS, rfl⟩⟩
    have hshift : S ∩ (H_sub : Set _) =
        (· + c) ⁻¹' (B ∩ ((c + ·) '' (H_sub : Set _))) := by
      ext x
      simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨hxB, hxH⟩
        exact ⟨hxB, x, hxH, add_comm c x⟩
      · rintro ⟨hxB, h, hh, hxh⟩
        refine ⟨hxB, ?_⟩
        have hx_eq : x = h := by
          calc x = (x + c) - c := by abel
            _ = (c + h) - c := by rw [← hxh]
            _ = h := by abel
        rwa [hx_eq]
    have hm_rhs : MeasurableSet (B ∩ ((c + ·) '' (H_sub : Set _))) :=
      hB.inter (((isCompact_kroneckerTwoSubgroup α).image
        (continuous_const.add continuous_id)).isClosed.measurableSet)
    dsimp only [m]
    rw [himg, hshift, ← Measure.map_apply (measurable_add_const c) hm_rhs,
      map_add_right_abelianKroneckerHaar]
  exact hlhs ▸ hrhs ▸ heval

private lemma map_neg_abelianKroneckerHaar {α : Γ →+ CountableTorus} :
    (abelianKroneckerHaar α).map Neg.neg = abelianKroneckerHaar α := by
  let m := abelianKroneckerHaar α
  let ν := m.map Neg.neg
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hinv : ν.IsAddLeftInvariant := ⟨fun k ↦ by
    ext E hE
    rw [Measure.map_apply (measurable_const_add k) hE,
      Measure.map_apply measurable_neg ((measurable_const_add k) hE),
      Measure.map_apply measurable_neg hE]
    have hpre : Neg.neg ⁻¹' ((k + ·) ⁻¹' E) = ((-k) + ·) ⁻¹' (Neg.neg ⁻¹' E) := by
      ext z; simp [neg_add_rev, add_comm]
    rw [hpre, ← Measure.map_apply (measurable_const_add (-k)) (hE.preimage measurable_neg),
      map_add_left_abelianKroneckerHaar]⟩
  have hsmul := Measure.isAddLeftInvariant_eq_smul ν m
  let s : ℝ≥0 := Measure.addHaarScalarFactor ν m
  have hs1 : s = 1 := by
    have huniv := congrArg (fun μ' : Measure (AbelianKroneckerGroup α) ↦ μ' Set.univ) hsmul
    rw [measure_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
    exact ENNReal.coe_eq_one.mp huniv.symm
  rwa [show Measure.addHaarScalarFactor ν m = s from rfl, hs1, one_smul] at hsmul

private lemma tendsto_l1_indicator_translate_zero (α : Γ →+ CountableTorus)
    {D : Set (AbelianKroneckerGroup α)} (hDm : MeasurableSet D) :
    Tendsto (fun u : AbelianKroneckerGroup α ↦
      ∫ x, |D.indicator (fun _ ↦ (1 : ℝ)) (x + u) - D.indicator (fun _ ↦ (1 : ℝ)) x|
        ∂abelianKroneckerHaar α) (𝓝 0) (𝓝 0) :=
  tendsto_integral_abs_translate_sub_zero (C := 1) (measurable_const.indicator hDm)
    (fun x ↦ by by_cases hx : x ∈ D <;> simp [hx])

/-- **Three-Point Doubling-Sum Positivity**: when `[Γ : 2Γ] < ∞`, for any Borel sets
`D, W ⊆ AbelianKroneckerGroup α` with `0 < m_α D` and `∀ x ∈ D, x + x ∈ W`, the product Haar
measure of `{(z, z₁) ∈ D × D | z + z₁ ∈ W}` is strictly positive. -/
theorem three_point_abelianKroneckerHaar_pos
    [(AddMonoidHom.range (nsmulAddMonoidHom (α := Γ) 2)).FiniteIndex]
    (α : Γ →+ CountableTorus) {D W : Set (AbelianKroneckerGroup α)}
    (hDm : MeasurableSet D) (hWm : MeasurableSet W) (hDpos : 0 < abelianKroneckerHaar α D)
    (hDW : ∀ x ∈ D, x + x ∈ W) :
    0 < (abelianKroneckerHaar α |>.prod (abelianKroneckerHaar α))
      {p : AbelianKroneckerGroup α × AbelianKroneckerGroup α |
        p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 ∈ W} := by
  let m := abelianKroneckerHaar α
  let P : Set (AbelianKroneckerGroup α × AbelianKroneckerGroup α) :=
    {p | p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 ∈ W}
  have hPm : MeasurableSet P :=
    (hDm.preimage measurable_fst).inter
      ((hDm.preimage measurable_snd).inter (hWm.preimage measurable_add))
  by_contra! hP0_le
  have hP0 : (m.prod m) P = 0 := nonpos_iff_eq_zero.mp hP0_le
  rw [Measure.prod_apply hPm] at hP0
  have hae_z : ∀ᵐ z ∂m, m (Prod.mk z ⁻¹' P) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hPm)).mp hP0
  let Q : Set (AbelianKroneckerGroup α × AbelianKroneckerGroup α) :=
    {q | (q.1, q.1 - (q.2 + q.2)) ∈ P}
  have hQm : MeasurableSet Q :=
    hPm.preimage (measurable_fst.prodMk
      (measurable_fst.sub (measurable_snd.add measurable_snd)))
  have hQ0 : (m.prod m) Q = 0 := by
    rw [Measure.prod_apply hQm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hQm)).mpr ?_
    filter_upwards [hae_z] with z hz0
    dsimp only [Pi.zero_apply]
    let Bz : Set (AbelianKroneckerGroup α) := Neg.neg ⁻¹' (Prod.mk z ⁻¹' P)
    have hBzm : MeasurableSet Bz :=
      (hPm.preimage (measurable_const.prodMk measurable_id)).preimage measurable_neg
    have hBz0 : m Bz = 0 := by
      dsimp only [m]
      rw [← map_neg_abelianKroneckerHaar (α := α), Measure.map_apply measurable_neg hBzm]
      have hinv : Neg.neg ⁻¹' Bz = Prod.mk z ⁻¹' P := by ext u; simp [Bz]
      rw [hinv]
      exact hz0
    have hset_eq : Prod.mk z ⁻¹' Q = {u : AbelianKroneckerGroup α | (u + u) + (-z) ∈ Bz} := by
      ext u
      simp only [Q, Bz, Set.mem_preimage, Set.mem_ofPred_eq]
      have hneg : -((u + u) + -z) = z - (u + u) := by abel
      rw [hneg]
    dsimp only [m]
    rw [hset_eq, abelianKroneckerHaar_preimage_two_add α (-z) hBzm]
    have hsub0 : m (Bz ∩ (((-z) + ·) '' (kroneckerTwoSubgroup α : Set _))) = 0 :=
      measure_mono_null Set.inter_subset_left hBz0
    dsimp only [m] at hsub0
    rw [hsub0, mul_zero]
  let shear : AbelianKroneckerGroup α × AbelianKroneckerGroup α →
      AbelianKroneckerGroup α × AbelianKroneckerGroup α :=
    fun q ↦ (q.2 + q.1, q.1)
  have hshear_m : Measurable shear :=
    (measurable_snd.add measurable_fst).prodMk measurable_fst
  have hshear_mp : (m.prod m).map shear = m.prod m := by
    symm
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply hshear_m (hA.prod hB),
      Measure.prod_apply ((hA.prod hB).preimage hshear_m)]
    have hslice : ∀ u : AbelianKroneckerGroup α,
        m (Prod.mk u ⁻¹' (shear ⁻¹' (A ×ˢ B))) = B.indicator (fun _ ↦ m A) u := fun u ↦ by
      by_cases hu : u ∈ B
      · simp only [Set.indicator_of_mem hu]
        have hpre : Prod.mk u ⁻¹' (shear ⁻¹' (A ×ˢ B)) = (· + u) ⁻¹' A := by
          ext x; simp [shear, hu]
        dsimp only [m]
        rw [hpre, ← Measure.map_apply (measurable_add_const u) hA,
          map_add_right_abelianKroneckerHaar]
      · simp only [Set.indicator_of_notMem hu]
        have hpre : Prod.mk u ⁻¹' (shear ⁻¹' (A ×ˢ B)) = ∅ := by
          ext x; simp [shear, hu]
        simp [hpre]
    simp_rw [hslice]
    rw [lintegral_indicator_const hB, mul_comm]
  have hshearQ0 : (m.prod m) (shear ⁻¹' Q) = 0 := by
    rw [← Measure.map_apply hshear_m hQm, hshear_mp]
    exact hQ0
  let T : Set (AbelianKroneckerGroup α × AbelianKroneckerGroup α) :=
    {q | q.2 ∈ D ∧ q.2 + q.1 ∈ D ∧ q.2 - q.1 ∈ D}
  have hTm : MeasurableSet T :=
    (hDm.preimage measurable_snd).inter
      ((hDm.preimage (measurable_snd.add measurable_fst)).inter
        (hDm.preimage (measurable_snd.sub measurable_fst)))
  have hT_sub : T ⊆ shear ⁻¹' Q := by
    rintro ⟨u, x⟩ ⟨hxD, hxpD, hxmD⟩
    simp only [Set.mem_preimage, shear, Q, P, Set.mem_ofPred_eq]
    have h1 : (x + u) - (u + u) = x - u := by abel
    have h2 : (x + u) + (x - u) = x + x := by abel
    rw [h1, h2]
    exact ⟨hxpD, hxmD, hDW x hxD⟩
  have hD_real_pos : 0 < m.real D := ENNReal.toReal_pos hDpos.ne' (measure_ne_top m D)
  have hl1_plus := tendsto_l1_indicator_translate_zero α hDm
  have hl1_minus : Tendsto (fun u : AbelianKroneckerGroup α ↦
      ∫ x, |D.indicator (fun _ ↦ (1 : ℝ)) (x - u) - D.indicator (fun _ ↦ (1 : ℝ)) x| ∂m)
      (𝓝 0) (𝓝 0) := by
    have hneg0 : Tendsto (Neg.neg : AbelianKroneckerGroup α → AbelianKroneckerGroup α)
        (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : AbelianKroneckerGroup α)
    exact (hl1_plus.comp hneg0).congr fun u ↦ by
      dsimp only [Function.comp_apply, m]
      congr 1; funext x; rw [show x - u = x + -u from sub_eq_add_neg x u]
  have hev : ∀ᶠ u in 𝓝 (0 : AbelianKroneckerGroup α),
      ∫ x, |D.indicator (fun _ ↦ (1 : ℝ)) (x + u) - D.indicator (fun _ ↦ (1 : ℝ)) x| ∂m <
        m.real D / 3 ∧
      ∫ x, |D.indicator (fun _ ↦ (1 : ℝ)) (x - u) - D.indicator (fun _ ↦ (1 : ℝ)) x| ∂m <
        m.real D / 3 :=
    (hl1_plus.eventually (gt_mem_nhds (by positivity))).and
      (hl1_minus.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨V, hV_sub, hVo, h0V⟩ := mem_nhds_iff.mp hev
  have hmV_pos : 0 < m V := hVo.measure_pos m ⟨0, h0V⟩
  have hslice_ge : ∀ u ∈ V, ENNReal.ofReal (m.real D / 3) ≤ m (Prod.mk u ⁻¹' T) := fun u hu ↦ by
    obtain ⟨h_plus, h_minus⟩ := hV_sub hu
    let Su : Set (AbelianKroneckerGroup α) := D ∩ ((· + u) ⁻¹' D ∩ (· - u) ⁻¹' D)
    have hSu_eq : Prod.mk u ⁻¹' T = Su := by
      ext x; simp only [T, Su, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff]
    have hSu_m : MeasurableSet Su :=
      hDm.inter ((hDm.preimage (measurable_add_const u)).inter
        (hDm.preimage (measurable_sub_const u)))
    rw [hSu_eq]
    let f : AbelianKroneckerGroup α → ℝ := D.indicator fun _ ↦ 1
    have hfm : Measurable f := measurable_const.indicator hDm
    have hint_p : Integrable (fun x ↦ |f (x + u) - f x|) m :=
      Integrable.of_bound (continuous_abs.measurable.comp
        ((hfm.comp (measurable_add_const u)).sub hfm)).aestronglyMeasurable 2
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          by_cases h1 : x + u ∈ D <;> by_cases h2 : x ∈ D <;> simp [f, h1, h2])
    have hint_m : Integrable (fun x ↦ |f (x - u) - f x|) m :=
      Integrable.of_bound (continuous_abs.measurable.comp
        ((hfm.comp (measurable_sub_const u)).sub hfm)).aestronglyMeasurable 2
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          by_cases h1 : x - u ∈ D <;> by_cases h2 : x ∈ D <;> simp [f, h1, h2])
    have hsdiff_le : m.real (D \ Su) ≤
        (∫ x, |f (x + u) - f x| ∂m) + ∫ x, |f (x - u) - f x| ∂m := by
      rw [← integral_indicator_one (hDm.diff hSu_m), ← integral_add hint_p hint_m]
      refine integral_mono ((integrable_const _).indicator (hDm.diff hSu_m))
        (hint_p.add hint_m) fun x ↦ ?_
      dsimp only [Pi.add_apply]
      by_cases hx : x ∈ D \ Su
      · simp only [Set.indicator_of_mem hx, Pi.one_apply]
        rcases hx with ⟨hxD, hxnot⟩
        by_cases hxu : x + u ∈ D
        · have hxmu : x - u ∉ D := fun hm_in ↦ hxnot ⟨hxD, hxu, hm_in⟩
          have hval : |f (x - u) - f x| = 1 := by simp [f, hxD, hxmu]
          linarith [abs_nonneg (f (x + u) - f x)]
        · have hval : |f (x + u) - f x| = 1 := by simp [f, hxD, hxu]
          linarith [abs_nonneg (f (x - u) - f x)]
      · simp only [Set.indicator_of_notMem hx]
        positivity
    have hpart : m.real Su + m.real (D \ Su) = m.real D := by
      have hunion : Su ∪ (D \ Su) = D := Set.union_sdiff_cancel Set.inter_subset_left
      have hdisj : Disjoint Su (D \ Su) := disjoint_sdiff_self_right
      dsimp only [m]
      rw [← measureReal_union hdisj (hDm.diff hSu_m), hunion]
    have hSu_real : m.real D / 3 ≤ m.real Su := by linarith
    exact (ENNReal.ofReal_le_ofReal hSu_real).trans_eq (ENNReal.ofReal_toReal (measure_ne_top m Su))
  have hT_pos : 0 < (m.prod m) T := by
    rw [Measure.prod_apply hTm]
    have hlow : ENNReal.ofReal (m.real D / 3) * m V ≤ ∫⁻ u, m (Prod.mk u ⁻¹' T) ∂m := by
      rw [← lintegral_indicator_const hVo.measurableSet]
      refine lintegral_mono fun u ↦ ?_
      by_cases hu : u ∈ V
      · simp only [Set.indicator_of_mem hu]
        exact hslice_ge u hu
      · simp [hu]
    exact lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hmV_pos.ne') hlow
  exact hT_pos.ne' (measure_mono_null hT_sub hshearQ0)

end DoublingSubgroupHaar

/-! ### 4. Symmetric relative-product support and main Erdős progression theorem -/

section SymmetricSupportAndMain

/-- **Symmetric Relative-Product Support Theorem**: when `[Γ : 2Γ] < ∞`, for any compact
metrizable standard Borel space `Y` with probability measure `μ`, abelian Kronecker factor map
`π : Y → AbelianKroneckerGroup α`, basepoint `z₀ : AbelianKroneckerGroup α`, and clopen set
`E' ⊆ Y`, for `μ`-almost every `y₁ ∈ Y` satisfying
`0 < (kroneckerDisintegration μ π ((π y₁ + π y₁) - z₀)).real E'`, there exists `y₂ ∈ E'` such that
`(y₁, y₂) ∈ (kroneckerRelProd μ π (π y₁ - z₀)).support`. -/
theorem ae_exists_mem_support_kroneckerRelProd {Γ Y : Type*} [AddCommGroup Γ]
    [(AddMonoidHom.range (nsmulAddMonoidHom (α := Γ) 2)).FiniteIndex]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y] [AddAction Γ Y]
    {α : Γ →+ CountableTorus} {μ : Measure Y} [IsProbabilityMeasure μ]
    {π : Y → AbelianKroneckerGroup α} (hπ : IsAbelianKroneckerMap μ α π)
    (z₀ : AbelianKroneckerGroup α) {E' : Set Y} (hE' : IsClopen E') :
    ∀ᵐ y₁ ∂μ, 0 < (kroneckerDisintegration μ π ((π y₁ + π y₁) - z₀)).real E' →
      ∃ y₂ ∈ E', (y₁, y₂) ∈ (kroneckerRelProd μ π (π y₁ - z₀)).support := by
  classical
  have _ : SecondCountableTopology Y := by
    let _ := TopologicalSpace.metrizableSpaceMetric Y
    have : PolishSpace Y := by have : CompleteSpace Y := complete_of_compact; infer_instance
    infer_instance
  let m := abelianKroneckerHaar α
  let B := TopologicalSpace.countableBasis Y
  have hB := TopologicalSpace.isBasis_countableBasis Y
  have hBc : B.Countable := TopologicalSpace.countable_countableBasis Y
  have _ : Countable B := hBc.to_subtype
  have hE'm : MeasurableSet E' := hE'.isOpen.measurableSet
  let W₀ : Set (AbelianKroneckerGroup α) :=
    {w | 0 < (kroneckerDisintegration μ π w).real E'}
  have hW₀m : MeasurableSet W₀ :=
    measurableSet_lt measurable_const
      (((kroneckerDisintegration μ π).measurable_coe hE'm).ennreal_toReal)
  let S : Set (AbelianKroneckerGroup α) := {z₁ | (z₁ + z₁) - z₀ ∈ W₀}
  have hSm : MeasurableSet S :=
    hW₀m.preimage ((measurable_id.add measurable_id).sub_const z₀)
  let cell : B → Set Y := fun o ↦
    (o.val : Set Y) ∩ π ⁻¹'
      (S ∩ {z₁ | (kroneckerRelProd μ π (z₁ - z₀)).real ((o.val : Set Y) ×ˢ E') = 0})
  have hcell_null : ∀ o : B, μ (cell o) = 0 := fun o ↦ by
    have hO₁o : IsOpen (o.val : Set Y) := hB.isOpen o.property
    have hO₁m : MeasurableSet (o.val : Set Y) := hO₁o.measurableSet
    let C : Set (AbelianKroneckerGroup α) :=
      S ∩ {z₁ | (kroneckerRelProd μ π (z₁ - z₀)).real ((o.val : Set Y) ×ˢ E') = 0}
    have hCm : MeasurableSet C :=
      hSm.inter ((isClosed_eq ((continuous_kroneckerRelProd_real_prod hO₁m hE'm).comp
        (continuous_id.sub continuous_const)) continuous_const).measurableSet)
    change μ ((o.val : Set Y) ∩ π ⁻¹' C) = 0
    have hdis_eq : μ ((o.val : Set Y) ∩ π ⁻¹' C) =
        ∫⁻ z₁ in C, kroneckerDisintegration μ π z₁ (o.val : Set Y) ∂m := by
      have hpre : (o.val : Set Y) ∩ π ⁻¹' C = (fun y ↦ (π y, y)) ⁻¹' (C ×ˢ (o.val : Set Y)) := by
        ext y; simp [and_comm]
      rw [hpre, ← Measure.map_apply (hπ.measurable.prodMk measurable_id') (hCm.prod hO₁m),
        hπ.map_prodMk_eq_compProd, Measure.compProd_apply_prod hCm hO₁m]
    by_contra hne0
    rw [hdis_eq] at hne0
    let D : Set (AbelianKroneckerGroup α) :=
      C ∩ {z₁ | 0 < (kroneckerDisintegration μ π z₁).real (o.val : Set Y)}
    have hDm : MeasurableSet D :=
      hCm.inter (measurableSet_lt measurable_const
        (((kroneckerDisintegration μ π).measurable_coe hO₁m).ennreal_toReal))
    have hmD_pos : 0 < m D := by
      by_contra! hmD0
      have hmD_eq0 : m D = 0 := nonpos_iff_eq_zero.mp hmD0
      have hlint0 : ∫⁻ z₁ in C, kroneckerDisintegration μ π z₁ (o.val : Set Y) ∂m = 0 := by
        rw [← lintegral_indicator hCm]
        refine (lintegral_eq_zero_iff
          (((kroneckerDisintegration μ π).measurable_coe hO₁m).indicator hCm)).mpr ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hmD_eq0] with z₁ hz₁D
        by_cases hz₁C : z₁ ∈ C
        · simp only [Set.indicator_of_mem hz₁C, Pi.zero_apply]
          by_contra hz_pos
          exact hz₁D ⟨hz₁C, ENNReal.toReal_pos hz_pos (measure_ne_top _ _)⟩
        · simp [hz₁C]
      exact hne0 hlint0
    let W' : Set (AbelianKroneckerGroup α) := (· - z₀) ⁻¹' W₀
    have hW'm : MeasurableSet W' := hW₀m.preimage (measurable_sub_const z₀)
    have hDW' : ∀ x ∈ D, x + x ∈ W' := fun x hx ↦ hx.1.1
    have hprod_pos := three_point_abelianKroneckerHaar_pos α hDm hW'm hmD_pos hDW'
    let P_set : Set (AbelianKroneckerGroup α × AbelianKroneckerGroup α) :=
      {p | p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 ∈ W'}
    have hP_m : MeasurableSet P_set :=
      (hDm.preimage measurable_fst).inter
        ((hDm.preimage measurable_snd).inter (hW'm.preimage measurable_add))
    rw [Measure.prod_apply hP_m] at hprod_pos
    have hex_z : ∃ z₁ : AbelianKroneckerGroup α, 0 < m (Prod.mk z₁ ⁻¹' P_set) := by
      by_contra! hall_z0
      have h0 : ∫⁻ z₁, m (Prod.mk z₁ ⁻¹' P_set) ∂m = 0 :=
        lintegral_eq_zero_iff (measurable_measure_prodMk_left hP_m) |>.mpr
          (.of_forall fun z₁ ↦ nonpos_iff_eq_zero.mp (hall_z0 z₁))
      exact hprod_pos.ne' h0
    obtain ⟨z₁, hz₁_pos⟩ := hex_z
    have hz₁D : z₁ ∈ D := by
      obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hz₁_pos.ne'
      exact hz.1
    have hz₁C0 : (kroneckerRelProd μ π (z₁ - z₀)).real ((o.val : Set Y) ×ˢ E') = 0 := hz₁D.1.2
    rw [kroneckerRelProd_real_prod hO₁m hE'm] at hz₁C0
    let g_prod : AbelianKroneckerGroup α → ℝ := fun z ↦
      (kroneckerDisintegration μ π z).real (o.val : Set Y) *
        (kroneckerDisintegration μ π (z + (z₁ - z₀))).real E'
    have hg_m : Measurable g_prod :=
      (((kroneckerDisintegration μ π).measurable_coe hO₁m).ennreal_toReal).mul
        ((((kroneckerDisintegration μ π).measurable_coe hE'm).ennreal_toReal).comp
          (measurable_add_const _))
    have hg_int : Integrable g_prod m :=
      Integrable.of_bound hg_m.aestronglyMeasurable 1 (.of_forall fun z ↦ by
        dsimp only [g_prod]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
        exact (mul_le_mul measureReal_le_one measureReal_le_one
          measureReal_nonneg zero_le_one).trans (by norm_num))
    have hg_ae0 : g_prod =ᵐ[m] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg) hg_int).mp hz₁C0
    have hsub_supp : Prod.mk z₁ ⁻¹' P_set ⊆ {z | g_prod z ≠ 0} := by
      intro z ⟨_, hzD, hzW'⟩
      dsimp only [Set.mem_ofPred_eq, g_prod]
      have h1 : 0 < (kroneckerDisintegration μ π z).real (o.val : Set Y) := hzD.2
      have h2 : 0 < (kroneckerDisintegration μ π (z + (z₁ - z₀))).real E' := by
        have hzw : (z₁ + z) - z₀ ∈ W₀ := hzW'
        rwa [show z + (z₁ - z₀) = (z₁ + z) - z₀ by abel]
      exact (mul_pos h1 h2).ne'
    exact hz₁_pos.ne' (measure_mono_null hsub_supp (ae_iff.mp hg_ae0))
  have hunion_null : μ (⋃ o : B, cell o) = 0 := measure_iUnion_null hcell_null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hunion_null] with y₁ hy₁ hpos_E'
  by_contra! hno
  have hcover : ∀ y₂ : E', ∃ UV : Set Y × Set Y,
      IsOpen UV.1 ∧ y₁ ∈ UV.1 ∧ IsOpen UV.2 ∧ y₂.val ∈ UV.2 ∧
        kroneckerRelProd μ π (π y₁ - z₀) (UV.1 ×ˢ UV.2) = 0 := fun y₂ ↦ by
    obtain ⟨W, hW_nhds, hW0⟩ := Measure.notMem_support_iff_exists.mp (hno y₂.val y₂.property)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hW_nhds
    obtain ⟨U₁, hU₁u, hU₁o, hy₁U₁⟩ := mem_nhds_iff.mp hu
    obtain ⟨V₂, hV₂v, hV₂o, hy₂V₂⟩ := mem_nhds_iff.mp hv
    exact ⟨(U₁, V₂), hU₁o, hy₁U₁, hV₂o, hy₂V₂,
      measure_mono_null ((Set.prod_mono hU₁u hV₂v).trans huv) hW0⟩
  choose UV hU₁o hy₁U₁ hV₂o hy₂V₂ hUV0 using hcover
  have hE'_compact : IsCompact E' := hE'.isClosed.isCompact
  obtain ⟨t, ht_cov⟩ := hE'_compact.elim_finite_subcover (fun y₂ : E' ↦ (UV y₂).2)
    (fun y₂ ↦ hV₂o y₂) (fun y₂ hy₂ ↦ Set.mem_iUnion.mpr ⟨⟨y₂, hy₂⟩, hy₂V₂ ⟨y₂, hy₂⟩⟩)
  let U_inter : Set Y := ⋂ y₂ ∈ t, (UV y₂).1
  have hU_open : IsOpen U_inter := isOpen_biInter_finset fun y₂ _ ↦ hU₁o y₂
  have hy₁U : y₁ ∈ U_inter := Set.mem_iInter₂.mpr fun y₂ _ ↦ hy₁U₁ y₂
  obtain ⟨O₁, hO₁B, hy₁O₁, hO₁_sub⟩ := hB.mem_nhds_iff.mp (hU_open.mem_nhds hy₁U)
  have hrect_sub : O₁ ×ˢ E' ⊆ ⋃ y₂ ∈ t, (UV y₂).1 ×ˢ (UV y₂).2 := by
    rintro ⟨a, b⟩ ⟨haO₁, hbE'⟩
    obtain ⟨y₂, hy₂t, hbV₂⟩ := Set.mem_iUnion₂.mp (ht_cov hbE')
    exact Set.mem_iUnion₂.mpr ⟨y₂, hy₂t, Set.mem_iInter₂.mp (hO₁_sub haO₁) y₂ hy₂t, hbV₂⟩
  have hJ0 : kroneckerRelProd μ π (π y₁ - z₀) (O₁ ×ˢ E') = 0 :=
    measure_mono_null hrect_sub (measure_biUnion_null_iff t.countable_toSet |>.mpr
      fun y₂ _ ↦ hUV0 y₂)
  refine hy₁ (Set.mem_iUnion.mpr ⟨⟨O₁, hO₁B⟩, hy₁O₁, hpos_E', ?_⟩)
  simp [Measure.real, hJ0]

/-- **Dynamical Erdős Progression Theorem under `[Γ : 2Γ] < ∞`**: in any infinite abelian group `Γ`
whose doubling subgroup `2Γ` has finite index, for every ergodic compact metrizable Borel
`Γ`-action `(X, μ₀)`, every clopen set `E₀ ⊆ X` with `0 < μ₀ E₀`, and every point `a ∈ X` generic
for `μ₀` along a Følner sequence `Ψ₀`, there exist `x₁, x₂ ∈ X` and `t ∈ Γ` such that
`t +ᵥ x₂ ∈ E₀` and `(a, x₁, x₂)` is a three-term Erdős progression. -/
theorem exists_isErdosProgression_vadd_mem_of_finiteIndex {Γ : Type*} [AddCommGroup Γ]
    [Infinite Γ] [(AddMonoidHom.range (nsmulAddMonoidHom (α := Γ) 2)).FiniteIndex]
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] [ErgodicVAdd Γ X μ₀]
    {E₀ : Set X} (hE₀ : IsClopen E₀) (hμE₀ : 0 < μ₀ E₀)
    {Ψ₀ : ℕ → Finset Γ} (hΨ₀ : AddCommGroup.IsFolnerSeq Ψ₀)
    {a : X} (ha : IsFolnerGeneric μ₀ Ψ₀ a) :
    ∃ (x₁ x₂ : X) (t : Γ), t +ᵥ x₂ ∈ E₀ ∧ Dynamics.IsErdosProgression Γ a x₁ x₂ := by
  obtain ⟨Y, tY, cY, mY, msY, bY, sbY, actY, cvY, μ, probY, ergY, p₁, α, π, Ψ, y₀,
      hp₁_eqv, hp₁_map, hπc, hπe, hπ, hΨ, hy₀, hp₁_y₀⟩ :=
    exists_continuous_kronecker_extension μ₀ hΨ₀ ha
  have _ : MeasurableConstVAdd Γ Y := ⟨fun γ ↦ (continuous_const_vadd γ).measurable⟩
  let m := abelianKroneckerHaar α
  let z₀ := π y₀
  let E : Set Y := p₁ ⁻¹' E₀
  have hE : IsClopen E := hE₀.preimage p₁.continuous
  have hEm : MeasurableSet E := hE.isOpen.measurableSet
  have hμE : 0 < μ E := by
    rwa [← Measure.map_apply p₁.continuous.measurable hE₀.isOpen.measurableSet, hp₁_map]
  let W_E : Set (AbelianKroneckerGroup α) :=
    {w | 0 < (kroneckerDisintegration μ π w).real E}
  have hW_Em : MeasurableSet W_E :=
    measurableSet_lt measurable_const
      (((kroneckerDisintegration μ π).measurable_coe hEm).ennreal_toReal)
  have hmW_E : 0 < m W_E := by
    by_contra! hm0
    have hm_eq0 : m W_E = 0 := nonpos_iff_eq_zero.mp hm0
    have hdis_eq : μ E = ∫⁻ w, kroneckerDisintegration μ π w E ∂m := by
      have hpre : E = (fun y ↦ (π y, y)) ⁻¹' (Set.univ ×ˢ E) := by ext y; simp
      calc μ E = μ ((fun y ↦ (π y, y)) ⁻¹' (Set.univ ×ˢ E)) := by rw [← hpre]
        _ = ∫⁻ w, kroneckerDisintegration μ π w E ∂m := by
            rw [← Measure.map_apply (hπ.measurable.prodMk measurable_id')
              (MeasurableSet.univ.prod hEm), hπ.map_prodMk_eq_compProd,
              Measure.compProd_apply_prod MeasurableSet.univ hEm, Measure.restrict_univ]
    have hlint0 : ∫⁻ w, kroneckerDisintegration μ π w E ∂m = 0 := by
      refine (lintegral_eq_zero_iff ((kroneckerDisintegration μ π).measurable_coe hEm)).mpr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hm_eq0] with w hw
      by_contra hw_pos
      exact hw (ENNReal.toReal_pos hw_pos (measure_ne_top _ _))
    exact hμE.ne' (hdis_eq.trans hlint0)
  obtain ⟨t, ht_inter⟩ := exists_coset_inter_pos_of_finiteIndex_two α z₀ hmW_E
  have hpre_two_pos : 0 < m {z₁ : AbelianKroneckerGroup α |
      (z₁ + z₁) + (abelianKroneckerHom α t - z₀) ∈ W_E} := by
    dsimp only [m]
    rw [abelianKroneckerHaar_preimage_two_add α (abelianKroneckerHom α t - z₀) hW_Em]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) ht_inter.ne'
  let E' : Set Y := (t +ᵥ ·) ⁻¹' E
  have hE' : IsClopen E' := hE.preimage (continuous_const_vadd t)
  have hE'm : MeasurableSet E' := hE'.isOpen.measurableSet
  have hae_vadd := hπ.ae_disintegration_real_vadd hEm t
  let N_eq : Set (AbelianKroneckerGroup α) :=
    {z | (kroneckerDisintegration μ π z).real E' ≠
      (kroneckerDisintegration μ π (z + abelianKroneckerHom α t)).real E}
  have hN_eq_m : MeasurableSet N_eq :=
    (measurableSet_eq_fun
      (((kroneckerDisintegration μ π).measurable_coe hE'm).ennreal_toReal)
      ((((kroneckerDisintegration μ π).measurable_coe hEm).ennreal_toReal).comp
        (measurable_add_const _))).compl
  have hmN_eq : m N_eq = 0 := ae_iff.mp hae_vadd
  have hpre_N0 : m {z₁ : AbelianKroneckerGroup α | (z₁ + z₁) + (-z₀) ∈ N_eq} = 0 := by
    dsimp only [m]
    rw [abelianKroneckerHaar_preimage_two_add α (-z₀) hN_eq_m]
    have h0 : m (N_eq ∩ (((-z₀) + ·) '' (kroneckerTwoSubgroup α : Set _))) = 0 :=
      measure_mono_null Set.inter_subset_left hmN_eq
    dsimp only [m] at h0
    rw [h0, mul_zero]
  let S : Set (AbelianKroneckerGroup α) :=
    {z₁ | 0 < (kroneckerDisintegration μ π ((z₁ + z₁) - z₀)).real E'}
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const
      ((((kroneckerDisintegration μ π).measurable_coe hE'm).ennreal_toReal).comp
        ((measurable_id.add measurable_id).sub_const z₀))
  have hmS_pos : 0 < m S := by
    have hsub : {z₁ : AbelianKroneckerGroup α |
        (z₁ + z₁) + (abelianKroneckerHom α t - z₀) ∈ W_E} ⊆
        S ∪ {z₁ : AbelianKroneckerGroup α | (z₁ + z₁) + (-z₀) ∈ N_eq} := by
      intro z₁ hz₁
      by_cases hneq : (z₁ + z₁) + (-z₀) ∈ N_eq
      · exact Or.inr hneq
      · left
        have heq_val : (kroneckerDisintegration μ π ((z₁ + z₁) - z₀)).real E' =
            (kroneckerDisintegration μ π (((z₁ + z₁) - z₀) + abelianKroneckerHom α t)).real E := by
          rw [sub_eq_add_neg]
          exact not_ne_iff.mp hneq
        change 0 < (kroneckerDisintegration μ π ((z₁ + z₁) - z₀)).real E'
        rw [heq_val, show ((z₁ + z₁) - z₀) + abelianKroneckerHom α t =
            (z₁ + z₁) + (abelianKroneckerHom α t - z₀) by abel]
        exact hz₁
    have hle := (measure_mono (μ := m) hsub).trans (measure_union_le _ _)
    rw [hpre_N0, add_zero] at hle
    exact lt_of_lt_of_le hpre_two_pos hle
  have hμ_preS : 0 < μ (π ⁻¹' S) := by
    rwa [← Measure.map_apply hπ.measurable hSm, hπ.map_eq]
  obtain ⟨φ, hφ_mono, hae_pairs⟩ :=
    exists_subseq_ae_isFolnerGeneric_kroneckerRelProd hπc hπe hπ hΨ hy₀
  have hae_supp := ae_exists_mem_support_kroneckerRelProd hπ z₀ hE'
  have hcomb_ae : ∀ᵐ y₁ ∂μ,
      IsFolnerGeneric (kroneckerRelProd μ π (π y₁ - z₀)) (Ψ ∘ φ) (y₀, y₁) ∧
      (0 < (kroneckerDisintegration μ π ((π y₁ + π y₁) - z₀)).real E' →
        ∃ y₂ ∈ E', (y₁, y₂) ∈ (kroneckerRelProd μ π (π y₁ - z₀)).support) :=
    hae_pairs.and hae_supp
  let Good : Set Y := {y₁ : Y |
    IsFolnerGeneric (kroneckerRelProd μ π (π y₁ - z₀)) (Ψ ∘ φ) (y₀, y₁) ∧
    (0 < (kroneckerDisintegration μ π ((π y₁ + π y₁) - z₀)).real E' →
      ∃ y₂ ∈ E', (y₁, y₂) ∈ (kroneckerRelProd μ π (π y₁ - z₀)).support)}
  have hGood_compl0 : μ {y₁ : Y | ¬ y₁ ∈ Good} = 0 := ae_iff.mp hcomb_ae
  have hne_inter : ((π ⁻¹' S) ∩ Good).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := μ) fun h0 ↦ hμ_preS.ne' ?_
    have hsub : π ⁻¹' S ⊆ ((π ⁻¹' S) ∩ Good) ∪ {y₁ : Y | ¬ y₁ ∈ Good} := fun y hy ↦ by
      rcases Classical.em (y ∈ Good) with hG | hnG
      · exact Or.inl ⟨hy, hG⟩
      · exact Or.inr hnG
    exact nonpos_iff_eq_zero.mp ((measure_mono (μ := μ) hsub).trans
      ((measure_union_le _ _).trans (by rw [h0, hGood_compl0, add_zero])))
  obtain ⟨y₁, hy₁S, hy₁_gen, hy₁_imp⟩ := hne_inter
  obtain ⟨y₂, hy₂E', hy₁y₂_supp⟩ := hy₁_imp hy₁S
  have hprogY : Dynamics.IsErdosProgression Γ y₀ y₁ y₂ :=
    isErdosProgression_of_isFolnerGeneric_mem_support (hΨ.comp hφ_mono) hy₁_gen hy₁y₂_supp
  have hprogX : Dynamics.IsErdosProgression Γ (p₁ y₀) (p₁ y₁) (p₁ y₂) :=
    hprogY.map p₁.continuous hp₁_eqv
  rw [hp₁_y₀] at hprogX
  have ht_mem : t +ᵥ p₁ y₂ ∈ E₀ := by
    have h1 : p₁ (t +ᵥ y₂) ∈ E₀ := hy₂E'
    rwa [hp₁_eqv t y₂] at h1
  exact ⟨p₁ y₁, p₁ y₂, t, ht_mem, hprogX⟩

end SymmetricSupportAndMain

end MeasureTheory
