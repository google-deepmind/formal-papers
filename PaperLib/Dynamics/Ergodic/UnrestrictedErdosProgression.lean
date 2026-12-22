module

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Dynamics.Ergodic.AbelianFolnerSpectral
public import PaperLib.Dynamics.Ergodic.ErdosProgression
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Dynamics.Ergodic.DilatedKronecker
import PaperLib.Dynamics.Ergodic.FurstenbergCorrespondence
import PaperLib.Dynamics.Ergodic.KroneckerDisintegration
import PaperLib.Dynamics.Ergodic.KroneckerGenericPairs
import Mathlib.Topology.Order.Compact

/-!
# Unrestricted Erdős Progressions and Joint Shift-Dilation Recurrence

This module develops the single-shift three-component symbolic ergodic machinery underlying the
shifted unrestricted sumset theorem of Kousek and Radić (2025):

1. **Constrained restricted-sumset extraction from Erdős progressions**
   (`PaperLib.Dynamics.exists_infinite_unrestricted_add_of_erdosProgression`): extracting an
   infinite subset `B ⊆ Γ` disjoint from a prescribed finite forbidden set `F₀` such that
   `b +ᵥ x₀ ∈ U₁` for all `b ∈ B` and `(b₁ + b₂) +ᵥ x₀ ∈ U₂` for all distinct `b₁, b₂ ∈ B`.
2. **Observable-maximizing ergodic Furstenberg correspondence**
   (`PaperLib.MeasureTheory.exists_ergodicVAdd_isFolnerGeneric_of_continuousMap`): given a
   continuous observable `f₀ : C(X, ℝ)` whose Følner averages along the orbit of `a` converge to
   `c`, constructing an ergodic `Γ`-invariant Borel probability measure `μ` with
   `c ≤ ∫ x, f₀ x ∂μ` together with a Følner sequence `Ψ` along which `a` is generic for `μ`.
3. **Doubling-coset Kronecker Erdős progression for triple clopen sets**
   (`PaperLib.MeasureTheory.exists_isErdosProgression_mem_and_shift_mem_of_measureReal_gt_two`):
   for an ergodic compact metrizable Borel `ℤ`-system `(X, μ₀)` with clopen sets `E, F₀, F₁`
   satisfying `2 < μ₀.real F₀ + μ₀.real F₁ + 2 * μ₀.real E` and a Følner-generic point `a`,
   producing `t ∈ {0, 1}` and a three-term `ℤ`-Erdős progression `(a, x₁, x₂)` with `x₁ ∈ F_t`
   and `(t : ℤ) +ᵥ x₂ ∈ E`.
4. **Joint symbolic encoding for lower natural density above `1 / 2`**
   (`PaperLib.MeasureTheory.exists_infinite_unrestricted_add_shift_of_lowerNaturalDensity_gt_half`):
   encoding `A ⊆ ℕ` simultaneously with `{n | 2 * n ∈ A}` and `{n | 2 * n + 1 ∈ A}` in
   `(BooleanShiftSpace ℤ)³` to obtain an infinite `B ⊆ ℕ≥1` and `t ≤ 1` with `B + B + t ⊆ A`.

## Main definitions

None (all results are formulated on canonical `Mathlib` and `PaperLib` carriers).

## Main results

- `PaperLib.Dynamics.exists_infinite_unrestricted_add_of_erdosProgression`
- `PaperLib.MeasureTheory.exists_ergodicVAdd_isFolnerGeneric_of_continuousMap`
- `PaperLib.MeasureTheory.exists_isErdosProgression_mem_and_shift_mem_of_measureReal_gt_two`
- `PaperLib.MeasureTheory.exists_infinite_unrestricted_add_shift_of_lowerNaturalDensity_gt_half`

## References

- Ioannis Kousek and Tristán Radić, *Infinite unrestricted sumsets of the form B + B in sets with
  large density*, Bulletin of the London Mathematical Society **57** (2025), no. 1, 48–68,
  Theorem 1.3.
- Bryna Kra, Joel Moreira, Florian K. Richter, and Donald Robertson, *Infinite sumsets in sets with
  positive density*, Journal of the American Mathematical Society **37** (2024), no. 3, 637–682.
-/

public section

universe u

open Filter Finset Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib

/-! ### 1. Constrained restricted-sumset extraction from Erdős progressions -/

namespace Dynamics

private noncomputable def constrainedProgressionStep {Γ X : Type*} [AddCommGroup Γ]
    [TopologicalSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X] {x₀ x₁ x₂ : X}
    (h : _root_.Dynamics.IsErdosProgression Γ x₀ x₁ x₂) {U₁ U₂ : Set X} (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (hx₁ : x₁ ∈ U₁) (hx₂ : x₂ ∈ U₂) {F₀ : Set Γ} (hF₀ : F₀.Finite) (k : ℕ)
    (prev : ∀ j, j < k → {b : Γ // b ∉ F₀ ∧ b +ᵥ x₀ ∈ U₁ ∧ b +ᵥ x₁ ∈ U₂}) :
    {b : Γ // b ∉ F₀ ∧ b +ᵥ x₀ ∈ U₁ ∧ b +ᵥ x₁ ∈ U₂} :=
  let V₁ : Set X := U₁ ∩ ⋂ j : Fin k, {x : X | (prev j.val j.isLt).val +ᵥ x ∈ U₂}
  have hV₁_open : IsOpen V₁ :=
    hU₁.inter (isOpen_iInter_of_finite fun (_ : Fin k) ↦ hU₂.preimage (continuous_const_vadd _))
  have hx₁V₁ : x₁ ∈ V₁ := ⟨hx₁, Set.mem_iInter.mpr fun j ↦ (prev j.val j.isLt).property.2.2⟩
  have hFk : (F₀ ∪ Set.range fun j : Fin k ↦ (prev j.val j.isLt).val).Finite :=
    hF₀.union (Set.finite_range _)
  have hex := (_root_.Dynamics.isErdosProgression_iff.mp h) (hV₁_open.mem_nhds hx₁V₁)
    (hU₂.mem_nhds hx₂) hFk
  ⟨Classical.choose hex,
    fun hmem ↦ (Classical.choose_spec hex).1 (Or.inl hmem),
    (Classical.choose_spec hex).2.1.1,
    (Classical.choose_spec hex).2.2⟩

/-- **Constrained extraction from a three-term Erdős progression**: if `(x₀, x₁, x₂)` is a
three-term `Γ`-Erdős progression, `U₁ ∋ x₁` and `U₂ ∋ x₂` are open sets, and `F₀ ⊆ Γ` is finite,
then there exists an infinite subset `B ⊆ Γ` disjoint from `F₀` such that `b +ᵥ x₀ ∈ U₁` for all
`b ∈ B` and `(b₁ + b₂) +ᵥ x₀ ∈ U₂` for all distinct `b₁, b₂ ∈ B`. -/
theorem exists_infinite_unrestricted_add_of_erdosProgression {Γ X : Type*} [AddCommGroup Γ]
    [TopologicalSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X] {x₀ x₁ x₂ : X}
    (h : _root_.Dynamics.IsErdosProgression Γ x₀ x₁ x₂) {U₁ U₂ : Set X} (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (hx₁ : x₁ ∈ U₁) (hx₂ : x₂ ∈ U₂) {F₀ : Set Γ} (hF₀ : F₀.Finite) :
    ∃ B : Set Γ, B.Infinite ∧ (∀ b ∈ B, b ∉ F₀) ∧ (∀ b ∈ B, b +ᵥ x₀ ∈ U₁) ∧
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → (b₁ + b₂) +ᵥ x₀ ∈ U₂ := by
  let seq : ℕ → {b : Γ // b ∉ F₀ ∧ b +ᵥ x₀ ∈ U₁ ∧ b +ᵥ x₁ ∈ U₂} :=
    Nat.lt_wfRel.wf.fix (constrainedProgressionStep h hU₁ hU₂ hx₁ hx₂ hF₀)
  have hseq_eq : ∀ k : ℕ,
      seq k = constrainedProgressionStep h hU₁ hU₂ hx₁ hx₂ hF₀ k (fun j _ ↦ seq j) :=
    fun k ↦ Nat.lt_wfRel.wf.fix_eq (constrainedProgressionStep h hU₁ hU₂ hx₁ hx₂ hF₀) k
  have hstep : ∀ {i k : ℕ}, i < k →
      (seq k).val ≠ (seq i).val ∧ ((seq i).val + (seq k).val) +ᵥ x₀ ∈ U₂ := fun {i k} hik ↦ by
    have heq := congrArg Subtype.val (hseq_eq k)
    dsimp only [constrainedProgressionStep] at heq
    let V₁ : Set X := U₁ ∩ ⋂ j : Fin k, {x : X | (seq j.val).val +ᵥ x ∈ U₂}
    have hV₁_open : IsOpen V₁ :=
      hU₁.inter (isOpen_iInter_of_finite fun (_ : Fin k) ↦ hU₂.preimage (continuous_const_vadd _))
    have hx₁V₁ : x₁ ∈ V₁ := ⟨hx₁, Set.mem_iInter.mpr fun j ↦ (seq j.val).property.2.2⟩
    have hFk : (F₀ ∪ Set.range fun j : Fin k ↦ (seq j.val).val).Finite :=
      hF₀.union (Set.finite_range _)
    have hspec := Classical.choose_spec
      ((_root_.Dynamics.isErdosProgression_iff.mp h) (hV₁_open.mem_nhds hx₁V₁) (hU₂.mem_nhds hx₂)
        hFk)
    rw [heq]
    refine ⟨fun h_eq ↦ hspec.1 (Or.inr ⟨⟨i, hik⟩, h_eq.symm⟩), ?_⟩
    have hmem := Set.mem_iInter.mp hspec.2.1.2 ⟨i, hik⟩
    simpa only [Set.mem_ofPred_eq, add_vadd] using hmem
  have hinj : Function.Injective (fun k : ℕ ↦ (seq k).val) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij.symm (hstep hlt).1
    · rfl
    · exact absurd hij (hstep hgt).1
  refine ⟨Set.range (fun k : ℕ ↦ (seq k).val), Set.infinite_range_of_injective hinj, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact (seq k).property.1
  · rintro _ ⟨k, rfl⟩; exact (seq k).property.2.1
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h0 ↦ hne (congrArg (fun k ↦ (seq k).val) h0)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hstep hlt).2
    · rw [add_comm]
      exact (hstep hgt).2

end Dynamics

/-! ### 2. Observable-maximizing ergodic Furstenberg correspondence -/

namespace MeasureTheory

/-- **Observable-maximizing ergodic correspondence with generic-point splicing**: on a compact
metrizable Borel `Γ`-space `X`, if the Følner averages of `f₀ : C(X, ℝ)` along the orbit of `a`
over a Følner sequence `Φ` converge to `c`, there exist an ergodic `Γ`-invariant Borel probability
measure `μ` on `X` and a Følner sequence `Ψ` such that `c ≤ ∫ x, f₀ x ∂μ` and `a` is generic for
`μ` along `Ψ`. -/
theorem exists_ergodicVAdd_isFolnerGeneric_of_continuousMap {Γ X : Type*} [AddCommGroup Γ]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X]
    (f₀ : C(X, ℝ)) (a : X) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) {c : ℝ}
    (hlim : Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ f₀ (γ +ᵥ a))) atTop (𝓝 c)) :
    ∃ (μ : Measure X) (Ψ : ℕ → Finset Γ),
      IsProbabilityMeasure μ ∧ ErgodicVAdd Γ X μ ∧ c ≤ ∫ x, f₀ x ∂μ ∧
        AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric μ Ψ a := by
  let Yset : Set X := closure (Set.range fun γ : Γ ↦ γ +ᵥ a)
  have hY_comp : CompactSpace Yset := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hY_maps : ∀ γ : Γ, MapsTo (γ +ᵥ ·) Yset Yset := fun γ ↦ by
    refine MapsTo.closure ?_ (continuous_const_vadd γ)
    rintro _ ⟨δ, rfl⟩; exact ⟨γ + δ, add_vadd γ δ a⟩
  let actY : AddAction Γ Yset :=
    { vadd := fun γ y ↦ ⟨γ +ᵥ y.val, hY_maps γ y.property⟩
      zero_vadd := fun y ↦ Subtype.ext (zero_vadd Γ y.val)
      add_vadd := fun γ₁ γ₂ y ↦ Subtype.ext (add_vadd γ₁ γ₂ y.val) }
  have hcontY : ContinuousConstVAdd Γ Yset :=
    ⟨fun γ ↦ ((continuous_const_vadd γ).comp continuous_subtypeVal).subtype_mk fun y ↦
      hY_maps γ y.property⟩
  let y₀ : Yset := ⟨a, subset_closure ⟨0, zero_vadd Γ a⟩⟩
  let g₀ : C(Yset, ℝ) := ⟨fun y ↦ f₀ y.val, f₀.continuous.comp continuous_subtypeVal⟩
  have hlim_Y : Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ g₀ (γ +ᵥ y₀))) atTop (𝓝 c) :=
    hlim.congr fun _ ↦ folnerSumAvg_congr fun _ _ ↦ rfl
  obtain ⟨νStar, hν_prob, hν_inv, hν_int⟩ :=
    exists_vaddInvariantMeasure_integral_eq_of_tendsto_folnerSumAvg y₀ g₀ c hΦ hlim_Y
  obtain ⟨μY, hμY_prob, hμY_erg, hμY_ge⟩ :=
    exists_ergodicVAdd_integral_ge (Γ := Γ) νStar g₀
  obtain ⟨φ, hφ_mono, hae_gen⟩ := exists_subseq_ae_isFolnerGeneric μY hΦ
  obtain ⟨yStar, hyStar_gen⟩ := hae_gen.exists
  let π : C(Yset, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let μ : Measure X := μY.map π
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff π.continuous.aemeasurable).mpr hμY_prob
  have hμ_erg : ErgodicVAdd Γ X μ := ErgodicVAdd.map π.continuous.measurable fun _ _ ↦ rfl
  have hμ_int : c ≤ ∫ x, f₀ x ∂μ := by
    rw [integral_map π.continuous.aemeasurable f₀.continuous.aestronglyMeasurable]
    exact (hν_int ▸ hμY_ge)
  obtain ⟨Ψ, hΨ_fol, ha_gen⟩ := exists_isFolnerSeq_isFolnerGeneric_of_mem_closure_orbit
    (hΦ.comp hφ_mono) (hyStar_gen.map π fun _ ↦ rfl) yStar.property
  exact ⟨μ, Ψ, hμ_prob, hμ_erg, hμ_int, hΨ_fol, ha_gen⟩

/-! ### 3. Doubling-coset Kronecker Erdős progression for triple clopen sets -/

private lemma measureReal_le_haar_support_disintegration {Γ Y : Type*} [AddCommGroup Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [AddAction Γ Y] {α : Γ →+ CountableTorus}
    {μ : Measure Y} [IsProbabilityMeasure μ] {π : Y → AbelianKroneckerGroup α}
    (hπ : IsAbelianKroneckerMap μ α π) {B : Set Y} (hB : MeasurableSet B) :
    μ.real B ≤ (abelianKroneckerHaar α).real
      {z | 0 < (kroneckerDisintegration μ π z).real B} := by
  let m := abelianKroneckerHaar α
  let W : Set (AbelianKroneckerGroup α) := {z | 0 < (kroneckerDisintegration μ π z).real B}
  have hWm : MeasurableSet W :=
    measurableSet_lt measurable_const
      (((kroneckerDisintegration μ π).measurable_coe hB).ennreal_toReal)
  have hdis_eq : μ B = ∫⁻ z, kroneckerDisintegration μ π z B ∂m := by
    have hpre : B = (fun y ↦ (π y, y)) ⁻¹' (Set.univ ×ˢ B) := by ext y; simp
    calc μ B = μ ((fun y ↦ (π y, y)) ⁻¹' (Set.univ ×ˢ B)) := by rw [← hpre]
      _ = ∫⁻ z, kroneckerDisintegration μ π z B ∂m := by
          rw [← Measure.map_apply (hπ.measurable.prodMk measurable_id')
            (MeasurableSet.univ.prod hB), hπ.map_prodMk_eq_compProd,
            Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ]
  have hle_enn : μ B ≤ m W := by
    rw [hdis_eq]
    calc ∫⁻ z, kroneckerDisintegration μ π z B ∂m
        ≤ ∫⁻ z, W.indicator (1 : AbelianKroneckerGroup α → ℝ≥0∞) z ∂m := by
          refine lintegral_mono fun z ↦ ?_
          by_cases hz : z ∈ W
          · simp only [Set.indicator_of_mem hz, Pi.one_apply]
            exact prob_le_one
          · simp only [Set.indicator_of_notMem hz]
            have h0 : (kroneckerDisintegration μ π z).real B ≤ 0 := not_lt.mp hz
            have h0' : (kroneckerDisintegration μ π z).real B = 0 :=
              le_antisymm h0 measureReal_nonneg
            have henn0 : kroneckerDisintegration μ π z B = 0 := by
              rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0'
              exact h0'.resolve_right (measure_ne_top _ _)
            rw [henn0]
      _ = m W := lintegral_indicator_one hWm
  exact ENNReal.toReal_mono (measure_ne_top m W) hle_enn

private lemma haar_doubling_shift_sum_eq (α : ℤ →+ CountableTorus)
    (z₀ : AbelianKroneckerGroup α) {W : Set (AbelianKroneckerGroup α)} (hW : MeasurableSet W) :
    (abelianKroneckerHaar α).real {z | (z + z) - z₀ ∈ W} +
      (abelianKroneckerHaar α).real {z | (z + z) - z₀ + abelianKroneckerHom α 1 ∈ W} =
      2 * (abelianKroneckerHaar α).real W := by
  let m := abelianKroneckerHaar α
  set α₁ : AbelianKroneckerGroup α := abelianKroneckerHom α 1
  have hsum := sum_map_nsmul_add_abelianKroneckerHaar α (k := 2) (by norm_num) (-z₀)
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by norm_num)] at hsum
  have hterm2 : m.map (fun s ↦ -z₀ + 2 • s + 2 • α₁) = m.map (fun s ↦ (s + s) - z₀) := by
    have hcomp : (fun s : AbelianKroneckerGroup α ↦ -z₀ + 2 • s + 2 • α₁) =
        (fun u ↦ (u + u) - z₀) ∘ (fun s ↦ s + α₁) := by
      funext s; simp only [Function.comp_apply, two_nsmul]; abel
    have hm1 : Measurable (fun u : AbelianKroneckerGroup α ↦ (u + u) - z₀) :=
      ((continuous_id.add continuous_id).sub continuous_const).measurable
    have hm2 : Measurable (fun s : AbelianKroneckerGroup α ↦ s + α₁) := measurable_add_const _
    rw [hcomp, ← Measure.map_map hm1 hm2, map_add_right_abelianKroneckerHaar]
  have hterm1 : m.map (fun s ↦ -z₀ + 2 • s + 1 • α₁) = m.map (fun s ↦ (s + s) - z₀ + α₁) := by
    congr 1; funext s; rw [two_nsmul, one_nsmul]; abel
  rw [hterm1, hterm2] at hsum
  have hW_eval := congrArg (fun ν : Measure (AbelianKroneckerGroup α) ↦ ν W) hsum
  rw [add_apply, smul_apply, smul_eq_mul] at hW_eval
  have hm0 : Measurable (fun s : AbelianKroneckerGroup α ↦ (s + s) - z₀) :=
    ((continuous_id.add continuous_id).sub continuous_const).measurable
  have hm1 : Measurable (fun s : AbelianKroneckerGroup α ↦ (s + s) - z₀ + α₁) :=
    (((continuous_id.add continuous_id).sub continuous_const).add continuous_const).measurable
  rw [Measure.map_apply hm1 hW, Measure.map_apply hm0 hW] at hW_eval
  have hreal := congrArg ENNReal.toReal hW_eval
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_mul] at hreal
  have h2 : ((2 : ℕ) : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2] at hreal
  change (m ((fun s ↦ (s + s) - z₀) ⁻¹' W)).toReal +
      (m ((fun s ↦ (s + s) - z₀ + α₁) ⁻¹' W)).toReal =
    2 * ((abelianKroneckerHaar α) W).toReal
  linarith

/-- **Doubling-coset Kronecker Erdős progression above total weight `2`**: for an ergodic compact
metrizable Borel `ℤ`-system `(X, μ₀)`, clopen sets `E, F₀, F₁ ⊆ X` satisfying
`2 < μ₀.real F₀ + μ₀.real F₁ + 2 * μ₀.real E`, and a point `a ∈ X` generic for `μ₀` along a Følner
sequence `Ψ₀`, there exist `t ∈ {0, 1}` and points `x₁, x₂ ∈ X` such that `x₁ ∈ F_t`,
`(t : ℤ) +ᵥ x₂ ∈ E`, and `(a, x₁, x₂)` is a three-term `ℤ`-Erdős progression. -/
theorem exists_isErdosProgression_mem_and_shift_mem_of_measureReal_gt_two {X : Type u}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction ℤ X] [ContinuousConstVAdd ℤ X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] [ErgodicVAdd ℤ X μ₀]
    {E F₀ F₁ : Set X} (hE : IsClopen E) (hF₀ : IsClopen F₀) (hF₁ : IsClopen F₁)
    (hgt : 2 < μ₀.real F₀ + μ₀.real F₁ + 2 * μ₀.real E)
    {Ψ₀ : ℕ → Finset ℤ} (hΨ₀ : AddCommGroup.IsFolnerSeq Ψ₀) {a : X}
    (ha : IsFolnerGeneric μ₀ Ψ₀ a) :
    ∃ (t : ℕ) (x₁ x₂ : X), t ≤ 1 ∧ (if t = 0 then x₁ ∈ F₀ else x₁ ∈ F₁) ∧
      (t : ℤ) +ᵥ x₂ ∈ E ∧ _root_.Dynamics.IsErdosProgression ℤ a x₁ x₂ := by
  obtain ⟨Y, tY, cY, mY, msY, bY, sbY, actY, cvY, μ, probY, ergY, p₁, α, π, Ψ, y₀,
      hp₁_eqv, hp₁_map, hπc, hπe, hπ, hΨ, hy₀, hp₁_y₀⟩ :=
    exists_continuous_kronecker_extension μ₀ hΨ₀ ha
  have _ : MeasurableConstVAdd ℤ Y := ⟨fun γ ↦ (continuous_const_vadd γ).measurable⟩
  have _ : (AddMonoidHom.range (nsmulAddMonoidHom (α := ℤ) 2)).FiniteIndex := by
    have hfin : Finite (ℤ ⧸ AddMonoidHom.range (nsmulAddMonoidHom (α := ℤ) 2)) := by
      let f : Bool → ℤ ⧸ AddMonoidHom.range (nsmulAddMonoidHom (α := ℤ) 2) :=
        fun b ↦ QuotientAddGroup.mk (if b then (1 : ℤ) else 0)
      refine Finite.of_surjective f fun q ↦ ?_
      obtain ⟨n, rfl⟩ := QuotientAddGroup.mk_surjective q
      refine ⟨decide (n % 2 = 1), ?_⟩
      rw [QuotientAddGroup.eq]
      refine ⟨n / 2, ?_⟩
      simp only [nsmulAddMonoidHom_apply, two_nsmul]
      by_cases hodd : n % 2 = 1 <;> simp [hodd] <;> omega
    exact ⟨AddSubgroup.index_ne_zero_of_finite⟩
  let m := abelianKroneckerHaar α
  let z₀ := π y₀
  set α₁ : AbelianKroneckerGroup α := abelianKroneckerHom α 1
  let E' : Set Y := p₁ ⁻¹' E
  let F₀' : Set Y := p₁ ⁻¹' F₀
  let F₁' : Set Y := p₁ ⁻¹' F₁
  have hE' : IsClopen E' := hE.preimage p₁.continuous
  have hF₀' : IsClopen F₀' := hF₀.preimage p₁.continuous
  have hF₁' : IsClopen F₁' := hF₁.preimage p₁.continuous
  have hE'm : MeasurableSet E' := hE'.isOpen.measurableSet
  have hF₀'m : MeasurableSet F₀' := hF₀'.isOpen.measurableSet
  have hF₁'m : MeasurableSet F₁' := hF₁'.isOpen.measurableSet
  have hμE' : μ.real E' = μ₀.real E := by
    rw [Measure.real, Measure.real,
      ← Measure.map_apply p₁.continuous.measurable hE.isOpen.measurableSet, hp₁_map]
  have hμF₀' : μ.real F₀' = μ₀.real F₀ := by
    rw [Measure.real, Measure.real,
      ← Measure.map_apply p₁.continuous.measurable hF₀.isOpen.measurableSet, hp₁_map]
  have hμF₁' : μ.real F₁' = μ₀.real F₁ := by
    rw [Measure.real, Measure.real,
      ← Measure.map_apply p₁.continuous.measurable hF₁.isOpen.measurableSet, hp₁_map]
  let W_E : Set (AbelianKroneckerGroup α) := {w | 0 < (kroneckerDisintegration μ π w).real E'}
  let W_F₀ : Set (AbelianKroneckerGroup α) := {z | 0 < (kroneckerDisintegration μ π z).real F₀'}
  let W_F₁ : Set (AbelianKroneckerGroup α) := {z | 0 < (kroneckerDisintegration μ π z).real F₁'}
  have hW_Em : MeasurableSet W_E :=
    measurableSet_lt measurable_const
      (((kroneckerDisintegration μ π).measurable_coe hE'm).ennreal_toReal)
  have hW_F₀m : MeasurableSet W_F₀ :=
    measurableSet_lt measurable_const
      (((kroneckerDisintegration μ π).measurable_coe hF₀'m).ennreal_toReal)
  have hW_F₁m : MeasurableSet W_F₁ :=
    measurableSet_lt measurable_const
      (((kroneckerDisintegration μ π).measurable_coe hF₁'m).ennreal_toReal)
  have hle_E : μ.real E' ≤ m.real W_E := measureReal_le_haar_support_disintegration hπ hE'm
  have hle_F₀ : μ.real F₀' ≤ m.real W_F₀ := measureReal_le_haar_support_disintegration hπ hF₀'m
  have hle_F₁ : μ.real F₁' ≤ m.real W_F₁ := measureReal_le_haar_support_disintegration hπ hF₁'m
  let V₀ : Set (AbelianKroneckerGroup α) := {z | (z + z) - z₀ ∈ W_E}
  let V₁ : Set (AbelianKroneckerGroup α) := {z | (z + z) - z₀ + α₁ ∈ W_E}
  have hV₀m : MeasurableSet V₀ :=
    hW_Em.preimage ((measurable_id.add measurable_id).sub_const z₀)
  have hV₁m : MeasurableSet V₁ :=
    hW_Em.preimage (((measurable_id.add measurable_id).sub_const z₀).add_const α₁)
  have hV_sum : m.real V₀ + m.real V₁ = 2 * m.real W_E :=
    haar_doubling_shift_sum_eq α z₀ hW_Em
  have hsum_gt : 2 < (m.real W_F₀ + m.real V₀) + (m.real W_F₁ + m.real V₁) := by linarith
  have hinter_pos : ∀ {A B : Set (AbelianKroneckerGroup α)},
      MeasurableSet B → 1 < m.real A + m.real B → 0 < m (A ∩ B) := fun {A B} hBm h1 ↦ by
    have hunion_le : m.real (A ∪ B) ≤ 1 := by
      calc m.real (A ∪ B) ≤ m.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have hinc : m.real (A ∪ B) + m.real (A ∩ B) = m.real A + m.real B :=
      measureReal_union_add_inter hBm
    have hpos_real : 0 < m.real (A ∩ B) := by linarith
    exact (ENNReal.toReal_pos_iff.mp hpos_real).1
  have hpick : ∃ t : ℕ, t ≤ 1 ∧
      let Ft' := if t = 0 then F₀' else F₁'
      let Vt := if t = 0 then V₀ else V₁
      0 < m ({z | 0 < (kroneckerDisintegration μ π z).real Ft'} ∩ Vt) := by
    by_cases h0 : 1 < m.real W_F₀ + m.real V₀
    · exact ⟨0, by norm_num, hinter_pos hV₀m h0⟩
    · refine ⟨1, le_rfl, ?_⟩
      simpa only [one_ne_zero, ↓reduceIte] using hinter_pos hV₁m (by linarith)
  obtain ⟨t, ht_le, hinter_pos⟩ := hpick
  let Ft : Set X := if t = 0 then F₀ else F₁
  let Ft' : Set Y := if t = 0 then F₀' else F₁'
  let Vt : Set (AbelianKroneckerGroup α) := if t = 0 then V₀ else V₁
  have hFt'_eq : Ft' = p₁ ⁻¹' Ft := by
    by_cases ht0 : t = 0 <;> simp [Ft, Ft', ht0, F₀', F₁']
  have hFt' : IsClopen Ft' := by
    by_cases ht0 : t = 0 <;> simp [Ft', ht0, hF₀', hF₁']
  have hFt'm : MeasurableSet Ft' := hFt'.isOpen.measurableSet
  let Et' : Set Y := ((t : ℤ) +ᵥ ·) ⁻¹' E'
  have hEt' : IsClopen Et' := hE'.preimage (continuous_const_vadd (t : ℤ))
  have hEt'm : MeasurableSet Et' := hEt'.isOpen.measurableSet
  have hae_vadd := hπ.ae_disintegration_real_vadd hE'm (t : ℤ)
  let N_eq : Set (AbelianKroneckerGroup α) :=
    {w | (kroneckerDisintegration μ π w).real Et' ≠
      (kroneckerDisintegration μ π (w + abelianKroneckerHom α (t : ℤ))).real E'}
  have hN_eq_m : MeasurableSet N_eq :=
    (measurableSet_eq_fun
      (((kroneckerDisintegration μ π).measurable_coe hEt'm).ennreal_toReal)
      ((((kroneckerDisintegration μ π).measurable_coe hE'm).ennreal_toReal).comp
        (measurable_add_const _))).compl
  have hmN_eq : m N_eq = 0 := ae_iff.mp hae_vadd
  have hpre_N0 : m {z | (z + z) - z₀ ∈ N_eq} = 0 := by
    have hmap_le := map_nsmul_abelianKroneckerHaar_le α (k := 2) (by norm_num) (-z₀)
    have hfun : (fun s : AbelianKroneckerGroup α ↦ -z₀ + 2 • s) = fun s ↦ (s + s) - z₀ := by
      funext s; rw [two_nsmul]; abel
    have hm_dbl : Measurable (fun s : AbelianKroneckerGroup α ↦ (s + s) - z₀) :=
      ((continuous_id.add continuous_id).sub continuous_const).measurable
    have hle := hmap_le N_eq
    rw [hfun, Measure.map_apply hm_dbl hN_eq_m, smul_apply, smul_eq_mul, hmN_eq,
      mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  let S_t : Set (AbelianKroneckerGroup α) :=
    {z | 0 < (kroneckerDisintegration μ π z).real Ft' ∧
      0 < (kroneckerDisintegration μ π ((z + z) - z₀)).real Et'}
  have hS_tm : MeasurableSet S_t :=
    (measurableSet_lt measurable_const
      (((kroneckerDisintegration μ π).measurable_coe hFt'm).ennreal_toReal)).inter
      (measurableSet_lt measurable_const
        ((((kroneckerDisintegration μ π).measurable_coe hEt'm).ennreal_toReal).comp
          ((measurable_id.add measurable_id).sub_const z₀)))
  have hmS_pos : 0 < m S_t := by
    have hsub : {z | 0 < (kroneckerDisintegration μ π z).real Ft'} ∩ Vt ⊆
        S_t ∪ {z | (z + z) - z₀ ∈ N_eq} := by
      intro z ⟨hzF, hzV⟩
      by_cases hneq : (z + z) - z₀ ∈ N_eq
      · exact Or.inr hneq
      · left
        refine ⟨hzF, ?_⟩
        have heq_val : (kroneckerDisintegration μ π ((z + z) - z₀)).real Et' =
            (kroneckerDisintegration μ π
              (((z + z) - z₀) + abelianKroneckerHom α (t : ℤ))).real E' :=
          not_ne_iff.mp hneq
        rw [heq_val]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht_le with rfl | rfl
        · simp only [Nat.cast_zero, map_zero, add_zero]
          exact hzV
        · simp only [Nat.cast_one]
          exact hzV
    have hle := (measure_mono (μ := m) hsub).trans (measure_union_le _ _)
    rw [hpre_N0, add_zero] at hle
    exact lt_of_lt_of_le hinter_pos hle
  let G_t : Set Y := Ft' ∩ π ⁻¹' S_t
  have hμG_pos : 0 < μ G_t := by
    have hdis_eq : μ G_t = ∫⁻ z in S_t, kroneckerDisintegration μ π z Ft' ∂m := by
      have hpre : G_t = (fun y ↦ (π y, y)) ⁻¹' (S_t ×ˢ Ft') := by ext y; simp [G_t, and_comm]
      rw [hpre, ← Measure.map_apply (hπ.measurable.prodMk measurable_id') (hS_tm.prod hFt'm),
        hπ.map_prodMk_eq_compProd, Measure.compProd_apply_prod hS_tm hFt'm]
    rw [hdis_eq]
    by_contra! h0
    have hlint0 : ∫⁻ z in S_t, kroneckerDisintegration μ π z Ft' ∂m = 0 :=
      nonpos_iff_eq_zero.mp h0
    rw [← lintegral_indicator hS_tm] at hlint0
    have hae0 := (lintegral_eq_zero_iff
      (((kroneckerDisintegration μ π).measurable_coe hFt'm).indicator hS_tm)).mp hlint0
    have hnull : m S_t = 0 := by
      refine measure_mono_null (s := S_t)
        (t := {z | S_t.indicator (fun w ↦ kroneckerDisintegration μ π w Ft') z ≠ 0}) ?_
        (ae_iff.mp hae0)
      intro z hzS
      simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hzS]
      exact (ENNReal.toReal_pos_iff.mp hzS.1).1.ne'
    exact hmS_pos.ne' hnull
  obtain ⟨φ, hφ_mono, hae_pairs⟩ :=
    exists_subseq_ae_isFolnerGeneric_kroneckerRelProd hπc hπe hπ hΨ hy₀
  have hae_supp := ae_exists_mem_support_kroneckerRelProd hπ z₀ hEt'
  have hcomb_ae : ∀ᵐ y₁ ∂μ,
      IsFolnerGeneric (kroneckerRelProd μ π (π y₁ - z₀)) (Ψ ∘ φ) (y₀, y₁) ∧
      (0 < (kroneckerDisintegration μ π ((π y₁ + π y₁) - z₀)).real Et' →
        ∃ y₂ ∈ Et', (y₁, y₂) ∈ (kroneckerRelProd μ π (π y₁ - z₀)).support) :=
    hae_pairs.and hae_supp
  let Good : Set Y := {y₁ : Y |
    IsFolnerGeneric (kroneckerRelProd μ π (π y₁ - z₀)) (Ψ ∘ φ) (y₀, y₁) ∧
    (0 < (kroneckerDisintegration μ π ((π y₁ + π y₁) - z₀)).real Et' →
      ∃ y₂ ∈ Et', (y₁, y₂) ∈ (kroneckerRelProd μ π (π y₁ - z₀)).support)}
  have hGood_compl0 : μ {y₁ : Y | ¬ y₁ ∈ Good} = 0 := ae_iff.mp hcomb_ae
  have hne_inter : (G_t ∩ Good).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := μ) fun h0 ↦ hμG_pos.ne' ?_
    have hsub : G_t ⊆ (G_t ∩ Good) ∪ {y₁ : Y | ¬ y₁ ∈ Good} := fun y hy ↦ by
      rcases Classical.em (y ∈ Good) with hG | hnG
      · exact Or.inl ⟨hy, hG⟩
      · exact Or.inr hnG
    exact nonpos_iff_eq_zero.mp ((measure_mono (μ := μ) hsub).trans
      ((measure_union_le _ _).trans (by rw [h0, hGood_compl0, add_zero])))
  obtain ⟨y₁, ⟨hy₁Ft', hy₁St⟩, hy₁_gen, hy₁_imp⟩ := hne_inter
  obtain ⟨y₂, hy₂Et', hy₁y₂_supp⟩ := hy₁_imp hy₁St.2
  have hprogY : _root_.Dynamics.IsErdosProgression ℤ y₀ y₁ y₂ :=
    isErdosProgression_of_isFolnerGeneric_mem_support (hΨ.comp hφ_mono) hy₁_gen hy₁y₂_supp
  have hprogX : _root_.Dynamics.IsErdosProgression ℤ a (p₁ y₁) (p₁ y₂) := by
    simpa only [hp₁_y₀] using hprogY.map p₁.continuous hp₁_eqv
  have hx₁_mem : if t = 0 then p₁ y₁ ∈ F₀ else p₁ y₁ ∈ F₁ := by
    have hmem : p₁ y₁ ∈ Ft := by
      rw [← Set.mem_preimage, ← hFt'_eq]
      exact hy₁Ft'
    by_cases ht0 : t = 0 <;> simpa [Ft, ht0] using hmem
  have hx₂_mem : (t : ℤ) +ᵥ p₁ y₂ ∈ E := by
    have h1 : p₁ ((t : ℤ) +ᵥ y₂) ∈ E := hy₂Et'
    rwa [hp₁_eqv (t : ℤ) y₂] at h1
  exact ⟨t, p₁ y₁, p₁ y₂, ht_le, hx₁_mem, hx₂_mem, hprogX⟩

/-! ### 4. Joint symbolic correspondence for lower natural density above `1 / 2` -/

private lemma isFolnerSeq_int_Icc_one_succ :
    AddCommGroup.IsFolnerSeq (fun N : ℕ ↦ Finset.Icc (1 : ℤ) (N + 1 : ℤ)) := by
  rw [AddCommGroup.isFolnerSeq_iff_card_inter_image]
  refine ⟨fun N ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, fun g ↦ ?_⟩
  have hcard : ∀ N : ℕ, (Finset.Icc (1 : ℤ) (N + 1 : ℤ)).card = N + 1 := fun N ↦ by
    rw [Int.card_Icc]; omega
  have hlower : ∀ᶠ N : ℕ in atTop,
      1 - (g.natAbs : ℝ) / ((N : ℝ) + 1) ≤
        ((Finset.Icc (1 : ℤ) (N + 1 : ℤ) ∩
          (Finset.Icc (1 : ℤ) (N + 1 : ℤ)).image (g + ·)).card : ℝ) /
          ((Finset.Icc (1 : ℤ) (N + 1 : ℤ)).card : ℝ) := by
    filter_upwards [eventually_ge_atTop g.natAbs] with N hN
    have hsub' : Finset.Icc (max 1 (1 + g)) (min (N + 1 : ℤ) (N + 1 + g)) ⊆
        Finset.Icc (1 : ℤ) (N + 1 : ℤ) ∩
          (Finset.Icc (1 : ℤ) (N + 1 : ℤ)).image (g + ·) := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx.1
      have hx2 : 1 + g ≤ x := le_trans (le_max_right _ _) hx.1
      have hx3 : x ≤ N + 1 := le_trans hx.2 (min_le_left _ _)
      have hx4 : x ≤ N + 1 + g := le_trans hx.2 (min_le_right _ _)
      exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hx3⟩,
        Finset.mem_image.mpr ⟨x - g, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩⟩
    have hcard_inter : N + 1 - g.natAbs ≤
        (Finset.Icc (1 : ℤ) (N + 1 : ℤ) ∩
          (Finset.Icc (1 : ℤ) (N + 1 : ℤ)).image (g + ·)).card := by
      have h1 := Finset.card_le_card hsub'
      rw [Int.card_Icc] at h1
      omega
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [hcard N, Nat.cast_add, Nat.cast_one]
    have hcast : ((N : ℝ) + 1 - (g.natAbs : ℝ)) ≤
        ((Finset.Icc (1 : ℤ) (N + 1 : ℤ) ∩
          (Finset.Icc (1 : ℤ) (N + 1 : ℤ)).image (g + ·)).card : ℝ) := by
      have hle : (N + 1 - g.natAbs : ℕ) + g.natAbs = N + 1 := Nat.sub_add_cancel (by omega)
      have hnat : ((N + 1 - g.natAbs : ℕ) : ℝ) ≤
          ((Finset.Icc (1 : ℤ) (N + 1 : ℤ) ∩
            (Finset.Icc (1 : ℤ) (N + 1 : ℤ)).image (g + ·)).card : ℝ) := by
        exact_mod_cast hcard_inter
      have hcast2 : ((N + 1 - g.natAbs : ℕ) : ℝ) + (g.natAbs : ℝ) = (N : ℝ) + 1 := by
        exact_mod_cast hle
      linarith
    have hdiv : ((N : ℝ) + 1 - (g.natAbs : ℝ)) / ((N : ℝ) + 1) ≤
        ((Finset.Icc (1 : ℤ) (N + 1 : ℤ) ∩
          (Finset.Icc (1 : ℤ) (N + 1 : ℤ)).image (g + ·)).card : ℝ) / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_right hcast hpos.le
    rw [sub_div, div_self hpos.ne'] at hdiv
    exact hdiv
  have hupper : ∀ N : ℕ,
      ((Finset.Icc (1 : ℤ) (N + 1 : ℤ) ∩
        (Finset.Icc (1 : ℤ) (N + 1 : ℤ)).image (g + ·)).card : ℝ) /
        ((Finset.Icc (1 : ℤ) (N + 1 : ℤ)).card : ℝ) ≤ 1 := fun N ↦ by
    have hle : (Finset.Icc (1 : ℤ) (N + 1 : ℤ) ∩
        (Finset.Icc (1 : ℤ) (N + 1 : ℤ)).image (g + ·)).card ≤
        (Finset.Icc (1 : ℤ) (N + 1 : ℤ)).card :=
      Finset.card_le_card Finset.inter_subset_left
    have hpos : (0 : ℝ) < ((Finset.Icc (1 : ℤ) (N + 1 : ℤ)).card : ℝ) := by
      rw [hcard N]; positivity
    exact (div_le_one hpos).mpr (by exact_mod_cast hle)
  have hlim_low : Tendsto (fun N : ℕ ↦ 1 - (g.natAbs : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (g.natAbs : ℝ) * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
      have hmul := (tendsto_const_nhds (x := (g.natAbs : ℝ))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_zero] using hmul
    have hsub : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (g.natAbs : ℝ) * (1 / ((N : ℝ) + 1)))
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
    simpa only [sub_zero, mul_one_div] using hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlower
    (Eventually.of_forall hupper)

private lemma prefixCardIcc_two_mul_le (A : Set ℕ) (M : ℕ) :
    _root_.Dynamics.prefixCardIcc A (2 * M) ≤
      1 + _root_.Dynamics.prefixCardIcc {n : ℕ | 2 * n ∈ A} M +
        _root_.Dynamics.prefixCardIcc {n : ℕ | 2 * n + 1 ∈ A} M := by
  classical
  let A₀ : Set ℕ := {n : ℕ | 2 * n ∈ A}
  let A₁ : Set ℕ := {n : ℕ | 2 * n + 1 ∈ A}
  have hcard : ∀ (S : Set ℕ) (K : ℕ),
      _root_.Dynamics.prefixCardIcc S K = ((Finset.Icc 1 K).filter (· ∈ S)).card := fun S K ↦ by
    rw [_root_.Dynamics.prefixCardIcc_def]
    have hset : S ∩ Set.Icc 1 K = (((Finset.Icc 1 K).filter (· ∈ S)) : Set ℕ) := by
      ext m; simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_Icc]; tauto
    rw [hset, Set.ncard_coe_finset]
  rw [hcard A (2 * M), hcard A₀ M, hcard A₁ M]
  let S_all := (Finset.Icc 1 (2 * M)).filter (· ∈ A)
  let S_even := S_all.filter (fun m ↦ m % 2 = 0)
  let S_odd_gt := S_all.filter (fun m ↦ m % 2 = 1 ∧ 1 < m)
  let S_one := S_all.filter (fun m ↦ m = 1)
  have hsub_union : S_all ⊆ S_one ∪ (S_even ∪ S_odd_gt) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    rcases eq_or_lt_of_le hm1 with rfl | hgt
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, rfl⟩)
    · rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hev⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hodd, hgt⟩))
  have h1_le : S_one.card ≤ 1 := by
    calc S_one.card ≤ ({1} : Finset ℕ).card :=
          Finset.card_le_card fun m hm ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp hm).2
      _ = 1 := Finset.card_singleton 1
  have heven_le : S_even.card ≤ ((Finset.Icc 1 M).filter (· ∈ A₀)).card := by
    refine Finset.card_le_card_of_injOn (fun m ↦ m / 2) ?_ ?_
    · intro m hm
      obtain ⟨hmall, hmod⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmIcc, hmA⟩ := Finset.mem_filter.mp hmall
      obtain ⟨hm1, hm2M⟩ := Finset.mem_Icc.mp hmIcc
      dsimp only
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
      change 2 * (m / 2) ∈ A
      rwa [show 2 * (m / 2) = m by omega]
    · intro m₁ hm₁ m₂ hm₂ hdiv
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      dsimp only at hdiv
      omega
  have hodd_le : S_odd_gt.card ≤ ((Finset.Icc 1 M).filter (· ∈ A₁)).card := by
    refine Finset.card_le_card_of_injOn (fun m ↦ m / 2) ?_ ?_
    · intro m hm
      obtain ⟨hmall, hmod, hgt⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmIcc, hmA⟩ := Finset.mem_filter.mp hmall
      obtain ⟨_, hm2M⟩ := Finset.mem_Icc.mp hmIcc
      dsimp only
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
      change 2 * (m / 2) + 1 ∈ A
      rwa [show 2 * (m / 2) + 1 = m by omega]
    · intro m₁ hm₁ m₂ hm₂ hdiv
      have h1 := (Finset.mem_filter.mp hm₁).2.1
      have h2 := (Finset.mem_filter.mp hm₂).2.1
      dsimp only at hdiv
      omega
  have htot : S_all.card ≤ S_one.card + (S_even.card + S_odd_gt.card) :=
    (Finset.card_le_card hsub_union).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  change S_all.card ≤ 1 + ((Finset.Icc 1 M).filter (· ∈ A₀)).card +
    ((Finset.Icc 1 M).filter (· ∈ A₁)).card
  omega

private lemma folnerRelDensity_int_Icc_of_nat (S : Set ℕ) (M : ℕ) :
    AddCommGroup.folnerRelDensity (Finset.Icc (1 : ℤ) (M : ℤ))
      ((fun n : ℕ ↦ (n : ℤ)) '' S) =
      (_root_.Dynamics.prefixCardIcc S M : ℝ) / (M : ℝ) := by
  classical
  rw [AddCommGroup.folnerRelDensity_eq_card_filter_div, _root_.Dynamics.prefixCardIcc_def]
  have hcard_int : (Finset.Icc (1 : ℤ) (M : ℤ)).card = M := by
    rw [Int.card_Icc]; omega
  have hcard_num : ((Finset.Icc (1 : ℤ) (M : ℤ)).filter
      (· ∈ (fun n : ℕ ↦ (n : ℤ)) '' S)).card = (S ∩ Set.Icc 1 M).ncard := by
    have hset : S ∩ Set.Icc 1 M = (((Finset.Icc 1 M).filter (· ∈ S)) : Set ℕ) := by
      ext m; simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_Icc]; tauto
    rw [hset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun x _ ↦ x.toNat) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxIcc, n, hnS, rfl⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_Icc] at hxIcc
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simpa using hnS
    · intro x₁ hx₁ x₂ hx₂ hto
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx₁).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx₂).1).1
      omega
    · intro n hn
      obtain ⟨hnIcc, hnS⟩ := Finset.mem_filter.mp hn
      rw [Finset.mem_Icc] at hnIcc
      exact ⟨(n : ℤ), Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨n, hnS, rfl⟩⟩, by simp⟩
  rw [hcard_int, hcard_num]

/-- **Shifted unrestricted sumsets via joint symbolic correspondence** (Kousek and Radić 2025,
*Bull. Lond. Math. Soc.* 57(1), 48–68, Theorem 1.3): if `A ⊆ ℕ` has lower natural density strictly
greater than `1 / 2`, then there exist an infinite subset `B ⊆ {n : ℕ | 1 ≤ n}` and a shift
`t ≤ 1` such that `b₁ + b₂ + t ∈ A` for all `b₁, b₂ ∈ B`. -/
theorem exists_infinite_unrestricted_add_shift_of_lowerNaturalDensity_gt_half {A : Set ℕ}
    (hA : (1 : ℝ) / 2 <
      Filter.liminf (fun N : ℕ ↦ (_root_.Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧
      ∃ t : ℕ, t ≤ 1 ∧ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ + b₂ + t ∈ A := by
  let d : ℝ := Filter.liminf
    (fun N : ℕ ↦ (_root_.Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop
  let c : ℝ := (1 / 2 + d) / 2
  have hc_gt : (1 : ℝ) / 2 < c := by dsimp only [c]; linarith
  have hc_lt : c < d := by dsimp only [c]; linarith
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (_root_.Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) :=
    Filter.isBoundedUnder_of ⟨0, _root_.Dynamics.prefixCardIcc_div_nonneg A⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hc_lt hbdd)
  let A₀ : Set ℕ := {n : ℕ | 2 * n ∈ A}
  let A₁ : Set ℕ := {n : ℕ | 2 * n + 1 ∈ A}
  let Az : Set ℤ := (fun n : ℕ ↦ (n : ℤ)) '' A
  let A₀z : Set ℤ := (fun n : ℕ ↦ (n : ℤ)) '' A₀
  let A₁z : Set ℤ := (fun n : ℕ ↦ (n : ℤ)) '' A₁
  let BS := _root_.Dynamics.BooleanShiftSpace ℤ
  let X := BS × (BS × BS)
  let _ : AddAction ℤ X := inferInstance
  let _ : ContinuousConstVAdd ℤ X := inferInstance
  let a : X := (_root_.Dynamics.BooleanShiftSpace.ofSet Az,
    (_root_.Dynamics.BooleanShiftSpace.ofSet A₀z, _root_.Dynamics.BooleanShiftSpace.ofSet A₁z))
  let E : Set X := Prod.fst ⁻¹' _root_.Dynamics.BooleanShiftSpace.originCylinder ℤ
  let F₀ : Set X := (Prod.fst ∘ Prod.snd) ⁻¹' _root_.Dynamics.BooleanShiftSpace.originCylinder ℤ
  let F₁ : Set X := (Prod.snd ∘ Prod.snd) ⁻¹' _root_.Dynamics.BooleanShiftSpace.originCylinder ℤ
  have hE : IsClopen E :=
    (_root_.Dynamics.BooleanShiftSpace.isClopen_originCylinder (Γ := ℤ)).preimage continuous_fst
  have hF₀ : IsClopen F₀ :=
    (_root_.Dynamics.BooleanShiftSpace.isClopen_originCylinder (Γ := ℤ)).preimage
      (continuous_fst.comp continuous_snd)
  have hF₁ : IsClopen F₁ :=
    (_root_.Dynamics.BooleanShiftSpace.isClopen_originCylinder (Γ := ℤ)).preimage
      (continuous_snd.comp continuous_snd)
  have hcont_ind : ∀ {S : Set X}, IsClopen S → Continuous (S.indicator fun _ ↦ (1 : ℝ)) :=
    fun {S} hS ↦ by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ S
      · exact (continuousAt_const (y := (1 : ℝ))).congr
          (Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy ↦ by
            simp [Set.indicator_of_mem hy])
      · exact (continuousAt_const (y := (0 : ℝ))).congr
          (Filter.eventually_of_mem (hS.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ by
            simp [Set.indicator_of_notMem hy])
  let indE : C(X, ℝ) := ⟨E.indicator fun _ ↦ (1 : ℝ), hcont_ind hE⟩
  let indF₀ : C(X, ℝ) := ⟨F₀.indicator fun _ ↦ (1 : ℝ), hcont_ind hF₀⟩
  let indF₁ : C(X, ℝ) := ⟨F₁.indicator fun _ ↦ (1 : ℝ), hcont_ind hF₁⟩
  let f₀ : C(X, ℝ) :=
    ⟨fun x ↦ indF₀ x + indF₁ x + 2 * indE x,
      (indF₀.continuous.add indF₁.continuous).add (continuous_const.mul indE.continuous)⟩
  let Φ : ℕ → Finset ℤ := fun N ↦ Finset.Icc (1 : ℤ) (N + 1 : ℤ)
  have hΦ : AddCommGroup.IsFolnerSeq Φ := isFolnerSeq_int_Icc_one_succ
  let s : ℕ → ℝ := fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ f₀ (γ +ᵥ a))
  have hs_eq : ∀ N : ℕ, s N =
      (_root_.Dynamics.prefixCardIcc A₀ (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ) +
      (_root_.Dynamics.prefixCardIcc A₁ (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ) +
      2 * ((_root_.Dynamics.prefixCardIcc A (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ)) := fun N ↦ by
    have hE_ret : ∀ γ : ℤ, indE (γ +ᵥ a) = Az.indicator (fun _ ↦ (1 : ℝ)) γ := fun γ ↦ by
      have hiff : γ +ᵥ a ∈ E ↔ γ ∈ Az := by
        change γ +ᵥ _root_.Dynamics.BooleanShiftSpace.ofSet Az ∈
            _root_.Dynamics.BooleanShiftSpace.originCylinder ℤ ↔ γ ∈ Az
        have hset := _root_.Dynamics.BooleanShiftSpace.setOf_vadd_ofSet_mem_originCylinder Az
        exact Set.ext_iff.mp hset γ
      by_cases hγ : γ ∈ Az <;> simp [indE, hiff, hγ]
    have hF₀_ret : ∀ γ : ℤ, indF₀ (γ +ᵥ a) = A₀z.indicator (fun _ ↦ (1 : ℝ)) γ := fun γ ↦ by
      have hiff : γ +ᵥ a ∈ F₀ ↔ γ ∈ A₀z := by
        change γ +ᵥ _root_.Dynamics.BooleanShiftSpace.ofSet A₀z ∈
            _root_.Dynamics.BooleanShiftSpace.originCylinder ℤ ↔ γ ∈ A₀z
        have hset := _root_.Dynamics.BooleanShiftSpace.setOf_vadd_ofSet_mem_originCylinder A₀z
        exact Set.ext_iff.mp hset γ
      by_cases hγ : γ ∈ A₀z <;> simp [indF₀, hiff, hγ]
    have hF₁_ret : ∀ γ : ℤ, indF₁ (γ +ᵥ a) = A₁z.indicator (fun _ ↦ (1 : ℝ)) γ := fun γ ↦ by
      have hiff : γ +ᵥ a ∈ F₁ ↔ γ ∈ A₁z := by
        change γ +ᵥ _root_.Dynamics.BooleanShiftSpace.ofSet A₁z ∈
            _root_.Dynamics.BooleanShiftSpace.originCylinder ℤ ↔ γ ∈ A₁z
        have hset := _root_.Dynamics.BooleanShiftSpace.setOf_vadd_ofSet_mem_originCylinder A₁z
        exact Set.ext_iff.mp hset γ
      by_cases hγ : γ ∈ A₁z <;> simp [indF₁, hiff, hγ]
    have hΦ_cast : Φ N = Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ) := by
      simp [Φ]
    dsimp only [s, f₀, ContinuousMap.coe_mk]
    rw [folnerSumAvg_add, folnerSumAvg_add,
      show (fun γ : ℤ ↦ (2 : ℝ) * indE (γ +ᵥ a)) = fun γ ↦ (2 : ℝ) • indE (γ +ᵥ a) from rfl,
      folnerSumAvg_smul, smul_eq_mul,
      folnerSumAvg_congr (fun γ _ ↦ hF₀_ret γ),
      folnerSumAvg_congr (fun γ _ ↦ hF₁_ret γ),
      folnerSumAvg_congr (fun γ _ ↦ hE_ret γ),
      folnerSumAvg_indicator_one, folnerSumAvg_indicator_one, folnerSumAvg_indicator_one,
      hΦ_cast, folnerRelDensity_int_Icc_of_nat, folnerRelDensity_int_Icc_of_nat,
      folnerRelDensity_int_Icc_of_nat]
  have hs_mem : ∀ N : ℕ, s N ∈ Set.Icc (0 : ℝ) 4 := fun N ↦ by
    rw [hs_eq N]
    have h0 := _root_.Dynamics.prefixCardIcc_div_nonneg A₀ (N + 1)
    have h1 := _root_.Dynamics.prefixCardIcc_div_nonneg A₁ (N + 1)
    have h2 := _root_.Dynamics.prefixCardIcc_div_nonneg A (N + 1)
    have u0 := _root_.Dynamics.prefixCardIcc_div_le_one A₀ (N + 1)
    have u1 := _root_.Dynamics.prefixCardIcc_div_le_one A₁ (N + 1)
    have u2 := _root_.Dynamics.prefixCardIcc_div_le_one A (N + 1)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hs_mem
  have hs_low : ∀ᶠ N : ℕ in atTop, 4 * c - 1 / ((N : ℝ) + 1) ≤ s N := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hM : N₀ ≤ N + 1 := by omega
    have h2M : N₀ ≤ 2 * (N + 1) := by omega
    have hd1 : c < (_root_.Dynamics.prefixCardIcc A (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ) := hN₀ _ hM
    have hd2 : c < (_root_.Dynamics.prefixCardIcc A (2 * (N + 1)) : ℝ) /
        ((2 * (N + 1) : ℕ) : ℝ) := hN₀ _ h2M
    have hcnt : (_root_.Dynamics.prefixCardIcc A (2 * (N + 1)) : ℝ) ≤
        1 + (_root_.Dynamics.prefixCardIcc A₀ (N + 1) : ℝ) +
          (_root_.Dynamics.prefixCardIcc A₁ (N + 1) : ℝ) := by
      exact_mod_cast prefixCardIcc_two_mul_le A (N + 1)
    have hMpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hcnt_div : 2 * ((_root_.Dynamics.prefixCardIcc A (2 * (N + 1)) : ℝ) /
        ((2 * (N + 1) : ℕ) : ℝ)) - 1 / ((N + 1 : ℕ) : ℝ) ≤
        (_root_.Dynamics.prefixCardIcc A₀ (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ) +
          (_root_.Dynamics.prefixCardIcc A₁ (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      have hcast2 : ((2 * (N + 1) : ℕ) : ℝ) = 2 * ((N + 1 : ℕ) : ℝ) := by push_cast; ring
      have hmul_cancel :
          2 * ((_root_.Dynamics.prefixCardIcc A (2 * (N + 1)) : ℝ) /
            ((2 * (N + 1) : ℕ) : ℝ)) =
            (_root_.Dynamics.prefixCardIcc A (2 * (N + 1)) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
        rw [hcast2]; field_simp
      rw [hmul_cancel]
      have hdiv := div_le_div_of_nonneg_right hcnt hMpos.le
      rw [add_div, add_div] at hdiv
      linarith
    rw [hs_eq N]
    have hcastN : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcastN] at hcnt_div hd1 ⊢
    linarith
  have hL_ge : 4 * c ≤ L := by
    have hlow_sub : ∀ᶠ k : ℕ in atTop, 4 * c - 1 / ((φ k : ℝ) + 1) ≤ s (φ k) :=
      hφ_mono.tendsto_atTop.eventually hs_low
    have hlim_l : Tendsto (fun k : ℕ ↦ 4 * c - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (4 * c)) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    exact le_of_tendsto_of_tendsto hlim_l hφ_lim hlow_sub
  have hL_gt : 2 < L := by linarith
  obtain ⟨μ₀, Ψ₀, hμ₀_prob, hμ₀_erg, hμ₀_int, hΨ₀_fol, ha_gen⟩ :=
    exists_ergodicVAdd_isFolnerGeneric_of_continuousMap f₀ a (hΦ.comp hφ_mono) hφ_lim
  have hint_eq : ∫ x, f₀ x ∂μ₀ = μ₀.real F₀ + μ₀.real F₁ + 2 * μ₀.real E := by
    have hiF₀ : Integrable (fun x ↦ indF₀ x) μ₀ :=
      indF₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiF₁ : Integrable (fun x ↦ indF₁ x) μ₀ :=
      indF₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiE : Integrable (fun x ↦ indE x) μ₀ :=
      indE.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi01 : Integrable (fun x ↦ indF₀ x + indF₁ x) μ₀ := hiF₀.add hiF₁
    have hi2E : Integrable (fun x ↦ (2 : ℝ) * indE x) μ₀ := hiE.const_mul 2
    change ∫ x, ((indF₀ x + indF₁ x) + 2 * indE x) ∂μ₀ = _
    rw [integral_add hi01 hi2E, integral_add hiF₀ hiF₁, integral_const_mul]
    have h1 : ∫ x, indF₀ x ∂μ₀ = μ₀.real F₀ := by
      change ∫ x, F₀.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ = _
      rw [integral_indicator_const (1 : ℝ) hF₀.isOpen.measurableSet, smul_eq_mul, mul_one]
    have h2 : ∫ x, indF₁ x ∂μ₀ = μ₀.real F₁ := by
      change ∫ x, F₁.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ = _
      rw [integral_indicator_const (1 : ℝ) hF₁.isOpen.measurableSet, smul_eq_mul, mul_one]
    have h3 : ∫ x, indE x ∂μ₀ = μ₀.real E := by
      change ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ = _
      rw [integral_indicator_const (1 : ℝ) hE.isOpen.measurableSet, smul_eq_mul, mul_one]
    rw [h1, h2, h3]
  have hgt2 : 2 < μ₀.real F₀ + μ₀.real F₁ + 2 * μ₀.real E := by linarith
  obtain ⟨t, x₁, x₂, ht_le, hx₁_mem, hx₂_mem, hprog⟩ :=
    exists_isErdosProgression_mem_and_shift_mem_of_measureReal_gt_two μ₀ hE hF₀ hF₁ hgt2 hΨ₀_fol
      ha_gen
  let U₁ : Set X := if t = 0 then F₀ else F₁
  let U₂ : Set X := ((t : ℤ) +ᵥ ·) ⁻¹' E
  have hU₁ : IsOpen U₁ := by by_cases ht0 : t = 0 <;> simp [U₁, ht0, hF₀.isOpen, hF₁.isOpen]
  have hU₂ : IsOpen U₂ := hE.isOpen.preimage (continuous_const_vadd (t : ℤ))
  have hx₁U₁ : x₁ ∈ U₁ := by by_cases ht0 : t = 0 <;> simpa [U₁, ht0] using hx₁_mem
  obtain ⟨Bz, hBz_inf, hBz_ne0, hBz_U₁, hBz_sum⟩ :=
    Dynamics.exists_infinite_unrestricted_add_of_erdosProgression hprog hU₁ hU₂ hx₁U₁ hx₂_mem
      (Set.finite_singleton (0 : ℤ))
  have hBz_in_At : ∀ g ∈ Bz, ∃ n : ℕ, 1 ≤ n ∧ (n : ℤ) = g ∧ 2 * n + t ∈ A := fun g hg ↦ by
    have hgU₁ := hBz_U₁ g hg
    have hg0 : g ≠ 0 := fun h0 ↦ hBz_ne0 g hg (Set.mem_singleton_iff.mpr h0)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht_le with rfl | rfl
    · have hgA₀ : g ∈ A₀z := by
        have hmem : g +ᵥ _root_.Dynamics.BooleanShiftSpace.ofSet A₀z ∈
            _root_.Dynamics.BooleanShiftSpace.originCylinder ℤ := hgU₁
        have hset := _root_.Dynamics.BooleanShiftSpace.setOf_vadd_ofSet_mem_originCylinder A₀z
        exact (Set.ext_iff.mp hset g).mp hmem
      obtain ⟨n, hnA₀, hng⟩ := hgA₀
      dsimp only at hng
      subst hng
      have hn1 : 1 ≤ n := by omega
      exact ⟨n, hn1, rfl, by simpa only [add_zero] using show 2 * n ∈ A from hnA₀⟩
    · have hgA₁ : g ∈ A₁z := by
        have hmem : g +ᵥ _root_.Dynamics.BooleanShiftSpace.ofSet A₁z ∈
            _root_.Dynamics.BooleanShiftSpace.originCylinder ℤ := hgU₁
        have hset := _root_.Dynamics.BooleanShiftSpace.setOf_vadd_ofSet_mem_originCylinder A₁z
        exact (Set.ext_iff.mp hset g).mp hmem
      obtain ⟨n, hnA₁, hng⟩ := hgA₁
      dsimp only at hng
      subst hng
      have hn1 : 1 ≤ n := by omega
      exact ⟨n, hn1, rfl, hnA₁⟩
  let B : Set ℕ := {n : ℕ | (n : ℤ) ∈ Bz}
  have hB_img : (fun n : ℕ ↦ (n : ℤ)) '' B = Bz := by
    ext g
    constructor
    · rintro ⟨n, hn, rfl⟩; exact hn
    · intro hg
      obtain ⟨n, _, rfl, _⟩ := hBz_in_At g hg
      exact ⟨n, hg, rfl⟩
  have hB_inf : B.Infinite := fun hfin ↦ hBz_inf (hB_img ▸ hfin.image _)
  refine ⟨B, hB_inf, ?_, t, ht_le, ?_⟩
  · intro b hb
    obtain ⟨n, hn1, hnb, _⟩ := hBz_in_At (b : ℤ) hb
    omega
  · intro b₁ hb₁ b₂ hb₂
    by_cases heq : b₁ = b₂
    · subst heq
      obtain ⟨n, _, hnb, hmem⟩ := hBz_in_At (b₁ : ℤ) hb₁
      have hnb' : n = b₁ := by exact_mod_cast hnb
      rw [hnb'] at hmem
      rwa [show b₁ + b₁ + t = 2 * b₁ + t by ring]
    · have hne : (b₁ : ℤ) ≠ (b₂ : ℤ) := fun h ↦ heq (by exact_mod_cast h)
      have hret : ((b₁ : ℤ) + (b₂ : ℤ)) +ᵥ a ∈ U₂ := hBz_sum (b₁ : ℤ) hb₁ (b₂ : ℤ) hb₂ hne
      have hmemE : ((b₁ + b₂ + t : ℕ) : ℤ) +ᵥ a ∈ E := by
        have hret' : (t : ℤ) +ᵥ (((b₁ : ℤ) + (b₂ : ℤ)) +ᵥ a) ∈ E := hret
        rw [← add_vadd] at hret'
        rwa [show ((b₁ + b₂ + t : ℕ) : ℤ) = (t : ℤ) + ((b₁ : ℤ) + (b₂ : ℤ)) by push_cast; ring]
      have hmemAz : ((b₁ + b₂ + t : ℕ) : ℤ) ∈ Az := by
        have hmem : ((b₁ + b₂ + t : ℕ) : ℤ) +ᵥ _root_.Dynamics.BooleanShiftSpace.ofSet Az ∈
            _root_.Dynamics.BooleanShiftSpace.originCylinder ℤ := hmemE
        have hset := _root_.Dynamics.BooleanShiftSpace.setOf_vadd_ofSet_mem_originCylinder Az
        exact (Set.ext_iff.mp hset _).mp hmem
      obtain ⟨m, hmA, hmeq⟩ := hmemAz
      dsimp only at hmeq
      have hm : m = b₁ + b₂ + t := by exact_mod_cast hmeq
      rwa [← hm]

end MeasureTheory

end PaperLib
