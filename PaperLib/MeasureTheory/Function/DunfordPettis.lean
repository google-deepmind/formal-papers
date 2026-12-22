module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.MeasureTheory.Function.L1Space.WeakCompact

import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Dunford–Pettis Weak Compactness Theorem in `L¹(μ)`

This module establishes the Dunford–Pettis characterization of relatively weakly compact sequences
in `L¹(μ)` on an arbitrary measure space `(α, μ)` under standard Lean axioms.

A family `(fᵢ)_{i ∈ ι}` of functions `α → E` into a normed additive commutative group is
*uniformly integrable* (`MeasureTheory.IsL1UniformIntegrable`) if `supᵢ ∫_A ‖fᵢ‖ dμ → 0` as
`μ(A) → 0`, and *tight* (`MeasureTheory.IsL1Tight`) if for every `ε > 0` there exists a
measurable set `E₀` of finite measure with `supᵢ ∫_{E₀ᶜ} ‖fᵢ‖ dμ < ε`.

For a sequence `(uₙ)` in `L¹(μ; ℝ)`:
1. Weak convergence `uₙ ⇀ v` implies convergence of set integrals `∫_A uₙ dμ → ∫_A v dμ` for
   every measurable set `A` (re-exported from `TauCeti` via
   `MeasureTheory.Lp.tendsto_setIntegral_of_tendsto_toWeakSpace`), and conversely convergence of set
   integrals together with `L¹`-boundedness, uniform integrability, and tightness implies weak
   convergence `uₙ ⇀ v` (`MeasureTheory.Lp.tendsto_toWeakSpace_one_of_forall_setIntegral`).
2. **Dunford–Pettis Theorem** (`MeasureTheory.Lp.isCompact_closure_toWeakSpace_range_iff`): the
   weak closure of `{uₙ : n ∈ ℕ}` in `WeakSpace ℝ (Lp ℝ 1 μ)` is compact if and only if `(uₙ)` is
   norm-bounded, uniformly integrable, and tight.

## Main declarations

* `MeasureTheory.IsL1UniformIntegrable`, `MeasureTheory.isL1UniformIntegrable_def`,
  `MeasureTheory.IsL1UniformIntegrable.comp`, `MeasureTheory.IsL1UniformIntegrable.sub`,
  `MeasureTheory.isL1UniformIntegrable_single`: uniform integrability on sets of small measure.
* `MeasureTheory.IsL1Tight`, `MeasureTheory.isL1Tight_def`, `MeasureTheory.IsL1Tight.comp`,
  `MeasureTheory.IsL1Tight.sub`, `MeasureTheory.isL1Tight_single`: tightness outside sets of
  finite measure.
* `MeasureTheory.Lp.tendsto_toWeakSpace_one_of_forall_setIntegral`: sufficiency of set-integral
  convergence under boundedness, uniform integrability, and tightness for sequential weak
  convergence in `Lp ℝ 1 μ`.
* `MeasureTheory.Lp.isCompact_closure_toWeakSpace_range_iff`: the Dunford–Pettis theorem for
  sequences in `Lp ℝ 1 μ` on an arbitrary measure space.

## References

* Guy Foghem, *Banach-Saks Theorem for $L^1$ revisited*, arXiv:2311.07319 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

universe u v

namespace MeasureTheory

section UniformIntegrableAndTight

/-- A family `f : ι → α → E` is uniformly integrable in `L¹(μ)` if the integrals `∫ x in A, ‖f i x‖`
tend to `0` uniformly in `i` as `μ A → 0` over measurable sets `A`. -/
def IsL1UniformIntegrable {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} (f : ι → α → E) (μ : Measure α) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ A : Set α, MeasurableSet A → μ A < ENNReal.ofReal δ →
    ∀ i, ∫ x in A, ‖f i x‖ ∂μ < ε

/-- A family `f : ι → α → E` is tight in `L¹(μ)` if for every `ε > 0` there is a measurable set
`E₀` of finite measure outside which `∫ x in E₀ᶜ, ‖f i x‖ < ε` uniformly in `i`. -/
def IsL1Tight {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} (f : ι → α → E) (μ : Measure α) : Prop :=
  ∀ ε > 0, ∃ E₀ : Set α, MeasurableSet E₀ ∧ μ E₀ < ⊤ ∧
    ∀ i, ∫ x in E₀ᶜ, ‖f i x‖ ∂μ < ε

/-- Definitional expansion of `MeasureTheory.IsL1UniformIntegrable`. -/
theorem isL1UniformIntegrable_def {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} (f : ι → α → E) (μ : Measure α) :
    IsL1UniformIntegrable f μ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ A : Set α, MeasurableSet A → μ A < ENNReal.ofReal δ →
        ∀ i, ∫ x in A, ‖f i x‖ ∂μ < ε :=
  Iff.rfl

/-- Definitional expansion of `MeasureTheory.IsL1Tight`. -/
theorem isL1Tight_def {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} (f : ι → α → E) (μ : Measure α) :
    IsL1Tight f μ ↔
      ∀ ε > 0, ∃ E₀ : Set α, MeasurableSet E₀ ∧ μ E₀ < ⊤ ∧
        ∀ i, ∫ x in E₀ᶜ, ‖f i x‖ ∂μ < ε :=
  Iff.rfl

/-- Reindexing a uniformly integrable family preserves `L¹`-uniform integrability. -/
theorem IsL1UniformIntegrable.comp {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι ι' : Type*} {f : ι → α → E} {μ : Measure α}
    (hf : IsL1UniformIntegrable f μ) (φ : ι' → ι) :
    IsL1UniformIntegrable (fun j ↦ f (φ j)) μ := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  exact ⟨δ, hδ, fun A hA hμA j ↦ h A hA hμA (φ j)⟩

/-- Reindexing a tight family preserves `L¹`-tightness. -/
theorem IsL1Tight.comp {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι ι' : Type*} {f : ι → α → E} {μ : Measure α}
    (hf : IsL1Tight f μ) (φ : ι' → ι) :
    IsL1Tight (fun j ↦ f (φ j)) μ := fun ε hε ↦ by
  obtain ⟨E₀, hE₀m, hE₀fin, h⟩ := hf ε hε
  exact ⟨E₀, hE₀m, hE₀fin, fun j ↦ h (φ j)⟩

private lemma setIntegral_norm_mono_set {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : Integrable f μ)
    {S T : Set α} (hST : S ⊆ T) :
    ∫ x in S, ‖f x‖ ∂μ ≤ ∫ x in T, ‖f x‖ ∂μ :=
  setIntegral_mono_set (s := S) (t := T) hf.norm.integrableOn
    (ae_of_all _ fun _ ↦ norm_nonneg _) hST.eventuallySubset

private lemma setIntegral_norm_sub_le {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {μ : Measure α} {f g : α → E}
    (hf : Integrable f μ) (hg : Integrable g μ) (S : Set α) :
    ∫ x in S, ‖f x - g x‖ ∂μ ≤ ∫ x in S, ‖f x‖ ∂μ + ∫ x in S, ‖g x‖ ∂μ :=
  (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (hf.norm.add hg.norm).integrableOn (ae_of_all _ fun _ ↦ norm_sub_le _ _)).trans_eq
    (integral_add hf.norm.integrableOn hg.norm.integrableOn)

private lemma ennr_tsum_half_pow (m : ℕ) :
    (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k + 1))) = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ (m + 1))).congr fun k ↦ by ring)]
  congr 1
  have hsum : ∑' k : ℕ, (1 / 2 : ℝ) ^ (m + k + 1) =
      (1 / 2 : ℝ) ^ (m + 1) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
    rw [← tsum_mul_left]; congr 1; ext k; ring
  rw [hsum, tsum_geometric_two]; ring

/-- The pointwise difference of two integrable, uniformly integrable families is uniformly
integrable. -/
theorem IsL1UniformIntegrable.sub {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} {f g : ι → α → E} {μ : Measure α}
    (hf : IsL1UniformIntegrable f μ) (hg : IsL1UniformIntegrable g μ)
    (hf_int : ∀ i, Integrable (f i) μ) (hg_int : ∀ i, Integrable (g i) μ) :
    IsL1UniformIntegrable (fun i x ↦ f i x - g i x) μ := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun A hA hμA i ↦ ?_⟩
  have hle := setIntegral_norm_sub_le (hf_int i) (hg_int i) A
  dsimp only
  linarith [h₁ A hA (hμA.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))) i,
    h₂ A hA (hμA.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))) i]

/-- The pointwise difference of two integrable, tight families is tight. -/
theorem IsL1Tight.sub {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} {f g : ι → α → E} {μ : Measure α}
    (hf : IsL1Tight f μ) (hg : IsL1Tight g μ)
    (hf_int : ∀ i, Integrable (f i) μ) (hg_int : ∀ i, Integrable (g i) μ) :
    IsL1Tight (fun i x ↦ f i x - g i x) μ := by
  intro ε hε
  obtain ⟨E₁, hE₁m, hE₁fin, h₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨E₂, hE₂m, hE₂fin, h₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨E₁ ∪ E₂, hE₁m.union hE₂m, measure_union_lt_top hE₁fin hE₂fin, fun i ↦ ?_⟩
  have hle := setIntegral_norm_sub_le (hf_int i) (hg_int i) (E₁ ∪ E₂)ᶜ
  have hm₁ := setIntegral_norm_mono_set (hf_int i)
    (compl_subset_compl.mpr (Set.subset_union_left (s := E₁) (t := E₂)))
  have hm₂ := setIntegral_norm_mono_set (hg_int i)
    (compl_subset_compl.mpr (Set.subset_union_right (s := E₁) (t := E₂)))
  dsimp only
  linarith [h₁ i, h₂ i]

/-- A constant family given by a single Bochner integrable function is `L¹`-uniformly
integrable (absolute continuity of the Lebesgue integral). -/
theorem isL1UniformIntegrable_single {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} {g : α → E} {μ : Measure α} (hg : Integrable g μ) :
    IsL1UniformIntegrable (fun _ : ι ↦ g) μ := by
  by_contra hnot
  simp only [IsL1UniformIntegrable, not_forall, not_exists] at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hstep : ∀ n : ℕ, ∃ A : Set α, MeasurableSet A ∧
      μ A < ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) ∧ ε ≤ ∫ x in A, ‖g x‖ ∂μ := fun n ↦ by
    have hbad' := not_and.mp (hbad ((1 / 2 : ℝ) ^ (n + 1))) (by positivity)
    push Not at hbad'
    obtain ⟨A, hAm, hμA, _, hge⟩ := hbad'
    exact ⟨A, hAm, hμA, hge⟩
  choose A hAm hμA hge using hstep
  let B : ℕ → Set α := fun n ↦ ⋃ k : ℕ, A (n + k)
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦ MeasurableSet.iUnion fun k ↦ hAm (n + k)
  have hBanti : Antitone B := fun m n hmn x hx ↦ by
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨(n - m) + k, by rwa [← Nat.add_assoc, Nat.add_sub_of_le hmn]⟩
  have hμB : ∀ n, μ (B n) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n ↦
    ((measure_iUnion_le _).trans (tsum_le_tsum fun k ↦ (hμA (n + k)).le)).trans_eq
      (ennr_tsum_half_pow n)
  have hnull : μ (⋂ n, B n) = 0 := by
    rw [hBanti.measure_iInter (fun n ↦ (hBm n).nullMeasurableSet)
      ⟨0, ((hμB 0).trans_lt ENNReal.ofReal_lt_top).ne⟩]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) bot_le
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < δ)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact (iInf_le _ n).trans ((hμB n).trans ((ENNReal.ofReal_le_ofReal hn.le).trans (by simp)))
  have hae_zero :
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ (B n).indicator (fun x ↦ ‖g x‖) x) atTop (nhds 0) := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    simp only [mem_compl_iff, mem_iInter, not_forall] at hx
    obtain ⟨n₀, hn₀⟩ := hx
    exact tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦
      indicator_of_notMem (fun hxB ↦ hn₀ (hBanti hn hxB)) _
  have hlim : Tendsto (fun n ↦ ∫ x, (B n).indicator (fun x ↦ ‖g x‖) x ∂μ) atTop
      (nhds (∫ _ : α, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun n ↦ hg.norm.aestronglyMeasurable.indicator (hBm n)) hg.norm
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)]
        by_cases hx : x ∈ B n <;> simp [hx])
      hae_zero
  simp only [integral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hle : ∫ x in A n, ‖g x‖ ∂μ ≤ ∫ x, (B n).indicator (fun x ↦ ‖g x‖) x ∂μ :=
    (setIntegral_norm_mono_set hg fun x hx ↦ mem_iUnion.mpr ⟨0, Nat.add_zero n ▸ hx⟩).trans_eq
      (integral_indicator (hBm n)).symm
  linarith [hge n]

/-- A constant family given by a single Bochner integrable function is `L¹`-tight. -/
theorem isL1Tight_single {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} {g : α → E} {μ : Measure α} (hg : Integrable g μ) :
    IsL1Tight (fun _ : ι ↦ g) μ := by
  intro ε hε
  let g₀ : α → E := hg.aestronglyMeasurable.mk g
  have hg₀_norm_meas : Measurable (fun x ↦ ‖g₀ x‖) :=
    hg.aestronglyMeasurable.stronglyMeasurable_mk.norm.measurable
  have hg₀_ae : g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_int : Integrable g₀ μ := hg.congr hg₀_ae
  let F : ℕ → Set α := fun n ↦ {x | 1 / ((n : ℝ) + 1) ≤ ‖g₀ x‖}
  have hFm : ∀ n, MeasurableSet (F n) := fun n ↦ measurableSet_le measurable_const hg₀_norm_meas
  have hFfin : ∀ n, μ (F n) < ⊤ := fun n ↦ by
    have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hg₀_norm_meas.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    have hlint : ∫⁻ x, ENNReal.ofReal ‖g₀ x‖ ∂μ < ⊤ := by
      simp_rw [ofReal_norm]; exact hg₀_int.hasFiniteIntegral
    have hlt : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ (F n) < ⊤ :=
      ((mul_le_mul_of_nonneg_left (measure_mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
        bot_le).trans hmarkov).trans_lt hlint
    rcases ENNReal.mul_lt_top_iff.mp hlt with ⟨_, hfin⟩ | h0 | h0
    · exact hfin
    · exact absurd h0 hc.ne'
    · rw [h0]; exact ENNReal.zero_lt_top
  have hpt : ∀ x, Tendsto (fun n ↦ (F n)ᶜ.indicator (fun x ↦ ‖g₀ x‖) x) atTop (nhds 0) := by
    intro x
    by_cases hx0 : ‖g₀ x‖ = 0
    · have hzero : (fun n ↦ (F n)ᶜ.indicator (fun x ↦ ‖g₀ x‖) x) = fun _ ↦ 0 :=
        funext fun n ↦ by simp [hx0]
      rw [hzero]; exact tendsto_const_nhds
    · have hpos : 0 < ‖g₀ x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖g₀ x‖)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
        indicator_of_notMem (notMem_compl_iff.mpr ?_) _
      simp only [F, mem_ofPred_eq]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hN' : 1 < ‖g₀ x‖ * ((n : ℝ) + 1) := by
        have : 1 / ‖g₀ x‖ < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
        rwa [div_lt_iff₀ hpos, mul_comm] at this
      linarith
  have hlim : Tendsto (fun n ↦ ∫ x, (F n)ᶜ.indicator (fun x ↦ ‖g₀ x‖) x ∂μ) atTop
      (nhds (∫ _ : α, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖g₀ x‖)
      (fun n ↦ hg₀_int.norm.aestronglyMeasurable.indicator (hFm n).compl) hg₀_int.norm
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)]
        by_cases hx : x ∈ (F n)ᶜ <;> simp [hx])
      (ae_of_all _ hpt)
  simp only [integral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨F n, hFm n, hFfin n, fun _ ↦ ?_⟩
  have hcongr : ∫ x in (F n)ᶜ, ‖g x‖ ∂μ = ∫ x, (F n)ᶜ.indicator (fun x ↦ ‖g₀ x‖) x ∂μ := by
    rw [integral_indicator (hFm n).compl]
    exact integral_congr_ae (ae_restrict_of_ae (hg₀_ae.mono fun x hx ↦ by dsimp only; rw [hx]))
  rwa [hcongr]

end UniformIntegrableAndTight

namespace Lp

section Helpers

private lemma integrable_coeFn {α : Type u} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 1 μ) : Integrable (f : α → ℝ) μ :=
  memLp_one_iff_integrable.mp (Lp.memLp (μ := μ) f)

private lemma setIntegral_norm_le_norm {α : Type u} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 1 μ) (A : Set α) : ∫ x in A, ‖f x‖ ∂μ ≤ ‖f‖ :=
  (setIntegral_le_integral (integrable_coeFn f).norm (ae_of_all _ fun _ ↦ norm_nonneg _)).trans_eq
    (by rw [Lp.norm_def, integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)])

private lemma setIntegral_norm_union_le {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) {A B : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫ x in A ∪ B, ‖f x‖ ∂μ ≤ ∫ x in A, ‖f x‖ ∂μ + ∫ x in B, ‖f x‖ ∂μ := by
  rw [← union_sdiff_self (s := A) (t := B),
    setIntegral_union disjoint_sdiff_self_right (hB.diff hA)
      hf.norm.integrableOn hf.norm.integrableOn]
  linarith [setIntegral_norm_mono_set hf (sdiff_subset (s := B) (t := A))]

end Helpers

section SetIntegralWeak

private def zeroExtendL1CLM {α : Type u} [MeasurableSpace α] (μ : Measure α)
    {E₀ : Set α} (hE₀ : MeasurableSet E₀) :
    Lp ℝ 1 (μ.restrict E₀) →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        ((memLp_indicator_iff_restrict hE₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict E₀) w)).toLp (E₀.indicator w)
      map_add' := fun w₁ w₂ ↦ by
        have hm₁ := (memLp_indicator_iff_restrict hE₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict E₀) w₁)
        have hm₂ := (memLp_indicator_iff_restrict hE₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict E₀) w₂)
        have hm₁₂ := (memLp_indicator_iff_restrict hE₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict E₀) (w₁ + w₂))
        rw [← hm₁.toLp_add hm₂]
        refine MemLp.toLp_congr hm₁₂ (hm₁.add hm₂) ?_
        filter_upwards [(ae_restrict_iff' hE₀).1 (Lp.coeFn_add w₁ w₂)] with x hx
        by_cases hxE : x ∈ E₀
        · simp only [indicator_of_mem hxE, hx hxE, Pi.add_apply]
        · simp [hxE]
      map_smul' := fun c w ↦ by
        have hm := (memLp_indicator_iff_restrict hE₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict E₀) w)
        have hmc := (memLp_indicator_iff_restrict hE₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict E₀) (c • w))
        rw [RingHom.id_apply, ← hm.toLp_const_smul c]
        refine MemLp.toLp_congr hmc (hm.const_smul c) ?_
        filter_upwards [(ae_restrict_iff' hE₀).1 (Lp.coeFn_smul c w)] with x hx
        by_cases hxE : x ∈ E₀
        · simp only [indicator_of_mem hxE, hx hxE, Pi.smul_apply]
        · simp [hxE] }
    1 fun w ↦ by
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hm := (memLp_indicator_iff_restrict hE₀.nullMeasurableSet).2
        (Lp.memLp (μ := μ.restrict E₀) w)
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top w) ?_
      rw [eLpNorm_congr_ae hm.coeFn_toLp,
        eLpNorm_indicator_eq_eLpNorm_restrict hE₀.nullMeasurableSet]

private theorem zeroExtendL1CLM_coeFn {α : Type u} [MeasurableSpace α] (μ : Measure α)
    {E₀ : Set α} (hE₀ : MeasurableSet E₀) (w : Lp ℝ 1 (μ.restrict E₀)) :
    (zeroExtendL1CLM μ hE₀ w : α → ℝ) =ᵐ[μ] E₀.indicator w :=
  ((memLp_indicator_iff_restrict hE₀.nullMeasurableSet).2
    (Lp.memLp (μ := μ.restrict E₀) w)).coeFn_toLp

private def restrictL1 {α : Type u} [MeasurableSpace α] (μ : Measure α) (E₀ : Set α)
    (f : Lp ℝ 1 μ) : Lp ℝ 1 (μ.restrict E₀) :=
  ((Lp.memLp (μ := μ) f).restrict E₀).toLp f

private theorem norm_sub_zeroExtendL1CLM_restrictL1 {α : Type u} [MeasurableSpace α]
    (μ : Measure α) {E₀ : Set α} (hE₀ : MeasurableSet E₀) (f : Lp ℝ 1 μ) :
    ‖f - zeroExtendL1CLM μ hE₀ (restrictL1 μ E₀ f)‖ = ∫ x in E₀ᶜ, ‖f x‖ ∂μ := by
  have hae : (⇑(f - zeroExtendL1CLM μ hE₀ (restrictL1 μ E₀ f)) : α → ℝ) =ᵐ[μ]
      E₀ᶜ.indicator f := by
    filter_upwards [Lp.coeFn_sub f (zeroExtendL1CLM μ hE₀ (restrictL1 μ E₀ f)),
      zeroExtendL1CLM_coeFn μ hE₀ (restrictL1 μ E₀ f),
      (ae_restrict_iff' (μ := μ) hE₀).1 ((Lp.memLp (μ := μ) f).restrict E₀).coeFn_toLp]
      with x hsub hext hr
    dsimp only [restrictL1] at hsub hext ⊢
    by_cases hx : x ∈ E₀
    · simp only [Pi.sub_apply] at hsub
      rw [hsub, hext, indicator_of_mem hx, hr hx, sub_self,
        indicator_of_notMem (notMem_compl_iff.mpr hx)]
    · simp only [Pi.sub_apply] at hsub
      rw [hsub, hext, indicator_of_notMem hx, sub_zero, indicator_of_mem hx]
  have haesm := (Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_le_self (s := E₀ᶜ))
  rw [Lp.norm_def, eLpNorm_congr_ae hae,
    eLpNorm_indicator_eq_eLpNorm_restrict hE₀.compl.nullMeasurableSet,
    eLpNorm_one_eq_lintegral_eNorm haesm, ← integral_norm_eq_lintegral_eNorm haesm]

/-- If a sequence `(uₙ)` in `Lp ℝ 1 μ` is bounded, uniformly integrable, and tight, and its
set integrals `∫ x in A, u n x ∂μ` converge to `∫ x in A, v x ∂μ` for every measurable set `A`,
then `uₙ` converges weakly to `v` in `Lp ℝ 1 μ`. -/
theorem tendsto_toWeakSpace_one_of_forall_setIntegral {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → Lp ℝ 1 μ} {v : Lp ℝ 1 μ}
    (hbdd : Bornology.IsBounded (Set.range u))
    (hui : IsL1UniformIntegrable (fun n x ↦ u n x) μ)
    (htight : IsL1Tight (fun n x ↦ u n x) μ)
    (hset : ∀ A : Set α, MeasurableSet A →
      Tendsto (fun n ↦ ∫ x in A, u n x ∂μ) atTop (nhds (∫ x in A, v x ∂μ))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (u n)) atTop
      (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) v)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro φ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let d : ℕ → Lp ℝ 1 μ := fun n ↦ u n - v
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Lp ℝ 1 μ)
  let M : ℝ := max 1 (R + ‖v‖)
  have hM_pos : 0 < M := by positivity
  have hd_norm : ∀ n, ‖d n‖ ≤ M := fun n ↦ by
    have hmem : ‖u n‖ ≤ R := by
      have h0 := hR (mem_range_self n); rwa [Metric.mem_closedBall, dist_zero_right] at h0
    exact (norm_sub_le _ _).trans ((add_le_add hmem le_rfl).trans (le_max_right _ _))
  have hd_ui : IsL1UniformIntegrable (fun n x ↦ d n x) μ := fun η hη ↦ by
    obtain ⟨δ, hδ, h⟩ := (hui.sub (isL1UniformIntegrable_single (ι := ℕ) (integrable_coeFn v))
      (fun n ↦ integrable_coeFn (u n)) (fun _ ↦ integrable_coeFn v)) η hη
    refine ⟨δ, hδ, fun A hA hμA n ↦ ?_⟩
    refine (integral_congr_ae
      (ae_restrict_of_ae ((Lp.coeFn_sub (u n) v).mono fun x hx ↦ ?_))).trans_lt
      (h A hA hμA n)
    dsimp only [d]; rw [hx, Pi.sub_apply]
  have hd_tight : IsL1Tight (fun n x ↦ d n x) μ := fun η hη ↦ by
    obtain ⟨E₀, hE₀m, hE₀fin, h⟩ := (htight.sub (isL1Tight_single (ι := ℕ) (integrable_coeFn v))
      (fun n ↦ integrable_coeFn (u n)) (fun _ ↦ integrable_coeFn v)) η hη
    refine ⟨E₀, hE₀m, hE₀fin, fun n ↦ ?_⟩
    refine (integral_congr_ae
      (ae_restrict_of_ae ((Lp.coeFn_sub (u n) v).mono fun x hx ↦ ?_))).trans_lt
      (h n)
    dsimp only [d]; rw [hx, Pi.sub_apply]
  have hd_set : ∀ A : Set α, MeasurableSet A →
      Tendsto (fun n ↦ ∫ x in A, d n x ∂μ) atTop (nhds 0) := fun A hA ↦ by
    have heq : ∀ n, ∫ x in A, d n x ∂μ = ∫ x in A, u n x ∂μ - ∫ x in A, v x ∂μ := fun n ↦ by
      rw [← integral_sub (integrable_coeFn (u n)).integrableOn (integrable_coeFn v).integrableOn]
      exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub (u n) v))
    simp_rw [heq]
    simpa only [sub_self] using (hset A hA).sub_const (∫ x in A, v x ∂μ)
  let C : ℝ := ‖φ‖ + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨E₀, hE₀m, hE₀fin, hE₀_tail⟩ := hd_tight (ε / (4 * C)) (by positivity)
  have : IsFiniteMeasure (μ.restrict E₀) := isFiniteMeasure_restrict.2 hE₀fin.ne
  obtain ⟨g, hg⟩ := toDual_surjective (𝕜 := ℝ) (μ := μ.restrict E₀) (p := ∞) (q := 1)
    ENNReal.one_ne_top (φ.comp (zeroExtendL1CLM μ hE₀m))
  have hφ_rep (n : ℕ) : ‖φ (d n) - ∫ x in E₀, g x * d n x ∂μ‖ < ε / 4 := by
    have h1 : φ (zeroExtendL1CLM μ hE₀m (restrictL1 μ E₀ (d n))) = ∫ x in E₀, g x * d n x ∂μ := by
      have hcomp : φ (zeroExtendL1CLM μ hE₀m (restrictL1 μ E₀ (d n))) =
          (toDual ℝ (μ.restrict E₀) ∞ 1 g) (restrictL1 μ E₀ (d n)) := by rw [hg]; rfl
      rw [hcomp, toDual_apply]
      dsimp only [restrictL1]
      exact integral_congr_ae (((Lp.memLp (μ := μ) (d n)).restrict E₀).coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx])
    rw [← h1, ← map_sub]
    calc ‖φ (d n - zeroExtendL1CLM μ hE₀m (restrictL1 μ E₀ (d n)))‖
        ≤ ‖φ‖ * ‖d n - zeroExtendL1CLM μ hE₀m (restrictL1 μ E₀ (d n))‖ := φ.le_opNorm _
      _ ≤ C * ∫ x in E₀ᶜ, ‖d n x‖ ∂μ := by
          rw [norm_sub_zeroExtendL1CLM_restrictL1 μ hE₀m (d n)]
          exact mul_le_mul_of_nonneg_right (by simp [C]) (integral_nonneg fun _ ↦ norm_nonneg _)
      _ < C * (ε / (4 * C)) := mul_lt_mul_of_pos_left (hE₀_tail n) hC_pos
      _ = ε / 4 := by field_simp
  let g₀ : α → ℝ := (Lp.aestronglyMeasurable g).mk g
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hg₀_ae : (g : α → ℝ) =ᵐ[μ.restrict E₀] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  let G : ℝ := ‖g‖ + 1
  have hG_pos : 0 < G := by positivity
  have hg₀_bound : ∀ᵐ x ∂μ.restrict E₀, ‖g₀ x‖ ≤ G := by
    have hae_enorm : ∀ᵐ x ∂μ.restrict E₀, ‖(g : α → ℝ) x‖ₑ ≤ ENNReal.ofReal ‖g‖ := by
      have h : ∀ᵐ x ∂μ.restrict E₀, ‖(g : α → ℝ) x‖ₑ ≤ eLpNormEssSup (g : α → ℝ) (μ.restrict E₀) :=
        ae_le_eLpNormEssSup
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g),
        eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
      exact h
    filter_upwards [hg₀_ae, hae_enorm] with x hx1 hx2
    rw [hx1] at hx2
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hx2
    linarith
  obtain ⟨δ, hδ_pos, hui_d⟩ := hd_ui (ε / (4 * (3 * G))) (by positivity)
  let s : ℕ → SimpleFunc α ℝ := fun k ↦ SimpleFunc.approxOn g₀ hg₀_meas Set.univ 0 trivial k
  obtain ⟨B, hBm, hμB, hEgorov⟩ := tendstoUniformlyOn_of_ae_tendsto' (μ := μ.restrict E₀)
    (fun k ↦ (s k).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ SimpleFunc.tendsto_approxOn hg₀_meas trivial (by simp))
    (ENNReal.ofReal_pos.mpr (half_pos hδ_pos))
  obtain ⟨K, hK⟩ := (Metric.tendstoUniformlyOn_iff.mp hEgorov (ε / (4 * M)) (by positivity)).exists
  have hμEB : μ (E₀ ∩ B) < ENNReal.ofReal δ := by
    rw [Measure.restrict_apply hBm, inter_comm] at hμB
    exact hμB.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (half_lt_self hδ_pos))
  have hs_int (n : ℕ) :
      ∫ x in E₀, s K x * d n x ∂μ =
        ∑ c ∈ (s K).range, c * ∫ x in E₀ ∩ s K ⁻¹' {c}, d n x ∂μ := by
    have hpt_sum : ∀ x, s K x * d n x =
        ∑ c ∈ (s K).range, (s K ⁻¹' {c}).indicator (fun y ↦ c * d n y) x := fun x ↦ by
      refine (indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton (s K x)))
        (fun y ↦ s K x * d n y)).symm.trans
        (Finset.sum_eq_single (s K x)
          (f := fun c ↦ (s K ⁻¹' {c}).indicator (fun y ↦ c * d n y) x) ?_ ?_).symm
      · intro c _ hc
        exact indicator_of_notMem
          (fun hx ↦ hc (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)).symm) _
      · intro hnot
        exact absurd (SimpleFunc.mem_range_self (s K) x) hnot
    have hfin_int : ∀ F : Finset ℝ,
        ∫ x in E₀, ∑ c ∈ F, (s K ⁻¹' {c}).indicator (fun y ↦ c * d n y) x ∂μ =
          ∑ c ∈ F, c * ∫ x in E₀ ∩ s K ⁻¹' {c}, d n x ∂μ := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a F ha ih =>
        have hF_int : IntegrableOn
            (fun x ↦ ∑ c ∈ F, (s K ⁻¹' {c}).indicator (fun y ↦ c * d n y) x) E₀ μ := by
          clear ha ih
          induction F using Finset.induction_on with
          | empty => simp
          | @insert b F' hb ih' =>
            simp_rw [Finset.sum_insert hb]
            exact (((integrable_coeFn (d n)).const_mul b).indicator
              ((s K).measurableSet_preimage {b})).integrableOn.add ih'
        simp_rw [Finset.sum_insert ha]
        rw [integral_add
            (((integrable_coeFn (d n)).const_mul a).indicator
              ((s K).measurableSet_preimage {a})).integrableOn hF_int,
          setIntegral_indicator ((s K).measurableSet_preimage {a}), integral_const_mul, ih]
    simpa only [hpt_sum] using hfin_int (s K).range
  have hsum_tendsto : Tendsto (fun n ↦ ∫ x in E₀, s K x * d n x ∂μ) atTop (nhds 0) := by
    simp_rw [hs_int]
    suffices h : ∀ F : Finset ℝ,
        Tendsto (fun n ↦ ∑ c ∈ F, c * ∫ x in E₀ ∩ s K ⁻¹' {c}, d n x ∂μ) atTop (nhds 0) from
      h (s K).range
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa only [mul_zero, add_zero] using
        ((hd_set _ (hE₀m.inter ((s K).measurableSet_preimage {a}))).const_mul a).add ih
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_tendsto (ε / 4) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, ← map_sub]
  change ‖φ (d n)‖ < ε
  have hbdd_gs : ∀ᵐ x ∂μ.restrict E₀, ‖g₀ x - s K x‖ ≤ 3 * G := by
    filter_upwards [hg₀_bound] with x hx
    have hsle := SimpleFunc.norm_approxOn_zero_le hg₀_meas (Set.mem_univ (0 : ℝ)) x K
    exact (norm_sub_le _ _).trans (by linarith)
  have hint_gs : IntegrableOn (fun x ↦ (g₀ x - s K x) * d n x) E₀ μ :=
    (integrable_coeFn (d n)).integrableOn.bdd_mul
      (hg₀_meas.sub (s K).measurable).aestronglyMeasurable hbdd_gs
  have hsplit_int : ∫ x in E₀, (g₀ x - s K x) * d n x ∂μ =
      ∫ x in E₀ ∩ B, (g₀ x - s K x) * d n x ∂μ +
      ∫ x in E₀ \ B, (g₀ x - s K x) * d n x ∂μ := by
    conv_lhs => rw [(inter_union_sdiff E₀ B).symm]
    exact setIntegral_union disjoint_inf_sdiff (hE₀m.diff hBm)
      (hint_gs.mono_set inter_subset_left) (hint_gs.mono_set sdiff_subset)
  have hpart1 : ‖∫ x in E₀ ∩ B, (g₀ x - s K x) * d n x ∂μ‖ < ε / 4 := by
    calc ‖∫ x in E₀ ∩ B, (g₀ x - s K x) * d n x ∂μ‖
        ≤ ∫ x in E₀ ∩ B, ‖(g₀ x - s K x) * d n x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in E₀ ∩ B, (3 * G) * ‖d n x‖ ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((integrable_coeFn (d n)).norm.const_mul (3 * G)).integrableOn ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hbdd_gs] with x hx
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = (3 * G) * ∫ x in E₀ ∩ B, ‖d n x‖ ∂μ := integral_const_mul _ _
      _ < (3 * G) * (ε / (4 * (3 * G))) :=
          mul_lt_mul_of_pos_left (hui_d (E₀ ∩ B) (hE₀m.inter hBm) hμEB n) (by positivity)
      _ = ε / 4 := by field_simp
  have hpart2 : ‖∫ x in E₀ \ B, (g₀ x - s K x) * d n x ∂μ‖ ≤ ε / 4 := by
    calc ‖∫ x in E₀ \ B, (g₀ x - s K x) * d n x ∂μ‖
        ≤ ∫ x in E₀ \ B, ‖(g₀ x - s K x) * d n x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in E₀ \ B, (ε / (4 * M)) * ‖d n x‖ ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((integrable_coeFn (d n)).norm.const_mul (ε / (4 * M))).integrableOn ?_
          filter_upwards [ae_restrict_mem (hE₀m.diff hBm)] with x hx
          have hKx := hK x hx.2
          rw [Real.dist_eq] at hKx; rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hKx.le (norm_nonneg _)
      _ = (ε / (4 * M)) * ∫ x in E₀ \ B, ‖d n x‖ ∂μ := integral_const_mul _ _
      _ ≤ (ε / (4 * M)) * M := mul_le_mul_of_nonneg_left
          ((setIntegral_norm_le_norm (d n) (E₀ \ B)).trans (hd_norm n)) (by positivity)
      _ = ε / 4 := by field_simp
  have hgs_tot : ‖∫ x in E₀, g x * d n x ∂μ‖ < 3 * ε / 4 := by
    have heq1 : ∫ x in E₀, g x * d n x ∂μ = ∫ x in E₀, g₀ x * d n x ∂μ :=
      integral_congr_ae (hg₀_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hbdd_s : ∀ᵐ x ∂μ.restrict E₀, ‖s K x‖ ≤ 2 * G :=
      hg₀_bound.mono fun x hx ↦ by
        have hsle : ‖s K x‖ ≤ ‖g₀ x‖ + ‖g₀ x‖ :=
          SimpleFunc.norm_approxOn_zero_le hg₀_meas (Set.mem_univ (0 : ℝ)) x K
        linarith
    have hint_s : IntegrableOn (fun x ↦ s K x * d n x) E₀ μ :=
      (integrable_coeFn (d n)).integrableOn.bdd_mul (s K).aestronglyMeasurable hbdd_s
    have heq2 : ∫ x in E₀, g₀ x * d n x ∂μ =
        ∫ x in E₀, (g₀ x - s K x) * d n x ∂μ + ∫ x in E₀, s K x * d n x ∂μ := by
      rw [← integral_add hint_gs hint_s]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    have h3 : ‖∫ x in E₀, s K x * d n x ∂μ‖ < ε / 4 := by
      have hN' := hN n hn; rwa [Real.dist_eq, sub_zero] at hN'
    rw [heq1, heq2]
    calc ‖∫ x in E₀, (g₀ x - s K x) * d n x ∂μ + ∫ x in E₀, s K x * d n x ∂μ‖
        ≤ ‖∫ x in E₀, (g₀ x - s K x) * d n x ∂μ‖ + ‖∫ x in E₀, s K x * d n x ∂μ‖ :=
          norm_add_le _ _
      _ ≤ (‖∫ x in E₀ ∩ B, (g₀ x - s K x) * d n x ∂μ‖ +
            ‖∫ x in E₀ \ B, (g₀ x - s K x) * d n x ∂μ‖) +
          ‖∫ x in E₀, s K x * d n x ∂μ‖ := by
          rw [hsplit_int]; exact add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 4 + ε / 4 + ε / 4 := by linarith
      _ = 3 * ε / 4 := by ring
  calc ‖φ (d n)‖ = ‖(φ (d n) - ∫ x in E₀, g x * d n x ∂μ) + ∫ x in E₀, g x * d n x ∂μ‖ := by
        ring_nf
    _ ≤ ‖φ (d n) - ∫ x in E₀, g x * d n x ∂μ‖ + ‖∫ x in E₀, g x * d n x ∂μ‖ := norm_add_le _ _
    _ < ε / 4 + 3 * ε / 4 := add_lt_add (hφ_rep n) hgs_tot
    _ = ε := by ring

end SetIntegralWeak

section PhillipsGlidingHump

/-- **Phillips' `ℓ¹(ℕ)` gliding-hump lemma**: if `c : ℕ → ℕ → ℝ` has uniformly summable rows
whose subseries over every subset `S ⊆ ℕ` converge to `0` as `n → ∞`, then the diagonal
`c n n` tends to `0`. -/
private theorem phillips_gliding_hump {c : ℕ → ℕ → ℝ}
    (hc_sum : ∀ n, Summable (fun j ↦ ‖c n j‖))
    (hc_set : ∀ S : Set ℕ, Tendsto (fun n ↦ ∑' j : S, c n j) atTop (nhds 0)) :
    Tendsto (fun n ↦ c n n) atTop (nhds 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨η, hη, hfreq⟩ := hnot
  have hcol : ∀ j : ℕ, Tendsto (fun n ↦ ‖c n j‖) atTop (nhds 0) := fun j ↦ by
    have h1 := hc_set {j}
    have h2 : ∀ n, ∑' i : ({j} : Set ℕ), c n i = c n j := fun n ↦
      (hasSum_single (⟨j, Set.mem_singleton j⟩ : ({j} : Set ℕ)) fun b hb ↦
        absurd (Subtype.ext (Set.mem_singleton_iff.mp b.property)) hb).tsum_eq
    simp_rw [h2] at h1
    have h1_norm : Tendsto (fun n ↦ ‖c n j‖) atTop (nhds ‖(0 : ℝ)‖) := h1.norm
    have h0 : ‖(0 : ℝ)‖ = 0 := _root_.norm_zero
    rw [h0] at h1_norm; exact h1_norm
  have htail : ∀ n : ℕ, Tendsto (fun N : ℕ ↦ ∑' j : {j : ℕ | N ≤ j}, ‖c n j‖) atTop (nhds 0) := by
    intro n
    have heq : ∀ N : ℕ, ∑' j : {j : ℕ | N ≤ j}, ‖c n j‖ =
        (∑' j : ℕ, ‖c n j‖) - ∑ j ∈ Finset.range N, ‖c n j‖ := fun N ↦ by
      have hcompl : ({j : ℕ | N ≤ j} : Set ℕ) = (Finset.range N : Set ℕ)ᶜ := by ext j; simp
      rw [hcompl]; linarith [(hc_sum n).sum_add_tsum_compl (s := Finset.range N)]
    simp_rw [heq]
    simpa only [sub_self] using ((hc_sum n).hasSum.tendsto_sum_nat).const_sub (∑' j : ℕ, ‖c n j‖)
  have hstep : ∀ p : ℕ × ℕ, ∃ q : ℕ × ℕ, p.2 < q.1 ∧ q.1 < q.2 ∧
      η ≤ ‖c q.1 q.1‖ ∧
      ∑ j ∈ Finset.range p.2, ‖c q.1 j‖ < η / 4 ∧
      ∑' j : {j : ℕ | q.2 ≤ j}, ‖c q.1 j‖ < η / 4 := by
    rintro ⟨_, N₀⟩
    have hfin : Tendsto (fun n ↦ ∑ j ∈ Finset.range N₀, ‖c n j‖) atTop (nhds 0) := by
      induction N₀ with
      | zero => simp
      | succ k ih => simp_rw [Finset.sum_range_succ]; simpa only [add_zero] using ih.add (hcol k)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hfin (η / 4) (by positivity)
    obtain ⟨m, hm_ge, hm_eta⟩ := hfreq (max (N₀ + 1) K)
    obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp (htail m) (η / 4) (by positivity)
    let N' := max (m + 1) L
    refine ⟨(m, N'), Nat.lt_of_succ_le ((le_max_left _ _).trans hm_ge),
      Nat.lt_of_succ_le (le_max_left _ _), ?_, ?_, ?_⟩
    · rwa [Real.dist_eq, sub_zero] at hm_eta
    · have h1 := hK m ((le_max_right _ _).trans hm_ge)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h1
    · have h1 := hL N' (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at h1
  choose step hstep_gt1 hstep_gt2 hstep_diag hstep_head hstep_tail using hstep
  let m : ℕ → ℕ := fun k ↦ (step^[k + 1] (0, 0)).1
  let N : ℕ → ℕ := fun k ↦ (step^[k] (0, 0)).2
  have hm_eq (k : ℕ) : m k = (step (step^[k] (0, 0))).1 := by
    simp only [m, Function.iterate_succ_apply']
  have hN_succ (k : ℕ) : N (k + 1) = (step (step^[k] (0, 0))).2 := by
    simp only [N, Function.iterate_succ_apply']
  have hN_lt_m (k : ℕ) : N k < m k := by rw [hm_eq]; exact hstep_gt1 _
  have hm_lt_N (k : ℕ) : m k < N (k + 1) := by rw [hm_eq, hN_succ]; exact hstep_gt2 _
  have hm_strict : StrictMono m :=
    strictMono_nat_of_lt_succ fun k ↦ (hm_lt_N k).trans (hN_lt_m (k + 1))
  have hN_mono : Monotone N := monotone_nat_of_le_succ fun k ↦ (hN_lt_m k).le.trans (hm_lt_N k).le
  let S : Set ℕ := Set.range m
  have hS_lim : Tendsto (fun k ↦ ∑' j : S, c (m k) j) atTop (nhds 0) :=
    (hc_set S).comp hm_strict.tendsto_atTop
  have hS_lower : ∀ k : ℕ, η / 2 < ‖∑' j : S, c (m k) j‖ := by
    intro k
    have heq : ∑' j : S, c (m k) j = ∑' r : ℕ, c (m k) (m r) :=
      ((Equiv.ofInjective m hm_strict.injective).tsum_eq fun j : S ↦ c (m k) j.val).symm
    have hsum_r : Summable (fun r : ℕ ↦ c (m k) (m r)) :=
      Summable.of_norm ((hc_sum (m k)).comp_injective hm_strict.injective)
    have hsplit : ∑' r : ℕ, c (m k) (m r) =
        (∑ r ∈ Finset.range k, c (m k) (m r)) + c (m k) (m k) +
        ∑' r : ℕ, c (m k) (m (k + 1 + r)) := by
      rw [← hsum_r.sum_add_tsum_nat_add (k + 1), Finset.sum_range_succ]
      congr 1; exact tsum_congr fun r ↦ by congr 2; omega
    have hhead_le : ‖∑ r ∈ Finset.range k, c (m k) (m r)‖ < η / 4 := by
      calc ‖∑ r ∈ Finset.range k, c (m k) (m r)‖
          ≤ ∑ r ∈ Finset.range k, ‖c (m k) (m r)‖ := norm_sum_le _ _
        _ = ∑ j ∈ (Finset.range k).image m, ‖c (m k) j‖ :=
            (Finset.sum_image (f := fun j ↦ ‖c (m k) j‖) (s := Finset.range k) (g := m)
              fun a _ b _ hab ↦ hm_strict.injective hab).symm
        _ ≤ ∑ j ∈ Finset.range (N k), ‖c (m k) j‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _
            intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
            rw [Finset.mem_range] at hr ⊢; exact (hm_lt_N r).trans_le (hN_mono hr)
        _ < η / 4 := by rw [hm_eq]; exact hstep_head _
    have htail_le : ‖∑' r : ℕ, c (m k) (m (k + 1 + r))‖ < η / 4 := by
      have hsum_tail : Summable (fun r : ℕ ↦ ‖c (m k) (m (k + 1 + r))‖) :=
        (hc_sum (m k)).comp_injective fun a b hab ↦ by have := hm_strict.injective hab; omega
      let g_inj : ℕ → {j : ℕ | N (k + 1) ≤ j} := fun r ↦
        ⟨m (k + 1 + r), show N (k + 1) ≤ m (k + 1 + r) from
          (hN_lt_m (k + 1)).le.trans (hm_strict.monotone (Nat.le_add_right (k + 1) r))⟩
      have hg_inj : Function.Injective g_inj := fun a b hab ↦ by
        have := hm_strict.injective (Subtype.ext_iff.mp hab); omega
      calc ‖∑' r : ℕ, c (m k) (m (k + 1 + r))‖
          ≤ ∑' r : ℕ, ‖c (m k) (m (k + 1 + r))‖ := norm_tsum_le_tsum_norm hsum_tail
        _ ≤ ∑' j : {j : ℕ | N (k + 1) ≤ j}, ‖c (m k) j‖ :=
            hsum_tail.tsum_le_tsum_of_inj g_inj hg_inj
              (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) ((hc_sum (m k)).subtype _)
        _ < η / 4 := by rw [hm_eq, hN_succ]; exact hstep_tail _
    have hdiag_ge : η ≤ ‖c (m k) (m k)‖ := by rw [hm_eq]; exact hstep_diag _
    rw [heq, hsplit]
    have htri : ‖c (m k) (m k)‖ ≤
        ‖(∑ r ∈ Finset.range k, c (m k) (m r)) + c (m k) (m k) +
          ∑' r : ℕ, c (m k) (m (k + 1 + r))‖ +
        ‖∑ r ∈ Finset.range k, c (m k) (m r)‖ +
        ‖∑' r : ℕ, c (m k) (m (k + 1 + r))‖ := by
      calc ‖c (m k) (m k)‖
          = ‖((∑ r ∈ Finset.range k, c (m k) (m r)) + c (m k) (m k) +
              ∑' r : ℕ, c (m k) (m (k + 1 + r))) -
              (∑ r ∈ Finset.range k, c (m k) (m r)) -
              ∑' r : ℕ, c (m k) (m (k + 1 + r))‖ := by congr 1; ring
        _ ≤ ‖((∑ r ∈ Finset.range k, c (m k) (m r)) + c (m k) (m k) +
              ∑' r : ℕ, c (m k) (m (k + 1 + r))) -
              (∑ r ∈ Finset.range k, c (m k) (m r))‖ +
            ‖∑' r : ℕ, c (m k) (m (k + 1 + r))‖ := norm_sub_le _ _
        _ ≤ ‖(∑ r ∈ Finset.range k, c (m k) (m r)) + c (m k) (m k) +
              ∑' r : ℕ, c (m k) (m (k + 1 + r))‖ +
            ‖∑ r ∈ Finset.range k, c (m k) (m r)‖ +
            ‖∑' r : ℕ, c (m k) (m (k + 1 + r))‖ := add_le_add (norm_sub_le _ _) le_rfl
    linarith
  obtain ⟨k, hk⟩ := (hS_lim.norm.eventually
    (gt_mem_nhds (show ‖(0 : ℝ)‖ < η / 2 by simp [hη]))).exists
  linarith [hS_lower k]

private theorem not_exists_pair_disjoint_setIntegral_ge {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → Lp ℝ 1 μ}
    (hf_set : ∀ A : Set α, MeasurableSet A →
      Tendsto (fun n ↦ ∫ x in A, f n x ∂μ) atTop (nhds 0))
    {B : ℕ → Set α} (hBm : ∀ k, MeasurableSet (B k))
    (hBdisj : Pairwise (Function.onFun Disjoint B))
    {ε : ℝ} (hε : 0 < ε) (hge : ∀ k, ε ≤ ∫ x in B k, ‖f k x‖ ∂μ) : False := by
  have hsign : ∀ k : ℕ, ∃ B' : Set α, MeasurableSet B' ∧ B' ⊆ B k ∧
      ε / 2 ≤ ‖∫ x in B', f k x ∂μ‖ := by
    intro k
    let fk₀ : α → ℝ := (Lp.aestronglyMeasurable (f k)).mk (f k)
    have hfk₀_meas : Measurable fk₀ :=
      (Lp.aestronglyMeasurable (f k)).stronglyMeasurable_mk.measurable
    have hfk₀_ae : (f k : α → ℝ) =ᵐ[μ] fk₀ := (Lp.aestronglyMeasurable (f k)).ae_eq_mk
    let Bpos := B k ∩ {x | 0 ≤ fk₀ x}
    let Bneg := B k ∩ {x | fk₀ x < 0}
    have hBpos_m : MeasurableSet Bpos := (hBm k).inter (measurableSet_le measurable_const hfk₀_meas)
    have hBneg_m : MeasurableSet Bneg := (hBm k).inter (measurableSet_lt hfk₀_meas measurable_const)
    have hsplit : B k = Bpos ∪ Bneg := by
      ext x; simp only [Bpos, Bneg, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hx; rcases le_or_gt 0 (fk₀ x) with h | h <;> simp [hx, h]
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint Bpos Bneg := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have h1 : 0 ≤ fk₀ x := hx1.2; have h2 : fk₀ x < 0 := hx2.2; linarith
    have hsum_norm : ∫ x in B k, ‖f k x‖ ∂μ =
        ∫ x in Bpos, ‖f k x‖ ∂μ + ∫ x in Bneg, ‖f k x‖ ∂μ := by
      conv_lhs => rw [hsplit]
      exact setIntegral_union hdisj hBneg_m
        ((integrable_coeFn (f k)).norm.integrableOn (s := Bpos))
        ((integrable_coeFn (f k)).norm.integrableOn (s := Bneg))
    rcases le_or_gt (ε / 2) (∫ x in Bpos, ‖f k x‖ ∂μ) with hpos | hneg
    · refine ⟨Bpos, hBpos_m, inter_subset_left, ?_⟩
      have heq : ∫ x in Bpos, ‖f k x‖ ∂μ = ∫ x in Bpos, f k x ∂μ :=
        setIntegral_congr_ae hBpos_m (hfk₀_ae.mono fun x hx ⟨_, hxpos⟩ ↦ by
          rw [hx, Real.norm_of_nonneg hxpos])
      rw [← heq, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hpos
    · refine ⟨Bneg, hBneg_m, inter_subset_left, ?_⟩
      have heq : ∫ x in Bneg, f k x ∂μ = - ∫ x in Bneg, ‖f k x‖ ∂μ := by
        rw [← integral_neg]
        exact setIntegral_congr_ae hBneg_m (hfk₀_ae.mono fun x hx ⟨_, hxneg⟩ ↦ by
          rw [hx, Real.norm_of_nonpos hxneg.le, neg_neg])
      rw [heq, Real.norm_eq_abs, abs_neg, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      linarith [hge k]
  choose B' hB'm hB'sub hB'ge using hsign
  have hB'disj : Pairwise (Function.onFun Disjoint B') := fun i j hij ↦
    (hBdisj hij).mono (hB'sub i) (hB'sub j)
  let c : ℕ → ℕ → ℝ := fun n j ↦ ∫ x in B' j, f n x ∂μ
  have hc_sum : ∀ n, Summable (fun j ↦ ‖c n j‖) := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_integral_le_integral_norm _)
      (hasSum_integral_iUnion hB'm hB'disj (integrable_coeFn (f n)).norm.integrableOn).summable
  have hc_set : ∀ S : Set ℕ, Tendsto (fun n ↦ ∑' j : S, c n j) atTop (nhds 0) := fun S ↦ by
    have heq : ∀ n, ∑' j : S, c n j = ∫ x in ⋃ j : S, B' j.val, f n x ∂μ := fun n ↦
      (hasSum_integral_iUnion (fun j : S ↦ hB'm j.val)
        (fun a b hab ↦ hB'disj (Subtype.coe_ne_coe.mpr hab))
        (integrable_coeFn (f n)).integrableOn).tsum_eq
    simp_rw [heq]; exact hf_set _ (MeasurableSet.iUnion fun j : S ↦ hB'm j.val)
  obtain ⟨k, hk⟩ := ((phillips_gliding_hump hc_sum hc_set).norm.eventually
    (gt_mem_nhds (show ‖(0 : ℝ)‖ < ε / 2 by simp [hε]))).exists
  linarith [hB'ge k]

private lemma setIntegral_norm_le_sub_add {α : Type u} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℝ 1 μ) (S : Set α) :
    ∫ x in S, ‖u x‖ ∂μ ≤ ∫ x in S, ‖(u - v) x‖ ∂μ + ∫ x in S, ‖v x‖ ∂μ := by
  have hint_f := (integrable_coeFn (u - v)).norm.integrableOn (s := S)
  have hint_v := (integrable_coeFn v).norm.integrableOn (s := S)
  rw [← integral_add hint_f hint_v]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hint_f.add hint_v) ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub u v)] with x hx
  have heq : u x = (u - v) x + v x := by simp only [hx, Pi.sub_apply]; ring
  rw [heq]; exact norm_add_le _ _

private lemma tendsto_setIntegral_sub_of_tendsto_toWeakSpace {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → Lp ℝ 1 μ} {v : Lp ℝ 1 μ}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (u n)) atTop
      (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) v)))
    (E : Set α) :
    Tendsto (fun n ↦ ∫ x in E, (u n - v) x ∂μ) atTop (nhds 0) := by
  have heq : ∀ n, ∫ x in E, (u n - v) x ∂μ = ∫ x in E, u n x ∂μ - ∫ x in E, v x ∂μ := fun n ↦ by
    rw [← integral_sub (integrable_coeFn (u n)).integrableOn (integrable_coeFn v).integrableOn]
    exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub (u n) v))
  simp_rw [heq]
  simpa only [sub_self] using
    (tendsto_setIntegral_of_tendsto_toWeakSpace hu E).sub_const (∫ x in E, v x ∂μ)

private theorem isL1UniformIntegrable_of_isCompact_closure {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → Lp ℝ 1 μ}
    (hcomp : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' Set.range u))) :
    IsL1UniformIntegrable (fun n x ↦ u n x) μ := by
  by_contra hnot
  simp only [IsL1UniformIntegrable, not_forall, not_exists] at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hsingle (i : ℕ) : ∃ δ > 0, ∀ A : Set α, MeasurableSet A →
      μ A < ENNReal.ofReal δ → ∫ x in A, ‖u i x‖ ∂μ < ε := by
    obtain ⟨δ, hδ, h⟩ := isL1UniformIntegrable_single (ι := Unit) (integrable_coeFn (u i)) ε hε
    exact ⟨δ, hδ, fun A hA hμA ↦ by simpa using h A hA hμA ()⟩
  choose δ hδ_pos hδ using hsingle
  have hstep : ∀ (k N : ℕ), ∃ (n : ℕ) (A : Set α), N < n ∧ MeasurableSet A ∧
      μ A < ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ∧ ε ≤ ∫ x in A, ‖u n x‖ ∂μ := by
    intro k N
    let δ₀ : ℝ := min ((1 / 2 : ℝ) ^ (k + 1))
      ((Finset.range (N + 1)).inf' Finset.nonempty_range_add_one δ)
    have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ₀_pos (by norm_num : (1 / 2 : ℝ) < 1)
    have hbad' := not_and.mp (hbad ((1 / 2 : ℝ) ^ (m + 1))) (by positivity)
    push Not at hbad'
    obtain ⟨A, hAm, hμA, n, hge⟩ := hbad'
    have hpow_lt : (1 / 2 : ℝ) ^ (m + 1) < δ₀ :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)).trans_lt hm
    have hn_gt : N < n := by
      by_contra hle; push Not at hle
      have hμ_lt : μ A < ENNReal.ofReal (δ n) := hμA.trans
        ((ENNReal.ofReal_lt_ofReal_iff (hδ_pos n)).mpr (hpow_lt.trans_le
          ((min_le_right _ _).trans (Finset.inf'_le δ
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))))))
      linarith [hδ n A hAm hμ_lt]
    exact ⟨n, A, hn_gt, hAm, hμA.trans
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (hpow_lt.trans_le (min_le_left _ _))), hge⟩
  choose nxt A hnxt_gt hAm hμA hge using hstep
  let seq : ℕ → ℕ × Set α := fun k ↦
    Nat.rec (nxt 0 0, A 0 0) (fun k prev ↦ (nxt (k + 1) prev.1, A (k + 1) prev.1)) k
  let idx : ℕ → ℕ := fun k ↦ (seq k).1
  let setA : ℕ → Set α := fun k ↦ (seq k).2
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (k + 1) (idx k)
  have hsetAm : ∀ k, MeasurableSet (setA k) := fun k ↦ by cases k <;> simp [setA, seq, hAm]
  have hsetA_meas : ∀ k, μ (setA k) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := fun k ↦ by
    cases k with | zero => exact hμA 0 0 | succ n => exact hμA (n + 1) (seq n).1
  have hsetA_ge : ∀ k, ε ≤ ∫ x in setA k, ‖u (idx k) x‖ ∂μ := fun k ↦ by
    cases k with | zero => exact hge 0 0 | succ n => exact hge (n + 1) (seq n).1
  obtain ⟨v, φ, hφ_strict, hφ_lim⟩ :=
    (TauCeti.isCompact_closure_toWeakSpace_iff.mp hcomp) (fun k ↦ u (idx k))
      (fun k ↦ mem_range_self (idx k))
  let f : ℕ → Lp ℝ 1 μ := fun k ↦ u (idx (φ k)) - v
  obtain ⟨δv, hδv_pos, hδv⟩ := isL1UniformIntegrable_single (ι := Unit)
    (integrable_coeFn v) (ε / 4) (by positivity)
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one hδv_pos (by norm_num : (1 / 2 : ℝ) < 1)
  have hf_ge : ∀ k ≥ K₀, ε / 2 ≤ ∫ x in setA (φ k), ‖f k x‖ ∂μ := fun k hk ↦ by
    have hμ_lt : μ (setA (φ k)) < ENNReal.ofReal δv :=
      (hsetA_meas (φ k)).trans ((ENNReal.ofReal_lt_ofReal_iff hδv_pos).mpr
        ((pow_le_pow_of_le_one (by positivity) (by norm_num)
          (hk.trans ((hφ_strict.id_le k).trans (Nat.le_succ _)))).trans_lt hK₀))
    have hv_lt : ∫ x in setA (φ k), ‖v x‖ ∂μ < ε / 4 := by
      simpa using hδv (setA (φ k)) (hsetAm (φ k)) hμ_lt ()
    linarith [hsetA_ge (φ k), setIntegral_norm_le_sub_add (u (idx (φ k))) v (setA (φ k))]
  have hf_ui (k : ℕ) : ∃ δ > 0, ∀ E : Set α, MeasurableSet E →
      μ E < ENNReal.ofReal δ → ∫ x in E, ‖f k x‖ ∂μ < ε / 8 := by
    obtain ⟨δ, hδ, h⟩ := isL1UniformIntegrable_single (ι := Unit)
      (integrable_coeFn (f k)) (ε / 8) (by positivity)
    exact ⟨δ, hδ, fun E hE hμE ↦ by simpa using h E hE hμE ()⟩
  choose δf hδf_pos hδf using hf_ui
  have hψ_step : ∀ k : ℕ, ∃ k' : ℕ, k < k' ∧ (1 / 2 : ℝ) ^ k' < δf k := fun k ↦ by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (hδf_pos k) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨max (k + 1) m, Nat.lt_of_succ_le (le_max_left _ _),
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _)).trans_lt hm⟩
  choose nxtψ hnxtψ_gt hnxtψ_small using hψ_step
  let ψ : ℕ → ℕ := fun r ↦ Nat.rec K₀ (fun _ prev ↦ nxtψ prev) r
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun r ↦ hnxtψ_gt (ψ r)
  have hψ_ge_K₀ : ∀ r, K₀ ≤ ψ r := fun r ↦ by
    induction r with
    | zero => simp [ψ]
    | succ r ih => exact ih.trans (hψ_strict (Nat.lt_succ_self r)).le
  let T : ℕ → Set α := fun r ↦ ⋃ s : ℕ, setA (φ (ψ (r + 1 + s)))
  have hTm : ∀ r, MeasurableSet (T r) := fun r ↦
    MeasurableSet.iUnion fun s ↦ hsetAm (φ (ψ (r + 1 + s)))
  have hT_meas : ∀ r, μ (T r) < ENNReal.ofReal (δf (ψ r)) := by
    intro r
    have hle_sum : μ (T r) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (ψ (r + 1))) := by
      refine ((measure_iUnion_le _).trans (tsum_le_tsum fun s ↦
        (hsetA_meas _).le.trans (ENNReal.ofReal_le_ofReal
          (pow_le_pow_of_le_one (by positivity) (by norm_num) ?_)))).trans_eq
        (ennr_tsum_half_pow (ψ (r + 1)))
      have h1 : ψ (r + 1) + s ≤ ψ (r + 1 + s) := by
        induction s with
        | zero => simp
        | succ s ih =>
          rw [← Nat.add_assoc]
          exact Nat.succ_le_of_lt (ih.trans_lt (hψ_strict (Nat.lt_succ_self (r + 1 + s))))
      exact Nat.add_le_add_right (h1.trans (hφ_strict.id_le _)) 1
    exact hle_sum.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hδf_pos (ψ r))).mpr (hnxtψ_small (ψ r)))
  let B : ℕ → Set α := fun r ↦ setA (φ (ψ r)) \ T r
  have hBm : ∀ r, MeasurableSet (B r) := fun r ↦ (hsetAm _).diff (hTm r)
  have hBdisj : Pairwise (Function.onFun Disjoint B) := by
    intro r₁ r₂ hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    refine disjoint_iff_inf_le.mpr fun x ⟨hx1, hx2⟩ ↦ hx1.2 ?_
    refine mem_iUnion.mpr ⟨r₂ - (r₁ + 1), ?_⟩
    rw [Nat.add_sub_of_le hlt]; exact hx2.1
  have hB_ge : ∀ r, (3 / 8) * ε ≤ ∫ x in B r, ‖f (ψ r) x‖ ∂μ := fun r ↦ by
    have hsub : setA (φ (ψ r)) ⊆ B r ∪ T r := fun x hx ↦
      by_cases (fun hxT : x ∈ T r ↦ Or.inr hxT) (fun hxT ↦ Or.inl ⟨hx, hxT⟩)
    have hle1 := setIntegral_norm_mono_set (integrable_coeFn (f (ψ r))) hsub
    have hle2 := setIntegral_norm_union_le (integrable_coeFn (f (ψ r))) (hBm r) (hTm r)
    have hT_lt := hδf (ψ r) (T r) (hTm r) (hT_meas r)
    linarith [hf_ge (ψ r) (hψ_ge_K₀ r)]
  exact not_exists_pair_disjoint_setIntegral_ge
    (fun E _ ↦
      (tendsto_setIntegral_sub_of_tendsto_toWeakSpace hφ_lim E).comp hψ_strict.tendsto_atTop)
    hBm hBdisj (by positivity : 0 < (3 / 8) * ε) hB_ge

private theorem isL1Tight_of_isCompact_closure {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → Lp ℝ 1 μ}
    (hcomp : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' Set.range u))) :
    IsL1Tight (fun n x ↦ u n x) μ := by
  by_contra hnot
  simp only [IsL1Tight, not_forall, not_exists] at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hsingle (i : ℕ) : ∃ G : Set α, MeasurableSet G ∧ μ G < ⊤ ∧
      ∫ x in Gᶜ, ‖u i x‖ ∂μ < ε := by
    obtain ⟨G, hGm, hGfin, hG⟩ := isL1Tight_single (ι := Unit) (integrable_coeFn (u i)) ε hε
    exact ⟨G, hGm, hGfin, by simpa using hG ()⟩
  choose G hGm hGfin hG using hsingle
  have hstep : ∀ (p : ℕ × Set α), MeasurableSet p.2 → μ p.2 < ⊤ →
      ∃ (n : ℕ) (B : Set α), p.1 < n ∧ MeasurableSet B ∧ Disjoint B p.2 ∧
        μ (p.2 ∪ B) < ⊤ ∧ (3 / 4) * ε ≤ ∫ x in B, ‖u n x‖ ∂μ := by
    rintro ⟨n_prev, E_prev⟩ hEm hEfin
    let F : Set α := E_prev ∪ ⋃ i ∈ Finset.range (n_prev + 1), G i
    have hFm : MeasurableSet F := hEm.union (Finset.measurableSet_biUnion _ fun i _ ↦ hGm i)
    have hFfin : μ F < ⊤ := measure_union_lt_top hEfin
      ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun i _ ↦ hGfin i))
    have hbad' := hbad F; push Not at hbad'
    obtain ⟨n, hge⟩ := hbad' hFm hFfin
    have hn_gt : n_prev < n := by
      by_contra hle; push Not at hle
      have hmem : n ∈ Finset.range (n_prev + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      have hsubF : G n ⊆ F :=
        subset_union_of_subset_right (subset_biUnion_of_mem (u := G) hmem) E_prev
      have hle' := setIntegral_norm_mono_set (integrable_coeFn (u n)) (compl_subset_compl.mpr hsubF)
      linarith [hG n]
    obtain ⟨H, hHm, hHfin, hH⟩ := isL1Tight_single (ι := Unit)
      (integrable_coeFn (u n)) (ε / 4) (by positivity)
    let B : Set α := H \ E_prev
    have hBm : MeasurableSet B := hHm.diff hEm
    have hgeE := hge.trans (setIntegral_norm_mono_set (integrable_coeFn (u n))
      (compl_subset_compl.mpr subset_union_left))
    have hle1 : ∫ x in E_prevᶜ, ‖u n x‖ ∂μ ≤ ∫ x in B ∪ Hᶜ, ‖u n x‖ ∂μ :=
      setIntegral_norm_mono_set (integrable_coeFn (u n))
        (fun x hx ↦ by_cases (fun hxH : x ∈ H ↦ Or.inl ⟨hxH, hx⟩) (fun hxH ↦ Or.inr hxH))
    have hle2 := setIntegral_norm_union_le (integrable_coeFn (u n)) hBm hHm.compl
    have hH' : ∫ x in Hᶜ, ‖u n x‖ ∂μ < ε / 4 := by simpa using hH ()
    exact ⟨n, B, hn_gt, hBm, disjoint_sdiff_self_left,
      measure_union_lt_top hEfin ((measure_mono sdiff_subset).trans_lt hHfin), by linarith⟩
  let State := {p : ℕ × Set α // MeasurableSet p.2 ∧ μ p.2 < ⊤}
  have hstep' : ∀ s : State, ∃ (n : ℕ) (B : Set α) (s' : State),
      s.val.1 < n ∧ MeasurableSet B ∧ Disjoint B s.val.2 ∧ s'.val = (n, s.val.2 ∪ B) ∧
      (3 / 4) * ε ≤ ∫ x in B, ‖u n x‖ ∂μ := fun s ↦ by
    obtain ⟨n, B, hn, hBm, hdisj, hunion_fin, hmass⟩ := hstep s.val s.property.1 s.property.2
    exact ⟨n, B, ⟨(n, s.val.2 ∪ B), s.property.1.union hBm, hunion_fin⟩, hn, hBm, hdisj, rfl, hmass⟩
  choose nxt B nxtS hnxt_gt hBm hBdisj hnxtS_eq hBmass using hstep'
  let st : ℕ → State := fun k ↦
    Nat.rec ⟨(0, ∅), MeasurableSet.empty, by simp⟩ (fun _ prev ↦ nxtS prev) k
  have hst_set : ∀ k, (st (k + 1)).val.2 = (st k).val.2 ∪ B (st k) := fun k ↦ by
    simp only [st, hnxtS_eq]
  have hst_mono : Monotone (fun k ↦ (st k).val.2) := monotone_nat_of_le_succ fun k ↦ by
    rw [hst_set]; exact subset_union_left
  let idx : ℕ → ℕ := fun k ↦ nxt (st k)
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ by
    have heq : (st (k + 1)).val.1 = idx k := by simp only [st, idx, hnxtS_eq]
    simpa only [idx, heq] using hnxt_gt (st (k + 1))
  let setB : ℕ → Set α := fun k ↦ B (st k)
  have hsetBm : ∀ k, MeasurableSet (setB k) := fun k ↦ hBm (st k)
  have hsetB_disj : Pairwise (Function.onFun Disjoint setB) := by
    intro i j hne
    wlog hlt : i < j generalizing i j
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    exact (hBdisj (st j)).symm.mono_left
      ((by rw [hst_set]; exact subset_union_right : setB i ⊆ (st (i + 1)).val.2).trans
        (hst_mono hlt))
  obtain ⟨v, φ, hφ_strict, hφ_lim⟩ :=
    (TauCeti.isCompact_closure_toWeakSpace_iff.mp hcomp) (fun k ↦ u (idx k))
      (fun k ↦ mem_range_self (idx k))
  let f : ℕ → Lp ℝ 1 μ := fun k ↦ u (idx (φ k)) - v
  have hsum_v : Summable (fun k ↦ ∫ x in setB (φ k), ‖v x‖ ∂μ) :=
    (hasSum_integral_iUnion (fun k ↦ hsetBm (φ k))
      (fun i j hij ↦ hsetB_disj (hφ_strict.injective.ne hij))
      (integrable_coeFn v).norm.integrableOn).summable
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hsum_v.tendsto_atTop_zero (ε / 4) (by positivity)
  have hB'_ge : ∀ r, ε / 2 ≤ ∫ x in setB (φ (K₀ + r)), ‖f (K₀ + r) x‖ ∂μ := fun r ↦ by
    have hv_lt : ∫ x in setB (φ (K₀ + r)), ‖v x‖ ∂μ < ε / 4 := by
      have h1 := hK₀ (K₀ + r) (Nat.le_add_right K₀ r)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
    linarith [hBmass (st (φ (K₀ + r))),
      setIntegral_norm_le_sub_add (u (idx (φ (K₀ + r)))) v (setB (φ (K₀ + r)))]
  exact not_exists_pair_disjoint_setIntegral_ge (f := fun r ↦ f (K₀ + r))
    (fun E _ ↦ (tendsto_setIntegral_sub_of_tendsto_toWeakSpace hφ_lim E).comp
      (tendsto_atTop_mono (fun r ↦ Nat.le_add_left r K₀) tendsto_id))
    (fun r ↦ hsetBm (φ (K₀ + r)))
    (fun i j hij ↦ hsetB_disj (hφ_strict.injective.ne fun heq ↦ hij (Nat.add_left_cancel heq)))
    (half_pos hε) hB'_ge

end PhillipsGlidingHump

section TruncateAndDiagonal

private theorem norm_le_of_tendsto_toWeakSpace {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {z : ℕ → Lp ℝ 1 μ} {z₀ : Lp ℝ 1 μ}
    (hz : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (z k)) atTop
      (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) z₀)))
    {R : ℝ} (hR : ∀ k, ‖z k‖ ≤ R) : ‖z₀‖ ≤ R := by
  obtain ⟨φ, hφ_norm, hφ_apply⟩ := exists_dual_vector'' (𝕜 := ℝ) z₀
  have hlim : Tendsto (fun k ↦ φ (z k)) atTop (nhds (φ z₀)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hz φ
  have hR_nonneg : 0 ≤ R := (norm_nonneg (z 0)).trans (hR 0)
  have hle : φ z₀ ≤ R := le_of_tendsto' hlim fun k ↦
    (Real.le_norm_self _).trans ((φ.le_opNorm _).trans
      ((mul_le_mul hφ_norm (hR k) (norm_nonneg _) zero_le_one).trans_eq (one_mul R)))
  simpa [hφ_apply] using hle

private def restrictL2ToL1CLM {α : Type u} [MeasurableSpace α] (μ : Measure α)
    {X : Set α} (hXm : MeasurableSet X) (hXfin : μ X < ⊤) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (zeroExtendL1CLM μ hXm).comp (X.LpToL1RestrictCLM (𝕜 := ℝ) (p := 2) hXfin)

private theorem restrictL2ToL1CLM_coeFn {α : Type u} [MeasurableSpace α] (μ : Measure α)
    {X : Set α} (hXm : MeasurableSet X) (hXfin : μ X < ⊤) (f : Lp ℝ 2 μ) :
    (restrictL2ToL1CLM μ hXm hXfin f : α → ℝ) =ᵐ[μ] X.indicator f := by
  simp only [restrictL2ToL1CLM, ContinuousLinearMap.comp_apply]
  filter_upwards [zeroExtendL1CLM_coeFn μ hXm (X.LpToL1RestrictCLM (𝕜 := ℝ) (p := 2) hXfin f),
    (ae_restrict_iff' hXm).1
      (Set.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) (p := 2) (μ := μ) X hXfin f)] with x hx1 hx2
  by_cases hx : x ∈ X <;> simp [hx, hx1, hx2]

private theorem exists_subseq_tendsto_toWeakSpace_of_ui_tight {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {w : ℕ → Lp ℝ 1 μ}
    (hbdd : Bornology.IsBounded (Set.range w))
    (hui : IsL1UniformIntegrable (fun k x ↦ w k x) μ)
    (htight : IsL1Tight (fun k x ↦ w k x) μ) :
    ∃ (v : Lp ℝ 1 μ) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (w (σ k))) atTop
        (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) v)) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Lp ℝ 1 μ)
  let C₀ : ℝ := max 1 R
  have hC₀_pos : 0 < C₀ := by positivity
  have hw_bound : ∀ k, ‖w k‖ ≤ C₀ := fun k ↦ by
    have hmem := hR (mem_range_self k)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_right _ _)
  choose X hXm hXfin hX_tail using fun m : ℕ ↦ htight (1 / (2 * ((m : ℝ) + 1))) (by positivity)
  choose δ hδ_pos hδ_ui using fun m : ℕ ↦ hui (1 / (2 * ((m : ℝ) + 1))) (by positivity)
  let M : ℕ → ℝ := fun m ↦ max 1 (2 * C₀ / δ m)
  have hM_pos : ∀ m, 0 < M m := fun m ↦ by positivity
  let w₀ : ℕ → α → ℝ := fun k ↦ (Lp.aestronglyMeasurable (w k)).mk (w k)
  have hw₀_meas : ∀ k, Measurable (w₀ k) := fun k ↦
    (Lp.aestronglyMeasurable (w k)).stronglyMeasurable_mk.measurable
  have hw₀_ae : ∀ k, (w k : α → ℝ) =ᵐ[μ] w₀ k := fun k ↦
    (Lp.aestronglyMeasurable (w k)).ae_eq_mk
  let S : ℕ → ℕ → Set α := fun m k ↦ X m ∩ {x | ‖w₀ k x‖ < M m}
  have hSm : ∀ m k, MeasurableSet (S m k) := fun m k ↦
    (hXm m).inter (measurableSet_lt (hw₀_meas k).norm measurable_const)
  let truncFn : ℕ → ℕ → α → ℝ := fun m k ↦ (S m k).indicator (w₀ k)
  have htrunc_le_ind : ∀ m k x, ‖truncFn m k x‖ ≤ (X m).indicator (fun _ : α ↦ M m) x := by
    intro m k x
    by_cases hxS : x ∈ S m k
    · simp only [truncFn, indicator_of_mem hxS, indicator_of_mem hxS.1]; exact hxS.2.le
    · simp only [truncFn, indicator_of_notMem hxS]; rw [_root_.norm_zero]
      exact indicator_nonneg (fun _ _ ↦ (hM_pos m).le) x
  have htrunc_mem : ∀ (p : ℝ≥0∞) (m k : ℕ), MemLp (truncFn m k) p μ := fun p m k ↦
    (memLp_indicator_const p (hXm m).nullMeasurableSet (M m) (Or.inr (hXfin m).ne)).mono
      ((hw₀_meas k).indicator (hSm m k)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ (hM_pos m).le) x)]
        exact htrunc_le_ind m k x)
  let T2 : ℕ → ℕ → Lp ℝ 2 μ := fun m k ↦ (htrunc_mem 2 m k).toLp (truncFn m k)
  let T1 : ℕ → ℕ → Lp ℝ 1 μ := fun m k ↦ (htrunc_mem 1 m k).toLp (truncFn m k)
  have hT2_bdd : ∀ m, Bornology.IsBounded (Set.range (T2 m)) := fun m ↦ by
    let c₀ : Lp ℝ 2 μ :=
      (memLp_indicator_const 2 (hXm m).nullMeasurableSet (M m) (Or.inr (hXfin m).ne)).toLp _
    refine isBounded_iff_forall_norm_le.mpr ⟨‖c₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top c₀) ?_
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _), eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    exact eLpNorm_mono_real ((hw₀_meas k).indicator (hSm m k)).aestronglyMeasurable
      (htrunc_le_ind m k)
  have hT1_approx : ∀ m k, ‖w k - T1 m k‖ ≤ 1 / ((m : ℝ) + 1) := fun m k ↦ by
    have hlevel_meas : MeasurableSet {x | M m ≤ ‖w₀ k x‖} :=
      measurableSet_le measurable_const (hw₀_meas k).norm
    have hlevel_lt : μ {x | M m ≤ ‖w₀ k x‖} < ENNReal.ofReal (δ m) := by
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
        (hw₀_meas k).norm.ennreal_ofReal.aemeasurable (ENNReal.ofReal (M m))
      have hlint_eq : ∫⁻ x, ENNReal.ofReal ‖w₀ k x‖ ∂μ ≤ ENNReal.ofReal C₀ := by
        have h1 : ∫⁻ x, ENNReal.ofReal ‖w₀ k x‖ ∂μ = eLpNorm (w k) 1 μ := by
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (w k))]
          exact lintegral_congr_ae ((hw₀_ae k).mono fun x hx ↦ by
            dsimp only; rw [← hx, ofReal_norm])
        rw [h1, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (w k)), ← Lp.norm_def]
        exact ENNReal.ofReal_le_ofReal (hw_bound k)
      have hmul : ENNReal.ofReal (M m) * μ {x | M m ≤ ‖w₀ k x‖} ≤ ENNReal.ofReal C₀ :=
        ((mul_le_mul_of_nonneg_left (measure_mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
          bot_le).trans hmarkov).trans hlint_eq
      have hdiv : μ {x | M m ≤ ‖w₀ k x‖} ≤ ENNReal.ofReal (C₀ / M m) := by
        rw [ENNReal.ofReal_div_of_pos (hM_pos m), ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.mpr (hM_pos m)).ne') (Or.inl ENNReal.ofReal_ne_top),
          mul_comm]
        exact hmul
      refine hdiv.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hδ_pos m)).mpr ?_)
      rw [div_lt_iff₀ (hM_pos m)]
      have hMm : 2 * C₀ / δ m ≤ M m := le_max_right _ _
      rw [div_le_iff₀ (hδ_pos m)] at hMm
      linarith
    have hae_diff : (⇑(w k - T1 m k) : α → ℝ) =ᵐ[μ] (S m k)ᶜ.indicator (w k) := by
      filter_upwards [Lp.coeFn_sub (w k) (T1 m k), MemLp.coeFn_toLp (htrunc_mem 1 m k),
        hw₀_ae k] with x hsub ht hw
      dsimp only [truncFn] at ht
      by_cases hxS : x ∈ S m k
      · simp only [Pi.sub_apply] at hsub
        rw [hsub, ht, indicator_of_mem hxS, hw, sub_self,
          indicator_of_notMem (notMem_compl_iff.mpr hxS)]
      · simp only [Pi.sub_apply] at hsub
        rw [hsub, ht, indicator_of_notMem hxS, sub_zero, indicator_of_mem hxS]
    have haesm := (Lp.aestronglyMeasurable (w k)).mono_measure
      (Measure.restrict_le_self (s := (S m k)ᶜ))
    have hnorm_eq : ‖w k - T1 m k‖ = ∫ x in (S m k)ᶜ, ‖w k x‖ ∂μ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hae_diff,
        eLpNorm_indicator_eq_eLpNorm_restrict (hSm m k).compl.nullMeasurableSet,
        eLpNorm_one_eq_lintegral_eNorm haesm, ← integral_norm_eq_lintegral_eNorm haesm]
    have hle1 : ∫ x in (S m k)ᶜ, ‖w k x‖ ∂μ ≤
        ∫ x in (X m)ᶜ ∪ {x | M m ≤ ‖w₀ k x‖}, ‖w k x‖ ∂μ :=
      setIntegral_norm_mono_set (integrable_coeFn (w k)) fun x hx ↦ by
        simp only [S, mem_compl_iff, mem_inter_iff, mem_union, mem_ofPred_eq, not_and_or,
          not_lt] at hx ⊢
        exact hx
    have hle2 := setIntegral_norm_union_le (integrable_coeFn (w k)) (hXm m).compl hlevel_meas
    have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
      field_simp; ring
    rw [hnorm_eq]
    linarith [hX_tail m k, hδ_ui m {x | M m ≤ ‖w₀ k x‖} hlevel_meas hlevel_lt k]
  have hL2_surj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 2 μ)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) (μ := μ)
      (by norm_num : (1 : ℝ≥0∞) < 2) (by simp)
  have hT1_eq (m k : ℕ) : restrictL2ToL1CLM μ (hXm m) (hXfin m) (T2 m k) = T1 m k := by
    refine Lp.ext ?_
    filter_upwards [restrictL2ToL1CLM_coeFn μ (hXm m) (hXfin m) (T2 m k),
      MemLp.coeFn_toLp (htrunc_mem 2 m k), MemLp.coeFn_toLp (htrunc_mem 1 m k)] with x h1 h2 h3
    dsimp only [truncFn] at h2 h3
    rw [h1, h3]
    by_cases hxX : x ∈ X m
    · rw [indicator_of_mem hxX, h2]
    · rw [indicator_of_notMem hxX, indicator_of_notMem fun (h : x ∈ S m k) ↦ hxX h.1]
  have hsubseq_m : ∀ (m : ℕ) (ρ : ℕ → ℕ), ∃ (y : Lp ℝ 1 μ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (T1 m (ρ (ψ k)))) atTop
        (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) y)) := fun m ρ ↦ by
    obtain ⟨g, ψ, hψ_strict, hg_lim⟩ :=
      (TauCeti.isCompact_closure_toWeakSpace_iff.mp
        (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hL2_surj (hT2_bdd m)))
        (fun k ↦ T2 m (ρ k)) (fun k ↦ mem_range_self (ρ k))
    let L := restrictL2ToL1CLM μ (hXm m) (hXfin m)
    refine ⟨L g, ψ, hψ_strict, ?_⟩
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hg_lim ⊢
    intro φ; simpa only [← hT1_eq m, L, ContinuousLinearMap.comp_apply] using hg_lim (φ.comp L)
  let DiagState := Σ y : Lp ℝ 1 μ, {φ : ℕ → ℕ // StrictMono φ}
  obtain ⟨y₀, φ₀, hφ₀_strict, hφ₀_lim⟩ := hsubseq_m 0 id
  have hdiag_step : ∀ (m : ℕ) (s : DiagState),
      ∃ s' : DiagState, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ s'.2.val = s.2.val ∘ ψ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (T1 (m + 1) (s'.2.val k))) atTop
          (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) s'.1)) := fun m s ↦ by
    obtain ⟨y', ψ, hψ_strict, hy'_lim⟩ := hsubseq_m (m + 1) s.2.val
    exact ⟨⟨y', ⟨s.2.val ∘ ψ, s.2.property.comp hψ_strict⟩⟩, ψ, hψ_strict, rfl, hy'_lim⟩
  choose nxtD ψD hψD_strict hnxtD_eq hnxtD_lim using hdiag_step
  let dSt : ℕ → DiagState := fun m ↦
    Nat.rec ⟨y₀, ⟨φ₀, hφ₀_strict⟩⟩ (fun m prev ↦ nxtD m prev) m
  let φ : ℕ → ℕ → ℕ := fun m ↦ (dSt m).2.val
  let y : ℕ → Lp ℝ 1 μ := fun m ↦ (dSt m).1
  have hφ_strict : ∀ m, StrictMono (φ m) := fun m ↦ (dSt m).2.property
  have hy_lim : ∀ m, Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (T1 m (φ m k))) atTop
      (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) (y m))) := fun m ↦ by
    cases m with
    | zero => simp only [dSt, φ, y, id_eq] at hφ₀_lim ⊢; exact hφ₀_lim
    | succ m => simpa only [dSt, φ, y] using hnxtD_lim m (dSt m)
  have hφ_sub : ∀ m k, m ≤ k → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ φ k = φ m ∘ ψ := by
    intro m k hmk
    induction k, hmk using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ k _ ih =>
      obtain ⟨ψ₁, hψ₁, h1⟩ := ih
      refine ⟨ψ₁ ∘ ψD k (dSt k), hψ₁.comp (hψD_strict k (dSt k)), ?_⟩
      change ↑(nxtD k (dSt k)).snd = φ m ∘ ψ₁ ∘ ψD k (dSt k)
      rw [hnxtD_eq k (dSt k)]
      change φ k ∘ ψD k (dSt k) = φ m ∘ ψ₁ ∘ ψD k (dSt k)
      rw [h1]
      rfl
  let σ : ℕ → ℕ := fun k ↦ φ k k
  have hσ_strict : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
    have h3 : φ k (ψD k (dSt k) (k + 1)) = σ (k + 1) := by
      dsimp only [σ, φ, dSt]
      rw [hnxtD_eq k (dSt k)]
      rfl
    change φ k k < σ (k + 1); rw [← h3]
    exact ((hφ_strict k) (Nat.lt_succ_self k)).trans_le
      ((hφ_strict k).monotone ((hψD_strict k (dSt k)).id_le (k + 1)))
  have hT1_diag_lim : ∀ m : ℕ,
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (T1 m (σ k))) atTop
        (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) (y m))) := fun m ↦ by
    rw [tendsto_atTop']
    intro U hU
    obtain ⟨K, hK⟩ := tendsto_atTop'.mp (hy_lim m) U hU
    refine ⟨max m K, fun k hk ↦ ?_⟩
    obtain ⟨ψ, hψ, hcomp⟩ := hφ_sub m k ((le_max_left m K).trans hk)
    have hσk : σ k = φ m (ψ k) := by simp only [σ, hcomp, Function.comp_apply]
    rw [hσk]; exact hK (ψ k) (((le_max_right m K).trans hk).trans (hψ.id_le k))
  have hy_cauchy_bound : ∀ m m', ‖y m - y m'‖ ≤ 1 / ((m : ℝ) + 1) + 1 / ((m' : ℝ) + 1) :=
    fun m m' ↦ norm_le_of_tendsto_toWeakSpace (z := fun k ↦ T1 m (σ k) - T1 m' (σ k))
      (by simpa only [map_sub] using (hT1_diag_lim m).sub (hT1_diag_lim m'))
      (fun k ↦ (norm_sub_le_norm_sub_add_norm_sub _ (w (σ k)) _).trans
        (by rw [norm_sub_rev]; exact add_le_add (hT1_approx m _) (hT1_approx m' _)))
  have hy_cauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
    refine ⟨N, fun m hm m' hm' ↦ ?_⟩
    rw [dist_eq_norm']
    have hsmall : ∀ k ≥ N, 1 / ((k : ℝ) + 1) < ε / 4 := fun k hk ↦ by
      rw [div_lt_iff₀ (by positivity)]
      have : 4 / ε < (k : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hk)
      rw [div_lt_iff₀ hε] at this; linarith
    linarith [hy_cauchy_bound m' m, hsmall m hm, hsmall m' hm']
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hyv_bound : ∀ m, ‖y m - v‖ ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hle := le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hv_lim).norm
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun m' ↦ hy_cauchy_bound m m')
    linarith
  refine ⟨v, σ, hσ_strict, ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro φ_dual
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Cφ : ℝ := ‖φ_dual‖ + 1
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * Cφ / ε)
  have hm_small : Cφ * (1 / ((m : ℝ) + 1)) < ε / 4 := by
    have : 4 * Cφ / ε < (m : ℝ) + 1 := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    rw [div_lt_iff₀ hε] at this; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 (hT1_diag_lim m) φ_dual)
    (ε / 2) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : ‖φ_dual (w (σ k)) - φ_dual (T1 m (σ k))‖ < ε / 4 := by
    rw [← map_sub]
    exact (φ_dual.le_opNorm _).trans_lt ((mul_le_mul (by simp [Cφ]) (hT1_approx m (σ k))
      (norm_nonneg _) (by positivity)).trans_lt hm_small)
  have h2 : ‖φ_dual (T1 m (σ k)) - φ_dual (y m)‖ < ε / 2 := by
    simp_rw [Real.dist_eq] at hK; exact hK k hk
  have h3 : ‖φ_dual (y m) - φ_dual v‖ < ε / 4 := by
    rw [← map_sub]
    exact (φ_dual.le_opNorm _).trans_lt ((mul_le_mul (by simp [Cφ]) (hyv_bound m)
      (norm_nonneg _) (by positivity)).trans_lt hm_small)
  have hdecomp : φ_dual (w (σ k)) - φ_dual v =
      (φ_dual (w (σ k)) - φ_dual (T1 m (σ k))) +
      (φ_dual (T1 m (σ k)) - φ_dual (y m)) +
      (φ_dual (y m) - φ_dual v) := by ring
  calc ‖φ_dual (w (σ k)) - φ_dual v‖
      = ‖(φ_dual (w (σ k)) - φ_dual (T1 m (σ k))) +
          (φ_dual (T1 m (σ k)) - φ_dual (y m)) +
          (φ_dual (y m) - φ_dual v)‖ := by rw [hdecomp]
    _ ≤ ‖(φ_dual (w (σ k)) - φ_dual (T1 m (σ k))) +
          (φ_dual (T1 m (σ k)) - φ_dual (y m))‖ + ‖φ_dual (y m) - φ_dual v‖ := norm_add_le _ _
    _ ≤ ‖φ_dual (w (σ k)) - φ_dual (T1 m (σ k))‖ +
          ‖φ_dual (T1 m (σ k)) - φ_dual (y m)‖ + ‖φ_dual (y m) - φ_dual v‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

end TruncateAndDiagonal

section DunfordPettisMain

/-- **Dunford–Pettis Theorem**: on an arbitrary measure space `(α, μ)`, the weak closure of the
range of a sequence `(uₙ)` in `Lp ℝ 1 μ` is compact if and only if `(uₙ)` is norm-bounded,
`L¹`-uniformly integrable, and `L¹`-tight. -/
theorem isCompact_closure_toWeakSpace_range_iff {α : Type u} [MeasurableSpace α]
    {μ : Measure α} (u : ℕ → Lp ℝ 1 μ) :
    IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' Set.range u)) ↔
      Bornology.IsBounded (Set.range u) ∧
        IsL1UniformIntegrable (fun n x ↦ u n x) μ ∧
        IsL1Tight (fun n x ↦ u n x) μ := by
  constructor
  · intro hcomp
    refine ⟨?_, isL1UniformIntegrable_of_isCompact_closure hcomp,
      isL1Tight_of_isCompact_closure hcomp⟩
    exact TauCeti.isBounded_of_forall_tendsto_subseq_toWeakSpace
      (TauCeti.isCompact_closure_toWeakSpace_iff.mp hcomp)
  · rintro ⟨hbdd, hui, htight⟩
    rw [TauCeti.isCompact_closure_toWeakSpace_iff]
    intro w hw
    choose idx hidx using hw
    have hw_eq : w = fun k ↦ u (idx k) := funext fun k ↦ (hidx k).symm
    rw [hw_eq]
    refine exists_subseq_tendsto_toWeakSpace_of_ui_tight ?_ (hui.comp idx) (htight.comp idx)
    exact hbdd.subset (range_comp_subset_range idx u)

end DunfordPettisMain

end Lp

end MeasureTheory
