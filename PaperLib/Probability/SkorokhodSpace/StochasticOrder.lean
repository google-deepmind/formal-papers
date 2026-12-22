module

public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.StochasticOrder.Basic
public import TauCeti.Probability.StochasticOrder.Conditional
public import TauCeti.Probability.StochasticOrder.Coupling
public import TauCeti.Probability.StochasticOrder.Density
public import TauCeti.Probability.StochasticOrder.Dispersive
public import TauCeti.Probability.StochasticOrder.HazardRate
public import TauCeti.Probability.StochasticOrder.Integral
public import TauCeti.Probability.StochasticOrder.LikelihoodRatio
public import TauCeti.Probability.StochasticOrder.Mixture
public import TauCeti.Probability.StochasticOrder.Sequential
public import TauCeti.Probability.StochasticOrder.UpperSets
public import TauCeti.Probability.StochasticOrder.WeakLimit

import PaperLib.Probability.SkorokhodSpace.Cylindrical
import Mathlib.MeasureTheory.Function.Floor

/-!
# Pointwise Order and First-Order Stochastic Dominance on Skorokhod Space

This module equips the half-line Skorokhod space $D([0, \infty), E)$
(`ProbabilityTheory.SkorokhodSpace`) with its pointwise preorder and partial order, develops
first-order stochastic dominance (`ProbabilityTheory.StochasticLe`) on general preordered measurable
spaces, and specializes the resulting comparison calculus to Borel probability laws and path
functionals on `ProbabilityTheory.SkorokhodSpace ℝ`.

## Main declarations

- **Pointwise order on $D([0, \infty), E)$**:
  `ProbabilityTheory.SkorokhodSpace.instPreorder`,
  `ProbabilityTheory.SkorokhodSpace.instPartialOrder`,
  `ProbabilityTheory.SkorokhodSpace.le_def`,
  `ProbabilityTheory.SkorokhodSpace.monotone_eval`,
  `ProbabilityTheory.SkorokhodSpace.monotone_const`.
- **First-order stochastic dominance on preordered measurable spaces**:
  `ProbabilityTheory.StochasticLe`, `ProbabilityTheory.stochasticLe_def`,
  `ProbabilityTheory.StochasticLe.refl`, `ProbabilityTheory.StochasticLe.trans`,
  `ProbabilityTheory.StochasticLe.map`, `ProbabilityTheory.stochasticLe_iff_lintegral`,
  `ProbabilityTheory.StochasticLe.lintegral_le`,
  `ProbabilityTheory.StochasticLe.measure_le_of_isUpperSet`,
  `ProbabilityTheory.StochasticLe.measureReal_le_of_isUpperSet`,
  `ProbabilityTheory.StochasticLe.integral_le`,
  `ProbabilityTheory.stochasticLe_map_of_ae_le`,
  `IsCoupling.stochasticLe_of_ae_fst_le_snd`.
- **Coordinate tails, joint measurability, positive occupation time, and sharpness on
  $D([0, \infty), \mathbb{R})$**:
  `ProbabilityTheory.StochasticLe.measure_eval_gt_le`,
  `ProbabilityTheory.StochasticLe.measureReal_eval_gt_le`,
  `ProbabilityTheory.StochasticLe.cdf_eval_le`,
  `ProbabilityTheory.SkorokhodSpace.measurable_uncurry_eval`,
  `ProbabilityTheory.SkorokhodSpace.posOccupationTime`,
  `ProbabilityTheory.SkorokhodSpace.measurable_posOccupationTime`,
  `ProbabilityTheory.SkorokhodSpace.monotone_posOccupationTime`,
  `ProbabilityTheory.StochasticLe.lintegral_posOccupationTime_le`,
  `ProbabilityTheory.SkorokhodSpace.stochasticLe_dirac_const_iff`,
  `ProbabilityTheory.SkorokhodSpace.exists_cdf_eval_eq_not_stochasticLe`.

## References

* Royi Jacobovic, Daniel Stiebel, *When does admission control reduce congestion? A stochastic
  ordering approach*, arXiv:2607.29439 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Pointwise Preorder and Partial Order on `SkorokhodSpace E` -/

namespace SkorokhodSpace

section Preorder

variable {E : Type*} [TopologicalSpace E] [Preorder E]

/-- Pointwise preorder on `SkorokhodSpace E`: `u ≤ v` holds if and only if `u t ≤ v t` for every
`t : ℝ≥0`. -/
instance instPreorder : Preorder (SkorokhodSpace E) :=
  Preorder.lift (DFunLike.coe : SkorokhodSpace E → ℝ≥0 → E)

/-- Pointwise order characterization on `SkorokhodSpace E`. -/
@[simp]
theorem le_def {u v : SkorokhodSpace E} : u ≤ v ↔ ∀ t, u t ≤ v t :=
  Iff.rfl

/-- Every coordinate evaluation functional `u ↦ u t` on `SkorokhodSpace E` is monotone with respect
to the pointwise order. -/
theorem monotone_eval (t : ℝ≥0) : Monotone (fun u : SkorokhodSpace E ↦ u t) :=
  fun _ _ h ↦ h t

/-- Embedding constant values into `SkorokhodSpace E` is monotone. -/
theorem monotone_const : Monotone (@SkorokhodSpace.const E _) :=
  fun _ _ h _ ↦ h

end Preorder

section PartialOrder

variable {E : Type*} [TopologicalSpace E] [PartialOrder E]

/-- Pointwise partial order on `SkorokhodSpace E` when `E` is partially ordered. -/
instance instPartialOrder : PartialOrder (SkorokhodSpace E) :=
  PartialOrder.lift (DFunLike.coe : SkorokhodSpace E → ℝ≥0 → E) DFunLike.coe_injective

end PartialOrder

end SkorokhodSpace

/-! ### Part 2: First-Order Stochastic Dominance on Preordered Measurable Spaces -/

section StochasticLe

variable {α : Type*} [MeasurableSpace α] [Preorder α]

/-- First-order stochastic dominance between measures on a preordered measurable space:
`StochasticLe μ ν` holds when the lower Lebesgue integral of every measurable monotone function
`f : α → ℝ≥0` under `μ` is at most its lower Lebesgue integral under `ν`. -/
def StochasticLe (μ ν : Measure α) : Prop :=
  ∀ ⦃f : α → ℝ≥0⦄, Measurable f → Monotone f →
    ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≤ ∫⁻ x, (f x : ℝ≥0∞) ∂ν

/-- Unfolding characterization of `ProbabilityTheory.StochasticLe`. -/
theorem stochasticLe_def {μ ν : Measure α} :
    StochasticLe μ ν ↔
      ∀ ⦃f : α → ℝ≥0⦄, Measurable f → Monotone f →
        ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≤ ∫⁻ x, (f x : ℝ≥0∞) ∂ν :=
  Iff.rfl

/-- First-order stochastic dominance is reflexive. -/
theorem StochasticLe.refl (μ : Measure α) : StochasticLe μ μ :=
  fun _ _ _ ↦ le_rfl

/-- First-order stochastic dominance is transitive. -/
theorem StochasticLe.trans {μ ν ρ : Measure α} (hμν : StochasticLe μ ν)
    (hνρ : StochasticLe ν ρ) : StochasticLe μ ρ :=
  fun _ hf_meas hf_mono ↦ (hμν hf_meas hf_mono).trans (hνρ hf_meas hf_mono)

/-- Pushing forward comparable measures along a measurable monotone map preserves first-order
stochastic dominance. -/
theorem StochasticLe.map {β : Type*} [MeasurableSpace β] [Preorder β] {μ ν : Measure α}
    (h : StochasticLe μ ν) {Φ : α → β} (hΦ_meas : Measurable Φ) (hΦ_mono : Monotone Φ) :
    StochasticLe (μ.map Φ) (ν.map Φ) := by
  intro f hf_meas hf_mono
  have hf_enn : Measurable (fun y : β ↦ (f y : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp hf_meas
  rw [lintegral_map hf_enn hΦ_meas, lintegral_map hf_enn hΦ_meas]
  exact h (hf_meas.comp hΦ_meas) (hf_mono.comp hΦ_mono)

/-- First-order stochastic dominance is equivalent to comparison of lower Lebesgue integrals over
all extended-nonnegative measurable monotone test functions `f : α → ℝ≥0∞`. -/
theorem stochasticLe_iff_lintegral {μ ν : Measure α} :
    StochasticLe μ ν ↔
      ∀ ⦃f : α → ℝ≥0∞⦄, Measurable f → Monotone f → ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν := by
  refine ⟨fun h f hf_meas hf_mono ↦ ?_, fun h f hf_meas hf_mono ↦
    h (measurable_coe_nnreal_ennreal.comp hf_meas) fun _ _ hxy ↦
      ENNReal.coe_le_coe.mpr (hf_mono hxy)⟩
  let fn : ℕ → α → ℝ≥0 := fun n x ↦ (min (f x) (n : ℝ≥0∞)).toNNReal
  have hfn_coe : ∀ (n : ℕ) (x : α), (fn n x : ℝ≥0∞) = min (f x) (n : ℝ≥0∞) := fun n x ↦
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n ↦
    (hf_meas.min measurable_const).ennreal_toNNReal
  have hfn_mono : ∀ n : ℕ, Monotone (fn n) := fun n x y hxy ↦ by
    rw [← ENNReal.coe_le_coe, hfn_coe, hfn_coe]
    exact min_le_min_right _ (hf_mono hxy)
  have hfn_sup : ∀ x : α, (⨆ n : ℕ, (fn n x : ℝ≥0∞)) = f x := fun x ↦ by
    simp_rw [hfn_coe]
    refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
    induction hfx : f x using ENNReal.recTopCoe with
    | top =>
      simpa only [min_eq_right le_top, ENNReal.iSup_natCast] using le_rfl
    | coe r =>
      rcases exists_nat_ge r with ⟨n, hn⟩
      exact le_iSup_of_le n (le_min le_rfl (ENNReal.coe_le_coe.mpr hn))
  have hmono_seq : Monotone (fun (n : ℕ) (x : α) ↦ (fn n x : ℝ≥0∞)) := fun m n hmn x ↦ by
    change (fn m x : ℝ≥0∞) ≤ (fn n x : ℝ≥0∞)
    rw [hfn_coe, hfn_coe]
    exact min_le_min_left _ (Nat.cast_le.mpr hmn)
  have hmeas_seq : ∀ n : ℕ, Measurable (fun x : α ↦ (fn n x : ℝ≥0∞)) := fun n ↦
    measurable_coe_nnreal_ennreal.comp (hfn_meas n)
  calc
    ∫⁻ x, f x ∂μ = ∫⁻ x, (⨆ n : ℕ, (fn n x : ℝ≥0∞)) ∂μ := by simp_rw [hfn_sup]
    _ = ⨆ n : ℕ, ∫⁻ x, (fn n x : ℝ≥0∞) ∂μ := lintegral_iSup hmeas_seq hmono_seq
    _ ≤ ⨆ n : ℕ, ∫⁻ x, (fn n x : ℝ≥0∞) ∂ν := iSup_mono fun n ↦ h (hfn_meas n) (hfn_mono n)
    _ = ∫⁻ x, (⨆ n : ℕ, (fn n x : ℝ≥0∞)) ∂ν := (lintegral_iSup hmeas_seq hmono_seq).symm
    _ = ∫⁻ x, f x ∂ν := by simp_rw [hfn_sup]

/-- If `StochasticLe μ ν`, then `∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν` for every measurable monotone
`f : α → ℝ≥0∞`. -/
theorem StochasticLe.lintegral_le {μ ν : Measure α} (h : StochasticLe μ ν) {f : α → ℝ≥0∞}
    (hf_meas : Measurable f) (hf_mono : Monotone f) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν :=
  stochasticLe_iff_lintegral.mp h hf_meas hf_mono

/-- First-order stochastic dominance implies `μ U ≤ ν U` for every measurable upper set `U`. -/
theorem StochasticLe.measure_le_of_isUpperSet {μ ν : Measure α} (h : StochasticLe μ ν)
    {U : Set α} (hU_meas : MeasurableSet U) (hU_up : IsUpperSet U) :
    μ U ≤ ν U := by
  have hind_mono : Monotone (U.indicator fun _ : α ↦ (1 : ℝ≥0∞)) := fun x y hxy ↦ by
    by_cases hx : x ∈ U
    · simp [hx, hU_up hxy hx]
    · simp [hx]
  have hind_le := h.lintegral_le (measurable_const.indicator hU_meas) hind_mono
  simpa only [lintegral_indicator_const hU_meas, one_mul] using hind_le

/-- Finite-measure real-valued upper-set inequality under first-order stochastic dominance. -/
theorem StochasticLe.measureReal_le_of_isUpperSet {μ ν : Measure α} [IsFiniteMeasure ν]
    (h : StochasticLe μ ν) {U : Set α} (hU_meas : MeasurableSet U) (hU_up : IsUpperSet U) :
    μ.real U ≤ ν.real U :=
  ENNReal.toReal_mono (measure_ne_top ν U) (h.measure_le_of_isUpperSet hU_meas hU_up)

private lemma abs_max_neg_nat_le (y : ℝ) (n : ℕ) : |max y (-(n : ℝ))| ≤ |y| := by
  rcases le_or_gt (-(n : ℝ)) y with hle | hlt
  · rw [max_eq_left hle]
  · rw [max_eq_right hlt.le, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_neg (hlt.trans_le (neg_nonpos.mpr (Nat.cast_nonneg n)))]
    linarith

/-- For probability measures `μ` and `ν`, first-order stochastic dominance implies comparison of
Bochner expectations `∫ x, g x ∂μ ≤ ∫ x, g x ∂ν` for every measurable monotone real-valued function
`g` integrable under both `μ` and `ν`. -/
theorem StochasticLe.integral_le {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : StochasticLe μ ν) {g : α → ℝ} (hg_meas : Measurable g)
    (hg_mono : Monotone g) (hg_μ : Integrable g μ) (hg_ν : Integrable g ν) :
    ∫ x, g x ∂μ ≤ ∫ x, g x ∂ν := by
  let gn : ℕ → α → ℝ := fun n x ↦ max (g x) (-(n : ℝ))
  have hgn_meas : ∀ n : ℕ, Measurable (gn n) := fun n ↦ hg_meas.max measurable_const
  have hgn_bound : ∀ (n : ℕ) (x : α), ‖gn n x‖ ≤ ‖g x‖ := fun n x ↦ by
    simpa [Real.norm_eq_abs, gn] using abs_max_neg_nat_le (g x) n
  have hgn_μ : ∀ n : ℕ, Integrable (gn n) μ := fun n ↦
    hg_μ.mono (hgn_meas n).aestronglyMeasurable (Eventually.of_forall (hgn_bound n))
  have hgn_ν : ∀ n : ℕ, Integrable (gn n) ν := fun n ↦
    hg_ν.mono (hgn_meas n).aestronglyMeasurable (Eventually.of_forall (hgn_bound n))
  have hgn_le : ∀ n : ℕ, ∫ x, gn n x ∂μ ≤ ∫ x, gn n x ∂ν := fun n ↦ by
    let fn : α → ℝ≥0 := fun x ↦ Real.toNNReal (gn n x + (n : ℝ))
    have hfn_meas : Measurable fn :=
      continuous_real_toNNReal.measurable.comp ((hgn_meas n).add measurable_const)
    have hfn_mono : Monotone fn := fun x y hxy ↦
      Real.toNNReal_mono (add_le_add_left (max_le_max_right _ (hg_mono hxy)) _)
    have hfn_coe : ∀ x : α, (fn x : ℝ) = gn n x + (n : ℝ) := fun x ↦
      Real.coe_toNNReal _ (by linarith [le_max_right (g x) (-(n : ℝ))])
    have hfn_int_ν : Integrable (fun x : α ↦ (fn x : ℝ)) ν := by
      simp_rw [hfn_coe]; exact (hgn_ν n).add (integrable_const (n : ℝ))
    have h_eq : ∀ {ρ : Measure α}, ∫ x, (fn x : ℝ) ∂ρ = (∫⁻ x, (fn x : ℝ≥0∞) ∂ρ).toReal := by
      intro ρ
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ NNReal.coe_nonneg _)]
      · simp_rw [ENNReal.ofReal_coe_nnreal]
      · exact (NNReal.continuous_coe.measurable.comp hfn_meas).aestronglyMeasurable
    have htop_ν : (∫⁻ x, (fn x : ℝ≥0∞) ∂ν) ≠ ⊤ := by
      simpa [ENNReal.ofReal_coe_nnreal] using hfn_int_ν.2.ne
    have hint_fn : ∫ x, (fn x : ℝ) ∂μ ≤ ∫ x, (fn x : ℝ) ∂ν := by
      rw [h_eq, h_eq]
      exact ENNReal.toReal_mono htop_ν (h hfn_meas hfn_mono)
    simp_rw [hfn_coe] at hint_fn
    rw [integral_add (hgn_μ n) (integrable_const _),
      integral_add (hgn_ν n) (integrable_const _), integral_const, integral_const,
      probReal_univ, probReal_univ] at hint_fn
    linarith
  have hgn_tendsto : ∀ x : α, Tendsto (fun n : ℕ ↦ gn n x) atTop (𝓝 (g x)) := fun x ↦ by
    rcases exists_nat_ge (-g x) with ⟨N, hN⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : -(n : ℝ) ≤ g x := by
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (max_eq_left hle).symm
  have hlim_μ : Tendsto (fun n : ℕ ↦ ∫ x, gn n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun n ↦ (hgn_meas n).aestronglyMeasurable) hg_μ.norm
      (fun n ↦ Eventually.of_forall (hgn_bound n)) (Eventually.of_forall hgn_tendsto)
  have hlim_ν : Tendsto (fun n : ℕ ↦ ∫ x, gn n x ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun n ↦ (hgn_meas n).aestronglyMeasurable) hg_ν.norm
      (fun n ↦ Eventually.of_forall (hgn_bound n)) (Eventually.of_forall hgn_tendsto)
  exact le_of_tendsto_of_tendsto hlim_μ hlim_ν (Eventually.of_forall hgn_le)

/-- Almost-sure pointwise dominance `X ≤ Y` between measurable maps induces first-order stochastic
dominance between their pushforward laws. -/
theorem stochasticLe_map_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → α} (hX : Measurable X) (hY : Measurable Y) (hle : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    StochasticLe (P.map X) (P.map Y) := by
  intro f hf_meas hf_mono
  have hf_enn : Measurable (fun x : α ↦ (f x : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp hf_meas
  rw [lintegral_map hf_enn hX, lintegral_map hf_enn hY]
  exact lintegral_mono_ae (hle.mono fun _ hω ↦ ENNReal.coe_le_coe.mpr (hf_mono hω))

end StochasticLe

end ProbabilityTheory

namespace IsCoupling

/-- Any coupling `π` of measures `μ` and `ν` on a preordered measurable space `α` concentrated
almost everywhere on ordered pairs `z.1 ≤ z.2` witnesses first-order stochastic dominance
`ProbabilityTheory.StochasticLe μ ν`. -/
theorem stochasticLe_of_ae_fst_le_snd {α : Type*} [MeasurableSpace α] [Preorder α]
    {μ ν : Measure α} {π : Measure (α × α)} (hπ : TauCeti.IsCoupling π μ ν)
    (hle : ∀ᵐ z ∂π, z.1 ≤ z.2) :
    ProbabilityTheory.StochasticLe μ ν := by
  rw [← hπ.measurePreserving_fst.map_eq, ← hπ.measurePreserving_snd.map_eq]
  exact ProbabilityTheory.stochasticLe_map_of_ae_le measurable_fst measurable_snd hle

end IsCoupling

section CompatShims

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `IsCoupling.stochasticLe_of_ae_fst_le_snd`. -/
alias TauCeti.IsCoupling.stochasticLe_of_ae_fst_le_snd :=
  IsCoupling.stochasticLe_of_ae_fst_le_snd

end CompatShims

namespace ProbabilityTheory

/-! ### Part 3: Specialization, Functionals, and Sharpness on `SkorokhodSpace ℝ` -/

section SkorokhodReal

/-- Under first-order stochastic dominance on `SkorokhodSpace ℝ`, every strict coordinate tail
event `{u | c < u t}` has `μ`-measure at most its `ν`-measure. -/
theorem StochasticLe.measure_eval_gt_le {μ ν : Measure (SkorokhodSpace ℝ)}
    (h : StochasticLe μ ν) (t : ℝ≥0) (c : ℝ) :
    μ {u | c < u t} ≤ ν {u | c < u t} :=
  h.measure_le_of_isUpperSet (SkorokhodSpace.measurable_eval t measurableSet_Ioi)
    fun _ _ huv hlt ↦ hlt.trans_le (huv t)

/-- Real-valued strict coordinate tail inequality on `SkorokhodSpace ℝ` under first-order
stochastic dominance when `ν` is finite. -/
theorem StochasticLe.measureReal_eval_gt_le {μ ν : Measure (SkorokhodSpace ℝ)}
    [IsFiniteMeasure ν] (h : StochasticLe μ ν) (t : ℝ≥0) (c : ℝ) :
    μ.real {u | c < u t} ≤ ν.real {u | c < u t} :=
  ENNReal.toReal_mono (measure_ne_top ν _) (h.measure_eval_gt_le t c)

/-- Under first-order stochastic dominance between probability measures on `SkorokhodSpace ℝ`, the
one-dimensional coordinate pushforward cumulative distribution functions satisfy the reversed
pointwise inequality `cdf (ν.map (fun u ↦ u t)) x ≤ cdf (μ.map (fun u ↦ u t)) x`. -/
theorem StochasticLe.cdf_eval_le {μ ν : Measure (SkorokhodSpace ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : StochasticLe μ ν)
    (t : ℝ≥0) (x : ℝ) :
    cdf (ν.map (fun u ↦ u t)) x ≤ cdf (μ.map (fun u ↦ u t)) x := by
  have heval : Measurable (fun u : SkorokhodSpace ℝ ↦ u t) := SkorokhodSpace.measurable_eval t
  have hcdf : ∀ (ρ : Measure (SkorokhodSpace ℝ)) [IsProbabilityMeasure ρ],
      cdf (ρ.map (fun u ↦ u t)) x = 1 - ρ.real {u | x < u t} := by
    intro ρ _
    rw [cdf_eq_real, show Iic x = (Ioi x)ᶜ from compl_Ioi.symm,
      probReal_compl_eq_one_sub measurableSet_Ioi, map_measureReal_apply heval measurableSet_Ioi]
    rfl
  rw [hcdf ν, hcdf μ]
  exact sub_le_sub_left (h.measureReal_eval_gt_le t x) 1

namespace SkorokhodSpace

private noncomputable def rightGridPt (m k : ℕ) : ℝ≥0 :=
  ⟨((k : ℝ) + 1) / ((m : ℝ) + 1), by positivity⟩

private lemma tendsto_rightGridPt_floor (s : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ rightGridPt m ⌊((m : ℝ) + 1) * (s : ℝ)⌋₊) atTop (𝓝[>] s) := by
  have hgt : ∀ m : ℕ, s < rightGridPt m ⌊((m : ℝ) + 1) * (s : ℝ)⌋₊ := fun m ↦ by
    rw [← NNReal.coe_lt_coe]
    change (s : ℝ) < ((⌊((m : ℝ) + 1) * (s : ℝ)⌋₊ : ℝ) + 1) / ((m : ℝ) + 1)
    rw [lt_div_iff₀ (by positivity)]
    simpa [mul_comm] using Nat.lt_floor_add_one (((m : ℝ) + 1) * (s : ℝ))
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hgt)
  rw [← NNReal.tendsto_coe]
  refine tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (g := fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlo : (s : ℝ) ≤ (rightGridPt m ⌊((m : ℝ) + 1) * (s : ℝ)⌋₊ : ℝ) :=
    NNReal.coe_le_coe.mpr (hgt m).le
  have hhi : (rightGridPt m ⌊((m : ℝ) + 1) * (s : ℝ)⌋₊ : ℝ) ≤
      (s : ℝ) + 1 / ((m : ℝ) + 1) := by
    change ((⌊((m : ℝ) + 1) * (s : ℝ)⌋₊ : ℝ) + 1) / ((m : ℝ) + 1) ≤
      (s : ℝ) + 1 / ((m : ℝ) + 1)
    rw [add_div]
    gcongr
    exact (div_le_iff₀' (by positivity)).mpr (Nat.floor_le (by positivity))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- Joint Borel measurability of the path evaluation functional
`(s, u) ↦ u s : ℝ≥0 × SkorokhodSpace ℝ → ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_eval :
    Measurable (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ p.2 p.1) := by
  let approx : ℕ → ℝ≥0 × SkorokhodSpace ℝ → ℝ :=
    fun m p ↦ p.2 (rightGridPt m ⌊((m : ℝ) + 1) * (p.1 : ℝ)⌋₊)
  have happrox_meas : ∀ m : ℕ, Measurable (approx m) := fun m ↦ by
    have hidx : Measurable (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦
        (⌊((m : ℝ) + 1) * (p.1 : ℝ)⌋₊, p.2)) :=
      (Nat.measurable_floor.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))).prodMk
        measurable_snd
    have hgrid : Measurable (fun q : ℕ × SkorokhodSpace ℝ ↦ q.2 (rightGridPt m q.1)) :=
      measurable_from_prod_countable_right fun k ↦ measurable_eval (rightGridPt m k)
    exact hgrid.comp hidx
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  exact (p.2.isRightContinuous p.1).tendsto.comp (tendsto_rightGridPt_floor p.1)

/-- The positive occupation time `∫⁻ s : ℝ≥0, 1_{0 < u s}(s) ∂TauCeti.nnvolume` of a real càdlàg
path `u : SkorokhodSpace ℝ` with respect to Lebesgue measure `TauCeti.nnvolume` on `ℝ≥0`. -/
noncomputable def posOccupationTime (u : SkorokhodSpace ℝ) : ℝ≥0∞ :=
  ∫⁻ s : ℝ≥0, Set.indicator {r : ℝ≥0 | 0 < u r} 1 s ∂TauCeti.nnvolume

/-- Unfolding identity for `SkorokhodSpace.posOccupationTime`. -/
theorem posOccupationTime_def (u : SkorokhodSpace ℝ) :
    posOccupationTime u =
      ∫⁻ s : ℝ≥0, Set.indicator {r : ℝ≥0 | 0 < u r} 1 s ∂TauCeti.nnvolume :=
  rfl

/-- The positive occupation time functional `posOccupationTime : SkorokhodSpace ℝ → ℝ≥0∞` is Borel
measurable. -/
@[fun_prop]
theorem measurable_posOccupationTime : Measurable posOccupationTime := by
  let F : SkorokhodSpace ℝ × ℝ≥0 → ℝ≥0∞ :=
    Set.indicator {p : SkorokhodSpace ℝ × ℝ≥0 | 0 < p.1 p.2} 1
  have hF : Measurable F :=
    measurable_const.indicator ((measurable_uncurry_eval.comp measurable_swap) measurableSet_Ioi)
  have heq : posOccupationTime =
      fun u : SkorokhodSpace ℝ ↦ ∫⁻ s : ℝ≥0, F (u, s) ∂TauCeti.nnvolume := by
    ext u
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : 0 < u s <;> simp [F, hs]
  rw [heq]
  exact hF.lintegral_prod_right'

/-- The positive occupation time function `posOccupationTime` is monotone with respect to the
pointwise order. -/
theorem monotone_posOccupationTime : Monotone posOccupationTime :=
  fun u v huv ↦ lintegral_mono fun s ↦
    Set.indicator_le_indicator_apply_of_subset
      (fun r (hr : 0 < u r) ↦ hr.trans_le (huv r)) (by simp)

end SkorokhodSpace

/-- First-order stochastic dominance on `SkorokhodSpace ℝ` implies comparison of expected positive
occupation times. -/
theorem StochasticLe.lintegral_posOccupationTime_le {μ ν : Measure (SkorokhodSpace ℝ)}
    (h : StochasticLe μ ν) :
    ∫⁻ u, SkorokhodSpace.posOccupationTime u ∂μ ≤
      ∫⁻ u, SkorokhodSpace.posOccupationTime u ∂ν :=
  h.lintegral_le SkorokhodSpace.measurable_posOccupationTime
    SkorokhodSpace.monotone_posOccupationTime

namespace SkorokhodSpace

/-- Dirac probability laws at constant paths in `SkorokhodSpace ℝ` satisfy first-order stochastic
dominance if and only if their constant values are ordered. -/
@[simp]
theorem stochasticLe_dirac_const_iff {a b : ℝ} :
    StochasticLe (Measure.dirac (const a)) (Measure.dirac (const b)) ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun hab f hf_meas hf_mono ↦ ?_⟩
  · let f : SkorokhodSpace ℝ → ℝ≥0 := fun u ↦ Real.toNNReal (u 0 - b)
    have hf_meas : Measurable f :=
      continuous_real_toNNReal.measurable.comp ((measurable_eval 0).sub measurable_const)
    have hf_mono : Monotone f := fun u v huv ↦
      Real.toNNReal_mono (sub_le_sub_right (huv 0) b)
    have hle := h hf_meas hf_mono
    have hf_enn : Measurable (fun u : SkorokhodSpace ℝ ↦ (f u : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp hf_meas
    rw [lintegral_dirac' _ hf_enn, lintegral_dirac' _ hf_enn] at hle
    simp only [f, const_apply, sub_self, Real.toNNReal_zero, ENNReal.coe_zero, nonpos_iff_eq_zero,
      ENNReal.coe_eq_zero, Real.toNNReal_eq_zero] at hle
    linarith
  · have hf_enn : Measurable (fun u : SkorokhodSpace ℝ ↦ (f u : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp hf_meas
    rw [lintegral_dirac' _ hf_enn, lintegral_dirac' _ hf_enn]
    exact ENNReal.coe_le_coe.mpr (hf_mono (monotone_const hab))

/-- Sharpness witness showing that one-dimensional marginal equality at every time `t : ℝ≥0` does
not imply first-order stochastic dominance on `SkorokhodSpace ℝ`: the laws
`μ = (1/2) δ_{const 0} + (1/2) δ_{const 1}` and `ν = (1/2) δ_{1_{[0, 1)}} + (1/2) δ_{1_{[1, ∞)}}`
have identical coordinate pushforward laws (and hence identical coordinate CDFs) for every
`t : ℝ≥0`, yet `¬ StochasticLe μ ν`. -/
theorem exists_cdf_eval_eq_not_stochasticLe :
    ∃ (μ ν : Measure (SkorokhodSpace ℝ)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ t : ℝ≥0, μ.map (fun u ↦ u t) = ν.map (fun u ↦ u t)) ∧
      (∀ (t : ℝ≥0) (x : ℝ),
        cdf (μ.map (fun u ↦ u t)) x = cdf (ν.map (fun u ↦ u t)) x) ∧
      ¬ StochasticLe μ ν := by
  let u₀ : SkorokhodSpace ℝ := const 0
  let u₁ : SkorokhodSpace ℝ := const 1
  let v₁ : SkorokhodSpace ℝ :=
    ⟨fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0, isCadlag_indicator_Ici_one⟩
  let v₀ : SkorokhodSpace ℝ := u₁ - v₁
  let w : ℝ≥0∞ := 2⁻¹
  let μ : Measure (SkorokhodSpace ℝ) := w • Measure.dirac u₀ + w • Measure.dirac u₁
  let ν : Measure (SkorokhodSpace ℝ) := w • Measure.dirac v₀ + w • Measure.dirac v₁
  have hw_prob : w + w = 1 := ENNReal.inv_two_add_inv_two
  have hprob : ∀ (x y : SkorokhodSpace ℝ),
      IsProbabilityMeasure (w • Measure.dirac x + w • Measure.dirac y) := fun x y ↦
    ⟨by simp [hw_prob]⟩
  have hμ_prob : IsProbabilityMeasure μ := hprob u₀ u₁
  have hν_prob : IsProbabilityMeasure ν := hprob v₀ v₁
  have hmarg : ∀ t : ℝ≥0, μ.map (fun u ↦ u t) = ν.map (fun u ↦ u t) := fun t ↦ by
    have heval : Measurable (fun u : SkorokhodSpace ℝ ↦ u t) := measurable_eval t
    have hmap : ∀ (w' : ℝ≥0∞) (x y : SkorokhodSpace ℝ),
        (w' • Measure.dirac x + w' • Measure.dirac y).map (fun u ↦ u t) =
          w' • Measure.dirac (x t) + w' • Measure.dirac (y t) := fun w' x y ↦ by
      rw [Measure.map_add _ _ heval, Measure.map_smul _ heval.aemeasurable,
        Measure.map_smul _ heval.aemeasurable, Measure.map_dirac' heval, Measure.map_dirac' heval]
    rw [hmap w u₀ u₁, hmap w v₀ v₁]
    by_cases ht : (1 : ℝ≥0) ≤ t
    · simp [u₀, u₁, v₀, v₁, ht]
    · simp [u₀, u₁, v₀, v₁, ht, add_comm]
  refine ⟨μ, ν, hμ_prob, hν_prob, hmarg, fun t x ↦ by rw [hmarg t], fun hle ↦ ?_⟩
  let U : Set (SkorokhodSpace ℝ) := {u | 0 < u 0 ∧ 0 < u 1}
  have hU_meas : MeasurableSet U :=
    (measurable_eval 0 measurableSet_Ioi).inter (measurable_eval 1 measurableSet_Ioi)
  have hU_up : IsUpperSet U :=
    fun _ _ huv hu ↦ ⟨hu.1.trans_le (huv 0), hu.2.trans_le (huv 1)⟩
  have hμν := hle.measure_le_of_isUpperSet hU_meas hU_up
  have hu₀ : u₀ ∉ U := by simp [U, u₀]
  have hu₁ : u₁ ∈ U := by simp [U, u₁]
  have hv₀ : v₀ ∉ U := by simp [U, v₀, u₁, v₁]
  have hv₁ : v₁ ∉ U := by simp [U, v₁]
  simp only [μ, ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hU_meas, Set.indicator_of_mem hu₁, Set.indicator_of_notMem hu₀,
    Set.indicator_of_notMem hv₀, Set.indicator_of_notMem hv₁, Pi.one_apply, mul_zero, mul_one,
    zero_add, nonpos_iff_eq_zero] at hμν
  exact (ENNReal.inv_ne_zero.mpr (by norm_num) : w ≠ 0) hμν

end SkorokhodSpace

end SkorokhodReal

end ProbabilityTheory
