module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Multivariate Holomorphic Parameter Integrals and Real-Subspace Uniqueness

This module establishes two general foundational theorems of several complex variables on
`Fin d → ℂ`:

1. **Real-subspace positive-measure uniqueness**:
   An entire function `F : (Fin d → ℂ) → ℂ` vanishing on a subset `Λ ⊆ Fin d → ℝ` of positive
   `d`-dimensional Lebesgue measure (`0 < volume Λ`) vanishes identically (`F = 0`), without any
   measurability assumption on `Λ`. Consequently, the real zero locus of any nonzero entire
   function on `Fin d → ℂ` has Lebesgue measure zero, and two entire functions agreeing almost
   everywhere on `Fin d → ℝ` coincide on all of `Fin d → ℂ`.
2. **Mattner's theorem on multivariate holomorphic parameter integrals**:
   Given an `SFinite` measure `μ` on `T`, an open set `Ω ⊆ Fin d → ℂ`, and `F : T → (Fin d → ℂ) → ℂ`
   such that `t ↦ F t z` is `AEStronglyMeasurable` for each `z ∈ Ω`, `z ↦ F t z` is holomorphic on
   `Ω` for `μ`-a.e. `t`, and `z ↦ ∫⁻ t, ‖F t z‖ₑ ∂μ` is locally uniformly bounded on closed
   polydiscs `Metric.closedBall z₀ δ ⊆ Ω`, the parameter integral `z ↦ ∫ t, F t z ∂μ` is
   complex-analytic (`AnalyticOnNhd ℂ`) and hence holomorphic (`DifferentiableOn ℂ`) on `Ω` —
   without assuming an `L¹(μ)` dominator `g : T → ℝ` independent of `z`.
3. **Gaussian Laplace transform non-vacuity and sharpness witnesses**:
   The multivariate Gaussian Laplace transform on `Fin d → ℂ` is entire with value `1` at `0` and
   Lebesgue-null real zero set, whereas the half-line Laplace integral on `Fin (d + 1) → ℂ` is
   holomorphic on `{z | 0 < (z 0).re}` yet discontinuous at `0` when local `L¹` boundedness fails,
   and nonzero entire coordinate functions vanish on null singletons and real hyperplanes.

## Main declarations

* `Complex.eq_zero_of_volume_real_zeroSet_pos`, `Complex.volume_real_eq_zero_of_ne_zero`,
  `Complex.ae_real_ne_zero_of_ne_zero`, `Complex.eq_zero_of_ae_real_eq_zero`:
  uniqueness of entire functions on `Fin d → ℂ` from positive-measure subsets of `Fin d → ℝ`,
  Lebesgue-null real zero sets, and almost-everywhere real uniqueness.
* `Complex.analyticOnNhd_integral_of_lintegral_norm_le`,
  `Complex.differentiableOn_integral_of_lintegral_norm_le`,
  `Complex.differentiable_integral_of_lintegral_norm_le`:
  Mattner's theorem for `SFinite` holomorphic parameter integrals under local `∫⁻ t, ‖F t z‖ₑ ∂μ`
  bounds on open sets in `Fin d → ℂ` and on `Fin d → ℂ`.
* `Complex.analyticOnNhd_integral_of_norm_le`,
  `Complex.differentiableOn_integral_of_norm_le`,
  `Complex.differentiable_integral_of_norm_le`:
  Bochner-norm counterparts under explicit integrability (`∀ z, Integrable (fun t ↦ F t z) μ`)
  and local `∫ t, ‖F t z‖ ∂μ ≤ M` bounds.
* `Complex.differentiable_integral_gaussian_laplace`,
  `Complex.integral_gaussian_laplace_zero`,
  `Complex.volume_real_zeroSet_integral_gaussian_laplace`:
  multivariate Gaussian Laplace transform witness for `differentiable_integral_of_lintegral_norm_le`
  and `volume_real_eq_zero_of_ne_zero`.
* `Complex.differentiableOn_integral_exp_neg_mul_Ioi`,
  `Complex.lintegral_enorm_exp_neg_mul_Ioi_zero`,
  `Complex.not_continuousAt_integral_exp_neg_mul_Ioi_zero`,
  `Complex.not_differentiable_integral_exp_neg_mul_Ioi`,
  `Complex.exists_differentiable_ne_zero_vanishing_on_singleton`,
  `Complex.exists_differentiable_ne_zero_vanishing_on_hyperplane`:
  sharpness of the local `L¹(μ)` bound and of the positive-measure hypothesis `0 < volume Λ`.

## References

* Philipp Grohs, Lukas Liehr, *Phaseless sampling on square-root lattices*, arXiv:2209.11127
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### Part 1: Real-subspace positive-measure uniqueness -/

section RealSubspaceUniqueness

private lemma volume_real_eq_zero_of_ne_zero_one {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hne : g ≠ 0) :
    volume {t : ℝ | g (t : ℂ) = 0} = 0 := by
  obtain ⟨w, hgw⟩ : ∃ w : ℂ, g w ≠ 0 := by
    simpa [Function.ne_iff] using hne
  have han : AnalyticOnNhd ℂ g univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hsub : {t : ℝ | g (t : ℂ) = 0} ⊆
      ⋃ n : ℕ, (fun t : ℝ ↦ (t : ℂ)) ⁻¹' {z ∈ closedBall (0 : ℂ) n | g z = 0} := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_ge ‖t‖
    refine mem_iUnion.mpr ⟨n, ?_, ht⟩
    simpa [mem_closedBall, dist_zero_right] using hn
  have hcnt : {t : ℝ | g (t : ℂ) = 0}.Countable := by
    refine (countable_iUnion fun n ↦ ?_).mono hsub
    have hfin : {z ∈ closedBall (0 : ℂ) n | g z = 0}.Finite :=
      han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ w) hgw
        (isCompact_closedBall (0 : ℂ) n) (subset_univ _)
    exact (hfin.preimage ofReal_injective.injOn).countable
  exact hcnt.measure_zero volume

private lemma eq_zero_of_volume_real_zeroSet_pos_one {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {S : Set ℝ} (hS : 0 < volume S)
    (hzero : ∀ t ∈ S, g (t : ℂ) = 0) :
    g = 0 := by
  by_contra hne
  have hle : volume S ≤ volume {t : ℝ | g (t : ℂ) = 0} := measure_mono hzero
  rw [volume_real_eq_zero_of_ne_zero_one hg hne] at hle
  exact not_lt_of_ge hle hS

private lemma differentiable_cons_right {d : ℕ} (ζ : ℂ) :
    Differentiable ℂ (fun z' : Fin d → ℂ ↦ (Fin.cons ζ z' : Fin (d + 1) → ℂ)) := by
  rw [differentiable_pi]
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · simpa using differentiable_apply i

private lemma differentiable_cons_left {d : ℕ} (z' : Fin d → ℂ) :
    Differentiable ℂ (fun ζ : ℂ ↦ (Fin.cons ζ z' : Fin (d + 1) → ℂ)) := by
  rw [differentiable_pi]
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · simp

private lemma ofReal_comp_cons {d : ℕ} (t : ℝ) (x' : Fin d → ℝ) :
    (fun j : Fin (d + 1) ↦ ((Fin.cons (α := fun _ ↦ ℝ) t x' j : ℝ) : ℂ)) =
      Fin.cons (t : ℂ) (fun i ↦ (x' i : ℂ)) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp

/-- **Real-subspace positive-measure uniqueness.** If an entire function `F : (Fin d → ℂ) → ℂ`
vanishes on a subset `Λ ⊆ Fin d → ℝ` of positive `d`-dimensional Lebesgue outer measure
(`0 < volume Λ`), then `F = 0`. -/
theorem eq_zero_of_volume_real_zeroSet_pos {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) {Λ : Set (Fin d → ℝ)}
    (hΛ : 0 < volume Λ)
    (hzero : ∀ x ∈ Λ, F (fun j ↦ (x j : ℂ)) = 0) :
    F = 0 := by
  induction d with
  | zero =>
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hΛ.ne'
    ext z
    rw [Subsingleton.elim z (fun j ↦ (x j : ℂ))]
    exact hzero x hx
  | succ d ih =>
    let Z : Set (Fin (d + 1) → ℝ) := {x | F (fun j ↦ (x j : ℂ)) = 0}
    have hZ_closed : IsClosed Z :=
      isClosed_eq (hF.continuous.comp (by fun_prop)) continuous_const
    have hZ_meas : MeasurableSet Z := hZ_closed.measurableSet
    have hΛZ : Λ ⊆ Z := fun x hx ↦ hzero x hx
    have hZ_pos : 0 < volume Z := hΛ.trans_le (measure_mono hΛZ)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    have heZ_meas : MeasurableSet (e ⁻¹' Z) := e.measurable hZ_meas
    have heZ_pos : 0 < (volume.prod volume) (e ⁻¹' Z) := by
      rwa [hmp.measure_preimage hZ_meas.nullMeasurableSet]
    rw [Measure.prod_apply heZ_meas] at heZ_pos
    have hslice_meas : Measurable (fun t : ℝ ↦ volume (Prod.mk t ⁻¹' (e ⁻¹' Z))) :=
      measurable_measure_prodMk_left heZ_meas
    have hS_pos : 0 < volume (Function.support fun t : ℝ ↦ volume (Prod.mk t ⁻¹' (e ⁻¹' Z))) :=
      (lintegral_pos_iff_support hslice_meas).mp heZ_pos
    have hS_vanish : ∀ t ∈ Function.support (fun t : ℝ ↦ volume (Prod.mk t ⁻¹' (e ⁻¹' Z))),
        ∀ z' : Fin d → ℂ, F (Fin.cons (t : ℂ) z') = 0 := by
      intro t ht z'
      have ht_pos : 0 < volume (Prod.mk t ⁻¹' (e ⁻¹' Z)) := pos_iff_ne_zero.mpr ht
      have hg_diff : Differentiable ℂ (fun w' : Fin d → ℂ ↦ F (Fin.cons (t : ℂ) w')) :=
        hF.comp (differentiable_cons_right (t : ℂ))
      have hg_eq : (fun w' : Fin d → ℂ ↦ F (Fin.cons (t : ℂ) w')) = 0 := by
        refine ih hg_diff ht_pos ?_
        intro x' hx'
        have hx'Z : F (fun j ↦ ((e (t, x') j : ℝ) : ℂ)) = 0 := hx'
        simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, ofReal_comp_cons] using hx'Z
      exact congrFun hg_eq z'
    ext z
    have hz_eq : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
    rw [hz_eq]
    have h1_diff : Differentiable ℂ (fun ζ : ℂ ↦ F (Fin.cons ζ (Fin.tail z))) :=
      hF.comp (differentiable_cons_left (Fin.tail z))
    have h1_eq : (fun ζ : ℂ ↦ F (Fin.cons ζ (Fin.tail z))) = 0 :=
      eq_zero_of_volume_real_zeroSet_pos_one h1_diff hS_pos fun t ht ↦ hS_vanish t ht (Fin.tail z)
    exact congrFun h1_eq (z 0)

/-- The real zero locus `{x : Fin d → ℝ | F (fun j ↦ (x j : ℂ)) = 0}` of any nonzero entire
function `F : (Fin d → ℂ) → ℂ` has `d`-dimensional Lebesgue measure zero. -/
theorem volume_real_eq_zero_of_ne_zero {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (hne : F ≠ 0) :
    volume {x : Fin d → ℝ | F (fun j ↦ (x j : ℂ)) = 0} = 0 := by
  by_contra hpos
  exact hne (eq_zero_of_volume_real_zeroSet_pos hF (pos_iff_ne_zero.mpr hpos) fun _ hx ↦ hx)

/-- Any nonzero entire function `F : (Fin d → ℂ) → ℂ` is nonzero at Lebesgue-almost-every point of
`Fin d → ℝ`. -/
theorem ae_real_ne_zero_of_ne_zero {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (hne : F ≠ 0) :
    ∀ᵐ x : Fin d → ℝ, F (fun j ↦ (x j : ℂ)) ≠ 0 := by
  rw [ae_iff]
  simpa only [Classical.not_not] using volume_real_eq_zero_of_ne_zero hF hne

/-- If an entire function `F : (Fin d → ℂ) → ℂ` vanishes almost everywhere on `Fin d → ℝ` with
respect to Lebesgue measure, then `F = 0`. -/
theorem eq_zero_of_ae_real_eq_zero {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (hae : ∀ᵐ x : Fin d → ℝ, F (fun j ↦ (x j : ℂ)) = 0) :
    F = 0 := by
  by_contra hne
  have hbot : ∀ᵐ x : Fin d → ℝ, False := by
    filter_upwards [hae, ae_real_ne_zero_of_ne_zero hF hne] with _ h0 h1 using h1 h0
  rw [ae_iff] at hbot
  have huniv_pos : 0 < volume (univ : Set (Fin d → ℝ)) := by
    calc (0 : ℝ≥0∞)
      _ < ENNReal.ofReal ((2 * 1) ^ Fintype.card (Fin d)) := by positivity
      _ = volume (closedBall (0 : Fin d → ℝ) 1) :=
        (Real.volume_pi_closedBall (0 : Fin d → ℝ) zero_le_one).symm
      _ ≤ volume (univ : Set (Fin d → ℝ)) := measure_mono (subset_univ _)
  simp only [not_false_eq_true, Set.ofPred_true] at hbot
  exact huniv_pos.ne' hbot

end RealSubspaceUniqueness

/-! ### Part 2: Mattner's theorem on multivariate holomorphic parameter integrals -/

section HolomorphicIntegral

private lemma aestronglyMeasurable_uncurry_of_continuous_ae
    {α β E : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [MetrizableSpace β] [MeasurableSpace β]
    [SecondCountableTopology β] [OpensMeasurableSpace β]
    [TopologicalSpace E] [PseudoMetrizableSpace E]
    {μ : Measure α} {ν : Measure β}
    {f : α → β → E}
    (hcont : ∀ᵐ a ∂μ, Continuous (f a))
    (hmeas : ∀ b : β, AEStronglyMeasurable (fun a ↦ f a b) μ) :
    AEStronglyMeasurable (Function.uncurry f) (μ.prod ν) := by
  let t_sf : ℕ → SimpleFunc β β := (stronglyMeasurable_id : StronglyMeasurable (id : β → β)).approx
  have ht_tendsto : ∀ b : β, Tendsto (fun n ↦ t_sf n b) atTop (𝓝 b) := fun b ↦
    (stronglyMeasurable_id : StronglyMeasurable (id : β → β)).tendsto_approx b
  let D : Set β := ⋃ n : ℕ, ((t_sf n).range : Set β)
  have hD_cnt : D.Countable := countable_iUnion fun n ↦ (t_sf n).range.countable_toSet
  let g : α → β → E := fun a b ↦ (hmeas b).mk (fun a' ↦ f a' b) a
  have hg_ae_D : ∀ᵐ a ∂μ, ∀ b ∈ D, f a b = g a b :=
    (ae_ball_iff hD_cnt).mpr fun b _ ↦ (hmeas b).ae_eq_mk
  let U : ℕ → α × β → E := fun n p ↦ g p.1 (t_sf n p.2)
  have hU_meas : ∀ n : ℕ, StronglyMeasurable (U n) := by
    intro n
    have hcount : StronglyMeasurable fun q : (t_sf n).range × α ↦ g q.2 q.1 :=
      stronglyMeasurable_uncurry_of_countable (ι := (t_sf n).range) fun i ↦
        (hmeas i).stronglyMeasurable_mk
    have hcomp : U n = (fun q : (t_sf n).range × α ↦ g q.2 q.1) ∘
        fun p : α × β ↦ (⟨t_sf n p.2, SimpleFunc.mem_range_self _ _⟩, p.1) := rfl
    rw [hcomp]
    exact hcount.comp_measurable
      (((t_sf n).measurable.comp measurable_snd).subtype_mk.prodMk measurable_fst)
  have hae_prod : ∀ᵐ p : α × β ∂(μ.prod ν),
      Continuous (f p.1) ∧ ∀ b ∈ D, f p.1 b = g p.1 b :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (hcont.and hg_ae_D)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hU_meas n).aestronglyMeasurable) ?_
  filter_upwards [hae_prod] with p ⟨hp_cont, hp_eq⟩
  have hcongr : (fun n ↦ U n p) = fun n ↦ f p.1 (t_sf n p.2) := by
    ext n
    exact (hp_eq (t_sf n p.2) (mem_iUnion.mpr ⟨n, SimpleFunc.mem_range_self _ _⟩)).symm
  rw [hcongr]
  exact (hp_cont.tendsto p.2).comp (ht_tendsto p.2)

private lemma analyticAt_inv_prod_sub {d : ℕ} {z₀ ζ : Fin d → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hζ : ζ ∈ univ.pi fun i : Fin d ↦ sphere (z₀ i) δ) :
    AnalyticAt ℂ (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ (∏ i : Fin d, (p.2 i - p.1 i))⁻¹)
      (z₀, ζ) := by
  have hprod : AnalyticAt ℂ (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ ∏ i : Fin d, (p.2 i - p.1 i))
      (z₀, ζ) := by
    refine Finset.univ.analyticAt_fun_prod fun i _ ↦ ?_
    let L : ((Fin d → ℂ) × (Fin d → ℂ)) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin d → ℂ)) -
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ))
    exact L.analyticAt (z₀, ζ)
  refine hprod.inv ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr ?_
  exact ne_of_mem_sphere (hζ i (mem_univ i)) hδ.ne'

private lemma norm_inv_prod_sub_le_on_torus {d : ℕ} {z₀ w ζ : Fin d → ℂ} {δ : ℝ}
    (hw : w ∈ ball z₀ δ) (hζ : ζ ∈ univ.pi fun i : Fin d ↦ sphere (z₀ i) δ) :
    ‖(∏ i : Fin d, (ζ i - w i))⁻¹‖ ≤ ((δ - ‖w - z₀‖) ^ d)⁻¹ := by
  have hr : 0 < δ - ‖w - z₀‖ := sub_pos.mpr (by simpa [mem_ball, dist_eq_norm] using hw)
  rw [norm_inv, norm_prod]
  refine inv_anti₀ (pow_pos hr d) ?_
  calc (δ - ‖w - z₀‖) ^ d
    _ = ∏ _i : Fin d, (δ - ‖w - z₀‖) := by simp
    _ ≤ ∏ i : Fin d, ‖ζ i - w i‖ := by
      gcongr with i
      have hζi : ‖ζ i - z₀ i‖ = δ := by
        simpa [mem_sphere, dist_eq_norm] using hζ i (mem_univ i)
      have hwi : ‖w i - z₀ i‖ ≤ ‖w - z₀‖ := norm_le_pi_norm (w - z₀) i
      have htri : ‖ζ i - z₀ i‖ - ‖w i - z₀ i‖ ≤ ‖(ζ i - z₀ i) - (w i - z₀ i)‖ :=
        norm_sub_norm_le _ _
      have hsub : (ζ i - z₀ i) - (w i - z₀ i) = ζ i - w i := sub_sub_sub_cancel_right _ _ _
      rw [hsub] at htri
      linarith

/-- **Mattner's theorem on multivariate holomorphic parameter integrals (analyticity).**
Let `μ` be an `SFinite` measure on `T` and let `Ω ⊆ Fin d → ℂ` be open. Suppose
`F : T → (Fin d → ℂ) → ℂ` satisfies:
1. `t ↦ F t z` is `AEStronglyMeasurable` with respect to `μ` for each `z ∈ Ω`;
2. `z ↦ F t z` is holomorphic (`DifferentiableOn ℂ`) on `Ω` for `μ`-a.e. `t`;
3. around each `z₀ ∈ Ω`, there exist `δ > 0` and `M : ℝ≥0` such that
   `∫⁻ t, ‖F t z‖ₑ ∂μ ≤ M` for all `z ∈ Metric.closedBall z₀ δ ∩ Ω`.

Then the parameter integral `z ↦ ∫ t, F t z ∂μ` is complex-analytic (`AnalyticOnNhd ℂ`) on `Ω`
(without requiring a `z`-independent integrable dominating function on `T`). -/
theorem analyticOnNhd_integral_of_lintegral_norm_le {d : ℕ} {T : Type*}
    [MeasurableSpace T] {μ : Measure T} [SFinite μ]
    {Ω : Set (Fin d → ℂ)} {F : T → (Fin d → ℂ) → ℂ}
    (hΩ : IsOpen Ω)
    (hmeas : ∀ z ∈ Ω, AEStronglyMeasurable (fun t ↦ F t z) μ)
    (hholo : ∀ᵐ t ∂μ, DifferentiableOn ℂ (F t) Ω)
    (hbound : ∀ z₀ ∈ Ω, ∃ δ > 0, ∃ M : ℝ≥0,
      ∀ z ∈ closedBall z₀ δ ∩ Ω, ∫⁻ t, ‖F t z‖ₑ ∂μ ≤ M) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ t, F t z ∂μ) Ω := by
  intro z₀ hz₀
  obtain ⟨δ₁, hδ₁, M, hM₁⟩ := hbound z₀ hz₀
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  let δ : ℝ := min δ₁ (r / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hr)
  have hball_sub : closedBall z₀ δ ⊆ Ω :=
    (closedBall_subset_closedBall (min_le_right _ _)).trans
      ((closedBall_subset_ball (half_lt_self hr)).trans hr_sub)
  have hM : ∀ z ∈ closedBall z₀ δ, ∫⁻ t, ‖F t z‖ₑ ∂μ ≤ M := fun z hz ↦
    hM₁ z ⟨closedBall_subset_closedBall (min_le_left _ _) hz, hball_sub hz⟩
  let R : Fin d → ℝ := fun _ ↦ δ
  let φ : (Fin d → ℝ) → (Fin d → ℂ) := torusMap z₀ R
  have hφ_cont : Continuous φ := TauCeti.continuous_torusMap z₀ R
  let S : Set (Fin d → ℂ) := univ.pi fun i : Fin d ↦ sphere (z₀ i) δ
  have hS_compact : IsCompact S := isCompact_univ_pi fun i ↦ isCompact_sphere (z₀ i) δ
  have hφ_mem : ∀ θ : Fin d → ℝ, φ θ ∈ S :=
    TauCeti.torusMap_mem_pi_sphere (fun _ ↦ hδ.le)
  have hS_sub_ball : S ⊆ closedBall z₀ δ := by
    rw [closedBall_pi z₀ hδ.le]
    exact pi_mono fun i _ ↦ sphere_subset_closedBall
  have hφ_ball : ∀ θ : Fin d → ℝ, φ θ ∈ closedBall z₀ δ := fun θ ↦ hS_sub_ball (hφ_mem θ)
  have hφ_Ω : ∀ θ : Fin d → ℝ, φ θ ∈ Ω := fun θ ↦ hball_sub (hφ_ball θ)
  let I_cube : Set (Fin d → ℝ) := Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi)
  let ν : Measure (Fin d → ℝ) := volume.restrict I_cube
  have : Fact (volume I_cube < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hcont_ae : ∀ᵐ t ∂μ, Continuous (fun θ : Fin d → ℝ ↦ F t (φ θ)) := by
    filter_upwards [hholo] with t ht
    exact ht.continuousOn.comp_continuous hφ_cont hφ_Ω
  have hFφ_meas : AEStronglyMeasurable (fun p : T × (Fin d → ℝ) ↦ F p.1 (φ p.2)) (μ.prod ν) :=
    aestronglyMeasurable_uncurry_of_continuous_ae hcont_ae fun θ ↦ hmeas (φ θ) (hφ_Ω θ)
  have hFφ_int : Integrable (fun p : T × (Fin d → ℝ) ↦ F p.1 (φ p.2)) (μ.prod ν) := by
    refine ⟨hFφ_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hFφ_meas.eNorm]
    calc ∫⁻ θ, (∫⁻ t, ‖F t (φ θ)‖ₑ ∂μ) ∂ν
      _ ≤ ∫⁻ _θ, (M : ℝ≥0∞) ∂ν := lintegral_mono fun θ ↦ hM (φ θ) (hφ_ball θ)
      _ = (M : ℝ≥0∞) * ν univ := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν univ)
  have hslice_int : Integrable (fun θ : Fin d → ℝ ↦ ∫ t, F t (φ θ) ∂μ) ν :=
    hFφ_int.integral_prod_right
  let J : (Fin d → ℝ) → ℂ := fun θ ↦ ∏ i : Fin d, (R i : ℂ) * exp (θ i * I) * I
  have hJ_cont : Continuous J := by fun_prop
  have hJ_norm : ∀ θ : Fin d → ℝ, ‖J θ‖ = δ ^ d := by
    intro θ
    simp [J, R, norm_prod, Complex.norm_real, abs_of_pos hδ, Complex.norm_exp_ofReal_mul_I]
  let g₀ : (Fin d → ℝ) → ℂ := fun θ ↦ J θ * ∫ t, F t (φ θ) ∂μ
  have hg₀_int : Integrable g₀ ν := by
    refine (hslice_int.norm.const_mul (δ ^ d)).mono'
      (hJ_cont.aestronglyMeasurable.mul hslice_int.aestronglyMeasurable) ?_
    filter_upwards with θ
    rw [norm_mul, hJ_norm θ]
  let c_cauchy : ℂ := ((2 * Real.pi * I) ^ d)⁻¹
  let g : (Fin d → ℝ) → ℂ := fun θ ↦ c_cauchy * g₀ θ
  have hg_int : Integrable g ν := hg₀_int.const_mul c_cauchy
  let K_ker : (Fin d → ℂ) × (Fin d → ℂ) → ℂ := fun p ↦ (∏ i : Fin d, (p.2 i - p.1 i))⁻¹
  have h_analytic_ker : AnalyticAt ℂ (fun w ↦ ∫ θ, g θ • K_ker (w, φ θ) ∂ν) z₀ :=
    TauCeti.analyticAt_integral_smul hS_compact hφ_cont hφ_mem
      (fun ζ hζ ↦ analyticAt_inv_prod_sub hδ hζ) hg_int
  refine h_analytic_ker.congr ?_
  filter_upwards [ball_mem_nhds z₀ hδ] with w hw
  have hJK_cont : Continuous (fun θ : Fin d → ℝ ↦ J θ * K_ker (w, φ θ)) := by
    refine hJ_cont.mul (Continuous.inv₀ (by fun_prop) fun θ ↦ ?_)
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr ?_
    have hwi : dist (w i) (z₀ i) < δ := by
      have hw' : w ∈ univ.pi fun j : Fin d ↦ ball (z₀ j) δ := by
        rwa [← ball_pi z₀ hδ]
      exact hw' i (mem_univ i)
    have hφi : dist (φ θ i) (z₀ i) = δ := hφ_mem θ i (mem_univ i)
    intro heq
    dsimp only at heq
    rw [heq] at hφi
    exact hwi.ne hφi
  let C_w : ℝ := δ ^ d * ((δ - ‖w - z₀‖) ^ d)⁻¹
  have hJK_bound : ∀ θ : Fin d → ℝ, ‖J θ * K_ker (w, φ θ)‖ ≤ C_w := by
    intro θ
    rw [norm_mul, hJ_norm θ]
    exact mul_le_mul_of_nonneg_left (norm_inv_prod_sub_le_on_torus hw (hφ_mem θ))
      (pow_nonneg hδ.le d)
  let H_w : T × (Fin d → ℝ) → ℂ := fun p ↦ (J p.2 * K_ker (w, φ p.2)) * F p.1 (φ p.2)
  have hHw_int : Integrable H_w (μ.prod ν) := by
    refine (hFφ_int.norm.const_mul C_w).mono'
      ((hJK_cont.aestronglyMeasurable.comp_snd).mul hFφ_meas) ?_
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hJK_bound p.2) (norm_nonneg _)
  have hFub1 : ∫ p, H_w p ∂(μ.prod ν) = (2 * Real.pi * I) ^ d * ∫ t, F t w ∂μ := by
    rw [integral_prod H_w hHw_int]
    have hae_cauchy : ∀ᵐ t ∂μ,
        (∫ θ, H_w (t, θ) ∂ν) = (2 * Real.pi * I) ^ d * F t w := by
      filter_upwards [hholo] with t ht
      have ht_poly : DifferentiableOn ℂ (F t) (univ.pi fun i : Fin d ↦ closedBall (z₀ i) (R i)) :=
        ht.mono ((closedBall_pi z₀ hδ.le ▸ hball_sub))
      have hw_poly : w ∈ univ.pi fun i : Fin d ↦ ball (z₀ i) (R i) := by
        rwa [← ball_pi z₀ hδ]
      have hcauchy := ht_poly.torusIntegral_prod_sub_inv_smul hw_poly
      simpa [torusIntegral, ν, I_cube, H_w, J, φ, K_ker, smul_eq_mul, mul_assoc] using hcauchy
    rw [integral_congr_ae hae_cauchy, integral_const_mul]
  have hFub2 : ∫ p, H_w p ∂(μ.prod ν) = ∫ θ, g₀ θ • K_ker (w, φ θ) ∂ν := by
    rw [integral_prod_symm H_w hHw_int]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    simp only [H_w, g₀, smul_eq_mul]
    rw [integral_const_mul]
    ring
  have hscale : (∫ θ, g θ • K_ker (w, φ θ) ∂ν) = c_cauchy * ∫ θ, g₀ θ • K_ker (w, φ θ) ∂ν := by
    simp only [g, smul_eq_mul, mul_assoc, integral_const_mul]
  have h2pi_ne : (2 * Real.pi * I) ^ d ≠ 0 := pow_ne_zero d two_pi_I_ne_zero
  rw [hscale, ← hFub2, hFub1]
  exact inv_mul_cancel_left₀ h2pi_ne _

/-- **Mattner's theorem on multivariate holomorphic parameter integrals (holomorphy).**
Under the hypotheses of `Complex.analyticOnNhd_integral_of_lintegral_norm_le`, the parameter
integral `z ↦ ∫ t, F t z ∂μ` is complex differentiable (`DifferentiableOn ℂ`) on `Ω`. -/
theorem differentiableOn_integral_of_lintegral_norm_le {d : ℕ} {T : Type*}
    [MeasurableSpace T] {μ : Measure T} [SFinite μ]
    {Ω : Set (Fin d → ℂ)} {F : T → (Fin d → ℂ) → ℂ}
    (hΩ : IsOpen Ω)
    (hmeas : ∀ z ∈ Ω, AEStronglyMeasurable (fun t ↦ F t z) μ)
    (hholo : ∀ᵐ t ∂μ, DifferentiableOn ℂ (F t) Ω)
    (hbound : ∀ z₀ ∈ Ω, ∃ δ > 0, ∃ M : ℝ≥0,
      ∀ z ∈ closedBall z₀ δ ∩ Ω, ∫⁻ t, ‖F t z‖ₑ ∂μ ≤ M) :
    DifferentiableOn ℂ (fun z ↦ ∫ t, F t z ∂μ) Ω :=
  (analyticOnNhd_integral_of_lintegral_norm_le hΩ hmeas hholo hbound).differentiableOn

/-- **Mattner's theorem for entire parameter integrals (lower-Lebesgue-norm bound).**
If `μ` is `SFinite`, `t ↦ F t z` is `AEStronglyMeasurable` for every `z : Fin d → ℂ`, `F t` is
entire for `μ`-a.e. `t`, and `∫⁻ t, ‖F t z‖ₑ ∂μ` is locally bounded on closed polydiscs in
`Fin d → ℂ`, then `z ↦ ∫ t, F t z ∂μ` is entire (`Differentiable ℂ`). -/
theorem differentiable_integral_of_lintegral_norm_le {d : ℕ} {T : Type*}
    [MeasurableSpace T] {μ : Measure T} [SFinite μ]
    {F : T → (Fin d → ℂ) → ℂ}
    (hmeas : ∀ z : Fin d → ℂ, AEStronglyMeasurable (fun t ↦ F t z) μ)
    (hholo : ∀ᵐ t ∂μ, Differentiable ℂ (F t))
    (hbound : ∀ z₀ : Fin d → ℂ, ∃ δ > 0, ∃ M : ℝ≥0,
      ∀ z ∈ closedBall z₀ δ, ∫⁻ t, ‖F t z‖ₑ ∂μ ≤ M) :
    Differentiable ℂ (fun z ↦ ∫ t, F t z ∂μ) := by
  rw [← differentiableOn_univ]
  exact differentiableOn_integral_of_lintegral_norm_le isOpen_univ (fun z _ ↦ hmeas z)
    (hholo.mono fun _ ht ↦ ht.differentiableOn) fun z₀ _ ↦
      let ⟨δ, hδ, M, hM⟩ := hbound z₀
      ⟨δ, hδ, M, fun z hz ↦ hM z hz.1⟩

/-- **Mattner's theorem (Bochner-norm analyticity on open domains).**
If `t ↦ F t z` is `μ`-integrable for every `z ∈ Ω`, `F t` is holomorphic on `Ω` for `μ`-a.e. `t`,
and the Bochner norm integral `∫ t, ‖F t z‖ ∂μ` is locally uniformly bounded around each point of
`Ω`, then `z ↦ ∫ t, F t z ∂μ` is complex-analytic on `Ω`. -/
theorem analyticOnNhd_integral_of_norm_le {d : ℕ} {T : Type*}
    [MeasurableSpace T] {μ : Measure T} [SFinite μ]
    {Ω : Set (Fin d → ℂ)} {F : T → (Fin d → ℂ) → ℂ}
    (hΩ : IsOpen Ω)
    (hint : ∀ z ∈ Ω, Integrable (fun t ↦ F t z) μ)
    (hholo : ∀ᵐ t ∂μ, DifferentiableOn ℂ (F t) Ω)
    (hbound : ∀ z₀ ∈ Ω, ∃ δ > 0, ∃ M : ℝ,
      ∀ z ∈ closedBall z₀ δ ∩ Ω, ∫ t, ‖F t z‖ ∂μ ≤ M) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ t, F t z ∂μ) Ω := by
  refine analyticOnNhd_integral_of_lintegral_norm_le hΩ
    (fun z hz ↦ (hint z hz).aestronglyMeasurable) hholo fun z₀ hz₀ ↦ ?_
  obtain ⟨δ, hδ, M, hM⟩ := hbound z₀ hz₀
  have hM_nn : 0 ≤ M :=
    (integral_nonneg fun _ ↦ norm_nonneg _).trans (hM z₀ ⟨mem_closedBall_self hδ.le, hz₀⟩)
  refine ⟨δ, hδ, Real.toNNReal M, fun z hz ↦ ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint z hz.2),
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal M hM_nn]
  exact ENNReal.ofReal_le_ofReal (hM z hz)

/-- **Mattner's theorem (Bochner-norm holomorphy on open domains).**
Under the hypotheses of `Complex.analyticOnNhd_integral_of_norm_le`, the parameter integral
`z ↦ ∫ t, F t z ∂μ` is holomorphic (`DifferentiableOn ℂ`) on `Ω`. -/
theorem differentiableOn_integral_of_norm_le {d : ℕ} {T : Type*}
    [MeasurableSpace T] {μ : Measure T} [SFinite μ]
    {Ω : Set (Fin d → ℂ)} {F : T → (Fin d → ℂ) → ℂ}
    (hΩ : IsOpen Ω)
    (hint : ∀ z ∈ Ω, Integrable (fun t ↦ F t z) μ)
    (hholo : ∀ᵐ t ∂μ, DifferentiableOn ℂ (F t) Ω)
    (hbound : ∀ z₀ ∈ Ω, ∃ δ > 0, ∃ M : ℝ,
      ∀ z ∈ closedBall z₀ δ ∩ Ω, ∫ t, ‖F t z‖ ∂μ ≤ M) :
    DifferentiableOn ℂ (fun z ↦ ∫ t, F t z ∂μ) Ω :=
  (analyticOnNhd_integral_of_norm_le hΩ hint hholo hbound).differentiableOn

/-- **Mattner's theorem for entire parameter integrals (Bochner-norm bound).**
If `μ` is `SFinite`, `t ↦ F t z` is `μ`-integrable for every `z : Fin d → ℂ`, `F t` is entire for
`μ`-a.e. `t`, and `∫ t, ‖F t z‖ ∂μ` is locally uniformly bounded on closed polydiscs in
`Fin d → ℂ`, then `z ↦ ∫ t, F t z ∂μ` is entire (`Differentiable ℂ`). -/
theorem differentiable_integral_of_norm_le {d : ℕ} {T : Type*}
    [MeasurableSpace T] {μ : Measure T} [SFinite μ]
    {F : T → (Fin d → ℂ) → ℂ}
    (hint : ∀ z : Fin d → ℂ, Integrable (fun t ↦ F t z) μ)
    (hholo : ∀ᵐ t ∂μ, Differentiable ℂ (F t))
    (hbound : ∀ z₀ : Fin d → ℂ, ∃ δ > 0, ∃ M : ℝ,
      ∀ z ∈ closedBall z₀ δ, ∫ t, ‖F t z‖ ∂μ ≤ M) :
    Differentiable ℂ (fun z ↦ ∫ t, F t z ∂μ) := by
  rw [← differentiableOn_univ]
  exact differentiableOn_integral_of_norm_le isOpen_univ (fun z _ ↦ hint z)
    (hholo.mono fun _ ht ↦ ht.differentiableOn) fun z₀ _ ↦
      let ⟨δ, hδ, M, hM⟩ := hbound z₀
      ⟨δ, hδ, M, fun z hz ↦ hM z hz.1⟩

end HolomorphicIntegral

/-! ### Part 3: Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma norm_exp_gaussian_laplace_le {d : ℕ} {z₀ z : Fin d → ℂ}
    (hz : z ∈ closedBall z₀ 1) (t : Fin d → ℝ) :
    ‖exp (-Real.pi * ∑ j : Fin d, (t j : ℂ) ^ 2 + ∑ j : Fin d, (t j : ℂ) * z j)‖ ≤
      ∏ j : Fin d,
        (Real.exp ((‖z₀‖ + 1) ^ 2 / (2 * Real.pi)) * Real.exp (-(Real.pi / 2) * (t j) ^ 2)) := by
  have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have h1 : ‖z - z₀‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hz
    linarith [norm_sub_norm_le z z₀]
  have hsum : -Real.pi * ∑ j : Fin d, (t j : ℂ) ^ 2 + ∑ j : Fin d, (t j : ℂ) * z j =
      ∑ j : Fin d, (-Real.pi * (t j : ℂ) ^ 2 + (t j : ℂ) * z j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum, exp_sum, norm_prod]
  gcongr with j
  rw [norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hj_re : |(z j).re| ≤ ‖z₀‖ + 1 :=
    (abs_re_le_norm (z j)).trans ((norm_le_pi_norm z j).trans hz_norm)
  have hj_sq : (z j).re ^ 2 ≤ (‖z₀‖ + 1) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (add_nonneg (norm_nonneg z₀) zero_le_one)])
  have hpi : 0 < Real.pi := Real.pi_pos
  have hre : (-Real.pi * (t j : ℂ) ^ 2 + (t j : ℂ) * z j).re =
      -Real.pi * (t j) ^ 2 + t j * (z j).re := by
    simp [sq]
  rw [hre]
  have hcomp : 0 ≤ (t j * Real.pi - (z j).re) ^ 2 / (2 * Real.pi) := by positivity
  have hdiv : (z j).re ^ 2 / (2 * Real.pi) ≤ (‖z₀‖ + 1) ^ 2 / (2 * Real.pi) := by gcongr
  have hid : ((z j).re ^ 2 / (2 * Real.pi) + -(Real.pi / 2) * (t j) ^ 2) -
      (-Real.pi * (t j) ^ 2 + t j * (z j).re) =
      (t j * Real.pi - (z j).re) ^ 2 / (2 * Real.pi) := by
    field_simp
    ring
  linarith

/-- **Non-vacuity witness (entireness).** For every dimension `d : ℕ`, the multivariate Gaussian
Laplace transform
`z ↦ ∫ t : Fin d → ℝ, exp (-π * ∑ j, (t j)² + ∑ j, t j * z j)`
is entire on `Fin d → ℂ` via `Complex.differentiable_integral_of_lintegral_norm_le` (despite having
no global `z`-independent integrable dominator on `Fin d → ℝ` when `d ≥ 1`). -/
theorem differentiable_integral_gaussian_laplace (d : ℕ) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦
      ∫ t : Fin d → ℝ, exp (-Real.pi * ∑ j, (t j : ℂ) ^ 2 + ∑ j, (t j : ℂ) * z j)) := by
  refine differentiable_integral_of_lintegral_norm_le
    (fun z ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun t ↦ by fun_prop) fun z₀ ↦ ?_
  let g₁ : ℝ → ℝ := fun s ↦
    Real.exp ((‖z₀‖ + 1) ^ 2 / (2 * Real.pi)) * Real.exp (-(Real.pi / 2) * s ^ 2)
  have hg₁_int : Integrable g₁ volume :=
    (integrable_exp_neg_mul_sq (half_pos Real.pi_pos)).const_mul _
  have hprod_int : Integrable (fun t : Fin d → ℝ ↦ ∏ j : Fin d, g₁ (t j)) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun _ ↦ hg₁_int
  have hdom_lt : (∫⁻ t : Fin d → ℝ, ‖∏ j : Fin d, g₁ (t j)‖ₑ) < ⊤ :=
    hasFiniteIntegral_iff_eNorm.mp hprod_int.hasFiniteIntegral
  refine ⟨1, one_pos, (∫⁻ t : Fin d → ℝ, ‖∏ j : Fin d, g₁ (t j)‖ₑ).toNNReal, fun z hz ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hdom_lt.ne]
  refine lintegral_mono fun t ↦ ?_
  have hle := norm_exp_gaussian_laplace_le hz t
  have hnn : 0 ≤ ∏ j : Fin d, g₁ (t j) :=
    Finset.prod_nonneg fun j _ ↦ by positivity
  rw [← ofReal_norm, Real.eNorm_eq_ofReal hnn]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Non-vacuity witness (evaluation at `0`).** At `z = 0`, the `d`-dimensional Gaussian Laplace
transform equals `1` (in particular, it is nonzero). -/
theorem integral_gaussian_laplace_zero (d : ℕ) :
    (∫ t : Fin d → ℝ,
      exp (-Real.pi * ∑ j : Fin d, (t j : ℂ) ^ 2 + ∑ j : Fin d, (t j : ℂ) * (0 : Fin d → ℂ) j)) =
      1 := by
  have hcongr : (fun t : Fin d → ℝ ↦
      exp (-Real.pi * ∑ j : Fin d, (t j : ℂ) ^ 2 +
        ∑ j : Fin d, (t j : ℂ) * (0 : Fin d → ℂ) j)) =
      fun t : Fin d → ℝ ↦ ∏ j : Fin d, (Real.exp (-Real.pi * (t j) ^ 2) : ℂ) := by
    ext t
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum, exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    norm_cast
  rw [hcongr,
    integral_fintype_prod_volume_eq_pow (fun s : ℝ ↦ (Real.exp (-Real.pi * s ^ 2) : ℂ)),
    Fintype.card_fin, integral_complex_ofReal, integral_gaussian Real.pi,
    div_self Real.pi_ne_zero, Real.sqrt_one, ofReal_one, one_pow]

/-- **Non-vacuity witness (null real zero set).** For every `d : ℕ`, the real zero set of the
multivariate Gaussian Laplace transform has `d`-dimensional Lebesgue measure `0`. -/
theorem volume_real_zeroSet_integral_gaussian_laplace (d : ℕ) :
    volume {x : Fin d → ℝ |
      (∫ t : Fin d → ℝ,
        exp (-Real.pi * ∑ j, (t j : ℂ) ^ 2 + ∑ j, (t j : ℂ) * (x j : ℂ))) = 0} = 0 := by
  refine volume_real_eq_zero_of_ne_zero (differentiable_integral_gaussian_laplace d) fun h0 ↦ ?_
  have h1 := integral_gaussian_laplace_zero d
  rw [congrFun h0 0] at h1
  exact zero_ne_one h1

/-- **Sharpness witness (holomorphic domain of the half-line Laplace integral).**
On `Fin (d + 1) → ℂ`, the half-line integral `z ↦ ∫ t in Ioi 0, exp (-t * z 0)` is holomorphic on
the open half-space `{z | 0 < (z 0).re}` by
`Complex.differentiableOn_integral_of_lintegral_norm_le`. -/
theorem differentiableOn_integral_exp_neg_mul_Ioi (d : ℕ) :
    DifferentiableOn ℂ
      (fun z : Fin (d + 1) → ℂ ↦ ∫ t in Ioi (0 : ℝ), exp (-(t : ℂ) * z 0))
      {z | 0 < (z 0).re} := by
  have hopen : IsOpen {z : Fin (d + 1) → ℂ | 0 < (z 0).re} :=
    isOpen_lt continuous_const (continuous_re.comp (continuous_apply 0))
  refine differentiableOn_integral_of_lintegral_norm_le hopen
    (fun z _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun t ↦ (by fun_prop : Differentiable ℂ fun z : Fin (d + 1) → ℂ ↦
      exp (-(t : ℂ) * z 0)).differentiableOn) fun z₀ hz₀ ↦ ?_
  let c : ℝ := (z₀ 0).re / 2
  have hc : 0 < c := half_pos hz₀
  have hdom_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have hdom_lt : (∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-c * t)‖ₑ) < ⊤ :=
    hasFiniteIntegral_iff_eNorm.mp hdom_int.hasFiniteIntegral
  refine ⟨c, hc, (∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-c * t)‖ₑ).toNNReal, fun z hz ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hdom_lt.ne]
  have hz_re : c ≤ (z 0).re := by
    have hdist : |(z 0 - z₀ 0).re| ≤ c := by
      calc |(z 0 - z₀ 0).re|
        _ ≤ ‖z 0 - z₀ 0‖ := abs_re_le_norm _
        _ ≤ ‖z - z₀‖ := norm_le_pi_norm (z - z₀) 0
        _ ≤ c := by simpa [mem_closedBall, dist_eq_norm] using hz.1
    rw [sub_re, abs_le] at hdist
    dsimp [c] at hdist ⊢
    linarith
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  rw [mem_Ioi] at ht
  rw [← ofReal_norm, Complex.norm_exp, Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hre : (-(t : ℂ) * z 0).re = -(z 0).re * t := by
    simp [mul_comm]
  rw [hre]
  nlinarith

/-- **Sharpness witness (infinite `L¹` norm at `z = 0`).** At `z = 0`, the lower Lebesgue norm
integral of `t ↦ exp (-t * z 0)` over `(0, ∞)` is `⊤`. -/
theorem lintegral_enorm_exp_neg_mul_Ioi_zero (d : ℕ) :
    (∫⁻ t in Ioi (0 : ℝ), ‖exp (-(t : ℂ) * (0 : Fin (d + 1) → ℂ) 0)‖ₑ) = ⊤ := by
  simp [Real.volume_Ioi]

/-- **Sharpness witness (failure of continuity at `0` without local `L¹` boundedness).**
Even though `z ↦ exp (-t * z 0)` is entire on `Fin (d + 1) → ℂ` for every `t > 0`, the parameter
integral `z ↦ ∫ t in Ioi 0, exp (-t * z 0)` is not continuous at `0`. -/
theorem not_continuousAt_integral_exp_neg_mul_Ioi_zero (d : ℕ) :
    ¬ ContinuousAt (fun z : Fin (d + 1) → ℂ ↦ ∫ t in Ioi (0 : ℝ), exp (-(t : ℂ) * z 0)) 0 := by
  let L : (Fin (d + 1) → ℂ) → ℂ := fun z ↦ ∫ t in Ioi (0 : ℝ), exp (-(t : ℂ) * z 0)
  intro hcont
  have hL0 : L 0 = 0 := by
    have hcongr : (fun t : ℝ ↦ exp (-(t : ℂ) * (0 : Fin (d + 1) → ℂ) 0)) = fun _ ↦ (1 : ℂ) := by
      ext t; simp
    rw [show L 0 = ∫ t in Ioi (0 : ℝ), exp (-(t : ℂ) * (0 : Fin (d + 1) → ℂ) 0) from rfl, hcongr]
    refine integral_undef fun hint ↦ ?_
    change Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ioi 0)) at hint
    rw [integrable_const_iff] at hint
    rcases hint with h1 | h2
    · exact one_ne_zero h1
    · simp [isFiniteMeasure_iff, Real.volume_Ioi] at h2
  let seq : ℕ → Fin (d + 1) → ℂ := fun n _ ↦ ((1 / (n + 1 : ℝ) : ℝ) : ℂ)
  have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : Fin (d + 1) → ℂ)) := by
    rw [tendsto_pi_nhds]
    intro _
    simpa using (ofReal_zero ▸ (continuous_ofReal.tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hL_tendsto : Tendsto (L ∘ seq) atTop (𝓝 0) :=
    hL0 ▸ (hcont.tendsto.comp hseq_tendsto)
  have hL_val : ∀ n : ℕ, L (seq n) = (n + 1 : ℂ) := by
    intro n
    let r : ℝ := 1 / (n + 1 : ℝ)
    have hr : 0 < r := by positivity
    have hcongr : (fun t : ℝ ↦ exp (-(t : ℂ) * seq n 0)) =
        fun t : ℝ ↦ (Real.exp (-r * t) : ℂ) := by
      ext t
      dsimp [seq, r]
      rw [ofReal_exp]
      congr 1
      push_cast
      ring
    change (∫ t in Ioi (0 : ℝ), exp (-(t : ℂ) * seq n 0)) = (n + 1 : ℂ)
    rw [hcongr, integral_complex_ofReal, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) 0]
    simp [r]
  have hev := (tendsto_iff_norm_sub_tendsto_zero.mp hL_tendsto).eventually (gt_mem_nhds one_pos)
  obtain ⟨n, hn⟩ := hev.exists
  simp only [Function.comp_apply, sub_zero, hL_val] at hn
  have hge : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
    have : (‖(n + 1 : ℂ)‖ : ℝ) = (n : ℝ) + 1 := by
      exact_mod_cast Complex.norm_natCast (n + 1)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact not_lt_of_ge hge hn

/-- **Sharpness witness (failure of global holomorphy without local `L¹` boundedness).**
The half-line Laplace integral `z ↦ ∫ t in Ioi 0, exp (-t * z 0)` is not entire on
`Fin (d + 1) → ℂ`. -/
theorem not_differentiable_integral_exp_neg_mul_Ioi (d : ℕ) :
    ¬ Differentiable ℂ (fun z : Fin (d + 1) → ℂ ↦ ∫ t in Ioi (0 : ℝ), exp (-(t : ℂ) * z 0)) :=
  fun hd ↦ not_continuousAt_integral_exp_neg_mul_Ioi_zero d hd.continuous.continuousAt

/-- **Sharpness witness (singleton null set).** The singleton `{0} ⊆ Fin (d + 1) → ℝ` has Lebesgue
measure `0`, and there exists a nonzero entire function `F : (Fin (d + 1) → ℂ) → ℂ` vanishing on
`{0}`. -/
theorem exists_differentiable_ne_zero_vanishing_on_singleton (d : ℕ) :
    volume ({0} : Set (Fin (d + 1) → ℝ)) = 0 ∧
      ∃ F : (Fin (d + 1) → ℂ) → ℂ,
        Differentiable ℂ F ∧ F ≠ 0 ∧
          ∀ x ∈ ({0} : Set (Fin (d + 1) → ℝ)), F (fun j ↦ (x j : ℂ)) = 0 := by
  refine ⟨?_, fun z ↦ z 0, differentiable_apply 0, ?_, ?_⟩
  · rw [← closedBall_zero, Real.volume_pi_closedBall 0 le_rfl]
    simp
  · intro h0
    exact one_ne_zero (congrFun h0 (fun _ ↦ 1))
  · rintro x rfl
    simp

/-- **Sharpness witness (real hyperplane null set).** The real hyperplane
`{x : Fin (d + 1) → ℝ | x 0 = 0}` has `(d + 1)`-dimensional Lebesgue measure `0`, and the nonzero
entire coordinate function `z ↦ z 0` vanishes on the entire hyperplane. -/
theorem exists_differentiable_ne_zero_vanishing_on_hyperplane (d : ℕ) :
    volume {x : Fin (d + 1) → ℝ | x 0 = 0} = 0 ∧
      ∃ F : (Fin (d + 1) → ℂ) → ℂ,
        Differentiable ℂ F ∧ F ≠ 0 ∧
          ∀ x ∈ {x : Fin (d + 1) → ℝ | x 0 = 0}, F (fun j ↦ (x j : ℂ)) = 0 := by
  have hne : (fun z : Fin (d + 1) → ℂ ↦ z 0) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 (fun _ ↦ 1))
  refine ⟨?_, fun z ↦ z 0, differentiable_apply 0, hne, fun _ hx ↦ ofReal_eq_zero.mpr hx⟩
  have hsub : {x : Fin (d + 1) → ℝ | x 0 = 0} ⊆
      {x : Fin (d + 1) → ℝ | (x 0 : ℂ) = 0} := fun _ hx ↦ ofReal_eq_zero.mpr hx
  exact measure_mono_null hsub (volume_real_eq_zero_of_ne_zero (differentiable_apply 0) hne)

end Witnesses

end Complex
