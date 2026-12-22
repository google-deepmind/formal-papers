module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Varying-Space Uniform Integrability and Williams' Conditional Expectation Theorem

This module develops uniform integrability for indexed families `(X i : Ω i → ℝ)` defined on
possibly distinct measure spaces `(Ω i, P i)`, as needed for triangular/infinite martingale arrays
and parametric martingale posterior Bernstein–von Mises asymptotics:

1. **Definition and algebraic invariance**: `MeasureTheory.IsUnifIntegrable`, unfolding lemmas,
   almost-everywhere congruence, pointwise domination, absolute values, constants, singletons,
   sums, and differences across varying measure spaces.
2. **Bounds, second/fourth-moment criteria, and conditional expectations**: uniform `L¹` bounds on
   bounded-mass and probability spaces (`sup_integral_abs_le`, `sup_integral_abs_le_prob`),
   uniform small-measure integral control (`uniform_small_measure`), uniform `L²`-boundedness
   (`isUnifIntegrable_of_sq_bdd`), uniform fourth-moment boundedness of squares
   (`isUnifIntegrable_sq_of_pow_four_bdd`), and **Williams' conditional expectation closure**
   (**Exercise 13.3**: `MeasureTheory.IsUnifIntegrable.condExp`).
3. **Single-space Vitali convergence and sharpness**: `L¹` and mean convergence under a.e.
   convergence on a probability space (`tendsto_integral_abs_sub_of_tendsto_ae`,
   `tendsto_integral_of_tendsto_ae`), plus the standard spike counterexample on `(0, 1]`
   (`MeasureTheory.exists_not_isUnifIntegrable_unitInterval`).

## Main declarations

* `MeasureTheory.IsUnifIntegrable`, `MeasureTheory.isUnifIntegrable_def`,
  `MeasureTheory.isUnifIntegrable_iff`: varying-space uniform integrability and unfolding API.
* `MeasureTheory.isUnifIntegrable_zero`, `MeasureTheory.IsUnifIntegrable.congr_ae`,
  `MeasureTheory.IsUnifIntegrable.mono_abs`, `MeasureTheory.IsUnifIntegrable.abs`,
  `MeasureTheory.isUnifIntegrable_const`, `MeasureTheory.isUnifIntegrable_singleton`,
  `MeasureTheory.IsUnifIntegrable.add`, `MeasureTheory.IsUnifIntegrable.sub`: basic closure rules.
* `MeasureTheory.IsUnifIntegrable.sup_integral_abs_le`,
  `MeasureTheory.IsUnifIntegrable.sup_integral_abs_le_prob`,
  `MeasureTheory.IsUnifIntegrable.uniform_small_measure`,
  `MeasureTheory.isUnifIntegrable_of_sq_bdd`, `MeasureTheory.isUnifIntegrable_sq_of_pow_four_bdd`,
  `MeasureTheory.IsUnifIntegrable.condExp`: uniform bounds, moment criteria, and Williams'
  conditional expectation theorem.
* `MeasureTheory.IsUnifIntegrable.tendsto_integral_abs_sub_of_tendsto_ae`,
  `MeasureTheory.IsUnifIntegrable.tendsto_integral_of_tendsto_ae`,
  `MeasureTheory.exists_not_isUnifIntegrable_unitInterval`: Vitali convergence and sharpness
  counterexample.

## References

* Edwin Fong, Andrew Yiu, *Asymptotics for parametric martingale posteriors*, arXiv:2410.17692
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section UnifIntegrableDef

variable {ι : Type*} {Ω : ι → Type*} [m₀ : ∀ i, MeasurableSpace (Ω i)]

/-- **Varying-space uniform integrability**: a family `(X i : Ω i → ℝ)` on measure spaces
`(Ω i, P i)` is uniformly integrable when every `X i` is `(P i)`-integrable and
`sup_i ∫_{|X i| > K} |X i| d(P i) → 0` as `K → ∞`. -/
def IsUnifIntegrable (X : (i : ι) → Ω i → ℝ) (P : (i : ι) → Measure (Ω i)) : Prop :=
  (∀ i, Integrable (X i) (P i)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
      ∀ i, ∫ ω in {ω | K < |X i ω|}, |X i ω| ∂P i ≤ ε

/-- Definitional unfolding of `MeasureTheory.IsUnifIntegrable`. -/
theorem isUnifIntegrable_def (X : (i : ι) → Ω i → ℝ) (P : (i : ι) → Measure (Ω i)) :
    IsUnifIntegrable X P =
      ((∀ i, Integrable (X i) (P i)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
          ∀ i, ∫ ω in {ω | K < |X i ω|}, |X i ω| ∂P i ≤ ε) := by rfl

/-- Equivalence characterization of `MeasureTheory.IsUnifIntegrable`. -/
@[simp, grind =]
theorem isUnifIntegrable_iff {X : (i : ι) → Ω i → ℝ} {P : (i : ι) → Measure (Ω i)} :
    IsUnifIntegrable X P ↔
      (∀ i, Integrable (X i) (P i)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
          ∀ i, ∫ ω in {ω | K < |X i ω|}, |X i ω| ∂P i ≤ ε := by rfl

/-- The identically zero family is uniformly integrable. -/
theorem isUnifIntegrable_zero (P : (i : ι) → Measure (Ω i)) :
    IsUnifIntegrable (fun (_ : ι) (_ : _) ↦ (0 : ℝ)) P :=
  ⟨fun i ↦ integrable_zero _ _ (P i), fun ε hε ↦ ⟨0, le_rfl, fun i ↦ by
    have heq : {ω : Ω i | (0 : ℝ) < |(0 : ℝ)|} = ∅ := by ext; simp
    simpa [heq] using hε.le⟩⟩

/-- Almost-everywhere congruence invariance of `MeasureTheory.IsUnifIntegrable`. -/
theorem IsUnifIntegrable.congr_ae {X Y : (i : ι) → Ω i → ℝ} {P : (i : ι) → Measure (Ω i)}
    (hX : IsUnifIntegrable X P) (hXY : ∀ i, X i =ᵐ[P i] Y i) : IsUnifIntegrable Y P := by
  have hY (i : ι) : Integrable (Y i) (P i) := (hX.1 i).congr (hXY i)
  refine ⟨hY, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK, hbd⟩ := hX.2 ε hε
  refine ⟨K, hK, fun i ↦ (le_of_eq ?_).trans (hbd i)⟩
  have hsmX : NullMeasurableSet {ω : Ω i | K < |X i ω|} (P i) :=
    nullMeasurableSet_lt aemeasurable_const (hX.1 i).abs.aemeasurable
  have hsmY : NullMeasurableSet {ω : Ω i | K < |Y i ω|} (P i) :=
    nullMeasurableSet_lt aemeasurable_const (hY i).abs.aemeasurable
  rw [← integral_indicator₀ hsmY, ← integral_indicator₀ hsmX]
  refine integral_congr_ae ((hXY i).mono fun ω hω ↦ ?_)
  simp [Set.indicator_apply, hω]

/-- Pointwise a.e. domination preserves `MeasureTheory.IsUnifIntegrable`. -/
theorem IsUnifIntegrable.mono_abs {X Y : (i : ι) → Ω i → ℝ} {P : (i : ι) → Measure (Ω i)}
    (hX : IsUnifIntegrable X P) (hYm : ∀ i, AEStronglyMeasurable (Y i) (P i))
    (hle : ∀ i, ∀ᵐ ω ∂P i, |Y i ω| ≤ |X i ω|) : IsUnifIntegrable Y P := by
  have hY (i : ι) : Integrable (Y i) (P i) :=
    (hX.1 i).mono (hYm i) ((hle i).mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
  refine ⟨hY, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK, hbd⟩ := hX.2 ε hε
  refine ⟨K, hK, fun i ↦ ?_⟩
  have hsub : {ω : Ω i | K < |Y i ω|} ≤ᵐ[P i] {ω | K < |X i ω|} :=
    (hle i).mono fun _ hω hlt ↦ hlt.trans_le hω
  have hmono : ∫ ω in {ω : Ω i | K < |Y i ω|}, |Y i ω| ∂P i ≤
      ∫ ω in {ω : Ω i | K < |Y i ω|}, |X i ω| ∂P i :=
    setIntegral_mono_ae (hY i).abs.integrableOn (hX.1 i).abs.integrableOn (hle i)
  have hset : ∫ ω in {ω : Ω i | K < |Y i ω|}, |X i ω| ∂P i ≤
      ∫ ω in {ω : Ω i | K < |X i ω|}, |X i ω| ∂P i :=
    setIntegral_mono_set (hX.1 i).abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _) hsub
  exact (hmono.trans hset).trans (hbd i)

/-- Taking pointwise absolute value preserves `MeasureTheory.IsUnifIntegrable`. -/
theorem IsUnifIntegrable.abs {X : (i : ι) → Ω i → ℝ} {P : (i : ι) → Measure (Ω i)}
    (hX : IsUnifIntegrable X P) : IsUnifIntegrable (fun i ω ↦ |X i ω|) P :=
  hX.mono_abs (fun i ↦ (hX.1 i).abs.aestronglyMeasurable) fun _ ↦ .of_forall fun _ ↦ by simp

/-- Any constant family on finite measure spaces is uniformly integrable. -/
theorem isUnifIntegrable_const {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    (c : ℝ) : IsUnifIntegrable (fun (_ : ι) (_ : _) ↦ c) P := by
  refine ⟨fun i ↦ integrable_const c, fun ε hε ↦ ⟨|c|, abs_nonneg c, fun i ↦ ?_⟩⟩
  have heq : {ω : Ω i | |c| < |c|} = ∅ := by ext; simp
  simpa [heq] using hε.le

/-- Any single integrable function viewed as a constant family on `(Ω₀, P₀)` is uniformly
integrable. -/
theorem isUnifIntegrable_singleton {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {f : Ω₀ → ℝ} (hf : Integrable f P₀) :
    IsUnifIntegrable (fun (_ : ι) ↦ f) (fun _ ↦ P₀) := by
  refine ⟨fun _ ↦ hf, fun ε hε ↦ ?_⟩
  let g : ℕ → Ω₀ → ℝ := fun k ↦ ({ω | (k : ℝ) < |f ω|}).indicator (fun ω ↦ |f ω|)
  have hg_int (k : ℕ) : Integrable (g k) P₀ :=
    hf.abs.integrableOn.integrable_indicator₀
      (nullMeasurableSet_lt aemeasurable_const hf.abs.aemeasurable)
  have hg_bd (k : ℕ) : ∀ᵐ ω ∂P₀, ‖g k ω‖ ≤ |f ω| :=
    .of_forall fun ω ↦ by
      by_cases hω : (k : ℝ) < |f ω| <;> simp [g, hω, abs_nonneg]
  have hg_lim : ∀ᵐ ω ∂P₀, Tendsto (fun k ↦ g k ω) atTop (𝓝 0) :=
    .of_forall fun ω ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil |f ω|)] with k hk
      have hle : |f ω| ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
      simp [g, not_lt_of_ge hle]
  have ht : Tendsto (fun k ↦ ∫ ω, g k ω ∂P₀) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun ω ↦ |f ω|)
        (fun k ↦ (hg_int k).aestronglyMeasurable) hf.abs hg_bd hg_lim
  obtain ⟨N, hN⟩ := ((tendsto_order.mp ht).2 ε hε).exists
  refine ⟨N, Nat.cast_nonneg N, fun _ ↦ ?_⟩
  have hsm : NullMeasurableSet {ω | (N : ℝ) < |f ω|} P₀ :=
    nullMeasurableSet_lt aemeasurable_const hf.abs.aemeasurable
  rw [← integral_indicator₀ hsm]
  exact hN.le

private lemma setIntegral_split_complement_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} {S T : Set Ω₀} (hT : NullMeasurableSet T μ) {f : Ω₀ → ℝ}
    (hf : Integrable f μ) (hf_nn : ∀ ω, 0 ≤ f ω) :
    ∫ ω in S, f ω ∂μ ≤ ∫ ω in T, f ω ∂μ + ∫ ω in S ∩ Tᶜ, f ω ∂μ := by
  have hT_res : NullMeasurableSet T (μ.restrict S) :=
    hT.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hsplit : ∫ ω in S, f ω ∂μ =
      ∫ ω in S ∩ Tᶜ, f ω ∂μ + ∫ ω in S ∩ T, f ω ∂μ := by
    have h1 := (integral_add_compl₀ hT_res hf.integrableOn).symm
    rw [Measure.restrict_restrict₀ hT_res, Measure.restrict_restrict₀ hT_res.compl,
      Set.inter_comm T, Set.inter_comm (Tᶜ), add_comm] at h1
    exact h1
  have hle : ∫ ω in S ∩ T, f ω ∂μ ≤ ∫ ω in T, f ω ∂μ :=
    setIntegral_mono_set hf.integrableOn (ae_of_all _ hf_nn) (.of_forall Set.inter_subset_right)
  linarith

/-- Sum of two uniformly integrable families across varying measure spaces is uniformly
integrable. -/
theorem IsUnifIntegrable.add {X Y : (i : ι) → Ω i → ℝ} {P : (i : ι) → Measure (Ω i)}
    (hX : IsUnifIntegrable X P) (hY : IsUnifIntegrable Y P) :
    IsUnifIntegrable (fun i ω ↦ X i ω + Y i ω) P := by
  refine ⟨fun i ↦ (hX.1 i).add (hY.1 i), fun ε hε ↦ ?_⟩
  obtain ⟨Kx, _, hbdx⟩ := hX.2 (ε / 4) (by positivity)
  obtain ⟨Ky, _, hbdy⟩ := hY.2 (ε / 4) (by positivity)
  let K : ℝ := 2 * max Kx Ky
  refine ⟨K, by positivity, fun i ↦ ?_⟩
  let S : Set (Ω i) := {ω | K < |X i ω + Y i ω|}
  let Sx : Set (Ω i) := {ω | K / 2 < |X i ω|}
  let Sy : Set (Ω i) := {ω | K / 2 < |Y i ω|}
  have hSx_m : NullMeasurableSet Sx (P i) :=
    nullMeasurableSet_lt aemeasurable_const (hX.1 i).abs.aemeasurable
  have hSy_m : NullMeasurableSet Sy (P i) :=
    nullMeasurableSet_lt aemeasurable_const (hY.1 i).abs.aemeasurable
  have hS_sub : S ⊆ Sx ∪ Sy := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, S, Sx, Sy] at hω ⊢
    by_contra hnot; push Not at hnot
    linarith [abs_add_le (X i ω) (Y i ω), hnot.1, hnot.2]
  have hX_split : ∫ ω in S, |X i ω| ∂P i ≤ 2 * (ε / 4) := by
    have hsplit := setIntegral_split_complement_le (S := S) hSx_m (hX.1 i).abs
      fun _ ↦ abs_nonneg _
    have h4 : ∫ ω in Sx, |X i ω| ∂P i ≤ ε / 4 :=
      (setIntegral_mono_set (hX.1 i).abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
        (.of_forall fun ω (hω : K / 2 < |X i ω|) ↦ show Kx < |X i ω| from
          (le_max_left Kx Ky).trans_lt (by dsimp [K] at hω; linarith))).trans (hbdx i)
    have h5 : ∫ ω in S ∩ Sxᶜ, |X i ω| ∂P i ≤ ∫ ω in Sy, |Y i ω| ∂P i := by
      have hsub2 : S ∩ Sxᶜ ⊆ Sy := fun ω ⟨hSω, hSxc⟩ ↦ by
        rcases hS_sub hSω with hx | hy
        · exact absurd hx hSxc
        · exact hy
      have hle_pt : ∀ ω ∈ S ∩ Sxᶜ, |X i ω| ≤ |Y i ω| := fun ω ⟨hSω, hSxc⟩ ↦ by
        have hx : |X i ω| ≤ K / 2 := le_of_not_gt (by simpa [Sx] using hSxc)
        have hy : K / 2 < |Y i ω| := by
          rcases hS_sub hSω with hx' | hy'
          · exact absurd hx' hSxc
          · exact hy'
        linarith
      calc ∫ ω in S ∩ Sxᶜ, |X i ω| ∂P i ≤ ∫ ω in S ∩ Sxᶜ, |Y i ω| ∂P i :=
            setIntegral_mono_on₀ (hX.1 i).abs.integrableOn (hY.1 i).abs.integrableOn
              ((nullMeasurableSet_lt aemeasurable_const
                ((hX.1 i).add (hY.1 i)).abs.aemeasurable).inter hSx_m.compl) hle_pt
        _ ≤ ∫ ω in Sy, |Y i ω| ∂P i :=
            setIntegral_mono_set (hY.1 i).abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
              (.of_forall hsub2)
    have h6 : ∫ ω in Sy, |Y i ω| ∂P i ≤ ε / 4 :=
      (setIntegral_mono_set (hY.1 i).abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
        (.of_forall fun ω (hω : K / 2 < |Y i ω|) ↦ show Ky < |Y i ω| from
          (le_max_right Kx Ky).trans_lt (by dsimp [K] at hω; linarith))).trans (hbdy i)
    linarith
  have hY_split : ∫ ω in S, |Y i ω| ∂P i ≤ 2 * (ε / 4) := by
    have hsplit := setIntegral_split_complement_le (S := S) hSy_m (hY.1 i).abs
      fun _ ↦ abs_nonneg _
    have h4 : ∫ ω in Sy, |Y i ω| ∂P i ≤ ε / 4 :=
      (setIntegral_mono_set (hY.1 i).abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
        (.of_forall fun ω (hω : K / 2 < |Y i ω|) ↦ show Ky < |Y i ω| from
          (le_max_right Kx Ky).trans_lt (by dsimp [K] at hω; linarith))).trans (hbdy i)
    have h5 : ∫ ω in S ∩ Syᶜ, |Y i ω| ∂P i ≤ ∫ ω in Sx, |X i ω| ∂P i := by
      have hsub2 : S ∩ Syᶜ ⊆ Sx := fun ω ⟨hSω, hSyc⟩ ↦ by
        rcases hS_sub hSω with hx | hy
        · exact hx
        · exact absurd hy hSyc
      have hle_pt : ∀ ω ∈ S ∩ Syᶜ, |Y i ω| ≤ |X i ω| := fun ω ⟨hSω, hSyc⟩ ↦ by
        have hy : |Y i ω| ≤ K / 2 := le_of_not_gt (by simpa [Sy] using hSyc)
        have hx : K / 2 < |X i ω| := by
          rcases hS_sub hSω with hx' | hy'
          · exact hx'
          · exact absurd hy' hSyc
        linarith
      calc ∫ ω in S ∩ Syᶜ, |Y i ω| ∂P i ≤ ∫ ω in S ∩ Syᶜ, |X i ω| ∂P i :=
            setIntegral_mono_on₀ (hY.1 i).abs.integrableOn (hX.1 i).abs.integrableOn
              ((nullMeasurableSet_lt aemeasurable_const
                ((hX.1 i).add (hY.1 i)).abs.aemeasurable).inter hSy_m.compl) hle_pt
        _ ≤ ∫ ω in Sx, |X i ω| ∂P i :=
            setIntegral_mono_set (hX.1 i).abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
              (.of_forall hsub2)
    have h6 : ∫ ω in Sx, |X i ω| ∂P i ≤ ε / 4 :=
      (setIntegral_mono_set (hX.1 i).abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
        (.of_forall fun ω (hω : K / 2 < |X i ω|) ↦ show Kx < |X i ω| from
          (le_max_left Kx Ky).trans_lt (by dsimp [K] at hω; linarith))).trans (hbdx i)
    linarith
  calc ∫ ω in S, |X i ω + Y i ω| ∂P i
      ≤ ∫ ω in S, (|X i ω| + |Y i ω|) ∂P i :=
        setIntegral_mono ((hX.1 i).add (hY.1 i)).abs.integrableOn
          ((hX.1 i).abs.add (hY.1 i).abs).integrableOn fun ω ↦ abs_add_le _ _
    _ = ∫ ω in S, |X i ω| ∂P i + ∫ ω in S, |Y i ω| ∂P i :=
        integral_add (hX.1 i).abs.integrableOn (hY.1 i).abs.integrableOn
    _ ≤ 2 * (ε / 4) + 2 * (ε / 4) := add_le_add hX_split hY_split
    _ = ε := by ring

/-- Difference of two uniformly integrable families across varying measure spaces is uniformly
integrable. -/
theorem IsUnifIntegrable.sub {X Y : (i : ι) → Ω i → ℝ} {P : (i : ι) → Measure (Ω i)}
    (hX : IsUnifIntegrable X P) (hY : IsUnifIntegrable Y P) :
    IsUnifIntegrable (fun i ω ↦ X i ω - Y i ω) P := by
  have hneg : IsUnifIntegrable (fun i ω ↦ -Y i ω) P :=
    hY.mono_abs (fun i ↦ (hY.1 i).neg.aestronglyMeasurable) fun _ ↦ .of_forall fun _ ↦ by simp
  simpa only [sub_eq_add_neg] using hX.add hneg

end UnifIntegrableDef

section UnifIntegrableProperties

variable {ι : Type*} {Ω : ι → Type*} [m₀ : ∀ i, MeasurableSpace (Ω i)]

/-- **Uniform `L¹` bound**: on finite measure spaces with uniformly bounded total mass, uniform
integrability implies a uniform bound `sup_i ∫ |X i| d(P i) ≤ L`. -/
theorem IsUnifIntegrable.sup_integral_abs_le {X : (i : ι) → Ω i → ℝ}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    (hM : ∃ M : ℝ, ∀ i, (P i).real Set.univ ≤ M) (hX : IsUnifIntegrable X P) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∫ ω, |X i ω| ∂P i ≤ L := by
  obtain ⟨M, hM⟩ := hM
  obtain ⟨K, hK, hbd⟩ := hX.2 1 zero_lt_one
  refine ⟨K * max M 0 + 1, by positivity, fun i ↦ ?_⟩
  let B : Set (Ω i) := {ω | K < |X i ω|}
  have hBm : NullMeasurableSet B (P i) :=
    nullMeasurableSet_lt aemeasurable_const (hX.1 i).abs.aemeasurable
  have hsplit : ∫ ω, |X i ω| ∂P i =
      ∫ ω in Bᶜ, |X i ω| ∂P i + ∫ ω in B, |X i ω| ∂P i := by
    have h1 := integral_add_compl₀ hBm (hX.1 i).abs
    linarith
  have hgood : ∫ ω in Bᶜ, |X i ω| ∂P i ≤ K * max M 0 := by
    calc ∫ ω in Bᶜ, |X i ω| ∂P i ≤ ∫ _ in Bᶜ, K ∂P i :=
          setIntegral_mono_on₀ (hX.1 i).abs.integrableOn integrableOn_const hBm.compl
            fun ω hω ↦ le_of_not_gt (by simpa [B] using hω)
      _ = K * (P i).real Bᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ K * (P i).real Set.univ :=
          mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hK
      _ ≤ K * max M 0 := mul_le_mul_of_nonneg_left ((hM i).trans (le_max_left _ _)) hK
  linarith [hbd i]

/-- **Uniform `L¹` bound on probability spaces**. -/
theorem IsUnifIntegrable.sup_integral_abs_le_prob {X : (i : ι) → Ω i → ℝ}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    (hX : IsUnifIntegrable X P) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∫ ω, |X i ω| ∂P i ≤ L :=
  hX.sup_integral_abs_le ⟨1, fun _ ↦ by rw [probReal_univ]⟩

/-- **Uniform small-measure control**: if `(X i)` is uniformly integrable on finite measure spaces
`(P i)`, then for every `ε > 0` there exists `δ > 0` such that `(P i).real s ≤ δ` implies
`∫_s |X i| d(P i) ≤ ε` uniformly in `i`. -/
theorem IsUnifIntegrable.uniform_small_measure {X : (i : ι) → Ω i → ℝ}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] (hX : IsUnifIntegrable X P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i (s : Set (Ω i)), (P i).real s ≤ δ →
      ∫ ω in s, |X i ω| ∂P i ≤ ε := by
  obtain ⟨K, hK, hbd⟩ := hX.2 (ε / 2) (half_pos hε)
  let δ : ℝ := ε / (2 * (K + 1))
  refine ⟨δ, by positivity, fun i s hs ↦ ?_⟩
  let B : Set (Ω i) := {ω | K < |X i ω|}
  have hBm : NullMeasurableSet B (P i) :=
    nullMeasurableSet_lt aemeasurable_const (hX.1 i).abs.aemeasurable
  have hBm_res : NullMeasurableSet B ((P i).restrict s) :=
    hBm.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hsplit : ∫ ω in s, |X i ω| ∂P i =
      ∫ ω in Bᶜ, |X i ω| ∂((P i).restrict s) + ∫ ω in B, |X i ω| ∂((P i).restrict s) := by
    rw [add_comm]
    exact (integral_add_compl₀ hBm_res (hX.1 i).abs.integrableOn).symm
  have hgood : ∫ ω in Bᶜ, |X i ω| ∂((P i).restrict s) ≤ ε / 2 := by
    calc ∫ ω in Bᶜ, |X i ω| ∂((P i).restrict s)
        ≤ ∫ _ in Bᶜ, K ∂((P i).restrict s) := by
          refine setIntegral_mono_ae_restrict (hX.1 i).abs.integrableOn.integrableOn
            integrableOn_const ?_
          filter_upwards [ae_restrict_mem₀ hBm_res.compl] with ω hω
          exact le_of_not_gt (by simpa [B] using hω)
      _ = K * ((P i).restrict s).real Bᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ K * ((P i).restrict s).real Set.univ :=
          mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hK
      _ = K * (P i).real s := by simp [Measure.real_def]
      _ ≤ (K + 1) * δ := mul_le_mul (by linarith) hs measureReal_nonneg (by positivity)
      _ = ε / 2 := by dsimp [δ]; field_simp
  have hbad : ∫ ω in B, |X i ω| ∂((P i).restrict s) ≤ ε / 2 := by
    have hle : ∫ ω in B, |X i ω| ∂((P i).restrict s) ≤ ∫ ω in B, |X i ω| ∂P i :=
      integral_mono_measure (Measure.restrict_mono Set.Subset.rfl Measure.restrict_le_self)
        (ae_of_all _ fun _ ↦ abs_nonneg _) (hX.1 i).abs.integrableOn
    exact hle.trans (hbd i)
  linarith

/-- **`L²`-boundedness criterion for varying-space uniform integrability**: if every `X i` is in
`L²(P i)` with uniformly bounded second moments `∫ X i ^ 2 d(P i) ≤ C`, then `(X i)` is
uniformly integrable across `(Ω i, P i)`. -/
theorem isUnifIntegrable_of_sq_bdd {X : (i : ι) → Ω i → ℝ} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] (hmem : ∀ i, MemLp (X i) 2 (P i))
    {C : ℝ} (hC : ∀ i, ∫ ω, X i ω ^ 2 ∂P i ≤ C) : IsUnifIntegrable X P := by
  refine ⟨fun i ↦ (hmem i).integrable one_le_two, fun ε hε ↦ ?_⟩
  let K : ℝ := max 1 (max C 0 / ε)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K, hK_pos.le, fun i ↦ ?_⟩
  have hsq : Integrable (fun ω ↦ X i ω ^ 2) (P i) := (hmem i).integrable_sq
  have hBm : NullMeasurableSet {ω | K < |X i ω|} (P i) :=
    nullMeasurableSet_lt aemeasurable_const (hmem i).aemeasurable.norm
  calc ∫ ω in {ω | K < |X i ω|}, |X i ω| ∂P i
      ≤ ∫ ω in {ω | K < |X i ω|}, K⁻¹ * X i ω ^ 2 ∂P i := by
        refine setIntegral_mono_ae_restrict ((hmem i).integrable one_le_two).abs.integrableOn
          (hsq.const_mul K⁻¹).integrableOn ?_
        filter_upwards [ae_restrict_mem₀ hBm] with ω hω
        have hlt : K < |X i ω| := hω
        rw [← sq_abs (X i ω)]
        have h1 : K * |X i ω| ≤ |X i ω| ^ 2 := by nlinarith [abs_nonneg (X i ω)]
        exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hK_pos)).mpr h1 |>.trans_eq'
          (by field_simp [hK_pos.ne'])
    _ = K⁻¹ * ∫ ω in {ω | K < |X i ω|}, X i ω ^ 2 ∂P i := integral_const_mul _ _
    _ ≤ K⁻¹ * ∫ ω, X i ω ^ 2 ∂P i :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hsq (.of_forall fun _ ↦ sq_nonneg _))
          (by positivity)
    _ ≤ K⁻¹ * max C 0 := mul_le_mul_of_nonneg_left ((hC i).trans (le_max_left _ _)) (by positivity)
    _ ≤ ε := by
        rw [inv_mul_le_iff₀ hK_pos]
        exact (div_le_iff₀ hε).mp (le_max_right _ _)

/-- **Uniform fourth-moment criterion for uniform integrability of squares**: if each `Z i` is
`(P i)`-a.e. strongly measurable and `∫ Z i ^ 4 d(P i) ≤ C` uniformly in `i`, then `(Z i ^ 2)` is
uniformly integrable across `(Ω i, P i)`. -/
theorem isUnifIntegrable_sq_of_pow_four_bdd {Z : (i : ι) → Ω i → ℝ}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) (P i))
    (hZ_int4 : ∀ i, Integrable (fun ω ↦ Z i ω ^ 4) (P i))
    {C : ℝ} (hC : ∀ i, ∫ ω, Z i ω ^ 4 ∂P i ≤ C) :
    IsUnifIntegrable (fun i ω ↦ Z i ω ^ 2) P := by
  refine isUnifIntegrable_of_sq_bdd (C := C) (fun i ↦ ?_) fun i ↦ ?_
  · refine (memLp_two_iff_integrable_sq ((continuous_pow 2).comp_aestronglyMeasurable
      (hZ_meas i))).mpr ?_
    simpa only [show (fun ω ↦ (Z i ω ^ 2) ^ 2) = fun ω ↦ Z i ω ^ 4 from by ext; ring]
      using hZ_int4 i
  · simpa only [show (fun ω ↦ (Z i ω ^ 2) ^ 2) = fun ω ↦ Z i ω ^ 4 from by ext; ring] using hC i

private lemma integral_abs_condExp_gt_le {Ω₀ : Type*} {m : MeasurableSpace Ω₀}
    [m₀ : MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X : Ω₀ → ℝ} (hX : Integrable X μ) {L K ε M : ℝ} (hK_nn : 0 ≤ K) (hε : 0 < ε)
    (hM_pos : 0 < M) (hL : ∫ ω, |X ω| ∂μ ≤ L)
    (hK : ∫ ω in {ω | K < |X ω|}, |X ω| ∂μ ≤ ε / 2) (hMK : 2 * K * L / ε ≤ M) :
    ∫ ω in {ω | M < |μ[X | m] ω|}, |μ[X | m] ω| ∂μ ≤ ε := by
  let Y : Ω₀ → ℝ := μ[X | m]
  let A : Set Ω₀ := {ω | M < |Y ω|}
  have hY_sm : StronglyMeasurable[m] Y := stronglyMeasurable_condExp
  have hA_m : MeasurableSet[m] A :=
    (continuous_abs.comp_stronglyMeasurable hY_sm).measurable measurableSet_Ioi
  have hA_amb : MeasurableSet A := hm A hA_m
  have hY_int_le : ∫ ω, |Y ω| ∂μ ≤ L := by
    calc ∫ ω, |Y ω| ∂μ ≤ ∫ ω, (μ[fun ω' ↦ |X ω'| | m]) ω ∂μ :=
          integral_mono_ae integrable_condExp.abs integrable_condExp
            (abs_condExp_ae_le_condExp_abs (μ := μ) (m := m) X)
      _ = ∫ ω, |X ω| ∂μ := integral_condExp hm
      _ ≤ L := hL
  have hPA : μ.real A ≤ L / M := by
    have hmark : M * μ.real A ≤ L := by
      calc M * μ.real A = ∫ _ in A, M ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in A, |Y ω| ∂μ :=
            setIntegral_mono_on₀ (integrable_const M) integrable_condExp.abs.integrableOn
              hA_amb.nullMeasurableSet fun ω (hω : M < |Y ω|) ↦ hω.le
        _ ≤ ∫ ω, |Y ω| ∂μ :=
            setIntegral_le_integral integrable_condExp.abs (.of_forall fun _ ↦ abs_nonneg _)
        _ ≤ L := hY_int_le
    exact (le_div_iff₀' hM_pos).mpr hmark
  have hYA_le_X : ∫ ω in A, |Y ω| ∂μ ≤ ∫ ω in A, |X ω| ∂μ := by
    calc ∫ ω in A, |Y ω| ∂μ ≤ ∫ ω in A, (μ[fun ω' ↦ |X ω'| | m]) ω ∂μ :=
          setIntegral_mono_ae integrable_condExp.abs.integrableOn integrable_condExp.integrableOn
            (abs_condExp_ae_le_condExp_abs (μ := μ) (m := m) X)
      _ = ∫ ω in A, |X ω| ∂μ := setIntegral_condExp hm hX.abs hA_m
  let B : Set Ω₀ := {ω | K < |X ω|}
  have hBm : NullMeasurableSet B μ :=
    nullMeasurableSet_lt aemeasurable_const hX.abs.aemeasurable
  have hBm_res : NullMeasurableSet B (μ.restrict A) :=
    hBm.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hsplit : ∫ ω in A, |X ω| ∂μ =
      ∫ ω in Bᶜ, |X ω| ∂(μ.restrict A) + ∫ ω in B, |X ω| ∂(μ.restrict A) := by
    rw [add_comm]
    exact (integral_add_compl₀ hBm_res hX.abs.integrableOn).symm
  have hgood : ∫ ω in Bᶜ, |X ω| ∂(μ.restrict A) ≤ ε / 2 := by
    calc ∫ ω in Bᶜ, |X ω| ∂(μ.restrict A)
        ≤ ∫ _ in Bᶜ, K ∂(μ.restrict A) := by
          refine setIntegral_mono_ae_restrict hX.abs.integrableOn.integrableOn
            integrableOn_const ?_
          filter_upwards [ae_restrict_mem₀ hBm_res.compl] with ω hω
          exact le_of_not_gt (by simpa [B] using hω)
      _ = K * (μ.restrict A).real Bᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ K * (μ.restrict A).real Set.univ :=
          mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hK_nn
      _ = K * μ.real A := by simp [Measure.real_def]
      _ ≤ K * (L / M) := mul_le_mul_of_nonneg_left hPA hK_nn
      _ ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hM_pos]
          linarith [(div_le_iff₀ hε).mp hMK]
  have hbad : ∫ ω in B, |X ω| ∂(μ.restrict A) ≤ ε / 2 := by
    have hle : ∫ ω in B, |X ω| ∂(μ.restrict A) ≤ ∫ ω in B, |X ω| ∂μ :=
      integral_mono_measure (Measure.restrict_mono Set.Subset.rfl Measure.restrict_le_self)
        (ae_of_all _ fun _ ↦ abs_nonneg _) hX.abs.integrableOn
    exact hle.trans hK
  exact hYA_le_X.trans (hsplit.symm ▸ (add_le_add hgood hbad).trans_eq (add_halves ε))

/-- **Williams' conditional expectation theorem (Exercise 13.3)**: if `(X i)` is uniformly
integrable across probability spaces `(Ω i, P i)` and `m i ≤ m₀ i` is any family of
sub-$\sigma$-algebras, then `((P i)[X i | m i])` is uniformly integrable across `(Ω i, P i)`. -/
theorem IsUnifIntegrable.condExp {X : (i : ι) → Ω i → ℝ} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] (hX : IsUnifIntegrable X P)
    {m : ∀ i, MeasurableSpace (Ω i)} (hm : ∀ i, m i ≤ m₀ i) :
    IsUnifIntegrable (m₀ := m₀) (fun i ω ↦ ((P i)[X i | m i]) ω) P := by
  obtain ⟨L, _, hL⟩ := @IsUnifIntegrable.sup_integral_abs_le_prob ι Ω m₀ X P _ hX
  refine ⟨fun _ ↦ integrable_condExp, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK_nn, hK⟩ := hX.2 (ε / 2) (half_pos hε)
  let M : ℝ := max 1 (2 * K * L / ε)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact ⟨M, hM_pos.le, fun i ↦ @integral_abs_condExp_gt_le (Ω i) (m i) (m₀ i) (P i) _
    (hm i) (X i) (hX.1 i) L K ε M hK_nn hε hM_pos (hL i) (hK i) (le_max_right _ _)⟩

/-- **Vitali convergence theorem via `MeasureTheory.IsUnifIntegrable`**: on a probability space
`(Ω₀, P₀)`, if `X : ℕ → Ω₀ → ℝ` is uniformly integrable and `X n → XLim` almost everywhere, then
`XLim` is integrable and `∫ ω, |X n ω - XLim ω| ∂P₀ → 0`. -/
theorem IsUnifIntegrable.tendsto_integral_abs_sub_of_tendsto_ae {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X : ℕ → Ω₀ → ℝ} {XLim : Ω₀ → ℝ} (hX : IsUnifIntegrable X (fun _ ↦ P₀))
    (hae : ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ X n ω) atTop (𝓝 (XLim ω))) :
    Integrable XLim P₀ ∧ Tendsto (fun n ↦ ∫ ω, |X n ω - XLim ω| ∂P₀) atTop (𝓝 0) := by
  obtain ⟨L, _, hL⟩ := hX.sup_integral_abs_le_prob
  have hXLim_m : AEStronglyMeasurable XLim P₀ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hX.1 n).aestronglyMeasurable) hae
  have hXLim_int : Integrable XLim P₀ := by
    refine ⟨hXLim_m, ?_⟩
    rw [HasFiniteIntegral]
    have hlim_le : ∫⁻ ω, ‖XLim ω‖ₑ ∂P₀ ≤ ∫⁻ ω, liminf (fun n ↦ ‖X n ω‖ₑ) atTop ∂P₀ := by
      refine lintegral_mono_ae (hae.mono fun ω hω ↦ ?_)
      have hlim_enorm : Tendsto (fun n ↦ ‖X n ω‖ₑ) atTop (𝓝 ‖XLim ω‖ₑ) :=
        (continuous_eNorm.tendsto _).comp hω
      exact hlim_enorm.liminf_eq.symm.le
    calc ∫⁻ ω, ‖XLim ω‖ₑ ∂P₀ ≤ ∫⁻ ω, liminf (fun n ↦ ‖X n ω‖ₑ) atTop ∂P₀ := hlim_le
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ‖X n ω‖ₑ ∂P₀) atTop :=
          lintegral_liminf_le' fun n ↦ (hX.1 n).aestronglyMeasurable.eNorm
      _ ≤ ENNReal.ofReal L := by
          refine liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ ?_)
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (hX.1 n)]
          exact ENNReal.ofReal_le_ofReal (hL n)
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ⟨hXLim_int, ?_⟩
  have hdiff_ui : IsUnifIntegrable (fun n ω ↦ X n ω - XLim ω) (fun _ ↦ P₀) :=
    hX.sub (isUnifIntegrable_singleton hXLim_int)
  have hdiff_prob : TendstoInMeasure P₀ (fun n ω ↦ X n ω - XLim ω) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hdiff_ui.1 n).aestronglyMeasurable) ?_
    filter_upwards [hae] with ω hω
    simpa only [Pi.zero_apply, sub_self] using hω.sub_const (XLim ω)
  have hdiff_real := tendstoInMeasure_iff_measureReal_dist.mp hdiff_prob
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hsm⟩ := hdiff_ui.uniform_small_measure (ε := ε / 4) (by positivity)
  have hprob_ev := (hdiff_real (ε / 4) (by positivity)).eventually (gt_mem_nhds hδ)
  filter_upwards [hprob_ev] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  let S : Set Ω₀ := {ω | ε / 4 ≤ |X n ω - XLim ω|}
  have hSm : NullMeasurableSet S P₀ :=
    nullMeasurableSet_le aemeasurable_const (hdiff_ui.1 n).abs.aemeasurable
  have hsplit : ∫ ω, |X n ω - XLim ω| ∂P₀ =
      ∫ ω in Sᶜ, |X n ω - XLim ω| ∂P₀ + ∫ ω in S, |X n ω - XLim ω| ∂P₀ := by
    have h1 := integral_add_compl₀ hSm (hdiff_ui.1 n).abs
    linarith
  have hgood : ∫ ω in Sᶜ, |X n ω - XLim ω| ∂P₀ ≤ ε / 4 := by
    calc ∫ ω in Sᶜ, |X n ω - XLim ω| ∂P₀ ≤ ∫ _ in Sᶜ, (ε / 4) ∂P₀ :=
          setIntegral_mono_on₀ (hdiff_ui.1 n).abs.integrableOn integrableOn_const hSm.compl
            fun ω hω ↦ le_of_not_ge (by simpa [S] using hω)
      _ = (ε / 4) * P₀.real Sᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)
      _ = ε / 4 := mul_one _
  have hbad : ∫ ω in S, |X n ω - XLim ω| ∂P₀ ≤ ε / 4 :=
    hsm n S (by simpa only [S, Pi.zero_apply, dist_zero_right, Real.norm_eq_abs] using hn.le)
  linarith

/-- **Mean convergence from uniform integrability and almost-sure convergence**. -/
theorem IsUnifIntegrable.tendsto_integral_of_tendsto_ae {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X : ℕ → Ω₀ → ℝ} {XLim : Ω₀ → ℝ} (hX : IsUnifIntegrable X (fun _ ↦ P₀))
    (hae : ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ X n ω) atTop (𝓝 (XLim ω))) :
    Tendsto (fun n ↦ ∫ ω, X n ω ∂P₀) atTop (𝓝 (∫ ω, XLim ω ∂P₀)) := by
  obtain ⟨hXLim_int, hL1⟩ := hX.tendsto_integral_abs_sub_of_tendsto_ae hae
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) hL1)
  rw [← integral_sub (hX.1 n) hXLim_int]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [Real.norm_eq_abs])

end UnifIntegrableProperties

section Witnesses

/-- **Sharpness counterexample for `IsUnifIntegrable`**: on `(ℝ, volume.restrict (Set.Ioc 0 1))`,
the spike family `X n x = (n + 1) * 1_{(0, (n + 1)⁻¹]}(x)` is pointwise `L¹`, tends to `0` a.e.,
has `∫ |X n| = 1`, and fails `IsUnifIntegrable` (Vitali's convergence conclusion fails). -/
theorem exists_not_isUnifIntegrable_unitInterval :
    ∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀) (X : ℕ → ℝ → ℝ),
      (∀ n, Integrable (X n) P₀) ∧
      (∀ᵐ x ∂P₀, Tendsto (fun n ↦ X n x) atTop (𝓝 0)) ∧
      (∀ n, ∫ x, X n x ∂P₀ = 1) ∧
      ¬ IsUnifIntegrable X (fun _ ↦ P₀) := by
  let P₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  let X : ℕ → ℝ → ℝ := fun n x ↦ (Set.Ioc 0 (((n : ℝ) + 1)⁻¹)).indicator (fun _ ↦ (n : ℝ) + 1) x
  have hX_int (n : ℕ) : Integrable (X n) P₀ :=
    (integrable_const _).integrableOn.integrable_indicator measurableSet_Ioc
  have hX_ae : ∀ᵐ x ∂P₀, Tendsto (fun n ↦ X n x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx.1
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    have hle : ((n : ℝ) + 1)⁻¹ < x := by
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      exact h1.trans_lt (by simpa only [one_div] using hN)
    have hnot : x ∉ Set.Ioc 0 (((n : ℝ) + 1)⁻¹) := fun hmem ↦ hle.not_ge hmem.2
    exact (Set.indicator_of_notMem hnot _).symm
  have hX_mean (n : ℕ) : ∫ x, X n x ∂P₀ = 1 := by
    change ∫ x, (Set.Ioc 0 (((n : ℝ) + 1)⁻¹)).indicator (fun _ ↦ (n : ℝ) + 1) x ∂P₀ = 1
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul]
    have hsub : Set.Ioc 0 (((n : ℝ) + 1)⁻¹) ⊆ Set.Ioc 0 1 :=
      Set.Ioc_subset_Ioc_right (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hmass : P₀.real (Set.Ioc 0 (((n : ℝ) + 1)⁻¹)) = ((n : ℝ) + 1)⁻¹ := by
      rw [Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr hsub, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity)]
    rw [hmass, inv_mul_cancel₀ (by positivity)]
  refine ⟨P₀, hP₀, X, hX_int, hX_ae, hX_mean, fun hUI ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hUI.2 (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt K
  have hn_lt : K < (n : ℝ) + 1 := hn.trans (lt_add_one _)
  have hX_nn (x : ℝ) : 0 ≤ X n x := Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  have hset : {x | K < |X n x|} = Set.Ioc 0 (((n : ℝ) + 1)⁻¹) := by
    ext x
    rw [Set.mem_ofPred_eq, abs_of_nonneg (hX_nn x)]
    by_cases hx : x ∈ Set.Ioc 0 (((n : ℝ) + 1)⁻¹)
    · simpa [X, hx] using hn_lt
    · have hnot : X n x = 0 := Set.indicator_of_notMem hx _
      simp [hx, hnot, not_lt_of_ge (by assumption : 0 ≤ K)]
  have hbad := hK n
  rw [hset] at hbad
  have hint_eq : ∫ x in Set.Ioc 0 (((n : ℝ) + 1)⁻¹), |X n x| ∂P₀ = 1 := by
    have habs : (fun x ↦ |X n x|) = X n := funext fun x ↦ abs_of_nonneg (hX_nn x)
    rw [habs, ← integral_indicator measurableSet_Ioc]
    have hind_eq : (Set.Ioc 0 (((n : ℝ) + 1)⁻¹)).indicator (X n) = X n := by
      ext x; by_cases hx : x ∈ Set.Ioc 0 (((n : ℝ) + 1)⁻¹) <;>
        simp [X, hx]
    rw [hind_eq, hX_mean n]
  linarith

end Witnesses

end MeasureTheory
