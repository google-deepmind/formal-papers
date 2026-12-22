module

public import PaperLib.Dynamics.Ergodic.BilateralExtension
public import PaperLib.Dynamics.Ergodic.MixingCriterion
public import PaperLib.Dynamics.Ergodic.SkewShiftMixing
public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Covering.DensityTheorem

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Ergodic Basins, Lebesgue Density Points, Global Stable Manifolds, and Bernoulli Systems

This module develops foundational topological and measurable ergodic theory on general compact
metric probability spaces `(M, μ)` and standard Borel probability spaces `(X, μ)`:

1. **Topological transitivity and open-positive measure intersections**: ergodic-to-transitive
   implication, strict positive hitting times under `[T2Space M] [IsOpenPosMeasure μ] [NoAtoms μ]`,
   and positive measure of open iterate preimage intersections.
2. **Ergodic basins and Lebesgue density points**: forward Birkhoff basins
   `MeasureTheory.ergodicBasin`, pairwise disjointness, exact iterate invariance, forward-asymptotic
   saturation, Borel measurability via separability of `C(M, ℝ)`, single-basin measure
   identification and ergodicity, and Lebesgue density points `MeasureTheory.densityPoints` via
   uniform local doubling.
3. **Global stable manifolds and iterate invariance**: `MeasureTheory.globalStable`, forward and
   backward invariance, iterate invariance `MeasureTheory.globalStable_iterate_eq_of_mapsTo` for
   all positive iterates `n ≥ 1`, forward-asymptotic convergence, and stable saturation of ergodic
   basins.
4. **General Bernoulli systems via Rokhlin's bilateral natural extension**:
   `MeasureTheory.IsBernoulli`, strong mixing of positive iterates (`IsStronglyMixing.iterate`),
   bilateral equivalence for invertible measurable equivalences
   (`isMeasurablyIsomorphic_bilateralShift_of_measurableEquiv`), strong/weak mixing and
   iterate-ergodicity implications, and the proof that two-sided Bernoulli shifts are Bernoulli
   (`MeasureTheory.isBernoulli_coordShift_add_one`).
5. **Concrete `[Nontrivial]` positive and negative witnesses** on `ℤ → Bool` and `Bool`.

## Main declarations

- `MeasureTheory.isTopologicallyTransitive_of_ergodic`,
  `MeasureTheory.isTopologicallyTransitive_iff_exists_pos`,
  `MeasureTheory.exists_measure_inter_preimage_iterate_pos`.
- `MeasureTheory.ergodicBasin`, `MeasureTheory.eq_of_mem_ergodicBasin`,
  `MeasureTheory.disjoint_ergodicBasin`, `MeasureTheory.mem_ergodicBasin_apply_iff`,
  `MeasureTheory.mem_ergodicBasin_iterate_iff`, `MeasureTheory.preimage_iterate_ergodicBasin`,
  `MeasureTheory.mem_ergodicBasin_of_tendsto_dist`, `MeasureTheory.measurableSet_ergodicBasin`,
  `MeasureTheory.measure_eq_of_ae_mem_ergodicBasin`, `MeasureTheory.ergodic_of_ae_mem_ergodicBasin`,
  `MeasureTheory.densityPoints`, `MeasureTheory.ae_mem_densityPoints_of_mem`,
  `MeasureTheory.measure_inter_ball_pos_of_mem_densityPoints`,
  `MeasureTheory.mem_densityPoints_inter_of_null_diff`.
- `MeasureTheory.globalStable`, `MeasureTheory.mapsTo_Wsloc_iterate`,
  `MeasureTheory.preimage_globalStable_subset`, `MeasureTheory.exists_forall_ge_iterate_mem_Wsloc`,
  `MeasureTheory.globalStable_iterate_eq_of_mapsTo`,
  `MeasureTheory.tendsto_dist_of_mem_globalStable`, `MeasureTheory.mem_ergodicBasin_of_mem_Wsloc`,
  `MeasureTheory.mem_ergodicBasin_of_mem_globalStable`.
- `MeasureTheory.IsStronglyMixing.iterate`,
  `MeasureTheory.bilateralProjZeroEquiv`,
  `MeasureTheory.isMeasurablyIsomorphic_bilateralShift_of_measurableEquiv`,
  `MeasureTheory.IsBernoulli`, `MeasureTheory.IsBernoulli.measurePreserving`,
  `MeasureTheory.IsBernoulli.of_isMeasurablyIsomorphic_bilateral`,
  `MeasureTheory.IsBernoulli.isStronglyMixing_bilateralShift`,
  `MeasureTheory.IsBernoulli.isStronglyMixing`, `MeasureTheory.IsBernoulli.isWeaklyMixing`,
  `MeasureTheory.IsBernoulli.isStronglyMixing_iterate`,
  `MeasureTheory.IsBernoulli.ergodic_iterate`, `MeasureTheory.IsBernoulli.ergodic`,
  `MeasureTheory.isBernoulli_coordShift_add_one`.
- `MeasureTheory.exists_nontrivial_isBernoulli_and_not`,
  `MeasureTheory.exists_nontrivial_ergodicBasin_and_globalStable_witnesses`.

## References

* Martin Andersson, Pablo D. Carrasco, Radu Saghin, *Non-uniformly hyperbolic endomorphisms*,
  arXiv:2206.08295 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Topological transitivity and open-positive measure intersections -/

section Transitivity

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

/-- Every continuous ergodic transformation for a finite Borel measure positive on nonempty open
sets is topologically transitive. -/
theorem isTopologicallyTransitive_of_ergodic [BorelSpace M] {f : M → M} {μ : Measure M}
    [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (hf : Continuous f) (herg : Ergodic f μ) : Dynamics.IsTopologicallyTransitive f := by
  intro U V hU hUne hV hVne
  let A : Set M := ⋃ n : ℕ, f^[n] ⁻¹' V
  have hA_meas : MeasurableSet A :=
    MeasurableSet.iUnion fun n ↦ (hf.iterate n).measurable hV.measurableSet
  have hpre_sub : f ⁻¹' A ⊆ A := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp hx
    mem_iUnion.mpr ⟨n + 1, by simpa [Function.iterate_succ_apply] using hn⟩
  have hA_pos : μ A ≠ 0 := ne_of_gt <|
    (hV.measure_pos μ hVne).trans_le (measure_mono fun _ hx ↦ mem_iUnion.mpr ⟨0, hx⟩)
  have hAc_zero : μ Aᶜ = 0 := by
    have hpre_ae_le : (f ⁻¹' A : Set M) ≤ᵐ[μ] A :=
      ae_subset.mpr (by rw [sdiff_eq_empty.mpr hpre_sub, measure_empty])
    rcases herg.ae_empty_or_univ_of_preimage_ae_le hA_meas.nullMeasurableSet hpre_ae_le with
      h0 | h1
    · exact absurd (ae_eq_empty.mp h0) hA_pos
    · exact ae_eq_univ.mp h1
  have hUA_pos : 0 < μ (U ∩ A) := by
    have hle : μ U ≤ μ (U ∩ A) + μ Aᶜ :=
      (measure_mono fun x hxU ↦ by
        by_cases hxA : x ∈ A
        · exact Or.inl ⟨hxU, hxA⟩
        · exact Or.inr hxA).trans (measure_union_le _ _)
    rw [hAc_zero, add_zero] at hle
    exact (hU.measure_pos μ hUne).trans_le hle
  obtain ⟨x, hxU, hxA⟩ := nonempty_of_measure_ne_zero hUA_pos.ne'
  rcases mem_iUnion.mp hxA with ⟨n, hn⟩
  exact ⟨n, f^[n] x, ⟨x, hxU, rfl⟩, hn⟩

/-- On a Hausdorff space admitting a null-singleton open-positive Borel measure, topological
transitivity is equivalent to requiring strictly positive hitting times `n ≥ 1`. -/
theorem isTopologicallyTransitive_iff_exists_pos [T2Space M] {f : M → M} {μ : Measure M}
    [Measure.IsOpenPosMeasure μ] [NullSingletonClass μ] :
    Dynamics.IsTopologicallyTransitive f ↔
      ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ (f^[n] '' U ∩ V).Nonempty := by
  refine ⟨fun h U V hU hUne hV hVne ↦ ?_,
    fun h U V hU hUne hV hVne ↦ let ⟨n, _, hn⟩ := h U V hU hUne hV hVne; ⟨n, hn⟩⟩
  obtain ⟨x, hxU⟩ := hUne
  have hex_ne : ∃ y ∈ V, y ≠ x := by
    by_contra hall
    push Not at hall
    have hsub : V ⊆ {x} := fun y hy ↦ hall y hy
    exact (hV.measure_pos μ hVne).ne' (measure_mono_null hsub (measure_singleton x))
  obtain ⟨y, hyV, hyx⟩ := hex_ne
  obtain ⟨W₁, W₂, hW₁, hW₂, hxW₁, hyW₂, hdisj⟩ := t2_separation (Ne.symm hyx)
  obtain ⟨n, z, ⟨w, hw, hfw⟩, hz⟩ := h (U ∩ W₁) (V ∩ W₂) (hU.inter hW₁) ⟨x, hxU, hxW₁⟩
    (hV.inter hW₂) ⟨y, hyV, hyW₂⟩
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [Function.iterate_zero, id_eq] at hfw
    exact Set.disjoint_left.mp hdisj hw.2 (hfw ▸ hz.2)
  exact ⟨n, hn, z, ⟨w, hw.1, hfw⟩, hz.1⟩

/-- For a continuous topologically transitive map and an open-positive Borel measure `μ`, any two
nonempty open sets `U, V` satisfy `0 < μ (U ∩ f^[n] ⁻¹' V)` for some `n : ℕ`. -/
theorem exists_measure_inter_preimage_iterate_pos {f : M → M} {μ : Measure M}
    [Measure.IsOpenPosMeasure μ] (hf : Continuous f) (htrans : Dynamics.IsTopologicallyTransitive f)
    {U V : Set M} (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ n : ℕ, 0 < μ (U ∩ f^[n] ⁻¹' V) := by
  obtain ⟨n, hne⟩ := htrans U V hU hUne hV hVne
  exact ⟨n, (hU.inter (hV.preimage (hf.iterate n))).measure_pos μ
    (Set.image_inter_nonempty_iff.mp hne)⟩

end Transitivity

/-! ### 2. Ergodic basins and Lebesgue density points -/

section ErgodicBasin

private lemma tendsto_birkhoffAverage_shift_sub {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (f : M → M) (φ : C(M, ℝ)) (x : M) :
    Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f φ N (f x) - birkhoffAverage ℝ f φ N x)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
  have hsum (N : ℕ) : birkhoffSum f φ N (f x) - birkhoffSum f φ N x = φ (f^[N] x) - φ x := by
    induction N with
    | zero => simp [birkhoffSum]
    | succ k ih =>
      rw [birkhoffSum_succ]
      simp only [Pi.add_apply, Function.comp_apply, ← Function.iterate_succ_apply f k x]
      linarith
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖birkhoffAverage ℝ f φ N (f x) - birkhoffAverage ℝ f φ N x‖ ≤ (2 * C) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, ← mul_sub, hsum N,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hNpos, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    calc |φ (f^[N] x) - φ x| ≤ |φ (f^[N] x)| + |φ x| := abs_sub _ _
      _ ≤ C + C := add_le_add (by simpa [Real.norm_eq_abs] using hC (f^[N] x) (mem_univ _))
          (by simpa [Real.norm_eq_abs] using hC x (mem_univ _))
      _ = 2 * C := by ring
  exact squeeze_zero_norm' hbound (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

/-- The forward Birkhoff basin of a Borel measure `μ₀` under `f : M → M`: the set of points whose
Birkhoff averages `birkhoffAverage ℝ f φ N x` converge to `∫ y, φ y ∂μ₀` for every continuous
observable `φ : C(M, ℝ)`. -/
def ergodicBasin (f : M → M) (μ₀ : Measure M) : Set M :=
  {x | ∀ φ : C(M, ℝ), Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f φ N x) atTop (𝓝 (∫ y, φ y ∂μ₀))}

/-- Definitional unfolding of `MeasureTheory.ergodicBasin`. -/
lemma ergodicBasin_def (f : M → M) (μ₀ : Measure M) :
    ergodicBasin f μ₀ =
      {x | ∀ φ : C(M, ℝ),
        Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f φ N x) atTop (𝓝 (∫ y, φ y ∂μ₀))} := rfl

@[simp, grind =]
lemma mem_ergodicBasin_iff {f : M → M} {μ₀ : Measure M} {x : M} :
    x ∈ ergodicBasin f μ₀ ↔
      ∀ φ : C(M, ℝ),
        Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f φ N x) atTop (𝓝 (∫ y, φ y ∂μ₀)) := Iff.rfl

/-- Exact one-step invariance of `ergodicBasin f μ₀` on a compact space. -/
theorem mem_ergodicBasin_apply_iff [CompactSpace M] {f : M → M} {μ₀ : Measure M} {x : M} :
    f x ∈ ergodicBasin f μ₀ ↔ x ∈ ergodicBasin f μ₀ :=
  ⟨fun h φ ↦ by simpa [sub_zero] using (h φ).sub (tendsto_birkhoffAverage_shift_sub f φ x),
    fun h φ ↦ by simpa [add_zero] using (h φ).add (tendsto_birkhoffAverage_shift_sub f φ x)⟩

/-- Exact iterate invariance of `ergodicBasin f μ₀` on a compact space. -/
theorem mem_ergodicBasin_iterate_iff [CompactSpace M] {f : M → M} {μ₀ : Measure M} {x : M}
    (n : ℕ) : f^[n] x ∈ ergodicBasin f μ₀ ↔ x ∈ ergodicBasin f μ₀ := by
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', mem_ergodicBasin_apply_iff, ih]

/-- Preimage invariance `f^[n] ⁻¹' ergodicBasin f μ₀ = ergodicBasin f μ₀` on a compact space. -/
theorem preimage_iterate_ergodicBasin [CompactSpace M] (f : M → M) (μ₀ : Measure M) (n : ℕ) :
    f^[n] ⁻¹' ergodicBasin f μ₀ = ergodicBasin f μ₀ :=
  Set.ext fun _ ↦ mem_ergodicBasin_iterate_iff n

end ErgodicBasin

section ErgodicBasinMetric

private lemma tendsto_cesaro_zero_of_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, u k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hu (ε / 2) (half_pos hε)
  let S : ℝ := ∑ k ∈ Finset.range K, |u k|
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨max K (max N₀ 1), fun N hN ↦ ?_⟩
  have hNK : K ≤ N := (le_max_left _ _).trans hN
  have hNM : N₀ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNpos : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hNpos]
  have htail : |∑ k ∈ Finset.Ico K N, u k| ≤ (N : ℝ) * (ε / 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k hk ↦ by
        simpa [Real.dist_eq] using (hK k (Finset.mem_Ico.mp hk).1).le).trans <| by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          gcongr
          exact_mod_cast Nat.sub_le N K
  have hS_lt : (N : ℝ)⁻¹ * S < ε / 2 := by
    rw [inv_mul_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hε).mp (hN₀.trans_le (Nat.cast_le.mpr hNM))
    linarith
  calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, u k|
      ≤ (N : ℝ)⁻¹ * (|∑ k ∈ Finset.range K, u k| + |∑ k ∈ Finset.Ico K N, u k|) := by
        rw [← Finset.sum_range_add_sum_Ico u hNK]
        gcongr
        exact abs_add_le _ _
    _ ≤ (N : ℝ)⁻¹ * (S + (N : ℝ) * (ε / 2)) := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ = (N : ℝ)⁻¹ * S + ε / 2 := by field_simp [hNpos.ne']
    _ < ε := by linarith

/-- **Forward-asymptotic saturation of ergodic basins.** If `dist (f^[n] x) (f^[n] y) → 0` on a
compact pseudometric space, then `x` and `y` belong to the exact same ergodic basins. -/
theorem mem_ergodicBasin_of_tendsto_dist {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    [MeasurableSpace M] {f : M → M} {μ₀ : Measure M} {x y : M}
    (hdist : Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0)) :
    x ∈ ergodicBasin f μ₀ ↔ y ∈ ergodicBasin f μ₀ := by
  have hdiff (φ : C(M, ℝ)) :
      Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f φ N x - birkhoffAverage ℝ f φ N y)
        atTop (𝓝 0) := by
    have hpt : Tendsto (fun k : ℕ ↦ φ (f^[k] x) - φ (f^[k] y)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous φ.continuous) ε hε
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdist δ hδ
      exact ⟨K, fun k hk ↦ by
        simpa [Real.dist_eq] using hδφ (by
          simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hK k hk)⟩
    exact (tendsto_cesaro_zero_of_tendsto_zero hpt).congr fun N ↦ by
      simp [birkhoffAverage, birkhoffSum, Finset.sum_sub_distrib, mul_sub]
  exact ⟨fun hx φ ↦ by simpa [sub_zero] using (hx φ).sub (hdiff φ),
    fun hy φ ↦ by simpa [add_zero] using (hy φ).add (hdiff φ)⟩

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- If a point lies in the ergodic basins of two finite Borel measures `μ₀` and `μ₁` on a metric
space, then `μ₀ = μ₁`. -/
theorem eq_of_mem_ergodicBasin {f : M → M} {μ₀ μ₁ : Measure M}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] {x : M}
    (hx₀ : x ∈ ergodicBasin f μ₀) (hx₁ : x ∈ ergodicBasin f μ₁) : μ₀ = μ₁ :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦
    tendsto_nhds_unique (hx₀ φ.toContinuousMap) (hx₁ φ.toContinuousMap)

/-- Distinct finite Borel measures on a metric space have disjoint ergodic basins. -/
theorem disjoint_ergodicBasin {f : M → M} {μ₀ μ₁ : Measure M}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hne : μ₀ ≠ μ₁) :
    Disjoint (ergodicBasin f μ₀) (ergodicBasin f μ₁) :=
  Set.disjoint_left.mpr fun _ hx₀ hx₁ ↦ hne (eq_of_mem_ergodicBasin hx₀ hx₁)

/-- For any continuous self-map `f` on a compact metric space and Borel probability measure `μ₀`,
`ergodicBasin f μ₀` is Borel measurable. -/
theorem measurableSet_ergodicBasin [CompactSpace M] {f : M → M} (hf : Continuous f)
    (μ₀ : Measure M) [IsProbabilityMeasure μ₀] : MeasurableSet (ergodicBasin f μ₀) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(M, ℝ)
  have hchar : ergodicBasin f μ₀ =
      ⋂ ψ ∈ D, ⋂ m : ℕ, ⋃ N₀ : ℕ, ⋂ N ≥ N₀,
        {x : M | |birkhoffAverage ℝ f ψ N x - ∫ y, ψ y ∂μ₀| ≤ ((m : ℝ) + 1)⁻¹} := by
    ext x
    simp only [mem_ergodicBasin_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun hx ψ _ m ↦ ?_, fun hD φ ↦ ?_⟩
    · obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hx ψ) ((m : ℝ) + 1)⁻¹ (by positivity)
      exact ⟨N₀, fun N hN ↦ le_of_lt (by simpa [Real.dist_eq] using hN₀ N hN)⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨ψ, hψ_dist, hψD⟩ := Metric.dense_iff.mp hD_dense φ (ε / 3) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
      have hm_lt : ((m : ℝ) + 1)⁻¹ < ε / 3 := by
        rw [inv_lt_comm₀ (by positivity) (by positivity)]
        have hinv : (ε / 3)⁻¹ = 3 / ε := by field_simp
        rw [hinv]
        exact hm.trans (lt_add_one _)
      obtain ⟨N₀, hN₀⟩ := hD ψ hψD m
      refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_right _ _).trans hN)
      have hpt (z : M) : |φ z - ψ z| ≤ ε / 3 := by
        have hle := ContinuousMap.norm_coe_le_norm (φ - ψ) z
        rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply] at hle
        exact hle.trans (by rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.mp hψ_dist).le)
      have havg : |birkhoffAverage ℝ f φ N x - birkhoffAverage ℝ f ψ N x| ≤ ε / 3 := by
        rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, ← mul_sub,
          abs_mul, abs_inv, abs_of_pos hNpos]
        have hs : |birkhoffSum f φ N x - birkhoffSum f ψ N x| ≤ (N : ℝ) * (ε / 3) := by
          rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun k _ ↦ hpt (f^[k] x)).trans (by simp)
        calc (N : ℝ)⁻¹ * |birkhoffSum f φ N x - birkhoffSum f ψ N x|
            ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (ε / 3)) := by gcongr
          _ = ε / 3 := by field_simp [hNpos.ne']
      have hint : |∫ y, φ y ∂μ₀ - ∫ y, ψ y ∂μ₀| ≤ ε / 3 := by
        rw [← integral_sub
          (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        exact abs_integral_le_integral_abs.trans <|
          (integral_mono ((φ.continuous.sub ψ.continuous).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const _) hpt).trans (by simp)
      have hmid := hN₀ N ((le_max_left _ _).trans hN)
      rw [Real.dist_eq]
      have htri : |birkhoffAverage ℝ f φ N x - ∫ y, φ y ∂μ₀| ≤
          |birkhoffAverage ℝ f φ N x - birkhoffAverage ℝ f ψ N x| +
            |birkhoffAverage ℝ f ψ N x - ∫ y, ψ y ∂μ₀| + |∫ y, ψ y ∂μ₀ - ∫ y, φ y ∂μ₀| := by
        linarith [abs_sub_le (birkhoffAverage ℝ f φ N x) (birkhoffAverage ℝ f ψ N x) (∫ y, φ y ∂μ₀),
          abs_sub_le (birkhoffAverage ℝ f ψ N x) (∫ y, ψ y ∂μ₀) (∫ y, φ y ∂μ₀)]
      rw [abs_sub_comm (∫ y, ψ y ∂μ₀) (∫ y, φ y ∂μ₀)] at htri
      linarith
  rw [hchar]
  refine MeasurableSet.biInter hD_count fun ψ _ ↦ MeasurableSet.iInter fun m ↦
    MeasurableSet.iUnion fun N₀ ↦ MeasurableSet.biInter (to_countable _) fun N _ ↦ ?_
  have hsum_cont : Continuous (fun x : M ↦ birkhoffAverage ℝ f ψ N x) := by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ψ.continuous.comp (hf.iterate k))
  exact (isClosed_le (hsum_cont.sub continuous_const).abs continuous_const).measurableSet

/-- **Single-basin measure identification.** If `μ`-almost every point lies in `ergodicBasin f μ₀`
for a continuous `μ`-preserving map `f` on a compact metric space, then `μ = μ₀`. -/
theorem measure_eq_of_ae_mem_ergodicBasin [CompactSpace M] {f : M → M} {μ μ₀ : Measure M}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    (hae : ∀ᵐ x ∂μ, x ∈ ergodicBasin f μ₀) : μ = μ₀ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC (x : M) : ‖φ x‖ ≤ C := (hC₀ x (mem_univ x)).trans (le_max_left _ _)
  have hint_sum (N : ℕ) : ∫ x, birkhoffSum f φ.toContinuousMap N x ∂μ = (N : ℝ) * ∫ x, φ x ∂μ := by
    induction N with
    | zero => simp [birkhoffSum]
    | succ k ih =>
      have hci (j : ℕ) : Integrable (fun x : M ↦ φ (f^[j] x)) μ :=
        (φ.continuous.comp (hf.iterate j)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcs : Integrable (birkhoffSum f φ.toContinuousMap k) μ :=
        (continuous_finsetSum _ fun j _ ↦
          φ.continuous.comp (hf.iterate j)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have heq : birkhoffSum f φ.toContinuousMap (k + 1) =
          fun x ↦ birkhoffSum f φ.toContinuousMap k x + φ (f^[k] x) :=
        funext fun x ↦ by rw [birkhoffSum_succ]; rfl
      have hterm : ∫ a, φ (f^[k] a) ∂μ = ∫ y, φ y ∂μ := by
        rw [← integral_map (hf.iterate k).measurable.aemeasurable
          φ.continuous.aestronglyMeasurable, (hmp.iterate k).map_eq]
      rw [heq, integral_add hcs (hci k), ih, hterm]
      push_cast
      ring
  have hint_avg (N : ℕ) (hN : 1 ≤ N) :
      ∫ x, birkhoffAverage ℝ f φ.toContinuousMap N x ∂μ = ∫ x, φ x ∂μ := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    simp only [birkhoffAverage, smul_eq_mul]
    rw [integral_const_mul, hint_sum N]
    field_simp [hNpos.ne']
  have hdom : Tendsto (fun N : ℕ ↦ ∫ x, birkhoffAverage ℝ f φ.toContinuousMap N x ∂μ)
      atTop (𝓝 (∫ _x, (∫ y, φ y ∂μ₀) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun N ↦ ?_)
      (integrable_const C) (fun N ↦ Eventually.of_forall fun x ↦ ?_)
      (by filter_upwards [hae] with x hx; exact hx φ.toContinuousMap)
    · have hc : Continuous (fun x : M ↦ birkhoffAverage ℝ f φ.toContinuousMap N x) := by
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
        exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
          φ.continuous.comp (hf.iterate k))
      exact hc.aestronglyMeasurable
    · rcases eq_or_ne N 0 with rfl | hN0
      · simp [hC0]
      · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_pos hNpos]
        calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, φ (f^[k] x)|
            ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, |φ (f^[k] x)| := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, C := by
              gcongr with k _; simpa [Real.norm_eq_abs] using hC (f^[k] x)
          _ = C := by simp; field_simp [hNpos.ne']
  have hconst : Tendsto (fun N : ℕ ↦ ∫ x, birkhoffAverage ℝ f φ.toContinuousMap N x ∂μ)
      atTop (𝓝 (∫ x, φ x ∂μ)) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (hint_avg N hN).symm)
  simpa using tendsto_nhds_unique hconst hdom

/-- If `μ`-almost every point lies in the basin of a single ergodic probability measure `μ₀`, then
`f` is ergodic for `μ`. -/
theorem ergodic_of_ae_mem_ergodicBasin [CompactSpace M] {f : M → M} {μ μ₀ : Measure M}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) (herg : Ergodic f μ₀)
    (hae : ∀ᵐ x ∂μ, x ∈ ergodicBasin f μ₀) : Ergodic f μ :=
  measure_eq_of_ae_mem_ergodicBasin hf hmp hae ▸ herg

end ErgodicBasinMetric

section DensityPoints

/-- The set of Lebesgue density points of `S ⊆ M` with respect to a measure `μ`. -/
def densityPoints {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (S : Set M) : Set M :=
  {x | Tendsto (fun r : ℝ ↦ μ (S ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
    (𝓝[>] 0) (𝓝 1)}

/-- Definitional unfolding of `MeasureTheory.densityPoints`. -/
lemma densityPoints_def {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (S : Set M) :
    densityPoints μ S = {x | Tendsto
      (fun r : ℝ ↦ μ (S ∩ Metric.closedBall x r) / μ (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 1)} :=
  rfl

@[simp, grind =]
lemma mem_densityPoints_iff {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {μ : Measure M} {S : Set M} {x : M} :
    x ∈ densityPoints μ S ↔
      Tendsto (fun r : ℝ ↦ μ (S ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 1) := Iff.rfl

/-- **Lebesgue's density theorem** for a uniformly locally doubling locally finite Borel measure on
a second-countable metric space: almost every point of `S` is a Lebesgue density point of `S`. -/
theorem ae_mem_densityPoints_of_mem {M : Type*} [MetricSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] (S : Set M) :
    ∀ᵐ x ∂μ, x ∈ S → x ∈ densityPoints μ S := by
  have hdens : ∀ᵐ x ∂(μ.restrict S), x ∈ densityPoints μ S := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S 1] with x hx
    refine hx (fun _ ↦ x) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Metric.mem_closedBall_self (by simpa using le_of_lt hr)
  let T := toMeasurable (μ.restrict S) (densityPoints μ S)ᶜ
  have hT0 : μ (T ∩ S) = 0 := by
    rw [← Measure.restrict_apply (measurableSet_toMeasurable _ _), measure_toMeasurable]
    exact ae_iff.mp hdens
  refine ae_iff.mpr (measure_mono_null (t := T ∩ S) ?_ hT0)
  intro x hx
  exact ⟨subset_toMeasurable _ _ (show x ∈ (densityPoints μ S)ᶜ from fun h ↦ hx fun _ ↦ h),
    by by_contra hS; exact hx fun h ↦ absurd h hS⟩

/-- If `x` is a Lebesgue density point of `S`, then `S ∩ Metric.ball x r` has strictly positive
`μ`-measure for every `r > 0`. -/
theorem measure_inter_ball_pos_of_mem_densityPoints {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {μ : Measure M} {S : Set M} {x : M}
    (hx : x ∈ densityPoints μ S) {r : ℝ} (hr : 0 < r) : 0 < μ (S ∩ Metric.ball x r) := by
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (0 : ℝ≥0∞) < μ (S ∩ Metric.closedBall x ρ) / μ (Metric.closedBall x ρ) :=
    hx.eventually (Ioi_mem_nhds zero_lt_one)
  obtain ⟨ρ, ⟨_, hρ_lt⟩, hρ_div⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hr) hev).exists
  have hpos_closed : 0 < μ (S ∩ Metric.closedBall x ρ) := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, ENNReal.zero_div] at hρ_div
    exact lt_irrefl (0 : ℝ≥0∞) hρ_div
  exact hpos_closed.trans_le
    (measure_mono (inter_subset_inter_right S (Metric.closedBall_subset_ball hρ_lt)))

/-- If `x ∈ densityPoints μ S` and `(Metric.ball x r ∩ S) \ T` is `μ`-null for some `r > 0`, then
`x ∈ densityPoints μ (S ∩ T)`. -/
theorem mem_densityPoints_inter_of_null_diff {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {μ : Measure M} {S T : Set M} {x : M}
    (hx : x ∈ densityPoints μ S) {r : ℝ} (hr : 0 < r)
    (hnull : μ ((Metric.ball x r ∩ S) \ T) = 0) : x ∈ densityPoints μ (S ∩ T) := by
  refine hx.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with ρ ⟨_, hρr⟩
  congr 1
  have hsub : (S ∩ Metric.closedBall x ρ) \ (S ∩ T ∩ Metric.closedBall x ρ) ⊆
      (Metric.ball x r ∩ S) \ T := fun z ⟨⟨hzS, hzρ⟩, hzn⟩ ↦
    ⟨⟨Metric.closedBall_subset_ball hρr hzρ, hzS⟩, fun hzT ↦ hzn ⟨⟨hzS, hzT⟩, hzρ⟩⟩
  refine le_antisymm ?_ (measure_mono fun _ ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩)
  calc μ (S ∩ Metric.closedBall x ρ)
      ≤ μ (S ∩ T ∩ Metric.closedBall x ρ) +
          μ ((S ∩ Metric.closedBall x ρ) \ (S ∩ T ∩ Metric.closedBall x ρ)) :=
        (measure_mono fun z hz ↦ by
          by_cases h : z ∈ S ∩ T ∩ Metric.closedBall x ρ
          · exact Or.inl h
          · exact Or.inr ⟨hz, h⟩).trans (measure_union_le _ _)
    _ ≤ μ (S ∩ T ∩ Metric.closedBall x ρ) + μ ((Metric.ball x r ∩ S) \ T) := by gcongr
    _ = μ (S ∩ T ∩ Metric.closedBall x ρ) := by rw [hnull, add_zero]

end DensityPoints

/-! ### 3. Global stable manifolds and iterate invariance -/

section GlobalStable

/-- The global stable manifold `W^s(x) = ⋃_{n ≥ 0} (f^[n])⁻¹(Wsloc (f^[n] x))`. -/
def globalStable {M : Type*} (f : M → M) (Wsloc : M → Set M) (x : M) : Set M :=
  ⋃ n : ℕ, (f^[n]) ⁻¹' Wsloc (f^[n] x)

/-- Definitional unfolding of `MeasureTheory.globalStable`. -/
lemma globalStable_def {M : Type*} (f : M → M) (Wsloc : M → Set M) (x : M) :
    globalStable f Wsloc x = ⋃ n : ℕ, (f^[n]) ⁻¹' Wsloc (f^[n] x) := rfl

@[simp, grind =]
lemma mem_globalStable_iff {M : Type*} {f : M → M} {Wsloc : M → Set M} {x y : M} :
    y ∈ globalStable f Wsloc x ↔ ∃ n : ℕ, f^[n] y ∈ Wsloc (f^[n] x) := by
  simp [globalStable_def]

/-- Forward invariance of local stable manifolds under iterates of `f`. -/
theorem mapsTo_Wsloc_iterate {M : Type*} {f : M → M} {Wsloc : M → Set M}
    (hmaps : ∀ x : M, MapsTo f (Wsloc x) (Wsloc (f x))) (n : ℕ) (x : M) :
    MapsTo f^[n] (Wsloc x) (Wsloc (f^[n] x)) := by
  induction n with
  | zero => exact fun _ hy ↦ hy
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hmaps (f^[k] x) (ih hy)

/-- Backward invariance `f ⁻¹' globalStable f Wsloc (f x) ⊆ globalStable f Wsloc x`. -/
theorem preimage_globalStable_subset {M : Type*} (f : M → M) (Wsloc : M → Set M) (x : M) :
    f ⁻¹' globalStable f Wsloc (f x) ⊆ globalStable f Wsloc x := fun _ hy ↦
  let ⟨n, hn⟩ := mem_globalStable_iff.mp hy
  mem_globalStable_iff.mpr ⟨n + 1, by simpa only [Function.iterate_succ_apply] using hn⟩

/-- If `y ∈ globalStable f Wsloc x` and `Wsloc` is forward-invariant, then
`f^[n] y ∈ Wsloc (f^[n] x)` for all sufficiently large `n`. -/
theorem exists_forall_ge_iterate_mem_Wsloc {M : Type*} {f : M → M} {Wsloc : M → Set M}
    (hmaps : ∀ x : M, MapsTo f (Wsloc x) (Wsloc (f x))) {x y : M}
    (hy : y ∈ globalStable f Wsloc x) : ∃ N : ℕ, ∀ n ≥ N, f^[n] y ∈ Wsloc (f^[n] x) := by
  rcases mem_globalStable_iff.mp hy with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply, Function.iterate_add_apply]
  exact mapsTo_Wsloc_iterate hmaps k (f^[N] x) hN

/-- **Iterate invariance of global stable manifolds.** Whenever `Wsloc` is forward-invariant under
`f`, every positive iterate `f^[n]` (`n ≥ 1`) has the exact same global stable manifolds as `f`. -/
theorem globalStable_iterate_eq_of_mapsTo {M : Type*} {f : M → M} {Wsloc : M → Set M}
    (hmaps : ∀ z : M, MapsTo f (Wsloc z) (Wsloc (f z))) {n : ℕ} (hn : 1 ≤ n) (x : M) :
    globalStable (f^[n]) Wsloc x = globalStable f Wsloc x := by
  ext y
  simp only [mem_globalStable_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨n * k, by simpa only [← Function.iterate_mul] using hk⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  refine ⟨m, ?_⟩
  rw [← Function.iterate_mul]
  have hle : m ≤ n * m := Nat.le_mul_of_pos_left m hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, add_comm, Function.iterate_add_apply, Function.iterate_add_apply]
  exact mapsTo_Wsloc_iterate hmaps k (f^[m] x) hm

/-- Every point `y ∈ globalStable f Wsloc x` is forward-asymptotic to `x`. -/
theorem tendsto_dist_of_mem_globalStable {M : Type*} [PseudoMetricSpace M] {f : M → M}
    {Wsloc : M → Set M}
    (htend : ∀ x y : M, y ∈ Wsloc x → Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0))
    {x y : M} (hy : y ∈ globalStable f Wsloc x) :
    Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0) := by
  rcases mem_globalStable_iff.mp hy with ⟨N, hN⟩
  rw [← tendsto_add_atTop_iff_nat N]
  exact (htend (f^[N] x) (f^[N] y) hN).congr fun k ↦ by
    rw [Function.iterate_add_apply, Function.iterate_add_apply]

/-- Ergodic basins are saturated by local stable manifolds. -/
theorem mem_ergodicBasin_of_mem_Wsloc {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    [MeasurableSpace M] {f : M → M} {Wsloc : M → Set M}
    (htend : ∀ x y : M, y ∈ Wsloc x → Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0))
    {μ₀ : Measure M} {x y : M} (hy : y ∈ Wsloc x) :
    x ∈ ergodicBasin f μ₀ ↔ y ∈ ergodicBasin f μ₀ :=
  mem_ergodicBasin_of_tendsto_dist (htend x y hy)

/-- Ergodic basins are saturated by global stable manifolds. -/
theorem mem_ergodicBasin_of_mem_globalStable {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    [MeasurableSpace M] {f : M → M} {Wsloc : M → Set M}
    (htend : ∀ x y : M, y ∈ Wsloc x → Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0))
    {μ₀ : Measure M} {x y : M} (hy : y ∈ globalStable f Wsloc x) :
    x ∈ ergodicBasin f μ₀ ↔ y ∈ ergodicBasin f μ₀ :=
  mem_ergodicBasin_of_tendsto_dist (tendsto_dist_of_mem_globalStable htend hy)

end GlobalStable

/-! ### 4. General Bernoulli systems via Rokhlin's bilateral natural extension -/

section Bernoulli

/-- Every positive iterate (`n ≥ 1`) of a strongly mixing transformation is strongly mixing. -/
theorem IsStronglyMixing.iterate {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    (hT : IsStronglyMixing T μ) {n : ℕ} (hn : 1 ≤ n) : IsStronglyMixing (T^[n]) μ := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  refine isStronglyMixing_iff.mpr ⟨this, hT.measurePreserving.iterate n, fun A B hA hB ↦ ?_⟩
  have hmul : Tendsto (fun k : ℕ ↦ n * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun k hk ↦ le_trans hk (Nat.le_mul_of_pos_left k hn)⟩
  exact ((hT.tendsto_measureReal_inter hA hB).comp hmul).congr fun k ↦ by
    dsimp [Function.comp_def]
    rw [← Function.iterate_mul]

/-- For any measurable equivalence `e : X ≃ᵐ X`, the coordinate-zero projection
`bilateralProj e 0 : BilateralExtension e → X` is a measurable equivalence. -/
def bilateralProjZeroEquiv {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) :
    BilateralExtension e ≃ᵐ X where
  toFun := bilateralProj e 0
  invFun x :=
    ⟨fun k ↦ match k with
      | Int.ofNat n => e^[n] x
      | Int.negSucc m => e.symm^[m + 1] x,
      fun k ↦ by
        cases k with
        | ofNat n =>
          change e (e^[n] x) = e^[n + 1] x
          rw [Function.iterate_succ_apply']
        | negSucc m =>
          cases m with
          | zero =>
            change e (e.symm x) = x
            exact e.apply_symm_apply x
          | succ j =>
            change e (e.symm^[j + 2] x) = e.symm^[j + 1] x
            rw [Function.iterate_succ_apply', e.apply_symm_apply]⟩
  left_inv y := by
    ext k
    cases k with
    | ofNat n =>
      simpa [bilateralProj_apply] using (bilateralExtension_iterate_val y 0 n)
    | negSucc m =>
      change e.symm^[m + 1] (y.val 0) = y.val (Int.negSucc m)
      have hfwd : e^[m + 1] (y.val (Int.negSucc m)) = y.val 0 := by
        simpa [Int.negSucc_eq] using bilateralExtension_iterate_val y (Int.negSucc m) (m + 1)
      rw [← hfwd]
      have hcancel (r : ℕ) (z : X) : e.symm^[r] (e^[r] z) = z := by
        induction r generalizing z with
        | zero => rfl
        | succ r ih =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.symm_apply_apply, ih]
      exact hcancel (m + 1) (y.val (Int.negSucc m))
  right_inv _ := rfl
  measurable_toFun := measurable_bilateralProj e 0
  measurable_invFun := by
    refine Measurable.subtype_mk (Measurable.of_eval fun k ↦ ?_)
    cases k with
    | ofNat n => exact e.measurable.iterate n
    | negSucc m => exact e.symm.measurable.iterate (m + 1)

@[simp]
theorem bilateralProjZeroEquiv_apply {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (y : BilateralExtension e) :
    bilateralProjZeroEquiv e y = bilateralProj e 0 y := rfl

/-- For any measure-preserving measurable equivalence `e : X ≃ᵐ X` on a standard Borel probability
space `(X, μ)`, its bilateral natural extension `(bilateralShift e, bilateralExtensionMeasure he)`
is measurably isomorphic to `(e, μ)`. -/
theorem isMeasurablyIsomorphic_bilateralShift_of_measurableEquiv {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) :
    IsMeasurablyIsomorphic (bilateralShift e) (bilateralExtensionMeasure he) e μ :=
  IsMeasurablyIsomorphic.of_measurableEquiv (bilateralProjZeroEquiv e)
    (measurePreserving_bilateralShift he).quasiMeasurePreserving
    (measurePreserving_bilateralProj he 0)
    (Eventually.of_forall fun x ↦ bilateralProj_semiconj e 0 x)

/-- A measure-preserving probability transformation `(T, μ)` on a standard Borel space is
*Bernoulli* if `MeasurePreserving T μ μ` and its Rokhlin bilateral natural extension
`(bilateralShift T, bilateralExtensionMeasure hT)` is measurably isomorphic to a two-sided
Bernoulli shift `(coordShift (· + (1 : ℤ)), Measure.infinitePi fun _ : ℤ ↦ ρ)`. -/
def IsBernoulli {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (T : X → X) (μ : Measure X) [IsProbabilityMeasure μ] : Prop :=
  ∃ (hT : MeasurePreserving T μ μ)
    (α : Type) (_ : MeasurableSpace α) (ρ : Measure α) (_ : IsProbabilityMeasure ρ),
    IsMeasurablyIsomorphic (bilateralShift T) (bilateralExtensionMeasure hT)
      (coordShift (α := α) (· + (1 : ℤ))) (Measure.infinitePi fun _ : ℤ ↦ ρ)

/-- Definitional unfolding of `MeasureTheory.IsBernoulli`. -/
lemma isBernoulli_def {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (T : X → X) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsBernoulli T μ =
      (∃ (hT : MeasurePreserving T μ μ)
        (α : Type) (_ : MeasurableSpace α) (ρ : Measure α) (_ : IsProbabilityMeasure ρ),
        IsMeasurablyIsomorphic (bilateralShift T) (bilateralExtensionMeasure hT)
          (coordShift (α := α) (· + (1 : ℤ))) (Measure.infinitePi fun _ : ℤ ↦ ρ)) := rfl

@[simp, grind =]
lemma isBernoulli_iff {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] :
    IsBernoulli T μ ↔
      ∃ (hT : MeasurePreserving T μ μ)
        (α : Type) (_ : MeasurableSpace α) (ρ : Measure α) (_ : IsProbabilityMeasure ρ),
        IsMeasurablyIsomorphic (bilateralShift T) (bilateralExtensionMeasure hT)
          (coordShift (α := α) (· + (1 : ℤ))) (Measure.infinitePi fun _ : ℤ ↦ ρ) := Iff.rfl

section BernoulliProperties

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- Any Bernoulli transformation is measure-preserving. -/
theorem IsBernoulli.measurePreserving (hB : IsBernoulli T μ) : MeasurePreserving T μ μ :=
  let ⟨hT, _⟩ := hB; hT

/-- Transfer `IsBernoulli` from any alternative model `(S, ν)` of the natural extension that is
measurably isomorphic both to `(bilateralShift T, bilateralExtensionMeasure hT)` and to a
two-sided Bernoulli shift. -/
theorem IsBernoulli.of_isMeasurablyIsomorphic_bilateral {Y : Type*} [MeasurableSpace Y]
    {S : Y → Y} {ν : Measure Y} (hT : MeasurePreserving T μ μ)
    (hext : IsMeasurablyIsomorphic (bilateralShift T) (bilateralExtensionMeasure hT) S ν)
    {α : Type} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
    (hbern : IsMeasurablyIsomorphic S ν
      (coordShift (α := α) (· + (1 : ℤ))) (Measure.infinitePi fun _ : ℤ ↦ ρ)) :
    IsBernoulli T μ :=
  ⟨hT, α, inferInstance, ρ, inferInstance, hext.trans hbern⟩

/-- Every Bernoulli transformation has a strongly mixing bilateral natural extension shift. -/
theorem IsBernoulli.isStronglyMixing_bilateralShift (hB : IsBernoulli T μ)
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing (bilateralShift T) (bilateralExtensionMeasure hT) := by
  rcases hB with ⟨_, _, _, ρ, _, hiso⟩
  exact (hiso.isStronglyMixing_iff (measurePreserving_bilateralShift hT)
    (measurePreserving_coordShift_infinitePi ρ (add_left_injective (1 : ℤ)))).mpr
    (isStronglyMixing_coordShift_add_infinitePi ρ (a := (1 : ℤ)) fun n hn ↦ by simp [hn])

/-- Every Bernoulli transformation is strongly mixing. -/
theorem IsBernoulli.isStronglyMixing (hB : IsBernoulli T μ) : IsStronglyMixing T μ :=
  have hT := hB.measurePreserving
  (measurePreserving_bilateralProj hT 0).isStronglyMixing_of_ae_semiconj
    (hB.isStronglyMixing_bilateralShift hT) hT
    (Eventually.of_forall fun x ↦ bilateralProj_semiconj T 0 x)

/-- Every Bernoulli transformation is weakly mixing. -/
theorem IsBernoulli.isWeaklyMixing (hB : IsBernoulli T μ) : IsWeaklyMixing T μ :=
  hB.isStronglyMixing.isWeaklyMixing

/-- Every positive iterate (`n ≥ 1`) of a Bernoulli transformation is strongly mixing. -/
theorem IsBernoulli.isStronglyMixing_iterate (hB : IsBernoulli T μ) {n : ℕ} (hn : 1 ≤ n) :
    IsStronglyMixing (T^[n]) μ :=
  hB.isStronglyMixing.iterate hn

/-- Every positive iterate (`n ≥ 1`) of a Bernoulli transformation is ergodic. -/
theorem IsBernoulli.ergodic_iterate (hB : IsBernoulli T μ) {n : ℕ} (hn : 1 ≤ n) :
    Ergodic (T^[n]) μ :=
  (hB.isStronglyMixing_iterate hn).ergodic

/-- Every Bernoulli transformation is ergodic. -/
theorem IsBernoulli.ergodic (hB : IsBernoulli T μ) : Ergodic T μ :=
  hB.isStronglyMixing.ergodic

end BernoulliProperties

/-- Every two-sided Bernoulli shift on `ℤ → α` over a standard Borel alphabet `α` is Bernoulli. -/
theorem isBernoulli_coordShift_add_one {α : Type} [MeasurableSpace α] [StandardBorelSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] :
    IsBernoulli (coordShift (α := α) (· + (1 : ℤ))) (Measure.infinitePi fun _ : ℤ ↦ ρ) := by
  let e : (ℤ → α) ≃ᵐ (ℤ → α) :=
    { toFun := coordShift (· + (1 : ℤ))
      invFun := coordShift (· - (1 : ℤ))
      left_inv := fun ω ↦ by ext k; simp [coordShift_apply]
      right_inv := fun ω ↦ by ext k; simp [coordShift_apply]
      measurable_toFun := measurable_coordShift (· + (1 : ℤ))
      measurable_invFun := measurable_coordShift (· - (1 : ℤ)) }
  have he : MeasurePreserving e (Measure.infinitePi fun _ : ℤ ↦ ρ)
      (Measure.infinitePi fun _ : ℤ ↦ ρ) :=
    measurePreserving_coordShift_infinitePi ρ (add_left_injective (1 : ℤ))
  exact ⟨he, α, inferInstance, ρ, inferInstance,
    isMeasurablyIsomorphic_bilateralShift_of_measurableEquiv e he⟩

end Bernoulli

/-! ### 5. Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- **Non-vacuity and non-tautology witnesses for `IsBernoulli`:** on the nontrivial standard
Borel space `ℤ → Bool`, the two-sided fair Bernoulli shift is Bernoulli (hence strongly mixing
and ergodic for every positive iterate), while on `Bool` with uniform measure, `id` is not
Bernoulli. -/
theorem exists_nontrivial_isBernoulli_and_not :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    have : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
    IsBernoulli (coordShift (α := Bool) (· + (1 : ℤ))) (Measure.infinitePi fun _ : ℤ ↦ μ) ∧
      ¬ IsBernoulli (id : Bool → Bool) μ := by
  intro μ hprob
  refine ⟨isBernoulli_coordShift_add_one μ, fun hB ↦ ?_⟩
  have h01 := hB.ergodic.toPreErgodic.prob_eq_zero_or_one (s := {true})
    (measurableSet_singleton true).nullMeasurableSet (by simp)
  have hhalf : μ {true} = 1 / 2 := by simp [μ]
  rw [hhalf] at h01
  rcases h01 with h0 | h1
  · norm_num at h0
  · have h2 : (1 : ℝ≥0∞) = 2 := by
      calc (1 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * 2 := by
            rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
        _ = 1 * 2 := by rw [h1]
        _ = 2 := one_mul 2
    norm_num at h2

/-- **Non-vacuity witnesses for `ergodicBasin` and `globalStable_iterate_eq_of_mapsTo`:**
on the nontrivial space `Bool`, `true ∈ ergodicBasin id (Measure.dirac true)` while
`false ∉ ergodicBasin id (Measure.dirac true)`, and `globalStable (Bool.not^[3])` coincides with
`globalStable Bool.not`. -/
theorem exists_nontrivial_ergodicBasin_and_globalStable_witnesses :
    (true ∈ ergodicBasin (id : Bool → Bool) (Measure.dirac true)) ∧
      (false ∉ ergodicBasin (id : Bool → Bool) (Measure.dirac true)) ∧
      (globalStable (Bool.not^[3]) (fun x : Bool ↦ {x}) true =
        globalStable Bool.not (fun x : Bool ↦ {x}) true) := by
  refine ⟨fun φ ↦ ?_, fun hfalse ↦ ?_,
    globalStable_iterate_eq_of_mapsTo (fun _ _ hy ↦ by simp_all) (by omega) true⟩
  · have havg (N : ℕ) (hN : 1 ≤ N) : birkhoffAverage ℝ (id : Bool → Bool) φ N true = φ true := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      simp [birkhoffAverage, birkhoffSum, ← mul_assoc, inv_mul_cancel₀ hNpos.ne']
    simpa [integral_dirac] using tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (havg N hN).symm)
  · let φ : C(Bool, ℝ) := ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩
    have h0 : Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ (id : Bool → Bool) φ N false) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with N _
        simp [birkhoffAverage, birkhoffSum, φ])
    have h1 : Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ (id : Bool → Bool) φ N false) atTop (𝓝 1) := by
      simpa [φ, integral_dirac] using hfalse φ
    linarith [tendsto_nhds_unique h0 h1]

end Witnesses

end MeasureTheory
