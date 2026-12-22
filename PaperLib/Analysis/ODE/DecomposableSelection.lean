module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Antosiewicz–Cellina–Fryszkowski Continuous Selection in $L^1$

This module defines decomposable subsets of $L^p$ (`SetValued.lpPiecewise`,
`SetValued.IsDecomposable`) and proves the Antosiewicz–Cellina–Fryszkowski continuous selection
theorem (`SetValued.exists_continuous_selection_lp_of_lowerHemicontinuous`): every lower
hemicontinuous correspondence from a compact metric space into $L^1([a, b], F)$ (with `F` a
Banach space) having nonempty closed, uniformly bounded, decomposable values admits a continuous
selection.

## Main declarations

- `SetValued.lpPiecewise`: measurable piecewise gluing $\mathbf{1}_E u + \mathbf{1}_{E^c} v$ in
  $L^p(\mu; F)$.
- `SetValued.IsDecomposable`: decomposability of subsets of $L^p(\mu; F)$ under measurable
  piecewise gluing.
- `SetValued.exists_continuous_selection_lp_of_lowerHemicontinuous`: Antosiewicz–Cellina–Fryszkowski
  continuous selection theorem in $L^1([a, b], F)$.

## References

* Biagio Ricceri, *A constrained approximation theorem for integral functionals on $L^p$*,
  arXiv:2512.08347 (2025) (source licensed under CC BY 4.0).
-/

public section

open BoundedContinuousFunction Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace SetValued

/-! ## Decomposability and Antosiewicz–Cellina–Fryszkowski Selection -/

section ContinuousSelectionLp

/-- Piecewise gluing of two `Lp` functions `u` and `v` along a measurable set `E` and its
complement `Eᶜ`: agrees with `u` almost everywhere on `E` and with `v` almost everywhere on `Eᶜ`.
-/
@[expose] noncomputable def lpPiecewise {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (u v : Lp F p μ) : Lp F p μ :=
  (((Lp.memLp u).indicator hE.nullMeasurableSet).add
    ((Lp.memLp v).indicator hE.compl.nullMeasurableSet)).toLp
    (E.indicator u + Eᶜ.indicator v)

/-- Definitional characterization of `SetValued.lpPiecewise`. -/
theorem lpPiecewise_def {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (u v : Lp F p μ) :
    lpPiecewise E hE u v =
      (((Lp.memLp u).indicator hE.nullMeasurableSet).add
        ((Lp.memLp v).indicator hE.compl.nullMeasurableSet)).toLp
        (E.indicator u + Eᶜ.indicator v) :=
  rfl

/-- Almost-everywhere representative of `SetValued.lpPiecewise`. -/
theorem lpPiecewise_coeFn {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (u v : Lp F p μ) :
    (lpPiecewise E hE u v : α → F) =ᵐ[μ] E.indicator u + Eᶜ.indicator v :=
  MemLp.coeFn_toLp _

/-- Almost-everywhere restriction of `SetValued.lpPiecewise` to `E`. -/
theorem lpPiecewise_coeFn_mem {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (u v : Lp F p μ) :
    ∀ᵐ s ∂μ, s ∈ E → lpPiecewise E hE u v s = u s := by
  filter_upwards [lpPiecewise_coeFn E hE u v] with s hs hsE
  simp [hs, hsE]

/-- Almost-everywhere restriction of `SetValued.lpPiecewise` to `Eᶜ`. -/
theorem lpPiecewise_coeFn_notMem {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (u v : Lp F p μ) :
    ∀ᵐ s ∂μ, s ∉ E → lpPiecewise E hE u v s = v s := by
  filter_upwards [lpPiecewise_coeFn E hE u v] with s hs hsE
  simp [hs, hsE]

/-- Gluing an `Lp` function with itself along any measurable set returns the same element. -/
@[simp, grind =]
theorem lpPiecewise_self {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (u : Lp F p μ) :
    lpPiecewise E hE u u = u := by
  ext1
  filter_upwards [lpPiecewise_coeFn E hE u u] with s hs
  by_cases hsE : s ∈ E <;> simp [hs, hsE]

/-- Gluing along the empty set returns the second `Lp` function. -/
@[simp, grind =]
theorem lpPiecewise_empty {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (u v : Lp F p μ) :
    lpPiecewise ∅ MeasurableSet.empty u v = v := by
  ext1
  filter_upwards [lpPiecewise_coeFn ∅ MeasurableSet.empty u v] with s hs
  simp [hs]

/-- Gluing along `Set.univ` returns the first `Lp` function. -/
@[simp, grind =]
theorem lpPiecewise_univ {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (u v : Lp F p μ) :
    lpPiecewise Set.univ MeasurableSet.univ u v = u := by
  ext1
  filter_upwards [lpPiecewise_coeFn Set.univ MeasurableSet.univ u v] with s hs
  simp [hs]

/-- A subset `S : Set (Lp F p μ)` is *decomposable* if for all `u, v ∈ S` and every measurable
set `E`, the piecewise gluing `lpPiecewise E hE u v` belongs to `S`. -/
def IsDecomposable {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (S : Set (Lp F p μ)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ E : Set α, ∀ hE : MeasurableSet E, lpPiecewise E hE u v ∈ S

/-- Definitional characterization of `SetValued.IsDecomposable`. -/
theorem isDecomposable_def {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (S : Set (Lp F p μ)) :
    IsDecomposable S ↔
      ∀ u ∈ S, ∀ v ∈ S, ∀ E : Set α, ∀ hE : MeasurableSet E, lpPiecewise E hE u v ∈ S :=
  Iff.rfl

/-- Characterization of `SetValued.IsDecomposable`. -/
@[simp, grind =]
theorem isDecomposable_iff {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} {S : Set (Lp F p μ)} :
    IsDecomposable S ↔
      ∀ u ∈ S, ∀ v ∈ S, ∀ E : Set α, ∀ hE : MeasurableSet E, lpPiecewise E hE u v ∈ S :=
  Iff.rfl

private noncomputable def lpRestrict {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (u : Lp F p μ) : Lp F p μ :=
  ((Lp.memLp u).indicator hE.nullMeasurableSet).toLp (E.indicator u)

private lemma lpRestrict_coeFn {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (u : Lp F p μ) :
    (lpRestrict E hE u : α → F) =ᵐ[μ] E.indicator u :=
  MemLp.coeFn_toLp _

private lemma lpPiecewise_eq_add_lpRestrict {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (u v : Lp F p μ) :
    lpPiecewise E hE u v = lpRestrict E hE u + lpRestrict Eᶜ hE.compl v := by
  ext1
  filter_upwards [lpPiecewise_coeFn E hE u v,
    Lp.coeFn_add (lpRestrict E hE u) (lpRestrict Eᶜ hE.compl v),
    lpRestrict_coeFn E hE u, lpRestrict_coeFn Eᶜ hE.compl v] with s hs hadd hu hv
  have hadd' : (lpRestrict E hE u + lpRestrict Eᶜ hE.compl v : Lp F p μ) s =
      (lpRestrict E hE u : Lp F p μ) s + (lpRestrict Eᶜ hE.compl v : Lp F p μ) s := hadd
  rw [hs, hadd', hu, hv]
  rfl

private lemma lpRestrict_zero {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E) :
    lpRestrict E hE (0 : Lp F p μ) = 0 := by
  ext1
  filter_upwards [lpRestrict_coeFn E hE (0 : Lp F p μ), Lp.coeFn_zero F p μ] with s h1 h2
  rw [h1]
  by_cases hs : s ∈ E
  · exact Set.indicator_of_mem hs _
  · exact (Set.indicator_of_notMem hs _).trans h2.symm

private lemma lpRestrict_add {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (u v : Lp F p μ) :
    lpRestrict E hE (u + v) = lpRestrict E hE u + lpRestrict E hE v := by
  ext1
  filter_upwards [lpRestrict_coeFn E hE (u + v),
    Lp.coeFn_add (lpRestrict E hE u) (lpRestrict E hE v),
    lpRestrict_coeFn E hE u, lpRestrict_coeFn E hE v, Lp.coeFn_add u v] with s h1 h2 h3 h4 h5
  have h2' : (lpRestrict E hE u + lpRestrict E hE v : Lp F p μ) s =
      (lpRestrict E hE u : Lp F p μ) s + (lpRestrict E hE v : Lp F p μ) s := h2
  rw [h1, h2', h3, h4]
  by_cases hs : s ∈ E
  · simp only [hs, indicator_of_mem]
    exact h5
  · simp [hs]

private lemma lpRestrict_sum {α F ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (s : Finset ι) (f : ι → Lp F p μ) :
    lpRestrict E hE (∑ i ∈ s, f i) = ∑ i ∈ s, lpRestrict E hE (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpRestrict_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, lpRestrict_add, ih]

private lemma lpRestrict_lpRestrict {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (A B : Set α) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (u : Lp F p μ) :
    lpRestrict A hA (lpRestrict B hB u) = lpRestrict (A ∩ B) (hA.inter hB) u := by
  ext1
  filter_upwards [lpRestrict_coeFn A hA (lpRestrict B hB u),
    lpRestrict_coeFn B hB u, lpRestrict_coeFn (A ∩ B) (hA.inter hB) u] with s h1 h2 h3
  rw [h1, h3]
  by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B <;> simp [h2, hsA, hsB]

private lemma lpRestrict_congr_set {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} {A B : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : A = B) (u : Lp F p μ) :
    lpRestrict A hA u = lpRestrict B hB u := by
  subst h; rfl

private lemma lpRestrict_eq_zero_of_ae_notMem {α F : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup F] {p : ℝ≥0∞} (E : Set α) (hE : MeasurableSet E)
    (u : Lp F p μ) (h : ∀ᵐ s ∂μ, s ∉ E) :
    lpRestrict E hE u = 0 := by
  ext1
  filter_upwards [lpRestrict_coeFn E hE u, Lp.coeFn_zero F p μ, h] with s h1 h2 h3
  rw [h1, h2]
  simp [h3]

private lemma norm_lpRestrict_sub_lpRestrict_le {α F : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup F] (A B : Set α) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (u : Lp F 1 μ) :
    ‖lpRestrict A hA u - lpRestrict B hB u‖ ≤ ∫ s in symmDiff A B, ‖u s‖ ∂μ := by
  have hae_norm : (fun s ↦ ‖(lpRestrict A hA u - lpRestrict B hB u : Lp F 1 μ) s‖) =ᵐ[μ]
      fun s ↦ ‖A.indicator u s - B.indicator u s‖ := by
    filter_upwards [Lp.coeFn_sub (lpRestrict A hA u) (lpRestrict B hB u),
      lpRestrict_coeFn A hA u, lpRestrict_coeFn B hB u] with s hs hA' hB'
    have hs' : (lpRestrict A hA u - lpRestrict B hB u : Lp F 1 μ) s =
        (lpRestrict A hA u : Lp F 1 μ) s - (lpRestrict B hB u : Lp F 1 μ) s := hs
    rw [hs', hA', hB']
  rw [L1.norm_def, ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
    integral_congr_ae hae_norm, ← integral_indicator (hA.symmDiff hB)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((L1.integrable_coeFn u).norm.indicator (hA.symmDiff hB)) (Eventually.of_forall fun s ↦ ?_)
  by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B <;> simp [symmDiff, hsA, hsB]

private lemma norm_lpRestrict_sub_le {α F : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup F] (E : Set α) (hE : MeasurableSet E)
    (u v : Lp F 1 μ) :
    ‖lpRestrict E hE u - lpRestrict E hE v‖ ≤ ∫ s in E, ‖u s - v s‖ ∂μ := by
  have hae_norm : (fun s ↦ ‖(lpRestrict E hE u - lpRestrict E hE v : Lp F 1 μ) s‖) =ᵐ[μ]
      fun s ↦ ‖E.indicator (fun s ↦ u s - v s) s‖ := by
    filter_upwards [Lp.coeFn_sub (lpRestrict E hE u) (lpRestrict E hE v),
      lpRestrict_coeFn E hE u, lpRestrict_coeFn E hE v] with s hs hu hv
    have hs' : (lpRestrict E hE u - lpRestrict E hE v : Lp F 1 μ) s =
        (lpRestrict E hE u : Lp F 1 μ) s - (lpRestrict E hE v : Lp F 1 μ) s := hs
    rw [hs', hu, hv]
    by_cases hsE : s ∈ E <;> simp [hsE]
  rw [L1.norm_def, ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
    integral_congr_ae hae_norm, ← integral_indicator hE]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).norm.indicator hE)
    (Eventually.of_forall fun s ↦ ?_)
  by_cases hsE : s ∈ E <;> simp [hsE]

private lemma continuous_lpRestrict_of_tendsto_symmDiff {C α F : Type*} [TopologicalSpace C]
    {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup F]
    (E : C → Set α) (hE : ∀ c, MeasurableSet (E c)) (u : Lp F 1 μ)
    (h : ∀ c₀, Tendsto (fun c ↦ μ (symmDiff (E c) (E c₀))) (𝓝 c₀) (𝓝 0)) :
    Continuous (fun c ↦ lpRestrict (E c) (hE c) u) := by
  rw [continuous_iff_continuousAt]
  intro c₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun c ↦ norm_lpRestrict_sub_lpRestrict_le (E c) (E c₀) (hE c) (hE c₀) u)
    ((L1.integrable_coeFn u).norm.tendsto_setIntegral_nhds_zero (h c₀))

private noncomputable def glueFin {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} :
    (n : ℕ) → (E : Fin n → Set α) → (∀ i, MeasurableSet (E i)) →
      (Fin n → Lp F p μ) → Lp F p μ → Lp F p μ
  | 0, _, _, _, v₀ => v₀
  | n + 1, E, hE, u, v₀ =>
    lpPiecewise (E 0) (hE 0) (u 0)
      (glueFin n (fun i ↦ E i.succ) (fun i ↦ hE i.succ) (fun i ↦ u i.succ) v₀)

private lemma glueFin_mem {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} {S : Set (Lp F p μ)} (hS : IsDecomposable S) :
    ∀ (n : ℕ) (E : Fin n → Set α) (hE : ∀ i, MeasurableSet (E i))
      (u : Fin n → Lp F p μ) (v₀ : Lp F p μ),
      v₀ ∈ S → (∀ i, u i ∈ S) → glueFin n E hE u v₀ ∈ S
  | 0, _, _, _, _, hv₀, _ => hv₀
  | n + 1, E, hE, u, v₀, hv₀, hu =>
    hS (u 0) (hu 0) _
      (glueFin_mem hS n (fun i ↦ E i.succ) (fun i ↦ hE i.succ) (fun i ↦ u i.succ) v₀ hv₀
        (fun i ↦ hu i.succ))
      (E 0) (hE 0)

private lemma glueFin_const {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} :
    ∀ (n : ℕ) (E : Fin n → Set α) (hE : ∀ i, MeasurableSet (E i)) (g : Lp F p μ),
      glueFin n E hE (fun _ ↦ g) g = g
  | 0, _, _, _ => rfl
  | n + 1, E, hE, g => by
    rw [glueFin, glueFin_const n (fun i ↦ E i.succ) (fun i ↦ hE i.succ) g, lpPiecewise_self]

private lemma glueFin_eq_sum_add_compl {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} :
    ∀ (n : ℕ) (E : Fin n → Set α) (hE : ∀ i, MeasurableSet (E i))
      (_hdisj : Pairwise (Disjoint on E)) (u : Fin n → Lp F p μ) (v₀ : Lp F p μ),
      glueFin n E hE u v₀ =
        (∑ i : Fin n, lpRestrict (E i) (hE i) (u i)) +
          lpRestrict (⋃ i, E i)ᶜ (MeasurableSet.iUnion hE).compl v₀
  | 0, E, hE, _, _, v₀ => by
    have huniv : (⋃ i : Fin 0, E i)ᶜ = Set.univ := by simp
    simp only [glueFin, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    ext1
    filter_upwards [lpRestrict_coeFn (⋃ i : Fin 0, E i)ᶜ (MeasurableSet.iUnion hE).compl v₀]
      with s hs
    rw [hs, huniv]
    simp
  | n + 1, E, hE, hdisj, u, v₀ => by
    have hdisj' : Pairwise (Disjoint on fun i : Fin n ↦ E i.succ) :=
      fun i j hij ↦ hdisj (Fin.succ_inj.ne.mpr hij)
    have ih := glueFin_eq_sum_add_compl n (fun i ↦ E i.succ) (fun i ↦ hE i.succ) hdisj'
      (fun i ↦ u i.succ) v₀
    rw [glueFin, lpPiecewise_eq_add_lpRestrict, ih, lpRestrict_add, lpRestrict_sum]
    have hsum : (∑ i : Fin n, lpRestrict (E 0)ᶜ (hE 0).compl
        (lpRestrict (E i.succ) (hE i.succ) (u i.succ))) =
        ∑ i : Fin n, lpRestrict (E i.succ) (hE i.succ) (u i.succ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lpRestrict_lpRestrict]
      have hinter : (E 0)ᶜ ∩ E i.succ = E i.succ := by
        ext x
        simp only [mem_inter_iff, mem_compl_iff, and_iff_right_iff_imp]
        intro hx h0
        exact Set.disjoint_left.mp (hdisj (Fin.succ_ne_zero i).symm) h0 hx
      exact lpRestrict_congr_set _ _ hinter _
    have hcompl : lpRestrict (E 0)ᶜ (hE 0).compl
        (lpRestrict (⋃ i : Fin n, E i.succ)ᶜ
          (MeasurableSet.iUnion fun i : Fin n ↦ hE i.succ).compl v₀) =
        lpRestrict (⋃ i : Fin (n + 1), E i)ᶜ (MeasurableSet.iUnion hE).compl v₀ := by
      rw [lpRestrict_lpRestrict]
      refine lpRestrict_congr_set _ _ ?_ _
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists]
      exact (Fin.forall_fin_succ (P := fun i ↦ x ∉ E i)).symm
    rw [hsum, hcompl, Fin.sum_univ_succ, add_assoc]

private lemma glueFin_eq_sum {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (n : ℕ) (E : Fin n → Set α)
    (hE : ∀ i, MeasurableSet (E i)) (hdisj : Pairwise (Disjoint on E))
    (hcov : ∀ᵐ s ∂μ, s ∈ ⋃ i, E i) (u : Fin n → Lp F p μ) (v₀ : Lp F p μ) :
    glueFin n E hE u v₀ = ∑ i : Fin n, lpRestrict (E i) (hE i) (u i) := by
  rw [glueFin_eq_sum_add_compl n E hE hdisj u v₀,
    lpRestrict_eq_zero_of_ae_notMem _ _ _ (by simpa using hcov), add_zero]

private lemma norm_glueFin_sub_glueFin_le {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] (n : ℕ) (E : Fin n → Set α) (hE : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (Disjoint on E)) (hcov : ∀ᵐ s ∂μ, s ∈ ⋃ i, E i)
    (u w : Fin n → Lp F 1 μ) (v₀ v₁ : Lp F 1 μ) :
    ‖glueFin n E hE u v₀ - glueFin n E hE w v₁‖ ≤ ∑ i : Fin n, ∫ s in E i, ‖u i s - w i s‖ ∂μ := by
  rw [glueFin_eq_sum n E hE hdisj hcov u v₀, glueFin_eq_sum n E hE hdisj hcov w v₁,
    ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ norm_lpRestrict_sub_le (E i) (hE i) (u i) (w i))

private lemma norm_glueFin_sub_const_le {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] (n : ℕ) (E : Fin n → Set α) (hE : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (Disjoint on E)) (hcov : ∀ᵐ s ∂μ, s ∈ ⋃ i, E i)
    (u : Fin n → Lp F 1 μ) (v₀ g : Lp F 1 μ) :
    ‖glueFin n E hE u v₀ - g‖ ≤ ∑ i : Fin n, ∫ s in E i, ‖u i s - g s‖ ∂μ := by
  nth_rw 1 [← glueFin_const n E hE g]
  exact norm_glueFin_sub_glueFin_le n E hE hdisj hcov u (fun _ ↦ g) v₀ g

/-! ### Subdivision Partitions on `[a, b]` -/

private def cumWeight {m : ℕ} (p : Fin m → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => cumWeight p k + if hk : k < m then p ⟨k, hk⟩ else 0

private lemma cumWeight_zero {m : ℕ} (p : Fin m → ℝ) : cumWeight p 0 = 0 := rfl

private lemma cumWeight_succ_fin {m : ℕ} (p : Fin m → ℝ) (i : Fin m) :
    cumWeight p (i.val + 1) = cumWeight p i.val + p i := by
  simp [cumWeight, i.isLt]

private lemma cumWeight_eq_sum {m : ℕ} (p : Fin m → ℝ) :
    ∀ k ≤ m, cumWeight p k = ∑ i : Fin m, if i.val < k then p i else 0
  | 0, _ => by simp [cumWeight]
  | k + 1, hk => by
    have hkm : k < m := hk
    rw [cumWeight, cumWeight_eq_sum p k hkm.le]
    split_ifs
    let j₀ : Fin m := ⟨k, hkm⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hj0_1 : (if j₀.val < k + 1 then p j₀ else 0) = p j₀ := by
      simp only [j₀, Nat.lt_succ_self, ↓reduceIte]
    have hj0_2 : (if j₀.val < k then p j₀ else 0) = 0 := by
      simp only [j₀, lt_irrefl, ↓reduceIte]
    rw [hj0_1, hj0_2, zero_add, add_comm (p j₀)]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hine : i.val ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hlt : i.val < k + 1 ↔ i.val < k := by omega
    simp [hlt]

private lemma cumWeight_self {m : ℕ} (p : Fin m → ℝ) :
    cumWeight p m = ∑ i : Fin m, p i := by
  rw [cumWeight_eq_sum p m le_rfl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rfl
  · exact absurd i.isLt ‹_›

private lemma cumWeight_mono {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) :
    Monotone (cumWeight p) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [cumWeight]
  split_ifs with hk
  · exact le_add_of_nonneg_right (hp ⟨k, hk⟩)
  · simp

private lemma cumWeight_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (k : ℕ) :
    0 ≤ cumWeight p k :=
  (cumWeight_zero p).symm.trans_le (cumWeight_mono hp (Nat.zero_le k))

private lemma cumWeight_le_one {m : ℕ} {p : Fin m → ℝ} (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) : ∀ k, cumWeight p k ≤ 1 := by
  intro k
  induction k with
  | zero => simp [cumWeight]
  | succ k ih =>
    by_cases hk : k < m
    · exact (cumWeight_mono hp₀ (Nat.succ_le_of_lt hk)).trans (by rw [cumWeight_self, hp₁])
    · simpa [cumWeight, hk] using ih

private lemma continuous_cumWeight {C : Type*} [TopologicalSpace C] {m : ℕ}
    (p : C → Fin m → ℝ) (hp : ∀ i, Continuous (fun φ ↦ p φ i)) :
    ∀ k : ℕ, Continuous (fun φ ↦ cumWeight (p φ) k)
  | 0 => continuous_const
  | k + 1 => by
    simp only [cumWeight]
    refine (continuous_cumWeight p hp k).add ?_
    split_ifs with hk
    · exact hp ⟨k, hk⟩
    · exact continuous_const

private noncomputable def stepLen (a b : ℝ) (N : ℕ) : ℝ := (b - a) / (N : ℝ)

private noncomputable def gridPt (a b : ℝ) (N k : ℕ) : ℝ := a + (k : ℝ) * stepLen a b N

private noncomputable def subIvl {m : ℕ} (a b : ℝ) (N : ℕ) (p : Fin m → ℝ)
    (k : Fin N) (i : Fin m) : Set ℝ :=
  Set.Ico (gridPt a b N k + cumWeight p i * stepLen a b N)
    (gridPt a b N k + cumWeight p (i + 1) * stepLen a b N)

private noncomputable def subdivPart {m : ℕ} (a b : ℝ) (N : ℕ) (p : Fin m → ℝ)
    (i : Fin m) : Set ℝ :=
  ⋃ k : Fin N, subIvl a b N p k i

private lemma measurableSet_subdivPart {m : ℕ} (a b : ℝ) (N : ℕ) (p : Fin m → ℝ) (i : Fin m) :
    MeasurableSet (subdivPart a b N p i) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

private lemma gridPt_succ (a b : ℝ) (N k : ℕ) :
    gridPt a b N (k + 1) = gridPt a b N k + stepLen a b N := by
  simp only [gridPt, Nat.cast_add, Nat.cast_one]
  ring

private lemma gridPt_self (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    gridPt a b N N = b := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [gridPt, stepLen]
  field_simp
  ring

private lemma subIvl_subset_gridIco {m : ℕ} {a b : ℝ} (hab : a ≤ b) {N : ℕ} (_hN : 0 < N)
    {p : Fin m → ℝ} (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) (k : Fin N) (i : Fin m) :
    subIvl a b N p k i ⊆ Set.Ico (gridPt a b N k) (gridPt a b N (k + 1)) := by
  intro x hx
  have hlen : 0 ≤ stepLen a b N := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  refine ⟨?_, ?_⟩
  · exact (le_add_of_nonneg_right (mul_nonneg (cumWeight_nonneg hp₀ i) hlen)).trans hx.1
  · refine hx.2.trans_le ?_
    rw [gridPt_succ]
    gcongr
    exact mul_le_of_le_one_left hlen (cumWeight_le_one hp₀ hp₁ (i + 1))

private lemma subIvl_subset_Ico {m : ℕ} {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    {p : Fin m → ℝ} (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) (k : Fin N) (i : Fin m) :
    subIvl a b N p k i ⊆ Set.Ico a b := by
  refine (subIvl_subset_gridIco hab hN hp₀ hp₁ k i).trans ?_
  have hlen : 0 ≤ stepLen a b N := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  refine Set.Ico_subset_Ico ?_ ?_
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hlen)
  · nth_rw 2 [← gridPt_self a b hN]
    rw [gridPt, gridPt]
    gcongr
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt k.isLt)

private lemma subdivPart_subset_Ico {m : ℕ} {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    {p : Fin m → ℝ} (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) (i : Fin m) :
    subdivPart a b N p i ⊆ Set.Ico a b :=
  iUnion_subset fun k ↦ subIvl_subset_Ico hab hN hp₀ hp₁ k i

private lemma pairwise_disjoint_subdivPart {m : ℕ} {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    {p : Fin m → ℝ} (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) :
    Pairwise (Disjoint on subdivPart a b N p) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨k, hxk⟩ := mem_iUnion.mp hxi
  obtain ⟨l, hxl⟩ := mem_iUnion.mp hxj
  have hlen : 0 ≤ stepLen a b N := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  rcases lt_trichotomy k.val l.val with hkl | hkl | hkl
  · have h1 := (subIvl_subset_gridIco hab hN hp₀ hp₁ k i hxk).2
    have h2 := (subIvl_subset_gridIco hab hN hp₀ hp₁ l j hxl).1
    have hgrid : gridPt a b N (k + 1) ≤ gridPt a b N l := by
      rw [gridPt, gridPt]
      gcongr
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt hkl)
    linarith
  · have hkeq : k = l := Fin.ext hkl
    subst hkeq
    rcases lt_or_gt_of_ne hij with hilt | hjlt
    · have hle : cumWeight p (i.val + 1) ≤ cumWeight p j.val := cumWeight_mono hp₀ hilt
      have hmul : cumWeight p (i.val + 1) * stepLen a b N ≤ cumWeight p j.val * stepLen a b N :=
        mul_le_mul_of_nonneg_right hle hlen
      linarith [hxk.2, hxl.1]
    · have hle : cumWeight p (j.val + 1) ≤ cumWeight p i.val := cumWeight_mono hp₀ hjlt
      have hmul : cumWeight p (j.val + 1) * stepLen a b N ≤ cumWeight p i.val * stepLen a b N :=
        mul_le_mul_of_nonneg_right hle hlen
      linarith [hxl.2, hxk.1]
  · have h1 := (subIvl_subset_gridIco hab hN hp₀ hp₁ l j hxl).2
    have h2 := (subIvl_subset_gridIco hab hN hp₀ hp₁ k i hxk).1
    have hgrid : gridPt a b N (l + 1) ≤ gridPt a b N k := by
      rw [gridPt, gridPt]
      gcongr
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt hkl)
    linarith

private lemma iUnion_subdivPart {m : ℕ} {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {p : Fin m → ℝ} (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) :
    ⋃ i : Fin m, subdivPart a b N p i = Set.Ico a b := by
  refine Subset.antisymm (iUnion_subset fun i ↦ subdivPart_subset_Ico hab.le hN hp₀ hp₁ i)
    fun x hx ↦ ?_
  have hlen : 0 < stepLen a b N := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  set q : ℝ := (x - a) / stepLen a b N
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.1) hlen.le
  have hqN : q < (N : ℝ) := by
    rw [div_lt_iff₀ hlen]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hmul : (N : ℝ) * stepLen a b N = b - a := mul_div_cancel₀ (b - a) hN0
    linarith [hx.2]
  let kNat := Nat.floor q
  have hkNat : kNat < N := Nat.floor_lt hq0 |>.mpr hqN
  let k : Fin N := ⟨kNat, hkNat⟩
  have hxk_lo : gridPt a b N k ≤ x := by
    have hfl : (kNat : ℝ) ≤ q := Nat.floor_le hq0
    have hmul : (kNat : ℝ) * stepLen a b N ≤ x - a := (le_div_iff₀ hlen).mp hfl
    rw [gridPt]
    linarith
  have hxk_hi : x < gridPt a b N k + stepLen a b N := by
    have hfl : q < (kNat : ℝ) + 1 := Nat.lt_floor_add_one q
    have hmul : x - a < ((kNat : ℝ) + 1) * stepLen a b N := (div_lt_iff₀ hlen).mp hfl
    have hmul' : x < a + ((kNat : ℝ) + 1) * stepLen a b N := by linarith
    simpa [gridPt, k, add_mul, add_assoc] using hmul'
  set r : ℝ := (x - gridPt a b N k) / stepLen a b N
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hxk_lo) hlen.le
  have hr1 : r < 1 := by
    rw [div_lt_one hlen]
    linarith
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    simp at hp₁
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ r < cumWeight p (i.val + 1))
  have hS_ne : S.Nonempty := by
    refine ⟨⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    simpa [hsub, cumWeight_self, hp₁] using hr1
  let i₀ := S.min' hS_ne
  have hi₀_hi : r < cumWeight p (i₀.val + 1) := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  have hi₀_lo : cumWeight p i₀.val ≤ r := by
    by_cases hi0 : i₀.val = 0
    · simpa [hi0, cumWeight_zero] using hr0
    · have hj_lt : i₀.val - 1 < m :=
      lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi0) zero_lt_one) i₀.isLt
      let j : Fin m := ⟨i₀.val - 1, hj_lt⟩
      have hj_lt_i₀ : j < i₀ := Nat.sub_lt (Nat.pos_of_ne_zero hi0) zero_lt_one
      have hj_not_mem : j ∉ S := fun hmem ↦ absurd (S.min'_le j hmem) (not_le_of_gt hj_lt_i₀)
      have hj_le : cumWeight p (j.val + 1) ≤ r := by
        by_contra hlt
        exact hj_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
      rwa [show j.val + 1 = i₀.val from Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] at hj_le
  refine mem_iUnion.mpr ⟨i₀, mem_iUnion.mpr ⟨k, ?_⟩⟩
  refine ⟨?_, ?_⟩
  · have hmul : cumWeight p i₀.val * stepLen a b N ≤ x - gridPt a b N k :=
      (le_div_iff₀ hlen).mp hi₀_lo
    linarith
  · have hmul : x - gridPt a b N k < cumWeight p (i₀.val + 1) * stepLen a b N :=
      (div_lt_iff₀ hlen).mp hi₀_hi
    linarith

private lemma ae_mem_iUnion_subdivPart {m : ℕ} {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {p : Fin m → ℝ} (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), s ∈ ⋃ i : Fin m, subdivPart a b N p i := by
  rw [iUnion_subdivPart hab hN hp₀ hp₁, ae_restrict_iff' measurableSet_Icc]
  have hae : ∀ᵐ s : ℝ ∂volume, s ≠ b := ae_iff.mpr (by simp)
  filter_upwards [hae] with s hsb hsIcc
  exact ⟨hsIcc.1, lt_of_le_of_ne hsIcc.2 hsb⟩

private lemma subdivPart_eq_empty_of_zero {m : ℕ} (a b : ℝ) (N : ℕ) {p : Fin m → ℝ}
    {i : Fin m} (hpi : p i = 0) :
    subdivPart a b N p i = ∅ := by
  simp only [subdivPart, subIvl, cumWeight_succ_fin, hpi, add_zero, Set.Ico_self, iUnion_empty]

private lemma volume_Ico_symmDiff_le {u₁ v₁ u₂ v₂ : ℝ} (_h₁ : u₁ ≤ v₁) (_h₂ : u₂ ≤ v₂) :
    volume (symmDiff (Set.Ico u₁ v₁) (Set.Ico u₂ v₂)) ≤
      ENNReal.ofReal |u₁ - u₂| + ENNReal.ofReal |v₁ - v₂| := by
  have hsub : symmDiff (Set.Ico u₁ v₁) (Set.Ico u₂ v₂) ⊆
      Set.Ico (min u₁ u₂) (max u₁ u₂) ∪ Set.Ico (min v₁ v₂) (max v₁ v₂) := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_Ico, Set.mem_union, min_le_iff, lt_max_iff] at hx ⊢
    rcases hx with ⟨⟨hu1, hv1⟩, hnot⟩ | ⟨⟨hu2, hv2⟩, hnot⟩
    · by_cases hu : x < u₂
      · exact Or.inl ⟨Or.inl hu1, Or.inr hu⟩
      · have hu2x : u₂ ≤ x := not_lt.mp hu
        have hv2x : v₂ ≤ x := by
          by_contra hvlt
          exact hnot ⟨hu2x, not_le.mp hvlt⟩
        exact Or.inr ⟨Or.inr hv2x, Or.inl hv1⟩
    · by_cases hu : x < u₁
      · exact Or.inl ⟨Or.inr hu2, Or.inl hu⟩
      · have hu1x : u₁ ≤ x := not_lt.mp hu
        have hv1x : v₁ ≤ x := by
          by_contra hvlt
          exact hnot ⟨hu1x, not_le.mp hvlt⟩
        exact Or.inr ⟨Or.inl hv1x, Or.inr hv2⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Ico, Real.volume_Ico, max_sub_min_eq_abs, max_sub_min_eq_abs,
    abs_sub_comm u₂ u₁, abs_sub_comm v₂ v₁]

private lemma tendsto_measure_subdivPart_symmDiff {C : Type*} [TopologicalSpace C]
    {a b : ℝ} (hab : a ≤ b) (N : ℕ) {m : ℕ} (p : C → Fin m → ℝ)
    (hp_cont : ∀ i, Continuous (fun φ ↦ p φ i))
    (hp₀ : ∀ φ i, 0 ≤ p φ i) (i : Fin m) (φ₀ : C) :
    Tendsto (fun φ ↦ (volume.restrict (Set.Icc a b))
      (symmDiff (subdivPart a b N (p φ) i) (subdivPart a b N (p φ₀) i))) (𝓝 φ₀) (𝓝 0) := by
  have hle_vol : ∀ φ : C, (volume.restrict (Set.Icc a b))
      (symmDiff (subdivPart a b N (p φ) i) (subdivPart a b N (p φ₀) i)) ≤
      ∑ _k : Fin N, (ENNReal.ofReal (|cumWeight (p φ) i - cumWeight (p φ₀) i| * stepLen a b N) +
        ENNReal.ofReal (|cumWeight (p φ) (i + 1) - cumWeight (p φ₀) (i + 1)| * stepLen a b N)) := by
    intro φ
    refine (Measure.restrict_le_self (μ := volume) (s := Set.Icc a b) _).trans ?_
    have hsub : symmDiff (subdivPart a b N (p φ) i) (subdivPart a b N (p φ₀) i) ⊆
        ⋃ k : Fin N, symmDiff (subIvl a b N (p φ) k i) (subIvl a b N (p φ₀) k i) := by
      intro x hx
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hx1
        exact mem_iUnion.mpr ⟨k, Or.inl ⟨hk, fun h ↦ hx2 (mem_iUnion.mpr ⟨k, h⟩)⟩⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hx1
        exact mem_iUnion.mpr ⟨k, Or.inr ⟨hk, fun h ↦ hx2 (mem_iUnion.mpr ⟨k, h⟩)⟩⟩
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le volume _).trans ?_)
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hlen : 0 ≤ stepLen a b N := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
    have h1 : gridPt a b N k + cumWeight (p φ) i * stepLen a b N ≤
        gridPt a b N k + cumWeight (p φ) (i + 1) * stepLen a b N := by
      gcongr
      exact cumWeight_mono (hp₀ φ) (Nat.le_succ _)
    have h2 : gridPt a b N k + cumWeight (p φ₀) i * stepLen a b N ≤
        gridPt a b N k + cumWeight (p φ₀) (i + 1) * stepLen a b N := by
      gcongr
      exact cumWeight_mono (hp₀ φ₀) (Nat.le_succ _)
    refine (volume_Ico_symmDiff_le h1 h2).trans_eq ?_
    have ha1 : |(gridPt a b N k + cumWeight (p φ) i * stepLen a b N) -
        (gridPt a b N k + cumWeight (p φ₀) i * stepLen a b N)| =
        |cumWeight (p φ) i - cumWeight (p φ₀) i| * stepLen a b N := by
      rw [show (gridPt a b N k + cumWeight (p φ) i * stepLen a b N) -
        (gridPt a b N k + cumWeight (p φ₀) i * stepLen a b N) =
        (cumWeight (p φ) i - cumWeight (p φ₀) i) * stepLen a b N by ring,
        abs_mul, abs_of_nonneg hlen]
    have ha2 : |(gridPt a b N k + cumWeight (p φ) (i + 1) * stepLen a b N) -
        (gridPt a b N k + cumWeight (p φ₀) (i + 1) * stepLen a b N)| =
        |cumWeight (p φ) (i + 1) - cumWeight (p φ₀) (i + 1)| * stepLen a b N := by
      rw [show (gridPt a b N k + cumWeight (p φ) (i + 1) * stepLen a b N) -
        (gridPt a b N k + cumWeight (p φ₀) (i + 1) * stepLen a b N) =
        (cumWeight (p φ) (i + 1) - cumWeight (p φ₀) (i + 1)) * stepLen a b N by ring,
        abs_mul, abs_of_nonneg hlen]
    rw [ha1, ha2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ bot_le) hle_vol
  have ht1 : Tendsto (fun φ ↦ ENNReal.ofReal
      (|cumWeight (p φ) i - cumWeight (p φ₀) i| * stepLen a b N)) (𝓝 φ₀) (𝓝 0) := by
    have hc1 : Continuous (fun φ ↦ ‖cumWeight (p φ) i - cumWeight (p φ₀) i‖ * stepLen a b N) :=
      ((continuous_cumWeight p hp_cont i).sub continuous_const).norm.mul continuous_const
    have ht1' : Tendsto (fun φ ↦ |cumWeight (p φ) i - cumWeight (p φ₀) i| * stepLen a b N)
        (𝓝 φ₀) (𝓝 0) := by
      simpa [Real.norm_eq_abs] using hc1.tendsto φ₀
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp ht1'
  have ht2 : Tendsto (fun φ ↦ ENNReal.ofReal
      (|cumWeight (p φ) (i + 1) - cumWeight (p φ₀) (i + 1)| * stepLen a b N)) (𝓝 φ₀) (𝓝 0) := by
    have hc2 : Continuous
        (fun φ ↦ ‖cumWeight (p φ) (i + 1) - cumWeight (p φ₀) (i + 1)‖ * stepLen a b N) :=
      ((continuous_cumWeight p hp_cont (i + 1)).sub continuous_const).norm.mul continuous_const
    have ht2' : Tendsto
        (fun φ ↦ |cumWeight (p φ) (i + 1) - cumWeight (p φ₀) (i + 1)| * stepLen a b N)
        (𝓝 φ₀) (𝓝 0) := by
      simpa [Real.norm_eq_abs] using hc2.tendsto φ₀
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp ht2'
  have hsum_tend : ∀ s : Finset (Fin N), Tendsto
      (fun φ ↦ ∑ _k ∈ s,
        (ENNReal.ofReal (|cumWeight (p φ) i - cumWeight (p φ₀) i| * stepLen a b N) +
         ENNReal.ofReal (|cumWeight (p φ) (i + 1) - cumWeight (p φ₀) (i + 1)| * stepLen a b N)))
      (𝓝 φ₀) (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      simpa using (ht1.add ht2).add ih
  exact hsum_tend Finset.univ

private lemma exists_subdivPart_integral_le {a b : ℝ} (hab : a < b) {m : ℕ}
    (f : Fin m → ℝ → ℝ) (hf : ∀ i, IntegrableOn (f i) (Set.Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ p : Fin m → ℝ,
      (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ∑ i : Fin m, |(∫ s in subdivPart a b N p i, f i s) -
        p i * ∫ s in Set.Icc a b, f i s| ≤ ε := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by simpa using hε.le⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  set η₁ : ℝ := ε / (4 * (m : ℝ))
  have hη₁ : 0 < η₁ := div_pos hε (mul_pos (by norm_num) (Nat.cast_pos.mpr hm_pos))
  have hg_ex : ∀ i : Fin m, ∃ g : ℝ →ᵇ ℝ, (∫ s, ‖f i s - g s‖ ∂μ) ≤ η₁ :=
    fun i ↦
      let ⟨g, hg, _⟩ := (hf i).integrable.exists_boundedContinuous_integral_sub_le hη₁
      ⟨g, hg⟩
  choose g hg_bound using hg_ex
  set η₂ : ℝ := ε / (4 * (b - a))
  have hη₂ : 0 < η₂ := div_pos hε (mul_pos (by norm_num) (sub_pos.mpr hab))
  have huc : ∀ i : Fin m, ∃ δ > 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      dist x y < δ → dist (g i x) (g i y) < η₂ := fun i ↦
    Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (g i).continuous.continuousOn) η₂ hη₂
  choose δ hδ_pos hδ_uc using huc
  let δ₀ : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (div_pos hδ₀_pos (sub_pos.mpr hab))
  refine ⟨k₀ + 1, Nat.succ_pos k₀, fun N hN p hp₀ hp₁ ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos k₀) hN
  have hlen_pos : 0 < stepLen a b N := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN_pos)
  have hlen_lt : stepLen a b N < δ₀ := by
    have h1 : (1 : ℝ) / (N : ℝ) ≤ 1 / ((k₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN)
    have h2 : (1 : ℝ) / (N : ℝ) < δ₀ / (b - a) := h1.trans_lt hk₀
    rw [lt_div_iff₀ (sub_pos.mpr hab)] at h2
    rw [stepLen, div_eq_inv_mul]
    simpa only [one_div] using h2
  have hg_int : ∀ i : Fin m, IntegrableOn (g i) (Set.Icc a b) := fun i ↦
    (g i).continuous.continuousOn.integrableOn_Icc
  have h_term : ∀ i : Fin m,
      dist (∫ s in subdivPart a b N p i, f i s) (p i * ∫ s in Set.Icc a b, f i s) ≤
        2 * η₁ + (ε / 2) * p i := by
    intro i
    have hsub_Icc : subdivPart a b N p i ⊆ Set.Icc a b :=
      (subdivPart_subset_Ico hab.le hN_pos hp₀ hp₁ i).trans Set.Ico_subset_Icc_self
    have h_diff1 : dist (∫ s in subdivPart a b N p i, f i s)
        (∫ s in subdivPart a b N p i, g i s) ≤ η₁ := by
      rw [Real.dist_eq, ← Real.norm_eq_abs]
      have hsub_eq : (∫ s in subdivPart a b N p i, (f i s - g i s)) =
          (∫ s in subdivPart a b N p i, f i s) -
            ∫ s in subdivPart a b N p i, g i s :=
        integral_sub ((hf i).mono_set hsub_Icc) ((hg_int i).mono_set hsub_Icc)
      have hnorm_eq : ‖(∫ s in subdivPart a b N p i, f i s) -
          ∫ s in subdivPart a b N p i, g i s‖ =
          ‖∫ s in subdivPart a b N p i, (f i s - g i s)‖ := by
        congr 1
        exact hsub_eq.symm
      rw [hnorm_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_set ((hf i).sub (hg_int i)).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub_Icc.eventuallySubset).trans ?_
      exact hg_bound i
    have hpi_le : p i ≤ 1 := by
      simpa [hp₁] using Finset.single_le_sum (f := p) (fun j _ ↦ hp₀ j) (Finset.mem_univ i)
    have h_diff2 : dist (p i * ∫ s in Set.Icc a b, f i s)
        (p i * ∫ s in Set.Icc a b, g i s) ≤ η₁ := by
      rw [Real.dist_eq, ← Real.norm_eq_abs]
      have hsub_eq : (∫ s in Set.Icc a b, (p i * f i s - p i * g i s)) =
          (p i * ∫ s in Set.Icc a b, f i s) -
            p i * ∫ s in Set.Icc a b, g i s := by
        rw [integral_sub ((hf i).const_mul _) ((hg_int i).const_mul _),
          integral_const_mul (p i) (f i), integral_const_mul (p i) (g i)]
      have hnorm_eq : ‖(p i * ∫ s in Set.Icc a b, f i s) -
          p i * ∫ s in Set.Icc a b, g i s‖ =
          ‖∫ s in Set.Icc a b, (p i * f i s - p i * g i s)‖ := by
        congr 1
        exact hsub_eq.symm
      rw [hnorm_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle_norm : ∫ s in Set.Icc a b, ‖p i * f i s - p i * g i s‖ ≤
          ∫ s in Set.Icc a b, ‖f i s - g i s‖ := by
        refine setIntegral_mono_on ((hf i).const_mul _ |>.sub ((hg_int i).const_mul _)).norm
          ((hf i).sub (hg_int i)).norm measurableSet_Icc fun s _ ↦ ?_
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hp₀ i)]
        exact mul_le_of_le_one_left (norm_nonneg _) hpi_le
      exact hle_norm.trans (hg_bound i)
    have h_cont_diff : dist (∫ s in subdivPart a b N p i, g i s)
        (p i * ∫ s in Set.Icc a b, g i s) ≤ (ε / 2) * p i := by
      have hdisj_sub : Pairwise (Disjoint on fun k : Fin N ↦ subIvl a b N p k i) := by
        intro k l hkl
        have hksub := subIvl_subset_gridIco hab.le hN_pos hp₀ hp₁ k i
        have hlsub := subIvl_subset_gridIco hab.le hN_pos hp₀ hp₁ l i
        refine Disjoint.mono hksub hlsub ?_
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hlt
        · rw [Set.disjoint_left]
          intro x hx1 hx2
          have hgrid : gridPt a b N (k + 1) ≤ gridPt a b N l := by
            rw [gridPt, gridPt]
            gcongr
            exact Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
          linarith [hx1.2, hx2.1]
        · rw [Set.disjoint_left]
          intro x hx1 hx2
          have hgrid : gridPt a b N (l + 1) ≤ gridPt a b N k := by
            rw [gridPt, gridPt]
            gcongr
            exact Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
          linarith [hx1.1, hx2.2]
      have hint_sub : ∫ s in subdivPart a b N p i, g i s =
          ∑ k : Fin N, ∫ s in subIvl a b N p k i, g i s :=
        integral_iUnion_fintype (fun _ ↦ measurableSet_Ico) hdisj_sub
          fun k ↦ (hg_int i).mono_set ((subIvl_subset_Ico hab.le hN_pos hp₀ hp₁ k i).trans
            Set.Ico_subset_Icc_self)
      let gridIco : Fin N → Set ℝ := fun k ↦ Set.Ico (gridPt a b N k) (gridPt a b N (k + 1))
      have hgrid_sub : ∀ k : Fin N, gridIco k ⊆ Set.Icc a b := by
        intro k x hx
        refine ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hlen_pos.le)).trans hx.1,
          hx.2.le.trans ?_⟩
        nth_rw 2 [← gridPt_self a b hN_pos]
        rw [gridPt, gridPt]
        gcongr
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt k.isLt)
      have hdisj_grid : Pairwise (Disjoint on gridIco) := by
        intro k l hkl
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hlt
        · rw [Function.onFun, Set.disjoint_left]
          intro x hx1 hx2
          have hgrid : gridPt a b N (k + 1) ≤ gridPt a b N l := by
            rw [gridPt, gridPt]
            gcongr
            exact Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
          linarith [hx1.2, hx2.1]
        · rw [Function.onFun, Set.disjoint_left]
          intro x hx1 hx2
          have hgrid : gridPt a b N (l + 1) ≤ gridPt a b N k := by
            rw [gridPt, gridPt]
            gcongr
            exact Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
          linarith [hx1.1, hx2.2]
      have hiUnion_grid : ⋃ k : Fin N, gridIco k = Set.Ico a b := by
        refine Subset.antisymm (iUnion_subset fun k ↦ ?_) fun x hx ↦ ?_
        · intro x hx
          refine ⟨(hgrid_sub k hx).1, hx.2.trans_le ?_⟩
          nth_rw 2 [← gridPt_self a b hN_pos]
          rw [gridPt, gridPt]
          gcongr
          exact Nat.cast_le.mpr (Nat.succ_le_of_lt k.isLt)
        · set q := (x - a) / stepLen a b N
          have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.1) hlen_pos.le
          have hqN : q < (N : ℝ) := by
            rw [div_lt_iff₀ hlen_pos]
            have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
            have hmul : (N : ℝ) * stepLen a b N = b - a := mul_div_cancel₀ (b - a) hN0
            linarith [hx.2]
          let k : Fin N := ⟨Nat.floor q, (Nat.floor_lt hq0).mpr hqN⟩
          refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
          · have hfl : (k.val : ℝ) ≤ q := Nat.floor_le hq0
            have hmul : (k.val : ℝ) * stepLen a b N ≤ x - a := (le_div_iff₀ hlen_pos).mp hfl
            rw [gridPt]
            linarith
          · have hfl : q < (k.val : ℝ) + 1 := Nat.lt_floor_add_one q
            have hmul : x - a < ((k.val : ℝ) + 1) * stepLen a b N := (div_lt_iff₀ hlen_pos).mp hfl
            simpa [gridPt, k, Nat.cast_add, Nat.cast_one, add_mul, add_assoc] using
              show x < a + ((k.val : ℝ) + 1) * stepLen a b N by linarith
      have hint_Icc : ∫ s in Set.Icc a b, g i s = ∑ k : Fin N, ∫ s in gridIco k, g i s := by
        rw [integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc, ← hiUnion_grid]
        exact integral_iUnion_fintype (fun _ ↦ measurableSet_Ico) hdisj_grid
          fun k ↦ (hg_int i).mono_set (hgrid_sub k)
      have h_eq : (∫ s in subdivPart a b N p i, g i s) - p i * ∫ s in Set.Icc a b, g i s =
          ∑ k : Fin N, ((∫ s in subIvl a b N p k i, g i s) -
            p i * ∫ s in gridIco k, g i s) := by
        rw [hint_sub, hint_Icc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Real.dist_eq, h_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hk_bound : ∀ k : Fin N,
          |(∫ s in subIvl a b N p k i, g i s) - p i * ∫ s in gridIco k, g i s| ≤
            2 * η₂ * p i * stepLen a b N := by
        intro k
        set c_k := g i (gridPt a b N k)
        have htk_mem : gridPt a b N k ∈ Set.Icc a b := by
          refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hlen_pos.le), ?_⟩
          nth_rw 2 [← gridPt_self a b hN_pos]
          rw [gridPt, gridPt]
          gcongr
          exact Nat.cast_le.mpr k.isLt.le
        have hosc : ∀ s ∈ gridIco k, |g i s - c_k| ≤ η₂ := by
          intro s hs
          have hdist : dist s (gridPt a b N k) < δ i := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            have h1 : s - gridPt a b N k < stepLen a b N := by
              have hs2 := hs.2
              rw [gridPt_succ] at hs2
              linarith
            exact h1.trans (hlen_lt.trans_le (Finset.inf'_le δ (Finset.mem_univ i)))
          exact (hδ_uc i s (hgrid_sub k hs) (gridPt a b N k) htk_mem hdist).le
        have h_sub_le : cumWeight p i.val * stepLen a b N ≤
          cumWeight p (i.val + 1) * stepLen a b N :=
          mul_le_mul_of_nonneg_right (cumWeight_mono hp₀ (Nat.le_succ _)) hlen_pos.le
        have h_sub_vol : (volume (subIvl a b N p k i)).toReal = p i * stepLen a b N := by
          rw [subIvl, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
          rw [cumWeight_succ_fin]
          ring
        have h_grid_vol : (volume (gridIco k)).toReal = stepLen a b N := by
          dsimp only [gridIco]
          rw [Real.volume_Ico, ENNReal.toReal_ofReal (by rw [gridPt_succ]; linarith)]
          rw [gridPt_succ]
          ring
        have h1 : |∫ s in subIvl a b N p k i, (g i s - c_k)| ≤ η₂ * (p i * stepLen a b N) := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hle_const : ∫ s in subIvl a b N p k i, ‖g i s - c_k‖ ≤
              ∫ _ in subIvl a b N p k i, η₂ := by
            refine setIntegral_mono_on ?_
              (continuousOn_const.integrableOn_Icc.mono_set
                ((subIvl_subset_Ico hab.le hN_pos hp₀ hp₁ k i).trans Set.Ico_subset_Icc_self))
              measurableSet_Ico fun s hs ↦ ?_
            · exact ((hg_int i).mono_set ((subIvl_subset_Ico hab.le hN_pos hp₀ hp₁ k i).trans
                Set.Ico_subset_Icc_self)).sub
                (continuousOn_const.integrableOn_Icc.mono_set
                  ((subIvl_subset_Ico hab.le hN_pos hp₀ hp₁ k i).trans
                    Set.Ico_subset_Icc_self)) |>.norm
            · exact hosc s (subIvl_subset_gridIco hab.le hN_pos hp₀ hp₁ k i hs)
          refine hle_const.trans_eq ?_
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, h_sub_vol, mul_comm]
        have h2 : |∫ s in gridIco k, (g i s - c_k)| ≤ η₂ * stepLen a b N := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hle_const : ∫ s in gridIco k, ‖g i s - c_k‖ ≤ ∫ _ in gridIco k, η₂ := by
            refine setIntegral_mono_on ?_
              (continuousOn_const.integrableOn_Icc.mono_set (hgrid_sub k))
              measurableSet_Ico fun s hs ↦ hosc s hs
            · exact ((hg_int i).mono_set (hgrid_sub k)).sub
                (continuousOn_const.integrableOn_Icc.mono_set (hgrid_sub k)) |>.norm
          refine hle_const.trans_eq ?_
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, h_grid_vol, mul_comm]
        have heq_const : (∫ _ in subIvl a b N p k i, c_k) =
            p i * ∫ _ in gridIco k, c_k := by
          rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
            Measure.real_def, Measure.real_def, h_sub_vol, h_grid_vol]
          ring
        have hsplit_eq : (∫ s in subIvl a b N p k i, g i s) - p i * ∫ s in gridIco k, g i s =
            (∫ s in subIvl a b N p k i, (g i s - c_k)) -
              p i * (∫ s in gridIco k, (g i s - c_k)) := by
          rw [integral_sub ((hg_int i).mono_set ((subIvl_subset_Ico hab.le hN_pos hp₀ hp₁ k i).trans
                Set.Ico_subset_Icc_self))
              (continuousOn_const.integrableOn_Icc.mono_set
                ((subIvl_subset_Ico hab.le hN_pos hp₀ hp₁ k i).trans Set.Ico_subset_Icc_self)),
            integral_sub ((hg_int i).mono_set (hgrid_sub k))
              (continuousOn_const.integrableOn_Icc.mono_set (hgrid_sub k)),
            mul_sub, heq_const]
          ring
        rw [hsplit_eq]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (hp₀ i)]
        have h2' : p i * |∫ s in gridIco k, (g i s - c_k)| ≤ η₂ * (p i * stepLen a b N) := by
          calc
            p i * |∫ s in gridIco k, (g i s - c_k)| ≤ p i * (η₂ * stepLen a b N) :=
              mul_le_mul_of_nonneg_left h2 (hp₀ i)
            _ = η₂ * (p i * stepLen a b N) := by ring
        linarith
      refine (Finset.sum_le_sum fun k _ ↦ hk_bound k).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      simp only [stepLen, η₂]
      field_simp
      ring
    calc
      dist (∫ s in subdivPart a b N p i, f i s) (p i * ∫ s in Set.Icc a b, f i s) ≤
          dist (∫ s in subdivPart a b N p i, f i s) (∫ s in subdivPart a b N p i, g i s) +
            dist (∫ s in subdivPart a b N p i, g i s) (p i * ∫ s in Set.Icc a b, f i s) :=
        dist_triangle _ _ _
      _ ≤ η₁ + (dist (∫ s in subdivPart a b N p i, g i s) (p i * ∫ s in Set.Icc a b, g i s) +
            dist (p i * ∫ s in Set.Icc a b, g i s) (p i * ∫ s in Set.Icc a b, f i s)) :=
        add_le_add h_diff1 (dist_triangle _ _ _)
      _ ≤ η₁ + ((ε / 2) * p i + η₁) := by
        gcongr
        rwa [dist_comm]
      _ = 2 * η₁ + (ε / 2) * p i := by ring
  have h_term_abs : ∀ i : Fin m,
      |(∫ s in subdivPart a b N p i, f i s) - p i * ∫ s in Set.Icc a b, f i s| ≤
        2 * η₁ + (ε / 2) * p i := by
    intro i
    have h := h_term i
    rw [Real.dist_eq] at h
    exact h
  refine (Finset.sum_le_sum fun i _ ↦ h_term_abs i).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, hp₁, mul_one]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  simp only [η₁]
  field_simp
  ring

private lemma setIntegral_norm_sub_le_of_dist {F : Type*} [NormedAddCommGroup F]
    {μ : Measure ℝ} {E : Set ℝ} (hE : MeasurableSet E)
    (u v w : Lp F 1 μ) :
    ∫ s in E, ‖u s - w s‖ ∂μ ≤
      (∫ s in E, ‖u s - v s‖ ∂μ) + dist v w := by
  have hint1 : IntegrableOn (fun s ↦ ‖u s - v s‖) E μ :=
    ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).norm.integrableOn
  have hint2 : Integrable (fun s ↦ ‖v s - w s‖) μ :=
    ((L1.integrable_coeFn v).sub (L1.integrable_coeFn w)).norm
  have htri : ∫ s in E, ‖u s - w s‖ ∂μ ≤
      (∫ s in E, ‖u s - v s‖ ∂μ) + ∫ s in E, ‖v s - w s‖ ∂μ := by
    rw [← integral_add hint1 hint2.integrableOn]
    refine setIntegral_mono_on ?_ (hint1.add hint2.integrableOn) hE fun s _ ↦
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    exact ((L1.integrable_coeFn u).sub (L1.integrable_coeFn w)).norm.integrableOn
  have hsub : ∫ s in E, ‖v s - w s‖ ∂μ ≤ ∫ s, ‖v s - w s‖ ∂μ :=
    setIntegral_le_integral hint2 (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hdist_eq : ∫ s, ‖v s - w s‖ ∂μ = dist v w := by
    rw [dist_eq_norm, L1.norm_def,
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    have hae_norm : (fun s ↦ ‖v s - w s‖) =ᵐ[μ] fun s ↦ ‖(v - w : Lp F 1 μ) s‖ :=
      (Lp.coeFn_sub v w).mono fun s hs ↦ by
        have hs' : (v - w : Lp F 1 μ) s = v s - w s := hs
        dsimp only
        rw [hs']
    exact integral_congr_ae hae_norm
  linarith

private lemma integral_subdivPart_norm_sub_le {F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} (hab : a ≤ b) {m N : ℕ} (hN : 0 < N)
    (q : Fin m → ℝ) (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∑ i, q i = 1)
    (u v : Fin m → Lp F 1 (volume.restrict (Set.Icc a b))) {η : ℝ}
    (hN_bound : ∑ i : Fin m, |(∫ s in subdivPart a b N q i, ‖u i s - v i s‖) -
      q i * ∫ s in Set.Icc a b, ‖u i s - v i s‖| ≤ η) :
    ∑ i : Fin m, ∫ s in subdivPart a b N q i, ‖u i s - v i s‖
      ∂(volume.restrict (Set.Icc a b)) ≤
      (∑ i : Fin m, q i * dist (u i) (v i)) + η := by
  have habs_le : ∀ x y : ℝ, x ≤ y + |x - y| := fun x y ↦ by linarith [le_abs_self (x - y)]
  have hle : ∀ i : Fin m,
      ∫ s in subdivPart a b N q i, ‖u i s - v i s‖
        ∂(volume.restrict (Set.Icc a b)) ≤
        q i * dist (u i) (v i) +
        |(∫ s in subdivPart a b N q i, ‖u i s - v i s‖) -
          q i * ∫ s in Set.Icc a b, ‖u i s - v i s‖| := by
    intro i
    have hsub_eq : ∫ s in subdivPart a b N q i, ‖u i s - v i s‖
        ∂(volume.restrict (Set.Icc a b)) =
        ∫ s in subdivPart a b N q i, ‖u i s - v i s‖ := by
      rw [Measure.restrict_restrict (measurableSet_subdivPart a b N q i),
        inter_eq_left.mpr ((subdivPart_subset_Ico hab hN hq₀ hq₁ i).trans
          Set.Ico_subset_Icc_self)]
    have hdist_eq : dist (u i) (v i) = ∫ s in Set.Icc a b, ‖u i s - v i s‖ := by
      rw [dist_eq_norm, L1.norm_def,
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      have hae_norm : (fun s ↦ ‖(u i - v i : Lp F 1 (volume.restrict (Set.Icc a b))) s‖) =ᵐ[
          volume.restrict (Set.Icc a b)] fun s ↦ ‖u i s - v i s‖ :=
        (Lp.coeFn_sub (u i) (v i)).mono fun s hs ↦ by
          have hs' : (u i - v i : Lp F 1 (volume.restrict (Set.Icc a b))) s = u i s - v i s := hs
          dsimp only
          rw [hs']
      exact integral_congr_ae hae_norm
    rw [hsub_eq, hdist_eq]
    exact habs_le _ _
  refine (Finset.sum_le_sum fun i _ ↦ hle i).trans ?_
  rw [Finset.sum_add_distrib]
  gcongr

private lemma exists_continuous_approx_step {C F : Type*} [MetricSpace C] [CompactSpace C]
    [Nonempty C] [NormedAddCommGroup F]
    {a b : ℝ} (hab : a < b)
    {ℱ : C → Set (Lp F 1 (volume.restrict (Set.Icc a b)))}
    (hℱ : ∀ φ, (ℱ φ).Nonempty ∧ IsClosed (ℱ φ))
    (hℱ_decomp : ∀ φ, IsDecomposable (ℱ φ))
    (hℱ_lhc : LowerHemicontinuous ℱ)
    (g₀ : C → Lp F 1 (volume.restrict (Set.Icc a b))) (hg₀_cont : Continuous g₀)
    {δ : ℝ} (_hδ : 0 < δ) (hg₀_dist : ∀ φ, ∃ u ∈ ℱ φ, dist (g₀ φ) u < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g₁ : C → Lp F 1 (volume.restrict (Set.Icc a b)),
      Continuous g₁ ∧
      (∀ φ, ∃ u ∈ ℱ φ, dist (g₁ φ) u < ε) ∧
      (∀ φ, dist (g₁ φ) (g₀ φ) < δ + ε) := by
  classical
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  set η : ℝ := ε / 4
  have hη : 0 < η := div_pos hε (by norm_num)
  have hcover_ex : ∀ φ : C, ∃ w ∈ ℱ φ, ∃ r > 0,
      dist (g₀ φ) w < δ ∧
      (∀ ψ ∈ Metric.ball φ r, (ℱ ψ ∩ Metric.ball w η).Nonempty) ∧
      (∀ ψ ∈ Metric.ball φ r, dist (g₀ ψ) (g₀ φ) < η) := by
    intro φ
    obtain ⟨w, hwℱ, hdist_w⟩ := hg₀_dist φ
    have hnhds1 : {ψ | (ℱ ψ ∩ Metric.ball w η).Nonempty} ∈ 𝓝 φ :=
      (lowerHemicontinuousAt_iff.mp (hℱ_lhc φ)) (Metric.ball w η) Metric.isOpen_ball
        ⟨w, hwℱ, Metric.mem_ball_self hη⟩
    have hnhds2 : {ψ | dist (g₀ ψ) (g₀ φ) < η} ∈ 𝓝 φ :=
      hg₀_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g₀ φ) hη)
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem hnhds1 hnhds2)
    exact ⟨w, hwℱ, r, hr, hdist_w, fun ψ hψ ↦ (hsub hψ).1, fun ψ hψ ↦ (hsub hψ).2⟩
  choose w hwℱ r hr hdist_w hw_lhc hg₀_var using hcover_ex
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun φ : C ↦ Metric.ball φ (r φ)) (fun _ ↦ Metric.isOpen_ball)
    fun φ _ ↦ mem_iUnion.mpr ⟨φ, Metric.mem_ball_self (hr φ)⟩
  let e := T.equivFin
  let m := T.card
  have hm_pos : 0 < m := by
    by_contra hm0
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hm0)
    obtain ⟨φ₀⟩ := ‹Nonempty C›
    have := hT (mem_univ φ₀)
    simp [hT0] at this
  let φ_c : Fin m → C := fun i ↦ (e.symm i).val
  let V : Fin m → Set C := fun i ↦ Metric.ball (φ_c i) (r (φ_c i))
  have hV_open : ∀ i, IsOpen (V i) := fun _ ↦ Metric.isOpen_ball
  have hV_cov : Set.univ ⊆ ⋃ i, V i := fun φ _ ↦ by
    obtain ⟨c, hcT, hφc⟩ := mem_iUnion₂.mp (hT (mem_univ φ))
    exact mem_iUnion.mpr ⟨e ⟨c, hcT⟩, by simpa [V, φ_c] using hφc⟩
  obtain ⟨p, hp_supp, hp_sum, hp_mem, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hV_open isCompact_univ hV_cov
  let w_i : Fin m → Lp F 1 μ := fun i ↦ w (φ_c i)
  have hlocal_N : ∀ ψ : C, ∃ Nψ : ℕ, 0 < Nψ ∧
      ∃ Wψ : Set C, IsOpen Wψ ∧ ψ ∈ Wψ ∧
      ∃ hψ : Fin m → Lp F 1 μ,
        (∀ i : Fin m, ψ ∉ tsupport (p i) → ∀ φ ∈ Wψ, p i φ = 0) ∧
        (∀ i : Fin m, ψ ∈ tsupport (p i) → dist (w_i i) (hψ i) < η) ∧
        (∀ i : Fin m, ∀ φ ∈ Wψ, ∃ h' ∈ ℱ φ, dist (hψ i) h' < η / m) ∧
        (∀ φ ∈ Wψ, dist (g₀ ψ) (g₀ φ) < η / m) ∧
        (∀ N ≥ Nψ, ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
          (∑ i : Fin m, ∫ s in subdivPart a b N q i, ‖w_i i s - hψ i s‖ ∂μ ≤
            (∑ i : Fin m, q i * dist (w_i i) (hψ i)) + η) ∧
          (∑ i : Fin m, ∫ s in subdivPart a b N q i, ‖w_i i s - g₀ ψ s‖ ∂μ ≤
            (∑ i : Fin m, q i * dist (w_i i) (g₀ ψ)) + η)) := by
    intro ψ
    have hhψ_ex : ∀ i : Fin m, ∃ u ∈ ℱ ψ, ψ ∈ tsupport (p i) → dist (w_i i) u < η := by
      intro i
      by_cases hmem : ψ ∈ tsupport (p i)
      · obtain ⟨u, huℱ, hudist⟩ := hw_lhc (φ_c i) ψ (hp_supp i hmem)
        exact ⟨u, huℱ, fun _ ↦ by simpa [w_i, dist_comm] using hudist⟩
      · obtain ⟨u, huℱ⟩ := (hℱ ψ).1
        exact ⟨u, huℱ, fun h ↦ absurd h hmem⟩
    choose hψ hhψℱ hhψ_dist using hhψ_ex
    have hf₁_int : ∀ i : Fin m, IntegrableOn (fun s ↦ ‖w_i i s - hψ i s‖) (Set.Icc a b) :=
      fun i ↦ ((L1.integrable_coeFn (w_i i)).sub (L1.integrable_coeFn (hψ i))).norm
    have hf₂_int : ∀ i : Fin m, IntegrableOn (fun s ↦ ‖w_i i s - g₀ ψ s‖) (Set.Icc a b) :=
      fun i ↦ ((L1.integrable_coeFn (w_i i)).sub (L1.integrable_coeFn (g₀ ψ))).norm
    obtain ⟨N₁, hN₁_pos, hN₁⟩ := exists_subdivPart_integral_le hab _ hf₁_int hη
    obtain ⟨N₂, hN₂_pos, hN₂⟩ := exists_subdivPart_integral_le hab _ hf₂_int hη
    let Nψ := max N₁ N₂
    have hNψ_pos : 0 < Nψ := lt_of_lt_of_le hN₁_pos (le_max_left _ _)
    have hηm : 0 < η / m := div_pos hη (Nat.cast_pos.mpr hm_pos)
    have hnhds_supp : ∀ i : Fin m, (if ψ ∈ tsupport (p i) then Set.univ else (tsupport (p i))ᶜ) ∈
        𝓝 ψ := by
      intro i
      split_ifs with hmem
      · exact Filter.univ_mem
      · exact IsOpen.mem_nhds (isClosed_tsupport (p i : C → ℝ)).isOpen_compl hmem
    have hnhds_lhc : ∀ i : Fin m, {φ | (ℱ φ ∩ Metric.ball (hψ i) (η / m)).Nonempty} ∈ 𝓝 ψ :=
      fun i ↦ (lowerHemicontinuousAt_iff.mp (hℱ_lhc ψ)) (Metric.ball (hψ i) (η / m))
        Metric.isOpen_ball ⟨hψ i, hhψℱ i, Metric.mem_ball_self hηm⟩
    have hnhds_g₀ : {φ | dist (g₀ ψ) (g₀ φ) < η / m} ∈ 𝓝 ψ := by
      have hball : {φ | dist (g₀ φ) (g₀ ψ) < η / m} ∈ 𝓝 ψ :=
        hg₀_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g₀ ψ) hηm)
      simpa only [dist_comm] using hball
    let U_all : Set C :=
      (⋂ i : Fin m, if ψ ∈ tsupport (p i) then Set.univ else (tsupport (p i))ᶜ) ∩
      (⋂ i : Fin m, {φ | (ℱ φ ∩ Metric.ball (hψ i) (η / m)).Nonempty}) ∩
      {φ | dist (g₀ ψ) (g₀ φ) < η / m}
    have hU_mem : U_all ∈ 𝓝 ψ :=
      Filter.inter_mem
        (Filter.inter_mem (Filter.iInter_mem.mpr hnhds_supp) (Filter.iInter_mem.mpr hnhds_lhc))
        hnhds_g₀
    refine ⟨Nψ, hNψ_pos, interior U_all, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU_mem,
      hψ, ?_, hhψ_dist, ?_, ?_, ?_⟩
    · intro i hnot φ hφ
      have hmem1 := (mem_iInter.mp (interior_subset hφ).1.1) i
      simp only [hnot, ↓reduceIte] at hmem1
      exact Function.notMem_support.mp fun hs ↦ hmem1 (subset_tsupport (p i) hs)
    · intro i φ hφ
      obtain ⟨h', hh'ℱ, hh'ball⟩ := (mem_iInter.mp (interior_subset hφ).1.2) i
      exact ⟨h', hh'ℱ, by simpa [dist_comm] using hh'ball⟩
    · intro φ hφ
      exact (interior_subset hφ).2
    · intro N hN q hq₀ hq₁
      have hN_pos : 0 < N := lt_of_lt_of_le hNψ_pos hN
      exact ⟨integral_subdivPart_norm_sub_le hab.le hN_pos q hq₀ hq₁ w_i hψ
          (hN₁ N ((le_max_left _ _).trans hN) q hq₀ hq₁),
        integral_subdivPart_norm_sub_le hab.le hN_pos q hq₀ hq₁ w_i (fun _ ↦ g₀ ψ)
          (hN₂ N ((le_max_right _ _).trans hN) q hq₀ hq₁)⟩
  choose Nψ hNψ_pos Wψ hWψ_open hψW hψ hW_zero hW_dist hW_lhc hW_g₀ hW_int using hlocal_N
  obtain ⟨K_fin, hK_fin⟩ := isCompact_univ.elim_finite_subcover Wψ hWψ_open
    fun ψ _ ↦ mem_iUnion.mpr ⟨ψ, hψW ψ⟩
  let N : ℕ := K_fin.sup Nψ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let E : C → Fin m → Set ℝ := fun φ i ↦ subdivPart a b N (fun j ↦ p j φ) i
  have hE_meas : ∀ φ i, MeasurableSet (E φ i) := fun φ i ↦ measurableSet_subdivPart a b N _ i
  have hE_disj : ∀ φ, Pairwise (Disjoint on E φ) := fun φ ↦
    pairwise_disjoint_subdivPart hab.le hN_pos (fun j ↦ (hp_mem j φ).1)
      (by simpa using hp_sum (mem_univ φ))
  have hE_cov : ∀ φ, ∀ᵐ s ∂μ, s ∈ ⋃ i, E φ i := fun φ ↦
    ae_mem_iUnion_subdivPart hab hN_pos (fun j ↦ (hp_mem j φ).1)
      (by simpa using hp_sum (mem_univ φ))
  let g₁ : C → Lp F 1 μ := fun φ ↦ glueFin m (E φ) (hE_meas φ) w_i 0
  have hg₁_eq : g₁ = fun φ ↦ ∑ i : Fin m, lpRestrict (E φ i) (hE_meas φ i) (w_i i) := by
    funext φ
    exact glueFin_eq_sum m (E φ) (hE_meas φ) (hE_disj φ) (hE_cov φ) w_i 0
  have hg₁_cont : Continuous g₁ := by
    rw [hg₁_eq]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact continuous_lpRestrict_of_tendsto_symmDiff (fun φ ↦ E φ i) (fun φ ↦ hE_meas φ i)
      (w_i i) (tendsto_measure_subdivPart_symmDiff hab.le N (fun φ j ↦ p j φ)
        (fun j ↦ (p j).continuous) (fun φ j ↦ (hp_mem j φ).1) i)
  refine ⟨g₁, hg₁_cont, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨ψ, hψK, hφW⟩ := mem_iUnion₂.mp (hK_fin (mem_univ φ))
    have hN_ge : Nψ ψ ≤ N := (Finset.le_sup hψK).trans (Nat.le_succ _)
    have hh'_ex : ∀ i : Fin m, ∃ h' ∈ ℱ φ, dist (hψ ψ i) h' < η / m :=
      fun i ↦ hW_lhc ψ i φ hφW
    choose h' hh'ℱ hh'dist using hh'_ex
    let h_glued : Lp F 1 μ := glueFin m (E φ) (hE_meas φ) h' (h' ⟨0, hm_pos⟩)
    refine ⟨h_glued, glueFin_mem (hℱ_decomp φ) m (E φ) (hE_meas φ) h' _ (hh'ℱ ⟨0, hm_pos⟩) hh'ℱ,
      ?_⟩
    rw [dist_eq_norm]
    refine (norm_glueFin_sub_glueFin_le m (E φ) (hE_meas φ) (hE_disj φ) (hE_cov φ)
      w_i h' 0 (h' ⟨0, hm_pos⟩)).trans_lt ?_
    have hterm_le : ∀ i : Fin m,
        ∫ s in E φ i, ‖w_i i s - h' i s‖ ∂μ ≤
          (∫ s in E φ i, ‖w_i i s - hψ ψ i s‖ ∂μ) + η / m := by
      intro i
      by_cases hmem : ψ ∈ tsupport (p i)
      · exact (setIntegral_norm_sub_le_of_dist (hE_meas φ i) (w_i i) (hψ ψ i) (h' i)).trans
          (add_le_add_right (hh'dist i).le _)
      · have hE0 : E φ i = ∅ := subdivPart_eq_empty_of_zero a b N (hW_zero ψ i hmem φ hφW)
        simp only [hE0, setIntegral_empty]
        positivity
    have hsum_int := (hW_int ψ N hN_ge (fun j ↦ p j φ) (fun j ↦ (hp_mem j φ).1)
      (by simpa using hp_sum (mem_univ φ))).1
    have hsum_w : ∑ i : Fin m, p i φ * dist (w_i i) (hψ ψ i) ≤ η := by
      have hterm_w : ∀ i : Fin m, p i φ * dist (w_i i) (hψ ψ i) ≤ p i φ * η := by
        intro i
        by_cases hmem : ψ ∈ tsupport (p i)
        · exact mul_le_mul_of_nonneg_left (hW_dist ψ i hmem).le (hp_mem i φ).1
        · simp [hW_zero ψ i hmem φ hφW]
      refine (Finset.sum_le_sum fun i _ ↦ hterm_w i).trans_eq ?_
      rw [← Finset.sum_mul, show ∑ i : Fin m, p i φ = 1 from by simpa using hp_sum (mem_univ φ),
        one_mul]
    have hsum_all : ∑ i : Fin m, ∫ s in E φ i, ‖w_i i s - h' i s‖ ∂μ ≤ 3 * η := by
      refine (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hm_cancel : (m : ℝ) * (η / m) = η := mul_div_cancel₀ η hm0
      linarith
    exact hsum_all.trans_lt (by dsimp only [η]; linarith)
  · obtain ⟨ψ, hψK, hφW⟩ := mem_iUnion₂.mp (hK_fin (mem_univ φ))
    have hN_ge : Nψ ψ ≤ N := (Finset.le_sup hψK).trans (Nat.le_succ _)
    rw [dist_eq_norm]
    refine (norm_glueFin_sub_const_le m (E φ) (hE_meas φ) (hE_disj φ) (hE_cov φ)
      w_i 0 (g₀ φ)).trans_lt ?_
    have hterm_le : ∀ i : Fin m,
        ∫ s in E φ i, ‖w_i i s - g₀ φ s‖ ∂μ ≤
          (∫ s in E φ i, ‖w_i i s - g₀ ψ s‖ ∂μ) + η / m := by
      intro i
      by_cases hmem : ψ ∈ tsupport (p i)
      · exact (setIntegral_norm_sub_le_of_dist (hE_meas φ i) (w_i i) (g₀ ψ) (g₀ φ)).trans
          (add_le_add_right (hW_g₀ ψ φ hφW).le _)
      · have hE0 : E φ i = ∅ := subdivPart_eq_empty_of_zero a b N (hW_zero ψ i hmem φ hφW)
        simp only [hE0, setIntegral_empty]
        positivity
    have hsum_int := (hW_int ψ N hN_ge (fun j ↦ p j φ) (fun j ↦ (hp_mem j φ).1)
      (by simpa using hp_sum (mem_univ φ))).2
    have hsum_w : ∑ i : Fin m, p i φ * dist (w_i i) (g₀ ψ) ≤ δ + η := by
      have hterm_w : ∀ i : Fin m, p i φ * dist (w_i i) (g₀ ψ) ≤ p i φ * (δ + η) := by
        intro i
        by_cases hmem : ψ ∈ tsupport (p i)
        · have h1 : dist (g₀ (φ_c i)) (w_i i) < δ := hdist_w (φ_c i)
          have h2 : dist (g₀ ψ) (g₀ (φ_c i)) < η := hg₀_var (φ_c i) ψ (hp_supp i hmem)
          have h12 : dist (w_i i) (g₀ ψ) ≤ δ + η :=
            (dist_triangle_left (w_i i) (g₀ ψ) (g₀ (φ_c i))).trans
              (by linarith [dist_comm (w_i i) (g₀ (φ_c i)), dist_comm (g₀ ψ) (g₀ (φ_c i))])
          exact mul_le_mul_of_nonneg_left h12 (hp_mem i φ).1
        · simp [hW_zero ψ i hmem φ hφW]
      refine (Finset.sum_le_sum fun i _ ↦ hterm_w i).trans_eq ?_
      rw [← Finset.sum_mul, show ∑ i : Fin m, p i φ = 1 from by simpa using hp_sum (mem_univ φ),
        one_mul]
    have hsum_all : ∑ i : Fin m, ∫ s in E φ i, ‖w_i i s - g₀ φ s‖ ∂μ ≤ δ + 3 * η := by
      refine (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hm_cancel : (m : ℝ) * (η / m) = η := mul_div_cancel₀ η hm0
      linarith
    exact hsum_all.trans_lt (by dsimp only [η]; linarith)

/-- **Antosiewicz–Cellina–Fryszkowski continuous selection theorem**: let `C` be a compact metric
space, `a ≤ b`, `μ = volume.restrict (Set.Icc a b)`, and `ℱ : C → Set (Lp F 1 μ)` be a lower
hemicontinuous correspondence into $L^1([a, b], F)$ (with `F` a real Banach space) having nonempty
closed, uniformly `M`-bounded, decomposable values. Then `ℱ` admits a continuous selection
`g : C → Lp F 1 μ`. -/
theorem exists_continuous_selection_lp_of_lowerHemicontinuous
    {C F : Type*} [MetricSpace C] [CompactSpace C]
    [NormedAddCommGroup F] [CompleteSpace F]
    {a b : ℝ} (hab : a ≤ b) (M : ℝ)
    {ℱ : C → Set (Lp F 1 (volume.restrict (Set.Icc a b)))}
    (hℱ : ∀ φ, (ℱ φ).Nonempty ∧ IsClosed (ℱ φ))
    (hℱ_bound : ∀ φ, ∀ u ∈ ℱ φ, ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), ‖u s‖ ≤ M)
    (hℱ_decomp : ∀ φ, IsDecomposable (ℱ φ))
    (hℱ_lhc : LowerHemicontinuous ℱ) :
    ∃ g : C → Lp F 1 (volume.restrict (Set.Icc a b)), Continuous g ∧ ∀ φ, g φ ∈ ℱ φ := by
  classical
  rcases isEmpty_or_nonempty C with hC_empty | hC_ne
  · exact ⟨fun φ ↦ isEmptyElim φ, continuous_of_discreteTopology, fun φ ↦ isEmptyElim φ⟩
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨fun _ ↦ 0, continuous_const, fun φ ↦ ?_⟩
    obtain ⟨u, huℱ⟩ := (hℱ φ).1
    have hu0 : (0 : Lp F 1 (volume.restrict (Set.Icc a a))) = u := by
      ext1
      have hbot : (ae (volume.restrict (Set.Icc a a))) = ⊥ := by simp
      rw [Filter.EventuallyEq, hbot]
      simp
    rwa [hu0]
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  set δ₀ : ℝ := M₀ * (b - a) + 1
  have hδ₀ : 0 < δ₀ := by positivity
  have hg₀_dist : ∀ φ : C, ∃ u ∈ ℱ φ, dist (0 : Lp F 1 μ) u < δ₀ := by
    intro φ
    obtain ⟨u, huℱ⟩ := (hℱ φ).1
    refine ⟨u, huℱ, ?_⟩
    rw [dist_zero_left, L1.norm_def,
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
    have hle_int : ∫ s, ‖u s‖ ∂μ ≤ ∫ _ : ℝ, M₀ ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const M₀) ?_
      filter_upwards [hℱ_bound φ u huℱ] with s hs
      exact hs.trans (le_max_left M 0)
    have hconst_int : ∫ _ : ℝ, M₀ ∂μ = M₀ * (b - a) := by
      rw [integral_const, smul_eq_mul, Measure.real_def]
      simp [μ, hab_lt.le, mul_comm]
    linarith
  obtain ⟨g₁, hg₁_cont, hg₁_dist, _⟩ := exists_continuous_approx_step hab_lt hℱ hℱ_decomp hℱ_lhc
    (fun _ ↦ 0) continuous_const hδ₀ hg₀_dist (by norm_num : (0 : ℝ) < 1 / 2)
  let P : ℕ → (C → Lp F 1 μ) → Prop := fun n g ↦
    Continuous g ∧ ∀ φ, ∃ u ∈ ℱ φ, dist (g φ) u < (1 / 2 : ℝ) ^ (n + 1)
  have hP0 : P 0 g₁ := ⟨hg₁_cont, by simpa using hg₁_dist⟩
  have hPsucc : ∀ n g, P n g → ∃ g', P (n + 1) g' ∧
      ∀ φ, dist (g' φ) (g φ) < (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 2) := by
    intro n g ⟨hg_cont, hg_dist⟩
    obtain ⟨g', hg'_cont, hg'_dist, hg'_step⟩ :=
      exists_continuous_approx_step hab_lt hℱ hℱ_decomp hℱ_lhc g hg_cont
        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1)) hg_dist
        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2))
    exact ⟨g', ⟨hg'_cont, hg'_dist⟩, hg'_step⟩
  choose next hnext_P hnext_step using hPsucc
  let gPair : ∀ n : ℕ, {g : C → Lp F 1 μ // P n g} :=
    Nat.rec ⟨g₁, hP0⟩ fun n ⟨g, hg⟩ ↦ ⟨next n g hg, hnext_P n g hg⟩
  let gSeq : ℕ → C → Lp F 1 μ := fun n ↦ (gPair n).val
  have hgSeq_P : ∀ n, P n (gSeq n) := fun n ↦ (gPair n).property
  have hgSeq_step : ∀ n (φ : C), dist (gSeq n φ) (gSeq (n + 1) φ) ≤ (1 / 2 : ℝ) ^ n := by
    intro n φ
    rw [dist_comm]
    have hlt := hnext_step n (gSeq n) (hgSeq_P n) φ
    have hpow : (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ n := by
      have h1 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n * (1 / 2) := pow_succ _ _
      have h2 : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ n * (1 / 4) := by ring
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    exact hlt.le.trans hpow
  have hcauchy : ∀ φ : C, CauchySeq (fun n ↦ gSeq n φ) := fun φ ↦
    cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n ↦ by
      rw [one_mul]; exact hgSeq_step n φ
  let g : C → Lp F 1 μ := fun φ ↦ limUnder atTop (fun n ↦ gSeq n φ)
  have hg_lim : ∀ φ : C, Tendsto (fun n ↦ gSeq n φ) atTop (𝓝 (g φ)) :=
    fun φ ↦ (hcauchy φ).tendsto_limUnder
  have hg_unif : TendstoUniformly gSeq g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hpow_lim : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0)).const_mul 2
    obtain ⟨N, hN⟩ := (hpow_lim.eventually (gt_mem_nhds hε)).exists
    refine eventually_atTop.mpr ⟨N, fun n hn φ ↦ ?_⟩
    have hdist_le : dist (gSeq n φ) (g φ) ≤ 2 * (1 / 2 : ℝ) ^ n := by
      have hgeom := dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) 1 (by norm_num)
        (fun k ↦ by rw [one_mul]; exact hgSeq_step k φ) (hg_lim φ) n
      have h2 : (1 : ℝ) * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) = 2 * (1 / 2 : ℝ) ^ n := by ring
      rwa [h2] at hgeom
    rw [dist_comm]
    have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    linarith
  refine ⟨g, hg_unif.continuous (Eventually.of_forall fun n ↦ (hgSeq_P n).1).frequently,
    fun φ ↦ ?_⟩
  choose u huℱ hudist using fun n ↦ (hgSeq_P n).2 φ
  have hu_lim : Tendsto u atTop (𝓝 (g φ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) + dist (gSeq n φ) (g φ))
      (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
    · calc
        dist (u n) (g φ) ≤ dist (u n) (gSeq n φ) + dist (gSeq n φ) (g φ) :=
          dist_triangle _ _ _
        _ = dist (gSeq n φ) (u n) + dist (gSeq n φ) (g φ) := by rw [dist_comm]
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) + dist (gSeq n φ) (g φ) :=
          add_le_add (hudist n).le le_rfl
    · have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
        simpa only [pow_succ, mul_comm, zero_mul] using h0.const_mul (1 / 2 : ℝ)
      simpa only [add_zero] using hpow.add (tendsto_iff_dist_tendsto_zero.mp (hg_lim φ))
  exact (hℱ φ).2.mem_of_tendsto hu_lim (Eventually.of_forall huℱ)

end ContinuousSelectionLp

end SetValued
