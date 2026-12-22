/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Pointwise Convergence Sets and Piecewise Limit Measurability in Polish Spaces

This module provides measurable-space APIs for pointwise limits of countable families and sequences
of measurable functions taking values in a Polish space equipped with its Borel $\sigma$-algebra:

1. **Measurability of convergence sets**: for a sequence $(f_n)_{n \in \mathbb{N}}$ of measurable
   functions $f_n : \alpha \to \beta$ into a Polish Borel space $\beta$, the convergence locus
   $\{x \in \alpha : \exists y \in \beta,\ \lim_{n \to \infty} f_n(x) = y\}$ is measurable
   (`MeasureTheory.measurableSet_exists_tendsto_of_polish`), as is the convergence locus to a given
   measurable target $g : \alpha \to \beta$
   (`MeasureTheory.measurableSet_tendsto_of_polish`).
2. **Measurability of piecewise limits with a measurable fallback**: any function
   $L : \alpha \to \beta$ that agrees with the limit of $f_i(x)$ along a countably generated proper
   filter (or sequence) wherever that limit exists and agrees with a measurable fallback function
   $g : \alpha \to \beta$ elsewhere is measurable
   (`MeasureTheory.measurable_of_tendsto_or_eq_of_polish'`,
   `MeasureTheory.measurable_of_tendsto_or_eq_of_polish`,
   `MeasureTheory.measurable_of_tendsto_or_eq_const_of_polish`), including the canonical
   dependent-conditional choice representative
   (`MeasureTheory.measurable_dite_exists_tendsto_of_polish'`,
   `MeasureTheory.measurable_dite_exists_tendsto_of_polish`).
3. **Almost everywhere measurable piecewise limits**: the corresponding result holds for
   $\mu$-almost everywhere measurable sequences and fallbacks on any measure space $(\alpha, \mu)$
   (`MeasureTheory.aemeasurable_of_tendsto_or_eq_of_polish`).

All results are proved under standard Lean axioms.

## Main results

- `MeasureTheory.measurableSet_exists_tendsto_of_polish`: measurability of the set of points where
  a sequence of measurable maps into a Polish Borel space converges.
- `MeasureTheory.measurableSet_tendsto_of_polish`: measurability of the set of points where a
  sequence of measurable maps into a Polish Borel space converges to a measurable target map.
- `MeasureTheory.measurable_of_tendsto_or_eq_of_polish'`,
  `MeasureTheory.measurable_of_tendsto_or_eq_of_polish`,
  `MeasureTheory.measurable_of_tendsto_or_eq_const_of_polish`: measurability of a function agreeing
  with the limit on the convergence locus and with a measurable (or constant) fallback elsewhere.
- `MeasureTheory.measurable_dite_exists_tendsto_of_polish'`,
  `MeasureTheory.measurable_dite_exists_tendsto_of_polish`: measurability of the dependent-if limit
  with a measurable fallback.
- `MeasureTheory.aemeasurable_of_tendsto_or_eq_of_polish`: almost everywhere measurability of a
  piecewise limit of almost everywhere measurable maps into a Polish Borel space.

## References

- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995. `doi:10.1007/978-1-4612-4190-4`, `ISBN 0-387-94374-9`.
- S. M. Srivastava, *A Course on Borel Sets*, Graduate Texts in Mathematics, vol. 180,
  Springer-Verlag, New York, 1998. `doi:10.1007/b98956`.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007.
  `doi:10.1007/978-3-540-34514-5`, `ISBN 978-3-540-34513-8`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer Nature Switzerland, 2021.
  `doi:10.1007/978-3-030-61871-1`, `ISBN 978-3-030-61871-1`.
* Torey Hilbert, *Predictive Inference via Kernel Density Estimates*, arXiv:2605.14008 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter

namespace MeasureTheory

section PolishLimits

variable {α : Type*} {β : Type*} [MeasurableSpace α]
  [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]

/-- The set of points at which a sequence of measurable functions into a Polish Borel space
converges to some limit is measurable. -/
theorem measurableSet_exists_tendsto_of_polish
    {f : ℕ → α → β} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {x | ∃ y, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds y)} :=
  measurableSet_exists_tendsto hf

/-- The set of points at which a sequence of measurable functions into a Polish Borel space
converges to a given measurable target function is measurable. -/
theorem measurableSet_tendsto_of_polish
    {f : ℕ → α → β} {g : α → β}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    MeasurableSet {x | Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (g x))} :=
  measurableSet_tendsto_fun hf hg

/-- If a countable family of measurable maps into a Polish Borel space is evaluated along a proper
countably generated filter `l`, then any function `L` agreeing with the limit wherever the limit
exists and with a measurable fallback `g` elsewhere is measurable. -/
theorem measurable_of_tendsto_or_eq_of_polish'
    {ι : Type*} [Countable ι] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → α → β} {g L : α → β}
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g)
    (hL_lim : ∀ x y, Filter.Tendsto (fun i ↦ f i x) l (nhds y) → L x = y)
    (hL_else : ∀ x, (¬ ∃ y, Filter.Tendsto (fun i ↦ f i x) l (nhds y)) → L x = g x) :
    Measurable L := by
  classical
  let C : Set α := {x | ∃ y, Filter.Tendsto (fun i ↦ f i x) l (nhds y)}
  have hC : MeasurableSet C := measurableSet_exists_tendsto hf
  let u : ι → α → β := fun i x ↦ if x ∈ C then f i x else g x
  have hu : ∀ i, Measurable (u i) := fun i ↦ Measurable.ite hC (hf i) hg
  have h_lim : Filter.Tendsto u l (nhds L) := by
    refine tendsto_pi_nhds.mpr fun x ↦ ?_
    by_cases hx : x ∈ C
    · obtain ⟨y, hy⟩ := hx
      have hx' : x ∈ C := ⟨y, hy⟩
      simpa [u, hx', hL_lim x y hy] using hy
    · simp [u, hx, hL_else x hx]
  exact measurable_of_tendsto_metrizable' l hu h_lim

/-- If a sequence of measurable maps into a Polish Borel space converges at some points, then any
function `L` agreeing with the limit wherever it exists and with a measurable fallback `g`
elsewhere is measurable. -/
theorem measurable_of_tendsto_or_eq_of_polish
    {f : ℕ → α → β} {g L : α → β}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hL_lim : ∀ x y, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds y) → L x = y)
    (hL_else : ∀ x, (¬ ∃ y, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds y)) → L x = g x) :
    Measurable L :=
  measurable_of_tendsto_or_eq_of_polish' hf hg hL_lim hL_else

/-- Specialization of `measurable_of_tendsto_or_eq_of_polish` to a constant fallback value `c`. -/
theorem measurable_of_tendsto_or_eq_const_of_polish
    {f : ℕ → α → β} {L : α → β} {c : β}
    (hf : ∀ n, Measurable (f n))
    (hL_lim : ∀ x y, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds y) → L x = y)
    (hL_else : ∀ x, (¬ ∃ y, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds y)) → L x = c) :
    Measurable L :=
  measurable_of_tendsto_or_eq_of_polish hf measurable_const hL_lim hL_else

/-- The canonical dependent-conditional limit along a proper countably generated filter on a
countable index type, falling back to a measurable function `g` where the limit fails to exist,
is measurable. -/
theorem measurable_dite_exists_tendsto_of_polish'
    {ι : Type*} [Countable ι] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → α → β} {g : α → β}
    [∀ x, Decidable (∃ y, Filter.Tendsto (fun i ↦ f i x) l (nhds y))]
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g) :
    Measurable (fun x ↦
      if h : ∃ y, Filter.Tendsto (fun i ↦ f i x) l (nhds y)
      then h.choose else g x) := by
  refine measurable_of_tendsto_or_eq_of_polish' (l := l) hf hg ?_ ?_
  · intro x y hy
    split_ifs with h
    · exact tendsto_nhds_unique h.choose_spec hy
    · exact absurd ⟨y, hy⟩ h
  · intro x hx
    simp [hx]

/-- The canonical dependent-conditional sequential limit in a Polish Borel space, falling back to
a measurable function `g` where the sequence does not converge, is measurable. -/
theorem measurable_dite_exists_tendsto_of_polish
    {f : ℕ → α → β} {g : α → β}
    [∀ x, Decidable (∃ y, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds y))]
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    Measurable (fun x ↦
      if h : ∃ y, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds y)
      then h.choose else g x) :=
  measurable_dite_exists_tendsto_of_polish' hf hg

/-- Almost everywhere measurable counterpart of `measurable_of_tendsto_or_eq_of_polish`: if each
`f n` and the fallback `g` are `μ`-almost everywhere measurable, and `L` agrees `μ`-almost
everywhere with the limit of `f n x` when it exists and with `g x` otherwise, then `L` is
`μ`-almost everywhere measurable. -/
theorem aemeasurable_of_tendsto_or_eq_of_polish
    {μ : Measure α} {f : ℕ → α → β} {g L : α → β}
    (hf : ∀ n, AEMeasurable (f n) μ) (hg : AEMeasurable g μ)
    (hL_lim : ∀ᵐ x ∂μ, ∀ y, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds y) → L x = y)
    (hL_else : ∀ᵐ x ∂μ,
      (¬ ∃ y, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds y)) → L x = g x) :
    AEMeasurable L μ := by
  classical
  let f' : ℕ → α → β := fun n ↦ (hf n).mk (f n)
  let g' : α → β := hg.mk g
  have hf'_meas : ∀ n, Measurable (f' n) := fun n ↦ (hf n).measurable_mk
  have hg'_meas : Measurable g' := hg.measurable_mk
  let L' : α → β := fun x ↦
    if h : ∃ y, Filter.Tendsto (fun n ↦ f' n x) Filter.atTop (nhds y) then h.choose else g' x
  refine ⟨L', measurable_dite_exists_tendsto_of_polish hf'_meas hg'_meas, ?_⟩
  have hf_ae : ∀ᵐ x ∂μ, ∀ n, f n x = f' n x :=
    ae_all_iff.mpr fun n ↦ (hf n).ae_eq_mk
  filter_upwards [hf_ae, hg.ae_eq_mk, hL_lim, hL_else] with x hfx hgx hlim helse
  have hfun : (fun n ↦ f' n x) = fun n ↦ f n x := funext fun n ↦ (hfx n).symm
  dsimp only [L']
  simp only [hfun]
  split_ifs with h
  · exact hlim h.choose h.choose_spec
  · rw [helse h, hgx]

end PolishLimits

end MeasureTheory
