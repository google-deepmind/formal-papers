module

public import PaperLib.MeasureTheory.Constructions.SuslinSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Gowrisankaran's Theorem: Joint Measurability of Carathéodory Maps on Suslin Spaces

This module develops completion $\sigma$-algebra lemmas for Mathlib's
`eventuallyMeasurableSpace mY (ae μ)` on a measurable space, proves $\sigma$-finiteness of locally
finite measures on Suslin (and general Lindelöf) spaces, constructs $\mu$-null-measurable right
inverses to continuous surjections from Polish and Baire spaces onto Suslin spaces via
Sainte-Beuve–Aumann measurable selection, and proves **Gowrisankaran's Theorem 2** on joint
measurability of Carathéodory functions on products with a Suslin factor.

Specifically, if $(X, \Sigma_X)$ is an arbitrary measurable space, $Y$ is a Suslin space equipped
with a $\sigma$-algebra containing all open sets and an $s$-finite (in particular, locally finite)
measure $\lambda$, and $A$ is a pseudometrizable Borel space, then any Carathéodory map
$f : X \times Y \to A$ (measurable in $x$ for each $y \in Y$ and continuous in $y$ for each
$x \in X$) is measurable with respect to the product $\sigma$-algebra
$\Sigma_X \otimes \Sigma_Y^{\lambda}$, where
$\Sigma_Y^{\lambda} = \mathrm{eventuallyMeasurableSpace}\,\Sigma_Y\,(\mathrm{ae}\,\lambda)$ is
the $\sigma$-algebra of $\lambda$-null measurable subsets of $Y$. When $\lambda$ is complete,
$\Sigma_Y^{\lambda} = \Sigma_Y$, yielding genuine $(\Sigma_X \otimes \Sigma_Y)$-measurability; for
second-countable metrizable $Y$, the measure-free Borel-product theorem is already provided by
`MeasureTheory.measurable_uncurry_of_continuous_of_measurable` and
`MeasureTheory.IsCaratheodoryMap.measurable_uncurry`.

## Main declarations

- `MeasureTheory.measurableSet_eventuallyMeasurableSpace_ae_iff`,
  `MeasureTheory.measurable_eventuallyMeasurableSpace_ae_iff_nullMeasurable`,
  `MeasureTheory.eventuallyMeasurableSpace_ae_eq_of_isComplete`,
  `MeasureTheory.eventuallyMeasurableSpace_ae_le_of_ac`,
  `MeasureTheory.eventuallyMeasurableSpace_ae_mono`:
  API relating Mathlib's `eventuallyMeasurableSpace mY (ae μ)` to `NullMeasurableSet`,
  `NullMeasurable`, completeness, and absolute continuity.
- `MeasureTheory.sigmaFinite_of_isLocallyFiniteMeasure_of_lindelofSpace`,
  `MeasureTheory.IsSuslinSpace.sigmaFinite_of_isLocallyFiniteMeasure`: every locally finite measure
  on a Lindelöf or Suslin space is $\sigma$-finite.
- `MeasureTheory.IsSuslinSpace.exists_nullMeasurable_rightInverse_of_continuous_surjective`,
  `MeasureTheory.IsSuslinSpace.exists_nullMeasurable_rightInverse_baire`: existence of a
  $\mu$-null-measurable everywhere right inverse to any continuous surjection from a Polish Borel
  space (and in particular from Baire space $\mathbb{N}^{\mathbb{N}}$) onto a Suslin space with
  measurable open sets.
- `MeasureTheory.measurable_suslin_of_continuous_of_measurable_of_sFinite`,
  `MeasureTheory.measurable_uncurry_suslin_of_continuous_of_measurable_of_sFinite`,
  `MeasureTheory.measurable_suslin_of_continuous_of_measurable`,
  `MeasureTheory.measurable_uncurry_suslin_of_continuous_of_measurable`,
  `MeasureTheory.measurable_suslin_of_continuous_of_measurable_of_isComplete`,
  `MeasureTheory.measurable_uncurry_suslin_of_continuous_of_measurable_of_isComplete`:
  Gowrisankaran's Theorem 2 for $s$-finite, locally finite, and complete measures on Suslin spaces.
- `MeasureTheory.measurable_piecewise_real_prod_eventuallyMeasurableSpace_volume`,
  `MeasureTheory.isSuslinSpace_weakDual_lp_two`,
  `MeasureTheory.not_firstCountableTopology_weakDual_lp_two`,
  `MeasureTheory.measurable_piecewise_weakDual_lp_two_witness`,
  `MeasureTheory.exists_not_nullMeasurableSet_volume`,
  `MeasureTheory.exists_separatelyMeasurable_not_measurable_prod_eventuallyMeasurableSpace_volume`:
  nontrivial witnesses on $\mathbb{R} \times \mathbb{R}$ with Lebesgue measure, on the
  non-first-countable non-metrizable Suslin space $\mathrm{WeakDual}\,\mathbb{R}\,\ell^2$, and a
  separately Borel-measurable Vitali counterexample when continuity in the second argument is
  dropped.

## References

* Paul Dommel, Alois Pichler, *Foundations of Multistage Stochastic Programming*,
  arXiv:2102.07464 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open Set Function Filter Topology TopologicalSpace
open scoped ENNReal

section EventuallyMeasurableSpaceAE

/-- A subset $s \subseteq Y$ is measurable for `eventuallyMeasurableSpace mY (ae μ)` if and only if
it is $\mu$-null measurable. -/
@[simp]
theorem measurableSet_eventuallyMeasurableSpace_ae_iff {Y : Type*} [mY : MeasurableSpace Y]
    (μ : Measure Y) {s : Set Y} :
    @MeasurableSet Y (eventuallyMeasurableSpace mY (ae μ)) s ↔ NullMeasurableSet s μ :=
  Iff.rfl

/-- A function $g : Y \to Z$ into any measurable space $(Z, m_Z)$ is measurable with respect to
`eventuallyMeasurableSpace mY (ae μ)` if and only if it is `NullMeasurable g μ`. -/
@[simp]
theorem measurable_eventuallyMeasurableSpace_ae_iff_nullMeasurable {Y Z : Type*}
    [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z] (μ : Measure Y) {g : Y → Z} :
    @Measurable Y Z (eventuallyMeasurableSpace mY (ae μ)) mZ g ↔ NullMeasurable g μ :=
  Iff.rfl

/-- When $\mu$ is complete, `eventuallyMeasurableSpace mY (ae μ)` coincides with the ambient
$\sigma$-algebra on $Y$. -/
theorem eventuallyMeasurableSpace_ae_eq_of_isComplete {Y : Type*} [mY : MeasurableSpace Y]
    (μ : Measure Y) [μ.IsComplete] :
    eventuallyMeasurableSpace mY (ae μ) = mY := by
  refine le_antisymm (fun _ hs ↦ ?_) le_eventuallyMeasurableSpace
  exact (measurableSet_eventuallyMeasurableSpace_ae_iff μ).mp hs |>.measurable_of_complete

/-- If $\nu \ll \mu$, then every $\mu$-null measurable set is $\nu$-null measurable, so
`eventuallyMeasurableSpace mY (ae μ) ≤ eventuallyMeasurableSpace mY (ae ν)`. -/
theorem eventuallyMeasurableSpace_ae_le_of_ac {Y : Type*} [mY : MeasurableSpace Y]
    {μ ν : Measure Y} (h : ν ≪ μ) :
    eventuallyMeasurableSpace mY (ae μ) ≤ eventuallyMeasurableSpace mY (ae ν) :=
  fun _ hs ↦ ((measurableSet_eventuallyMeasurableSpace_ae_iff μ).mp hs).mono_ac h

/-- `eventuallyMeasurableSpace mY (ae ·)` is antitone in the measure. -/
theorem eventuallyMeasurableSpace_ae_mono {Y : Type*} [mY : MeasurableSpace Y]
    {μ ν : Measure Y} (h : ν ≤ μ) :
    eventuallyMeasurableSpace mY (ae μ) ≤ eventuallyMeasurableSpace mY (ae ν) :=
  eventuallyMeasurableSpace_ae_le_of_ac (Measure.absolutelyContinuous_of_le h)

end EventuallyMeasurableSpaceAE

section SigmaFiniteLocallyFinite

/-- Any locally finite measure on a Lindelöf topological space is $\sigma$-finite. -/
theorem sigmaFinite_of_isLocallyFiniteMeasure_of_lindelofSpace {Y : Type*} [TopologicalSpace Y]
    [LindelofSpace Y] [MeasurableSpace Y] (μ : Measure Y) [IsLocallyFiniteMeasure μ] :
    SigmaFinite μ := by
  choose U hU_mem hU_open hU_lt using μ.exists_isOpen_measure_lt_top
  obtain ⟨t, ht_count, ht_cov⟩ := isLindelof_univ.elim_countable_subcover U hU_open
    fun y _ ↦ mem_iUnion.mpr ⟨y, hU_mem y⟩
  refine Measure.sigmaFinite_of_countable (ht_count.image U)
    (forall_mem_image.2 fun y _ ↦ hU_lt y) ?_
  rw [sUnion_image]
  exact eq_univ_of_univ_subset ht_cov

/-- Every locally finite measure on a Suslin space is $\sigma$-finite (via
`IsSuslinSpace.toHereditarilyLindelofSpace`). -/
instance (priority := 100) IsSuslinSpace.sigmaFinite_of_isLocallyFiniteMeasure {Y : Type*}
    [TopologicalSpace Y] [IsSuslinSpace Y] [MeasurableSpace Y] (μ : Measure Y)
    [IsLocallyFiniteMeasure μ] :
    SigmaFinite μ :=
  sigmaFinite_of_isLocallyFiniteMeasure_of_lindelofSpace μ

end SigmaFiniteLocallyFinite

section BaireRightInverse

/-- Given a continuous surjection $\pi : P \to Y$ from a Polish Borel space $P$ onto a Suslin space
$Y$ equipped with a $\sigma$-algebra containing all open sets and an $s$-finite measure $\mu$, there
exists an everywhere right inverse $s : Y \to P$ ($\forall y,\; \pi(s(y)) = y$) that is
$\mu$-null measurable. -/
theorem IsSuslinSpace.exists_nullMeasurable_rightInverse_of_continuous_surjective {P Y : Type*}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace Y] [IsSuslinSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] {π : P → Y} (hπ_cont : Continuous π)
    (hπ_surj : Surjective π) :
    ∃ s : Y → P, (∀ y : Y, π (s y) = y) ∧ NullMeasurable s μ := by
  let Φ : NullMeasurableSpace Y μ → Set P := fun y ↦ {p : P | π p = y}
  have hclosed_graph : IsClosed {q : Y × P | π q.2 = q.1} :=
    isClosed_eq (hπ_cont.comp continuous_snd) continuous_fst
  have hmeas_base : MeasurableSet {q : Y × P | π q.2 = q.1} :=
    hclosed_graph.measurableSet
  have hG : MeasurableSet (SetValuedMap.graph Φ) := by
    have hpre : SetValuedMap.graph Φ =
        Prod.map (id : NullMeasurableSpace Y μ → Y) id ⁻¹' {q : Y × P | π q.2 = q.1} := by
      ext ⟨y, p⟩
      rfl
    rw [hpre]
    have hid : @Measurable (NullMeasurableSpace Y μ) Y NullMeasurableSpace.instMeasurableSpace _
        id :=
      @measurable_id'' Y _ _ le_eventuallyMeasurableSpace
    exact (hid.prodMap measurable_id) hmeas_base
  have hne : ∀ y : NullMeasurableSpace Y μ, (Φ y).Nonempty := fun y ↦ by
    obtain ⟨p, hp⟩ := hπ_surj y
    exact ⟨p, hp⟩
  obtain ⟨s, hs_meas, hs_mem⟩ := exists_measurable_mem_of_measurableSet_graph μ.completion hG hne
  exact ⟨s, hs_mem, hs_meas⟩

/-- **Null-measurable Baire right inverse**: for every nonempty Suslin space $Y$ equipped with a
$\sigma$-algebra containing all open sets and an $s$-finite (in particular, locally finite) measure
$\mu$, there exist a continuous surjection $\pi : \mathbb{N}^{\mathbb{N}} \to Y$ and an everywhere
right inverse $s : Y \to \mathbb{N}^{\mathbb{N}}$ ($\forall y,\; \pi(s(y)) = y$) such that
`NullMeasurable s μ` (equivalently,
`Measurable[eventuallyMeasurableSpace mY (ae μ), inferInstance] s`). -/
theorem IsSuslinSpace.exists_nullMeasurable_rightInverse_baire {Y : Type*}
    [TopologicalSpace Y] [IsSuslinSpace Y] [Nonempty Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [SFinite μ] :
    ∃ (π : (ℕ → ℕ) → Y) (s : Y → (ℕ → ℕ)),
      Continuous π ∧ Surjective π ∧ (∀ y : Y, π (s y) = y) ∧ NullMeasurable s μ := by
  obtain ⟨π, hπ_cont, hπ_surj⟩ := IsSuslinSpace.exists_nat_nat_continuous_surjective Y
  obtain ⟨s, hs_inv, hs_nm⟩ :=
    IsSuslinSpace.exists_nullMeasurable_rightInverse_of_continuous_surjective μ hπ_cont hπ_surj
  exact ⟨π, s, hπ_cont, hπ_surj, hs_inv, hs_nm⟩

end BaireRightInverse

section Gowrisankaran

/-- **Gowrisankaran's Theorem 2** ($s$-finite generality): let $(X, m_X)$ be a measurable space,
let $Y$ be a Suslin space equipped with a $\sigma$-algebra containing all open sets and an
$s$-finite measure $\mu$, and let $A$ be a pseudometrizable Borel space. Any Carathéodory map
$f : X \times Y \to A$ (continuous in $y$ for each $x \in X$ and measurable in $x$ for each
$y \in Y$) is measurable with respect to $m_X \otimes \mathrm{eventuallyMeasurableSpace}\,m_Y\,
(\mathrm{ae}\,\mu)$. -/
theorem measurable_suslin_of_continuous_of_measurable_of_sFinite {X Y A : Type*}
    [mX : MeasurableSpace X] [TopologicalSpace Y] [IsSuslinSpace Y] [mY : MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [SFinite μ] [TopologicalSpace A]
    [PseudoMetrizableSpace A] [mA : MeasurableSpace A] [BorelSpace A] {f : X × Y → A}
    (hf_cont : ∀ x : X, Continuous (fun y ↦ f (x, y)))
    (hf_meas : ∀ y : Y, Measurable (fun x ↦ f (x, y))) :
    Measurable[mX.prod (eventuallyMeasurableSpace mY (ae μ)), mA] f := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · intro s _
    have hpre : f ⁻¹' s = ∅ := eq_empty_of_isEmpty (f ⁻¹' s)
    rw [hpre]
    exact @MeasurableSet.empty (X × Y) (mX.prod (eventuallyMeasurableSpace mY (ae μ)))
  · obtain ⟨π, s, hπ_cont, -, hs_inv, hs_nm⟩ :=
      IsSuslinSpace.exists_nullMeasurable_rightInverse_baire μ
    let g : (ℕ → ℕ) → X → A := fun α x ↦ f (x, π α)
    have hg_meas : Measurable (Function.uncurry g) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun x ↦ (hf_cont x).comp hπ_cont) (fun α ↦ hf_meas (π α))
    have hcomp : (fun p : X × (ℕ → ℕ) ↦ f (p.1, π p.2)) = Function.uncurry g ∘ Prod.swap := rfl
    have hf_lift : Measurable (fun p : X × (ℕ → ℕ) ↦ f (p.1, π p.2)) :=
      hcomp ▸ hg_meas.comp measurable_swap
    have hs_meas : @Measurable Y (ℕ → ℕ) (eventuallyMeasurableSpace mY (ae μ)) inferInstance s :=
      (measurable_eventuallyMeasurableSpace_ae_iff_nullMeasurable μ).mpr hs_nm
    have hmap : @Measurable (X × Y) (X × (ℕ → ℕ))
        (mX.prod (eventuallyMeasurableSpace mY (ae μ))) inferInstance (Prod.map id s) :=
      (@measurable_fst X Y mX (eventuallyMeasurableSpace mY (ae μ))).prodMk
        (hs_meas.comp (@measurable_snd X Y mX (eventuallyMeasurableSpace mY (ae μ))))
    have hfeq : f = (fun p : X × (ℕ → ℕ) ↦ f (p.1, π p.2)) ∘ Prod.map id s := by
      ext ⟨x, y⟩
      simp [hs_inv y]
    rw [hfeq]
    exact hf_lift.comp hmap

/-- Curried form of `MeasureTheory.measurable_suslin_of_continuous_of_measurable_of_sFinite`. -/
theorem measurable_uncurry_suslin_of_continuous_of_measurable_of_sFinite {X Y A : Type*}
    [mX : MeasurableSpace X] [TopologicalSpace Y] [IsSuslinSpace Y] [mY : MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [SFinite μ] [TopologicalSpace A]
    [PseudoMetrizableSpace A] [mA : MeasurableSpace A] [BorelSpace A] {f : X → Y → A}
    (hf_cont : ∀ x : X, Continuous (f x))
    (hf_meas : ∀ y : Y, Measurable (fun x ↦ f x y)) :
    Measurable[mX.prod (eventuallyMeasurableSpace mY (ae μ)), mA] (Function.uncurry f) :=
  measurable_suslin_of_continuous_of_measurable_of_sFinite μ hf_cont hf_meas

/-- **Gowrisankaran's Theorem 2**: let $(X, m_X)$ be a measurable space, let $Y$ be a Suslin space
equipped with a $\sigma$-algebra containing all open sets and a locally finite measure $\mu$, and
let $A$ be a pseudometrizable Borel space. If $f : X \times Y \to A$ is continuous in $y$ for each
$x \in X$ and measurable in $x$ for each $y \in Y$, then $f$ is measurable with respect to
$m_X \otimes \mathrm{eventuallyMeasurableSpace}\,m_Y\,(\mathrm{ae}\,\mu)$. -/
theorem measurable_suslin_of_continuous_of_measurable {X Y A : Type*} [mX : MeasurableSpace X]
    [TopologicalSpace Y] [IsSuslinSpace Y] [mY : MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsLocallyFiniteMeasure μ] [TopologicalSpace A] [PseudoMetrizableSpace A]
    [mA : MeasurableSpace A] [BorelSpace A] {f : X × Y → A}
    (hf_cont : ∀ x : X, Continuous (fun y ↦ f (x, y)))
    (hf_meas : ∀ y : Y, Measurable (fun x ↦ f (x, y))) :
    Measurable[mX.prod (eventuallyMeasurableSpace mY (ae μ)), mA] f :=
  measurable_suslin_of_continuous_of_measurable_of_sFinite μ hf_cont hf_meas

/-- Curried form of **Gowrisankaran's Theorem 2**
(`MeasureTheory.measurable_suslin_of_continuous_of_measurable`). -/
theorem measurable_uncurry_suslin_of_continuous_of_measurable {X Y A : Type*}
    [mX : MeasurableSpace X] [TopologicalSpace Y] [IsSuslinSpace Y] [mY : MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsLocallyFiniteMeasure μ] [TopologicalSpace A]
    [PseudoMetrizableSpace A] [mA : MeasurableSpace A] [BorelSpace A] {f : X → Y → A}
    (hf_cont : ∀ x : X, Continuous (f x))
    (hf_meas : ∀ y : Y, Measurable (fun x ↦ f x y)) :
    Measurable[mX.prod (eventuallyMeasurableSpace mY (ae μ)), mA] (Function.uncurry f) :=
  measurable_suslin_of_continuous_of_measurable μ hf_cont hf_meas

/-- Complete-measure specialization of Gowrisankaran's Theorem 2: when the Suslin space $Y$ carries
a complete $s$-finite (in particular, complete locally finite) measure $\mu$, any Carathéodory map
$f : X \times Y \to A$ into a pseudometrizable Borel space is genuinely product-measurable on
$(X \times Y, m_X \otimes m_Y)$. -/
theorem measurable_suslin_of_continuous_of_measurable_of_isComplete {X Y A : Type*}
    [MeasurableSpace X] [TopologicalSpace Y] [IsSuslinSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [SFinite μ] [μ.IsComplete] [TopologicalSpace A]
    [PseudoMetrizableSpace A] [MeasurableSpace A] [BorelSpace A] {f : X × Y → A}
    (hf_cont : ∀ x : X, Continuous (fun y ↦ f (x, y)))
    (hf_meas : ∀ y : Y, Measurable (fun x ↦ f (x, y))) :
    Measurable f := by
  have h := measurable_suslin_of_continuous_of_measurable_of_sFinite μ hf_cont hf_meas
  rwa [eventuallyMeasurableSpace_ae_eq_of_isComplete μ] at h

/-- Curried form of `MeasureTheory.measurable_suslin_of_continuous_of_measurable_of_isComplete`. -/
theorem measurable_uncurry_suslin_of_continuous_of_measurable_of_isComplete {X Y A : Type*}
    [MeasurableSpace X] [TopologicalSpace Y] [IsSuslinSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [SFinite μ] [μ.IsComplete] [TopologicalSpace A]
    [PseudoMetrizableSpace A] [MeasurableSpace A] [BorelSpace A] {f : X → Y → A}
    (hf_cont : ∀ x : X, Continuous (f x))
    (hf_meas : ∀ y : Y, Measurable (fun x ↦ f x y)) :
    Measurable (Function.uncurry f) :=
  measurable_suslin_of_continuous_of_measurable_of_isComplete μ hf_cont hf_meas

end Gowrisankaran

section Witnesses

/-- **Concrete Carathéodory witness on $\mathbb{R} \times \mathbb{R}$ with Lebesgue measure**:
the piecewise map $(x, y) \mapsto \begin{cases} y & x \in [0, 1], \\ -y & x \notin [0, 1]
\end{cases}$ is discontinuous in $x$, continuous in $y$, and measurable with respect to
$\mathcal{B}(\mathbb{R}) \otimes \mathrm{eventuallyMeasurableSpace}\,\mathcal{B}(\mathbb{R})\,
(\mathrm{ae}\,\mathrm{Leb})$. -/
theorem measurable_piecewise_real_prod_eventuallyMeasurableSpace_volume :
    let f : ℝ × ℝ → ℝ := fun p ↦ if p.1 ∈ Set.Icc (0 : ℝ) 1 then p.2 else -p.2
    Nontrivial ℝ ∧
      (∀ x : ℝ, Continuous (fun y ↦ f (x, y))) ∧
      (∀ y : ℝ, Measurable (fun x ↦ f (x, y))) ∧
      @Measurable (ℝ × ℝ) ℝ
        ((inferInstance : MeasurableSpace ℝ).prod
          (eventuallyMeasurableSpace inferInstance (ae (volume : Measure ℝ))))
        inferInstance f := by
  classical
  let f : ℝ × ℝ → ℝ := fun p ↦ if p.1 ∈ Set.Icc (0 : ℝ) 1 then p.2 else -p.2
  have hf_cont : ∀ x : ℝ, Continuous (fun y ↦ f (x, y)) := fun x ↦ by
    dsimp only [f]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [hx, ↓reduceIte]; exact continuous_id
    · simp only [hx, ↓reduceIte]; exact continuous_neg
  have hf_meas : ∀ y : ℝ, Measurable (fun x : ℝ ↦ f (x, y)) := fun y ↦ by
    dsimp only [f]
    exact Measurable.ite measurableSet_Icc measurable_const measurable_const
  exact ⟨inferInstance, hf_cont, hf_meas,
    measurable_suslin_of_continuous_of_measurable (volume : Measure ℝ) hf_cont hf_meas⟩

/-- The weak-$*$ dual $\mathrm{WeakDual}\,\mathbb{R}\,\ell^2(\mathbb{N}, \mathbb{R})$ of the
separable real Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ is a Suslin space. -/
theorem isSuslinSpace_weakDual_lp_two :
    IsSuslinSpace (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  exact inferInstance

private lemma not_finiteDimensional_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have hlin : LinearIndependent ℝ (fun i : ℕ ↦ lp.single 2 i (1 : ℝ)) :=
    lp.linearIndependent_single_one
  have : Finite ℕ := hlin.finite
  exact not_finite ℕ

private lemma interior_proper_closed_submodule_eq_empty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Submodule ℝ E} (hS : S ≠ ⊤) :
    interior (S : Set E) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hxS : x ∈ S := interior_subset hx
  refine hS (Submodule.eq_top_iff'.mpr fun y ↦ ?_)
  let t : ℝ := r / (2 * (‖y‖ + 1))
  have ht_pos : 0 < t := by positivity
  have hmem_ball : t • y + x ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hlt1 : ‖y‖ / (‖y‖ + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    calc t * ‖y‖ = (r / 2) * (‖y‖ / (‖y‖ + 1)) := by dsimp only [t]; field_simp
      _ < (r / 2) * 1 := mul_lt_mul_of_pos_left hlt1 (by positivity)
      _ < r := by linarith
  have hsum_mem : t • y + x ∈ S := interior_subset (hball hmem_ball)
  have hsmul_mem : t • y ∈ S := by simpa using S.sub_mem hsum_mem hxS
  have hy_mem : y ∈ S := by
    convert S.smul_mem t⁻¹ hsmul_mem
    rw [inv_smul_smul₀ ht_pos.ne']
  exact hy_mem

/-- The weak-$*$ dual $\mathrm{WeakDual}\,\mathbb{R}\,\ell^2(\mathbb{N}, \mathbb{R})$ is not
first-countable (hence neither second-countable nor metrizable), even though it is a Suslin
space. -/
theorem not_firstCountableTopology_weakDual_lp_two :
    ¬ FirstCountableTopology (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hfc
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  have hcg : (𝓝 (0 : WeakDual ℝ E)).IsCountablyGenerated :=
    FirstCountableTopology.nhds_generated_countable (0 : WeakDual ℝ E)
  obtain ⟨U, -, hU_iff⟩ := Filter.exists_antitone_seq (𝓝 (0 : WeakDual ℝ E))
  have hU_mem : ∀ n : ℕ, ∃ F : Finset E, ∀ φ : WeakDual ℝ E, (∀ y ∈ F, φ y = 0) → φ ∈ U n := by
    intro n
    have hun : U n ∈ 𝓝 (0 : WeakDual ℝ E) := hU_iff.mpr ⟨n, Subset.rfl⟩
    change U n ∈ @nhds (WeakDual ℝ E)
      (TopologicalSpace.induced (fun φ : WeakDual ℝ E ↦ fun y : E ↦ φ y) Pi.topologicalSpace) 0
      at hun
    rw [nhds_induced, Filter.mem_comap] at hun
    obtain ⟨V, hV_nhds, hVU⟩ := hun
    rw [nhds_pi, Filter.mem_pi'] at hV_nhds
    obtain ⟨F, t, ht_nhds, htV⟩ := hV_nhds
    refine ⟨F, fun φ hφF ↦ hVU (htV fun y hyF ↦ ?_)⟩
    have hy0 : (0 : ℝ) ∈ t y := mem_of_mem_nhds (ht_nhds y)
    simpa [hφF y hyF] using hy0
  choose F hF_mem using hU_mem
  let S : ℕ → Submodule ℝ E := fun m ↦ Submodule.span ℝ (⋃ n ≤ m, (F n : Set E))
  have hS_fin : ∀ m : ℕ, FiniteDimensional ℝ (S m) := fun m ↦ by
    have hfin_set : (⋃ n ≤ m, (F n : Set E)).Finite :=
      ((Finset.range (m + 1)).finite_toSet.biUnion fun n _ ↦ (F n).finite_toSet).subset <| by
        intro x hx
        rcases mem_iUnion₂.mp hx with ⟨n, hn, hxn⟩
        exact mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hxn
    exact FiniteDimensional.span_of_finite ℝ hfin_set
  have hS_open : ∀ m : ℕ, IsOpen ((S m : Set E)ᶜ) := fun m ↦ by
    have : FiniteDimensional ℝ (S m) := hS_fin m
    exact (S m).isClosed_of_finiteDimensional.isOpen_compl
  have hS_dense : ∀ m : ℕ, Dense ((S m : Set E)ᶜ) := fun m ↦ by
    have hne_top : S m ≠ ⊤ := fun htop ↦ by
      have hfin_E : FiniteDimensional ℝ E := by
        have : FiniteDimensional ℝ (S m) := hS_fin m
        rw [htop] at this
        exact (Submodule.topEquiv (R := ℝ) (M := E)).finiteDimensional
      exact not_finiteDimensional_lp_two hfin_E
    rw [dense_iff_closure_eq, closure_compl,
      interior_proper_closed_submodule_eq_empty hne_top, compl_empty]
  obtain ⟨x₀, hx₀⟩ := (dense_iInter_of_isOpen_nat hS_open hS_dense).nonempty
  have hx₀_not : ∀ n : ℕ, x₀ ∉ Submodule.span ℝ (F n : Set E) := fun n hx ↦ by
    have hsub : Submodule.span ℝ (F n : Set E) ≤ S n :=
      Submodule.span_mono fun y hy ↦ mem_iUnion₂.mpr ⟨n, le_rfl, hy⟩
    exact (mem_iInter.mp hx₀ n) (hsub hx)
  let W : Set (WeakDual ℝ E) := {φ : WeakDual ℝ E | |φ x₀| < 1}
  have hW_nhds : W ∈ 𝓝 (0 : WeakDual ℝ E) := by
    have hW_open : IsOpen W := isOpen_lt
      (continuous_abs.comp (WeakDual.continuous_eval continuous_id x₀)) continuous_const
    refine hW_open.mem_nhds ?_
    change |(0 : WeakDual ℝ E) x₀| < 1
    rw [show (0 : WeakDual ℝ E) x₀ = 0 from rfl]
    simp
  obtain ⟨n, hnW⟩ := hU_iff.mp hW_nhds
  let K : Submodule ℝ E := Submodule.span ℝ (F n : Set E)
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (F n).finite_toSet
  let v : E := x₀ - K.starProjection x₀
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have heq : x₀ = K.starProjection x₀ := sub_eq_zero.mp h0
    exact hx₀_not n (heq ▸ K.starProjection_apply_mem x₀)
  have hv_orth : v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x₀
  have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
  let φ_str : StrongDual ℝ E := (‖v‖ ^ 2)⁻¹ • innerSL ℝ v
  let φ : WeakDual ℝ E := StrongDual.toWeakDual φ_str
  have hφ_ker : ∀ y ∈ F n, φ y = 0 := fun y hy ↦ by
    have hyK : y ∈ K := Submodule.subset_span hy
    have hinner : inner ℝ v y = 0 := (Submodule.mem_orthogonal' K v).mp hv_orth y hyK
    rw [show φ y = (‖v‖ ^ 2)⁻¹ * inner ℝ v y from rfl, hinner, mul_zero]
  have hφ_x₀ : φ x₀ = 1 := by
    have hproj_mem : K.starProjection x₀ ∈ K := K.starProjection_apply_mem x₀
    have hinner_proj : inner ℝ v (K.starProjection x₀) = 0 :=
      (Submodule.mem_orthogonal' K v).mp hv_orth _ hproj_mem
    have hx₀_eq : x₀ = v + K.starProjection x₀ := by simp [v]
    have hinner_x₀ : inner ℝ v x₀ = ‖v‖ ^ 2 := by
      conv_lhs => rw [hx₀_eq]
      rw [inner_add_right, hinner_proj, add_zero, real_inner_self_eq_norm_sq]
    rw [show φ x₀ = (‖v‖ ^ 2)⁻¹ * inner ℝ v x₀ from rfl, hinner_x₀,
      inv_mul_cancel₀ hv_norm_pos.ne']
  have hφW : φ ∈ W := hnW (hF_mem n φ hφ_ker)
  simp only [W, mem_ofPred_eq, hφ_x₀, abs_one, lt_self_iff_false] at hφW

/-- **Non-second-countable, non-metrizable Suslin witness**: on
$Y = \mathrm{WeakDual}\,\mathbb{R}\,\ell^2(\mathbb{N}, \mathbb{R})$ equipped with its Borel
$\sigma$-algebra and the Dirac measure $\delta_0$, $Y$ is a nontrivial Suslin space that is
neither first-countable, second-countable, nor metrizable, and the piecewise Carathéodory functional
$(x, \varphi) \mapsto \mathbf{1}_{[0, 1]}(x)\,\varphi(e_0)$ is measurable with respect to
$\mathcal{B}(\mathbb{R}) \otimes \mathrm{eventuallyMeasurableSpace}\,\mathcal{B}(Y)\,
(\mathrm{ae}\,\delta_0)$. -/
theorem measurable_piecewise_weakDual_lp_two_witness :
    let Y := WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    let mY : MeasurableSpace Y := borel Y
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
    let f : ℝ × Y → ℝ := fun p ↦ if p.1 ∈ Set.Icc (0 : ℝ) 1 then p.2 e₀ else 0
    Nontrivial Y ∧ IsSuslinSpace Y ∧ ¬ FirstCountableTopology Y ∧
      ¬ SecondCountableTopology Y ∧ ¬ MetrizableSpace Y ∧
      @Measurable (ℝ × Y) ℝ
        ((inferInstance : MeasurableSpace ℝ).prod
          (eventuallyMeasurableSpace mY (ae (@Measure.dirac Y mY 0))))
        inferInstance f := by
  classical
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let Y := WeakDual ℝ E
  let mY : MeasurableSpace Y := borel Y
  have hmY_borel : @BorelSpace Y _ mY := ⟨rfl⟩
  have hS : IsSuslinSpace Y := isSuslinSpace_weakDual_lp_two
  have hnot_fc : ¬ FirstCountableTopology Y := not_firstCountableTopology_weakDual_lp_two
  have hnot_sc : ¬ SecondCountableTopology Y := fun _ ↦ hnot_fc inferInstance
  have hnot_met : ¬ MetrizableSpace Y := fun _ ↦ hnot_fc inferInstance
  have hnt : Nontrivial Y := by
    refine ⟨⟨0, StrongDual.toWeakDual (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0), fun h0 ↦ ?_⟩⟩
    have heval := congrArg (fun φ : Y ↦ φ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ))) h0
    change (0 : ℝ) = 1 at heval
    exact zero_ne_one heval
  let e₀ : E := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  let f : ℝ × Y → ℝ := fun p ↦ if p.1 ∈ Set.Icc (0 : ℝ) 1 then p.2 e₀ else 0
  have hf_cont : ∀ x : ℝ, Continuous (fun y : Y ↦ f (x, y)) := fun x ↦ by
    dsimp only [f]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simpa [hx] using WeakDual.continuous_eval continuous_id e₀
    · simpa [hx] using (continuous_const : Continuous (fun _ : Y ↦ (0 : ℝ)))
  have hf_meas : ∀ y : Y, Measurable (fun x : ℝ ↦ f (x, y)) := fun y ↦ by
    dsimp only [f]
    exact Measurable.ite measurableSet_Icc measurable_const measurable_const
  let _ : MeasurableSpace Y := mY
  have _ : BorelSpace Y := hmY_borel
  have _ : IsFiniteMeasure (Measure.dirac (0 : Y)) := isFiniteMeasure_dirac
  have hmeas :=
    measurable_suslin_of_continuous_of_measurable (Measure.dirac (0 : Y)) hf_cont hf_meas
  exact ⟨hnt, hS, hnot_fc, hnot_sc, hnot_met, hmeas⟩

/-- **Vitali non-measurability on $\mathbb{R}$**: there exists a subset $V \subseteq [0, 1)$ that is
not Lebesgue null-measurable (`¬ NullMeasurableSet V volume`). -/
theorem exists_not_nullMeasurableSet_volume :
    ∃ V : Set ℝ, ¬ NullMeasurableSet V (volume : Measure ℝ) := by
  classical
  let R : Setoid ℝ :=
    { r := fun x y ↦ ∃ q : ℚ, x - y = q
      iseqv :=
        { refl := fun x ↦ ⟨0, by simp⟩
          symm := fun {x y} ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩
          trans := fun {x y z} ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, by push_cast; linarith⟩ } }
  let rep : Quotient R → ℝ := fun c ↦ Int.fract c.out
  have hrep_mem : ∀ c : Quotient R, rep c ∈ Set.Ico (0 : ℝ) 1 := fun c ↦
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hrep_mk : ∀ c : Quotient R, Quotient.mk R (rep c) = c := fun c ↦ by
    conv_rhs => rw [← Quotient.out_eq c]
    refine Quotient.sound ⟨-⌊c.out⌋, ?_⟩
    have hsum : Int.fract c.out + ⌊c.out⌋ = c.out := Int.fract_add_floor c.out
    push_cast
    linarith
  let V : Set ℝ := Set.range rep
  refine ⟨V, fun hV ↦ ?_⟩
  let Q : Set ℚ := {q : ℚ | (-1 : ℝ) < q ∧ (q : ℝ) < 1}
  let shift : ℚ → Set ℝ := fun q ↦ (fun x : ℝ ↦ (-q : ℝ) + x) ⁻¹' V
  have hshift_eq : ∀ q : ℚ, shift q = ((q : ℝ) + ·) '' V := fun q ↦ by
    ext x
    simp only [shift, mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨(-q : ℝ) + x, hx, by ring⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  have hshift_meas : ∀ q : ℚ, NullMeasurableSet (shift q) (volume : Measure ℝ) := fun q ↦
    hV.preimage (measurePreserving_add_left (volume : Measure ℝ) (-q : ℝ)).quasiMeasurePreserving
  have hshift_vol : ∀ q : ℚ, volume (shift q) = volume V := fun q ↦
    measure_preimage_add (volume : Measure ℝ) (-q : ℝ) V
  have hdisj : Pairwise (Disjoint on fun q : Q ↦ shift q.val) := by
    rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hne
    rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨c₁, hc₁⟩ := hx₁
    obtain ⟨c₂, hc₂⟩ := hx₂
    have hdiff : rep c₁ - rep c₂ = (q₂ - q₁ : ℚ) := by
      push_cast
      linarith
    have hc_eq : c₁ = c₂ := by
      rw [← hrep_mk c₁, ← hrep_mk c₂]
      exact Quotient.sound ⟨q₂ - q₁, hdiff⟩
    have hq_eq : (q₁ : ℝ) = q₂ := by linarith [congrArg rep hc_eq]
    exact hne (Subtype.ext (Rat.cast_injective hq_eq))
  have hsub : (⋃ q : Q, shift q.val) ⊆ Set.Ico (-1 : ℝ) 2 := by
    refine iUnion_subset fun ⟨q, hq_gt, hq_lt⟩ x hx ↦ ?_
    rw [hshift_eq] at hx
    obtain ⟨y, ⟨c, rfl⟩, rfl⟩ := hx
    obtain ⟨hy0, hy1⟩ := hrep_mem c
    exact ⟨by linarith, by linarith⟩
  have hunion_le : volume (⋃ q : Q, shift q.val) ≤ 3 := by
    have hvol : volume (Set.Ico (-1 : ℝ) 2) = 3 := by
      rw [Real.volume_Ico]
      norm_num
    exact (measure_mono hsub).trans_eq hvol
  rw [measure_iUnion₀ (hdisj.mono fun _ _ h ↦ h.aedisjoint)
      (fun q ↦ hshift_meas q.val)] at hunion_le
  simp_rw [hshift_vol] at hunion_le
  have hzero : volume V = 0 := by
    by_contra hne
    have hinf : Infinite Q := by
      refine Infinite.of_injective (fun n : ℕ ↦ ⟨1 / ((n : ℚ) + 2), by
        dsimp only [Q, mem_ofPred_eq]
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hpos_r : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have hlt_r : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
        have hcast : ((1 / ((n : ℚ) + 2) : ℚ) : ℝ) = 1 / ((n : ℝ) + 2) := by
          push_cast
          rfl
        rw [hcast]
        exact ⟨by linarith, hlt_r⟩⟩) fun m n hmn ↦ ?_
      have heq := Subtype.ext_iff.mp hmn
      have hmn' : (m : ℚ) + 2 = n + 2 := by
        have := congrArg Inv.inv heq
        simpa using this
      exact Nat.cast_injective (add_right_cancel hmn')
    have htop : (∑' _ : Q, volume V) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hne
    rw [htop] at hunion_le
    exact ENNReal.not_top_le_coe hunion_le
  have hcov : Set.Ico (0 : ℝ) 1 ⊆ ⋃ q : Q, shift q.val := fun x ⟨hx0, hx1⟩ ↦ by
    let c := Quotient.mk R x
    obtain ⟨q, hq⟩ := Quotient.exact (hrep_mk c).symm
    have hq_mem : q ∈ Q := by
      obtain ⟨hy0, hy1⟩ := hrep_mem c
      have hq' : (q : ℝ) = x - rep c := hq.symm
      exact ⟨by linarith, by linarith⟩
    refine mem_iUnion.mpr ⟨⟨q, hq_mem⟩, ?_⟩
    rw [hshift_eq]
    refine ⟨rep c, mem_range_self c, ?_⟩
    linarith
  have h1_le : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = volume (Set.Ico (0 : ℝ) 1) := by simp [Real.volume_Ico]
      _ ≤ volume (⋃ q : Q, shift q.val) := measure_mono hcov
      _ = ∑' q : Q, volume (shift q.val) :=
          measure_iUnion₀ (hdisj.mono fun _ _ h ↦ h.aedisjoint) (fun q ↦ hshift_meas q.val)
      _ = ∑' _ : Q, (0 : ℝ≥0∞) := tsum_congr fun q ↦ by rw [hshift_vol, hzero]
      _ = 0 := by simp
  exact one_ne_zero (le_antisymm h1_le bot_le)

/-- **Continuity-sharpness counterexample on $\mathbb{R} \times \mathbb{R}$**: when continuity in
the second variable is dropped—even if the function $f : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ remains separately Borel measurable in both coordinates—$f$ can fail to be measurable
with respect to $\mathcal{B}(\mathbb{R}) \otimes \mathrm{eventuallyMeasurableSpace}\,
\mathcal{B}(\mathbb{R})\,(\mathrm{ae}\,\mathrm{Leb})$. -/
theorem exists_separatelyMeasurable_not_measurable_prod_eventuallyMeasurableSpace_volume :
    ∃ f : ℝ × ℝ → ℝ,
      (∀ y : ℝ, Measurable (fun x ↦ f (x, y))) ∧
      (∀ x : ℝ, Measurable (fun y ↦ f (x, y))) ∧
      ¬ @Measurable (ℝ × ℝ) ℝ
        ((inferInstance : MeasurableSpace ℝ).prod
          (eventuallyMeasurableSpace inferInstance (ae (volume : Measure ℝ))))
        inferInstance f := by
  classical
  obtain ⟨V, hV⟩ := exists_not_nullMeasurableSet_volume
  let f : ℝ × ℝ → ℝ := fun p ↦ if p.1 = p.2 ∧ p.2 ∈ V then 1 else 0
  refine ⟨f, fun y ↦ ?_, fun x ↦ ?_, fun hf_meas ↦ hV ?_⟩
  · by_cases hy : y ∈ V
    · have hmeas : Measurable (fun x : ℝ ↦ if x = y then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_eq (a := y)) measurable_const measurable_const
      have heq : (fun x : ℝ ↦ f (x, y)) = fun x : ℝ ↦ if x = y then 1 else 0 := by
        ext x
        simp [f, hy]
      rwa [heq]
    · have heq : (fun x : ℝ ↦ f (x, y)) = fun _ : ℝ ↦ 0 := by
        ext x
        simp [f, hy]
      rw [heq]
      exact measurable_const
  · by_cases hx : x ∈ V
    · have heq : (fun y : ℝ ↦ f (x, y)) = fun y : ℝ ↦ if y = x then 1 else 0 := by
        ext y
        by_cases hyx : y = x
        · simp [f, hyx, hx]
        · simp [f, hyx, Ne.symm hyx]
      rw [heq]
      exact Measurable.ite (measurableSet_eq (a := x)) measurable_const measurable_const
    · have heq : (fun y : ℝ ↦ f (x, y)) = fun _ : ℝ ↦ 0 := by
        ext y
        by_cases hyx : y = x
        · simp [f, hyx, hx]
        · simp [f, Ne.symm hyx]
      rw [heq]
      exact measurable_const
  · let d : ℝ → ℝ × ℝ := fun y ↦ (y, y)
    have hd_meas : @Measurable ℝ (ℝ × ℝ)
        (eventuallyMeasurableSpace inferInstance (ae (volume : Measure ℝ)))
        ((inferInstance : MeasurableSpace ℝ).prod
          (eventuallyMeasurableSpace inferInstance (ae (volume : Measure ℝ))))
        d :=
      (measurable_id.mono le_eventuallyMeasurableSpace le_rfl).prodMk
        (@measurable_id ℝ (eventuallyMeasurableSpace inferInstance (ae (volume : Measure ℝ))))
    have hcomp_meas : @Measurable ℝ ℝ
        (eventuallyMeasurableSpace inferInstance (ae (volume : Measure ℝ)))
        inferInstance (f ∘ d) := hf_meas.comp hd_meas
    have hpre : (f ∘ d) ⁻¹' {1} = V := by
      ext y
      simp [f, d]
    rw [← measurableSet_eventuallyMeasurableSpace_ae_iff (volume : Measure ℝ), ← hpre]
    exact hcomp_meas (measurableSet_singleton 1)

end Witnesses

end MeasureTheory
