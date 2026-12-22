module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.MeasureTheory.Integral.Aumann
public import PaperLib.MeasureTheory.Integral.LyapunovConvexity
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Caratheodory

/-!
# Almost-Everywhere Aumann Integrals, Lyapunov Partitioning, and Richter–Aumann Convexification

Extends `PaperLib.MeasureTheory.Integral.Aumann` and
`PaperLib.MeasureTheory.Integral.LyapunovConvexity` with almost-everywhere integrable selections,
Lindenstrauss's simplex-partition theorem in measurable-partition form on finite atomless measure
spaces, and Richter–Aumann convexity and convex-hull invariance in Lean with standard Lean axioms.

## Main declarations

- Almost-everywhere integrable selections and Aumann integral:
  `MeasureTheory.IsAEIntegrableSelection`, `MeasureTheory.isAEIntegrableSelection_def`,
  `MeasureTheory.isAEIntegrableSelection_iff`, `MeasureTheory.aeAumannIntegral`,
  `MeasureTheory.aeAumannIntegral_def`, `MeasureTheory.mem_aeAumannIntegral_iff`,
  `MeasureTheory.aeAumannIntegral_mono_ae`, `MeasureTheory.aeAumannIntegral_mono`,
  `MeasureTheory.aeAumannIntegral_congr_ae`,
  `MeasureTheory.aumannIntegral_subset_aeAumannIntegral`,
  `MeasureTheory.convex_aeAumannIntegral`,
  `MeasureTheory.aeAumannIntegral_eq_aumannIntegral_of_nonempty`.
- Lindenstrauss's Lyapunov partitioning theorem and Richter–Aumann convexification:
  `MeasureTheory.IsAtomless.exists_measurableSet_setIntegral_eq`,
  `MeasureTheory.IsAtomless.exists_partition_setIntegral_eq`,
  `MeasureTheory.IsAtomless.convex_aeAumannIntegral`,
  `MeasureTheory.IsAtomless.convex_aumannIntegral`,
  `MeasureTheory.IsAtomless.aeAumannIntegral_convexHull_eq`,
  `MeasureTheory.IsAtomless.aumannIntegral_convexHull_eq`.

## References

* Anuj Bhowmik, Jiling Cao, Nicholas C. Yannelis, *Aggregate Preferred Correspondence and the
  Existence of a MREE*, arXiv:1211.0047 (2012) (source licensed under CC BY 3.0).
-/

public section

namespace MeasureTheory

open Filter Function Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-! ### Part 1: Almost-everywhere integrable selections and Aumann integrals -/

section AESelections

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- A $\mu$-almost-everywhere integrable selection of a set-valued map $F : \Omega \to
\mathcal{P}(E)$ is a $\mu$-Bochner integrable function $f : \Omega \to E$ satisfying
$f(\omega) \in F(\omega)$ for $\mu$-almost every $\omega \in \Omega$. -/
@[expose] def IsAEIntegrableSelection (μ : Measure Ω) (F : Ω → Set E) (f : Ω → E) : Prop :=
  Integrable f μ ∧ ∀ᵐ ω ∂μ, f ω ∈ F ω

lemma isAEIntegrableSelection_def (μ : Measure Ω) (F : Ω → Set E) (f : Ω → E) :
    IsAEIntegrableSelection μ F f = (Integrable f μ ∧ ∀ᵐ ω ∂μ, f ω ∈ F ω) := rfl

@[simp, grind =]
lemma isAEIntegrableSelection_iff {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E} :
    IsAEIntegrableSelection μ F f ↔ Integrable f μ ∧ ∀ᵐ ω ∂μ, f ω ∈ F ω := Iff.rfl

/-- Every $\mu$-almost-everywhere integrable selection is Bochner integrable. -/
lemma IsAEIntegrableSelection.integrable {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E}
    (hf : IsAEIntegrableSelection μ F f) : Integrable f μ := hf.1

/-- Every $\mu$-almost-everywhere integrable selection belongs to $F(\omega)$ $\mu$-almost
everywhere. -/
lemma IsAEIntegrableSelection.ae_mem {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E}
    (hf : IsAEIntegrableSelection μ F f) : ∀ᵐ ω ∂μ, f ω ∈ F ω := hf.2

/-- Almost-everywhere fiber inclusion preserves $\mu$-almost-everywhere integrable selections. -/
lemma IsAEIntegrableSelection.mono_ae {μ : Measure Ω} {F₁ F₂ : Ω → Set E} {f : Ω → E}
    (hf : IsAEIntegrableSelection μ F₁ f) (hsub : ∀ᵐ ω ∂μ, F₁ ω ⊆ F₂ ω) :
    IsAEIntegrableSelection μ F₂ f :=
  ⟨hf.1, hf.2.and hsub |>.mono fun _ ⟨h₁, h₂⟩ ↦ h₂ h₁⟩

/-- Pointwise fiber inclusion preserves $\mu$-almost-everywhere integrable selections. -/
lemma IsAEIntegrableSelection.mono {μ : Measure Ω} {F₁ F₂ : Ω → Set E} {f : Ω → E}
    (hf : IsAEIntegrableSelection μ F₁ f) (hsub : ∀ ω, F₁ ω ⊆ F₂ ω) :
    IsAEIntegrableSelection μ F₂ f :=
  hf.mono_ae (.of_forall hsub)

/-- Almost-everywhere equality of functions preserves `IsAEIntegrableSelection`. -/
lemma IsAEIntegrableSelection.congr {μ : Measure Ω} {F : Ω → Set E} {f g : Ω → E}
    (hf : IsAEIntegrableSelection μ F f) (hfg : f =ᵐ[μ] g) :
    IsAEIntegrableSelection μ F g :=
  ⟨hf.1.congr hfg, hf.2.and hfg |>.mono fun _ ⟨hmem, heq⟩ ↦ heq ▸ hmem⟩

/-- Every everywhere integrable selection is a $\mu$-almost-everywhere integrable selection. -/
lemma IsIntegrableSelection.isAEIntegrableSelection {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E}
    (hf : IsIntegrableSelection μ F f) : IsAEIntegrableSelection μ F f := by
  rcases isIntegrableSelection_iff.mp hf with ⟨hint, hmem⟩
  exact ⟨hint, .of_forall hmem⟩

end AESelections

section AEAumannIntegral

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **almost-everywhere Aumann integral** $\int_\Omega^{\mathrm{ae}} F\,d\mu$ of a set-valued
map $F : \Omega \to \mathcal{P}(E)$, defined as the set of Bochner integrals of all
$\mu$-almost-everywhere integrable selections of $F$. -/
@[expose] def aeAumannIntegral (μ : Measure Ω) (F : Ω → Set E) : Set E :=
  {y | ∃ f, IsAEIntegrableSelection μ F f ∧ (∫ ω, f ω ∂μ) = y}

lemma aeAumannIntegral_def (μ : Measure Ω) (F : Ω → Set E) :
    aeAumannIntegral μ F = {y | ∃ f, IsAEIntegrableSelection μ F f ∧ (∫ ω, f ω ∂μ) = y} := rfl

@[simp, grind =]
lemma mem_aeAumannIntegral_iff {μ : Measure Ω} {F : Ω → Set E} {y : E} :
    y ∈ aeAumannIntegral μ F ↔ ∃ f, IsAEIntegrableSelection μ F f ∧ (∫ ω, f ω ∂μ) = y := Iff.rfl

/-- Almost-everywhere fiber inclusion implies inclusion of almost-everywhere Aumann integrals. -/
theorem aeAumannIntegral_mono_ae {μ : Measure Ω} {F₁ F₂ : Ω → Set E}
    (h : ∀ᵐ ω ∂μ, F₁ ω ⊆ F₂ ω) :
    aeAumannIntegral μ F₁ ⊆ aeAumannIntegral μ F₂ := by
  rintro y ⟨f, hf, rfl⟩
  exact ⟨f, hf.mono_ae h, rfl⟩

/-- Pointwise fiber inclusion implies inclusion of almost-everywhere Aumann integrals. -/
theorem aeAumannIntegral_mono {μ : Measure Ω} {F₁ F₂ : Ω → Set E}
    (h : ∀ ω, F₁ ω ⊆ F₂ ω) :
    aeAumannIntegral μ F₁ ⊆ aeAumannIntegral μ F₂ :=
  aeAumannIntegral_mono_ae (.of_forall h)

/-- Almost-everywhere equal set-valued maps have identical almost-everywhere Aumann integrals. -/
theorem aeAumannIntegral_congr_ae {μ : Measure Ω} {F₁ F₂ : Ω → Set E}
    (h : ∀ᵐ ω ∂μ, F₁ ω = F₂ ω) :
    aeAumannIntegral μ F₁ = aeAumannIntegral μ F₂ :=
  Subset.antisymm
    (aeAumannIntegral_mono_ae (h.mono fun _ heq ↦ heq.subset))
    (aeAumannIntegral_mono_ae (h.mono fun _ heq ↦ heq.symm.subset))

/-- The everywhere Aumann integral is always contained in the almost-everywhere Aumann integral. -/
theorem aumannIntegral_subset_aeAumannIntegral {μ : Measure Ω} {F : Ω → Set E} :
    aumannIntegral μ F ⊆ aeAumannIntegral μ F := by
  intro y hy
  rcases mem_aumannIntegral_iff.mp hy with ⟨f, hf, rfl⟩
  exact ⟨f, hf.isAEIntegrableSelection, rfl⟩

/-- If $F(\omega)$ is convex for $\mu$-almost every $\omega$, then $\int_\Omega^{\mathrm{ae}}
F\,d\mu$ is convex. -/
theorem convex_aeAumannIntegral {μ : Measure Ω} {F : Ω → Set E}
    (hF : ∀ᵐ ω ∂μ, Convex ℝ (F ω)) :
    Convex ℝ (aeAumannIntegral μ F) := by
  rintro y₁ ⟨f₁, ⟨hf₁, hmem₁⟩, rfl⟩ y₂ ⟨f₂, ⟨hf₂, hmem₂⟩, rfl⟩ a b ha hb hab
  have ha₁ : Integrable (fun ω ↦ a • f₁ ω) μ := hf₁.smul a
  have hb₂ : Integrable (fun ω ↦ b • f₂ ω) μ := hf₂.smul b
  refine ⟨fun ω ↦ a • f₁ ω + b • f₂ ω, ⟨ha₁.add hb₂, ?_⟩, ?_⟩
  · filter_upwards [hF, hmem₁, hmem₂] with ω hconv h₁ h₂
    exact hconv h₁ h₂ ha hb hab
  · rw [integral_add ha₁ hb₂, integral_smul, integral_smul]

/-- When every fiber $F(\omega)$ is nonempty, modifying any almost-everywhere integrable selection
on the $\mu$-null set where it leaves $F$ yields exact equality
$\int_\Omega^{\mathrm{ae}} F\,d\mu = \int_\Omega F\,d\mu$. -/
theorem aeAumannIntegral_eq_aumannIntegral_of_nonempty {μ : Measure Ω} {F : Ω → Set E}
    (hF : ∀ ω, (F ω).Nonempty) :
    aeAumannIntegral μ F = aumannIntegral μ F := by
  classical
  refine Subset.antisymm ?_ aumannIntegral_subset_aeAumannIntegral
  rintro y ⟨f, ⟨hf, hmem⟩, rfl⟩
  let f' : Ω → E := fun ω ↦ if f ω ∈ F ω then f ω else (hF ω).some
  have hfg : f =ᵐ[μ] f' := hmem.mono fun ω hω ↦ (ite_eq_left_iff.mpr fun hc ↦ absurd hω hc).symm
  rw [mem_aumannIntegral_iff]
  refine ⟨f', isIntegrableSelection_iff.mpr ⟨hf.congr hfg, fun ω ↦ ?_⟩,
    integral_congr_ae hfg.symm⟩
  dsimp only [f']
  split_ifs with hω
  · exact hω
  · exact (hF ω).some_mem

end AEAumannIntegral

/-! ### Part 2: Lindenstrauss's Lyapunov partitioning theorem and Richter–Aumann convexity -/

section LyapunovAndRichterAumann

private lemma integrable_pi_of_forall {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {g : Ω → ι → E}
    (hg : ∀ i, Integrable (fun ω ↦ g ω i) μ) :
    Integrable g μ := by
  classical
  have h_eq : g = fun ω ↦ ∑ i : ι, ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i (g ω i) := by
    ext ω j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h_eq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i).integrable_comp (hg i)

/-- **Lindenstrauss's (1966) Lyapunov theorem (single-weight indicator form)**: on a finite
atomless measure space $(\Omega, \Sigma, \mu)$ and a finite-dimensional real normed space $E$, for
every $\mu$-integrable map $f : \Omega \to E$ and every $\mu$-almost-everywhere strongly measurable
weight $w : \Omega \to \mathbb{R}$ taking values $\mu$-almost everywhere in $[0, 1]$, there exists
a measurable set $A \subseteq \Omega$ with $\int_A f\,d\mu = \int_\Omega w(\omega) f(\omega)\,d\mu$.
-/
theorem IsAtomless.exists_measurableSet_setIntegral_eq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Ω → E} (hf : Integrable f μ) {w : Ω → ℝ}
    (hw_meas : AEStronglyMeasurable w μ) (hw_mem : ∀ᵐ ω ∂μ, w ω ∈ Icc (0 : ℝ) 1) :
    ∃ A : Set Ω, MeasurableSet A ∧ (∫ ω in A, f ω ∂μ) = ∫ ω, w ω • f ω ∂μ := by
  classical
  let wm : Ω → ℝ := fun ω ↦ max 0 (min 1 (hw_meas.mk w ω))
  have hwm_meas : Measurable wm :=
    measurable_const.max (measurable_const.min hw_meas.stronglyMeasurable_mk.measurable)
  have hwm_Icc : ∀ ω, wm ω ∈ Icc (0 : ℝ) 1 := fun ω ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hwm_ae : w =ᵐ[μ] wm := by
    filter_upwards [hw_meas.ae_eq_mk, hw_mem] with ω hmk hmem
    dsimp only [wm]
    rw [← hmk, min_eq_right hmem.2, max_eq_right hmem.1]
  let v : Fin 2 → Ω → E := ![f, fun _ ↦ 0]
  have hv : ∀ j : Fin 2, Integrable (v j) μ := fun j ↦ by
    fin_cases j
    · exact hf
    · exact integrable_zero Ω E μ
  let lam : Ω → Fin 2 → ℝ := fun ω ↦ ![wm ω, 1 - wm ω]
  have hlam_meas : Measurable lam :=
    measurable_pi_iff.mpr fun j ↦ by
      fin_cases j
      · exact hwm_meas
      · exact measurable_const.sub hwm_meas
  have hlam_nn : ∀ ω (j : Fin 2), 0 ≤ lam ω j := fun ω j ↦ by
    fin_cases j
    · exact (hwm_Icc ω).1
    · exact sub_nonneg.mpr (hwm_Icc ω).2
  have hlam_sum : ∀ ω, ∑ j : Fin 2, lam ω j = 1 := fun ω ↦ by
    simp [lam, Fin.sum_univ_two]
  obtain ⟨ι, hι_meas, _, hι_eq⟩ :=
    exists_measurable_simplex_partition_integral_eq μ v hv hlam_meas hlam_nn hlam_sum
  let A : Set Ω := ι ⁻¹' {0}
  have hA_meas : MeasurableSet A := hι_meas (measurableSet_singleton 0)
  refine ⟨A, hA_meas, ?_⟩
  have hv_ind : (fun ω ↦ v (ι ω) ω) = A.indicator f := by
    ext ω
    by_cases hω : ω ∈ A
    · have h0 : ι ω = 0 := hω
      simp [A, hω, h0, v]
    · have h1 : ι ω = 1 :=
        match h : ι ω with
        | ⟨0, _⟩ => False.elim (hω h)
        | ⟨1, _⟩ => rfl
      simp [A, hω, h1, v]
  have hlam_ae : (fun ω ↦ ∑ j : Fin 2, lam ω j • v j ω) =ᵐ[μ] fun ω ↦ w ω • f ω := by
    filter_upwards [hwm_ae] with ω hω
    simp [lam, Fin.sum_univ_two, v, hω]
  rw [hv_ind, integral_indicator hA_meas] at hι_eq
  exact hι_eq.trans (integral_congr_ae hlam_ae)

/-- **Lindenstrauss's (1966) Lyapunov theorem (finite simplex-partition form)**: on a finite
atomless measure space $(\Omega, \Sigma, \mu)$ and a finite-dimensional real normed space $E$, for
any $m \ge 1$ (`[NeZero m]`), any $\mu$-integrable maps $f : \mathrm{Fin}\,m \to \Omega \to E$, and
any $\mu$-almost-everywhere strongly measurable nonnegative weights $w : \mathrm{Fin}\,m \to \Omega
\to \mathbb{R}$ summing $\mu$-almost everywhere to $1$, there exists a measurable partition
$A : \mathrm{Fin}\,m \to \mathcal{P}(\Omega)$ of $\Omega$ such that $\int_{A_i} f_j\,d\mu =
\int_\Omega w_i f_j\,d\mu$ for all $i, j$, and in particular
$\int_\Omega \bigl(\sum_i \mathbf{1}_{A_i} f_i\bigr)\,d\mu = \sum_i \int_\Omega w_i f_i\,d\mu$. -/
theorem IsAtomless.exists_partition_setIntegral_eq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} [NeZero m] {f : Fin m → Ω → E} (hf : ∀ j, Integrable (f j) μ)
    {w : Fin m → Ω → ℝ} (hw_meas : ∀ i, AEStronglyMeasurable (w i) μ)
    (hw_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω) (hw_sum : ∀ᵐ ω ∂μ, ∑ i, w i ω = 1) :
    ∃ A : Fin m → Set Ω,
      (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ ∧
        (∀ i j, (∫ ω in A i, f j ω ∂μ) = ∫ ω, w i ω • f j ω ∂μ) ∧
        (∫ ω, (∑ i, (A i).indicator (f i) ω) ∂μ) = ∑ i, ∫ ω, w i ω • f i ω ∂μ := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  let wm : Fin (k + 1) → Ω → ℝ := fun i ↦ (hw_meas i).mk (w i)
  have hwm_meas : ∀ i, Measurable (wm i) := fun i ↦ (hw_meas i).stronglyMeasurable_mk.measurable
  have hwm_ae : ∀ i, w i =ᵐ[μ] wm i := fun i ↦ (hw_meas i).ae_eq_mk
  let posPart : Fin (k + 1) → Ω → ℝ := fun i ω ↦ max 0 (wm i ω)
  have hpos_meas : ∀ i, Measurable (posPart i) := fun i ↦ measurable_const.max (hwm_meas i)
  let sumPos : Ω → ℝ := fun ω ↦ ∑ i : Fin (k + 1), posPart i ω
  have hsum_meas : Measurable sumPos :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hpos_meas i
  let lam : Ω → Fin (k + 1) → ℝ := fun ω i ↦
    if 0 < sumPos ω then posPart i ω / sumPos ω else if i = 0 then 1 else 0
  have hlam_meas : Measurable lam :=
    measurable_pi_iff.mpr fun i ↦
      Measurable.ite (measurableSet_lt measurable_const hsum_meas)
        ((hpos_meas i).div hsum_meas) measurable_const
  have hlam_nn : ∀ ω i, 0 ≤ lam ω i := fun ω i ↦ by
    dsimp only [lam]
    split_ifs with hpos hi0
    · exact div_nonneg (le_max_left _ _) hpos.le
    · exact zero_le_one
    · exact le_rfl
  have hlam_sum : ∀ ω, ∑ i : Fin (k + 1), lam ω i = 1 := fun ω ↦ by
    dsimp only [lam]
    split_ifs with hpos
    · rw [← Finset.sum_div]
      exact div_self hpos.ne'
    · simp
  have hlam_ae : ∀ i, (fun ω ↦ lam ω i) =ᵐ[μ] w i := fun i ↦ by
    filter_upwards [eventually_all.mpr hwm_ae, eventually_all.mpr hw_nn, hw_sum]
      with ω heq hnn hsum
    have hpos_eq : ∀ l, posPart l ω = w l ω := fun l ↦ by
      dsimp only [posPart]
      rw [← heq l, max_eq_right (hnn l)]
    have hsum_eq : sumPos ω = 1 := by
      simp only [sumPos, hpos_eq, hsum]
    dsimp only [lam]
    rw [hsum_eq, ite_eq_left_iff.mpr fun hc ↦ absurd zero_lt_one hc, div_one, hpos_eq i]
  let M := Fin (k + 1) → Fin (k + 1) → E
  let V : Fin (k + 1) → Ω → M := fun i ω i' j ↦ if i' = i then f j ω else 0
  have hV_int : ∀ i, Integrable (V i) μ := fun i ↦
    integrable_pi_of_forall fun i' ↦ integrable_pi_of_forall fun j ↦ by
      by_cases h : i' = i
      · simp only [V, h, ↓reduceIte]; exact hf j
      · simp only [V, h, ↓reduceIte]; exact integrable_zero Ω E μ
  obtain ⟨ι, hι_meas, _, hι_eq⟩ :=
    exists_measurable_simplex_partition_integral_eq μ V hV_int hlam_meas hlam_nn hlam_sum
  let A : Fin (k + 1) → Set Ω := fun i ↦ ι ⁻¹' {i}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ hι_meas (measurableSet_singleton i)
  have hA_disj : Pairwise (Disjoint on A) := fun i₁ i₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hA_univ : (⋃ i, A i) = univ := by
    ext ω
    simp [A]
  have hA_eq : ∀ i j, (∫ ω in A i, f j ω ∂μ) = ∫ ω, w i ω • f j ω ∂μ := by
    intro i j
    let π : M →L[ℝ] E :=
      (ContinuousLinearMap.proj (R := ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ Fin (k + 1) → E) i)
    have h_sel_int : Integrable (fun ω ↦ V (ι ω) ω) μ := by
      have h_eq : (fun ω ↦ V (ι ω) ω) =
          fun ω ↦ ∑ l : Fin (k + 1), (A l).indicator (V l) ω := by
        ext ω i' j'
        have hsum_single : ∀ l : Fin (k + 1),
            ((A l).indicator (V l) ω) i' j' = if ι ω = l then V l ω i' j' else 0 := fun l ↦ by
          by_cases hl : ι ω = l
          · have hω : ω ∈ A l := hl
            rw [indicator_of_mem hω, ite_eq_left_iff.mpr fun h ↦ absurd hl h]
          · have hω : ω ∉ A l := hl
            rw [indicator_of_notMem hω, ite_eq_right_iff.mpr fun h ↦ absurd h hl]
            rfl
        dsimp only [M]
        simp [Finset.sum_apply, hsum_single]
      rw [h_eq]
      exact integrable_finsetSum Finset.univ fun l _ ↦ (hV_int l).indicator (hA_meas l)
    have h_lam_int : Integrable (fun ω ↦ ∑ l : Fin (k + 1), lam ω l • V l ω) μ := by
      refine integrable_finsetSum Finset.univ fun l _ ↦ ?_
      refine (hV_int l).bdd_smul 1 ((measurable_pi_apply l).comp hlam_meas).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (hlam_nn ω l)]
      exact (Finset.single_le_sum (fun l' _ ↦ hlam_nn ω l') (Finset.mem_univ l)).trans_eq
        (hlam_sum ω)
    have hproj := congrArg π hι_eq
    rw [← ContinuousLinearMap.integral_comp_comm π h_sel_int,
      ← ContinuousLinearMap.integral_comp_comm π h_lam_int] at hproj
    have hlhs : (fun ω ↦ π (V (ι ω) ω)) = (A i).indicator (f j) := by
      ext ω
      change (if i = ι ω then f j ω else 0) = (A i).indicator (f j) ω
      by_cases hω : ω ∈ A i
      · have hi : ι ω = i := hω
        rw [hi, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, indicator_of_mem hω]
      · have hi : i ≠ ι ω := fun h ↦ hω h.symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, indicator_of_notMem hω]
    have hrhs : (fun ω ↦ π (∑ l : Fin (k + 1), lam ω l • V l ω)) =ᵐ[μ]
        fun ω ↦ w i ω • f j ω := by
      filter_upwards [hlam_ae i] with ω hω
      rw [map_sum]
      have hterm : ∀ l : Fin (k + 1),
          π (lam ω l • V l ω) = if l = i then w i ω • f j ω else 0 := fun l ↦ by
        rw [map_smul]
        change lam ω l • (if i = l then f j ω else 0) = _
        by_cases hl : l = i
        · subst hl
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hω]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hl, smul_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h hl]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hlhs, integral_indicator (hA_meas i)] at hproj
    exact hproj.trans (integral_congr_ae hrhs)
  refine ⟨A, hA_meas, hA_disj, hA_univ, hA_eq, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hf i).indicator (hA_meas i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hA_meas i), hA_eq i i]

/-- **Richter–Aumann convexity theorem** (`aeAumannIntegral` form): on a finite atomless measure
space and a finite-dimensional real normed space $E$, the almost-everywhere Aumann integral
$\int_\Omega^{\mathrm{ae}} F\,d\mu$ is convex for **every** set-valued map $F : \Omega \to
\mathcal{P}(E)$ (without assuming convexity, closedness, or measurability of $F$). -/
theorem IsAtomless.convex_aeAumannIntegral {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Ω → Set E) :
    Convex ℝ (aeAumannIntegral μ F) := by
  let _ := ‹IsFiniteMeasure μ›
  rintro y₁ ⟨f₁, ⟨hf₁, hmem₁⟩, rfl⟩ y₂ ⟨f₂, ⟨hf₂, hmem₂⟩, rfl⟩ a b ha hb hab
  let F' : Ω → Set E := fun ω ↦ {f₁ ω, f₂ ω}
  have hy₁ : (∫ ω, f₁ ω ∂μ) ∈ aumannIntegral μ F' := ⟨f₁, ⟨hf₁, fun _ ↦ Or.inl rfl⟩, rfl⟩
  have hy₂ : (∫ ω, f₂ ω ∂μ) ∈ aumannIntegral μ F' := ⟨f₂, ⟨hf₂, fun _ ↦ Or.inr rfl⟩, rfl⟩
  have hsub : aumannIntegral μ F' ⊆ aeAumannIntegral μ F := by
    refine aumannIntegral_subset_aeAumannIntegral.trans (aeAumannIntegral_mono_ae ?_)
    filter_upwards [hmem₁, hmem₂] with ω h₁ h₂ x hx
    rcases hx with rfl | rfl <;> assumption
  exact hsub (convex_aumannIntegral_of_isAtomless μ F' hy₁ hy₂ ha hb hab)

/-- **Richter–Aumann convexity theorem** (`aumannIntegral` form): on a finite atomless measure
space and a finite-dimensional real normed space $E$, the global Aumann integral $\int_\Omega
F\,d\mu$ is convex for **every** set-valued map $F : \Omega \to \mathcal{P}(E)$. -/
theorem IsAtomless.convex_aumannIntegral {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Ω → Set E) :
    Convex ℝ (aumannIntegral μ F) :=
  let _ := ‹IsFiniteMeasure μ›
  convex_aumannIntegral_of_isAtomless μ F

/-- Taking fibrewise closures preserves Effros measurability. -/
lemma IsEffrosMeasurable.closure {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    {F : Ω → Set Y} (hF : IsEffrosMeasurable F) :
    IsEffrosMeasurable (fun ω ↦ _root_.closure (F ω)) := by
  intro U hU
  have heq : SetValuedMap.preimage (fun ω ↦ _root_.closure (F ω)) U =
      SetValuedMap.preimage F U := by
    ext ω
    simp [closure_inter_open_nonempty_iff hU]
  rw [heq]
  exact hF U hU

private lemma exists_caratheodory_fin_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (z : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, w i ∈ Icc (0 : ℝ) 1) ∧ (∑ i, w i = 1) ∧ (∀ i, z i ∈ s) ∧ ∑ i, w i • z i = x := by
  classical
  let m := Module.finrank ℝ E + 1
  obtain ⟨ι, _, z₀, w₀, hzs, hz_ind, hw₀_pos, hw₀_sum, rfl⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    simp [not_nonempty_iff.mp h] at hw₀_sum
  have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact hz_ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hw₀_le : ∀ i : ι, w₀ i ≤ 1 := fun i ↦
    hw₀_sum ▸ Finset.single_le_sum (fun j _ ↦ (hw₀_pos j).le) (Finset.mem_univ i)
  refine ⟨Function.extend emb w₀ 0, Function.extend emb z₀ fun _ ↦ z₀ i₀,
    fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [emb.injective.extend_apply]
      exact ⟨(hw₀_pos i).le, hw₀_le i⟩
    · rw [Function.extend_apply' _ _ _ hj]
      exact ⟨le_rfl, zero_le_one⟩
  · rw [← hw₀_sum]
    exact (Fintype.sum_of_injective emb emb.injective w₀ (Function.extend emb w₀ 0)
      (fun j hj ↦ Function.extend_apply' w₀ (0 : Fin m → ℝ) j hj)
      fun i ↦ (emb.injective.extend_apply w₀ 0 i).symm).symm
  · by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [emb.injective.extend_apply]
      exact hzs (mem_range_self i)
    · rw [Function.extend_apply' _ _ _ hj]
      exact hzs (mem_range_self i₀)
  · exact (Fintype.sum_of_injective emb emb.injective (fun i ↦ w₀ i • z₀ i)
      (fun j ↦ Function.extend emb w₀ 0 j • Function.extend emb z₀ (fun _ ↦ z₀ i₀) j)
      (fun j hj ↦ by
        simp only [Function.extend_apply' w₀ (0 : Fin m → ℝ) j hj, Pi.zero_apply, zero_smul])
      fun i ↦ by simp only [emb.injective.extend_apply]).symm

/-- **Richter–Aumann convexification theorem** (`aeAumannIntegral` form): on a finite atomless
measure space $(\Omega, \Sigma, \mu)$ and a finite-dimensional real normed space $E$, if
$F : \Omega \to \mathcal{P}(E)$ is Effros measurable, $\mu$-almost-everywhere closed-valued, and
integrably bounded, then
$\int_\Omega^{\mathrm{ae}} \mathrm{conv}(F(\omega))\,d\mu(\omega) =
\int_\Omega^{\mathrm{ae}} F\,d\mu$. -/
theorem IsAtomless.aeAumannIntegral_convexHull_eq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → Set E} (hclosed : ∀ᵐ ω ∂μ, IsClosed (F ω)) (hmeas : IsEffrosMeasurable F)
    (hbdd : ∃ ξ : Ω → ℝ, Integrable ξ μ ∧ ∀ᵐ ω ∂μ, ∀ y ∈ F ω, ‖y‖ ≤ ξ ω) :
    aeAumannIntegral μ (fun ω ↦ convexHull ℝ (F ω)) = aeAumannIntegral μ F := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let Fc : Ω → Set E := fun ω ↦ closure (F ω)
  have hFc_eq : ∀ᵐ ω ∂μ, Fc ω = F ω := hclosed.mono fun _ h ↦ h.closure_eq
  rw [← aeAumannIntegral_congr_ae hFc_eq,
    ← aeAumannIntegral_congr_ae (hFc_eq.mono fun ω h ↦ congrArg (convexHull ℝ) h)]
  refine Subset.antisymm ?_ (aeAumannIntegral_mono fun ω ↦ subset_convexHull ℝ (Fc ω))
  obtain ⟨ξ, hξ_int, hξ_le⟩ := hbdd
  have hFc_le : ∀ᵐ ω ∂μ, ∀ y ∈ Fc ω, ‖y‖ ≤ ξ ω := by
    filter_upwards [hFc_eq, hξ_le] with ω heq hle y hy
    exact hle y (heq ▸ hy)
  have hFc_graph : MeasurableSet (SetValuedMap.graph Fc) :=
    hmeas.closure.measurableSet_graph fun _ ↦ isClosed_closure
  rintro y ⟨f, ⟨hf_int, hf_mem⟩, rfl⟩
  let fm : Ω → E := hf_int.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm_ae : f =ᵐ[μ] fm := hf_int.aestronglyMeasurable.ae_eq_mk
  let m := Module.finrank ℝ E + 1
  let Φ : Ω → Set ((Fin m → ℝ) × (Fin m → E)) := fun ω ↦
    {p : (Fin m → ℝ) × (Fin m → E) | (∀ i, p.1 i ∈ Icc (0 : ℝ) 1) ∧ (∑ i, p.1 i = 1) ∧
      (∀ i, p.2 i ∈ Fc ω) ∧ ∑ i, p.1 i • p.2 i = fm ω}
  have hΦ_graph : MeasurableSet (SetValuedMap.graph Φ) := by
    have hS₁ : IsClosed {p : (Fin m → ℝ) × (Fin m → E) | ∀ i, p.1 i ∈ Icc (0 : ℝ) 1} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_Icc.preimage
        ((continuous_apply i).comp continuous_fst)
    have hS₂ : IsClosed {p : (Fin m → ℝ) × (Fin m → E) | ∑ i, p.1 i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    let evalSum : Ω × ((Fin m → ℝ) × (Fin m → E)) → E × E :=
      fun q ↦ (∑ i, q.2.1 i • q.2.2 i, fm q.1)
    have h_sum_meas : Measurable evalSum := by fun_prop
    have heq : SetValuedMap.graph Φ =
        (univ ×ˢ {p : (Fin m → ℝ) × (Fin m → E) | ∀ i, p.1 i ∈ Icc (0 : ℝ) 1}) ∩
        (univ ×ˢ {p : (Fin m → ℝ) × (Fin m → E) | ∑ i, p.1 i = 1}) ∩
        (⋂ i : Fin m,
          (fun q : Ω × ((Fin m → ℝ) × (Fin m → E)) ↦ (q.1, q.2.2 i)) ⁻¹' SetValuedMap.graph Fc) ∩
        (evalSum ⁻¹' Set.diagonal E) := by
      ext ⟨ω, p⟩
      simp [Φ, evalSum, SetValuedMap.mem_graph_iff, and_assoc]
    rw [heq]
    refine (((MeasurableSet.univ.prod hS₁.measurableSet).inter
      (MeasurableSet.univ.prod hS₂.measurableSet)).inter ?_).inter
      (h_sum_meas isClosed_diagonal.measurableSet)
    exact MeasurableSet.iInter fun i ↦
      (by fun_prop : Measurable fun q : Ω × ((Fin m → ℝ) × (Fin m → E)) ↦ (q.1, q.2.2 i))
        hFc_graph
  have hΦ_ne : ∀ᵐ ω ∂μ, (Φ ω).Nonempty := by
    filter_upwards [hf_mem, hfm_ae] with ω hmem heq
    obtain ⟨w, z, hw_Icc, hw_sum, hz_mem, hz_sum⟩ :=
      exists_caratheodory_fin_succ (heq ▸ hmem)
    exact ⟨(w, z), hw_Icc, hw_sum, hz_mem, hz_sum⟩
  obtain ⟨sel, hsel_meas, hsel_ae⟩ := exists_measurable_ae_mem_of_measurableSet_graph μ hΦ_graph
    hΦ_ne
  let w : Fin m → Ω → ℝ := fun i ω ↦ (sel ω).1 i
  let z : Fin m → Ω → E := fun i ω ↦ (sel ω).2 i
  have hw_meas : ∀ i, AEStronglyMeasurable (w i) μ := fun i ↦
    (by fun_prop : Measurable (w i)).aestronglyMeasurable
  have hz_meas : ∀ i, AEStronglyMeasurable (z i) μ := fun i ↦
    (by fun_prop : Measurable (z i)).stronglyMeasurable.aestronglyMeasurable
  have hz_int : ∀ i, Integrable (z i) μ := by
    intro i
    refine hξ_int.mono' (hz_meas i) ?_
    filter_upwards [hsel_ae, hFc_le] with ω hsel_ω hle
    exact hle (z i ω) (hsel_ω.2.2.1 i)
  have hw_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω := fun i ↦ hsel_ae.mono fun ω h ↦ (h.1 i).1
  have hw_sum : ∀ᵐ ω ∂μ, ∑ i, w i ω = 1 := hsel_ae.mono fun ω h ↦ h.2.1
  obtain ⟨A, hA_meas, hA_disj, hA_univ, _, hA_sum_eq⟩ :=
    IsAtomless.exists_partition_setIntegral_eq hz_int hw_meas hw_nn hw_sum
  let g : Ω → E := fun ω ↦ ∑ i, (A i).indicator (z i) ω
  have hg_int : Integrable g μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hz_int i).indicator (hA_meas i)
  refine ⟨g, ⟨hg_int, ?_⟩, ?_⟩
  · filter_upwards [hsel_ae] with ω hsel_ω
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hA_univ.symm ▸ mem_univ ω)
    have h_single : g ω = z i₀ ω := by
      dsimp only [g]
      rw [Finset.sum_eq_single i₀]
      · exact indicator_of_mem hi₀ _
      · intro i _ hne
        exact indicator_of_notMem (disjoint_left.mp (hA_disj hne.symm) hi₀) _
      · intro habs; exact absurd (Finset.mem_univ i₀) habs
    rw [h_single]
    exact hsel_ω.2.2.1 i₀
  · rw [hA_sum_eq]
    have hwz_int : ∀ i, Integrable (fun ω ↦ w i ω • z i ω) μ := by
      intro i
      refine (hz_int i).norm.mono' ((hw_meas i).smul (hz_meas i)) ?_
      filter_upwards [hsel_ae] with ω h
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.1 i).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h.1 i).2
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hwz_int i]
    refine integral_congr_ae ?_
    filter_upwards [hsel_ae, hfm_ae] with ω h heq
    exact h.2.2.2.trans heq.symm

/-- **Richter–Aumann convexification theorem** (`aumannIntegral` form): under the hypotheses of
`IsAtomless.aeAumannIntegral_convexHull_eq`, if every fiber $F(\omega)$ is nonempty, then
$\int_\Omega \mathrm{conv}(F(\omega))\,d\mu(\omega) = \int_\Omega F\,d\mu$. -/
theorem IsAtomless.aumannIntegral_convexHull_eq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → Set E} (hne : ∀ ω, (F ω).Nonempty) (hclosed : ∀ᵐ ω ∂μ, IsClosed (F ω))
    (hmeas : IsEffrosMeasurable F)
    (hbdd : ∃ ξ : Ω → ℝ, Integrable ξ μ ∧ ∀ᵐ ω ∂μ, ∀ y ∈ F ω, ‖y‖ ≤ ξ ω) :
    aumannIntegral μ (fun ω ↦ convexHull ℝ (F ω)) = aumannIntegral μ F := by
  rw [← aeAumannIntegral_eq_aumannIntegral_of_nonempty fun ω ↦ (hne ω).convexHull,
    ← aeAumannIntegral_eq_aumannIntegral_of_nonempty hne]
  exact IsAtomless.aeAumannIntegral_convexHull_eq hclosed hmeas hbdd

end LyapunovAndRichterAumann

end MeasureTheory
