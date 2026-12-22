module

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import PaperLib.MeasureTheory.Constructions.MeasurableProjection
public import PaperLib.MeasureTheory.Integral.Aumann
public import PaperLib.MeasureTheory.Integral.LyapunovConvexity
public import PaperLib.MeasureTheory.Measure.Atomless

import PaperLib.MeasureTheory.Constructions.UscMaximumSelection
import PaperLib.MeasureTheory.Integral.AumannCompact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Aumann Integrability, Atomless Compactness, and Normal-Integrand Selection

Extends `PaperLib.MeasureTheory.Integral.Aumann`,
`PaperLib.MeasureTheory.Integral.LyapunovConvexity`, and
`PaperLib.MeasureTheory.Integral.AumannCompact` with:

1. **Almost-everywhere congruence of Aumann integrals and null-Effros regularization**:
   almost-everywhere inclusion and equality invariance of global and set Aumann integrals
   (`MeasureTheory.aumannIntegral_mono_ae`, `MeasureTheory.aumannIntegral_congr_ae`,
   `MeasureTheory.setAumannIntegral_congr_ae`), extraction of a single measurable null set outside
   which all open lower-inverse preimages of a null-Effros-measurable multifunction into a
   second-countable space become strictly measurable
   (`MeasureTheory.exists_measurableSet_null_sdiff_preimage_measurableSet`,
   `MeasureTheory.exists_isEffrosMeasurable_ae_eq_of_nullMeasurableSet_preimage`), and measurable /
   a.e.-measurable selection into Polish Borel spaces
   (`MeasureTheory.exists_measurable_ae_mem_of_nullMeasurableSet_preimage`,
   `MeasureTheory.exists_aemeasurable_selection_of_nullMeasurableSet_preimage`), proved under
   standard Lean axioms.
2. **Aumann's integrability theorem** (Aumann 1965, Theorem 3): existence of Bochner-integrable
   selections and nonemptiness of the Aumann integral for integrably bounded closed-valued
   Effros-measurable and null-Effros-measurable multifunctions into Polish normed spaces
   (`MeasureTheory.exists_isIntegrableSelection_of_isEffrosMeasurable`,
   `MeasureTheory.isAumannIntegrable_of_isEffrosMeasurable`,
   `MeasureTheory.exists_isIntegrableSelection_of_nullMeasurableSet_preimage`,
   `MeasureTheory.isAumannIntegrable_of_nullMeasurableSet_preimage`), proved under standard Lean
   axioms via Kuratowski–Ryll-Nardzewski selection.
3. **Aumann's compactness theorem** (Aumann 1965, Theorem 4; Castaing–Valadier 1977,
   Theorem IV.1): compactness and closedness of $\int_\Omega F\,d\mu$ for compact-valued,
   integrably bounded, Effros-measurable or null-Effros-measurable multifunctions over finite
   atomless measure spaces in finite dimensions
   (`MeasureTheory.isCompact_aumannIntegral_of_isEffrosMeasurable`,
   `MeasureTheory.isClosed_aumannIntegral_of_isEffrosMeasurable`,
   `MeasureTheory.isCompact_aumannIntegral_of_nullMeasurableSet_preimage`,
   `MeasureTheory.isClosed_aumannIntegral_of_nullMeasurableSet_preimage`,
   `MeasureTheory.isCompact_and_convex_aumannIntegral_of_nullMeasurableSet_preimage`), derived via
   `PaperLib.MeasureTheory.Integral.AumannCompact`, null-Effros regularization, and
   `PaperLib.MeasureTheory.Integral.LyapunovConvexity`.
4. **Rockafellar–Wets normal-integrand supremum and measurable argmax selection**
   (Rockafellar–Wets 1998, Theorem 14.37): over any $s$-finite measure space $(\Omega, \Sigma, \mu)$
   and compact subset $K$ of a Polish Borel space $W$, for any jointly measurable objective
   $G : \Omega \to W \to \mathbb{R}$ that is pointwise upper semicontinuous on $K$, null
   measurability of the supremum $\omega \mapsto \sup_{w \in K} G(\omega, w)$
   (`MeasureTheory.nullMeasurable_sSup_image_of_upperSemicontinuousOn`), null-Effros measurability
   of the argmax correspondence
   (`MeasureTheory.nullMeasurableSet_preimage_argmax_of_upperSemicontinuousOn`), existence of Borel
   measurable a.e. maximizers and everywhere a.e.-measurable maximizers
   (`MeasureTheory.exists_measurable_argmax_of_upperSemicontinuousOn`), and null-Effros
   measurability of projected product and hypograph correspondences
   (`MeasureTheory.nullMeasurableSet_preimage_of_measurableSet_prod`,
   `MeasureTheory.nullMeasurableSet_preimage_hypograph_of_measurable`), proved under standard Lean
   axioms via the Measurable Projection Theorem.
5. **Base-case and hypothesis-sharpness witnesses**: compactness and convexity on $[0, 1]$ for
   $t \mapsto \{0, 1\}$ (`MeasureTheory.isCompact_and_convex_intervalAumannIntegral_pair_zero_one`),
   failure of compactness for non-closed fibers $t \mapsto (0, 1)$
   (`MeasureTheory.not_isCompact_intervalAumannIntegral_Ioo_zero_one`), and failure of convexity
   over the atomic Dirac measure $\delta_0$
   (`MeasureTheory.isCompact_and_not_convex_aumannIntegral_dirac_pair_zero_one`), proved under
   standard Lean axioms.

## Main declarations

- A.e. congruence and null-Effros regularization:
  `MeasureTheory.aumannIntegral_mono_ae`, `MeasureTheory.aumannIntegral_congr_ae`,
  `MeasureTheory.setAumannIntegral_congr_ae`,
  `MeasureTheory.exists_measurableSet_null_sdiff_preimage_measurableSet`,
  `MeasureTheory.exists_isEffrosMeasurable_ae_eq_of_nullMeasurableSet_preimage`,
  `MeasureTheory.exists_measurable_ae_mem_of_nullMeasurableSet_preimage`,
  `MeasureTheory.exists_aemeasurable_selection_of_nullMeasurableSet_preimage`.
- Aumann integrability via measurable selection:
  `MeasureTheory.exists_isIntegrableSelection_of_isEffrosMeasurable`,
  `MeasureTheory.isAumannIntegrable_of_isEffrosMeasurable`,
  `MeasureTheory.exists_isIntegrableSelection_of_nullMeasurableSet_preimage`,
  `MeasureTheory.isAumannIntegrable_of_nullMeasurableSet_preimage`.
- Aumann compactness in finite dimensions (and convexity re-exported from `LyapunovConvexity`):
  `MeasureTheory.isCompact_aumannIntegral_of_isEffrosMeasurable`,
  `MeasureTheory.isClosed_aumannIntegral_of_isEffrosMeasurable`,
  `MeasureTheory.isCompact_aumannIntegral_of_nullMeasurableSet_preimage`,
  `MeasureTheory.isClosed_aumannIntegral_of_nullMeasurableSet_preimage`,
  `MeasureTheory.isCompact_and_convex_aumannIntegral_of_nullMeasurableSet_preimage`.
- Normal-integrand supremum, argmax selection, and projected correspondences:
  `MeasureTheory.nullMeasurable_sSup_image_of_upperSemicontinuousOn`,
  `MeasureTheory.nullMeasurableSet_preimage_argmax_of_upperSemicontinuousOn`,
  `MeasureTheory.exists_measurable_argmax_of_upperSemicontinuousOn`,
  `MeasureTheory.nullMeasurableSet_preimage_of_measurableSet_prod`,
  `MeasureTheory.nullMeasurableSet_preimage_hypograph_of_measurable`.
- Base-case and sharpness witnesses:
  `MeasureTheory.isCompact_and_convex_intervalAumannIntegral_pair_zero_one`,
  `MeasureTheory.not_isCompact_intervalAumannIntegral_Ioo_zero_one`,
  `MeasureTheory.isCompact_and_not_convex_aumannIntegral_dirac_pair_zero_one`.

## References

* Amirmohammad Farzaneh, Osvaldo Simeone, *Risk-Averse Decision Making with Multi-Level
  Reliability Guarantees*, arXiv:2609.11524 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter Set TopologicalSpace Topology

/-! ### Part 1: A.e. congruence of Aumann integrals and null-Effros regularization -/

section AECongrAndNullEffros

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Almost-everywhere inclusion $F_1(\omega) \subseteq F_2(\omega)$ with everywhere nonempty target
fibers $F_2(\omega)$ implies inclusion of global Aumann integrals
$\int_\Omega F_1\,d\mu \subseteq \int_\Omega F_2\,d\mu$. -/
theorem aumannIntegral_mono_ae {μ : Measure Ω} {F₁ F₂ : Ω → Set E}
    (hne₂ : ∀ ω, (F₂ ω).Nonempty) (hae : ∀ᵐ ω ∂μ, F₁ ω ⊆ F₂ ω) :
    aumannIntegral μ F₁ ⊆ aumannIntegral μ F₂ := by
  classical
  rintro y ⟨f₁, ⟨hf₁_int, hf₁_mem⟩, rfl⟩
  let f₂ : Ω → E := fun ω ↦ if F₁ ω ⊆ F₂ ω then f₁ ω else (hne₂ ω).some
  have hf₂_mem : ∀ ω, f₂ ω ∈ F₂ ω := fun ω ↦ by
    dsimp only [f₂]
    split_ifs with h
    · exact h (hf₁_mem ω)
    · exact (hne₂ ω).some_mem
  have h_ae_eq : f₁ =ᵐ[μ] f₂ := by
    filter_upwards [hae] with ω hω
    dsimp only [f₂]
    rw [ite_eq_left hω]
  exact ⟨f₂, ⟨hf₁_int.congr h_ae_eq, hf₂_mem⟩, integral_congr_ae h_ae_eq.symm⟩

/-- Almost-everywhere equality $F_1(\omega) = F_2(\omega)$ of multifunctions with everywhere
nonempty fibers implies equality of their global Aumann integrals
$\int_\Omega F_1\,d\mu = \int_\Omega F_2\,d\mu$. -/
theorem aumannIntegral_congr_ae {μ : Measure Ω} {F₁ F₂ : Ω → Set E}
    (hne₁ : ∀ ω, (F₁ ω).Nonempty) (hne₂ : ∀ ω, (F₂ ω).Nonempty)
    (hae : ∀ᵐ ω ∂μ, F₁ ω = F₂ ω) :
    aumannIntegral μ F₁ = aumannIntegral μ F₂ :=
  Subset.antisymm
    (aumannIntegral_mono_ae hne₂ (hae.mono fun _ h ↦ h.subset))
    (aumannIntegral_mono_ae hne₁ (hae.mono fun _ h ↦ h.symm.subset))

/-- Almost-everywhere equality of multifunctions on $s$ with nonempty fibers on $s$ preserves the
set Aumann integral $\int_s F_1\,d\mu = \int_s F_2\,d\mu$. -/
theorem setAumannIntegral_congr_ae {F₁ F₂ : Ω → Set E} {s : Set Ω} {μ : Measure Ω}
    (hne₁ : ∀ ω ∈ s, (F₁ ω).Nonempty) (hne₂ : ∀ ω ∈ s, (F₂ ω).Nonempty)
    (hae : ∀ᵐ ω ∂μ.restrict s, F₁ ω = F₂ ω) :
    setAumannIntegral F₁ s μ = setAumannIntegral F₂ s μ := by
  classical
  have hsub : ∀ {G₁ G₂ : Ω → Set E}, (∀ ω ∈ s, (G₂ ω).Nonempty) →
      (∀ᵐ ω ∂μ.restrict s, G₁ ω ⊆ G₂ ω) →
      setAumannIntegral G₁ s μ ⊆ setAumannIntegral G₂ s μ := by
    intro G₁ G₂ hG₂ hG_ae
    rintro y ⟨f₁, ⟨hf₁_int, hf₁_mem⟩, rfl⟩
    let f₂ : Ω → E := fun ω ↦
      if hω : ω ∈ s then (if G₁ ω ⊆ G₂ ω then f₁ ω else (hG₂ ω hω).some) else f₁ ω
    have hf₂_mem : ∀ ω ∈ s, f₂ ω ∈ G₂ ω := fun ω hω ↦ by
      dsimp only [f₂]
      rw [dite_eq_left hω]
      split_ifs with h
      · exact h (hf₁_mem ω hω)
      · exact (hG₂ ω hω).some_mem
    have h_ae_eq : f₁ =ᵐ[μ.restrict s] f₂ := by
      filter_upwards [hG_ae] with ω hω
      dsimp only [f₂]
      split_ifs with hs
      · rfl
      · rfl
    exact ⟨f₂, ⟨hf₁_int.congr h_ae_eq, hf₂_mem⟩, integral_congr_ae h_ae_eq.symm⟩
  exact Subset.antisymm
    (hsub hne₂ (hae.mono fun _ h ↦ h.subset))
    (hsub hne₁ (hae.mono fun _ h ↦ h.symm.subset))

/-- **Countable-basis null-Effros regularization lemma**: let $(\Omega, \Sigma, \mu)$ be a measure
space and let $Y$ be a second-countable topological space. If $F : \Omega \to \mathcal{P}(Y)$ has
$\mu$-null-measurable lower-inverse preimages $F^{-1}(U)$ for all open sets $U \subseteq Y$, then
there exists a single measurable null set $N \in \Sigma$ with $\mu(N) = 0$ such that
$F^{-1}(U) \setminus N \in \Sigma$ for every open set $U \subseteq Y$. -/
theorem exists_measurableSet_null_sdiff_preimage_measurableSet
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    {μ : Measure Ω} {F : Ω → Set Y}
    (h_null : ∀ U : Set Y, IsOpen U → NullMeasurableSet (SetValuedMap.preimage F U) μ) :
    ∃ N : Set Ω, MeasurableSet N ∧ μ N = 0 ∧
      ∀ U : Set Y, IsOpen U → MeasurableSet (SetValuedMap.preimage F U \ N) := by
  let B := countableBasis Y
  have hB_count : B.Countable := countable_countableBasis Y
  have hB_basis : IsTopologicalBasis B := isBasis_countableBasis Y
  have : Countable B := hB_count.to_subtype
  choose A hA_sub hA_meas hA_ae using fun b : B ↦
    (h_null b.val (hB_basis.isOpen b.property)).exists_measurable_subset_ae_eq
  choose C hC_sup hC_meas hC_ae using fun b : B ↦
    (h_null b.val (hB_basis.isOpen b.property)).exists_measurable_superset_ae_eq
  let N : Set Ω := ⋃ b : B, (C b \ A b)
  have hN_meas : MeasurableSet N :=
    MeasurableSet.iUnion fun b ↦ (hC_meas b).diff (hA_meas b)
  have hN_null : μ N = 0 :=
    measure_iUnion_null fun b ↦ (ae_eq_set.mp ((hC_ae b).trans (hA_ae b).symm)).1
  have h_basis_eq : ∀ b : B, SetValuedMap.preimage F b.val \ N = A b \ N := fun b ↦ by
    ext ω
    simp only [Set.mem_sdiff]
    refine ⟨fun ⟨hωF, hωN⟩ ↦ ⟨?_, hωN⟩, fun ⟨hωA, hωN⟩ ↦ ⟨hA_sub b hωA, hωN⟩⟩
    by_contra hnotA
    exact hωN (mem_iUnion.mpr ⟨b, hC_sup b hωF, hnotA⟩)
  refine ⟨N, hN_meas, hN_null, fun U hU ↦ ?_⟩
  have hU_eq : SetValuedMap.preimage F U \ N = ⋃ (b : B) (_ : b.val ⊆ U), (A b \ N) := by
    ext ω
    simp only [Set.mem_sdiff, SetValuedMap.mem_preimage_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨y, hyF, hyU⟩, hωN⟩
      obtain ⟨t, htB, hyt, htU⟩ := hB_basis.exists_subset_of_mem_open hyU hU
      let b : B := ⟨t, htB⟩
      have hω_pre : ω ∈ SetValuedMap.preimage F b.val \ N := ⟨⟨y, hyF, hyt⟩, hωN⟩
      rw [h_basis_eq b] at hω_pre
      exact ⟨b, htU, hω_pre⟩
    · rintro ⟨b, hbU, hωA⟩
      have hω_pre : ω ∈ SetValuedMap.preimage F b.val \ N := by
        rw [h_basis_eq b]
        exact hωA
      rcases hω_pre with ⟨⟨y, hyF, hyb⟩, hωN⟩
      exact ⟨⟨y, hyF, hbU hyb⟩, hωN⟩
  rw [hU_eq]
  exact MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦ (hA_meas b).diff hN_meas

/-- **Null-Effros regularization theorem**: if $F : \Omega \to \mathcal{P}(Y)$ takes values in a
second-countable space $Y$ and $F^{-1}(U)$ is $\mu$-null measurable for every open $U \subseteq Y$,
then there exist an Effros-measurable multifunction $F' : \Omega \to \mathcal{P}(Y)$ and a
measurable null set $N \in \Sigma$ ($\mu(N) = 0$) such that $F'(\omega) = F(\omega)$ for all
$\omega \notin N$ (hence $F' = F$ $\mu$-a.e.), every fiber $F'(\omega)$ equals $F(\omega_1)$ for
some $\omega_1 \in \Omega$, and on $N$ the fibers of $F'$ are constant. -/
theorem exists_isEffrosMeasurable_ae_eq_of_nullMeasurableSet_preimage
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    {μ : Measure Ω} {F : Ω → Set Y}
    (h_null : ∀ U : Set Y, IsOpen U → NullMeasurableSet (SetValuedMap.preimage F U) μ) :
    ∃ (F' : Ω → Set Y) (N : Set Ω),
      MeasurableSet N ∧ μ N = 0 ∧ IsEffrosMeasurable F' ∧
        (∀ ω ∉ N, F' ω = F ω) ∧ (∀ ω, ∃ ω₁, F' ω = F ω₁) ∧
        (∀ ω ∈ N, ∀ ω' ∈ N, F' ω = F' ω') ∧ (∀ᵐ ω ∂μ, F' ω = F ω) := by
  classical
  rcases isEmpty_or_nonempty Ω with h_empty | ⟨⟨ω₀⟩⟩
  · refine ⟨F, ∅, MeasurableSet.empty, measure_empty, fun U _ ↦ ?_,
      fun _ _ ↦ rfl, fun ω ↦ ⟨ω, rfl⟩, fun ω hω ↦ (notMem_empty ω hω).elim,
      Filter.Eventually.of_forall fun _ ↦ rfl⟩
    convert MeasurableSet.empty
    exact eq_empty_of_forall_notMem fun ω _ ↦ isEmptyElim ω
  · obtain ⟨N, hN_meas, hN_null, h_sdiff⟩ :=
      exists_measurableSet_null_sdiff_preimage_measurableSet h_null
    let F' : Ω → Set Y := fun ω ↦ if ω ∈ N then F ω₀ else F ω
    have hF'_eff : IsEffrosMeasurable F' := by
      rw [isEffrosMeasurable_iff]
      intro U hU
      have hpre : SetValuedMap.preimage F' U =
          (SetValuedMap.preimage F U \ N) ∪ (if (F ω₀ ∩ U).Nonempty then N else ∅) := by
        ext ω
        simp only [SetValuedMap.mem_preimage_iff, mem_union, Set.mem_sdiff, F']
        by_cases hω : ω ∈ N
        · simp [hω]
        · simp [hω]
      rw [hpre]
      refine (h_sdiff U hU).union ?_
      split_ifs
      · exact hN_meas
      · exact MeasurableSet.empty
    have h_notN : ∀ ω ∉ N, F' ω = F ω := fun ω hω ↦ ite_eq_right hω
    have h_ae : ∀ᵐ ω ∂μ, F' ω = F ω := by
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) hN_null
      by_contra hnotN
      exact hω (h_notN ω hnotN)
    refine ⟨F', N, hN_meas, hN_null, hF'_eff, h_notN, fun ω ↦ ?_,
      fun ω hω ω' hω' ↦ by simp [F', hω, hω'], h_ae⟩
    dsimp only [F']
    split_ifs
    · exact ⟨ω₀, rfl⟩
    · exact ⟨ω, rfl⟩

/-- **Kuratowski–Ryll-Nardzewski selection under null-Effros measurability (Borel measurable a.e.
selector)**: let $(\Omega, \Sigma, \mu)$ be a measure space and let $Y$ be a Polish Borel space. If
$F : \Omega \to \mathcal{P}(Y)$ has nonempty closed values and $F^{-1}(U)$ is $\mu$-null measurable
for every open $U \subseteq Y$, then there exists a Borel measurable map $f_0 : \Omega \to Y$ such
that $f_0(\omega) \in F(\omega)$ for $\mu$-almost every $\omega \in \Omega$ (and for every $\omega$,
$f_0(\omega) \in F(\omega_1)$ for some $\omega_1 \in \Omega$). -/
theorem exists_measurable_ae_mem_of_nullMeasurableSet_preimage
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Ω} {F : Ω → Set Y}
    (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω))
    (h_null : ∀ U : Set Y, IsOpen U → NullMeasurableSet (SetValuedMap.preimage F U) μ) :
    ∃ f₀ : Ω → Y, IsMeasurableSelection F μ f₀ ∧ ∀ ω, ∃ ω₁, f₀ ω ∈ F ω₁ := by
  obtain ⟨F', N, _, _, hF'_eff, _, hF'_fib, _, hF'_ae⟩ :=
    exists_isEffrosMeasurable_ae_eq_of_nullMeasurableSet_preimage h_null
  have hF'_ne : ∀ ω, (F' ω).Nonempty := fun ω ↦ by
    obtain ⟨ω₁, hω₁⟩ := hF'_fib ω
    exact hω₁ ▸ h_ne ω₁
  have hF'_closed : ∀ ω, IsClosed (F' ω) := fun ω ↦ by
    obtain ⟨ω₁, hω₁⟩ := hF'_fib ω
    exact hω₁ ▸ h_closed ω₁
  obtain ⟨f₀, hf₀_meas, hf₀_mem⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable hF'_ne hF'_closed hF'_eff
  refine ⟨f₀, ⟨hf₀_meas, ?_⟩, fun ω ↦ ?_⟩
  · filter_upwards [hF'_ae] with ω hω
    exact hω ▸ hf₀_mem ω
  · obtain ⟨ω₁, hω₁⟩ := hF'_fib ω
    exact ⟨ω₁, hω₁ ▸ hf₀_mem ω⟩

/-- **Everywhere a.e.-measurable selection under null-Effros measurability**: under the hypotheses
of `exists_measurable_ae_mem_of_nullMeasurableSet_preimage`, there exist an everywhere selection
$f : \Omega \to Y$ ($f(\omega) \in F(\omega)$ for all $\omega \in \Omega$) and a Borel measurable
map $f_0 : \Omega \to Y$ such that $f = f_0$ $\mu$-almost everywhere and $f$ is
$\mu$-a.e. measurable. -/
theorem exists_aemeasurable_selection_of_nullMeasurableSet_preimage
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Ω} {F : Ω → Set Y}
    (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω))
    (h_null : ∀ U : Set Y, IsOpen U → NullMeasurableSet (SetValuedMap.preimage F U) μ) :
    ∃ (f f₀ : Ω → Y), AEMeasurable f μ ∧ Measurable f₀ ∧ (∀ ω, f ω ∈ F ω) ∧
      f =ᵐ[μ] f₀ ∧ ∀ ω, ∃ ω₁, f₀ ω ∈ F ω₁ := by
  classical
  obtain ⟨f₀, ⟨hf₀_meas, hf₀_ae⟩, hf₀_fib⟩ :=
    exists_measurable_ae_mem_of_nullMeasurableSet_preimage h_ne h_closed h_null
  let f : Ω → Y := fun ω ↦ if f₀ ω ∈ F ω then f₀ ω else (h_ne ω).some
  have hf_mem : ∀ ω, f ω ∈ F ω := fun ω ↦ by
    dsimp only [f]
    split_ifs with h
    · exact h
    · exact (h_ne ω).some_mem
  have hf_eq : f =ᵐ[μ] f₀ := by
    filter_upwards [hf₀_ae] with ω hω
    dsimp only [f]
    rw [ite_eq_left hω]
  exact ⟨f, f₀, hf₀_meas.aemeasurable.congr hf_eq.symm, hf₀_meas, hf_mem, hf_eq, hf₀_fib⟩

end AECongrAndNullEffros

/-! ### Part 2: Aumann (1965), Theorem 3 — Aumann integrability via measurable selection -/

section AumannIntegrability

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [PolishSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Aumann's Integrability Theorem (integrable selection for Effros-measurable multifunctions)**
(R. J. Aumann, *Integrals of set-valued functions*, J. Math. Anal. Appl. **12** (1965), 1–12,
Theorem 3): if $F : \Omega \to \mathcal{P}(E)$ takes nonempty closed values in a Polish real normed
Borel space $E$, is Effros measurable, and is integrably bounded by some $g \in L^1(\mu)$, then $F$
admits a Borel measurable $\mu$-integrable selection $f : \Omega \to E$. -/
theorem exists_isIntegrableSelection_of_isEffrosMeasurable {μ : Measure Ω} {F : Ω → Set E}
    (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω))
    (h_meas : IsEffrosMeasurable F)
    (h_bound : ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ ω, ∀ v ∈ F ω, ‖v‖ ≤ g ω) :
    ∃ f : Ω → E, Measurable f ∧ IsIntegrableSelection μ F f := by
  obtain ⟨g, hg_int, hg_le⟩ := h_bound
  obtain ⟨f, hf_meas, hf_mem⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable h_ne h_closed h_meas
  have hf_int : Integrable f μ :=
    hg_int.mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ hg_le ω (f ω) (hf_mem ω))
  exact ⟨f, hf_meas, hf_int, hf_mem⟩

/-- **Aumann's Integrability Theorem (nonemptiness of the Aumann integral)**
(Aumann 1965, Theorem 3): every nonempty- and closed-valued, Effros-measurable, integrably bounded
multifunction $F : \Omega \to \mathcal{P}(E)$ into a Polish real normed Borel vector space $E$ is
Aumann integrable ($\int_\Omega F\,d\mu \ne \emptyset$). -/
theorem isAumannIntegrable_of_isEffrosMeasurable [NormedSpace ℝ E] {μ : Measure Ω}
    {F : Ω → Set E} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω))
    (h_meas : IsEffrosMeasurable F)
    (h_bound : ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ ω, ∀ v ∈ F ω, ‖v‖ ≤ g ω) :
    IsAumannIntegrable μ F := by
  obtain ⟨f, _, hf⟩ := exists_isIntegrableSelection_of_isEffrosMeasurable h_ne h_closed h_meas
    h_bound
  exact isAumannIntegrable_iff_exists_isIntegrableSelection.mpr ⟨f, hf⟩

/-- **Integrable selection under null-Effros measurability**: if $F : \Omega \to \mathcal{P}(E)$
takes nonempty closed values in a Polish normed Borel space $E$, has $\mu$-null-measurable open
lower-inverse preimages, and is integrably bounded, then $F$ admits a $\mu$-integrable selection. -/
theorem exists_isIntegrableSelection_of_nullMeasurableSet_preimage {μ : Measure Ω}
    {F : Ω → Set E} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω))
    (h_null : ∀ U : Set E, IsOpen U → NullMeasurableSet (SetValuedMap.preimage F U) μ)
    (h_bound : ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ ω, ∀ v ∈ F ω, ‖v‖ ≤ g ω) :
    ∃ f : Ω → E, IsIntegrableSelection μ F f := by
  obtain ⟨g, hg_int, hg_le⟩ := h_bound
  obtain ⟨f, _, hf_ae, _, hf_mem, _, _⟩ :=
    exists_aemeasurable_selection_of_nullMeasurableSet_preimage h_ne h_closed h_null
  have hf_int : Integrable f μ :=
    hg_int.mono' hf_ae.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ hg_le ω (f ω) (hf_mem ω))
  exact ⟨f, hf_int, hf_mem⟩

/-- **Aumann integrability under null-Effros measurability**: every nonempty- and closed-valued,
integrably bounded multifunction $F : \Omega \to \mathcal{P}(E)$ into a Polish real normed Borel
vector space $E$ with $\mu$-null-measurable open lower-inverse preimages is Aumann integrable. -/
theorem isAumannIntegrable_of_nullMeasurableSet_preimage [NormedSpace ℝ E] {μ : Measure Ω}
    {F : Ω → Set E} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω))
    (h_null : ∀ U : Set E, IsOpen U → NullMeasurableSet (SetValuedMap.preimage F U) μ)
    (h_bound : ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ ω, ∀ v ∈ F ω, ‖v‖ ≤ g ω) :
    IsAumannIntegrable μ F :=
  isAumannIntegrable_iff_exists_isIntegrableSelection.mpr
    (exists_isIntegrableSelection_of_nullMeasurableSet_preimage h_ne h_closed h_null h_bound)

end AumannIntegrability

/-! ### Part 3: Aumann (1965), Theorem 4 — Compactness over finite atomless measure spaces -/

section Compactness

/-- **Aumann's Compactness Theorem** (R. J. Aumann, *Integrals of set-valued functions*,
J. Math. Anal. Appl. **12** (1965), 1–12, Theorem 4; C. Castaing and M. Valadier, *Convex Analysis
and Measurable Multifunctions*, Lecture Notes in Math. **580**, Springer, 1977, Theorem IV.1):
over a finite atomless measure space $(\Omega, \Sigma, \mu)$, the Aumann integral
$\int_\Omega F\,d\mu$ of any compact-valued, Effros-measurable, integrably bounded set-valued map
$F : \Omega \to \mathcal{P}(E)$ into a finite-dimensional real normed Borel vector space $E$ is
compact. -/
theorem isCompact_aumannIntegral_of_isEffrosMeasurable
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Ω → Set E} (h_comp : ∀ ω, IsCompact (F ω))
    (h_meas : IsEffrosMeasurable F)
    (h_bound : ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ ω, ∀ v ∈ F ω, ‖v‖ ≤ g ω) :
    IsCompact (aumannIntegral μ F) :=
  let _ := ‹IsAtomless μ›
  let _ := ‹BorelSpace E›
  isCompact_aumannIntegral (.of_forall fun ω ↦ (h_comp ω).isClosed) h_meas
    (let ⟨g, hg_int, hg_le⟩ := h_bound; ⟨g, hg_int, .of_forall hg_le⟩)

/-- Over a finite atomless measure space, the Aumann integral of any compact-valued,
Effros-measurable, integrably bounded multifunction into a finite-dimensional real normed Borel
space is closed. -/
theorem isClosed_aumannIntegral_of_isEffrosMeasurable
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Ω → Set E} (h_comp : ∀ ω, IsCompact (F ω))
    (h_meas : IsEffrosMeasurable F)
    (h_bound : ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ ω, ∀ v ∈ F ω, ‖v‖ ≤ g ω) :
    IsClosed (aumannIntegral μ F) :=
  (isCompact_aumannIntegral_of_isEffrosMeasurable μ h_comp h_meas h_bound).isClosed

/-- **Aumann's Compactness Theorem under null-Effros measurability**: over a finite atomless
measure space $(\Omega, \Sigma, \mu)$, if $F : \Omega \to \mathcal{P}(E)$ takes compact values in a
finite-dimensional real normed Borel vector space $E$, has $\mu$-null-measurable open lower-inverse
preimages, and is integrably bounded, then $\int_\Omega F\,d\mu$ is compact. -/
theorem isCompact_aumannIntegral_of_nullMeasurableSet_preimage
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Ω → Set E} (h_comp : ∀ ω, IsCompact (F ω))
    (h_null : ∀ U : Set E, IsOpen U → NullMeasurableSet (SetValuedMap.preimage F U) μ)
    (h_bound : ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ ω, ∀ v ∈ F ω, ‖v‖ ≤ g ω) :
    IsCompact (aumannIntegral μ F) := by
  classical
  by_cases h_emp : ∃ ω, F ω = ∅
  · rw [aumannIntegral_eq_empty_of_exists_eq_empty h_emp]
    exact isCompact_empty
  · have h_ne : ∀ ω, (F ω).Nonempty := fun ω ↦
      (F ω).eq_empty_or_nonempty.resolve_left fun h ↦ h_emp ⟨ω, h⟩
    rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
    · have h_eff : IsEffrosMeasurable F := fun U _ ↦ by
        convert MeasurableSet.empty
        exact eq_empty_of_forall_notMem fun ω _ ↦ isEmptyElim ω
      exact isCompact_aumannIntegral_of_isEffrosMeasurable μ h_comp h_eff h_bound
    · obtain ⟨N, hN_meas, hN_null, h_sdiff⟩ :=
        exists_measurableSet_null_sdiff_preimage_measurableSet h_null
      let F' : Ω → Set E := fun ω ↦ if ω ∈ N then F ω₀ else F ω
      have hF'_comp : ∀ ω, IsCompact (F' ω) := fun ω ↦ by
        dsimp only [F']
        split_ifs
        · exact h_comp ω₀
        · exact h_comp ω
      have hF'_ne : ∀ ω, (F' ω).Nonempty := fun ω ↦ by
        dsimp only [F']
        split_ifs
        · exact h_ne ω₀
        · exact h_ne ω
      have hF'_eff : IsEffrosMeasurable F' := by
        rw [isEffrosMeasurable_iff]
        intro U hU
        have hpre : SetValuedMap.preimage F' U =
            (SetValuedMap.preimage F U \ N) ∪ (if (F ω₀ ∩ U).Nonempty then N else ∅) := by
          ext ω
          simp only [SetValuedMap.mem_preimage_iff, mem_union, Set.mem_sdiff, F']
          by_cases hω : ω ∈ N <;> simp [hω]
        rw [hpre]
        refine (h_sdiff U hU).union ?_
        split_ifs
        · exact hN_meas
        · exact MeasurableSet.empty
      obtain ⟨g, hg_int, hg_le⟩ := h_bound
      let g' : Ω → ℝ := fun ω ↦ if ω ∈ N then g ω₀ else g ω
      have hg'_ae : g =ᵐ[μ] g' := by
        rw [EventuallyEq, ae_iff]
        refine measure_mono_null (fun ω hω ↦ ?_) hN_null
        by_contra hnotN
        exact hω (ite_eq_right hnotN).symm
      have hg'_int : Integrable g' μ := hg_int.congr hg'_ae
      have hg'_le : ∀ ω, ∀ v ∈ F' ω, ‖v‖ ≤ g' ω := fun ω v hv ↦ by
        dsimp only [F', g'] at hv ⊢
        split_ifs at hv ⊢
        · exact hg_le ω₀ v hv
        · exact hg_le ω v hv
      have hF'_ae : ∀ᵐ ω ∂μ, F ω = F' ω := by
        rw [ae_iff]
        refine measure_mono_null (fun ω hω ↦ ?_) hN_null
        by_contra hnotN
        exact hω (ite_eq_right hnotN).symm
      rw [aumannIntegral_congr_ae h_ne hF'_ne hF'_ae]
      exact isCompact_aumannIntegral_of_isEffrosMeasurable μ hF'_comp hF'_eff ⟨g', hg'_int, hg'_le⟩

/-- Over a finite atomless measure space, the Aumann integral of any compact-valued, integrably
bounded multifunction with $\mu$-null-measurable open lower-inverse preimages into a
finite-dimensional real normed Borel space is closed. -/
theorem isClosed_aumannIntegral_of_nullMeasurableSet_preimage
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Ω → Set E} (h_comp : ∀ ω, IsCompact (F ω))
    (h_null : ∀ U : Set E, IsOpen U → NullMeasurableSet (SetValuedMap.preimage F U) μ)
    (h_bound : ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ ω, ∀ v ∈ F ω, ‖v‖ ≤ g ω) :
    IsClosed (aumannIntegral μ F) :=
  (isCompact_aumannIntegral_of_nullMeasurableSet_preimage μ h_comp h_null h_bound).isClosed

/-- Combined **Aumann Compactness and Convexity Theorem** under null-Effros measurability: over a
finite atomless measure space $(\Omega, \Sigma, \mu)$, the Aumann integral $\int_\Omega F\,d\mu$ of
any compact-valued, integrably bounded multifunction $F : \Omega \to \mathcal{P}(E)$ into a
finite-dimensional real normed Borel space $E$ with $\mu$-null-measurable open lower-inverse
preimages is both compact and convex. -/
theorem isCompact_and_convex_aumannIntegral_of_nullMeasurableSet_preimage
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Ω → Set E} (h_comp : ∀ ω, IsCompact (F ω))
    (h_null : ∀ U : Set E, IsOpen U → NullMeasurableSet (SetValuedMap.preimage F U) μ)
    (h_bound : ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ ω, ∀ v ∈ F ω, ‖v‖ ≤ g ω) :
    IsCompact (aumannIntegral μ F) ∧ Convex ℝ (aumannIntegral μ F) :=
  ⟨isCompact_aumannIntegral_of_nullMeasurableSet_preimage μ h_comp h_null h_bound,
    convex_aumannIntegral_of_isAtomless μ F⟩

end Compactness

/-! ### Part 4: Rockafellar–Wets (1998), Theorem 14.37 — Normal-integrand maximum and argmax -/

section NormalIntegrandSelection

variable {Ω W : Type*} [MeasurableSpace Ω] [TopologicalSpace W] [PolishSpace W]
  [MeasurableSpace W] [BorelSpace W]

/-- **Null measurability of the supremum of a normal integrand** (R. T. Rockafellar and
R. J.-B. Wets, *Variational Analysis*, Grundlehren Math. Wiss. **317**, Springer, 1998,
Theorem 14.37): let $(\Omega, \Sigma, \mu)$ be an $s$-finite measure space, let $K \subseteq W$ be a
compact subset of a Polish Borel space $W$, and let $G : \Omega \to W \to \mathbb{R}$ be jointly
measurable on $\Omega \times W$ and pointwise upper semicontinuous on $K$. Then the supremum map
$\omega \mapsto \sup (G(\omega) '' K)$ is $\mu$-null measurable. -/
theorem nullMeasurable_sSup_image_of_upperSemicontinuousOn
    (μ : Measure Ω) [SFinite μ] {K : Set W} (hK : IsCompact K)
    {G : Ω → W → ℝ} (hG_meas : Measurable (Function.uncurry G))
    (hG_usc : ∀ ω, UpperSemicontinuousOn (G ω) K) :
    NullMeasurable (fun ω ↦ sSup (G ω '' K)) μ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp only [image_empty]
    exact measurable_const.nullMeasurable
  · change @Measurable (NullMeasurableSpace Ω μ) ℝ _ _ (fun ω ↦ sSup (G ω '' K))
    rw [(BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Ici ℝ)]
    refine measurable_generateFrom ?_
    rintro _ ⟨c, rfl⟩
    change NullMeasurableSet {ω : Ω | c ≤ sSup (G ω '' K)} μ
    have h_proj : {ω : Ω | c ≤ sSup (G ω '' K)} =
        Prod.fst '' {p : Ω × W | p.2 ∈ K ∧ c ≤ G p.1 p.2} := by
      ext ω
      simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
      constructor
      · intro hc
        obtain ⟨w₀, hw₀K, hw₀_max⟩ := (hG_usc ω).exists_isMaxOn hK_ne hK
        have hsup_le : sSup (G ω '' K) ≤ G ω w₀ :=
          csSup_le (hK_ne.image (G ω)) (forall_mem_image.mpr hw₀_max)
        exact ⟨w₀, hw₀K, hc.trans hsup_le⟩
      · rintro ⟨w, hwK, hcw⟩
        exact hcw.trans
          (le_csSup ((hG_usc ω).bddAbove_of_isCompact hK) (mem_image_of_mem (G ω) hwK))
    rw [h_proj]
    have h_set_meas : MeasurableSet {p : Ω × W | p.2 ∈ K ∧ c ≤ G p.1 p.2} :=
      (measurable_snd hK.isClosed.measurableSet).inter (hG_meas measurableSet_Ici)
    exact h_set_meas.nullMeasurableSet_fst_image μ

/-- **Null-Effros measurability of the argmax correspondence of a normal integrand**
(Rockafellar–Wets 1998, Theorem 14.37): over an $s$-finite measure space $(\Omega, \Sigma, \mu)$ and
a compact subset $K$ of a Polish Borel space $W$, if $G : \Omega \to W \to \mathbb{R}$ is jointly
measurable and pointwise upper semicontinuous on $K$, then for every open set $U \subseteq W$, the
lower-inverse preimage of $U$ under the argmax correspondence
$\omega \mapsto \{w \in K \mid \forall w' \in K,\, G(\omega, w') \le G(\omega, w)\}$ is
$\mu$-null measurable. -/
theorem nullMeasurableSet_preimage_argmax_of_upperSemicontinuousOn
    (μ : Measure Ω) [SFinite μ] {K : Set W} (hK : IsCompact K)
    {G : Ω → W → ℝ} (hG_meas : Measurable (Function.uncurry G))
    (hG_usc : ∀ ω, UpperSemicontinuousOn (G ω) K)
    {U : Set W} (hU : IsOpen U) :
    NullMeasurableSet (SetValuedMap.preimage (argmaxCorrespondence (fun _ ↦ K) G) U) μ := by
  let _ : PseudoMetricSpace W := pseudoMetrizableSpacePseudoMetric W
  have hclosed_pre : ∀ C : Set W, IsClosed C →
      NullMeasurableSet (SetValuedMap.preimage (argmaxCorrespondence (fun _ ↦ K) G) C) μ := by
    intro C hC
    by_cases hKC : (K ∩ C).Nonempty
    · have hKC_comp : IsCompact (K ∩ C) := hK.inter_right hC
      have hK_ne : K.Nonempty := hKC.mono inter_subset_left
      have h_eq : SetValuedMap.preimage (argmaxCorrespondence (fun _ ↦ K) G) C =
          {ω : Ω | sSup (G ω '' K) ≤ sSup (G ω '' (K ∩ C))} := by
        ext ω
        simp only [SetValuedMap.mem_preimage_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨w, ⟨hwK, hw_max⟩, hwC⟩
          have h1 : sSup (G ω '' K) ≤ G ω w :=
            csSup_le (hK_ne.image (G ω)) (forall_mem_image.mpr hw_max)
          have h2 : G ω w ≤ sSup (G ω '' (K ∩ C)) :=
            le_csSup (((hG_usc ω).mono inter_subset_left).bddAbove_of_isCompact hKC_comp)
              (mem_image_of_mem (G ω) ⟨hwK, hwC⟩)
          exact h1.trans h2
        · intro hle
          obtain ⟨w₀, ⟨hw₀K, hw₀C⟩, hw₀_max⟩ :=
            ((hG_usc ω).mono inter_subset_left).exists_isMaxOn hKC hKC_comp
          have h1 : sSup (G ω '' (K ∩ C)) ≤ G ω w₀ :=
            csSup_le (hKC.image (G ω)) (forall_mem_image.mpr hw₀_max)
          refine ⟨w₀, ⟨hw₀K, fun w' hw' ↦ ?_⟩, hw₀C⟩
          exact (le_csSup ((hG_usc ω).bddAbove_of_isCompact hK)
            (mem_image_of_mem (G ω) hw')).trans (hle.trans h1)
      rw [h_eq]
      have h_nm1 := nullMeasurable_sSup_image_of_upperSemicontinuousOn μ hK hG_meas hG_usc
      have h_nm2 := nullMeasurable_sSup_image_of_upperSemicontinuousOn μ hKC_comp hG_meas
        (fun ω ↦ (hG_usc ω).mono inter_subset_left)
      exact measurableSet_le (δ := NullMeasurableSpace Ω μ) h_nm1 h_nm2
    · have h_empty : SetValuedMap.preimage (argmaxCorrespondence (fun _ ↦ K) G) C = ∅ := by
        ext ω
        simp only [SetValuedMap.mem_preimage_iff, mem_empty_iff_false, iff_false]
        rintro ⟨w, ⟨hwK, _⟩, hwC⟩
        exact hKC ⟨w, hwK, hwC⟩
      rw [h_empty]
      exact nullMeasurableSet_empty
  obtain ⟨C, hC_closed, -, hCU, -⟩ := hU.exists_iUnion_isClosed
  rw [← hCU, SetValuedMap.preimage_iUnion]
  exact NullMeasurableSet.iUnion fun n ↦ hclosed_pre (C n) (hC_closed n)

/-- **Measurable argmax selection for normal integrands** (Rockafellar–Wets 1998, Theorem 14.37):
let $(\Omega, \Sigma, \mu)$ be an $s$-finite measure space, let $K$ be a nonempty compact subset of
a Polish Borel space $W$, and let $G : \Omega \to W \to \mathbb{R}$ be jointly measurable on
$\Omega \times W$ and pointwise upper semicontinuous on $K$. Then there exist an everywhere
maximizer $\sigma : \Omega \to W$ and a Borel measurable map $\sigma_0 : \Omega \to W$ such that:
- $\sigma$ is $\mu$-almost-everywhere measurable and $\sigma = \sigma_0$ $\mu$-a.e.;
- $\sigma(\omega) \in K$ and $\sigma_0(\omega) \in K$ for all $\omega \in \Omega$;
- for every $\omega \in \Omega$ and $w \in K$, $G(\omega, w) \le G(\omega, \sigma(\omega))$, and
  $G(\omega, \sigma(\omega)) = \sup (G(\omega) '' K)$;
- for $\mu$-almost every $\omega \in \Omega$, $\forall w \in K,\, G(\omega, w) \le
  G(\omega, \sigma_0(\omega))$ and $G(\omega, \sigma_0(\omega)) = \sup (G(\omega) '' K)$. -/
theorem exists_measurable_argmax_of_upperSemicontinuousOn
    (μ : Measure Ω) [SFinite μ] {K : Set W} (hK_ne : K.Nonempty) (hK : IsCompact K)
    {G : Ω → W → ℝ} (hG_meas : Measurable (Function.uncurry G))
    (hG_usc : ∀ ω, UpperSemicontinuousOn (G ω) K) :
    ∃ (σ σ₀ : Ω → W), AEMeasurable σ μ ∧ Measurable σ₀ ∧
      (∀ ω, σ ω ∈ K) ∧ (∀ ω, σ₀ ω ∈ K) ∧
      (∀ ω, ∀ w ∈ K, G ω w ≤ G ω (σ ω)) ∧ (∀ ω, G ω (σ ω) = sSup (G ω '' K)) ∧
      σ =ᵐ[μ] σ₀ ∧ (∀ᵐ ω ∂μ, ∀ w ∈ K, G ω w ≤ G ω (σ₀ ω)) ∧
      (∀ᵐ ω ∂μ, G ω (σ₀ ω) = sSup (G ω '' K)) := by
  let Φ : Ω → Set W := argmaxCorrespondence (fun _ ↦ K) G
  have hΦ_ne : ∀ ω, (Φ ω).Nonempty := fun ω ↦
    ((hG_usc ω).exists_isMaxOn hK_ne hK).imp fun _ ha ↦ ha
  have hΦ_closed : ∀ ω, IsClosed (Φ ω) := fun ω ↦ by
    have h_eq : Φ ω = erealArgmaxCorrespondence (fun _ : Ω ↦ K)
        (fun ω' w ↦ (G ω' w : EReal)) ω := by
      ext w
      simp [Φ, mem_argmaxCorrespondence_iff, mem_erealArgmaxCorrespondence_iff, isMaxOn_iff,
        EReal.coe_le_coe_iff]
    rw [h_eq]
    have h_usc_ereal :=
      Continuous.comp_upperSemicontinuousOn continuous_coe_real_ereal (hG_usc ω)
        EReal.coe_strictMono.monotone
    exact isClosed_erealArgmaxCorrespondence hK h_usc_ereal
  have hΦ_null : ∀ U : Set W, IsOpen U → NullMeasurableSet (SetValuedMap.preimage Φ U) μ :=
    fun _ hU ↦ nullMeasurableSet_preimage_argmax_of_upperSemicontinuousOn μ hK hG_meas hG_usc hU
  obtain ⟨σ, σ₀, hσ_ae, hσ₀_meas, hσ_mem, hσ_eq, hσ₀_fib⟩ :=
    exists_aemeasurable_selection_of_nullMeasurableSet_preimage hΦ_ne hΦ_closed hΦ_null
  have hσ_K : ∀ ω, σ ω ∈ K := fun ω ↦ (hσ_mem ω).1
  have hσ₀_K : ∀ ω, σ₀ ω ∈ K := fun ω ↦ by
    obtain ⟨ω₁, hω₁⟩ := hσ₀_fib ω
    exact hω₁.1
  have hσ_max : ∀ ω, ∀ w ∈ K, G ω w ≤ G ω (σ ω) := fun ω ↦ isMaxOn_iff.mp (hσ_mem ω).2
  have hσ_sup : ∀ ω, G ω (σ ω) = sSup (G ω '' K) := fun ω ↦
    le_antisymm
      (le_csSup ((hG_usc ω).bddAbove_of_isCompact hK) (mem_image_of_mem (G ω) (hσ_K ω)))
      (csSup_le (hK_ne.image (G ω)) (forall_mem_image.mpr (hσ_max ω)))
  have hσ₀_max_ae : ∀ᵐ ω ∂μ, ∀ w ∈ K, G ω w ≤ G ω (σ₀ ω) := by
    filter_upwards [hσ_eq] with ω hω w hw
    rw [← hω]
    exact hσ_max ω w hw
  have hσ₀_sup_ae : ∀ᵐ ω ∂μ, G ω (σ₀ ω) = sSup (G ω '' K) := by
    filter_upwards [hσ_eq] with ω hω
    rw [← hω, hσ_sup ω]
  exact ⟨σ, σ₀, hσ_ae, hσ₀_meas, hσ_K, hσ₀_K, hσ_max, hσ_sup, hσ_eq, hσ₀_max_ae, hσ₀_sup_ae⟩

/-- **Null-Effros measurability of projected product correspondences**: let $(\Omega, \Sigma, \mu)$
be an $s$-finite measure space and let $Y, Z$ be Polish Borel spaces. For any product-measurable set
$H \subseteq \Omega \times (Y \times Z)$, the projected correspondence
$\Phi(\omega) \coloneqq \{y \in Y \mid \exists z \in Z,\, (\omega, (y, z)) \in H\}$ has
$\mu$-null-measurable lower-inverse preimages $\Phi^{-1}(A)$ for all Borel sets $A \subseteq Y$. -/
theorem nullMeasurableSet_preimage_of_measurableSet_prod
    {Y Z : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Ω) [SFinite μ] {H : Set (Ω × (Y × Z))} (hH : MeasurableSet H)
    {A : Set Y} (hA : MeasurableSet A) :
    NullMeasurableSet (SetValuedMap.preimage (fun ω ↦ {y : Y | ∃ z : Z, (ω, (y, z)) ∈ H}) A) μ := by
  have h_eq : SetValuedMap.preimage (fun ω ↦ {y : Y | ∃ z : Z, (ω, (y, z)) ∈ H}) A =
      Prod.fst '' (H ∩ {p : Ω × (Y × Z) | p.2.1 ∈ A}) := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff, mem_image, mem_inter_iff, mem_ofPred_eq, Prod.exists,
      exists_and_right, exists_eq_right]
    rfl
  rw [h_eq]
  exact (hH.inter (measurable_fst.comp measurable_snd hA)).nullMeasurableSet_fst_image μ

/-- **Null-Effros measurability of parameterized hypograph correspondences**: let
$(\Omega, \Sigma, \mu)$ be an $s$-finite measure space, let $E, Z$ be Polish Borel spaces, let
$K \subseteq Z$ be a Borel set, and let $g : \Omega \to Z \to E$ and
$c : \Omega \to Z \to \mathbb{R}$ be jointly measurable on $\Omega \times Z$. Then the hypograph
correspondence
$\Phi(\omega) \coloneqq \{(v, r) \in E \times \mathbb{R} \mid \exists z \in K,\, v = g(\omega, z)
\land r \le c(\omega, z)\}$ has $\mu$-null-measurable lower-inverse preimages $\Phi^{-1}(A)$ for all
Borel sets $A \subseteq E \times \mathbb{R}$. -/
theorem nullMeasurableSet_preimage_hypograph_of_measurable
    {E Z : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Ω) [SFinite μ] {K : Set Z} (hK : MeasurableSet K)
    {g : Ω → Z → E} (hg : Measurable (Function.uncurry g))
    {c : Ω → Z → ℝ} (hc : Measurable (Function.uncurry c))
    {A : Set (E × ℝ)} (hA : MeasurableSet A) :
    NullMeasurableSet
      (SetValuedMap.preimage
        (fun ω ↦ {p : E × ℝ | ∃ z ∈ K, p.1 = g ω z ∧ p.2 ≤ c ω z}) A) μ := by
  let H : Set (Ω × ((E × ℝ) × Z)) :=
    {q | q.2.2 ∈ K ∧ q.2.1.1 = g q.1 q.2.2 ∧ q.2.1.2 ≤ c q.1 q.2.2}
  have hπ : Measurable (fun q : Ω × ((E × ℝ) × Z) ↦ (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have h1 : MeasurableSet {q : Ω × ((E × ℝ) × Z) | q.2.2 ∈ K} :=
    (measurable_snd.comp measurable_snd) hK
  have h2 : MeasurableSet {q : Ω × ((E × ℝ) × Z) | q.2.1.1 = g q.1 q.2.2} :=
    measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp measurable_snd)) (hg.comp hπ)
  have h3 : MeasurableSet {q : Ω × ((E × ℝ) × Z) | q.2.1.2 ≤ c q.1 q.2.2} :=
    measurableSet_le (measurable_snd.comp (measurable_fst.comp measurable_snd)) (hc.comp hπ)
  have hH_meas : MeasurableSet H := h1.inter (h2.inter h3)
  have h_congr : (fun ω ↦ {p : E × ℝ | ∃ z ∈ K, p.1 = g ω z ∧ p.2 ≤ c ω z}) =
      fun ω ↦ {p : E × ℝ | ∃ z : Z, (ω, (p, z)) ∈ H} := by
    ext ω p
    simp [H]
  rw [h_congr]
  exact nullMeasurableSet_preimage_of_measurableSet_prod μ hH_meas hA

end NormalIntegrandSelection

/-! ### Part 5: Unmarked base-case and hypothesis-sharpness witnesses -/

section Witnesses

/-- **Compactness and convexity base-case witness on $[0, 1]$**: over $[0, 1]$ equipped with
atomless Lebesgue measure, the interval Aumann integral $\int_0^1 \{0, 1\}\,dt = [0, 1]$ is both
compact and convex (proved under standard Lean axioms). -/
theorem isCompact_and_convex_intervalAumannIntegral_pair_zero_one :
    IsCompact (intervalAumannIntegral (fun _ : ℝ ↦ ({(0 : ℝ), 1} : Set ℝ)) 0 1) ∧
      Convex ℝ (intervalAumannIntegral (fun _ : ℝ ↦ ({(0 : ℝ), 1} : Set ℝ)) 0 1) := by
  rw [intervalAumannIntegral_pair_zero_one]
  exact ⟨isCompact_Icc, convex_Icc 0 1⟩

/-- **Sharpness of compact/closed fibers in Aumann's Compactness Theorem**: for the bounded
open-interval multifunction $t \mapsto (0, 1)$ over $[0, 1]$ with Lebesgue measure, the interval
Aumann integral $\int_0^1 (0, 1)\,dt = (0, 1)$ is not compact. -/
theorem not_isCompact_intervalAumannIntegral_Ioo_zero_one :
    ¬ IsCompact (intervalAumannIntegral (fun _ : ℝ ↦ Ioo (0 : ℝ) 1) 0 1) := by
  have h_eq : intervalAumannIntegral (fun _ : ℝ ↦ Ioo (0 : ℝ) 1) 0 1 = Ioo 0 1 := by
    rw [intervalAumannIntegral_Ioo zero_lt_one intervalIntegrable_const intervalIntegrable_const
      (fun _ _ ↦ zero_lt_one)]
    simp
  rw [h_eq]
  intro hcomp
  have hclosed : IsClosed (Ioo (0 : ℝ) 1) := hcomp.isClosed
  have h0_mem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  rw [hclosed.closure_eq] at h0_mem
  exact h0_mem.1.false

/-- **Sharpness of atomlessness in Aumann's Convexity Theorem**: over the atomic Dirac measure
$\delta_0$ on $\mathbb{R}$, the Aumann integral $\int_{\mathbb{R}} \{0, 1\}\,d\delta_0 = \{0, 1\}$
of the compact-valued constant multifunction $x \mapsto \{0, 1\}$ is compact but not convex. -/
theorem isCompact_and_not_convex_aumannIntegral_dirac_pair_zero_one :
    IsCompact (aumannIntegral (Measure.dirac (0 : ℝ)) (fun _ : ℝ ↦ ({(0 : ℝ), 1} : Set ℝ))) ∧
      ¬ Convex ℝ (aumannIntegral (Measure.dirac (0 : ℝ)) (fun _ : ℝ ↦ ({(0 : ℝ), 1} : Set ℝ))) := by
  refine ⟨?_, not_convex_aumannIntegral_dirac_pair_zero_one⟩
  rw [aumannIntegral_dirac_pair_zero_one]
  exact ( isCompact_singleton.insert 0 )

end Witnesses

end MeasureTheory
