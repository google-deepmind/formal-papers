module

public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Process.Stopping

/-!
# Modifications of Stochastic Processes and Galmarino's Causality Test

This module develops the theory of modifications of stochastic processes, invariance of single-time,
finite-dimensional, and product-space path laws under modifications, path-regularity upgrades from
modification to indistinguishability on countable, separable, and second-countable linearly ordered
index spaces, strict separation counterexamples, and Galmarino's causality test characterizing
stopping times for the canonical filtration `MeasureTheory.Filtration.piLE` on trajectory space.

1. **Modifications and algebraic/measure permanence**: two stochastic processes `X, Y : ι → Ω → E`
   are modifications of one another (`ProbabilityTheory.IsModification P X Y`) when `X t =ᵐ[P] Y t`
   for every index `t : ι`. This defines an equivalence relation coarsening
   `ProbabilityTheory.Indistinguishable` (`X ≡ᵐ[P] Y`), preserved under pointwise operations,
   measure domination, absolute continuity, measure restriction, and Kolmogorov's moment condition
   (`ProbabilityTheory.isAEKolmogorovProcess_iff_exists_isModification`).
2. **Invariance of marginal, finite-dimensional, and path laws**: a modification preserves
   coordinatewise `AEMeasurable` status, single-time distributions (`IdentDistrib` and
   `Measure.map`), finite-dimensional marginal restrictions along arbitrary `I : Finset ι`, and—by
   decomposing any measurable set in the product σ-algebra into a countable-coordinate cylinder via
   `MeasureTheory.MeasurableSet.eq_preimage_restrict_countable`—the full pushforward law on
   `Π t, E t` for arbitrary (not necessarily finite) measures when coordinates are measurable.
3. **Path-regularity upgrades to indistinguishability**: modification upgrades to
   indistinguishability (`X ≡ᵐ[P] Y ↔ IsModification P X Y`) whenever the index type is countable,
   whenever paths are almost surely continuous on a separable index space into a Hausdorff target,
   or whenever paths are almost surely right-continuous (or almost surely left-continuous, in
   particular càdlàg or càglàd) on an arbitrary second-countable linear order equipped with its
   order topology—with no dense-order or no-extrema assumptions, accounting explicitly for isolated
   order jumps (`s ⋖ t`) and order extrema (`IsMax` / `IsMin`).
4. **Strict separation and nontrivial witnesses**: the diagonal spike process
   `ProbabilityTheory.diagonalSpikeProcess t ω = if ω = t then 1 else 0` on `[0, 1]` is a
   modification of `0` under restricted Lebesgue measure yet fails to be indistinguishable from
   `0`, whereas modifying `0` on a single null fiber yields distinct yet indistinguishable
   processes on `[0, 1]`.
5. **Galmarino's causality test on canonical trajectory space**: on `Ω = Π i, X i` equipped with
   `MeasureTheory.Filtration.piLE`, a random time `τ : (Π i, X i) → WithTop ι` is a stopping time
   if and only if every level set `{ω | τ ω ≤ t}` is measurable in the product σ-algebra and `τ` is
   causal (`MeasureTheory.IsGalmarinoCausal`), and on partial orders with nonempty fibers this is
   further equivalent to pathwise determination `τ ω = τ ω'` whenever `τ ω ≤ t` and `ω, ω'` agree
   on `{s | s ≤ t}`. The one-step lookahead time `MeasureTheory.binaryLookaheadTime` separates
   product measurability of level sets from Galmarino causality and stopping-time adaptation.

## Main declarations

### Re-exported from `PaperLib.Probability.StochasticProcess.Modification`

* `ProbabilityTheory.IsModification`: coordinatewise almost-everywhere equality
  `∀ t, X t =ᵐ[P] Y t` of stochastic processes.
* `ProbabilityTheory.Indistinguishable.isModification`: indistinguishability implies modification.
* `ProbabilityTheory.isAEKolmogorovProcess_iff_exists_isModification`: characterization of
  `IsAEKolmogorovProcess` via existence of a `IsKolmogorovProcess` modification.
* `ProbabilityTheory.IsModification.identDistrib_eval`,
  `ProbabilityTheory.IsModification.map_eval_eq`,
  `ProbabilityTheory.IsModification.map_restrict_eq`: single-time and restricted-law invariance.
* `ProbabilityTheory.IsModification.indistinguishable_of_countable`: upgrade from modification to
  indistinguishability on countable index sets.

### Defined in this module

* `ProbabilityTheory.IsKolmogorovProcess.isAEKolmogorovProcess_of_isModification`,
  `ProbabilityTheory.IsAEKolmogorovProcess.congr_isModification`: permanence of
  `IsAEKolmogorovProcess` under `IsModification`.
* `ProbabilityTheory.IsModification.ae_eq_finset_restrict`,
  `ProbabilityTheory.IsModification.identDistrib_finset_restrict`,
  `ProbabilityTheory.IsModification.map_pi_eq`,
  `ProbabilityTheory.IsModification.map_pi_eq_of_isFiniteMeasure`,
  `ProbabilityTheory.IsModification.identDistrib_pi`: invariance of finite-dimensional and full
  trajectory laws under modifications.
* `ProbabilityTheory.indistinguishable_iff_isModification_of_countable`: equivalence of
  modification and indistinguishability on countable index sets.
* `ProbabilityTheory.IsModification.indistinguishable_of_ae_continuous`,
  `ProbabilityTheory.indistinguishable_iff_isModification_of_ae_continuous`: upgrade from
  modification to indistinguishability for almost surely continuous processes on separable spaces.
* `ProbabilityTheory.eq_of_isRightContinuous_of_eqOn`,
  `ProbabilityTheory.eq_of_isLeftContinuous_of_eqOn`,
  `ProbabilityTheory.IsModification.indistinguishable_of_ae_isRightContinuous`,
  `ProbabilityTheory.indistinguishable_iff_isModification_of_ae_isRightContinuous`,
  `ProbabilityTheory.IsModification.indistinguishable_of_ae_isLeftContinuous`,
  `ProbabilityTheory.indistinguishable_iff_isModification_of_ae_isLeftContinuous`,
  `ProbabilityTheory.IsModification.indistinguishable_of_ae_isCadlag`,
  `ProbabilityTheory.IsModification.indistinguishable_of_ae_isCaglad`: deterministic uniqueness and
  indistinguishability upgrades for right- and left-continuous processes on general
  second-countable linear orders.
* `ProbabilityTheory.diagonalSpikeProcess`,
  `ProbabilityTheory.isModification_diagonalSpikeProcess_zero`,
  `ProbabilityTheory.not_indistinguishable_diagonalSpikeProcess_zero`,
  `ProbabilityTheory.exists_ne_and_indistinguishable_Icc`: strict separation between modification
  and indistinguishability and nontrivial indistinguishable distinct processes on `[0, 1]`.
* `MeasureTheory.IsGalmarinoCausal`, `MeasureTheory.IsStoppingTime.isGalmarinoCausal`,
  `MeasureTheory.IsStoppingTime.eq_of_forall_le_eq`,
  `MeasureTheory.isStoppingTime_piLE_iff_isGalmarinoCausal`,
  `MeasureTheory.tfae_isStoppingTime_piLE`: Galmarino's causality test on canonical trajectory
  space `Π i, X i`.
* `MeasureTheory.binaryLookaheadTime`,
  `MeasureTheory.measurableSet_binaryLookaheadTime_le`,
  `MeasureTheory.not_isGalmarinoCausal_binaryLookaheadTime`,
  `MeasureTheory.not_isStoppingTime_piLE_binaryLookaheadTime`: one-step lookahead witness
  separating product measurability of level sets from Galmarino causality.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Modifications of Stochastic Processes -/

section Basic

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {X Y : ι → Ω → E}

/-- Symmetric equivalence of `IsModification P X Y` and `IsModification P Y X`. -/
lemma isModification_comm : IsModification P X Y ↔ IsModification P Y X :=
  ⟨IsModification.symm, IsModification.symm⟩

/-- Under the zero measure, any two processes are modifications of one another. -/
@[simp]
lemma isModification_zero_measure (X Y : ι → Ω → E) :
    IsModification (0 : Measure Ω) X Y :=
  isModification_iff.mpr fun _ ↦ by simp [Filter.EventuallyEq]

/-- `IsModification` is monotone downwards in the reference measure (`Q ≤ P`). -/
lemma IsModification.mono_measure (h : IsModification P X Y) (hQP : Q ≤ P) :
    IsModification Q X Y :=
  h.mono_ac (Measure.absolutelyContinuous_of_le hQP)

/-- Restricting the reference measure to a subset preserves `IsModification`. -/
lemma IsModification.restrict_measure (h : IsModification P X Y) (s : Set Ω) :
    IsModification (P.restrict s) X Y :=
  h.mono_measure Measure.restrict_le_self

end Basic

/-! ### Bridge to `IsAEKolmogorovProcess` -/

section Kolmogorov

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω} [PseudoEMetricSpace E]
  {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X Y : T → Ω → E}

/-- Any modification of a process satisfying `IsKolmogorovProcess` satisfies
`IsAEKolmogorovProcess` with the same exponents and constant. -/
lemma IsKolmogorovProcess.isAEKolmogorovProcess_of_isModification
    (hY : IsKolmogorovProcess Y P p q M) (hXY : IsModification P X Y) :
    ProbabilityTheory.IsAEKolmogorovProcess X P p q M :=
  isAEKolmogorovProcess_iff_exists_isModification.mpr ⟨Y, hY, hXY⟩

/-- `IsAEKolmogorovProcess` is invariant under `IsModification`. -/
lemma IsAEKolmogorovProcess.congr_isModification
    (hX : IsAEKolmogorovProcess X P p q M) (hXY : IsModification P X Y) :
    IsAEKolmogorovProcess Y P p q M :=
  hX.congr hXY.ae_eq_eval

end Kolmogorov

/-! ### Invariance of Marginal, Finite-Dimensional, and Trajectory Laws -/

section Laws

section FinsetAE

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E}

/-- Restricting modified processes to any finite index set `I : Finset ι` yields almost-everywhere
equal finite-tuple random variables `ω ↦ I.restrict (X · ω)` and `ω ↦ I.restrict (Y · ω)`. -/
lemma IsModification.ae_eq_finset_restrict (h : IsModification P X Y) (I : Finset ι) :
    (fun ω ↦ I.restrict (X · ω)) =ᵐ[P] (fun ω ↦ I.restrict (Y · ω)) := by
  have hI : ∀ᵐ ω ∂P, ∀ i : I, X i ω = Y i ω := ae_all_iff.2 fun i ↦ h i
  filter_upwards [hI] with ω hω
  exact funext hω

end FinsetAE

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
  {P : Measure Ω} {X Y : ι → Ω → E}

/-- Coordinatewise `AEMeasurable` status at time `t` is invariant under `IsModification`. -/
lemma IsModification.aemeasurable_iff (h : IsModification P X Y) (t : ι) :
    AEMeasurable (X t) P ↔ AEMeasurable (Y t) P :=
  ⟨fun hX ↦ hX.congr (h t), fun hY ↦ hY.congr (h t).symm⟩

/-- For any finite index set `I : Finset ι`, finite-dimensional restrictions of modified processes
are identically distributed (`IdentDistrib`) whenever the coordinates on `I` are `AEMeasurable`. -/
lemma IsModification.identDistrib_finset_restrict (h : IsModification P X Y) (I : Finset ι)
    (hX : ∀ t ∈ I, AEMeasurable (X t) P) :
    IdentDistrib (fun ω ↦ I.restrict (X · ω)) (fun ω ↦ I.restrict (Y · ω)) P P :=
  IdentDistrib.of_ae_eq (AEMeasurable.of_eval fun i ↦ hX i.val i.property)
    (h.ae_eq_finset_restrict I)

/-- Two modifications with measurable coordinates induce the exact same pushforward law on the
product path space `ι → E` for an **arbitrary** measure `P` (not necessarily finite or σ-finite):
every measurable set in the product σ-algebra depends only on countably many coordinates, on which
`X` and `Y` agree almost everywhere simultaneously. -/
theorem IsModification.map_pi_eq (h : IsModification P X Y)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) :
    P.map (fun ω t ↦ X t ω) = P.map (fun ω t ↦ Y t ω) := by
  ext s hs
  rw [Measure.map_apply (Measurable.of_eval hX) hs,
    Measure.map_apply (Measurable.of_eval hY) hs]
  obtain ⟨I, B, hIc, rfl⟩ := hs.eq_preimage_restrict_countable
  have : Countable I := hIc.to_subtype
  have hI : ∀ᵐ ω ∂P, ∀ i : I, X i ω = Y i ω := ae_all_iff.2 fun i ↦ h i
  refine measure_congr ?_
  filter_upwards [hI] with ω hω
  have hdom : I.domRestrict (fun t ↦ X t ω) = I.domRestrict (fun t ↦ Y t ω) := funext hω
  change I.domRestrict (fun t ↦ X t ω) ∈ B ↔ I.domRestrict (fun t ↦ Y t ω) ∈ B
  rw [hdom]

/-- Under a finite measure `P`, two `AEMeasurable` trajectory maps that are modifications of each
other induce equal pushforward path laws via `ProbabilityTheory.map_eq_of_forall_ae_eq`. -/
lemma IsModification.map_pi_eq_of_isFiniteMeasure [IsFiniteMeasure P] (h : IsModification P X Y)
    (hX : AEMeasurable (fun ω t ↦ X t ω) P) (hY : AEMeasurable (fun ω t ↦ Y t ω) P) :
    P.map (fun ω t ↦ X t ω) = P.map (fun ω t ↦ Y t ω) :=
  map_eq_of_forall_ae_eq hX hY h

/-- Two modifications with measurable coordinates have identically distributed trajectory maps into
the product space `ι → E` under any measure `P`. -/
lemma IsModification.identDistrib_pi (h : IsModification P X Y)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P where
  aemeasurable_fst := (Measurable.of_eval hX).aemeasurable
  aemeasurable_snd := (Measurable.of_eval hY).aemeasurable
  map_eq := h.map_pi_eq hX hY

end Laws

/-! ### 2. Path-Regularity Upgrades from Modification to Indistinguishability -/

section CountableIndex

variable {ι Ω E : Type*} [Countable ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {X Y : ι → Ω → E}

/-- On a countable index set, indistinguishability and modification are equivalent. -/
theorem indistinguishable_iff_isModification_of_countable :
    X ≡ᵐ[P] Y ↔ IsModification P X Y :=
  ⟨Indistinguishable.isModification, IsModification.indistinguishable_of_countable⟩

end CountableIndex

section ContinuousPaths

variable {ι Ω E : Type*} [TopologicalSpace ι] [SeparableSpace ι]
  [TopologicalSpace E] [T2Space E] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {X Y : ι → Ω → E}

/-- Two modifications with `P`-almost surely continuous sample paths indexed by a separable space
and valued in a Hausdorff space are indistinguishable. -/
theorem IsModification.indistinguishable_of_ae_continuous (h : IsModification P X Y)
    (hX : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (hY : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) :
    X ≡ᵐ[P] Y := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  have : Countable D := hDc.to_subtype
  have hD_ae : ∀ᵐ ω ∂P, ∀ d : D, X d ω = Y d ω := ae_all_iff.2 fun d ↦ h d
  filter_upwards [hX, hY, hD_ae] with ω hXω hYω hDω
  exact congrFun (Continuous.ext_on hDd hXω hYω fun d hd ↦ hDω ⟨d, hd⟩)

/-- For processes with `P`-almost surely continuous sample paths on a separable index space into a
Hausdorff target, indistinguishability is equivalent to being a modification. -/
theorem indistinguishable_iff_isModification_of_ae_continuous
    (hX : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (hY : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) :
    X ≡ᵐ[P] Y ↔ IsModification P X Y :=
  ⟨Indistinguishable.isModification, fun h ↦ h.indistinguishable_of_ae_continuous hX hY⟩

end ContinuousPaths

section OneSidedContinuousPaths

private lemma countable_isMax_set {ι : Type*} [LinearOrder ι] :
    ({t : ι | IsMax t} : Set ι).Countable := by
  refine Set.Subsingleton.countable fun a ha b hb ↦ ?_
  rcases le_total a b with hab | hba
  · exact le_antisymm hab (ha hab)
  · exact le_antisymm (hb hba) hba

private lemma countable_isMin_set {ι : Type*} [LinearOrder ι] :
    ({t : ι | IsMin t} : Set ι).Countable := by
  refine Set.Subsingleton.countable fun a ha b hb ↦ ?_
  rcases le_total a b with hab | hba
  · exact le_antisymm hab (hb hab)
  · exact le_antisymm (ha hba) hba

/-- Deterministic uniqueness for right-continuous functions on an arbitrary linear order with the
order topology (without assuming `DenselyOrdered` or `NoMaxOrder`): if two right-continuous
functions into a Hausdorff space agree on a dense set `D`, at all left endpoints of order jumps
`{s | ∃ t, s ⋖ t}`, and at all maximal elements `{t | IsMax t}`, then they are equal everywhere. -/
theorem eq_of_isRightContinuous_of_eqOn {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [TopologicalSpace E] [T2Space E] {f g : ι → E}
    (hf : IsRightContinuous f) (hg : IsRightContinuous g) {D : Set ι} (hDd : Dense D)
    (hEq : EqOn f g (D ∪ {s : ι | ∃ t, s ⋖ t} ∪ {t : ι | IsMax t})) :
    f = g := by
  let S : Set ι := D ∪ {s : ι | ∃ t, s ⋖ t} ∪ {t : ι | IsMax t}
  ext t
  by_cases htS : t ∈ S
  · exact hEq htS
  have hnotMax : ¬ IsMax t := fun hm ↦ htS (Or.inr hm)
  have hnotCov : ∀ u, ¬ (t ⋖ u) := fun u hc ↦ htS (Or.inl (Or.inr ⟨u, hc⟩))
  obtain ⟨u₀, htu₀⟩ := not_isMax_iff.mp hnotMax
  have hne : (𝓝[>] t ⊓ 𝓟 S).NeBot := by
    rw [((nhdsGT_basis_of_exists_gt ⟨u₀, htu₀⟩).inf_principal S).neBot_iff]
    intro u htu
    obtain ⟨q, hqD, hqIoo⟩ := hDd.exists_mem_open isOpen_Ioo
      ((not_covBy_iff_exists_mem_Ioo htu).mp (hnotCov u))
    exact ⟨q, hqIoo, Or.inl (Or.inl hqD)⟩
  have hft : Tendsto f (𝓝[>] t ⊓ 𝓟 S) (𝓝 (f t)) := (hf t).tendsto.mono_left inf_le_left
  have hgt : Tendsto g (𝓝[>] t ⊓ 𝓟 S) (𝓝 (g t)) := (hg t).tendsto.mono_left inf_le_left
  have hfg : f =ᶠ[𝓝[>] t ⊓ 𝓟 S] g :=
    eventually_inf_principal.mpr (Eventually.of_forall fun s hs ↦ hEq hs)
  exact tendsto_nhds_unique (hft.congr' hfg) hgt

/-- Deterministic uniqueness for left-continuous functions on an arbitrary linear order with the
order topology (without assuming `DenselyOrdered` or `NoMinOrder`): if two left-continuous
functions into a Hausdorff space agree on a dense set `D`, at all right endpoints of order jumps
`{t | ∃ s, s ⋖ t}`, and at all minimal elements `{t | IsMin t}`, then they are equal everywhere. -/
theorem eq_of_isLeftContinuous_of_eqOn {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [TopologicalSpace E] [T2Space E] {f g : ι → E}
    (hf : IsLeftContinuous f) (hg : IsLeftContinuous g) {D : Set ι} (hDd : Dense D)
    (hEq : EqOn f g (D ∪ {t : ι | ∃ s, s ⋖ t} ∪ {t : ι | IsMin t})) :
    f = g := by
  have hd : Dense (OrderDual.toDual '' D) :=
    OrderDual.toDual.surjective.denseRange.dense_image continuous_toDual hDd
  have hfg : f ∘ OrderDual.ofDual = g ∘ OrderDual.ofDual := by
    refine eq_of_isRightContinuous_of_eqOn (ι := ιᵒᵈ)
      (fun a ↦ hf (OrderDual.ofDual a)) (fun a ↦ hg (OrderDual.ofDual a)) hd ?_
    rintro a ((⟨x, hxD, rfl⟩ | ⟨b, hcov⟩) | hmax)
    · exact hEq (Or.inl (Or.inl hxD))
    · exact hEq (Or.inl (Or.inr ⟨OrderDual.ofDual b, ofDual_covBy_ofDual_iff.mpr hcov⟩))
    · exact hEq (Or.inr hmax)
  funext t
  exact congrFun hfg (OrderDual.toDual t)

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [TopologicalSpace E] [T2Space E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E}

/-- Two modifications with `P`-almost surely right-continuous sample paths on an arbitrary
second-countable linear order (with the order topology) into a Hausdorff space are
indistinguishable. Neither `DenselyOrdered` nor `NoMaxOrder` is required. -/
theorem IsModification.indistinguishable_of_ae_isRightContinuous (h : IsModification P X Y)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ X t ω))
    (hY : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ Y t ω)) :
    X ≡ᵐ[P] Y := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  let S : Set ι := D ∪ {s : ι | ∃ t, s ⋖ t} ∪ {t : ι | IsMax t}
  have hSc : S.Countable :=
    (hDc.union countable_setOfPred_covBy_right).union countable_isMax_set
  have : Countable S := hSc.to_subtype
  have hS_ae : ∀ᵐ ω ∂P, ∀ s : S, X s ω = Y s ω := ae_all_iff.2 fun s ↦ h s
  filter_upwards [hX, hY, hS_ae] with ω hXω hYω hSω
  exact congrFun (eq_of_isRightContinuous_of_eqOn hXω hYω hDd fun s hs ↦ hSω ⟨s, hs⟩)

/-- For processes with `P`-almost surely right-continuous sample paths on an arbitrary
second-countable linear order into a Hausdorff target, indistinguishability is equivalent to
being a modification. -/
theorem indistinguishable_iff_isModification_of_ae_isRightContinuous
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ X t ω))
    (hY : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ Y t ω)) :
    X ≡ᵐ[P] Y ↔ IsModification P X Y :=
  ⟨Indistinguishable.isModification, fun h ↦ h.indistinguishable_of_ae_isRightContinuous hX hY⟩

/-- Two modifications with `P`-almost surely left-continuous sample paths on an arbitrary
second-countable linear order (with the order topology) into a Hausdorff space are
indistinguishable. Neither `DenselyOrdered` nor `NoMinOrder` is required. -/
theorem IsModification.indistinguishable_of_ae_isLeftContinuous (h : IsModification P X Y)
    (hX : ∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦ X t ω))
    (hY : ∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦ Y t ω)) :
    X ≡ᵐ[P] Y := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  let S : Set ι := D ∪ {t : ι | ∃ s, s ⋖ t} ∪ {t : ι | IsMin t}
  have hSc : S.Countable :=
    (hDc.union countable_setOfPred_covBy_left).union countable_isMin_set
  have : Countable S := hSc.to_subtype
  have hS_ae : ∀ᵐ ω ∂P, ∀ s : S, X s ω = Y s ω := ae_all_iff.2 fun s ↦ h s
  filter_upwards [hX, hY, hS_ae] with ω hXω hYω hSω
  exact congrFun (eq_of_isLeftContinuous_of_eqOn hXω hYω hDd fun s hs ↦ hSω ⟨s, hs⟩)

/-- For processes with `P`-almost surely left-continuous sample paths on an arbitrary
second-countable linear order into a Hausdorff target, indistinguishability is equivalent to
being a modification. -/
theorem indistinguishable_iff_isModification_of_ae_isLeftContinuous
    (hX : ∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦ X t ω))
    (hY : ∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦ Y t ω)) :
    X ≡ᵐ[P] Y ↔ IsModification P X Y :=
  ⟨Indistinguishable.isModification, fun h ↦ h.indistinguishable_of_ae_isLeftContinuous hX hY⟩

/-- Two modifications with `P`-almost surely càdlàg sample paths on a second-countable linear order
into a Hausdorff space are indistinguishable. -/
theorem IsModification.indistinguishable_of_ae_isCadlag (h : IsModification P X Y)
    (hX : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ X t ω))
    (hY : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ Y t ω)) :
    X ≡ᵐ[P] Y :=
  h.indistinguishable_of_ae_isRightContinuous
    (hX.mono fun _ hω ↦ hω.isRightContinuous)
    (hY.mono fun _ hω ↦ hω.isRightContinuous)

/-- Two modifications with `P`-almost surely càglàd sample paths on a second-countable linear order
into a Hausdorff space are indistinguishable. -/
theorem IsModification.indistinguishable_of_ae_isCaglad (h : IsModification P X Y)
    (hX : ∀ᵐ ω ∂P, IsCaglad (fun t ↦ X t ω))
    (hY : ∀ᵐ ω ∂P, IsCaglad (fun t ↦ Y t ω)) :
    X ≡ᵐ[P] Y :=
  h.indistinguishable_of_ae_isLeftContinuous
    (hX.mono fun _ hω ↦ hω.isLeftContinuous)
    (hY.mono fun _ hω ↦ hω.isLeftContinuous)

end OneSidedContinuousPaths

/-! ### 3. Diagonal Spike Counterexample and Nontrivial Separation Witnesses -/

section Counterexample

/-- The diagonal spike process `X_t(ω) = 1_{ω = t}` on `ℝ × ℝ`: at each fixed time `t`, it vanishes
outside the Lebesgue-null singleton `{t}`, whereas every sample path `t ↦ X_t(ω)` spikes to `1` at
`t = ω`. -/
noncomputable def diagonalSpikeProcess : ℝ → ℝ → ℝ :=
  fun t ω ↦ if ω = t then 1 else 0

/-- Definitional equation for `diagonalSpikeProcess`. -/
lemma diagonalSpikeProcess_def :
    diagonalSpikeProcess = fun t ω ↦ if ω = t then 1 else 0 := by
  rfl

/-- On the diagonal `ω = t`, `diagonalSpikeProcess` evaluates to `1`. -/
lemma diagonalSpikeProcess_self (t : ℝ) :
    diagonalSpikeProcess t t = 1 := by
  simp [diagonalSpikeProcess_def]

/-- Pointwise evaluation of `diagonalSpikeProcess` at time `t` and sample `ω`. -/
@[simp, grind =]
lemma diagonalSpikeProcess_apply (t ω : ℝ) :
    diagonalSpikeProcess t ω = if ω = t then 1 else 0 := by
  rfl

/-- Off the diagonal (`ω ≠ t`), `diagonalSpikeProcess t ω` vanishes. -/
lemma diagonalSpikeProcess_of_ne {t ω : ℝ} (h : ω ≠ t) :
    diagonalSpikeProcess t ω = 0 := by
  simp [h]

/-- Each time slice `diagonalSpikeProcess t` is Borel measurable on `ℝ`. -/
lemma measurable_diagonalSpikeProcess (t : ℝ) :
    Measurable (diagonalSpikeProcess t) := by
  have h_ind : diagonalSpikeProcess t = ({t} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : ω = t <;> simp [h]
  rw [h_ind]
  exact measurable_const.indicator (measurableSet_singleton t)

/-- Under Lebesgue measure restricted to `[0, 1]`, `diagonalSpikeProcess` is a modification of the
identically zero process `0`. -/
theorem isModification_diagonalSpikeProcess_zero :
    IsModification (volume.restrict (Set.Icc (0 : ℝ) 1)) diagonalSpikeProcess 0 := by
  rw [isModification_iff]
  intro t
  have h0 : volume.restrict (Set.Icc (0 : ℝ) 1) {t} = 0 :=
    nonpos_iff_eq_zero.mp <|
      (Measure.restrict_apply_le (Set.Icc (0 : ℝ) 1) {t}).trans_eq Real.volume_singleton
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) h0
  simp only [diagonalSpikeProcess_apply, Pi.zero_apply, ite_eq_right_iff, one_ne_zero,
    imp_false, Decidable.not_not] at hω
  exact hω

/-- Under Lebesgue measure restricted to `[0, 1]`, `diagonalSpikeProcess` is **not**
indistinguishable from the zero process `0`: for every `ω ∈ [0, 1]`, `diagonalSpikeProcess ω ω = 1`,
so the exceptional set contains `[0, 1]` of measure `1`. -/
theorem not_indistinguishable_diagonalSpikeProcess_zero :
    ¬ (diagonalSpikeProcess ≡ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0) := by
  intro h
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ {ω : ℝ | ¬ ∀ t, diagonalSpikeProcess t ω = 0} := by
    intro ω _ hω
    exact one_ne_zero ((diagonalSpikeProcess_self ω).symm.trans (hω ω))
  have hmeas : volume (Set.Icc (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Icc]
  have hzero : volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null hsub (ae_iff.mp h)
  rw [Measure.restrict_apply_self, hmeas] at hzero
  exact one_ne_zero hzero

/-- Strict separation witness on `[0, 1]`: there exist two Borel-measurable real-valued processes
indexed by `ℝ` that are modifications of each other under `volume.restrict [0, 1]` (and hence share
the same product-space path law) yet are not indistinguishable. -/
theorem exists_isModification_and_not_indistinguishable_Icc :
    ∃ X Y : ℝ → ℝ → ℝ,
      (∀ t, Measurable (X t)) ∧ (∀ t, Measurable (Y t)) ∧
      IsModification (volume.restrict (Set.Icc (0 : ℝ) 1)) X Y ∧
      ¬ (X ≡ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] Y) :=
  ⟨diagonalSpikeProcess, 0, measurable_diagonalSpikeProcess, fun _ ↦ measurable_const,
    isModification_diagonalSpikeProcess_zero, not_indistinguishable_diagonalSpikeProcess_zero⟩

/-- Non-vacuity and non-degeneracy witness on `[0, 1]`: there exist two distinct (`X ≠ Y`)
real-valued processes indexed by `ℝ` with continuous sample paths that are indistinguishable under
`volume.restrict [0, 1]`. -/
theorem exists_ne_and_indistinguishable_Icc :
    ∃ X Y : ℝ → ℝ → ℝ,
      X ≠ Y ∧ (∀ ω, Continuous (fun t ↦ X t ω)) ∧ (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      (X ≡ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] Y) := by
  refine ⟨fun _ ω ↦ if ω = 0 then 1 else 0, 0, ?_, fun _ ↦ continuous_const,
    fun _ ↦ continuous_const, ?_⟩
  · intro hEq
    have h0 := congrFun (congrFun hEq 0) 0
    simp at h0
  · have h0 : volume.restrict (Set.Icc (0 : ℝ) 1) {(0 : ℝ)} = 0 :=
      nonpos_iff_eq_zero.mp <|
        (Measure.restrict_apply_le (Set.Icc (0 : ℝ) 1) {(0 : ℝ)}).trans_eq Real.volume_singleton
    rw [Indistinguishable, eventually_iff_exists_mem]
    refine ⟨{(0 : ℝ)}ᶜ, mem_ae_iff.mpr (by simp [h0]), fun ω hω t ↦ ?_⟩
    have hne : ω ≠ 0 := hω
    simp [hne]

end Counterexample

end ProbabilityTheory

/-! ### 4. Galmarino's Causality Test on Canonical Trajectory Space -/

namespace MeasureTheory

section GalmarinoPreorder

variable {ι : Type*} [Preorder ι] {X : ι → Type*}

/-- **Galmarino causality** for a random time `τ : (Π i, X i) → WithTop ι` on canonical trajectory
space: whether `τ` has occurred by time `t` (`τ ω ≤ t`) is invariant under modifying coordinates
outside `{s | s ≤ t}`, i.e. whenever `ω s = ω' s` for all `s ≤ t`, one has `τ ω ≤ t ↔ τ ω' ≤ t`. -/
def IsGalmarinoCausal (τ : (Π i, X i) → WithTop ι) : Prop :=
  ∀ t : ι, ∀ (ω ω' : Π i, X i), (∀ s ≤ t, ω s = ω' s) → (τ ω ≤ t ↔ τ ω' ≤ t)

/-- Definitional unfolding of `IsGalmarinoCausal`. -/
lemma isGalmarinoCausal_def (τ : (Π i, X i) → WithTop ι) :
    IsGalmarinoCausal τ ↔
      ∀ t : ι, ∀ (ω ω' : Π i, X i), (∀ s ≤ t, ω s = ω' s) → (τ ω ≤ t ↔ τ ω' ≤ t) :=
  Iff.rfl

/-- Every constant finite time `ω ↦ (c : WithTop ι)` is Galmarino causal. -/
lemma isGalmarinoCausal_const_coe (c : ι) :
    IsGalmarinoCausal (fun _ : Π i, X i ↦ (c : WithTop ι)) :=
  fun _ _ _ _ ↦ Iff.rfl

/-- Every constant `WithTop ι`-valued time (including `⊤`) is Galmarino causal. -/
@[simp]
lemma isGalmarinoCausal_const (c : WithTop ι) :
    IsGalmarinoCausal (fun _ : Π i, X i ↦ c) :=
  fun _ _ _ _ ↦ Iff.rfl

section WithMeasurableSpace

variable [∀ i, MeasurableSpace (X i)]

/-- Unconditional necessity in Galmarino's test: every stopping time for the canonical filtration
`Filtration.piLE` on `Π i, X i` is Galmarino causal (no fiber nonemptiness required). -/
theorem IsStoppingTime.isGalmarinoCausal {τ : (Π i, X i) → WithTop ι}
    (hτ : IsStoppingTime Filtration.piLE τ) :
    IsGalmarinoCausal τ := by
  intro t ω ω' heq
  obtain ⟨B, -, hB⟩ := hτ t
  have hres : Preorder.restrictLe t ω = Preorder.restrictLe t ω' :=
    funext fun s ↦ heq s.val s.property
  have hmem : ω ∈ {x | τ x ≤ t} ↔ ω' ∈ {x | τ x ≤ t} := by
    rw [← hB, Set.mem_preimage, Set.mem_preimage, hres]
  simpa only [Set.mem_ofPred_eq] using hmem

/-- **Galmarino's Causality Test** on preordered index sets: when every fiber `X i` is nonempty, a
random time `τ : (Π i, X i) → WithTop ι` is a stopping time with respect to `Filtration.piLE` if
and only if each level set `{ω | τ ω ≤ t}` is measurable in the product σ-algebra and `τ` satisfies
`IsGalmarinoCausal τ`. -/
theorem isStoppingTime_piLE_iff_isGalmarinoCausal [∀ i, Nonempty (X i)]
    {τ : (Π i, X i) → WithTop ι} :
    IsStoppingTime Filtration.piLE τ ↔
      (∀ t : ι, MeasurableSet {ω | τ ω ≤ t}) ∧ IsGalmarinoCausal τ := by
  constructor
  · exact fun hτ ↦ ⟨fun t ↦ Filtration.piLE.le t _ (hτ t), hτ.isGalmarinoCausal⟩
  · rintro ⟨hmeas, hcausal⟩ t
    classical
    let ω₀ : Π i, X i := fun i ↦ Classical.arbitrary (X i)
    let extMap : (Π i : Set.Iic t, X i) → (Π i, X i) :=
      fun y i ↦ if hi : i ≤ t then y ⟨i, hi⟩ else ω₀ i
    have hext_meas : Measurable extMap := by
      refine Measurable.of_eval fun i ↦ ?_
      by_cases hi : i ≤ t
      · simp only [extMap, dite_eq_left hi]
        exact measurable_pi_apply (⟨i, hi⟩ : Set.Iic t)
      · simp only [extMap, dite_eq_right hi]
        exact measurable_const
    refine ⟨extMap ⁻¹' {ω | τ ω ≤ t}, hext_meas (hmeas t), ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact hcausal t (extMap (Preorder.restrictLe t ω)) ω fun s hst ↦ by
      simp [extMap, dite_eq_left hst, Preorder.restrictLe]

end WithMeasurableSpace

end GalmarinoPreorder

section GalmarinoPartialOrder

variable {ι : Type*} [PartialOrder ι] {X : ι → Type*}

/-- On a partially ordered index set, Galmarino causality implies exact pathwise determination up
to the stopping time: if `τ ω ≤ t` and `ω, ω'` agree on `{s | s ≤ t}`, then `τ ω = τ ω'`. -/
theorem IsGalmarinoCausal.eq_of_forall_le_eq {τ : (Π i, X i) → WithTop ι}
    (hcausal : IsGalmarinoCausal τ) {t : ι} {ω ω' : Π i, X i}
    (hω : τ ω ≤ t) (heq : ∀ s ≤ t, ω s = ω' s) :
    τ ω = τ ω' := by
  cases h1 : τ ω with
  | top => simp [h1] at hω
  | coe a =>
    have hat : a ≤ t := WithTop.coe_le_coe.mp (h1 ▸ hω)
    have hle' : τ ω' ≤ a :=
      (hcausal a ω ω' fun s hsa ↦ heq s (hsa.trans hat)).mp (by simp [h1])
    cases h2 : τ ω' with
    | top => simp [h2] at hle'
    | coe b =>
      have hba : b ≤ a := WithTop.coe_le_coe.mp (h2 ▸ hle')
      have hbt : b ≤ t := hba.trans hat
      have hab : a ≤ b := WithTop.coe_le_coe.mp <| h1 ▸
        (hcausal b ω' ω fun s hsb ↦ (heq s (hsb.trans hbt)).symm).mp (by simp [h2])
      exact congrArg WithTop.some (le_antisymm hab hba)

/-- Equivalence between `IsGalmarinoCausal` and one-sided pathwise equality `τ ω = τ ω'` whenever
`τ ω ≤ t` and `ω, ω'` agree up to `t` on a partially ordered index set. -/
theorem isGalmarinoCausal_iff_forall_le_eq {τ : (Π i, X i) → WithTop ι} :
    IsGalmarinoCausal τ ↔
      ∀ t : ι, ∀ (ω ω' : Π i, X i), τ ω ≤ t → (∀ s ≤ t, ω s = ω' s) → τ ω = τ ω' := by
  constructor
  · exact fun hcausal t ω ω' hω heq ↦ hcausal.eq_of_forall_le_eq hω heq
  · intro h t ω ω' heq
    refine ⟨fun hle ↦ h t ω ω' hle heq ▸ hle, fun hle' ↦ ?_⟩
    exact (h t ω' ω hle' fun s hs ↦ (heq s hs).symm) ▸ hle'

section WithMeasurableSpace

variable [∀ i, MeasurableSpace (X i)]

/-- Unconditional pathwise determination for stopping times on `Filtration.piLE` over a partially
ordered index set: if `τ ω ≤ t` and `ω s = ω' s` for all `s ≤ t`, then `τ ω = τ ω'`. -/
theorem IsStoppingTime.eq_of_forall_le_eq {τ : (Π i, X i) → WithTop ι}
    (hτ : IsStoppingTime Filtration.piLE τ)
    {t : ι} {ω ω' : Π i, X i} (hω : τ ω ≤ t) (heq : ∀ s ≤ t, ω s = ω' s) :
    τ ω = τ ω' :=
  hτ.isGalmarinoCausal.eq_of_forall_le_eq hω heq

/-- **Three-way Galmarino `TFAE`** on partially ordered index sets with nonempty fibers:
1. `IsStoppingTime Filtration.piLE τ`;
2. `(∀ t, MeasurableSet {ω | τ ω ≤ t}) ∧ IsGalmarinoCausal τ`;
3. `(∀ t, MeasurableSet {ω | τ ω ≤ t}) ∧ ∀ t ω ω', τ ω ≤ t → (∀ s ≤ t, ω s = ω' s) → τ ω = τ ω'`. -/
theorem tfae_isStoppingTime_piLE [∀ i, Nonempty (X i)] (τ : (Π i, X i) → WithTop ι) :
    [IsStoppingTime Filtration.piLE τ,
      (∀ t : ι, MeasurableSet {ω | τ ω ≤ t}) ∧ IsGalmarinoCausal τ,
      (∀ t : ι, MeasurableSet {ω | τ ω ≤ t}) ∧
        ∀ t : ι, ∀ (ω ω' : Π i, X i), τ ω ≤ t → (∀ s ≤ t, ω s = ω' s) → τ ω = τ ω'].TFAE := by
  tfae_have 1 ↔ 2 := isStoppingTime_piLE_iff_isGalmarinoCausal
  tfae_have 2 ↔ 3 := and_congr_right' isGalmarinoCausal_iff_forall_le_eq
  tfae_finish

end WithMeasurableSpace

end GalmarinoPartialOrder

section GalmarinoLinearOrder

variable {κ : Type*} [LinearOrder κ] {Y : κ → Type*}

/-- Pointwise maximum of two Galmarino causal random times on a linearly ordered index set is
Galmarino causal. -/
lemma IsGalmarinoCausal.max {τ σ : (Π i, Y i) → WithTop κ}
    (hτ : IsGalmarinoCausal τ) (hσ : IsGalmarinoCausal σ) :
    IsGalmarinoCausal (fun ω ↦ max (τ ω) (σ ω)) := by
  intro t ω ω' heq
  simp only [max_le_iff]
  exact and_congr (hτ t ω ω' heq) (hσ t ω ω' heq)

end GalmarinoLinearOrder

/-! ### Binary Lookahead Counterexample and Active Stopping-Time Witness -/

section LookaheadCounterexample

/-- The one-step lookahead random time `τ(ω) = 0` if `ω 1 = true` and `1` otherwise on canonical
binary path space `ℕ → Bool`: every level set `{ω | τ ω ≤ n}` is cylinder-measurable in the product
σ-algebra, yet deciding `{τ ≤ 0}` inspects coordinate `1 > 0`. -/
def binaryLookaheadTime : (ℕ → Bool) → WithTop ℕ :=
  fun ω ↦ if ω 1 then 0 else 1

/-- Definitional equation for `binaryLookaheadTime`. -/
lemma binaryLookaheadTime_def :
    binaryLookaheadTime = fun ω : ℕ → Bool ↦ if ω 1 then 0 else 1 := by
  rfl

/-- Pointwise evaluation of `binaryLookaheadTime` on a binary trajectory `ω`. -/
@[simp, grind =]
lemma binaryLookaheadTime_apply (ω : ℕ → Bool) :
    binaryLookaheadTime ω = if ω 1 then 0 else 1 := by
  rfl

/-- Every level set `{ω | binaryLookaheadTime ω ≤ n}` is measurable in the product σ-algebra on
`ℕ → Bool`. -/
theorem measurableSet_binaryLookaheadTime_le (n : ℕ) :
    MeasurableSet {ω : ℕ → Bool | binaryLookaheadTime ω ≤ n} := by
  have h : {ω : ℕ → Bool | binaryLookaheadTime ω ≤ n} =
      if n = 0 then {ω : ℕ → Bool | ω 1 = true} else Set.univ := by
    ext ω
    by_cases hn : n = 0
    · subst hn
      cases hω : ω 1 <;> simp [hω]
    · have h1 : (1 : WithTop ℕ) ≤ n :=
        WithTop.coe_le_coe.mpr (Nat.one_le_iff_ne_zero.mpr hn)
      cases hω : ω 1 <;> simp [hω, hn, h1]
  rw [h]
  split_ifs
  · exact @measurable_pi_apply ℕ (fun _ ↦ Bool) _ 1 {true} (measurableSet_singleton true)
  · exact MeasurableSet.univ

/-- `binaryLookaheadTime` violates `IsGalmarinoCausal`: two paths agreeing at time `0` but
differing at time `1` disagree on `{τ ≤ 0}`. -/
theorem not_isGalmarinoCausal_binaryLookaheadTime :
    ¬ IsGalmarinoCausal binaryLookaheadTime := by
  intro h
  have hiff := h 0 (fun _ ↦ true) (fun k ↦ k == 0) (fun s hs ↦ by
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
    rfl)
  simp at hiff

/-- `binaryLookaheadTime` is **not** a stopping time with respect to `Filtration.piLE`, despite all
of its level sets `{ω | binaryLookaheadTime ω ≤ n}` being measurable in `MeasurableSpace.pi`. -/
theorem not_isStoppingTime_piLE_binaryLookaheadTime :
    ¬ IsStoppingTime Filtration.piLE binaryLookaheadTime :=
  fun hτ ↦ not_isGalmarinoCausal_binaryLookaheadTime hτ.isGalmarinoCausal

/-- Non-vacuity witness on canonical binary trajectory space `ℕ → Bool`: there exists a
non-constant stopping time for `Filtration.piLE` (inspecting coordinate `0`) satisfying both
level-set measurability and `IsGalmarinoCausal`. -/
theorem exists_nonconst_isStoppingTime_piLE_bool :
    ∃ τ : (ℕ → Bool) → WithTop ℕ,
      (∃ ω ω', τ ω ≠ τ ω') ∧ IsStoppingTime Filtration.piLE τ ∧ IsGalmarinoCausal τ := by
  let τ : (ℕ → Bool) → WithTop ℕ := fun ω ↦ if ω 0 then 0 else 1
  have hmeas : ∀ n : ℕ, MeasurableSet {ω : ℕ → Bool | τ ω ≤ n} := by
    intro n
    have h : {ω : ℕ → Bool | τ ω ≤ n} =
        if n = 0 then {ω : ℕ → Bool | ω 0 = true} else Set.univ := by
      ext ω
      by_cases hn : n = 0
      · subst hn
        cases hω : ω 0 <;> simp [τ, hω]
      · have h1 : (1 : WithTop ℕ) ≤ n :=
          WithTop.coe_le_coe.mpr (Nat.one_le_iff_ne_zero.mpr hn)
        cases hω : ω 0 <;> simp [τ, hω, hn, h1]
    rw [h]
    split_ifs
    · exact @measurable_pi_apply ℕ (fun _ ↦ Bool) _ 0 {true} (measurableSet_singleton true)
    · exact MeasurableSet.univ
  have hcausal : IsGalmarinoCausal τ := by
    intro n ω ω' heq
    have h0 : ω 0 = ω' 0 := heq 0 (Nat.zero_le n)
    simp [τ, h0]
  exact ⟨τ, ⟨fun _ ↦ true, fun _ ↦ false, by simp [τ]⟩,
    isStoppingTime_piLE_iff_isGalmarinoCausal.mpr ⟨hmeas, hcausal⟩, hcausal⟩

end LookaheadCounterexample

end MeasureTheory
