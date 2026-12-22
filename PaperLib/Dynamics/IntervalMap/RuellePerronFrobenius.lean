module

public import PaperLib.Dynamics.IntervalMap.BirkhoffCone
public import PaperLib.Dynamics.IntervalMap.BranchEntropy
public import PaperLib.Dynamics.IntervalMap.ConformalMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Ring
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Ruelle–Perron–Frobenius Theorem, Variational Principle, and Quantitative EKP on $BV([0, 1))$

Unifies the transfer-operator, Patterson–Sullivan conformal-measure, Liverani Birkhoff-cone,
and Rokhlin–KL–Pinsker branch-entropy machinery for topologically exact piecewise strictly
monotone interval maps `Dynamics.IsPiecewiseMonotoneWith T b` on `[0, 1)`:

1. Zero extension `Dynamics.extendIco`, BV+$L^1$ norm `Dynamics.bvL1Norm` with equivalence
   `bvL1Norm f ≤ ‖f‖ ≤ 2 * bvL1Norm f`, interval free energy
   `Dynamics.intervalMeasureFreeEnergy`, variational pressure
   `Dynamics.intervalVariationalPressure`, and coboundary invariance.
2. Ruelle–Perron–Frobenius spectral gap theorem
   (`Dynamics.IsPiecewiseMonotoneWith.exists_ruellePerronFrobenius_bv`) with non-atomic
   conformal eigenmeasure, unique strictly positive $BV$ eigenfunction, exponential spectral
   gap on `BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`, and spectral radius formula.
3. Coboundary normalization `Dynamics.normalizedPotential`, invariant equilibrium measure,
   branch discrepancy and dual $BV$ Pinsker inequality, dual $BV$ resolvent bound via
   Banach-algebra conjugation, variational principle, unique equilibrium state, and
   quantitative EKP bounds (`Dynamics.IsPiecewiseMonotoneWith.variationalPrinciple_and_ekp_bv`).
4. Positive witness on `Dynamics.betaMap 2` with zero potential.

## Main declarations

* `Dynamics.extendIco`, `Dynamics.bvL1Norm`, `Dynamics.bvL1Norm_nonneg`,
  `Dynamics.bvL1Norm_le_norm`, `Dynamics.norm_le_two_mul_bvL1Norm`.
* `Dynamics.intervalMeasureFreeEnergy`, `Dynamics.intervalVariationalPressure`,
  `Dynamics.intervalMeasureFreeEnergy_add_const_add_coboundary`,
  `Dynamics.intervalVariationalPressure_add_const_add_coboundary`,
  `Dynamics.intervalMeasureFreeEnergy_eq_pressure_add_coboundary_iff`.
* `Dynamics.IsPiecewiseMonotoneWith.exists_ruellePerronFrobenius_bv`.
* `Dynamics.normalizedPotential`,
  `Dynamics.IsPiecewiseMonotoneWith.measurePreserving_withDensity_of_eigenpair`,
  `Dynamics.IsPiecewiseMonotoneWith.dual_bv_pinsker_and_branch_discrepancy`,
  `Dynamics.IsPiecewiseMonotoneWith.dual_bv_resolvent_bound`,
  `Dynamics.IsPiecewiseMonotoneWith.variationalPrinciple_and_ekp_bv`.
* `Dynamics.intervalVariationalPressure_betaMap_two_zero_and_unique_equilibrium`.
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics PaperLib.Analysis.BoundedVariation

private abbrev Ico01 := Set.Ico (0 : ℝ) 1

private abbrev BV01 := BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ

/-! ### Section 1: Zero Extension, BV+$L^1$ Norm, Free Energy, and Coboundary Invariance -/

section FreeEnergyAndCoboundary

open Filter Function MeasureTheory Set
open scoped ENNReal

/-- Zero extension of a function `f : Set.Ico (0 : ℝ) 1 → ℝ` to `ℝ`. -/
noncomputable def extendIco (f : Set.Ico (0 : ℝ) 1 → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ico (0 : ℝ) 1 then f ⟨x, hx⟩ else 0

lemma extendIco_def (f : Set.Ico (0 : ℝ) 1 → ℝ) (x : ℝ) :
    extendIco f x = if hx : x ∈ Set.Ico (0 : ℝ) 1 then f ⟨x, hx⟩ else 0 := rfl

@[simp, grind =] lemma extendIco_of_mem (f : Set.Ico (0 : ℝ) 1 → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) : extendIco f x = f ⟨x, hx⟩ := by
  simp [extendIco_def, hx]

@[simp, grind =] lemma extendIco_of_notMem (f : Set.Ico (0 : ℝ) 1 → ℝ) {x : ℝ}
    (hx : x ∉ Set.Ico (0 : ℝ) 1) : extendIco f x = 0 := by
  simp [extendIco_def, hx]

@[grind =] lemma extendIco_coe (f : Set.Ico (0 : ℝ) 1 → ℝ) (x : Set.Ico (0 : ℝ) 1) :
    extendIco f x.val = f x := by simp [x.property]

/-- Borel measurability of `Dynamics.extendIco f` for measurable `f : Set.Ico (0 : ℝ) 1 → ℝ`. -/
theorem measurable_extendIco {f : Set.Ico (0 : ℝ) 1 → ℝ} (hf : Measurable f) :
    Measurable (extendIco f) := fun s hs ↦ by
  have himg : MeasurableSet (Subtype.val '' (f ⁻¹' s)) :=
    (MeasurableEmbedding.subtypeVal (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
      ).measurableSet_image.mpr (hs.preimage hf)
  by_cases h0 : (0 : ℝ) ∈ s
  · rw [show extendIco f ⁻¹' s = (Subtype.val '' (f ⁻¹' s)) ∪ (Set.Ico (0 : ℝ) 1)ᶜ by
      ext x; simp only [mem_preimage, mem_union, mem_image, mem_compl_iff]
      by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
      · rw [extendIco_of_mem f hx]
        exact ⟨fun h ↦ Or.inl ⟨⟨x, hx⟩, h, rfl⟩,
          fun h ↦ h.elim (fun ⟨⟨_, _⟩, hfy, hyx⟩ ↦ by subst hyx; exact hfy) (absurd hx)⟩
      · rw [extendIco_of_notMem f hx]; exact ⟨fun _ ↦ Or.inr hx, fun _ ↦ h0⟩]
    exact himg.union measurableSet_Ico.compl
  · rw [show extendIco f ⁻¹' s = Subtype.val '' (f ⁻¹' s) by
      ext x; simp only [mem_preimage, mem_image]
      by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
      · rw [extendIco_of_mem f hx]
        exact ⟨fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨⟨_, _⟩, hfy, hyx⟩ ↦ by subst hyx; exact hfy⟩
      · rw [extendIco_of_notMem f hx]
        exact ⟨fun h ↦ absurd h h0, fun ⟨⟨_, hy⟩, _, hyx⟩ ↦ absurd (hyx ▸ hy) hx⟩]
    exact himg

/-- Lebesgue measure restricted to `Set.Ico (0 : ℝ) 1` via `Dynamics.restrictIcoMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_restrictIcoMeasure_volume :
    IsProbabilityMeasure (restrictIcoMeasure (volume : Measure ℝ)) := ⟨by
  rw [restrictIcoMeasure_apply _ MeasurableSet.univ, Subtype.coe_image_univ, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one]⟩

/-- The BV+$L^1$ norm `f.variation + ∫ |f| d(restrictIcoMeasure volume)` on
`BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`. -/
noncomputable def bvL1Norm (f : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) : ℝ :=
  f.variation + ∫ x : Set.Ico (0 : ℝ) 1, |f x| ∂(restrictIcoMeasure (volume : Measure ℝ))

lemma bvL1Norm_def (f : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    bvL1Norm f =
      f.variation + ∫ x : Set.Ico (0 : ℝ) 1, |f x| ∂(restrictIcoMeasure (volume : Measure ℝ)) := rfl

/-- Nonnegativity of `Dynamics.bvL1Norm`. -/
theorem bvL1Norm_nonneg (f : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) : 0 ≤ bvL1Norm f :=
  add_nonneg f.variation_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Upper bound `Dynamics.bvL1Norm f ≤ ‖f‖` on `BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`. -/
theorem bvL1Norm_le_norm (f : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) : bvL1Norm f ≤ ‖f‖ := by
  have _ := isProbabilityMeasure_restrictIcoMeasure_volume
  rw [bvL1Norm_def, f.norm_def, add_comm f.supNorm]
  refine add_le_add le_rfl ?_
  calc ∫ x, |f x| ∂(restrictIcoMeasure (volume : Measure ℝ))
      ≤ ∫ _, f.supNorm ∂(restrictIcoMeasure (volume : Measure ℝ)) :=
        integral_mono (integrable_boundedVariationFun f).norm (integrable_const _) fun x ↦ by
          simpa only [Real.norm_eq_abs] using f.norm_apply_le_supNorm x
    _ = f.supNorm := by rw [integral_const, probReal_univ, one_smul]

/-- Equivalence bound `‖f‖ ≤ 2 * Dynamics.bvL1Norm f` on
`BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`. -/
theorem norm_le_two_mul_bvL1Norm (f : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    ‖f‖ ≤ 2 * bvL1Norm f := by
  have _ := isProbabilityMeasure_restrictIcoMeasure_volume
  have h1 := norm_le_two_mul_variation_add_integral_abs
    (ν := restrictIcoMeasure (volume : Measure ℝ)) f
  have h2 : 0 ≤ ∫ x, |f x| ∂(restrictIcoMeasure (volume : Measure ℝ)) :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [bvL1Norm_def]; linarith

/-- Measure-theoretic free energy `(kolmogorovSinaiEntropy (restrictIcoMap T) μ).toReal + ∫ φ dμ`
of a Borel measure `μ` on `[0, 1)` for `(T, φ)`. -/
noncomputable def intervalMeasureFreeEnergy (T φ : ℝ → ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) : ℝ :=
  (MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap T) μ).toReal + ∫ x, φ x.val ∂μ

lemma intervalMeasureFreeEnergy_def (T φ : ℝ → ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    intervalMeasureFreeEnergy T φ μ =
      (MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap T) μ).toReal + ∫ x, φ x.val ∂μ := rfl

/-- Variational topological pressure `sup_μ (h_μ(T) + ∫ φ dμ)` over `restrictIcoMap T`-invariant
Borel probability measures on `[0, 1)`. -/
noncomputable def intervalVariationalPressure (T φ : ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ : Measure (Set.Ico (0 : ℝ) 1), IsProbabilityMeasure μ ∧
    MeasurePreserving (restrictIcoMap T) μ μ ∧ r = intervalMeasureFreeEnergy T φ μ}

lemma intervalVariationalPressure_def (T φ : ℝ → ℝ) :
    intervalVariationalPressure T φ =
      sSup {r : ℝ | ∃ μ : Measure (Set.Ico (0 : ℝ) 1), IsProbabilityMeasure μ ∧
        MeasurePreserving (restrictIcoMap T) μ μ ∧ r = intervalMeasureFreeEnergy T φ μ} := rfl

private lemma integrable_of_measurable_bdd {f : ℝ → ℝ} (hf : Measurable (fun x : Ico01 ↦ f x.val))
    (hbdd : ∃ M, ∀ x ∈ Ico (0 : ℝ) 1, |f x| ≤ M) (μ : Measure Ico01) [IsProbabilityMeasure μ] :
    Integrable (fun x : Ico01 ↦ f x.val) μ :=
  let ⟨M, hM⟩ := hbdd
  Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x.val x.property)

private lemma integral_comp_restrictIcoMap_eq {T u : ℝ → ℝ}
    (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1)) {μ : Measure Ico01}
    (hμ : MeasurePreserving (restrictIcoMap T) μ μ)
    (hu : Integrable (fun x : Ico01 ↦ u x.val) μ) :
    Integrable (fun x : Ico01 ↦ u (T x.val)) μ ∧ ∫ x, u (T x.val) ∂μ = ∫ x, u x.val ∂μ := by
  have hfun : (fun x : Ico01 ↦ u (T x.val)) = fun x ↦ u (restrictIcoMap T x).val :=
    funext fun x ↦ by rw [coe_restrictIcoMap_of_mapsTo hT x]
  rw [hfun]
  have hu' : Integrable (fun y : Ico01 ↦ u y.val) (Measure.map (restrictIcoMap T) μ) := by
    rwa [hμ.map_eq]
  refine ⟨(integrable_map_measure hu'.aestronglyMeasurable hμ.measurable.aemeasurable).mp hu', ?_⟩
  rw [← integral_map hμ.measurable.aemeasurable hu'.aestronglyMeasurable, hμ.map_eq]

/-- Adding a constant `c` and a `μ`-integrable coboundary `u ∘ T - u` shifts
`Dynamics.intervalMeasureFreeEnergy T φ μ` by `+ c` for every `T`-invariant probability
measure `μ`. -/
theorem intervalMeasureFreeEnergy_add_const_add_coboundary {T φ u : ℝ → ℝ}
    (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1)) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving (restrictIcoMap T) μ μ)
    (hφ : Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦ φ x.val) μ)
    (hu : Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦ u x.val) μ) (c : ℝ) :
    intervalMeasureFreeEnergy T (fun x ↦ φ x + c + (u (T x) - u x)) μ =
      intervalMeasureFreeEnergy T φ μ + c := by
  obtain ⟨huT_int, huT_eq⟩ := integral_comp_restrictIcoMap_eq hT hμ hu
  have h1 := integral_add (f := fun x : Ico01 ↦ φ x.val + c) (g :=
      fun x : Ico01 ↦ u (T x.val) - u x.val)
    (hφ.add (integrable_const c)) (huT_int.sub hu)
  have h2 := integral_add (f := fun x : Ico01 ↦ φ x.val) (g := fun _ : Ico01 ↦ c)
    hφ (integrable_const c)
  have h3 := integral_sub (f := fun x : Ico01 ↦ u (T x.val)) (g :=
      fun x : Ico01 ↦ u x.val) huT_int hu
  rw [intervalMeasureFreeEnergy_def, intervalMeasureFreeEnergy_def, h1, h2, h3, integral_const,
    probReal_univ, one_smul, huT_eq, sub_self, add_zero, add_assoc]

/-- Specialization of coboundary invariance for `u : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`. -/
theorem intervalMeasureFreeEnergy_add_const_add_coboundary_bv {T φ : ℝ → ℝ}
    (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1)) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving (restrictIcoMap T) μ μ)
    (hφ : Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦ φ x.val) μ)
    (u : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (c : ℝ) :
    intervalMeasureFreeEnergy T (fun x ↦ φ x + c + (extendIco u (T x) - extendIco u x)) μ =
      intervalMeasureFreeEnergy T φ μ + c :=
  intervalMeasureFreeEnergy_add_const_add_coboundary hT hμ hφ
    ((integrable_boundedVariationFun u).congr
      (Eventually.of_forall fun x ↦ (extendIco_coe u x).symm)) c

/-- Adding a constant `c` and a bounded measurable coboundary `u ∘ T - u` shifts
`Dynamics.intervalVariationalPressure T φ` by `+ c` whenever the set of invariant free energies is
nonempty and bounded above. -/
theorem intervalVariationalPressure_add_const_add_coboundary {T φ u : ℝ → ℝ}
    (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1))
    (hφ_meas : Measurable (fun x : Set.Ico (0 : ℝ) 1 ↦ φ x.val))
    (hφ_bdd : ∃ M, ∀ x ∈ Ico (0 : ℝ) 1, |φ x| ≤ M)
    (hu_meas : Measurable (fun x : Set.Ico (0 : ℝ) 1 ↦ u x.val))
    (hu_bdd : ∃ M, ∀ x ∈ Ico (0 : ℝ) 1, |u x| ≤ M)
    (hne : ∃ μ : Measure (Set.Ico (0 : ℝ) 1),
      IsProbabilityMeasure μ ∧ MeasurePreserving (restrictIcoMap T) μ μ)
    (hbdd : BddAbove {r : ℝ | ∃ μ : Measure (Set.Ico (0 : ℝ) 1), IsProbabilityMeasure μ ∧
      MeasurePreserving (restrictIcoMap T) μ μ ∧ r = intervalMeasureFreeEnergy T φ μ})
    (c : ℝ) :
    intervalVariationalPressure T (fun x ↦ φ x + c + (u (T x) - u x)) =
      intervalVariationalPressure T φ + c := by
  let S := {r : ℝ | ∃ μ : Measure Ico01, IsProbabilityMeasure μ ∧
    MeasurePreserving (restrictIcoMap T) μ μ ∧ r = intervalMeasureFreeEnergy T φ μ}
  let S' := {r : ℝ | ∃ μ : Measure Ico01, IsProbabilityMeasure μ ∧
    MeasurePreserving (restrictIcoMap T) μ μ ∧
    r = intervalMeasureFreeEnergy T (fun x ↦ φ x + c + (u (T x) - u x)) μ}
  have hS_ne : S.Nonempty := let ⟨μ, h1, h2⟩ := hne; ⟨_, μ, h1, h2, rfl⟩
  have hshift : ∀ (μ : Measure Ico01) [IsProbabilityMeasure μ],
      MeasurePreserving (restrictIcoMap T) μ μ →
      intervalMeasureFreeEnergy T (fun x ↦ φ x + c + (u (T x) - u x)) μ =
        intervalMeasureFreeEnergy T φ μ + c := fun μ _ hmp ↦
    intervalMeasureFreeEnergy_add_const_add_coboundary hT hmp
      (integrable_of_measurable_bdd hφ_meas hφ_bdd μ)
      (integrable_of_measurable_bdd hu_meas hu_bdd μ) c
  have hS'_eq : S' = (fun r ↦ r + c) '' S := by
    ext r; simp only [S', S, mem_image, mem_ofPred_eq]; constructor
    · rintro ⟨μ, hprob, hmp, rfl⟩; exact ⟨_, ⟨μ, hprob, hmp, rfl⟩, (hshift μ hmp).symm⟩
    · rintro ⟨_, ⟨μ, hprob, hmp, rfl⟩, rfl⟩; exact ⟨μ, hprob, hmp, (hshift μ hmp).symm⟩
  rw [intervalVariationalPressure_def, intervalVariationalPressure_def]
  change sSup S' = sSup S + c; rw [hS'_eq]
  obtain ⟨U, hU⟩ := hbdd
  refine le_antisymm ?_ ?_
  · refine csSup_le (hS_ne.image _) ?_; rintro _ ⟨r, hr, rfl⟩; dsimp only; gcongr
    exact le_csSup ⟨U, hU⟩ hr
  · rw [← le_sub_iff_add_le]; refine csSup_le hS_ne fun r hr ↦ le_sub_iff_add_le.mpr ?_
    refine le_csSup ⟨U + c, ?_⟩ ⟨r, hr, rfl⟩; rintro _ ⟨s, hs, rfl⟩; dsimp only; gcongr
    exact hU hs

/-- Adding a constant and a bounded measurable coboundary preserves equilibrium states. -/
theorem intervalMeasureFreeEnergy_eq_pressure_add_coboundary_iff {T φ u : ℝ → ℝ}
    (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1))
    (hφ_meas : Measurable (fun x : Set.Ico (0 : ℝ) 1 ↦ φ x.val))
    (hφ_bdd : ∃ M, ∀ x ∈ Ico (0 : ℝ) 1, |φ x| ≤ M)
    (hu_meas : Measurable (fun x : Set.Ico (0 : ℝ) 1 ↦ u x.val))
    (hu_bdd : ∃ M, ∀ x ∈ Ico (0 : ℝ) 1, |u x| ≤ M)
    (hbdd : BddAbove {r : ℝ | ∃ μ : Measure (Set.Ico (0 : ℝ) 1), IsProbabilityMeasure μ ∧
      MeasurePreserving (restrictIcoMap T) μ μ ∧ r = intervalMeasureFreeEnergy T φ μ})
    {μ : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (restrictIcoMap T) μ μ) (c : ℝ) :
    intervalMeasureFreeEnergy T (fun x ↦ φ x + c + (u (T x) - u x)) μ =
        intervalVariationalPressure T (fun x ↦ φ x + c + (u (T x) - u x)) ↔
      intervalMeasureFreeEnergy T φ μ = intervalVariationalPressure T φ := by
  rw [intervalMeasureFreeEnergy_add_const_add_coboundary hT hμ
      (integrable_of_measurable_bdd hφ_meas hφ_bdd μ)
      (integrable_of_measurable_bdd hu_meas hu_bdd μ) c,
    intervalVariationalPressure_add_const_add_coboundary hT hφ_meas hφ_bdd hu_meas hu_bdd
      ⟨μ, inferInstance, hμ⟩ hbdd c, add_left_inj]

end FreeEnergyAndCoboundary

/-! ### Section 2: Ruelle–Perron–Frobenius Spectral Gap Theorem on $BV([0, 1))$ -/

section RuellePerronFrobeniusSpectralGap

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

private lemma iterate_intervalTransferOp_congr_pot {T φ₁ φ₂ : ℝ → ℝ}
    (hφ : EqOn φ₁ φ₂ (Ico (0 : ℝ) 1)) :
    ∀ n w x, (intervalTransferOp T φ₁)^[n] w x = (intervalTransferOp T φ₂)^[n] w x
  | 0, _, _ => rfl
  | k + 1, w, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact intervalTransferOp_congr_Ico hφ
      (fun y _ ↦ iterate_intervalTransferOp_congr_pot hφ k w y) x

private lemma growth_rates_eq_of_eqOn {T φ₁ φ₂ : ℝ → ℝ}
    (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1)) (hφ : EqOn φ₁ φ₂ (Ico (0 : ℝ) 1)) :
    potentialTopRate T φ₁ = potentialTopRate T φ₂ ∧
      transferVolRate T φ₁ = transferVolRate T φ₂ := by
  have htop : ∀ n, potentialTopGrowth T φ₁ n = potentialTopGrowth T φ₂ n := fun n ↦ by
    rw [potentialTopGrowth_def, potentialTopGrowth_def]; congr 1; ext y; simp only [mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy ▸ by
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ (hφ (hT.iterate k hx)).symm⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy ▸ by
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ hφ (hT.iterate k hx)⟩⟩
  have hvol : ∀ n, transferVolGrowth T φ₁ n = transferVolGrowth T φ₂ n := fun n ↦ by
    rw [transferVolGrowth_def, transferVolGrowth_def]
    exact setIntegral_congr_fun measurableSet_Ico fun x _ ↦
      iterate_intervalTransferOp_congr_pot hφ n 1 x
  exact ⟨by simp only [potentialTopRate_def, htop], by simp only [transferVolRate_def, hvol]⟩

private lemma integral_smul_intervalTransferCLM {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} (hφ_bv : BoundedVariationOn φ (Ico (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure Ico01}
    (hν_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Ico01, intervalTransferOp T φ w x.val ∂ν = lam * ∫ x : Ico01, w x.val ∂ν) (w : BV01) :
    ∫ x, (lam⁻¹ • intervalTransferCLM hd hφ_bv) w x ∂ν = ∫ x, w x ∂ν := by
  have h1 := hν_conf (extendIco w) (measurable_extendIco (measurable_boundedVariationFun w))
    ⟨w.supNorm, fun x hx ↦ by
      rw [extendIco_of_mem _ hx]; simpa [Real.norm_eq_abs] using w.norm_apply_le_supNorm ⟨x, hx⟩⟩
  rw [integral_congr_ae (Eventually.of_forall fun x ↦ extendIco_coe w x)] at h1
  calc ∫ x, (lam⁻¹ • intervalTransferCLM hd hφ_bv) w x ∂ν
      = lam⁻¹ * ∫ x, intervalTransferOp T φ (extendIco w) x.val ∂ν := integral_const_mul _ _
    _ = lam⁻¹ * (lam * ∫ x, w x ∂ν) := by rw [h1]
    _ = ∫ x, w x ∂ν := inv_mul_cancel_left₀ hlam.ne' _

private lemma spectral_radius_from_positive_eigenfunction {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} (hφ_bv : BoundedVariationOn φ (Ico (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 < lam) {h : BV01} (hLh : (lam⁻¹ • intervalTransferCLM hd hφ_bv) h = h)
    {a : ℝ} (ha : 0 < a) (ha_le : ∀ x, a ≤ h x) :
    Tendsto (fun n : ℕ ↦ (sSup (Set.range fun x : Ico01 ↦
      (intervalTransferOp T φ)^[n] (fun _ ↦ 1) x.val)) ^ ((n : ℝ)⁻¹)) atTop (𝓝 lam) := by
  set M := h.supNorm
  have hh_le_M : ∀ x : Ico01, h x ≤ M := fun x ↦
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h.norm_apply_le_supNorm x)
  have hM_pos : 0 < M := ha.trans_le ((ha_le ⟨0, le_rfl, zero_lt_one⟩).trans (hh_le_M _))
  have hfix : ∀ n, ((lam⁻¹ • intervalTransferCLM hd hφ_bv) ^ n) h = h := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]; change ((lam⁻¹ • intervalTransferCLM hd hφ_bv) ^ k)
        ((lam⁻¹ • intervalTransferCLM hd hφ_bv) h) = h; rw [hLh, ih]
  have hLhn : ∀ (n : ℕ) (x : Ico01),
      (intervalTransferOp T φ)^[n] (extendIco h) x.val = lam ^ n * h x := fun n x ↦ by
    have h1 := congrArg (fun f : BV01 ↦ f x) (hfix n)
    rw [pow_smul_intervalTransferCLM_apply] at h1
    change lam⁻¹ ^ n * (intervalTransferOp T φ)^[n] (extendIco h) x.val = h x at h1
    calc (intervalTransferOp T φ)^[n] (extendIco h) x.val
        = lam ^ n * (lam⁻¹ ^ n * (intervalTransferOp T φ)^[n] (extendIco h) x.val) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, one_mul]
      _ = lam ^ n * h x := by rw [h1]
  have hmono_it : ∀ (n : ℕ) (w₁ w₂ : ℝ → ℝ), (∀ y ∈ Ico (0 : ℝ) 1, w₁ y ≤ w₂ y) →
      ∀ x ∈ Ico (0 : ℝ) 1, (intervalTransferOp T φ)^[n] w₁ x ≤ (intervalTransferOp T φ)^[n] w₂ x :=
    fun n w₁ w₂ hle x hx ↦ by
      rw [hd.iterate_intervalTransferOp φ w₁ n hx, hd.iterate_intervalTransferOp φ w₂ n hx,
        finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico n x),
        finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico n x)]
      exact Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
        (hle y ((hd.finite_preimage_iterate_Ico n x).mem_toFinset.mp hy).1) (Real.exp_nonneg _)
  have hsmul_it : ∀ (n : ℕ) (c : ℝ) (w : ℝ → ℝ) (x : ℝ),
      (intervalTransferOp T φ)^[n] (c • w) x = c * (intervalTransferOp T φ)^[n] w x := fun n ↦ by
    induction n with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro c w x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        show (intervalTransferOp T φ)^[k] (c • w) = c • (intervalTransferOp T φ)^[k] w from
          funext (ih c w), intervalTransferOp_smul]
  have hbounds : ∀ (n : ℕ) (x : Ico01),
      (a / M) * lam ^ n ≤ (intervalTransferOp T φ)^[n] (fun _ ↦ 1) x.val ∧
      (intervalTransferOp T φ)^[n] (fun _ ↦ 1) x.val ≤ (M / a) * lam ^ n := fun n x ↦ by
    have hlo2 := hmono_it n (M⁻¹ • extendIco h) (fun _ ↦ 1) (fun y hy ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, extendIco_of_mem _ hy]
      exact (mul_le_mul_of_nonneg_left (hh_le_M ⟨y, hy⟩) (inv_nonneg.mpr hM_pos.le)).trans_eq
        (inv_mul_cancel₀ hM_pos.ne')) x.val x.property
    have hhi2 := hmono_it n (fun _ ↦ 1) (a⁻¹ • extendIco h) (fun y hy ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, extendIco_of_mem _ hy]
      exact (inv_mul_cancel₀ ha.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (ha_le ⟨y, hy⟩) (inv_nonneg.mpr ha.le))) x.val x.property
    rw [hsmul_it, hLhn n x] at hlo2 hhi2
    exact ⟨(show (a / M) * lam ^ n = M⁻¹ * (lam ^ n * a) by ring).trans_le
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha_le x) (pow_nonneg hlam.le n))
          (inv_nonneg.mpr hM_pos.le)).trans hlo2),
      hhi2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh_le_M x)
          (pow_nonneg hlam.le n)) (inv_nonneg.mpr ha.le)).trans_eq (by ring))⟩
  have hcr : ∀ {c : ℝ}, 0 < c → Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹) * lam) atTop (𝓝 lam) :=
    fun {c} hc ↦ by
      simpa only [Real.rpow_zero, Function.comp_def, one_mul] using
        ((Real.continuousAt_const_rpow hc.ne').tendsto.comp
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_const lam
  have hrpow_lam : ∀ {n : ℕ}, 1 ≤ n → (lam ^ n) ^ ((n : ℝ)⁻¹) = lam := fun {n} hn ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hcr (div_pos ha hM_pos))
    (hcr (div_pos hM_pos ha)) ?_ ?_ <;>
  · filter_upwards [eventually_ge_atTop 1] with n hn
    set R := Set.range fun x : Ico01 ↦ (intervalTransferOp T φ)^[n] (fun _ ↦ 1) x.val
    have hbdd : BddAbove R := ⟨(M / a) * lam ^ n, by rintro _ ⟨x, rfl⟩; exact (hbounds n x).2⟩
    have hge : (a / M) * lam ^ n ≤ sSup R :=
      (hbounds n ⟨0, le_rfl, zero_lt_one⟩).1.trans (le_csSup hbdd ⟨⟨0, le_rfl, zero_lt_one⟩, rfl⟩)
    first
    | exact (by rw [Real.mul_rpow (div_pos ha hM_pos).le (pow_nonneg hlam.le n), hrpow_lam hn] :
        (a / M) ^ ((n : ℝ)⁻¹) * lam = ((a / M) * lam ^ n) ^ ((n : ℝ)⁻¹)).trans_le
        (Real.rpow_le_rpow (by positivity) hge (by positivity))
    | exact (Real.rpow_le_rpow ((by positivity : (0 : ℝ) ≤ (a / M) * lam ^ n).trans hge)
        (csSup_le ⟨_, ⟨⟨0, le_rfl, zero_lt_one⟩, rfl⟩⟩
          (by rintro _ ⟨x, rfl⟩; exact (hbounds n x).2))
        (by positivity)).trans_eq
        (by rw [Real.mul_rpow (div_pos hM_pos ha).le (pow_nonneg hlam.le n), hrpow_lam hn])

/-- **Ruelle–Perron–Frobenius Spectral Gap Theorem on $BV([0, 1))$**: for a topologically exact
piecewise strictly monotone interval map `T` and a continuous bounded-variation potential `φ` on
`[0, 1)` satisfying the pressure gap `potentialTopRate T φ < transferVolRate T φ`, let
`lam := transferVolRate T φ`. Then `0 < lam`, and there exist a non-atomic conformal Borel
probability measure `ν` with full open-interval support and a unique strictly positive `BV`
eigenfunction `h` (`∫ h dν = 1`) such that `lam⁻¹ • intervalTransferCLM hd hφ_bv` has an
exponential spectral gap on `BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ` and the spectral radius
formula holds. -/
theorem IsPiecewiseMonotoneWith.exists_ruellePerronFrobenius_bv {T : ℝ → ℝ} {N : ℕ}
    {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Set.Ico (0 : ℝ) 1)) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ico (0 : ℝ) 1))
    (hφ_bv : BoundedVariationOn φ (Set.Ico (0 : ℝ) 1))
    (hgap : potentialTopRate T φ < transferVolRate T φ) :
    let lam := transferVolRate T φ
    0 < lam ∧
    ∃ (ν : Measure (Set.Ico (0 : ℝ) 1)) (h : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ),
      IsProbabilityMeasure ν ∧ (∀ y : Set.Ico (0 : ℝ) 1, ν {y} = 0) ∧
      (∀ a c : ℝ, 0 ≤ a → a < c → c ≤ 1 → 0 < ν (Subtype.val ⁻¹' Set.Ioo a c)) ∧
      (∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Set.Ico (0 : ℝ) 1, |w x| ≤ C) →
        ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
          lam * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν) ∧
      intervalTransferCLM hd hφ_bv h = lam • h ∧
      (∀ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ (extendIco h) x.val = lam * h x) ∧
      (∫ x, h x ∂ν = 1) ∧ (∃ a > 0, ∀ x, a ≤ h x) ∧
      (∀ h' : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
        intervalTransferCLM hd hφ_bv h' = lam • h' → ∫ x, h' x ∂ν = 1 → h' = h) ∧
      (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (n : ℕ),
          ‖((lam⁻¹ • intervalTransferCLM hd hφ_bv) ^ n) w - (∫ y, w y ∂ν) • h‖ ≤
            C * ρ ^ n * ‖w‖) ∧
      Tendsto (fun n : ℕ ↦ (sSup (Set.range fun x : Set.Ico (0 : ℝ) 1 ↦
        (intervalTransferOp T φ)^[n] (fun _ ↦ 1) x.val)) ^ ((n : ℝ)⁻¹)) atTop (𝓝 lam) := by
  intro lam
  obtain ⟨φ', hφ'_cont, hφ'_eq⟩ :=
    exists_continuousOn_Icc_of_continuousOn_Ico_boundedVariationOn hφ_cont hφ_bv
  obtain ⟨htop_eq, hvol_eq⟩ := growth_rates_eq_of_eqOn hd.mapsTo_Ico hφ'_eq
  have hgap' : potentialTopRate T φ' < transferVolRate T φ' := by rwa [htop_eq, hvol_eq]
  let φ₀ : ℝ → ℝ := fun x ↦ φ' (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hφ₀_cont : Continuous φ₀ :=
    hφ'_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun x ↦
      (Set.projIcc (0 : ℝ) 1 zero_le_one x).property
  have hφ₀_eq : EqOn φ₀ φ (Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only [φ₀]; rw [Set.projIcc_of_mem zero_le_one (Ico_subset_Icc_self hx)]; exact hφ'_eq hx
  obtain ⟨Mφ, hMφ⟩ := hφ_bv.bddAbove_image_norm
  have hlam_pos : 0 < lam := by
    rw [show lam = transferVolRate T φ₀ from (growth_rates_eq_of_eqOn hd.mapsTo_Ico hφ₀_eq).2.symm]
    refine hd.transferVolRate_pos_of_isTopologicallyExactOn hex hφ₀_cont.measurable
      (c := -Mφ) (M := Mφ) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [hφ₀_eq hx]
      exact neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using hMφ ⟨x, hx, rfl⟩)
    · rw [hφ₀_eq hx]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMφ ⟨x, hx, rfl⟩)
  obtain ⟨ν, hν_prob, hν_na, hν_conf', hν_open⟩ :=
    hd.exists_conformal_eigenmeasure hex hφ'_cont hgap'
  have hν_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Ico01, intervalTransferOp T φ w x.val ∂ν = lam * ∫ x : Ico01, w x.val ∂ν :=
    fun w hw hbdd ↦ by
      have h := hν_conf' w hw hbdd; rw [hvol_eq] at h
      exact (integral_congr_ae (Eventually.of_forall fun x : Ico01 ↦
        (intervalTransferOp_congr_Ico hφ'_eq (fun _ _ ↦ rfl) x.val).symm)).trans h
  set L := lam⁻¹ • intervalTransferCLM hd hφ_bv
  have hL_pos : ∀ w : BV01, (∀ x, 0 ≤ w x) → ∀ x : Ico01, 0 ≤ L w x := fun w hw x ↦
    mul_nonneg (inv_nonneg.mpr hlam_pos.le)
      (intervalTransferOp_nonneg (fun y hy ↦ by simp [hy, hw]) x.val)
  have hL_cons : ∀ w, ∫ x, L w x ∂ν = ∫ x, w x ∂ν :=
    integral_smul_intervalTransferCLM hd hφ_bv hlam_pos hν_conf
  have hLY := exists_lasotaYorke_intervalTransferCLM hd hφ_bv hν_open hlam_pos hgap
  have hcov : ∀ (K : ℕ), 1 ≤ K → ∀ (a c : Fin K → ℝ),
      (∀ j, 0 ≤ a j ∧ a j < c j ∧ c j ≤ 1) → ∀ m : ℕ, 1 ≤ m →
      ∃ N₁ ≥ 1, m ∣ N₁ ∧ ∃ c₀ > 0, ∀ (j : Fin K) (w : BV01), (∀ x, 0 ≤ w x) →
        (∀ y : Ico01, y.val ∈ Set.Ioo (a j) (c j) → (1 : ℝ) / 4 ≤ w y) →
        ∀ x, c₀ ≤ ((L ^ N₁) w) x := fun _ _ a c hac _ hm ↦
    exists_covering_lower_bound_intervalTransferCLM hd hex hφ_bv hlam_pos a c
      (fun j ↦ (hac j).1) (fun j ↦ (hac j).2.1) (fun j ↦ (hac j).2.2) hm
  obtain ⟨h, hLh, hνh, _, huniq, ⟨a, ha_pos, ha_le⟩, ⟨C, hC_pos, ρ, hρ_mem, hU_bound⟩⟩ :=
    existsUnique_bv_eigenfunction_and_spectral_gap hν_na L hL_pos hL_cons hLY hcov
  have hCLM_h : intervalTransferCLM hd hφ_bv h = lam • h := by
    simpa [L, smul_smul, mul_inv_cancel₀ hlam_pos.ne'] using congrArg (lam • ·) hLh
  have hpt_h : ∀ x : Ico01, intervalTransferOp T φ (extendIco h) x.val = lam * h x := fun x ↦ by
    have h1 := congrArg (fun f : BV01 ↦ f x) hCLM_h
    rwa [intervalTransferCLM_apply_eq_of_eqOn hd hφ_bv h (fun y ↦ extendIco_coe h y) x] at h1
  have huniq' : ∀ h' : BV01, intervalTransferCLM hd hφ_bv h' = lam • h' →
      ∫ x, h' x ∂ν = 1 → h' = h := fun h' h1 h2 ↦
    huniq h' (by
      change lam⁻¹ • intervalTransferCLM hd hφ_bv h' = h'
      rw [h1, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]) h2
  have hνL : (bvIntegralCLM ν).comp L = bvIntegralCLM ν := by ext w; exact hL_cons w
  set C' : ℝ := max C (1 + ‖h‖)
  have hgap_pt : ∀ (w : BV01) (n : ℕ), ‖((L ^ n) w) - (∫ y, w y ∂ν) • h‖ ≤ C' * ρ ^ n * ‖w‖ := by
    intro w n; rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, pow_zero, mul_one]; change ‖w - (∫ y, w y ∂ν) • h‖ ≤ C' * ‖w‖
      have hint_le : |∫ y, w y ∂ν| ≤ ‖w‖ := by
        simpa only [bvIntegralCLM_apply, Real.norm_eq_abs, one_mul] using
          ((bvIntegralCLM ν).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right (norm_bvIntegralCLM_le_one ν) (norm_nonneg w))
      calc ‖w - (∫ y, w y ∂ν) • h‖
          ≤ ‖w‖ + |∫ y, w y ∂ν| * ‖h‖ := by
            simpa only [norm_smul, Real.norm_eq_abs] using norm_sub_le w ((∫ y, w y ∂ν) • h)
        _ ≤ (1 + ‖h‖) * ‖w‖ := by nlinarith [norm_nonneg h]
        _ ≤ C' * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w)
    · rw [show (L ^ n) w - (∫ y, w y ∂ν) • h = ((spectralRemainder L h (bvIntegralCLM ν)) ^ n) w
        by rw [spectralRemainder_pow hLh hνh hνL hn]; rfl]
      exact ((spectralRemainder L h (bvIntegralCLM ν) ^ n).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right ((hU_bound n).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ_mem.1.le n)))
            (norm_nonneg w))
  exact ⟨hlam_pos, ν, h, hν_prob, hν_na, hν_open, hν_conf, hCLM_h, hpt_h, hνh,
    ⟨a, ha_pos, ha_le⟩, huniq', ⟨C', lt_of_lt_of_le hC_pos (le_max_left _ _), ρ, hρ_mem, hgap_pt⟩,
    spectral_radius_from_positive_eigenfunction hd hφ_bv hlam_pos hLh ha_pos ha_le⟩

end RuellePerronFrobeniusSpectralGap

/-! ### Section 3: Coboundary Normalization, Dual Pinsker/Resolvent, Variational Principle & EKP -/

section CoboundaryNormalizationAndEKP

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

/-- Coboundary-normalized potential `φ(x) - log lam + log h(x) - log h(T x)` on `[0, 1)`, extended
by `0` outside `[0, 1)`. -/
noncomputable def normalizedPotential (T φ : ℝ → ℝ) (lam : ℝ)
    (h : Set.Ico (0 : ℝ) 1 → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ico (0 : ℝ) 1 then
    φ x - Real.log lam + Real.log (h ⟨x, hx⟩) - Real.log (h (restrictIcoMap T ⟨x, hx⟩))
  else 0

lemma normalizedPotential_def (T φ : ℝ → ℝ) (lam : ℝ) (h : Set.Ico (0 : ℝ) 1 → ℝ) (x : ℝ) :
    normalizedPotential T φ lam h x =
      if hx : x ∈ Set.Ico (0 : ℝ) 1 then
        φ x - Real.log lam + Real.log (h ⟨x, hx⟩) - Real.log (h (restrictIcoMap T ⟨x, hx⟩))
      else 0 := rfl

@[simp, grind =] lemma normalizedPotential_of_mem (T φ : ℝ → ℝ) (lam : ℝ)
    (h : Set.Ico (0 : ℝ) 1 → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    normalizedPotential T φ lam h x =
      φ x - Real.log lam + Real.log (h ⟨x, hx⟩) - Real.log (h (restrictIcoMap T ⟨x, hx⟩)) := by
  simp [normalizedPotential_def, hx]

@[simp, grind =] lemma normalizedPotential_of_notMem (T φ : ℝ → ℝ) (lam : ℝ)
    (h : Set.Ico (0 : ℝ) 1 → ℝ) {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) :
    normalizedPotential T φ lam h x = 0 := by simp [normalizedPotential_def, hx]

private lemma integral_withDensity_bv {ν : Measure Ico01} {h : BV01} (hh_nn : ∀ x, 0 ≤ h x)
    (f : Ico01 → ℝ) :
    ∫ x, f x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (h x)) = ∫ x, h x * f x ∂ν := by
  change ∫ x, f x ∂(ν.withDensity (ENNReal.ofReal ∘ h)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (measurable_boundedVariationFun h))
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only [Function.comp_apply]; rw [ENNReal.toReal_ofReal (hh_nn x), smul_eq_mul])

private lemma measurable_bdd_extendIco_mul_indicator {h : BV01} (hh_nn : ∀ x, 0 ≤ h x)
    {S : Set Ico01} (hS : MeasurableSet S) :
    let w := extendIco (fun y ↦ h y * S.indicator (1 : Ico01 → ℝ) y)
    Measurable w ∧ ∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C := by
  refine ⟨measurable_extendIco
    ((measurable_boundedVariationFun h).mul (measurable_const.indicator hS)),
    h.supNorm, fun x hx ↦ ?_⟩
  rw [extendIco_of_mem _ hx, abs_mul, abs_of_nonneg (hh_nn ⟨x, hx⟩)]
  by_cases hm : ⟨x, hx⟩ ∈ S
  · simp only [indicator_of_mem hm, Pi.one_apply, abs_one, mul_one]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h.norm_apply_le_supNorm ⟨x, hx⟩)
  · simp [indicator_of_notMem hm, h.supNorm_nonneg]

private lemma exp_normalizedPotential_eq {T φ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {h : Ico01 → ℝ} (hh_pos : ∀ x, 0 < h x) (y : Ico01) :
    Real.exp (normalizedPotential T φ lam h y.val) =
      Real.exp (φ y.val) * lam⁻¹ * h y * (h (restrictIcoMap T y))⁻¹ := by
  rw [normalizedPotential_of_mem T φ lam h y.property, Real.exp_sub, Real.exp_add, Real.exp_sub,
    Real.exp_log hlam, Real.exp_log (hh_pos y), Real.exp_log (hh_pos (restrictIcoMap T y))]
  field_simp [hlam.ne', (hh_pos (restrictIcoMap T y)).ne']

private lemma intervalTransferOp_normalizedPotential_eq {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {h : Ico01 → ℝ} (hh_pos : ∀ x, 0 < h x) (w : ℝ → ℝ) (x : Ico01) :
    intervalTransferOp T (normalizedPotential T φ lam h) w x.val =
      (h x)⁻¹ * (lam⁻¹ * intervalTransferOp T φ
        (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then h ⟨y, hy⟩ * w y else 0) x.val) := by
  rw [intervalTransferOp_def, intervalTransferOp_def,
    finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_Ico x.val),
    finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_Ico x.val),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hyI, hyx⟩ := (hd.finite_preimage_Ico x.val).mem_toFinset.mp hy
  have hTy : restrictIcoMap T ⟨y, hyI⟩ = x :=
    Subtype.ext ((coe_restrictIcoMap_of_mapsTo hd.mapsTo_Ico ⟨y, hyI⟩).trans hyx)
  rw [exp_normalizedPotential_eq hlam hh_pos ⟨y, hyI⟩, hTy]; simp only [hyI, ↓reduceDIte]; ring

private lemma branchTransferOpOf_exp_normalizedPotential {T : ℝ → ℝ} {N : ℕ}
    {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b) (φ : ℝ → ℝ) (lam : ℝ)
    (h : Ico01 → ℝ) (f : Ico01 → ℝ) (x : Ico01) :
    branchTransferOpOf (refinedDomain T b) (refinedInv T b)
        (fun y ↦ Real.exp (normalizedPotential T φ lam h y.val)) f x =
      intervalTransferOp T (normalizedPotential T φ lam h) (extendIco f) x.val := by
  rw [branchTransferOpOf_def, hd.intervalTransferOp_eq_sum_refinedInv]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hx : x ∈ refinedDomain T b a
  · rw [branchWeightOf_of_mem hx, indicator_of_mem hx, extendIco_coe]
  · rw [branchWeightOf_of_notMem hx, indicator_of_notMem hx, zero_mul]

private lemma normalizedPotential_branch_setup {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Ico (0 : ℝ) 1)) (hφ_bv : BoundedVariationOn φ (Ico (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 < lam) {h : BV01} {a : ℝ} (ha : 0 < a) (ha_le : ∀ x, a ≤ h x)
    (hpt_h : ∀ x : Ico01, intervalTransferOp T φ (extendIco h) x.val = lam * h x)
    {μ : Measure Ico01} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (restrictIcoMap T) μ μ) :
    let gψ : Ico01 → ℝ := fun y ↦ Real.exp (normalizedPotential T φ lam h y.val)
    Measurable gψ ∧ (∀ y, 0 < gψ y) ∧ Integrable (fun y ↦ Real.log (gψ y)) μ ∧
      (∀ x : Ico01, ∑ i : Fin N ⊕ Fin N,
        branchWeightOf (refinedDomain T b) (refinedInv T b) gψ i x = 1) ∧
      (MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap T) μ).toReal +
        ∫ y, Real.log (gψ y) ∂μ = intervalMeasureFreeEnergy T φ μ - Real.log lam := by
  intro gψ
  have hh_pos : ∀ x, 0 < h x := fun x ↦ ha.trans_le (ha_le x)
  have hφ_sub_meas : Measurable (fun x : Ico01 ↦ φ x.val) :=
    (continuousOn_iff_continuous_domRestrict.mp hφ_cont).measurable
  obtain ⟨Mφ, hMφ⟩ := hφ_bv.bddAbove_image_norm
  have hφ_int : Integrable (fun x : Ico01 ↦ φ x.val) μ :=
    integrable_of_measurable_bdd hφ_sub_meas
      ⟨Mφ, fun x hx ↦ by simpa [Real.norm_eq_abs] using hMφ ⟨x, hx, rfl⟩⟩ μ
  have hlogh_meas : Measurable (fun x : Ico01 ↦ Real.log (h x)) :=
    Real.measurable_log.comp (measurable_boundedVariationFun h)
  let B : ℝ := max |Real.log a| |Real.log (max a h.supNorm)|
  have hlogh_int : Integrable (fun x : Ico01 ↦ Real.log (h x)) μ :=
    Integrable.of_bound hlogh_meas.aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      have hhi : h x ≤ max a h.supNorm := le_trans ((le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using h.norm_apply_le_supNorm x)) (le_max_right _ _)
      have h1 := Real.log_le_log ha (ha_le x); have h2 := Real.log_le_log (hh_pos x) hhi
      have hB1 : |Real.log a| ≤ B := le_max_left _ _
      have hB2 : |Real.log (max a h.supNorm)| ≤ B := le_max_right _ _
      exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log a)],
        by linarith [le_abs_self (Real.log (max a h.supNorm))]⟩)
  have hlog_gψ : (fun y : Ico01 ↦ Real.log (gψ y)) =
      fun y ↦ φ y.val - Real.log lam + Real.log (h y) - Real.log (h (restrictIcoMap T y)) :=
    funext fun y ↦ by dsimp only [gψ]; rw [Real.log_exp, normalizedPotential_of_mem T φ lam h
        y.property]
  have hψ_meas : Measurable (fun y : Ico01 ↦ normalizedPotential T φ lam h y.val) := by
    rw [show (fun y : Ico01 ↦ normalizedPotential T φ lam h y.val) =
        fun y ↦ φ y.val - Real.log lam + Real.log (h y) - Real.log (h (restrictIcoMap T y)) from
      funext fun y ↦ normalizedPotential_of_mem T φ lam h y.property]
    exact ((hφ_sub_meas.sub measurable_const).add hlogh_meas).sub
      (hlogh_meas.comp hd.measurable_restrictIcoMap)
  let logh : Ico01 → ℝ := fun x ↦ Real.log (h x)
  have hlogh_eq : (fun x : Ico01 ↦ extendIco logh (T x.val)) =
      fun y ↦ Real.log (h (restrictIcoMap T y)) := funext fun x ↦ by
    rw [← coe_restrictIcoMap_of_mapsTo hd.mapsTo_Ico x, extendIco_coe]
  have hloghT := integral_comp_restrictIcoMap_eq hd.mapsTo_Ico hμ (u := extendIco logh)
    (hlogh_int.congr (Eventually.of_forall fun x ↦ (extendIco_coe logh x).symm))
  have hloghT_int : Integrable (fun y : Ico01 ↦ Real.log (h (restrictIcoMap T y))) μ :=
    hlogh_eq ▸ hloghT.1
  have hloghT_eq : ∫ y : Ico01, Real.log (h (restrictIcoMap T y)) ∂μ =
      ∫ y : Ico01, Real.log (h y) ∂μ := by
    rw [← hlogh_eq, hloghT.2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ extendIco_coe logh x)
  have hlog_int : Integrable (fun y : Ico01 ↦ Real.log (gψ y)) μ := by
    rw [hlog_gψ]; exact ((hφ_int.sub (integrable_const _)).add hlogh_int).sub hloghT_int
  have hsum_w : ∀ x : Ico01,
      ∑ i : Fin N ⊕ Fin N, branchWeightOf (refinedDomain T b) (refinedInv T b) gψ i x = 1 :=
    fun x ↦ by
      rw [show (∑ i : Fin N ⊕ Fin N, branchWeightOf (refinedDomain T b) (refinedInv T b) gψ i x) =
          branchTransferOpOf (refinedDomain T b) (refinedInv T b) gψ (fun _ ↦ 1) x by
            simp [branchTransferOpOf_def],
        branchTransferOpOf_exp_normalizedPotential hd φ lam h (fun _ ↦ 1) x,
        intervalTransferOp_normalizedPotential_eq hd (φ := φ) hlam hh_pos
          (extendIco (fun _ ↦ (1 : ℝ))) x,
        show (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then
            h ⟨y, hy⟩ * extendIco (fun _ ↦ (1 : ℝ)) y else 0) = extendIco h from
          funext fun y ↦ by by_cases hy : y ∈ Ico (0 : ℝ) 1 <;> simp [hy], hpt_h x]
      field_simp [(hh_pos x).ne', hlam.ne']
  have hfree : (MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap T) μ).toReal +
      ∫ y : Ico01, Real.log (gψ y) ∂μ = intervalMeasureFreeEnergy T φ μ - Real.log lam := by
    rw [hlog_gψ]
    have hsub1 := integral_sub (f := fun y : Ico01 ↦ φ y.val - Real.log lam + Real.log (h y))
      (g := fun y : Ico01 ↦ Real.log (h (restrictIcoMap T y)))
      ((hφ_int.sub (integrable_const _)).add hlogh_int) hloghT_int
    have hadd := integral_add (f := fun y : Ico01 ↦ φ y.val - Real.log lam)
      (g := fun y : Ico01 ↦ Real.log (h y)) (hφ_int.sub (integrable_const _)) hlogh_int
    have hsub2 := integral_sub (f := fun y : Ico01 ↦ φ y.val) (g := fun _ : Ico01 ↦ Real.log lam)
      hφ_int (integrable_const _)
    rw [hsub1, hadd, hsub2, integral_const, probReal_univ, one_smul, hloghT_eq,
      intervalMeasureFreeEnergy_def]; ring
  exact ⟨Real.continuous_exp.measurable.comp hψ_meas, fun _ ↦ Real.exp_pos _, hlog_int, hsum_w,
    hfree⟩

/-- Given a conformal non-atomic eigenmeasure `ν` and strictly positive `BV` eigenfunction `h`
normalized by `∫ h dν = 1`, the measure `m_φ = ν.withDensity (ofReal ∘ h)` is a non-atomic
`restrictIcoMap T`-invariant probability measure, and the normalized potential satisfies
`intervalTransferOp T ψ 1 = 1` on `[0, 1)`. -/
theorem IsPiecewiseMonotoneWith.measurePreserving_withDensity_of_eigenpair
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    {φ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {ν : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure ν]
    (hν_na : ∀ y : Set.Ico (0 : ℝ) 1, ν {y} = 0)
    (hν_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Set.Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
        lam * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν)
    {h : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ} (hh_pos : ∀ x, 0 < h x)
    (hνh : ∫ x, h x ∂ν = 1)
    (hpt_h : ∀ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ (extendIco h) x.val = lam * h x) :
    let m := ν.withDensity (fun x ↦ ENNReal.ofReal (h x))
    IsProbabilityMeasure m ∧ (∀ y : Set.Ico (0 : ℝ) 1, m {y} = 0) ∧
      MeasurePreserving (restrictIcoMap T) m m ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1,
        intervalTransferOp T (normalizedPotential T φ lam h) (fun _ ↦ 1) x = 1) := by
  intro m
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ (hh_pos x).le
  have hm_prob : IsProbabilityMeasure m := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_boundedVariationFun h)
        (Eventually.of_forall hh_nn),
      hνh, ENNReal.ofReal_one]⟩
  have hm_na : ∀ y : Ico01, m {y} = 0 := fun y ↦ by
    rw [withDensity_apply _ (measurableSet_singleton y), Measure.restrict_eq_zero.mpr (hν_na y),
      lintegral_zero_measure]
  have hm_mp : MeasurePreserving (restrictIcoMap T) m m := by
    refine ⟨hd.measurable_restrictIcoMap, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hd.measurable_restrictIcoMap hA]
    have hpreA : MeasurableSet (restrictIcoMap T ⁻¹' A) := hA.preimage hd.measurable_restrictIcoMap
    let w : ℝ → ℝ := extendIco (fun y ↦ h y * (restrictIcoMap T ⁻¹' A).indicator (1 : Ico01 → ℝ) y)
    obtain ⟨hw_meas, hw_bdd⟩ := measurable_bdd_extendIco_mul_indicator hh_nn hpreA
    have hLw : ∀ x : Ico01, intervalTransferOp T φ w x.val = lam * (h x * A.indicator 1 x) :=
      fun x ↦ by
        rw [intervalTransferOp_def,
          finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_Ico x.val)]
        have hfactor : ∑ y ∈ (hd.finite_preimage_Ico x.val).toFinset, Real.exp (φ y) * w y =
            A.indicator 1 x * intervalTransferOp T φ (extendIco h) x.val := by
          rw [intervalTransferOp_def,
            finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_Ico x.val), Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          obtain ⟨hyI, hyx⟩ := (hd.finite_preimage_Ico x.val).mem_toFinset.mp hy
          have hTy : restrictIcoMap T ⟨y, hyI⟩ = x :=
            Subtype.ext ((coe_restrictIcoMap_of_mapsTo hd.mapsTo_Ico ⟨y, hyI⟩).trans hyx)
          by_cases hxA : x ∈ A <;> simp [w, hyI, hTy, hxA]
        rw [hfactor, hpt_h x]; ring
    have hconf := hν_conf w hw_meas hw_bdd
    have hL_int : ∫ x : Ico01, intervalTransferOp T φ w x.val ∂ν = lam * (m A).toReal := by
      rw [integral_congr_ae (Eventually.of_forall hLw), integral_const_mul, ← Measure.real,
        ← integral_indicator_one (μ := m) hA, integral_withDensity_bv hh_nn]
    have hR_int : ∫ x : Ico01, w x.val ∂ν = (m (restrictIcoMap T ⁻¹' A)).toReal := by
      rw [← Measure.real, ← integral_indicator_one (μ := m) hpreA, integral_withDensity_bv hh_nn]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [w]; rw [extendIco_coe])
    rw [hL_int, hR_int] at hconf
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top m _) (measure_ne_top m _)).mp
      (mul_left_cancel₀ hlam.ne' hconf.symm)
  refine ⟨hm_prob, hm_na, hm_mp, fun x hx ↦ ?_⟩
  have h1 := intervalTransferOp_normalizedPotential_eq hd (φ := φ) hlam hh_pos (fun _ ↦ 1) ⟨x, hx⟩
  rw [show (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then h ⟨y, hy⟩ * (1 : ℝ) else 0) = extendIco h from
    funext fun y ↦ by by_cases hy : y ∈ Ico (0 : ℝ) 1 <;> simp [hy], hpt_h ⟨x, hx⟩] at h1
  rw [h1]; field_simp [(hh_pos ⟨x, hx⟩).ne', hlam.ne']

/-- Free-energy upper bound, $L^1$ branch discrepancy bound, and dual $BV$ Pinsker inequality for
any invariant probability measure `μ` relative to a strictly positive `BV` eigenfunction `h` of
`intervalTransferOp T φ` with eigenvalue `lam > 0`. -/
theorem IsPiecewiseMonotoneWith.dual_bv_pinsker_and_branch_discrepancy
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Set.Ico (0 : ℝ) 1)) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ico (0 : ℝ) 1))
    (hφ_bv : BoundedVariationOn φ (Set.Ico (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 < lam) {h : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ}
    {a : ℝ} (ha : 0 < a) (ha_le : ∀ x, a ≤ h x)
    (hpt_h : ∀ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ (extendIco h) x.val = lam * h x)
    {μ : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (restrictIcoMap T) μ μ) :
    let ψ := normalizedPotential T φ lam h
    let gψ : Set.Ico (0 : ℝ) 1 → ℝ := fun y ↦ Real.exp (ψ y.val)
    intervalMeasureFreeEnergy T φ μ ≤ Real.log lam ∧
    ∫ x, ∑ i : Fin N ⊕ Fin N,
        |branchCondProbOf (restrictIcoMap T) (refinedAtom b) μ i x -
          branchWeightOf (refinedDomain T b) (refinedInv T b) gψ i x| ∂μ ≤
      Real.sqrt (2 * (Real.log lam - intervalMeasureFreeEnergy T φ μ)) ∧
    ∀ g : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
      |∫ x, (intervalTransferOp T ψ (extendIco g) x.val - g x) ∂μ| ≤
        ‖g‖ * Real.sqrt (2 * (Real.log lam - intervalMeasureFreeEnergy T φ μ)) := by
  intro ψ gψ
  obtain ⟨hgψ_meas, hgψ_pos, hlog_int, hsum_w, hfree_eq⟩ :=
    normalizedPotential_branch_setup hd hφ_cont hφ_bv hlam ha ha_le hpt_h hμ
  have hnonpos : intervalMeasureFreeEnergy T φ μ ≤ Real.log lam := by
    have := hd.kolmogorovSinaiEntropy_toReal_add_integral_log_nonpos hex hμ hgψ_meas hgψ_pos
      hlog_int (Eventually.of_forall hsum_w); linarith
  have hP := hd.isMeasurablePartition_refinedAtom
  have hbr := hd.hasMeasurableInverseBranches_refinedAtom
  have hdisc : ∫ x, ∑ i : Fin N ⊕ Fin N,
        |branchCondProbOf (restrictIcoMap T) (refinedAtom b) μ i x -
          branchWeightOf (refinedDomain T b) (refinedInv T b) gψ i x| ∂μ ≤
      Real.sqrt (2 * (Real.log lam - intervalMeasureFreeEnergy T φ μ)) := by
    let Δ (x : Ico01) : ℝ := ∑ i : Fin N ⊕ Fin N,
      |branchCondProbOf (restrictIcoMap T) (refinedAtom b) μ i x -
        branchWeightOf (refinedDomain T b) (refinedInv T b) gψ i x|
    have hΔ_m : Measurable Δ := Finset.measurable_sum Finset.univ fun i _ ↦
      continuous_abs.measurable.comp ((measurable_branchCondProbOf _ _ _ i).sub
        (measurable_branchWeightOf (hbr.measurableSet_domain i) (hbr.measurable_inv i) hgψ_meas))
    have hΔ_nn : ∀ x, 0 ≤ Δ x := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hΔ_le2 : ∀ᵐ x ∂μ, Δ x ≤ 2 := by
      filter_upwards [sum_branchCondProbOf_ae_eq_one hμ hP] with x hq1
      exact (Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (branchCondProbOf_nonneg _ _ _ i x),
          abs_of_nonneg (branchWeightOf_nonneg (fun y ↦ (hgψ_pos y).le) i x)])).trans_eq
        (by rw [Finset.sum_add_distrib, hq1, hsum_w x]; norm_num)
    have hΔ_int : Integrable Δ μ := Integrable.of_bound hΔ_m.aestronglyMeasurable 2
      (hΔ_le2.mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (hΔ_nn x)])
    have hΔ2_int : Integrable (fun x ↦ Δ x ^ 2) μ := Integrable.of_bound
      (hΔ_m.pow_const 2).aestronglyMeasurable 4 (hΔ_le2.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hΔ_nn x])
    have hvar : (∫ x : Ico01, Δ x ∂μ) ^ 2 ≤ ∫ x : Ico01, Δ x ^ 2 ∂μ := by
      set m := ∫ x : Ico01, Δ x ∂μ
      have hnn : 0 ≤ ∫ x : Ico01, (Δ x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      rw [show (fun x : Ico01 ↦ (Δ x - m) ^ 2) = fun x ↦ (Δ x ^ 2 - 2 * m * Δ x) + m ^ 2 from
        funext fun _ ↦ by ring] at hnn
      have h1 := integral_add (f := fun x : Ico01 ↦ Δ x ^ 2 - 2 * m * Δ x)
        (g := fun _ : Ico01 ↦ m ^ 2) (hΔ2_int.sub (hΔ_int.const_mul _)) (integrable_const _)
      have h2 := integral_sub (f := fun x : Ico01 ↦ Δ x ^ 2) (g := fun x : Ico01 ↦ 2 * m * Δ x)
        hΔ2_int (hΔ_int.const_mul _)
      rw [h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
      dsimp only [m] at hnn ⊢; nlinarith
    have hkl_eq := hd.kolmogorovSinaiEntropy_toReal_add_integral_log_eq_neg_integral hex hμ
      hgψ_meas hgψ_pos hlog_int
    have hac : ∀ᵐ x ∂μ, ∀ i : Fin N ⊕ Fin N,
        branchWeightOf (refinedDomain T b) (refinedInv T b) gψ i x = 0 →
        branchCondProbOf (restrictIcoMap T) (refinedAtom b) μ i x = 0 := by
      filter_upwards [ae_all_iff.mpr fun i ↦
        branchCondProbOf_ae_eq_zero_of_notMem_domain hμ hbr i] with x hdom i hp0
      exact hdom i fun hx ↦ (hgψ_pos _).ne' (by rwa [branchWeightOf_of_mem hx] at hp0)
    have hsq : (∫ x, Δ x ∂μ) ^ 2 ≤ 2 * (Real.log lam - intervalMeasureFreeEnergy T φ μ) := by
      rw [show Real.log lam - intervalMeasureFreeEnergy T φ μ =
        ∫ x, branchKLDivOf (restrictIcoMap T) (refinedAtom b) (refinedDomain T b)
          (refinedInv T b) μ gψ x ∂μ by linarith [hfree_eq, hkl_eq], ← integral_const_mul]
      exact hvar.trans (integral_mono_ae hΔ2_int
        ((integrable_branchKLDivOf hμ hP hbr hgψ_meas hgψ_pos hlog_int).const_mul 2) (by
          filter_upwards [sum_branchCondProbOf_ae_eq_one hμ hP, hac] with x hq1 hacx
          exact sq_sum_abs_sub_le_two_mul_sum_klTerm
            (fun i ↦ branchCondProbOf_nonneg _ _ _ i x)
            (fun i ↦ branchWeightOf_nonneg (fun y ↦ (hgψ_pos y).le) i x) hq1 (hsum_w x) hacx))
    exact (Real.sqrt_sq (integral_nonneg hΔ_nn)).symm ▸ Real.sqrt_le_sqrt hsq
  refine ⟨hnonpos, hdisc, fun g ↦ ?_⟩
  have hLg_eq : (fun x : Ico01 ↦ intervalTransferOp T ψ (extendIco g) x.val) =
      branchTransferOpOf (refinedDomain T b) (refinedInv T b) gψ g :=
    funext fun x ↦ (branchTransferOpOf_exp_normalizedPotential hd φ lam h g x).symm
  have hLg_int : Integrable (fun x : Ico01 ↦ intervalTransferOp T ψ (extendIco g) x.val) μ := by
    rw [hLg_eq]
    refine Integrable.of_bound (measurable_branchTransferOpOf hbr.measurableSet_domain
      hbr.measurable_inv hgψ_meas (measurable_boundedVariationFun g)).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, branchTransferOpOf_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, hsum_w x, one_mul]))
    rw [abs_mul, abs_of_nonneg (branchWeightOf_nonneg (fun y ↦ (hgψ_pos y).le) i x)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using g.norm_apply_le_norm _)
      (branchWeightOf_nonneg (fun y ↦ (hgψ_pos y).le) i x)
  rw [integral_sub hLg_int (integrable_boundedVariationFun g), abs_sub_comm, hLg_eq]
  have hpin := hd.abs_integral_sub_branchTransferOpOf_le hex hμ hgψ_meas hgψ_pos hlog_int
    (Eventually.of_forall hsum_w) (measurable_boundedVariationFun g) (norm_nonneg g)
    (fun x ↦ by simpa [Real.norm_eq_abs] using g.norm_apply_le_norm x)
  rwa [hfree_eq, neg_sub] at hpin

/-- **Dual $BV$ resolvent bound**: given a conformal probability measure `ν`, a strictly positive
`BV` eigenfunction `h` (`∫ h dν = 1`) with an exponential spectral gap for
`lam⁻¹ • intervalTransferCLM hd hφ_bv`, there is `C₁ > 0` such that any probability measure `μ` on
`[0, 1)` with dual transfer defect `≤ M` on `BV` obeys `|∫ f dμ - ∫ f dm_φ| ≤ C₁ * M * ‖f‖`. -/
theorem IsPiecewiseMonotoneWith.dual_bv_resolvent_bound
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    {φ : ℝ → ℝ} (hφ_bv : BoundedVariationOn φ (Set.Ico (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure ν]
    (hcons : ∀ w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
      ∫ x, (lam⁻¹ • intervalTransferCLM hd hφ_bv) w x ∂ν = ∫ x, w x ∂ν)
    {h : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ} {a : ℝ} (ha : 0 < a) (ha_le : ∀ x, a ≤ h x)
    (hLh : (lam⁻¹ • intervalTransferCLM hd hφ_bv) h = h) (hνh : ∫ x, h x ∂ν = 1)
    {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgap : ∀ (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (n : ℕ),
      ‖((lam⁻¹ • intervalTransferCLM hd hφ_bv) ^ n) w - (∫ y, w y ∂ν) • h‖ ≤
        C * ρ ^ n * ‖w‖) :
    let ψ := normalizedPotential T φ lam h
    let m := ν.withDensity (fun x ↦ ENNReal.ofReal (h x))
    ∃ C₁ > 0, ∀ (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure μ], ∀ (M : ℝ), 0 ≤ M →
      (∀ g : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
        |∫ x, (intervalTransferOp T ψ (extendIco g) x.val - g x) ∂μ| ≤ M * ‖g‖) →
      ∀ f : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
        |∫ x, f x ∂μ - ∫ x, f x ∂m| ≤ C₁ * M * ‖f‖ := by
  intro ψ m
  set L := lam⁻¹ • intervalTransferCLM hd hφ_bv
  have hh_pos : ∀ x, 0 < h x := fun x ↦ ha.trans_le (ha_le x)
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ (hh_pos x).le
  have _ : IsProbabilityMeasure m := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_boundedVariationFun h)
        (Eventually.of_forall hh_nn),
      hνh, ENNReal.ofReal_one]⟩
  let hUnit : BV01ˣ := BoundedVariationFun.unitOfPointwise h
    (fun x ↦ Units.mk0 (h x) (hh_pos x).ne') (M := a⁻¹) (fun x ↦ Units.val_mk0 _) fun x ↦ by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, Real.norm_eq_abs, abs_inv,
        abs_of_pos (hh_pos x)]
      exact inv_anti₀ ha (ha_le x)
  let hInv : BV01 := ↑hUnit⁻¹
  have hhInv_apply : ∀ x, hInv x = (h x)⁻¹ := fun x ↦ by
    dsimp only [hInv, hUnit]; rw [BoundedVariationFun.val_inv_unitOfPointwise_apply]; rfl
  let Mh : BV01 →L[ℝ] BV01 := LinearMap.mkContinuous
    { toFun := fun g ↦ h * g, map_add' := fun _ _ ↦ mul_add _ _ _,
      map_smul' := fun _ _ ↦ by ext _; simp } ‖h‖ (BoundedVariationFun.norm_mul_le h)
  let MhInv : BV01 →L[ℝ] BV01 := LinearMap.mkContinuous
    { toFun := fun g ↦ hInv * g, map_add' := fun _ _ ↦ mul_add _ _ _,
      map_smul' := fun _ _ ↦ by ext _; simp } ‖hInv‖ (BoundedVariationFun.norm_mul_le hInv)
  have hMh_inv : MhInv.comp Mh = ContinuousLinearMap.id ℝ BV01 := by
    ext g x; change hInv x * (h x * g x) = g x
    rw [hhInv_apply, ← mul_assoc, inv_mul_cancel₀ (hh_pos x).ne', one_mul]
  have hMh_inv' : Mh.comp MhInv = ContinuousLinearMap.id ℝ BV01 := by
    ext g x; change h x * (hInv x * g x) = g x
    rw [hhInv_apply, ← mul_assoc, mul_inv_cancel₀ (hh_pos x).ne', one_mul]
  let Lψ : BV01 →L[ℝ] BV01 := MhInv.comp (L.comp Mh)
  have hLψ_apply : ∀ (g : BV01) (x : Ico01), Lψ g x = intervalTransferOp T ψ (extendIco g) x.val :=
    fun g x ↦ by
      change hInv x * (lam⁻¹ * intervalTransferCLM hd hφ_bv (h * g) x) = _
      rw [hhInv_apply, intervalTransferCLM_apply]
      dsimp only [ψ]; rw [intervalTransferOp_normalizedPotential_eq hd (φ := φ) hlam hh_pos
        (extendIco g) x]
      congr 2; exact intervalTransferOp_congr_Ico (fun _ _ ↦ rfl)
        (fun y hy ↦ by simp [extendIco_of_mem _ hy]) x.val
  have hm_int_eq : ∀ g : BV01, ∫ x, g x ∂m = ∫ x, (h * g) x ∂ν := fun g ↦
    integral_withDensity_bv hh_nn g
  have hm_one : bvIntegralCLM m (1 : BV01) = 1 := by
    rw [bvIntegralCLM_apply, hm_int_eq, mul_one, hνh]
  have hm_Lψ : (bvIntegralCLM m).comp Lψ = bvIntegralCLM m := by
    ext g; change ∫ x, (Lψ g) x ∂m = ∫ x, g x ∂m; rw [hm_int_eq, hm_int_eq]
    have heq : h * Lψ g = L (h * g) := by
      ext x; change h x * (hInv x * (L (h * g)) x) = (L (h * g)) x
      rw [hhInv_apply, ← mul_assoc, mul_inv_cancel₀ (hh_pos x).ne', one_mul]
    rw [heq]; exact hcons (h * g)
  have hνL : (bvIntegralCLM ν).comp L = bvIntegralCLM ν := by ext w; exact hcons w
  set U := spectralRemainder L h (bvIntegralCLM ν)
  set Uψ := spectralRemainder Lψ (1 : BV01) (bvIntegralCLM m)
  have hU_op : ∀ n : ℕ, ‖U ^ n‖ ≤ max C 1 * ρ ^ n := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, pow_zero, mul_one]
      exact ContinuousLinearMap.norm_id_le.trans (le_max_right C 1)
    · refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (zero_le_one.trans (le_max_right C 1)) (pow_nonneg hρ0 n)) fun w ↦ ?_
      rw [show (U ^ n) w = (L ^ n) w - (∫ y, w y ∂ν) • h by
        rw [spectralRemainder_pow hLh hνh hνL hn]; rfl]
      exact (hgap w n).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hρ0 n)) (norm_nonneg w))
  have hUψ_conj : Uψ = MhInv.comp (U.comp Mh) := by
    ext g x
    change Lψ g x - (∫ y, g y ∂m) * (1 : ℝ) = hInv x * (L (h * g) x - (∫ y, (h * g) y ∂ν) * h x)
    rw [mul_one, hm_int_eq, hhInv_apply, mul_sub,
      show (h x)⁻¹ * (L (h * g)) x = Lψ g x from by
        change (h x)⁻¹ * (L (h * g)) x = hInv x * (L (h * g)) x; rw [hhInv_apply]]
    field_simp [(hh_pos x).ne']
  have hUψ_pow : ∀ n : ℕ, Uψ ^ n = MhInv.comp ((U ^ n).comp Mh) := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact hMh_inv.symm
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hUψ_conj]; ext g x
      change MhInv ((U ^ k) ((Mh.comp MhInv) (U (Mh g)))) x = MhInv ((U ^ k) (U (Mh g))) x
      rw [hMh_inv']; rfl
  have hUψ_bound : ∀ n : ℕ, ‖Uψ ^ n‖ ≤ (‖MhInv‖ * ‖Mh‖ * max C 1) * ρ ^ n := fun n ↦ by
    rw [hUψ_pow n]
    calc ‖MhInv.comp ((U ^ n).comp Mh)‖
        ≤ ‖MhInv‖ * ‖(U ^ n).comp Mh‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖MhInv‖ * (‖U ^ n‖ * ‖Mh‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖MhInv‖ * ((max C 1 * ρ ^ n) * ‖Mh‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hU_op n) (norm_nonneg _)) (norm_nonneg _)
      _ = (‖MhInv‖ * ‖Mh‖ * max C 1) * ρ ^ n := by ring
  obtain ⟨hsum, _⟩ := summable_of_geometric_bound hρ0 hρ1 hUψ_bound
  obtain ⟨_, _, _, hres⟩ := norm_sub_le_of_summable_spectralRemainder hm_one hm_Lψ hsum
  refine ⟨‖∑' n : ℕ, Uψ ^ n‖ + 1, by positivity, fun μ _ M hM hdef f ↦ ?_⟩
  have hμ1 : bvIntegralCLM μ (1 : BV01) = 1 := by rw [bvIntegralCLM_apply]; simp [integral_const]
  have hμ_op : ‖(bvIntegralCLM μ).comp Lψ - bvIntegralCLM μ‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun g ↦ ?_
    change |∫ x, (Lψ g) x ∂μ - ∫ x, g x ∂μ| ≤ M * ‖g‖
    rw [← integral_sub (integrable_boundedVariationFun (Lψ g)) (integrable_boundedVariationFun g)]
    exact (congrArg abs (integral_congr_ae (Eventually.of_forall fun x ↦ by
      rw [hLψ_apply g x]))).le.trans (hdef g)
  have h1 := (hres (bvIntegralCLM μ) hμ1).2 f; simp only [bvIntegralCLM_apply] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) hμ_op (norm_nonneg _) (by positivity))
    (norm_nonneg f))

private lemma measure_eq_of_forall_bv_integral_eq {μ₁ μ₂ : Measure Ico01}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ f : BV01, ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) : μ₁ = μ₂ := by
  have hlift : liftIcoMeasure μ₁ = liftIcoMeasure μ₂ := by
    have _ := isProbabilityMeasure_liftIcoMeasure_iff.mpr (inferInstance : IsProbabilityMeasure μ₁)
    have _ := isProbabilityMeasure_liftIcoMeasure_iff.mpr (inferInstance : IsProbabilityMeasure μ₂)
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    let χ : Ico01 → ℝ := (Subtype.val ⁻¹' Iic t).indicator 1
    have hanti : Antitone χ := fun x y hxy ↦ by
      dsimp only [χ]; by_cases hy : y ∈ Subtype.val ⁻¹' Iic t
      · rw [indicator_of_mem (show x ∈ Subtype.val ⁻¹' Iic t from
            le_trans (Subtype.coe_le_coe.mpr hxy) hy), indicator_of_mem hy]
        exact le_rfl
      · rw [indicator_of_notMem hy]; by_cases hx : x ∈ Subtype.val ⁻¹' Iic t <;> simp [hx]
    have hχ_mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
      dsimp only [χ]; by_cases hx : x ∈ Subtype.val ⁻¹' Iic t <;> simp [hx]
    have hbv : BoundedVariationOn χ univ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_)
      have hstep : ∀ i ∈ Finset.range n,
          edist (χ (u (i + 1))) (χ (u i)) = ENNReal.ofReal (χ (u i) - χ (u (i + 1))) :=
        fun i _ ↦ by
          rw [edist_dist, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (hanti (hu (Nat.le_succ i))))]
      rw [Finset.sum_congr rfl hstep, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        sub_nonneg.mpr (hanti (hu (Nat.le_succ i))), Finset.sum_range_sub' (fun i ↦ χ (u i)),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hχ_mem (u 0)).2, (hχ_mem (u n)).1])
    have heq := h ⟨χ, hbv⟩
    change ∫ x, (Subtype.val ⁻¹' Iic t).indicator (1 : Ico01 → ℝ) x ∂μ₁ =
      ∫ x, (Subtype.val ⁻¹' Iic t).indicator (1 : Ico01 → ℝ) x ∂μ₂ at heq
    rw [integral_indicator_one (measurableSet_Iic.preimage measurable_subtypeVal),
      integral_indicator_one (measurableSet_Iic.preimage measurable_subtypeVal),
      Measure.real, Measure.real] at heq
    rw [liftIcoMeasure_apply _ measurableSet_Iic, liftIcoMeasure_apply _ measurableSet_Iic]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp heq
  rw [← restrictIcoMeasure_liftIcoMeasure μ₁, ← restrictIcoMeasure_liftIcoMeasure μ₂, hlift]

private lemma freeEnergy_eq_log_lam_of_eigenpair {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) (hex : IsTopologicallyExactOn T (Ico (0 : ℝ) 1))
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ico (0 : ℝ) 1))
    (hφ_bv : BoundedVariationOn φ (Ico (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure Ico01} [IsProbabilityMeasure ν]
    (hν_na : ∀ y : Ico01, ν {y} = 0)
    (hν_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Ico01, intervalTransferOp T φ w x.val ∂ν = lam * ∫ x : Ico01, w x.val ∂ν)
    {h : BV01} {a : ℝ} (ha : 0 < a) (ha_le : ∀ x, a ≤ h x) (hνh : ∫ x, h x ∂ν = 1)
    (hpt_h : ∀ x : Ico01, intervalTransferOp T φ (extendIco h) x.val = lam * h x) :
    intervalMeasureFreeEnergy T φ (ν.withDensity (fun x ↦ ENNReal.ofReal (h x))) =
      Real.log lam := by
  have hh_pos : ∀ x, 0 < h x := fun x ↦ ha.trans_le (ha_le x)
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ (hh_pos x).le
  set m := ν.withDensity (fun x ↦ ENNReal.ofReal (h x))
  obtain ⟨hm_prob, _, hm_mp, _⟩ :=
    hd.measurePreserving_withDensity_of_eigenpair hlam hν_na hν_conf hh_pos hνh hpt_h
  obtain ⟨hgψ_meas, hgψ_pos, hlog_int, hsum_w, hfree_eq⟩ :=
    normalizedPotential_branch_setup hd hφ_cont hφ_bv hlam ha ha_le hpt_h hm_mp
  set gψ : Ico01 → ℝ := fun y ↦ Real.exp (normalizedPotential T φ lam h y.val)
  have hcond_eq : ∀ i : Fin N ⊕ Fin N,
      branchCondProbOf (restrictIcoMap T) (refinedAtom b) m i =ᵐ[m]
        branchWeightOf (refinedDomain T b) (refinedInv T b) gψ i := fun i ↦ by
    have hP := hd.isMeasurablePartition_refinedAtom
    have hbr := hd.hasMeasurableInverseBranches_refinedAtom
    have hwi_int : Integrable (branchWeightOf (refinedDomain T b) (refinedInv T b) gψ i) m :=
      Integrable.of_bound (measurable_branchWeightOf (hbr.measurableSet_domain i)
        (hbr.measurable_inv i) hgψ_meas).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (branchWeightOf_nonneg (fun y ↦ (hgψ_pos y).le) i x)]
          exact (Finset.single_le_sum (fun j _ ↦ branchWeightOf_nonneg (fun y ↦ (hgψ_pos y).le) j x)
            (Finset.mem_univ i)).trans_eq (hsum_w x))
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := m)
      (fun _ _ _ ↦ (integrable_branchCondProbOf hm_mp i).integrableOn)
      (fun _ _ _ ↦ hwi_int.integrableOn) fun s hs _ ↦ ?_
    rw [setIntegral_branchCondProbOf hm_mp i hs]
    have hset_meas : MeasurableSet (refinedAtom b i ∩ restrictIcoMap T ⁻¹' s) :=
      (hP.measurableSet i).inter (hs.preimage hd.measurable_restrictIcoMap)
    let w : ℝ → ℝ := extendIco (fun y ↦ h y *
      (refinedAtom b i ∩ restrictIcoMap T ⁻¹' s).indicator (1 : Ico01 → ℝ) y)
    obtain ⟨hw_meas, hw_bdd⟩ := measurable_bdd_extendIco_mul_indicator hh_nn hset_meas
    have hLw : ∀ x : Ico01, intervalTransferOp T φ w x.val =
        lam * (h x * s.indicator (branchWeightOf (refinedDomain T b) (refinedInv T b) gψ i) x) :=
      fun x ↦ by
        rw [hd.intervalTransferOp_eq_sum_refinedInv, Finset.sum_eq_single i (fun j _ hji ↦ by
          by_cases hxj : x ∈ refinedDomain T b j
          · rw [indicator_of_mem hxj]
            have hnot : refinedInv T b j x ∉ refinedAtom b i :=
              disjoint_left.mp (hP.pairwise_disjoint hji) (hbr.inv_mem_atom j hxj)
            dsimp only [w]; rw [extendIco_coe,
              indicator_of_notMem (s := refinedAtom b i ∩ restrictIcoMap T ⁻¹' s)
                (fun hm ↦ hnot hm.1), mul_zero, mul_zero]
          · exact indicator_of_notMem hxj _) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        by_cases hxi : x ∈ refinedDomain T b i
        · rw [indicator_of_mem hxi]; dsimp only [w]; rw [extendIco_coe]
          have hright : restrictIcoMap T (refinedInv T b i x) = x := hbr.right_inv i hxi
          by_cases hxs : x ∈ s
          · rw [indicator_of_mem (s := refinedAtom b i ∩ restrictIcoMap T ⁻¹' s)
                ⟨hbr.inv_mem_atom i hxi, by rwa [mem_preimage, hright]⟩,
              Pi.one_apply, mul_one, indicator_of_mem hxs, branchWeightOf_of_mem hxi]
            dsimp only [gψ]
            rw [exp_normalizedPotential_eq hlam hh_pos (refinedInv T b i x), hright]
            field_simp [hlam.ne', (hh_pos x).ne']
          · rw [indicator_of_notMem (s := refinedAtom b i ∩ restrictIcoMap T ⁻¹' s)
                (fun hm ↦ hxs (hright ▸ hm.2)), mul_zero, mul_zero,
              indicator_of_notMem hxs, mul_zero, mul_zero]
        · rw [indicator_of_notMem hxi]
          by_cases hxs : x ∈ s
          · rw [indicator_of_mem hxs, branchWeightOf_of_notMem hxi, mul_zero, mul_zero]
          · rw [indicator_of_notMem hxs, mul_zero, mul_zero]
    have hconf := hν_conf w hw_meas hw_bdd
    have hL_eq : ∫ x : Ico01, intervalTransferOp T φ w x.val ∂ν =
        lam * ∫ x in s, branchWeightOf (refinedDomain T b) (refinedInv T b) gψ i x ∂m := by
      rw [integral_congr_ae (Eventually.of_forall hLw), integral_const_mul, ← integral_indicator hs,
        integral_withDensity_bv hh_nn]
    have hR_eq : ∫ x : Ico01, w x.val ∂ν = m.real (refinedAtom b i ∩ restrictIcoMap T ⁻¹' s) := by
      rw [← integral_indicator_one (μ := m) hset_meas, integral_withDensity_bv hh_nn]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [w]; rw [extendIco_coe])
    rw [hL_eq, hR_eq] at hconf; exact (mul_left_cancel₀ hlam.ne' hconf).symm
  have hzero := (hd.kolmogorovSinaiEntropy_toReal_add_integral_log_eq_zero_iff hex hm_mp hgψ_meas
    hgψ_pos hlog_int (Eventually.of_forall hsum_w)).mpr hcond_eq
  linarith [hfree_eq, hzero]

/-- **Variational Principle, Unique Equilibrium State, and Quantitative EKP Inequality on
$BV([0, 1))$**: for a topologically exact piecewise strictly monotone interval map `T` and a
continuous bounded-variation potential `φ` on `[0, 1)` satisfying
`potentialTopRate T φ < transferVolRate T φ`, let `lam := transferVolRate T φ`. Then
`intervalVariationalPressure T φ = Real.log lam`, there is a unique non-atomic `T`-invariant
equilibrium state `m_φ`, and every `T`-invariant probability measure `μ` satisfies the
quantitative EKP inequality in both `‖f‖` and `Dynamics.bvL1Norm f`. -/
theorem IsPiecewiseMonotoneWith.variationalPrinciple_and_ekp_bv
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Set.Ico (0 : ℝ) 1)) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ico (0 : ℝ) 1))
    (hφ_bv : BoundedVariationOn φ (Set.Ico (0 : ℝ) 1))
    (hgap : potentialTopRate T φ < transferVolRate T φ) :
    let lam := transferVolRate T φ
    ∃ m : Measure (Set.Ico (0 : ℝ) 1),
      IsProbabilityMeasure m ∧ (∀ y : Set.Ico (0 : ℝ) 1, m {y} = 0) ∧
      MeasurePreserving (restrictIcoMap T) m m ∧
      (∀ (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure μ],
        MeasurePreserving (restrictIcoMap T) μ μ →
        intervalMeasureFreeEnergy T φ μ ≤ Real.log lam) ∧
      intervalMeasureFreeEnergy T φ m = Real.log lam ∧
      intervalVariationalPressure T φ = Real.log lam ∧
      (∀ (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure μ],
        MeasurePreserving (restrictIcoMap T) μ μ →
        (intervalMeasureFreeEnergy T φ μ = Real.log lam ↔ μ = m)) ∧
      (∃ C₀ > 0, ∀ (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure μ],
        MeasurePreserving (restrictIcoMap T) μ μ →
        ∀ f : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
          |∫ x, f x ∂μ - ∫ x, f x ∂m| ≤
            C₀ * ‖f‖ * Real.sqrt
              (intervalVariationalPressure T φ - intervalMeasureFreeEnergy T φ μ) ∧
          |∫ x, f x ∂μ - ∫ x, f x ∂m| ≤
            (2 * C₀) * bvL1Norm f * Real.sqrt
              (intervalVariationalPressure T φ - intervalMeasureFreeEnergy T φ μ)) := by
  intro lam
  obtain ⟨hlam, ν, h, hν_prob, hν_na, _, hν_conf, hCLM_h, hpt_h, hνh,
    ⟨a, ha_pos, ha_le⟩, _, ⟨C, _, ρ, hρ_mem, hgap_pt⟩, _⟩ :=
    hd.exists_ruellePerronFrobenius_bv hex hφ_cont hφ_bv hgap
  set m := ν.withDensity (fun x ↦ ENNReal.ofReal (h x))
  obtain ⟨hm_prob, hm_na, hm_mp, _⟩ := hd.measurePreserving_withDensity_of_eigenpair hlam hν_na
    hν_conf (fun x ↦ ha_pos.trans_le (ha_le x)) hνh hpt_h
  have hcons := integral_smul_intervalTransferCLM hd hφ_bv hlam hν_conf
  have hLh : (lam⁻¹ • intervalTransferCLM hd hφ_bv) h = h := by
    change lam⁻¹ • intervalTransferCLM hd hφ_bv h = h
    rw [hCLM_h, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  obtain ⟨C₁, hC₁_pos, hres⟩ :=
    hd.dual_bv_resolvent_bound hφ_bv hlam hcons ha_pos ha_le hLh hνh hρ_mem.1.le hρ_mem.2 hgap_pt
  have hupper : ∀ (μ : Measure Ico01) [IsProbabilityMeasure μ],
      MeasurePreserving (restrictIcoMap T) μ μ → intervalMeasureFreeEnergy T φ μ ≤ Real.log lam :=
    fun μ _ hμ ↦
      (hd.dual_bv_pinsker_and_branch_discrepancy hex hφ_cont hφ_bv hlam ha_pos ha_le hpt_h hμ).1
  have hm_free : intervalMeasureFreeEnergy T φ m = Real.log lam :=
    freeEnergy_eq_log_lam_of_eigenpair hd hex hφ_cont hφ_bv hlam hν_na hν_conf ha_pos ha_le
      hνh hpt_h
  have hpress : intervalVariationalPressure T φ = Real.log lam := by
    rw [intervalVariationalPressure_def]
    refine le_antisymm (csSup_le ⟨Real.log lam, m, hm_prob, hm_mp, hm_free.symm⟩ ?_)
      (le_csSup ⟨Real.log lam, ?_⟩ ⟨m, hm_prob, hm_mp, hm_free.symm⟩) <;>
      · rintro _ ⟨μ, hprob, hmp, rfl⟩; exact hupper μ hmp
  set C₀ : ℝ := C₁ * Real.sqrt 2
  have hC₀_pos : 0 < C₀ := mul_pos hC₁_pos (Real.sqrt_pos.mpr zero_lt_two)
  have hekp : ∀ (μ : Measure Ico01) [IsProbabilityMeasure μ],
      MeasurePreserving (restrictIcoMap T) μ μ → ∀ f : BV01,
        |∫ x, f x ∂μ - ∫ x, f x ∂m| ≤
          C₀ * ‖f‖ * Real.sqrt (intervalVariationalPressure T φ - intervalMeasureFreeEnergy T φ μ) ∧
        |∫ x, f x ∂μ - ∫ x, f x ∂m| ≤
          (2 * C₀) * bvL1Norm f *
            Real.sqrt (intervalVariationalPressure T φ - intervalMeasureFreeEnergy T φ μ) := by
    intro μ _ hμ f
    have hpin := (hd.dual_bv_pinsker_and_branch_discrepancy hex hφ_cont hφ_bv hlam ha_pos ha_le
      hpt_h hμ).2.2
    set M := Real.sqrt (2 * (Real.log lam - intervalMeasureFreeEnergy T φ μ))
    have h1 := hres μ M (Real.sqrt_nonneg _) (fun g ↦ by
      simpa only [mul_comm M] using hpin g) f
    have hsqrt : M = Real.sqrt 2 *
        Real.sqrt (intervalVariationalPressure T φ - intervalMeasureFreeEnergy T φ μ) := by
      dsimp only [M]; rw [hpress, Real.sqrt_mul zero_le_two]
    have hbound1 : |∫ x, f x ∂μ - ∫ x, f x ∂m| ≤
        C₀ * ‖f‖ * Real.sqrt (intervalVariationalPressure T φ - intervalMeasureFreeEnergy T φ μ) :=
      h1.trans_eq (by rw [hsqrt]; dsimp only [C₀]; ring)
    refine ⟨hbound1, hbound1.trans ?_⟩
    have hle := norm_le_two_mul_bvL1Norm f
    have hsq_nn : 0 ≤ Real.sqrt
        (intervalVariationalPressure T φ - intervalMeasureFreeEnergy T φ μ) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hle hC₀_pos.le]
  have huniq : ∀ (μ : Measure Ico01) [IsProbabilityMeasure μ],
      MeasurePreserving (restrictIcoMap T) μ μ →
      (intervalMeasureFreeEnergy T φ μ = Real.log lam ↔ μ = m) := fun μ _ hμ ↦
    ⟨fun heq ↦ measure_eq_of_forall_bv_integral_eq fun f ↦ by
      have hb := (hekp μ hμ f).1
      rw [hpress, heq, sub_self, Real.sqrt_zero, mul_zero] at hb
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hb), fun heq ↦ heq ▸ hm_free⟩
  exact ⟨m, hm_prob, hm_na, hm_mp, hupper, hm_free, hpress, huniq, ⟨C₀, hC₀_pos, hekp⟩⟩

end CoboundaryNormalizationAndEKP

/-! ### Section 4: Positive Witness (`betaMap 2` with Zero Potential) -/

section Witnesses

open Filter Function MeasureTheory Set
open scoped ENNReal

private lemma intervalTransferOp_betaMap_two_zero (w : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    intervalTransferOp (betaMap 2) 0 w x = w (x / 2) + w ((x + 1) / 2) := by
  have hpre : {y ∈ Ico (0 : ℝ) 1 | betaMap 2 y = x} = {x / 2, (x + 1) / 2} := by
    ext y; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, betaMap_def]
    refine ⟨fun ⟨⟨hy0, hy1⟩, hyx⟩ ↦ ?_, fun h ↦ h.elim (fun hy ↦ hy ▸ ⟨⟨by linarith [hx.1],
        by linarith [hx.2]⟩, by rw [show (2 : ℝ) * (x / 2) = x by ring, Int.fract_eq_self.mpr hx]⟩)
      (fun hy ↦ hy ▸ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by
        rw [show (2 : ℝ) * ((x + 1) / 2) = x + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast,
          Int.fract_eq_self.mpr hx]⟩)⟩
    by_cases hhalf : y < 1 / 2
    · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hyx; exact Or.inl (by linarith)
    · push Not at hhalf
      rw [show (2 : ℝ) * y = (2 * y - 1) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hyx
      exact Or.inr (by linarith)
  rw [intervalTransferOp_def, hpre, finsum_mem_pair (by linarith : x / 2 ≠ (x + 1) / 2)]; simp

private lemma transferVolRate_betaMap_two_zero : transferVolRate (betaMap 2) 0 = 2 := by
  have hit : ∀ n, ∀ x ∈ Ico (0 : ℝ) 1,
      (intervalTransferOp (betaMap 2) 0)^[n] 1 x = (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ k ih =>
      intro x hx; rw [Function.iterate_succ_apply']
      calc intervalTransferOp (betaMap 2) 0 ((intervalTransferOp (betaMap 2) 0)^[k] 1) x
          = intervalTransferOp (betaMap 2) 0 (((2 : ℝ) ^ k) • (1 : ℝ → ℝ)) x :=
            intervalTransferOp_congr_Ico (fun _ _ ↦ rfl) (fun y hy ↦ by simp [ih y hy]) x
        _ = (2 : ℝ) ^ k * intervalTransferOp (betaMap 2) 0 1 x := intervalTransferOp_smul _ _ _ _ _
        _ = (2 : ℝ) ^ (k + 1) := by rw [intervalTransferOp_betaMap_two_zero_one hx, pow_succ]
  have hg : ∀ n, transferVolGrowth (betaMap 2) 0 n = (2 : ℝ) ^ n := fun n ↦ by
    rw [transferVolGrowth_def, setIntegral_congr_fun measurableSet_Ico fun x hx ↦ hit n x hx,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_mul]
  rw [transferVolRate_def]
  exact (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    rw [hg n, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]⟩)).limsup_eq

/-- Positive witness: for the doubling map `betaMap 2` with zero potential, the variational
pressure equals `Real.log 2` and the restricted Lebesgue measure `restrictIcoMeasure volume` is
the unique equilibrium state. -/
theorem intervalVariationalPressure_betaMap_two_zero_and_unique_equilibrium :
    let leb := restrictIcoMeasure (volume : Measure ℝ)
    intervalVariationalPressure (betaMap 2) 0 = Real.log 2 ∧
    IsProbabilityMeasure leb ∧
    MeasurePreserving (restrictIcoMap (betaMap 2)) leb leb ∧
    intervalMeasureFreeEnergy (betaMap 2) 0 leb = Real.log 2 ∧
    ∀ (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure μ],
      MeasurePreserving (restrictIcoMap (betaMap 2)) μ μ →
      (intervalMeasureFreeEnergy (betaMap 2) 0 μ = intervalVariationalPressure (betaMap 2) 0 ↔
        μ = leb) := by
  intro leb
  have hd := isPiecewiseMonotoneWith_betaMap (by norm_num : (0 : ℝ) < 2)
  have hex := isTopologicallyExactOn_betaMap (by norm_num : (1 : ℝ) < 2)
  have hbv0 : BoundedVariationOn (0 : ℝ → ℝ) (Ico (0 : ℝ) 1) := by
    rw [BoundedVariationOn, eVariationOn.constant_on (subsingleton_of_forall_eq 0
      (by rintro _ ⟨_, _, rfl⟩; rfl))]
    exact ENNReal.zero_ne_top
  obtain ⟨m, _, _, _, _, _, hpress, huniq, _⟩ := hd.variationalPrinciple_and_ekp_bv (φ := 0) hex
    continuousOn_const hbv0 potentialTopRate_lt_transferVolRate_betaMap_two_zero
  rw [transferVolRate_betaMap_two_zero] at hpress huniq
  have hleb_prob : IsProbabilityMeasure leb := isProbabilityMeasure_restrictIcoMeasure_volume
  have hleb_na : ∀ y : Ico01, leb {y} = 0 := fun y ↦ by
    rw [restrictIcoMeasure_apply _ (measurableSet_singleton y), image_singleton,
      Real.volume_singleton]
  have hleb_lift : liftIcoMeasure leb = volume.restrict (Ico (0 : ℝ) 1) := by
    ext A hA
    rw [liftIcoMeasure_apply _ hA, restrictIcoMeasure_apply _ (hA.preimage measurable_subtypeVal),
      Subtype.image_preimage_coe, Measure.restrict_apply hA, inter_comm]
  have hleb_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Ico01, intervalTransferOp (betaMap 2) 0 w x.val ∂leb =
          2 * ∫ x : Ico01, w x.val ∂leb := by
    rintro w hw ⟨C, hC⟩
    let fL : ℝ → ℝ := fun x ↦ w (x / 2) + w ((x + 1) / 2)
    have hfL : Measurable fL :=
      (hw.comp (measurable_id.div_const 2)).add (hw.comp ((measurable_id.add_const 1).div_const 2))
    have hL_eq : (fun x : Ico01 ↦ intervalTransferOp (betaMap 2) 0 w x.val) = fun x ↦ fL x.val :=
      funext fun x ↦ intervalTransferOp_betaMap_two_zero w x.property
    rw [hL_eq, ← integral_liftIcoMeasure (hfL.indicator measurableSet_Ico),
      ← integral_liftIcoMeasure (hw.indicator measurableSet_Ico), hleb_lift]
    dsimp only [fL]
    have hfin : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
    have hint1 : IntegrableOn (fun x ↦ w (x / 2)) (Ico (0 : ℝ) 1) volume :=
      Integrable.of_bound (hw.comp (measurable_id.div_const 2)).aestronglyMeasurable C
        ((ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hC _ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have hint2 : IntegrableOn (fun x ↦ w ((x + 1) / 2)) (Ico (0 : ℝ) 1) volume :=
      Integrable.of_bound (hw.comp ((measurable_id.add_const 1).div_const 2)).aestronglyMeasurable C
        ((ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hC _ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have hintw : IntegrableOn w (Ico (0 : ℝ) 1) volume :=
      Integrable.of_bound hw.aestronglyMeasurable C
        ((ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hC x hx))
    have hintw_i : IntervalIntegrable w volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mpr hintw
    have hI1 : ∫ x in Ico (0 : ℝ) 1, w (x / 2) = 2 * ∫ y in (0 : ℝ)..(1 / 2), w y := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_div w (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul, zero_div]
    have hI2 : ∫ x in Ico (0 : ℝ) 1, w ((x + 1) / 2) = 2 * ∫ y in (1 / 2 : ℝ)..1, w y := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_right (f := fun z ↦ w (z / 2)) 1,
        intervalIntegral.integral_comp_div w (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul]
      norm_num
    rw [integral_add hint1 hint2, hI1, hI2, ← mul_add,
      intervalIntegral.integral_add_adjacent_intervals
        (hintw_i.mono_set (uIcc_subset_uIcc (left_mem_uIcc)
          (by rw [uIcc_of_le zero_le_one]; norm_num)))
        (hintw_i.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le zero_le_one]; norm_num) right_mem_uIcc)),
      intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  have hpt1 : ∀ x : Ico01,
      intervalTransferOp (betaMap 2) 0 (extendIco (1 : BV01)) x.val = 2 * (1 : BV01) x := fun x ↦ by
    rw [intervalTransferOp_betaMap_two_zero _ x.property,
      extendIco_of_mem _ ⟨by linarith [x.property.1], by linarith [x.property.2]⟩,
      extendIco_of_mem _ ⟨by linarith [x.property.1], by linarith [x.property.2]⟩]
    change (1 : ℝ) + 1 = 2 * 1; ring
  have hwd : leb.withDensity (fun x : Ico01 ↦ ENNReal.ofReal ((1 : BV01) x)) = leb := by
    change leb.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)) = leb
    rw [ENNReal.ofReal_one]; exact withDensity_one
  have hint1_leb : ∫ x : Ico01, (1 : BV01) x ∂leb = 1 := by
    change ∫ _ : Ico01, (1 : ℝ) ∂leb = 1; rw [integral_const, probReal_univ, one_smul]
  have hleb_mp : MeasurePreserving (restrictIcoMap (betaMap 2)) leb leb := by
    have h := (hd.measurePreserving_withDensity_of_eigenpair zero_lt_two hleb_na hleb_conf
      (h := (1 : BV01)) (fun _ ↦ zero_lt_one) hint1_leb hpt1).2.2.1
    rwa [hwd] at h
  have hleb_free : intervalMeasureFreeEnergy (betaMap 2) 0 leb = Real.log 2 := by
    have h := freeEnergy_eq_log_lam_of_eigenpair hd hex continuousOn_const hbv0 zero_lt_two hleb_na
      hleb_conf (h := (1 : BV01)) zero_lt_one (fun _ ↦ le_rfl) hint1_leb hpt1
    rwa [hwd] at h
  have hm_eq_leb : m = leb := ((huniq leb hleb_mp).mp hleb_free).symm
  refine ⟨hpress, hleb_prob, hleb_mp, hleb_free, fun μ _ hμ ↦ ?_⟩
  rw [hpress, huniq μ hμ, hm_eq_leb]

end Witnesses

end Dynamics
