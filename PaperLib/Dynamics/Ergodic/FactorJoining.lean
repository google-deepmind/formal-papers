module

public import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
public import PaperLib.Dynamics.Ergodic.Joining
public import PaperLib.Dynamics.Ergodic.MixingCriterion
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.Probability.Kernel.DiracSelection

/-!
# Measurable Factors, Mod-$0$ Sub-$\sigma$-Algebra Inclusion, and Indexed Joinings

This module develops almost-everywhere measurable factors of measure-preserving systems, mod-$0$
inclusion of sub-$\sigma$-algebras, Thierry de la Rue's factor–joining characterization on standard
Borel spaces, and arbitrary/countable indexed joinings (De la Rue, *Notes on joinings of dynamical
systems*, Prop. 2.7; Furstenberg, *Disjointness in ergodic theory*; Glasner, *Ergodic Theory via
Joinings*):

1. **Almost-everywhere measurable factors (`MeasureTheory.IsMeasureFactor`)**: reflexivity,
   transitivity, target measure preservation, descent of ergodicity and mixing, and graph joinings.
2. **Mod-$0$ sub-$\sigma$-algebra inclusion (`MeasureTheory.IsSubsigmaModZero`)**: preorder laws,
   the generating Boolean set-algebra approximation criterion, and explicit coordinate
   characterizations of `mX.prod ⊥` and `⊥.prod mY` on `X × Y`.
3. **De la Rue's factor–joining characterization**:
   `isMeasureFactor_iff_exists_isJoining_isSubsigmaModZero` and its coordinate-swapped dual
   `isMeasureFactor_snd_iff_exists_isJoining_isSubsigmaModZero`.
4. **Indexed and countable joinings (`MeasureTheory.IsIndexedJoining`,
   `MeasureTheory.indexedJoinings`, `MeasureTheory.ergodicIndexedJoinings`)**: coordinate factor
   projections, independent product joinings via `Measure.infinitePi`, binary equivalences over
   `Bool` and `Fin 2`, and reindexing with factor recovery from right inverses.
5. **Nontrivial two-point witnesses**: concrete positive and negative separation witnesses on
   `(Bool, uniformBoolMeasure, Bool.not)` and `(Bool, Measure.dirac false, id)`.

## Main declarations

- `MeasureTheory.IsMeasureFactor`, `MeasureTheory.IsMeasureFactor.refl`,
  `MeasureTheory.IsMeasureFactor.trans`, `MeasureTheory.IsMeasureFactor.measurePreserving_target`,
  `MeasureTheory.IsMeasureFactor.ergodic`, `MeasureTheory.IsMeasureFactor.isWeaklyMixing`,
  `MeasureTheory.IsMeasureFactor.isStronglyMixing`,
  `MeasureTheory.IsMeasureFactor.exists_isJoining`.
- `MeasureTheory.IsSubsigmaModZero`, `MeasureTheory.IsSubsigmaModZero.refl`,
  `MeasureTheory.IsSubsigmaModZero.of_le`, `MeasureTheory.IsSubsigmaModZero.trans`,
  `MeasureTheory.isSubsigmaModZero_of_isSetAlgebra_generateFrom`,
  `MeasureTheory.isSubsigmaModZero_of_forall_mem_isSetAlgebra`,
  `MeasureTheory.isSubsigmaModZero_bot_prod_iff`, `MeasureTheory.isSubsigmaModZero_prod_bot_iff`.
- `MeasureTheory.isMeasureFactor_iff_exists_isJoining_isSubsigmaModZero`,
  `MeasureTheory.isMeasureFactor_snd_iff_exists_isJoining_isSubsigmaModZero`.
- `MeasureTheory.IsIndexedJoining`, `MeasureTheory.indexedJoinings`,
  `MeasureTheory.ergodicIndexedJoinings`, `MeasureTheory.IsIndexedJoining.isMeasureFactor_eval`,
  `MeasureTheory.MeasurePreserving.isIndexedJoining_infinitePi`,
  `MeasureTheory.piBoolMeasurableEquiv`, `MeasureTheory.isIndexedJoining_bool_iff`,
  `MeasureTheory.isIndexedJoining_fin_two_iff`, `MeasureTheory.IsIndexedJoining.reindex`,
  `MeasureTheory.IsIndexedJoining.isMeasureFactor_of_rightInverse`,
  `MeasureTheory.IsIndexedJoining.exists_indexedJoining_and_isMeasureFactor_of_surjective`.
- `MeasureTheory.exists_nontrivial_factorJoining_witnesses`.

## References

* Sejal Babel, Martha Łącka, *On the closedness of ergodic measures in a characteristic class*,
  arXiv:2510.26564 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w

open Filter Function MeasurableSpace ProbabilityTheory Set
open scoped ENNReal symmDiff Topology

namespace MeasureTheory

/-! ### 1. Almost-everywhere measurable factors -/

section MeasureFactor

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- `(S, ν)` is an **almost-everywhere measurable factor** of `(T, μ)` if there exists a
measure-preserving map `π : X → Y` from `μ` to `ν` that intertwines `T` and `S` `μ`-almost
everywhere (`π ∘ T =ᵐ[μ] S ∘ π`). -/
def IsMeasureFactor (T : X → X) (μ : Measure X) (S : Y → Y) (ν : Measure Y) : Prop :=
  ∃ π : X → Y, MeasurePreserving π μ ν ∧ π ∘ T =ᵐ[μ] S ∘ π

/-- Definitional unfolding of `IsMeasureFactor`. -/
theorem isMeasureFactor_def (T : X → X) (μ : Measure X) (S : Y → Y) (ν : Measure Y) :
    IsMeasureFactor T μ S ν = (∃ π : X → Y, MeasurePreserving π μ ν ∧ π ∘ T =ᵐ[μ] S ∘ π) := by
  rfl

/-- Characterization of `IsMeasureFactor` by an a.e.-intertwining measure-preserving map. -/
@[simp, grind =]
theorem isMeasureFactor_iff {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y} :
    IsMeasureFactor T μ S ν ↔ ∃ π : X → Y, MeasurePreserving π μ ν ∧ π ∘ T =ᵐ[μ] S ∘ π := by
  rfl

namespace IsMeasureFactor

/-- Every system `(T, μ)` is an almost-everywhere measurable factor of itself via `id`. -/
theorem refl (T : X → X) (μ : Measure X) : IsMeasureFactor T μ T μ :=
  ⟨id, MeasurePreserving.id μ, EventuallyEq.rfl⟩

/-- Transitivity of almost-everywhere measurable factors across arbitrary measure spaces. -/
theorem trans {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y} {R : Z → Z} {ρ : Measure Z}
    (h₁ : IsMeasureFactor T μ S ν) (h₂ : IsMeasureFactor S ν R ρ) :
    IsMeasureFactor T μ R ρ := by
  rcases h₁ with ⟨π₁, hπ₁, hsemi₁⟩
  rcases h₂ with ⟨π₂, hπ₂, hsemi₂⟩
  exact ⟨π₂ ∘ π₁, hπ₂.comp hπ₁, EventuallyEq.trans (hsemi₁.mono fun _ hx ↦ congrArg π₂ hx)
    (hπ₁.quasiMeasurePreserving.ae_eq_comp hsemi₂)⟩

/-- Every mod-$0$ measurable isomorphism induces an almost-everywhere measurable factor. -/
theorem of_isMeasurablyIsomorphic {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    (h : IsMeasurablyIsomorphic T μ S ν) : IsMeasureFactor T μ S ν := by
  rcases isMeasurablyIsomorphic_iff.mp h with ⟨φ, _, hφ, _, _, _, hsemi, _⟩
  exact ⟨φ, hφ, hsemi⟩

/-- If `(S, ν)` is an almost-everywhere measurable factor of `(T, μ)` with `T` preserving `μ` and
`S` measurable, then `S` preserves `ν`. -/
theorem measurePreserving_target {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    (hf : IsMeasureFactor T μ S ν) (hT : MeasurePreserving T μ μ) (hS : Measurable S) :
    MeasurePreserving S ν ν := by
  rcases hf with ⟨π, hπ, hsemi⟩
  refine ⟨hS, ?_⟩
  calc
    ν.map S = (μ.map π).map S := by rw [hπ.map_eq]
    _ = μ.map (S ∘ π) := Measure.map_map hS hπ.measurable
    _ = μ.map (π ∘ T) := Measure.map_congr hsemi.symm
    _ = (μ.map T).map π := (Measure.map_map hπ.measurable hT.measurable).symm
    _ = ν := by rw [hT.map_eq, hπ.map_eq]

/-- Ergodicity descends along almost-everywhere measurable factors. -/
theorem ergodic {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    (hf : IsMeasureFactor T μ S ν) (hT : Ergodic T μ) (hS : Measurable S) : Ergodic S ν := by
  have hS_mp := hf.measurePreserving_target hT.toMeasurePreserving hS
  rcases hf with ⟨π, hπ, hsemi⟩
  exact hπ.ergodic_of_ae_semiconj hT hS_mp hsemi

/-- Weak mixing descends along almost-everywhere measurable factors. -/
theorem isWeaklyMixing {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    (hf : IsMeasureFactor T μ S ν) (hT : IsWeaklyMixing T μ) (hS : Measurable S) :
    IsWeaklyMixing S ν := by
  have hS_mp := hf.measurePreserving_target hT.measurePreserving hS
  rcases hf with ⟨π, hπ, hsemi⟩
  exact hπ.isWeaklyMixing_of_ae_semiconj hT hS_mp hsemi

/-- Strong mixing descends along almost-everywhere measurable factors. -/
theorem isStronglyMixing {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    (hf : IsMeasureFactor T μ S ν) (hT : IsStronglyMixing T μ) (hS : Measurable S) :
    IsStronglyMixing S ν := by
  have hS_mp := hf.measurePreserving_target hT.measurePreserving hS
  rcases hf with ⟨π, hπ, hsemi⟩
  exact hπ.isStronglyMixing_of_ae_semiconj hT hS_mp hsemi

/-- Every almost-everywhere measurable factor of a probability-preserving system `(T, μ)` with
measurable `S` induces a graph joining `lam` satisfying `IsJoining T S μ ν lam`. -/
theorem exists_isJoining {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    [IsProbabilityMeasure μ] (hf : IsMeasureFactor T μ S ν) (hT : MeasurePreserving T μ μ)
    (hS : Measurable S) : ∃ lam, IsJoining T S μ ν lam := by
  rcases hf with ⟨π, hπ, hsemi⟩
  exact ⟨μ.map fun x ↦ (x, π x), hπ.isJoining_map_graph hT hS hsemi⟩

end IsMeasureFactor

end MeasureFactor

/-! ### 2. Mod-$0$ sub-$\sigma$-algebra inclusion and product coordinate $\sigma$-algebras -/

section SubsigmaModZero

/-- Given a measure `μ` on `(Ω, m)` and two $\sigma$-algebras `m₁, m₂` on `Ω`,
`IsSubsigmaModZero m₁ m₂ μ` means `m₁ ⊆ m₂ mod μ`: every `m₁`-measurable set differs from some
`m₂`-measurable set by a set of `μ`-outer-measure `0`. -/
def IsSubsigmaModZero {Ω : Type u} [m : MeasurableSpace Ω]
    (m₁ m₂ : MeasurableSpace Ω) (μ : @Measure Ω m) : Prop :=
  ∀ E : Set Ω, MeasurableSet[m₁] E → ∃ F : Set Ω, MeasurableSet[m₂] F ∧ μ (E ∆ F) = 0

/-- Definitional unfolding of `IsSubsigmaModZero`. -/
theorem isSubsigmaModZero_def {Ω : Type u} {m₁ m₂ : MeasurableSpace Ω} [MeasurableSpace Ω]
    (μ : Measure Ω) :
    IsSubsigmaModZero m₁ m₂ μ =
      (∀ E : Set Ω, MeasurableSet[m₁] E → ∃ F : Set Ω, MeasurableSet[m₂] F ∧ μ (E ∆ F) = 0) := by
  rfl

/-- Characterization of `IsSubsigmaModZero` via symmetric-difference nullity. -/
@[simp, grind =]
theorem isSubsigmaModZero_iff {Ω : Type u} {m₁ m₂ : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} :
    IsSubsigmaModZero m₁ m₂ μ ↔
      ∀ E : Set Ω, MeasurableSet[m₁] E → ∃ F : Set Ω, MeasurableSet[m₂] F ∧ μ (E ∆ F) = 0 := by
  rfl

namespace IsSubsigmaModZero

/-- Exact sub-$\sigma$-algebra inclusion `m₁ ≤ m₂` implies mod-$0$ inclusion
`IsSubsigmaModZero m₁ m₂ μ`. -/
theorem of_le {Ω : Type u} {m₁ m₂ : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    (hm : m₁ ≤ m₂) :
    IsSubsigmaModZero m₁ m₂ μ :=
  fun E hE ↦ ⟨E, hm E hE, by simp⟩

/-- Reflexivity of `IsSubsigmaModZero`. -/
theorem refl {Ω : Type u} [m : MeasurableSpace Ω] (m₁ : MeasurableSpace Ω) (μ : @Measure Ω m) :
    @IsSubsigmaModZero Ω m m₁ m₁ μ :=
  @of_le Ω m₁ m₁ m μ le_rfl

/-- Transitivity of `IsSubsigmaModZero` via the triangle inequality for symmetric difference. -/
theorem trans {Ω : Type u} {m₁ m₂ m₃ : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    (h₁₂ : IsSubsigmaModZero m₁ m₂ μ) (h₂₃ : IsSubsigmaModZero m₂ m₃ μ) :
    IsSubsigmaModZero m₁ m₃ μ := by
  intro E hE
  obtain ⟨F, hF, hEF⟩ := h₁₂ E hE
  obtain ⟨G, hG, hFG⟩ := h₂₃ F hF
  refine ⟨G, hG, nonpos_iff_eq_zero.mp ?_⟩
  calc
    μ (E ∆ G) ≤ μ (E ∆ F) + μ (F ∆ G) := measure_symmDiff_le E F G
    _ = 0 := by rw [hEF, hFG, add_zero]

end IsSubsigmaModZero

private lemma symmDiff_limsup_atTop_subset {Ω : Type u} (E : Set Ω) (F : ℕ → Set Ω) :
    E ∆ (limsup F atTop) ⊆ limsup (fun r ↦ E ∆ F r) atTop := by
  intro ω hω
  rw [mem_limsup_iff_frequently_mem]
  rcases hω with ⟨hωE, hωF⟩ | ⟨hωF, hωE⟩
  · rw [mem_limsup_iff_frequently_mem, not_frequently] at hωF
    exact (hωF.mono fun r hr ↦ Or.inl ⟨hωE, hr⟩).frequently
  · rw [mem_limsup_iff_frequently_mem] at hωF
    exact hωF.mono fun r hr ↦ Or.inr ⟨hr, hωE⟩

/-- **Generating Boolean set-algebra criterion for mod-$0$ sub-$\sigma$-algebra inclusion.**
If `𝒜` is a Boolean algebra of sets generating `m₁ ≤ m` under a finite measure `μ`, and every
`B ∈ 𝒜` can be approximated arbitrarily closely in `μ`-symmetric difference by `m₂`-measurable
sets, then `IsSubsigmaModZero m₁ m₂ μ`. -/
theorem isSubsigmaModZero_of_isSetAlgebra_generateFrom {Ω : Type u}
    {m₁ m₂ : MeasurableSpace Ω} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜) (hm₁ : m₁ = MeasurableSpace.generateFrom 𝒜)
    (hm₁_le : m₁ ≤ m)
    (happrox : ∀ B ∈ 𝒜, ∀ ε : ℝ, 0 < ε →
      ∃ F : Set Ω, MeasurableSet[m₂] F ∧ μ (B ∆ F) < ENNReal.ofReal ε) :
    IsSubsigmaModZero m₁ m₂ μ := by
  intro E hE
  let μ₁ : @Measure Ω m₁ := μ.trim hm₁_le
  have hμ₁_fin : @IsFiniteMeasure Ω m₁ μ₁ := isFiniteMeasure_trim hm₁_le
  have hcov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ 𝒜 ∧ μ₁ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr h𝒜.univ_mem, by simp⟩
  have hstep : ∀ r : ℕ, ∃ F : Set Ω, MeasurableSet[m₂] F ∧
      μ (E ∆ F) ≤ ((2 : ℝ≥0∞)⁻¹) ^ r := fun r ↦ by
    have hε_real_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (r + 1) := by positivity
    have hε_enn : ENNReal.ofReal ((2⁻¹ : ℝ) ^ (r + 1)) = ((2 : ℝ≥0∞)⁻¹) ^ (r + 1) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    have hε_pos : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞)⁻¹) ^ (r + 1) := by
      rw [← hε_enn]
      exact ENNReal.ofReal_pos.mpr hε_real_pos
    obtain ⟨B, hB𝒜, hBE₁⟩ :=
      @exists_measure_symmDiff_lt_of_generateFrom_isSetRing Ω m₁ μ₁ hμ₁_fin 𝒜 h𝒜.isSetRing
        hcov hm₁ E hE (((2 : ℝ≥0∞)⁻¹) ^ (r + 1)) hε_pos
    have hB_m₁ : MeasurableSet[m₁] B := hm₁ ▸ MeasurableSpace.measurableSet_generateFrom hB𝒜
    have hBE : μ (E ∆ B) < ((2 : ℝ≥0∞)⁻¹) ^ (r + 1) := by
      rw [symmDiff_comm, ← trim_measurableSet_eq hm₁_le (hB_m₁.symmDiff hE)]
      exact hBE₁
    obtain ⟨F, hF_m₂, hBF⟩ := happrox B hB𝒜 ((2⁻¹ : ℝ) ^ (r + 1)) hε_real_pos
    rw [hε_enn] at hBF
    refine ⟨F, hF_m₂, ?_⟩
    calc
      μ (E ∆ F) ≤ μ (E ∆ B) + μ (B ∆ F) := measure_symmDiff_le E B F
      _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ (r + 1) + ((2 : ℝ≥0∞)⁻¹) ^ (r + 1) := add_le_add hBE.le hBF.le
      _ = ((2 : ℝ≥0∞)⁻¹) ^ r := by
        rw [pow_succ, ← mul_two, mul_assoc,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  choose F hF_meas hEF using hstep
  have hF_limsup_meas : MeasurableSet[m₂] (limsup F atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    simp only [iInf_eq_iInter, iSup_eq_iUnion]
    exact MeasurableSet.iInter fun N ↦
      MeasurableSet.iUnion fun r ↦
        MeasurableSet.iUnion fun _ ↦ hF_meas r
  have hsum_ne_top : (∑' r : ℕ, μ (E ∆ F r)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hEF)
    rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)).ne'
  refine ⟨limsup F atTop, hF_limsup_meas, nonpos_iff_eq_zero.mp ?_⟩
  exact (measure_mono (symmDiff_limsup_atTop_subset E F)).trans_eq
    (measure_limsup_atTop_eq_zero hsum_ne_top)

/-- Corollary of `isSubsigmaModZero_of_isSetAlgebra_generateFrom`: if every set in a generating
Boolean algebra `𝒜` for `m₁ ≤ m` coincides modulo `μ` with an `m₂`-measurable set, then
`IsSubsigmaModZero m₁ m₂ μ`. -/
theorem isSubsigmaModZero_of_forall_mem_isSetAlgebra {Ω : Type u}
    {m₁ m₂ : MeasurableSpace Ω} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜) (hm₁ : m₁ = MeasurableSpace.generateFrom 𝒜)
    (hm₁_le : m₁ ≤ m)
    (hmem : ∀ B ∈ 𝒜, ∃ F : Set Ω, MeasurableSet[m₂] F ∧ μ (B ∆ F) = 0) :
    IsSubsigmaModZero m₁ m₂ μ :=
  isSubsigmaModZero_of_isSetAlgebra_generateFrom μ h𝒜 hm₁ hm₁_le fun B hB ε hε ↦ by
    obtain ⟨F, hF, hBF⟩ := hmem B hB
    exact ⟨F, hF, hBF.trans_lt (ENNReal.ofReal_pos.mpr hε)⟩

private lemma comap_bot_eq_bot {α : Type u} {β : Type v} (f : α → β) :
    (⊥ : MeasurableSpace β).comap f = ⊥ := by
  ext s
  simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
  exact ⟨by rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl],
    by rintro (rfl | rfl) <;> [exact ⟨∅, Or.inl rfl, rfl⟩; exact ⟨Set.univ, Or.inr rfl, rfl⟩]⟩

/-- The measurable sets in `mX.prod ⊥` on `X × Y` are `A ×ˢ Set.univ` with `MeasurableSet A`. -/
theorem measurableSet_prod_bot_iff {X : Type u} {Y : Type v} [mX : MeasurableSpace X]
    {F : Set (X × Y)} :
    MeasurableSet[mX.prod (⊥ : MeasurableSpace Y)] F ↔
      ∃ A : Set X, MeasurableSet A ∧ F = A ×ˢ Set.univ := by
  have hprod : mX.prod (⊥ : MeasurableSpace Y) = mX.comap Prod.fst := by
    change mX.comap Prod.fst ⊔ (⊥ : MeasurableSpace Y).comap Prod.snd = mX.comap Prod.fst
    rw [comap_bot_eq_bot, sup_bot_eq]
  rw [hprod, MeasurableSpace.measurableSet_comap]
  exact exists_congr fun A ↦ and_congr_right fun _ ↦ by rw [eq_comm, Set.prod_univ]

/-- The measurable sets in `⊥.prod mY` on `X × Y` are `Set.univ ×ˢ B` with `MeasurableSet B`. -/
theorem measurableSet_bot_prod_iff {X : Type u} {Y : Type v} [mY : MeasurableSpace Y]
    {E : Set (X × Y)} :
    MeasurableSet[(⊥ : MeasurableSpace X).prod mY] E ↔
      ∃ B : Set Y, MeasurableSet B ∧ E = Set.univ ×ˢ B := by
  have hprod : (⊥ : MeasurableSpace X).prod mY = mY.comap Prod.snd := by
    change (⊥ : MeasurableSpace X).comap Prod.fst ⊔ mY.comap Prod.snd = mY.comap Prod.snd
    rw [comap_bot_eq_bot, bot_sup_eq]
  rw [hprod, MeasurableSpace.measurableSet_comap]
  exact exists_congr fun B ↦ and_congr_right fun _ ↦ by rw [eq_comm, Set.univ_prod]

/-- Coordinate characterization of `IsSubsigmaModZero (⊥.prod mY) (mX.prod ⊥) lam`: every
measurable vertical cylinder agrees modulo `lam` with a measurable horizontal cylinder. -/
theorem isSubsigmaModZero_bot_prod_iff {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] {lam : Measure (X × Y)} :
    IsSubsigmaModZero ((⊥ : MeasurableSpace X).prod mY) (mX.prod (⊥ : MeasurableSpace Y)) lam ↔
      ∀ B : Set Y, MeasurableSet B →
        ∃ A : Set X, MeasurableSet A ∧ lam ((Set.univ ×ˢ B) ∆ (A ×ˢ Set.univ)) = 0 := by
  rw [isSubsigmaModZero_iff]
  refine ⟨fun h B hB ↦ ?_, fun h E hE ↦ ?_⟩
  · obtain ⟨F, hF, hBF⟩ := h (Set.univ ×ˢ B) (measurableSet_bot_prod_iff.mpr ⟨B, hB, rfl⟩)
    obtain ⟨A, hA, rfl⟩ := measurableSet_prod_bot_iff.mp hF
    exact ⟨A, hA, hBF⟩
  · obtain ⟨B, hB, rfl⟩ := measurableSet_bot_prod_iff.mp hE
    obtain ⟨A, hA, hBA⟩ := h B hB
    exact ⟨A ×ˢ Set.univ, measurableSet_prod_bot_iff.mpr ⟨A, hA, rfl⟩, hBA⟩

/-- Symmetric coordinate characterization of `IsSubsigmaModZero (mX.prod ⊥) (⊥.prod mY) lam`. -/
theorem isSubsigmaModZero_prod_bot_iff {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] {lam : Measure (X × Y)} :
    IsSubsigmaModZero (mX.prod (⊥ : MeasurableSpace Y)) ((⊥ : MeasurableSpace X).prod mY) lam ↔
      ∀ A : Set X, MeasurableSet A →
        ∃ B : Set Y, MeasurableSet B ∧ lam ((A ×ˢ Set.univ) ∆ (Set.univ ×ˢ B)) = 0 := by
  rw [isSubsigmaModZero_iff]
  refine ⟨fun h A hA ↦ ?_, fun h E hE ↦ ?_⟩
  · obtain ⟨F, hF, hAF⟩ := h (A ×ˢ Set.univ) (measurableSet_prod_bot_iff.mpr ⟨A, hA, rfl⟩)
    obtain ⟨B, hB, rfl⟩ := measurableSet_bot_prod_iff.mp hF
    exact ⟨B, hB, hAF⟩
  · obtain ⟨A, hA, rfl⟩ := measurableSet_prod_bot_iff.mp hE
    obtain ⟨B, hB, hAB⟩ := h A hA
    exact ⟨Set.univ ×ˢ B, measurableSet_bot_prod_iff.mpr ⟨B, hB, rfl⟩, hAB⟩

end SubsigmaModZero

/-! ### 3. De la Rue's factor–joining characterization -/

section FactorJoiningCharacterization

private lemma ae_zero_or_one_of_symmDiff_prod_eq_zero {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SFinite μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] {A : Set X} {B : Set Y}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsymm : (μ ⊗ₘ κ) ((Set.univ ×ˢ B) ∆ (A ×ˢ Set.univ)) = 0) :
    ∀ᵐ x ∂μ, κ x B = 0 ∨ κ x B = 1 := by
  have hsub₁ : Aᶜ ×ˢ B ⊆ (Set.univ ×ˢ B) ∆ (A ×ˢ Set.univ) :=
    fun ⟨_, _⟩ ⟨hx, hy⟩ ↦ Or.inl ⟨⟨trivial, hy⟩, fun h ↦ hx h.1⟩
  have hsub₂ : A ×ˢ Bᶜ ⊆ (Set.univ ×ˢ B) ∆ (A ×ˢ Set.univ) :=
    fun ⟨_, _⟩ ⟨hx, hy⟩ ↦ Or.inr ⟨⟨hx, trivial⟩, fun h ↦ hy h.2⟩
  have hzero₁ : ∫⁻ x in Aᶜ, κ x B ∂μ = 0 := by
    rw [← Measure.compProd_apply_prod hA.compl hB]
    exact measure_mono_null hsub₁ hsymm
  have hzero₂ : ∫⁻ x in A, κ x Bᶜ ∂μ = 0 := by
    rw [← Measure.compProd_apply_prod hA hB.compl]
    exact measure_mono_null hsub₂ hsymm
  have hae₁ : ∀ᵐ x ∂μ, Aᶜ.indicator (fun x ↦ κ x B) x = 0 :=
    (lintegral_eq_zero_iff ((κ.measurable_coe hB).indicator hA.compl)).mp
      ((lintegral_indicator hA.compl (fun x ↦ κ x B)).trans hzero₁)
  have hae₂ : ∀ᵐ x ∂μ, A.indicator (fun x ↦ κ x Bᶜ) x = 0 :=
    (lintegral_eq_zero_iff ((κ.measurable_coe hB.compl).indicator hA)).mp
      ((lintegral_indicator hA (fun x ↦ κ x Bᶜ)).trans hzero₂)
  filter_upwards [hae₁, hae₂] with x hx₁ hx₂
  by_cases hxA : x ∈ A
  · rw [Set.indicator_of_mem hxA] at hx₂
    exact Or.inr ((prob_compl_eq_zero_iff hB).mp hx₂)
  · rw [Set.indicator_of_mem hxA] at hx₁
    exact Or.inl hx₁

private lemma isZeroOneMeasure_of_forall_mem_isSetAlgebra {Y : Type v}
    [mY : MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {𝒜 : Set (Set Y)} (h𝒜 : IsSetAlgebra 𝒜) (hgen : mY = MeasurableSpace.generateFrom 𝒜)
    (h01 : ∀ B ∈ 𝒜, ρ B = 0 ∨ ρ B = 1) :
    IsZeroOneMeasure ρ where
  zero_one₀ E hE := by
    by_contra! hne
    rcases hne with ⟨hne0, hne1⟩
    let ε : ℝ≥0∞ := min (ρ E) (1 - ρ E)
    have hε : 0 < ε := lt_min (pos_iff_ne_zero.mpr hne0)
      (tsub_pos_of_lt (lt_of_le_of_ne prob_le_one hne1))
    have hcov : ∃ D : Set (Set Y), D.Countable ∧ D ⊆ 𝒜 ∧ ρ (⋃₀ D)ᶜ = 0 :=
      ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr h𝒜.univ_mem, by simp⟩
    obtain ⟨B, hB𝒜, hBE⟩ :=
      exists_measure_symmDiff_lt_of_generateFrom_isSetRing h𝒜.isSetRing hcov hgen hE hε
    rcases h01 B hB𝒜 with hB0 | hB1
    · have hle : ρ E ≤ ρ (B ∆ E) := by
        calc
          ρ E ≤ ρ (B ∪ B ∆ E) := measure_mono fun y hy ↦ by
            by_cases hyB : y ∈ B
            · exact Or.inl hyB
            · exact Or.inr (Or.inr ⟨hy, hyB⟩)
          _ ≤ ρ B + ρ (B ∆ E) := measure_union_le B (B ∆ E)
          _ = ρ (B ∆ E) := by rw [hB0, zero_add]
      exact (hle.trans_lt (hBE.trans_le (min_le_left _ _))).false
    · have hle : 1 ≤ ρ E + ρ (B ∆ E) := by
        calc
          1 = ρ B := hB1.symm
          _ ≤ ρ (E ∪ B ∆ E) := measure_mono fun y hy ↦ by
            by_cases hyE : y ∈ E
            · exact Or.inl hyE
            · exact Or.inr (Or.inl ⟨hy, hyE⟩)
          _ ≤ ρ E + ρ (B ∆ E) := measure_union_le E (B ∆ E)
      have hlt : ρ E + ρ (B ∆ E) < 1 := by
        calc
          ρ E + ρ (B ∆ E) < ρ E + (1 - ρ E) :=
            ENNReal.add_lt_add_left (measure_ne_top ρ E) (hBE.trans_le (min_le_right _ _))
          _ = 1 := add_tsub_cancel_of_le prob_le_one
      exact (hle.trans_lt hlt).false

/-- **De la Rue's factor–joining characterization** (De la Rue, *Notes on joinings of dynamical
systems*, Prop. 2.7). Let `(X, μ)` and `(Y, ν)` be probability spaces with `Y` standard Borel, let
`T : X → X` preserve `μ`, and let `S : Y → Y` be measurable. Then `(S, ν)` is an almost-everywhere
measurable factor of `(T, μ)` if and only if there exists a joining `lam ∈ joinings T S μ ν` whose
second-coordinate $\sigma$-algebra `⊥.prod mY` is contained modulo `lam` in the first-coordinate
$\sigma$-algebra `mX.prod ⊥`. -/
theorem isMeasureFactor_iff_exists_isJoining_isSubsigmaModZero
    {X : Type u} {Y : Type v} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T μ μ) (hS : Measurable S) :
    IsMeasureFactor T μ S ν ↔
      ∃ lam ∈ joinings T S μ ν,
        IsSubsigmaModZero ((⊥ : MeasurableSpace X).prod mY)
          (mX.prod (⊥ : MeasurableSpace Y)) lam := by
  constructor
  · rintro ⟨π, hπ, hsemi⟩
    let g : X → X × Y := fun x ↦ (x, π x)
    have hg_meas : Measurable g := measurable_id.prodMk hπ.measurable
    refine ⟨μ.map g, mem_joinings_iff.mpr (hπ.isJoining_map_graph hT hS hsemi), ?_⟩
    rw [isSubsigmaModZero_bot_prod_iff]
    intro B hB
    refine ⟨π ⁻¹' B, hπ.measurable hB, ?_⟩
    have hsymm_meas : MeasurableSet ((Set.univ ×ˢ B) ∆ ((π ⁻¹' B) ×ˢ Set.univ)) :=
      (MeasurableSet.univ.prod hB).symmDiff ((hπ.measurable hB).prod MeasurableSet.univ)
    rw [Measure.map_apply hg_meas hsymm_meas]
    have hpre : g ⁻¹' ((Set.univ ×ˢ B) ∆ ((π ⁻¹' B) ×ˢ Set.univ)) = ∅ := by
      ext x
      simp [g, mem_symmDiff]
    rw [hpre, measure_empty]
  · rintro ⟨lam, hlam_mem, hsub⟩
    have hlam : IsJoining T S μ ν lam := mem_joinings_iff.mp hlam_mem
    have : IsProbabilityMeasure lam := hlam.isProbabilityMeasure
    have : Nonempty Y := nonempty_of_isProbabilityMeasure ν
    let κ : Kernel X Y := lam.condKernel
    have hdis : μ ⊗ₘ κ = lam := by
      have hf := lam.disintegrate lam.condKernel
      rwa [Measure.fst, hlam.map_fst] at hf
    have hsub_coord := isSubsigmaModZero_bot_prod_iff.mp hsub
    have hset01 : ∀ {B : Set Y}, MeasurableSet B → ∀ᵐ x ∂μ, κ x B = 0 ∨ κ x B = 1 :=
      fun {B} hB ↦ by
        obtain ⟨A, hA, hAB⟩ := hsub_coord B hB
        rw [← hdis] at hAB
        exact ae_zero_or_one_of_symmDiff_prod_eq_zero κ hA hB hAB
    let 𝒜 : Set (Set Y) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Y)
    have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
    have h𝒜_count : 𝒜.Countable :=
      countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
    have h𝒜_gen : mY = MeasurableSpace.generateFrom 𝒜 :=
      (generateFrom_generateSetAlgebra_eq.trans
        MeasurableSpace.generateFrom_countableGeneratingSet).symm
    have hall01 : ∀ᵐ x ∂μ, ∀ B ∈ 𝒜, κ x B = 0 ∨ κ x B = 1 :=
      (ae_ball_iff h𝒜_count).mpr fun B hB ↦
        hset01 (h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hB)
    have hκ_dirac : ∀ᵐ x ∂μ, ∃ y : Y, κ x = Measure.dirac y := by
      filter_upwards [hall01] with x hx
      have : IsZeroOneMeasure (κ x) :=
        isZeroOneMeasure_of_forall_mem_isSetAlgebra h𝒜 h𝒜_gen hx
      exact IsZeroOneMeasure.exists_eq_dirac (μ := κ x)
    obtain ⟨π, hπ_meas, hκ_det⟩ := κ.exists_ae_eq_deterministic_of_ae_exists_eq_dirac hκ_dirac
    let g : X → X × Y := fun x ↦ (x, π x)
    have hg_meas : Measurable g := measurable_id.prodMk hπ_meas
    have hlam_graph : lam = μ.map g := by
      rw [← hdis, Measure.compProd_congr hκ_det, Measure.compProd_deterministic hπ_meas]
    have hπ_mp : MeasurePreserving π μ ν := by
      refine ⟨hπ_meas, ?_⟩
      calc
        μ.map π = (μ.map g).map Prod.snd := (Measure.map_map measurable_snd hg_meas).symm
        _ = lam.map Prod.snd := by rw [← hlam_graph]
        _ = ν := hlam.map_snd
    refine ⟨π, hπ_mp, ?_⟩
    let G : Set (X × Y) := {z | z.2 ≠ π z.1}
    have hG_meas : MeasurableSet G :=
      (measurableSet_eq_fun measurable_snd (hπ_meas.comp measurable_fst)).compl
    have hlam_G : lam G = 0 := by
      rw [hlam_graph, Measure.map_apply hg_meas hG_meas]
      have hempty : g ⁻¹' G = ∅ := by ext x; simp [g, G]
      rw [hempty, measure_empty]
    have hTS_meas : Measurable (Prod.map T S) := hT.measurable.prodMap hS
    have hpre_G : μ {x | ¬ (π ∘ T) x = (S ∘ π) x} = 0 := by
      have hset_eq : {x | ¬ (π ∘ T) x = (S ∘ π) x} = g ⁻¹' (Prod.map T S ⁻¹' G) := by
        ext x
        simp [g, G, eq_comm]
      rw [hset_eq, ← Measure.map_apply hg_meas (hTS_meas hG_meas), ← hlam_graph,
        ← Measure.map_apply hTS_meas hG_meas, hlam.map_prodMap]
      exact hlam_G
    exact ae_iff.mpr hpre_G

private lemma isSubsigmaModZero_map_swap_iff {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] (lam : Measure (X × Y)) :
    IsSubsigmaModZero ((⊥ : MeasurableSpace Y).prod mX) (mY.prod (⊥ : MeasurableSpace X))
        (lam.map Prod.swap) ↔
      IsSubsigmaModZero (mX.prod (⊥ : MeasurableSpace Y))
        ((⊥ : MeasurableSpace X).prod mY) lam := by
  rw [isSubsigmaModZero_bot_prod_iff, isSubsigmaModZero_prod_bot_iff]
  refine forall₂_congr fun A hA ↦ exists_congr fun B ↦ and_congr_right fun hB ↦ ?_
  have hsymm_meas : MeasurableSet (((Set.univ : Set Y) ×ˢ A) ∆ (B ×ˢ (Set.univ : Set X))) :=
    (MeasurableSet.univ.prod hA).symmDiff (hB.prod MeasurableSet.univ)
  rw [Measure.map_apply measurable_swap hsymm_meas]
  have hpre : Prod.swap ⁻¹' (((Set.univ : Set Y) ×ˢ A) ∆ (B ×ˢ (Set.univ : Set X))) =
      (A ×ˢ (Set.univ : Set Y)) ∆ ((Set.univ : Set X) ×ˢ B) := by
    ext ⟨x, y⟩
    simp [mem_symmDiff]
  rw [hpre]

/-- **Symmetric De la Rue factor–joining characterization.** When `X` is standard Borel, `T` is
measurable, and `S` preserves `ν`, `(T, μ)` is an almost-everywhere measurable factor of `(S, ν)`
if and only if there exists `lam ∈ joinings T S μ ν` such that `mX.prod ⊥` is contained modulo
`lam` in `⊥.prod mY`. -/
theorem isMeasureFactor_snd_iff_exists_isJoining_isSubsigmaModZero
    {X : Type u} {Y : Type v} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [StandardBorelSpace X] {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : Measurable T) (hS : MeasurePreserving S ν ν) :
    IsMeasureFactor S ν T μ ↔
      ∃ lam ∈ joinings T S μ ν,
        IsSubsigmaModZero (mX.prod (⊥ : MeasurableSpace Y)) ((⊥ : MeasurableSpace X).prod mY)
          lam := by
  rw [isMeasureFactor_iff_exists_isJoining_isSubsigmaModZero hS hT]
  have hbij := bijOn_map_swap_joinings (μ := μ) (ν := ν) hT hS.measurable
  have hbij' := bijOn_map_swap_joinings (μ := ν) (ν := μ) hS.measurable hT
  constructor
  · rintro ⟨ρ, hρ_mem, hρ_sub⟩
    refine ⟨ρ.map Prod.swap, hbij'.mapsTo hρ_mem, ?_⟩
    rw [← isSubsigmaModZero_map_swap_iff]
    have hswap : (ρ.map Prod.swap).map Prod.swap = ρ := by
      rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
    rwa [hswap]
  · rintro ⟨lam, hlam_mem, hlam_sub⟩
    exact ⟨lam.map Prod.swap, hbij.mapsTo hlam_mem,
      (isSubsigmaModZero_map_swap_iff lam).mpr hlam_sub⟩

end FactorJoiningCharacterization

/-! ### 4. Indexed and countable joinings -/

section IndexedJoinings

/-- An **indexed joining** (or **countable joining** when `I` is countable) of a family of
systems `(X i, μ i, T i)` (`i : I`) is a probability measure `ν` on `∀ i, X i` with coordinate
marginals `μ i` and invariance under `ω ↦ fun i ↦ T i (ω i)`. -/
def IsIndexedJoining {I : Type v} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    (T : ∀ i, X i → X i) (μ : ∀ i, Measure (X i)) (ν : Measure (∀ i, X i)) : Prop :=
  IsProbabilityMeasure ν ∧
    (∀ i, ν.map (Function.eval i) = μ i) ∧ ν.map (fun ω i ↦ T i (ω i)) = ν

/-- Definitional unfolding of `IsIndexedJoining`. -/
theorem isIndexedJoining_def {I : Type v} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    (T : ∀ i, X i → X i) (μ : ∀ i, Measure (X i)) (ν : Measure (∀ i, X i)) :
    IsIndexedJoining T μ ν =
      (IsProbabilityMeasure ν ∧
        (∀ i, ν.map (Function.eval i) = μ i) ∧ ν.map (fun ω i ↦ T i (ω i)) = ν) := by rfl

/-- Characterization of `IsIndexedJoining` by probability, marginals, and invariance. -/
@[simp, grind =]
theorem isIndexedJoining_iff {I : Type v} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)} {ν : Measure (∀ i, X i)} :
    IsIndexedJoining T μ ν ↔
      IsProbabilityMeasure ν ∧
        (∀ i, ν.map (Function.eval i) = μ i) ∧ ν.map (fun ω i ↦ T i (ω i)) = ν := by rfl

/-- The set `J((μ i)_{i ∈ I})` of all indexed joinings of `(T i, μ i)` (`i : I`). -/
def indexedJoinings {I : Type v} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    (T : ∀ i, X i → X i) (μ : ∀ i, Measure (X i)) : Set (Measure (∀ i, X i)) :=
  {ν | IsIndexedJoining T μ ν}

/-- Definitional unfolding of `indexedJoinings`. -/
theorem indexedJoinings_def {I : Type v} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    (T : ∀ i, X i → X i) (μ : ∀ i, Measure (X i)) :
    indexedJoinings T μ = {ν | IsIndexedJoining T μ ν} := by rfl

/-- Membership characterization for `indexedJoinings`. -/
@[simp, grind =]
theorem mem_indexedJoinings_iff {I : Type v} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)} {ν : Measure (∀ i, X i)} :
    ν ∈ indexedJoinings T μ ↔ IsIndexedJoining T μ ν := by rfl

/-- The subset `Jᵉ((μ i)_{i ∈ I})` of ergodic indexed joinings. -/
def ergodicIndexedJoinings {I : Type v} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    (T : ∀ i, X i → X i) (μ : ∀ i, Measure (X i)) : Set (Measure (∀ i, X i)) :=
  {ν | IsIndexedJoining T μ ν ∧ Ergodic (fun ω i ↦ T i (ω i)) ν}

/-- Definitional unfolding of `ergodicIndexedJoinings`. -/
theorem ergodicIndexedJoinings_def {I : Type v} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    (T : ∀ i, X i → X i) (μ : ∀ i, Measure (X i)) :
    ergodicIndexedJoinings T μ =
      {ν | IsIndexedJoining T μ ν ∧ Ergodic (fun ω i ↦ T i (ω i)) ν} := by rfl

/-- Membership characterization for `ergodicIndexedJoinings`. -/
@[simp, grind =]
theorem mem_ergodicIndexedJoinings_iff {I : Type v} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)} {ν : Measure (∀ i, X i)} :
    ν ∈ ergodicIndexedJoinings T μ ↔
      IsIndexedJoining T μ ν ∧ Ergodic (fun ω i ↦ T i (ω i)) ν := by rfl

/-- Every ergodic indexed joining is an indexed joining. -/
theorem ergodicIndexedJoinings_subset_indexedJoinings {I : Type v} {X : I → Type u}
    [∀ i, MeasurableSpace (X i)] (T : ∀ i, X i → X i) (μ : ∀ i, Measure (X i)) :
    ergodicIndexedJoinings T μ ⊆ indexedJoinings T μ := fun _ h ↦ h.1

namespace IsIndexedJoining

variable {I : Type v} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
  {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)} {ν : Measure (∀ i, X i)}

/-- Every indexed joining is a probability measure. -/
theorem isProbabilityMeasure (h : IsIndexedJoining T μ ν) : IsProbabilityMeasure ν := h.1

/-- The `i`-th coordinate marginal of an indexed joining `ν` is `μ i`. -/
theorem map_eval (h : IsIndexedJoining T μ ν) (i : I) : ν.map (Function.eval i) = μ i := h.2.1 i

/-- An indexed joining `ν` is invariant under the product map `ω ↦ fun i ↦ T i (ω i)`. -/
theorem map_pi (h : IsIndexedJoining T μ ν) : ν.map (fun ω i ↦ T i (ω i)) = ν := h.2.2

/-- Each coordinate evaluation `Function.eval i` is measure-preserving from `ν` to `μ i`. -/
theorem measurePreserving_eval (h : IsIndexedJoining T μ ν) (i : I) :
    MeasurePreserving (Function.eval i) ν (μ i) := ⟨measurable_pi_apply i, h.map_eval i⟩

/-- When every `T i` is measurable, `ω ↦ fun i ↦ T i (ω i)` preserves `ν`. -/
theorem measurePreserving_pi (h : IsIndexedJoining T μ ν) (hT : ∀ i, Measurable (T i)) :
    MeasurePreserving (fun ω i ↦ T i (ω i)) ν ν :=
  ⟨measurable_pi_iff.mpr fun i ↦ (hT i).comp (measurable_pi_apply i), h.map_pi⟩

/-- Each coordinate `(T i, μ i)` is an almost-everywhere measurable factor of `ν`. -/
theorem isMeasureFactor_eval (h : IsIndexedJoining T μ ν) (i : I) :
    IsMeasureFactor (fun ω j ↦ T j (ω j)) ν (T i) (μ i) :=
  ⟨Function.eval i, h.measurePreserving_eval i, EventuallyEq.rfl⟩

/-- If `ν ∈ ergodicIndexedJoinings T μ` and `T i` is measurable, then `(T i, μ i)` is ergodic. -/
theorem ergodic_coord (h : ν ∈ ergodicIndexedJoinings T μ) {i : I} (hTi : Measurable (T i)) :
    Ergodic (T i) (μ i) := (h.1.isMeasureFactor_eval i).ergodic h.2 hTi

end IsIndexedJoining

/-- **Independent product joining.** Kolmogorov's product probability measure `Measure.infinitePi μ`
is an indexed joining whenever each `T i` preserves the probability measure `μ i`. -/
theorem MeasurePreserving.isIndexedJoining_infinitePi {I : Type v} {X : I → Type u}
    [∀ i, MeasurableSpace (X i)] {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] (hT : ∀ i, MeasurePreserving (T i) (μ i) (μ i)) :
    IsIndexedJoining T μ (Measure.infinitePi μ) := by
  refine ⟨inferInstance, fun i ↦ Measure.infinitePi_map_eval μ i, ?_⟩
  rw [Measure.infinitePi_map_pi μ fun i ↦ (hT i).measurable]
  congr; funext i; exact (hT i).map_eq

/-- `Measure.infinitePi μ` belongs to `indexedJoinings T μ` for probability-preserving `T i`. -/
theorem MeasurePreserving.infinitePi_mem_indexedJoinings {I : Type v} {X : I → Type u}
    [∀ i, MeasurableSpace (X i)] {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] (hT : ∀ i, MeasurePreserving (T i) (μ i) (μ i)) :
    Measure.infinitePi μ ∈ indexedJoinings T μ := MeasurePreserving.isIndexedJoining_infinitePi hT

/-- Canonical measurable equivalence `(∀ b : Bool, X b) ≃ᵐ X false × X true`. -/
@[expose] def piBoolMeasurableEquiv (X : Bool → Type u) [∀ b, MeasurableSpace (X b)] :
    (∀ b : Bool, X b) ≃ᵐ X false × X true where
  toFun ω := (ω false, ω true)
  invFun p b := Bool.rec p.1 p.2 b
  left_inv ω := funext fun b ↦ by cases b <;> rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  measurable_invFun := measurable_pi_iff.mpr fun b ↦ by
    cases b <;> [exact measurable_fst; exact measurable_snd]

/-- Definitional unfolding of `piBoolMeasurableEquiv`. -/
theorem piBoolMeasurableEquiv_def (X : Bool → Type u) [∀ b, MeasurableSpace (X b)]
    (ω : ∀ b : Bool, X b) : piBoolMeasurableEquiv X ω = (ω false, ω true) := rfl

/-- Evaluation of `piBoolMeasurableEquiv` on `ω`. -/
@[simp, grind =]
theorem piBoolMeasurableEquiv_apply (X : Bool → Type u) [∀ b, MeasurableSpace (X b)]
    (ω : ∀ b : Bool, X b) : piBoolMeasurableEquiv X ω = (ω false, ω true) := rfl

/-- Evaluation of `(piBoolMeasurableEquiv X).symm` at `false`. -/
@[simp, grind =]
theorem piBoolMeasurableEquiv_symm_apply_false (X : Bool → Type u) [∀ b, MeasurableSpace (X b)]
    (p : X false × X true) : (piBoolMeasurableEquiv X).symm p false = p.1 := rfl

/-- Evaluation of `(piBoolMeasurableEquiv X).symm` at `true`. -/
@[simp, grind =]
theorem piBoolMeasurableEquiv_symm_apply_true (X : Bool → Type u) [∀ b, MeasurableSpace (X b)]
    (p : X false × X true) : (piBoolMeasurableEquiv X).symm p true = p.2 := rfl

private lemma isIndexedJoining_measurableEquiv_prod_iff {I : Type v} {X : I → Type u}
    [∀ i, MeasurableSpace (X i)] {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)}
    {ν : Measure (∀ i, X i)} {i₀ i₁ : I} (hT : ∀ i, Measurable (T i))
    (hcases : ∀ i, i = i₀ ∨ i = i₁) (e : (∀ i, X i) ≃ᵐ X i₀ × X i₁)
    (hfst_e : Prod.fst ∘ e = Function.eval i₀) (hsnd_e : Prod.snd ∘ e = Function.eval i₁)
    (hcomm : Prod.map (T i₀) (T i₁) ∘ e = e ∘ fun ω i ↦ T i (ω i)) :
    IsIndexedJoining T μ ν ↔ IsJoining (T i₀) (T i₁) (μ i₀) (μ i₁) (ν.map e) := by
  let TI : (∀ i, X i) → (∀ i, X i) := fun ω i ↦ T i (ω i)
  have hT_pi : Measurable TI :=
    measurable_pi_iff.mpr fun i ↦ (hT i).comp (measurable_pi_apply i)
  have hT_prod : Measurable (Prod.map (T i₀) (T i₁)) := (hT i₀).prodMap (hT i₁)
  rw [isIndexedJoining_iff, isJoining_iff]
  constructor
  · rintro ⟨hprob, hmarg, hinv⟩
    refine ⟨⟨by rw [Measure.map_apply e.measurable .univ]; simp⟩, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst e.measurable, hfst_e]
      exact hmarg i₀
    · rw [Measure.map_map measurable_snd e.measurable, hsnd_e]
      exact hmarg i₁
    · rw [Measure.map_map hT_prod e.measurable, hcomm,
        ← Measure.map_map e.measurable hT_pi, hinv]
  · rintro ⟨hprob_map, hfst, hsnd, hinv_map⟩
    have hprob : IsProbabilityMeasure ν := by
      rw [← e.map_symm_map (μ := ν)]
      exact ⟨by rw [Measure.map_apply e.symm.measurable .univ]; simp⟩
    refine ⟨hprob, fun i ↦ ?_, ?_⟩
    · rcases hcases i with rfl | rfl
      · rw [← hfst, Measure.map_map measurable_fst e.measurable, hfst_e]
      · rw [← hsnd, Measure.map_map measurable_snd e.measurable, hsnd_e]
    · apply e.map_measurableEquiv_injective
      calc
        (ν.map TI).map e = ν.map (e ∘ TI) := Measure.map_map e.measurable hT_pi
        _ = (ν.map e).map (Prod.map (T i₀) (T i₁)) := by
            rw [← hcomm, Measure.map_map hT_prod e.measurable]
        _ = ν.map e := hinv_map

/-- **Binary `Bool` bridge between `IsIndexedJoining` and `IsJoining`.** Over `Bool`, a measure `ν`
on `∀ b : Bool, X b` is an indexed joining if and only if its pushforward under
`piBoolMeasurableEquiv X` is a pairwise joining of `(T false, μ false)` and `(T true, μ true)`. -/
theorem isIndexedJoining_bool_iff {X : Bool → Type u} [∀ b, MeasurableSpace (X b)]
    {T : ∀ b, X b → X b} {μ : ∀ b, Measure (X b)} {ν : Measure (∀ b : Bool, X b)}
    (hT : ∀ b, Measurable (T b)) :
    IsIndexedJoining T μ ν ↔
      IsJoining (T false) (T true) (μ false) (μ true) (ν.map (piBoolMeasurableEquiv X)) :=
  isIndexedJoining_measurableEquiv_prod_iff hT (fun b ↦ by cases b <;> simp)
    (piBoolMeasurableEquiv X) rfl rfl rfl

/-- **Binary `Fin 2` bridge between `IsIndexedJoining` and `IsJoining`.** Over `Fin 2`, a measure
`ν` on `∀ i : Fin 2, X i` is an indexed joining if and only if its pushforward under
`MeasurableEquiv.piFinTwo X` is a pairwise joining of `(T 0, μ 0)` and `(T 1, μ 1)`. -/
theorem isIndexedJoining_fin_two_iff {X : Fin 2 → Type u} [∀ i, MeasurableSpace (X i)]
    {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)} {ν : Measure (∀ i : Fin 2, X i)}
    (hT : ∀ i, Measurable (T i)) :
    IsIndexedJoining T μ ν ↔
      IsJoining (T 0) (T 1) (μ 0) (μ 1) (ν.map (MeasurableEquiv.piFinTwo X)) :=
  isIndexedJoining_measurableEquiv_prod_iff hT (fun i ↦ by fin_cases i <;> simp)
    (MeasurableEquiv.piFinTwo X) rfl rfl rfl

private def castCoord {I : Type v} (X : I → Type u) {k i : I} (h : k = i) (x : X k) : X i := h ▸ x

private lemma measurable_castCoord {I : Type v} (X : I → Type u) [∀ i, MeasurableSpace (X i)]
    {k i : I} (h : k = i) : Measurable (castCoord X h) := by cases h; exact measurable_id

private lemma castCoord_apply_eval {I : Type v} (X : I → Type u) {k i : I} (h : k = i)
    (ω : ∀ i, X i) : castCoord X h (ω k) = ω i := by cases h; rfl

private lemma castCoord_map {I : Type v} (X : I → Type u) (T : ∀ i, X i → X i)
    {k i : I} (h : k = i) (x : X k) : castCoord X h (T k x) = T i (castCoord X h x) := by
  cases h; rfl

namespace IsIndexedJoining

/-- **Reindexing of indexed joinings.** Pulling an `I`-indexed joining `ν` along `f : J → I`
produces a `J`-indexed joining of `(T (f j), μ (f j))`. -/
theorem reindex {I : Type v} {J : Type w} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)} {ν : Measure (∀ i, X i)}
    (hν : IsIndexedJoining T μ ν) (hT : ∀ i, Measurable (T i)) (f : J → I) :
    IsIndexedJoining (fun j ↦ T (f j)) (fun j ↦ μ (f j)) (ν.map fun ω j ↦ ω (f j)) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let q : (∀ i, X i) → (∀ j, X (f j)) := fun ω j ↦ ω (f j)
  let TI : (∀ i, X i) → (∀ i, X i) := fun ω i ↦ T i (ω i)
  let TJ : (∀ j, X (f j)) → (∀ j, X (f j)) := fun z j ↦ T (f j) (z j)
  have hq : Measurable q := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (f j)
  have hTI : Measurable TI := measurable_pi_iff.mpr fun i ↦ (hT i).comp (measurable_pi_apply i)
  have hTJ : Measurable TJ :=
    measurable_pi_iff.mpr fun j ↦ (hT (f j)).comp (measurable_pi_apply j)
  refine ⟨⟨by rw [Measure.map_apply hq .univ]; simp⟩, fun j ↦ ?_, ?_⟩
  · rw [Measure.map_map (measurable_pi_apply j) hq]
    exact hν.map_eval (f j)
  · rw [Measure.map_map hTJ hq]
    change ν.map (q ∘ TI) = ν.map q
    rw [← Measure.map_map hq hTI, hν.map_pi]

/-- **Factor recovery under a right inverse.** If `f : J → I` admits a right inverse `g : I → J`
(`∀ i, f (g i) = i`), then for any measure `ν` on `∀ i, X i`, the section projection
`z ↦ fun i ↦ hfg i ▸ z (g i)` exhibits `(∀ i, X i, ν)` as an almost-everywhere measurable factor
of the reindexed product `(∀ j, X (f j), ν.map fun ω j ↦ ω (f j))`. -/
theorem isMeasureFactor_of_rightInverse {I : Type v} {J : Type w} {X : I → Type u}
    [∀ i, MeasurableSpace (X i)] (T : ∀ i, X i → X i) (ν : Measure (∀ i, X i))
    {f : J → I} {g : I → J} (hfg : ∀ i, f (g i) = i) :
    IsMeasureFactor (fun (z : ∀ j, X (f j)) j ↦ T (f j) (z j))
      (ν.map fun ω j ↦ ω (f j)) (fun ω i ↦ T i (ω i)) ν := by
  let q : (∀ i, X i) → (∀ j, X (f j)) := fun ω j ↦ ω (f j)
  have hq : Measurable q := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (f j)
  let proj : (∀ j, X (f j)) → (∀ i, X i) := fun z i ↦ hfg i ▸ z (g i)
  have hproj_eq : proj = fun z i ↦ castCoord X (hfg i) (z (g i)) := rfl
  have hproj_meas : Measurable proj := by
    rw [hproj_eq]
    exact measurable_pi_iff.mpr fun i ↦
      (measurable_castCoord X (hfg i)).comp (measurable_pi_apply (g i))
  have hcomp_id : proj ∘ q = id := by
    funext ω i
    exact castCoord_apply_eval X (hfg i) ω
  have hmp : MeasurePreserving proj (ν.map q) ν := by
    refine ⟨hproj_meas, ?_⟩
    rw [Measure.map_map hproj_meas hq, hcomp_id, Measure.map_id]
  have hsemi : proj ∘ (fun (z : ∀ j, X (f j)) j ↦ T (f j) (z j)) =
      (fun ω i ↦ T i (ω i)) ∘ proj := by
    funext z i
    exact castCoord_map X T (hfg i) (z (g i))
  exact ⟨proj, hmp, EventuallyEq.of_eq hsemi⟩

/-- **Surjective reindexing and factor recovery.** If `f : J → I` is surjective and every `T i` is
measurable, pulling an `I`-indexed joining `ν` along `f` yields a `J`-indexed joining that has
`(∀ i, X i, ν)` as an almost-everywhere measurable factor. -/
theorem exists_indexedJoining_and_isMeasureFactor_of_surjective
    {I : Type v} {J : Type w} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)} {ν : Measure (∀ i, X i)}
    (hν : IsIndexedJoining T μ ν) (hT : ∀ i, Measurable (T i))
    {f : J → I} (hf : Function.Surjective f) :
    (ν.map fun ω j ↦ ω (f j)) ∈ indexedJoinings (fun j ↦ T (f j)) (fun j ↦ μ (f j)) ∧
      IsMeasureFactor (fun (z : ∀ j, X (f j)) j ↦ T (f j) (z j))
        (ν.map fun ω j ↦ ω (f j)) (fun ω i ↦ T i (ω i)) ν :=
  ⟨hν.reindex hT f, isMeasureFactor_of_rightInverse T ν (Function.surjInv_eq hf)⟩

end IsIndexedJoining

end IndexedJoinings

/-! ### 5. Concrete separation witnesses on `Bool` -/

section Witnesses

/-- On `(Bool, uniformBoolMeasure, Bool.not)`, the diagonal joining `(b ↦ (b, b))_* μ` belongs to
`joinings Bool.not Bool.not uniformBoolMeasure uniformBoolMeasure` and satisfies De la Rue's
mod-$0$ sub-$\sigma$-algebra inclusion. -/
theorem isSubsigmaModZero_diag_uniformBoolMeasure :
    uniformBoolMeasure.map (fun b : Bool ↦ (b, b)) ∈
        joinings Bool.not Bool.not uniformBoolMeasure uniformBoolMeasure ∧
      IsSubsigmaModZero ((⊥ : MeasurableSpace Bool).prod (inferInstance : MeasurableSpace Bool))
        ((inferInstance : MeasurableSpace Bool).prod (⊥ : MeasurableSpace Bool))
        (uniformBoolMeasure.map fun b : Bool ↦ (b, b)) := by
  refine ⟨mem_joinings_iff.mpr measurePreserving_not_uniformBoolMeasure.isJoining_map_diag, ?_⟩
  rw [isSubsigmaModZero_bot_prod_iff]
  intro B hB
  refine ⟨B, hB, ?_⟩
  have hdiag_meas : Measurable (fun b : Bool ↦ (b, b)) := measurable_id.prodMk measurable_id
  have hsymm_meas : MeasurableSet (((Set.univ : Set Bool) ×ˢ B) ∆ (B ×ˢ (Set.univ : Set Bool))) :=
    (MeasurableSet.univ.prod hB).symmDiff (hB.prod MeasurableSet.univ)
  rw [Measure.map_apply hdiag_meas hsymm_meas]
  have hpre : (fun b : Bool ↦ (b, b)) ⁻¹'
      (((Set.univ : Set Bool) ×ˢ B) ∆ (B ×ˢ (Set.univ : Set Bool))) = ∅ := by
    ext b
    simp [mem_symmDiff]
  rw [hpre, measure_empty]

/-- On `(Bool, uniformBoolMeasure, Bool.not)`, the independent product joining
`uniformBoolMeasure.prod uniformBoolMeasure` belongs to `joinings` yet fails De la Rue's mod-$0$
sub-$\sigma$-algebra inclusion. -/
theorem not_isSubsigmaModZero_prod_uniformBoolMeasure :
    uniformBoolMeasure.prod uniformBoolMeasure ∈
        joinings Bool.not Bool.not uniformBoolMeasure uniformBoolMeasure ∧
      ¬ IsSubsigmaModZero ((⊥ : MeasurableSpace Bool).prod (inferInstance : MeasurableSpace Bool))
        ((inferInstance : MeasurableSpace Bool).prod (⊥ : MeasurableSpace Bool))
        (uniformBoolMeasure.prod uniformBoolMeasure) := by
  refine ⟨mem_joinings_iff.mpr (measurePreserving_not_uniformBoolMeasure.isJoining_prod
      measurePreserving_not_uniformBoolMeasure), fun hsub ↦ ?_⟩
  obtain ⟨A, _, hzero⟩ :=
    isSubsigmaModZero_bot_prod_iff.mp hsub {true} (measurableSet_singleton true)
  by_cases hA : true ∈ A
  · have hsub_pt : ({true} : Set Bool) ×ˢ ({false} : Set Bool) ⊆
        ((Set.univ : Set Bool) ×ˢ {true}) ∆ (A ×ˢ (Set.univ : Set Bool)) := by
      rintro ⟨x, y⟩ ⟨rfl, rfl⟩; exact Or.inr ⟨⟨hA, trivial⟩, by simp⟩
    have hpt_zero := measure_mono_null hsub_pt hzero
    rw [Measure.prod_prod, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton] at hpt_zero
    norm_num at hpt_zero
  · have hsub_pt : ({true} : Set Bool) ×ˢ ({true} : Set Bool) ⊆
        ((Set.univ : Set Bool) ×ˢ {true}) ∆ (A ×ˢ (Set.univ : Set Bool)) := by
      rintro ⟨x, y⟩ ⟨rfl, rfl⟩; exact Or.inl ⟨⟨trivial, rfl⟩, fun h ↦ hA h.1⟩
    have hpt_zero := measure_mono_null hsub_pt hzero
    rw [Measure.prod_prod, uniformBoolMeasure_singleton] at hpt_zero
    norm_num at hpt_zero

/-- `(Bool.not, uniformBoolMeasure)` is not an almost-everywhere measurable factor of
`(id, Measure.dirac false)`, even though `joinings id Bool.not (Measure.dirac false)
uniformBoolMeasure` is nonempty. -/
theorem not_isMeasureFactor_id_dirac_not_uniformBoolMeasure :
    (Measure.dirac false).prod uniformBoolMeasure ∈
        joinings id Bool.not (Measure.dirac false) uniformBoolMeasure ∧
      ¬ IsMeasureFactor id (Measure.dirac false) Bool.not uniformBoolMeasure := by
  refine ⟨mem_joinings_iff.mpr ((MeasurePreserving.id (Measure.dirac false)).isJoining_prod
      measurePreserving_not_uniformBoolMeasure), ?_⟩
  rintro ⟨π, hπ, _⟩
  have hval : (Measure.map π (Measure.dirac false)) {true} = uniformBoolMeasure {true} :=
    congrArg (fun m : Measure Bool ↦ m {true}) hπ.map_eq
  rw [Measure.map_dirac' hπ.measurable, uniformBoolMeasure_singleton] at hval
  by_cases hb : π false = true
  · have h1 : (1 : ℝ≥0∞) = 2⁻¹ := by simpa [hb] using hval
    have hmul : (1 : ℝ≥0∞) * 2 = 2⁻¹ * 2 := congrArg (· * (2 : ℝ≥0∞)) h1
    rw [one_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hmul
    norm_num at hmul
  · have hbf : π false = false := by cases h : π false <;> simp_all
    have h0 : (0 : ℝ≥0∞) = 2⁻¹ := by simpa [hbf] using hval
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top h0.symm

/-- **Nontrivial factor–joining separation witnesses on `Bool`.** On the nontrivial space `Bool`,
there exist a non-degenerate probability measure `μ`, an ergodic transformation `T : Bool → Bool`,
and two joinings `lam₁, lam₂ ∈ joinings T T μ μ` such that `lam₁` satisfies De la Rue's mod-$0$
sub-$\sigma$-algebra inclusion (witnessing `IsMeasureFactor T μ T μ`) whereas `lam₂` fails it. -/
theorem exists_nontrivial_factorJoining_witnesses :
    ∃ (μ : Measure Bool) (T : Bool → Bool) (lam₁ lam₂ : Measure (Bool × Bool)),
      IsProbabilityMeasure μ ∧
        (∃ E : Set Bool, MeasurableSet E ∧ μ E ≠ 0 ∧ μ Eᶜ ≠ 0) ∧
        Ergodic T μ ∧ IsMeasureFactor T μ T μ ∧
        lam₁ ∈ joinings T T μ μ ∧ lam₂ ∈ joinings T T μ μ ∧
        IsSubsigmaModZero
          ((⊥ : MeasurableSpace Bool).prod (inferInstance : MeasurableSpace Bool))
          ((inferInstance : MeasurableSpace Bool).prod (⊥ : MeasurableSpace Bool)) lam₁ ∧
        ¬ IsSubsigmaModZero
          ((⊥ : MeasurableSpace Bool).prod (inferInstance : MeasurableSpace Bool))
          ((inferInstance : MeasurableSpace Bool).prod (⊥ : MeasurableSpace Bool)) lam₂ := by
  refine ⟨uniformBoolMeasure, Bool.not, uniformBoolMeasure.map (fun b : Bool ↦ (b, b)),
    uniformBoolMeasure.prod uniformBoolMeasure, inferInstance, ?_, ergodic_not_uniformBoolMeasure,
    IsMeasureFactor.refl Bool.not uniformBoolMeasure, isSubsigmaModZero_diag_uniformBoolMeasure.1,
    not_isSubsigmaModZero_prod_uniformBoolMeasure.1, isSubsigmaModZero_diag_uniformBoolMeasure.2,
    not_isSubsigmaModZero_prod_uniformBoolMeasure.2⟩
  refine ⟨{true}, measurableSet_singleton true, ?_, ?_⟩
  · rw [uniformBoolMeasure_singleton]; norm_num
  · have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
    rw [hcompl, uniformBoolMeasure_singleton]; norm_num

end Witnesses

end MeasureTheory
