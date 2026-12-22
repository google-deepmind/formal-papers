module

public import TauCeti.Analysis.BoxIntegral.Examples.GaugeFTC

/-!
# Box Variation of Additive Set Functions and the Saks–Henstock Inequality

This module develops the total variation theory of box-additive maps valued in seminormed additive
commutative groups, constructs the extended and real box-additive variation majorants, upgrades the
vector-valued Saks–Henstock lemma to absolute sum bounds for dual-paired and scalar box integrals,
and establishes the bounded-variation dichotomy between Bochner-integrable and conditionally
Henstock–Kurzweil-integrable primitives.

## Main declarations

* `BoxIntegral.BoxAdditiveMap.partitionVariation`: finite sum `∑ K ∈ π.boxes, ‖Φ K‖₊` of subbox
  seminorms of a box-additive map `Φ : ι →ᵇᵃ[I₀] E` over a prepartition `π`.
* `BoxIntegral.BoxAdditiveMap.eBoxVariation`: extended box variation
  `⨆ (π : Prepartition J) (_ : π.IsPartition), ↑(Φ.partitionVariation π)` in `ℝ≥0∞`.
* `BoxIntegral.BoxAdditiveMap.HasBoundedBoxVariation`: finiteness of `Φ.eBoxVariation J` for all
  subboxes `↑J ≤ I₀`.
* `BoxIntegral.BoxAdditiveMap.partitionVariation_le_of_le`: refinement monotonicity of partition
  variation across partitions below `I₀`.
* `BoxIntegral.BoxAdditiveMap.sum_eBoxVariation_boxes`,
  `BoxIntegral.BoxAdditiveMap.eBoxVariationMap`: exact finite-partition additivity of extended box
  variation and its bundled `ℝ≥0∞`-valued box-additive map.
* `BoxIntegral.BoxAdditiveMap.realBoxVariation`: the nonnegative `ℝ`-valued box-additive variation
  majorant under `HasBoundedBoxVariation`.
* `BoxIntegral.BoxAdditiveMap.eBoxVariation_toBoxAdditive`,
  `BoxIntegral.BoxAdditiveMap.hasBoundedBoxVariation_toBoxAdditive`,
  `BoxIntegral.BoxAdditiveMap.realBoxVariation_toBoxAdditive`: exact variation formulas for
  box-additive maps induced by locally finite measures.
* `BoxIntegral.Integrable.sum_abs_apply_sub_integral_le_of_memBaseSet`,
  `BoxIntegral.Integrable.sum_abs_sub_integral_le_of_memBaseSet`: dual and scalar absolute
  Saks–Henstock inequalities with constant `2`.
* `BoxIntegral.eBoxVariation_toBoxAdditive_le_setLIntegral`,
  `BoxIntegral.hasBoundedBoxVariation_toBoxAdditive_of_integrableOn`: `L¹` majoration and bounded
  box variation for indefinite non-Riemann box integrals of Bochner-integrable functions.
* `BoxIntegral.eBoxVariation_deriv_oscillatoryPrimitive_eq_top`,
  `BoxIntegral.not_hasBoundedBoxVariation_deriv_oscillatoryPrimitive`: infinite box variation of
  the conditional Henstock–Kurzweil primitive `t ↦ t² sin(t⁻²)` on `(0, 1]`.

## References

* Wei Liu, Muhammad Aamir Ali, Yanrong An, *New Interval Calculus with Application to Interval
  Differential Equations*, arXiv:2511.21696 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Finset Filter MeasureTheory
open scoped NNReal ENNReal Topology BoxIntegral

namespace BoxIntegral

namespace BoxAdditiveMap

/-! ### Partition variation, extended box variation, and bounded box variation -/

section Seminormed

variable {ι E : Type*} [SeminormedAddCommGroup E] {I₀ : WithTop (Box ι)}

/-- For a box-additive map `Φ : ι →ᵇᵃ[I₀] E` valued in a seminormed additive commutative group and
a prepartition `π` of a box `J`, `Φ.partitionVariation π` is `∑ K ∈ π.boxes, ‖Φ K‖₊`. -/
def partitionVariation (Φ : ι →ᵇᵃ[I₀] E) {J : Box ι} (π : Prepartition J) : ℝ≥0 :=
  ∑ K ∈ π.boxes, ‖Φ K‖₊

/-- Explicit finite-sum formula for `Φ.partitionVariation π`. -/
theorem partitionVariation_def (Φ : ι →ᵇᵃ[I₀] E) {J : Box ι} (π : Prepartition J) :
    Φ.partitionVariation π = ∑ K ∈ π.boxes, ‖Φ K‖₊ := by rfl

/-- Coercion of `Φ.partitionVariation π` to `ℝ` as `∑ K ∈ π.boxes, ‖Φ K‖`. -/
theorem coe_partitionVariation (Φ : ι →ᵇᵃ[I₀] E) {J : Box ι} (π : Prepartition J) :
    (Φ.partitionVariation π : ℝ) = ∑ K ∈ π.boxes, ‖Φ K‖ := by simp [partitionVariation]

/-- Partition variation over the empty prepartition `⊥` vanishes. -/
@[simp, grind =] theorem partitionVariation_bot (Φ : ι →ᵇᵃ[I₀] E) (J : Box ι) :
    Φ.partitionVariation (⊥ : Prepartition J) = 0 := by simp [partitionVariation]

/-- Partition variation over the trivial one-box partition `⊤` of `J` equals `‖Φ J‖₊`. -/
@[simp, grind =] theorem partitionVariation_top (Φ : ι →ᵇᵃ[I₀] E) (J : Box ι) :
    Φ.partitionVariation (⊤ : Prepartition J) = ‖Φ J‖₊ := by simp [partitionVariation]

/-- Partition variation over a singleton prepartition `Prepartition.single I J hJ` equals
`‖Φ J‖₊`. -/
@[simp, grind =] theorem partitionVariation_single (Φ : ι →ᵇᵃ[I₀] E) {I J : Box ι} (hJ : J ≤ I) :
    Φ.partitionVariation (Prepartition.single I J hJ) = ‖Φ J‖₊ := by simp [partitionVariation]

/-- Partition variation of the zero box-additive map vanishes on every prepartition. -/
@[simp, grind =] theorem partitionVariation_zero {J : Box ι} (π : Prepartition J) :
    (0 : ι →ᵇᵃ[I₀] E).partitionVariation π = 0 := by simp [partitionVariation]

/-- Partition variation is invariant under negation of the box-additive map. -/
@[simp, grind =] theorem partitionVariation_neg (Φ : ι →ᵇᵃ[I₀] E) {J : Box ι} (π : Prepartition J) :
    (-Φ).partitionVariation π = Φ.partitionVariation π := by simp [partitionVariation]

/-- Subadditivity of `partitionVariation` under addition of box-additive maps. -/
theorem partitionVariation_add_le (Φ Ψ : ι →ᵇᵃ[I₀] E) {J : Box ι} (π : Prepartition J) :
    (Φ + Ψ).partitionVariation π ≤ Φ.partitionVariation π + Ψ.partitionVariation π := by
  rw [partitionVariation, partitionVariation, partitionVariation, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun K _ ↦ nnNorm_add_le (Φ K) (Ψ K)

/-- Restricting the upper box bound leaves `partitionVariation` unchanged. -/
@[simp, grind =] theorem partitionVariation_restrict (Φ : ι →ᵇᵃ[I₀] E) (I : WithTop (Box ι))
    (hI : I ≤ I₀) {J : Box ι} (π : Prepartition J) :
    (Φ.restrict I hI).partitionVariation π = Φ.partitionVariation π := by rfl

/-- Over `π.biUnion πi`, partition variation decomposes as the sum of piece variations. -/
theorem partitionVariation_biUnion (Φ : ι →ᵇᵃ[I₀] E) {J : Box ι} (π : Prepartition J)
    (πi : ∀ K : Box ι, Prepartition K) :
    Φ.partitionVariation (π.biUnion πi) = ∑ K ∈ π.boxes, Φ.partitionVariation (πi K) := by
  simp [partitionVariation, Prepartition.sum_biUnion_boxes]

/-- Over a disjoint union of prepartitions, partition variation is additive. -/
theorem partitionVariation_disjUnion (Φ : ι →ᵇᵃ[I₀] E) {J : Box ι} {π₁ π₂ : Prepartition J}
    (h : Disjoint π₁.iUnion π₂.iUnion) :
    Φ.partitionVariation (π₁.disjUnion π₂ h) =
      Φ.partitionVariation π₁ + Φ.partitionVariation π₂ := by
  classical
  simp [partitionVariation, Prepartition.sum_disj_union_boxes h]

/-- For `Φ : ι →ᵇᵃ[I₀] E`, the extended box variation `Φ.eBoxVariation J` on a box `J` is the
supremum in `ℝ≥0∞` of `↑(Φ.partitionVariation π)` over all finite box partitions `π` of `J`. -/
def eBoxVariation (Φ : ι →ᵇᵃ[I₀] E) (J : Box ι) : ℝ≥0∞ :=
  ⨆ (π : Prepartition J) (_ : π.IsPartition), ↑(Φ.partitionVariation π)

/-- Explicit indexed supremum definition of `Φ.eBoxVariation J`. -/
theorem eBoxVariation_def (Φ : ι →ᵇᵃ[I₀] E) (J : Box ι) :
    Φ.eBoxVariation J =
      ⨆ (π : Prepartition J) (_ : π.IsPartition), ↑(Φ.partitionVariation π) := by rfl

/-- Every box partition `π` of `J` satisfies `↑(Φ.partitionVariation π) ≤ Φ.eBoxVariation J`. -/
theorem coe_partitionVariation_le_eBoxVariation (Φ : ι →ᵇᵃ[I₀] E) {J : Box ι}
    {π : Prepartition J} (hπ : π.IsPartition) :
    (Φ.partitionVariation π : ℝ≥0∞) ≤ Φ.eBoxVariation J :=
  le_iSup₂ (f := fun (π : Prepartition J) (_ : π.IsPartition) ↦ (Φ.partitionVariation π : ℝ≥0∞))
    π hπ

/-- On every box `J`, the extended norm `↑‖Φ J‖₊` is bounded above by `Φ.eBoxVariation J`. -/
theorem coe_nnnorm_apply_le_eBoxVariation (Φ : ι →ᵇᵃ[I₀] E) (J : Box ι) :
    (‖Φ J‖₊ : ℝ≥0∞) ≤ Φ.eBoxVariation J := by
  simpa only [partitionVariation_top] using
    Φ.coe_partitionVariation_le_eBoxVariation (Prepartition.isPartitionTop J)

/-- Extended box variation of `0` vanishes on every box. -/
@[simp, grind =] theorem eBoxVariation_zero (J : Box ι) :
    (0 : ι →ᵇᵃ[I₀] E).eBoxVariation J = 0 := by simp [eBoxVariation]

/-- Extended box variation is invariant under negation. -/
@[simp, grind =] theorem eBoxVariation_neg (Φ : ι →ᵇᵃ[I₀] E) (J : Box ι) :
    (-Φ).eBoxVariation J = Φ.eBoxVariation J := by simp [eBoxVariation]

/-- Subadditivity of extended box variation under addition of box-additive maps. -/
theorem eBoxVariation_add_le (Φ Ψ : ι →ᵇᵃ[I₀] E) (J : Box ι) :
    (Φ + Ψ).eBoxVariation J ≤ Φ.eBoxVariation J + Ψ.eBoxVariation J := by
  refine iSup₂_le fun π hπ ↦ ?_
  calc
    (((Φ + Ψ).partitionVariation π : ℝ≥0) : ℝ≥0∞)
      ≤ ↑(Φ.partitionVariation π + Ψ.partitionVariation π) :=
        ENNReal.coe_le_coe.2 (Φ.partitionVariation_add_le Ψ π)
    _ = ↑(Φ.partitionVariation π) + ↑(Ψ.partitionVariation π) := ENNReal.coe_add _ _
    _ ≤ Φ.eBoxVariation J + Ψ.eBoxVariation J :=
        add_le_add (Φ.coe_partitionVariation_le_eBoxVariation hπ)
          (Ψ.coe_partitionVariation_le_eBoxVariation hπ)

/-- Restricting the upper box bound leaves `eBoxVariation` unchanged. -/
@[simp, grind =] theorem eBoxVariation_restrict (Φ : ι →ᵇᵃ[I₀] E) (I : WithTop (Box ι))
    (hI : I ≤ I₀) (J : Box ι) : (Φ.restrict I hI).eBoxVariation J = Φ.eBoxVariation J := by rfl

/-- A box-additive map `Φ : ι →ᵇᵃ[I₀] E` has bounded box variation below `I₀` if `Φ.eBoxVariation J`
is finite (`≠ ⊤`) on every box `J` with `↑J ≤ I₀`. -/
def HasBoundedBoxVariation (Φ : ι →ᵇᵃ[I₀] E) : Prop :=
  ∀ J : Box ι, ↑J ≤ I₀ → Φ.eBoxVariation J ≠ ⊤

/-- Characterization of `HasBoundedBoxVariation` as finiteness of `Φ.eBoxVariation J` for every
`↑J ≤ I₀`. -/
@[simp, grind =] theorem hasBoundedBoxVariation_iff {Φ : ι →ᵇᵃ[I₀] E} :
    Φ.HasBoundedBoxVariation ↔ ∀ J : Box ι, ↑J ≤ I₀ → Φ.eBoxVariation J ≠ ⊤ := Iff.rfl

/-- The zero box-additive map has bounded box variation below any bound `I₀`. -/
theorem hasBoundedBoxVariation_zero : (0 : ι →ᵇᵃ[I₀] E).HasBoundedBoxVariation :=
  fun _ _ ↦ by simp

/-- Bounded box variation is preserved under negation. -/
theorem HasBoundedBoxVariation.neg {Φ : ι →ᵇᵃ[I₀] E} (hΦ : Φ.HasBoundedBoxVariation) :
    (-Φ).HasBoundedBoxVariation := fun J hJ ↦ by simpa only [eBoxVariation_neg] using hΦ J hJ

/-- Bounded box variation of `-Φ` is equivalent to bounded box variation of `Φ`. -/
theorem hasBoundedBoxVariation_neg_iff {Φ : ι →ᵇᵃ[I₀] E} :
    (-Φ).HasBoundedBoxVariation ↔ Φ.HasBoundedBoxVariation :=
  ⟨fun h ↦ neg_neg Φ ▸ h.neg, HasBoundedBoxVariation.neg⟩

/-- Bounded box variation is closed under addition of box-additive maps. -/
theorem HasBoundedBoxVariation.add {Φ Ψ : ι →ᵇᵃ[I₀] E} (hΦ : Φ.HasBoundedBoxVariation)
    (hΨ : Ψ.HasBoundedBoxVariation) : (Φ + Ψ).HasBoundedBoxVariation := fun J hJ ↦
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hΦ J hJ, hΨ J hJ⟩) (Φ.eBoxVariation_add_le Ψ J)

/-- Bounded box variation is closed under subtraction of box-additive maps. -/
theorem HasBoundedBoxVariation.sub {Φ Ψ : ι →ᵇᵃ[I₀] E} (hΦ : Φ.HasBoundedBoxVariation)
    (hΨ : Ψ.HasBoundedBoxVariation) : (Φ - Ψ).HasBoundedBoxVariation := by
  simpa only [sub_eq_add_neg] using hΦ.add hΨ.neg

/-- Restricting the upper box bound preserves bounded box variation. -/
theorem HasBoundedBoxVariation.restrict {Φ : ι →ᵇᵃ[I₀] E} (hΦ : Φ.HasBoundedBoxVariation)
    (I : WithTop (Box ι)) (hI : I ≤ I₀) : (Φ.restrict I hI).HasBoundedBoxVariation :=
  fun J hJ ↦ hΦ J (hJ.trans hI)

/-! ### Refinement monotonicity, finite-partition additivity, and the real variation majorant -/

/-- **Refinement monotonicity of partition variation**: if `↑J ≤ I₀`, `π₁` is a partition of `J`,
and `π₁ ≤ π₂` (`π₁` refines `π₂`), then `Φ.partitionVariation π₂ ≤ Φ.partitionVariation π₁`. -/
theorem partitionVariation_le_of_le (Φ : ι →ᵇᵃ[I₀] E) {J : Box ι} (hJ : ↑J ≤ I₀)
    {π₁ π₂ : Prepartition J} (h₁ : π₁.IsPartition) (hle : π₁ ≤ π₂) :
    Φ.partitionVariation π₂ ≤ Φ.partitionVariation π₁ := by
  rw [← inf_of_le_right hle, Prepartition.inf_def, Φ.partitionVariation_biUnion]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  have hKJ : K ≤ J := π₂.le_of_mem hK
  have hKI₀ : (K : WithTop (Box ι)) ≤ I₀ := (WithTop.coe_le_coe.2 hKJ).trans hJ
  rw [← Φ.sum_partition_boxes hKI₀ (h₁.restrict hKJ), partitionVariation]
  exact nnNorm_sum_le _ _

private lemma sum_iSup_partition (s : Finset (Box ι))
    (g : ∀ K : Box ι, {σ : Prepartition K // σ.IsPartition} → ℝ≥0∞) :
    (∑ K ∈ s, ⨆ σ : {σ : Prepartition K // σ.IsPartition}, g K σ) =
      ⨆ choice : ∀ K : Box ι, {σ : Prepartition K // σ.IsPartition},
        ∑ K ∈ s, g K (choice K) := by
  classical
  have hne : ∀ K : Box ι, Nonempty {σ : Prepartition K // σ.IsPartition} :=
    fun K ↦ ⟨⟨⊤, Prepartition.isPartitionTop K⟩⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert K₀ s hK₀ ih =>
    rw [Finset.sum_insert hK₀, ih, ENNReal.iSup_add]
    simp_rw [ENNReal.add_iSup]
    refine le_antisymm (iSup_le fun σ₀ ↦ iSup_le fun choice ↦ ?_) (iSup_le fun choice ↦ ?_)
    · refine le_iSup_of_le (Function.update choice K₀ σ₀) ?_
      rw [Finset.sum_insert hK₀, Function.update_self]
      gcongr with K hK
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hK hK₀)]
    · refine le_iSup_of_le (choice K₀) (le_iSup_of_le choice ?_)
      rw [Finset.sum_insert hK₀]

/-- **Exact finite-partition additivity of extended box variation**: for every box `J` with
`↑J ≤ I₀` and every finite box partition `π₀` of `J`,
`∑ K ∈ π₀.boxes, Φ.eBoxVariation K = Φ.eBoxVariation J`. -/
theorem sum_eBoxVariation_boxes (Φ : ι →ᵇᵃ[I₀] E) {J : Box ι} (hJ : ↑J ≤ I₀)
    {π₀ : Prepartition J} (hπ₀ : π₀.IsPartition) :
    ∑ K ∈ π₀.boxes, Φ.eBoxVariation K = Φ.eBoxVariation J := by
  refine le_antisymm ?_ ?_
  · have hsup : ∀ K : Box ι,
        Φ.eBoxVariation K =
          ⨆ σ : {σ : Prepartition K // σ.IsPartition}, ↑(Φ.partitionVariation σ.val) :=
      fun K ↦ by simp [eBoxVariation, iSup_subtype]
    rw [Finset.sum_congr rfl fun K _ ↦ hsup K, sum_iSup_partition]
    refine iSup_le fun choice ↦ ?_
    have hpart : (π₀.biUnion fun K ↦ (choice K).val).IsPartition :=
      hπ₀.biUnion fun K _ ↦ (choice K).property
    calc
      ∑ K ∈ π₀.boxes, (Φ.partitionVariation (choice K).val : ℝ≥0∞)
        = ↑(∑ K ∈ π₀.boxes, Φ.partitionVariation (choice K).val) := by push_cast; rfl
      _ = ↑(Φ.partitionVariation (π₀.biUnion fun K ↦ (choice K).val)) := by
          rw [Φ.partitionVariation_biUnion]
      _ ≤ Φ.eBoxVariation J := Φ.coe_partitionVariation_le_eBoxVariation hpart
  · refine iSup₂_le fun π hπ ↦ ?_
    calc
      (Φ.partitionVariation π : ℝ≥0∞)
        ≤ ↑(Φ.partitionVariation (π₀ ⊓ π)) :=
          ENNReal.coe_le_coe.2 (Φ.partitionVariation_le_of_le hJ (hπ₀.inf hπ) inf_le_right)
      _ = ∑ K ∈ π₀.boxes, ↑(Φ.partitionVariation (π.restrict K)) := by
          rw [Prepartition.inf_def, Φ.partitionVariation_biUnion]
          push_cast; rfl
      _ ≤ ∑ K ∈ π₀.boxes, Φ.eBoxVariation K :=
          Finset.sum_le_sum fun K hK ↦
            Φ.coe_partitionVariation_le_eBoxVariation (hπ.restrict (π₀.le_of_mem hK))

/-- The extended box variation of `Φ : ι →ᵇᵃ[I₀] E`, bundled as an `ℝ≥0∞`-valued box-additive map
below `I₀`. -/
def eBoxVariationMap (Φ : ι →ᵇᵃ[I₀] E) : ι →ᵇᵃ[I₀] ℝ≥0∞ where
  toFun := Φ.eBoxVariation
  sum_partition_boxes' _ hJ _ hπ := Φ.sum_eBoxVariation_boxes hJ hπ

/-- Underlying function of `Φ.eBoxVariationMap`. -/
theorem eBoxVariationMap_def (Φ : ι →ᵇᵃ[I₀] E) : ⇑Φ.eBoxVariationMap = Φ.eBoxVariation := by rfl

/-- Pointwise evaluation of `Φ.eBoxVariationMap` at a box `J`. -/
@[simp, grind =] theorem eBoxVariationMap_apply (Φ : ι →ᵇᵃ[I₀] E) (J : Box ι) :
    Φ.eBoxVariationMap J = Φ.eBoxVariation J := by rfl

/-- Binary hyperplane-split additivity of `Φ.eBoxVariation` below `I₀`. -/
theorem map_split_add_eBoxVariation (Φ : ι →ᵇᵃ[I₀] E) {J : Box ι} (hJ : ↑J ≤ I₀) (i : ι)
    (x : ℝ) :
    (J.splitLower i x).elim' 0 Φ.eBoxVariation + (J.splitUpper i x).elim' 0 Φ.eBoxVariation =
      Φ.eBoxVariation J :=
  Φ.eBoxVariationMap.map_split_add hJ i x

/-- Monotonicity of `eBoxVariation` on subboxes below `I₀` over a finite coordinate index type. -/
theorem eBoxVariation_mono [Finite ι] (Φ : ι →ᵇᵃ[I₀] E) {J₁ J₂ : Box ι} (h₁₂ : J₁ ≤ J₂)
    (h₂ : ↑J₂ ≤ I₀) : Φ.eBoxVariation J₁ ≤ Φ.eBoxVariation J₂ := by
  classical
  let π₁ := Prepartition.single J₂ J₁ h₁₂
  have hpart :
      (π₁.disjUnion π₁.compl (π₁.iUnion_compl.symm ▸ disjoint_sdiff_self_right)).IsPartition :=
    Prepartition.isPartitionDisjUnionOfEqDiff π₁.iUnion_compl
  rw [← Φ.sum_eBoxVariation_boxes h₂ hpart]
  refine Finset.single_le_sum (fun _ _ ↦ zero_le) ?_
  simp [π₁]

/-- For `Φ : ι →ᵇᵃ[I₀] E` with bounded box variation below `I₀`, `Φ.realBoxVariation hΦ` is the
nonnegative real-valued box-additive variation majorant `J ↦ (Φ.eBoxVariation J).toReal`. -/
def realBoxVariation {Φ : ι →ᵇᵃ[I₀] E} (hΦ : Φ.HasBoundedBoxVariation) : ι →ᵇᵃ[I₀] ℝ where
  toFun J := (Φ.eBoxVariation J).toReal
  sum_partition_boxes' J hJ π hπ := by
    rw [← ENNReal.toReal_sum fun K hK ↦ hΦ K ((WithTop.coe_le_coe.2 (π.le_of_mem hK)).trans hJ),
      Φ.sum_eBoxVariation_boxes hJ hπ]

/-- Pointwise evaluation of `Φ.realBoxVariation hΦ` at a box `J`. -/
@[simp, grind =] theorem realBoxVariation_apply {Φ : ι →ᵇᵃ[I₀] E} (hΦ : Φ.HasBoundedBoxVariation)
    (J : Box ι) : Φ.realBoxVariation hΦ J = (Φ.eBoxVariation J).toReal := by rfl

/-- The real box variation `Φ.realBoxVariation hΦ` is nonnegative on every box. -/
theorem realBoxVariation_nonneg {Φ : ι →ᵇᵃ[I₀] E} (hΦ : Φ.HasBoundedBoxVariation) (J : Box ι) :
    0 ≤ Φ.realBoxVariation hΦ J := ENNReal.toReal_nonneg

/-- **Real box variation majorant**: for every box `J` with `↑J ≤ I₀`,
`‖Φ J‖ ≤ Φ.realBoxVariation hΦ J`. -/
theorem norm_apply_le_realBoxVariation {Φ : ι →ᵇᵃ[I₀] E} (hΦ : Φ.HasBoundedBoxVariation)
    {J : Box ι} (hJ : ↑J ≤ I₀) : ‖Φ J‖ ≤ Φ.realBoxVariation hΦ J := by
  have hle := ENNReal.toReal_mono (hΦ J hJ) (Φ.coe_nnnorm_apply_le_eBoxVariation J)
  simpa only [ENNReal.coe_toReal, coe_nnNorm, realBoxVariation_apply] using hle

end Seminormed

/-! ### Nonnegative real box-additive maps and locally finite measures -/

section NonnegAndMeasure

variable {ι : Type*} {I₀ : WithTop (Box ι)}

/-- For `v : ι →ᵇᵃ[I₀] ℝ` nonnegative below `I₀`, every partition `π` of `J` (`↑J ≤ I₀`) has real
partition variation equal to `v J`. -/
theorem coe_partitionVariation_eq_of_nonneg {v : ι →ᵇᵃ[I₀] ℝ}
    (hv : ∀ J : Box ι, ↑J ≤ I₀ → 0 ≤ v J) {J : Box ι} (hJ : ↑J ≤ I₀) {π : Prepartition J}
    (hπ : π.IsPartition) : (v.partitionVariation π : ℝ) = v J := by
  rw [v.coe_partitionVariation]
  calc
    ∑ K ∈ π.boxes, ‖v K‖ = ∑ K ∈ π.boxes, v K :=
      Finset.sum_congr rfl fun K hK ↦
        Real.norm_of_nonneg (hv K ((WithTop.coe_le_coe.2 (π.le_of_mem hK)).trans hJ))
    _ = v J := v.sum_partition_boxes hJ hπ

/-- If `v : ι →ᵇᵃ[I₀] ℝ` is nonnegative below `I₀`, then `v.eBoxVariation J = ENNReal.ofReal (v J)`
for every `↑J ≤ I₀`. -/
theorem eBoxVariation_eq_ofReal_of_nonneg {v : ι →ᵇᵃ[I₀] ℝ}
    (hv : ∀ J : Box ι, ↑J ≤ I₀ → 0 ≤ v J) {J : Box ι} (hJ : ↑J ≤ I₀) :
    v.eBoxVariation J = ENNReal.ofReal (v J) := by
  have hterm : ∀ {π : Prepartition J}, π.IsPartition →
      (v.partitionVariation π : ℝ≥0∞) = ENNReal.ofReal (v J) := fun hπ ↦ by
    rw [← v.coe_partitionVariation_eq_of_nonneg hv hJ hπ, ENNReal.ofReal_coe_nnreal]
  refine le_antisymm (iSup₂_le fun π hπ ↦ (hterm hπ).le) ?_
  exact (hterm (Prepartition.isPartitionTop J)).symm.le.trans
    (v.coe_partitionVariation_le_eBoxVariation (Prepartition.isPartitionTop J))

/-- Any real box-additive map `v : ι →ᵇᵃ[I₀] ℝ` nonnegative below `I₀` has bounded variation. -/
theorem hasBoundedBoxVariation_of_nonneg {v : ι →ᵇᵃ[I₀] ℝ}
    (hv : ∀ J : Box ι, ↑J ≤ I₀ → 0 ≤ v J) : v.HasBoundedBoxVariation := fun J hJ ↦ by
  rw [v.eBoxVariation_eq_ofReal_of_nonneg hv hJ]
  exact ENNReal.ofReal_ne_top

/-- For `v : ι →ᵇᵃ[I₀] ℝ` nonnegative below `I₀`, its real variation agrees with `v` below `I₀`. -/
theorem realBoxVariation_apply_of_nonneg {v : ι →ᵇᵃ[I₀] ℝ}
    (hv : ∀ J : Box ι, ↑J ≤ I₀ → 0 ≤ v J) (hv' : v.HasBoundedBoxVariation) {J : Box ι}
    (hJ : ↑J ≤ I₀) : v.realBoxVariation hv' J = v J := by
  rw [realBoxVariation_apply, v.eBoxVariation_eq_ofReal_of_nonneg hv hJ,
    ENNReal.toReal_ofReal (hv J hJ)]

/-- Any global nonnegative real box-additive map `v : ι →ᵇᵃ ℝ` equals its real box variation. -/
theorem realBoxVariation_eq_self_of_nonneg {v : ι →ᵇᵃ ℝ} (hv : ∀ J : Box ι, 0 ≤ v J)
    (hv' : v.HasBoundedBoxVariation) : v.realBoxVariation hv' = v := by
  ext J
  exact v.realBoxVariation_apply_of_nonneg (fun K _ ↦ hv K) hv' le_top

/-- For a locally finite measure `μ` on `ι → ℝ`, `μ.toBoxAdditive.eBoxVariation J` equals
`ENNReal.ofReal (μ.real J)`. -/
theorem eBoxVariation_toBoxAdditive_eq_ofReal [Finite ι] (μ : Measure (ι → ℝ))
    [IsLocallyFiniteMeasure μ] (J : Box ι) :
    μ.toBoxAdditive.eBoxVariation J = ENNReal.ofReal (μ.real J) :=
  μ.toBoxAdditive.eBoxVariation_eq_ofReal_of_nonneg (fun _ _ ↦ measureReal_nonneg) le_top

/-- For a locally finite measure `μ` on `ι → ℝ`, `μ.toBoxAdditive.eBoxVariation J = μ J`. -/
@[simp, grind =] theorem eBoxVariation_toBoxAdditive [Finite ι] (μ : Measure (ι → ℝ))
    [IsLocallyFiniteMeasure μ] (J : Box ι) : μ.toBoxAdditive.eBoxVariation J = μ J := by
  rw [eBoxVariation_toBoxAdditive_eq_ofReal, measureReal_def,
    ENNReal.ofReal_toReal (J.measure_coe_lt_top μ).ne]

/-- For every locally finite measure `μ` on `ι → ℝ`, `μ.toBoxAdditive` has bounded box variation. -/
theorem hasBoundedBoxVariation_toBoxAdditive [Finite ι] (μ : Measure (ι → ℝ))
    [IsLocallyFiniteMeasure μ] : μ.toBoxAdditive.HasBoundedBoxVariation :=
  hasBoundedBoxVariation_of_nonneg fun _ _ ↦ measureReal_nonneg

/-- For every locally finite measure `μ` on `ι → ℝ`, the real box variation map of `μ.toBoxAdditive`
coincides with `μ.toBoxAdditive`. -/
@[simp, grind =] theorem realBoxVariation_toBoxAdditive [Finite ι] (μ : Measure (ι → ℝ))
    [IsLocallyFiniteMeasure μ] (hμ : μ.toBoxAdditive.HasBoundedBoxVariation) :
    μ.toBoxAdditive.realBoxVariation hμ = μ.toBoxAdditive :=
  realBoxVariation_eq_self_of_nonneg (fun _ ↦ measureReal_nonneg) hμ

end NonnegAndMeasure

end BoxAdditiveMap

/-! ### Dual and scalar absolute Saks–Henstock inequalities -/

namespace Integrable

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {I : Box ι} {l : IntegrationParams} {f : (ι → ℝ) → E} {vol : ι →ᵇᵃ E →L[ℝ] F}
  {c : ℝ≥0} {ε : ℝ} {π : TaggedPrepartition I}

/-- **Dual absolute Saks–Henstock inequality**: for any continuous linear functional
`φ : F →L[ℝ] ℝ` on a complete space `F` and any tagged prepartition `π` of `I` belonging to the
`l`-base set of `(c, h.convergenceR ε c)` (`ε > 0`),
`∑ J ∈ π.boxes, |φ (vol J (f (π.tag J)) - integral J l f vol)| ≤ 2 * ‖φ‖ * ε`. -/
theorem sum_abs_apply_sub_integral_le_of_memBaseSet (h : Integrable I l f vol) (h0 : 0 < ε)
    (hπ : l.MemBaseSet I c (h.convergenceR ε c) π) (φ : F →L[ℝ] ℝ) :
    ∑ J ∈ π.boxes, |φ (vol J (f (π.tag J)) - integral J l f vol)| ≤ 2 * ‖φ‖ * ε := by
  classical
  let Δ (J : Box ι) : F := vol J (f (π.tag J)) - integral J l f vol
  let p (J : Box ι) : Prop := 0 ≤ φ (Δ J)
  have hpart (q : Box ι → Prop) : |φ (∑ J ∈ (π.filter q).boxes, Δ J)| ≤ ‖φ‖ * ε := by
    have hsum : ∑ J ∈ (π.filter q).boxes, Δ J =
        integralSum f vol (π.filter q) - ∑ J ∈ (π.filter q).boxes, integral J l f vol := by
      simp [Δ, integralSum, Finset.sum_sub_distrib]
    calc
      |φ (∑ J ∈ (π.filter q).boxes, Δ J)|
        = ‖φ (∑ J ∈ (π.filter q).boxes, Δ J)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖∑ J ∈ (π.filter q).boxes, Δ J‖ := φ.le_opNorm _
      _ = ‖φ‖ * dist (integralSum f vol (π.filter q))
            (∑ J ∈ (π.filter q).boxes, integral J l f vol) := by rw [hsum, dist_eq_norm]
      _ ≤ ‖φ‖ * ε :=
          mul_le_mul_of_nonneg_left
            (h.dist_integralSum_sum_integral_le_of_memBaseSet h0 (hπ.filter q)) (norm_nonneg φ)
  rw [← Finset.sum_filter_add_sum_filter_not π.boxes p fun J ↦ |φ (Δ J)|]
  have hpos : (∑ J ∈ π.boxes with p J, |φ (Δ J)|) ≤ ‖φ‖ * ε := by
    have hboxes : {J ∈ π.boxes | p J} = (π.filter p).boxes := by ext; simp
    have heq : (∑ J ∈ π.boxes with p J, |φ (Δ J)|) = φ (∑ J ∈ (π.filter p).boxes, Δ J) := by
      rw [map_sum]
      exact Finset.sum_congr hboxes fun J hJ ↦ abs_of_nonneg (π.mem_filter.1 hJ).2
    exact heq.trans_le ((le_abs_self _).trans (hpart p))
  have hneg : (∑ J ∈ π.boxes with ¬p J, |φ (Δ J)|) ≤ ‖φ‖ * ε := by
    have hboxes : {J ∈ π.boxes | ¬p J} = (π.filter fun J ↦ ¬p J).boxes := by ext; simp
    have heq : (∑ J ∈ π.boxes with ¬p J, |φ (Δ J)|) =
        -φ (∑ J ∈ (π.filter fun J ↦ ¬p J).boxes, Δ J) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr hboxes fun J hJ ↦ abs_of_neg (lt_of_not_ge (π.mem_filter.1 hJ).2)
    exact heq.trans_le ((neg_le_abs _).trans (hpart fun J ↦ ¬p J))
  linarith

/-- **Scalar absolute Saks–Henstock inequality**: for a real-valued integrable box integral and any
tagged prepartition `π` of `I` in the `l`-base set of `(c, h.convergenceR ε c)` (`ε > 0`),
`∑ J ∈ π.boxes, |vol J (f (π.tag J)) - integral J l f vol| ≤ 2 * ε`. -/
theorem sum_abs_sub_integral_le_of_memBaseSet {vol : ι →ᵇᵃ E →L[ℝ] ℝ}
    (h : Integrable I l f vol) (h0 : 0 < ε)
    (hπ : l.MemBaseSet I c (h.convergenceR ε c) π) :
    ∑ J ∈ π.boxes, |vol J (f (π.tag J)) - integral J l f vol| ≤ 2 * ε := by
  simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.norm_id, mul_one] using
    h.sum_abs_apply_sub_integral_le_of_memBaseSet h0 hπ (ContinuousLinearMap.id ℝ ℝ)

end Integrable

/-! ### Bounded-variation dichotomy for Bochner vs. conditional Henstock–Kurzweil primitives -/

section IndefiniteVariation

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` is Bochner integrable on `I` with respect to a locally finite measure `μ`, then for
any non-Riemann integration parameter `l` (`l.bRiemann = false`) and any subbox `J ≤ I`, the
indefinite box integral `(hf.hasBoxIntegral l hl).integrable.toBoxAdditive` has extended box
variation bounded above by `∫⁻ x in J, ‖f x‖₊ ∂μ`. -/
theorem eBoxVariation_toBoxAdditive_le_setLIntegral [CompleteSpace E] {I : Box ι}
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ] {f : (ι → ℝ) → E}
    (hf : IntegrableOn f I μ) (l : IntegrationParams) (hl : l.bRiemann = false)
    {J : Box ι} (hJ : J ≤ I) :
    (hf.hasBoxIntegral l hl).integrable.toBoxAdditive.eBoxVariation J ≤
      ∫⁻ x in J, ‖f x‖₊ ∂μ := by
  refine iSup₂_le fun π hπ ↦ ?_
  rw [BoxAdditiveMap.partitionVariation_def]
  push_cast
  calc
    ∑ K ∈ π.boxes, (‖(hf.hasBoxIntegral l hl).integrable.toBoxAdditive K‖₊ : ℝ≥0∞)
      ≤ ∑ K ∈ π.boxes, ∫⁻ x in K, (‖f x‖₊ : ℝ≥0∞) ∂μ := by
        refine Finset.sum_le_sum fun K hK ↦ ?_
        have hKI : (K : Set (ι → ℝ)) ⊆ I := Box.coe_subset_coe.2 ((π.le_of_mem hK).trans hJ)
        have hintK : integral K l f μ.toBoxAdditive.toSMul = ∫ x in K, f x ∂μ :=
          ((hf.mono_set hKI).hasBoxIntegral l hl).integral_eq
        rw [Integrable.toBoxAdditive_apply, hintK, ← eNorm_eq_nnNorm]
        exact (eNorm_integral_le_lintegral_eNorm f).trans_eq
          (lintegral_congr fun x ↦ eNorm_eq_nnNorm (f x))
    _ = ∫⁻ x in ⋃ K ∈ π.boxes, (K : Set (ι → ℝ)), (‖f x‖₊ : ℝ≥0∞) ∂μ :=
        (lintegral_biUnion_finset π.pairwiseDisjoint fun K _ ↦ K.measurableSet_coe)
          (fun x ↦ (‖f x‖₊ : ℝ≥0∞)) |>.symm
    _ = ∫⁻ x in J, ‖f x‖₊ ∂μ := by rw [← Prepartition.iUnion_def', hπ.iUnion_eq]

/-- If `f` is Bochner integrable on `I` with respect to a locally finite measure `μ` and
`l.bRiemann = false`, then `(hf.hasBoxIntegral l hl).integrable.toBoxAdditive` has bounded box
variation below `I`. -/
theorem hasBoundedBoxVariation_toBoxAdditive_of_integrableOn [CompleteSpace E] {I : Box ι}
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ] {f : (ι → ℝ) → E}
    (hf : IntegrableOn f I μ) (l : IntegrationParams) (hl : l.bRiemann = false) :
    (hf.hasBoxIntegral l hl).integrable.toBoxAdditive.HasBoundedBoxVariation := by
  intro J hJ
  have hJI : J ≤ I := WithTop.coe_le_coe.1 hJ
  have hfin : (∫⁻ x in J, (‖f x‖₊ : ℝ≥0∞) ∂μ) < ⊤ := by
    have hfJ := hasFiniteIntegral_iff_eNorm.1
      (hf.mono_set (Box.coe_subset_coe.2 hJI)).hasFiniteIntegral
    simpa only [eNorm_eq_nnNorm] using hfJ
  exact ((eBoxVariation_toBoxAdditive_le_setLIntegral hf l hl hJI).trans_lt hfin).ne

end IndefiniteVariation

section SeparationWitnesses

/-- The indefinite Henstock–Kurzweil box-additive map of the constant integrand `1` on `(0, 1]`. -/
def unitConstBoxAdditive : Fin 1 →ᵇᵃ[TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one] ℝ :=
  (integrable_const (I := TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)
    (l := IntegrationParams.Henstock) (vol := BoxAdditiveMap.volume) (1 : ℝ)).toBoxAdditive

/-- Definitional presentation of `unitConstBoxAdditive` as the indefinite Henstock–Kurzweil box
integral of `1` on `(0, 1]`. -/
theorem unitConstBoxAdditive_def : unitConstBoxAdditive =
    (integrable_const (I := TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)
      (l := IntegrationParams.Henstock) (vol := BoxAdditiveMap.volume) (1 : ℝ)).toBoxAdditive := by
  rfl

/-- Evaluation of `unitConstBoxAdditive` at a one-dimensional box `J`. -/
@[simp, grind =] theorem unitConstBoxAdditive_apply (J : Box (Fin 1)) :
    unitConstBoxAdditive J = J.upper 0 - J.lower 0 := by
  simp [unitConstBoxAdditive, BoxAdditiveMap.volume_apply]

/-- The positive witness `unitConstBoxAdditive` is nonzero on `(0, 1]`. -/
theorem unitConstBoxAdditive_ne_zero : unitConstBoxAdditive ≠ 0 := by
  intro h
  have heval := DFunLike.congr_fun h (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)
  simp at heval

/-- On `(0, 1]`, `unitConstBoxAdditive` has extended box variation `1`. -/
@[simp] theorem eBoxVariation_unitConstBoxAdditive_unitInterval :
    unitConstBoxAdditive.eBoxVariation (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) = 1 := by
  have hnn : ∀ J : Box (Fin 1),
      (J : WithTop (Box (Fin 1))) ≤ TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one →
        0 ≤ unitConstBoxAdditive J := fun J _ ↦ by
    rw [unitConstBoxAdditive_apply]
    exact sub_nonneg.2 (J.lower_lt_upper 0).le
  rw [unitConstBoxAdditive.eBoxVariation_eq_ofReal_of_nonneg hnn le_rfl]
  simp

/-- The nonzero indefinite integral `unitConstBoxAdditive` has bounded box variation on `(0, 1]`. -/
theorem hasBoundedBoxVariation_unitConstBoxAdditive :
    unitConstBoxAdditive.HasBoundedBoxVariation := by
  have hf : IntegrableOn (fun _ : Fin 1 → ℝ ↦ (1 : ℝ))
      (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) volume :=
    (TauCeti.BoxIntegral.integrableOn_intervalBox_iff zero_lt_one).2 intervalIntegrable_const
  have heq : unitConstBoxAdditive =
      (hf.hasBoxIntegral IntegrationParams.Henstock rfl).integrable.toBoxAdditive := by
    ext J; rfl
  rw [heq]
  exact hasBoundedBoxVariation_toBoxAdditive_of_integrableOn hf IntegrationParams.Henstock rfl

/-- The space of real box-additive maps on `(0, 1] ⊆ ℝ¹` is nontrivial. -/
instance instNontrivialBoxAdditiveUnitInterval :
    Nontrivial (Fin 1 →ᵇᵃ[TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one] ℝ) :=
  ⟨⟨unitConstBoxAdditive, 0, unitConstBoxAdditive_ne_zero⟩⟩

/-- Non-vacuity witness: there exists a nonzero real box-additive map on `(0, 1]` with bounded box
variation. -/
theorem exists_ne_zero_hasBoundedBoxVariation_unitInterval :
    ∃ Φ : Fin 1 →ᵇᵃ[TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one] ℝ,
      Φ ≠ 0 ∧ Φ.HasBoundedBoxVariation :=
  ⟨unitConstBoxAdditive, unitConstBoxAdditive_ne_zero, hasBoundedBoxVariation_unitConstBoxAdditive⟩

/-- The oscillatory derivative `x ↦ deriv oscillatoryPrimitive (x 0)` is Henstock–Kurzweil box
integrable on `(0, 1]`. -/
theorem integrable_deriv_oscillatoryPrimitive :
    Integrable (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Henstock
      (fun x : Fin 1 → ℝ ↦ deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 0))
      BoxAdditiveMap.volume :=
  ((TauCeti.BoxIntegral.hasHenstockIntervalIntegral_iff_of_lt zero_lt_one).mp
    TauCeti.BoxIntegral.Examples.hasHenstockIntervalIntegral_deriv_oscillatoryPrimitive).integrable

private lemma eVariationOn_le_eBoxVariation_intervalBox {I₀ : WithTop (Box (Fin 1))} {a b : ℝ}
    (hab : a < b) (hI₀ : (TauCeti.BoxIntegral.intervalBox a b hab : WithTop (Box (Fin 1))) ≤ I₀)
    (Φ : Fin 1 →ᵇᵃ[I₀] ℝ) (F : ℝ → ℝ)
    (hΦ : ∀ c d (hcd : c < d), a ≤ c → d ≤ b →
      Φ (TauCeti.BoxIntegral.intervalBox c d hcd) = F d - F c) :
    eVariationOn F (Icc a b) ≤ Φ.eBoxVariation (TauCeti.BoxIntegral.intervalBox a b hab) := by
  classical
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  let I := TauCeti.BoxIntegral.intervalBox a b hab
  let pts : Finset (Fin 1 × ℝ) := (Finset.range (n + 1)).image fun i ↦ (0, u i)
  let π := Prepartition.splitMany I pts
  have hπ : π.IsPartition := Prepartition.isPartition_splitMany I pts
  have hult : ∀ i < n, u i < u (i + 1) := fun i hi ↦
    hu_mono (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (Nat.lt_succ_self i)
  let J : ∀ i (hi : i < n), Box (Fin 1) :=
    fun i hi ↦ TauCeti.BoxIntegral.intervalBox (u i) (u (i + 1)) (hult i hi)
  have hJI : ∀ i (hi : i < n), J i hi ≤ I := fun i hi ↦
    (TauCeti.BoxIntegral.intervalBox_le_intervalBox_iff hab (hult i hi)).2
      ⟨(hu_mem i (Set.mem_Iic.2 (by omega))).1, (hu_mem (i + 1) (Set.mem_Iic.2 (by omega))).2⟩
  let piece (i : ℕ) : Finset (Box (Fin 1)) :=
    if hi : i < n then π.boxes.filter (· ≤ J i hi) else ∅
  have hsub_piece : ∀ i ∈ Finset.range n, piece i ⊆ π.boxes := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    simp only [piece, dite_eq_left hi, Finset.filter_subset]
  have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint piece := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    change Disjoint (piece i) (piece j)
    rw [Finset.disjoint_left]
    intro K hKi hKj
    simp only [piece, dite_eq_left hi, dite_eq_left hj, Finset.mem_filter] at hKi hKj
    wlog hlt : i < j generalizing i j with H
    · exact H hj hi hij.symm hKj hKi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hK_lt : K.lower 0 < K.upper 0 := K.lower_lt_upper 0
    have h1 : K.upper 0 ≤ u (i + 1) := by
      simpa [J] using Box.monotone_upper hKi.2 0
    have h2 : u j ≤ K.lower 0 := by
      simpa [J] using Box.antitone_lower hKj.2 0
    have h3 : u (i + 1) ≤ u j := hu_mono.monotoneOn (Set.mem_Iic.2 (by omega))
      (Set.mem_Iic.2 (by omega)) (by omega)
    linarith
  have hle_piece : ∀ i ∈ Finset.range n,
      edist (F (u (i + 1))) (F (u i)) ≤ ∑ K ∈ piece i, (‖Φ K‖₊ : ℝ≥0∞) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hJ_I₀ : (J i hi : WithTop (Box (Fin 1))) ≤ I₀ :=
      (WithTop.coe_le_coe.2 (hJI i hi)).trans hI₀
    have hJ_eq : Φ (J i hi) = F (u (i + 1)) - F (u i) :=
      hΦ (u i) (u (i + 1)) (hult i hi)
        (hu_mem i (Set.mem_Iic.2 (by omega))).1 (hu_mem (i + 1) (Set.mem_Iic.2 (by omega))).2
    have hpart_J : (π.restrict (J i hi)).IsPartition := hπ.restrict (hJI i hi)
    have hboxes : (π.restrict (J i hi)).boxes = piece i := by
      ext K
      simp only [piece, dite_eq_left hi, Prepartition.mem_boxes, Prepartition.mem_restrict,
        Finset.mem_filter]
      constructor
      · rintro ⟨B, hB, hKB⟩
        have hB_le : B ≤ J i hi := by
          refine Prepartition.not_disjoint_imp_le_of_subset_of_mem_splitMany (I := I)
            (J := J i hi) (Js := B) (s := pts) ?_ hB ?_
          · intro k
            obtain rfl : k = 0 := Subsingleton.elim k 0
            simp only [J, TauCeti.BoxIntegral.intervalBox_lower,
              TauCeti.BoxIntegral.intervalBox_upper, Finset.insert_subset_iff,
              Finset.singleton_subset_iff, pts, Finset.mem_image, Finset.mem_range]
            exact ⟨⟨i, by omega, rfl⟩, ⟨i + 1, by omega, rfl⟩⟩
          · intro hdisjB
            rw [disjoint_iff.mp hdisjB] at hKB
            exact WithBot.coe_ne_bot hKB
        have hKB_eq : K = B := by
          rw [inf_of_le_right (WithBot.coe_le_coe.mpr hB_le)] at hKB
          exact WithBot.coe_injective hKB
        subst hKB_eq
        exact ⟨hB, hB_le⟩
      · rintro ⟨hK, hKJ⟩
        refine ⟨K, hK, (inf_of_le_right (WithBot.coe_le_coe.mpr hKJ)).symm⟩
    have hsum_J : Φ (J i hi) = ∑ K ∈ piece i, Φ K := by
      rw [← hboxes]
      exact (Φ.sum_partition_boxes hJ_I₀ hpart_J).symm
    rw [edist_dist, Real.dist_eq, ← hJ_eq, hsum_J, ← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]
    exact le_trans (ENNReal.coe_le_coe.mpr (nnNorm_sum_le _ _)) (by push_cast; rfl)
  calc
    ∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))
      ≤ ∑ i ∈ Finset.range n, ∑ K ∈ piece i, (‖Φ K‖₊ : ℝ≥0∞) := Finset.sum_le_sum hle_piece
    _ = ∑ K ∈ (Finset.range n).biUnion piece, (‖Φ K‖₊ : ℝ≥0∞) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ K ∈ π.boxes, (‖Φ K‖₊ : ℝ≥0∞) :=
        Finset.sum_le_sum_of_subset (Finset.biUnion_subset.mpr hsub_piece)
    _ = (Φ.partitionVariation π : ℝ≥0∞) := by simp [BoxAdditiveMap.partitionVariation]
    _ ≤ Φ.eBoxVariation I := Φ.coe_partitionVariation_le_eBoxVariation hπ

/-- On `I₁ = (0, 1] ⊆ ℝ¹`, the indefinite Henstock–Kurzweil box integral of the derivative of
`t ↦ t² sin(t⁻²)` has infinite extended box variation (`= ⊤`). -/
theorem eBoxVariation_deriv_oscillatoryPrimitive_eq_top
    (hf : Integrable (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Henstock
      (fun x : Fin 1 → ℝ ↦ deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 0))
      BoxAdditiveMap.volume) :
    hf.toBoxAdditive.eBoxVariation (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) = ⊤ := by
  have hΦ : ∀ c d (hcd : c < d), 0 ≤ c → d ≤ 1 →
      hf.toBoxAdditive (TauCeti.BoxIntegral.intervalBox c d hcd) =
        TauCeti.BoxIntegral.Examples.oscillatoryPrimitive d -
          TauCeti.BoxIntegral.Examples.oscillatoryPrimitive c := fun c d hcd _ _ ↦ by
    have hd (t : ℝ) : HasDerivAt TauCeti.BoxIntegral.Examples.oscillatoryPrimitive
        (deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive t) t :=
      (TauCeti.BoxIntegral.Examples.hasDerivAt_oscillatoryPrimitive t).differentiableAt.hasDerivAt
    have hc : Continuous TauCeti.BoxIntegral.Examples.oscillatoryPrimitive :=
      continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
    exact (TauCeti.BoxIntegral.hasIntegral_Henstock_of_hasDerivAt_off_countable hcd
      countable_empty hc.continuousOn fun t _ ↦ hd t).integral_eq
  have hle := eVariationOn_le_eBoxVariation_intervalBox zero_lt_one le_rfl hf.toBoxAdditive
    TauCeti.BoxIntegral.Examples.oscillatoryPrimitive hΦ
  by_contra hne
  exact TauCeti.BoxIntegral.Examples.not_boundedVariationOn_oscillatoryPrimitive
    (ne_top_of_le_ne_top hne hle)

/-- The indefinite Henstock–Kurzweil box integral of `deriv oscillatoryPrimitive` on `(0, 1]` does
not have bounded box variation. -/
theorem not_hasBoundedBoxVariation_deriv_oscillatoryPrimitive
    (hf : Integrable (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Henstock
      (fun x : Fin 1 → ℝ ↦ deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 0))
      BoxAdditiveMap.volume) :
    ¬hf.toBoxAdditive.HasBoundedBoxVariation :=
  fun hBV ↦ hBV _ le_rfl (eBoxVariation_deriv_oscillatoryPrimitive_eq_top hf)

/-- Non-tautology witness: there exists a real box-additive map on `(0, 1]` (arising from a
genuine Henstock–Kurzweil integrable derivative) that fails `HasBoundedBoxVariation`. -/
theorem exists_not_hasBoundedBoxVariation_unitInterval :
    ∃ Φ : Fin 1 →ᵇᵃ[TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one] ℝ,
      ¬Φ.HasBoundedBoxVariation :=
  ⟨integrable_deriv_oscillatoryPrimitive.toBoxAdditive,
    not_hasBoundedBoxVariation_deriv_oscillatoryPrimitive integrable_deriv_oscillatoryPrimitive⟩

end SeparationWitnesses

end BoxIntegral
