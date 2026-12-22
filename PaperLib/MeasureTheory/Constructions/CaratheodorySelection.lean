/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Constructions.CaratheodoryRoot
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection

/-!
# Carathéodory Maximum Attainment and Measurable Argmax Selection

For a Carathéodory real-valued objective `f : Ω → X → ℝ` on an arbitrary measurable space
`(Ω, ℱ)` and a nonempty compact metric space `X` (or a nonempty compact subset `K ⊆ X` of a
metric Borel space), this module establishes Borel measurability of the supremum value function
`ω ↦ sSup (Set.range (f ω))`, Effros measurability of the argmax correspondence
`ω ↦ {x : X | f ω x = caratheodorySup f ω}`, and existence of a globally measurable maximizer
selector `σ : Ω → X` satisfying `f ω x ≤ f ω (σ ω)` for all `ω : Ω` and `x : X`. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.caratheodorySup`: the supremum value function
  `ω ↦ sSup (Set.range (f ω))` of a real-valued objective.
* `PaperLib.MeasureTheory.caratheodoryArgmaxCorrespondence`: the argmax correspondence
  `ω ↦ {x : X | f ω x = caratheodorySup f ω}` of global maximizers.

## Main results

* `PaperLib.MeasureTheory.caratheodorySup_eq_iSup_dense`: countable dense reduction of the
  supremum of a fiberwise continuous objective on a nonempty compact space.
* `PaperLib.MeasureTheory.IsCaratheodoryMap.exists_max_eq_caratheodorySup`: everywhere
  attainment of the Carathéodory supremum on a nonempty compact space.
* `PaperLib.MeasureTheory.IsCaratheodoryMap.measurable_caratheodorySup`,
  `PaperLib.MeasureTheory.IsCaratheodoryMap.isEffrosMeasurable_caratheodoryArgmaxCorrespondence`:
  Borel measurability of the supremum value function and Effros measurability of the argmax
  correspondence without completeness assumptions on `(Ω, ℱ)`.
* `PaperLib.MeasureTheory.IsCaratheodoryMap.exists_measurable_argmax`,
  `PaperLib.MeasureTheory.exists_measurable_argmax_of_caratheodory`,
  `PaperLib.MeasureTheory.exists_measurable_mem_argmaxOn_of_caratheodory`: measurable argmax
  selection theorems on compact metric Borel spaces and compact subsets of metric Borel spaces.
* `PaperLib.MeasureTheory.exists_measurable_argmax_quadratic_Icc`,
  `PaperLib.MeasureTheory.sSup_dropAtOne_Icc`,
  `PaperLib.MeasureTheory.not_attained_sup_dropAtOne_Icc`: positive measurable selection witness
  and continuity-sharpness counterexample on `[0, 1]`.

## References

* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*, 3rd
  ed., Springer, Berlin, 2006, doi:10.1007/3-540-29587-9.
* K. Kuratowski and C. Ryll-Nardzewski, *A general theorem on selectors*, Bull. Acad. Polon. Sci.
  Sér. Sci. Math. Astronom. Phys. **13** (1965), 397–403, Zbl 0152.21403.
* D. H. Wagner, *Survey of measurable selection theorems*, SIAM J. Control Optim. **15** (1977),
  no. 5, 859–903, doi:10.1137/0315056.

## Tags

Carathéodory map, measurable selection, argmax correspondence, Effros measurability,
Kuratowski-Ryll-Nardzewski theorem
-/

open Filter MeasureTheory Set SetValuedMap TopologicalSpace

public section

namespace PaperLib

namespace MeasureTheory

section CaratheodorySelection

variable {Ω X : Type*}

/-- Given an objective `f : Ω → X → ℝ`, `PaperLib.MeasureTheory.caratheodorySup f ω` is the
supremum value `sSup (Set.range (f ω))`. -/
@[expose]
noncomputable def caratheodorySup (f : Ω → X → ℝ) (ω : Ω) : ℝ :=
  sSup (Set.range (f ω))

/-- Definitional formula for `PaperLib.MeasureTheory.caratheodorySup`. -/
lemma caratheodorySup_def (f : Ω → X → ℝ) :
    caratheodorySup f = fun ω ↦ sSup (Set.range (f ω)) :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.MeasureTheory.caratheodorySup`. -/
@[grind =]
lemma caratheodorySup_apply (f : Ω → X → ℝ) (ω : Ω) :
    caratheodorySup f ω = sSup (Set.range (f ω)) :=
  rfl

/-- Given an objective `f : Ω → X → ℝ`, `PaperLib.MeasureTheory.caratheodoryArgmaxCorrespondence`
is the set `{x : X | f ω x = caratheodorySup f ω}` of global maximizers at `ω`. -/
@[expose]
def caratheodoryArgmaxCorrespondence (f : Ω → X → ℝ) (ω : Ω) : Set X :=
  {x : X | f ω x = caratheodorySup f ω}

/-- Definitional formula for `PaperLib.MeasureTheory.caratheodoryArgmaxCorrespondence`. -/
lemma caratheodoryArgmaxCorrespondence_def (f : Ω → X → ℝ) :
    caratheodoryArgmaxCorrespondence f = fun ω ↦ {x : X | f ω x = caratheodorySup f ω} :=
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.caratheodoryArgmaxCorrespondence`. -/
@[simp, grind =]
lemma mem_caratheodoryArgmaxCorrespondence_iff (f : Ω → X → ℝ) (ω : Ω) (x : X) :
    x ∈ caratheodoryArgmaxCorrespondence f ω ↔ f ω x = caratheodorySup f ω :=
  Iff.rfl

/-- Countable dense reduction: on a nonempty compact space `X`, if `f ω` is continuous for each
`ω` and `d : ℕ → X` has dense range in `X`, then `caratheodorySup f ω = ⨆ n : ℕ, f ω (d n)`. -/
theorem caratheodorySup_eq_iSup_dense [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : Ω → X → ℝ} (hcont : ∀ ω, Continuous (f ω)) {d : ℕ → X} (hd : DenseRange d) (ω : Ω) :
    caratheodorySup f ω = ⨆ n : ℕ, f ω (d n) := by
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (hcont ω).continuousOn
  have hmax : ∀ x : X, f ω x ≤ f ω x₀ := fun x ↦ hx₀ (Set.mem_univ x)
  have hbdd_range : BddAbove (Set.range (f ω)) :=
    ⟨f ω x₀, by rintro _ ⟨x, rfl⟩; exact hmax x⟩
  have hbdd_seq : BddAbove (Set.range fun n : ℕ ↦ f ω (d n)) :=
    ⟨f ω x₀, by rintro _ ⟨n, rfl⟩; exact hmax (d n)⟩
  refine le_antisymm ?_ (ciSup_le fun n ↦ le_csSup hbdd_range ⟨d n, rfl⟩)
  refine csSup_le (Set.range_nonempty (f ω)) ?_
  rintro _ ⟨x, rfl⟩
  refine (hmax x).trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hU : IsOpen ((f ω) ⁻¹' Ioi (f ω x₀ - ε)) := isOpen_Ioi.preimage (hcont ω)
  obtain ⟨n, hn⟩ := hd.exists_mem_open hU ⟨x₀, sub_lt_self _ hε⟩
  exact sub_le_iff_le_add.mp (hn.le.trans (le_ciSup hbdd_seq n))

/-- On a compact space `X`, any Carathéodory objective `f : Ω → X → ℝ` attains
`caratheodorySup f ω` at every `ω : Ω`. -/
theorem IsCaratheodoryMap.exists_max_eq_caratheodorySup [MeasurableSpace Ω] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {f : Ω → X → ℝ} (hf : IsCaratheodoryMap f) (ω : Ω) :
    ∃ x : X, f ω x = caratheodorySup f ω ∧ ∀ y : X, f ω y ≤ f ω x := by
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (hf.continuous_apply ω).continuousOn
  have hmax : ∀ y : X, f ω y ≤ f ω x₀ := fun y ↦ hx₀ (Set.mem_univ y)
  have hbdd : BddAbove (Set.range (f ω)) := ⟨f ω x₀, by rintro _ ⟨y, rfl⟩; exact hmax y⟩
  have heq : f ω x₀ = caratheodorySup f ω :=
    le_antisymm (le_csSup hbdd ⟨x₀, rfl⟩)
      (csSup_le (Set.range_nonempty (f ω)) (by rintro _ ⟨y, rfl⟩; exact hmax y))
  exact ⟨x₀, heq, hmax⟩

/-- For a Carathéodory objective `f : Ω → X → ℝ`, the argmax set
`caratheodoryArgmaxCorrespondence f ω` is closed in `X` for every `ω : Ω`. -/
theorem IsCaratheodoryMap.isClosed_caratheodoryArgmaxCorrespondence [MeasurableSpace Ω]
    [TopologicalSpace X] {f : Ω → X → ℝ} (hf : IsCaratheodoryMap f) (ω : Ω) :
    IsClosed (caratheodoryArgmaxCorrespondence f ω) :=
  isClosed_singleton.preimage (hf.continuous_apply ω)

/-- **Measurability of the supremum value function**: for a Carathéodory objective
`f : Ω → X → ℝ` on an arbitrary measurable space `Ω` and a nonempty compact metrizable space `X`,
`ω ↦ caratheodorySup f ω` is Borel measurable. -/
@[fun_prop]
theorem IsCaratheodoryMap.measurable_caratheodorySup [MeasurableSpace Ω] [TopologicalSpace X]
    [PseudoMetrizableSpace X] [CompactSpace X] [Nonempty X] {f : Ω → X → ℝ}
    (hf : IsCaratheodoryMap f) :
    Measurable (caratheodorySup f) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  have h_eq : caratheodorySup f = fun ω ↦ ⨆ n : ℕ, f ω (d n) :=
    funext (caratheodorySup_eq_iSup_dense hf.continuous_apply hd)
  rw [h_eq]
  refine measurable_of_Ioi fun a ↦ ?_
  have hbdd : ∀ ω, BddAbove (Set.range fun n : ℕ ↦ f ω (d n)) := by
    intro ω
    obtain ⟨x₀, _, hx₀⟩ := IsCaratheodoryMap.exists_max_eq_caratheodorySup hf ω
    exact ⟨f ω x₀, by rintro _ ⟨n, rfl⟩; exact hx₀ (d n)⟩
  have hset : (fun ω ↦ ⨆ n : ℕ, f ω (d n)) ⁻¹' Ioi a =
      ⋃ n : ℕ, (fun ω ↦ f ω (d n)) ⁻¹' Ioi a := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ioi, lt_ciSup_iff (hbdd ω)]
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦ hf.measurable_apply (d n) measurableSet_Ioi

/-- **Effros measurability of the Carathéodory argmax correspondence**: on an arbitrary measurable
space `Ω` and a nonempty compact metrizable space `X`, the argmax correspondence
`caratheodoryArgmaxCorrespondence f` of a Carathéodory objective is Effros measurable. -/
theorem IsCaratheodoryMap.isEffrosMeasurable_caratheodoryArgmaxCorrespondence [MeasurableSpace Ω]
    [TopologicalSpace X] [PseudoMetrizableSpace X] [CompactSpace X] [Nonempty X]
    {f : Ω → X → ℝ} (hf : IsCaratheodoryMap f) :
    IsEffrosMeasurable (caratheodoryArgmaxCorrespondence f) := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  rw [isEffrosMeasurable_iff]
  intro U hU
  obtain ⟨C, hC_closed, -, hCU, -⟩ := hU.exists_iUnion_isClosed
  have hset : SetValuedMap.preimage (caratheodoryArgmaxCorrespondence f) U =
      ⋃ n : ℕ, {ω : Ω | ∃ x ∈ C n, f ω x = caratheodorySup f ω} := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hxmax, hxU⟩
      rw [← hCU, Set.mem_iUnion] at hxU
      obtain ⟨n, hxCn⟩ := hxU
      exact ⟨n, x, hxCn, hxmax⟩
    · rintro ⟨n, x, hxCn, hxmax⟩
      exact ⟨x, hxmax, hCU ▸ Set.mem_iUnion.mpr ⟨n, hxCn⟩⟩
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦
    hf.measurableSet_exists_mem_eq (hC_closed n).isCompact
      (IsCaratheodoryMap.measurable_caratheodorySup hf)

/-- **Carathéodory measurable argmax selection**: for a Carathéodory objective `f : Ω → X → ℝ` on
an arbitrary measurable space `Ω` and a nonempty compact metric Borel space `X`, there exists a
globally measurable selector `σ : Ω → X` satisfying `f ω x ≤ f ω (σ ω)` for all `ω : Ω` and
`x : X`. -/
theorem IsCaratheodoryMap.exists_measurable_argmax [MeasurableSpace Ω] [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] {f : Ω → X → ℝ}
    (hf : IsCaratheodoryMap f) :
    ∃ σ : Ω → X, Measurable σ ∧ ∀ ω : Ω, ∀ x : X, f ω x ≤ f ω (σ ω) := by
  have hne : ∀ ω : Ω, (caratheodoryArgmaxCorrespondence f ω).Nonempty := fun ω ↦ by
    obtain ⟨x₀, hx₀, _⟩ := IsCaratheodoryMap.exists_max_eq_caratheodorySup hf ω
    exact ⟨x₀, hx₀⟩
  have hclosed : ∀ ω : Ω, IsClosed (caratheodoryArgmaxCorrespondence f ω) :=
    IsCaratheodoryMap.isClosed_caratheodoryArgmaxCorrespondence hf
  obtain ⟨σ, hσ⟩ := exists_everywhereMeasurableSelection_of_isEffrosMeasurable hne hclosed
    (IsCaratheodoryMap.isEffrosMeasurable_caratheodoryArgmaxCorrespondence hf)
  rw [isEverywhereMeasurableSelection_iff] at hσ
  refine ⟨σ, hσ.1, fun ω x ↦ ?_⟩
  obtain ⟨x₀, hx₀, hmax⟩ := IsCaratheodoryMap.exists_max_eq_caratheodorySup hf ω
  rw [hσ.2 ω, ← hx₀]
  exact hmax x

/-- **Carathéodory measurable argmax selection (explicit measurability/continuity form)**: if
`ω ↦ f ω x` is measurable for every `x : X` and `x ↦ f ω x` is continuous for every `ω : Ω` on a
nonempty compact metric Borel space `X`, then there exists a measurable argmax selector
`σ : Ω → X`. -/
theorem exists_measurable_argmax_of_caratheodory [MeasurableSpace Ω] [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] {f : Ω → X → ℝ}
    (hf_meas : ∀ x : X, Measurable (fun ω ↦ f ω x)) (hf_cont : ∀ ω : Ω, Continuous (f ω)) :
    ∃ σ : Ω → X, Measurable σ ∧ ∀ ω : Ω, ∀ x : X, f ω x ≤ f ω (σ ω) :=
  IsCaratheodoryMap.exists_measurable_argmax (isCaratheodoryMap_iff.mpr ⟨hf_cont, hf_meas⟩)

/-- **Carathéodory measurable argmax selection on a compact subset**: for a nonempty compact
subset `K ⊆ X` of a metric Borel space `X` and an objective `f : Ω → X → ℝ` measurable in `ω` for
each `x ∈ K` and continuous on `K` for each `ω : Ω`, there exists a measurable selector
`σ : Ω → X` taking values in `K` and maximizing `f ω` over `K` at every `ω : Ω`. -/
theorem exists_measurable_mem_argmaxOn_of_caratheodory [MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {f : Ω → X → ℝ} (hf_meas : ∀ x ∈ K, Measurable (fun ω ↦ f ω x))
    (hf_cont : ∀ ω : Ω, ContinuousOn (f ω) K) :
    ∃ σ : Ω → X, Measurable σ ∧ (∀ ω : Ω, σ ω ∈ K) ∧
      ∀ ω : Ω, ∀ x ∈ K, f ω x ≤ f ω (σ ω) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : Nonempty K := hK_ne.to_subtype
  let g : Ω → K → ℝ := fun ω x ↦ f ω x.val
  have hg_meas : ∀ x : K, Measurable (fun ω ↦ g ω x) := fun x ↦ hf_meas x.val x.property
  have hg_cont : ∀ ω : Ω, Continuous (g ω) := fun ω ↦
    continuousOn_iff_continuous_domRestrict.mp (hf_cont ω)
  obtain ⟨σK, hσK_meas, hσK_max⟩ := exists_measurable_argmax_of_caratheodory hg_meas hg_cont
  refine ⟨fun ω ↦ (σK ω).val, measurable_subtypeVal.comp hσK_meas, fun ω ↦ (σK ω).property,
    fun ω x hx ↦ hσK_max ω ⟨x, hx⟩⟩

end CaratheodorySelection

section CaratheodorySelectionWitnesses

/-- Positive witness: on `ℝ × [0, 1]`, the Carathéodory objective
`f ω x = -(x - max 0 (min 1 ω)) ^ 2` admits a Borel measurable maximizer selector valued in
`[0, 1]`. -/
theorem exists_measurable_argmax_quadratic_Icc :
    ∃ σ : ℝ → ℝ, Measurable σ ∧ (∀ ω : ℝ, σ ω ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ ω : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        -(x - max 0 (min 1 ω)) ^ 2 ≤ -(σ ω - max 0 (min 1 ω)) ^ 2 := by
  refine exists_measurable_mem_argmaxOn_of_caratheodory isCompact_Icc
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ?_ ?_
  · intro x _
    fun_prop
  · intro ω
    fun_prop

/-- Supremum of the continuity-sharpness counterexample on `[0, 1]`: for
`g x = if x < 1 then x else 0`, the supremum over `[0, 1]` equals `1`. -/
theorem sSup_dropAtOne_Icc :
    sSup ((fun y : ℝ ↦ if y < 1 then y else 0) '' Set.Icc (0 : ℝ) 1) = 1 := by
  have hne : ((fun y : ℝ ↦ if y < 1 then y else 0) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩
  have hbound : ∀ z ∈ (fun y : ℝ ↦ if y < 1 then y else 0) '' Set.Icc (0 : ℝ) 1, z ≤ 1 := by
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    split_ifs
    · exact hy.2
    · exact zero_le_one
  refine le_antisymm (csSup_le hne hbound) ((le_csSup_iff ⟨1, hbound⟩ hne).mpr ?_)
  intro b hb
  by_contra! hlt
  let y : ℝ := max 0 ((b + 1) / 2)
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
  have hylt : y < 1 := max_lt zero_lt_one (by linarith)
  have hle : (if y < 1 then y else 0) ≤ b := hb ⟨y, hyIcc, rfl⟩
  simp only [hylt, ↓reduceIte] at hle
  linarith [le_max_right (0 : ℝ) ((b + 1) / 2)]

/-- Continuity-sharpness witness: dropping continuity in `x` on `[0, 1]` can destroy attainment
of the supremum altogether; for `g x = if x < 1 then x else 0`, no point of `[0, 1]` attains the
maximum. -/
theorem not_attained_sup_dropAtOne_Icc :
    ¬ ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (if y < 1 then y else 0) ≤ (if x < 1 then x else 0) := by
  rintro ⟨x, hxIcc, hxMax⟩
  rcases eq_or_lt_of_le hxIcc.2 with rfl | hxlt
  · have hhalf := hxMax (1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at hhalf
  · have hmid := hxMax ((x + 1) / 2) ⟨by linarith [hxIcc.1], by linarith⟩
    have hlt1 : (x + 1) / 2 < 1 := by linarith
    simp only [hxlt, hlt1, ↓reduceIte] at hmid
    linarith

end CaratheodorySelectionWitnesses

end MeasureTheory

end PaperLib
