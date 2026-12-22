module

public import PaperLib.Statistics.InferentialModel.PossibilityCredal

import PaperLib.Statistics.InferentialModel.Possibility

/-!
# Zadeh Extension Principle and Probability-to-Possibility Transform

This module develops Zadeh's extension principle `extContour` and the probability-to-possibility
transform `probToPossContour` on top of `PaperLib.Statistics.InferentialModel.PossibilityCredal`:

1. **Zadeh extension principle**: `extContour h q`, fiber dominance `le_extContour_apply`, preimage
   identities `possUpperProb_extContour` and `possLowerProb_extContour`, normalization preservation
   `isNormalPossibilityContour_extContour`, and credal pushforward invariance
   `map_mem_possCredalSet_extContour`.
2. **Probability-to-possibility transform**: `probToPossContour P f`, unconditional normalization
   without atomlessness or boundedness (`isNormalPossibilityContour_probToPossContour`), credal
   membership `mem_possCredalSet_probToPossContour`, and comonotonic minimality
   `probToPossContour_le_of_mem_possCredalSet` and `possCredalSet_probToPossContour_subset`.

## Main declarations

- `ProbabilityTheory.extContour`, `ProbabilityTheory.isSubPossibilityContour_extContour`,
  `ProbabilityTheory.isNormalPossibilityContour_extContour`,
  `ProbabilityTheory.le_extContour_apply`,
  `ProbabilityTheory.possUpperProb_extContour`, `ProbabilityTheory.possLowerProb_extContour`,
  `ProbabilityTheory.map_mem_possCredalSet_extContour`.
- `ProbabilityTheory.probToPossContour`,
  `ProbabilityTheory.isNormalPossibilityContour_probToPossContour`,
  `ProbabilityTheory.mem_possCredalSet_probToPossContour`,
  `ProbabilityTheory.probToPossContour_le_of_mem_possCredalSet`,
  `ProbabilityTheory.possCredalSet_probToPossContour_subset`,
  `ProbabilityTheory.exists_nontrivial_probToPossContour_bool`.

## References

* Ryan Martin, *Regularized e-processes: anytime valid inference with knowledge-based efficiency
  gains*, arXiv:2410.01427 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 3. Zadeh extension principle -/

section ExtensionPrinciple

/-- **Zadeh extension principle** pushing forward a possibility contour `q : Θ → ℝ` along a
map `h : Θ → Δ`: `(extContour h q) δ = possUpperProb q (h ⁻¹' {δ})`. -/
@[expose] noncomputable def extContour {Θ Δ : Type*} (h : Θ → Δ) (q : Θ → ℝ) (δ : Δ) : ℝ :=
  possUpperProb q (h ⁻¹' {δ})

/-- Function-level unfolding of `ProbabilityTheory.extContour`. -/
theorem extContour_def {Θ Δ : Type*} (h : Θ → Δ) (q : Θ → ℝ) :
    extContour h q = fun δ ↦ possUpperProb q (h ⁻¹' {δ}) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.extContour`. -/
@[simp, grind =] theorem extContour_apply {Θ Δ : Type*} (h : Θ → Δ) (q : Θ → ℝ) (δ : Δ) :
    extContour h q δ = possUpperProb q (h ⁻¹' {δ}) := rfl

/-- Fiber dominance: under `IsSubPossibilityContour q`, `q θ ≤ extContour h q (h θ)`. -/
theorem le_extContour_apply {Θ Δ : Type*} {q : Θ → ℝ} (hq : IsSubPossibilityContour q)
    (h : Θ → Δ) (θ : Θ) : q θ ≤ extContour h q (h θ) :=
  le_possUpperProb_of_mem hq (mem_preimage.mpr (mem_singleton (h θ)))

/-- Zadeh extension preserves `IsSubPossibilityContour`. -/
theorem isSubPossibilityContour_extContour {Θ Δ : Type*} {q : Θ → ℝ}
    (hq : IsSubPossibilityContour q) (h : Θ → Δ) :
    IsSubPossibilityContour (extContour h q) := fun δ ↦
  ⟨possUpperProb_nonneg hq (h ⁻¹' {δ}), possUpperProb_le_one hq (h ⁻¹' {δ})⟩

/-- **Preimage capacity identity** for the Zadeh extension:
`possUpperProb (extContour h q) D = possUpperProb q (h ⁻¹' D)` under `IsSubPossibilityContour q`. -/
theorem possUpperProb_extContour {Θ Δ : Type*} {q : Θ → ℝ} (hq : IsSubPossibilityContour q)
    (h : Θ → Δ) (D : Set Δ) :
    possUpperProb (extContour h q) D = possUpperProb q (h ⁻¹' D) := by
  have hsub := isSubPossibilityContour_extContour hq h
  apply le_antisymm
  · rw [possUpperProb_le_iff hsub (possUpperProb_nonneg hq (h ⁻¹' D))]; intro δ hδ
    exact possUpperProb_mono hq fun θ hθ ↦ by
      simp only [mem_preimage, mem_singleton_iff] at hθ; rwa [mem_preimage, hθ]
  · rw [possUpperProb_le_iff hq (possUpperProb_nonneg hsub D)]; intro θ hθ
    exact (le_extContour_apply hq h θ).trans (le_possUpperProb_of_mem hsub hθ)

/-- **Dual necessity preimage identity** for the Zadeh extension:
`possLowerProb (extContour h q) D = possLowerProb q (h ⁻¹' D)` under `IsSubPossibilityContour q`. -/
theorem possLowerProb_extContour {Θ Δ : Type*} {q : Θ → ℝ} (hq : IsSubPossibilityContour q)
    (h : Θ → Δ) (D : Set Δ) :
    possLowerProb (extContour h q) D = possLowerProb q (h ⁻¹' D) := by
  rw [possLowerProb_eq_one_sub_possUpperProb_compl, possLowerProb_eq_one_sub_possUpperProb_compl,
    ← preimage_compl, possUpperProb_extContour hq]

/-- Zadeh extension preserves `IsNormalPossibilityContour`. -/
theorem isNormalPossibilityContour_extContour {Θ Δ : Type*} {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q)
    (h : Θ → Δ) : IsNormalPossibilityContour (extContour h q) := by
  obtain ⟨θ₀⟩ := hq.nonempty
  have hsub := isSubPossibilityContour_extContour hq.1 h
  refine ⟨hsub, ⟨h θ₀⟩, le_antisymm hsub.sSup_range_le_one ?_⟩
  have := (⟨h θ₀⟩ : Nonempty Δ)
  rw [← possUpperProb_univ, possUpperProb_extContour hq.1 h, preimage_univ,
    possUpperProb_univ_of_isNormalPossibilityContour hq]

/-- **Credal pushforward invariance** under the Zadeh extension principle:
for measurable `h : Θ → Δ`, `Q ∈ possCredalSet q` implies
`Q.map h ∈ possCredalSet (extContour h q)`. -/
theorem map_mem_possCredalSet_extContour {Θ Δ : Type*} [MeasurableSpace Θ] [MeasurableSpace Δ]
    {q : Θ → ℝ} (hq : IsSubPossibilityContour q) {h : Θ → Δ} (hh : Measurable h)
    {Q : Measure Θ} (hQ : Q ∈ possCredalSet q) :
    Q.map h ∈ possCredalSet (extContour h q) := by
  have := hQ.1
  refine ⟨inferInstance, fun D hD ↦ ?_⟩
  rw [map_measureReal_apply hh hD]
  exact (hQ.2 (h ⁻¹' D) (hh hD)).trans_eq (possUpperProb_extContour hq h D).symm

end ExtensionPrinciple

/-! ### 4. Probability-to-possibility transform and comonotonic minimality -/

section ProbToPossTransform

/-- **Probability-to-possibility transform** induced by a measure `P` and real score `f : Θ → ℝ`:
`probToPossContour P f θ = P.real {θ' | f θ' ≤ f θ}`. -/
@[expose] noncomputable def probToPossContour {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (f : Θ → ℝ) (θ : Θ) : ℝ :=
  P.real {θ' | f θ' ≤ f θ}

/-- Function-level unfolding of `ProbabilityTheory.probToPossContour`. -/
theorem probToPossContour_def {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ) (f : Θ → ℝ) :
    probToPossContour P f = fun θ ↦ P.real {θ' | f θ' ≤ f θ} := rfl

/-- Pointwise evaluation of `ProbabilityTheory.probToPossContour`. -/
@[simp, grind =] theorem probToPossContour_apply {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (f : Θ → ℝ) (θ : Θ) :
    probToPossContour P f θ = P.real {θ' | f θ' ≤ f θ} := rfl

/-- Measurability of `probToPossContour P f` when `f : Θ → ℝ` is measurable. -/
theorem measurable_probToPossContour {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    [IsProbabilityMeasure P] {f : Θ → ℝ} (hf : Measurable f) :
    Measurable (probToPossContour P f) := by
  have hmono : Monotone fun r : ℝ ↦ P.real {θ' | f θ' ≤ r} := fun _ _ hle ↦
    measureReal_mono fun _ (hx : f _ ≤ _) ↦ hx.trans hle
  exact hmono.measurable.comp hf

/-- If `θ₀` maximizes `f` globally (`∀ θ', f θ' ≤ f θ₀`) under a probability measure `P`, then
`probToPossContour P f θ₀ = 1`. -/
theorem probToPossContour_eq_one_of_forall_le {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    [IsProbabilityMeasure P] {f : Θ → ℝ} {θ₀ : Θ} (hmax : ∀ θ', f θ' ≤ f θ₀) :
    probToPossContour P f θ₀ = 1 := by
  have huniv : {θ' | f θ' ≤ f θ₀} = univ := eq_univ_of_forall hmax
  rw [probToPossContour_apply, huniv, probReal_univ]

/-- **Credal domination of the generating law**: for any probability measure `P` and measurable
`f : Θ → ℝ`, `P ∈ possCredalSet (probToPossContour P f)`. -/
theorem mem_possCredalSet_probToPossContour {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    [IsProbabilityMeasure P] {f : Θ → ℝ} (hf : Measurable f) :
    P ∈ possCredalSet (probToPossContour P f) := by
  have hsub : IsSubPossibilityContour (probToPossContour P f) := fun _ ↦
    ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [mem_possCredalSet_iff_sublevel hsub (measurable_probToPossContour P hf)]
  exact ⟨inferInstance, fun _ hα ↦ measureReal_sublevel_score_le P hf.aemeasurable hα.1⟩

/-- **Unconditional normalization of `probToPossContour`**: for any probability measure `P` on a
nonempty measurable space `Θ` and any measurable `f : Θ → ℝ` (without atom-freeness or
boundedness assumptions), `IsNormalPossibilityContour (probToPossContour P f)`. -/
theorem isNormalPossibilityContour_probToPossContour {Θ : Type*} [MeasurableSpace Θ] [Nonempty Θ]
    (P : Measure Θ) [IsProbabilityMeasure P] {f : Θ → ℝ} (hf : Measurable f) :
    IsNormalPossibilityContour (probToPossContour P f) := by
  have hsub : IsSubPossibilityContour (probToPossContour P f) := fun _ ↦
    ⟨measureReal_nonneg, measureReal_le_one⟩
  exact (nonempty_possCredalSet_iff hsub (measurable_probToPossContour P hf)).mp
    ⟨P, mem_possCredalSet_probToPossContour P hf⟩

/-- **Pointwise Credal Minimality** of `probToPossContour P f`: if `q` is comonotonic with `f`
(`∀ θ₁ θ₂, f θ₁ ≤ f θ₂ → q θ₁ ≤ q θ₂`) and `P ∈ possCredalSet q`, then
`probToPossContour P f ≤ q`. -/
theorem probToPossContour_le_of_mem_possCredalSet {Θ : Type*} [MeasurableSpace Θ]
    (P : Measure Θ) {f q : Θ → ℝ} (hf : Measurable f)
    (hcomon : ∀ θ₁ θ₂, f θ₁ ≤ f θ₂ → q θ₁ ≤ q θ₂)
    (hq : IsSubPossibilityContour q) (hP : P ∈ possCredalSet q) :
    probToPossContour P f ≤ q := fun θ ↦
  (hP.2 {θ' | f θ' ≤ f θ} (hf measurableSet_Iic)).trans
    ((possUpperProb_le_iff hq (hq.nonneg θ)).mpr fun θ' hθ' ↦ hcomon θ' θ hθ')

/-- **Credal Inclusion Minimality** of `probToPossContour P f`: under comonotonicity of `q` with
`f` and `P ∈ possCredalSet q`, every measure dominated by `probToPossContour P f` is also
dominated by `q`. -/
theorem possCredalSet_probToPossContour_subset {Θ : Type*} [MeasurableSpace Θ]
    (P : Measure Θ) {f q : Θ → ℝ} (hf : Measurable f)
    (hcomon : ∀ θ₁ θ₂, f θ₁ ≤ f θ₂ → q θ₁ ≤ q θ₂)
    (hq : IsSubPossibilityContour q) (hP : P ∈ possCredalSet q) :
    possCredalSet (probToPossContour P f) ⊆ possCredalSet q :=
  possCredalSet_mono hq (probToPossContour_le_of_mem_possCredalSet P hf hcomon hq hP)

end ProbToPossTransform


/-! ### Concrete probability-to-possibility witness on `Bool` -/

section SeparatingWitnesses

/-- Non-vacuity witness on `Bool` for `probToPossContour` and `extContour`. -/
theorem exists_nontrivial_probToPossContour_bool :
    ∃ (P : Measure Bool) (f : Bool → ℝ), IsProbabilityMeasure P ∧
      IsNormalPossibilityContour (probToPossContour P f) ∧
      P ∈ possCredalSet (probToPossContour P f) ∧
      probToPossContour P f true ≠ probToPossContour P f false ∧
      IsNormalPossibilityContour (extContour (!·) (probToPossContour P f)) := by
  let P : Measure Bool :=
    ENNReal.ofReal (1 / 3) • Measure.dirac false + ENNReal.ofReal (2 / 3) • Measure.dirac true
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hf : Measurable f := .of_discrete
  have hnorm : IsNormalPossibilityContour (probToPossContour P f) :=
    isNormalPossibilityContour_probToPossContour P hf
  refine ⟨P, f, hP, hnorm, mem_possCredalSet_probToPossContour P hf, ?_,
    isNormalPossibilityContour_extContour hnorm (!·)⟩
  have ht : probToPossContour P f true = 1 :=
    probToPossContour_eq_one_of_forall_le P fun b ↦ by cases b <;> norm_num [f]
  have hf_set : {b : Bool | f b ≤ f false} = {false} := by ext b; cases b <;> simp [f]
  have hfalse : probToPossContour P f false = 1 / 3 := by
    rw [probToPossContour_apply, hf_set]; simp [P, measureReal_def]
  rw [ht, hfalse]; norm_num

end SeparatingWitnesses

end ProbabilityTheory
