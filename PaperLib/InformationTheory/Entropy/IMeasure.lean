module

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Data.Nat.Choose.Sum

/-!
# Polymatroid Conditional Mutual Information, Chain Rules, and Yeung's I-Measure

Conditional mutual information `condMutualInfo` for real-valued set functions and polymatroid rank
functions on `Finset I`, unconditional chain rules, monotonicity under nested conditioning, bridge
to random-variable conditional mutual information `condMutualInfoRVReal`, subset Möbius inversion,
Yeung's $I$-measure `iMeasureAtom`, uniqueness and existence theorems, and positive polymatroids
`IsPositivePolymatroid`.

## Main declarations

- `InformationTheory.condMutualInfo`, `InformationTheory.condMutualInfo_nonneg`,
  `InformationTheory.condMutualInfo_comm`, `InformationTheory.condMutualInfo_of_subset_left`,
  `InformationTheory.condMutualInfo_of_subset_right`, `InformationTheory.condMutualInfo_sdiff_left`,
  `InformationTheory.condMutualInfo_sdiff_right`, `InformationTheory.condMutualInfo_self_eq`,
  `InformationTheory.condMutualInfo_union_left`, `InformationTheory.condMutualInfo_union_right`,
  `InformationTheory.condMutualInfo_insert_left`, `InformationTheory.condMutualInfo_insert_right`,
  `InformationTheory.condMutualInfo_le_of_subset`,
  `InformationTheory.condMutualInfo_subsetEntropyRVReal`.
- `InformationTheory.iMeasureAtom`, `InformationTheory.entropyAtoms`,
  `InformationTheory.iMeasureSet`, `InformationTheory.sum_iMeasureAtom_subset`,
  `InformationTheory.sum_iMeasureAtom_entropyAtoms`,
  `InformationTheory.sum_iMeasureAtom_iMeasureSet`, `InformationTheory.iMeasureAtom_unique`.
- `InformationTheory.polymatroidOfAtoms`, `InformationTheory.iMeasureAtom_polymatroidOfAtoms`,
  `InformationTheory.isPolymatroidRank_polymatroidOfAtoms`,
  `InformationTheory.IsPositivePolymatroid`,
  `InformationTheory.IsPositivePolymatroid.isPolymatroidRank`,
  `InformationTheory.isPositivePolymatroid_polymatroidOfAtoms`,
  `InformationTheory.exists_fin_three_positive_and_nonpositive_polymatroid`.

## References

* Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*, arXiv:2310.13942
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace InformationTheory

/-! ### Polymatroid conditional mutual information and chain rules -/

section CondMutualInfo

variable {I : Type*}

/-- Conditional mutual information $I_h(A; B \mid C) = h(A \cup C) + h(B \cup C) -
h(A \cup B \cup C) - h(C)$ associated to a set function `h : Finset I → ℝ`. -/
def condMutualInfo [DecidableEq I] (h : Finset I → ℝ) (A B C : Finset I) : ℝ :=
  h (A ∪ C) + h (B ∪ C) - h (A ∪ B ∪ C) - h C

/-- Definitional unfolding of `condMutualInfo`. -/
lemma condMutualInfo_def [DecidableEq I] (h : Finset I → ℝ) (A B C : Finset I) :
    condMutualInfo h A B C = h (A ∪ C) + h (B ∪ C) - h (A ∪ B ∪ C) - h C := rfl

/-- Evaluation formula for `condMutualInfo`. -/
@[simp, grind =]
lemma condMutualInfo_apply [DecidableEq I] (h : Finset I → ℝ) (A B C : Finset I) :
    condMutualInfo h A B C = h (A ∪ C) + h (B ∪ C) - h (A ∪ B ∪ C) - h C := rfl

/-- **Nonnegativity of polymatroid conditional mutual information**: for any polymatroid rank
function `h`, $0 \le I_h(A; B \mid C)$ for all finite subsets `A, B, C : Finset I`. -/
theorem condMutualInfo_nonneg [DecidableEq I] {h : Finset I → ℝ} (hh : IsPolymatroidRank h)
    (A B C : Finset I) : 0 ≤ condMutualInfo h A B C := by
  have hunion : (A ∪ C) ∪ (B ∪ C) = A ∪ B ∪ C := by ext x; simp
  have hinter : C ⊆ (A ∪ C) ∩ (B ∪ C) :=
    Finset.subset_inter Finset.subset_union_right Finset.subset_union_right
  have hsub := hh.submodular (A ∪ C) (B ∪ C)
  rw [hunion] at hsub
  rw [condMutualInfo_def]
  linarith [hh.mono hinter]

/-- Symmetry of polymatroid conditional mutual information in its first two arguments:
$I_h(A; B \mid C) = I_h(B; A \mid C)$. -/
theorem condMutualInfo_comm [DecidableEq I] (h : Finset I → ℝ) (A B C : Finset I) :
    condMutualInfo h A B C = condMutualInfo h B A C := by
  have hunion : A ∪ B ∪ C = B ∪ A ∪ C := by ext x; simp [or_left_comm]
  rw [condMutualInfo_def, condMutualInfo_def, hunion]
  ring

/-- Conditional mutual information vanishes when the first argument is empty. -/
@[simp 1100, grind =]
theorem condMutualInfo_empty_left [DecidableEq I] (h : Finset I → ℝ) (B C : Finset I) :
    condMutualInfo h ∅ B C = 0 := by
  rw [condMutualInfo_def, Finset.empty_union, Finset.empty_union]
  ring

/-- Conditional mutual information vanishes when the second argument is empty. -/
@[simp 1100, grind =]
theorem condMutualInfo_empty_right [DecidableEq I] (h : Finset I → ℝ) (A C : Finset I) :
    condMutualInfo h A ∅ C = 0 := by
  rw [condMutualInfo_comm, condMutualInfo_empty_left]

/-- Conditional mutual information vanishes when the first argument is contained in the
conditioning set (`A ⊆ C`). -/
theorem condMutualInfo_of_subset_left [DecidableEq I] {h : Finset I → ℝ}
    (hh : IsPolymatroidRank h) {A B C : Finset I} (hAC : A ⊆ C) :
    condMutualInfo h A B C = 0 := by
  refine le_antisymm ?_ (condMutualInfo_nonneg hh A B C)
  rw [condMutualInfo_def, Finset.union_eq_right.mpr hAC]
  have hBC : B ∪ C ⊆ A ∪ B ∪ C :=
    Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      Finset.subset_union_right
  linarith [hh.mono hBC]

/-- Conditional mutual information vanishes when the second argument is contained in the
conditioning set (`B ⊆ C`). -/
theorem condMutualInfo_of_subset_right [DecidableEq I] {h : Finset I → ℝ}
    (hh : IsPolymatroidRank h) {A B C : Finset I} (hBC : B ⊆ C) :
    condMutualInfo h A B C = 0 := by
  rw [condMutualInfo_comm]
  exact condMutualInfo_of_subset_left hh hBC

/-- Removing elements already present in the conditioning set from the first argument preserves
`condMutualInfo`. -/
theorem condMutualInfo_sdiff_left [DecidableEq I] (h : Finset I → ℝ) (A B C : Finset I) :
    condMutualInfo h (A \ C) B C = condMutualInfo h A B C := by
  have hunion : (A \ C) ∪ B ∪ C = A ∪ B ∪ C := by ext x; simp; tauto
  rw [condMutualInfo_def, condMutualInfo_def, Finset.sdiff_union_self_eq_union, hunion]

/-- Removing elements already present in the conditioning set from the second argument preserves
`condMutualInfo`. -/
theorem condMutualInfo_sdiff_right [DecidableEq I] (h : Finset I → ℝ) (A B C : Finset I) :
    condMutualInfo h A (B \ C) C = condMutualInfo h A B C := by
  rw [condMutualInfo_comm, condMutualInfo_sdiff_left, condMutualInfo_comm]

/-- Self-conditional mutual information equals marginal entropy increment:
$I_h(B; B \mid C) = h(B \cup C) - h(C)$. -/
theorem condMutualInfo_self_eq [DecidableEq I] (h : Finset I → ℝ) (B C : Finset I) :
    condMutualInfo h B B C = h (B ∪ C) - h C := by
  rw [condMutualInfo_def, Finset.union_self]
  ring

/-- **Unconditional left chain rule** for conditional mutual information (without requiring
disjointness): $I_h(A_1 \cup A_2; B \mid C) = I_h(A_1; B \mid C) + I_h(A_2; B \mid A_1 \cup C)$. -/
theorem condMutualInfo_union_left [DecidableEq I] (h : Finset I → ℝ) (A₁ A₂ B C : Finset I) :
    condMutualInfo h (A₁ ∪ A₂) B C =
      condMutualInfo h A₁ B C + condMutualInfo h A₂ B (A₁ ∪ C) := by
  have h1 : A₂ ∪ (A₁ ∪ C) = (A₁ ∪ A₂) ∪ C := by ext x; simp; tauto
  have h2 : B ∪ (A₁ ∪ C) = A₁ ∪ B ∪ C := by ext x; simp; tauto
  have h3 : A₂ ∪ B ∪ (A₁ ∪ C) = (A₁ ∪ A₂) ∪ B ∪ C := by ext x; simp; tauto
  rw [condMutualInfo_def, condMutualInfo_def, condMutualInfo_def, h1, h2, h3]
  ring

/-- **Unconditional right chain rule** for conditional mutual information (without requiring
disjointness): $I_h(A; B_1 \cup B_2 \mid C) = I_h(A; B_1 \mid C) + I_h(A; B_2 \mid B_1 \cup C)$. -/
theorem condMutualInfo_union_right [DecidableEq I] (h : Finset I → ℝ) (A B₁ B₂ C : Finset I) :
    condMutualInfo h A (B₁ ∪ B₂) C =
      condMutualInfo h A B₁ C + condMutualInfo h A B₂ (B₁ ∪ C) := by
  rw [condMutualInfo_comm, condMutualInfo_union_left, condMutualInfo_comm h B₁ A C,
    condMutualInfo_comm h B₂ A (B₁ ∪ C)]

/-- Single-element left chain rule for conditional mutual information:
$I_h(\{a\} \cup A; B \mid C) = I_h(\{a\}; B \mid C) + I_h(A; B \mid \{a\} \cup C)$. -/
theorem condMutualInfo_insert_left [DecidableEq I] (h : Finset I → ℝ) (a : I)
    (A B C : Finset I) :
    condMutualInfo h (insert a A) B C =
      condMutualInfo h {a} B C + condMutualInfo h A B (insert a C) := by
  rw [← Finset.singleton_union, condMutualInfo_union_left, Finset.singleton_union]

/-- Single-element right chain rule for conditional mutual information:
$I_h(A; \{b\} \cup B \mid C) = I_h(A; \{b\} \mid C) + I_h(A; B \mid \{b\} \cup C)$. -/
theorem condMutualInfo_insert_right [DecidableEq I] (h : Finset I → ℝ) (A : Finset I) (b : I)
    (B C : Finset I) :
    condMutualInfo h A (insert b B) C =
      condMutualInfo h A {b} C + condMutualInfo h A B (insert b C) := by
  rw [← Finset.singleton_union, condMutualInfo_union_right, Finset.singleton_union]

/-- **Monotonicity of polymatroid conditional mutual information under nested conditioning**:
if $A \subseteq X$, $B \subseteq Y$, and $Z \subseteq C \subseteq X \cup Y \cup Z$, then
$I_h(A; B \mid C) \le I_h(X; Y \mid Z)$. -/
theorem condMutualInfo_le_of_subset [DecidableEq I] {h : Finset I → ℝ} (hh : IsPolymatroidRank h)
    {A B C X Y Z : Finset I} (hAX : A ⊆ X) (hBY : B ⊆ Y) (hZC : Z ⊆ C)
    (hCXYZ : C ⊆ X ∪ Y ∪ Z) :
    condMutualInfo h A B C ≤ condMutualInfo h X Y Z := by
  have h1 : condMutualInfo h A B C ≤ condMutualInfo h X B C := by
    have hX : X = A ∪ X := (Finset.union_eq_right.mpr hAX).symm
    rw [hX, condMutualInfo_union_left]
    linarith [condMutualInfo_nonneg hh X B (A ∪ C)]
  have h2 : condMutualInfo h X B C ≤ condMutualInfo h X Y C := by
    have hY : Y = B ∪ Y := (Finset.union_eq_right.mpr hBY).symm
    rw [hY, condMutualInfo_union_right]
    linarith [condMutualInfo_nonneg hh X Y (B ∪ C)]
  have hC_decomp : C = (C ∩ Y) ∪ (Z ∪ (C ∩ X)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨fun hi ↦ ?_, ?_⟩
    · have hi' := hCXYZ hi
      simp only [Finset.mem_union] at hi'
      rcases hi' with (hiX | hiY) | hiZ
      · exact Or.inr (Or.inr ⟨hi, hiX⟩)
      · exact Or.inl ⟨hi, hiY⟩
      · exact Or.inr (Or.inl hiZ)
    · rintro (⟨hi, _⟩ | hiZ | ⟨hi, _⟩)
      · exact hi
      · exact hZC hiZ
      · exact hi
  have h3 : condMutualInfo h X Y C ≤ condMutualInfo h X Y (Z ∪ (C ∩ X)) := by
    have hY : Y = (C ∩ Y) ∪ Y := (Finset.union_eq_right.mpr Finset.inter_subset_right).symm
    have hstep := condMutualInfo_union_right h X (C ∩ Y) Y (Z ∪ (C ∩ X))
    rw [← hY, ← hC_decomp] at hstep
    linarith [condMutualInfo_nonneg hh X (C ∩ Y) (Z ∪ (C ∩ X))]
  have h4 : condMutualInfo h X Y (Z ∪ (C ∩ X)) ≤ condMutualInfo h X Y Z := by
    have hX : X = (C ∩ X) ∪ X := (Finset.union_eq_right.mpr Finset.inter_subset_right).symm
    have hcomm : (C ∩ X) ∪ Z = Z ∪ (C ∩ X) := Finset.union_comm _ _
    have hstep := condMutualInfo_union_left h (C ∩ X) X Y Z
    rw [← hX, hcomm] at hstep
    linarith [condMutualInfo_nonneg hh (C ∩ X) Y Z]
  exact h1.trans (h2.trans (h3.trans h4))

private lemma shannonEntropyReal_map_of_injective {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y}
    (hf_meas : Measurable f) (hf_inj : Function.Injective f) :
    shannonEntropyReal (μ.map f) = shannonEntropyReal μ := by
  have hmap : μ.map f = (μ.toPMF.map f).toMeasure := by
    conv_lhs => rw [← μ.toPMF_toMeasure]
    exact PMF.toMeasure_map f μ.toPMF hf_meas
  rw [hmap, shannonEntropyReal_toMeasure]
  conv_rhs => rw [← μ.toPMF_toMeasure, shannonEntropyReal_toMeasure]
  exact pmfShannonEntropyReal_map_of_injective μ.toPMF hf_inj

private lemma shannonEntropyRVReal_comp_injective {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → X} (hU : AEMeasurable U P) {f : X → Y}
    (hf_meas : Measurable f) (hf_inj : Function.Injective f) :
    shannonEntropyRVReal (f ∘ U) P = shannonEntropyRVReal U P := by
  have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU).2 inferInstance
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    ← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hU,
    shannonEntropyReal_map_of_injective (P.map U) hf_meas hf_inj]

private def pairRestrict [DecidableEq I] {X : I → Type*} (S T : Finset I)
    (f : ∀ i : ↥(S ∪ T), X i.val) : (∀ i : ↥S, X i.val) × (∀ i : ↥T, X i.val) :=
  (fun i : ↥S ↦ f ⟨i.val, Finset.mem_union_left T i.property⟩,
    fun i : ↥T ↦ f ⟨i.val, Finset.mem_union_right S i.property⟩)

private lemma pairRestrict_injective [DecidableEq I] {X : I → Type*} (S T : Finset I) :
    Function.Injective (pairRestrict (X := X) S T) := by
  intro f g hfg
  ext ⟨i, hi⟩
  rcases Finset.mem_union.mp hi with hiS | hiT
  · exact congrFun (congrArg Prod.fst hfg) ⟨i, hiS⟩
  · exact congrFun (congrArg Prod.snd hfg) ⟨i, hiT⟩

private lemma subsetEntropyRVReal_union_eq {Ω : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] {U : ∀ i : I, Ω → X i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (S T : Finset I) :
    subsetEntropyRVReal U P (S ∪ T) =
      shannonEntropyRVReal (fun ω ↦ (fun i : ↥S ↦ U i.val ω, fun i : ↥T ↦ U i.val ω)) P := by
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal]
  exact (shannonEntropyRVReal_comp_injective
    (AEMeasurable.of_eval fun i : ↥(S ∪ T) ↦ hU i.val)
    Measurable.of_discrete (pairRestrict_injective S T)).symm

/-- **Random-variable bridge for polymatroid conditional mutual information**: for any family
`U : ∀ i : I, Ω → X i` of a.e.-measurable finite-alphabet random variables on a probability
space `(Ω, P)`, `condMutualInfo (subsetEntropyRVReal U P) A B C` equals the random-variable
conditional mutual information `condMutualInfoRVReal` of the coordinate projections onto
`A`, `B`, and `C`. -/
theorem condMutualInfo_subsetEntropyRVReal {Ω : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] {U : ∀ i : I, Ω → X i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (A B C : Finset I) :
    condMutualInfo (subsetEntropyRVReal U P) A B C =
      condMutualInfoRVReal (fun ω (i : A) ↦ U i.val ω) (fun ω (i : B) ↦ U i.val ω)
        (fun ω (i : C) ↦ U i.val ω) P := by
  have hUA : AEMeasurable (fun ω (i : A) ↦ U i.val ω) P :=
    AEMeasurable.of_eval fun i : A ↦ hU i.val
  have hUB : AEMeasurable (fun ω (i : B) ↦ U i.val ω) P :=
    AEMeasurable.of_eval fun i : B ↦ hU i.val
  have hUC : AEMeasurable (fun ω (i : C) ↦ U i.val ω) P :=
    AEMeasurable.of_eval fun i : C ↦ hU i.val
  have hABC : subsetEntropyRVReal U P (A ∪ B ∪ C) =
      shannonEntropyRVReal
        (fun ω ↦ ((fun i : A ↦ U i.val ω, fun i : B ↦ U i.val ω), fun i : C ↦ U i.val ω)) P := by
    rw [subsetEntropyRVReal_union_eq hU (A ∪ B) C]
    have hAB_aem : AEMeasurable
        (fun ω ↦ (fun i : ↥(A ∪ B) ↦ U i.val ω, fun i : C ↦ U i.val ω)) P :=
      (AEMeasurable.of_eval fun i : ↥(A ∪ B) ↦ hU i.val).prodMk hUC
    exact (shannonEntropyRVReal_comp_injective hAB_aem Measurable.of_discrete
      ((pairRestrict_injective A B).prodMap Function.injective_id)).symm
  rw [condMutualInfo_def, condMutualInfoRVReal_eq_joint hUA hUB hUC,
    subsetEntropyRVReal_union_eq hU A C, subsetEntropyRVReal_union_eq hU B C, hABC,
    subsetEntropyRVReal_eq_shannonEntropyRVReal]

end CondMutualInfo

/-! ### Yeung's I-measure, subset Möbius inversion, uniqueness, and existence -/

section IMeasure

variable {I : Type*}

/-- **Yeung's $I$-measure atom** $\mu_h^*(S) = \sum_{T \subseteq S} (-1)^{|S| - |T|}
\bigl(h(I) - h(I \setminus T)\bigr)$ assigned to a subset `S : Finset I`. -/
def iMeasureAtom [Fintype I] [DecidableEq I] (h : Finset I → ℝ) (S : Finset I) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (h Finset.univ - h (Finset.univ \ T))

/-- Definitional unfolding of `iMeasureAtom`. -/
lemma iMeasureAtom_def [Fintype I] [DecidableEq I] (h : Finset I → ℝ) (S : Finset I) :
    iMeasureAtom h S =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (h Finset.univ - h (Finset.univ \ T)) :=
  rfl

/-- Evaluation formula for `iMeasureAtom`. -/
@[simp, grind =]
lemma iMeasureAtom_apply [Fintype I] [DecidableEq I] (h : Finset I → ℝ) (S : Finset I) :
    iMeasureAtom h S =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (h Finset.univ - h (Finset.univ \ T)) :=
  rfl

/-- Yeung's $I$-measure assigns zero mass to the empty atom $\emptyset$. -/
@[simp 1100, grind =]
theorem iMeasureAtom_empty [Fintype I] [DecidableEq I] (h : Finset I → ℝ) :
    iMeasureAtom h ∅ = 0 := by
  simp

/-- On a singleton `{a}`, `iMeasureAtom h {a}` equals the leave-one-out conditional increment
$h(I) - h(I \setminus \{a\})$. -/
theorem iMeasureAtom_singleton [Fintype I] [DecidableEq I] (h : Finset I → ℝ) (a : I) :
    iMeasureAtom h {a} = h Finset.univ - h (Finset.univ \ {a}) := by
  have hpow : ({a} : Finset I).powerset = {∅, {a}} := by
    ext T; simp [Finset.subset_singleton_iff]
  rw [iMeasureAtom_def, hpow, Finset.sum_pair (Finset.singleton_nonempty a).ne_empty.symm]
  simp

/-- On a distinct two-element subset `{a, b}` (`a ≠ b`), `iMeasureAtom h {a, b}` equals the
conditional mutual information $I_h(\{a\}; \{b\} \mid I \setminus \{a, b\})$. -/
theorem iMeasureAtom_pair [Fintype I] [DecidableEq I] (h : Finset I → ℝ) {a b : I} (hab : a ≠ b) :
    iMeasureAtom h {a, b} = condMutualInfo h {a} {b} (Finset.univ \ {a, b}) := by
  have ha_not_b : a ∉ ({b} : Finset I) := by simp [hab]
  have hb_pow : ({b} : Finset I).powerset = {∅, {b}} := by
    ext T; simp [Finset.subset_singleton_iff]
  have hpow : ({a, b} : Finset I).powerset =
      ({b} : Finset I).powerset ∪ ({b} : Finset I).powerset.image (insert a) :=
    Finset.powerset_insert _ _
  have hdisj : Disjoint (({b} : Finset I).powerset)
      (({b} : Finset I).powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    rcases Finset.mem_image.mp hT₂ with ⟨T', _, rfl⟩
    exact ha_not_b (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a T'))
  have hinj : Set.InjOn (insert a) (({b} : Finset I).powerset : Set (Finset I)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have ha₁ : a ∉ T₁ := fun hmem ↦ ha_not_b (Finset.mem_powerset.mp hT₁ hmem)
    have ha₂ : a ∉ T₂ := fun hmem ↦ ha_not_b (Finset.mem_powerset.mp hT₂ hmem)
    rw [← Finset.erase_insert ha₁, heq, Finset.erase_insert ha₂]
  have hu1 : ({a} : Finset I) ∪ (Finset.univ \ {a, b}) = Finset.univ \ {b} := by
    ext x; by_cases hxa : x = a <;> simp [hxa, hab]
  have hu2 : ({b} : Finset I) ∪ (Finset.univ \ {a, b}) = Finset.univ \ {a} := by
    ext x; by_cases hxb : x = b <;> simp [hxb, hab.symm]
  have hu3 : ({a} : Finset I) ∪ {b} ∪ (Finset.univ \ {a, b}) = Finset.univ := by
    ext x; by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [hxa, hxb]
  have hne : (∅ : Finset I) ≠ {b} := (Finset.singleton_nonempty b).ne_empty.symm
  have hins_empty : insert a (∅ : Finset I) = {a} := rfl
  have hins_pair : insert a ({b} : Finset I) = {a, b} := rfl
  rw [iMeasureAtom_def, hpow, Finset.sum_union hdisj, Finset.sum_image hinj, hb_pow,
    Finset.sum_pair hne, Finset.sum_pair hne, hins_empty, hins_pair, Finset.card_pair hab,
    condMutualInfo_def, hu1, hu2, hu3]
  simp only [Finset.card_empty, tsub_zero, Finset.sdiff_empty, sub_self, mul_zero, zero_add,
    Finset.card_singleton, Nat.reduceSubDiff, pow_one, neg_one_mul, pow_zero, one_mul]
  ring

/-- The family of $I$-measure atoms $\mathcal{A}(A) = \{S \subseteq I \mid S \cap A \ne \emptyset\}$
contributing to the entropy of `A : Finset I`. -/
def entropyAtoms [Fintype I] [DecidableEq I] (A : Finset I) : Finset (Finset I) :=
  Finset.univ.filter (fun S ↦ (S ∩ A).Nonempty)

/-- Definitional unfolding of `entropyAtoms`. -/
lemma entropyAtoms_def [Fintype I] [DecidableEq I] (A : Finset I) :
    entropyAtoms A = Finset.univ.filter (fun S ↦ (S ∩ A).Nonempty) := rfl

/-- Membership characterization for `entropyAtoms`. -/
@[simp, grind =]
lemma mem_entropyAtoms_iff [Fintype I] [DecidableEq I] {A S : Finset I} :
    S ∈ entropyAtoms A ↔ (S ∩ A).Nonempty := by
  simp [entropyAtoms_def]

/-- No atom intersects the empty set: `entropyAtoms ∅ = ∅`. -/
@[simp, grind =]
theorem entropyAtoms_empty [Fintype I] [DecidableEq I] :
    entropyAtoms (∅ : Finset I) = ∅ := by
  ext S; simp

/-- The family of $I$-measure atoms $\mathcal{A}(A; B \mid C) = \{S \subseteq I \mid
S \cap A \ne \emptyset,\; S \cap B \ne \emptyset,\; S \cap C = \emptyset\}$ representing
conditional mutual information $I(A; B \mid C)$ in Yeung's $I$-field diagram. -/
def iMeasureSet [Fintype I] [DecidableEq I] (A B C : Finset I) : Finset (Finset I) :=
  Finset.univ.filter (fun S ↦ (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty ∧ Disjoint S C)

/-- Definitional unfolding of `iMeasureSet`. -/
lemma iMeasureSet_def [Fintype I] [DecidableEq I] (A B C : Finset I) :
    iMeasureSet A B C =
      Finset.univ.filter (fun S ↦ (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty ∧ Disjoint S C) := rfl

/-- Membership characterization for `iMeasureSet`. -/
@[simp, grind =]
lemma mem_iMeasureSet_iff [Fintype I] [DecidableEq I] {A B C S : Finset I} :
    S ∈ iMeasureSet A B C ↔ (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty ∧ Disjoint S C := by
  simp [iMeasureSet_def]

private lemma sum_powerset_neg_one_pow [DecidableEq I] (V : Finset I) :
    (∑ R ∈ V.powerset, (-1 : ℝ) ^ R.card) = if V = ∅ then 1 else 0 := by
  have h := (Finset.prod_one_add (s := V) (f := fun _ : I ↦ (-1 : ℝ))).symm
  simp only [add_neg_cancel, Finset.prod_const] at h
  refine h.trans ?_
  split_ifs with hV <;> simp [hV]

/-- **Subset Möbius inversion for Yeung's $I$-measure**: summing `iMeasureAtom h S` over all
subsets `S ⊆ U` recovers the conditional entropy increment $h(I) - h(I \setminus U)$. -/
theorem sum_iMeasureAtom_subset [Fintype I] [DecidableEq I] (h : Finset I → ℝ) (U : Finset I) :
    ∑ S ∈ U.powerset, iMeasureAtom h S = h Finset.univ - h (Finset.univ \ U) := by
  let g : Finset I → ℝ := fun T ↦ h Finset.univ - h (Finset.univ \ T)
  have hstep1 : ∑ S ∈ U.powerset, iMeasureAtom h S =
      ∑ S ∈ U.powerset, ∑ T ∈ U.powerset,
        if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * g T else 0 := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [iMeasureAtom_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext T
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hTS ↦ ⟨hTS.trans (Finset.mem_powerset.mp hS), hTS⟩, fun h ↦ h.2⟩
  rw [hstep1, Finset.sum_comm]
  have hinner : ∀ T ∈ U.powerset,
      (∑ S ∈ U.powerset, if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * g T else 0) =
        if T = U then g T else 0 := fun T hTU ↦ by
    have hTU' : T ⊆ U := Finset.mem_powerset.mp hTU
    rw [← Finset.sum_filter]
    have hbij : ∑ S ∈ U.powerset.filter (T ⊆ ·), (-1 : ℝ) ^ (S.card - T.card) * g T =
        ∑ R ∈ (U \ T).powerset, (-1 : ℝ) ^ R.card * g T := by
      refine Finset.sum_bij (fun S _ ↦ S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.1 Finset.Subset.rfl)
      · intro S₁ hS₁ S₂ hS₂ heq
        have hT₁ : T ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
        have hT₂ : T ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.union_sdiff_of_subset hT₁, heq, Finset.union_sdiff_of_subset hT₂]
      · intro R hR
        have hR' : R ⊆ U \ T := Finset.mem_powerset.mp hR
        have hd : Disjoint T R := Finset.disjoint_sdiff.mono_right hR'
        exact ⟨T ∪ R, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset hTU' (hR'.trans Finset.sdiff_subset)),
            Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left hd⟩
      · intro S hS
        rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hS).2]
    rw [hbij, ← Finset.sum_mul, sum_powerset_neg_one_pow]
    have hiff : U \ T = ∅ ↔ T = U := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hUT ↦ Finset.Subset.antisymm hTU' hUT, fun hEq ↦ hEq ▸ Finset.Subset.rfl⟩
    by_cases hEq : T = U
    · simp [hEq]
    · have hne : U \ T ≠ ∅ := fun h0 ↦ hEq (hiff.mp h0)
      simp [hEq, hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' U.powerset U (fun T ↦ g T)]
  simp [g]

/-- **Yeung's reconstruction theorem**: when `h ∅ = 0`, summing `iMeasureAtom h S` over all
atoms `S ∈ entropyAtoms A` reconstructs `h A` for every `A : Finset I`. -/
theorem sum_iMeasureAtom_entropyAtoms [Fintype I] [DecidableEq I] {h : Finset I → ℝ}
    (hh : h ∅ = 0) (A : Finset I) :
    ∑ S ∈ entropyAtoms A, iMeasureAtom h S = h A := by
  have huniv : entropyAtoms A ∪ (Finset.univ \ A).powerset = (Finset.univ : Finset I).powerset := by
    ext S
    simp only [Finset.mem_union, mem_entropyAtoms_iff, Finset.mem_powerset,
      Finset.subset_univ, iff_true]
    by_cases hSA : (S ∩ A).Nonempty
    · exact Or.inl hSA
    · right
      rw [Finset.not_nonempty_iff_eq_empty] at hSA
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxA ↦ ?_⟩
      exact Finset.notMem_empty x (hSA ▸ Finset.mem_inter.mpr ⟨hx, hxA⟩)
  have hdisj : Disjoint (entropyAtoms A) (Finset.univ \ A).powerset := by
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨x, hx⟩ := mem_entropyAtoms_iff.mp hS₁
    obtain ⟨hxS, hxA⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS₂ hxS)).2 hxA
  have htot := sum_iMeasureAtom_subset h (Finset.univ : Finset I)
  rw [Finset.sdiff_self, hh, sub_zero] at htot
  have hcomp := sum_iMeasureAtom_subset h (Finset.univ \ A)
  rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)] at hcomp
  have hpart : ∑ S ∈ entropyAtoms A, iMeasureAtom h S +
      ∑ S ∈ (Finset.univ \ A).powerset, iMeasureAtom h S =
      ∑ S ∈ (Finset.univ : Finset I).powerset, iMeasureAtom h S := by
    rw [← Finset.sum_union hdisj, huniv]
  linarith

private lemma sum_iMeasureSet_eq_sub [Fintype I] [DecidableEq I] (w : Finset I → ℝ)
    (A B C : Finset I) :
    ∑ S ∈ iMeasureSet A B C, w S =
      (∑ S ∈ entropyAtoms (A ∪ C), w S) + (∑ S ∈ entropyAtoms (B ∪ C), w S) -
        (∑ S ∈ entropyAtoms (A ∪ B ∪ C), w S) - ∑ S ∈ entropyAtoms C, w S := by
  simp only [iMeasureSet_def, entropyAtoms_def, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hAC : (S ∩ (A ∪ C)).Nonempty ↔ (S ∩ A).Nonempty ∨ (S ∩ C).Nonempty := by
    rw [Finset.inter_union_distrib_left, Finset.union_nonempty]
  have hBC : (S ∩ (B ∪ C)).Nonempty ↔ (S ∩ B).Nonempty ∨ (S ∩ C).Nonempty := by
    rw [Finset.inter_union_distrib_left, Finset.union_nonempty]
  have hABC : (S ∩ (A ∪ B ∪ C)).Nonempty ↔
      (S ∩ A).Nonempty ∨ (S ∩ B).Nonempty ∨ (S ∩ C).Nonempty := by
    rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
      Finset.union_nonempty, Finset.union_nonempty, or_assoc]
  have hdisj : Disjoint S C ↔ ¬ (S ∩ C).Nonempty := by
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.not_nonempty_iff_eq_empty]
  simp only [hAC, hBC, hABC, hdisj]
  by_cases hA : (S ∩ A).Nonempty <;> by_cases hB : (S ∩ B).Nonempty <;>
    by_cases hC : (S ∩ C).Nonempty <;>
    simp [hA, hB, hC]

/-- **Yeung's $I$-measure representation of conditional mutual information**: when `h ∅ = 0`,
summing `iMeasureAtom h S` over `iMeasureSet A B C` equals `condMutualInfo h A B C`. -/
theorem sum_iMeasureAtom_iMeasureSet [Fintype I] [DecidableEq I] {h : Finset I → ℝ}
    (hh : h ∅ = 0) (A B C : Finset I) :
    ∑ S ∈ iMeasureSet A B C, iMeasureAtom h S = condMutualInfo h A B C := by
  rw [sum_iMeasureSet_eq_sub, sum_iMeasureAtom_entropyAtoms hh,
    sum_iMeasureAtom_entropyAtoms hh, sum_iMeasureAtom_entropyAtoms hh,
    sum_iMeasureAtom_entropyAtoms hh, condMutualInfo_def]

private lemma sum_entropyAtoms_inj [Fintype I] [DecidableEq I] {u v : Finset I → ℝ}
    (huv : ∀ A : Finset I, ∑ R ∈ entropyAtoms A, u R = ∑ R ∈ entropyAtoms A, v R)
    {S : Finset I} (hS : S.Nonempty) : u S = v S := by
  have hpow : ∀ (f : Finset I → ℝ) (T : Finset I),
      (∑ R ∈ entropyAtoms Finset.univ, f R) - (∑ R ∈ entropyAtoms (Finset.univ \ T), f R) =
        ∑ R ∈ T.powerset.filter Finset.Nonempty, f R := by
    intro f T
    have hsub : entropyAtoms (Finset.univ \ T) ⊆ entropyAtoms Finset.univ := by
      intro R hR
      obtain ⟨x, hx⟩ := mem_entropyAtoms_iff.mp hR
      exact mem_entropyAtoms_iff.mpr ⟨x, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hx).1, Finset.mem_univ x⟩⟩
    have hsdiff : entropyAtoms Finset.univ \ entropyAtoms (Finset.univ \ T) =
        T.powerset.filter Finset.Nonempty := by
      ext R
      simp only [Finset.mem_sdiff, mem_entropyAtoms_iff, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun ⟨hRne, hnot⟩ ↦ ⟨fun x hxR ↦ ?_, ?_⟩, fun ⟨hRT, hRne⟩ ↦ ⟨?_, fun hcontra ↦ ?_⟩⟩
      · by_contra hxT
        exact hnot ⟨x, Finset.mem_inter.mpr ⟨hxR, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩⟩⟩
      · obtain ⟨x, hx⟩ := hRne
        exact ⟨x, (Finset.mem_inter.mp hx).1⟩
      · obtain ⟨x, hx⟩ := hRne
        exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_univ x⟩⟩
      · obtain ⟨x, hx⟩ := hcontra
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
          (hRT (Finset.mem_inter.mp hx).1)
    rw [← Finset.sum_sdiff hsub, hsdiff, add_sub_cancel_right]
  have hpow_eq : ∀ T : Finset I,
      ∑ R ∈ T.powerset.filter Finset.Nonempty, u R =
        ∑ R ∈ T.powerset.filter Finset.Nonempty, v R := by
    intro T
    rw [← hpow u T, ← hpow v T, huv Finset.univ, huv (Finset.univ \ T)]
  suffices hstrong : ∀ n : ℕ, ∀ R : Finset I, R.card = n → R.Nonempty → u R = v R from
    hstrong S.card S rfl hS
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro R hRcard hRne
    have hRmem : R ∈ R.powerset.filter Finset.Nonempty :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset_self R, hRne⟩
    have heq := hpow_eq R
    rw [← Finset.add_sum_erase _ u hRmem, ← Finset.add_sum_erase _ v hRmem] at heq
    have herase : ∑ Q ∈ (R.powerset.filter Finset.Nonempty).erase R, u Q =
        ∑ Q ∈ (R.powerset.filter Finset.Nonempty).erase R, v Q := by
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have hne : Q ≠ R := (Finset.mem_erase.mp hQ).1
      have hQf := Finset.mem_filter.mp (Finset.mem_erase.mp hQ).2
      have hlt : Q.card < n :=
        hRcard ▸ Finset.card_lt_card (ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp hQf.1, hne⟩)
      exact ih Q.card hlt Q rfl hQf.2
    linarith

/-- **Yeung's uniqueness theorem**: if `h ∅ = 0` and `h A = ∑ S ∈ entropyAtoms A, w S` for all
`A : Finset I`, then `iMeasureAtom h S = w S` for every nonempty subset `S : Finset I`. -/
theorem iMeasureAtom_unique [Fintype I] [DecidableEq I] {h : Finset I → ℝ} (hh : h ∅ = 0)
    {w : Finset I → ℝ} (hw : ∀ A : Finset I, h A = ∑ S ∈ entropyAtoms A, w S)
    {S : Finset I} (hS : S.Nonempty) : iMeasureAtom h S = w S :=
  sum_entropyAtoms_inj (fun A ↦ (sum_iMeasureAtom_entropyAtoms hh A).trans (hw A)) hS

/-- Set function $h_w(A) = \sum_{S \in \mathcal{A}(A)} w(S)$ synthesized from an atom weight
function `w : Finset I → ℝ`. -/
def polymatroidOfAtoms [Fintype I] [DecidableEq I] (w : Finset I → ℝ) (A : Finset I) : ℝ :=
  ∑ S ∈ entropyAtoms A, w S

/-- Definitional unfolding of `polymatroidOfAtoms`. -/
lemma polymatroidOfAtoms_def [Fintype I] [DecidableEq I] (w : Finset I → ℝ) (A : Finset I) :
    polymatroidOfAtoms w A = ∑ S ∈ entropyAtoms A, w S := rfl

/-- Evaluation formula for `polymatroidOfAtoms`. -/
@[simp, grind =]
lemma polymatroidOfAtoms_apply [Fintype I] [DecidableEq I] (w : Finset I → ℝ) (A : Finset I) :
    polymatroidOfAtoms w A = ∑ S ∈ entropyAtoms A, w S := rfl

/-- `polymatroidOfAtoms w` vanishes on the empty set. -/
@[simp 1100, grind =]
theorem polymatroidOfAtoms_empty [Fintype I] [DecidableEq I] (w : Finset I → ℝ) :
    polymatroidOfAtoms w ∅ = 0 := by
  rw [polymatroidOfAtoms_def, entropyAtoms_empty, Finset.sum_empty]

/-- **Yeung's existence theorem**: for any atom weight function `w : Finset I → ℝ`, the $I$-measure
atoms of `polymatroidOfAtoms w` recover `w S` on every nonempty `S : Finset I`. -/
theorem iMeasureAtom_polymatroidOfAtoms [Fintype I] [DecidableEq I] (w : Finset I → ℝ)
    {S : Finset I} (hS : S.Nonempty) :
    iMeasureAtom (polymatroidOfAtoms w) S = w S :=
  iMeasureAtom_unique (polymatroidOfAtoms_empty w) (fun _ ↦ rfl) hS

/-- Any nonnegative atom weight function `w` generates a polymatroid rank function
`polymatroidOfAtoms w`. -/
theorem isPolymatroidRank_polymatroidOfAtoms [Fintype I] [DecidableEq I] {w : Finset I → ℝ}
    (hw : ∀ S : Finset I, S.Nonempty → 0 ≤ w S) :
    IsPolymatroidRank (polymatroidOfAtoms w) := by
  refine ⟨polymatroidOfAtoms_empty w, fun A B hAB ↦ ?_, fun A B ↦ ?_⟩
  · rw [polymatroidOfAtoms_def, polymatroidOfAtoms_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) (fun S hS _ ↦ ?_)
    · obtain ⟨x, hx⟩ := mem_entropyAtoms_iff.mp hS
      obtain ⟨hxS, hxA⟩ := Finset.mem_inter.mp hx
      exact mem_entropyAtoms_iff.mpr ⟨x, Finset.mem_inter.mpr ⟨hxS, hAB hxA⟩⟩
    · obtain ⟨x, hx⟩ := mem_entropyAtoms_iff.mp hS
      exact hw S ⟨x, (Finset.mem_inter.mp hx).1⟩
  · have h1 : (A \ B) ∪ (A ∩ B) = A := Finset.sdiff_union_inter A B
    have h2 : (B \ A) ∪ (A ∩ B) = B := by
      rw [Finset.inter_comm]; exact Finset.sdiff_union_inter B A
    have h3 : (A \ B) ∪ (B \ A) ∪ (A ∩ B) = A ∪ B := by ext x; simp; tauto
    have hsub := sum_iMeasureSet_eq_sub w (A \ B) (B \ A) (A ∩ B)
    rw [h1, h2, h3] at hsub
    have hnn : 0 ≤ ∑ S ∈ iMeasureSet (A \ B) (B \ A) (A ∩ B), w S := by
      refine Finset.sum_nonneg fun S hS ↦ ?_
      obtain ⟨x, hx⟩ := (mem_iMeasureSet_iff.mp hS).1
      exact hw S ⟨x, (Finset.mem_inter.mp hx).1⟩
    rw [polymatroidOfAtoms_def, polymatroidOfAtoms_def, polymatroidOfAtoms_def,
      polymatroidOfAtoms_def]
    linarith

/-- A set function `h : Finset I → ℝ` is a *positive polymatroid* (or *I-positive set function*)
if `h ∅ = 0` and every nonempty $I$-measure atom `iMeasureAtom h S` is nonnegative. -/
def IsPositivePolymatroid [Fintype I] [DecidableEq I] (h : Finset I → ℝ) : Prop :=
  h ∅ = 0 ∧ ∀ S : Finset I, S.Nonempty → 0 ≤ iMeasureAtom h S

/-- Definitional unfolding of `IsPositivePolymatroid`. -/
lemma isPositivePolymatroid_def [Fintype I] [DecidableEq I] (h : Finset I → ℝ) :
    IsPositivePolymatroid h =
      (h ∅ = 0 ∧ ∀ S : Finset I, S.Nonempty → 0 ≤ iMeasureAtom h S) := rfl

/-- Equivalence characterization of `IsPositivePolymatroid`. -/
@[simp, grind =]
lemma isPositivePolymatroid_iff [Fintype I] [DecidableEq I] {h : Finset I → ℝ} :
    IsPositivePolymatroid h ↔
      h ∅ = 0 ∧ ∀ S : Finset I, S.Nonempty → 0 ≤ iMeasureAtom h S := Iff.rfl

/-- A positive polymatroid vanishes on `∅`. -/
theorem IsPositivePolymatroid.map_empty [Fintype I] [DecidableEq I] {h : Finset I → ℝ}
    (hh : IsPositivePolymatroid h) : h ∅ = 0 := hh.1

/-- Every nonempty $I$-measure atom of a positive polymatroid is nonnegative. -/
theorem IsPositivePolymatroid.atom_nonneg [Fintype I] [DecidableEq I] {h : Finset I → ℝ}
    (hh : IsPositivePolymatroid h) {S : Finset I} (hS : S.Nonempty) :
    0 ≤ iMeasureAtom h S := hh.2 S hS

/-- Every positive polymatroid is a polymatroid rank function. -/
theorem IsPositivePolymatroid.isPolymatroidRank [Fintype I] [DecidableEq I] {h : Finset I → ℝ}
    (hh : IsPositivePolymatroid h) : IsPolymatroidRank h := by
  have heq : h = polymatroidOfAtoms (iMeasureAtom h) :=
    funext fun A ↦ (sum_iMeasureAtom_entropyAtoms hh.map_empty A).symm
  rw [heq]
  exact isPolymatroidRank_polymatroidOfAtoms hh.2

/-- Any nonnegative atom weight function `w` generates a positive polymatroid
`polymatroidOfAtoms w`. -/
theorem isPositivePolymatroid_polymatroidOfAtoms [Fintype I] [DecidableEq I] {w : Finset I → ℝ}
    (hw : ∀ S : Finset I, S.Nonempty → 0 ≤ w S) :
    IsPositivePolymatroid (polymatroidOfAtoms w) :=
  ⟨polymatroidOfAtoms_empty w, fun S hS ↦ (iMeasureAtom_polymatroidOfAtoms w hS).symm ▸ hw S hS⟩

/-- The identically zero function on `Finset I` is a positive polymatroid. -/
theorem IsPositivePolymatroid.zero [Fintype I] [DecidableEq I] :
    IsPositivePolymatroid (fun _ : Finset I ↦ (0 : ℝ)) :=
  ⟨rfl, fun S _ ↦ by simp⟩

/-- Pointwise sums of positive polymatroids are positive polymatroids. -/
theorem IsPositivePolymatroid.add [Fintype I] [DecidableEq I] {f g : Finset I → ℝ}
    (hf : IsPositivePolymatroid f) (hg : IsPositivePolymatroid g) :
    IsPositivePolymatroid (fun S ↦ f S + g S) := by
  refine ⟨by simp [hf.map_empty, hg.map_empty], fun S hS ↦ ?_⟩
  have hlin : iMeasureAtom (fun T ↦ f T + g T) S = iMeasureAtom f S + iMeasureAtom g S := by
    simp only [iMeasureAtom_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    ring
  rw [hlin]
  exact add_nonneg (hf.atom_nonneg hS) (hg.atom_nonneg hS)

/-- Nonnegative scalar multiples of positive polymatroids are positive polymatroids. -/
theorem IsPositivePolymatroid.const_mul [Fintype I] [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPositivePolymatroid f) {c : ℝ} (hc : 0 ≤ c) :
    IsPositivePolymatroid (fun S ↦ c * f S) := by
  refine ⟨by simp [hf.map_empty], fun S hS ↦ ?_⟩
  have hlin : iMeasureAtom (fun T ↦ c * f T) S = c * iMeasureAtom f S := by
    simp only [iMeasureAtom_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    ring
  rw [hlin]
  exact mul_nonneg hc (hf.atom_nonneg hS)

end IMeasure

/-! ### Non-vacuity and strict-inclusion witness on `Fin 3` -/

section Witnesses

/-- **Non-vacuity and strict inclusion of positive polymatroids**: on `Fin 3`, there exists a
nontrivial positive polymatroid with strictly positive total entropy, while the two-bit XOR
polymatroid rank function $h(S) = 0$ ($S = \emptyset$), $1$ ($|S| = 1$), $2$ ($|S| \ge 2$)
satisfies `IsPolymatroidRank h` yet has negative top atom `iMeasureAtom h Finset.univ = -1 < 0`
and hence fails `IsPositivePolymatroid h`. -/
theorem exists_fin_three_positive_and_nonpositive_polymatroid :
    (∃ f : Finset (Fin 3) → ℝ, IsPositivePolymatroid f ∧ 0 < f Finset.univ) ∧
      (∃ h : Finset (Fin 3) → ℝ, IsPolymatroidRank h ∧
        iMeasureAtom h Finset.univ = -1 ∧ ¬ IsPositivePolymatroid h) := by
  refine ⟨?_, ?_⟩
  · refine ⟨polymatroidOfAtoms (fun _ ↦ 1),
      isPositivePolymatroid_polymatroidOfAtoms (fun _ _ ↦ zero_le_one), ?_⟩
    rw [polymatroidOfAtoms_def]
    have huniv_mem : (Finset.univ : Finset (Fin 3)) ∈ entropyAtoms Finset.univ :=
      mem_entropyAtoms_iff.mpr ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_univ 0, Finset.mem_univ 0⟩⟩
    exact zero_lt_one.trans_le (Finset.single_le_sum (fun _ _ ↦ zero_le_one) huniv_mem)
  · let φ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n = 1 then 1 else 2
    have hφ_mono : Monotone φ := by
      intro a b hab
      dsimp only [φ]
      split_ifs <;> first | linarith | (exfalso; omega)
    have hφ_sub : ∀ a b c : ℕ, c ≤ a → c ≤ b → φ (a + b - c) + φ c ≤ φ a + φ b := by
      intro a b c hca hcb
      dsimp only [φ]
      split_ifs <;> first | linarith | (exfalso; omega)
    let h : Finset (Fin 3) → ℝ := fun S ↦ if S = ∅ then 0 else if S.card = 1 then 1 else 2
    have hcard_form : ∀ S : Finset (Fin 3), h S = φ S.card := fun S ↦ by
      simp [h, φ, Finset.card_eq_zero]
    have hrank : IsPolymatroidRank h := by
      refine ⟨by simp [h], fun A B hAB ↦ ?_, fun A B ↦ ?_⟩
      · rw [hcard_form A, hcard_form B]
        exact hφ_mono (Finset.card_le_card hAB)
      · have hsum : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
          Finset.card_union_add_card_inter A B
        rw [hcard_form (A ∪ B), hcard_form (A ∩ B), hcard_form A, hcard_form B,
          Nat.eq_sub_of_add_eq hsum]
        exact hφ_sub A.card B.card (A ∩ B).card
          (Finset.card_le_card Finset.inter_subset_left)
          (Finset.card_le_card Finset.inter_subset_right)
    have hatom : iMeasureAtom h Finset.univ = -1 := by
      rw [iMeasureAtom_def]
      have huniv_val : h Finset.univ = 2 := by
        rw [hcard_form]
        simp [φ, Fintype.card_fin]
      have hterm : ∀ T ∈ (Finset.univ : Finset (Fin 3)).powerset,
          (-1 : ℝ) ^ ((Finset.univ : Finset (Fin 3)).card - T.card) *
              (h Finset.univ - h (Finset.univ \ T)) =
            (-1 : ℝ) ^ (3 - T.card) * (2 - φ (3 - T.card)) := by
        intro T hT
        have hsdiff : (Finset.univ \ T).card = 3 - T.card := by
          rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT),
            Finset.card_univ, Fintype.card_fin]
        rw [huniv_val, Finset.card_univ, Fintype.card_fin, hcard_form (Finset.univ \ T), hsdiff]
      rw [Finset.sum_congr rfl hterm,
        Finset.sum_powerset_apply_card (fun m : ℕ ↦ (-1 : ℝ) ^ (3 - m) * (2 - φ (3 - m)))]
      rw [Finset.card_univ, Fintype.card_fin]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, nsmul_eq_mul, φ]
      norm_num
    refine ⟨h, hrank, hatom, fun hpos ↦ ?_⟩
    linarith [hpos.atom_nonneg (Finset.univ_nonempty (α := Fin 3))]

end Witnesses

end InformationTheory

end
