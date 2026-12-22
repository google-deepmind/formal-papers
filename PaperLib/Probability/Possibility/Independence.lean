module

public import PaperLib.Probability.Possibility.CompleteMeasure

/-!
# Possibilistic Independence and Non-Interactive Product Spaces

This module formalizes pairwise and mutual possibilistic independence (`IsPossibilisticIndep` and
`IsPossibilisticIndepFamily`) of fuzzy variables on a complete possibility space `(Ω, Pos)`,
invariance under coordinatewise transformations and finite sums
(`IsPossibilisticIndepFamily.indep_sum`), and canonical non-interactive product possibility spaces
(`nonInteractiveProductMembership`) induced by normalized unit-interval marginal distributions.

## Main declarations

- `ProbabilityTheory.IsPossibilisticIndep`, `ProbabilityTheory.IsPossibilisticIndepFamily`:
  pairwise and finite-family min-product independence under `Pos`.
- `ProbabilityTheory.isPossibilisticIndep_const_right`,
  `ProbabilityTheory.isPossibilisticIndep_comp`,
  `ProbabilityTheory.isPossibilisticIndep_neg`, `ProbabilityTheory.isPossibilisticIndepFamily_comp`,
  `ProbabilityTheory.IsPossibilisticIndepFamily.indep_sum`: invariance of independence under
  constants, deterministic transforms, negation, and disjoint finite sums.
- `ProbabilityTheory.nonInteractiveProductMembership`,
  `ProbabilityTheory.isUnitIntervalValued_of_isNonInteractiveMembership`,
  `ProbabilityTheory.isNormalizedMembership_of_isNonInteractiveMembership`,
  `ProbabilityTheory.isPossibilityDistribution_of_isNonInteractiveMembership`,
  `ProbabilityTheory.isPossibilisticIndepFamily_of_isNonInteractiveMembership`: product-space
  constructions linking `FuzzySet.IsNonInteractiveMembership` to marginal possibility distributions
  and mutual possibilistic independence.

## References

* Irina Georgescu, *Inventory problems and the parametric measure $m_{\lambda}$*,
  arXiv:2408.02700 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace ProbabilityTheory

section PossibilisticIndependence

variable {Ω : Type*}

/-- Possibilistic independence of two fuzzy variables `ξ₁, ξ₂ : Ω → ℝ`:
`Pos (ξ₁ ⁻¹' A ∩ ξ₂ ⁻¹' B) = min (Pos (ξ₁ ⁻¹' A)) (Pos (ξ₂ ⁻¹' B))` for all `A B : Set ℝ`. -/
def IsPossibilisticIndep (Pos : CompletePossibilityMeasure Ω) (ξ₁ ξ₂ : Ω → ℝ) : Prop :=
  ∀ A B : Set ℝ, Pos (ξ₁ ⁻¹' A ∩ ξ₂ ⁻¹' B) = min (Pos (ξ₁ ⁻¹' A)) (Pos (ξ₂ ⁻¹' B))

/-- Definitional unfolding of `IsPossibilisticIndep`. -/
@[simp, grind =]
lemma isPossibilisticIndep_iff {Pos : CompletePossibilityMeasure Ω} {ξ₁ ξ₂ : Ω → ℝ} :
    IsPossibilisticIndep Pos ξ₁ ξ₂ ↔
      ∀ A B : Set ℝ, Pos (ξ₁ ⁻¹' A ∩ ξ₂ ⁻¹' B) = min (Pos (ξ₁ ⁻¹' A)) (Pos (ξ₂ ⁻¹' B)) := Iff.rfl

/-- Symmetry of possibilistic independence. -/
theorem IsPossibilisticIndep.symm {Pos : CompletePossibilityMeasure Ω} {ξ₁ ξ₂ : Ω → ℝ}
    (h : IsPossibilisticIndep Pos ξ₁ ξ₂) :
    IsPossibilisticIndep Pos ξ₂ ξ₁ := fun A B ↦ by
  rw [Set.inter_comm, h B A, min_comm]

/-- Every fuzzy variable is possibilistically independent of any constant fuzzy variable. -/
theorem isPossibilisticIndep_const_right (Pos : CompletePossibilityMeasure Ω) (ξ : Ω → ℝ)
    (c : ℝ) :
    IsPossibilisticIndep Pos ξ (fun _ ↦ c) := by
  intro A B
  by_cases hc : c ∈ B
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' B = Set.univ := Set.eq_univ_of_forall fun _ ↦ hc
    rw [hpre, Set.inter_univ, Pos.apply_univ, min_eq_left (Pos.apply_le_one _)]
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' B = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ hc
    rw [hpre, Set.inter_empty, Pos.apply_empty, min_eq_right (Pos.apply_nonneg _)]

/-- Post-composition preserves pairwise possibilistic independence. -/
theorem isPossibilisticIndep_comp {Pos : CompletePossibilityMeasure Ω} {ξ₁ ξ₂ : Ω → ℝ}
    (h : IsPossibilisticIndep Pos ξ₁ ξ₂) (f₁ f₂ : ℝ → ℝ) :
    IsPossibilisticIndep Pos (f₁ ∘ ξ₁) (f₂ ∘ ξ₂) := fun A B ↦ by
  simpa only [Set.preimage_comp] using h (f₁ ⁻¹' A) (f₂ ⁻¹' B)

/-- Negation preserves pairwise possibilistic independence. -/
theorem isPossibilisticIndep_neg {Pos : CompletePossibilityMeasure Ω} {ξ₁ ξ₂ : Ω → ℝ}
    (h : IsPossibilisticIndep Pos ξ₁ ξ₂) :
    IsPossibilisticIndep Pos (-ξ₁) (-ξ₂) :=
  isPossibilisticIndep_comp h Neg.neg Neg.neg

/-- Mutual possibilistic independence of a family `ξ : ι → Ω → ℝ`: for every nonempty
`s : Finset ι` and sets `A : ι → Set ℝ`,
`Pos (⋂ i ∈ s, (ξ i) ⁻¹' A i) = s.inf' hs (fun i ↦ Pos ((ξ i) ⁻¹' A i))`. -/
def IsPossibilisticIndepFamily {ι : Type*} (Pos : CompletePossibilityMeasure Ω)
    (ξ : ι → Ω → ℝ) : Prop :=
  ∀ (s : Finset ι) (hs : s.Nonempty) (A : ι → Set ℝ),
    Pos (⋂ i ∈ s, (ξ i) ⁻¹' (A i)) = s.inf' hs (fun i ↦ Pos ((ξ i) ⁻¹' (A i)))

/-- Definitional unfolding of `IsPossibilisticIndepFamily`. -/
@[simp, grind =]
lemma isPossibilisticIndepFamily_iff {ι : Type*} {Pos : CompletePossibilityMeasure Ω}
    {ξ : ι → Ω → ℝ} :
    IsPossibilisticIndepFamily Pos ξ ↔
      ∀ (s : Finset ι) (hs : s.Nonempty) (A : ι → Set ℝ),
        Pos (⋂ i ∈ s, (ξ i) ⁻¹' (A i)) = s.inf' hs (fun i ↦ Pos ((ξ i) ⁻¹' (A i))) := Iff.rfl

/-- Post-composition preserves mutual possibilistic independence. -/
theorem isPossibilisticIndepFamily_comp {ι : Type*} {Pos : CompletePossibilityMeasure Ω}
    {ξ : ι → Ω → ℝ} (h : IsPossibilisticIndepFamily Pos ξ) (f : ι → ℝ → ℝ) :
    IsPossibilisticIndepFamily Pos (fun i ↦ f i ∘ ξ i) := fun s hs A ↦ by
  simpa only [Set.preimage_comp] using h s hs (fun i ↦ (f i) ⁻¹' (A i))

private lemma min_sSup_eq_sSup_image {a : ℝ} {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    min a (sSup S) = sSup ((min a) '' S) := by
  apply le_antisymm
  · by_cases hlt : sSup ((min a) '' S) < min a (sSup S)
    · have ha : sSup ((min a) '' S) < a := lt_of_lt_of_le hlt (min_le_left _ _)
      have hs : sSup S ≤ sSup ((min a) '' S) := csSup_le hne fun y hy ↦ by
        have hle : min a y ≤ sSup ((min a) '' S) :=
          le_csSup ⟨a, by rintro _ ⟨u, -, rfl⟩; exact min_le_left _ _⟩ ⟨y, hy, rfl⟩
        by_cases hya : a ≤ y
        · exact absurd (by simpa [min_eq_left hya] using hle) ha.not_ge
        · rw [min_eq_right (not_le.mp hya).le] at hle; exact hle
      exact absurd hlt (not_lt.mpr ((min_le_right _ _).trans hs))
    · exact not_lt.mp hlt
  · exact csSup_le (hne.image _) fun _ ⟨y, hy, h⟩ ↦
      h ▸ le_min (min_le_left _ _) ((min_le_right _ _).trans (le_csSup hbdd hy))

/-- If `ξ : ι → Ω → ℝ` is a mutually independent family and `i ∉ s`, then `f i ∘ ξ i` is
independent of the finite sum `∑ j ∈ s, f j ∘ ξ j`. -/
theorem IsPossibilisticIndepFamily.indep_sum {ι : Type*} {Pos : CompletePossibilityMeasure Ω}
    {ξ : ι → Ω → ℝ} (h : IsPossibilisticIndepFamily Pos ξ) (f : ι → ℝ → ℝ) {s : Finset ι}
    {i : ι} (hi : i ∉ s) :
    IsPossibilisticIndep Pos (fun ω ↦ f i (ξ i ω)) (fun ω ↦ ∑ j ∈ s, f j (ξ j ω)) := by
  classical
  have hfc := isPossibilisticIndepFamily_comp h f
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using isPossibilisticIndep_const_right Pos (fun ω ↦ f i (ξ i ω)) 0
  intro A B
  let C : Set (s → ℝ) := {v | ∑ j : s, v j ∈ B}
  have hpreB : (fun ω ↦ ∑ j ∈ s, f j (ξ j ω)) ⁻¹' B =
      ⋃ v ∈ C, ⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, C, Set.mem_ofPred_eq,
      Finset.univ_eq_attach, Set.mem_singleton_iff]
    constructor
    · intro hB
      refine ⟨fun j ↦ f j.val (ξ j.val ω), ?_, fun _ ↦ rfl⟩
      simpa only [Finset.sum_attach s (fun j ↦ f j (ξ j ω))] using hB
    · rintro ⟨v, hv, hω⟩
      have hsum : ∑ j ∈ s, f j (ξ j ω) = ∑ j : s, v j := by
        rw [← Finset.sum_attach s (fun j ↦ f j (ξ j ω))]
        exact Finset.sum_congr rfl fun j _ ↦ hω j
      rwa [hsum]
  rcases C.eq_empty_or_nonempty with hC_empty | ⟨v₀, hv₀⟩
  · have hBe : (fun ω ↦ ∑ j ∈ s, f j (ξ j ω)) ⁻¹' B = ∅ := by
      rw [hpreB]; simp [hC_empty]
    rw [hBe, Set.inter_empty, Pos.apply_empty, min_eq_right (Pos.apply_nonneg _)]
  have hinter_eq : (fun ω ↦ f i (ξ i ω)) ⁻¹' A ∩ (fun ω ↦ ∑ j ∈ s, f j (ξ j ω)) ⁻¹' B =
      ⋃ v : C, (f i ∘ ξ i) ⁻¹' A ∩ ⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v.val j} := by
    rw [hpreB]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Set.mem_iUnion,
      Set.mem_iInter, Subtype.exists]
    exact ⟨fun ⟨hA, v, hv, hω⟩ ↦ ⟨v, hv, hA, hω⟩, fun ⟨v, hv, hA, hω⟩ ↦ ⟨hA, v, hv, hω⟩⟩
  have hsingle : ∀ v : s → ℝ,
      Pos (⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v j}) = s.inf' hs (fun j ↦
        Pos ((f j ∘ ξ j) ⁻¹' (if hjs : j ∈ s then {v ⟨j, hjs⟩} else Set.univ))) := by
    intro v
    have hset : (⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v j}) =
        ⋂ j ∈ s, (f j ∘ ξ j) ⁻¹' (if hjs : j ∈ s then {v ⟨j, hjs⟩} else Set.univ) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Function.comp_apply, Subtype.forall,
        Set.mem_singleton_iff]
      exact ⟨fun h j hj ↦ by simp [hj, h j hj], fun h j hj ↦ by simpa [hj] using h j hj⟩
    rw [hset]
    exact hfc s hs _
  have hpair : ∀ v : s → ℝ,
      Pos ((f i ∘ ξ i) ⁻¹' A ∩ ⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v j}) =
        min (Pos ((f i ∘ ξ i) ⁻¹' A)) (Pos (⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v j})) := by
    intro v
    let G : ι → Set ℝ := fun k ↦
      if k = i then A else if hks : k ∈ s then {v ⟨k, hks⟩} else Set.univ
    have hset : (f i ∘ ξ i) ⁻¹' A ∩ ⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v j} =
        ⋂ k ∈ insert i s, (f k ∘ ξ k) ⁻¹' G k := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Set.mem_iInter,
        Finset.mem_insert, Subtype.forall, G]
      constructor
      · rintro ⟨hA, hS⟩ k (rfl | hks)
        · simp [hA]
        · have hki : k ≠ i := fun hki ↦ hi (hki ▸ hks)
          simpa [hki, hks] using hS k hks
      · intro hK
        refine ⟨by simpa using hK i (Or.inl rfl), fun k hks ↦ ?_⟩
        have hki : k ≠ i := fun hki ↦ hi (hki ▸ hks)
        simpa [hki, hks] using hK k (Or.inr hks)
    rw [hset, hfc (insert i s) (Finset.insert_nonempty i s) G,
      Finset.inf'_insert (H := hs) (f := fun k ↦ Pos ((f k ∘ ξ k) ⁻¹' G k))]
    congr 1
    · simp [G]
    · rw [hsingle v]
      refine Finset.inf'_congr hs rfl fun j hj ↦ ?_
      have hji : j ≠ i := fun hji ↦ hi (hji ▸ hj)
      simp [G, hji, hj]
  have hPosB : Pos ((fun ω ↦ ∑ j ∈ s, f j (ξ j ω)) ⁻¹' B) =
      sSup (Set.range fun v : C ↦ Pos (⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v.val j})) := by
    have hpreB' : (fun ω ↦ ∑ j ∈ s, f j (ξ j ω)) ⁻¹' B =
        ⋃ v : C, ⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v.val j} := by
      rw [hpreB]
      ext ω; simp
    rw [hpreB', Pos.apply_iUnion, iSup]
  rw [hinter_eq, Pos.apply_iUnion]
  have h1 : (⨆ v : C, Pos ((f i ∘ ξ i) ⁻¹' A ∩ ⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v.val j})) =
      sSup (Set.range fun v : C ↦
        min (Pos ((f i ∘ ξ i) ⁻¹' A)) (Pos (⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v.val j}))) := by
    simp_rw [hpair]; rfl
  have hrange : (Set.range fun v : C ↦
      min (Pos ((f i ∘ ξ i) ⁻¹' A)) (Pos (⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v.val j}))) =
      (min (Pos ((f i ∘ ξ i) ⁻¹' A))) ''
        Set.range (fun v : C ↦ Pos (⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v.val j})) := by
    ext x; simp
  have hneC : (Set.range (fun v : C ↦ Pos (⋂ j : s, (f j.val ∘ ξ j.val) ⁻¹' {v.val j}))).Nonempty :=
    ⟨_, ⟨⟨v₀, hv₀⟩, rfl⟩⟩
  have hcomp : Pos ((f i ∘ ξ i) ⁻¹' A) = Pos ((fun ω ↦ f i (ξ i ω)) ⁻¹' A) := rfl
  rw [h1, hrange, hPosB, hcomp]
  exact (min_sSup_eq_sSup_image hneC
    ⟨1, by rintro _ ⟨v, rfl⟩; exact Pos.apply_le_one _⟩).symm

end PossibilisticIndependence

section ProductPossibility

/-- Canonical non-interactive product membership function `x ↦ inf_i μ_i (x_i)` on a finite
nonempty product space `∀ i, α i`. -/
def nonInteractiveProductMembership {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → Type*}
    (μ : ∀ i, α i → ℝ) (x : ∀ i, α i) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ μ i (x i)

/-- Definitional unfolding of `nonInteractiveProductMembership`. -/
lemma nonInteractiveProductMembership_def {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → Type*}
    (μ : ∀ i, α i → ℝ) :
    nonInteractiveProductMembership μ =
      fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ μ i (x i) := rfl

/-- Evaluation formula for `nonInteractiveProductMembership`. -/
@[simp, grind =]
lemma nonInteractiveProductMembership_apply {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → Type*}
    (μ : ∀ i, α i → ℝ) (x : ∀ i, α i) :
    nonInteractiveProductMembership μ x =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ μ i (x i) := rfl

/-- `nonInteractiveProductMembership` satisfies `FuzzySet.IsNonInteractiveMembership` on
`Set.pi Set.univ fun _ ↦ Set.univ`. -/
theorem isNonInteractiveMembership_nonInteractiveProductMembership {ι : Type*} [Fintype ι]
    [Nonempty ι] {α : ι → Type*} (μ : ∀ i, α i → ℝ) :
    FuzzySet.IsNonInteractiveMembership (nonInteractiveProductMembership μ) μ
      (fun _ ↦ Set.univ) := fun _ _ ↦ rfl

/-- Any non-interactive joint membership with unit-interval-valued marginals is
unit-interval-valued on `Set.univ`. -/
theorem isUnitIntervalValued_of_isNonInteractiveMembership {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → Type*} {μJ : (∀ i, α i) → ℝ} {μ : ∀ i, α i → ℝ}
    (hnon : FuzzySet.IsNonInteractiveMembership μJ μ (fun _ ↦ Set.univ))
    (hunit : ∀ i, FuzzySet.IsUnitIntervalValued (μ i) Set.univ) :
    FuzzySet.IsUnitIntervalValued μJ Set.univ := by
  refine ⟨fun x _ ↦ ?_⟩
  rw [hnon x (fun _ _ ↦ trivial)]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨(Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hunit i).nonneg trivial,
    (Finset.inf'_le (f := fun i ↦ μ i (x i)) (Finset.mem_univ i₀)).trans
      ((hunit i₀).le_one trivial)⟩

/-- Any non-interactive joint membership with normalized unit-interval marginals is normalized on
`Set.univ`. -/
theorem isNormalizedMembership_of_isNonInteractiveMembership {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → Type*} {μJ : (∀ i, α i) → ℝ} {μ : ∀ i, α i → ℝ}
    (hnon : FuzzySet.IsNonInteractiveMembership μJ μ (fun _ ↦ Set.univ))
    (hunit : ∀ i, FuzzySet.IsUnitIntervalValued (μ i) Set.univ)
    (hnorm : ∀ i, FuzzySet.IsNormalizedMembership (μ i) Set.univ) :
    FuzzySet.IsNormalizedMembership μJ Set.univ := by
  have hJu := isUnitIntervalValued_of_isNonInteractiveMembership hnon hunit
  have hex0 : ∀ i : ι, ∃ xi : α i, True := fun i ↦ by
    obtain ⟨xi, _⟩ := (hnorm i).1; exact ⟨xi, trivial⟩
  choose x₀ _ using hex0
  have hne : (Set.univ : Set (∀ i, α i)).Nonempty := ⟨x₀, trivial⟩
  refine ⟨hne, hJu.bddAbove_image, le_antisymm ?_ ?_⟩
  · exact csSup_le (hne.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ hJu.le_one hx
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hex : ∀ i : ι, ∃ xi : α i, 1 - ε < μ i xi := fun i ↦ by
      have h1 : 1 - ε < sSup (μ i '' Set.univ) := by rw [(hnorm i).2.2]; linarith
      obtain ⟨_, ⟨xi, -, rfl⟩, hxi⟩ := exists_lt_of_lt_csSup ((hnorm i).1.image _) h1
      exact ⟨xi, hxi⟩
    choose x hx using hex
    have hinf : 1 - ε ≤ μJ x := by
      rw [hnon x (fun _ _ ↦ trivial)]
      exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hx i).le
    have hle := hinf.trans (le_csSup hJu.bddAbove_image ⟨x, trivial, rfl⟩)
    linarith

private lemma apply_nonInteractive_iInter_pi {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → Type*}
    {μJ : (∀ i, α i) → ℝ} {μ : ∀ i, α i → ℝ}
    (hnon : FuzzySet.IsNonInteractiveMembership μJ μ (fun _ ↦ Set.univ))
    (hunit : ∀ i, FuzzySet.IsUnitIntervalValued (μ i) Set.univ)
    (hnorm : ∀ i, FuzzySet.IsNormalizedMembership (μ i) Set.univ)
    (s : Finset ι) (hs : s.Nonempty) (A : ∀ i, Set (α i)) :
    let hJu := isUnitIntervalValued_of_isNonInteractiveMembership hnon hunit
    let hJn := isNormalizedMembership_of_isNonInteractiveMembership hnon hunit hnorm
    CompletePossibilityMeasure.ofDistribution μJ hJu hJn
        (⋂ i ∈ s, (fun x : ∀ j, α j ↦ x i) ⁻¹' A i) =
      s.inf' hs (fun i ↦ sSup (μ i '' A i)) := by
  classical
  dsimp only
  let hJu := isUnitIntervalValued_of_isNonInteractiveMembership hnon hunit
  let hJn := isNormalizedMembership_of_isNonInteractiveMembership hnon hunit hnorm
  by_cases hEmpty : ∃ i ∈ s, A i = ∅
  · obtain ⟨i₀, hi₀, hAe⟩ := hEmpty
    have hE : (⋂ i ∈ s, (fun x : ∀ j, α j ↦ x i) ⁻¹' A i) = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro h; have := h i₀ hi₀; rw [hAe] at this; exact this
    have hinf_nonneg : 0 ≤ s.inf' hs (fun i ↦ sSup (μ i '' A i)) := by
      rw [Finset.le_inf'_iff hs]
      intro i _
      rcases (A i).eq_empty_or_nonempty with hAi_empty | hAi
      · rw [hAi_empty, Set.image_empty, Real.sSup_empty]
      · obtain ⟨y, hy⟩ := hAi
        exact ((hunit i).nonneg trivial).trans (le_csSup
          ((hunit i).bddAbove_image.mono (Set.image_mono (Set.subset_univ _))) ⟨y, hy, rfl⟩)
    have hinf_le : s.inf' hs (fun i ↦ sSup (μ i '' A i)) ≤ 0 :=
      (Finset.inf'_le (f := fun i ↦ sSup (μ i '' A i)) hi₀).trans (by simp [hAe])
    rw [CompletePossibilityMeasure.ofDistribution_apply, hE, Set.image_empty, Real.sSup_empty]
    exact (le_antisymm hinf_le hinf_nonneg).symm
  · push Not at hEmpty
    have hne_inter : (⋂ i ∈ s, (fun x : ∀ j, α j ↦ x i) ⁻¹' A i).Nonempty := by
      have hex : ∀ i : ι, ∃ y : α i, i ∈ s → y ∈ A i := fun i ↦ by
        by_cases his : i ∈ s
        · obtain ⟨y, hy⟩ := hEmpty i his
          exact ⟨y, fun _ ↦ hy⟩
        · obtain ⟨y, _⟩ := (hnorm i).1
          exact ⟨y, fun h ↦ absurd h his⟩
      choose y hy using hex
      exact ⟨y, by simpa using fun i his ↦ hy i his⟩
    apply le_antisymm
    · rw [CompletePossibilityMeasure.ofDistribution_apply]
      refine csSup_le (hne_inter.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [Finset.le_inf'_iff hs]
      intro i his
      have hxAi : x i ∈ A i := by simpa using (Set.mem_iInter₂.mp hx) i his
      rw [hnon x (fun _ _ ↦ trivial)]
      exact (Finset.inf'_le (f := fun j ↦ μ j (x j)) (Finset.mem_univ i)).trans
        (le_csSup ((hunit i).bddAbove_image.mono (Set.image_mono (Set.subset_univ _)))
          ⟨x i, hxAi, rfl⟩)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hex : ∀ i : ι, ∃ y : α i, (i ∈ s → y ∈ A i) ∧
          s.inf' hs (fun j ↦ sSup (μ j '' A j)) - ε < μ i y := fun i ↦ by
        by_cases his : i ∈ s
        · have hneAi := hEmpty i his
          have hlt : s.inf' hs (fun j ↦ sSup (μ j '' A j)) - ε < sSup (μ i '' A i) :=
            lt_of_lt_of_le (sub_lt_self _ hε)
              (Finset.inf'_le (f := fun j ↦ sSup (μ j '' A j)) his)
          obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup (hneAi.image _) hlt
          exact ⟨y, fun _ ↦ hy, hy_gt⟩
        · have h1 : s.inf' hs (fun j ↦ sSup (μ j '' A j)) - ε < sSup (μ i '' Set.univ) := by
            obtain ⟨j₀, hj₀⟩ := id hs
            have hj_le : sSup (μ j₀ '' A j₀) ≤ 1 := by
              have hneJ := hEmpty j₀ hj₀
              exact csSup_le (hneJ.image _) fun _ ⟨z, _, hz⟩ ↦ hz ▸ (hunit j₀).le_one trivial
            have hle1 : s.inf' hs (fun j ↦ sSup (μ j '' A j)) ≤ 1 :=
              (Finset.inf'_le (f := fun j ↦ sSup (μ j '' A j)) hj₀).trans hj_le
            rw [(hnorm i).2.2]; linarith
          obtain ⟨_, ⟨y, -, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup ((hnorm i).1.image _) h1
          exact ⟨y, fun h ↦ absurd h his, hy_gt⟩
      choose y hyA hy_gt using hex
      have hy_mem : y ∈ ⋂ i ∈ s, (fun x : ∀ j, α j ↦ x i) ⁻¹' A i := by
        simpa using fun i his ↦ hyA i his
      have hy_ge : s.inf' hs (fun j ↦ sSup (μ j '' A j)) - ε ≤ μJ y := by
        rw [hnon y (fun _ _ ↦ trivial)]
        exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hy_gt i).le
      have hle := hy_ge.trans (le_csSup (hJu.bddAbove_image.mono
        (Set.image_mono (Set.subset_univ _))) ⟨y, hy_mem, rfl⟩)
      rw [CompletePossibilityMeasure.ofDistribution_apply]
      linarith

/-- Each coordinate projection on a non-interactive product space `(ι → ℝ)` has marginal
possibility distribution `μ i`. -/
theorem isPossibilityDistribution_of_isNonInteractiveMembership {ι : Type*} [Fintype ι] [Nonempty ι]
    {μJ : (ι → ℝ) → ℝ} {μ : ι → ℝ → ℝ}
    (hnon : FuzzySet.IsNonInteractiveMembership μJ μ (fun _ ↦ Set.univ))
    (hunit : ∀ i, FuzzySet.IsUnitIntervalValued (μ i) Set.univ)
    (hnorm : ∀ i, FuzzySet.IsNormalizedMembership (μ i) Set.univ) (i : ι) :
    IsPossibilityDistribution
      (CompletePossibilityMeasure.ofDistribution μJ
        (isUnitIntervalValued_of_isNonInteractiveMembership hnon hunit)
        (isNormalizedMembership_of_isNonInteractiveMembership hnon hunit hnorm))
      (fun x : ι → ℝ ↦ x i) (μ i) := fun A ↦ by
  classical
  have h := apply_nonInteractive_iInter_pi hnon hunit hnorm {i} (Finset.singleton_nonempty i)
    (fun j ↦ if j = i then A else Set.univ)
  simpa using h

/-- Coordinate projections on a non-interactive product space `(ι → ℝ)` form a mutually
possibilistically independent family `IsPossibilisticIndepFamily`. -/
theorem isPossibilisticIndepFamily_of_isNonInteractiveMembership {ι : Type*} [Fintype ι]
    [Nonempty ι] {μJ : (ι → ℝ) → ℝ} {μ : ι → ℝ → ℝ}
    (hnon : FuzzySet.IsNonInteractiveMembership μJ μ (fun _ ↦ Set.univ))
    (hunit : ∀ i, FuzzySet.IsUnitIntervalValued (μ i) Set.univ)
    (hnorm : ∀ i, FuzzySet.IsNormalizedMembership (μ i) Set.univ) :
    IsPossibilisticIndepFamily
      (CompletePossibilityMeasure.ofDistribution μJ
        (isUnitIntervalValued_of_isNonInteractiveMembership hnon hunit)
        (isNormalizedMembership_of_isNonInteractiveMembership hnon hunit hnorm))
      (fun i x ↦ x i) := by
  intro s hs A
  rw [apply_nonInteractive_iInter_pi hnon hunit hnorm s hs A]
  refine Finset.inf'_congr hs rfl fun i _ ↦ ?_
  exact (isPossibilityDistribution_of_isNonInteractiveMembership hnon hunit hnorm i (A i)).symm

end ProductPossibility

end ProbabilityTheory
