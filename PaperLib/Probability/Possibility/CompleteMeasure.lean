module

public import PaperLib.Logic.ManyValued.FuzzySet
public import PaperLib.Probability.Possibility.Distribution

/-!
# Complete Possibility Measures, Necessity Duality, Credibility, and $m_\lambda$

This module formalizes arbitrary-supremum possibility measures (`CompletePossibilityMeasure`),
arbitrary-infimum dual necessity measures (`CompleteNecessityMeasure`), their complement duality
equivalence (`completePossibilityEquivNecessity`), Yang–Iwamura's convex parametric measure
`CompletePossibilityMeasure.parametricMeasure` ($m_\lambda$), Liu's credibility measure
(`CompletePossibilityMeasure.credibility`), and complete possibility measures induced by normalized
unit-interval possibility distributions (`CompletePossibilityMeasure.ofDistribution`,
`IsRealPossibilityDist.toCompletePossibilityMeasure`).

## Main declarations

- `ProbabilityTheory.CompletePossibilityMeasure`, `ProbabilityTheory.CompleteNecessityMeasure`:
  bundled completely maxitive and completely minitive measures on `Set Ω`, together with the
  forgetful coercion `CompletePossibilityMeasure.toPossibilityMeasure` into finitely maxitive
  `ProbabilityTheory.PossibilityMeasure`.
- `ProbabilityTheory.CompletePossibilityMeasure.necessity`,
  `ProbabilityTheory.CompleteNecessityMeasure.possibility`,
  `ProbabilityTheory.completePossibilityEquivNecessity`: exact complement duality between complete
  possibility and complete necessity measures.
- `ProbabilityTheory.CompletePossibilityMeasure.parametricMeasure`,
  `ProbabilityTheory.CompletePossibilityMeasure.credibility`: convex combinations
  `lam * Pos A + (1 - lam) * Pos.necessity A` and the self-dual credibility case `lam = 1 / 2`,
  including monotonicity in events and parameters, complement inversion, and credibility
  subadditivity.
- `ProbabilityTheory.CompletePossibilityMeasure.ofDistribution`,
  `ProbabilityTheory.IsRealPossibilityDist.toCompletePossibilityMeasure`,
  `ProbabilityTheory.IsPossibilityDistribution`: complete possibility measures
  `A ↦ sSup (μ '' A)` induced by normalized unit-interval possibility distributions and membership
  distributions of fuzzy variables, with complement-dual necessity and $m_\lambda$ formulas.

## References

* Irina Georgescu, *Inventory problems and the parametric measure $m_{\lambda}$*,
  arXiv:2408.02700 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace ProbabilityTheory

section CompletePossibilityAndNecessity

/-- A completely maxitive possibility measure `Pos : Set Ω → [0, 1]` satisfying `(Pos1)`
(`Pos ∅ = 0`, `Pos Set.univ = 1`) and `(Pos2)` (`Pos (⋃₀ 𝒜) = sSup (Pos '' 𝒜)` for arbitrary
families `𝒜 : Set (Set Ω)`). -/
@[ext]
structure CompletePossibilityMeasure (Ω : Type*) where
  /-- The underlying set function mapping events `A : Set Ω` to `[0, 1]`. -/
  toFun : Set Ω → ℝ
  /-- Boundary condition at `∅`. -/
  apply_empty' : toFun ∅ = 0
  /-- Normalization on the full sample space `Set.univ`. -/
  apply_univ' : toFun Set.univ = 1
  /-- Lower bound `0 ≤ Pos A`. -/
  apply_nonneg' : ∀ A : Set Ω, 0 ≤ toFun A
  /-- Upper bound `Pos A ≤ 1`. -/
  apply_le_one' : ∀ A : Set Ω, toFun A ≤ 1
  /-- Complete join-preservation `(Pos2)` for arbitrary families of events. -/
  apply_sUnion' : ∀ 𝒜 : Set (Set Ω), toFun (⋃₀ 𝒜) = sSup (toFun '' 𝒜)

/-- A completely minitive necessity measure `Nec : Set Ω → [0, 1]` satisfying `(Nec1)`
(`Nec ∅ = 0`, `Nec Set.univ = 1`) and `(Nec2)` (`Nec (⋂₀ 𝒜) = sInf (Nec '' 𝒜)` on nonempty
families `𝒜 : Set (Set Ω)`). -/
@[ext]
structure CompleteNecessityMeasure (Ω : Type*) where
  /-- The underlying set function mapping events `A : Set Ω` to `[0, 1]`. -/
  toFun : Set Ω → ℝ
  /-- Boundary condition at `∅`. -/
  apply_empty' : toFun ∅ = 0
  /-- Normalization on the full sample space `Set.univ`. -/
  apply_univ' : toFun Set.univ = 1
  /-- Lower bound `0 ≤ Nec A`. -/
  apply_nonneg' : ∀ A : Set Ω, 0 ≤ toFun A
  /-- Upper bound `Nec A ≤ 1`. -/
  apply_le_one' : ∀ A : Set Ω, toFun A ≤ 1
  /-- Complete meet-preservation `(Nec2)` for nonempty families of events. -/
  apply_sInter' : ∀ 𝒜 : Set (Set Ω), 𝒜.Nonempty → toFun (⋂₀ 𝒜) = sInf (toFun '' 𝒜)

namespace CompletePossibilityMeasure

variable {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)

/-- Coercion of `CompletePossibilityMeasure Ω` to `Set Ω → ℝ`. -/
instance instCoeFun : CoeFun (CompletePossibilityMeasure Ω) (fun _ ↦ Set Ω → ℝ) where coe := toFun

@[simp]
lemma mk_apply (f : Set Ω → ℝ) (h1 h2 h3 h4 h5) (A : Set Ω) :
    (CompletePossibilityMeasure.mk f h1 h2 h3 h4 h5 : CompletePossibilityMeasure Ω) A = f A := rfl

/-- Boundary condition `(Pos1)` at `∅`: `Pos ∅ = 0`. -/
@[simp, grind =]
lemma apply_empty : Pos ∅ = 0 := Pos.apply_empty'

/-- Normalization `(Pos1)` on `Set.univ`: `Pos Set.univ = 1`. -/
@[simp, grind =]
lemma apply_univ : Pos Set.univ = 1 := Pos.apply_univ'

/-- Non-negativity of a complete possibility measure: `0 ≤ Pos A`. -/
lemma apply_nonneg (A : Set Ω) : 0 ≤ Pos A := Pos.apply_nonneg' A

/-- Unit upper bound of a complete possibility measure: `Pos A ≤ 1`. -/
lemma apply_le_one (A : Set Ω) : Pos A ≤ 1 := Pos.apply_le_one' A

/-- Every complete possibility value lies in `[0, 1]`. -/
lemma apply_mem_Icc (A : Set Ω) : Pos A ∈ Icc 0 1 := ⟨Pos.apply_nonneg A, Pos.apply_le_one A⟩

/-- Complete supremum axiom `(Pos2)` for set families: `Pos (⋃₀ 𝒜) = sSup (Pos '' 𝒜)`. -/
lemma apply_sUnion (𝒜 : Set (Set Ω)) : Pos (⋃₀ 𝒜) = sSup (Pos '' 𝒜) := Pos.apply_sUnion' 𝒜

/-- Any set of possibility values `Pos '' 𝒜` is bounded above by `1`. -/
lemma bddAbove_image (𝒜 : Set (Set Ω)) : BddAbove (Pos '' 𝒜) :=
  ⟨1, by rintro _ ⟨A, -, rfl⟩; exact Pos.apply_le_one A⟩

include Pos in
/-- Any space `Ω` carrying a `CompletePossibilityMeasure` is nonempty. -/
theorem nonempty : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have huniv : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty Set.univ
  have h01 : (0 : ℝ) = 1 := by
    rw [← Pos.apply_empty, ← huniv, Pos.apply_univ]
  linarith

/-- Indexed supremum axiom `(Pos2)`: `Pos (⋃ i, A i) = ⨆ i, Pos (A i)`. -/
theorem apply_iUnion {ι : Sort*} (A : ι → Set Ω) : Pos (⋃ i, A i) = ⨆ i, Pos (A i) := by
  rw [← Set.sUnion_range, Pos.apply_sUnion, iSup, ← Set.range_comp]
  rfl

/-- Monotonicity of a complete possibility measure: `A ⊆ B → Pos A ≤ Pos B`. -/
theorem mono {A B : Set Ω} (hAB : A ⊆ B) : Pos A ≤ Pos B := by
  have hB : ⋃₀ ({A, B} : Set (Set Ω)) = B := by
    ext x
    simp only [Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union]
    exact ⟨fun h ↦ h.elim (fun hx ↦ hAB hx) id, Or.inr⟩
  have hle : Pos A ≤ sSup (Pos '' ({A, B} : Set (Set Ω))) :=
    le_csSup (Pos.bddAbove_image _) ⟨A, by simp, rfl⟩
  rwa [← Pos.apply_sUnion, hB] at hle

/-- Binary join property: `Pos (A ∪ B) = max (Pos A) (Pos B)`. -/
theorem apply_union (A B : Set Ω) : Pos (A ∪ B) = max (Pos A) (Pos B) := by
  apply le_antisymm
  · rw [← Set.sUnion_pair, Pos.apply_sUnion]
    refine csSup_le (by simp) ?_
    rintro _ ⟨C, hC, rfl⟩
    rcases hC with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Pos.mono Set.subset_union_left) (Pos.mono Set.subset_union_right)

/-- Forgetful conversion from `CompletePossibilityMeasure Ω` to finitely maxitive
`PossibilityMeasure Ω`. -/
@[expose]
def toPossibilityMeasure : PossibilityMeasure Ω where
  toFun := Pos
  map_empty' := Pos.apply_empty
  map_univ' := Pos.apply_univ
  map_union' := Pos.apply_union

@[simp, grind =]
lemma toPossibilityMeasure_apply (A : Set Ω) : Pos.toPossibilityMeasure A = Pos A := rfl

/-- At least one of `A` and `Aᶜ` has possibility `1`: `max (Pos A) (Pos Aᶜ) = 1`. -/
theorem compl_max_eq_one (A : Set Ω) : max (Pos A) (Pos Aᶜ) = 1 := by
  rw [← Pos.apply_union, Set.union_compl_self, Pos.apply_univ]

/-- Eventual possibility lower bound across complements: `1 ≤ Pos A + Pos Aᶜ`. -/
theorem one_le_add_compl (A : Set Ω) : 1 ≤ Pos A + Pos Aᶜ := by
  have h := Pos.compl_max_eq_one A
  rcases max_choice (Pos A) (Pos Aᶜ) with hm | hm
  · rw [hm] at h; linarith [Pos.apply_nonneg Aᶜ]
  · rw [hm] at h; linarith [Pos.apply_nonneg A]

/-- If the symmetric difference between `A` and `B` has possibility `0`, `Pos A = Pos B`. -/
lemma apply_congr_of_null {A B : Set Ω} (hAB : Pos (A \ B) = 0) (hBA : Pos (B \ A) = 0) :
    Pos A = Pos B := by
  have hA : A = (A ∩ B) ∪ (A \ B) := (Set.inter_union_sdiff A B).symm
  have hB : B = (A ∩ B) ∪ (B \ A) := by
    rw [Set.inter_comm]; exact (Set.inter_union_sdiff B A).symm
  calc
    Pos A = max (Pos (A ∩ B)) (Pos (A \ B)) := by rw [← Pos.apply_union, ← hA]
    _ = Pos (A ∩ B) := max_eq_left (hAB ▸ Pos.apply_nonneg (A ∩ B))
    _ = max (Pos (A ∩ B)) (Pos (B \ A)) := (max_eq_left (hBA ▸ Pos.apply_nonneg (A ∩ B))).symm
    _ = Pos B := by rw [← Pos.apply_union, ← hB]

end CompletePossibilityMeasure

namespace CompleteNecessityMeasure

variable {Ω : Type*} (Nec : CompleteNecessityMeasure Ω)

/-- Coercion of `CompleteNecessityMeasure Ω` to `Set Ω → ℝ`. -/
instance instCoeFun : CoeFun (CompleteNecessityMeasure Ω) (fun _ ↦ Set Ω → ℝ) where coe := toFun

@[simp]
lemma mk_apply (f : Set Ω → ℝ) (h1 h2 h3 h4 h5) (A : Set Ω) :
    (CompleteNecessityMeasure.mk f h1 h2 h3 h4 h5 : CompleteNecessityMeasure Ω) A = f A := rfl

/-- Boundary condition `(Nec1)` at `∅`: `Nec ∅ = 0`. -/
@[simp, grind =]
lemma apply_empty : Nec ∅ = 0 := Nec.apply_empty'

/-- Normalization `(Nec1)` on `Set.univ`: `Nec Set.univ = 1`. -/
@[simp, grind =]
lemma apply_univ : Nec Set.univ = 1 := Nec.apply_univ'

/-- Non-negativity of a complete necessity measure: `0 ≤ Nec A`. -/
lemma apply_nonneg (A : Set Ω) : 0 ≤ Nec A := Nec.apply_nonneg' A

/-- Unit upper bound of a complete necessity measure: `Nec A ≤ 1`. -/
lemma apply_le_one (A : Set Ω) : Nec A ≤ 1 := Nec.apply_le_one' A

/-- Every complete necessity value lies in `[0, 1]`. -/
lemma apply_mem_Icc (A : Set Ω) : Nec A ∈ Icc 0 1 := ⟨Nec.apply_nonneg A, Nec.apply_le_one A⟩

/-- Complete infimum axiom `(Nec2)` for nonempty set families: `Nec (⋂₀ 𝒜) = sInf (Nec '' 𝒜)`. -/
lemma apply_sInter {𝒜 : Set (Set Ω)} (h𝒜 : 𝒜.Nonempty) :
    Nec (⋂₀ 𝒜) = sInf (Nec '' 𝒜) := Nec.apply_sInter' 𝒜 h𝒜

/-- Any set of necessity values `Nec '' 𝒜` is bounded below by `0`. -/
lemma bddBelow_image (𝒜 : Set (Set Ω)) : BddBelow (Nec '' 𝒜) :=
  ⟨0, by rintro _ ⟨A, -, rfl⟩; exact Nec.apply_nonneg A⟩

/-- Indexed infimum axiom `(Nec2)` for nonempty index types:
`Nec (⋂ i, A i) = ⨅ i, Nec (A i)`. -/
theorem apply_iInter {ι : Sort*} [Nonempty ι] (A : ι → Set Ω) :
    Nec (⋂ i, A i) = ⨅ i, Nec (A i) := by
  rw [← Set.sInter_range, Nec.apply_sInter (Set.range_nonempty A), iInf, ← Set.range_comp]
  rfl

/-- Monotonicity of a complete necessity measure: `A ⊆ B → Nec A ≤ Nec B`. -/
theorem mono {A B : Set Ω} (hAB : A ⊆ B) : Nec A ≤ Nec B := by
  have hA : ⋂₀ ({A, B} : Set (Set Ω)) = A := by
    ext x
    simp only [Set.sInter_insert, Set.sInter_singleton, Set.mem_inter_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hAB h⟩⟩
  have hle : sInf (Nec '' ({A, B} : Set (Set Ω))) ≤ Nec B :=
    csInf_le (Nec.bddBelow_image _) ⟨B, by simp, rfl⟩
  rwa [← Nec.apply_sInter ⟨A, by simp⟩, hA] at hle

/-- Binary meet property: `Nec (A ∩ B) = min (Nec A) (Nec B)`. -/
theorem apply_inter (A B : Set Ω) : Nec (A ∩ B) = min (Nec A) (Nec B) := by
  apply le_antisymm
  · exact le_min (Nec.mono Set.inter_subset_left) (Nec.mono Set.inter_subset_right)
  · rw [← Set.sInter_pair, Nec.apply_sInter ⟨A, by simp⟩]
    refine le_csInf (by simp) ?_
    rintro _ ⟨C, hC, rfl⟩
    rcases hC with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

end CompleteNecessityMeasure

section DualityAndParametric

variable {Ω : Type*}

/-- The dual necessity measure `Nec A := 1 - Pos Aᶜ` associated to `Pos`. -/
@[expose]
def CompletePossibilityMeasure.necessity (Pos : CompletePossibilityMeasure Ω) :
    CompleteNecessityMeasure Ω where
  toFun A := 1 - Pos Aᶜ
  apply_empty' := by simp [Pos.apply_univ]
  apply_univ' := by simp [Pos.apply_empty]
  apply_nonneg' A := sub_nonneg.mpr (Pos.apply_le_one Aᶜ)
  apply_le_one' A := sub_le_self 1 (Pos.apply_nonneg Aᶜ)
  apply_sInter' 𝒜 h𝒜 := by
    have hcompl : (⋂₀ 𝒜)ᶜ = ⋃₀ (compl '' 𝒜) := by ext x; simp
    rw [hcompl, Pos.apply_sUnion]
    have hbdd : BddAbove (Pos '' (compl '' 𝒜)) := Pos.bddAbove_image (compl '' 𝒜)
    refine le_antisymm ?_ ?_
    · refine le_csInf (h𝒜.image _) ?_
      rintro _ ⟨A, hA, rfl⟩
      exact sub_le_sub_left (le_csSup hbdd ⟨Aᶜ, ⟨A, hA, rfl⟩, rfl⟩) 1
    · rw [le_sub_comm]
      refine csSup_le ((h𝒜.image compl).image Pos) ?_
      rintro _ ⟨B, ⟨A, hA, rfl⟩, rfl⟩
      rw [le_sub_comm]
      exact csInf_le ⟨0, by rintro _ ⟨C, -, rfl⟩; exact sub_nonneg.mpr (Pos.apply_le_one Cᶜ)⟩
        ⟨A, hA, rfl⟩

/-- Definitional unfolding of `CompletePossibilityMeasure.necessity`. -/
lemma CompletePossibilityMeasure.necessity_def (Pos : CompletePossibilityMeasure Ω) :
    (Pos.necessity : Set Ω → ℝ) = fun A ↦ 1 - Pos Aᶜ := rfl

/-- Evaluation formula for the dual necessity measure: `Pos.necessity A = 1 - Pos Aᶜ`. -/
lemma CompletePossibilityMeasure.necessity_apply (Pos : CompletePossibilityMeasure Ω) (A : Set Ω) :
    Pos.necessity A = 1 - Pos Aᶜ := rfl

/-- The dual possibility measure `Pos A := 1 - Nec Aᶜ` associated to `Nec`. -/
@[expose]
def CompleteNecessityMeasure.possibility (Nec : CompleteNecessityMeasure Ω) :
    CompletePossibilityMeasure Ω where
  toFun A := 1 - Nec Aᶜ
  apply_empty' := by simp [Nec.apply_univ]
  apply_univ' := by simp [Nec.apply_empty]
  apply_nonneg' A := sub_nonneg.mpr (Nec.apply_le_one Aᶜ)
  apply_le_one' A := sub_le_self 1 (Nec.apply_nonneg Aᶜ)
  apply_sUnion' 𝒜 := by
    rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
    · simp [Nec.apply_univ]
    · have hcompl : (⋃₀ 𝒜)ᶜ = ⋂₀ (compl '' 𝒜) := by ext x; simp
      rw [hcompl, Nec.apply_sInter (h𝒜.image compl)]
      have hbdd : BddBelow (Nec '' (compl '' 𝒜)) := Nec.bddBelow_image (compl '' 𝒜)
      refine le_antisymm ?_ ?_
      · rw [sub_le_comm]
        refine le_csInf ((h𝒜.image compl).image Nec) ?_
        rintro _ ⟨B, ⟨A, hA, rfl⟩, rfl⟩
        rw [sub_le_comm]
        exact le_csSup ⟨1, by rintro _ ⟨C, -, rfl⟩; exact sub_le_self 1 (Nec.apply_nonneg Cᶜ)⟩
          ⟨A, hA, rfl⟩
      · refine csSup_le (h𝒜.image _) ?_
        rintro _ ⟨A, hA, rfl⟩
        exact sub_le_sub_left (csInf_le hbdd ⟨Aᶜ, ⟨A, hA, rfl⟩, rfl⟩) 1

/-- Evaluation formula for the dual possibility measure: `Nec.possibility A = 1 - Nec Aᶜ`. -/
lemma CompleteNecessityMeasure.possibility_apply (Nec : CompleteNecessityMeasure Ω) (A : Set Ω) :
    Nec.possibility A = 1 - Nec Aᶜ := rfl

/-- Complement duality equivalence `CompletePossibilityMeasure Ω ≃ CompleteNecessityMeasure Ω`. -/
@[expose]
def completePossibilityEquivNecessity :
    CompletePossibilityMeasure Ω ≃ CompleteNecessityMeasure Ω where
  toFun := CompletePossibilityMeasure.necessity
  invFun := CompleteNecessityMeasure.possibility
  left_inv Pos := by
    ext A
    simp [CompletePossibilityMeasure.necessity_apply, CompleteNecessityMeasure.possibility_apply]
  right_inv Nec := by
    ext A
    simp [CompletePossibilityMeasure.necessity_apply, CompleteNecessityMeasure.possibility_apply]

@[simp, grind =]
lemma completePossibilityEquivNecessity_apply (Pos : CompletePossibilityMeasure Ω) :
    completePossibilityEquivNecessity Pos = Pos.necessity := rfl

@[simp, grind =]
lemma completePossibilityEquivNecessity_symm_apply (Nec : CompleteNecessityMeasure Ω) :
    completePossibilityEquivNecessity.symm Nec = Nec.possibility := rfl

/-- The dual necessity never exceeds the possibility of an event: `Pos.necessity A ≤ Pos A`. -/
theorem CompletePossibilityMeasure.necessity_le_apply (Pos : CompletePossibilityMeasure Ω)
    (A : Set Ω) :
    Pos.necessity A ≤ Pos A := by
  rw [Pos.necessity_apply, sub_le_iff_le_add]
  exact Pos.one_le_add_compl A

/-- Complementary events cannot both have strictly positive necessity. -/
theorem CompletePossibilityMeasure.necessity_compl_min_eq_zero (Pos : CompletePossibilityMeasure Ω)
    (A : Set Ω) :
    min (Pos.necessity A) (Pos.necessity Aᶜ) = 0 := by
  rw [← Pos.necessity.apply_inter, Set.inter_compl_self, Pos.necessity.apply_empty]

/-- Complement balance between necessity and possibility: `Pos.necessity A + Pos Aᶜ = 1`. -/
theorem CompletePossibilityMeasure.necessity_add_apply_compl (Pos : CompletePossibilityMeasure Ω)
    (A : Set Ω) :
    Pos.necessity A + Pos Aᶜ = 1 := by
  rw [Pos.necessity_apply]; ring

/-- Yang–Iwamura's parametric measure `m_λ(A) := λ · Pos(A) + (1 - λ) · Nec(A)`. -/
@[expose]
def CompletePossibilityMeasure.parametricMeasure (Pos : CompletePossibilityMeasure Ω) (lam : ℝ)
    (A : Set Ω) : ℝ :=
  lam * Pos A + (1 - lam) * Pos.necessity A

/-- Definitional unfolding of `CompletePossibilityMeasure.parametricMeasure`. -/
lemma CompletePossibilityMeasure.parametricMeasure_def (Pos : CompletePossibilityMeasure Ω)
    (lam : ℝ) :
    Pos.parametricMeasure lam = fun A ↦ lam * Pos A + (1 - lam) * Pos.necessity A := rfl

/-- Pointwise evaluation formula for `CompletePossibilityMeasure.parametricMeasure`. -/
lemma CompletePossibilityMeasure.parametricMeasure_apply (Pos : CompletePossibilityMeasure Ω)
    (lam : ℝ) (A : Set Ω) :
    Pos.parametricMeasure lam A = lam * Pos A + (1 - lam) * Pos.necessity A := rfl

/-- Liu's credibility measure `Cred(A) := (Pos(A) + Nec(A)) / 2`, realized as `m_{1/2}`. -/
@[expose]
noncomputable def CompletePossibilityMeasure.credibility (Pos : CompletePossibilityMeasure Ω)
    (A : Set Ω) : ℝ :=
  Pos.parametricMeasure (1 / 2) A

/-- Definitional unfolding of `CompletePossibilityMeasure.credibility`. -/
lemma CompletePossibilityMeasure.credibility_def (Pos : CompletePossibilityMeasure Ω) :
    Pos.credibility = Pos.parametricMeasure (1 / 2) := rfl

/-- Symmetrized average form of Liu's credibility measure: `Cred A = (Pos A + Nec A) / 2`. -/
theorem CompletePossibilityMeasure.credibility_eq_half_add (Pos : CompletePossibilityMeasure Ω)
    (A : Set Ω) :
    Pos.credibility A = (Pos A + Pos.necessity A) / 2 := by
  rw [credibility, parametricMeasure_apply]; ring

section ParametricProperties

variable (Pos : CompletePossibilityMeasure Ω)

/-- At `∅`, `Pos.parametricMeasure lam ∅ = 0` for any parameter `lam`. -/
@[simp, grind =]
lemma CompletePossibilityMeasure.parametricMeasure_empty (lam : ℝ) :
    Pos.parametricMeasure lam ∅ = 0 := by
  simp [CompletePossibilityMeasure.parametricMeasure_apply]

/-- On `Set.univ`, `Pos.parametricMeasure lam Set.univ = 1` for any parameter `lam`. -/
@[simp, grind =]
lemma CompletePossibilityMeasure.parametricMeasure_univ (lam : ℝ) :
    Pos.parametricMeasure lam Set.univ = 1 := by
  rw [CompletePossibilityMeasure.parametricMeasure_apply, Pos.apply_univ,
    Pos.necessity.apply_univ]; ring

/-- At `lam = 0`, `m_0` coincides with the dual necessity measure `Pos.necessity`. -/
@[simp, grind =]
lemma CompletePossibilityMeasure.parametricMeasure_zero (A : Set Ω) :
    Pos.parametricMeasure 0 A = Pos.necessity A := by
  simp [CompletePossibilityMeasure.parametricMeasure_apply]

/-- At `lam = 1`, `m_1` coincides with the possibility measure `Pos`. -/
@[simp, grind =]
lemma CompletePossibilityMeasure.parametricMeasure_one (A : Set Ω) :
    Pos.parametricMeasure 1 A = Pos A := by
  simp [CompletePossibilityMeasure.parametricMeasure_apply]

/-- Lower bound `Pos.necessity A ≤ Pos.parametricMeasure lam A` for `0 ≤ lam`. -/
theorem CompletePossibilityMeasure.necessity_le_parametricMeasure {lam : ℝ}
    (h0 : 0 ≤ lam) (A : Set Ω) :
    Pos.necessity A ≤ Pos.parametricMeasure lam A := by
  rw [Pos.parametricMeasure_apply]
  have hle := Pos.necessity_le_apply A
  nlinarith

/-- Upper bound `Pos.parametricMeasure lam A ≤ Pos A` for `lam ≤ 1`. -/
theorem CompletePossibilityMeasure.parametricMeasure_le_apply {lam : ℝ}
    (h1 : lam ≤ 1) (A : Set Ω) :
    Pos.parametricMeasure lam A ≤ Pos A := by
  rw [Pos.parametricMeasure_apply]
  have hle := Pos.necessity_le_apply A
  nlinarith

/-- Non-negativity of `Pos.parametricMeasure lam A` for `0 ≤ lam`. -/
lemma CompletePossibilityMeasure.parametricMeasure_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (A : Set Ω) :
    0 ≤ Pos.parametricMeasure lam A :=
  (Pos.necessity.apply_nonneg A).trans (Pos.necessity_le_parametricMeasure h0 A)

/-- Unit upper bound `Pos.parametricMeasure lam A ≤ 1` for `lam ≤ 1`. -/
lemma CompletePossibilityMeasure.parametricMeasure_le_one {lam : ℝ} (h1 : lam ≤ 1) (A : Set Ω) :
    Pos.parametricMeasure lam A ≤ 1 :=
  (Pos.parametricMeasure_le_apply h1 A).trans (Pos.apply_le_one A)

/-- Monotonicity of `m_λ` in the event `A` when `lam ∈ [0, 1]`. -/
theorem CompletePossibilityMeasure.parametricMeasure_mono_set {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) {A B : Set Ω} (hAB : A ⊆ B) :
    Pos.parametricMeasure lam A ≤ Pos.parametricMeasure lam B := by
  rw [Pos.parametricMeasure_apply, Pos.parametricMeasure_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left (Pos.mono hAB) h0)
    (mul_le_mul_of_nonneg_left (Pos.necessity.mono hAB) (sub_nonneg.mpr h1))

/-- Monotonicity of `m_λ` in the parameter `λ` for every fixed event `A`. -/
theorem CompletePossibilityMeasure.parametricMeasure_mono_param {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂)
    (A : Set Ω) :
    Pos.parametricMeasure lam₁ A ≤ Pos.parametricMeasure lam₂ A := by
  rw [Pos.parametricMeasure_apply, Pos.parametricMeasure_apply]
  have hle := Pos.necessity_le_apply A
  nlinarith

/-- Complement duality for `m_λ`: `m_λ(A) + m_{1 - λ}(Aᶜ) = 1`. -/
theorem CompletePossibilityMeasure.parametricMeasure_add_compl (lam : ℝ) (A : Set Ω) :
    Pos.parametricMeasure lam A + Pos.parametricMeasure (1 - lam) Aᶜ = 1 := by
  rw [Pos.parametricMeasure_apply, Pos.parametricMeasure_apply,
    Pos.necessity_apply A, Pos.necessity_apply Aᶜ, compl_compl]
  ring

/-- Self-duality of Liu's credibility measure: `Cred A + Cred Aᶜ = 1`. -/
theorem CompletePossibilityMeasure.credibility_add_compl (A : Set Ω) :
    Pos.credibility A + Pos.credibility Aᶜ = 1 := by
  simpa only [CompletePossibilityMeasure.credibility_def,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    using Pos.parametricMeasure_add_compl (1 / 2) A

/-- Event congruence modulo possibility-null symmetric difference: if `Pos (A \ B) = 0` and
`Pos (B \ A) = 0`, then `m_λ A = m_λ B`. -/
lemma CompletePossibilityMeasure.parametricMeasure_congr_of_null (lam : ℝ) {A B : Set Ω}
    (hAB : Pos (A \ B) = 0) (hBA : Pos (B \ A) = 0) :
    Pos.parametricMeasure lam A = Pos.parametricMeasure lam B := by
  rw [Pos.parametricMeasure_apply, Pos.parametricMeasure_apply,
    Pos.necessity_apply, Pos.necessity_apply, Pos.apply_congr_of_null hAB hBA]
  have hc1 : Pos (Aᶜ \ Bᶜ) = 0 := by
    rw [show Aᶜ \ Bᶜ = B \ A by ext x; simp [and_comm]]; exact hBA
  have hc2 : Pos (Bᶜ \ Aᶜ) = 0 := by
    rw [show Bᶜ \ Aᶜ = A \ B by ext x; simp [and_comm]]; exact hAB
  rw [Pos.apply_congr_of_null hc1 hc2]

/-- Liu's credibility subadditivity theorem: `Cred (A ∪ B) ≤ Cred A + Cred B`. -/
theorem CompletePossibilityMeasure.credibility_union_le (A B : Set Ω) :
    Pos.credibility (A ∪ B) ≤ Pos.credibility A + Pos.credibility B := by
  rw [Pos.credibility_eq_half_add, Pos.credibility_eq_half_add, Pos.credibility_eq_half_add,
    Pos.apply_union, Pos.necessity_apply, Pos.necessity_apply, Pos.necessity_apply]
  have h1 : Pos Aᶜ ≤ max (Pos (A ∪ B)ᶜ) (Pos B) := by
    rw [← Pos.apply_union]; exact Pos.mono fun x hx ↦ by by_cases hxB : x ∈ B <;> simp [hx, hxB]
  have h2 : Pos Bᶜ ≤ max (Pos (A ∪ B)ᶜ) (Pos A) := by
    rw [← Pos.apply_union]; exact Pos.mono fun x hx ↦ by by_cases hxA : x ∈ A <;> simp [hx, hxA]
  have h3 : max (Pos (A ∪ B)ᶜ) (max (Pos A) (Pos B)) = 1 := by
    rw [← Pos.apply_union, ← Pos.apply_union, Set.union_comm _ (A ∪ B), Set.union_compl_self,
      Pos.apply_univ]
  have hmA : Pos (A ∪ B)ᶜ ≤ Pos Aᶜ := Pos.mono fun x hx ↦ by simp_all
  have hmB : Pos (A ∪ B)ᶜ ≤ Pos Bᶜ := Pos.mono fun x hx ↦ by simp_all
  have haddA := Pos.one_le_add_compl A
  have haddB := Pos.one_le_add_compl B
  have hPA1 := Pos.apply_le_one A
  have hPB1 := Pos.apply_le_one B
  have hPAc1 := Pos.apply_le_one Aᶜ
  have hPBc1 := Pos.apply_le_one Bᶜ
  have hPABc0 := Pos.apply_nonneg (A ∪ B)ᶜ
  rcases max_choice (Pos (A ∪ B)ᶜ) (max (Pos A) (Pos B)) with hc | hc
  · have hc1 : Pos (A ∪ B)ᶜ = 1 := hc.symm.trans h3
    have hAc1 : Pos Aᶜ = 1 := le_antisymm hPAc1 (hc1 ▸ hmA)
    have hBc1 : Pos Bᶜ = 1 := le_antisymm hPBc1 (hc1 ▸ hmB)
    rw [hc1, hAc1, hBc1]
    have hmax : max (Pos A) (Pos B) ≤ Pos A + Pos B :=
      max_le (le_add_of_nonneg_right (Pos.apply_nonneg B))
        (le_add_of_nonneg_left (Pos.apply_nonneg A))
    linarith
  · have hm1 : max (Pos A) (Pos B) = 1 := hc.symm.trans h3
    rw [hm1]
    rcases max_choice (Pos A) (Pos B) with hA | hB
    · have hA1 : Pos A = 1 := hA.symm.trans hm1
      rw [hA1]
      rcases le_max_iff.mp h1 with h1' | h1' <;> linarith
    · have hB1 : Pos B = 1 := hB.symm.trans hm1
      rw [hB1]
      rcases le_max_iff.mp h2 with h2' | h2' <;> linarith

end ParametricProperties

section DistributionInduced

variable {Ω : Type*}

/-- The complete possibility measure `A ↦ sSup (μ '' A)` induced on `Ω` by a unit-interval-valued,
normalized possibility distribution `μ : Ω → ℝ`. -/
@[expose]
noncomputable def CompletePossibilityMeasure.ofDistribution (μ : Ω → ℝ)
    (hunit : FuzzySet.IsUnitIntervalValued μ Set.univ)
    (hnorm : FuzzySet.IsNormalizedMembership μ Set.univ) : CompletePossibilityMeasure Ω where
  toFun A := sSup (μ '' A)
  apply_empty' := by simp
  apply_univ' := hnorm.2.2
  apply_nonneg' A := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    · obtain ⟨x, hx⟩ := hA
      exact (hunit.nonneg (Set.mem_univ x)).trans
        (le_csSup (hunit.bddAbove_image.mono (Set.image_mono (Set.subset_univ A))) ⟨x, hx, rfl⟩)
  apply_le_one' A := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    · exact csSup_le (hA.image μ) fun _ ⟨x, _, hx⟩ ↦ hx ▸ hunit.le_one (Set.mem_univ x)
  apply_sUnion' 𝒜 := by
    rcases (⋃₀ 𝒜).eq_empty_or_nonempty with h_empty | ⟨x₀, hx₀⟩
    · have hzero : ∀ A ∈ 𝒜, sSup (μ '' A) = 0 := fun A hA ↦ by
        have hAe : A = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
          h_empty.subset (Set.mem_sUnion.mpr ⟨A, hA, hx⟩)
        subst hAe; simp
      rw [h_empty, Set.image_empty, Real.sSup_empty]
      rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
      · simp
      · apply le_antisymm
        · refine le_csSup ⟨0, fun _ ⟨A, hA, h⟩ ↦ h ▸ (hzero A hA).le⟩ ?_
          obtain ⟨A, hA⟩ := h𝒜
          exact ⟨A, hA, hzero A hA⟩
        · exact csSup_le (h𝒜.image _) fun _ ⟨A, hA, h⟩ ↦ h ▸ (hzero A hA).le
    · have hne𝒜 : 𝒜.Nonempty := by
        obtain ⟨A₀, hA₀, _⟩ := Set.mem_sUnion.mp hx₀
        exact ⟨A₀, hA₀⟩
      have hbddU : BddAbove (μ '' ⋃₀ 𝒜) :=
        hunit.bddAbove_image.mono (Set.image_mono (Set.subset_univ _))
      have hbddF : BddAbove ((fun A ↦ sSup (μ '' A)) '' 𝒜) := ⟨1, by
        rintro _ ⟨A, -, rfl⟩
        rcases A.eq_empty_or_nonempty with rfl | hA
        · simp
        · exact csSup_le (hA.image μ) fun _ ⟨x, _, h⟩ ↦ h ▸ hunit.le_one (Set.mem_univ x)⟩
      refine le_antisymm ?_ ?_
      · refine csSup_le (Set.Nonempty.image μ ⟨x₀, hx₀⟩) ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp hx
        have hbddA : BddAbove (μ '' A) :=
          hunit.bddAbove_image.mono (Set.image_mono (Set.subset_univ A))
        exact (le_csSup hbddA ⟨x, hxA, rfl⟩).trans (le_csSup hbddF ⟨A, hA, rfl⟩)
      · refine csSup_le (hne𝒜.image _) ?_
        rintro _ ⟨A, hA, rfl⟩
        rcases A.eq_empty_or_nonempty with rfl | hA_ne
        · simpa using (hunit.nonneg (Set.mem_univ x₀)).trans (le_csSup hbddU ⟨x₀, hx₀, rfl⟩)
        · exact csSup_le (hA_ne.image μ) fun _ ⟨x, hxA, hx⟩ ↦
            hx ▸ le_csSup hbddU ⟨x, Set.mem_sUnion.mpr ⟨A, hA, hxA⟩, rfl⟩

/-- Evaluation of the distribution-induced complete possibility measure:
`Pos_μ(A) = sup_{x ∈ A} μ(x)`. -/
@[simp, grind =]
lemma CompletePossibilityMeasure.ofDistribution_apply (μ : Ω → ℝ)
    (hunit : FuzzySet.IsUnitIntervalValued μ Set.univ)
    (hnorm : FuzzySet.IsNormalizedMembership μ Set.univ) (A : Set Ω) :
    CompletePossibilityMeasure.ofDistribution μ hunit hnorm A = sSup (μ '' A) := rfl

/-- Bridge from `IsRealPossibilityDist` to `CompletePossibilityMeasure`. -/
@[expose]
noncomputable def IsRealPossibilityDist.toCompletePossibilityMeasure {L : Ω → ℝ}
    (hL : IsRealPossibilityDist L) : CompletePossibilityMeasure Ω :=
  have := hL.nonempty
  CompletePossibilityMeasure.ofDistribution L
    ⟨fun x _ ↦ ⟨hL.nonneg x, hL.le_one x⟩⟩
    ⟨Set.univ_nonempty, by simpa [Set.image_univ] using hL.bddAbove,
      by simpa [Set.image_univ] using hL.sSup_range⟩

@[simp, grind =]
lemma IsRealPossibilityDist.toCompletePossibilityMeasure_apply {L : Ω → ℝ}
    (hL : IsRealPossibilityDist L) (A : Set Ω) :
    hL.toCompletePossibilityMeasure A = possSetReal L A := rfl

/-- Complement-dual formula for the necessity of a distribution-induced complete
possibility measure: `Nec_μ(A) = 1 - sup_{x ∈ Aᶜ} μ(x)`. -/
theorem CompletePossibilityMeasure.necessity_ofDistribution (μ : Ω → ℝ)
    (hunit : FuzzySet.IsUnitIntervalValued μ Set.univ)
    (hnorm : FuzzySet.IsNormalizedMembership μ Set.univ) (A : Set Ω) :
    (CompletePossibilityMeasure.ofDistribution μ hunit hnorm).necessity A =
      1 - sSup (μ '' Aᶜ) := rfl

/-- Complement-dual formula for the parametric measure of a distribution-induced
complete possibility measure:
`m_λ(A) = λ sup_{x ∈ A} μ(x) + (1 - λ)(1 - sup_{x ∈ Aᶜ} μ(x))`. -/
theorem CompletePossibilityMeasure.parametricMeasure_ofDistribution (μ : Ω → ℝ)
    (hunit : FuzzySet.IsUnitIntervalValued μ Set.univ)
    (hnorm : FuzzySet.IsNormalizedMembership μ Set.univ) (lam : ℝ) (A : Set Ω) :
    (CompletePossibilityMeasure.ofDistribution μ hunit hnorm).parametricMeasure lam A =
      lam * sSup (μ '' A) + (1 - lam) * (1 - sSup (μ '' Aᶜ)) := rfl

end DistributionInduced

section NonVacuityAndSeparation

/-- Fundamental possibility–necessity dichotomy: for every event `A`, either `Pos A = 1` or
`Pos.necessity A = 0`. -/
theorem CompletePossibilityMeasure.apply_eq_one_or_necessity_eq_zero {Ω : Type*}
    (Pos : CompletePossibilityMeasure Ω) (A : Set Ω) : Pos A = 1 ∨ Pos.necessity A = 0 := by
  rcases max_choice (Pos A) (Pos Aᶜ) with hm | hm
  · exact Or.inl (hm.symm.trans (Pos.compl_max_eq_one A))
  · exact Or.inr (by rw [Pos.necessity_apply, hm.symm.trans (Pos.compl_max_eq_one A), sub_self])

/-- Strict separation of necessity, credibility, and possibility on `ℝ`: on the complete possibility
space induced by `FuzzySet.tentMembership`, there exist events `A` (`Set.Ici (1/2)`) and `B`
(`Set.Ioo (-1/2) (1/2)`) exhibiting both upper and lower strict separation
`0 = Nec A < Cred A < Pos A < 1` and `0 < Nec B < Cred B < Pos B = 1`, showing that `m_λ`
strictly interpolates between `Nec` and `Pos`. -/
theorem exists_tentCompletePossibilityMeasure_separation :
    ∃ (Pos : CompletePossibilityMeasure ℝ) (A B : Set ℝ),
      Pos.necessity A < Pos.credibility A ∧ Pos.credibility A < Pos A ∧ Pos A < 1 ∧
      0 < Pos.necessity B ∧ Pos.necessity B < Pos.credibility B ∧ Pos.credibility B < Pos B := by
  let Pos := CompletePossibilityMeasure.ofDistribution FuzzySet.tentMembership
    FuzzySet.isUnitIntervalValued_tentMembership FuzzySet.isNormalizedMembership_tentMembership
  let A : Set ℝ := Set.Ici (1 / 2 : ℝ)
  let B : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
  have hbdd : ∀ S : Set ℝ, BddAbove (FuzzySet.tentMembership '' S) := fun S ↦
    (FuzzySet.isUnitIntervalValued_tentMembership.bddAbove_image).mono
      (Set.image_mono (Set.subset_univ S))
  have hPosA : Pos A = 1 / 2 := by
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.image _ ⟨(1 / 2 : ℝ), le_rfl⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [FuzzySet.tentMembership_apply, abs_of_nonneg (by linarith [show (1 / 2 : ℝ) ≤ x from hx])]
      exact max_le (by norm_num) (by linarith [show (1 / 2 : ℝ) ≤ x from hx])
    · refine le_trans ?_ (le_csSup (hbdd A) ⟨(1 / 2 : ℝ), le_rfl, rfl⟩)
      norm_num [FuzzySet.tentMembership_apply]
  have hPosAc : Pos Aᶜ = 1 := by
    apply le_antisymm (Pos.apply_le_one Aᶜ)
    simpa [Pos, FuzzySet.tentMembership_apply] using
      le_csSup (hbdd Aᶜ) ⟨(0 : ℝ), by simp [A], rfl⟩
  have hPosB : Pos B = 1 := by
    apply le_antisymm (Pos.apply_le_one B)
    simpa [Pos, FuzzySet.tentMembership_apply] using
      le_csSup (hbdd B) ⟨(0 : ℝ), by norm_num [B], rfl⟩
  have hPosBc : Pos Bᶜ = 1 / 2 := by
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.image _ ⟨(1 / 2 : ℝ), by simp [B]⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [FuzzySet.tentMembership_apply]
      have hxb : x ≤ -1 / 2 ∨ 1 / 2 ≤ x := by
        by_contra hcon; push Not at hcon; exact hx ⟨hcon.1, hcon.2⟩
      rcases hxb with hle | hge
      · rw [abs_of_nonpos (by linarith)]; exact max_le (by norm_num) (by linarith)
      · rw [abs_of_nonneg (by linarith)]; exact max_le (by norm_num) (by linarith)
    · refine le_trans ?_ (le_csSup (hbdd Bᶜ) ⟨(1 / 2 : ℝ), by simp [B], rfl⟩)
      norm_num [FuzzySet.tentMembership_apply]
  refine ⟨Pos, A, B, ?_⟩
  rw [Pos.credibility_eq_half_add, Pos.credibility_eq_half_add,
    Pos.necessity_apply A, Pos.necessity_apply B, hPosA, hPosAc, hPosB, hPosBc]
  norm_num

end NonVacuityAndSeparation

section Distributions

variable {Ω : Type*}

/-- A membership function `μ : ℝ → ℝ` is the possibility distribution of a fuzzy variable
`ξ : Ω → ℝ` under `Pos` if `Pos (ξ ⁻¹' A) = sSup (μ '' A)` for every `A : Set ℝ`. -/
@[expose]
def IsPossibilityDistribution (Pos : CompletePossibilityMeasure Ω) (ξ : Ω → ℝ) (μ : ℝ → ℝ) :
    Prop :=
  ∀ A : Set ℝ, Pos (ξ ⁻¹' A) = sSup (μ '' A)

/-- Definitional unfolding of `IsPossibilityDistribution`. -/
@[simp, grind =]
lemma isPossibilityDistribution_iff {Pos : CompletePossibilityMeasure Ω} {ξ : Ω → ℝ}
    {μ : ℝ → ℝ} :
    IsPossibilityDistribution Pos ξ μ ↔ ∀ A : Set ℝ, Pos (ξ ⁻¹' A) = sSup (μ '' A) := Iff.rfl

/-- Evaluation of the possibility of `ξ ⁻¹' A` from a possibility distribution `μ`. -/
lemma IsPossibilityDistribution.apply {Pos : CompletePossibilityMeasure Ω} {ξ : Ω → ℝ}
    {μ : ℝ → ℝ} (h : IsPossibilityDistribution Pos ξ μ) (A : Set ℝ) :
    Pos (ξ ⁻¹' A) = sSup (μ '' A) := h A

/-- Dual necessity formula for a distributed fuzzy variable:
`Pos.necessity (ξ ⁻¹' A) = 1 - sSup (μ '' Aᶜ)`. -/
theorem IsPossibilityDistribution.necessity_apply {Pos : CompletePossibilityMeasure Ω}
    {ξ : Ω → ℝ} {μ : ℝ → ℝ} (h : IsPossibilityDistribution Pos ξ μ) (A : Set ℝ) :
    Pos.necessity (ξ ⁻¹' A) = 1 - sSup (μ '' Aᶜ) := by
  rw [CompletePossibilityMeasure.necessity_apply, ← Set.preimage_compl, h Aᶜ]

/-- Parametric measure formula for a distributed fuzzy variable:
`Pos.parametricMeasure lam (ξ ⁻¹' A) = lam * sSup (μ '' A) + (1 - lam) * (1 - sSup (μ '' Aᶜ))`. -/
theorem IsPossibilityDistribution.parametricMeasure_apply {Pos : CompletePossibilityMeasure Ω}
    {ξ : Ω → ℝ} {μ : ℝ → ℝ} (h : IsPossibilityDistribution Pos ξ μ) (lam : ℝ) (A : Set ℝ) :
    Pos.parametricMeasure lam (ξ ⁻¹' A) =
      lam * sSup (μ '' A) + (1 - lam) * (1 - sSup (μ '' Aᶜ)) := by
  rw [CompletePossibilityMeasure.parametricMeasure_apply, h A, h.necessity_apply A]

/-- Canonical tautological distribution: `id : ℝ → ℝ` has possibility distribution `μ` under
`CompletePossibilityMeasure.ofDistribution μ hunit hnorm`. -/
theorem isPossibilityDistribution_ofDistribution_id (μ : ℝ → ℝ)
    (hunit : FuzzySet.IsUnitIntervalValued μ Set.univ)
    (hnorm : FuzzySet.IsNormalizedMembership μ Set.univ) :
    IsPossibilityDistribution (CompletePossibilityMeasure.ofDistribution μ hunit hnorm) id μ :=
  fun A ↦ by simp

end Distributions

end DualityAndParametric

end CompletePossibilityAndNecessity

end ProbabilityTheory
