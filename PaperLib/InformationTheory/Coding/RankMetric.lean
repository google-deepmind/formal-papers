module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-Metric Sets, Constant Rank-Distance Sets, and Partial Spread Sets

This module develops the general theory of constant rank-distance sets and partial spread sets of
matrices over an arbitrary field $F$ (following Gabidulin and Gow--Lavrauw--Sheekey--Vanhove):

1. **Predicates (`RankMetric`)**:
   - `RankMetric.IsConstantRankDistDiffSet k U`: every pair of distinct matrices $A, B \in U$
     satisfies $\mathrm{rank}(A - B) = k$.
   - `RankMetric.IsConstantRankDistSet k U`: every pair of distinct matrices $A, B \in U$ satisfies
     $\mathrm{rank}(A - B) = k$ and every nonzero $A \in U$ satisfies $\mathrm{rank}(A) = k$.
   - `RankMetric.IsPartialSpreadSet U`: shorthand for `IsConstantRankDistSet (Fintype.card ι) U`
     on $n \times n$ matrices over $F$, characterized equivalently by invertibility (`IsUnit det`)
     of every nonzero element and every distinct difference.
   - `RankMetric.IsMaximalConstantRankDistSetWithin k S U` / `IsMaximalConstantRankDistSet k U` and
     `IsMaximalPartialSpreadSetWithin S U` / `IsMaximalPartialSpreadSet U`: maximality inside an
     ambient matrix family $S$ (such as symmetric or $\sigma$-Hermitian matrices) or in all of
     $M_n(F)$.
   - `RankMetric.IsLinearConstantRankDistSet F' k U`: $F'$-linear constant rank-distance $k$ sets
     (for a subfield/subring scalar action `[SMul F' F]` or `[Algebra F' F]`, modeled as an
     $F'$-submodule whose carrier is a constant rank-distance $k$ set).
2. **Core structural API**:
   - Translation reduction: if $U'$ satisfies `IsConstantRankDistDiffSet k U'` and $A \in U'$, then
     `U := (fun B ↦ A - B) '' U'` contains $0$, satisfies `IsConstantRankDistSet k U`, has the same
     cardinality $|U| = |U'|$, and preserves membership in any additive subgroup $H$ containing
     $U'$.
   - Subgroup collapse: for any additive subgroup $U \le M_{m \times n}(F)$,
     `IsConstantRankDistSet k (U : Set _) ↔ IsConstantRankDistDiffSet k (U : Set _) ↔
     ∀ A ∈ U, A ≠ 0 → A.rank = k`.
   - Scalar-extension permanence: mapping entries along an injective field homomorphism
     $f : F \to+* K$ preserves matrix rank, `IsConstantRankDistDiffSet`, `IsConstantRankDistSet`,
     and `IsPartialSpreadSet`.
   - Equivalence invariance: left/right multiplication by invertible matrices preserves rank and
     all constant rank-distance predicates.
3. **Concrete witnesses**: nontrivial positive and negative witnesses for `IsConstantRankDistSet`
   and `IsPartialSpreadSet` on $2 \times 2$ matrices over $\mathbb{F}_2$ and arbitrary fields.

## Main declarations

* `RankMetric.IsConstantRankDistDiffSet`, `RankMetric.isConstantRankDistDiffSet_iff`,
  `RankMetric.IsConstantRankDistSet`, `RankMetric.isConstantRankDistSet_iff`,
  `RankMetric.IsPartialSpreadSet`, `RankMetric.isPartialSpreadSet_iff`,
  `RankMetric.isPartialSpreadSet_iff_isUnit_det`: constant rank-distance and partial spread sets.
* `RankMetric.IsMaximalConstantRankDistSetWithin`, `RankMetric.IsMaximalPartialSpreadSetWithin`,
  `RankMetric.IsLinearConstantRankDistSet`: maximality and $F'$-linearity predicates.
* `RankMetric.isConstantRankDistSet_translate_sub`, `RankMetric.ncard_translate_sub`,
  `RankMetric.exists_isConstantRankDistSet_of_diffSet`,
  `RankMetric.isConstantRankDistSet_addSubgroup_iff`,
  `RankMetric.isConstantRankDistSet_submodule_iff`: translation reduction and additive-subgroup
  collapse.
* `RankMetric.IsConstantRankDistSet.map_ringHom`, `RankMetric.IsPartialSpreadSet.map_ringHom`:
  invariance under field-extension entry maps.
* `RankMetric.exists_isPartialSpreadSet_fin_two`,
  `RankMetric.exists_not_isConstantRankDistSet_fin_two`: positive and negative witnesses.
-/

@[expose] public section

open scoped Matrix

namespace RankMetric

section Definitions

variable {F : Type*} [Field F] {m n : Type*}

/-- A set $U \subseteq M_{m \times n}(F)$ satisfies the *constant rank-distance $k$ difference
property* if $\mathrm{rank}(A - B) = k$ for all distinct $A, B \in U$. -/
def IsConstantRankDistDiffSet (k : ℕ) (U : Set (Matrix m n F)) : Prop :=
  ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A - B).rank = k

/-- Unfolding characterization of `RankMetric.IsConstantRankDistDiffSet`. -/
@[simp, grind =] lemma isConstantRankDistDiffSet_iff {k : ℕ} {U : Set (Matrix m n F)} :
    IsConstantRankDistDiffSet k U ↔ ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A - B).rank = k := Iff.rfl

/-- A *constant rank-distance $k$ set* $U \subseteq M_{m \times n}(F)$ satisfies
$\mathrm{rank}(A - B) = k$ for all distinct $A, B \in U$ and $\mathrm{rank}(A) = k$ for all nonzero
$A \in U$. -/
def IsConstantRankDistSet (k : ℕ) (U : Set (Matrix m n F)) : Prop :=
  (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A - B).rank = k) ∧ (∀ A ∈ U, A ≠ 0 → A.rank = k)

/-- Unfolding characterization of `RankMetric.IsConstantRankDistSet`. -/
@[simp, grind =] lemma isConstantRankDistSet_iff {k : ℕ} {U : Set (Matrix m n F)} :
    IsConstantRankDistSet k U ↔
      (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A - B).rank = k) ∧ (∀ A ∈ U, A ≠ 0 → A.rank = k) := Iff.rfl

/-- A *partial spread set* in $M_n(F)$ is a constant rank-distance $n$ set of $n \times n$
matrices. -/
def IsPartialSpreadSet [Fintype n] (U : Set (Matrix n n F)) : Prop :=
  IsConstantRankDistSet (Fintype.card n) U

/-- Unfolding characterization of `RankMetric.IsPartialSpreadSet`. -/
@[simp, grind =] lemma isPartialSpreadSet_iff [Fintype n] {U : Set (Matrix n n F)} :
    IsPartialSpreadSet U ↔ IsConstantRankDistSet (Fintype.card n) U := Iff.rfl

/-- A constant rank-distance $k$ set $U \subseteq S$ is *maximal within $S$* if $U \subseteq S$ and
no strictly larger subset $V \subseteq S$ containing $U$ is a constant rank-distance $k$ set. -/
def IsMaximalConstantRankDistSetWithin (k : ℕ) (S U : Set (Matrix m n F)) : Prop :=
  U ⊆ S ∧ IsConstantRankDistSet k U ∧
    ∀ V : Set (Matrix m n F), V ⊆ S → U ⊆ V → IsConstantRankDistSet k V → V = U

/-- Unfolding characterization of `RankMetric.IsMaximalConstantRankDistSetWithin`. -/
@[simp, grind =] lemma isMaximalConstantRankDistSetWithin_iff {k : ℕ} {S U : Set (Matrix m n F)} :
    IsMaximalConstantRankDistSetWithin k S U ↔
      U ⊆ S ∧ IsConstantRankDistSet k U ∧
        ∀ V : Set (Matrix m n F), V ⊆ S → U ⊆ V → IsConstantRankDistSet k V → V = U := Iff.rfl

/-- A partial spread set $U \subseteq S$ is *maximal within $S$* if it is a maximal constant
rank-distance $n$ set within $S$. -/
def IsMaximalPartialSpreadSetWithin [Fintype n] (S U : Set (Matrix n n F)) : Prop :=
  IsMaximalConstantRankDistSetWithin (Fintype.card n) S U

/-- Unfolding characterization of `RankMetric.IsMaximalPartialSpreadSetWithin`. -/
@[simp, grind =] lemma isMaximalPartialSpreadSetWithin_iff [Fintype n] {S U : Set (Matrix n n F)} :
    IsMaximalPartialSpreadSetWithin S U ↔
      IsMaximalConstantRankDistSetWithin (Fintype.card n) S U := Iff.rfl

/-- An $F'$-linear constant rank-distance $k$ set is an $F'$-submodule $U \le M_{m \times n}(F)$
whose underlying set is a constant rank-distance $k$ set. -/
def IsLinearConstantRankDistSet (F' : Type*) [Field F'] [Algebra F' F] (k : ℕ)
    (U : Submodule F' (Matrix m n F)) : Prop :=
  IsConstantRankDistSet k (U : Set (Matrix m n F))

/-- Unfolding characterization of `RankMetric.IsLinearConstantRankDistSet`. -/
@[simp, grind =] lemma isLinearConstantRankDistSet_iff {F' : Type*} [Field F'] [Algebra F' F]
    {k : ℕ} {U : Submodule F' (Matrix m n F)} :
    IsLinearConstantRankDistSet F' k U ↔ IsConstantRankDistSet k (U : Set (Matrix m n F)) :=
  Iff.rfl

end Definitions

section StructuralAPI

variable {F : Type*} [Field F] {m n : Type*}

/-- Every constant rank-distance $k$ set satisfies the difference property. -/
lemma IsConstantRankDistSet.toDiffSet {k : ℕ} {U : Set (Matrix m n F)}
    (hU : IsConstantRankDistSet k U) : IsConstantRankDistDiffSet k U := hU.1

/-- If $0 \in U$, then `IsConstantRankDistDiffSet k U` is equivalent to
`IsConstantRankDistSet k U`. -/
lemma isConstantRankDistSet_iff_diffSet_of_zero_mem {k : ℕ} {U : Set (Matrix m n F)}
    (h0 : (0 : Matrix m n F) ∈ U) :
    IsConstantRankDistSet k U ↔ IsConstantRankDistDiffSet k U := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun A hA hne ↦ ?_⟩⟩
  simpa using h A hA 0 h0 hne

/-- Adding `0` to a constant rank-distance $k$ set preserves `IsConstantRankDistSet k`. -/
lemma IsConstantRankDistSet.insert_zero [Finite n] {k : ℕ} {U : Set (Matrix m n F)}
    (hU : IsConstantRankDistSet k U) : IsConstantRankDistSet k (insert 0 U) := by
  refine ⟨fun A hA B hB hAB ↦ ?_, fun A hA hne ↦ ?_⟩
  · rcases hA with rfl | hA <;> rcases hB with rfl | hB
    · exact (hAB rfl).elim
    · rw [zero_sub, Matrix.rank_neg]; exact hU.2 B hB (Ne.symm hAB)
    · rw [sub_zero]; exact hU.2 A hA hAB
    · exact hU.1 A hA B hB hAB
  · rcases hA with rfl | hA
    · exact (hne rfl).elim
    · exact hU.2 A hA hne

/-- Subsets inherit `IsConstantRankDistSet`. -/
lemma IsConstantRankDistSet.mono {k : ℕ} {U V : Set (Matrix m n F)}
    (hU : IsConstantRankDistSet k U) (hsub : V ⊆ U) : IsConstantRankDistSet k V :=
  ⟨fun A hA B hB hne ↦ hU.1 A (hsub hA) B (hsub hB) hne,
    fun A hA hne ↦ hU.2 A (hsub hA) hne⟩

/-- The empty set is a constant rank-distance $k$ set for every $k$. -/
lemma isConstantRankDistSet_empty (k : ℕ) :
    IsConstantRankDistSet k (∅ : Set (Matrix m n F)) :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- The singleton `{0}` is a constant rank-distance $k$ set for every $k$. -/
lemma isConstantRankDistSet_singleton_zero (k : ℕ) :
    IsConstantRankDistSet k ({0} : Set (Matrix m n F)) :=
  ⟨fun _ hA _ hB hne ↦ (hne ((Set.mem_singleton_iff.mp hA).trans
      (Set.mem_singleton_iff.mp hB).symm)).elim,
    fun _ hA hne ↦ (hne hA).elim⟩

/-- **Translation reduction**: if $U'$ satisfies `IsConstantRankDistDiffSet k U'` and $A \in U'$,
then $U := \{A - B \mid B \in U'\}$ contains $0$ and is a constant rank-distance $k$ set. -/
theorem isConstantRankDistSet_translate_sub {k : ℕ} {U' : Set (Matrix m n F)}
    (hU' : IsConstantRankDistDiffSet k U') {A : Matrix m n F} (hA : A ∈ U') :
    IsConstantRankDistSet k ((fun B ↦ A - B) '' U') := by
  have h0 : (0 : Matrix m n F) ∈ (fun B ↦ A - B) '' U' := ⟨A, hA, sub_self A⟩
  rw [isConstantRankDistSet_iff_diffSet_of_zero_mem h0]
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
  have hBne : B₂ ≠ B₁ := fun h ↦ hne (congr_arg _ h.symm)
  have hsub : (A - B₁) - (A - B₂) = B₂ - B₁ := by abel
  rw [hsub]
  exact hU' B₂ hB₂ B₁ hB₁ hBne

/-- Translation $B \mapsto A - B$ preserves cardinality (`Set.ncard`). -/
lemma ncard_translate_sub (U' : Set (Matrix m n F)) (A : Matrix m n F) :
    ((fun B ↦ A - B) '' U').ncard = U'.ncard :=
  Set.ncard_image_of_injective U' (fun _ _ h ↦ sub_right_injective h)

/-- Existence form of translation reduction inside any additive subgroup $H \le M_{m \times n}(F)$:
a difference-only constant rank-distance $k$ subset $U' \subseteq H$ yields a constant rank-distance
$k$ subset $U \subseteq H$ with the same cardinality. -/
theorem exists_isConstantRankDistSet_of_diffSet {k : ℕ} {H : AddSubgroup (Matrix m n F)}
    {U' : Set (Matrix m n F)} (hsub : U' ⊆ (H : Set (Matrix m n F)))
    (hU' : IsConstantRankDistDiffSet k U') :
    ∃ U : Set (Matrix m n F),
      U ⊆ (H : Set (Matrix m n F)) ∧ IsConstantRankDistSet k U ∧ U.ncard = U'.ncard := by
  rcases U'.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
  · exact ⟨∅, Set.empty_subset _, isConstantRankDistSet_empty k, rfl⟩
  · refine ⟨(fun B ↦ A - B) '' U', ?_, isConstantRankDistSet_translate_sub hU' hA,
      ncard_translate_sub U' A⟩
    rintro _ ⟨B, hB, rfl⟩
    exact H.sub_mem (hsub hA) (hsub hB)

/-- For an additive subgroup $U \le M_{m \times n}(F)$, `IsConstantRankDistSet k U` holds iff
every nonzero element of $U$ has rank $k$. -/
theorem isConstantRankDistSet_addSubgroup_iff {k : ℕ} (U : AddSubgroup (Matrix m n F)) :
    IsConstantRankDistSet k (U : Set (Matrix m n F)) ↔ ∀ A ∈ U, A ≠ 0 → A.rank = k := by
  refine ⟨fun h ↦ h.2, fun h ↦
    ⟨fun A hA B hB hne ↦ h (A - B) (U.sub_mem hA hB) (sub_ne_zero.mpr hne), h⟩⟩

/-- For an $F'$-submodule $U \le M_{m \times n}(F)$, `IsLinearConstantRankDistSet F' k U` holds iff
every nonzero element of $U$ has rank $k$. -/
theorem isLinearConstantRankDistSet_iff_forall_ne_zero {F' : Type*} [Field F'] [Algebra F' F]
    {k : ℕ} (U : Submodule F' (Matrix m n F)) :
    IsLinearConstantRankDistSet F' k U ↔ ∀ A ∈ U, A ≠ 0 → A.rank = k :=
  isConstantRankDistSet_addSubgroup_iff U.toAddSubgroup

/-- Determinant characterization of `IsPartialSpreadSet` on $n \times n$ matrices:
a set $U \subseteq M_n(F)$ is a partial spread set iff $\det(A - B) \ne 0$ for all distinct
$A, B \in U$ and $\det A \ne 0$ for all nonzero $A \in U$. -/
theorem isPartialSpreadSet_iff_det_ne_zero [Fintype n] [DecidableEq n] {U : Set (Matrix n n F)} :
    IsPartialSpreadSet U ↔
      (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A - B).det ≠ 0) ∧ (∀ A ∈ U, A ≠ 0 → A.det ≠ 0) := by
  have hrank : ∀ M : Matrix n n F, M.rank = Fintype.card n ↔ M.det ≠ 0 := fun M ↦ by
    constructor
    · intro hr
      have hsurj : Function.Surjective M.mulVecLin :=
        Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr
      have hinj : Function.Injective M.mulVec :=
        LinearMap.injective_iff_surjective.mpr hsurj
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
        (Matrix.mulVec_injective_iff_isUnit.mp hinj))
    · exact Matrix.rank_of_det_ne_zero
  simp only [isPartialSpreadSet_iff, isConstantRankDistSet_iff, hrank]

/-- Single-element maximality criterion within $S$: a constant rank-distance $k$ set $U \subseteq S$
is maximal within $S$ iff no matrix $A \in S \setminus U$ can be adjoined to form a constant
rank-distance $k$ set. -/
theorem isMaximalConstantRankDistSetWithin_iff_no_insert {k : ℕ} {S U : Set (Matrix m n F)}
    (hsub : U ⊆ S) (hU : IsConstantRankDistSet k U) :
    IsMaximalConstantRankDistSetWithin k S U ↔
      ∀ A ∈ S, A ∉ U → ¬ IsConstantRankDistSet k (insert A U) := by
  refine ⟨fun hmax A hAS hAU hins ↦ ?_, fun hno ↦ ⟨hsub, hU, fun V hVS hUV hV ↦ ?_⟩⟩
  · have hVS : insert A U ⊆ S := Set.insert_subset hAS hsub
    have heq := hmax.2.2 (insert A U) hVS (Set.subset_insert A U) hins
    exact hAU (heq ▸ Set.mem_insert A U)
  · refine Set.Subset.antisymm (fun A hAV ↦ ?_) hUV
    by_contra hAU
    exact hno A (hVS hAV) hAU (hV.mono (Set.insert_subset hAV hUV))

/-- Mapping entries along a field homomorphism preserves `IsConstantRankDistSet k`. -/
theorem IsConstantRankDistSet.map_ringHom [Finite m] [Finite n] {K : Type*} [Field K]
    (f : F →+* K) {k : ℕ} {U : Set (Matrix m n F)} (hU : IsConstantRankDistSet k U) :
    IsConstantRankDistSet k ((Matrix.map · f) '' U) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    have hAB : A ≠ B := fun h ↦ hne (congrArg (fun M : Matrix m n F ↦ M.map f) h)
    have hsub : A.map f - B.map f = (A - B).map f := by ext i j; simp
    rw [hsub, Matrix.rank_map]
    exact hU.1 A hA B hB hAB
  · rintro _ ⟨A, hA, rfl⟩ hne
    have hA0 : A ≠ 0 := fun h ↦ hne (by simp [h])
    rw [Matrix.rank_map]
    exact hU.2 A hA hA0

/-- Mapping entries along a field homomorphism preserves `IsPartialSpreadSet`. -/
theorem IsPartialSpreadSet.map_ringHom [Fintype n] {K : Type*} [Field K] (f : F →+* K)
    {U : Set (Matrix n n F)} (hU : IsPartialSpreadSet U) :
    IsPartialSpreadSet ((Matrix.map · f) '' U) :=
  IsConstantRankDistSet.map_ringHom f hU

end StructuralAPI

section ConcreteWitnesses

/-- Positive witness over any field $F$: `{0, 1}` in $M_2(F)$ is a partial spread set (constant
rank-distance `2` set) of cardinality `2`. -/
theorem exists_isPartialSpreadSet_fin_two (F : Type*) [Field F] :
    ∃ U : Set (Matrix (Fin 2) (Fin 2) F), IsPartialSpreadSet U ∧ U.ncard = 2 := by
  have h01 : (0 : Matrix (Fin 2) (Fin 2) F) ≠ (1 : Matrix (Fin 2) (Fin 2) F) := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp at h00
  refine ⟨{0, 1}, ?_, Set.ncard_pair h01⟩
  rw [isPartialSpreadSet_iff_det_ne_zero]
  refine ⟨fun A hA B hB hne ↦ ?_, fun A hA hne ↦ ?_⟩
  · rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hne rfl).elim
    · simp [Matrix.det_fin_two]
    · simp
    · exact (hne rfl).elim
  · rcases hA with rfl | rfl
    · exact (hne rfl).elim
    · simp

/-- Negative witness over any field $F$: `{0, Matrix.single 0 0 1}` in $M_2(F)$ is not a partial
spread set (its nonzero element has determinant `0`). -/
theorem exists_not_isPartialSpreadSet_fin_two (F : Type*) [Field F] :
    ¬ IsPartialSpreadSet ({0, Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F)} :
      Set (Matrix (Fin 2) (Fin 2) F)) := by
  rw [isPartialSpreadSet_iff_det_ne_zero]
  rintro ⟨_, hnz⟩
  have hne : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F) ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp at h00
  have hdet := hnz _ (by simp) hne
  apply hdet
  simp [Matrix.det_fin_two]

end ConcreteWitnesses

end RankMetric
