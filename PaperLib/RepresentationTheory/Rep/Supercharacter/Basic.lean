module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Setoid.Partition
public import TauCeti.RepresentationTheory.CharacterTable.Table

import Mathlib.Data.ZMod.Basic

/-!
# Supercharacter Theories of Finite Groups

Let `G` be a finite group and let `Irr(G)` be its set of complex irreducible characters, indexed
by `Fin (Nat.card (ConjClasses G))` via `TauCeti.irreducibleCharacter ℂ`. For a subset
`X ⊆ Fin (Nat.card (ConjClasses G))`, the associated **supercharacter** is the weighted character
sum
$$\sigma_X(g) = \sum_{i \in X} \chi_i(1)\,\chi_i(g),$$
with squared $L^2$-norm $\|X\|_2^2 = \sum_{i \in X} \chi_i(1)^2$.

A **supercharacter theory** (`SupercharacterTheory G`) in the sense of Diaconis and Isaacs
consists of a partition `supercharBlocks` of the irreducible character indices and a partition
`superclasses` of `G` of the same cardinality such that `{1} ∈ superclasses` and every
supercharacter `σ_X` (`X ∈ supercharBlocks`) is constant on each superclass `K ∈ superclasses`.
Rescaling the supercharacter table by the diagonal matrices
`leftMultiplier = diag((√|G| · √‖X‖₂²)⁻¹)` and `rightMultiplier = diag(√|K|)` produces a unitary
matrix `unitaryTable`, yielding both row and column orthogonality relations. The supercharacters
form a basis of the space `superclassFunctions` of functions constant on superclasses; in
particular, every superclass is a union of conjugacy classes, and the trivial character always
forms a singleton block.

This module also formalizes André's equivalent formulation (`AndreSupercharacterTheory G`)
in terms of multiplicity-disjoint nonzero character combinations and proves the Diaconis--Isaacs
equivalence (including automatic recovery of `{1} ∈ superclasses` and positive-scalar
proportionality to the canonical supercharacters), together with the minimal and maximal extremal
supercharacter theories and a strict-separation witness on `Multiplicative (ZMod 3)`.

## Main declarations

All declarations below reside in `PaperLib.RepresentationTheory.Rep.Supercharacter`:

* `supercharacter`, `supercharNormSq`, `supercharDegreeSum`: block supercharacters, squared
  $L^2$-norms, degree sums, conjugation/inversion laws, and Hermitian orthogonality
  (`card_inv_mul_sum_supercharacter_mul_conj_disjoint`,
  `card_inv_mul_sum_supercharacter_mul_conj_self`).
* `SupercharacterTheory`: Diaconis--Isaacs supercharacter theory bundled over canonical
  `Setoid.IsPartition` partitions of `Fin (Nat.card (ConjClasses G))` and `G`.
* `SupercharacterTheory.evalSupercharacter`, `SupercharacterTheory.table`,
  `SupercharacterTheory.leftMultiplier`, `SupercharacterTheory.rightMultiplier`,
  `SupercharacterTheory.unitaryTable`: supercharacter table and its unitary rescaling.
* `SupercharacterTheory.row_orthogonality`, `SupercharacterTheory.unitaryTable_mul_conjTranspose`,
  `SupercharacterTheory.conjTranspose_mul_unitaryTable`,
  `SupercharacterTheory.column_orthogonality_weighted`,
  `SupercharacterTheory.column_orthogonality`: row orthogonality, unitarity, and column
  orthogonality of the supercharacter table.
* `SupercharacterTheory.superclassFunctions`,
  `SupercharacterTheory.linearIndependent_supercharacter`,
  `SupercharacterTheory.finrank_superclassFunctions`,
  `SupercharacterTheory.basisSupercharacter`,
  `SupercharacterTheory.existsUnique_supercharacter_expansion`,
  `SupercharacterTheory.mem_superclassFunctions_classFunction`,
  `SupercharacterTheory.isConj_mem_superclass`,
  `SupercharacterTheory.singleton_trivial_mem_supercharBlocks`: superclass-function basis,
  conjugacy-class coarsening, and singleton trivial-character block.
* `multCharacter`, `blockMult`, `AndreSupercharacterTheory`, `SupercharacterTheory.toAndre`,
  `AndreSupercharacterTheory.singleton_one_mem_superclasses`,
  `AndreSupercharacterTheory.exists_pos_mul_supercharacter`,
  `AndreSupercharacterTheory.toSupercharacterTheory`,
  `SupercharacterTheory.toSupercharacterTheory_toAndre`: André's formulation and the equivalence
  with Diaconis--Isaacs supercharacter theories.
* `SupercharacterTheory.minimal`, `SupercharacterTheory.minimal_supercharBlocks`,
  `SupercharacterTheory.minimal_superclasses`, `SupercharacterTheory.maximal`,
  `SupercharacterTheory.maximal_superclasses`, `SupercharacterTheory.maximal_supercharBlocks`,
  `SupercharacterTheory.minimal_ne_maximal_zmodThree`: extremal supercharacter theories and a
  nontrivial separation witness on `Multiplicative (ZMod 3)`.

## References

* P. Diaconis and I. M. Isaacs, *Supercharacters and superclasses for algebra groups*, Trans. Amer.
  Math. Soc. **360** (2008), 2359--2392.
* C. A. M. André, *Basic characters of the unitriangular group*, J. Algebra **175** (1995),
  287--319.
* I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976.
-/

public section

open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

open scoped Matrix

section BlockSupercharacter

variable {G : Type*} [Group G] [Finite G]

/-- The squared $L^2$-norm `∑ i ∈ X, χ_i(1)^2` of a block of irreducible character indices. -/
noncomputable def supercharNormSq (X : Set (Fin (Nat.card (ConjClasses G)))) : ℝ :=
  ∑ i ∈ (Set.toFinite X).toFinset, (characterDegree ℂ i : ℝ) ^ 2

/-- Definitional formula for `supercharNormSq` with an arbitrary `Fintype` instance on `X`. -/
theorem supercharNormSq_def (X : Set (Fin (Nat.card (ConjClasses G)))) [Fintype X] :
    supercharNormSq X = ∑ i ∈ X.toFinset, (characterDegree ℂ i : ℝ) ^ 2 := by
  unfold supercharNormSq
  exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

@[simp]
theorem supercharNormSq_empty : supercharNormSq (G := G) ∅ = 0 := by
  simp [supercharNormSq]

@[simp]
theorem supercharNormSq_singleton (i : Fin (Nat.card (ConjClasses G))) :
    supercharNormSq ({i} : Set (Fin (Nat.card (ConjClasses G)))) =
      (characterDegree ℂ i : ℝ) ^ 2 := by
  classical
  rw [supercharNormSq_def]
  simp

/-- The squared $L^2$-norm of a block is the real cast of the natural-number sum of squared
irreducible degrees. -/
theorem supercharNormSq_eq_natCast (X : Set (Fin (Nat.card (ConjClasses G)))) [Fintype X] :
    supercharNormSq X = ((∑ i ∈ X.toFinset, characterDegree ℂ i ^ 2 : ℕ) : ℝ) := by
  rw [supercharNormSq_def]
  push_cast
  rfl

/-- Every nonempty block of irreducible character indices has strictly positive squared norm. -/
theorem supercharNormSq_pos {X : Set (Fin (Nat.card (ConjClasses G)))} (hX : X.Nonempty) :
    0 < supercharNormSq X := by
  classical
  rw [supercharNormSq_def]
  obtain ⟨i, hi⟩ := hX
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, Set.mem_toFinset.mpr hi, sq_pos_of_pos (Nat.cast_pos.mpr (characterDegree_pos ℂ i))⟩

/-- Every nonempty block of irreducible character indices has nonzero squared norm. -/
theorem supercharNormSq_ne_zero {X : Set (Fin (Nat.card (ConjClasses G)))} (hX : X.Nonempty) :
    supercharNormSq X ≠ 0 :=
  (supercharNormSq_pos hX).ne'

/-- The degree sum `∑ i ∈ X, χ_i(1)` of a block of irreducible character indices. -/
noncomputable def supercharDegreeSum (X : Set (Fin (Nat.card (ConjClasses G)))) : ℕ :=
  ∑ i ∈ (Set.toFinite X).toFinset, characterDegree ℂ i

/-- Definitional formula for `supercharDegreeSum` with an arbitrary `Fintype` instance on `X`. -/
theorem supercharDegreeSum_def (X : Set (Fin (Nat.card (ConjClasses G)))) [Fintype X] :
    supercharDegreeSum X = ∑ i ∈ X.toFinset, characterDegree ℂ i := by
  unfold supercharDegreeSum
  exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

/-- Every nonempty block of irreducible character indices has strictly positive degree sum. -/
theorem supercharDegreeSum_pos {X : Set (Fin (Nat.card (ConjClasses G)))} (hX : X.Nonempty) :
    0 < supercharDegreeSum X := by
  classical
  rw [supercharDegreeSum_def]
  obtain ⟨i, hi⟩ := hX
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨i, Set.mem_toFinset.mpr hi, characterDegree_pos ℂ i⟩

/-- Every nonempty block of irreducible character indices has nonzero degree sum. -/
theorem supercharDegreeSum_ne_zero {X : Set (Fin (Nat.card (ConjClasses G)))} (hX : X.Nonempty) :
    supercharDegreeSum X ≠ 0 :=
  (supercharDegreeSum_pos hX).ne'

/-- The **supercharacter** attached to a block `X` of irreducible character indices:
`σ_X(g) = ∑ i ∈ X, χ_i(1) * χ_i(g)`. -/
noncomputable def supercharacter (X : Set (Fin (Nat.card (ConjClasses G)))) (g : G) : ℂ :=
  ∑ i ∈ (Set.toFinite X).toFinset,
    (characterDegree ℂ i : ℂ) * irreducibleCharacter ℂ i g

/-- Definitional formula for `supercharacter` with an arbitrary `Fintype` instance on `X`. -/
theorem supercharacter_def (X : Set (Fin (Nat.card (ConjClasses G)))) [Fintype X] (g : G) :
    supercharacter X g =
      ∑ i ∈ X.toFinset, (characterDegree ℂ i : ℂ) * irreducibleCharacter ℂ i g := by
  unfold supercharacter
  exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

@[simp]
theorem supercharacter_empty (g : G) : supercharacter (G := G) ∅ g = 0 := by
  simp [supercharacter]

@[simp]
theorem supercharacter_singleton (i : Fin (Nat.card (ConjClasses G))) (g : G) :
    supercharacter ({i} : Set (Fin (Nat.card (ConjClasses G)))) g =
      (characterDegree ℂ i : ℂ) * irreducibleCharacter ℂ i g := by
  classical
  rw [supercharacter_def]
  simp

/-- At the identity element, a supercharacter evaluates to the squared $L^2$-norm of its block. -/
@[simp]
theorem supercharacter_one (X : Set (Fin (Nat.card (ConjClasses G)))) :
    supercharacter X 1 = (supercharNormSq X : ℂ) := by
  classical
  rw [supercharacter_def, supercharNormSq_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [irreducibleCharacter_one, sq]

/-- Every supercharacter is invariant under conjugation. -/
theorem supercharacter_conj (X : Set (Fin (Nat.card (ConjClasses G)))) (g h : G) :
    supercharacter X (h * g * h⁻¹) = supercharacter X g := by
  classical
  rw [supercharacter_def, supercharacter_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← character_irreducibleRepresentation ℂ i, Representation.char_conj]

/-- Every supercharacter is a complex class function on `G`. -/
theorem supercharacter_mem_classFunction (X : Set (Fin (Nat.card (ConjClasses G)))) :
    supercharacter X ∈ ClassFunction ℂ G :=
  ClassFunction.mem_iff.mpr fun g h ↦ supercharacter_conj X g h

/-- A supercharacter takes the same value on conjugate group elements. -/
theorem supercharacter_eq_of_isConj (X : Set (Fin (Nat.card (ConjClasses G))))
    {g h : G} (hgh : IsConj g h) :
    supercharacter X g = supercharacter X h :=
  ClassFunction.eq_of_isConj ⟨supercharacter X, supercharacter_mem_classFunction X⟩ hgh

/-- Complex conjugation of a supercharacter value inverts the group element. -/
@[simp]
theorem conj_supercharacter (X : Set (Fin (Nat.card (ConjClasses G)))) (g : G) :
    starRingEnd ℂ (supercharacter X g) = supercharacter X g⁻¹ := by
  classical
  rw [supercharacter_def, supercharacter_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Complex.conj_natCast, conj_irreducibleCharacter]

/-- The supercharacter of the full set of irreducible characters is the regular character:
it evaluates to `|G|` at `1` and `0` on all non-identity elements. -/
theorem supercharacter_univ (g : G) [Decidable (g = 1)] :
    supercharacter (Set.univ : Set (Fin (Nat.card (ConjClasses G)))) g =
      if g = 1 then (Nat.card G : ℂ) else 0 := by
  classical
  by_cases hg : g = 1
  · subst hg
    rw [ite_eq_left rfl, supercharacter_one, supercharNormSq_eq_natCast, Set.toFinset_univ]
    norm_cast
    exact sum_characterDegree_sq_eq_card ℂ
  · rw [ite_eq_right hg, supercharacter_def, Set.toFinset_univ]
    have hne : ConjClasses.mk g ≠ ConjClasses.mk (1 : G) := by
      intro h
      exact hg (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm))
    have hcol := sum_characterTable_mul_conj (ConjClasses.mk g) (ConjClasses.mk (1 : G))
    rw [ite_eq_right hne] at hcol
    rw [← hcol]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [characterTable_apply, characterTable_one, Complex.conj_natCast, mul_comm]

/-- Additivity of supercharacters across a block and its complement. -/
theorem supercharacter_add_compl (X : Set (Fin (Nat.card (ConjClasses G)))) (g : G) :
    supercharacter X g + supercharacter Xᶜ g =
      supercharacter (Set.univ : Set (Fin (Nat.card (ConjClasses G)))) g := by
  classical
  rw [supercharacter_def, supercharacter_def, supercharacter_def, Set.toFinset_univ,
    ← Finset.sum_union]
  · congr 1
    ext i
    simp
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Set.mem_toFinset, Set.mem_compl_iff] at hi1 hi2
    exact hi2 hi1

end BlockSupercharacter

section InnerProduct

variable {G : Type*} [Group G] [Fintype G]

private theorem card_inv_mul_sum_supercharacter_mul_conj
    (X Y : Set (Fin (Nat.card (ConjClasses G)))) :
    (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, supercharacter X g * starRingEnd ℂ (supercharacter Y g) =
      ∑ i ∈ (Set.toFinite X).toFinset, ∑ j ∈ (Set.toFinite Y).toFinset,
        (characterDegree ℂ i : ℂ) * (characterDegree ℂ j : ℂ) *
          if i = j then (1 : ℂ) else 0 := by
  classical
  have h1 : ∀ g : G, supercharacter X g * starRingEnd ℂ (supercharacter Y g) =
      ∑ i ∈ (Set.toFinite X).toFinset, ∑ j ∈ (Set.toFinite Y).toFinset,
        ((characterDegree ℂ i : ℂ) * (characterDegree ℂ j : ℂ)) *
          (characterTable ℂ G i (ConjClasses.mk g) *
            starRingEnd ℂ (characterTable ℂ G j (ConjClasses.mk g))) := by
    intro g
    rw [supercharacter, supercharacter, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Complex.conj_natCast, characterTable_apply, characterTable_apply]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Nat.card G : ℂ)⁻¹, mul_assoc,
    card_inv_mul_sum_characterTable_mul_conj i j]

/-- **Hermitian orthogonality of supercharacters on disjoint blocks**: if `X` and `Y` are disjoint
blocks of irreducible character indices, then `⟨σ_X, σ_Y⟩ = 0`. -/
theorem card_inv_mul_sum_supercharacter_mul_conj_disjoint
    {X Y : Set (Fin (Nat.card (ConjClasses G)))} (hXY : Disjoint X Y) :
    (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, supercharacter X g * starRingEnd ℂ (supercharacter Y g) = 0 := by
  rw [card_inv_mul_sum_supercharacter_mul_conj]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : i ≠ j := by
    rintro rfl
    exact Set.disjoint_left.mp hXY ((Set.Finite.mem_toFinset _).mp hi)
      ((Set.Finite.mem_toFinset _).mp hj)
  simp [hij]

/-- **Hermitian self-pairing of a supercharacter**: `⟨σ_X, σ_X⟩ = ‖X‖₂²`. -/
theorem card_inv_mul_sum_supercharacter_mul_conj_self
    (X : Set (Fin (Nat.card (ConjClasses G)))) :
    (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, supercharacter X g * starRingEnd ℂ (supercharacter X g) =
      (supercharNormSq X : ℂ) := by
  rw [card_inv_mul_sum_supercharacter_mul_conj, supercharNormSq]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hji
    simp [hji.symm]
  · intro hni
    exact absurd hi hni

end InnerProduct

section PartitionHelpers

private theorem sum_eq_sum_partition {α : Type*} [Fintype α]
    {P : Set (Set α)} (hP : Setoid.IsPartition P) [Fintype P]
    (f : α → ℂ) (c : P → ℂ) (hconst : ∀ K : P, ∀ x ∈ K.val, f x = c K) :
    ∑ x : α, f x = ∑ K : P, (Nat.card K.val : ℂ) * c K := by
  classical
  let φ : α → P := fun x ↦ ⟨(hP.2 x).choose, (hP.2 x).choose_spec.1.1⟩
  have hφ : ∀ x : α, ∀ K : P, φ x = K ↔ x ∈ K.val := fun x K ↦
    ⟨fun h ↦ h ▸ (hP.2 x).choose_spec.1.2,
     fun hx ↦ Subtype.ext ((hP.2 x).unique (hP.2 x).choose_spec.1 ⟨K.property, hx⟩)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := φ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hfilt : (Finset.univ.filter fun x : α ↦ φ x = K) = Finset.univ.filter (· ∈ K.val) := by
    ext x; simp [hφ]
  rw [hfilt]
  calc
    ∑ x ∈ Finset.univ.filter (· ∈ K.val), f x
      = ∑ _x ∈ Finset.univ.filter (· ∈ K.val), c K :=
        Finset.sum_congr rfl fun x hx ↦ hconst K x (Finset.mem_filter.mp hx).2
    _ = ((Finset.univ.filter (· ∈ K.val)).card : ℂ) * c K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.card K.val : ℂ) * c K := by
        congr 2; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private def partitionFunctions {α : Type*} (P : Set (Set α)) : Submodule ℂ (α → ℂ) where
  carrier := {f | ∀ K ∈ P, ∀ x ∈ K, ∀ y ∈ K, f x = f y}
  zero_mem' _ _ _ _ _ _ := rfl
  add_mem' hf₁ hf₂ K hK x hx y hy := by
    rw [Pi.add_apply, Pi.add_apply, hf₁ K hK x hx y hy, hf₂ K hK x hx y hy]
  smul_mem' c f hf K hK x hx y hy := by
    rw [Pi.smul_apply, Pi.smul_apply, hf K hK x hx y hy]

private noncomputable def partitionFunctionsEquiv {α : Type*} {P : Set (Set α)}
    (hP : Setoid.IsPartition P) :
    partitionFunctions P ≃ₗ[ℂ] (P → ℂ) where
  toFun f K := f.val (Setoid.nonempty_of_mem_partition hP K.property).some
  invFun c :=
    ⟨fun x ↦ c ⟨(hP.2 x).choose, (hP.2 x).choose_spec.1.1⟩, fun K hK x hx y hy ↦ by
      have h1 : (hP.2 x).choose = K := (hP.2 x).unique (hP.2 x).choose_spec.1 ⟨hK, hx⟩
      have h2 : (hP.2 y).choose = K := (hP.2 y).unique (hP.2 y).choose_spec.1 ⟨hK, hy⟩
      exact congrArg c (Subtype.ext (h1.trans h2.symm))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext x
    have hK := (hP.2 x).choose_spec.1
    exact f.property _ hK.1 _ (Setoid.nonempty_of_mem_partition hP hK.1).some_mem x hK.2
  right_inv c := by
    ext K
    have hmem := (Setoid.nonempty_of_mem_partition hP K.property).some_mem
    have heq := (hP.2 _).unique (hP.2 _).choose_spec.1 ⟨K.property, hmem⟩
    exact congrArg c (Subtype.ext heq)

private theorem isPartition_pair_compl {α : Type*} {s : Set α}
    (hs : s.Nonempty) (hsc : sᶜ.Nonempty) :
    Setoid.IsPartition ({s, sᶜ} : Set (Set α)) := by
  refine ⟨?_, fun a ↦ ?_⟩
  · rintro (h | h)
    · exact hs.ne_empty h.symm
    · exact hsc.ne_empty h.symm
  · by_cases ha : a ∈ s
    · refine ⟨s, ⟨Set.mem_insert _ _, ha⟩, fun t ⟨ht, hat⟩ ↦ ?_⟩
      rcases ht with rfl | rfl
      · rfl
      · exact absurd ha hat
    · refine ⟨sᶜ, ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), ha⟩, fun t ⟨ht, hat⟩ ↦ ?_⟩
      rcases ht with rfl | rfl
      · exact absurd hat ha
      · rfl

end PartitionHelpers

section SupercharacterTheoryDef

/-- A **supercharacter theory** of a finite group `G` in the sense of Diaconis and Isaacs:
a partition `supercharBlocks` of the irreducible character indices and a partition `superclasses`
of `G` of the same cardinality such that `{1}` is a superclass and every block supercharacter is
constant on every superclass. -/
@[ext]
structure SupercharacterTheory (G : Type*) [Group G] [Finite G] where
  /-- The partition of the irreducible character indices into supercharacter blocks. -/
  supercharBlocks : Set (Set (Fin (Nat.card (ConjClasses G))))
  /-- The partition of `G` into superclasses. -/
  superclasses : Set (Set G)
  /-- `supercharBlocks` partitions `Fin (Nat.card (ConjClasses G))`. -/
  isPartition_supercharBlocks : Setoid.IsPartition supercharBlocks
  /-- `superclasses` partitions `G`. -/
  isPartition_superclasses : Setoid.IsPartition superclasses
  /-- The identity element forms a singleton superclass `{1}`. -/
  singleton_one_mem_superclasses : ({1} : Set G) ∈ superclasses
  /-- There are equally many supercharacter blocks and superclasses. -/
  card_supercharBlocks_eq_card_superclasses :
    Nat.card supercharBlocks = Nat.card superclasses
  /-- Each block supercharacter is constant on every superclass. -/
  constant_on_superclasses :
    ∀ X ∈ supercharBlocks, ∀ K ∈ superclasses, ∀ g ∈ K, ∀ h ∈ K,
      supercharacter X g = supercharacter X h

namespace SupercharacterTheory

variable {G : Type*} [Group G] [Finite G]

/-- The set of supercharacter blocks of a finite group is finite. -/
instance instFiniteSupercharBlocks (𝒯 : SupercharacterTheory G) :
    Finite 𝒯.supercharBlocks :=
  Subtype.finite

/-- The set of superclasses of a finite group is finite. -/
instance instFiniteSuperclasses (𝒯 : SupercharacterTheory G) :
    Finite 𝒯.superclasses :=
  Subtype.finite

/-- The supercharacter blocks and superclasses are in bijection. -/
theorem nonempty_equiv_supercharBlocks_superclasses (𝒯 : SupercharacterTheory G) :
    Nonempty (𝒯.supercharBlocks ≃ 𝒯.superclasses) :=
  Finite.card_eq.mp 𝒯.card_supercharBlocks_eq_card_superclasses

/-- Every supercharacter block is nonempty. -/
theorem nonempty_of_mem_supercharBlocks (𝒯 : SupercharacterTheory G)
    {X : Set (Fin (Nat.card (ConjClasses G)))} (hX : X ∈ 𝒯.supercharBlocks) :
    X.Nonempty :=
  Setoid.nonempty_of_mem_partition 𝒯.isPartition_supercharBlocks hX

/-- Every superclass is nonempty. -/
theorem nonempty_of_mem_superclasses (𝒯 : SupercharacterTheory G)
    {K : Set G} (hK : K ∈ 𝒯.superclasses) :
    K.Nonempty :=
  Setoid.nonempty_of_mem_partition 𝒯.isPartition_superclasses hK

/-- Every superclass has strictly positive cardinality. -/
theorem card_superclass_pos (𝒯 : SupercharacterTheory G)
    {K : Set G} (hK : K ∈ 𝒯.superclasses) :
    0 < Nat.card K := by
  have : Nonempty K := (𝒯.nonempty_of_mem_superclasses hK).to_subtype
  exact Nat.card_pos

/-- Every supercharacter block has strictly positive squared $L^2$-norm. -/
theorem supercharNormSq_pos_of_mem (𝒯 : SupercharacterTheory G)
    {X : Set (Fin (Nat.card (ConjClasses G)))} (hX : X ∈ 𝒯.supercharBlocks) :
    0 < supercharNormSq X :=
  supercharNormSq_pos (𝒯.nonempty_of_mem_supercharBlocks hX)

/-- The constant value of the supercharacter `σ_X` on the superclass `K`. -/
noncomputable def evalSupercharacter (𝒯 : SupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (K : 𝒯.superclasses) : ℂ :=
  supercharacter X.val (𝒯.nonempty_of_mem_superclasses K.property).some

/-- Evaluating `evalSupercharacter X K` agrees with `supercharacter X.1 g` for every `g ∈ K.1`. -/
theorem evalSupercharacter_eq_of_mem (𝒯 : SupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (K : 𝒯.superclasses) {g : G} (hg : g ∈ K.val) :
    𝒯.evalSupercharacter X K = supercharacter X.val g :=
  𝒯.constant_on_superclasses X.val X.property K.val K.property _
    (𝒯.nonempty_of_mem_superclasses K.property).some_mem g hg

/-! ### Supercharacter table, unitary rescaling, and orthogonality -/

/-- The **supercharacter table** of `𝒯`: the matrix whose `(X, K)` entry is `σ_X(K)`. -/
noncomputable def table (𝒯 : SupercharacterTheory G) :
    Matrix 𝒯.supercharBlocks 𝒯.superclasses ℂ :=
  Matrix.of fun X K ↦ 𝒯.evalSupercharacter X K

@[simp]
theorem table_apply (𝒯 : SupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (K : 𝒯.superclasses) :
    𝒯.table X K = 𝒯.evalSupercharacter X K :=
  (rfl)

/-- The diagonal right rescaling matrix `diag(√|K|)` on superclasses. -/
noncomputable def rightMultiplier (𝒯 : SupercharacterTheory G) :
    Matrix 𝒯.superclasses 𝒯.superclasses ℂ :=
  Matrix.diagonal fun K ↦ (Real.sqrt (Nat.card K.val : ℝ) : ℂ)

/-- Definitional formula for `SupercharacterTheory.rightMultiplier`. -/
theorem rightMultiplier_def (𝒯 : SupercharacterTheory G) :
    𝒯.rightMultiplier = Matrix.diagonal fun K : 𝒯.superclasses ↦
      (Real.sqrt (Nat.card K.val : ℝ) : ℂ) :=
  (rfl)

/-- The diagonal left rescaling matrix `diag((√|G| · √‖X‖₂²)⁻¹)` on supercharacter blocks. -/
noncomputable def leftMultiplier (𝒯 : SupercharacterTheory G) :
    Matrix 𝒯.supercharBlocks 𝒯.supercharBlocks ℂ :=
  Matrix.diagonal fun X ↦
    ((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (supercharNormSq X.val))⁻¹ : ℂ)

/-- Definitional formula for `SupercharacterTheory.leftMultiplier`. -/
theorem leftMultiplier_def (𝒯 : SupercharacterTheory G) :
    𝒯.leftMultiplier = Matrix.diagonal fun X : 𝒯.supercharBlocks ↦
      ((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (supercharNormSq X.val))⁻¹ : ℂ) :=
  (rfl)

/-- The **unitarily rescaled supercharacter table**
`U(X, K) = (√|G| · √‖X‖₂²)⁻¹ · σ_X(K) · √|K|`, equal to
`leftMultiplier * table * rightMultiplier`. -/
noncomputable def unitaryTable (𝒯 : SupercharacterTheory G) :
    Matrix 𝒯.supercharBlocks 𝒯.superclasses ℂ :=
  Matrix.of fun X K ↦
    ((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (supercharNormSq X.val))⁻¹ : ℂ) *
      𝒯.evalSupercharacter X K * (Real.sqrt (Nat.card K.val : ℝ) : ℂ)

@[simp]
theorem unitaryTable_apply (𝒯 : SupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (K : 𝒯.superclasses) :
    𝒯.unitaryTable X K =
      ((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (supercharNormSq X.val))⁻¹ : ℂ) *
        𝒯.evalSupercharacter X K * (Real.sqrt (Nat.card K.val : ℝ) : ℂ) :=
  (rfl)

/-- The unitarily rescaled supercharacter table factors as
`leftMultiplier * table * rightMultiplier`. -/
theorem unitaryTable_eq_mul (𝒯 : SupercharacterTheory G)
    [Fintype 𝒯.supercharBlocks] [Fintype 𝒯.superclasses] :
    𝒯.unitaryTable = 𝒯.leftMultiplier * 𝒯.table * 𝒯.rightMultiplier := by
  ext X K
  simp [leftMultiplier, rightMultiplier, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- **Row orthogonality of the supercharacter table**:
`|G|⁻¹ ∑_K |K| · σ_X(K) · conj(σ_Y(K)) = δ_{X, Y} · ‖X‖₂²`. -/
theorem row_orthogonality (𝒯 : SupercharacterTheory G)
    [Fintype 𝒯.superclasses] [DecidableEq 𝒯.supercharBlocks]
    (X Y : 𝒯.supercharBlocks) :
    (Nat.card G : ℂ)⁻¹ *
        ∑ K : 𝒯.superclasses, (Nat.card K.val : ℂ) *
          𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter Y K) =
      if X = Y then (supercharNormSq X.val : ℂ) else 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  have hsum : ∑ g : G, supercharacter X.val g * starRingEnd ℂ (supercharacter Y.val g) =
      ∑ K : 𝒯.superclasses, (Nat.card K.val : ℂ) *
        (𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter Y K)) :=
    sum_eq_sum_partition 𝒯.isPartition_superclasses
      (fun g ↦ supercharacter X.val g * starRingEnd ℂ (supercharacter Y.val g))
      (fun K ↦ 𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter Y K))
      (fun K g hg ↦ by
        rw [𝒯.evalSupercharacter_eq_of_mem X K hg, 𝒯.evalSupercharacter_eq_of_mem Y K hg])
  have hrewrite :
      ∑ K : 𝒯.superclasses, (Nat.card K.val : ℂ) *
          𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter Y K) =
        ∑ g : G, supercharacter X.val g * starRingEnd ℂ (supercharacter Y.val g) := by
    rw [hsum]
    exact Finset.sum_congr rfl fun K _ ↦ mul_assoc _ _ _
  rw [hrewrite]
  by_cases hXY : X = Y
  · subst hXY
    rw [ite_eq_left rfl]
    exact card_inv_mul_sum_supercharacter_mul_conj_self X.val
  · rw [ite_eq_right hXY]
    have hdisj : Disjoint X.val Y.val :=
      𝒯.isPartition_supercharBlocks.pairwiseDisjoint X.property Y.property fun h ↦
        hXY (Subtype.ext h)
    exact card_inv_mul_sum_supercharacter_mul_conj_disjoint hdisj

/-- **Right unitarity of the rescaled supercharacter table**: `U * Uᴴ = 1`. -/
theorem unitaryTable_mul_conjTranspose (𝒯 : SupercharacterTheory G)
    [Fintype 𝒯.superclasses] [DecidableEq 𝒯.supercharBlocks] :
    𝒯.unitaryTable * 𝒯.unitaryTableᴴ = 1 := by
  ext X Y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsqrtG : (Real.sqrt (Nat.card G : ℝ) : ℂ) * (Real.sqrt (Nat.card G : ℝ) : ℂ) =
      (Nat.card G : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card G))
  have hterm : ∀ K : 𝒯.superclasses,
      𝒯.unitaryTable X K * 𝒯.unitaryTableᴴ K Y =
        ((Real.sqrt (supercharNormSq X.val) : ℂ) * (Real.sqrt (supercharNormSq Y.val) : ℂ))⁻¹ *
          ((Nat.card G : ℂ)⁻¹ *
            ((Nat.card K.val : ℂ) * 𝒯.evalSupercharacter X K *
              starRingEnd ℂ (𝒯.evalSupercharacter Y K))) := by
    intro K
    have hsqrtK : (Real.sqrt (Nat.card K.val : ℝ) : ℂ) * (Real.sqrt (Nat.card K.val : ℝ) : ℂ) =
        (Nat.card K.val : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card K.val))
    simp only [Matrix.conjTranspose_apply, unitaryTable_apply, star_mul', Complex.star_def,
      map_inv₀, map_mul, Complex.conj_ofReal]
    rw [← hsqrtG, ← hsqrtK, mul_inv, mul_inv, mul_inv, mul_inv]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [𝒯.row_orthogonality X Y]
  by_cases hXY : X = Y
  · subst hXY
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hsq : (Real.sqrt (supercharNormSq X.val) : ℂ) * (Real.sqrt (supercharNormSq X.val) : ℂ) =
        (supercharNormSq X.val : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (𝒯.supercharNormSq_pos_of_mem X.property).le
    rw [hsq]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (𝒯.supercharNormSq_pos_of_mem X.property).ne')
  · rw [ite_eq_right hXY, ite_eq_right hXY, mul_zero]

/-- **Left unitarity of the rescaled supercharacter table**: `Uᴴ * U = 1`. -/
theorem conjTranspose_mul_unitaryTable (𝒯 : SupercharacterTheory G)
    [Fintype 𝒯.supercharBlocks] [DecidableEq 𝒯.superclasses] :
    𝒯.unitaryTableᴴ * 𝒯.unitaryTable = 1 := by
  classical
  let _ : Fintype 𝒯.superclasses := Fintype.ofFinite 𝒯.superclasses
  exact (Matrix.mul_eq_one_comm_of_equiv
    𝒯.nonempty_equiv_supercharBlocks_superclasses.some).mp
    𝒯.unitaryTable_mul_conjTranspose

/-- **Column orthogonality of the supercharacter table (unitary-weighted form)**:
`(√|K| · √|L| / |G|) · ∑_X σ_X(K) · conj(σ_X(L)) / ‖X‖₂² = δ_{K, L}`. -/
theorem column_orthogonality_weighted (𝒯 : SupercharacterTheory G)
    [Fintype 𝒯.supercharBlocks] [DecidableEq 𝒯.superclasses]
    (K L : 𝒯.superclasses) :
    (((Real.sqrt (Nat.card K.val : ℝ) * Real.sqrt (Nat.card L.val : ℝ) / (Nat.card G : ℝ)) : ℝ)
      : ℂ) *
        ∑ X : 𝒯.supercharBlocks,
          𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter X L) /
            (supercharNormSq X.val : ℂ) =
      if K = L then 1 else 0 := by
  have hLK := congrFun (congrFun 𝒯.conjTranspose_mul_unitaryTable L) K
  rw [Matrix.mul_apply, Matrix.one_apply] at hLK
  have hsqrtG : (Real.sqrt (Nat.card G : ℝ) : ℂ) * (Real.sqrt (Nat.card G : ℝ) : ℂ) =
      (Nat.card G : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card G))
  have hterm : ∀ X : 𝒯.supercharBlocks,
      𝒯.unitaryTableᴴ L X * 𝒯.unitaryTable X K =
        (((Real.sqrt (Nat.card K.val : ℝ) * Real.sqrt (Nat.card L.val : ℝ) /
            (Nat.card G : ℝ)) : ℝ) : ℂ) *
          (𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter X L) /
            (supercharNormSq X.val : ℂ)) := by
    intro X
    have hsqX : (Real.sqrt (supercharNormSq X.val) : ℂ) * (Real.sqrt (supercharNormSq X.val) : ℂ) =
        (supercharNormSq X.val : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (𝒯.supercharNormSq_pos_of_mem X.property).le
    simp only [Matrix.conjTranspose_apply, unitaryTable_apply, star_mul', Complex.star_def,
      map_inv₀, map_mul, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← hsqrtG, ← hsqX, mul_inv, mul_inv, mul_inv]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hLK
  simpa [eq_comm] using hLK

/-- **Column orthogonality of the supercharacter table**:
`∑_X σ_X(K) · conj(σ_X(L)) / ‖X‖₂² = δ_{K, L} · |G| / |K|`. -/
theorem column_orthogonality (𝒯 : SupercharacterTheory G)
    [Fintype 𝒯.supercharBlocks] [DecidableEq 𝒯.superclasses]
    (K L : 𝒯.superclasses) :
    ∑ X : 𝒯.supercharBlocks,
        𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter X L) /
          (supercharNormSq X.val : ℂ) =
      if K = L then (Nat.card G : ℂ) / (Nat.card K.val : ℂ) else 0 := by
  have hw := 𝒯.column_orthogonality_weighted K L
  have hKpos : (0 : ℝ) < Real.sqrt (Nat.card K.val : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (𝒯.card_superclass_pos K.property))
  have hLpos : (0 : ℝ) < Real.sqrt (Nat.card L.val : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (𝒯.card_superclass_pos L.property))
  have hGpos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hcne :
      (((Real.sqrt (Nat.card K.val : ℝ) * Real.sqrt (Nat.card L.val : ℝ) /
        (Nat.card G : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (mul_pos hKpos hLpos) hGpos).ne'
  by_cases hKL : K = L
  · subst hKL
    rw [ite_eq_left rfl] at hw ⊢
    have hsqK : Real.sqrt (Nat.card K.val : ℝ) * Real.sqrt (Nat.card K.val : ℝ) =
        (Nat.card K.val : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [hsqK, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast] at hw
    have hKcast : (Nat.card K.val : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (𝒯.card_superclass_pos K.property).ne'
    have hGcast : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    calc
      ∑ X : 𝒯.supercharBlocks,
          𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter X K) /
            (supercharNormSq X.val : ℂ)
        = ((Nat.card G : ℂ) / (Nat.card K.val : ℂ)) *
            (((Nat.card K.val : ℂ) / (Nat.card G : ℂ)) *
              ∑ X : 𝒯.supercharBlocks,
                𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter X K) /
                  (supercharNormSq X.val : ℂ)) := by
          field_simp [hKcast, hGcast]
      _ = (Nat.card G : ℂ) / (Nat.card K.val : ℂ) := by rw [hw, mul_one]
  · rw [ite_eq_right hKL] at hw ⊢
    exact (mul_eq_zero.mp hw).resolve_left hcne

/-! ### Superclass functions, basis theorem, conjugacy coarsening, and trivial block -/

/-- The `ℂ`-submodule of **superclass functions**: functions `G → ℂ` that are constant on every
superclass of `𝒯`. -/
def superclassFunctions (𝒯 : SupercharacterTheory G) : Submodule ℂ (G → ℂ) :=
  partitionFunctions 𝒯.superclasses

theorem mem_superclassFunctions_iff (𝒯 : SupercharacterTheory G) {f : G → ℂ} :
    f ∈ 𝒯.superclassFunctions ↔ ∀ K ∈ 𝒯.superclasses, ∀ g ∈ K, ∀ h ∈ K, f g = f h :=
  Iff.rfl

/-- Every block supercharacter is a superclass function. -/
theorem supercharacter_mem_superclassFunctions (𝒯 : SupercharacterTheory G)
    (X : 𝒯.supercharBlocks) :
    supercharacter X.val ∈ 𝒯.superclassFunctions :=
  𝒯.constant_on_superclasses X.val X.property

/-- The supercharacters of `𝒯` are linearly independent in `G → ℂ`. -/
theorem linearIndependent_supercharacter (𝒯 : SupercharacterTheory G) :
    LinearIndependent ℂ (fun X : 𝒯.supercharBlocks ↦ supercharacter X.val) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
  rw [Fintype.linearIndependent_iff]
  intro c hc Y
  have hzero :
      (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, (∑ X : 𝒯.supercharBlocks, c X • supercharacter X.val) g *
          starRingEnd ℂ (supercharacter Y.val g) = 0 := by
    rw [hc]; simp
  have hpt : ∀ g : G, (∑ X : 𝒯.supercharBlocks, c X • supercharacter X.val) g *
      starRingEnd ℂ (supercharacter Y.val g) =
      ∑ X : 𝒯.supercharBlocks,
        c X * (supercharacter X.val g * starRingEnd ℂ (supercharacter Y.val g)) := fun g ↦ by
    rw [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun X _ ↦ by simp [mul_assoc]
  simp_rw [hpt] at hzero
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single Y] at hzero
  · rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Nat.card G : ℂ)⁻¹, mul_assoc,
      card_inv_mul_sum_supercharacter_mul_conj_self Y.val] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right
      (Complex.ofReal_ne_zero.mpr (𝒯.supercharNormSq_pos_of_mem Y.property).ne')
  · intro X _ hXY
    have hdisj : Disjoint X.val Y.val :=
      𝒯.isPartition_supercharBlocks.pairwiseDisjoint X.property Y.property fun h ↦
        hXY (Subtype.ext h)
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Nat.card G : ℂ)⁻¹, mul_assoc,
      card_inv_mul_sum_supercharacter_mul_conj_disjoint hdisj, mul_zero]
  · intro hY
    exact absurd (Finset.mem_univ Y) hY

/-- The linear equivalence between superclass functions on `G` and arbitrary complex functions on
the set of superclasses. -/
noncomputable def superclassFunctionsEquiv (𝒯 : SupercharacterTheory G) :
    𝒯.superclassFunctions ≃ₗ[ℂ] (𝒯.superclasses → ℂ) :=
  partitionFunctionsEquiv 𝒯.isPartition_superclasses

/-- Evaluating `superclassFunctionsEquiv f` at a superclass `K` returns `f g` for any `g ∈ K`. -/
theorem superclassFunctionsEquiv_apply_of_mem (𝒯 : SupercharacterTheory G)
    (f : 𝒯.superclassFunctions) (K : 𝒯.superclasses) {g : G} (hg : g ∈ K.val) :
    𝒯.superclassFunctionsEquiv f K = f.val g :=
  f.property K.val K.property _ (𝒯.nonempty_of_mem_superclasses K.property).some_mem g hg

/-- Evaluating `superclassFunctionsEquiv.symm c` at `g ∈ K` returns `c K`. -/
theorem superclassFunctionsEquiv_symm_apply_of_mem (𝒯 : SupercharacterTheory G)
    (c : 𝒯.superclasses → ℂ) (K : 𝒯.superclasses) {g : G} (hg : g ∈ K.val) :
    (𝒯.superclassFunctionsEquiv.symm c).val g = c K := by
  have heq : (𝒯.isPartition_superclasses.2 g).choose = K.val :=
    (𝒯.isPartition_superclasses.2 g).unique
      (𝒯.isPartition_superclasses.2 g).choose_spec.1 ⟨K.property, hg⟩
  exact congrArg c (Subtype.ext heq)

/-- The dimension of the space of superclass functions equals the number of superclasses. -/
theorem finrank_superclassFunctions (𝒯 : SupercharacterTheory G) :
    Module.finrank ℂ 𝒯.superclassFunctions = Nat.card 𝒯.superclasses := by
  let _ : Fintype 𝒯.superclasses := Fintype.ofFinite 𝒯.superclasses
  rw [LinearEquiv.finrank_eq 𝒯.superclassFunctionsEquiv, Module.finrank_pi_fintype]
  simp

/-- The supercharacters form a `ℂ`-basis of the space of superclass functions. -/
noncomputable def basisSupercharacter (𝒯 : SupercharacterTheory G) :
    Module.Basis 𝒯.supercharBlocks ℂ 𝒯.superclassFunctions :=
  let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
  basisOfLinearIndependentOfCardEqFinrank'
    (fun X : 𝒯.supercharBlocks ↦ ⟨supercharacter X.val, 𝒯.supercharacter_mem_superclassFunctions X⟩)
    (LinearIndependent.of_comp 𝒯.superclassFunctions.subtype 𝒯.linearIndependent_supercharacter)
    ((Nat.card_eq_fintype_card.symm.trans 𝒯.card_supercharBlocks_eq_card_superclasses).trans
      𝒯.finrank_superclassFunctions.symm)

@[simp]
theorem basisSupercharacter_apply (𝒯 : SupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (g : G) :
    (𝒯.basisSupercharacter X).val g = supercharacter X.val g := by
  let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
  have h : ⇑𝒯.basisSupercharacter = fun Y : 𝒯.supercharBlocks ↦
      (⟨supercharacter Y.val, 𝒯.supercharacter_mem_superclassFunctions Y⟩ :
        𝒯.superclassFunctions) := by
    unfold basisSupercharacter
    exact coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  exact congrFun (congrArg Subtype.val (congrFun h X)) g

/-- Every superclass function admits a unique expansion as a complex linear combination of the
supercharacters of `𝒯`. -/
theorem existsUnique_supercharacter_expansion (𝒯 : SupercharacterTheory G)
    [Fintype 𝒯.supercharBlocks] {f : G → ℂ} (hf : f ∈ 𝒯.superclassFunctions) :
    ∃! c : 𝒯.supercharBlocks → ℂ,
      ∀ g : G, f g = ∑ X : 𝒯.supercharBlocks, c X * supercharacter X.val g := by
  let b := 𝒯.basisSupercharacter
  have hrepr : ∀ g : G, f g =
    ∑ X : 𝒯.supercharBlocks, b.repr ⟨f, hf⟩ X * supercharacter X.val g := by
    intro g
    have hsum : ∑ X : 𝒯.supercharBlocks, b.repr ⟨f, hf⟩ X • b X = ⟨f, hf⟩ := b.sum_repr ⟨f, hf⟩
    have hg := congrFun (congrArg Subtype.val hsum) g
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      b, basisSupercharacter_apply] at hg
    exact hg.symm
  refine ⟨fun X ↦ b.repr ⟨f, hf⟩ X, hrepr, fun c hc ↦ ?_⟩
  have hlin : ∑ X : 𝒯.supercharBlocks, (c X - b.repr ⟨f, hf⟩ X) • supercharacter X.val = 0 := by
    ext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ← hc g, ← hrepr g, sub_self]
  funext X
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp 𝒯.linearIndependent_supercharacter)
    (fun X ↦ c X - b.repr ⟨f, hf⟩ X) hlin X)

/-- Every superclass function is a class function on `G`. -/
theorem mem_superclassFunctions_classFunction (𝒯 : SupercharacterTheory G)
    {f : G → ℂ} (hf : f ∈ 𝒯.superclassFunctions) :
    f ∈ ClassFunction ℂ G := by
  let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
  obtain ⟨c, hc, -⟩ := 𝒯.existsUnique_supercharacter_expansion hf
  rw [ClassFunction.mem_iff]
  intro g h
  rw [hc (h * g * h⁻¹), hc g]
  exact Finset.sum_congr rfl fun X _ ↦ by rw [supercharacter_conj]

/-- **Conjugacy-class coarsening**: every superclass is closed under conjugation, i.e., every
superclass is a union of conjugacy classes of `G`. -/
theorem isConj_mem_superclass (𝒯 : SupercharacterTheory G)
    {K : Set G} (hK : K ∈ 𝒯.superclasses) {g h : G} (hg : g ∈ K) (hgh : IsConj g h) :
    h ∈ K := by
  have hind : K.indicator (fun _ ↦ (1 : ℂ)) ∈ 𝒯.superclassFunctions := by
    intro L hL x hx y hy
    by_cases hLK : L = K
    · subst hLK
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    · have hdisj : Disjoint K L :=
        𝒯.isPartition_superclasses.pairwiseDisjoint hK hL (Ne.symm hLK)
      simp [Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hx),
        Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hy)]
  have hcf := 𝒯.mem_superclassFunctions_classFunction hind
  have heq := ClassFunction.eq_of_isConj ⟨_, hcf⟩ hgh
  dsimp only at heq
  by_contra hh
  rw [Set.indicator_of_mem hg, Set.indicator_of_notMem hh] at heq
  exact one_ne_zero heq

/-- **The trivial character always forms a singleton supercharacter block.** -/
theorem singleton_trivial_mem_supercharBlocks (𝒯 : SupercharacterTheory G)
    {i₀ : Fin (Nat.card (ConjClasses G))} (hi₀ : irreducibleCharacter ℂ i₀ = fun _ : G ↦ (1 : ℂ)) :
    ({i₀} : Set (Fin (Nat.card (ConjClasses G)))) ∈ 𝒯.supercharBlocks := by
  classical
  let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
  obtain ⟨X₀, ⟨hX₀, hi₀X₀⟩, -⟩ := 𝒯.isPartition_supercharBlocks.2 i₀
  have hconst : (fun _ : G ↦ (1 : ℂ)) ∈ 𝒯.superclassFunctions := fun _ _ _ _ _ _ ↦ rfl
  obtain ⟨c, hc, -⟩ := 𝒯.existsUnique_supercharacter_expansion hconst
  let blk : Fin (Nat.card (ConjClasses G)) → 𝒯.supercharBlocks :=
    fun i ↦ ⟨(𝒯.isPartition_supercharBlocks.2 i).choose,
      (𝒯.isPartition_supercharBlocks.2 i).choose_spec.1.1⟩
  have hblk_mem : ∀ i, i ∈ (blk i).val :=
    fun i ↦ (𝒯.isPartition_supercharBlocks.2 i).choose_spec.1.2
  have hblk_eq : ∀ i (X : 𝒯.supercharBlocks), i ∈ X.val → blk i = X := fun i X hiX ↦
    Subtype.ext ((𝒯.isPartition_supercharBlocks.2 i).unique
      (𝒯.isPartition_supercharBlocks.2 i).choose_spec.1 ⟨X.property, hiX⟩)
  have hlin : ∑ i : Fin (Nat.card (ConjClasses G)),
      (c (blk i) * (characterDegree ℂ i : ℂ) - if i = i₀ then 1 else 0) •
        irreducibleCharacter ℂ i = 0 := by
    ext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hi₀]
    rw [sub_eq_zero, hc g, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := blk)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [supercharacter_def, Finset.mul_sum]
    have hfilt : Finset.univ.filter (fun i ↦ blk i = X) = X.val.toFinset := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
      exact ⟨fun h ↦ h ▸ hblk_mem i, hblk_eq i X⟩
    rw [hfilt]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hblk_eq i X (Set.mem_toFinset.mp hi), mul_assoc]
  have hcoeff := Fintype.linearIndependent_iff.mp
    (linearIndependent_irreducibleCharacter (k := ℂ)) _ hlin
  have hcX₀_ne : c ⟨X₀, hX₀⟩ ≠ 0 := by
    have h0 := sub_eq_zero.mp (hcoeff i₀)
    rw [ite_eq_left rfl, hblk_eq i₀ ⟨X₀, hX₀⟩ hi₀X₀] at h0
    intro hc0
    rw [hc0, zero_mul] at h0
    exact zero_ne_one h0
  have hX₀_eq : X₀ = {i₀} := by
    ext j
    constructor
    · intro hj
      by_contra hjne
      have hj0 := sub_eq_zero.mp (hcoeff j)
      rw [Set.mem_singleton_iff] at hjne
      rw [ite_eq_right hjne, hblk_eq j ⟨X₀, hX₀⟩ hj] at hj0
      have hdne : (characterDegree ℂ j : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (characterDegree_pos ℂ j).ne'
      exact hcX₀_ne ((mul_eq_zero.mp hj0).resolve_right hdne)
    · rintro rfl
      exact hi₀X₀
  rwa [← hX₀_eq]

end SupercharacterTheory

end SupercharacterTheoryDef

section AndreEquivalence

variable {G : Type*} [Group G] [Finite G]

/-- The character `∑ i, m i * χ_i(g)` associated to an irreducible-character multiplicity vector
`m : Fin (Nat.card (ConjClasses G)) → ℕ`. -/
noncomputable def multCharacter (m : Fin (Nat.card (ConjClasses G)) → ℕ) (g : G) : ℂ :=
  ∑ i : Fin (Nat.card (ConjClasses G)), (m i : ℂ) * irreducibleCharacter ℂ i g

/-- Definitional formula for `multCharacter`. -/
theorem multCharacter_def (m : Fin (Nat.card (ConjClasses G)) → ℕ) (g : G) :
    multCharacter m g =
      ∑ i : Fin (Nat.card (ConjClasses G)), (m i : ℂ) * irreducibleCharacter ℂ i g :=
  (rfl)

@[simp]
theorem multCharacter_one (m : Fin (Nat.card (ConjClasses G)) → ℕ) :
    multCharacter m 1 =
      ∑ i : Fin (Nat.card (ConjClasses G)), (m i : ℂ) * (characterDegree ℂ i : ℂ) := by
  simp [multCharacter]

/-- The canonical multiplicity vector `i ↦ χ_i(1)` on `X` and `0` outside `X`. -/
noncomputable def blockMult (X : Set (Fin (Nat.card (ConjClasses G))))
    (i : Fin (Nat.card (ConjClasses G))) : ℕ :=
  X.indicator (fun j ↦ characterDegree ℂ j) i

@[simp]
theorem blockMult_of_mem {X : Set (Fin (Nat.card (ConjClasses G)))}
    {i : Fin (Nat.card (ConjClasses G))} (hi : i ∈ X) :
    blockMult X i = characterDegree ℂ i :=
  Set.indicator_of_mem hi _

@[simp]
theorem blockMult_of_notMem {X : Set (Fin (Nat.card (ConjClasses G)))}
    {i : Fin (Nat.card (ConjClasses G))} (hi : i ∉ X) :
    blockMult X i = 0 :=
  Set.indicator_of_notMem hi _

@[simp]
theorem blockMult_pos_iff {X : Set (Fin (Nat.card (ConjClasses G)))}
    {i : Fin (Nat.card (ConjClasses G))} :
    0 < blockMult X i ↔ i ∈ X := by
  by_cases hi : i ∈ X
  · simp [hi, characterDegree_pos ℂ i]
  · simp [hi]

/-- The character of `blockMult X` is the supercharacter `supercharacter X`. -/
@[simp]
theorem multCharacter_blockMult (X : Set (Fin (Nat.card (ConjClasses G)))) (g : G) :
    multCharacter (blockMult X) g = supercharacter X g := by
  classical
  rw [multCharacter_def, supercharacter_def, ← Finset.sum_subset (Finset.subset_univ X.toFinset)]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [blockMult_of_mem (Set.mem_toFinset.mp hi)]
  · intro i _ hni
    rw [blockMult_of_notMem (by simpa using hni), Nat.cast_zero, zero_mul]

end AndreEquivalence

/-- An **André supercharacter theory** of a finite group `G`: a partition `superclasses` of `G`
together with an equally large set `supercharMults` of nonzero character multiplicity vectors
whose supports partition `Fin (Nat.card (ConjClasses G))` and whose characters are constant on
every superclass. -/
@[ext]
structure AndreSupercharacterTheory (G : Type*) [Group G] [Finite G] where
  /-- The set of nonzero irreducible-character multiplicity vectors. -/
  supercharMults : Set (Fin (Nat.card (ConjClasses G)) → ℕ)
  /-- The partition of `G` into superclasses. -/
  superclasses : Set (Set G)
  /-- `superclasses` partitions `G`. -/
  isPartition_superclasses : Setoid.IsPartition superclasses
  /-- Every multiplicity vector in `supercharMults` has at least one irreducible constituent. -/
  nonempty_support_of_mem : ∀ m ∈ supercharMults, ∃ i, 0 < m i
  /-- Every irreducible character is a constituent of a unique vector in `supercharMults`. -/
  existsUnique_mem_pos : ∀ i : Fin (Nat.card (ConjClasses G)), ∃! m ∈ supercharMults, 0 < m i
  /-- There are equally many multiplicity vectors and superclasses. -/
  card_supercharMults_eq_card_superclasses :
    Nat.card supercharMults = Nat.card superclasses
  /-- Each character `multCharacter m` is constant on every superclass. -/
  constant_on_superclasses :
    ∀ m ∈ supercharMults, ∀ K ∈ superclasses, ∀ g ∈ K, ∀ h ∈ K,
      multCharacter m g = multCharacter m h

section AndreEquivalence

variable {G : Type*} [Group G] [Finite G]

/-- Convert a Diaconis--Isaacs supercharacter theory into an André supercharacter theory by
recording the canonical degree-weighted multiplicity vectors `blockMult X`. -/
noncomputable def SupercharacterTheory.toAndre (𝒯 : SupercharacterTheory G) :
    AndreSupercharacterTheory G where
  supercharMults := blockMult '' 𝒯.supercharBlocks
  superclasses := 𝒯.superclasses
  isPartition_superclasses := 𝒯.isPartition_superclasses
  nonempty_support_of_mem := by
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨i, hi⟩ := 𝒯.nonempty_of_mem_supercharBlocks hX
    exact ⟨i, blockMult_pos_iff.mpr hi⟩
  existsUnique_mem_pos := by
    intro i
    obtain ⟨X, ⟨hX, hiX⟩, huniq⟩ := 𝒯.isPartition_supercharBlocks.2 i
    refine ⟨blockMult X, ⟨⟨X, hX, rfl⟩, blockMult_pos_iff.mpr hiX⟩, ?_⟩
    rintro _ ⟨⟨Y, hY, rfl⟩, hiY⟩
    exact congrArg blockMult (huniq Y ⟨hY, blockMult_pos_iff.mp hiY⟩)
  card_supercharMults_eq_card_superclasses := by
    have hinj : Function.Injective (blockMult (G := G)) := fun X Y hXY ↦ by
      ext i; rw [← blockMult_pos_iff, hXY, blockMult_pos_iff]
    rw [Nat.card_image_of_injective hinj, 𝒯.card_supercharBlocks_eq_card_superclasses]
  constant_on_superclasses := by
    rintro _ ⟨X, hX, rfl⟩ K hK g hg h hh
    simp only [multCharacter_blockMult]
    exact 𝒯.constant_on_superclasses X hX K hK g hg h hh

namespace AndreSupercharacterTheory

/-- The set of superclasses of an André supercharacter theory is finite. -/
instance instFiniteSuperclasses (𝒜 : AndreSupercharacterTheory G) :
    Finite 𝒜.superclasses :=
  Subtype.finite

/-- The set of multiplicity vectors of an André supercharacter theory is finite. -/
instance instFiniteSupercharMults (𝒜 : AndreSupercharacterTheory G) :
    Finite 𝒜.supercharMults := by
  have hcard : Nat.card 𝒜.supercharMults ≠ 0 := by
    rw [𝒜.card_supercharMults_eq_card_superclasses]
    obtain ⟨K, ⟨hK, _⟩, -⟩ := 𝒜.isPartition_superclasses.2 (1 : G)
    have : Nonempty 𝒜.superclasses := ⟨⟨K, hK⟩⟩
    exact Nat.card_pos.ne'
  exact Nat.finite_of_card_ne_zero hcard

/-- Every superclass of an André supercharacter theory is nonempty. -/
theorem nonempty_of_mem_superclasses (𝒜 : AndreSupercharacterTheory G)
    {K : Set G} (hK : K ∈ 𝒜.superclasses) :
    K.Nonempty :=
  Setoid.nonempty_of_mem_partition 𝒜.isPartition_superclasses hK

/-- **In any André supercharacter theory, `{1}` is automatically a superclass.** -/
theorem singleton_one_mem_superclasses (𝒜 : AndreSupercharacterTheory G) :
    ({1} : Set G) ∈ 𝒜.superclasses := by
  classical
  obtain ⟨K₁, ⟨hK₁, h1K₁⟩, -⟩ := 𝒜.isPartition_superclasses.2 (1 : G)
  have hK₁_eq : K₁ = {1} := by
    ext g
    constructor
    · intro hg
      have hchar_eq : ∀ i : Fin (Nat.card (ConjClasses G)),
          irreducibleCharacter ℂ i g = (characterDegree ℂ i : ℂ) := by
        intro i
        obtain ⟨m, ⟨hm, hmi⟩, -⟩ := 𝒜.existsUnique_mem_pos i
        have hconst := 𝒜.constant_on_superclasses m hm K₁ hK₁ g hg 1 h1K₁
        rw [multCharacter_def, multCharacter_one] at hconst
        have hre := congrArg Complex.re hconst
        simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          zero_mul, sub_zero] at hre
        have hnorm : ∀ j : Fin (Nat.card (ConjClasses G)),
            ‖irreducibleCharacter ℂ j g‖ ≤ (characterDegree ℂ j : ℝ) := fun j ↦ by
          rw [← character_irreducibleRepresentation ℂ j]
          simpa using Representation.norm_char_le_finrank
            (irreducibleRepresentation ℂ j) Nat.card_pos.ne' (pow_card_eq_one' (x := g))
        have hle : ∀ j : Fin (Nat.card (ConjClasses G)),
            (m j : ℝ) * (irreducibleCharacter ℂ j g).re ≤
              (m j : ℝ) * (characterDegree ℂ j : ℝ) := fun j ↦
          mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hnorm j)) (Nat.cast_nonneg _)
        have hall := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp hre i (Finset.mem_univ i)
        have hrei : (irreducibleCharacter ℂ i g).re = (characterDegree ℂ i : ℝ) :=
          mul_left_cancel₀ (Nat.cast_ne_zero.mpr hmi.ne') hall
        have him0 : (irreducibleCharacter ℂ i g).im = 0 := by
          have hsq : (irreducibleCharacter ℂ i g).re ^ 2 + (irreducibleCharacter ℂ i g).im ^ 2 ≤
              (characterDegree ℂ i : ℝ) ^ 2 := by
            rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
            exact pow_le_pow_left₀ (norm_nonneg _) (hnorm i) 2
          rw [hrei] at hsq
          nlinarith [sq_nonneg (irreducibleCharacter ℂ i g).im]
        exact Complex.ext (by simp [hrei]) (by simp [him0])
      have huniv : supercharacter (Set.univ : Set (Fin (Nat.card (ConjClasses G)))) g =
          (Nat.card G : ℂ) := by
        rw [supercharacter_def, Set.toFinset_univ]
        calc
          ∑ i : Fin (Nat.card (ConjClasses G)),
              (characterDegree ℂ i : ℂ) * irreducibleCharacter ℂ i g
            = ((∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ i ^ 2 : ℕ) : ℂ) := by
              push_cast
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hchar_eq i, sq]
          _ = (Nat.card G : ℂ) := by rw [sum_characterDegree_sq_eq_card]
      rw [supercharacter_univ g] at huniv
      by_contra hg1
      rw [Set.mem_singleton_iff] at hg1
      rw [ite_eq_right hg1] at huniv
      exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne') huniv.symm
    · rintro rfl
      exact h1K₁
  rwa [← hK₁_eq]

private theorem linearIndependent_multCharacter (𝒜 : AndreSupercharacterTheory G) :
    LinearIndependent ℂ (fun m : 𝒜.supercharMults ↦ multCharacter m.val) := by
  let _ : Fintype 𝒜.supercharMults := Fintype.ofFinite 𝒜.supercharMults
  rw [Fintype.linearIndependent_iff]
  intro c hc m₀
  obtain ⟨i₀, hi₀⟩ := 𝒜.nonempty_support_of_mem m₀.val m₀.property
  have hlin : ∑ i : Fin (Nat.card (ConjClasses G)),
      (∑ m : 𝒜.supercharMults, c m * (m.val i : ℂ)) • irreducibleCharacter ℂ i = 0 := by
    ext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    calc
      ∑ i : Fin (Nat.card (ConjClasses G)),
          (∑ m : 𝒜.supercharMults, c m * (m.val i : ℂ)) * irreducibleCharacter ℂ i g
        = ∑ m : 𝒜.supercharMults,
            c m * ∑ i : Fin (Nat.card (ConjClasses G)),
              (m.val i : ℂ) * irreducibleCharacter ℂ i g := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = (∑ m : 𝒜.supercharMults, c m • multCharacter m.val) g := by simp [multCharacter_def]
      _ = 0 := by rw [hc]; rfl
  have hi₀_eq := Fintype.linearIndependent_iff.mp
    (linearIndependent_irreducibleCharacter (k := ℂ)) _ hlin i₀
  rw [Finset.sum_eq_single m₀] at hi₀_eq
  · exact (mul_eq_zero.mp hi₀_eq).resolve_right (Nat.cast_ne_zero.mpr hi₀.ne')
  · intro m _ hmm₀
    have hmi₀ : m.val i₀ = 0 := by
      by_contra hne
      exact hmm₀ (Subtype.ext ((𝒜.existsUnique_mem_pos i₀).unique
        ⟨m.property, Nat.pos_of_ne_zero hne⟩ ⟨m₀.property, hi₀⟩))
    simp [hmi₀]
  · intro hm₀
    exact absurd (Finset.mem_univ m₀) hm₀

/-- **Proportionality of André supercharacters (Diaconis--Isaacs)**: every character
`multCharacter m` (`m ∈ 𝒜.supercharMults`) is a positive rational scalar multiple of the canonical
supercharacter `supercharacter {i | 0 < m i}`. -/
theorem exists_pos_mul_supercharacter (𝒜 : AndreSupercharacterTheory G)
    {m : Fin (Nat.card (ConjClasses G)) → ℕ} (hm : m ∈ 𝒜.supercharMults) :
    ∃ α : ℚ, 0 < α ∧ ∀ g : G,
      multCharacter m g = ((α : ℚ) : ℂ) * supercharacter {i | 0 < m i} g := by
  classical
  let _ : Fintype 𝒜.supercharMults := Fintype.ofFinite 𝒜.supercharMults
  let _ : Fintype 𝒜.superclasses := Fintype.ofFinite 𝒜.superclasses
  have hfinrank : Module.finrank ℂ (partitionFunctions 𝒜.superclasses) =
      Nat.card 𝒜.superclasses := by
    rw [LinearEquiv.finrank_eq (partitionFunctionsEquiv 𝒜.isPartition_superclasses),
      Module.finrank_pi_fintype]
    simp
  let b : Module.Basis 𝒜.supercharMults ℂ (partitionFunctions 𝒜.superclasses) :=
    basisOfLinearIndependentOfCardEqFinrank'
      (fun n : 𝒜.supercharMults ↦ ⟨multCharacter n.val,
        𝒜.constant_on_superclasses n.val n.property⟩)
      (LinearIndependent.of_comp (partitionFunctions 𝒜.superclasses).subtype
        𝒜.linearIndependent_multCharacter)
      ((Nat.card_eq_fintype_card.symm.trans 𝒜.card_supercharMults_eq_card_superclasses).trans
        hfinrank.symm)
  have hb_apply : ∀ (n : 𝒜.supercharMults) (g : G), (b n).val g = multCharacter n.val g := by
    intro n g
    have hb : ⇑b = fun k : 𝒜.supercharMults ↦
        (⟨multCharacter k.val, 𝒜.constant_on_superclasses k.val k.property⟩ :
          partitionFunctions 𝒜.superclasses) :=
      coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
    exact congrFun (congrArg Subtype.val (congrFun hb n)) g
  have huniv_mem : supercharacter (Set.univ : Set (Fin (Nat.card (ConjClasses G)))) ∈
      partitionFunctions 𝒜.superclasses := by
    intro K hK g hg h hh
    rw [supercharacter_univ g, supercharacter_univ h]
    by_cases hK1 : K = {1}
    · subst hK1
      simp [Set.mem_singleton_iff.mp hg, Set.mem_singleton_iff.mp hh]
    · have hdisj : Disjoint ({1} : Set G) K :=
        𝒜.isPartition_superclasses.pairwiseDisjoint 𝒜.singleton_one_mem_superclasses hK
          (Ne.symm hK1)
      have hg1 : g ≠ 1 := fun h1 ↦ Set.disjoint_left.mp hdisj (Set.mem_singleton 1) (h1 ▸ hg)
      have hh1 : h ≠ 1 := fun h1 ↦ Set.disjoint_left.mp hdisj (Set.mem_singleton 1) (h1 ▸ hh)
      simp [hg1, hh1]
  let c : 𝒜.supercharMults → ℂ := fun n ↦ b.repr ⟨_, huniv_mem⟩ n
  have hexp : ∀ g : G, supercharacter (Set.univ : Set (Fin (Nat.card (ConjClasses G)))) g =
      ∑ n : 𝒜.supercharMults, c n * multCharacter n.val g := by
    intro g
    have hsum : ∑ n : 𝒜.supercharMults, c n • b n = ⟨_, huniv_mem⟩ := b.sum_repr ⟨_, huniv_mem⟩
    have hg := congrFun (congrArg Subtype.val hsum) g
    simpa [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hb_apply] using hg.symm
  have hlin : ∑ i : Fin (Nat.card (ConjClasses G)),
      ((∑ n : 𝒜.supercharMults, c n * (n.val i : ℂ)) - (characterDegree ℂ i : ℂ)) •
        irreducibleCharacter ℂ i = 0 := by
    ext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    calc
      ∑ i : Fin (Nat.card (ConjClasses G)),
          (∑ n : 𝒜.supercharMults, c n * (n.val i : ℂ)) * irreducibleCharacter ℂ i g
        = ∑ n : 𝒜.supercharMults, c n * multCharacter n.val g := by
          simp_rw [multCharacter_def, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = supercharacter (Set.univ : Set (Fin (Nat.card (ConjClasses G)))) g := (hexp g).symm
      _ = ∑ i : Fin (Nat.card (ConjClasses G)),
            (characterDegree ℂ i : ℂ) * irreducibleCharacter ℂ i g := by
          rw [supercharacter_def, Set.toFinset_univ]
  have hcoeff := Fintype.linearIndependent_iff.mp
    (linearIndependent_irreducibleCharacter (k := ℂ)) _ hlin
  let m' : 𝒜.supercharMults := ⟨m, hm⟩
  have hrel : ∀ i : Fin (Nat.card (ConjClasses G)), 0 < m i →
      c m' * (m i : ℂ) = (characterDegree ℂ i : ℂ) := by
    intro i hmi
    have hi := sub_eq_zero.mp (hcoeff i)
    rw [Finset.sum_eq_single m'] at hi
    · exact hi
    · intro n _ hnm
      have hni : n.val i = 0 := by
        by_contra hne
        exact hnm (Subtype.ext ((𝒜.existsUnique_mem_pos i).unique
          ⟨n.property, Nat.pos_of_ne_zero hne⟩ ⟨hm, hmi⟩))
      simp [hni]
    · intro hnm
      exact absurd (Finset.mem_univ m') hnm
  obtain ⟨i₀, hi₀⟩ := 𝒜.nonempty_support_of_mem m hm
  let α : ℚ := (m i₀ : ℚ) / (characterDegree ℂ i₀ : ℚ)
  have hα_pos : 0 < α :=
    div_pos (Nat.cast_pos.mpr hi₀) (Nat.cast_pos.mpr (characterDegree_pos ℂ i₀))
  have hc_eq : c m' = (α : ℂ)⁻¹ := by
    have hmi₀ : (m i₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi₀.ne'
    simp only [α, Rat.cast_div, Rat.cast_natCast, inv_div]
    exact eq_div_of_mul_eq hmi₀ (hrel i₀ hi₀)
  refine ⟨α, hα_pos, fun g ↦ ?_⟩
  rw [multCharacter_def, supercharacter_def, Finset.mul_sum,
    ← Finset.sum_subset (Finset.subset_univ ({i | 0 < m i} : Set _).toFinset)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hci := hrel i (Set.mem_toFinset.mp hi)
    rw [hc_eq] at hci
    have hαc : (α : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hα_pos.ne'
    have hmi_eq : (m i : ℂ) = (α : ℂ) * (characterDegree ℂ i : ℂ) := by
      calc
        (m i : ℂ) = (α : ℂ) * ((α : ℂ)⁻¹ * (m i : ℂ)) := by field_simp [hαc]
        _ = (α : ℂ) * (characterDegree ℂ i : ℂ) := by rw [hci]
    rw [hmi_eq, mul_assoc]
  · intro i _ hni
    have hmi0 : m i = 0 := by
      have : ¬ 0 < m i := by simpa using hni
      omega
    simp [hmi0]

/-- Convert an André supercharacter theory into a Diaconis--Isaacs supercharacter theory by
taking the supports of the multiplicity vectors as supercharacter blocks. -/
noncomputable def toSupercharacterTheory (𝒜 : AndreSupercharacterTheory G) :
    SupercharacterTheory G where
  supercharBlocks := (fun m ↦ {i | 0 < m i}) '' 𝒜.supercharMults
  superclasses := 𝒜.superclasses
  isPartition_supercharBlocks := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rintro ⟨m, hm, hempty⟩
      obtain ⟨i, hi⟩ := 𝒜.nonempty_support_of_mem m hm
      have h : i ∈ (∅ : Set _) := by rwa [← hempty]
      exact h
    · obtain ⟨m, ⟨hm, hmi⟩, huniq⟩ := 𝒜.existsUnique_mem_pos i
      refine ⟨{j | 0 < m j}, ⟨⟨m, hm, rfl⟩, hmi⟩, ?_⟩
      rintro _ ⟨⟨n, hn, rfl⟩, hni⟩
      exact congrArg (fun k ↦ {j | 0 < k j}) (huniq n ⟨hn, hni⟩)
  isPartition_superclasses := 𝒜.isPartition_superclasses
  singleton_one_mem_superclasses := 𝒜.singleton_one_mem_superclasses
  card_supercharBlocks_eq_card_superclasses := by
    have hinj : Set.InjOn (fun m : Fin (Nat.card (ConjClasses G)) → ℕ ↦ {i | 0 < m i})
        𝒜.supercharMults := fun m₁ hm₁ m₂ hm₂ heq ↦ by
      dsimp only at heq
      obtain ⟨i, hi₁⟩ := 𝒜.nonempty_support_of_mem m₁ hm₁
      have hi₂ : 0 < m₂ i := by change i ∈ {j | 0 < m₂ j}; rw [← heq]; exact hi₁
      exact (𝒜.existsUnique_mem_pos i).unique ⟨hm₁, hi₁⟩ ⟨hm₂, hi₂⟩
    rw [Nat.card_image_of_injOn hinj, 𝒜.card_supercharMults_eq_card_superclasses]
  constant_on_superclasses := by
    rintro _ ⟨m, hm, rfl⟩ K hK g hg h hh
    obtain ⟨α, hα, hprop⟩ := 𝒜.exists_pos_mul_supercharacter hm
    have hconst := 𝒜.constant_on_superclasses m hm K hK g hg h hh
    rw [hprop g, hprop h] at hconst
    exact mul_left_cancel₀ (Rat.cast_ne_zero.mpr hα.ne') hconst

end AndreSupercharacterTheory

/-- Converting a Diaconis--Isaacs supercharacter theory to André's formulation and back recovers
the original supercharacter theory. -/
@[simp]
theorem SupercharacterTheory.toSupercharacterTheory_toAndre (𝒯 : SupercharacterTheory G) :
    𝒯.toAndre.toSupercharacterTheory = 𝒯 := by
  apply SupercharacterTheory.ext
  · ext Y
    simp only [AndreSupercharacterTheory.toSupercharacterTheory, SupercharacterTheory.toAndre,
      Set.mem_image]
    constructor
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      rwa [show {i | 0 < blockMult Z i} = Z from Set.ext fun _ ↦ blockMult_pos_iff]
    · exact fun hY ↦ ⟨blockMult Y, ⟨Y, hY, rfl⟩, Set.ext fun _ ↦ blockMult_pos_iff⟩
  · rfl

end AndreEquivalence

section ExtremalExamples

namespace SupercharacterTheory

/-- The **minimal (finest) supercharacter theory** of a finite group `G`: the supercharacter
blocks are singletons `{i}` of irreducible characters and the superclasses are the conjugacy
classes of `G`. -/
noncomputable def minimal (G : Type*) [Group G] [Finite G] : SupercharacterTheory G where
  supercharBlocks := Set.range fun i : Fin (Nat.card (ConjClasses G)) ↦ ({i} : Set _)
  superclasses := Set.range fun C : ConjClasses G ↦ C.carrier
  isPartition_supercharBlocks := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rintro ⟨i, hi⟩; exact (Set.singleton_nonempty i).ne_empty hi
    · refine ⟨{i}, ⟨⟨i, rfl⟩, Set.mem_singleton i⟩, ?_⟩
      rintro _ ⟨⟨j, rfl⟩, hij⟩; rw [Set.mem_singleton_iff.mp hij]
  isPartition_superclasses := by
    refine ⟨?_, fun g ↦ ?_⟩
    · rintro ⟨C, hC⟩; obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
      have hx : x ∈ (ConjClasses.mk x).carrier := by simp [ConjClasses.mem_carrier_iff_mk_eq]
      change (ConjClasses.mk x).carrier = ∅ at hC; rw [hC] at hx; exact hx
    · refine ⟨(ConjClasses.mk g).carrier,
        ⟨⟨ConjClasses.mk g, rfl⟩, by simp [ConjClasses.mem_carrier_iff_mk_eq]⟩, ?_⟩
      rintro _ ⟨⟨C, rfl⟩, hgC⟩
      exact congrArg ConjClasses.carrier (ConjClasses.mem_carrier_iff_mk_eq.mp hgC).symm
  singleton_one_mem_superclasses := ⟨ConjClasses.mk (1 : G), by ext x; simp⟩
  card_supercharBlocks_eq_card_superclasses := by
    have hinj2 : Function.Injective (fun C : ConjClasses G ↦ C.carrier) := fun C D hCD ↦ by
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C; dsimp only at hCD
      exact ConjClasses.mem_carrier_iff_mk_eq.mp
        (hCD ▸ (by simp [ConjClasses.mem_carrier_iff_mk_eq] : g ∈ (ConjClasses.mk g).carrier))
    rw [Nat.card_range_of_injective Set.singleton_injective,
      Nat.card_range_of_injective hinj2, Nat.card_fin]
  constant_on_superclasses := by
    rintro _ ⟨i, rfl⟩ _ ⟨C, rfl⟩ g hg h hh
    exact supercharacter_eq_of_isConj {i} <| by
      rw [← ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mem_carrier_iff_mk_eq.mp hg,
        ConjClasses.mem_carrier_iff_mk_eq.mp hh]

/-- The supercharacter blocks of `minimal G` are the singleton character blocks. -/
@[simp]
theorem minimal_supercharBlocks (G : Type*) [Group G] [Finite G] :
    (minimal G).supercharBlocks =
      Set.range (fun i : Fin (Nat.card (ConjClasses G)) ↦ ({i} : Set _)) := by
  rfl

/-- The superclasses of `minimal G` are the conjugacy classes of `G`. -/
@[simp]
theorem minimal_superclasses (G : Type*) [Group G] [Finite G] :
    (minimal G).superclasses = Set.range (fun C : ConjClasses G ↦ C.carrier) := by
  rfl

/-- The number of superclasses of the minimal supercharacter theory equals the number of
conjugacy classes of `G`. -/
theorem card_superclasses_minimal (G : Type*) [Group G] [Finite G] :
    Nat.card (minimal G).superclasses = Nat.card (ConjClasses G) := by
  have hinj : Function.Injective (fun C : ConjClasses G ↦ C.carrier) := fun C D hCD ↦ by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C; dsimp only at hCD
    exact ConjClasses.mem_carrier_iff_mk_eq.mp
      (hCD ▸ (by simp [ConjClasses.mem_carrier_iff_mk_eq] : g ∈ (ConjClasses.mk g).carrier))
  rw [minimal_superclasses]
  exact Nat.card_range_of_injective hinj

/-- The **maximal (coarsest) supercharacter theory** of a nontrivial finite group `G`:
the two superclasses are `{1}` and `G \ {1}`, and the two supercharacter blocks are `{1_G}` and
`Irr(G) \ {1_G}`. -/
noncomputable def maximal (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    SupercharacterTheory G :=
  let i₀ : Fin (Nat.card (ConjClasses G)) := (exists_irreducibleCharacter_eq_one ℂ G).choose
  have hi₀ : irreducibleCharacter ℂ i₀ = fun _ : G ↦ (1 : ℂ) :=
    (exists_irreducibleCharacter_eq_one ℂ G).choose_spec
  have h1c : ({1} : Set G)ᶜ.Nonempty := let ⟨g, hg⟩ := exists_ne (1 : G); ⟨g, hg⟩
  have hcard_conj : 2 ≤ Nat.card (ConjClasses G) := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hne : ConjClasses.mk g ≠ ConjClasses.mk (1 : G) := fun h ↦
      hg (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm))
    have : Nontrivial (ConjClasses G) := ⟨⟨ConjClasses.mk g, ConjClasses.mk 1, hne⟩⟩
    exact Finite.one_lt_card
  have hi₀c : ({i₀} : Set (Fin (Nat.card (ConjClasses G))))ᶜ.Nonempty := by
    have : Nontrivial (Fin (Nat.card (ConjClasses G))) := Fin.nontrivial_iff_two_le.mpr hcard_conj
    obtain ⟨i, hi⟩ := exists_ne i₀; exact ⟨i, hi⟩
  { supercharBlocks := {{i₀}, ({i₀} : Set _)ᶜ}
    superclasses := {{1}, ({1} : Set G)ᶜ}
    isPartition_supercharBlocks := isPartition_pair_compl (Set.singleton_nonempty i₀) hi₀c
    isPartition_superclasses := isPartition_pair_compl (Set.singleton_nonempty 1) h1c
    singleton_one_mem_superclasses := Set.mem_insert _ _
    card_supercharBlocks_eq_card_superclasses := by
      classical
      have hne1 : ({i₀} : Set (Fin (Nat.card (ConjClasses G)))) ≠ ({i₀} : Set _)ᶜ := fun h ↦
        (h ▸ Set.mem_singleton i₀ : i₀ ∈ ({i₀} : Set _)ᶜ) rfl
      have hne2 : ({1} : Set G) ≠ ({1} : Set G)ᶜ := fun h ↦
        (h ▸ Set.mem_singleton (1 : G) : (1 : G) ∈ ({1} : Set G)ᶜ) rfl
      have h1 : Nat.card (({({i₀} : Set (Fin (Nat.card (ConjClasses G)))), ({i₀} : Set _)ᶜ} :
          Set (Set _))) = 2 := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; simp [Finset.card_pair hne1]
      have h2 : Nat.card (({({1} : Set G), ({1} : Set G)ᶜ} : Set (Set G))) = 2 := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; simp [Finset.card_pair hne2]
      exact h1.trans h2.symm
    constant_on_superclasses := by
      classical
      have hdeg0 : characterDegree ℂ i₀ = 1 :=
        Nat.cast_injective (R := ℂ) (by rw [← irreducibleCharacter_one ℂ i₀, hi₀]; simp)
      have hsig0 : ∀ g : G, supercharacter ({i₀} : Set _) g = 1 := fun g ↦ by
        rw [supercharacter_singleton, hdeg0, hi₀]; simp
      intro X hX K hK g hg h hh
      rcases hX with rfl | rfl
      · rw [hsig0 g, hsig0 h]
      · rcases hK with rfl | rfl
        · rw [Set.mem_singleton_iff.mp hg, Set.mem_singleton_iff.mp hh]
        · have hcompl : ∀ x : G, x ≠ 1 → supercharacter ({i₀} : Set _)ᶜ x = -1 := fun x hx ↦ by
            have hadd := supercharacter_add_compl ({i₀} : Set _) x
            rw [hsig0 x, supercharacter_univ x, ite_eq_right hx] at hadd
            exact eq_neg_of_add_eq_zero_right hadd
          rw [hcompl g hg, hcompl h hh] }

/-- The superclasses of `maximal G` are `{1}` and `{1}ᶜ`. -/
@[simp]
theorem maximal_superclasses (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    (maximal G).superclasses = {{1}, ({1} : Set G)ᶜ} := by
  rfl

/-- The supercharacter blocks of `maximal G` are `{i₀}` and `{i₀}ᶜ` for the trivial character
index `i₀`. -/
theorem maximal_supercharBlocks (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ i₀ : Fin (Nat.card (ConjClasses G)),
      irreducibleCharacter ℂ i₀ = (fun _ : G ↦ (1 : ℂ)) ∧
        (maximal G).supercharBlocks = {{i₀}, ({i₀} : Set _)ᶜ} :=
  ⟨(exists_irreducibleCharacter_eq_one ℂ G).choose,
    (exists_irreducibleCharacter_eq_one ℂ G).choose_spec, rfl⟩

/-- The maximal supercharacter theory of a nontrivial finite group has exactly `2` superclasses. -/
theorem card_superclasses_maximal (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    Nat.card (maximal G).superclasses = 2 := by
  classical
  have hne : ({1} : Set G) ≠ ({1} : Set G)ᶜ := fun h ↦
    (h ▸ Set.mem_singleton (1 : G) : (1 : G) ∈ ({1} : Set G)ᶜ) rfl
  rw [maximal_superclasses, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  simp [Finset.card_pair hne]

/-- Non-vacuity and strict separation witness: on the cyclic group of order `3`, the minimal
supercharacter theory (`3` superclasses) is strictly distinct from the maximal supercharacter
theory (`2` superclasses). -/
theorem minimal_ne_maximal_zmodThree :
    minimal (Multiplicative (ZMod 3)) ≠ maximal (Multiplicative (ZMod 3)) := by
  intro heq
  have hcard : Nat.card (minimal (Multiplicative (ZMod 3))).superclasses =
      Nat.card (maximal (Multiplicative (ZMod 3))).superclasses :=
    congrArg (fun 𝒯 ↦ Nat.card 𝒯.superclasses) heq
  rw [card_superclasses_minimal, card_superclasses_maximal] at hcard
  have hbij : Function.Bijective (ConjClasses.mk : Multiplicative (ZMod 3) → _) :=
    ⟨fun a b hab ↦ isConj_iff_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hab),
      ConjClasses.mk_surjective⟩
  have hconj : Nat.card (ConjClasses (Multiplicative (ZMod 3))) = 3 := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
    exact Nat.card_eq_fintype_card.trans (ZMod.card 3)
  omega

end SupercharacterTheory

end ExtremalExamples

end PaperLib.RepresentationTheory.Rep.Supercharacter
