module

public import PaperLib.Combinatorics.Configuration.BlockDesign
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import PaperLib.Combinatorics.Configuration.LeviGraph
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.LinearCombination

/-!
# Combinatorial Affine Planes, Parallelism, and Projective Completion

Combinatorial parallelism, Playfair's axiom, parallel classes (directions), equinumerosity of
lines, finite affine order and tactical/Steiner parameters, residual affine planes via projective
deletion, projective completion, and coordinate affine planes `(K × K, AffinePlaneLine K)` over
fields.

## Main declarations

- `Configuration.Parallel`, `Configuration.AffinePlane`: parallelism, affine planes,
  `Configuration.AffinePlane.of_nonempty`, `Configuration.AffinePlane.of_playfair`,
  `Configuration.AffinePlane.exists_pair_mem_line`, and
  `Configuration.AffinePlane.lineSet_injective`.
- `Configuration.Direction`, `Configuration.directionOf`, `Configuration.parallelThrough`,
  `Configuration.linesThroughEquivDirection`, `Configuration.AffinePlane.interPoint`,
  `Configuration.parallelProjEquiv`, `Configuration.AffinePlane.pointsOnEquiv`,
  `Configuration.AffinePlane.parallelClassEquivPointsOn`,
  `Configuration.AffinePlane.pointEquivProd`, `Configuration.AffinePlane.order`,
  `Configuration.AffinePlane.card_parallelClass_eq`,
  `Configuration.AffinePlane.order_eq_pointCount`,
  `Configuration.AffinePlane.instIsSteinerTwoDesign`: directions, transversal and grid
  coordinatization bijections, equinumerosity of lines, finiteness propagation, and finite affine
  order (`n ^ 2` points, `n * (n + 1)` lines, Steiner `2`-design `S(2, n, n ^ 2)`).
- `Configuration.ResidualPoint`, `Configuration.ResidualLine`, `Configuration.CompletionPoint`,
  `Configuration.CompletionLine`, `Configuration.AffinePlaneLine`,
  `Configuration.residualCoordPlaneIso`, `ProjectivePlane.exists_three_lines_mem`,
  `card_points_coord_zmodTwo`: projective deletion, completion, and `K × K` over fields.

## References

* Edyta Bartnicka, Metod Saniga, *Affine and Projective Planes Linked with Projective Lines over
  Certain Rings of Lower Triangular Matrices*, arXiv:1903.04287 (2019) (source licensed under
  CC0 1.0).
-/

@[expose] public section

namespace Configuration

open scoped LinearAlgebra.Projectivization

section Defs

/-- Two lines `l₁, l₂ : L` are *parallel* if `l₁ = l₂` or no point lies on both. -/
def Parallel (P : Type*) {L : Type*} [Membership P L] (l₁ l₂ : L) : Prop :=
  l₁ = l₂ ∨ ∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ l₂)

/-- Definitional unfolding of `Configuration.Parallel`. -/
lemma parallel_def (P : Type*) {L : Type*} [Membership P L] (l₁ l₂ : L) :
    Parallel P l₁ l₂ = (l₁ = l₂ ∨ ∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ l₂)) := rfl

/-- Explicit characterization of `Configuration.Parallel`. -/
@[simp, grind =] lemma parallel_iff {P L : Type*} [Membership P L] {l₁ l₂ : L} :
    Parallel P l₁ l₂ ↔ l₁ = l₂ ∨ ∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ l₂) := Iff.rfl

/-- Every line is parallel to itself. -/
@[refl] lemma Parallel.refl {P L : Type*} [Membership P L] (l : L) : Parallel P l l :=
  Or.inl rfl

/-- Parallelism of lines is symmetric. -/
lemma Parallel.symm {P L : Type*} [Membership P L] {l₁ l₂ : L} (h : Parallel P l₁ l₂) :
    Parallel P l₂ l₁ := h.imp Eq.symm fun hd p ⟨hp₂, hp₁⟩ ↦ hd p ⟨hp₁, hp₂⟩

/-- Symmetry equivalence for `Configuration.Parallel`. -/
lemma parallel_comm {P L : Type*} [Membership P L] {l₁ l₂ : L} :
    Parallel P l₁ l₂ ↔ Parallel P l₂ l₁ := ⟨Parallel.symm, Parallel.symm⟩

/-- Two parallel lines sharing a common point are equal. -/
lemma Parallel.eq_of_mem {P L : Type*} [Membership P L] {l₁ l₂ : L} (h : Parallel P l₁ l₂)
    {p : P} (hp₁ : p ∈ l₁) (hp₂ : p ∈ l₂) : l₁ = l₂ :=
  h.resolve_right fun hd ↦ hd p ⟨hp₁, hp₂⟩

/-- Incidence isomorphisms preserve and reflect parallelism. -/
@[grind =] lemma Iso.parallel_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁]
    [Membership P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) {l₁ l₂ : L₁} :
    Parallel P₂ (e.lineEquiv l₁) (e.lineEquiv l₂) ↔ Parallel P₁ l₁ l₂ := by
  simp only [Configuration.parallel_iff, e.lineEquiv.injective.eq_iff]
  refine or_congr_right ⟨fun h p ⟨hp₁, hp₂⟩ ↦ ?_, fun h p ⟨hp₁, hp₂⟩ ↦ ?_⟩
  · exact h (e.pointEquiv p) ⟨e.mem_iff.mpr hp₁, e.mem_iff.mpr hp₂⟩
  · exact h (e.pointEquiv.symm p) ⟨e.mem_lineEquiv_iff.mp hp₁, e.mem_lineEquiv_iff.mp hp₂⟩

/-- A combinatorial *affine plane* is a nondegenerate configuration `(P, L)` with unique joining
lines, Playfair's axiom, and three pairwise distinct non-collinear points. -/
class AffinePlane (P L : Type*) [Membership P L] : Prop extends Nondegenerate P L where
  /-- Every two distinct points lie on a unique common line. -/
  existsUnique_line : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l
  /-- Playfair's axiom: through every point `p` there is a unique line parallel to `l`. -/
  existsUnique_parallel : ∀ (p : P) (l : L), ∃! m : L, p ∈ m ∧ Parallel P l m
  /-- Existence of three pairwise distinct non-collinear points. -/
  exists_noncollinear : ∃ p₁ p₂ p₃ : P,
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ ¬ ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l

/-- Explicit characterization of `Configuration.AffinePlane`. -/
@[simp, grind =] lemma affinePlane_iff {P L : Type*} [Membership P L] :
    AffinePlane P L ↔ Nondegenerate P L ∧
      (∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l) ∧
      (∀ (p : P) (l : L), ∃! m : L, p ∈ m ∧ Parallel P l m) ∧
      (∃ p₁ p₂ p₃ : P, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        ¬ ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l) :=
  ⟨fun h ↦ ⟨h.toNondegenerate, h.existsUnique_line, h.existsUnique_parallel,
     h.exists_noncollinear⟩,
   fun ⟨hnd, hl, hp, hnc⟩ ↦ { toNondegenerate := hnd, existsUnique_line := hl,
                              existsUnique_parallel := hp, exists_noncollinear := hnc }⟩

/-- Extract `Configuration.HasLines` from `Configuration.AffinePlane` via classical choice. -/
@[instance_reducible]
noncomputable def AffinePlane.toHasLines {P L : Type*} [Membership P L] [AffinePlane P L] :
    HasLines P L :=
  { toNondegenerate := inferInstance
    mkLine := fun hne ↦ (AffinePlane.existsUnique_line hne).choose
    mkLine_ax := fun hne ↦ (AffinePlane.existsUnique_line hne).choose_spec.1 }

/-- Transport `Configuration.AffinePlane` forward along an incidence isomorphism. -/
lemma Iso.affinePlane {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) [AffinePlane P₁ L₁] : AffinePlane P₂ L₂ := by
  refine { toNondegenerate := e.nondegenerate, existsUnique_line := fun hne ↦ ?_,
           existsUnique_parallel := fun p l ↦ ?_, exists_noncollinear := ?_ }
  · obtain ⟨l, hl, huniq⟩ :=
      AffinePlane.existsUnique_line (L := L₁) (e.pointEquiv.symm.injective.ne hne)
    refine ⟨e.lineEquiv l, ⟨e.mem_lineEquiv_iff.mpr hl.1, e.mem_lineEquiv_iff.mpr hl.2⟩,
      fun m hm ↦ e.lineEquiv.symm.injective ?_⟩
    simpa using huniq (e.lineEquiv.symm m) ⟨e.symm.mem_iff.mpr hm.1, e.symm.mem_iff.mpr hm.2⟩
  · obtain ⟨m, ⟨hpm, hpar⟩, huniq⟩ :=
      AffinePlane.existsUnique_parallel (e.pointEquiv.symm p) (e.lineEquiv.symm l)
    refine ⟨e.lineEquiv m, ⟨e.mem_lineEquiv_iff.mpr hpm,
      by simpa using (e.parallel_iff (l₁ := e.lineEquiv.symm l) (l₂ := m)).mpr hpar⟩,
      fun m' ⟨hpm', hpar'⟩ ↦ e.lineEquiv.symm.injective ?_⟩
    simpa using huniq (e.lineEquiv.symm m')
      ⟨e.symm.mem_iff.mpr hpm', e.symm.parallel_iff.mpr hpar'⟩
  · obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hnc⟩ :=
      AffinePlane.exists_noncollinear (P := P₁) (L := L₁)
    exact ⟨e.pointEquiv p₁, e.pointEquiv p₂, e.pointEquiv p₃,
      e.pointEquiv.injective.ne h₁₂, e.pointEquiv.injective.ne h₁₃,
      e.pointEquiv.injective.ne h₂₃, fun ⟨l, h₁, h₂, h₃⟩ ↦ hnc
        ⟨e.lineEquiv.symm l, e.pointEquiv_mem_iff.mp h₁, e.pointEquiv_mem_iff.mp h₂,
          e.pointEquiv_mem_iff.mp h₃⟩⟩

/-- Being an affine plane is invariant under incidence isomorphism. -/
lemma Iso.affinePlane_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁]
    [Membership P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    AffinePlane P₁ L₁ ↔ AffinePlane P₂ L₂ := ⟨fun _ ↦ e.affinePlane, fun _ ↦ e.symm.affinePlane⟩

/-- When `P` is nonempty, nondegeneracy, point-pair joining, and Playfair's axiom yield an
`AffinePlane`. -/
theorem AffinePlane.of_nonempty {P L : Type*} [Membership P L] [Nonempty P] [Nondegenerate P L]
    (hjoin : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l)
    (hpar : ∀ (p : P) (l : L), ∃! m : L, p ∈ m ∧ Parallel P l m) : AffinePlane P L := by
  have hunique : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l := by
    intro _ _ hne; obtain ⟨l, hl⟩ := hjoin hne
    exact ⟨l, hl, fun _ hl' ↦ PartialLinear.eq_of_ne_point hne hl'.1 hl'.2 hl.1 hl.2⟩
  obtain ⟨p₁⟩ := ‹Nonempty P›
  obtain ⟨l₀, _⟩ := Nondegenerate.exists_line (L := L) p₁
  obtain ⟨m₁, ⟨hp₁m₁, -⟩, -⟩ := hpar p₁ l₀
  obtain ⟨p₂, hp₂m₁⟩ := Nondegenerate.exists_point (P := P) m₁
  have h₁₂ : p₁ ≠ p₂ := fun h ↦ hp₂m₁ (h ▸ hp₁m₁)
  obtain ⟨m₂, hp₁m₂, hp₂m₂⟩ := hjoin h₁₂
  obtain ⟨p₃, hp₃m₂⟩ := Nondegenerate.exists_point (P := P) m₂
  refine { toNondegenerate := inferInstance, existsUnique_line := hunique,
           existsUnique_parallel := hpar, exists_noncollinear := ?_ }
  refine ⟨p₁, p₂, p₃, h₁₂, fun h ↦ hp₃m₂ (h ▸ hp₁m₂), ?_⟩
  exact ⟨fun h ↦ hp₃m₂ (h ▸ hp₂m₂), fun ⟨l, h₁, h₂, h₃⟩ ↦
    hp₃m₂ (PartialLinear.eq_of_ne_point h₁₂ h₁ h₂ hp₁m₂ hp₂m₂ ▸ h₃)⟩

/-- Playfair's classical axioms—unique joining lines, unique disjoint parallels through points off a
line, and three pairwise distinct non-collinear points—determine a combinatorial `AffinePlane`. -/
theorem AffinePlane.of_playfair {P L : Type*} [Membership P L]
    (hjoin : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l)
    (hpar : ∀ (l : L) (p : P), p ∉ l → ∃! m : L, p ∈ m ∧ ∀ q : P, ¬ (q ∈ m ∧ q ∈ l))
    (hnc : ∃ p₁ p₂ p₃ : P,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ ¬ ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l) :
    AffinePlane P L := by
  refine
    { exists_point := fun l ↦ ?_
      exists_line := fun p ↦ ?_
      eq_or_eq := fun {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ ↦ ?_
      existsUnique_line := hjoin
      existsUnique_parallel := fun p l ↦ ?_
      exists_noncollinear := hnc }
  · obtain ⟨p₁, p₂, p₃, _, _, _, hnc'⟩ := hnc
    by_cases h₁ : p₁ ∈ l
    · by_cases h₂ : p₂ ∈ l
      · by_cases h₃ : p₃ ∈ l
        · exact False.elim (hnc' ⟨l, h₁, h₂, h₃⟩)
        · exact ⟨p₃, h₃⟩
      · exact ⟨p₂, h₂⟩
    · exact ⟨p₁, h₁⟩
  · obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hnc'⟩ := hnc
    obtain ⟨l₁₂, ⟨hp₁_12, hp₂_12⟩, -⟩ := hjoin h₁₂
    obtain ⟨l₁₃, ⟨hp₁_13, hp₃_13⟩, -⟩ := hjoin h₁₃
    obtain ⟨l₂₃, ⟨hp₂_23, hp₃_23⟩, -⟩ := hjoin h₂₃
    by_cases h₁ : p ∈ l₁₂
    · by_cases h₂ : p ∈ l₁₃
      · by_cases h₃ : p ∈ l₂₃
        · by_cases hp₁ : p = p₁
          · exact False.elim (hnc' ⟨l₂₃, hp₁ ▸ h₃, hp₂_23, hp₃_23⟩)
          · have heq : l₁₂ = l₁₃ := (hjoin hp₁).unique ⟨h₁, hp₁_12⟩ ⟨h₂, hp₁_13⟩
            exact False.elim (hnc' ⟨l₁₂, hp₁_12, hp₂_12, heq ▸ hp₃_13⟩)
        · exact ⟨l₂₃, h₃⟩
      · exact ⟨l₁₃, h₂⟩
    · exact ⟨l₁₂, h₁⟩
  · rcases eq_or_ne p₁ p₂ with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ((hjoin hne).unique ⟨h₁₁, h₂₁⟩ ⟨h₁₂, h₂₂⟩)
  · by_cases hp : p ∈ l
    · exact ⟨l, ⟨hp, Parallel.refl l⟩, fun m ⟨hpm, hplm⟩ ↦ (hplm.eq_of_mem hp hpm).symm⟩
    · obtain ⟨m, ⟨hpm, hdisj⟩, huniq⟩ := hpar l p hp
      refine ⟨m, ⟨hpm, Or.inr fun q ⟨hql, hqm⟩ ↦ hdisj q ⟨hqm, hql⟩⟩, fun m' ⟨hpm', hplm'⟩ ↦ ?_⟩
      rcases hplm' with rfl | hdisj'
      · exact False.elim (hp hpm')
      · exact huniq m' ⟨hpm', fun q ⟨hqm', hql⟩ ↦ hdisj' q ⟨hql, hqm'⟩⟩

/-- Every point carrier of an affine plane is nontrivial (`|P| ≥ 2`). -/
theorem AffinePlane.nontrivial_points (P L : Type*) [Membership P L] [AffinePlane P L] :
    Nontrivial P := by
  obtain ⟨p₁, p₂, _, h, -⟩ := AffinePlane.exists_noncollinear (P := P) (L := L); exact ⟨⟨p₁, p₂, h⟩⟩

/-- Every line carrier of an affine plane is nontrivial (`|L| ≥ 2`). -/
theorem AffinePlane.nontrivial_lines (P L : Type*) [Membership P L] [AffinePlane P L] :
    Nontrivial L := by
  obtain ⟨p₁, p₂, _, h₁₂, -⟩ := AffinePlane.exists_noncollinear (P := P) (L := L)
  obtain ⟨l₁, ⟨hp₁l₁, -⟩, -⟩ := AffinePlane.existsUnique_line (P := P) (L := L) h₁₂
  obtain ⟨l₂, hp₁l₂⟩ := Nondegenerate.exists_line (P := P) (L := L) p₁
  exact ⟨⟨l₁, l₂, fun e ↦ hp₁l₂ (e ▸ hp₁l₁)⟩⟩

end Defs

section DirectionsAndOrder

variable {P L : Type*} [Membership P L] [AffinePlane P L]
/-- Transitivity of parallelism in an affine plane, deduced from Playfair's axiom. -/
theorem Parallel.trans {l₁ l₂ l₃ : L} (h₁₂ : Parallel P l₁ l₂)
    (h₂₃ : Parallel P l₂ l₃) : Parallel P l₁ l₃ := by
  by_cases h₁₃ : l₁ = l₃; · exact h₁₃ ▸ Parallel.refl l₁
  refine Or.inr fun p ⟨hp₁, hp₃⟩ ↦ h₁₃ ?_
  obtain ⟨_, -, hm_uniq⟩ := AffinePlane.existsUnique_parallel p l₂
  exact (hm_uniq l₁ ⟨hp₁, h₁₂.symm⟩).trans (hm_uniq l₃ ⟨hp₃, h₂₃⟩).symm

variable (P L) in
/-- Parallelism is an equivalence relation on the lines of an affine plane. -/
theorem equivalence_parallel : Equivalence (Parallel P (L := L)) :=
  ⟨Parallel.refl, Parallel.symm, Parallel.trans⟩

variable (P L) in
/-- Setoid of parallel lines on an affine plane `(P, L)`. -/
@[instance_reducible]
def parallelSetoid : Setoid L := ⟨Parallel P, equivalence_parallel P L⟩

variable (P L) in
/-- Definitional unfolding of `Configuration.parallelSetoid`. -/
lemma parallelSetoid_def : parallelSetoid P L = ⟨Parallel P, equivalence_parallel P L⟩ := rfl

variable (P L) in
/-- The quotient type `L / ∥` of *directions* (parallel classes) of an affine plane `(P, L)`. -/
def Direction : Type _ := Quotient (parallelSetoid P L)

variable (P L) in
/-- Definitional unfolding of `Configuration.Direction`. -/
lemma direction_def : Direction P L = Quotient (parallelSetoid P L) := rfl

variable (P) in
/-- The parallel class (direction) `[l]` of a line `l : L` in an affine plane. -/
def directionOf (l : L) : Direction P L := Quotient.mk (parallelSetoid P L) l

variable (P) in
/-- Definitional unfolding of `Configuration.directionOf`. -/
lemma directionOf_def (l : L) : directionOf P l = Quotient.mk (parallelSetoid P L) l := rfl

/-- Two lines have the same direction if and only if they are parallel. -/
@[simp, grind =] lemma directionOf_eq_iff {l₁ l₂ : L} :
    directionOf P l₁ = directionOf P l₂ ↔ Parallel P l₁ l₂ := Quotient.eq

/-- Every direction is the parallel class of some line. -/
lemma directionOf_surjective : Function.Surjective (directionOf P (L := L)) :=
  Quotient.mk_surjective

/-- Through any point `p` and direction `d`, there is a unique line in `d` containing `p`. -/
theorem AffinePlane.existsUnique_line_of_direction (p : P) (d : Direction P L) :
    ∃! m : L, p ∈ m ∧ directionOf P m = d := by
  obtain ⟨l₀, rfl⟩ := directionOf_surjective (P := P) d
  obtain ⟨m, ⟨hpm, hpar⟩, huniq⟩ := AffinePlane.existsUnique_parallel p l₀
  exact ⟨m, ⟨hpm, directionOf_eq_iff.mpr hpar.symm⟩,
    fun m' ⟨hpm', hd⟩ ↦ huniq m' ⟨hpm', (directionOf_eq_iff.mp hd).symm⟩⟩

/-- Unique line through point `p : P` belonging to direction `d : Direction P L`. -/
noncomputable def parallelThrough (p : P) (d : Direction P L) : L :=
  (AffinePlane.existsUnique_line_of_direction p d).choose

/-- Definitional unfolding of `Configuration.parallelThrough`. -/
lemma parallelThrough_def (p : P) (d : Direction P L) :
    parallelThrough p d = (AffinePlane.existsUnique_line_of_direction p d).choose := rfl

/-- The point `p` lies on `Configuration.parallelThrough p d`. -/
@[simp] lemma mem_parallelThrough (p : P) (d : Direction P L) : p ∈ parallelThrough p d :=
  (AffinePlane.existsUnique_line_of_direction p d).choose_spec.1.1

/-- The direction of `Configuration.parallelThrough p d` is `d`. -/
@[simp, grind =] lemma directionOf_parallelThrough (p : P) (d : Direction P L) :
    directionOf P (parallelThrough p d) = d :=
  (AffinePlane.existsUnique_line_of_direction p d).choose_spec.1.2

/-- Characterization of equality with `Configuration.parallelThrough p d`. -/
lemma eq_parallelThrough_iff {p : P} {d : Direction P L} {m : L} :
    m = parallelThrough p d ↔ p ∈ m ∧ directionOf P m = d :=
  ⟨by rintro rfl; exact ⟨mem_parallelThrough p d, directionOf_parallelThrough p d⟩,
   fun h ↦ (AffinePlane.existsUnique_line_of_direction p d).choose_spec.2 m h⟩

/-- Bijection between the pencil of lines through `p` and `Direction P L`. -/
noncomputable def linesThroughEquivDirection (p : P) : {l : L // p ∈ l} ≃ Direction P L :=
  ⟨fun l ↦ directionOf P l.val, fun d ↦ ⟨parallelThrough p d, mem_parallelThrough p d⟩,
   fun l ↦ Subtype.ext (eq_parallelThrough_iff.mpr ⟨l.property, rfl⟩).symm,
   fun d ↦ directionOf_parallelThrough p d⟩

/-- Applying `Configuration.linesThroughEquivDirection` returns the direction of the line. -/
@[simp, grind =] lemma linesThroughEquivDirection_apply (p : P) (l : {l : L // p ∈ l}) :
    linesThroughEquivDirection p l = directionOf P l.val := rfl

/-- Underlying line of `(Configuration.linesThroughEquivDirection p).symm d` is
`parallelThrough p d`. -/
@[simp, grind =] lemma coe_linesThroughEquivDirection_symm (p : P) (d : Direction P L) :
    ((linesThroughEquivDirection p).symm d : L) = parallelThrough p d := rfl

namespace AffinePlane
/-- Every affine plane has at least three pairwise distinct directions. -/
theorem exists_three_directions :
    ∃ d₁ d₂ d₃ : Direction P L, d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ := by
  obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hnc⟩ := AffinePlane.exists_noncollinear (P := P) (L := L)
  obtain ⟨l₁₂, ⟨hp₁_12, hp₂_12⟩, -⟩ := AffinePlane.existsUnique_line (L := L) h₁₂
  obtain ⟨l₁₃, ⟨hp₁_13, hp₃_13⟩, -⟩ := AffinePlane.existsUnique_line (L := L) h₁₃
  obtain ⟨l₂₃, ⟨hp₂_23, hp₃_23⟩, -⟩ := AffinePlane.existsUnique_line (L := L) h₂₃
  obtain ⟨m₁, ⟨hp₁_m₁, hpar_m₁⟩, -⟩ := AffinePlane.existsUnique_parallel p₁ l₂₃
  have hdisj : ∀ q : P, ¬ (q ∈ l₂₃ ∧ q ∈ m₁) :=
    hpar_m₁.resolve_left fun e ↦ hnc ⟨l₂₃, e ▸ hp₁_m₁, hp₂_23, hp₃_23⟩
  have hne₁ : l₁₂ ≠ l₁₃ := fun h ↦ hnc ⟨l₁₂, hp₁_12, hp₂_12, h ▸ hp₃_13⟩
  have hne₂ : l₁₂ ≠ m₁ := fun h ↦ hdisj p₂ ⟨hp₂_23, h ▸ hp₂_12⟩
  have hne₃ : l₁₃ ≠ m₁ := fun h ↦ hdisj p₃ ⟨hp₃_23, h ▸ hp₃_13⟩
  let e := linesThroughEquivDirection (L := L) p₁
  exact ⟨e ⟨l₁₂, hp₁_12⟩, e ⟨l₁₃, hp₁_13⟩, e ⟨m₁, hp₁_m₁⟩,
    e.injective.ne (Subtype.coe_ne_coe.mp hne₁), e.injective.ne (Subtype.coe_ne_coe.mp hne₂),
    e.injective.ne (Subtype.coe_ne_coe.mp hne₃)⟩

/-- Every affine plane contains two non-parallel lines. -/
theorem exists_two_nonparallel_lines : ∃ l₁ l₂ : L, ¬ Parallel P l₁ l₂ := by
  obtain ⟨d₁, d₂, _, h₁₂, -⟩ := exists_three_directions (P := P) (L := L)
  obtain ⟨l₁, rfl⟩ := directionOf_surjective (P := P) d₁
  obtain ⟨l₂, rfl⟩ := directionOf_surjective (P := P) d₂
  exact ⟨l₁, l₂, mt directionOf_eq_iff.mpr h₁₂⟩

/-- `Direction P L` is always nontrivial (`|Direction P L| ≥ 2`). -/
instance instNontrivialDirection : Nontrivial (Direction P L) := by
  obtain ⟨_, _, _, h, -⟩ := exists_three_directions (P := P) (L := L); exact ⟨⟨_, _, h⟩⟩

/-- Extended cardinality bound `3 ≤ ENat.card (Direction P L)` on the direction set. -/
theorem three_le_enatCard_direction : 3 ≤ ENat.card (Direction P L) := by
  obtain ⟨d₁, d₂, d₃, h₁₂, h₁₃, h₂₃⟩ := exists_three_directions (P := P) (L := L)
  have hf : Function.Injective (![d₁, d₂, d₃] : Fin 3 → Direction P L) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [h₁₂, h₁₂.symm, h₁₃, h₁₃.symm, h₂₃, h₂₃.symm] at hij ⊢
  exact (by simp : (3 : ℕ∞) = ENat.card (Fin 3)).trans_le (ENat.card_le_card_of_injective hf)

/-- In any affine plane, `ENat.card {l : L // p ∈ l} = ENat.card (Direction P L)`. -/
theorem enatCard_linesThrough_eq_card_direction (p : P) :
    ENat.card {l : L // p ∈ l} = ENat.card (Direction P L) :=
  ENat.card_congr (linesThroughEquivDirection p)

/-- In any affine plane, `lineCount L p = Nat.card (Direction P L)` (matching `ENat.card` above on
infinite direction sets and giving the exact finite degree under `[Finite (Direction P L)]`). -/
theorem lineCount_eq_card_direction (p : P) :
    lineCount L p = Nat.card (Direction P L) := Nat.card_congr (linesThroughEquivDirection p)

/-- Every affine plane with finite direction set is point-regular of degree
`Nat.card (Direction P L)`. -/
instance instIsPointRegularDirection [Finite (Direction P L)] :
    IsPointRegular P L (Nat.card (Direction P L)) where
  finite_linesThrough p := Finite.of_equiv _ (linesThroughEquivDirection p).symm
  lineCount_eq := lineCount_eq_card_direction

/-- Two non-parallel lines in an affine plane intersect in a unique point. -/
theorem existsUnique_inter_of_not_parallel {l₁ l₂ : L}
    (h : ¬ Parallel P l₁ l₂) : ∃! p : P, p ∈ l₁ ∧ p ∈ l₂ := by
  rw [parallel_iff] at h; push Not at h; rcases h with ⟨hne, p, hp⟩
  exact ⟨p, hp, fun q hq ↦ PartialLinear.eq_of_ne_line hne hq.1 hp.1 hq.2 hp.2⟩

/-- Unique intersection point of two non-parallel lines `l₁, l₂ : L` in an affine plane. -/
noncomputable def interPoint {l₁ l₂ : L} (h : ¬ Parallel P l₁ l₂) : P :=
  (existsUnique_inter_of_not_parallel h).choose

/-- Definitional unfolding of `Configuration.AffinePlane.interPoint`. -/
lemma interPoint_def {l₁ l₂ : L} (h : ¬ Parallel P l₁ l₂) :
    interPoint h = (existsUnique_inter_of_not_parallel h).choose := rfl

/-- The intersection point of two non-parallel lines lies on the first line. -/
@[simp] lemma interPoint_mem_left {l₁ l₂ : L} (h : ¬ Parallel P l₁ l₂) :
    interPoint h ∈ l₁ :=
  (existsUnique_inter_of_not_parallel h).choose_spec.1.1

/-- The intersection point of two non-parallel lines lies on the second line. -/
@[simp] lemma interPoint_mem_right {l₁ l₂ : L} (h : ¬ Parallel P l₁ l₂) :
    interPoint h ∈ l₂ :=
  (existsUnique_inter_of_not_parallel h).choose_spec.1.2

/-- Characterization of equality with `Configuration.AffinePlane.interPoint`. -/
lemma eq_interPoint_iff {l₁ l₂ : L} (h : ¬ Parallel P l₁ l₂) {p : P} :
    p = interPoint h ↔ p ∈ l₁ ∧ p ∈ l₂ :=
  ⟨by rintro rfl; exact ⟨interPoint_mem_left h, interPoint_mem_right h⟩,
   fun hp ↦ (existsUnique_inter_of_not_parallel h).choose_spec.2 p hp⟩
end AffinePlane

/-- For `d ≠ directionOf P l`, `parallelThrough p d` is never parallel to `l`. -/
lemma not_parallel_parallelThrough {l : L} {d : Direction P L} (hd : d ≠ directionOf P l)
    (p : P) : ¬ Parallel P (parallelThrough p d) l :=
  mt (fun h ↦ (directionOf_parallelThrough p d).symm.trans (directionOf_eq_iff.mpr h)) hd

/-- Lines through any two points in distinct directions are never parallel. -/
lemma not_parallel_parallelThrough_parallelThrough {d₁ d₂ : Direction P L} (hd : d₁ ≠ d₂)
    (p q : P) : ¬ Parallel P (parallelThrough p d₁) (parallelThrough q d₂) :=
  fun h ↦ hd <| by simpa only [directionOf_parallelThrough] using directionOf_eq_iff.mpr h

/-- Parallel projection from `l` along `d ≠ directionOf P l`. -/
noncomputable def parallelProjMap {l : L} {d : Direction P L}
    (hd : d ≠ directionOf P l) (p : P) : {q : P // q ∈ l} :=
  ⟨(AffinePlane.existsUnique_inter_of_not_parallel (not_parallel_parallelThrough hd p)).choose,
   (AffinePlane.existsUnique_inter_of_not_parallel
     (not_parallel_parallelThrough hd p)).choose_spec.1.2⟩

/-- `(parallelProjMap hd p).1` lies on `parallelThrough p d`. -/
lemma mem_parallelThrough_parallelProjMap {l : L} {d : Direction P L}
    (hd : d ≠ directionOf P l) (p : P) : (parallelProjMap hd p : P) ∈ parallelThrough p d :=
  (AffinePlane.existsUnique_inter_of_not_parallel
    (not_parallel_parallelThrough hd p)).choose_spec.1.1

/-- Characterization of equality with `Configuration.parallelProjMap hd p`. -/
lemma eq_parallelProjMap_iff {l : L} {d : Direction P L} (hd : d ≠ directionOf P l) {p : P}
    {x : {q : P // q ∈ l}} : x = parallelProjMap hd p ↔ x.val ∈ parallelThrough p d :=
  ⟨by rintro rfl; exact mem_parallelThrough_parallelProjMap hd p,
   fun hx ↦ Subtype.ext <| (AffinePlane.existsUnique_inter_of_not_parallel
     (not_parallel_parallelThrough hd p)).choose_spec.2 x.val ⟨hx, x.property⟩⟩

/-- Two-sided inverse property of `parallelProjMap` along a common direction `d`. -/
lemma parallelProjMap_left_inv {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂) (x : {p : P // p ∈ l₁}) :
    parallelProjMap hd₁ (parallelProjMap hd₂ x.val).val = x := by
  ext1; have hline : parallelThrough (parallelProjMap hd₂ x.val : P) d = parallelThrough x.val d :=
    (eq_parallelThrough_iff.mpr
      ⟨mem_parallelThrough_parallelProjMap hd₂ x.val, directionOf_parallelThrough x.val d⟩).symm
  exact ((AffinePlane.existsUnique_inter_of_not_parallel
    (not_parallel_parallelThrough hd₁ (parallelProjMap hd₂ x.val).val)).choose_spec.2 x.val
    ⟨hline ▸ mem_parallelThrough x.val d, x.property⟩).symm

/-- Parallel projection between `l₁` and `l₂` along `d` distinct from `[l₁]` and `[l₂]`. -/
noncomputable def parallelProjEquiv {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂) :
    {p : P // p ∈ l₁} ≃ {p : P // p ∈ l₂} :=
  ⟨fun x ↦ parallelProjMap hd₂ x.val, fun y ↦ parallelProjMap hd₁ y.val,
   parallelProjMap_left_inv hd₁ hd₂, parallelProjMap_left_inv hd₂ hd₁⟩

/-- The image `(parallelProjEquiv hd₁ hd₂ x).1` lies on `parallelThrough x.1 d`. -/
lemma mem_parallelThrough_parallelProjEquiv {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    (x : {p : P // p ∈ l₁}) : (parallelProjEquiv hd₁ hd₂ x : P) ∈ parallelThrough x.val d :=
  mem_parallelThrough_parallelProjMap hd₂ x.val

/-- The inverse of `parallelProjEquiv hd₁ hd₂` is `parallelProjEquiv hd₂ hd₁`. -/
@[simp, grind =] lemma parallelProjEquiv_symm {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂) :
    (parallelProjEquiv hd₁ hd₂).symm = parallelProjEquiv hd₂ hd₁ := rfl

/-- Any two lines `l₁, l₂ : L` in an arbitrary affine plane have equinumerous point ranges. -/
noncomputable def AffinePlane.pointsOnEquiv (l₁ l₂ : L) :
    {p : P // p ∈ l₁} ≃ {p : P // p ∈ l₂} :=
  let h := ENat.exists_ne_ne_of_three_le
    (AffinePlane.three_le_enatCard_direction (P := P) (L := L))
    (directionOf P l₁) (directionOf P l₂)
  parallelProjEquiv h.choose_spec.1 h.choose_spec.2

/-- Every line in an arbitrary affine plane contains at least two distinct points. -/
theorem AffinePlane.exists_pair_mem_line (l : L) : ∃ x y : P, x ≠ y ∧ x ∈ l ∧ y ∈ l := by
  obtain ⟨p₁, p₂, _, h₁₂, -⟩ := AffinePlane.exists_noncollinear (P := P) (L := L)
  obtain ⟨m, ⟨hp₁, hp₂⟩, -⟩ := AffinePlane.existsUnique_line (L := L) h₁₂
  let e := AffinePlane.pointsOnEquiv (P := P) m l
  exact ⟨(e ⟨p₁, hp₁⟩).val, (e ⟨p₂, hp₂⟩).val,
    Subtype.coe_ne_coe.mpr (e.injective.ne (Subtype.coe_ne_coe.mp h₁₂)),
    (e ⟨p₁, hp₁⟩).property, (e ⟨p₂, hp₂⟩).property⟩

/-- In an affine plane, distinct lines have distinct point sets. -/
theorem AffinePlane.lineSet_injective : Function.Injective (fun l : L ↦ {p : P | p ∈ l}) := by
  intro l₁ l₂ h
  obtain ⟨x, y, hxy, hx₁, hy₁⟩ := AffinePlane.exists_pair_mem_line (P := P) l₁
  exact PartialLinear.eq_of_ne_point hxy hx₁ hy₁
    ((Set.ext_iff.mp h x).mp hx₁) ((Set.ext_iff.mp h y).mp hy₁)

/-- Bijection between the parallel class of `m` and the points on any non-parallel transversal
line `t`. -/
noncomputable def AffinePlane.parallelClassEquivPointsOn {m t : L} (hnp : ¬ Parallel P m t) :
    {m' : L // Parallel P m' m} ≃ {p : P // p ∈ t} where
  toFun m' :=
    have hnp' : ¬ Parallel P m'.val t := fun h ↦ hnp (m'.property.symm.trans h)
    ⟨AffinePlane.interPoint hnp', AffinePlane.interPoint_mem_right hnp'⟩
  invFun p :=
    ⟨parallelThrough p.val (directionOf P m),
      directionOf_eq_iff.mp (directionOf_parallelThrough p.val (directionOf P m))⟩
  left_inv m' := by
    have hnp' : ¬ Parallel P m'.val t := fun h ↦ hnp (m'.property.symm.trans h)
    exact Subtype.ext (eq_parallelThrough_iff.mpr
      ⟨AffinePlane.interPoint_mem_left hnp', directionOf_eq_iff.mpr m'.property⟩).symm
  right_inv p := by
    have hpar : Parallel P (parallelThrough p.val (directionOf P m)) m :=
      directionOf_eq_iff.mp (directionOf_parallelThrough p.val (directionOf P m))
    have hnp' : ¬ Parallel P (parallelThrough p.val (directionOf P m)) t :=
      fun h ↦ hnp (hpar.symm.trans h)
    exact Subtype.ext ((AffinePlane.eq_interPoint_iff hnp').mpr
      ⟨mem_parallelThrough p.val (directionOf P m), p.property⟩).symm

/-- Underlying point of `AffinePlane.parallelClassEquivPointsOn hnp m'` is the intersection with
the transversal `t`. -/
@[simp, grind =] lemma AffinePlane.coe_parallelClassEquivPointsOn_apply {m t : L}
    (hnp : ¬ Parallel P m t) (m' : {m' : L // Parallel P m' m}) :
    (AffinePlane.parallelClassEquivPointsOn hnp m' : P) =
      AffinePlane.interPoint (fun h ↦ hnp (m'.property.symm.trans h)) := rfl

/-- Underlying line of `(AffinePlane.parallelClassEquivPointsOn hnp).symm p` is the line through
`p` in direction `directionOf P m`. -/
@[simp, grind =] lemma AffinePlane.coe_parallelClassEquivPointsOn_symm_apply {m t : L}
    (hnp : ¬ Parallel P m t) (p : {p : P // p ∈ t}) :
    ((AffinePlane.parallelClassEquivPointsOn hnp).symm p : L) =
      parallelThrough p.val (directionOf P m) := rfl

/-- Grid coordinatization of an affine plane along two non-parallel axes `l₁` and `l₂`, via
parallel projection along `directionOf P l₂` onto `l₁` and along `directionOf P l₁` onto `l₂`. -/
noncomputable def AffinePlane.pointEquivProd {l₁ l₂ : L} (hnp : ¬ Parallel P l₁ l₂) :
    P ≃ {p : P // p ∈ l₁} × {p : P // p ∈ l₂} where
  toFun p :=
    (parallelProjMap (l := l₁) (fun h ↦ hnp (directionOf_eq_iff.mp h).symm) p,
     parallelProjMap (l := l₂) (fun h ↦ hnp (directionOf_eq_iff.mp h)) p)
  invFun xy :=
    AffinePlane.interPoint
      (not_parallel_parallelThrough_parallelThrough
        (fun h ↦ hnp (directionOf_eq_iff.mp h).symm) xy.1.val xy.2.val)
  left_inv p := by
    have hd₂ : directionOf P l₂ ≠ directionOf P l₁ := fun h ↦ hnp (directionOf_eq_iff.mp h).symm
    have hd₁ : directionOf P l₁ ≠ directionOf P l₂ := fun h ↦ hnp (directionOf_eq_iff.mp h)
    have hx : parallelThrough (parallelProjMap hd₂ p : P) (directionOf P l₂) =
        parallelThrough p (directionOf P l₂) :=
      (eq_parallelThrough_iff.mpr
        ⟨mem_parallelThrough_parallelProjMap hd₂ p, directionOf_parallelThrough p _⟩).symm
    have hy : parallelThrough (parallelProjMap hd₁ p : P) (directionOf P l₁) =
        parallelThrough p (directionOf P l₁) :=
      (eq_parallelThrough_iff.mpr
        ⟨mem_parallelThrough_parallelProjMap hd₁ p, directionOf_parallelThrough p _⟩).symm
    exact ((AffinePlane.eq_interPoint_iff
      (not_parallel_parallelThrough_parallelThrough hd₂ _ _)).mpr
      ⟨hx ▸ mem_parallelThrough p _, hy ▸ mem_parallelThrough p _⟩).symm
  right_inv := fun ⟨x, y⟩ ↦ by
    have hd₂ : directionOf P l₂ ≠ directionOf P l₁ := fun h ↦ hnp (directionOf_eq_iff.mp h).symm
    have hd₁ : directionOf P l₁ ≠ directionOf P l₂ := fun h ↦ hnp (directionOf_eq_iff.mp h)
    have hnp' := not_parallel_parallelThrough_parallelThrough hd₂ x.val y.val
    set p := AffinePlane.interPoint hnp'
    have hx : parallelThrough p (directionOf P l₂) = parallelThrough x.val (directionOf P l₂) :=
      (eq_parallelThrough_iff.mpr
        ⟨AffinePlane.interPoint_mem_left hnp', directionOf_parallelThrough x.val _⟩).symm
    have hy : parallelThrough p (directionOf P l₁) = parallelThrough y.val (directionOf P l₁) :=
      (eq_parallelThrough_iff.mpr
        ⟨AffinePlane.interPoint_mem_right hnp', directionOf_parallelThrough y.val _⟩).symm
    exact Prod.ext
      ((eq_parallelProjMap_iff hd₂).mpr (hx ▸ mem_parallelThrough x.val _)).symm
      ((eq_parallelProjMap_iff hd₁).mpr (hy ▸ mem_parallelThrough y.val _)).symm

/-- First coordinate of `AffinePlane.pointEquivProd hnp p` is parallel projection onto `l₁`. -/
@[simp, grind =] lemma AffinePlane.fst_pointEquivProd_apply {l₁ l₂ : L}
    (hnp : ¬ Parallel P l₁ l₂) (p : P) :
    (AffinePlane.pointEquivProd hnp p).1 =
      parallelProjMap (l := l₁) (fun h ↦ hnp (directionOf_eq_iff.mp h).symm) p := rfl

/-- Second coordinate of `AffinePlane.pointEquivProd hnp p` is parallel projection onto `l₂`. -/
@[simp, grind =] lemma AffinePlane.snd_pointEquivProd_apply {l₁ l₂ : L}
    (hnp : ¬ Parallel P l₁ l₂) (p : P) :
    (AffinePlane.pointEquivProd hnp p).2 =
      parallelProjMap (l := l₂) (fun h ↦ hnp (directionOf_eq_iff.mp h)) p := rfl

/-- Inverse of `AffinePlane.pointEquivProd hnp` intersects the parallels through the coordinate
projections. -/
@[simp, grind =] lemma AffinePlane.pointEquivProd_symm_apply {l₁ l₂ : L}
    (hnp : ¬ Parallel P l₁ l₂) (xy : {p : P // p ∈ l₁} × {p : P // p ∈ l₂}) :
    (AffinePlane.pointEquivProd hnp).symm xy =
      AffinePlane.interPoint
        (not_parallel_parallelThrough_parallelThrough
          (fun h ↦ hnp (directionOf_eq_iff.mp h).symm) xy.1.val xy.2.val) := rfl

private noncomputable def pointsOnEquivOtherDirections {p₀ : P} {l₀ : L} (hp₀ : p₀ ∉ l₀) :
    {p : P // p ∈ l₀} ≃ {d : Direction P L // d ≠ directionOf P l₀} where
  toFun x :=
    have hne : p₀ ≠ x.val := fun e ↦ hp₀ (e ▸ x.property)
    let m := (AffinePlane.existsUnique_line (L := L) hne).choose
    have hm := (AffinePlane.existsUnique_line (L := L) hne).choose_spec.1
    ⟨directionOf P m, fun hd ↦ hp₀ ((directionOf_eq_iff.mp hd |>.eq_of_mem hm.2 x.property) ▸ hm.1)⟩
  invFun d := parallelProjMap d.property p₀
  left_inv x := by
    ext1; dsimp
    have hne : p₀ ≠ x.val := fun e ↦ hp₀ (e ▸ x.property)
    set m := (AffinePlane.existsUnique_line (L := L) hne).choose
    have hm : p₀ ∈ m ∧ x.val ∈ m := (AffinePlane.existsUnique_line (L := L) hne).choose_spec.1
    have hpar_eq : parallelThrough p₀ (directionOf P m) = m :=
      (eq_parallelThrough_iff.mpr ⟨hm.1, rfl⟩).symm
    have hd : directionOf P m ≠ directionOf P l₀ :=
      fun hd ↦ hp₀ ((directionOf_eq_iff.mp hd |>.eq_of_mem hm.2 x.property) ▸ hm.1)
    exact ((AffinePlane.existsUnique_inter_of_not_parallel
      (not_parallel_parallelThrough hd p₀)).choose_spec.2 x.val
      ⟨by rw [hpar_eq]; exact hm.2, x.property⟩).symm
  right_inv d := by
    ext1; dsimp
    have hx := (parallelProjMap d.property p₀).property
    have hne : p₀ ≠ (parallelProjMap d.property p₀).val := fun e ↦ hp₀ (e ▸ hx)
    have hm : (AffinePlane.existsUnique_line (L := L) hne).choose = parallelThrough p₀ d.val :=
      ((AffinePlane.existsUnique_line (L := L) hne).choose_spec.2 (parallelThrough p₀ d.val)
        ⟨mem_parallelThrough p₀ d.val, mem_parallelThrough_parallelProjMap d.property p₀⟩).symm
    rw [hm, directionOf_parallelThrough]

namespace AffinePlane
/-- If one line of an affine plane has finitely many points, then every line does. -/
theorem finite_pointsOn_of_finite_pointsOn {l₀ : L}
    (h : Finite {p : P // p ∈ l₀}) (l : L) : Finite {p : P // p ∈ l} :=
  @Finite.of_equiv _ _ h (pointsOnEquiv l₀ l)

/-- If some line of an affine plane has finitely many points, then `Direction P L` is finite. -/
theorem finite_direction_of_finite_pointsOn {l₀ : L}
    (h : Finite {p : P // p ∈ l₀}) : Finite (Direction P L) := by
  classical
  obtain ⟨p₀, hp₀⟩ := Nondegenerate.exists_point (P := P) l₀
  have hfin : Finite {d : Direction P L // d ≠ directionOf P l₀} :=
    @Finite.of_equiv _ _ h (pointsOnEquivOtherDirections hp₀)
  exact Finite.of_equiv _ (Equiv.optionSubtypeNe (directionOf P l₀))

/-- If some line of an affine plane has finitely many points, then the point set `P` is finite. -/
theorem finite_points_of_finite_pointsOn {l₀ : L}
    (h : Finite {p : P // p ∈ l₀}) : Finite P := by
  obtain ⟨l₁, l₂, hnp⟩ := exists_two_nonparallel_lines (P := P) (L := L)
  have h₁ : Finite {p : P // p ∈ l₁} := finite_pointsOn_of_finite_pointsOn h l₁
  have h₂ : Finite {p : P // p ∈ l₂} := finite_pointsOn_of_finite_pointsOn h l₂
  exact Finite.of_equiv _ (pointEquivProd hnp).symm

/-- In an affine plane with finitely many points, the line set `L` is also finite. -/
theorem finite_lines_of_finite_points [Finite P] : Finite L :=
  Finite.of_injective _ (lineSet_injective (P := P) (L := L))

/-- If some line of an affine plane has finitely many points, then the line set `L` is finite. -/
theorem finite_lines_of_finite_pointsOn {l₀ : L}
    (h : Finite {p : P // p ∈ l₀}) : Finite L := by
  have hP : Finite P := finite_points_of_finite_pointsOn h
  exact finite_lines_of_finite_points (P := P)

variable (P L) in
/-- The *order* of an affine plane `(P, L)` is `Nat.card (Direction P L) - 1`. -/
noncomputable def order : ℕ := Nat.card (Direction P L) - 1

variable (P L) in
/-- Definitional unfolding of `Configuration.AffinePlane.order`. -/
lemma order_def : order P L = Nat.card (Direction P L) - 1 := rfl

/-- Finite lines imply finitely many parallel classes. -/
instance instFiniteDirection [Finite L] : Finite (Direction P L) :=
  Finite.of_surjective _ (directionOf_surjective (P := P))

/-- Every finite-direction affine plane has order at least `2`. -/
theorem two_le_order [Finite (Direction P L)] : 2 ≤ order P L := by
  cases nonempty_fintype (Direction P L)
  have hc := three_le_enatCard_direction (P := P) (L := L)
  rw [ENat.card_eq_coe_fintype_card] at hc
  have : 3 ≤ Fintype.card (Direction P L) := Nat.cast_le.mp hc
  rw [order, Nat.card_eq_fintype_card]; omega

/-- Strict positivity bound `1 < AffinePlane.order P L` when `Direction P L` is finite. -/
theorem one_lt_order [Finite (Direction P L)] : 1 < order P L :=
  two_le_order

/-- A finite-direction affine plane has `AffinePlane.order P L + 1` parallel classes. -/
theorem card_direction_eq [Finite (Direction P L)] :
    Nat.card (Direction P L) = order P L + 1 := by
  have h := two_le_order (P := P) (L := L); rw [order] at h ⊢; omega

/-- Every point of an affine plane with finite direction set lies on `order + 1` lines. -/
theorem lineCount_eq [Finite (Direction P L)] (p : P) :
    lineCount L p = order P L + 1 :=
  (lineCount_eq_card_direction p).trans card_direction_eq

/-- Every line of an affine plane with `[Finite (Direction P L)]` contains `order` points. -/
theorem pointCount_eq [Finite (Direction P L)] (l : L) :
    pointCount P l = order P L := by
  classical
  cases nonempty_fintype (Direction P L)
  obtain ⟨p₀, hp₀⟩ := Nondegenerate.exists_point (P := P) l
  rw [pointCount, Nat.card_congr (pointsOnEquivOtherDirections hp₀), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card]; rfl

/-- In an affine plane with finite direction set, `AffinePlane.order P L` equals `pointCount P l`
for every line `l : L`. -/
theorem order_eq_pointCount [Finite (Direction P L)] (l : L) :
    order P L = pointCount P l :=
  (pointCount_eq l).symm

/-- In an affine plane with finite direction set, every parallel class of lines has cardinality
equal to `AffinePlane.order P L`. -/
theorem card_parallelClass_eq [Finite (Direction P L)] (m : L) :
    Nat.card {m' : L // Parallel P m' m} = order P L := by
  obtain ⟨d, hd⟩ := exists_ne (directionOf P m)
  obtain ⟨t, rfl⟩ := directionOf_surjective (P := P) d
  have hnp : ¬ Parallel P m t := fun h ↦ hd (directionOf_eq_iff.mpr h).symm
  exact (Nat.card_congr (parallelClassEquivPointsOn hnp)).trans
    (pointCount_eq t)

/-- Every affine plane with finite direction set of order `n` is `(n + 1, n)`-tactical. -/
instance instIsTactical [Finite (Direction P L)] :
    IsTactical P L (order P L + 1) (order P L) where
  finite_linesThrough p := Finite.of_equiv _ (linesThroughEquivDirection p).symm
  lineCount_eq := lineCount_eq
  finite_pointsOn l := by
    obtain ⟨p₀, hp₀⟩ := Nondegenerate.exists_point (P := P) l
    exact Finite.of_equiv _ (pointsOnEquivOtherDirections hp₀).symm
  pointCount_eq := pointCount_eq

variable (P L) in
/-- A finite affine plane of order `n` has `n ^ 2` points (`Nat.card`). -/
theorem card_points_eq [Finite P] [Finite L] :
    Nat.card P = order P L ^ 2 := by
  let _ : Nonempty P := (nontrivial_points P L).to_nonempty
  have hn : 2 ≤ order P L := two_le_order
  have hall : ∀ p₁ p₂ : P, p₁ ≠ p₂ → ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l := by
    intro _ _ hne; obtain ⟨l, hl, -⟩ := existsUnique_line (L := L) hne; exact ⟨l, hl⟩
  rw [(IsTactical.card_points_eq_iff (P := P) (L := L)
    (r := order P L + 1) (k := order P L)).mpr hall]
  zify [show 1 ≤ order P L by omega]; ring

variable (P L) in
/-- `Fintype.card` version of `AffinePlane.card_points_eq`. -/
theorem fintypeCard_points_eq [Fintype P] [Finite L] :
    Fintype.card P = order P L ^ 2 :=
  Nat.card_eq_fintype_card.symm.trans (card_points_eq P L)

variable (P L) in
/-- A finite affine plane of order `n` has `n * (n + 1)` lines (`Nat.card`). -/
theorem card_lines_eq [Finite P] [Finite L] :
    Nat.card L = order P L * (order P L + 1) := by
  have hn : 0 < order P L := by
    have := two_le_order (P := P) (L := L); omega
  have hmul := IsTactical.card_points_mul_eq_card_lines_mul (P := P) (L := L)
    (r := order P L + 1) (k := order P L)
  rw [card_points_eq P L, sq, mul_assoc] at hmul
  exact (Nat.eq_of_mul_eq_mul_left hn (by linarith)).symm

variable (P L) in
/-- `Fintype.card` version of `AffinePlane.card_lines_eq`. -/
theorem fintypeCard_lines_eq [Finite P] [Fintype L] :
    Fintype.card L = order P L * (order P L + 1) :=
  Nat.card_eq_fintype_card.symm.trans (card_lines_eq P L)

/-- Every affine plane with finite direction set is a Steiner `2`-design `S(2, n, n ^ 2)`. -/
instance instIsSteinerTwoDesign [Finite (Direction P L)] :
    IsSteinerTwoDesign P L (order P L) :=
  isSteinerTwoDesign_iff.mpr ⟨pointCount_eq, fun {p₁ p₂} hne ↦ by
    rw [pairLineCount_def, Nat.card_eq_one_iff_exists]
    obtain ⟨l, hl, huniq⟩ := existsUnique_line (P := P) (L := L) hne
    exact ⟨⟨l, hl⟩, fun l' ↦ Subtype.ext (huniq l'.val l'.property)⟩, two_le_order⟩
end AffinePlane

end DirectionsAndOrder

/-- Isomorphic finite affine planes have the same affine order. -/
theorem Iso.affineOrder_eq {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁]
    [Membership P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) [Finite L₁] [AffinePlane P₁ L₁]
    [AffinePlane P₂ L₂] : AffinePlane.order P₂ L₂ = AffinePlane.order P₁ L₁ := by
  have : Finite L₂ := Finite.of_equiv L₁ e.lineEquiv
  obtain ⟨p, -⟩ := AffinePlane.exists_noncollinear (P := P₁) (L := L₁)
  have hdeg := e.lineCount_eq p
  rw [AffinePlane.lineCount_eq (e.pointEquiv p), AffinePlane.lineCount_eq p] at hdeg
  exact Nat.add_right_cancel hdeg

section ResidualAffinePlane
/-- Every line in a projective plane contains at least three pairwise distinct points. -/
theorem ProjectivePlane.exists_three_points_mem {P L : Type*} [Membership P L]
    [ProjectivePlane P L] (l : L) : ∃ p₁ p₂ p₃ : P,
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l := by
  have hc := ProjectivePlane.three_le_enatCard_pointsOn (P := P) l
  obtain ⟨x₁⟩ : Nonempty {p : P // p ∈ l} :=
    (ENat.one_le_card_iff_nonempty _).mp (le_trans (by decide : (1 : ℕ∞) ≤ 3) hc)
  obtain ⟨x₂, h₂₁, -⟩ := ENat.exists_ne_ne_of_three_le hc x₁ x₁
  obtain ⟨x₃, h₃₁, h₃₂⟩ := ENat.exists_ne_ne_of_three_le hc x₁ x₂
  exact ⟨x₁.val, x₂.val, x₃.val, Subtype.coe_ne_coe.mpr h₂₁.symm, Subtype.coe_ne_coe.mpr h₃₁.symm,
    Subtype.coe_ne_coe.mpr h₃₂.symm, x₁.property, x₂.property, x₃.property⟩

/-- Every point in a projective plane lies on at least three pairwise distinct lines. -/
theorem ProjectivePlane.exists_three_lines_mem {P L : Type*} [Membership P L]
    [ProjectivePlane P L] (p : P) : ∃ l₁ l₂ l₃ : L,
    l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧ p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ :=
  ProjectivePlane.exists_three_points_mem (P := Dual L) (L := Dual P) p

/-- Residual affine points `{p : P // p ∉ l₀}` outside a line at infinity `l₀ : L`. -/
abbrev ResidualPoint (P : Type*) {L : Type*} [Membership P L] (l₀ : L) : Type _ :=
  {p : P // p ∉ l₀}

/-- Residual affine lines `{l : L // l ≠ l₀}` distinct from a line at infinity `l₀ : L`. -/
abbrev ResidualLine (L : Type*) (l₀ : L) : Type _ := {l : L // l ≠ l₀}

/-- Restricted point-line incidence on `(ResidualPoint P l₀, ResidualLine L l₀)`. -/
instance instMembershipResidual (P L : Type*) [Membership P L] (l₀ : L) :
    Membership (ResidualPoint P l₀) (ResidualLine L l₀) := ⟨fun l p ↦ p.val ∈ l.val⟩

/-- Incidence in the residual affine plane reduces to incidence in the ambient projective plane. -/
@[simp, grind =] lemma mem_residual_iff {P L : Type*} [Membership P L] {l₀ : L}
    {p : ResidualPoint P l₀} {l : ResidualLine L l₀} : p ∈ l ↔ p.val ∈ l.val := Iff.rfl

/-- Distinct residual lines are parallel iff their projective intersection lies on `l₀`. -/
theorem parallel_residual_iff_mkPoint_mem {P L : Type*} [Membership P L] [ProjectivePlane P L]
    {l₀ : L} {l₁ l₂ : ResidualLine L l₀} (hne : l₁ ≠ l₂) :
    Parallel (ResidualPoint P l₀) l₁ l₂ ↔
      HasPoints.mkPoint (P := P) (Subtype.coe_ne_coe.mpr hne) ∈ l₀ := by
  have hne' : l₁.val ≠ l₂.val := Subtype.coe_ne_coe.mpr hne
  have hax := HasPoints.mkPoint_ax (P := P) hne'
  rw [parallel_iff]
  refine ⟨fun h ↦ h.elim (fun e ↦ False.elim (hne e)) fun hdisj ↦
    by_contra fun hnot ↦ hdisj ⟨HasPoints.mkPoint hne', hnot⟩ hax, fun hmem ↦ ?_⟩
  refine Or.inr fun ⟨p, hp₀⟩ ⟨hp₁, hp₂⟩ ↦ hp₀ ?_
  have heq : p = HasPoints.mkPoint (P := P) hne' :=
    PartialLinear.eq_of_ne_line hne' hp₁ hax.1 hp₂ hax.2
  exact heq ▸ hmem

/-- Deleting any line `l₀` and its points from a projective plane yields an `AffinePlane`. -/
instance instAffinePlaneResidual {P L : Type*} [Membership P L] [ProjectivePlane P L] (l₀ : L) :
    AffinePlane (ResidualPoint P l₀) (ResidualLine L l₀) := by
  let _ : Nonempty (ResidualPoint P l₀) :=
    let ⟨p, hp⟩ := Nondegenerate.exists_point (P := P) l₀; ⟨⟨p, hp⟩⟩
  let _ : Nondegenerate (ResidualPoint P l₀) (ResidualLine L l₀) :=
    { exists_point := fun ⟨l, hl₀⟩ ↦ by
        let q := HasPoints.mkPoint (P := P) hl₀
        have hq : q ∈ l ∧ q ∈ l₀ := HasPoints.mkPoint_ax hl₀
        obtain ⟨⟨m, hqm⟩, hml, hml₀⟩ := ENat.exists_ne_ne_of_three_le
          (ProjectivePlane.three_le_enatCard_linesThrough q) ⟨l, hq.1⟩ ⟨l₀, hq.2⟩
        obtain ⟨⟨p, hpm⟩, hpq, -⟩ := ENat.exists_ne_ne_of_three_le
          (ProjectivePlane.three_le_enatCard_pointsOn m) ⟨q, hqm⟩ ⟨q, hqm⟩
        have hpq' : p ≠ q := Subtype.coe_ne_coe.mpr hpq
        exact ⟨⟨p, fun hpl₀ ↦ Subtype.coe_ne_coe.mpr hml₀
            (PartialLinear.eq_of_ne_point hpq' hpm hqm hpl₀ hq.2)⟩,
          fun hpl ↦ Subtype.coe_ne_coe.mpr hml
            (PartialLinear.eq_of_ne_point hpq' hpm hqm hpl hq.1)⟩
      exists_line := fun ⟨p, hp₀⟩ ↦ by
        obtain ⟨q₁, q₂, _, hq₁₂, -, -, hq₁, hq₂, -⟩ :=
          ProjectivePlane.exists_three_points_mem (P := P) l₀
        have hpq₁ : p ≠ q₁ := fun e ↦ hp₀ (e ▸ hq₁)
        let m₁ := HasLines.mkLine (L := L) hpq₁
        have hm₁ : p ∈ m₁ ∧ q₁ ∈ m₁ := HasLines.mkLine_ax hpq₁
        obtain ⟨⟨x, hxm₁⟩, hxp, hxq₁⟩ := ENat.exists_ne_ne_of_three_le
          (ProjectivePlane.three_le_enatCard_pointsOn m₁) ⟨p, hm₁.1⟩ ⟨q₁, hm₁.2⟩
        have hm₁_ne_l₀ : m₁ ≠ l₀ := fun e ↦ hp₀ (e ▸ hm₁.1)
        have hx_not_l₀ : x ∉ l₀ := fun hxl₀ ↦ hm₁_ne_l₀
          (PartialLinear.eq_of_ne_point (Subtype.coe_ne_coe.mpr hxq₁) hxm₁ hm₁.2 hxl₀ hq₁)
        have hxq₂ : x ≠ q₂ := fun e ↦ hx_not_l₀ (e ▸ hq₂)
        let l := HasLines.mkLine (L := L) hxq₂
        have hl : x ∈ l ∧ q₂ ∈ l := HasLines.mkLine_ax hxq₂
        refine ⟨⟨l, fun e ↦ hx_not_l₀ (e ▸ hl.1)⟩, fun hpl ↦ hq₁₂ ?_⟩
        have hlm₁ := PartialLinear.eq_of_ne_point (Subtype.coe_ne_coe.mpr hxp) hl.1 hpl hxm₁ hm₁.1
        exact PartialLinear.eq_of_ne_line hm₁_ne_l₀ hm₁.2 (hlm₁ ▸ hl.2) hq₁ hq₂
      eq_or_eq := fun h₁₁ h₂₁ h₁₂ h₂₂ ↦
        (Nondegenerate.eq_or_eq (P := P) (L := L) h₁₁ h₂₁ h₁₂ h₂₂).imp Subtype.ext Subtype.ext }
  refine AffinePlane.of_nonempty ?_ ?_
  · rintro ⟨p₁, hp₁₀⟩ ⟨p₂, _⟩ hne
    have hne' : p₁ ≠ p₂ := Subtype.coe_ne_coe.mpr hne
    have hax := HasLines.mkLine_ax (L := L) hne'
    exact ⟨⟨HasLines.mkLine hne', fun e ↦ hp₁₀ (e ▸ hax.1)⟩, hax⟩
  · rintro ⟨p, hp₀⟩ ⟨l, hl₀⟩
    let q := HasPoints.mkPoint (P := P) hl₀
    have hq : q ∈ l ∧ q ∈ l₀ := HasPoints.mkPoint_ax hl₀
    have hpq : p ≠ q := fun e ↦ hp₀ (e ▸ hq.2)
    let m : ResidualLine L l₀ :=
      ⟨HasLines.mkLine hpq, fun e ↦ hp₀ (e ▸ (HasLines.mkLine_ax (L := L) hpq).1)⟩
    have hm : p ∈ m.val ∧ q ∈ m.val := HasLines.mkLine_ax hpq
    refine ⟨m, ⟨hm.1, ?_⟩, ?_⟩
    · by_cases hlm : (⟨l, hl₀⟩ : ResidualLine L l₀) = m; · rw [hlm]
      rw [parallel_residual_iff_mkPoint_mem hlm]
      have hlm' : l ≠ m.val := Subtype.coe_ne_coe.mpr hlm
      have hax := HasPoints.mkPoint_ax (P := P) hlm'
      exact (PartialLinear.eq_of_ne_line hlm' hax.1 hq.1 hax.2 hm.2) ▸ hq.2
    · rintro m' ⟨hpm', hpar'⟩; ext1
      rcases eq_or_ne (⟨l, hl₀⟩ : ResidualLine L l₀) m' with hlm' | hlm'
      · have hval : l = m'.val := congrArg Subtype.val hlm'
        exact hval.symm.trans (PartialLinear.eq_of_ne_point hpq (hval.symm ▸ hpm') hq.1 hm.1 hm.2)
      · have hq_mem := (parallel_residual_iff_mkPoint_mem hlm').mp hpar'
        have hax := HasPoints.mkPoint_ax (P := P) (Subtype.coe_ne_coe.mpr hlm')
        have heq : HasPoints.mkPoint (P := P) (Subtype.coe_ne_coe.mpr hlm') = q :=
          PartialLinear.eq_of_ne_line hl₀ hax.1 hq.1 hq_mem hq.2
        exact PartialLinear.eq_of_ne_point hpq hpm' (heq ▸ hax.2) hm.1 hm.2

/-- Finite residual affine planes have the same order as their ambient projective plane. -/
theorem affineOrder_residual_eq {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [ProjectivePlane P L] (l₀ : L) :
    AffinePlane.order (ResidualPoint P l₀) (ResidualLine L l₀) = ProjectivePlane.order P L := by
  obtain ⟨p, hp₀⟩ := Nondegenerate.exists_point (P := P) l₀
  let p_aff : ResidualPoint P l₀ := ⟨p, hp₀⟩
  have hlc : lineCount (ResidualLine L l₀) p_aff = lineCount L p := Nat.card_congr
    ⟨fun m ↦ ⟨m.val.val, m.property⟩, fun m ↦ ⟨⟨m.val, fun e ↦ hp₀ (e ▸ m.property)⟩, m.property⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [AffinePlane.lineCount_eq p_aff, ProjectivePlane.lineCount_eq L p] at hlc
  exact Nat.add_right_cancel hlc

end ResidualAffinePlane

section ProjectiveCompletion

/-- Completed projective point carrier `P ⊕ Direction P L` adjoining parallel classes. -/
abbrev CompletionPoint (P L : Type*) [Membership P L] [AffinePlane P L] : Type _ :=
  P ⊕ Direction P L

/-- Completed projective line carrier `Option L` adjoining `none` as the line at infinity. -/
abbrev CompletionLine (L : Type*) : Type _ := Option L

/-- Point-line incidence on the projective completion `(CompletionPoint P L, CompletionLine L)`. -/
def completionMem {P L : Type*} [Membership P L] [AffinePlane P L] :
    CompletionLine L → CompletionPoint P L → Prop
  | some l, Sum.inl p => p ∈ l
  | none, Sum.inl _ => False
  | some l, Sum.inr d => directionOf P l = d
  | none, Sum.inr _ => True

/-- `Membership` instance on `(CompletionPoint P L, CompletionLine L)`. -/
instance instMembershipCompletion (P L : Type*) [Membership P L] [AffinePlane P L] :
    Membership (CompletionPoint P L) (CompletionLine L) := ⟨completionMem⟩

/-- An affine point `Sum.inl p` lies on a completed affine line `some l` iff `p ∈ l`. -/
@[simp, grind =] lemma inl_mem_some_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    {p : P} {l : L} :
    (Sum.inl p : CompletionPoint P L) ∈ (some l : CompletionLine L) ↔ p ∈ l := Iff.rfl

/-- No affine point `Sum.inl p` lies on the line at infinity `none`. -/
@[simp, grind =] lemma inl_mem_none_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    {p : P} : (Sum.inl p : CompletionPoint P L) ∈ (none : CompletionLine L) ↔ False := Iff.rfl

/-- A point at infinity `Sum.inr d` lies on a completed affine line `some l` iff `l` has
direction `d`. -/
@[simp, grind =] lemma inr_mem_some_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    {d : Direction P L} {l : L} :
    (Sum.inr d : CompletionPoint P L) ∈ (some l : CompletionLine L) ↔
      directionOf P l = d := Iff.rfl

/-- Every point at infinity `Sum.inr d` lies on the line at infinity `none`. -/
@[simp, grind =] lemma inr_mem_none_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    {d : Direction P L} :
    (Sum.inr d : CompletionPoint P L) ∈ (none : CompletionLine L) ↔ True := Iff.rfl

/-- Any two distinct points in the projective completion lie on a common completed line. -/
theorem completion_exists_line {P L : Type*} [Membership P L] [AffinePlane P L]
    {x₁ x₂ : CompletionPoint P L} (hne : x₁ ≠ x₂) :
    ∃ l : CompletionLine L, x₁ ∈ l ∧ x₂ ∈ l := by
  match x₁, x₂, hne with
  | Sum.inl p₁, Sum.inl p₂, hne =>
    obtain ⟨l, hl, -⟩ :=
      AffinePlane.existsUnique_line (P := P) (L := L) (fun e ↦ hne (congrArg Sum.inl e))
    exact ⟨some l, hl⟩
  | Sum.inl p₁, Sum.inr d₂, _ =>
    exact ⟨some (parallelThrough p₁ d₂), mem_parallelThrough p₁ d₂,
      directionOf_parallelThrough p₁ d₂⟩
  | Sum.inr d₁, Sum.inl p₂, _ =>
    exact ⟨some (parallelThrough p₂ d₁), directionOf_parallelThrough p₂ d₁,
      mem_parallelThrough p₂ d₁⟩
  | Sum.inr _, Sum.inr _, _ => exact ⟨none, trivial, trivial⟩

/-- Any two distinct lines in the projective completion intersect in a completed point. -/
theorem completion_exists_point {P L : Type*} [Membership P L] [AffinePlane P L]
    {m₁ m₂ : CompletionLine L} (hne : m₁ ≠ m₂) :
    ∃ x : CompletionPoint P L, x ∈ m₁ ∧ x ∈ m₂ := by
  classical
  match m₁, m₂, hne with
  | none, none, hne => exact False.elim (hne rfl)
  | none, some l₂, _ => exact ⟨Sum.inr (directionOf P l₂), trivial, rfl⟩
  | some l₁, none, _ => exact ⟨Sum.inr (directionOf P l₁), rfl, trivial⟩
  | some l₁, some l₂, _ =>
    by_cases hpar : Parallel P l₁ l₂
    · exact ⟨Sum.inr (directionOf P l₁), rfl, (directionOf_eq_iff.mpr hpar).symm⟩
    · obtain ⟨p, hp, -⟩ := AffinePlane.existsUnique_inter_of_not_parallel (P := P) hpar
      exact ⟨Sum.inl p, hp⟩

/-- Fourfold incidence in the projective completion implies point or line coincidence. -/
theorem completion_eq_or_eq {P L : Type*} [Membership P L] [AffinePlane P L]
    {x₁ x₂ : CompletionPoint P L} {m₁ m₂ : CompletionLine L}
    (h₁₁ : x₁ ∈ m₁) (h₂₁ : x₂ ∈ m₁) (h₁₂ : x₁ ∈ m₂)
    (h₂₂ : x₂ ∈ m₂) : x₁ = x₂ ∨ m₁ = m₂ := by
  by_cases hx : x₁ = x₂; · exact Or.inl hx
  refine Or.inr ?_
  match x₁, x₂, m₁, m₂, hx, h₁₁, h₂₁, h₁₂, h₂₂ with
  | Sum.inl _, _, none, _, _, h₁₁, _, _, _ => exact False.elim h₁₁
  | Sum.inl _, _, _, none, _, _, _, h₁₂, _ => exact False.elim h₁₂
  | _, Sum.inl _, none, _, _, _, h₂₁, _, _ => exact False.elim h₂₁
  | _, Sum.inl _, _, none, _, _, _, _, h₂₂ => exact False.elim h₂₂
  | Sum.inl p₁, Sum.inl p₂, some l₁, some l₂, hx, h₁₁, h₂₁, h₁₂, h₂₂ =>
    exact congrArg some <| PartialLinear.eq_of_ne_point (P := P) (L := L)
      (fun e ↦ hx (congrArg Sum.inl e)) h₁₁ h₂₁ h₁₂ h₂₂
  | Sum.inl p₁, Sum.inr d₂, some l₁, some l₂, _, h₁₁, h₂₁, h₁₂, h₂₂ =>
    exact congrArg some <| ((eq_parallelThrough_iff (P := P) (L := L)).mpr ⟨h₁₁, h₂₁⟩).trans
      ((eq_parallelThrough_iff (P := P) (L := L)).mpr ⟨h₁₂, h₂₂⟩).symm
  | Sum.inr d₁, Sum.inl p₂, some l₁, some l₂, _, h₁₁, h₂₁, h₁₂, h₂₂ =>
    exact congrArg some <| ((eq_parallelThrough_iff (P := P) (L := L)).mpr ⟨h₂₁, h₁₁⟩).trans
      ((eq_parallelThrough_iff (P := P) (L := L)).mpr ⟨h₂₂, h₁₂⟩).symm
  | Sum.inr _, Sum.inr _, none, none, _, _, _, _, _ => rfl
  | Sum.inr _, Sum.inr _, none, some _, hx, _, _, h₁₂, h₂₂ =>
    exact False.elim (hx (congrArg Sum.inr (h₁₂.symm.trans h₂₂)))
  | Sum.inr _, Sum.inr _, some _, _, hx, h₁₁, h₂₁, _, _ =>
    exact False.elim (hx (congrArg Sum.inr (h₁₁.symm.trans h₂₁)))

/-- Projective completion of any (possibly infinite) affine plane is a projective plane. -/
@[instance_reducible]
noncomputable instance instProjectivePlaneCompletion {P L : Type*} [Membership P L]
    [AffinePlane P L] : ProjectivePlane (CompletionPoint P L) (CompletionLine L) where
  exists_point m := by
    rcases m with _ | l
    · obtain ⟨p₁, -⟩ := AffinePlane.exists_noncollinear (P := P) (L := L)
      exact ⟨Sum.inl p₁, by simp⟩
    · exact let ⟨p, hp⟩ := Nondegenerate.exists_point (P := P) l; ⟨Sum.inl p, hp⟩
  exists_line := fun
    | Sum.inl _ => ⟨none, by simp⟩
    | Sum.inr d => by
      obtain ⟨d₁, hd⟩ := exists_ne d
      obtain ⟨l, hl⟩ := directionOf_surjective (P := P) (L := L) d₁
      exact ⟨some l, by simp [hl, hd]⟩
  eq_or_eq := completion_eq_or_eq
  mkPoint hne := Classical.choose (completion_exists_point hne)
  mkPoint_ax hne := Classical.choose_spec (completion_exists_point hne)
  mkLine hne := Classical.choose (completion_exists_line hne)
  mkLine_ax hne := Classical.choose_spec (completion_exists_line hne)
  exists_config := by
    obtain ⟨p₁, p₂, p₃, _, h₁₃, h₂₃, hnc⟩ := AffinePlane.exists_noncollinear (P := P) (L := L)
    obtain ⟨l₂, ⟨hp₂_l₂, hp₃_l₂⟩, -⟩ := AffinePlane.existsUnique_line (L := L) h₂₃
    obtain ⟨m₁₃, ⟨hp₁_m, hp₃_m⟩, -⟩ := AffinePlane.existsUnique_line (L := L) h₁₃
    obtain ⟨l₃, ⟨hp₂_l₃, hpar_l₃⟩, -⟩ := AffinePlane.existsUnique_parallel p₂ m₁₃
    have hdisj : ∀ q : P, ¬ (q ∈ m₁₃ ∧ q ∈ l₃) :=
      hpar_l₃.resolve_left fun e ↦ hnc ⟨m₁₃, hp₁_m, e ▸ hp₂_l₃, hp₃_m⟩
    exact ⟨Sum.inl p₁, Sum.inl p₂, Sum.inl p₃, none, some l₂, some l₃,
      fun h ↦ hnc ⟨l₂, h, hp₂_l₂, hp₃_l₂⟩, fun h ↦ hdisj p₁ ⟨hp₁_m, h⟩,
      by simp, hp₂_l₂, hp₂_l₃, by simp, hp₃_l₂, fun h ↦ hdisj p₃ ⟨hp₃_m, h⟩⟩

/-- Finite projective completions have the same order as the underlying affine plane. -/
theorem projectiveOrder_completion_eq {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [AffinePlane P L] :
    ProjectivePlane.order (CompletionPoint P L) (CompletionLine L) = AffinePlane.order P L := by
  obtain ⟨p, -⟩ := AffinePlane.exists_noncollinear (P := P) (L := L)
  have hlc : lineCount (CompletionLine L) (Sum.inl p : CompletionPoint P L) = lineCount L p :=
    Nat.card_congr
      ⟨fun m ↦ match m with | ⟨some l, hl⟩ => ⟨l, hl⟩, fun l ↦ ⟨some l.val, l.property⟩,
       fun m ↦ by rcases m with ⟨_ | l, hl⟩ <;> [cases hl; rfl], fun _ ↦ rfl⟩
  rw [ProjectivePlane.lineCount_eq (CompletionLine L) (Sum.inl p : CompletionPoint P L),
    AffinePlane.lineCount_eq p] at hlc
  exact Nat.add_right_cancel hlc

end ProjectiveCompletion

section CoordinateAffinePlane

/-- Projective plane on `ℙ K (Fin 3 → K)` over any field `K` without `[DecidableEq K]`. -/
@[instance_reducible]
noncomputable def ofField.projectivePlane (K : Type*) [Field K] :
    ProjectivePlane (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by classical exact inferInstance

/-- Standard line at infinity `[(0, 0, 1)]` in `ℙ K (Fin 3 → K)`. -/
def stdLineAtInfinity (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 0, 1] (by simp)

/-- Definitional unfolding of `Configuration.stdLineAtInfinity`. -/
lemma stdLineAtInfinity_def (K : Type*) [Field K] :
    stdLineAtInfinity K = Projectivization.mk K ![0, 0, 1] (by simp) := rfl

/-- `SetLike` instance for subtypes of `AffineSubspace K P`, providing canonical `Membership`. -/
instance instSetLikeAffineSubspaceSubtype (K : Type*) {V : Type*} (P : Type*) [Ring K]
    [AddCommGroup V] [Module K V] [AddTorsor V P] {pred : AffineSubspace K P → Prop} :
    SetLike {s : AffineSubspace K P // pred s} P := SetLike.instSubtype

/-- Line carrier of `1`-dimensional affine subspaces of `K × K`. -/
abbrev AffinePlaneLine (K : Type*) [Field K] : Type _ :=
  {s : AffineSubspace K (K × K) // Module.finrank K s.direction = 1}

/-- Membership in an `AffinePlaneLine K` reduces to membership in its underlying affine
subspace. -/
@[simp, grind =] lemma mem_affinePlaneLine_iff {K : Type*} [Field K] {p : K × K}
    {s : AffinePlaneLine K} : p ∈ s ↔ p ∈ s.val := Iff.rfl

section FieldHelpers

variable {K : Type*} [Field K]
private lemma dotProduct_fin3 (v w : Fin 3 → K) : v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma mem_stdLineAtInfinity_mk_iff {v : Fin 3 → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ stdLineAtInfinity K ↔ v 2 = 0 := by
  rw [ofField.mem_iff, stdLineAtInfinity, Projectivization.orthogonal_mk, dotProduct_fin3]; simp

private lemma ne_stdLineAtInfinity_mk_iff {v : Fin 3 → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ≠ stdLineAtInfinity K ↔ v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  rw [ne_eq, stdLineAtInfinity, Projectivization.mk_eq_mk_iff']
  refine ⟨fun h ↦ by_contra fun h01 ↦ ?_, ?_⟩
  · push Not at h01; exact h ⟨v 2, by ext i; fin_cases i <;> simp [h01.1, h01.2]⟩
  · rintro (h0 | h1) ⟨c, hc⟩
    · exact h0 (by simpa using (congr_fun hc 0).symm)
    · exact h1 (by simpa using (congr_fun hc 1).symm)

/-- Homogeneous embedding `(x, y) ↦ [(x, y, 1)]` into `ResidualPoint` outside `[(0, 0, 1)]`. -/
def coordToResidualPoint (p : K × K) :
    ResidualPoint (ℙ K (Fin 3 → K)) (stdLineAtInfinity K) :=
  ⟨Projectivization.mk K ![p.1, p.2, 1] (by intro h; have := congr_fun h 2; simp at this),
    by rw [mem_stdLineAtInfinity_mk_iff]; simp⟩

/-- Dehomogenization `[(x, y, z)] ↦ (z⁻¹ * x, z⁻¹ * y)` outside `[(0, 0, 1)]`. -/
def residualToCoordPoint
    (q : ResidualPoint (ℙ K (Fin 3 → K)) (stdLineAtInfinity K)) : K × K :=
  Projectivization.lift
    (fun v : {w : Fin 3 → K // w ≠ 0} ↦ ((v.val 2)⁻¹ * v.val 0, (v.val 2)⁻¹ * v.val 1))
    (by
      rintro ⟨a, ha⟩ ⟨b, _⟩ t h
      have ht : t ≠ 0 := by rintro rfl; exact ha (by simpa using h)
      have h0 : a 0 = t * b 0 := congr_fun h 0
      have h1 : a 1 = t * b 1 := congr_fun h 1
      have h2 : a 2 = t * b 2 := congr_fun h 2
      ext <;> dsimp <;> [rw [h0, h2]; rw [h1, h2]] <;> field_simp [ht])
    q.val

/-- Bijection between residual points outside `[(0, 0, 1)]` and `K × K`. -/
def residualCoordPointEquiv : ResidualPoint (ℙ K (Fin 3 → K)) (stdLineAtInfinity K) ≃ K × K :=
  ⟨residualToCoordPoint, coordToResidualPoint,
   by rintro ⟨q, hq⟩; ext1; induction q with | h v hv =>
      have hv2 : v 2 ≠ 0 := mt (mem_stdLineAtInfinity_mk_iff hv).mpr hq
      dsimp [coordToResidualPoint, residualToCoordPoint]; rw [Projectivization.mk_eq_mk_iff']
      exact ⟨(v 2)⁻¹, by ext i; fin_cases i <;> simp [inv_mul_cancel₀ hv2]⟩,
   fun p ↦ by ext <;> simp [residualToCoordPoint, coordToResidualPoint]⟩

/-- Applying `Configuration.residualCoordPointEquiv` evaluates `residualToCoordPoint`. -/
@[simp, grind =] lemma residualCoordPointEquiv_apply
    (q : ResidualPoint (ℙ K (Fin 3 → K)) (stdLineAtInfinity K)) :
    residualCoordPointEquiv q = residualToCoordPoint q := rfl

/-- Applying `Configuration.residualCoordPointEquiv.symm` evaluates `coordToResidualPoint`. -/
@[simp, grind =] lemma residualCoordPointEquiv_symm_apply (p : K × K) :
    residualCoordPointEquiv.symm p = coordToResidualPoint p := rfl

/-- Affine subspace `{p : K × K | [(p.1, p.2, 1)] ∈ l}` cut out by a projective line `l`. -/
def projToAffineSubspace (l : ℙ K (Fin 3 → K)) : AffineSubspace K (K × K) where
  carrier := {p : K × K | (coordToResidualPoint p).val ∈ l}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    induction l with | h w hw =>
    simp only [Set.mem_ofPred_eq, coordToResidualPoint, ofField.mem_iff,
      Projectivization.orthogonal_mk, dotProduct_fin3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul] at hp₁ hp₂ hp₃ ⊢
    change (c * (p₁.1 - p₂.1) + p₃.1) * w 0 + (c * (p₁.2 - p₂.2) + p₃.2) * w 1 + w 2 = 0
    linear_combination c * hp₁ - c * hp₂ + hp₃

/-- Membership in `Configuration.projToAffineSubspace l` reduces to projective incidence. -/
@[simp, grind =] lemma mem_projToAffineSubspace_iff {p : K × K} {l : ℙ K (Fin 3 → K)} :
    p ∈ projToAffineSubspace l ↔ (coordToResidualPoint p).val ∈ l := Iff.rfl

private lemma mem_projToAffineSubspace_mk {p : K × K} {w : Fin 3 → K} (hw : w ≠ 0) :
    p ∈ projToAffineSubspace (Projectivization.mk K w hw) ↔ p.1 * w 0 + p.2 * w 1 + w 2 = 0 := by
  rw [mem_projToAffineSubspace_iff, coordToResidualPoint, ofField.mem_iff,
    Projectivization.orthogonal_mk, dotProduct_fin3]; simp

private lemma direction_projToAffineSubspace_mk {w : Fin 3 → K} (hw : w ≠ 0)
    (hne : Projectivization.mk K w hw ≠ stdLineAtInfinity K) :
    (projToAffineSubspace (Projectivization.mk K w hw)).direction =
      Submodule.span K {((-w 1, w 0) : K × K)} := by
  have hw01 := (ne_stdLineAtInfinity_mk_iff hw).mp hne
  have hex : ∃ p₀ : K × K, p₀ ∈ projToAffineSubspace (Projectivization.mk K w hw) := by
    rcases hw01 with hw0 | hw1
    · exact ⟨(-(w 0)⁻¹ * w 2, 0), (mem_projToAffineSubspace_mk hw).mpr
        (by dsimp; field_simp [hw0]; ring)⟩
    · exact ⟨(0, -(w 1)⁻¹ * w 2), (mem_projToAffineSubspace_mk hw).mpr
        (by dsimp; field_simp [hw1]; ring)⟩
  obtain ⟨p₀, hp₀⟩ := hex
  have hp₀' := (mem_projToAffineSubspace_mk hw).mp hp₀
  ext v; rw [AffineSubspace.mem_direction_iff_eq_vsub_right hp₀, Submodule.mem_span_singleton]
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨c • (-w 1, w 0) + p₀,
    (mem_projToAffineSubspace_mk hw).mpr (by dsimp; linear_combination hp₀'), by simp [hc]⟩⟩
  rintro ⟨p, hp, rfl⟩
  have hdiff : (p.1 - p₀.1) * w 0 + (p.2 - p₀.2) * w 1 = 0 := by
    linear_combination (mem_projToAffineSubspace_mk hw).mp hp - hp₀'
  rcases hw01 with hw0 | hw1
  · refine ⟨(w 0)⁻¹ * (p.2 - p₀.2), ?_⟩
    ext <;> dsimp [vsub_eq_sub] <;> field_simp [hw0]; linear_combination -hdiff
  · refine ⟨-(w 1)⁻¹ * (p.1 - p₀.1), ?_⟩
    ext <;> dsimp [vsub_eq_sub] <;> field_simp [hw1]; linear_combination -hdiff

/-- Projective lines distinct from `[(0, 0, 1)]` cut out `1`-dimensional affine subspaces. -/
theorem finrank_direction_projToAffineSubspace {l : ℙ K (Fin 3 → K)}
    (hne : l ≠ stdLineAtInfinity K) :
    Module.finrank K (projToAffineSubspace l).direction = 1 := by
  induction l with | h w hw =>
  rw [direction_projToAffineSubspace_mk hw hne]
  refine finrank_span_singleton fun h0 ↦ ?_
  rcases Prod.mk.injEq _ _ _ _ ▸ h0 with ⟨h1, h2⟩
  exact ((ne_stdLineAtInfinity_mk_iff hw).mp hne).elim (· h2) (· (neg_eq_zero.mp h1))

/-- Restricting projective lines outside `[(0, 0, 1)]` to `K × K` is bijective onto
`AffinePlaneLine K`. -/
theorem projToAffineSubspace_bijective :
    Function.Bijective (fun l : ResidualLine (ℙ K (Fin 3 → K)) (stdLineAtInfinity K) ↦
      (⟨projToAffineSubspace l.val, finrank_direction_projToAffineSubspace l.property⟩ :
        AffinePlaneLine K)) := by
  let _ := ofField.projectivePlane K
  constructor
  · intro l₁ l₂ h
    have hsub : projToAffineSubspace l₁.val = projToAffineSubspace l₂.val := congrArg Subtype.val h
    have hmem_eq : ∀ q : ResidualPoint (ℙ K (Fin 3 → K)) (stdLineAtInfinity K),
        q ∈ l₁ → q ∈ l₂ := fun q hq ↦ by
      have h1 : residualCoordPointEquiv q ∈ projToAffineSubspace l₁.val := by
        rw [mem_projToAffineSubspace_iff, ← residualCoordPointEquiv_symm_apply,
          Equiv.symm_apply_apply]; exact hq
      rw [hsub, mem_projToAffineSubspace_iff, ← residualCoordPointEquiv_symm_apply,
        Equiv.symm_apply_apply] at h1
      exact h1
    obtain ⟨x, y, hxy, hx₁, hy₁⟩ := AffinePlane.exists_pair_mem_line l₁
    exact PartialLinear.eq_of_ne_point hxy hx₁ hy₁ (hmem_eq x hx₁) (hmem_eq y hy₁)
  · intro s
    have hs_ne_bot : s.val ≠ ⊥ := fun hbot ↦ by
      have hd := s.property; rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hd
      exact zero_ne_one hd
    obtain ⟨p₀, hp₀⟩ := (AffineSubspace.nonempty_iff_ne_bot s.val).mpr hs_ne_bot
    obtain ⟨⟨v, hv_mem⟩, hv₀, hv_span⟩ := finrank_eq_one_iff'.mp s.property
    have hdir : s.val.direction = Submodule.span K {v} := by
      ext x; rw [Submodule.mem_span_singleton]
      exact ⟨fun hx ↦ let ⟨c, hc⟩ := hv_span ⟨x, hx⟩; ⟨c, congrArg Subtype.val hc⟩,
        fun ⟨c, hc⟩ ↦ hc ▸ s.val.direction.smul_mem c hv_mem⟩
    let w : Fin 3 → K := ![v.2, -v.1, -(p₀.1 * v.2 - p₀.2 * v.1)]
    have hw01 : w 0 ≠ 0 ∨ w 1 ≠ 0 := by_contra fun h01 ↦ by
      push Not at h01; apply Subtype.coe_ne_coe.mpr hv₀
      ext <;> dsimp [w] at h01 <;> [exact neg_eq_zero.mp h01.2; exact h01.1]
    have hw : w ≠ 0 := fun h0 ↦
      hw01.elim (fun h ↦ h (congr_fun h0 0)) (fun h ↦ h (congr_fun h0 1))
    have hne := (ne_stdLineAtInfinity_mk_iff hw).mpr hw01
    refine ⟨⟨Projectivization.mk K w hw, hne⟩, Subtype.ext ?_⟩
    have hp₀_mem : p₀ ∈ projToAffineSubspace (Projectivization.mk K w hw) :=
      (mem_projToAffineSubspace_mk hw).mpr (by dsimp [w]; ring)
    refine AffineSubspace.ext_of_direction_eq ?_ ⟨p₀, hp₀_mem, hp₀⟩
    rw [direction_projToAffineSubspace_mk hw hne, hdir,
      show (-w 1, w 0) = v by ext <;> simp [w]]

end FieldHelpers

/-- Canonical isomorphism between the residual affine plane of `ℙ K (Fin 3 → K)` and `K × K`. -/
noncomputable def residualCoordPlaneIso (K : Type*) [Field K] :
    Iso (ResidualPoint (ℙ K (Fin 3 → K)) (stdLineAtInfinity K))
      (ResidualLine (ℙ K (Fin 3 → K)) (stdLineAtInfinity K))
      (K × K) (AffinePlaneLine K) where
  pointEquiv := residualCoordPointEquiv
  lineEquiv := Equiv.ofBijective _ projToAffineSubspace_bijective
  mem_iff' {p l} := by
    change residualCoordPointEquiv p ∈ projToAffineSubspace l.val ↔ p.val ∈ l.val
    rw [mem_projToAffineSubspace_iff, ← residualCoordPointEquiv_symm_apply, Equiv.symm_apply_apply]

/-- The point bijection of `Configuration.residualCoordPlaneIso K` is `residualCoordPointEquiv`. -/
@[simp, grind =] lemma residualCoordPlaneIso_pointEquiv (K : Type*) [Field K] :
    (residualCoordPlaneIso K).pointEquiv = residualCoordPointEquiv := rfl

/-- Underlying affine subspace of `(Configuration.residualCoordPlaneIso K).lineEquiv l`. -/
@[simp, grind =] lemma coe_residualCoordPlaneIso_lineEquiv (K : Type*) [Field K]
    (l : ResidualLine (ℙ K (Fin 3 → K)) (stdLineAtInfinity K)) :
    ((residualCoordPlaneIso K).lineEquiv l : AffineSubspace K (K × K)) =
      projToAffineSubspace l.val := rfl

/-- Over every field `K`, `(K × K, AffinePlaneLine K)` is a combinatorial affine plane. -/
instance instAffinePlaneCoord (K : Type*) [Field K] :
    AffinePlane (K × K) (AffinePlaneLine K) := by
  let _ := ofField.projectivePlane K; exact (residualCoordPlaneIso K).affinePlane

/-- Over any finite field `K`, `(K × K, AffinePlaneLine K)` has affine order `Nat.card K`. -/
theorem affineOrder_coord_eq_card (K : Type*) [Field K] [Finite K] :
    AffinePlane.order (K × K) (AffinePlaneLine K) = Nat.card K := by
  classical
  cases nonempty_fintype (ℙ K (Fin 3 → K))
  have hcard : Fintype.card (ℙ K (Fin 3 → K)) = Nat.card K ^ 2 + Nat.card K + 1 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)]
    simp [Finset.sum_range_succ]; ring
  have hpp := ProjectivePlane.card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))
  rw [hcard] at hpp
  have hord : ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) = Nat.card K := by
    nlinarith [ProjectivePlane.one_lt_order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))]
  rw [(residualCoordPlaneIso K).affineOrder_eq,
    affineOrder_residual_eq (stdLineAtInfinity K), hord]

/-- Over `ZMod 2`, the coordinate affine plane has `4` points. -/
theorem card_points_coord_zmodTwo : Nat.card (ZMod 2 × ZMod 2) = 4 := by simp

/-- Over `ZMod 2`, the coordinate affine plane has order `2`. -/
theorem affineOrder_coord_zmodTwo :
    AffinePlane.order (ZMod 2 × ZMod 2) (AffinePlaneLine (ZMod 2)) = 2 :=
  (affineOrder_coord_eq_card (ZMod 2)).trans (Nat.card_zmod 2)

/-- Over `ZMod 2`, the coordinate affine plane has `6` lines (`1`-dimensional affine subspaces). -/
theorem card_lines_coord_zmodTwo : Nat.card (AffinePlaneLine (ZMod 2)) = 6 := by
  have : Finite (AffinePlaneLine (ZMod 2)) :=
    Finite.of_equiv _ (residualCoordPlaneIso (ZMod 2)).lineEquiv
  rw [AffinePlane.card_lines_eq (ZMod 2 × ZMod 2) (AffinePlaneLine (ZMod 2)),
    affineOrder_coord_zmodTwo]

/-- `[Nontrivial]` positive and negative witness for `Configuration.Parallel` on
`(ZMod 4, ZModFourCycleLine)`: opposite lines `⟨0⟩` and `⟨2⟩` are distinct and parallel, while
adjacent lines `⟨0⟩` and `⟨1⟩` are not parallel. -/
theorem exists_parallel_and_not_parallel_zmodFourCycle :
    (⟨0⟩ : ZModFourCycleLine) ≠ ⟨2⟩ ∧
      Parallel (ZMod 4) (⟨0⟩ : ZModFourCycleLine) ⟨2⟩ ∧
      ¬ Parallel (ZMod 4) (⟨0⟩ : ZModFourCycleLine) ⟨1⟩ := by
  simp only [parallel_iff]
  decide

/-- `[Nontrivial]` negative witness: `(ZMod 7, FanoCyclicLine)` is not an affine plane. -/
theorem not_affinePlane_fanoCyclic : ¬ AffinePlane (ZMod 7) FanoCyclicLine := by
  intro h; let _ : AffinePlane (ZMod 7) FanoCyclicLine := h
  have hcard := AffinePlane.card_points_eq (ZMod 7) FanoCyclicLine
  have hlc := AffinePlane.lineCount_eq (L := FanoCyclicLine) (0 : ZMod 7)
  rw [CyclicLine.lineCount_eq fanoDiffSet 0] at hlc
  have hd : fanoDiffSet.card = 3 := by decide
  rw [Nat.card_zmod] at hcard
  have hord : AffinePlane.order (ZMod 7) FanoCyclicLine = 2 := by omega
  rw [hord] at hcard; omega

/-- `[Nontrivial]` negative witness: `(ZMod 4, ZModFourCycleLine)` is not an affine plane. -/
theorem not_affinePlane_zmodFourCycle : ¬ AffinePlane (ZMod 4) ZModFourCycleLine := fun h ↦ by
  obtain ⟨l, hl, -⟩ := @AffinePlane.existsUnique_line (ZMod 4) ZModFourCycleLine _ h 0 2 (by decide)
  exact card_zmodFourCycle_gt_bound.2 0 ⟨l, by simpa using hl⟩

end CoordinateAffinePlane

end Configuration

end
