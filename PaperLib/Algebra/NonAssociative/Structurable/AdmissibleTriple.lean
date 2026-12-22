module

public import PaperLib.Algebra.NonAssociative.Structurable

/-!
# Admissible Cubic Triples and Matrix Structurable Algebras

Over a commutative ring `F`, a *cubic triple* `CubicTriple F J J'` on a pair of `F`-modules
`(J, J')` consists of a bilinear trace form $T : J \times J' \to F$, symmetric bilinear cross
products $(\cdot \times \cdot) : J \times J \to J'$ and $(\cdot \times \cdot) : J' \times J' \to J$,
and trilinear norm forms $N : J \times J \times J \to F$ and $N' : J' \times J' \times J' \to F$.
When $2 \in F^\times$, the associated sharp operations are $j^{\#} = \tfrac{1}{2}(j \times j)$ and
$j'^{\#} = \tfrac{1}{2}(j' \times j')$. A cubic triple is *admissible* (`IsAdmissibleTriple`, when
$2, 6 \in F^\times$) if $T$ is nondegenerate on both sides, $T$ puts the cross products in duality
with the symmetric trilinear forms $N, N'$, both $N$ and $N'$ are nontrivial, and the adjoint
identities $(j^{\#})^{\#} = \tfrac{1}{6} N(j, j, j) j$ and
$(j'^{\#})^{\#} = \tfrac{1}{6} N'(j', j', j') j'$ hold.

Every cubic triple `t : CubicTriple F J J'` produces a $2 \times 2$ matrix algebra
`AdmissibleMatrix t` of matrices $\begin{pmatrix} a & j \\ j' & b \end{pmatrix}$ with
diagonal-exchange involution $\overline{\begin{pmatrix} a & j \\ j' & b \end{pmatrix}} =
\begin{pmatrix} b & j \\ j' & a \end{pmatrix}$, unital nonassociative ring structure, `StarRing`,
`Module F`, and matrix units `e11`, `e22`, `ofJ`, `ofJ'`. Over any commutative ring `R`, the
canonical one-dimensional Zorn triple `zornTriple R` ($T(j, j') = 3 j j'$, $j \times k = 2 j k$,
$N(j, k, l) = 6 j k l$) recovers Allison's 4-dimensional structurable matrix algebra `ZornMatrix R`
via the `R`-linear star-algebra equivalence `zornMatrixEquiv R`, transporting `IsStructurable` and
its separation properties (`¬ IsFlexible`, `¬ IsJordan`, `¬ IsAlternative`, non-commutativity).

## Main declarations

- `CubicTriple`, `CubicTriple.sharpJ`, `CubicTriple.sharpJ'`, `CubicTriple.sharpJ_add`,
  `CubicTriple.crossJ_eq_sharpJ_sub`, `CubicTriple.sharpJ'_add`,
  `CubicTriple.crossJ'_eq_sharpJ'_sub`
- `IsAdmissibleTriple`, `isAdmissibleTriple_iff`, `IsAdmissibleTriple.norm_symm_12`,
  `IsAdmissibleTriple.norm_symm_13`, `IsAdmissibleTriple.norm_cycle`,
  `IsAdmissibleTriple.crossJ_eq_of_traceForm_eq`, `IsAdmissibleTriple.crossJ'_eq_of_traceForm_eq`,
  `IsAdmissibleTriple.nontrivial_left`, `IsAdmissibleTriple.nontrivial_right`
- `AdmissibleMatrix`, `AdmissibleMatrix.instNonAssocRing`, `AdmissibleMatrix.instStarRing`,
  `AdmissibleMatrix.instIsLinearStar`, `AdmissibleMatrix.mem_hermitianSubmodule_iff`,
  `AdmissibleMatrix.mem_skewSubmodule_iff`, `AdmissibleMatrix.e11`, `AdmissibleMatrix.e22`,
  `AdmissibleMatrix.ofJ`, `AdmissibleMatrix.ofJ'`, `AdmissibleMatrix.eq_add_units`
- `isStructurable_of_linearEquiv`
- `zornTriple`, `isAdmissibleTriple_zornTriple`, `zornMatrixEquiv`, `zornMatrixEquiv_one`,
  `zornMatrixEquiv_mul`, `zornMatrixEquiv_star`, `instIsStructurableZornTriple`,
  `not_isFlexible_zornTriple`, `not_isJordan_zornTriple`, `not_isAlternative_zornTriple`,
  `not_commutative_zornTriple`
- `zeroTriple`, `not_isAdmissibleTriple_zeroTriple`, `zeroTriple_not_traceForm_nondeg_left`,
  `unitCubicTriple`, `not_isAdmissibleTriple_unitCubicTriple`, `exists_isAdmissibleTriple`,
  `exists_not_isAdmissibleTriple`

## References

* Ivan Kaygorodov, Elizaveta Okhapkina, *$δ$-derivations of semisimple finite-dimensional
  structurable algebras*, arXiv:1212.0618 (2012) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace StructurableAlgebra

open PaperLib.StructurableAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Cubic triples, sharp operations, and admissible triples -/

/-- A cubic triple `(T, N, N')` with symmetric bilinear cross products on a pair of `F`-modules
`(J, J')`, bundling the bilinear trace form $T : J \times J' \to F$, symmetric cross products
`crossJ : J × J → J'` and `crossJ' : J' × J' → J`, and trilinear forms $N, N'$. -/
@[ext] structure CubicTriple (F J J' : Type*) [CommRing F] [AddCommGroup J] [Module F J]
    [AddCommGroup J'] [Module F J'] where
  /-- Bilinear trace form $T : J \times J' \to F$. -/
  traceForm : J →ₗ[F] J' →ₗ[F] F
  /-- Symmetric bilinear cross product $j \times k \in J'$ on `J`. -/
  crossJ : J →ₗ[F] J →ₗ[F] J'
  /-- Symmetric bilinear cross product $j' \times k' \in J$ on `J'`. -/
  crossJ' : J' →ₗ[F] J' →ₗ[F] J
  /-- Trilinear norm form $N : J \times J \times J \to F$. -/
  norm : J →ₗ[F] J →ₗ[F] J →ₗ[F] F
  /-- Trilinear norm form $N' : J' \times J' \times J' \to F$. -/
  norm' : J' →ₗ[F] J' →ₗ[F] J' →ₗ[F] F
  /-- Symmetry of the cross product on `J`: $j \times k = k \times j$. -/
  crossJ_comm : ∀ j k : J, crossJ j k = crossJ k j
  /-- Symmetry of the cross product on `J'`: $j' \times k' = k' \times j'$. -/
  crossJ'_comm : ∀ j' k' : J', crossJ' j' k' = crossJ' k' j'

namespace CubicTriple

variable {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
  [AddCommGroup J'] [Module F J']

/-- The zero cubic triple `(0, 0, 0)` on `F`-modules `(J, J')`. -/
instance instZero : Zero (CubicTriple F J J') where
  zero :=
    { traceForm := 0
      crossJ := 0
      crossJ' := 0
      norm := 0
      norm' := 0
      crossJ_comm := fun _ _ ↦ rfl
      crossJ'_comm := fun _ _ ↦ rfl }

@[simp, grind =] theorem zero_traceForm : (0 : CubicTriple F J J').traceForm = 0 := rfl

@[simp, grind =] theorem zero_crossJ : (0 : CubicTriple F J J').crossJ = 0 := rfl

@[simp, grind =] theorem zero_crossJ' : (0 : CubicTriple F J J').crossJ' = 0 := rfl

@[simp, grind =] theorem zero_norm : (0 : CubicTriple F J J').norm = 0 := rfl

@[simp, grind =] theorem zero_norm' : (0 : CubicTriple F J J').norm' = 0 := rfl

section Sharp

variable [Invertible (2 : F)] (t : CubicTriple F J J')

/-- Sharp operation $j^{\#} = \tfrac{1}{2} (j \times j) \in J'$ associated to a cubic triple. -/
def sharpJ (j : J) : J' := ⅟(2 : F) • t.crossJ j j

/-- Unfolding identity for `CubicTriple.sharpJ`. -/
theorem sharpJ_def (j : J) : t.sharpJ j = ⅟(2 : F) • t.crossJ j j := rfl

/-- Sharp operation $j'^{\#} = \tfrac{1}{2} (j' \times j') \in J$ associated to a cubic triple. -/
def sharpJ' (j' : J') : J := ⅟(2 : F) • t.crossJ' j' j'

/-- Unfolding identity for `CubicTriple.sharpJ'`. -/
theorem sharpJ'_def (j' : J') : t.sharpJ' j' = ⅟(2 : F) • t.crossJ' j' j' := rfl

@[simp, grind =] theorem sharpJ_zero : t.sharpJ 0 = 0 := by
  simp [sharpJ_def]

@[simp, grind =] theorem sharpJ'_zero : t.sharpJ' 0 = 0 := by
  simp [sharpJ'_def]

@[simp, grind =] theorem sharpJ_neg (j : J) : t.sharpJ (-j) = t.sharpJ j := by
  simp [sharpJ_def]

@[simp, grind =] theorem sharpJ'_neg (j' : J') : t.sharpJ' (-j') = t.sharpJ' j' := by
  simp [sharpJ'_def]

@[simp, grind =] theorem sharpJ_smul (r : F) (j : J) :
    t.sharpJ (r • j) = (r ^ 2) • t.sharpJ j := by
  have h : t.crossJ (r • j) (r • j) = (r * r) • t.crossJ j j := by
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [sharpJ_def, sharpJ_def, h, smul_smul, smul_smul, sq, mul_comm]

@[simp, grind =] theorem sharpJ'_smul (r : F) (j' : J') :
    t.sharpJ' (r • j') = (r ^ 2) • t.sharpJ' j' := by
  have h : t.crossJ' (r • j') (r • j') = (r * r) • t.crossJ' j' j' := by
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [sharpJ'_def, sharpJ'_def, h, smul_smul, smul_smul, sq, mul_comm]

/-- Addition formula $(j + k)^{\#} = j^{\#} + j \times k + k^{\#}$ for `CubicTriple.sharpJ`. -/
theorem sharpJ_add (j k : J) : t.sharpJ (j + k) = t.sharpJ j + t.crossJ j k + t.sharpJ k := by
  have h2 : ⅟(2 : F) • (t.crossJ j k + t.crossJ j k) = t.crossJ j k := by
    rw [← two_smul F (t.crossJ j k), smul_smul, invOf_mul_self, one_smul]
  have hcross : t.crossJ (j + k) (j + k) =
      t.crossJ j j + (t.crossJ j k + t.crossJ j k) + t.crossJ k k := by
    simp only [map_add, LinearMap.add_apply, t.crossJ_comm k j]
    abel
  rw [sharpJ_def, hcross, smul_add, smul_add, h2, ← sharpJ_def, ← sharpJ_def]

/-- Addition formula $(j' + k')^{\#} = j'^{\#} + j' \times k' + k'^{\#}$ for
`CubicTriple.sharpJ'`. -/
theorem sharpJ'_add (j' k' : J') :
    t.sharpJ' (j' + k') = t.sharpJ' j' + t.crossJ' j' k' + t.sharpJ' k' := by
  have h2 : ⅟(2 : F) • (t.crossJ' j' k' + t.crossJ' j' k') = t.crossJ' j' k' := by
    rw [← two_smul F (t.crossJ' j' k'), smul_smul, invOf_mul_self, one_smul]
  have hcross : t.crossJ' (j' + k') (j' + k') =
      t.crossJ' j' j' + (t.crossJ' j' k' + t.crossJ' j' k') + t.crossJ' k' k' := by
    simp only [map_add, LinearMap.add_apply, t.crossJ'_comm k' j']
    abel
  rw [sharpJ'_def, hcross, smul_add, smul_add, h2, ← sharpJ'_def, ← sharpJ'_def]

/-- Polarization identity $j \times k = (j + k)^{\#} - j^{\#} - k^{\#}$. -/
theorem crossJ_eq_sharpJ_sub (j k : J) :
    t.crossJ j k = t.sharpJ (j + k) - t.sharpJ j - t.sharpJ k := by
  rw [sharpJ_add]; abel

/-- Polarization identity $j' \times k' = (j' + k')^{\#} - j'^{\#} - k'^{\#}$. -/
theorem crossJ'_eq_sharpJ'_sub (j' k' : J') :
    t.crossJ' j' k' = t.sharpJ' (j' + k') - t.sharpJ' j' - t.sharpJ' k' := by
  rw [sharpJ'_add]; abel

end Sharp

end CubicTriple

/-- Predicate asserting that a cubic triple `t : CubicTriple F J J'` is *admissible* in the sense
of Allison: `T` is nondegenerate on both sides, `T` relates `crossJ`/`crossJ'` to the symmetric
trilinear forms `N`/`N'`, both `N` and `N'` are nontrivial, and the cubic adjoint identities
$(j^{\#})^{\#} = \tfrac{1}{6} N(j, j, j) j$ and $(j'^{\#})^{\#} = \tfrac{1}{6} N'(j', j', j') j'$
hold. -/
structure IsAdmissibleTriple {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
    [AddCommGroup J'] [Module F J'] [Invertible (2 : F)] [Invertible (6 : F)]
    (t : CubicTriple F J J') : Prop where
  /-- Left nondegeneracy of the trace form `T`. -/
  traceForm_nondeg_left : ∀ j : J, (∀ j' : J', t.traceForm j j' = 0) → j = 0
  /-- Right nondegeneracy of the trace form `T`. -/
  traceForm_nondeg_right : ∀ j' : J', (∀ j : J, t.traceForm j j' = 0) → j' = 0
  /-- Duality $T(l, j \times k) = N(j, k, l)$. -/
  traceForm_crossJ : ∀ j k l : J, t.traceForm l (t.crossJ j k) = t.norm j k l
  /-- Duality $T(j' \times k', l') = N'(j', k', l')$. -/
  traceForm_crossJ' : ∀ j' k' l' : J', t.traceForm (t.crossJ' j' k') l' = t.norm' j' k' l'
  /-- Symmetry of the trilinear norm `N` in its last two arguments. -/
  norm_symm_23 : ∀ j k l : J, t.norm j k l = t.norm j l k
  /-- Symmetry of the trilinear norm `N'` in its last two arguments. -/
  norm'_symm_23 : ∀ j' k' l' : J', t.norm' j' k' l' = t.norm' j' l' k'
  /-- Nontriviality of the trilinear norm `N`. -/
  norm_nontrivial : ∃ j k l : J, t.norm j k l ≠ 0
  /-- Nontriviality of the trilinear norm `N'`. -/
  norm'_nontrivial : ∃ j' k' l' : J', t.norm' j' k' l' ≠ 0
  /-- Cubic adjoint identity $(j^{\#})^{\#} = \tfrac{1}{6} N(j, j, j) j$. -/
  adjoint_J : ∀ j : J, t.sharpJ' (t.sharpJ j) = ⅟(6 : F) • (t.norm j j j • j)
  /-- Cubic adjoint identity $(j'^{\#})^{\#} = \tfrac{1}{6} N'(j', j', j') j'$. -/
  adjoint_J' : ∀ j' : J', t.sharpJ (t.sharpJ' j') = ⅟(6 : F) • (t.norm' j' j' j' • j')

/-- Characterization of `IsAdmissibleTriple t` by its ten defining axioms. -/
theorem isAdmissibleTriple_iff {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
    [AddCommGroup J'] [Module F J'] [Invertible (2 : F)] [Invertible (6 : F)]
    (t : CubicTriple F J J') :
    IsAdmissibleTriple t ↔
      (∀ j : J, (∀ j' : J', t.traceForm j j' = 0) → j = 0) ∧
      (∀ j' : J', (∀ j : J, t.traceForm j j' = 0) → j' = 0) ∧
      (∀ j k l : J, t.traceForm l (t.crossJ j k) = t.norm j k l) ∧
      (∀ j' k' l' : J', t.traceForm (t.crossJ' j' k') l' = t.norm' j' k' l') ∧
      (∀ j k l : J, t.norm j k l = t.norm j l k) ∧
      (∀ j' k' l' : J', t.norm' j' k' l' = t.norm' j' l' k') ∧
      (∃ j k l : J, t.norm j k l ≠ 0) ∧
      (∃ j' k' l' : J', t.norm' j' k' l' ≠ 0) ∧
      (∀ j : J, t.sharpJ' (t.sharpJ j) = ⅟(6 : F) • (t.norm j j j • j)) ∧
      (∀ j' : J', t.sharpJ (t.sharpJ' j') = ⅟(6 : F) • (t.norm' j' j' j' • j')) :=
  ⟨fun h ↦ ⟨h.traceForm_nondeg_left, h.traceForm_nondeg_right, h.traceForm_crossJ,
      h.traceForm_crossJ', h.norm_symm_23, h.norm'_symm_23, h.norm_nontrivial, h.norm'_nontrivial,
          h.adjoint_J, h.adjoint_J'⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

namespace IsAdmissibleTriple

variable {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
  [AddCommGroup J'] [Module F J'] [Invertible (2 : F)] [Invertible (6 : F)]
  {t : CubicTriple F J J'}

/-- Symmetry of `N` in its first two arguments: $N(j, k, l) = N(k, j, l)$. -/
theorem norm_symm_12 (ht : IsAdmissibleTriple t) (j k l : J) : t.norm j k l = t.norm k j l := by
  rw [← ht.traceForm_crossJ, t.crossJ_comm j k, ht.traceForm_crossJ]

/-- Symmetry of `N` in its outer arguments: $N(j, k, l) = N(l, k, j)$. -/
theorem norm_symm_13 (ht : IsAdmissibleTriple t) (j k l : J) : t.norm j k l = t.norm l k j := by
  rw [ht.norm_symm_12, ht.norm_symm_23, ht.norm_symm_12]

/-- Cyclic symmetry of `N`: $N(j, k, l) = N(k, l, j)$. -/
theorem norm_cycle (ht : IsAdmissibleTriple t) (j k l : J) : t.norm j k l = t.norm k l j := by
  rw [ht.norm_symm_12, ht.norm_symm_23]

/-- Cyclic invariance of $T(l, j \times k) = T(j, k \times l)$. -/
theorem traceForm_crossJ_cycle (ht : IsAdmissibleTriple t) (j k l : J) :
    t.traceForm l (t.crossJ j k) = t.traceForm j (t.crossJ k l) := by
  rw [ht.traceForm_crossJ, ht.traceForm_crossJ, ht.norm_cycle]

/-- Symmetry of `N'` in its first two arguments: $N'(j', k', l') = N'(k', j', l')$. -/
theorem norm'_symm_12 (ht : IsAdmissibleTriple t) (j' k' l' : J') :
    t.norm' j' k' l' = t.norm' k' j' l' := by
  rw [← ht.traceForm_crossJ', t.crossJ'_comm j' k', ht.traceForm_crossJ']

/-- Symmetry of `N'` in its outer arguments: $N'(j', k', l') = N'(l', k', j')$. -/
theorem norm'_symm_13 (ht : IsAdmissibleTriple t) (j' k' l' : J') :
    t.norm' j' k' l' = t.norm' l' k' j' := by
  rw [ht.norm'_symm_12, ht.norm'_symm_23, ht.norm'_symm_12]

/-- Cyclic symmetry of `N'`: $N'(j', k', l') = N'(k', l', j')$. -/
theorem norm'_cycle (ht : IsAdmissibleTriple t) (j' k' l' : J') :
    t.norm' j' k' l' = t.norm' k' l' j' := by
  rw [ht.norm'_symm_12, ht.norm'_symm_23]

/-- Cyclic invariance of $T(j' \times k', l') = T(k' \times l', j')$. -/
theorem traceForm_crossJ'_cycle (ht : IsAdmissibleTriple t) (j' k' l' : J') :
    t.traceForm (t.crossJ' j' k') l' = t.traceForm (t.crossJ' k' l') j' := by
  rw [ht.traceForm_crossJ', ht.traceForm_crossJ', ht.norm'_cycle]

/-- Trace-sharp duality $T(l, j^{\#}) = \tfrac{1}{2} N(j, j, l)$. -/
theorem traceForm_sharpJ (ht : IsAdmissibleTriple t) (j l : J) :
    t.traceForm l (t.sharpJ j) = ⅟(2 : F) * t.norm j j l := by
  rw [CubicTriple.sharpJ_def, map_smul, smul_eq_mul, ht.traceForm_crossJ]

/-- Trace-sharp duality $T(j'^{\#}, l') = \tfrac{1}{2} N'(j', j', l')$. -/
theorem traceForm_sharpJ' (ht : IsAdmissibleTriple t) (j' l' : J') :
    t.traceForm (t.sharpJ' j') l' = ⅟(2 : F) * t.norm' j' j' l' := by
  rw [CubicTriple.sharpJ'_def, map_smul, LinearMap.smul_apply, smul_eq_mul, ht.traceForm_crossJ']

/-- Uniqueness of the cross product `j × k` from nondegeneracy of `T`. -/
theorem crossJ_eq_of_traceForm_eq (ht : IsAdmissibleTriple t) {j k : J} {u' : J'}
    (h : ∀ l : J, t.traceForm l u' = t.norm j k l) : u' = t.crossJ j k := by
  apply sub_eq_zero.mp
  apply ht.traceForm_nondeg_right
  intro l
  rw [map_sub, h l, ht.traceForm_crossJ, sub_self]

/-- Uniqueness of the cross product `j' × k'` from nondegeneracy of `T`. -/
theorem crossJ'_eq_of_traceForm_eq (ht : IsAdmissibleTriple t) {j' k' : J'} {u : J}
    (h : ∀ l' : J', t.traceForm u l' = t.norm' j' k' l') : u = t.crossJ' j' k' := by
  apply sub_eq_zero.mp
  apply ht.traceForm_nondeg_left
  intro l'
  rw [map_sub, LinearMap.sub_apply, h l', ht.traceForm_crossJ', sub_self]

/-- Nontriviality of `J` forced by `norm_nontrivial`. -/
theorem nontrivial_left (ht : IsAdmissibleTriple t) : Nontrivial J := by
  rcases ht.norm_nontrivial with ⟨j, k, l, hne⟩
  refine ⟨⟨j, 0, fun hj ↦ hne ?_⟩⟩
  simp [hj]

/-- Nontriviality of `J'` forced by `norm'_nontrivial`. -/
theorem nontrivial_right (ht : IsAdmissibleTriple t) : Nontrivial J' := by
  rcases ht.norm'_nontrivial with ⟨j', k', l', hne⟩
  refine ⟨⟨j', 0, fun hj' ↦ hne ?_⟩⟩
  simp [hj']

/-- Nontriviality of the base ring `F` forced by `norm_nontrivial`. -/
theorem nontrivial_ring (ht : IsAdmissibleTriple t) : Nontrivial F := by
  rcases ht.norm_nontrivial with ⟨j, k, l, hne⟩
  exact ⟨⟨t.norm j k l, 0, hne⟩⟩

end IsAdmissibleTriple

/-- The zero cubic triple on any modules `(J, J')` is never admissible. -/
theorem not_isAdmissibleTriple_zero {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
    [AddCommGroup J'] [Module F J'] [Invertible (2 : F)] [Invertible (6 : F)] :
    ¬ IsAdmissibleTriple (0 : CubicTriple F J J') := by
  intro h
  rcases h.norm_nontrivial with ⟨j, k, l, hne⟩
  exact hne rfl

/-! ### 2. The matrix algebra `AdmissibleMatrix t` and matrix units -/

/-- The matrix algebra $A(t) = \left\{\begin{pmatrix} a & j \\ j' & b \end{pmatrix} : a, b \in F,\;
j \in J,\; j' \in J'\right\}$ attached to a cubic triple `t : CubicTriple F J J'`, with Allison's
multiplication and diagonal-exchange involution. -/
@[ext] structure AdmissibleMatrix {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
    [AddCommGroup J'] [Module F J'] (t : CubicTriple F J J') where
  /-- Upper-left diagonal scalar entry $\alpha \in F$. -/
  a : F
  /-- Upper-right off-diagonal entry $j \in J$. -/
  j : J
  /-- Lower-left off-diagonal entry $j' \in J'$. -/
  j' : J'
  /-- Lower-right diagonal scalar entry $\beta \in F$. -/
  b : F

namespace AdmissibleMatrix

variable {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
  [AddCommGroup J'] [Module F J'] {t : CubicTriple F J J'}

/-- Zero matrix `⟨0, 0, 0, 0⟩` in `AdmissibleMatrix t`. -/
instance instZero : Zero (AdmissibleMatrix t) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Identity matrix `⟨1, 0, 0, 1⟩` in `AdmissibleMatrix t`. -/
instance instOne : One (AdmissibleMatrix t) := ⟨⟨1, 0, 0, 1⟩⟩

/-- Componentwise addition on `AdmissibleMatrix t`. -/
instance instAdd : Add (AdmissibleMatrix t) :=
  ⟨fun x y ↦ ⟨x.a + y.a, x.j + y.j, x.j' + y.j', x.b + y.b⟩⟩

/-- Componentwise negation on `AdmissibleMatrix t`. -/
instance instNeg : Neg (AdmissibleMatrix t) := ⟨fun x ↦ ⟨-x.a, -x.j, -x.j', -x.b⟩⟩

/-- Componentwise subtraction on `AdmissibleMatrix t`. -/
instance instSub : Sub (AdmissibleMatrix t) :=
  ⟨fun x y ↦ ⟨x.a - y.a, x.j - y.j, x.j' - y.j', x.b - y.b⟩⟩

/-- Componentwise scalar action on `AdmissibleMatrix t`. -/
instance instSMul {S : Type*} [SMul S F] [SMul S J] [SMul S J'] :
    SMul S (AdmissibleMatrix t) :=
  ⟨fun s x ↦ ⟨s • x.a, s • x.j, s • x.j', s • x.b⟩⟩

/-- Allison's matrix multiplication on `AdmissibleMatrix t`. -/
instance instMul : Mul (AdmissibleMatrix t) :=
  ⟨fun x y ↦
    { a := x.a * y.a + t.traceForm x.j y.j'
      j := x.a • y.j + y.b • x.j + t.crossJ' x.j' y.j'
      j' := y.a • x.j' + x.b • y.j' + t.crossJ x.j y.j
      b := t.traceForm y.j x.j' + x.b * y.b }⟩

/-- Diagonal-exchange involution $\overline{\begin{pmatrix} a & j \\ j' & b \end{pmatrix}} =
\begin{pmatrix} b & j \\ j' & a \end{pmatrix}$ on `AdmissibleMatrix t`. -/
instance instStar : Star (AdmissibleMatrix t) := ⟨fun x ↦ ⟨x.b, x.j, x.j', x.a⟩⟩

@[simp, grind =] theorem zero_a : (0 : AdmissibleMatrix t).a = 0 := rfl

@[simp, grind =] theorem zero_j : (0 : AdmissibleMatrix t).j = 0 := rfl

@[simp, grind =] theorem zero_j' : (0 : AdmissibleMatrix t).j' = 0 := rfl

@[simp, grind =] theorem zero_b : (0 : AdmissibleMatrix t).b = 0 := rfl

@[simp, grind =] theorem one_a : (1 : AdmissibleMatrix t).a = 1 := rfl

@[simp, grind =] theorem one_j : (1 : AdmissibleMatrix t).j = 0 := rfl

@[simp, grind =] theorem one_j' : (1 : AdmissibleMatrix t).j' = 0 := rfl

@[simp, grind =] theorem one_b : (1 : AdmissibleMatrix t).b = 1 := rfl

@[simp, grind =] theorem add_a (x y : AdmissibleMatrix t) : (x + y).a = x.a + y.a := rfl

@[simp, grind =] theorem add_j (x y : AdmissibleMatrix t) : (x + y).j = x.j + y.j := rfl

@[simp, grind =] theorem add_j' (x y : AdmissibleMatrix t) : (x + y).j' = x.j' + y.j' := rfl

@[simp, grind =] theorem add_b (x y : AdmissibleMatrix t) : (x + y).b = x.b + y.b := rfl

@[simp, grind =] theorem neg_a (x : AdmissibleMatrix t) : (-x).a = -x.a := rfl

@[simp, grind =] theorem neg_j (x : AdmissibleMatrix t) : (-x).j = -x.j := rfl

@[simp, grind =] theorem neg_j' (x : AdmissibleMatrix t) : (-x).j' = -x.j' := rfl

@[simp, grind =] theorem neg_b (x : AdmissibleMatrix t) : (-x).b = -x.b := rfl

@[simp, grind =] theorem sub_a (x y : AdmissibleMatrix t) : (x - y).a = x.a - y.a := rfl

@[simp, grind =] theorem sub_j (x y : AdmissibleMatrix t) : (x - y).j = x.j - y.j := rfl

@[simp, grind =] theorem sub_j' (x y : AdmissibleMatrix t) : (x - y).j' = x.j' - y.j' := rfl

@[simp, grind =] theorem sub_b (x y : AdmissibleMatrix t) : (x - y).b = x.b - y.b := rfl

@[simp, grind =] theorem smul_a {S : Type*} [SMul S F] [SMul S J] [SMul S J'] (s : S)
    (x : AdmissibleMatrix t) : (s • x).a = s • x.a := rfl

@[simp, grind =] theorem smul_j {S : Type*} [SMul S F] [SMul S J] [SMul S J'] (s : S)
    (x : AdmissibleMatrix t) : (s • x).j = s • x.j := rfl

@[simp, grind =] theorem smul_j' {S : Type*} [SMul S F] [SMul S J] [SMul S J'] (s : S)
    (x : AdmissibleMatrix t) : (s • x).j' = s • x.j' := rfl

@[simp, grind =] theorem smul_b {S : Type*} [SMul S F] [SMul S J] [SMul S J'] (s : S)
    (x : AdmissibleMatrix t) : (s • x).b = s • x.b := rfl

@[simp, grind =] theorem mul_a (x y : AdmissibleMatrix t) :
    (x * y).a = x.a * y.a + t.traceForm x.j y.j' := rfl

@[simp, grind =] theorem mul_j (x y : AdmissibleMatrix t) :
    (x * y).j = x.a • y.j + y.b • x.j + t.crossJ' x.j' y.j' := rfl

@[simp, grind =] theorem mul_j' (x y : AdmissibleMatrix t) :
    (x * y).j' = y.a • x.j' + x.b • y.j' + t.crossJ x.j y.j := rfl

@[simp, grind =] theorem mul_b (x y : AdmissibleMatrix t) :
    (x * y).b = t.traceForm y.j x.j' + x.b * y.b := rfl

@[simp, grind =] theorem star_a (x : AdmissibleMatrix t) : (star x).a = x.b := rfl

@[simp, grind =] theorem star_j (x : AdmissibleMatrix t) : (star x).j = x.j := rfl

@[simp, grind =] theorem star_j' (x : AdmissibleMatrix t) : (star x).j' = x.j' := rfl

@[simp, grind =] theorem star_b (x : AdmissibleMatrix t) : (star x).b = x.a := rfl

/-- Componentwise additive group structure on `AdmissibleMatrix t`. -/
instance instAddCommGroup : AddCommGroup (AdmissibleMatrix t) :=
  Function.Injective.addCommGroup
    (fun x : AdmissibleMatrix t ↦ ((x.a, x.j), (x.j', x.b)))
    (fun _ _ h ↦ AdmissibleMatrix.ext
      (congrArg (fun p ↦ p.1.1) h) (congrArg (fun p ↦ p.1.2) h)
      (congrArg (fun p ↦ p.2.1) h) (congrArg (fun p ↦ p.2.2) h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Unital nonassociative ring structure on `AdmissibleMatrix t`. -/
instance instNonAssocRing : NonAssocRing (AdmissibleMatrix t) where
  left_distrib _ _ _ := by
    ext
    · simp only [mul_a, add_a, add_j', map_add]; ring
    · simp only [mul_j, add_j, add_b, add_j', map_add]; module
    · simp only [mul_j', add_a, add_j', add_j, map_add]; module
    · simp only [mul_b, add_j, add_b, map_add, LinearMap.add_apply]; ring
  right_distrib _ _ _ := by
    ext
    · simp only [mul_a, add_a, add_j, map_add, LinearMap.add_apply]; ring
    · simp only [mul_j, add_a, add_j, add_j', map_add, LinearMap.add_apply]; module
    · simp only [mul_j', add_j', add_b, add_j, map_add, LinearMap.add_apply]; module
    · simp only [mul_b, add_j', add_b, map_add]; ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp

/-- Diagonal-exchange involution as a `StarRing` on `AdmissibleMatrix t`. -/
instance instStarRing : StarRing (AdmissibleMatrix t) where
  star_involutive _ := AdmissibleMatrix.ext rfl rfl rfl rfl
  star_mul x y := by
    ext
    · simp only [star_a, mul_b, mul_a, star_j, star_j']; ring
    · simp only [star_j, mul_j, star_a, star_b, star_j', t.crossJ'_comm y.j' x.j']; abel
    · simp only [star_j', mul_j', star_a, star_b, star_j, t.crossJ_comm y.j x.j]; abel
    · simp only [star_b, mul_a, mul_b, star_j, star_j']; ring
  star_add _ _ := AdmissibleMatrix.ext rfl rfl rfl rfl

/-- Componentwise `F`-module structure on `AdmissibleMatrix t`. -/
instance instModule : Module F (AdmissibleMatrix t) :=
  Function.Injective.module F
    ⟨⟨fun x : AdmissibleMatrix t ↦ ((x.a, x.j), (x.j', x.b)), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ AdmissibleMatrix.ext
      (congrArg (fun p ↦ p.1.1) h) (congrArg (fun p ↦ p.1.2) h)
      (congrArg (fun p ↦ p.2.1) h) (congrArg (fun p ↦ p.2.2) h))
    (fun _ _ ↦ rfl)

/-- Scalar multiplication commutes with multiplication in `AdmissibleMatrix t`. -/
instance instSMulCommClass : SMulCommClass F (AdmissibleMatrix t) (AdmissibleMatrix t) where
  smul_comm r x y := by
    ext
    · simp only [mul_a, smul_a, smul_j', smul_eq_mul, map_smul]; ring
    · simp only [mul_j, smul_j, smul_b, smul_j', smul_eq_mul, map_smul, smul_add, smul_smul]
      rw [mul_comm r x.a]
    · simp only [mul_j', smul_a, smul_j', smul_j, smul_eq_mul, map_smul, smul_add, smul_smul]
      rw [mul_comm r x.b]
    · simp only [mul_b, smul_j, smul_b, smul_eq_mul, map_smul, LinearMap.smul_apply]; ring

/-- Scalar multiplication forms a scalar tower on `AdmissibleMatrix t`. -/
instance instIsScalarTower : IsScalarTower F (AdmissibleMatrix t) (AdmissibleMatrix t) where
  smul_assoc r x y := by
    ext
    · simp only [mul_a, smul_a, smul_j, smul_eq_mul, map_smul, LinearMap.smul_apply]; ring
    · simp only [mul_j, smul_a, smul_j, smul_j', smul_eq_mul, map_smul, LinearMap.smul_apply,
        smul_add, smul_smul]
      rw [mul_comm r y.b]
    · simp only [mul_j', smul_j', smul_b, smul_j, smul_eq_mul, map_smul, LinearMap.smul_apply,
        smul_add, smul_smul]
      rw [mul_comm r y.a]
    · simp only [mul_b, smul_j', smul_b, smul_eq_mul, map_smul]; ring

/-- `F`-linearity of `star` on `AdmissibleMatrix t`. -/
instance instIsLinearStar : IsLinearStar F (AdmissibleMatrix t) :=
  ⟨fun _ _ ↦ AdmissibleMatrix.ext rfl rfl rfl rfl⟩

/-- `AdmissibleMatrix t` is nontrivial whenever `F` is nontrivial. -/
instance instNontrivial [Nontrivial F] : Nontrivial (AdmissibleMatrix t) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg AdmissibleMatrix.a h)⟩⟩

/-- An element of `AdmissibleMatrix t` is hermitian iff its diagonal entries agree: $a = b$. -/
@[grind =] theorem mem_hermitianSubmodule_iff (x : AdmissibleMatrix t) :
    x ∈ hermitianSubmodule F (AdmissibleMatrix t) ↔ x.a = x.b := by
  rw [PaperLib.StructurableAlgebra.mem_hermitianSubmodule_iff]
  constructor
  · intro h; exact congrArg AdmissibleMatrix.b h
  · intro h; ext <;> simp [h]

/-- When $2 \in F^\times$, an element of `AdmissibleMatrix t` is skew-hermitian iff $b = -a$ and
both off-diagonal entries vanish ($j = 0$, $j' = 0$). -/
@[grind =] theorem mem_skewSubmodule_iff [Invertible (2 : F)] (x : AdmissibleMatrix t) :
    x ∈ skewSubmodule F (AdmissibleMatrix t) ↔ x.b = -x.a ∧ x.j = 0 ∧ x.j' = 0 := by
  rw [PaperLib.StructurableAlgebra.mem_skewSubmodule_iff]
  constructor
  · intro h
    have hb : x.b = -x.a := congrArg AdmissibleMatrix.a h
    have hj : x.j = -x.j := congrArg AdmissibleMatrix.j h
    have hj' : x.j' = -x.j' := congrArg AdmissibleMatrix.j' h
    have hj0 : x.j = 0 := by
      have h2 : (2 : F) • x.j = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hj
      simpa [smul_smul, invOf_mul_self] using congrArg (⅟(2 : F) • ·) h2
    have hj'0 : x.j' = 0 := by
      have h2 : (2 : F) • x.j' = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hj'
      simpa [smul_smul, invOf_mul_self] using congrArg (⅟(2 : F) • ·) h2
    exact ⟨hb, hj0, hj'0⟩
  · rintro ⟨hb, hj, hj'⟩
    ext
    · exact hb
    · simp [hj]
    · simp [hj']
    · simp [hb]

section MatrixUnits

variable (t : CubicTriple F J J')

/-- Upper-left diagonal idempotent $e_{11} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$. -/
def e11 : AdmissibleMatrix t := ⟨1, 0, 0, 0⟩

/-- Lower-right diagonal idempotent $e_{22} = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$. -/
def e22 : AdmissibleMatrix t := ⟨0, 0, 0, 1⟩

/-- Upper-right embedding $j \mapsto \begin{pmatrix} 0 & j \\ 0 & 0 \end{pmatrix}$. -/
def ofJ (j : J) : AdmissibleMatrix t := ⟨0, j, 0, 0⟩

/-- Lower-left embedding $j' \mapsto \begin{pmatrix} 0 & 0 \\ j' & 0 \end{pmatrix}$. -/
def ofJ' (j' : J') : AdmissibleMatrix t := ⟨0, 0, j', 0⟩

/-- Unfolding identity for `AdmissibleMatrix.e11`. -/
theorem e11_def : e11 t = ⟨1, 0, 0, 0⟩ := rfl

/-- Unfolding identity for `AdmissibleMatrix.e22`. -/
theorem e22_def : e22 t = ⟨0, 0, 0, 1⟩ := rfl

/-- Unfolding identity for `AdmissibleMatrix.ofJ`. -/
theorem ofJ_def (j : J) : ofJ t j = ⟨0, j, 0, 0⟩ := rfl

/-- Unfolding identity for `AdmissibleMatrix.ofJ'`. -/
theorem ofJ'_def (j' : J') : ofJ' t j' = ⟨0, 0, j', 0⟩ := rfl

@[simp, grind =] theorem e11_a : (e11 t).a = 1 := rfl

@[simp, grind =] theorem e11_j : (e11 t).j = 0 := rfl

@[simp, grind =] theorem e11_j' : (e11 t).j' = 0 := rfl

@[simp, grind =] theorem e11_b : (e11 t).b = 0 := rfl

@[simp, grind =] theorem e22_a : (e22 t).a = 0 := rfl

@[simp, grind =] theorem e22_j : (e22 t).j = 0 := rfl

@[simp, grind =] theorem e22_j' : (e22 t).j' = 0 := rfl

@[simp, grind =] theorem e22_b : (e22 t).b = 1 := rfl

@[simp, grind =] theorem ofJ_a (j : J) : (ofJ t j).a = 0 := rfl

@[simp, grind =] theorem ofJ_j (j : J) : (ofJ t j).j = j := rfl

@[simp, grind =] theorem ofJ_j' (j : J) : (ofJ t j).j' = 0 := rfl

@[simp, grind =] theorem ofJ_b (j : J) : (ofJ t j).b = 0 := rfl

@[simp, grind =] theorem ofJ'_a (j' : J') : (ofJ' t j').a = 0 := rfl

@[simp, grind =] theorem ofJ'_j (j' : J') : (ofJ' t j').j = 0 := rfl

@[simp, grind =] theorem ofJ'_j' (j' : J') : (ofJ' t j').j' = j' := rfl

@[simp, grind =] theorem ofJ'_b (j' : J') : (ofJ' t j').b = 0 := rfl

@[simp] theorem ofJ_zero : ofJ t 0 = 0 := rfl

@[simp] theorem ofJ_add (j k : J) : ofJ t (j + k) = ofJ t j + ofJ t k := by ext <;> simp

@[simp] theorem ofJ_neg (j : J) : ofJ t (-j) = -ofJ t j := by ext <;> simp

@[simp] theorem ofJ_sub (j k : J) : ofJ t (j - k) = ofJ t j - ofJ t k := by ext <;> simp

@[simp] theorem ofJ_smul (r : F) (j : J) : ofJ t (r • j) = r • ofJ t j := by ext <;> simp

@[simp] theorem ofJ'_zero : ofJ' t 0 = 0 := rfl

@[simp] theorem ofJ'_add (j' k' : J') : ofJ' t (j' + k') = ofJ' t j' + ofJ' t k' := by ext <;> simp

@[simp] theorem ofJ'_neg (j' : J') : ofJ' t (-j') = -ofJ' t j' := by ext <;> simp

@[simp] theorem ofJ'_sub (j' k' : J') : ofJ' t (j' - k') = ofJ' t j' - ofJ' t k' := by ext <;> simp

@[simp] theorem ofJ'_smul (r : F) (j' : J') : ofJ' t (r • j') = r • ofJ' t j' := by ext <;> simp

@[simp] theorem e11_add_e22 : e11 t + e22 t = 1 := by ext <;> simp

@[simp] theorem star_e11 : star (e11 t) = e22 t := rfl

@[simp] theorem star_e22 : star (e22 t) = e11 t := rfl

@[simp] theorem star_ofJ (j : J) : star (ofJ t j) = ofJ t j := rfl

@[simp] theorem star_ofJ' (j' : J') : star (ofJ' t j') = ofJ' t j' := rfl

@[simp] theorem e11_mul_e11 : e11 t * e11 t = e11 t := by ext <;> simp

@[simp] theorem e22_mul_e22 : e22 t * e22 t = e22 t := by ext <;> simp

@[simp] theorem e11_mul_e22 : e11 t * e22 t = 0 := by ext <;> simp

@[simp] theorem e22_mul_e11 : e22 t * e11 t = 0 := by ext <;> simp

@[simp] theorem e11_mul_ofJ (j : J) : e11 t * ofJ t j = ofJ t j := by ext <;> simp

@[simp] theorem ofJ_mul_e22 (j : J) : ofJ t j * e22 t = ofJ t j := by ext <;> simp

@[simp] theorem ofJ_mul_e11 (j : J) : ofJ t j * e11 t = 0 := by ext <;> simp

@[simp] theorem e22_mul_ofJ (j : J) : e22 t * ofJ t j = 0 := by ext <;> simp

@[simp] theorem e22_mul_ofJ' (j' : J') : e22 t * ofJ' t j' = ofJ' t j' := by ext <;> simp

@[simp] theorem ofJ'_mul_e11 (j' : J') : ofJ' t j' * e11 t = ofJ' t j' := by ext <;> simp

@[simp] theorem e11_mul_ofJ' (j' : J') : e11 t * ofJ' t j' = 0 := by ext <;> simp

@[simp] theorem ofJ'_mul_e22 (j' : J') : ofJ' t j' * e22 t = 0 := by ext <;> simp

@[simp] theorem ofJ_mul_ofJ (j k : J) : ofJ t j * ofJ t k = ofJ' t (t.crossJ j k) := by
  ext <;> simp

@[simp] theorem ofJ'_mul_ofJ' (j' k' : J') : ofJ' t j' * ofJ' t k' = ofJ t (t.crossJ' j' k') := by
  ext <;> simp

@[simp] theorem ofJ_mul_ofJ' (j : J) (j' : J') :
    ofJ t j * ofJ' t j' = t.traceForm j j' • e11 t := by
  ext <;> simp

@[simp] theorem ofJ'_mul_ofJ (j' : J') (j : J) :
    ofJ' t j' * ofJ t j = t.traceForm j j' • e22 t := by
  ext <;> simp

/-- Every element of `AdmissibleMatrix t` decomposes uniquely along the four matrix components. -/
theorem eq_add_units (x : AdmissibleMatrix t) :
    x = x.a • e11 t + ofJ t x.j + ofJ' t x.j' + x.b • e22 t := by
  ext <;> simp

end MatrixUnits

end AdmissibleMatrix

/-! ### 3. Transport of `IsStructurable` along `R`-linear star-algebra equivalences -/

section LinearEquivTransfer

variable {R A B : Type*} [CommRing R]
  [NonAssocRing A] [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonAssocRing B] [StarRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

/-- An `R`-linear equivalence preserving multiplication and `star` intertwines Allison's triple
operator `tripleOp`. -/
theorem tripleOp_map_of_linearEquiv (e : A ≃ₗ[R] B)
    (h_mul : ∀ x y, e (x * y) = e x * e y) (h_star : ∀ x, e (star x) = star (e x))
    (x y z : A) : e (tripleOp R x y z) = tripleOp R (e x) (e y) (e z) := by
  simp only [tripleOp_apply, map_sub, map_add, h_mul, h_star]

/-- An `R`-linear equivalence preserving multiplication and `star` intertwines `leftOp`. -/
theorem leftOp_map_of_linearEquiv (e : A ≃ₗ[R] B)
    (h_mul : ∀ x y, e (x * y) = e x * e y) (h_star : ∀ x, e (star x) = star (e x))
    (x z : A) : e (leftOp R x z) = leftOp R (e x) (e z) := by
  simp only [leftOp_apply, map_add, map_sub, h_mul, h_star]

/-- Transport `IsStructurable R` backwards along an `R`-linear equivalence preserving
multiplication and `star`. -/
theorem isStructurable_of_linearEquiv [IsLinearStar R A] [IsStructurable R B]
    (e : A ≃ₗ[R] B) (h_mul : ∀ x y, e (x * y) = e x * e y)
    (h_star : ∀ x, e (star x) = star (e x)) : IsStructurable R A where
  lie_leftOp_tripleOp x y z := by
    ext w
    apply e.injective
    have hB := DFunLike.congr_fun
      (IsStructurable.lie_leftOp_tripleOp (R := R) (e x) (e y) (e z)) (e w)
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp] at hB ⊢
    rw [map_sub, leftOp_map_of_linearEquiv e h_mul h_star,
      tripleOp_map_of_linearEquiv e h_mul h_star,
      tripleOp_map_of_linearEquiv e h_mul h_star,
      leftOp_map_of_linearEquiv e h_mul h_star, hB,
      map_sub, tripleOp_map_of_linearEquiv e h_mul h_star,
      tripleOp_map_of_linearEquiv e h_mul h_star,
      leftOp_map_of_linearEquiv e h_mul h_star,
      leftOp_map_of_linearEquiv e h_mul h_star, h_star]

end LinearEquivTransfer

/-! ### 4. Canonical Zorn triple and bridge to `ZornMatrix` -/

/-- Auxiliary bilinear map `(x, y) ↦ c * x * y` on a commutative ring `R`. -/
def scaledMul₂ (R : Type*) [CommRing R] (c : R) : R →ₗ[R] R →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ c * x * y)
    (fun x₁ x₂ y ↦ by ring) (fun r x y ↦ by simp only [smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by ring) (fun r x y ↦ by simp only [smul_eq_mul]; ring)

@[simp, grind =] theorem scaledMul₂_apply (R : Type*) [CommRing R] (c x y : R) :
    scaledMul₂ R c x y = c * x * y := rfl

/-- Auxiliary trilinear map `(x, y, z) ↦ c * x * y * z` on a commutative ring `R`. -/
def scaledMul₃ (R : Type*) [CommRing R] (c : R) : R →ₗ[R] R →ₗ[R] R →ₗ[R] R where
  toFun x := scaledMul₂ R (c * x)
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
    simp only [scaledMul₂_apply, LinearMap.add_apply]; ring
  map_smul' r x := by
    apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
    simp only [scaledMul₂_apply, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem scaledMul₃_apply (R : Type*) [CommRing R] (c x y z : R) :
    scaledMul₃ R c x y z = c * x * y * z := rfl

/-- **Canonical Zorn cubic triple** on `(R, R)` with $T(j, j') = 3 j j'$, $j \times k = 2 j k$,
$j' \times k' = 2 j' k'$, $N(j, k, l) = 6 j k l$, and $N'(j', k', l') = 6 j' k' l'$. -/
def zornTriple (R : Type*) [CommRing R] : CubicTriple R R R where
  traceForm := scaledMul₂ R 3
  crossJ := scaledMul₂ R 2
  crossJ' := scaledMul₂ R 2
  norm := scaledMul₃ R 6
  norm' := scaledMul₃ R 6
  crossJ_comm j k := by simp only [scaledMul₂_apply]; ring
  crossJ'_comm j' k' := by simp only [scaledMul₂_apply]; ring

@[simp, grind =] theorem zornTriple_traceForm_apply (R : Type*) [CommRing R] (j j' : R) :
    (zornTriple R).traceForm j j' = 3 * j * j' := rfl

@[simp, grind =] theorem zornTriple_crossJ_apply (R : Type*) [CommRing R] (j k : R) :
    (zornTriple R).crossJ j k = 2 * j * k := rfl

@[simp, grind =] theorem zornTriple_crossJ'_apply (R : Type*) [CommRing R] (j' k' : R) :
    (zornTriple R).crossJ' j' k' = 2 * j' * k' := rfl

@[simp, grind =] theorem zornTriple_norm_apply (R : Type*) [CommRing R] (j k l : R) :
    (zornTriple R).norm j k l = 6 * j * k * l := rfl

@[simp, grind =] theorem zornTriple_norm'_apply (R : Type*) [CommRing R] (j' k' l' : R) :
    (zornTriple R).norm' j' k' l' = 6 * j' * k' * l' := rfl

@[simp, grind =] theorem zornTriple_sharpJ_apply (R : Type*) [CommRing R] [Invertible (2 : R)]
    (j : R) : (zornTriple R).sharpJ j = j * j := by
  rw [CubicTriple.sharpJ_def, zornTriple_crossJ_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    invOf_mul_self, one_mul]

@[simp, grind =] theorem zornTriple_sharpJ'_apply (R : Type*) [CommRing R] [Invertible (2 : R)]
    (j' : R) : (zornTriple R).sharpJ' j' = j' * j' := by
  rw [CubicTriple.sharpJ'_def, zornTriple_crossJ'_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    invOf_mul_self, one_mul]

/-- Over any nontrivial commutative ring `R` in which `2` and `6` are invertible, `zornTriple R`
is an admissible triple. -/
theorem isAdmissibleTriple_zornTriple (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] [Invertible (6 : R)] : IsAdmissibleTriple (zornTriple R) where
  traceForm_nondeg_left j hj := by
    have h6 : (6 : R) * j = 0 := by
      have h := hj 2
      rw [zornTriple_traceForm_apply] at h
      calc (6 : R) * j = 3 * j * 2 := by ring
        _ = 0 := h
    simpa [← mul_assoc, invOf_mul_self] using congrArg (⅟(6 : R) * ·) h6
  traceForm_nondeg_right j' hj' := by
    have h6 : (6 : R) * j' = 0 := by
      have h := hj' 2
      rw [zornTriple_traceForm_apply] at h
      calc (6 : R) * j' = 3 * 2 * j' := by ring
        _ = 0 := h
    simpa [← mul_assoc, invOf_mul_self] using congrArg (⅟(6 : R) * ·) h6
  traceForm_crossJ j k l := by
    simp only [zornTriple_traceForm_apply, zornTriple_crossJ_apply, zornTriple_norm_apply]; ring
  traceForm_crossJ' j' k' l' := by
    simp only [zornTriple_traceForm_apply, zornTriple_crossJ'_apply, zornTriple_norm'_apply]; ring
  norm_symm_23 j k l := by simp only [zornTriple_norm_apply]; ring
  norm'_symm_23 j' k' l' := by simp only [zornTriple_norm'_apply]; ring
  norm_nontrivial := ⟨1, 1, 1, by
    simp only [zornTriple_norm_apply, mul_one]
    intro h
    have h1 : (1 : R) = 0 := by
      calc (1 : R) = ⅟(6 : R) * 6 := (invOf_mul_self (6 : R)).symm
        _ = ⅟(6 : R) * 0 := congrArg (⅟(6 : R) * ·) h
        _ = 0 := mul_zero _
    exact one_ne_zero h1⟩
  norm'_nontrivial := ⟨1, 1, 1, by
    simp only [zornTriple_norm'_apply, mul_one]
    intro h
    have h1 : (1 : R) = 0 := by
      calc (1 : R) = ⅟(6 : R) * 6 := (invOf_mul_self (6 : R)).symm
        _ = ⅟(6 : R) * 0 := congrArg (⅟(6 : R) * ·) h
        _ = 0 := mul_zero _
    exact one_ne_zero h1⟩
  adjoint_J j := by
    simp only [zornTriple_sharpJ_apply, zornTriple_sharpJ'_apply, zornTriple_norm_apply,
      smul_eq_mul]
    calc j * j * (j * j) = (⅟(6 : R) * 6) * (j * j * j * j) := by rw [invOf_mul_self, one_mul]; ring
      _ = ⅟(6 : R) * (6 * j * j * j * j) := by ring
  adjoint_J' j' := by
    simp only [zornTriple_sharpJ_apply, zornTriple_sharpJ'_apply, zornTriple_norm'_apply,
      smul_eq_mul]
    calc j' * j' * (j' * j') = (⅟(6 : R) * 6) * (j' * j' * j' * j') := by
          rw [invOf_mul_self, one_mul]; ring
      _ = ⅟(6 : R) * (6 * j' * j' * j' * j') := by ring

/-- Canonical `R`-linear equivalence between `AdmissibleMatrix (zornTriple R)` and Allison's
`ZornMatrix R`, preserving `1`, multiplication, and `star`. -/
def zornMatrixEquiv (R : Type*) [CommRing R] :
    AdmissibleMatrix (zornTriple R) ≃ₗ[R] ZornMatrix R where
  toFun x := ⟨((x.a, x.j), (x.j', x.b))⟩
  invFun y := ⟨y.val.1.1, y.val.1.2, y.val.2.1, y.val.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding identity for `zornMatrixEquiv`. -/
theorem zornMatrixEquiv_def (R : Type*) [CommRing R] (x : AdmissibleMatrix (zornTriple R)) :
    zornMatrixEquiv R x = ⟨((x.a, x.j), (x.j', x.b))⟩ := rfl

@[simp, grind =] theorem zornMatrixEquiv_val (R : Type*) [CommRing R]
    (x : AdmissibleMatrix (zornTriple R)) :
    (zornMatrixEquiv R x).val = ((x.a, x.j), (x.j', x.b)) := rfl

@[simp, grind =] theorem zornMatrixEquiv_symm_a (R : Type*) [CommRing R] (y : ZornMatrix R) :
    ((zornMatrixEquiv R).symm y).a = y.val.1.1 := rfl

@[simp, grind =] theorem zornMatrixEquiv_symm_j (R : Type*) [CommRing R] (y : ZornMatrix R) :
    ((zornMatrixEquiv R).symm y).j = y.val.1.2 := rfl

@[simp, grind =] theorem zornMatrixEquiv_symm_j' (R : Type*) [CommRing R] (y : ZornMatrix R) :
    ((zornMatrixEquiv R).symm y).j' = y.val.2.1 := rfl

@[simp, grind =] theorem zornMatrixEquiv_symm_b (R : Type*) [CommRing R] (y : ZornMatrix R) :
    ((zornMatrixEquiv R).symm y).b = y.val.2.2 := rfl

/-- `zornMatrixEquiv R` preserves the multiplicative identity `1`. -/
@[simp, grind =] theorem zornMatrixEquiv_one (R : Type*) [CommRing R] :
    zornMatrixEquiv R 1 = 1 := rfl

/-- `zornMatrixEquiv R` preserves multiplication. -/
@[simp, grind =] theorem zornMatrixEquiv_mul (R : Type*) [CommRing R]
    (x y : AdmissibleMatrix (zornTriple R)) :
    zornMatrixEquiv R (x * y) = zornMatrixEquiv R x * zornMatrixEquiv R y := by
  ext <;> simp only [zornMatrixEquiv_val, ZornMatrix.val_mul, AdmissibleMatrix.mul_a,
    AdmissibleMatrix.mul_j, AdmissibleMatrix.mul_j', AdmissibleMatrix.mul_b,
    zornTriple_traceForm_apply, zornTriple_crossJ_apply, zornTriple_crossJ'_apply,
    smul_eq_mul] <;> ring

/-- `zornMatrixEquiv R` preserves the diagonal-exchange involution `star`. -/
@[simp, grind =] theorem zornMatrixEquiv_star (R : Type*) [CommRing R]
    (x : AdmissibleMatrix (zornTriple R)) :
    zornMatrixEquiv R (star x) = star (zornMatrixEquiv R x) := rfl

/-- Over every commutative ring `R`, `AdmissibleMatrix (zornTriple R)` is a structurable
`R`-algebra, transported from `ZornMatrix.instIsStructurable` along `zornMatrixEquiv R`. -/
instance instIsStructurableZornTriple {R : Type*} [CommRing R] :
    IsStructurable R (AdmissibleMatrix (zornTriple R)) :=
  isStructurable_of_linearEquiv (zornMatrixEquiv R) (zornMatrixEquiv_mul R)
    (zornMatrixEquiv_star R)

/-- Over any nontrivial commutative ring `R` with `2` invertible,
`AdmissibleMatrix (zornTriple R)` is not flexible. -/
theorem not_isFlexible_zornTriple (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ¬ IsFlexible (AdmissibleMatrix (zornTriple R)) := by
  intro hflex
  apply ZornMatrix.not_isFlexible (R := R)
  refine ⟨fun x y ↦ ?_⟩
  have h := congrArg (zornMatrixEquiv R)
    (hflex.flexible ((zornMatrixEquiv R).symm x) ((zornMatrixEquiv R).symm y))
  simpa only [zornMatrixEquiv_mul, LinearEquiv.apply_symm_apply] using h

/-- Over any nontrivial commutative ring `R` with `2` invertible,
`AdmissibleMatrix (zornTriple R)` is not Jordan. -/
theorem not_isJordan_zornTriple (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ¬ IsJordan (AdmissibleMatrix (zornTriple R)) :=
  fun _ ↦ not_isFlexible_zornTriple R inferInstance

/-- Over any nontrivial commutative ring `R` with `2` invertible,
`AdmissibleMatrix (zornTriple R)` is not alternative. -/
theorem not_isAlternative_zornTriple (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ¬ IsAlternative (AdmissibleMatrix (zornTriple R)) :=
  fun _ ↦ not_isFlexible_zornTriple R inferInstance

/-- Over any nontrivial commutative ring `R`, multiplication in `AdmissibleMatrix (zornTriple R)`
is not commutative. -/
theorem not_commutative_zornTriple (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Std.Commutative
      ((· * ·) : AdmissibleMatrix (zornTriple R) → AdmissibleMatrix (zornTriple R) → _) := by
  intro hcomm
  apply ZornMatrix.not_commutative (R := R)
  refine ⟨fun x y ↦ ?_⟩
  have h := congrArg (zornMatrixEquiv R)
    (hcomm.comm ((zornMatrixEquiv R).symm x) ((zornMatrixEquiv R).symm y))
  simpa only [zornMatrixEquiv_mul, LinearEquiv.apply_symm_apply] using h

/-! ### 5. Negative witnesses and sharpness counterexamples -/

/-- The zero cubic triple on `(R, R)`. -/
def zeroTriple (R : Type*) [CommRing R] : CubicTriple R R R := 0

/-- Unfolding identity for `zeroTriple`. -/
theorem zeroTriple_def (R : Type*) [CommRing R] :
    zeroTriple R = (0 : CubicTriple R R R) := rfl

@[simp, grind =] theorem zeroTriple_traceForm (R : Type*) [CommRing R] :
    (zeroTriple R).traceForm = 0 := rfl

@[simp, grind =] theorem zeroTriple_crossJ (R : Type*) [CommRing R] :
    (zeroTriple R).crossJ = 0 := rfl

@[simp, grind =] theorem zeroTriple_crossJ' (R : Type*) [CommRing R] :
    (zeroTriple R).crossJ' = 0 := rfl

@[simp, grind =] theorem zeroTriple_norm (R : Type*) [CommRing R] :
    (zeroTriple R).norm = 0 := rfl

@[simp, grind =] theorem zeroTriple_norm' (R : Type*) [CommRing R] :
    (zeroTriple R).norm' = 0 := rfl

/-- `zeroTriple R` is never admissible: its trilinear norm vanishes identically. -/
theorem not_isAdmissibleTriple_zeroTriple (R : Type*) [CommRing R]
    [Invertible (2 : R)] [Invertible (6 : R)] :
    ¬ IsAdmissibleTriple (zeroTriple R) :=
  not_isAdmissibleTriple_zero

/-- Over any nontrivial commutative ring `R`, `zeroTriple R` also fails left nondegeneracy of the
trace form. -/
theorem zeroTriple_not_traceForm_nondeg_left (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∀ j : R, (∀ j' : R, (zeroTriple R).traceForm j j' = 0) → j = 0 := by
  intro h
  exact one_ne_zero (h 1 fun _ ↦ rfl)

/-- Unscaled cubic triple on `(R, R)` with $T(j, j') = j j'$, $j \times k = j k$,
$j' \times k' = j' k'$, $N(j, k, l) = j k l$, and $N'(j', k', l') = j' k' l'$. It satisfies
nondegeneracy of `T`, duality, full $S_3$-symmetry, and nontriviality of `N, N'`, yet fails the
cubic adjoint identity whenever $2, 6 \in R^\times$ and `R` is nontrivial. -/
def unitCubicTriple (R : Type*) [CommRing R] : CubicTriple R R R where
  traceForm := scaledMul₂ R 1
  crossJ := scaledMul₂ R 1
  crossJ' := scaledMul₂ R 1
  norm := scaledMul₃ R 1
  norm' := scaledMul₃ R 1
  crossJ_comm j k := by simp only [scaledMul₂_apply]; ring
  crossJ'_comm j' k' := by simp only [scaledMul₂_apply]; ring

@[simp, grind =] theorem unitCubicTriple_traceForm_apply (R : Type*) [CommRing R] (j j' : R) :
    (unitCubicTriple R).traceForm j j' = j * j' := by
  change 1 * j * j' = j * j'; ring

@[simp, grind =] theorem unitCubicTriple_crossJ_apply (R : Type*) [CommRing R] (j k : R) :
    (unitCubicTriple R).crossJ j k = j * k := by
  change 1 * j * k = j * k; ring

@[simp, grind =] theorem unitCubicTriple_crossJ'_apply (R : Type*) [CommRing R] (j' k' : R) :
    (unitCubicTriple R).crossJ' j' k' = j' * k' := by
  change 1 * j' * k' = j' * k'; ring

@[simp, grind =] theorem unitCubicTriple_norm_apply (R : Type*) [CommRing R] (j k l : R) :
    (unitCubicTriple R).norm j k l = j * k * l := by
  change 1 * j * k * l = j * k * l; ring

@[simp, grind =] theorem unitCubicTriple_norm'_apply (R : Type*) [CommRing R] (j' k' l' : R) :
    (unitCubicTriple R).norm' j' k' l' = j' * k' * l' := by
  change 1 * j' * k' * l' = j' * k' * l'; ring

/-- Sharpness witness: over any nontrivial commutative ring `R` with `2` and `6` invertible,
`unitCubicTriple R` fails `IsAdmissibleTriple` because $(1^{\#})^{\#} = \tfrac{1}{8} \neq
\tfrac{1}{6} = \tfrac{1}{6} N(1, 1, 1) \cdot 1$. -/
theorem not_isAdmissibleTriple_unitCubicTriple (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] [Invertible (6 : R)] :
    ¬ IsAdmissibleTriple (unitCubicTriple R) := by
  intro h
  have hadj := h.adjoint_J 1
  simp only [CubicTriple.sharpJ_def, CubicTriple.sharpJ'_def, unitCubicTriple_crossJ_apply,
    unitCubicTriple_crossJ'_apply, unitCubicTriple_norm_apply, smul_eq_mul, mul_one] at hadj
  have h68 : (6 : R) = 8 := by
    have hmul := congrArg (fun x : R ↦ (6 : R) * (2 * (2 * (2 * x)))) hadj
    calc (6 : R) = 6 * ((2 * ⅟(2 : R)) * ((2 * ⅟(2 : R)) * (2 * ⅟(2 : R)))) := by
          rw [mul_invOf_self, mul_one, mul_one, mul_one]
      _ = 6 * (2 * (2 * (2 * (⅟(2 : R) * (⅟(2 : R) * ⅟(2 : R)))))) := by ring
      _ = 6 * (2 * (2 * (2 * ⅟(6 : R)))) := hmul
      _ = 8 * (6 * ⅟(6 : R)) := by ring
      _ = 8 := by rw [mul_invOf_self, mul_one]
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = (8 : R) - 6 := by norm_num
      _ = 0 := sub_eq_zero.mpr h68.symm
  have h1 : (1 : R) = 0 := by
    calc (1 : R) = ⅟(2 : R) * 2 := (invOf_mul_self (2 : R)).symm
      _ = ⅟(2 : R) * 0 := congrArg (⅟(2 : R) * ·) h2
      _ = 0 := mul_zero _
  exact one_ne_zero h1

/-- Non-vacuity witness: over any nontrivial commutative ring `R` with `2` and `6` invertible,
there exists an admissible cubic triple on `(R, R)`. -/
theorem exists_isAdmissibleTriple (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] [Invertible (6 : R)] :
    ∃ t : CubicTriple R R R, IsAdmissibleTriple t :=
  ⟨zornTriple R, isAdmissibleTriple_zornTriple R⟩

/-- Non-tautology witness: over any commutative ring `R` with `2` and `6` invertible, there
exists a cubic triple on `(R, R)` that is not admissible. -/
theorem exists_not_isAdmissibleTriple (R : Type*) [CommRing R]
    [Invertible (2 : R)] [Invertible (6 : R)] :
    ∃ t : CubicTriple R R R, ¬ IsAdmissibleTriple t :=
  ⟨zeroTriple R, not_isAdmissibleTriple_zeroTriple R⟩

end StructurableAlgebra
