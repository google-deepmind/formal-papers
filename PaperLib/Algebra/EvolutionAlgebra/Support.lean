module

public import PaperLib.Algebra.EvolutionAlgebra.Basic

/-!
# Basis Support, Orthogonality, and Coordinate Ideals of Evolution Algebras

Theory of coordinate support relative to a module basis (`EvolutionAlgebra.support`),
characteristic-free disjoint-support multiplication in evolution algebras, the Elduque–Labra
support-orthogonality criterion, and the coordinate-ideal theorem for finite-dimensional perfect
evolution algebras over a field (Boudi–Cabrera Casado–Siles Molina), together with sharp
three-dimensional counterexamples when perfection is dropped.

## Main declarations

- **Basis support and coordinate spans** (`EvolutionAlgebra`): `support`, `support_def`,
  `mem_support_iff`, `support_zero`, `support_eq_empty_iff`, `support_nonempty_iff`,
  `support_basis`, `support_smul_subset`, `support_smul`, `support_add_subset`, `support_neg`,
  `support_sub_subset`, `sum_support_smul_basis`, `disjoint_support_iff`,
  `mem_span_image_iff_support_subset`, `mem_span_coe_finset_iff_support_subset`
- **Disjoint-support multiplication** (`EvolutionAlgebra`): `IsNaturalBasis.mul_eq_sum_support`,
  `IsNaturalBasis.mul_basis_eq_smul_mul_self`, `IsNaturalBasis.mul_eq_zero_of_disjoint_support`,
  `IsNaturalBasis.mul_self_add_of_disjoint_support`,
  `IsNaturalBasis.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule`
- **Support orthogonality for perfect evolution algebras** (`EvolutionAlgebra`):
  `mul_eq_zero_iff_disjoint_support`, `mul_self_eq_zero_iff`
- **Coordinate ideals of perfect evolution algebras** (`EvolutionAlgebra`): `submoduleSupport`,
  `submoduleSupport_def`, `mem_submoduleSupport_iff`,
  `eq_span_submoduleSupport_of_isRightIdealSubmodule`,
  `existsUnique_finset_eq_span_of_isRightIdealSubmodule`,
  `existsUnique_finset_eq_span_of_isTwoSidedIdealSubmodule`
- **Separating witnesses without perfection** (`EvolutionAlgebra`): `nonBasicIdealMatrix`,
  `finrank_ofMatrix_nonBasicIdealMatrix_rat`, `isNonDegenerate_ofMatrix_nonBasicIdealMatrix_rat`,
  `not_isPerfect_ofMatrix_nonBasicIdealMatrix_rat`,
  `exists_mul_eq_zero_and_not_disjoint_support_nonBasicIdealMatrix`, `nonBasicIdeal`,
  `isTwoSidedIdealSubmodule_nonBasicIdeal`, `not_exists_set_nonBasicIdeal_eq_span`,
  `not_exists_finset_nonBasicIdeal_eq_span`, `nonEvolutionSubalgMatrix`,
  `finrank_ofMatrix_nonEvolutionSubalgMatrix`, `not_isPerfect_ofMatrix_nonEvolutionSubalgMatrix`,
  `nonEvolutionGenU`, `nonEvolutionGenW`, `nonEvolutionSubalg`,
  `linearIndependent_nonEvolutionGen`, `nonEvolutionSubalgBasis`,
  `finrank_nonEvolutionSubalg`, `not_isNaturalBasis_nonEvolutionSubalg`,
  `not_isEvolutionAlgebra_nonEvolutionSubalg`

## References

* Manuel Ladra, Andrés Pérez-Rodríguez, *Regular evolution algebras are closed under
  subalgebras*, arXiv:2503.07187 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EvolutionAlgebra

/-! ### 1. Basis support and coordinate spans -/

section BasisSupportSemiring
variable {ι R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]

/-- The finite coordinate support `{i : ι | b.repr x i ≠ 0}` of `x : A` with respect to an
`R`-basis `b : Module.Basis ι R A`. -/
def support (b : Module.Basis ι R A) (x : A) : Finset ι := (b.repr x).support

/-- Definitional unfolding of `support` as `(b.repr x).support`. -/
theorem support_def (b : Module.Basis ι R A) (x : A) : support b x = (b.repr x).support := rfl

/-- An index `i` belongs to `support b x` if and only if the `i`-th coordinate `b.repr x i` is
nonzero. -/
@[simp, grind =] theorem mem_support_iff {b : Module.Basis ι R A} {x : A} {i : ι} :
    i ∈ support b x ↔ b.repr x i ≠ 0 :=
  Finsupp.mem_support_iff

/-- The basis support of `0` is empty. -/
@[simp, grind =] theorem support_zero (b : Module.Basis ι R A) : support b 0 = ∅ := by
  rw [support_def, map_zero, Finsupp.support_zero]

/-- The basis support of `x` is empty if and only if `x = 0`. -/
@[simp, grind =] theorem support_eq_empty_iff {b : Module.Basis ι R A} {x : A} :
    support b x = ∅ ↔ x = 0 := by
  rw [support_def, Finsupp.support_eq_empty, map_eq_zero_iff b.repr b.repr.injective]

/-- The basis support of `x` is nonempty if and only if `x ≠ 0`. -/
theorem support_nonempty_iff {b : Module.Basis ι R A} {x : A} :
    (support b x).Nonempty ↔ x ≠ 0 := by
  rw [← Finset.ne_empty_iff_nonempty, ne_eq, support_eq_empty_iff]

/-- Over a nontrivial semiring, the basis support of `b i` is the singleton `{i}`. -/
@[simp, grind =] theorem support_basis [Nontrivial R] (b : Module.Basis ι R A)
    (i : ι) : support b (b i) = {i} := by
  classical
  ext j
  simp only [mem_support_iff, b.repr_self, Finsupp.single_apply, ne_eq, Finset.mem_singleton]
  by_cases hji : i = j
  · subst hji; simp
  · simp [Ne.symm hji]

/-- Scalar multiplication shrinks or preserves basis support. -/
theorem support_smul_subset (b : Module.Basis ι R A) (r : R) (x : A) :
    support b (r • x) ⊆ support b x := by
  rw [support_def, support_def, map_smul]
  exact Finsupp.support_smul

/-- Over a semiring with no zero divisors, scaling by `r ≠ 0` preserves basis support. -/
@[simp, grind =] theorem support_smul [NoZeroDivisors R] (b : Module.Basis ι R A) {r : R}
    (hr : r ≠ 0) (x : A) : support b (r • x) = support b x := by
  ext i
  simp only [mem_support_iff, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ne_eq,
    mul_eq_zero, not_or]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hr, h⟩⟩

/-- Basis support is subadditive under vector addition. -/
theorem support_add_subset [DecidableEq ι] (b : Module.Basis ι R A) (x y : A) :
    support b (x + y) ⊆ support b x ∪ support b y := by
  rw [support_def, support_def, support_def, map_add]
  exact Finsupp.support_add

/-- Finite coordinate expansion of `x` over `support b x`. -/
theorem sum_support_smul_basis (b : Module.Basis ι R A) (x : A) :
    ∑ i ∈ support b x, b.repr x i • b i = x := by
  simpa [support_def, Finsupp.linearCombination_apply, Finsupp.sum] using
    b.linearCombination_repr x

/-- Two elements have disjoint basis supports if and only if at each index `i` at least one of
their coordinates vanishes. -/
theorem disjoint_support_iff {b : Module.Basis ι R A} {x y : A} :
    Disjoint (support b x) (support b y) ↔ ∀ i : ι, b.repr x i = 0 ∨ b.repr y i = 0 := by
  rw [Finset.disjoint_left]
  refine ⟨fun h i ↦ ?_, fun h i hx hy ↦ (h i).elim (mem_support_iff.mp hx) (mem_support_iff.mp hy)⟩
  by_cases hxi : b.repr x i = 0
  · exact Or.inl hxi
  · exact Or.inr (not_not.mp (mem_support_iff.not.mp (h (mem_support_iff.mpr hxi))))

/-- An element `x` belongs to `Submodule.span R (b '' S)` if and only if its basis support is
contained in `S`. -/
theorem mem_span_image_iff_support_subset (b : Module.Basis ι R A) (S : Set ι) (x : A) :
    x ∈ Submodule.span R (b '' S) ↔ (support b x : Set ι) ⊆ S := by
  refine ⟨fun hx ↦ Submodule.span_induction
      (p := fun y _ ↦ (support b y : Set ι) ⊆ S)
      (by rintro _ ⟨j, hj, rfl⟩ i hi
          rw [Finset.mem_coe, mem_support_iff, b.repr_self] at hi
          by_cases hji : j = i
          · exact hji ▸ hj
          · exact (hi (Finsupp.single_eq_of_ne (Ne.symm hji))).elim)
      (by simp)
      (fun y z _ _ hy hz i hi ↦ by
        rw [Finset.mem_coe, mem_support_iff, map_add, add_apply] at hi
        by_contra hni
        have hy0 : b.repr y i = 0 := by
          by_contra hne; exact hni (hy (Finset.mem_coe.mpr (mem_support_iff.mpr hne)))
        have hz0 : b.repr z i = 0 := by
          by_contra hne; exact hni (hz (Finset.mem_coe.mpr (mem_support_iff.mpr hne)))
        exact hi (by rw [hy0, hz0, add_zero]))
      (fun r y _ hy ↦ Set.Subset.trans (Finset.coe_subset.mpr (support_smul_subset b r y)) hy)
      hx, fun hx ↦ ?_⟩
  rw [← sum_support_smul_basis b x]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨i, hx hi, rfl⟩

/-- Finset version of `mem_span_image_iff_support_subset`: `x ∈ Submodule.span R (b '' S)` iff
`support b x ⊆ S`. -/
theorem mem_span_coe_finset_iff_support_subset (b : Module.Basis ι R A) (S : Finset ι) (x : A) :
    x ∈ Submodule.span R (b '' (S : Set ι)) ↔ support b x ⊆ S := by
  rw [mem_span_image_iff_support_subset, Finset.coe_subset]

private theorem span_image_injective [Nontrivial R] (b : Module.Basis ι R A) :
    Function.Injective (fun S : Set ι ↦ Submodule.span R (b '' S)) := fun S T hST ↦ by
  dsimp only at hST
  ext i
  rw [← b.self_mem_span_image, ← b.self_mem_span_image, hST]

end BasisSupportSemiring

section BasisSupportRing
variable {ι R A : Type*} [Ring R] [AddCommGroup A] [Module R A]

/-- Negation preserves basis support. -/
@[simp, grind =] theorem support_neg (b : Module.Basis ι R A) (x : A) :
    support b (-x) = support b x := by
  rw [support_def, support_def, map_neg, Finsupp.support_neg]

/-- Basis support of a difference is contained in the union of the supports. -/
theorem support_sub_subset [DecidableEq ι] (b : Module.Basis ι R A) (x y : A) :
    support b (x - y) ⊆ support b x ∪ support b y := by
  rw [sub_eq_add_neg, ← support_neg b y]
  exact support_add_subset b x (-y)

end BasisSupportRing

/-! ### 2. Disjoint-support multiplication in arbitrary characteristic -/

section DisjointSupportMul
variable {ι R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Multiplication along a natural basis expressed as a sum over `support b x`. -/
theorem IsNaturalBasis.mul_eq_sum_support {b : Module.Basis ι R A} (hb : IsNaturalBasis b)
    (x y : A) :
    x * y = ∑ i ∈ support b x, (b.repr x i * b.repr y i) • (b i * b i) := by
  rw [support_def]
  exact hb.mul_eq_sum_repr x y

/-- Multiplying an element `x` by a natural basis vector `b i` extracts the `i`-th coordinate
times `b i * b i`. -/
theorem IsNaturalBasis.mul_basis_eq_smul_mul_self {b : Module.Basis ι R A} (hb : IsNaturalBasis b)
    (x : A) (i : ι) : x * b i = b.repr x i • (b i * b i) := by
  rw [hb.mul_eq_sum_support]
  by_cases hi : i ∈ support b x
  · rw [Finset.sum_eq_single i]
    · simp [b.repr_self]
    · intro j _ hji; simp [b.repr_self, hji]
    · intro hni; exact (hni hi).elim
  · rw [show b.repr x i = 0 from not_not.mp (mem_support_iff.not.mp hi), zero_smul]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [b.repr_self, show j ≠ i from fun h ↦ hi (h ▸ hj)]

/-- Elements with disjoint supports relative to a natural basis multiply to `0`. -/
theorem IsNaturalBasis.mul_eq_zero_of_disjoint_support {b : Module.Basis ι R A}
    (hb : IsNaturalBasis b) {x y : A} (hxy : Disjoint (support b x) (support b y)) :
    x * y = 0 := by
  rw [hb.mul_eq_sum_support]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hy0 : b.repr y i = 0 :=
    not_not.mp (mem_support_iff.not.mp (Finset.disjoint_left.mp hxy hi))
  rw [hy0, mul_zero, zero_smul]

/-- **Characteristic-free additivity of squares on disjoint supports**: if `x` and `y` have
disjoint supports relative to a natural basis `b`, then `(x + y) * (x + y) = x * x + y * y`. -/
theorem IsNaturalBasis.mul_self_add_of_disjoint_support {b : Module.Basis ι R A}
    (hb : IsNaturalBasis b) {x y : A} (hxy : Disjoint (support b x) (support b y)) :
    (x + y) * (x + y) = x * x + y * y := by
  calc (x + y) * (x + y)
      = x * x + x * y + (y * x + y * y) := by rw [add_mul, mul_add, mul_add]
    _ = x * x + y * y := by
      rw [hb.mul_eq_zero_of_disjoint_support hxy, hb.mul_eq_zero_of_disjoint_support hxy.symm,
        add_zero, zero_add]

/-- In any evolution algebra with natural basis `b`, right ideal submodules and two-sided ideal
submodules coincide by commutativity of multiplication. -/
theorem IsNaturalBasis.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule
    {b : Module.Basis ι R A} (hb : IsNaturalBasis b) {I : Submodule R A} :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R I ↔ NonAssocAlgebra.IsRightIdealSubmodule R I := by
  rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_iff, NonAssocAlgebra.isLeftIdealSubmodule_iff,
    NonAssocAlgebra.isRightIdealSubmodule_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun a x hx ↦ hb.comm a x ▸ h x hx a, h⟩⟩

end DisjointSupportMul

/-! ### 3. Elduque–Labra support-orthogonality criterion -/

section ElduqueLabraSupport
variable {ι K A : Type*} [Finite ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private theorem linearIndependent_mul_self_of_isPerfect_aux (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) :
    LinearIndependent K (fun i ↦ b i * b i) := by
  have : FiniteDimensional K A := Module.Finite.of_basis b
  have htop : NonAssocAlgebra.squareSubmodule K A = ⊤ :=
    (NonAssocAlgebra.isPerfect_iff K A).mp hperf
  have hsurj : Function.Surjective (evolutionOp b) :=
    LinearMap.range_eq_top.mp ((range_evolutionOp_eq_squareSubmodule b hb).trans htop)
  simpa [Function.comp_def, evolutionOp_basis] using b.linearIndependent.map' (evolutionOp b)
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr hsurj))

/-- **Elduque–Labra support-orthogonality criterion**: in a finite-dimensional perfect evolution
`K`-algebra with natural basis `b`, two elements satisfy `x * y = 0` if and only if their basis
supports are disjoint. -/
theorem mul_eq_zero_iff_disjoint_support (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) {x y : A} :
    x * y = 0 ↔ Disjoint (support b x) (support b y) := by
  refine ⟨fun hxy ↦ ?_, hb.mul_eq_zero_of_disjoint_support⟩
  classical
  have := Fintype.ofFinite ι
  have hli := linearIndependent_mul_self_of_isPerfect_aux b hb hperf
  have hsum : ∑ i : ι, (b.repr x i * b.repr y i) • (b i * b i) = 0 := by
    rw [← hxy, hb.mul_eq_sum_support]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦ ?_).symm
    rw [show b.repr x i = 0 from not_not.mp (mem_support_iff.not.mp hni), zero_mul, zero_smul]
  rw [disjoint_support_iff]
  intro i
  exact mul_eq_zero.mp
    (Fintype.linearIndependent_iff.mp hli (fun j ↦ b.repr x j * b.repr y j) hsum i)

/-- In a finite-dimensional perfect evolution algebra over a field, `x * x = 0` holds if and only
if `x = 0`. -/
theorem mul_self_eq_zero_iff (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) {x : A} :
    x * x = 0 ↔ x = 0 := by
  rw [mul_eq_zero_iff_disjoint_support b hb hperf, disjoint_self, Finset.bot_eq_empty,
    support_eq_empty_iff]

end ElduqueLabraSupport

/-! ### 4. Coordinate (basic) ideals of perfect evolution algebras -/

section SubmoduleSupport
variable {ι R A : Type*} [Finite ι] [Semiring R] [AddCommMonoid A] [Module R A]

/-- The finite union of basis supports `{i : ι | ∃ x ∈ I, i ∈ support b x}` of elements of a
submodule `I` in a module equipped with a finite basis `b`. -/
noncomputable def submoduleSupport (b : Module.Basis ι R A) (I : Submodule R A) : Finset ι :=
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : DecidablePred (fun i : ι ↦ ∃ x ∈ I, i ∈ support b x) := Classical.decPred _
  Finset.univ.filter fun i ↦ ∃ x ∈ I, i ∈ support b x

/-- Characterization of `submoduleSupport b I` as a subset of `ι`. -/
theorem submoduleSupport_def (b : Module.Basis ι R A) (I : Submodule R A) :
    (submoduleSupport b I : Set ι) = {i : ι | ∃ x ∈ I, i ∈ support b x} := by
  ext i
  simp only [submoduleSupport, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq]

@[simp, grind =] theorem mem_submoduleSupport_iff {b : Module.Basis ι R A} {I : Submodule R A}
    {i : ι} : i ∈ submoduleSupport b I ↔ ∃ x ∈ I, i ∈ support b x := by
  rw [← Finset.mem_coe, submoduleSupport_def, Set.mem_ofPred_eq]

end SubmoduleSupport

section BasicIdeals
variable {ι K A : Type*} [Finite ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- In a finite-dimensional perfect evolution algebra over a field, every right ideal submodule `I`
coincides with the coordinate subspace spanned by `b '' (submoduleSupport b I)`. -/
theorem eq_span_submoduleSupport_of_isRightIdealSubmodule (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) {I : Submodule K A}
    (hI : NonAssocAlgebra.IsRightIdealSubmodule K I) :
    I = Submodule.span K (b '' (submoduleSupport b I : Set ι)) := by
  classical
  have := Fintype.ofFinite ι
  have : FiniteDimensional K A := Module.Finite.of_basis b
  let S : Finset ι := submoduleSupport b I
  have hle : I ≤ Submodule.span K (b '' (S : Set ι)) := fun x hx ↦
    (mem_span_coe_finset_iff_support_subset b S x).mpr fun i hi ↦
      mem_submoduleSupport_iff.mpr ⟨x, hx, hi⟩
  have hsq_mem : ∀ i : S, b i.val * b i.val ∈ I := fun i ↦ by
    obtain ⟨x, hx, hxi⟩ := mem_submoduleSupport_iff.mp i.property
    have hxi0 : b.repr x i.val ≠ 0 := mem_support_iff.mp hxi
    have hmul : b.repr x i.val • (b i.val * b i.val) ∈ I :=
      hb.mul_basis_eq_smul_mul_self x i.val ▸
        (NonAssocAlgebra.isRightIdealSubmodule_iff K I).mp hI x hx (b i.val)
    simpa [inv_smul_smul₀ hxi0] using I.smul_mem (b.repr x i.val)⁻¹ hmul
  have hli_sq : LinearIndependent K (fun i : S ↦ (⟨b i.val * b i.val, hsq_mem i⟩ : I)) :=
    LinearIndependent.of_comp I.subtype
      ((linearIndependent_mul_self_of_isPerfect_aux b hb hperf).comp _ Subtype.val_injective)
  have hcard_le_I : Fintype.card S ≤ Module.finrank K I :=
    hli_sq.fintype_card_le_finrank
  have hli_b : LinearIndependent K (fun i : S ↦ b i.val) :=
    b.linearIndependent.comp _ Subtype.val_injective
  have hrange : Set.range (fun i : S ↦ b i.val) = b '' (S : Set ι) := by
    ext y; simp
  have hfinrank_span : Module.finrank K (Submodule.span K (b '' (S : Set ι))) = Fintype.card S := by
    rw [← hrange]
    exact Module.finrank_eq_card_basis (Module.Basis.span hli_b)
  exact Submodule.eq_of_le_of_finrank_le hle (hfinrank_span ▸ hcard_le_I)

/-- **Coordinate-ideal theorem for right ideals (Boudi–Cabrera Casado–Siles Molina)**: in a
finite-dimensional perfect evolution algebra over a field with natural basis `b`, every right ideal
submodule `I` equals `Submodule.span K (b '' S)` for a unique finite subset `S : Finset ι`. -/
theorem existsUnique_finset_eq_span_of_isRightIdealSubmodule (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) {I : Submodule K A}
    (hI : NonAssocAlgebra.IsRightIdealSubmodule K I) :
    ∃! S : Finset ι, I = Submodule.span K (b '' (S : Set ι)) :=
  ⟨submoduleSupport b I, eq_span_submoduleSupport_of_isRightIdealSubmodule b hb hperf hI,
    fun _ hT ↦ Finset.coe_injective <| span_image_injective b <|
      hT.symm.trans (eq_span_submoduleSupport_of_isRightIdealSubmodule b hb hperf hI)⟩

/-- **Coordinate-ideal theorem for two-sided ideals (Boudi–Cabrera Casado–Siles Molina)**: in a
finite-dimensional perfect evolution algebra over a field with natural basis `b`, every two-sided
ideal submodule `I` equals `Submodule.span K (b '' S)` for a unique finite subset `S : Finset ι`. -/
theorem existsUnique_finset_eq_span_of_isTwoSidedIdealSubmodule (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) {I : Submodule K A}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I) :
    ∃! S : Finset ι, I = Submodule.span K (b '' (S : Set ι)) :=
  existsUnique_finset_eq_span_of_isRightIdealSubmodule b hb hperf
    ((NonAssocAlgebra.isTwoSidedIdealSubmodule_iff K I).mp hI).2

end BasicIdeals

/-! ### 5. Separating witnesses without perfection -/

section NonBasicIdealWitness

/-- Three-dimensional structure matrix with `ω i 0 = 0`, `ω i 1 = 0`, and `ω i 2 = 1` for all
`i : Fin 3`, witnessing a non-degenerate non-perfect evolution algebra possessing a non-coordinate
two-sided ideal. -/
def nonBasicIdealMatrix (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun _ j ↦ if j = 2 then 1 else 0

theorem nonBasicIdealMatrix_def (R : Type*) [Zero R] [One R] :
    nonBasicIdealMatrix R = Matrix.of fun _ j ↦ if j = 2 then 1 else 0 := rfl

@[simp, grind =] theorem nonBasicIdealMatrix_apply {R : Type*} [Zero R] [One R] (i j : Fin 3) :
    nonBasicIdealMatrix R i j = if j = 2 then 1 else 0 := rfl

/-- `OfMatrix (nonBasicIdealMatrix ℚ)` has dimension `3` over `ℚ`. -/
theorem finrank_ofMatrix_nonBasicIdealMatrix_rat :
    Module.finrank ℚ (OfMatrix (nonBasicIdealMatrix ℚ)) = 3 := by
  rw [finrank_ofMatrix, Fintype.card_fin]

/-- `OfMatrix (nonBasicIdealMatrix ℚ)` is non-degenerate (`e_i² = e₂ ≠ 0` for each `i`). -/
theorem isNonDegenerate_ofMatrix_nonBasicIdealMatrix_rat :
    NonAssocAlgebra.IsNonDegenerate ℚ (OfMatrix (nonBasicIdealMatrix ℚ)) := by
  rw [isNonDegenerate_iff_forall_mul_self_ne_zero (stdBasis _) (isNaturalBasis_stdBasis _)]
  intro i h0
  have h2 := congrFun h0 2
  rw [stdBasis_mul_self, nonBasicIdealMatrix_apply, ofMatrix_zero_apply] at h2
  simp at h2

/-- `OfMatrix (nonBasicIdealMatrix ℚ)` is not perfect (`det = 0`). -/
theorem not_isPerfect_ofMatrix_nonBasicIdealMatrix_rat :
    ¬ NonAssocAlgebra.IsPerfect ℚ (OfMatrix (nonBasicIdealMatrix ℚ)) := by
  rw [isPerfect_ofMatrix_iff_det_ne_zero, not_not]
  exact Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ by simp

/-- Sharpness of perfection in `mul_eq_zero_iff_disjoint_support`: in the non-degenerate
non-perfect evolution algebra `OfMatrix (nonBasicIdealMatrix ℚ)`, the elements `e₀ + e₁` and
`e₀ - e₁` satisfy `(e₀ + e₁) * (e₀ - e₁) = 0` despite having non-disjoint supports `{0, 1}`. -/
theorem exists_mul_eq_zero_and_not_disjoint_support_nonBasicIdealMatrix :
    ∃ x y : OfMatrix (nonBasicIdealMatrix ℚ),
      x * y = 0 ∧
        ¬ Disjoint (support (stdBasis (nonBasicIdealMatrix ℚ)) x)
            (support (stdBasis (nonBasicIdealMatrix ℚ)) y) := by
  let b := stdBasis (nonBasicIdealMatrix ℚ)
  refine ⟨b 0 + b 1, b 0 - b 1, funext fun j ↦ ?_, fun hdisj ↦ ?_⟩
  · rw [ofMatrix_mul_apply, ofMatrix_zero_apply]
    fin_cases j
    · simp
    · simp
    · rw [Fin.sum_univ_three]
      simp [b, ofMatrix_add_apply, ofMatrix_sub_apply, stdBasis_apply]
  · have h0x : (0 : Fin 3) ∈ support b (b 0 + b 1) := by
      rw [mem_support_iff, map_add, add_apply, b.repr_self, b.repr_self,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero]
      exact one_ne_zero
    have h0y : (0 : Fin 3) ∈ support b (b 0 - b 1) := by
      rw [mem_support_iff, map_sub, sub_apply, b.repr_self, b.repr_self,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), sub_zero]
      exact one_ne_zero
    exact Finset.disjoint_left.mp hdisj h0x h0y

/-- The subspace `span_ℚ {e₀ + e₁, e₂}` in `OfMatrix (nonBasicIdealMatrix ℚ)`. -/
noncomputable def nonBasicIdeal : Submodule ℚ (OfMatrix (nonBasicIdealMatrix ℚ)) :=
  Submodule.span ℚ
    {stdBasis (nonBasicIdealMatrix ℚ) 0 + stdBasis (nonBasicIdealMatrix ℚ) 1,
     stdBasis (nonBasicIdealMatrix ℚ) 2}

theorem nonBasicIdeal_def :
    nonBasicIdeal =
      Submodule.span ℚ
        {stdBasis (nonBasicIdealMatrix ℚ) 0 + stdBasis (nonBasicIdealMatrix ℚ) 1,
         stdBasis (nonBasicIdealMatrix ℚ) 2} := rfl

private theorem mul_eq_smul_e2_nonBasicIdealMatrix (x y : OfMatrix (nonBasicIdealMatrix ℚ)) :
    x * y = ((x * y) 2) • stdBasis (nonBasicIdealMatrix ℚ) 2 := by
  funext j
  rw [ofMatrix_smul_apply, stdBasis_apply]
  fin_cases j
  · simp [ofMatrix_mul_apply]
  · simp [ofMatrix_mul_apply]
  · simp

/-- `nonBasicIdeal` is a two-sided ideal submodule of `OfMatrix (nonBasicIdealMatrix ℚ)`. -/
theorem isTwoSidedIdealSubmodule_nonBasicIdeal :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ nonBasicIdeal := by
  have he2 : stdBasis (nonBasicIdealMatrix ℚ) 2 ∈ nonBasicIdeal :=
    Submodule.subset_span (by simp)
  rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_iff, NonAssocAlgebra.isLeftIdealSubmodule_iff,
    NonAssocAlgebra.isRightIdealSubmodule_iff]
  refine ⟨fun a x _ ↦ ?_, fun x _ a ↦ ?_⟩
  · rw [mul_eq_smul_e2_nonBasicIdealMatrix]
    exact nonBasicIdeal.smul_mem _ he2
  · rw [mul_eq_smul_e2_nonBasicIdealMatrix]
    exact nonBasicIdeal.smul_mem _ he2

private theorem coord_zero_eq_coord_one_of_mem_nonBasicIdeal
    {x : OfMatrix (nonBasicIdealMatrix ℚ)} (hx : x ∈ nonBasicIdeal) : x 0 = x 1 := by
  refine Submodule.span_induction (p := fun y _ ↦ y 0 = y 1)
    (fun y hy ↦ ?_) rfl
    (fun y z _ _ hy hz ↦ by simp only [ofMatrix_add_apply, hy, hz])
    (fun r y _ hy ↦ by simp only [ofMatrix_smul_apply, hy]) hx
  rcases Set.mem_insert_iff.mp hy with rfl | hy2
  · simp [ofMatrix_add_apply, stdBasis_apply]
  · rw [Set.mem_singleton_iff.mp hy2]; simp [stdBasis_apply]

/-- Sharpness of perfection in `existsUnique_finset_eq_span_of_isTwoSidedIdealSubmodule`: the
two-sided ideal `nonBasicIdeal` of the non-degenerate evolution algebra
`OfMatrix (nonBasicIdealMatrix ℚ)` is not spanned by any subset of the standard natural basis. -/
theorem not_exists_set_nonBasicIdeal_eq_span :
    ¬ ∃ S : Set (Fin 3),
      nonBasicIdeal = Submodule.span ℚ (stdBasis (nonBasicIdealMatrix ℚ) '' S) := by
  rintro ⟨S, hS⟩
  let b := stdBasis (nonBasicIdealMatrix ℚ)
  have hmem : b 0 + b 1 ∈ Submodule.span ℚ (b '' S) :=
    hS ▸ Submodule.subset_span (Set.mem_insert _ _)
  have h0S : (0 : Fin 3) ∈ S := by
    refine (mem_span_image_iff_support_subset b S (b 0 + b 1)).mp hmem ?_
    rw [Finset.mem_coe, mem_support_iff, map_add, add_apply, b.repr_self, b.repr_self,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero]
    exact one_ne_zero
  have hb0 : b 0 ∈ nonBasicIdeal := hS.symm ▸ Submodule.subset_span ⟨0, h0S, rfl⟩
  have heq := coord_zero_eq_coord_one_of_mem_nonBasicIdeal hb0
  simp [b, stdBasis_apply] at heq

/-- Finset formulation of `not_exists_set_nonBasicIdeal_eq_span`: `nonBasicIdeal` is not spanned by
`stdBasis (nonBasicIdealMatrix ℚ) '' S` for any `S : Finset (Fin 3)`. -/
theorem not_exists_finset_nonBasicIdeal_eq_span :
    ¬ ∃ S : Finset (Fin 3),
      nonBasicIdeal =
        Submodule.span ℚ (stdBasis (nonBasicIdealMatrix ℚ) '' (S : Set (Fin 3))) := by
  rintro ⟨S, hS⟩
  exact not_exists_set_nonBasicIdeal_eq_span ⟨S, hS⟩

end NonBasicIdealWitness

section NonEvolutionSubalgebraWitness

/-- Three-dimensional structure matrix with rows `(1, 0, 1)`, `(0, 1, -1)`, and `(-1, 0, -1)`,
whose `2`-dimensional subalgebra `span {e₀ + e₁, e₀ + e₂}` admits no natural basis over any
field. -/
def nonEvolutionSubalgMatrix (R : Type*) [Zero R] [One R] [Neg R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 2 => 1
    | 1, 1 => 1
    | 1, 2 => -1
    | 2, 0 => -1
    | 2, 2 => -1
    | _, _ => 0

theorem nonEvolutionSubalgMatrix_def (R : Type*) [Zero R] [One R] [Neg R] :
    nonEvolutionSubalgMatrix R =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 1
        | 0, 2 => 1
        | 1, 1 => 1
        | 1, 2 => -1
        | 2, 0 => -1
        | 2, 2 => -1
        | _, _ => 0 := rfl

@[simp, grind =] theorem nonEvolutionSubalgMatrix_apply {R : Type*} [Zero R] [One R] [Neg R]
    (i j : Fin 3) :
    nonEvolutionSubalgMatrix R i j =
      match i.val, j.val with
      | 0, 0 => 1
      | 0, 2 => 1
      | 1, 1 => 1
      | 1, 2 => -1
      | 2, 0 => -1
      | 2, 2 => -1
      | _, _ => 0 := rfl

/-- `OfMatrix (nonEvolutionSubalgMatrix K)` has dimension `3` over any field `K`. -/
theorem finrank_ofMatrix_nonEvolutionSubalgMatrix (K : Type*) [Field K] :
    Module.finrank K (OfMatrix (nonEvolutionSubalgMatrix K)) = 3 := by
  rw [finrank_ofMatrix, Fintype.card_fin]

/-- `OfMatrix (nonEvolutionSubalgMatrix K)` is not perfect over any field `K`. -/
theorem not_isPerfect_ofMatrix_nonEvolutionSubalgMatrix (K : Type*) [Field K] :
    ¬ NonAssocAlgebra.IsPerfect K (OfMatrix (nonEvolutionSubalgMatrix K)) := by
  rw [isPerfect_ofMatrix_iff_det_ne_zero, not_not, Matrix.det_fin_three]
  simp [nonEvolutionSubalgMatrix_apply]

/-- First generator `u = e₀ + e₁` of `nonEvolutionSubalg R`. -/
noncomputable def nonEvolutionGenU (R : Type*) [CommRing R] :
    OfMatrix (nonEvolutionSubalgMatrix R) :=
  stdBasis (nonEvolutionSubalgMatrix R) 0 + stdBasis (nonEvolutionSubalgMatrix R) 1

theorem nonEvolutionGenU_def (R : Type*) [CommRing R] :
    nonEvolutionGenU R =
      stdBasis (nonEvolutionSubalgMatrix R) 0 + stdBasis (nonEvolutionSubalgMatrix R) 1 := rfl

/-- Second generator `w = e₀ + e₂` of `nonEvolutionSubalg R`. -/
noncomputable def nonEvolutionGenW (R : Type*) [CommRing R] :
    OfMatrix (nonEvolutionSubalgMatrix R) :=
  stdBasis (nonEvolutionSubalgMatrix R) 0 + stdBasis (nonEvolutionSubalgMatrix R) 2

theorem nonEvolutionGenW_def (R : Type*) [CommRing R] :
    nonEvolutionGenW R =
      stdBasis (nonEvolutionSubalgMatrix R) 0 + stdBasis (nonEvolutionSubalgMatrix R) 2 := rfl

@[simp, grind =] theorem nonEvolutionGenU_mul_self (R : Type*) [CommRing R] :
    nonEvolutionGenU R * nonEvolutionGenU R = nonEvolutionGenU R := by
  funext j
  rw [ofMatrix_mul_apply, Fin.sum_univ_three]
  fin_cases j <;>
    simp [nonEvolutionGenU_def, ofMatrix_add_apply, stdBasis_apply, nonEvolutionSubalgMatrix_apply]

@[simp, grind =] theorem nonEvolutionGenW_mul_self (R : Type*) [CommRing R] :
    nonEvolutionGenW R * nonEvolutionGenW R = 0 := by
  funext j
  rw [ofMatrix_mul_apply, Fin.sum_univ_three, ofMatrix_zero_apply]
  fin_cases j <;>
    simp [nonEvolutionGenW_def, ofMatrix_add_apply, stdBasis_apply, nonEvolutionSubalgMatrix_apply]

@[simp, grind =] theorem nonEvolutionGenU_mul_genW (R : Type*) [CommRing R] :
    nonEvolutionGenU R * nonEvolutionGenW R = nonEvolutionGenW R := by
  funext j
  rw [ofMatrix_mul_apply, Fin.sum_univ_three]
  fin_cases j <;>
    simp [nonEvolutionGenU_def, nonEvolutionGenW_def, ofMatrix_add_apply, stdBasis_apply,
      nonEvolutionSubalgMatrix_apply]

@[simp, grind =] theorem nonEvolutionGenW_mul_genU (R : Type*) [CommRing R] :
    nonEvolutionGenW R * nonEvolutionGenU R = nonEvolutionGenW R := by
  rw [mul_comm, nonEvolutionGenU_mul_genW]

private theorem linearCombination_genU_genW_mul {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ : R) :
    (a₁ • nonEvolutionGenU R + b₁ • nonEvolutionGenW R) *
        (a₂ • nonEvolutionGenU R + b₂ • nonEvolutionGenW R) =
      (a₁ * a₂) • nonEvolutionGenU R + (a₁ * b₂ + a₂ * b₁) • nonEvolutionGenW R := by
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, nonEvolutionGenU_mul_self,
    nonEvolutionGenU_mul_genW, nonEvolutionGenW_mul_genU, nonEvolutionGenW_mul_self, smul_zero,
    smul_zero, add_zero, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul, mul_comm b₁ a₂]

/-- The non-unital `R`-subalgebra `span_R {e₀ + e₁, e₀ + e₂}` inside
`OfMatrix (nonEvolutionSubalgMatrix R)`. -/
noncomputable def nonEvolutionSubalg (R : Type*) [CommRing R] :
    NonUnitalSubalgebra R (OfMatrix (nonEvolutionSubalgMatrix R)) where
  carrier := Submodule.span R {nonEvolutionGenU R, nonEvolutionGenW R}
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' r _ hx := (Submodule.span R _).smul_mem r hx
  mul_mem' {x y} hx hy := by
    obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hy
    rw [linearCombination_genU_genW_mul]
    exact Submodule.mem_span_pair.mpr ⟨a₁ * a₂, a₁ * b₂ + a₂ * b₁, rfl⟩

/-- The underlying `R`-submodule of `nonEvolutionSubalg R` is `span_R {u, w}`. -/
@[simp, grind =] theorem toSubmodule_nonEvolutionSubalg (R : Type*) [CommRing R] :
    (nonEvolutionSubalg R).toSubmodule =
      Submodule.span R {nonEvolutionGenU R, nonEvolutionGenW R} :=
  SetLike.coe_injective rfl

/-- The generators `u = e₀ + e₁` and `w = e₀ + e₂` are linearly independent over any field `K`. -/
theorem linearIndependent_nonEvolutionGen (K : Type*) [Field K] :
    LinearIndependent K ![nonEvolutionGenU K, nonEvolutionGenW K] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  rw [Fin.sum_univ_two] at h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ofMatrix_add_apply,
    ofMatrix_smul_apply, ofMatrix_zero_apply, nonEvolutionGenU_def, nonEvolutionGenW_def,
    stdBasis_apply] at h1 h2
  fin_cases i
  · simpa using h1
  · simpa using h2

/-- Canonical `K`-basis `(u, w)` of `nonEvolutionSubalg K` indexed by `Fin 2`. -/
noncomputable def nonEvolutionSubalgBasis (K : Type*) [Field K] :
    Module.Basis (Fin 2) K (nonEvolutionSubalg K) :=
  let u' : nonEvolutionSubalg K :=
    ⟨nonEvolutionGenU K, Submodule.subset_span (Set.mem_insert _ _)⟩
  let w' : nonEvolutionSubalg K :=
    ⟨nonEvolutionGenW K, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  Module.Basis.mk
    (v := ![u', w'])
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      refine Fintype.linearIndependent_iff.mp (linearIndependent_nonEvolutionGen K) g ?_
      have hval := congrArg Subtype.val hg
      simpa [Fin.sum_univ_two, u', w'] using hval)
    (by
      rintro ⟨x, hx⟩ _
      obtain ⟨a, d, rfl⟩ := Submodule.mem_span_pair.mp hx
      have heq :
          (⟨a • nonEvolutionGenU K + d • nonEvolutionGenW K, hx⟩ : nonEvolutionSubalg K) =
            a • u' + d • w' := rfl
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ d (Submodule.subset_span ⟨1, rfl⟩)))

@[simp, grind =] theorem coe_nonEvolutionSubalgBasis_zero (K : Type*) [Field K] :
    ((nonEvolutionSubalgBasis K 0 : nonEvolutionSubalg K) :
        OfMatrix (nonEvolutionSubalgMatrix K)) = nonEvolutionGenU K := by
  rw [nonEvolutionSubalgBasis, Module.Basis.coe_mk]
  rfl

@[simp, grind =] theorem coe_nonEvolutionSubalgBasis_one (K : Type*) [Field K] :
    ((nonEvolutionSubalgBasis K 1 : nonEvolutionSubalg K) :
        OfMatrix (nonEvolutionSubalgMatrix K)) = nonEvolutionGenW K := by
  rw [nonEvolutionSubalgBasis, Module.Basis.coe_mk]
  rfl

/-- `nonEvolutionSubalg K` has dimension `2` over any field `K`. -/
theorem finrank_nonEvolutionSubalg (K : Type*) [Field K] :
    Module.finrank K (nonEvolutionSubalg K) = 2 := by
  rw [Module.finrank_eq_card_basis (nonEvolutionSubalgBasis K), Fintype.card_fin]

/-- No `K`-basis of `nonEvolutionSubalg K` is a natural basis over any field `K`. -/
theorem not_isNaturalBasis_nonEvolutionSubalg {K ι : Type*} [Field K]
    (c : Module.Basis ι K (nonEvolutionSubalg K)) : ¬ IsNaturalBasis c := by
  intro hc
  let b₂ := nonEvolutionSubalgBasis K
  let e : ι ≃ Fin 2 := c.indexEquiv b₂
  let i₁ : ι := e.symm 0
  let i₂ : ι := e.symm 1
  have hne : i₁ ≠ i₂ := e.symm.injective.ne (by decide)
  let a₁ : K := b₂.repr (c i₁) 0
  let d₁ : K := b₂.repr (c i₁) 1
  let a₂ : K := b₂.repr (c i₂) 0
  let d₂ : K := b₂.repr (c i₂) 1
  have hexp : ∀ v : nonEvolutionSubalg K,
      v = b₂.repr v 0 • b₂ 0 + b₂.repr v 1 • b₂ 1 := fun v ↦ by
    conv_lhs => rw [← b₂.sum_repr v]
    rw [Fin.sum_univ_two]
  have hc₁ : (c i₁ : OfMatrix (nonEvolutionSubalgMatrix K)) =
      a₁ • nonEvolutionGenU K + d₁ • nonEvolutionGenW K := by
    have h := congrArg Subtype.val (hexp (c i₁))
    simpa [b₂, a₁, d₁] using h
  have hc₂ : (c i₂ : OfMatrix (nonEvolutionSubalgMatrix K)) =
      a₂ • nonEvolutionGenU K + d₂ • nonEvolutionGenW K := by
    have h := congrArg Subtype.val (hexp (c i₂))
    simpa [b₂, a₂, d₂] using h
  have hmul0 : (a₁ * a₂) • nonEvolutionGenU K + (a₁ * d₂ + a₂ * d₁) • nonEvolutionGenW K = 0 := by
    rw [← linearCombination_genU_genW_mul, ← hc₁, ← hc₂]
    exact congrArg Subtype.val ((isNaturalBasis_iff c).mp hc i₁ i₂ hne)
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_nonEvolutionGen K)
    ![a₁ * a₂, a₁ * d₂ + a₂ * d₁] (by simpa [Fin.sum_univ_two] using hmul0)
  have ha₁a₂ : a₁ * a₂ = 0 := by simpa using hlin 0
  have hcross : a₁ * d₂ + a₂ * d₁ = 0 := by simpa using hlin 1
  rcases mul_eq_zero.mp ha₁a₂ with ha₁ | ha₂
  · have hd₁ : d₁ ≠ 0 := fun hd0 ↦ c.ne_zero i₁ <| by
      rw [hexp (c i₁)]
      change a₁ • b₂ 0 + d₁ • b₂ 1 = 0
      simp [ha₁, hd0]
    have ha₂ : a₂ = 0 := by
      rw [ha₁, zero_mul, zero_add] at hcross
      exact (mul_eq_zero.mp hcross).resolve_right hd₁
    have hdep : d₂ • c i₁ = d₁ • c i₂ := by
      rw [hexp (c i₁), hexp (c i₂)]
      change d₂ • (a₁ • b₂ 0 + d₁ • b₂ 1) = d₁ • (a₂ • b₂ 0 + d₂ • b₂ 1)
      rw [ha₁, ha₂, zero_smul, zero_add, zero_add, smul_smul, smul_smul, mul_comm]
    have hd₂ : d₂ = 0 := by
      have hr := congrArg (fun z ↦ c.repr z i₁) hdep
      simpa [c.repr_self, hne.symm] using hr
    exact c.ne_zero i₂ (by rw [hexp (c i₂)]; change a₂ • b₂ 0 + d₂ • b₂ 1 = 0; simp [ha₂, hd₂])
  · have hd₂ : d₂ ≠ 0 := fun hd0 ↦ c.ne_zero i₂ <| by
      rw [hexp (c i₂)]
      change a₂ • b₂ 0 + d₂ • b₂ 1 = 0
      simp [ha₂, hd0]
    have ha₁ : a₁ = 0 := by
      rw [ha₂, zero_mul, add_zero] at hcross
      exact (mul_eq_zero.mp hcross).resolve_right hd₂
    have hdep : d₂ • c i₁ = d₁ • c i₂ := by
      rw [hexp (c i₁), hexp (c i₂)]
      change d₂ • (a₁ • b₂ 0 + d₁ • b₂ 1) = d₁ • (a₂ • b₂ 0 + d₂ • b₂ 1)
      rw [ha₁, ha₂, zero_smul, zero_add, zero_add, smul_smul, smul_smul, mul_comm]
    have hd₁ : d₁ = 0 := by
      have hr := congrArg (fun z ↦ c.repr z i₂) hdep
      exact (by simpa [c.repr_self, hne] using hr : 0 = d₁).symm
    exact c.ne_zero i₁ (by rw [hexp (c i₁)]; change a₁ • b₂ 0 + d₁ • b₂ 1 = 0; simp [ha₁, hd₁])

/-- Over any field `K`, the `2`-dimensional subalgebra `nonEvolutionSubalg K` of the
`3`-dimensional evolution algebra `OfMatrix (nonEvolutionSubalgMatrix K)` is not an evolution
algebra. -/
theorem not_isEvolutionAlgebra_nonEvolutionSubalg (K : Type*) [Field K] :
    ¬ IsEvolutionAlgebra K (nonEvolutionSubalg K) := by
  rw [isEvolutionAlgebra_iff_exists_basis]
  rintro ⟨_, c, hc⟩
  exact not_isNaturalBasis_nonEvolutionSubalg c hc

end NonEvolutionSubalgebraWitness

end EvolutionAlgebra
