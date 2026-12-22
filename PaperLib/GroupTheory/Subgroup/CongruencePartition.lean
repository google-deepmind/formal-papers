module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.Perm.Fin

/-!
# Group Congruence Partitions and André's Kernel Division Ring Theorem

This module develops the group-theoretic theory of congruence partitions (spreads of subgroups) on
arbitrary multiplicative and additive groups, proves normality of partition components and
automatic commutativity of any group admitting a congruence partition, constructs André's kernel
endomorphism subring and upgrades it to a division ring with compatible vector space structures on
the ambient group and every partition component, derives the divisibility-versus-prime-exponent
characteristic dichotomy, and exhibits domain-authentic positive and negative witnesses.

## Main declarations

- **Congruence partition predicates and multiplicative/additive transport**:
  - `Subgroup.IsCongruencePartition`, `Subgroup.isCongruencePartition_iff`,
    `Subgroup.isCongruencePartition_def`, `AddSubgroup.IsCongruencePartition`,
    `AddSubgroup.isCongruencePartition_iff`, `AddSubgroup.isCongruencePartition_def`:
    multiplicative and additive congruence partitions of groups.
  - `Subgroup.isCongruencePartition_toAddSubgroup_iff`,
    `Subgroup.isCongruencePartition_comp_toAddSubgroup_iff`,
    `Subgroup.IsCongruencePartition.toAddSubgroup`,
    `Subgroup.isCongruencePartition_toAddSubgroup'_iff`,
    `AddSubgroup.isCongruencePartition_toSubgroup_iff`,
    `AddSubgroup.isCongruencePartition_comp_toSubgroup_iff`,
    `AddSubgroup.IsCongruencePartition.toSubgroup`,
    `AddSubgroup.isCongruencePartition_toSubgroup'_iff`: equivalences across `Additive` and
    `Multiplicative`.
- **Unique decomposition, normality, and automatic commutativity**:
  - `Subgroup.IsCongruencePartition.nontrivial`,
    `Subgroup.IsCongruencePartition.existsUnique_mem_of_ne_one`,
    `Subgroup.IsCongruencePartition.eq_of_mul_eq_mul`, `Subgroup.IsCongruencePartition.isCompl`,
    `Subgroup.IsCongruencePartition.normal`, `Subgroup.IsCongruencePartition.isMulCommutative`,
    `AddSubgroup.IsCongruencePartition.nontrivial`, `AddSubgroup.IsCongruencePartition.normal`,
    `AddSubgroup.IsCongruencePartition.isAddCommutative`.
- **André's Kernel Division Ring Theorem**:
  - `AddSubgroup.congruenceKernel`, `AddSubgroup.congruenceKernel_def`,
    `AddSubgroup.mem_congruenceKernel_iff`, `AddSubgroup.congruenceKernel_smul_def`,
    `AddSubgroup.instModuleCongruenceKernelComponent`, `AddSubgroup.congruenceKernelSubmodule`:
    André's kernel subring of `AddMonoid.End A` and left module structures on `A` and every `T i`.
  - `AddSubgroup.IsCongruencePartition.injective_of_mem_congruenceKernel`,
    `AddSubgroup.IsCongruencePartition.exists_mem_apply_eq_of_mem_congruenceKernel`,
    `AddSubgroup.IsCongruencePartition.surjective_of_mem_congruenceKernel`,
    `AddSubgroup.IsCongruencePartition.bijective_of_mem_congruenceKernel`,
    `AddSubgroup.IsCongruencePartition.nontrivial_congruenceKernel`,
    `AddSubgroup.congruenceKernelDivisionRing`: bijectivity of nonzero kernel endomorphisms and the
    canonical `DivisionRing (congruenceKernel T)` structure.
- **Characteristic dichotomy**:
  - `Module.divisibleByNatOfDivisionRingCharZero`,
    `AddSubgroup.IsCongruencePartition.divisibleBy_or_exists_prime_nsmul_eq_zero`,
    `AddSubgroup.IsCongruencePartition.surjective_nsmul_or_exists_prime_nsmul_eq_zero`,
    `Subgroup.IsCongruencePartition.rootableBy_or_exists_prime_pow_eq_one`,
    `Subgroup.IsCongruencePartition.surjective_pow_or_exists_prime_pow_eq_one`.
- **Planar line spreads and `[Nontrivial]` witnesses**:
  - `AddSubgroup.planarLineSpread`, `AddSubgroup.isCongruencePartition_planarLineSpread`,
    `AddSubgroup.isCongruencePartition_planarLineSpread_rat`,
    `AddSubgroup.isCongruencePartition_planarLineSpread_zmod_two`,
    `AddSubgroup.exists_isCongruencePartition_witness`,
    `AddSubgroup.not_isCongruencePartition_fin_two`,
    `AddSubgroup.not_isCongruencePartition_ratCoordinateAxes`,
    `Subgroup.isCongruencePartition_toSubgroup_planarLineSpread_rat`,
    `Subgroup.not_isCongruencePartition_of_not_isMulCommutative`,
    `Subgroup.not_isCongruencePartition_dihedralGroup_three`,
    `Subgroup.not_isCongruencePartition_perm_fin_three`.

## References

* Koen Thas, *Infinite cyclic projective skew translation quadrangles do not exist*,
  arXiv:2206.06812 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### Multiplicative and Additive Congruence Partitions -/

namespace Subgroup

/-- A family `T : J → Subgroup G` is a **congruence partition** of `G` if `J` contains at least
three distinct indices, every component `T i` is nontrivial, distinct components have trivial
intersection and pointwise product equal to `G`, and the union of all components covers `G`. -/
@[mk_iff]
structure IsCongruencePartition {G : Type*} [Group G] {J : Type*} (T : J → Subgroup G) : Prop where
  /-- There exist at least three pairwise distinct indices in `J`. -/
  exists_three_ne : ∃ i j k : J, i ≠ j ∧ i ≠ k ∧ j ≠ k
  /-- Every component subgroup is nontrivial. -/
  ne_bot : ∀ i : J, T i ≠ ⊥
  /-- Distinct component subgroups intersect trivially. -/
  disjoint : Pairwise fun i j ↦ T i ⊓ T j = ⊥
  /-- Any two distinct component subgroups have pointwise product equal to `G`. -/
  mul_eq_univ : ∀ ⦃i j : J⦄, i ≠ j → (T i : Set G) * (T j : Set G) = Set.univ
  /-- The union of all component subgroups covers `G`. -/
  iUnion_eq_univ : ⋃ i : J, (T i : Set G) = Set.univ

/-- Definitional unfolding of `Subgroup.IsCongruencePartition`. -/
theorem isCongruencePartition_def {G : Type*} [Group G] {J : Type*} (T : J → Subgroup G) :
    IsCongruencePartition T ↔
      (∃ i j k : J, i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
        (∀ i : J, T i ≠ ⊥) ∧
        (Pairwise fun i j ↦ T i ⊓ T j = ⊥) ∧
        (∀ ⦃i j : J⦄, i ≠ j → (T i : Set G) * (T j : Set G) = Set.univ) ∧
        ⋃ i : J, (T i : Set G) = Set.univ :=
  isCongruencePartition_iff T

end Subgroup

namespace AddSubgroup

/-- A family `T : J → AddSubgroup A` is an **additive congruence partition** of `A` if `J`
contains at least three distinct indices, every component `T i` is nontrivial, distinct components
have trivial intersection and pointwise sum equal to `A`, and the union of all components covers
`A`. -/
@[mk_iff]
structure IsCongruencePartition {A : Type*} [AddGroup A] {J : Type*}
    (T : J → AddSubgroup A) : Prop where
  /-- There exist at least three pairwise distinct indices in `J`. -/
  exists_three_ne : ∃ i j k : J, i ≠ j ∧ i ≠ k ∧ j ≠ k
  /-- Every component additive subgroup is nontrivial. -/
  ne_bot : ∀ i : J, T i ≠ ⊥
  /-- Distinct component additive subgroups intersect trivially. -/
  disjoint : Pairwise fun i j ↦ T i ⊓ T j = ⊥
  /-- Any two distinct component additive subgroups have pointwise sum equal to `A`. -/
  add_eq_univ : ∀ ⦃i j : J⦄, i ≠ j → (T i : Set A) + (T j : Set A) = Set.univ
  /-- The union of all component additive subgroups covers `A`. -/
  iUnion_eq_univ : ⋃ i : J, (T i : Set A) = Set.univ

/-- Definitional unfolding of `AddSubgroup.IsCongruencePartition`. -/
theorem isCongruencePartition_def {A : Type*} [AddGroup A] {J : Type*} (T : J → AddSubgroup A) :
    IsCongruencePartition T ↔
      (∃ i j k : J, i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
        (∀ i : J, T i ≠ ⊥) ∧
        (Pairwise fun i j ↦ T i ⊓ T j = ⊥) ∧
        (∀ ⦃i j : J⦄, i ≠ j → (T i : Set A) + (T j : Set A) = Set.univ) ∧
        ⋃ i : J, (T i : Set A) = Set.univ :=
  isCongruencePartition_iff T

end AddSubgroup

/-! ### Multiplicative / Additive Bridge Lemmas -/

namespace Subgroup

section Bridge
variable {G : Type*} [Group G] {J : Type*}

/-- Post-composing a subgroup family `T : J → Subgroup G` with `Subgroup.toAddSubgroup` yields an
additive congruence partition of `Additive G` if and only if `T` is a congruence partition of
`G`. -/
theorem isCongruencePartition_toAddSubgroup_iff {T : J → Subgroup G} :
    AddSubgroup.IsCongruencePartition (fun i ↦ Subgroup.toAddSubgroup (T i)) ↔
      IsCongruencePartition T := by
  rw [AddSubgroup.isCongruencePartition_iff, isCongruencePartition_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine forall_congr' fun i ↦ not_congr ?_
    rw [← Subgroup.toAddSubgroup.map_bot]
    exact Subgroup.toAddSubgroup.eq_iff_eq
  · refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
    change Subgroup.toAddSubgroup (T i) ⊓ Subgroup.toAddSubgroup (T j) = ⊥ ↔ T i ⊓ T j = ⊥
    rw [← Subgroup.toAddSubgroup.map_inf, ← Subgroup.toAddSubgroup.map_bot]
    exact Subgroup.toAddSubgroup.eq_iff_eq
  · refine ⟨fun h i j hij ↦ Set.eq_univ_of_forall fun g ↦ ?_,
      fun h i j hij ↦ Set.eq_univ_of_forall fun a ↦ ?_⟩
    · have hmem : Additive.ofMul g ∈ (Subgroup.toAddSubgroup (T i) : Set (Additive G)) +
          (Subgroup.toAddSubgroup (T j) : Set (Additive G)) := by rw [h hij]; trivial
      rcases Set.mem_add.mp hmem with ⟨a, ha, b, hb, hab⟩
      exact Set.mem_mul.mpr ⟨Additive.toMul a, ha, Additive.toMul b, hb,
        congrArg Additive.toMul hab⟩
    · have hmem : Additive.toMul a ∈ (T i : Set G) * (T j : Set G) := by rw [h hij]; trivial
      rcases Set.mem_mul.mp hmem with ⟨x, hx, y, hy, hxy⟩
      exact Set.mem_add.mpr ⟨Additive.ofMul x, hx, Additive.ofMul y, hy,
        congrArg Additive.ofMul hxy⟩
  · refine ⟨fun h ↦ Set.eq_univ_of_forall fun g ↦ ?_, fun h ↦ Set.eq_univ_of_forall fun a ↦ ?_⟩
    · have hmem : Additive.ofMul g ∈
          ⋃ i : J, (Subgroup.toAddSubgroup (T i) : Set (Additive G)) := by rw [h]; trivial
      exact Set.mem_iUnion.mpr (Set.mem_iUnion.mp hmem)
    · have hmem : Additive.toMul a ∈ ⋃ i : J, (T i : Set G) := by rw [h]; trivial
      exact Set.mem_iUnion.mpr (Set.mem_iUnion.mp hmem)

/-- Composition form of `Subgroup.isCongruencePartition_toAddSubgroup_iff`. -/
@[simp, grind =]
theorem isCongruencePartition_comp_toAddSubgroup_iff {T : J → Subgroup G} :
    AddSubgroup.IsCongruencePartition (Subgroup.toAddSubgroup ∘ T) ↔ IsCongruencePartition T :=
  isCongruencePartition_toAddSubgroup_iff

/-- Forward implication from `Subgroup.IsCongruencePartition` to
`AddSubgroup.IsCongruencePartition` on `Additive G`. -/
theorem IsCongruencePartition.toAddSubgroup {T : J → Subgroup G} (hT : IsCongruencePartition T) :
    AddSubgroup.IsCongruencePartition (fun i ↦ Subgroup.toAddSubgroup (T i)) :=
  isCongruencePartition_toAddSubgroup_iff.mpr hT

/-- Transport of `Subgroup.IsCongruencePartition` on `Multiplicative A` along
`Subgroup.toAddSubgroup'`. -/
theorem isCongruencePartition_toAddSubgroup'_iff {A : Type*} [AddGroup A]
    {T : J → Subgroup (Multiplicative A)} :
    AddSubgroup.IsCongruencePartition (fun i ↦ Subgroup.toAddSubgroup' (T i)) ↔
      IsCongruencePartition T :=
  isCongruencePartition_toAddSubgroup_iff (G := Multiplicative A) (T := T)

end Bridge

end Subgroup

namespace AddSubgroup

section Bridge
variable {A : Type*} [AddGroup A] {J : Type*}

/-- Post-composing an additive subgroup family `T : J → AddSubgroup A` with
`AddSubgroup.toSubgroup` yields a congruence partition of `Multiplicative A` if and only if `T` is
an additive congruence partition of `A`. -/
theorem isCongruencePartition_toSubgroup_iff {T : J → AddSubgroup A} :
    Subgroup.IsCongruencePartition (fun i ↦ AddSubgroup.toSubgroup (T i)) ↔
      IsCongruencePartition T :=
  (Subgroup.isCongruencePartition_toAddSubgroup'_iff (A := A)
    (T := fun i ↦ AddSubgroup.toSubgroup (T i))).symm

/-- Composition form of `AddSubgroup.isCongruencePartition_toSubgroup_iff`. -/
@[simp, grind =]
theorem isCongruencePartition_comp_toSubgroup_iff {T : J → AddSubgroup A} :
    Subgroup.IsCongruencePartition (AddSubgroup.toSubgroup ∘ T) ↔ IsCongruencePartition T :=
  isCongruencePartition_toSubgroup_iff

/-- Forward implication from `AddSubgroup.IsCongruencePartition` to
`Subgroup.IsCongruencePartition` on `Multiplicative A`. -/
theorem IsCongruencePartition.toSubgroup {T : J → AddSubgroup A} (hT : IsCongruencePartition T) :
    Subgroup.IsCongruencePartition (fun i ↦ AddSubgroup.toSubgroup (T i)) :=
  isCongruencePartition_toSubgroup_iff.mpr hT

/-- Transport of `AddSubgroup.IsCongruencePartition` on `Additive G` along
`AddSubgroup.toSubgroup'`. -/
theorem isCongruencePartition_toSubgroup'_iff {G : Type*} [Group G]
    {T : J → AddSubgroup (Additive G)} :
    Subgroup.IsCongruencePartition (fun i ↦ AddSubgroup.toSubgroup' (T i)) ↔
      IsCongruencePartition T :=
  (Subgroup.isCongruencePartition_toAddSubgroup_iff (G := G)
    (T := fun i ↦ AddSubgroup.toSubgroup' (T i))).symm

end Bridge

end AddSubgroup

/-! ### Normality, Commutativity, and Basic Structural Properties -/

namespace Subgroup

section CoreProperties
variable {G : Type*} [Group G] {J : Type*} {T : J → Subgroup G}

/-- Every component of a congruence partition contains a non-identity element. -/
theorem IsCongruencePartition.exists_ne_one (hT : IsCongruencePartition T) (i : J) :
    ∃ g ∈ T i, g ≠ 1 := by
  by_contra h; push Not at h
  exact hT.ne_bot i (eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (h g hg))

/-- Every component of a congruence partition is a `Nontrivial` subgroup. -/
theorem IsCongruencePartition.nontrivial_component (hT : IsCongruencePartition T) (i : J) :
    Nontrivial (T i) := by
  obtain ⟨g, hg, hne⟩ := hT.exists_ne_one i
  exact ⟨⟨1, ⟨g, hg⟩, fun h ↦ hne (congrArg Subtype.val h).symm⟩⟩

/-- Any group admitting a congruence partition is `Nontrivial`. -/
theorem IsCongruencePartition.nontrivial (hT : IsCongruencePartition T) : Nontrivial G := by
  obtain ⟨i, _, _, _, _, _⟩ := hT.exists_three_ne
  obtain ⟨g, _, hne⟩ := hT.exists_ne_one i
  exact ⟨⟨1, g, hne.symm⟩⟩

/-- Every element of `G` belongs to some component of a congruence partition. -/
theorem IsCongruencePartition.exists_mem (hT : IsCongruencePartition T) (g : G) :
    ∃ i : J, g ∈ T i := by
  have hmem : g ∈ ⋃ i : J, (T i : Set G) := by rw [hT.iUnion_eq_univ]; trivial
  exact Set.mem_iUnion.mp hmem

/-- Any non-identity element of `G` belongs to at most one component of a congruence partition. -/
theorem IsCongruencePartition.index_eq_of_mem (hT : IsCongruencePartition T) {g : G} (hg : g ≠ 1)
    {i j : J} (hi : g ∈ T i) (hj : g ∈ T j) : i = j := by
  by_contra hij
  have hbot : g ∈ (⊥ : Subgroup G) := hT.disjoint hij ▸ ⟨hi, hj⟩
  exact hg (Subgroup.mem_bot.mp hbot)

/-- Every non-identity element of `G` belongs to a unique component of a congruence partition. -/
theorem IsCongruencePartition.existsUnique_mem_of_ne_one (hT : IsCongruencePartition T) {g : G}
    (hg : g ≠ 1) : ∃! i : J, g ∈ T i := by
  obtain ⟨i, hi⟩ := hT.exists_mem g
  exact ⟨i, hi, fun j hj ↦ hT.index_eq_of_mem hg hj hi⟩

/-- Given any two indices `i, j : J` in a congruence partition of `G`, there exists a third index
distinct from both `i` and `j`. -/
theorem IsCongruencePartition.exists_ne_of_ne (hT : IsCongruencePartition T) (i j : J) :
    ∃ k : J, k ≠ i ∧ k ≠ j := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hT.exists_three_ne
  by_cases hai : a = i
  · subst hai
    by_cases hbj : b = j
    · subst hbj; exact ⟨c, hac.symm, hbc.symm⟩
    · exact ⟨b, hab.symm, hbj⟩
  · by_cases haj : a = j
    · subst haj
      by_cases hbi : b = i
      · subst hbi; exact ⟨c, hbc.symm, hac.symm⟩
      · exact ⟨b, hbi, hab.symm⟩
    · exact ⟨a, hai, haj⟩

/-- Given distinct indices `i ≠ j`, every element `g ∈ G` admits a factorization `g = a * b` with
`a ∈ T i` and `b ∈ T j`. -/
theorem IsCongruencePartition.exists_mul_eq (hT : IsCongruencePartition T) {i j : J} (hij : i ≠ j)
    (g : G) : ∃ a ∈ T i, ∃ b ∈ T j, a * b = g := by
  have hmem : g ∈ (T i : Set G) * (T j : Set G) := by rw [hT.mul_eq_univ hij]; trivial
  rcases Set.mem_mul.mp hmem with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, ha, b, hb, hab⟩

/-- Distinct components of a congruence partition have unique product decompositions: if `i ≠ j`,
`a₁, a₂ ∈ T i`, `b₁, b₂ ∈ T j`, and `a₁ * b₁ = a₂ * b₂`, then `a₁ = a₂` and `b₁ = b₂`. -/
theorem IsCongruencePartition.eq_of_mul_eq_mul (hT : IsCongruencePartition T) {i j : J}
    (hij : i ≠ j) {a₁ a₂ b₁ b₂ : G} (ha₁ : a₁ ∈ T i) (ha₂ : a₂ ∈ T i)
    (hb₁ : b₁ ∈ T j) (hb₂ : b₂ ∈ T j) (heq : a₁ * b₁ = a₂ * b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hrel : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
    calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
      _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [heq]
      _ = b₂ * b₁⁻¹ := by group
  have hbot : a₂⁻¹ * a₁ ∈ (⊥ : Subgroup G) := hT.disjoint hij ▸
    ⟨(T i).mul_mem ((T i).inv_mem ha₂) ha₁, hrel.symm ▸ (T j).mul_mem hb₂ ((T j).inv_mem hb₁)⟩
  have ha : a₂ = a₁ := inv_mul_eq_one.mp (Subgroup.mem_bot.mp hbot)
  subst ha; exact ⟨rfl, mul_left_cancel heq⟩

/-- Distinct components of a congruence partition are lattice complements (`IsCompl (T i) (T j)`).
-/
theorem IsCongruencePartition.isCompl (hT : IsCongruencePartition T) {i j : J} (hij : i ≠ j) :
    IsCompl (T i) (T j) := by
  refine ⟨disjoint_iff.mpr (hT.disjoint hij), codisjoint_iff.mpr (eq_top_iff.mpr fun g _ ↦ ?_)⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := hT.exists_mul_eq hij g
  exact Subgroup.mul_mem_sup ha hb

/-- Every component `T i` of a congruence partition of `G` is a normal subgroup of `G`. -/
theorem IsCongruencePartition.normal (hT : IsCongruencePartition T) (i : J) : (T i).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  by_cases hx1 : x = 1
  · subst hx1; simp
  obtain ⟨k, hk⟩ := hT.exists_mem (g * x * g⁻¹)
  by_cases hki : k = i
  · subst hki; exact hk
  · exfalso
    obtain ⟨u, hu, v, hv, huv⟩ := hT.exists_mul_eq hki g
    have hconj : g * x * g⁻¹ = u * (v * x * v⁻¹) * u⁻¹ := by rw [← huv]; group
    have hvxv_i : v * x * v⁻¹ ∈ T i := (T i).mul_mem ((T i).mul_mem hv hx) ((T i).inv_mem hv)
    have hvxv_k : v * x * v⁻¹ ∈ T k := by
      have h1 := (T k).mul_mem ((T k).mul_mem ((T k).inv_mem hu) (hconj ▸ hk)) hu
      have hsimp : u⁻¹ * (u * (v * x * v⁻¹) * u⁻¹) * u = v * x * v⁻¹ := by group
      rwa [hsimp] at h1
    have hmid1 : v * x * v⁻¹ = 1 := Subgroup.mem_bot.mp (hT.disjoint hki ▸ ⟨hvxv_k, hvxv_i⟩)
    exact hx1 (by calc x = v⁻¹ * (v * x * v⁻¹) * v := by group
      _ = 1 := by rw [hmid1]; group)

/-- Elements lying in distinct components of a congruence partition commute. -/
theorem IsCongruencePartition.commute_of_ne (hT : IsCongruencePartition T) {i j : J} (hij : i ≠ j)
    {a b : G} (ha : a ∈ T i) (hb : b ∈ T j) : Commute a b := by
  have hcomm_i : a * b * a⁻¹ * b⁻¹ ∈ T i := by
    simpa [mul_assoc] using (T i).mul_mem ha ((hT.normal i).conj_mem a⁻¹ ((T i).inv_mem ha) b)
  have hcomm_j : a * b * a⁻¹ * b⁻¹ ∈ T j :=
    (T j).mul_mem ((hT.normal j).conj_mem b hb a) ((T j).inv_mem hb)
  have h1 : a * b * a⁻¹ * b⁻¹ = 1 := Subgroup.mem_bot.mp (hT.disjoint hij ▸ ⟨hcomm_i, hcomm_j⟩)
  rw [Commute, SemiconjBy]
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = b * a := by rw [h1, one_mul]

/-- Every group admitting a congruence partition is commutative (`IsMulCommutative G`). -/
theorem IsCongruencePartition.isMulCommutative (hT : IsCongruencePartition T) :
    IsMulCommutative G := by
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨i, hi⟩ := hT.exists_mem x
  obtain ⟨j, hj⟩ := hT.exists_mem y
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hki, _⟩ := hT.exists_ne_of_ne i i
    obtain ⟨c, hc, hc_ne⟩ := hT.exists_ne_one k
    have hxc : Commute x c := hT.commute_of_ne hki.symm hi hc
    obtain ⟨m, hm⟩ := hT.exists_mem (y * c)
    have hmi : m ≠ i := fun h ↦ by
      subst h
      have hc_in_m : c ∈ T m := by simpa using (T m).mul_mem ((T m).inv_mem hj) hm
      exact hki (hT.index_eq_of_mem hc_ne hc hc_in_m)
    have hxyc : Commute x (y * c) := hT.commute_of_ne hmi.symm hi hm
    exact mul_right_cancel (b := c) <| by
      calc x * y * c = x * (y * c) := by rw [mul_assoc]
        _ = (y * c) * x := hxyc.eq
        _ = y * (c * x) := by rw [mul_assoc]
        _ = y * (x * c) := by rw [hxc.symm.eq]
        _ = y * x * c := by rw [mul_assoc]
  · exact (hT.commute_of_ne hij hi hj).eq

end CoreProperties

end Subgroup

namespace AddSubgroup

section CoreProperties
variable {A : Type*} [AddGroup A] {J : Type*} {T : J → AddSubgroup A}

/-- Every component of an additive congruence partition contains a nonzero element. -/
theorem IsCongruencePartition.exists_ne_zero (hT : IsCongruencePartition T) (i : J) :
    ∃ a ∈ T i, a ≠ 0 := by
  by_contra h; push Not at h
  exact hT.ne_bot i (eq_bot_iff.mpr fun a ha ↦ AddSubgroup.mem_bot.mpr (h a ha))

/-- Every component of an additive congruence partition is a `Nontrivial` additive subgroup. -/
theorem IsCongruencePartition.nontrivial_component (hT : IsCongruencePartition T) (i : J) :
    Nontrivial (T i) := by
  obtain ⟨a, ha, hne⟩ := hT.exists_ne_zero i
  exact ⟨⟨0, ⟨a, ha⟩, fun h ↦ hne (congrArg Subtype.val h).symm⟩⟩

/-- Any additive group admitting an additive congruence partition is `Nontrivial`. -/
theorem IsCongruencePartition.nontrivial (hT : IsCongruencePartition T) : Nontrivial A := by
  obtain ⟨i, _, _, _, _, _⟩ := hT.exists_three_ne
  obtain ⟨a, _, hne⟩ := hT.exists_ne_zero i
  exact ⟨⟨0, a, hne.symm⟩⟩

/-- Every element of `A` belongs to some component of an additive congruence partition. -/
theorem IsCongruencePartition.exists_mem (hT : IsCongruencePartition T) (a : A) :
    ∃ i : J, a ∈ T i := by
  have hmem : a ∈ ⋃ i : J, (T i : Set A) := by rw [hT.iUnion_eq_univ]; trivial
  exact Set.mem_iUnion.mp hmem

/-- Any nonzero element of `A` belongs to at most one component of an additive congruence
partition. -/
theorem IsCongruencePartition.index_eq_of_mem (hT : IsCongruencePartition T) {a : A} (ha : a ≠ 0)
    {i j : J} (hi : a ∈ T i) (hj : a ∈ T j) : i = j := by
  by_contra hij
  exact ha (AddSubgroup.mem_bot.mp (hT.disjoint hij ▸ ⟨hi, hj⟩))

/-- Every nonzero element of `A` belongs to a unique component of an additive congruence
partition. -/
theorem IsCongruencePartition.existsUnique_mem_of_ne_zero (hT : IsCongruencePartition T) {a : A}
    (ha : a ≠ 0) : ∃! i : J, a ∈ T i := by
  obtain ⟨i, hi⟩ := hT.exists_mem a
  exact ⟨i, hi, fun j hj ↦ hT.index_eq_of_mem ha hj hi⟩

/-- Given any two indices `i, j : J` in an additive congruence partition, there exists a third
index distinct from both `i` and `j`. -/
theorem IsCongruencePartition.exists_ne_of_ne (hT : IsCongruencePartition T) (i j : J) :
    ∃ k : J, k ≠ i ∧ k ≠ j :=
  hT.toSubgroup.exists_ne_of_ne i j

/-- Given distinct indices `i ≠ j`, every element `x ∈ A` decomposes as `x = a + b` with
`a ∈ T i` and `b ∈ T j`. -/
theorem IsCongruencePartition.exists_add_eq (hT : IsCongruencePartition T) {i j : J} (hij : i ≠ j)
    (x : A) : ∃ a ∈ T i, ∃ b ∈ T j, a + b = x := by
  have hmem : x ∈ (T i : Set A) + (T j : Set A) := by rw [hT.add_eq_univ hij]; trivial
  rcases Set.mem_add.mp hmem with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, ha, b, hb, hab⟩

/-- Distinct components of an additive congruence partition have unique sum decompositions: if
`i ≠ j`, `a₁, a₂ ∈ T i`, `b₁, b₂ ∈ T j`, and `a₁ + b₁ = a₂ + b₂`, then `a₁ = a₂` and `b₁ = b₂`. -/
theorem IsCongruencePartition.eq_of_add_eq_add (hT : IsCongruencePartition T) {i j : J}
    (hij : i ≠ j) {a₁ a₂ b₁ b₂ : A} (ha₁ : a₁ ∈ T i) (ha₂ : a₂ ∈ T i)
    (hb₁ : b₁ ∈ T j) (hb₂ : b₂ ∈ T j) (heq : a₁ + b₁ = a₂ + b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hmul : Multiplicative.ofAdd a₁ * Multiplicative.ofAdd b₁ =
      Multiplicative.ofAdd a₂ * Multiplicative.ofAdd b₂ := by rw [← ofAdd_add, ← ofAdd_add, heq]
  have h := hT.toSubgroup.eq_of_mul_eq_mul hij ha₁ ha₂ hb₁ hb₂ hmul
  exact ⟨Multiplicative.ofAdd.injective h.1, Multiplicative.ofAdd.injective h.2⟩

/-- Distinct components of an additive congruence partition are lattice complements
(`IsCompl (T i) (T j)`). -/
theorem IsCongruencePartition.isCompl (hT : IsCongruencePartition T) {i j : J} (hij : i ≠ j) :
    IsCompl (T i) (T j) := by
  refine ⟨disjoint_iff.mpr (hT.disjoint hij), codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := hT.exists_add_eq hij x
  exact AddSubgroup.add_mem_sup ha hb

/-- Every component `T i` of an additive congruence partition of `A` is a normal additive subgroup
of `A`. -/
theorem IsCongruencePartition.normal (hT : IsCongruencePartition T) (i : J) : (T i).Normal :=
  ⟨fun x hx g ↦ (hT.toSubgroup.normal i).conj_mem (Multiplicative.ofAdd x) hx
    (Multiplicative.ofAdd g)⟩

/-- Every additive group admitting an additive congruence partition is commutative
(`IsAddCommutative A`). -/
theorem IsCongruencePartition.isAddCommutative (hT : IsCongruencePartition T) :
    IsAddCommutative A := by
  have _ : IsMulCommutative (Multiplicative A) := hT.toSubgroup.isMulCommutative
  exact ⟨⟨fun a b ↦ Multiplicative.ofAdd.injective (by
    rw [ofAdd_add, ofAdd_add]
    exact mul_comm' (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))⟩⟩

end CoreProperties

/-! ### André's Kernel Division Ring Theorem -/

section CongruenceKernel
variable {A : Type*} [AddCommGroup A] {J : Type*}

/-- **André's kernel** of a family `T : J → AddSubgroup A` of additive subgroups of `A`: the
subring of `AddMonoid.End A` consisting of all additive endomorphisms `φ : A →+ A` that leave
every component `T i` invariant (`∀ i, ∀ a ∈ T i, φ a ∈ T i`). -/
def congruenceKernel (T : J → AddSubgroup A) : Subring (AddMonoid.End A) where
  carrier := {φ : AddMonoid.End A | ∀ i : J, ∀ a ∈ T i, φ a ∈ T i}
  mul_mem' {_ ψ} hφ hψ i a ha := hφ i (ψ a) (hψ i a ha)
  one_mem' _ _ ha := ha
  add_mem' hφ hψ i a ha := (T i).add_mem (hφ i a ha) (hψ i a ha)
  zero_mem' i _ _ := (T i).zero_mem
  neg_mem' hφ i a ha := (T i).neg_mem (hφ i a ha)

/-- Carrier characterization of `AddSubgroup.congruenceKernel`. -/
theorem congruenceKernel_def (T : J → AddSubgroup A) :
    (congruenceKernel T : Set (AddMonoid.End A)) =
      {φ : AddMonoid.End A | ∀ i : J, ∀ a ∈ T i, φ a ∈ T i} := rfl

/-- An endomorphism `φ : AddMonoid.End A` belongs to `AddSubgroup.congruenceKernel T` if and only
if it maps each `T i` into itself. -/
@[simp, grind =]
theorem mem_congruenceKernel_iff {T : J → AddSubgroup A} {φ : AddMonoid.End A} :
    φ ∈ congruenceKernel T ↔ ∀ i : J, ∀ a ∈ T i, φ a ∈ T i := Iff.rfl

/-- `A` carries a canonical `Module (congruenceKernel T) A` structure acting by evaluation:
`φ • a = φ.1 a`. -/
@[simp, grind =]
theorem congruenceKernel_smul_def {T : J → AddSubgroup A} (φ : congruenceKernel T) (a : A) :
    φ • a = φ.val a := rfl

/-- Canonical `Module (congruenceKernel T) (T i)` structure induced by restricting endomorphisms in
`congruenceKernel T` to the invariant additive subgroup `T i`. -/
instance instModuleCongruenceKernelComponent (T : J → AddSubgroup A) (i : J) :
    Module (congruenceKernel T) (T i) where
  smul φ x := ⟨φ.val x.val, φ.property i x.val x.property⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_zero _ := Subtype.ext (map_zero _)
  smul_add _ _ _ := Subtype.ext (map_add _ _ _)
  add_smul _ _ _ := Subtype.ext rfl
  zero_smul _ := Subtype.ext rfl

/-- Coercion from `T i` to `A` commutes with scalar multiplication by `congruenceKernel T`. -/
@[simp, grind =]
theorem coe_congruenceKernel_smul_component {T : J → AddSubgroup A} {i : J}
    (φ : congruenceKernel T) (x : T i) : ((φ • x : T i) : A) = φ.val x.val := rfl

/-- Scalar compatibility between `Module (congruenceKernel T) (T i)` and
`Module (congruenceKernel T) A` via `(T i)`-linear subspace inclusion. -/
def congruenceKernelSubmodule (T : J → AddSubgroup A) (i : J) :
    Submodule (congruenceKernel T) A where
  toAddSubmonoid := (T i).toAddSubmonoid
  smul_mem' φ x hx := φ.property i x hx

/-- Membership in `AddSubgroup.congruenceKernelSubmodule T i` coincides with membership in `T i`. -/
@[simp, grind =]
theorem mem_congruenceKernelSubmodule_iff {T : J → AddSubgroup A} {i : J} {x : A} :
    x ∈ congruenceKernelSubmodule T i ↔ x ∈ T i := Iff.rfl

section PartitionBijectivity
variable {T : J → AddSubgroup A}

/-- If `T` is an additive congruence partition of `A`, then `congruenceKernel T` is a `Nontrivial`
ring (`0 ≠ 1`). -/
theorem IsCongruencePartition.nontrivial_congruenceKernel (hT : IsCongruencePartition T) :
    Nontrivial (congruenceKernel T) := by
  have _ : Nontrivial A := hT.nontrivial
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  refine ⟨⟨0, 1, fun h01 ↦ sub_ne_zero.mpr hxy ?_⟩⟩
  simpa using (congrArg (fun ψ : congruenceKernel T ↦ ψ.val (x - y)) h01).symm

/-- Key cross-component vanishing step: if `φ ∈ congruenceKernel T` vanishes at a nonzero element
`a ∈ T i`, then `φ` vanishes identically on every distinct component `T j` (`j ≠ i`). -/
theorem IsCongruencePartition.apply_eq_zero_on_ne_of_apply_eq_zero
    (hT : IsCongruencePartition T) {φ : AddMonoid.End A} (hφ : φ ∈ congruenceKernel T)
    {i j : J} (hij : i ≠ j) {a : A} (ha : a ∈ T i) (ha0 : a ≠ 0) (hφa : φ a = 0)
    {b : A} (hb : b ∈ T j) : φ b = 0 := by
  by_cases hb0 : b = 0
  · subst hb0; exact map_zero φ
  obtain ⟨m, hm⟩ := hT.exists_mem (a + b)
  have hmj : m ≠ j := fun h ↦ by
    subst h
    have ha_in_m : a ∈ T m := by simpa using (T m).sub_mem hm hb
    exact hij (hT.index_eq_of_mem ha0 ha ha_in_m)
  have hφb_m : φ b ∈ T m := by simpa [map_add, hφa] using hφ m (a + b) hm
  exact AddSubgroup.mem_bot.mp (hT.disjoint hmj.symm ▸ ⟨hφ j b hb, hφb_m⟩)

/-- Every nonzero endomorphism `φ ∈ congruenceKernel T` of an additive congruence partition `T` is
injective on `A`. -/
theorem IsCongruencePartition.injective_of_mem_congruenceKernel
    (hT : IsCongruencePartition T) {φ : AddMonoid.End A} (hφ : φ ∈ congruenceKernel T)
    (hφ0 : φ ≠ 0) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha_ker
  by_contra ha0
  obtain ⟨i, hi⟩ := hT.exists_mem a
  obtain ⟨j, hji, _⟩ := hT.exists_ne_of_ne i i
  obtain ⟨b, hb, hb0⟩ := hT.exists_ne_zero j
  have hφb : φ b = 0 := hT.apply_eq_zero_on_ne_of_apply_eq_zero hφ hji.symm hi ha0 ha_ker hb
  refine hφ0 (AddMonoidHom.ext fun x ↦ ?_)
  obtain ⟨k, hk⟩ := hT.exists_mem x
  by_cases hki : k = i
  · subst hki; exact hT.apply_eq_zero_on_ne_of_apply_eq_zero hφ hji hb hb0 hφb hk
  · exact hT.apply_eq_zero_on_ne_of_apply_eq_zero hφ (Ne.symm hki) hi ha0 ha_ker hk

/-- Every nonzero endomorphism `φ ∈ congruenceKernel T` maps each component `T j` surjectively onto
itself: for every `y ∈ T j`, there exists `x ∈ T j` with `φ x = y`. -/
theorem IsCongruencePartition.exists_mem_apply_eq_of_mem_congruenceKernel
    (hT : IsCongruencePartition T) {φ : AddMonoid.End A} (hφ : φ ∈ congruenceKernel T)
    (hφ0 : φ ≠ 0) {j : J} {y : A} (hy : y ∈ T j) : ∃ x ∈ T j, φ x = y := by
  by_cases hy0 : y = 0
  · exact ⟨0, (T j).zero_mem, by rw [hy0, map_zero]⟩
  have hinj : Function.Injective φ := hT.injective_of_mem_congruenceKernel hφ hφ0
  obtain ⟨i, hij, _⟩ := hT.exists_ne_of_ne j j
  obtain ⟨a, ha, ha0⟩ := hT.exists_ne_zero i
  have hφa_mem : φ a ∈ T i := hφ i a ha
  obtain ⟨k, hk⟩ := hT.exists_mem (φ a + y)
  have hkj : k ≠ j := fun h ↦ by
    subst h
    have hφa_in_k : φ a ∈ T k := by simpa using (T k).sub_mem hk hy
    have hφa_ne : φ a ≠ 0 := fun h0 ↦ ha0 (hinj (h0.trans (map_zero φ).symm))
    exact hij (hT.index_eq_of_mem hφa_ne hφa_mem hφa_in_k)
  obtain ⟨u, hu, b, hb, hub⟩ := hT.exists_add_eq hkj a
  have hsum_eq : φ u + φ b = (φ a + y) + (-y) := by rw [← map_add, hub, add_neg_cancel_right]
  have hpair := hT.eq_of_add_eq_add hkj (hφ k u hu) hk (hφ j b hb) ((T j).neg_mem hy) hsum_eq
  exact ⟨-b, (T j).neg_mem hb, by rw [map_neg, hpair.2, neg_neg]⟩

/-- Every nonzero endomorphism `φ ∈ congruenceKernel T` of an additive congruence partition `T` is
surjective on `A`. -/
theorem IsCongruencePartition.surjective_of_mem_congruenceKernel
    (hT : IsCongruencePartition T) {φ : AddMonoid.End A} (hφ : φ ∈ congruenceKernel T)
    (hφ0 : φ ≠ 0) : Function.Surjective φ := fun y ↦ by
  obtain ⟨j, hj⟩ := hT.exists_mem y
  obtain ⟨x, _, hx⟩ := hT.exists_mem_apply_eq_of_mem_congruenceKernel hφ hφ0 hj
  exact ⟨x, hx⟩

/-- **André's Bijectivity Theorem**: every nonzero endomorphism `φ ∈ congruenceKernel T` of an
additive congruence partition `T` is bijective (`Function.Bijective φ`). -/
theorem IsCongruencePartition.bijective_of_mem_congruenceKernel
    (hT : IsCongruencePartition T) {φ : AddMonoid.End A} (hφ : φ ∈ congruenceKernel T)
    (hφ0 : φ ≠ 0) : Function.Bijective φ :=
  ⟨hT.injective_of_mem_congruenceKernel hφ hφ0, hT.surjective_of_mem_congruenceKernel hφ hφ0⟩

/-- Subgroup-subtype form of André's Bijectivity Theorem: every nonzero element `φ` of
`congruenceKernel T` acts bijectively on `A`. -/
theorem IsCongruencePartition.bijective_congruenceKernel
    (hT : IsCongruencePartition T) {φ : congruenceKernel T} (hφ0 : φ ≠ 0) :
    Function.Bijective φ.val :=
  hT.bijective_of_mem_congruenceKernel φ.property fun h ↦ hφ0 (Subtype.ext h)

/-- Inverse additive endomorphism in `AddMonoid.End A` of a nonzero element
`φ : congruenceKernel T`, constructed via `Equiv.ofBijective`. -/
noncomputable def IsCongruencePartition.congruenceKernelSymmEnd
    (hT : IsCongruencePartition T) {φ : congruenceKernel T} (hφ0 : φ ≠ 0) : AddMonoid.End A :=
  let e := Equiv.ofBijective φ.val (hT.bijective_congruenceKernel hφ0)
  { toFun := e.symm
    map_zero' := e.symm_apply_eq.mpr (map_zero φ.val).symm
    map_add' := fun x y ↦ e.symm_apply_eq.mpr <| by
      change x + y = φ.val (e.symm x + e.symm y)
      rw [map_add]
      exact congrArg₂ (· + ·) (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm }

@[simp, grind =]
theorem IsCongruencePartition.congruenceKernelSymmEnd_apply_apply
    (hT : IsCongruencePartition T) {φ : congruenceKernel T} (hφ0 : φ ≠ 0) (a : A) :
    hT.congruenceKernelSymmEnd hφ0 (φ.val a) = a :=
  (Equiv.ofBijective φ.val (hT.bijective_congruenceKernel hφ0)).symm_apply_apply a

@[simp, grind =]
theorem IsCongruencePartition.apply_congruenceKernelSymmEnd_apply
    (hT : IsCongruencePartition T) {φ : congruenceKernel T} (hφ0 : φ ≠ 0) (a : A) :
    φ.val (hT.congruenceKernelSymmEnd hφ0 a) = a :=
  (Equiv.ofBijective φ.val (hT.bijective_congruenceKernel hφ0)).apply_symm_apply a

/-- The inverse additive endomorphism `congruenceKernelSymmEnd` of a nonzero element
`φ : congruenceKernel T` again lies in `congruenceKernel T`. -/
theorem IsCongruencePartition.symm_mem_congruenceKernel
    (hT : IsCongruencePartition T) {φ : congruenceKernel T} (hφ0 : φ ≠ 0) :
    hT.congruenceKernelSymmEnd hφ0 ∈ congruenceKernel T := by
  rw [mem_congruenceKernel_iff]
  intro i a ha
  obtain ⟨x, hx_mem, hx_eq⟩ := hT.exists_mem_apply_eq_of_mem_congruenceKernel φ.property
    (fun h ↦ hφ0 (Subtype.ext h)) ha
  rwa [← hx_eq, hT.congruenceKernelSymmEnd_apply_apply hφ0 x]

/-- Totalized inverse on `congruenceKernel T` constructed via `Equiv.ofBijective` away from `0` and
sending `0 ↦ 0`. -/
noncomputable def IsCongruencePartition.congruenceKernelInv
    (hT : IsCongruencePartition T) (φ : congruenceKernel T) : congruenceKernel T :=
  @dite _ (φ = 0) (Classical.dec _) (fun _ ↦ 0) fun hφ ↦
    ⟨hT.congruenceKernelSymmEnd hφ, hT.symm_mem_congruenceKernel hφ⟩

/-- Definitional unfolding of `IsCongruencePartition.congruenceKernelInv`. -/
theorem IsCongruencePartition.congruenceKernelInv_def
    (hT : IsCongruencePartition T) (φ : congruenceKernel T) :
    hT.congruenceKernelInv φ =
      @dite _ (φ = 0) (Classical.dec _) (fun _ ↦ 0) fun hφ ↦
        ⟨hT.congruenceKernelSymmEnd hφ, hT.symm_mem_congruenceKernel hφ⟩ := rfl

@[simp, grind =]
theorem IsCongruencePartition.congruenceKernelInv_zero (hT : IsCongruencePartition T) :
    hT.congruenceKernelInv 0 = 0 := dite_eq_left rfl

@[simp, grind =]
theorem IsCongruencePartition.congruenceKernelInv_apply_apply
    (hT : IsCongruencePartition T) {φ : congruenceKernel T} (hφ : φ ≠ 0) (a : A) :
    (hT.congruenceKernelInv φ).val (φ.val a) = a := by
  rw [congruenceKernelInv_def, dite_eq_right hφ]
  exact hT.congruenceKernelSymmEnd_apply_apply hφ a

@[simp, grind =]
theorem IsCongruencePartition.apply_congruenceKernelInv_apply
    (hT : IsCongruencePartition T) {φ : congruenceKernel T} (hφ : φ ≠ 0) (a : A) :
    φ.val ((hT.congruenceKernelInv φ).val a) = a := by
  rw [congruenceKernelInv_def, dite_eq_right hφ]
  exact hT.apply_congruenceKernelSymmEnd_apply hφ a

/-- Right inverse identity `φ * congruenceKernelInv φ = 1` in `congruenceKernel T` for `φ ≠ 0`. -/
theorem IsCongruencePartition.mul_congruenceKernelInv_cancel
    (hT : IsCongruencePartition T) {φ : congruenceKernel T} (hφ : φ ≠ 0) :
    φ * hT.congruenceKernelInv φ = 1 := by
  ext a; exact hT.apply_congruenceKernelInv_apply hφ a

/-- Left inverse identity `congruenceKernelInv φ * φ = 1` in `congruenceKernel T` for `φ ≠ 0`. -/
theorem IsCongruencePartition.congruenceKernelInv_mul_cancel
    (hT : IsCongruencePartition T) {φ : congruenceKernel T} (hφ : φ ≠ 0) :
    hT.congruenceKernelInv φ * φ = 1 := by
  ext a; exact hT.congruenceKernelInv_apply_apply hφ a

/-- **André's Kernel Division Ring**: for any additive congruence partition `T` of an additive
commutative group `A`, the endomorphism subring `AddSubgroup.congruenceKernel T` carries a canonical
`DivisionRing` structure extending its subring operations, with multiplicative inverse given by
`Equiv.ofBijective` on nonzero elements and `0⁻¹ = 0`. -/
@[instance_reducible]
noncomputable def congruenceKernelDivisionRing
    (hT : IsCongruencePartition T) : DivisionRing (congruenceKernel T) :=
  let _ : Nontrivial (congruenceKernel T) := hT.nontrivial_congruenceKernel
  { (inferInstance : Ring (congruenceKernel T)) with
    inv := hT.congruenceKernelInv
    exists_pair_ne := exists_pair_ne (congruenceKernel T)
    mul_inv_cancel := fun φ hφ ↦ hT.mul_congruenceKernelInv_cancel hφ
    inv_zero := hT.congruenceKernelInv_zero
    nnqsmul := _
    nnqsmul_def := fun _ _ ↦ rfl
    qsmul := _
    qsmul_def := fun _ _ ↦ rfl }

/-- Under `congruenceKernelDivisionRing hT`, inversion on `congruenceKernel T` coincides
definitionally with `hT.congruenceKernelInv`. -/
theorem congruenceKernelDivisionRing_inv_def
    (hT : IsCongruencePartition T) (φ : congruenceKernel T) :
    (let _ := congruenceKernelDivisionRing hT; φ⁻¹) = hT.congruenceKernelInv φ := rfl

end PartitionBijectivity

end CongruenceKernel

end AddSubgroup

/-! ### Divisibility over Characteristic-Zero Division Rings and Characteristic Dichotomy -/

section CharacteristicDichotomy

/-- Every module `V` over a characteristic-zero division ring `K` is `ℕ`-divisible
(`IsDivisibleBy V ℕ`), with `(n : K)⁻¹ • v` witnessing `n • m = v` for `n ≠ 0`. -/
theorem Module.divisibleByNatOfDivisionRingCharZero (K V : Type*) [DivisionRing K] [CharZero K]
    [AddCommMonoid V] [Module K V] : IsDivisibleBy V ℕ where
  exists_div v {n} hn :=
    ⟨(n : K)⁻¹ • v, by
      rw [← Nat.cast_smul_eq_nsmul K, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]⟩

namespace AddSubgroup

/-- **Characteristic Dichotomy for Additive Congruence Partitions**: if an additive group `A`
admits an additive congruence partition `T : J → AddSubgroup A`, then either `A` and all components
`T i` are `ℕ`-divisible (`IsDivisibleBy A ℕ` and `∀ i, IsDivisibleBy (T i) ℕ`),
or there exists a prime `p` annihilating every element of `A` and every component `T i`. -/
theorem IsCongruencePartition.divisibleBy_or_exists_prime_nsmul_eq_zero
    {A : Type*} [AddGroup A] {J : Type*} {T : J → AddSubgroup A} (hT : IsCongruencePartition T) :
    (IsDivisibleBy A ℕ ∧ ∀ i : J, IsDivisibleBy (T i) ℕ) ∨
      ∃ p : ℕ, Nat.Prime p ∧ (∀ x : A, p • x = 0) ∧ ∀ i : J, ∀ x ∈ T i, p • x = 0 := by
  have _ : IsAddCommutative A := hT.isAddCommutative
  let _ : AddCommGroup A := { (inferInstance : AddGroup A) with add_comm := add_comm' }
  let _ : DivisionRing (congruenceKernel T) := congruenceKernelDivisionRing hT
  rcases CharP.exists' (congruenceKernel T) with hchar0 | ⟨p, hp_fact, hcharp⟩
  · exact Or.inl ⟨Module.divisibleByNatOfDivisionRingCharZero (congruenceKernel T) A,
      fun i ↦ Module.divisibleByNatOfDivisionRingCharZero (congruenceKernel T) (T i)⟩
  · have hpx : ∀ x : A, p • x = 0 := fun x ↦ by
      rw [← Nat.cast_smul_eq_nsmul (congruenceKernel T),
        CharP.cast_eq_zero (congruenceKernel T) p, zero_smul]
    exact Or.inr ⟨p, hp_fact.out, hpx, fun _ x _ ↦ hpx x⟩

/-- Surjectivity form of the additive characteristic dichotomy: either scalar multiplication by
every nonzero `n : ℕ` is surjective on `A` and on each `T i`, or a prime `p` annihilates `A` and
every `T i`. -/
theorem IsCongruencePartition.surjective_nsmul_or_exists_prime_nsmul_eq_zero
    {A : Type*} [AddGroup A] {J : Type*} {T : J → AddSubgroup A} (hT : IsCongruencePartition T) :
    (∀ n : ℕ, n ≠ 0 → Function.Surjective (fun x : A ↦ n • x) ∧
        ∀ i : J, Function.Surjective (fun x : T i ↦ n • x)) ∨
      ∃ p : ℕ, Nat.Prime p ∧ (∀ x : A, p • x = 0) ∧ ∀ i : J, ∀ x ∈ T i, p • x = 0 := by
  rcases hT.divisibleBy_or_exists_prime_nsmul_eq_zero with ⟨hA, hTi⟩ | hp
  · exact Or.inl fun n hn ↦ ⟨@IsDivisibleBy.surjective_smul A ℕ _ _ _ hA n hn,
      fun i ↦ @IsDivisibleBy.surjective_smul (T i) ℕ _ _ _ (hTi i) n hn⟩
  · exact Or.inr hp

end AddSubgroup

namespace Subgroup

/-- **Characteristic Dichotomy for Multiplicative Congruence Partitions**: if a group `G` admits a
congruence partition `T : J → Subgroup G`, then either `G` and all components `T i` are
`ℕ`-rootable (`IsRootableBy G ℕ` and `∀ i, IsRootableBy (T i) ℕ`), or there
exists a prime `p` such that every element of `G` (and hence of every `T i`) has `p`-th power equal
to `1`. -/
theorem IsCongruencePartition.rootableBy_or_exists_prime_pow_eq_one
    {G : Type*} [Group G] {J : Type*} {T : J → Subgroup G} (hT : IsCongruencePartition T) :
    (IsRootableBy G ℕ ∧ ∀ i : J, IsRootableBy (T i) ℕ) ∨
      ∃ p : ℕ, Nat.Prime p ∧ (∀ g : G, g ^ p = 1) ∧ ∀ i : J, ∀ g ∈ T i, g ^ p = 1 := by
  rcases hT.toAddSubgroup.divisibleBy_or_exists_prime_nsmul_eq_zero with ⟨hdivG, hdivT⟩ |
    ⟨p, hp, hG, hTi⟩
  · refine Or.inl ⟨(isRootableBy_iff_pow_surjective G ℕ).mpr fun {n} hn g ↦ ?_,
      fun i ↦ (isRootableBy_iff_pow_surjective (T i) ℕ).mpr fun {n} hn x ↦ ?_⟩
    · obtain ⟨y, hy⟩ := @IsDivisibleBy.surjective_smul (Additive G) ℕ _ _ _ hdivG n hn
        (Additive.ofMul g)
      exact ⟨Additive.toMul y, by simpa [toMul_nsmul] using congrArg Additive.toMul hy⟩
    · obtain ⟨y, hy⟩ := @IsDivisibleBy.surjective_smul (Subgroup.toAddSubgroup (T i)) ℕ _ _ _
        (hdivT i) n hn ⟨Additive.ofMul x.val, x.property⟩
      exact ⟨⟨Additive.toMul y.val, y.property⟩, Subtype.ext <| by
        simpa [toMul_nsmul] using
          congrArg (fun z : Subgroup.toAddSubgroup (T i) ↦ Additive.toMul z.val) hy⟩
  · refine Or.inr ⟨p, hp, fun g ↦ ?_, fun i g hg ↦ ?_⟩
    · simpa [toMul_nsmul] using congrArg Additive.toMul (hG (Additive.ofMul g))
    · simpa [toMul_nsmul] using congrArg Additive.toMul (hTi i (Additive.ofMul g) hg)

/-- Power-surjectivity form of the multiplicative characteristic dichotomy: either `g ↦ g ^ n` is
surjective on `G` and on every `T i` for all `n ≠ 0`, or there exists a prime `p` with `g ^ p = 1`
for all `g ∈ G` and all `T i`. -/
theorem IsCongruencePartition.surjective_pow_or_exists_prime_pow_eq_one
    {G : Type*} [Group G] {J : Type*} {T : J → Subgroup G} (hT : IsCongruencePartition T) :
    (∀ n : ℕ, n ≠ 0 → Function.Surjective (fun g : G ↦ g ^ n) ∧
        ∀ i : J, Function.Surjective (fun x : T i ↦ x ^ n)) ∨
      ∃ p : ℕ, Nat.Prime p ∧ (∀ g : G, g ^ p = 1) ∧ ∀ i : J, ∀ g ∈ T i, g ^ p = 1 := by
  rcases hT.rootableBy_or_exists_prime_pow_eq_one with ⟨hG, hTi⟩ | hp
  · exact Or.inl fun n hn ↦ ⟨@IsRootableBy.surjective_pow G ℕ _ _ _ hG n hn,
      fun i ↦ @IsRootableBy.surjective_pow (T i) ℕ _ _ _ (hTi i) n hn⟩
  · exact Or.inr hp

end Subgroup

end CharacteristicDichotomy

/-! ### Planar Line Spreads and Non-Vacuity / Sharpness Witnesses -/

namespace AddSubgroup

section PlanarSpread
variable (K : Type*) [DivisionRing K]

/-- Standard congruence partition of the plane `K × K` over a division ring `K`, indexed by
`Option K`: `none` is the vertical axis `{0} × K`, and `some m` is the line of slope `m`
(`{(x, m * x) | x : K}`). -/
def planarLineSpread : Option K → AddSubgroup (K × K)
  | none =>
      { carrier := {p : K × K | p.1 = 0}
        add_mem' := fun {a b} ha hb ↦ by change a.1 + b.1 = 0; rw [ha, hb, add_zero]
        zero_mem' := rfl
        neg_mem' := fun {a} ha ↦ by change -a.1 = 0; rw [ha, neg_zero] }
  | some m =>
      { carrier := {p : K × K | p.2 = m * p.1}
        add_mem' := fun {a b} ha hb ↦ by change a.2 + b.2 = m * (a.1 + b.1); rw [ha, hb, mul_add]
        zero_mem' := by change (0 : K) = m * 0; rw [mul_zero]
        neg_mem' := fun {a} ha ↦ by change -a.2 = m * (-a.1); rw [ha, mul_neg] }

/-- Definitional unfolding of `AddSubgroup.planarLineSpread`. -/
theorem planarLineSpread_def (idx : Option K) :
    (planarLineSpread K idx : Set (K × K)) =
      match idx with
      | none => {p : K × K | p.1 = 0}
      | some m => {p : K × K | p.2 = m * p.1} := by cases idx <;> rfl

/-- Membership in the vertical line `planarLineSpread K none`. -/
@[simp, grind =]
theorem mem_planarLineSpread_none_iff {p : K × K} : p ∈ planarLineSpread K none ↔ p.1 = 0 :=
  Iff.rfl

/-- Membership in the slope-`m` line `planarLineSpread K (some m)`. -/
@[simp, grind =]
theorem mem_planarLineSpread_some_iff {m : K} {p : K × K} :
    p ∈ planarLineSpread K (some m) ↔ p.2 = m * p.1 := Iff.rfl

/-- For every division ring `K`, the lines through the origin `planarLineSpread K` form an additive
congruence partition of `K × K`. -/
theorem isCongruencePartition_planarLineSpread : IsCongruencePartition (planarLineSpread K) := by
  refine ⟨⟨none, some 0, some 1, by simp, by simp,
      fun h ↦ zero_ne_one (Option.some.inj h)⟩, ?_, ?_, ?_, ?_⟩
  · rintro (_ | m) hbot
    · have hmem : ((0 : K), (1 : K)) ∈ (⊥ : AddSubgroup (K × K)) := hbot ▸ rfl
      exact one_ne_zero (Prod.ext_iff.mp (AddSubgroup.mem_bot.mp hmem)).2
    · have hmem : ((1 : K), m) ∈ (⊥ : AddSubgroup (K × K)) := hbot ▸ (mul_one m).symm
      exact one_ne_zero (Prod.ext_iff.mp (AddSubgroup.mem_bot.mp hmem)).1
  · intro i j hij
    rcases i with _ | m₁ <;> rcases j with _ | m₂
    · exact (hij rfl).elim
    · refine eq_bot_iff.mpr fun ⟨x, y⟩ ⟨hx0, hy⟩ ↦ AddSubgroup.mem_bot.mpr ?_
      change x = 0 at hx0; change y = m₂ * x at hy
      rw [hx0, mul_zero] at hy; exact Prod.ext hx0 hy
    · refine eq_bot_iff.mpr fun ⟨x, y⟩ ⟨hy, hx0⟩ ↦ AddSubgroup.mem_bot.mpr ?_
      change y = m₁ * x at hy; change x = 0 at hx0
      rw [hx0, mul_zero] at hy; exact Prod.ext hx0 hy
    · have hm : m₁ ≠ m₂ := fun h ↦ hij (congrArg some h)
      refine eq_bot_iff.mpr fun ⟨x, y⟩ ⟨hy₁, hy₂⟩ ↦ AddSubgroup.mem_bot.mpr ?_
      change y = m₁ * x at hy₁; change y = m₂ * x at hy₂
      have hsub : (m₁ - m₂) * x = 0 := by rw [sub_mul, ← hy₁, ← hy₂, sub_self]
      have hx0 : x = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hm)
      rw [hx0, mul_zero] at hy₁; exact Prod.ext hx0 hy₁
  · intro i j hij
    refine Set.eq_univ_of_forall fun ⟨x, y⟩ ↦ ?_
    rcases i with _ | m₁ <;> rcases j with _ | m₂
    · exact (hij rfl).elim
    · exact Set.mem_add.mpr ⟨(0, y - m₂ * x), rfl, (x, m₂ * x), rfl, by ext <;> simp⟩
    · exact Set.mem_add.mpr ⟨(x, m₁ * x), rfl, (0, y - m₁ * x), rfl, by ext <;> simp⟩
    · have hm : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (congrArg some h)
      let x₁ : K := (m₁ - m₂)⁻¹ * (y - m₂ * x)
      refine Set.mem_add.mpr ⟨(x₁, m₁ * x₁), rfl, (x - x₁, m₂ * (x - x₁)), rfl,
        Prod.ext (add_sub_cancel x₁ x) ?_⟩
      change m₁ * x₁ + m₂ * (x - x₁) = y
      have hx₁ : (m₁ - m₂) * x₁ = y - m₂ * x := mul_inv_cancel_left₀ hm (y - m₂ * x)
      calc m₁ * x₁ + m₂ * (x - x₁)
          = (m₁ * x₁ - m₂ * x₁) + m₂ * x := by
            rw [mul_sub, sub_eq_add_neg, sub_eq_add_neg, add_comm (m₂ * x), ← add_assoc]
        _ = (m₁ - m₂) * x₁ + m₂ * x := by rw [sub_mul]
        _ = y := by rw [hx₁, sub_add_cancel]
  · refine Set.eq_univ_of_forall fun ⟨x, y⟩ ↦ Set.mem_iUnion.mpr ?_
    by_cases hx0 : x = 0
    · exact ⟨none, hx0⟩
    · exact ⟨some (y * x⁻¹), (inv_mul_cancel_right₀ hx0 y).symm⟩

end PlanarSpread

section Witnesses

/-- Characteristic-zero instance of `planarLineSpread`: the standard lines in `ℚ × ℚ` form an
additive congruence partition. -/
theorem isCongruencePartition_planarLineSpread_rat :
    IsCongruencePartition (planarLineSpread ℚ) :=
  isCongruencePartition_planarLineSpread ℚ

/-- Characteristic-two instance of `planarLineSpread`: the three lines in `ZMod 2 × ZMod 2` form an
additive congruence partition. -/
theorem isCongruencePartition_planarLineSpread_zmod_two :
    IsCongruencePartition (planarLineSpread (ZMod 2)) :=
  isCongruencePartition_planarLineSpread (ZMod 2)

/-- Positive non-vacuity witness for `AddSubgroup.IsCongruencePartition` in characteristic zero
(`ℚ × ℚ`) and prime characteristic (`ZMod 2 × ZMod 2`). -/
theorem exists_isCongruencePartition_witness :
    (∃ (A : Type) (_ : AddCommGroup A) (_ : Nontrivial A) (J : Type) (T : J → AddSubgroup A),
        IsCongruencePartition T ∧ IsDivisibleBy A ℕ) ∧
      ∃ (A : Type) (_ : AddCommGroup A) (_ : Nontrivial A) (J : Type) (T : J → AddSubgroup A),
        IsCongruencePartition T ∧ ∀ x : A, 2 • x = 0 :=
  ⟨⟨ℚ × ℚ, inferInstance, inferInstance, Option ℚ, planarLineSpread ℚ,
      isCongruencePartition_planarLineSpread_rat, inferInstance⟩,
    ⟨ZMod 2 × ZMod 2, inferInstance, inferInstance, Option (ZMod 2), planarLineSpread (ZMod 2),
      isCongruencePartition_planarLineSpread_zmod_two,
      fun _ ↦ Prod.ext (CharTwo.two_nsmul _) (CharTwo.two_nsmul _)⟩⟩

/-- Two-component coordinate axes in `ℚ × ℚ`, indexed by `Fin 2`. -/
def ratCoordinateAxes : Fin 2 → AddSubgroup (ℚ × ℚ)
  | 0 => planarLineSpread ℚ (some 0)
  | 1 => planarLineSpread ℚ none

/-- Negative witness (index-cardinality sharpness): no family indexed by `Fin 2` can form an
additive congruence partition, in particular `ratCoordinateAxes` in `ℚ × ℚ` fails
`exists_three_ne` (and also fails union coverage since `(1, 1)` lies on neither axis). -/
theorem not_isCongruencePartition_fin_two {A : Type*} [AddGroup A]
    (T : Fin 2 → AddSubgroup A) : ¬ IsCongruencePartition T := by
  intro hT
  obtain ⟨i, j, k, hij, hik, hjk⟩ := hT.exists_three_ne
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact hij rfl | exact hik rfl | exact hjk rfl

/-- Explicit negative witness on `ℚ × ℚ` showing `ratCoordinateAxes` is not an additive congruence
partition despite having nontrivial, disjoint, spanning axes. -/
theorem not_isCongruencePartition_ratCoordinateAxes :
    (∀ a : Fin 2, ratCoordinateAxes a ≠ ⊥) ∧
      Pairwise (fun a b ↦ ratCoordinateAxes a ⊓ ratCoordinateAxes b = ⊥) ∧
      ((ratCoordinateAxes 0 : Set (ℚ × ℚ)) + (ratCoordinateAxes 1 : Set (ℚ × ℚ)) = Set.univ) ∧
      ¬ IsCongruencePartition ratCoordinateAxes := by
  have hspread := isCongruencePartition_planarLineSpread_rat
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_, hspread.add_eq_univ (by simp),
    not_isCongruencePartition_fin_two ratCoordinateAxes⟩
  · fin_cases a
    · exact hspread.ne_bot (some 0)
    · exact hspread.ne_bot none
  · fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hspread.disjoint (by simp)
    · exact hspread.disjoint (by simp)
    · exact (hab rfl).elim

end Witnesses

end AddSubgroup

namespace Subgroup

section Witnesses

/-- Positive non-vacuity witness for `Subgroup.IsCongruencePartition` on
`Multiplicative (ℚ × ℚ)`. -/
theorem isCongruencePartition_toSubgroup_planarLineSpread_rat :
    IsCongruencePartition
      (fun i ↦ AddSubgroup.toSubgroup (AddSubgroup.planarLineSpread ℚ i)) :=
  AddSubgroup.isCongruencePartition_planarLineSpread_rat.toSubgroup

/-- General obstruction for non-abelian groups: if `¬ IsMulCommutative G`, then `G` admits no
congruence partition over any index type `J`. -/
theorem not_isCongruencePartition_of_not_isMulCommutative {G : Type*} [Group G]
    (hnc : ¬ IsMulCommutative G) {J : Type*} (T : J → Subgroup G) : ¬ IsCongruencePartition T :=
  fun hT ↦ hnc hT.isMulCommutative

/-- Negative witness: `DihedralGroup 3` (non-abelian of order `6`) admits no congruence
partition over any index type `J`. -/
theorem not_isCongruencePartition_dihedralGroup_three {J : Type*}
    (T : J → Subgroup (DihedralGroup 3)) : ¬ IsCongruencePartition T :=
  not_isCongruencePartition_of_not_isMulCommutative
    (DihedralGroup.not_commutative (by decide) (by decide)) T

/-- Negative witness: the symmetric group `Equiv.Perm (Fin 3)` admits no congruence partition over
any index type `J`. -/
theorem not_isCongruencePartition_perm_fin_three {J : Type*}
    (T : J → Subgroup (Equiv.Perm (Fin 3))) : ¬ IsCongruencePartition T := by
  refine not_isCongruencePartition_of_not_isMulCommutative (fun hcomm ↦ ?_) T
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hne : (σ * τ) 0 ≠ (τ * σ) 0 := by decide
  exact hne (congrArg (fun ρ : Equiv.Perm (Fin 3) ↦ ρ 0) (mul_comm' σ τ))

end Witnesses

end Subgroup
