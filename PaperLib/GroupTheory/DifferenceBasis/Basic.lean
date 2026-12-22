module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DirectPowerMaximal

import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# Product Bases, Difference Bases, and Subset Decomposition Numbers of Groups

This module develops the theory of product bases ($S \cdot S = G$), difference bases
($T \cdot T^{-1} = G$), subset factorizations ($A \cdot B = G$), extremal basis and decomposition
sizes, and Kozma–Lev's asymmetric decomposition induction under standard Lean axioms.

## Main declarations

- `Group.IsProductBasis`, `Group.IsDifferenceBasis`, `Group.IsSubsetFactorization`:
  pointwise-product characterizations of product bases, difference bases, and two-subset
  factorizations of a group $G$, together with isomorphism transport, cardinality lower bounds, and
  translation normalization (`1 ∈ A'`, `1 ∈ B'`).
- `Group.productBasisSize`, `Group.differenceBasisSize`, `Group.decompositionNumber`:
  guarded `sInf` extremal size invariants in `ℕ`, attainment on finite groups, exact values on
  subsingleton and infinite groups, AM–GM lower bound $2\sqrt{|G|} \le d(G)$, and basis bounds
  $b_{\mathrm{prod}}(G) + 1 \le d(G)$ and $b_{\mathrm{diff}}(G) + 1 \le d(G)$.
- `Group.SatisfiesAsymmetricDecomposition`:
  Kozma–Lev's asymmetric decomposition property at constant $c \in \mathbb{R}$, specialization at
  $x = \sqrt{|G|}$, right-transversal subgroup lifting, inversion duality, subquadratic-index
  reduction, and normal-subgroup / quotient-group extension.
- `Group.exists_nat_pos_mul_ge_and_bound`, `Group.satisfiesAsymmetricDecomposition_of_isCyclic`,
  `Group.satisfiesAsymmetricDecomposition_of_forall_isNonabelianSimple`,
  `Group.satisfiesAsymmetricDecomposition_of_isSolvable`:
  convex rational envelope optimization, cyclic and unconditional solvable Kozma–Lev theorems at
  $c = 4 / \sqrt{3}$, and universe-monomorphic conditional induction from subquadratic minimal
  proper indices of nonabelian simple groups.
- `Group.decompositionNumber_multiplicative_zmod_three`,
  `Group.satisfiesAsymmetricDecomposition_alternatingGroup_fin_five`:
  exact sharpness $d(\mathbb{Z}/3\mathbb{Z}) = 4 = (4/\sqrt{3})\sqrt{3}$ and verification on $A_5$
  under standard Lean axioms.

## References

* Chuck Akemann, *Thick Difference Sets of Haar Null Compact Sets in Locally Compact Groups*,
  arXiv:2603.27479 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Group

/-! ### 1. Product Bases, Difference Bases, and Subset Factorizations -/

section BasisDefs

private lemma card_union_add_one_le_of_mem {α : Type*} [DecidableEq α] {A B : Finset α} {x : α}
    (hxA : x ∈ A) (hxB : x ∈ B) : (A ∪ B).card + 1 ≤ A.card + B.card := by
  have hpos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
  have hadd := Finset.card_union_add_card_inter A B
  omega

variable {G G' : Type*} [Group G] [Group G']

/-- A subset `S ⊆ G` is a *product basis* (or *basis of order 2*) of `G` if `S * S = Set.univ`. -/
def IsProductBasis (S : Set G) : Prop := S * S = Set.univ

/-- Definitional unfolding of `Group.IsProductBasis`. -/
theorem isProductBasis_def (S : Set G) : IsProductBasis S = (S * S = Set.univ) := rfl

@[simp, grind =]
theorem isProductBasis_iff {S : Set G} : IsProductBasis S ↔ S * S = Set.univ := Iff.rfl

/-- Elementwise characterization of `Group.IsProductBasis`. -/
theorem isProductBasis_iff_forall {S : Set G} :
    IsProductBasis S ↔ ∀ g : G, ∃ a ∈ S, ∃ b ∈ S, a * b = g := by
  simp [isProductBasis_iff, Set.eq_univ_iff_forall, Set.mem_mul]

/-- The ambient set `Set.univ` is a product basis of `G`. -/
theorem isProductBasis_univ : IsProductBasis (Set.univ : Set G) :=
  isProductBasis_iff_forall.mpr fun g ↦ ⟨g, trivial, 1, trivial, mul_one g⟩

/-- Every product basis of a group is nonempty. -/
theorem IsProductBasis.nonempty {S : Set G} (h : IsProductBasis S) : S.Nonempty :=
  let ⟨a, ha, _, _, _⟩ := isProductBasis_iff_forall.mp h 1; ⟨a, ha⟩

/-- Any superset of a product basis is a product basis. -/
theorem IsProductBasis.mono {S S' : Set G} (h : IsProductBasis S) (hsub : S ⊆ S') :
    IsProductBasis S' :=
  isProductBasis_iff.mpr <| Set.eq_univ_of_subset (Set.mul_subset_mul hsub hsub) h

/-- A subset `T ⊆ G` is a *difference basis* of `G` if `T * T⁻¹ = Set.univ`. -/
def IsDifferenceBasis (T : Set G) : Prop := T * T⁻¹ = Set.univ

/-- Definitional unfolding of `Group.IsDifferenceBasis`. -/
theorem isDifferenceBasis_def (T : Set G) : IsDifferenceBasis T = (T * T⁻¹ = Set.univ) := rfl

@[simp, grind =]
theorem isDifferenceBasis_iff {T : Set G} : IsDifferenceBasis T ↔ T * T⁻¹ = Set.univ := Iff.rfl

/-- Elementwise characterization of `Group.IsDifferenceBasis`. -/
theorem isDifferenceBasis_iff_forall {T : Set G} :
    IsDifferenceBasis T ↔ ∀ g : G, ∃ a ∈ T, ∃ b ∈ T, a * b⁻¹ = g := by
  rw [isDifferenceBasis_iff, Set.eq_univ_iff_forall]
  refine forall_congr' fun g ↦ ?_
  rw [Set.mem_mul]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, ha, b⁻¹, by simpa using hb, by simpa using hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, ha, b⁻¹, Set.inv_mem_inv.mpr hb, hab⟩⟩

/-- The ambient set `Set.univ` is a difference basis of `G`. -/
theorem isDifferenceBasis_univ : IsDifferenceBasis (Set.univ : Set G) :=
  isDifferenceBasis_iff_forall.mpr fun g ↦ ⟨g, trivial, 1, trivial, by simp⟩

/-- Every difference basis of a group is nonempty. -/
theorem IsDifferenceBasis.nonempty {T : Set G} (h : IsDifferenceBasis T) : T.Nonempty :=
  let ⟨a, ha, _, _, _⟩ := isDifferenceBasis_iff_forall.mp h 1; ⟨a, ha⟩

/-- Any superset of a difference basis is a difference basis. -/
theorem IsDifferenceBasis.mono {T T' : Set G} (h : IsDifferenceBasis T) (hsub : T ⊆ T') :
    IsDifferenceBasis T' :=
  isDifferenceBasis_iff.mpr <|
    Set.eq_univ_of_subset (Set.mul_subset_mul hsub (Set.inv_subset_inv.mpr hsub)) h

/-- Two subsets `A, B ⊆ G` form a *subset factorization* of `G` if `A * B = Set.univ`. -/
def IsSubsetFactorization (A B : Set G) : Prop := A * B = Set.univ

/-- Definitional unfolding of `Group.IsSubsetFactorization`. -/
theorem isSubsetFactorization_def (A B : Set G) :
    IsSubsetFactorization A B = (A * B = Set.univ) := rfl

@[simp, grind =]
theorem isSubsetFactorization_iff {A B : Set G} :
    IsSubsetFactorization A B ↔ A * B = Set.univ := Iff.rfl

/-- Elementwise characterization of `Group.IsSubsetFactorization`. -/
theorem isSubsetFactorization_iff_forall {A B : Set G} :
    IsSubsetFactorization A B ↔ ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  simp [isSubsetFactorization_iff, Set.eq_univ_iff_forall, Set.mem_mul]

/-- `S` is a product basis iff `(S, S)` is a subset factorization. -/
theorem isProductBasis_iff_isSubsetFactorization {S : Set G} :
    IsProductBasis S ↔ IsSubsetFactorization S S := Iff.rfl

/-- `T` is a difference basis iff `(T, T⁻¹)` is a subset factorization. -/
theorem isDifferenceBasis_iff_isSubsetFactorization {T : Set G} :
    IsDifferenceBasis T ↔ IsSubsetFactorization T T⁻¹ := Iff.rfl

/-- Every left factor of a subset factorization is nonempty. -/
theorem IsSubsetFactorization.nonempty_left {A B : Set G} (h : IsSubsetFactorization A B) :
    A.Nonempty :=
  let ⟨a, ha, _, _, _⟩ := isSubsetFactorization_iff_forall.mp h 1; ⟨a, ha⟩

/-- Every right factor of a subset factorization is nonempty. -/
theorem IsSubsetFactorization.nonempty_right {A B : Set G} (h : IsSubsetFactorization A B) :
    B.Nonempty :=
  let ⟨_, _, b, hb, _⟩ := isSubsetFactorization_iff_forall.mp h 1; ⟨b, hb⟩

/-- Monotonicity of `Group.IsSubsetFactorization` in both subset arguments. -/
theorem IsSubsetFactorization.mono {A A' B B' : Set G} (h : IsSubsetFactorization A B)
    (hA : A ⊆ A') (hB : B ⊆ B') : IsSubsetFactorization A' B' :=
  isSubsetFactorization_iff.mpr <| Set.eq_univ_of_subset (Set.mul_subset_mul hA hB) h

/-- Inversion duality for subset factorizations: if `A * B = univ`, then `B⁻¹ * A⁻¹ = univ`. -/
theorem IsSubsetFactorization.inv {A B : Set G} (h : IsSubsetFactorization A B) :
    IsSubsetFactorization B⁻¹ A⁻¹ := by
  rw [isSubsetFactorization_iff, ← mul_inv_rev, isSubsetFactorization_iff.mp h, Set.inv_univ]

/-- Equivalence of subset factorizations under simultaneous inversion and factor swap. -/
theorem isSubsetFactorization_inv_iff {A B : Set G} :
    IsSubsetFactorization B⁻¹ A⁻¹ ↔ IsSubsetFactorization A B :=
  ⟨fun h ↦ by simpa using h.inv, IsSubsetFactorization.inv⟩

/-- Transport of `Group.IsSubsetFactorization` along a group isomorphism `e : G ≃* G'`. -/
theorem IsSubsetFactorization.image_mulEquiv {A B : Set G} (h : IsSubsetFactorization A B)
    (e : G ≃* G') : IsSubsetFactorization (e '' A) (e '' B) := by
  rw [isSubsetFactorization_iff, ← Set.image_mul, isSubsetFactorization_iff.mp h,
    Set.image_univ, e.surjective.range_eq]

/-- Isomorphism invariance of `Group.IsSubsetFactorization`. -/
theorem _root_.MulEquiv.isSubsetFactorization_image_iff (e : G ≃* G') {A B : Set G} :
    IsSubsetFactorization (e '' A) (e '' B) ↔ IsSubsetFactorization A B :=
  ⟨fun h ↦ by
    simpa only [Set.image_image, MulEquiv.symm_apply_apply, Set.image_id'] using
      h.image_mulEquiv e.symm, fun h ↦ h.image_mulEquiv e⟩

/-- Transport of `Group.IsProductBasis` along a group isomorphism `e : G ≃* G'`. -/
theorem IsProductBasis.image_mulEquiv {S : Set G} (h : IsProductBasis S) (e : G ≃* G') :
    IsProductBasis (e '' S) :=
  IsSubsetFactorization.image_mulEquiv h e

/-- Isomorphism invariance of `Group.IsProductBasis`. -/
theorem _root_.MulEquiv.isProductBasis_image_iff (e : G ≃* G') {S : Set G} :
    IsProductBasis (e '' S) ↔ IsProductBasis S :=
  e.isSubsetFactorization_image_iff

/-- Transport of `Group.IsDifferenceBasis` along a group isomorphism `e : G ≃* G'`. -/
theorem IsDifferenceBasis.image_mulEquiv {T : Set G} (h : IsDifferenceBasis T) (e : G ≃* G') :
    IsDifferenceBasis (e '' T) := by
  rw [isDifferenceBasis_iff_isSubsetFactorization, ← Set.image_inv]
  exact IsSubsetFactorization.image_mulEquiv h e

/-- Isomorphism invariance of `Group.IsDifferenceBasis`. -/
theorem _root_.MulEquiv.isDifferenceBasis_image_iff (e : G ≃* G') {T : Set G} :
    IsDifferenceBasis (e '' T) ↔ IsDifferenceBasis T := by
  rw [isDifferenceBasis_iff_isSubsetFactorization, isDifferenceBasis_iff_isSubsetFactorization,
    ← Set.image_inv, e.isSubsetFactorization_image_iff]

/-- If `G` admits a subset factorization by two finite sets, then `G` is finite. -/
theorem IsSubsetFactorization.finite_of_finite {A B : Set G} (h : IsSubsetFactorization A B)
    (hA : A.Finite) (hB : B.Finite) : Finite G :=
  Set.finite_univ_iff.mp ((isSubsetFactorization_iff.mp h) ▸ Set.Finite.mul hA hB)

/-- If `G` admits a finite product basis, then `G` is finite. -/
theorem IsProductBasis.finite_of_finite {S : Set G} (h : IsProductBasis S) (hS : S.Finite) :
    Finite G :=
  IsSubsetFactorization.finite_of_finite h hS hS

/-- If `G` admits a finite difference basis, then `G` is finite. -/
theorem IsDifferenceBasis.finite_of_finite {T : Set G} (h : IsDifferenceBasis T) (hT : T.Finite) :
    Finite G :=
  IsSubsetFactorization.finite_of_finite h hT hT.inv

/-- Cardinality lower bound for a finite subset factorization: `Nat.card G ≤ A.card * B.card`. -/
theorem IsSubsetFactorization.natCard_le_mul_card {A B : Finset G}
    (h : IsSubsetFactorization (A : Set G) (B : Set G)) : Nat.card G ≤ A.card * B.card := by
  classical
  have : Finite G := h.finite_of_finite A.finite_toSet B.finite_toSet
  cases nonempty_fintype G
  have huniv : A * B = (Finset.univ : Finset G) :=
    Finset.coe_injective (by rw [Finset.coe_mul, Finset.coe_univ]; exact h)
  calc Nat.card G = (Finset.univ : Finset G).card := Nat.card_eq_fintype_card
    _ = (A * B).card := by rw [← huniv]
    _ ≤ A.card * B.card := Finset.card_mul_le

/-- Cardinality lower bound for a finite product basis: `Nat.card G ≤ S.card ^ 2`. -/
theorem IsProductBasis.natCard_le_sq {S : Finset G} (h : IsProductBasis (S : Set G)) :
    Nat.card G ≤ S.card ^ 2 :=
  sq S.card ▸ IsSubsetFactorization.natCard_le_mul_card h

/-- Cardinality lower bound for a finite difference basis: `Nat.card G ≤ T.card ^ 2`. -/
theorem IsDifferenceBasis.natCard_le_sq {T : Finset G} (h : IsDifferenceBasis (T : Set G)) :
    Nat.card G ≤ T.card ^ 2 := by
  classical
  have hsub : IsSubsetFactorization (T : Set G) ((T⁻¹ : Finset G) : Set G) := by
    rwa [Finset.coe_inv]
  calc Nat.card G ≤ T.card * (T⁻¹ : Finset G).card := hsub.natCard_le_mul_card
    _ = T.card ^ 2 := by rw [Finset.card_inv, sq]

/-- **Translation normalization of finite subset factorizations.**
Given `A B : Finset G` with `(A : Set G) * (B : Set G) = Set.univ`, left- and right-translating
produces `A' B' : Finset G` containing `1` with unchanged cardinalities and `A' * B' = Set.univ`. -/
theorem IsSubsetFactorization.exists_one_mem_finset {A B : Finset G}
    (h : IsSubsetFactorization (A : Set G) (B : Set G)) :
    ∃ A' B' : Finset G, (1 : G) ∈ A' ∧ (1 : G) ∈ B' ∧ A'.card = A.card ∧ B'.card = B.card ∧
      IsSubsetFactorization (A' : Set G) (B' : Set G) := by
  obtain ⟨a₀, ha₀⟩ : A.Nonempty := Finset.coe_nonempty.mp h.nonempty_left
  obtain ⟨b₀, hb₀⟩ : B.Nonempty := Finset.coe_nonempty.mp h.nonempty_right
  let eL : G ↪ G := ⟨fun x ↦ a₀⁻¹ * x, mul_right_injective a₀⁻¹⟩
  let eR : G ↪ G := ⟨fun x ↦ x * b₀⁻¹, mul_left_injective b₀⁻¹⟩
  refine ⟨A.map eL, B.map eR, Finset.mem_map.mpr ⟨a₀, ha₀, inv_mul_cancel a₀⟩,
    Finset.mem_map.mpr ⟨b₀, hb₀, mul_inv_cancel b₀⟩, Finset.card_map eL, Finset.card_map eR, ?_⟩
  rw [isSubsetFactorization_iff_forall]; intro g
  obtain ⟨a, ha, b, hb, hab⟩ := isSubsetFactorization_iff_forall.mp h (a₀ * g * b₀)
  refine ⟨a₀⁻¹ * a, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩),
    b * b₀⁻¹, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, hb, rfl⟩), ?_⟩
  calc (a₀⁻¹ * a) * (b * b₀⁻¹) = a₀⁻¹ * (a * b) * b₀⁻¹ := by group
    _ = a₀⁻¹ * (a₀ * g * b₀) * b₀⁻¹ := by rw [hab]
    _ = g := by group

/-- For any finite subset factorization `(A', B')`, `A' ∪ B'` is a product basis; if `1 ∈ A'` and
`1 ∈ B'`, then `(A' ∪ B').card + 1 ≤ A'.card + B'.card`. -/
theorem IsSubsetFactorization.isProductBasis_union [DecidableEq G] {A' B' : Finset G}
    (h : IsSubsetFactorization (A' : Set G) (B' : Set G)) :
    IsProductBasis ((A' ∪ B' : Finset G) : Set G) := by
  rw [Finset.coe_union, isProductBasis_iff_isSubsetFactorization]
  exact h.mono Set.subset_union_left Set.subset_union_right

/-- For any finite subset factorization `(A', B')`, `A' ∪ B'⁻¹` is a difference basis; if `1 ∈ A'`
and `1 ∈ B'`, then `(A' ∪ B'⁻¹).card + 1 ≤ A'.card + B'.card`. -/
theorem IsSubsetFactorization.isDifferenceBasis_union_inv [DecidableEq G] {A' B' : Finset G}
    (h : IsSubsetFactorization (A' : Set G) (B' : Set G)) :
    IsDifferenceBasis ((A' ∪ B'⁻¹ : Finset G) : Set G) := by
  rw [Finset.coe_union, Finset.coe_inv, isDifferenceBasis_iff_isSubsetFactorization]
  refine h.mono Set.subset_union_left fun b hb ↦ ?_
  have hmem : b⁻¹ ∈ (A' : Set G) ∪ (B' : Set G)⁻¹ := Or.inr (Set.inv_mem_inv.mpr hb)
  simpa using Set.inv_mem_inv.mpr hmem

/-- Any finite subset factorization `(A, B)` yields a finite product basis `S` with
`S.card + 1 ≤ A.card + B.card`. -/
theorem IsSubsetFactorization.exists_isProductBasis_card_add_one_le {A B : Finset G}
    (h : IsSubsetFactorization (A : Set G) (B : Set G)) :
    ∃ S : Finset G, IsProductBasis (S : Set G) ∧ S.card + 1 ≤ A.card + B.card := by
  classical
  obtain ⟨A', B', h1A, h1B, hcA, hcB, h'⟩ := h.exists_one_mem_finset
  exact ⟨A' ∪ B', h'.isProductBasis_union, hcA ▸ hcB ▸ card_union_add_one_le_of_mem h1A h1B⟩

/-- Any finite subset factorization `(A, B)` yields a finite difference basis `T` with
`T.card + 1 ≤ A.card + B.card`. -/
theorem IsSubsetFactorization.exists_isDifferenceBasis_card_add_one_le {A B : Finset G}
    (h : IsSubsetFactorization (A : Set G) (B : Set G)) :
    ∃ T : Finset G, IsDifferenceBasis (T : Set G) ∧ T.card + 1 ≤ A.card + B.card := by
  classical
  obtain ⟨A', B', h1A, h1B, hcA, hcB, h'⟩ := h.exists_one_mem_finset
  have h1Binv : (1 : G) ∈ (B'⁻¹ : Finset G) := by simpa using h1B
  refine ⟨A' ∪ B'⁻¹, h'.isDifferenceBasis_union_inv, ?_⟩
  calc (A' ∪ B'⁻¹).card + 1 ≤ A'.card + (B'⁻¹ : Finset G).card :=
        card_union_add_one_le_of_mem h1A h1Binv
    _ = A.card + B.card := by rw [Finset.card_inv, hcA, hcB]

end BasisDefs

/-! ### 2. Extremal Basis Sizes and Subset Decomposition Numbers -/

section ExtremalSizes

/-- The *product basis size* $b_{\mathrm{prod}}(G)$: minimum cardinality of a finite product basis
of $G$ (totalized to `0` when $G$ is infinite). -/
noncomputable def productBasisSize (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | ∃ S : Finset G, IsProductBasis (S : Set G) ∧ S.card = k}

/-- Definitional unfolding of `Group.productBasisSize`. -/
theorem productBasisSize_def (G : Type*) [Group G] :
    productBasisSize G =
      sInf {k : ℕ | ∃ S : Finset G, IsProductBasis (S : Set G) ∧ S.card = k} := rfl

/-- The *difference basis size* $b_{\mathrm{diff}}(G)$: minimum cardinality of a finite difference
basis of $G$ (totalized to `0` when $G$ is infinite). -/
noncomputable def differenceBasisSize (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | ∃ T : Finset G, IsDifferenceBasis (T : Set G) ∧ T.card = k}

/-- Definitional unfolding of `Group.differenceBasisSize`. -/
theorem differenceBasisSize_def (G : Type*) [Group G] :
    differenceBasisSize G =
      sInf {k : ℕ | ∃ T : Finset G, IsDifferenceBasis (T : Set G) ∧ T.card = k} := rfl

/-- The *subset decomposition number* $d(G)$: minimum sum `A.card + B.card` over finite subset
factorizations `(A, B)` of $G$ (totalized to `0` when $G$ is infinite). -/
noncomputable def decompositionNumber (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | ∃ A B : Finset G,
    IsSubsetFactorization (A : Set G) (B : Set G) ∧ A.card + B.card = k}

/-- Definitional unfolding of `Group.decompositionNumber`. -/
theorem decompositionNumber_def (G : Type*) [Group G] :
    decompositionNumber G =
      sInf {k : ℕ | ∃ A B : Finset G,
        IsSubsetFactorization (A : Set G) (B : Set G) ∧ A.card + B.card = k} := rfl

/-- Any finite product basis `S` of `G` satisfies `productBasisSize G ≤ S.card`. -/
theorem productBasisSize_le_card {G : Type*} [Group G] {S : Finset G}
    (h : IsProductBasis (S : Set G)) : productBasisSize G ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

/-- Any finite difference basis `T` of `G` satisfies `differenceBasisSize G ≤ T.card`. -/
theorem differenceBasisSize_le_card {G : Type*} [Group G] {T : Finset G}
    (h : IsDifferenceBasis (T : Set G)) : differenceBasisSize G ≤ T.card :=
  Nat.sInf_le ⟨T, h, rfl⟩

/-- Any finite subset factorization `(A, B)` of `G` satisfies
`decompositionNumber G ≤ A.card + B.card`. -/
theorem decompositionNumber_le_add_card {G : Type*} [Group G] {A B : Finset G}
    (h : IsSubsetFactorization (A : Set G) (B : Set G)) :
    decompositionNumber G ≤ A.card + B.card :=
  Nat.sInf_le ⟨A, B, h, rfl⟩

/-- Every finite group admits a finite product basis attaining `productBasisSize G`. -/
theorem exists_isProductBasis_card_eq_productBasisSize (G : Type*) [Group G] [Finite G] :
    ∃ S : Finset G, IsProductBasis (S : Set G) ∧ S.card = productBasisSize G := by
  cases nonempty_fintype G
  exact Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset G, IsProductBasis (S : Set G) ∧ S.card = k})
    ⟨(Finset.univ : Finset G).card, Finset.univ, by simp, rfl⟩

/-- Every finite group admits a finite difference basis attaining `differenceBasisSize G`. -/
theorem exists_isDifferenceBasis_card_eq_differenceBasisSize (G : Type*) [Group G] [Finite G] :
    ∃ T : Finset G, IsDifferenceBasis (T : Set G) ∧ T.card = differenceBasisSize G := by
  cases nonempty_fintype G
  exact Nat.sInf_mem (s := {k : ℕ | ∃ T : Finset G, IsDifferenceBasis (T : Set G) ∧ T.card = k})
    ⟨(Finset.univ : Finset G).card, Finset.univ, by simp, rfl⟩

/-- Every finite group admits a finite subset factorization attaining `decompositionNumber G`. -/
theorem exists_isSubsetFactorization_add_card_eq_decompositionNumber
    (G : Type*) [Group G] [Finite G] :
    ∃ A B : Finset G,
      IsSubsetFactorization (A : Set G) (B : Set G) ∧ A.card + B.card = decompositionNumber G := by
  cases nonempty_fintype G
  refine Nat.sInf_mem
    (s := {k : ℕ | ∃ A B : Finset G,
      IsSubsetFactorization (A : Set G) (B : Set G) ∧ A.card + B.card = k})
    ⟨(Finset.univ : Finset G).card + ({1} : Finset G).card, Finset.univ, {1}, ?_, rfl⟩
  exact isSubsetFactorization_iff_forall.mpr fun g ↦
    ⟨g, Finset.mem_coe.mpr (Finset.mem_univ g), 1, by simp, mul_one g⟩

/-- For any finite group `G`, `0 < productBasisSize G`. -/
theorem productBasisSize_pos (G : Type*) [Group G] [Finite G] : 0 < productBasisSize G := by
  obtain ⟨S, hS, hc⟩ := exists_isProductBasis_card_eq_productBasisSize G
  exact hc ▸ Finset.card_pos.mpr (Finset.coe_nonempty.mp hS.nonempty)

/-- For any finite group `G`, `productBasisSize G ≤ Nat.card G`. -/
theorem productBasisSize_le_natCard (G : Type*) [Group G] [Finite G] :
    productBasisSize G ≤ Nat.card G := by
  cases nonempty_fintype G
  exact Nat.card_eq_fintype_card (α := G) ▸ productBasisSize_le_card (S := Finset.univ) (by simp)

/-- For any finite group `G`, `0 < differenceBasisSize G`. -/
theorem differenceBasisSize_pos (G : Type*) [Group G] [Finite G] : 0 < differenceBasisSize G := by
  obtain ⟨T, hT, hc⟩ := exists_isDifferenceBasis_card_eq_differenceBasisSize G
  exact hc ▸ Finset.card_pos.mpr (Finset.coe_nonempty.mp hT.nonempty)

/-- For any finite group `G`, `differenceBasisSize G ≤ Nat.card G`. -/
theorem differenceBasisSize_le_natCard (G : Type*) [Group G] [Finite G] :
    differenceBasisSize G ≤ Nat.card G := by
  cases nonempty_fintype G
  exact Nat.card_eq_fintype_card (α := G) ▸ differenceBasisSize_le_card (T := Finset.univ) (by simp)

/-- For any finite group `G`, `2 ≤ decompositionNumber G`. -/
theorem two_le_decompositionNumber (G : Type*) [Group G] [Finite G] :
    2 ≤ decompositionNumber G := by
  obtain ⟨A, B, hAB, hc⟩ := exists_isSubsetFactorization_add_card_eq_decompositionNumber G
  have hA : 1 ≤ A.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hAB.nonempty_left)
  have hB : 1 ≤ B.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hAB.nonempty_right)
  omega

/-- For any finite group `G`, `decompositionNumber G ≤ Nat.card G + 1`. -/
theorem decompositionNumber_le_natCard_add_one (G : Type*) [Group G] [Finite G] :
    decompositionNumber G ≤ Nat.card G + 1 := by
  cases nonempty_fintype G
  rw [Nat.card_eq_fintype_card]
  simpa using decompositionNumber_le_add_card (G := G) (A := Finset.univ) (B := {1}) <|
    isSubsetFactorization_iff_forall.mpr fun g ↦
      ⟨g, Finset.mem_coe.mpr (Finset.mem_univ g), 1, by simp, mul_one g⟩

/-- On a trivial group, `productBasisSize G = 1`. -/
@[simp]
theorem productBasisSize_eq_one_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    productBasisSize G = 1 :=
  le_antisymm (by simpa [Nat.card_unique] using productBasisSize_le_natCard G)
    (productBasisSize_pos G)

/-- On a trivial group, `differenceBasisSize G = 1`. -/
@[simp]
theorem differenceBasisSize_eq_one_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    differenceBasisSize G = 1 :=
  le_antisymm (by simpa [Nat.card_unique] using differenceBasisSize_le_natCard G)
    (differenceBasisSize_pos G)

/-- On a trivial group, `decompositionNumber G = 2`. -/
@[simp]
theorem decompositionNumber_eq_two_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    decompositionNumber G = 2 :=
  le_antisymm (by simpa [Nat.card_unique] using decompositionNumber_le_natCard_add_one G)
    (two_le_decompositionNumber G)

/-- On an infinite group, `productBasisSize G` evaluates to the empty-infimum value `0`. -/
@[simp]
theorem productBasisSize_eq_zero_of_infinite (G : Type*) [Group G] [Infinite G] :
    productBasisSize G = 0 := by
  have he : {k : ℕ | ∃ S : Finset G, IsProductBasis (S : Set G) ∧ S.card = k} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨S, hS, _⟩ ↦
      have := hS.finite_of_finite S.finite_toSet; not_finite G
  rw [productBasisSize_def, he, Nat.sInf_empty]

/-- On an infinite group, `differenceBasisSize G` evaluates to the empty-infimum value `0`. -/
@[simp]
theorem differenceBasisSize_eq_zero_of_infinite (G : Type*) [Group G] [Infinite G] :
    differenceBasisSize G = 0 := by
  have he : {k : ℕ | ∃ T : Finset G, IsDifferenceBasis (T : Set G) ∧ T.card = k} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨T, hT, _⟩ ↦
      have := hT.finite_of_finite T.finite_toSet; not_finite G
  rw [differenceBasisSize_def, he, Nat.sInf_empty]

/-- On an infinite group, `decompositionNumber G` evaluates to the empty-infimum value `0`. -/
@[simp]
theorem decompositionNumber_eq_zero_of_infinite (G : Type*) [Group G] [Infinite G] :
    decompositionNumber G = 0 := by
  have he : {k : ℕ | ∃ A B : Finset G,
      IsSubsetFactorization (A : Set G) (B : Set G) ∧ A.card + B.card = k} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨A, B, hAB, _⟩ ↦
      have := hAB.finite_of_finite A.finite_toSet B.finite_toSet; not_finite G
  rw [decompositionNumber_def, he, Nat.sInf_empty]

/-- Isomorphism invariance of `Group.productBasisSize`. -/
theorem _root_.MulEquiv.productBasisSize_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    productBasisSize G = productBasisSize G' := by
  rw [productBasisSize_def, productBasisSize_def]; congr 1; ext k
  exact ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding,
      by rw [Finset.coe_map]; exact hS.image_mulEquiv e, by simp [hc]⟩,
    fun ⟨S', hS', hc'⟩ ↦ ⟨S'.map e.symm.toEquiv.toEmbedding,
      by rw [Finset.coe_map]; exact hS'.image_mulEquiv e.symm, by simp [hc']⟩⟩

/-- Isomorphism invariance of `Group.differenceBasisSize`. -/
theorem _root_.MulEquiv.differenceBasisSize_eq {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') : differenceBasisSize G = differenceBasisSize G' := by
  rw [differenceBasisSize_def, differenceBasisSize_def]; congr 1; ext k
  exact ⟨fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.toEquiv.toEmbedding,
      by rw [Finset.coe_map]; exact hT.image_mulEquiv e, by simp [hc]⟩,
    fun ⟨T', hT', hc'⟩ ↦ ⟨T'.map e.symm.toEquiv.toEmbedding,
      by rw [Finset.coe_map]; exact hT'.image_mulEquiv e.symm, by simp [hc']⟩⟩

/-- Isomorphism invariance of `Group.decompositionNumber`. -/
theorem _root_.MulEquiv.decompositionNumber_eq {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') : decompositionNumber G = decompositionNumber G' := by
  rw [decompositionNumber_def, decompositionNumber_def]; congr 1; ext k
  exact ⟨fun ⟨A, B, hAB, hc⟩ ↦ ⟨A.map e.toEquiv.toEmbedding, B.map e.toEquiv.toEmbedding,
      by rw [Finset.coe_map, Finset.coe_map]; exact hAB.image_mulEquiv e, by simp [hc]⟩,
    fun ⟨A', B', hAB', hc'⟩ ↦ ⟨A'.map e.symm.toEquiv.toEmbedding, B'.map e.symm.toEquiv.toEmbedding,
      by rw [Finset.coe_map, Finset.coe_map]; exact hAB'.image_mulEquiv e.symm, by simp [hc']⟩⟩

/-- For every finite group `G`, `Nat.card G ≤ productBasisSize G ^ 2`. -/
theorem natCard_le_productBasisSize_sq (G : Type*) [Group G] [Finite G] :
    Nat.card G ≤ productBasisSize G ^ 2 :=
  let ⟨_, hS, hc⟩ := exists_isProductBasis_card_eq_productBasisSize G; hc ▸ hS.natCard_le_sq

/-- For every finite group `G`, `Real.sqrt (Nat.card G) ≤ productBasisSize G`. -/
theorem sqrt_natCard_le_productBasisSize (G : Type*) [Group G] [Finite G] :
    Real.sqrt (Nat.card G) ≤ productBasisSize G :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast natCard_le_productBasisSize_sq G⟩

/-- For every finite group `G`, `Nat.card G ≤ differenceBasisSize G ^ 2`. -/
theorem natCard_le_differenceBasisSize_sq (G : Type*) [Group G] [Finite G] :
    Nat.card G ≤ differenceBasisSize G ^ 2 :=
  let ⟨_, hT, hc⟩ := exists_isDifferenceBasis_card_eq_differenceBasisSize G; hc ▸ hT.natCard_le_sq

/-- For every finite group `G`, `Real.sqrt (Nat.card G) ≤ differenceBasisSize G`. -/
theorem sqrt_natCard_le_differenceBasisSize (G : Type*) [Group G] [Finite G] :
    Real.sqrt (Nat.card G) ≤ differenceBasisSize G :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast natCard_le_differenceBasisSize_sq G⟩

/-- **AM–GM lower bound on the subset decomposition number**:
for every finite group `G`, `2 * Real.sqrt (Nat.card G) ≤ decompositionNumber G`. -/
theorem two_mul_sqrt_natCard_le_decompositionNumber (G : Type*) [Group G] [Finite G] :
    2 * Real.sqrt (Nat.card G) ≤ decompositionNumber G := by
  obtain ⟨A, B, hAB, hc⟩ := exists_isSubsetFactorization_add_card_eq_decompositionNumber G
  have hmul : (Nat.card G : ℝ) ≤ (A.card : ℝ) * B.card := by exact_mod_cast hAB.natCard_le_mul_card
  have hcr : (A.card : ℝ) + B.card = decompositionNumber G := by exact_mod_cast hc
  have hsq : (2 * Real.sqrt (Nat.card G)) ^ 2 = (4 : ℝ) * Nat.card G := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  nlinarith [Real.sqrt_nonneg (Nat.card G), sq_nonneg ((A.card : ℝ) - B.card)]

/-- **Product basis bound via translation normalization**:
for every finite group `G`, `productBasisSize G + 1 ≤ decompositionNumber G`. -/
theorem productBasisSize_add_one_le_decompositionNumber (G : Type*) [Group G] [Finite G] :
    productBasisSize G + 1 ≤ decompositionNumber G := by
  obtain ⟨A, B, hAB, hc⟩ := exists_isSubsetFactorization_add_card_eq_decompositionNumber G
  obtain ⟨S, hS, hcard⟩ := hAB.exists_isProductBasis_card_add_one_le
  exact (Nat.add_le_add_right (productBasisSize_le_card hS) 1).trans (hc ▸ hcard)

/-- **Difference basis bound via translation normalization**:
for every finite group `G`, `differenceBasisSize G + 1 ≤ decompositionNumber G`. -/
theorem differenceBasisSize_add_one_le_decompositionNumber (G : Type*) [Group G] [Finite G] :
    differenceBasisSize G + 1 ≤ decompositionNumber G := by
  obtain ⟨A, B, hAB, hc⟩ := exists_isSubsetFactorization_add_card_eq_decompositionNumber G
  obtain ⟨T, hT, hcard⟩ := hAB.exists_isDifferenceBasis_card_add_one_le
  exact (Nat.add_le_add_right (differenceBasisSize_le_card hT) 1).trans (hc ▸ hcard)

end ExtremalSizes

/-! ### 3. Kozma–Lev Asymmetric Decomposition Property and Inductive Transfers -/

section AsymmetricDecomposition

/-- **Kozma–Lev asymmetric decomposition property** at constant `c : ℝ`:
for every real `x` with `1 ≤ x ≤ Nat.card G`, there exist finite subsets `A, B` of `G` factoring
`G` with `A.card / x + B.card * x / Nat.card G ≤ c`. -/
def SatisfiesAsymmetricDecomposition (G : Type*) [Group G] (c : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → x ≤ Nat.card G →
    ∃ A B : Finset G, IsSubsetFactorization (A : Set G) (B : Set G) ∧
      (A.card : ℝ) / x + (B.card : ℝ) * x / (Nat.card G : ℝ) ≤ c

/-- Definitional unfolding of `Group.SatisfiesAsymmetricDecomposition`. -/
theorem satisfiesAsymmetricDecomposition_def (G : Type*) [Group G] (c : ℝ) :
    SatisfiesAsymmetricDecomposition G c =
      (∀ x : ℝ, 1 ≤ x → x ≤ Nat.card G →
        ∃ A B : Finset G, IsSubsetFactorization (A : Set G) (B : Set G) ∧
          (A.card : ℝ) / x + (B.card : ℝ) * x / (Nat.card G : ℝ) ≤ c) := rfl

@[simp, grind =]
theorem satisfiesAsymmetricDecomposition_iff {G : Type*} [Group G] {c : ℝ} :
    SatisfiesAsymmetricDecomposition G c ↔
      ∀ x : ℝ, 1 ≤ x → x ≤ Nat.card G →
        ∃ A B : Finset G, IsSubsetFactorization (A : Set G) (B : Set G) ∧
          (A.card : ℝ) / x + (B.card : ℝ) * x / (Nat.card G : ℝ) ≤ c := Iff.rfl

/-- Monotonicity of `Group.SatisfiesAsymmetricDecomposition` in the upper constant `c`. -/
theorem SatisfiesAsymmetricDecomposition.mono {G : Type*} [Group G] {c c' : ℝ}
    (h : SatisfiesAsymmetricDecomposition G c) (hle : c ≤ c') :
    SatisfiesAsymmetricDecomposition G c' := fun x hx1 hxn ↦
  let ⟨A, B, hAB, hbd⟩ := h x hx1 hxn; ⟨A, B, hAB, hbd.trans hle⟩

/-- Transport of `Group.SatisfiesAsymmetricDecomposition` along a group isomorphism `G ≃* G'`. -/
theorem SatisfiesAsymmetricDecomposition.map_mulEquiv {G G' : Type*} [Group G] [Group G'] {c : ℝ}
    (h : SatisfiesAsymmetricDecomposition G c) (e : G ≃* G') :
    SatisfiesAsymmetricDecomposition G' c := by
  rw [satisfiesAsymmetricDecomposition_iff] at h ⊢
  have hcard : Nat.card G = Nat.card G' := Nat.card_congr e.toEquiv
  intro x hx1 hxn
  rw [← hcard] at hxn ⊢
  obtain ⟨A, B, hAB, hbd⟩ := h x hx1 hxn
  refine ⟨A.map e.toEquiv.toEmbedding, B.map e.toEquiv.toEmbedding, ?_, ?_⟩
  · rw [Finset.coe_map, Finset.coe_map]; exact hAB.image_mulEquiv e
  · rwa [Finset.card_map, Finset.card_map]

/-- Isomorphism invariance of `Group.SatisfiesAsymmetricDecomposition`. -/
theorem _root_.MulEquiv.satisfiesAsymmetricDecomposition_iff {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') {c : ℝ} :
    SatisfiesAsymmetricDecomposition G c ↔ SatisfiesAsymmetricDecomposition G' c :=
  ⟨fun h ↦ h.map_mulEquiv e, fun h ↦ h.map_mulEquiv e.symm⟩

/-- **Specialization at $x = \sqrt{|G|}$**:
for any finite group `G`, `SatisfiesAsymmetricDecomposition G c` implies
`(decompositionNumber G : ℝ) ≤ c * Real.sqrt (Nat.card G)`. -/
theorem SatisfiesAsymmetricDecomposition.decompositionNumber_le {G : Type*} [Group G] [Finite G]
    {c : ℝ} (h : SatisfiesAsymmetricDecomposition G c) :
    (decompositionNumber G : ℝ) ≤ c * Real.sqrt (Nat.card G) := by
  have h1_le : (1 : ℝ) ≤ Nat.card G := by exact_mod_cast (Nat.card_pos (α := G))
  let s := Real.sqrt (Nat.card G)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt h1_le
  have hsn : s ≤ Nat.card G := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨A, B, hAB, hbd⟩ := h s hs1 hsn
  have hd_le : (decompositionNumber G : ℝ) ≤ (A.card : ℝ) + B.card := by
    exact_mod_cast decompositionNumber_le_add_card hAB
  have hsq : s * s = (Nat.card G : ℝ) := Real.mul_self_sqrt (by positivity)
  have heq : ((A.card : ℝ) / s + (B.card : ℝ) * s / (Nat.card G : ℝ)) * s =
      (A.card : ℝ) + B.card := by rw [← hsq]; field_simp [hs_pos.ne']
  linarith [mul_le_mul_of_nonneg_right hbd hs_pos.le]

/-- Any finite group satisfying `SatisfiesAsymmetricDecomposition G c` forces `2 ≤ c`. -/
theorem SatisfiesAsymmetricDecomposition.two_le {G : Type*} [Group G] [Finite G] {c : ℝ}
    (h : SatisfiesAsymmetricDecomposition G c) : 2 ≤ c := by
  have hs_pos : 0 < Real.sqrt (Nat.card G) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (Nat.card_pos (α := G)))
  nlinarith [two_mul_sqrt_natCard_le_decompositionNumber G, h.decompositionNumber_le]

/-- Strict product basis size bound `(productBasisSize G : ℝ) < c * Real.sqrt (Nat.card G)` for a
finite group satisfying `SatisfiesAsymmetricDecomposition G c`. -/
theorem SatisfiesAsymmetricDecomposition.productBasisSize_lt {G : Type*} [Group G] [Finite G]
    {c : ℝ} (h : SatisfiesAsymmetricDecomposition G c) :
    (productBasisSize G : ℝ) < c * Real.sqrt (Nat.card G) := by
  have hle : (productBasisSize G : ℝ) + 1 ≤ decompositionNumber G := by
    exact_mod_cast productBasisSize_add_one_le_decompositionNumber G
  linarith [h.decompositionNumber_le]

/-- Weak product basis size bound `(productBasisSize G : ℝ) ≤ c * Real.sqrt (Nat.card G)` for a
finite group satisfying `SatisfiesAsymmetricDecomposition G c`. -/
theorem SatisfiesAsymmetricDecomposition.productBasisSize_le {G : Type*} [Group G] [Finite G]
    {c : ℝ} (h : SatisfiesAsymmetricDecomposition G c) :
    (productBasisSize G : ℝ) ≤ c * Real.sqrt (Nat.card G) := h.productBasisSize_lt.le

/-- Strict difference basis size bound `(differenceBasisSize G : ℝ) < c * Real.sqrt (Nat.card G)`
for a finite group satisfying `SatisfiesAsymmetricDecomposition G c`. -/
theorem SatisfiesAsymmetricDecomposition.differenceBasisSize_lt {G : Type*} [Group G] [Finite G]
    {c : ℝ} (h : SatisfiesAsymmetricDecomposition G c) :
    (differenceBasisSize G : ℝ) < c * Real.sqrt (Nat.card G) := by
  have hle : (differenceBasisSize G : ℝ) + 1 ≤ decompositionNumber G := by
    exact_mod_cast differenceBasisSize_add_one_le_decompositionNumber G
  linarith [h.decompositionNumber_le]

/-- Weak difference basis size bound `(differenceBasisSize G : ℝ) ≤ c * Real.sqrt (Nat.card G)` for
a finite group satisfying `SatisfiesAsymmetricDecomposition G c`. -/
theorem SatisfiesAsymmetricDecomposition.differenceBasisSize_le {G : Type*} [Group G] [Finite G]
    {c : ℝ} (h : SatisfiesAsymmetricDecomposition G c) :
    (differenceBasisSize G : ℝ) ≤ c * Real.sqrt (Nat.card G) := h.differenceBasisSize_lt.le

/-- Existence of a finite product basis of cardinality `< c * Real.sqrt (Nat.card G)`. -/
theorem SatisfiesAsymmetricDecomposition.exists_isProductBasis_card_lt {G : Type*} [Group G]
    [Finite G] {c : ℝ} (h : SatisfiesAsymmetricDecomposition G c) :
    ∃ S : Finset G, IsProductBasis (S : Set G) ∧ (S.card : ℝ) < c * Real.sqrt (Nat.card G) :=
  let ⟨S, hS, hc⟩ := exists_isProductBasis_card_eq_productBasisSize G
  ⟨S, hS, by rw [hc]; exact h.productBasisSize_lt⟩

/-- Existence of a finite product basis of cardinality `≤ c * Real.sqrt (Nat.card G)`. -/
theorem SatisfiesAsymmetricDecomposition.exists_isProductBasis_card_le {G : Type*} [Group G]
    [Finite G] {c : ℝ} (h : SatisfiesAsymmetricDecomposition G c) :
    ∃ S : Finset G, IsProductBasis (S : Set G) ∧ (S.card : ℝ) ≤ c * Real.sqrt (Nat.card G) :=
  let ⟨S, hS, hlt⟩ := h.exists_isProductBasis_card_lt; ⟨S, hS, hlt.le⟩

/-- Existence of a finite difference basis of cardinality `< c * Real.sqrt (Nat.card G)`. -/
theorem SatisfiesAsymmetricDecomposition.exists_isDifferenceBasis_card_lt {G : Type*} [Group G]
    [Finite G] {c : ℝ} (h : SatisfiesAsymmetricDecomposition G c) :
    ∃ T : Finset G, IsDifferenceBasis (T : Set G) ∧ (T.card : ℝ) < c * Real.sqrt (Nat.card G) :=
  let ⟨T, hT, hc⟩ := exists_isDifferenceBasis_card_eq_differenceBasisSize G
  ⟨T, hT, by rw [hc]; exact h.differenceBasisSize_lt⟩

/-- Existence of a finite difference basis of cardinality `≤ c * Real.sqrt (Nat.card G)`. -/
theorem SatisfiesAsymmetricDecomposition.exists_isDifferenceBasis_card_le {G : Type*} [Group G]
    [Finite G] {c : ℝ} (h : SatisfiesAsymmetricDecomposition G c) :
    ∃ T : Finset G, IsDifferenceBasis (T : Set G) ∧ (T.card : ℝ) ≤ c * Real.sqrt (Nat.card G) :=
  let ⟨T, hT, hlt⟩ := h.exists_isDifferenceBasis_card_lt; ⟨T, hT, hlt.le⟩

private lemma two_le_four_div_sqrt_three : (2 : ℝ) ≤ 4 / Real.sqrt 3 := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have hsq : (2 * Real.sqrt 3) ^ 2 ≤ 4 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith

/-- Every subsingleton group satisfies `SatisfiesAsymmetricDecomposition G 2`. -/
theorem satisfiesAsymmetricDecomposition_two_of_subsingleton (G : Type*) [Group G]
    [Subsingleton G] : SatisfiesAsymmetricDecomposition G 2 := fun x hx1 hxn ↦ by
  rw [Nat.card_unique, Nat.cast_one] at hxn ⊢
  obtain rfl : x = 1 := le_antisymm hxn hx1
  exact ⟨{1}, {1}, isSubsetFactorization_iff_forall.mpr fun g ↦
    ⟨1, by simp, 1, by simp, by simp [Subsingleton.elim g 1]⟩, by norm_num⟩

/-- Every subsingleton group satisfies `SatisfiesAsymmetricDecomposition G (4 / Real.sqrt 3)`. -/
theorem satisfiesAsymmetricDecomposition_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    SatisfiesAsymmetricDecomposition G (4 / Real.sqrt 3) :=
  (satisfiesAsymmetricDecomposition_two_of_subsingleton G).mono two_le_four_div_sqrt_three

/-- **Right-transversal subgroup lifting step.**
If `H ≤ G` satisfies `SatisfiesAsymmetricDecomposition H c` inside a finite group `G`, then for
every `x ∈ [1, Nat.card H]`, `G` admits a finite subset factorization achieving `c` at `x`. -/
theorem exists_isSubsetFactorization_of_subgroup_le {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) {c x : ℝ} (hH : SatisfiesAsymmetricDecomposition H c)
    (hx1 : 1 ≤ x) (hxH : x ≤ Nat.card H) :
    ∃ A B : Finset G, IsSubsetFactorization (A : Set G) (B : Set G) ∧
      (A.card : ℝ) / x + (B.card : ℝ) * x / (Nat.card G : ℝ) ≤ c := by
  classical
  cases nonempty_fintype (G ⧸ H)
  obtain ⟨A₀, B₀, hAB₀, hbd₀⟩ := hH x hx1 hxH
  let sec : G ⧸ H → G := Quotient.out
  let R : Finset G := (Finset.univ : Finset (G ⧸ H)).image (fun q ↦ (sec q)⁻¹)
  let A : Finset G := A₀.map ⟨Subtype.val, Subtype.val_injective⟩
  let B : Finset G := (B₀.map ⟨Subtype.val, Subtype.val_injective⟩) * R
  refine ⟨A, B, isSubsetFactorization_iff_forall.mpr fun g ↦ ?_, ?_⟩
  · let q : G ⧸ H := (g⁻¹ : G)
    have hmem : (sec q)⁻¹ * g⁻¹ ∈ H := QuotientGroup.eq.mp (Quotient.out_eq q)
    let h_el : H := ⟨g * sec q, by simpa [mul_assoc] using H.inv_mem hmem⟩
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := isSubsetFactorization_iff_forall.mp hAB₀ h_el
    refine ⟨a₀.val, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩), b₀.val * (sec q)⁻¹,
      Finset.mem_coe.mpr (Finset.mul_mem_mul (Finset.mem_map.mpr ⟨b₀, hb₀, rfl⟩)
        (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)), ?_⟩
    have hval : (a₀ : G) * b₀ = g * sec q := congrArg Subtype.val hab₀
    calc (a₀ : G) * (b₀ * (sec q)⁻¹) = ((a₀ : G) * b₀) * (sec q)⁻¹ := by group
      _ = (g * sec q) * (sec q)⁻¹ := by rw [hval]
      _ = g := by group
  · have hR_card : R.card ≤ H.index :=
      Finset.card_image_le.trans <| by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    have hB_card : (B.card : ℝ) ≤ (B₀.card : ℝ) * H.index := by
      exact_mod_cast Finset.card_mul_le.trans
        (by rw [Finset.card_map]; exact Nat.mul_le_mul_left _ hR_card)
    have hG_card : (Nat.card G : ℝ) = (Nat.card H : ℝ) * H.index := by
      exact_mod_cast (Subgroup.card_mul_index H).symm
    have hH_pos : (0 : ℝ) < Nat.card H := by exact_mod_cast (Nat.card_pos (α := H))
    have hidx_pos : (0 : ℝ) < H.index := by
      exact_mod_cast Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H))
    have hx_pos : 0 < x := by linarith
    have hterm2 : (B.card : ℝ) * x / (Nat.card G : ℝ) ≤
        (B₀.card : ℝ) * x / (Nat.card H : ℝ) := by
      rw [hG_card]
      calc (B.card : ℝ) * x / ((Nat.card H : ℝ) * H.index)
          ≤ ((B₀.card : ℝ) * H.index) * x / ((Nat.card H : ℝ) * H.index) := by gcongr
        _ = (B₀.card : ℝ) * x / (Nat.card H : ℝ) := by field_simp [hH_pos.ne', hidx_pos.ne']
    have hA_card : A.card = A₀.card := Finset.card_map _
    rw [hA_card]; linarith

/-- **Inversion duality step.**
In a group `G`, if `1 ≤ x ≤ Nat.card G` and the asymmetric decomposition bound at `c` holds at
`y = (Nat.card G : ℝ) / x`, then replacing `(A, B)` with `(B⁻¹, A⁻¹)` yields the bound at `x`. -/
theorem exists_isSubsetFactorization_of_div_natCard {G : Type*} [Group G] {c x : ℝ}
    (hx1 : 1 ≤ x) (hxG : x ≤ Nat.card G)
    (hdiv : ∃ A B : Finset G, IsSubsetFactorization (A : Set G) (B : Set G) ∧
      (A.card : ℝ) / ((Nat.card G : ℝ) / x) +
        (B.card : ℝ) * ((Nat.card G : ℝ) / x) / (Nat.card G : ℝ) ≤ c) :
    ∃ A B : Finset G, IsSubsetFactorization (A : Set G) (B : Set G) ∧
      (A.card : ℝ) / x + (B.card : ℝ) * x / (Nat.card G : ℝ) ≤ c := by
  classical
  obtain ⟨A₀, B₀, hAB₀, hbd₀⟩ := hdiv
  have hx_pos : 0 < x := by linarith
  have hG_pos : (0 : ℝ) < Nat.card G := by linarith
  refine ⟨B₀⁻¹, A₀⁻¹, by rw [Finset.coe_inv, Finset.coe_inv]; exact hAB₀.inv, ?_⟩
  rw [Finset.card_inv, Finset.card_inv]
  have heq : (B₀.card : ℝ) / x + (A₀.card : ℝ) * x / (Nat.card G : ℝ) =
      (A₀.card : ℝ) / ((Nat.card G : ℝ) / x) +
        (B₀.card : ℝ) * ((Nat.card G : ℝ) / x) / (Nat.card G : ℝ) := by
    field_simp [hx_pos.ne', hG_pos.ne']; ring
  linarith

/-- **Subquadratic-index reduction step.**
If `G` is a finite group and `H ≤ G` satisfies `H.index ^ 2 ≤ Nat.card G` and
`SatisfiesAsymmetricDecomposition H c`, then `SatisfiesAsymmetricDecomposition G c`. -/
theorem satisfiesAsymmetricDecomposition_of_subgroup_index_sq_le {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hidx : H.index ^ 2 ≤ Nat.card G) {c : ℝ}
    (hH : SatisfiesAsymmetricDecomposition H c) :
    SatisfiesAsymmetricDecomposition G c := fun x hx1 hxG ↦ by
  by_cases hxH : x ≤ Nat.card H
  · exact exists_isSubsetFactorization_of_subgroup_le H hH hx1 hxH
  · push Not at hxH
    apply exists_isSubsetFactorization_of_div_natCard hx1 hxG
    have hx_pos : 0 < x := by linarith
    have hmul_idx : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
    have hidx_pos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
    have hidx_le_H : H.index ≤ Nat.card H := by nlinarith [sq H.index]
    have hG_le_sq : (Nat.card G : ℝ) ≤ (Nat.card H : ℝ) * Nat.card H := by
      exact_mod_cast (hmul_idx ▸ Nat.mul_le_mul_left (Nat.card H) hidx_le_H)
    refine exists_isSubsetFactorization_of_subgroup_le H hH ((one_le_div hx_pos).mpr hxG) ?_
    rw [div_le_iff₀ hx_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.card H)]

/-- If a nontrivial finite group `G` satisfies `SatisfiesSubquadraticMinimalIndex G` and every
minimal-index proper subgroup satisfies `SatisfiesAsymmetricDecomposition · c`, then so does `G`. -/
theorem satisfiesAsymmetricDecomposition_of_satisfiesSubquadraticMinimalIndex {G : Type*} [Group G]
    [Finite G] [Nontrivial G] (hq : SatisfiesSubquadraticMinimalIndex G) {c : ℝ}
    (hproper : ∀ H : Subgroup G, H < ⊤ → H.index = minimalProperIndex G →
      SatisfiesAsymmetricDecomposition H c) :
    SatisfiesAsymmetricDecomposition G c := by
  obtain ⟨H, hlt, hidx⟩ := exists_lt_top_index_eq_minimalProperIndex G
  exact satisfiesAsymmetricDecomposition_of_subgroup_index_sq_le H
    (hidx ▸ (satisfiesSubquadraticMinimalIndex_iff.mp hq).le) (hproper H hlt hidx)

/-- **Normal-subgroup and quotient extension step.**
If `N` is a normal subgroup of a finite group `G` and both `N` and `G ⧸ N` satisfy
`SatisfiesAsymmetricDecomposition · c`, then `SatisfiesAsymmetricDecomposition G c`. -/
theorem satisfiesAsymmetricDecomposition_of_normal_and_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {c : ℝ} (hN : SatisfiesAsymmetricDecomposition N c)
    (hQ : SatisfiesAsymmetricDecomposition (G ⧸ N) c) :
    SatisfiesAsymmetricDecomposition G c := fun x hx1 hxG ↦ by
  classical
  by_cases hxN : x ≤ Nat.card N
  · exact exists_isSubsetFactorization_of_subgroup_le N hN hx1 hxN
  · push Not at hxN
    cases nonempty_fintype G
    let π : G →* G ⧸ N := QuotientGroup.mk' N
    have hN_pos : (0 : ℝ) < Nat.card N := by exact_mod_cast (Nat.card_pos (α := N))
    have hQ_pos : (0 : ℝ) < Nat.card (G ⧸ N) := by exact_mod_cast (Nat.card_pos (α := G ⧸ N))
    have hG_card : (Nat.card G : ℝ) = (Nat.card N : ℝ) * Nat.card (G ⧸ N) := by
      have hn := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      rw [mul_comm] at hn; exact_mod_cast hn
    let z : ℝ := x / Nat.card N
    have hz1 : 1 ≤ z := (one_le_div hN_pos).mpr hxN.le
    have hzQ : z ≤ Nat.card (G ⧸ N) := by
      dsimp [z]; rw [div_le_iff₀ hN_pos, mul_comm, ← hG_card]; exact hxG
    obtain ⟨AQ, BQ, hABQ, hbdQ⟩ := hQ z hz1 hzQ
    let sec : G ⧸ N → G := Quotient.out
    have hsec : ∀ q : G ⧸ N, π (sec q) = q := Quotient.out_eq
    let A : Finset G := (Finset.univ : Finset G).filter (fun g ↦ π g ∈ AQ)
    let B : Finset G := BQ.image sec
    refine ⟨A, B, isSubsetFactorization_iff_forall.mpr fun g ↦ ?_, ?_⟩
    · obtain ⟨aq, haq, bq, hbq, habq⟩ := isSubsetFactorization_iff_forall.mp hABQ (π g)
      refine ⟨g * (sec bq)⁻¹, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
        sec bq, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨bq, hbq, rfl⟩), inv_mul_cancel_right g _⟩
      rwa [map_mul, map_inv, hsec bq, ← habq, mul_inv_cancel_right]
    · let φ : N × {q : G ⧸ N // q ∈ AQ} ≃ {g : G // g ∈ A} :=
        { toFun := fun ⟨n, ⟨q, hq⟩⟩ ↦ ⟨(n : G) * sec q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by
              have hker : π (n : G) = 1 := (QuotientGroup.eq_one_iff (n : G)).mpr n.property
              rw [map_mul, hker, one_mul, hsec q]; exact hq⟩⟩
          invFun := fun ⟨g, hg⟩ ↦
            ⟨⟨g * (sec (π g))⁻¹, (QuotientGroup.eq_one_iff (g * (sec (π g))⁻¹)).mp <| by
              change π (g * (sec (π g))⁻¹) = 1
              rw [map_mul, map_inv, hsec (π g), mul_inv_cancel]⟩,
             ⟨π g, (Finset.mem_filter.mp hg).2⟩⟩
          left_inv := fun ⟨n, ⟨q, hq⟩⟩ ↦ by
            have hker : π (n : G) = 1 := (QuotientGroup.eq_one_iff (n : G)).mpr n.property
            have hπ : π ((n : G) * sec q) = q := by rw [map_mul, hker, one_mul, hsec q]
            exact Prod.ext (Subtype.ext (by
              change ((n : G) * sec q) * (sec (π ((n : G) * sec q)))⁻¹ = n
              rw [hπ, mul_inv_cancel_right])) (Subtype.ext hπ)
          right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (inv_mul_cancel_right g (sec (π g))) }
      have hA_card : A.card = Nat.card N * AQ.card := by
        have hc := Nat.card_congr φ
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := {q : G ⧸ N // q ∈ AQ}), Fintype.card_coe,
          Nat.card_eq_fintype_card (α := {g : G // g ∈ A}), Fintype.card_coe] at hc
        exact hc.symm
      have hB_card : (B.card : ℝ) ≤ BQ.card := by exact_mod_cast Finset.card_image_le
      have hx_eq : x = (Nat.card N : ℝ) * z := by dsimp [z]; field_simp [hN_pos.ne']
      have hterm1 : (A.card : ℝ) / x = (AQ.card : ℝ) / z := by
        rw [hA_card, Nat.cast_mul, hx_eq]; field_simp [hN_pos.ne', (show z ≠ 0 by linarith)]
      have hterm2 : (B.card : ℝ) * x / (Nat.card G : ℝ) ≤
          (BQ.card : ℝ) * z / (Nat.card (G ⧸ N) : ℝ) := by
        rw [hG_card, hx_eq]
        calc (B.card : ℝ) * ((Nat.card N : ℝ) * z) / ((Nat.card N : ℝ) * Nat.card (G ⧸ N))
            ≤ (BQ.card : ℝ) * ((Nat.card N : ℝ) * z) / ((Nat.card N : ℝ) * Nat.card (G ⧸ N)) := by
              gcongr
          _ = (BQ.card : ℝ) * z / (Nat.card (G ⧸ N) : ℝ) := by field_simp [hN_pos.ne', hQ_pos.ne']
      linarith

end AsymmetricDecomposition

/-! ### 4. Convex Envelope Optimization, Cyclic & Solvable Groups, and Conditional Induction -/

section CyclicAndSolvable

private lemma twenty_three_div_ten_le_four_div_sqrt_three : (23 : ℝ) / 10 ≤ 4 / Real.sqrt 3 := by
  rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
  have hsq : (23 * Real.sqrt 3) ^ 2 ≤ (4 * 10 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith

private lemma exists_nat_pos_mul_ge_and_bound_le_sqrt (n : ℕ) (hn : 2 ≤ n) (x : ℝ)
    (hx1 : 1 ≤ x) (hx_sq : x ≤ Real.sqrt n) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n ≤ a * b ∧
      (a : ℝ) / x + (b : ℝ) * x / n ≤ 4 / Real.sqrt 3 := by
  have hx_pos : 0 < x := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hx2_le_n : x ^ 2 ≤ n := by
    have hsq := mul_le_mul hx_sq hx_sq hx_pos.le (Real.sqrt_nonneg n)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hsq; linarith [sq x]
  by_cases hx_rt3 : x ≤ Real.sqrt 3
  · refine ⟨1, n, le_rfl, by omega, by omega, ?_⟩
    have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h1_rt : (1 : ℝ) < Real.sqrt 3 :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hquad : Real.sqrt 3 * (x ^ 2 + 1) ≤ 4 * x := by
      nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 3 * x - 1 by nlinarith) (sub_nonneg.mpr hx_rt3)]
    have hrew : (1 : ℝ) / x + (n : ℝ) * x / n = (x ^ 2 + 1) / x := by
      field_simp [hx_pos.ne', hn_pos.ne']; ring
    rw [Nat.cast_one, hrew, div_le_div_iff₀ hx_pos hs_pos]; linarith
  · push Not at hx_rt3
    have hn4 : 4 ≤ n := by
      have h3_eq : (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      have h3n : (3 : ℝ) < n := by nlinarith [Real.sqrt_nonneg 3]
      have h3nat : 3 < n := by exact_mod_cast h3n
      omega
    by_cases hx2 : x ≤ 2
    · let b : ℕ := (n + 1) / 2
      refine ⟨2, b, by omega, by dsimp [b]; omega, by dsimp [b]; omega, ?_⟩
      have hb_le : (b : ℝ) / n ≤ 3 / 5 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have h10b : b * 5 ≤ 3 * n := by dsimp [b]; omega
        exact_mod_cast h10b
      have h5_lt : 5 < 3 * x := by
        have h25 : (5 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      have hstep1 : (2 : ℝ) / x + (b : ℝ) * x / n ≤ 2 / x + 3 * x / 5 := by
        have h1 : (b : ℝ) * x / n = ((b : ℝ) / n) * x := by ring
        have h2 : 3 * x / 5 = (3 / 5 : ℝ) * x := by ring
        rw [h1, h2]; gcongr
      have hstep2 : (2 : ℝ) / x + 3 * x / 5 ≤ 11 / 5 := by
        have hident : (2 : ℝ) / x + 3 * x / 5 - 11 / 5 = (3 * x - 5) * (x - 2) / (5 * x) := by
          field_simp [hx_pos.ne']; ring
        have hdiv : (3 * x - 5) * (x - 2) / (5 * x) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by positivity)
        linarith
      exact (hstep1.trans hstep2).trans
        ((by norm_num : (11 : ℝ) / 5 ≤ 23 / 10).trans twenty_three_div_ten_le_four_div_sqrt_three)
    · push Not at hx2
      let k : ℕ := Nat.floor x
      have hk2 : 2 ≤ k := Nat.le_floor hx2.le
      have hkx : (k : ℝ) ≤ x := Nat.floor_le hx_pos.le
      have hxk1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      have henv : ∀ a : ℕ, 1 ≤ a →
          let b := (n + a - 1) / a
          1 ≤ b ∧ n ≤ a * b ∧
            (a : ℝ) / x + (b : ℝ) * x / n ≤
              ((a : ℝ) + 1 - 1 / (a : ℝ)) / x + x / (a : ℝ) := fun a ha ↦ by
        intro b
        have hb1 : 1 ≤ b := (Nat.le_div_iff_mul_le ha).mpr (by omega)
        have hmul_ge : n ≤ a * b := by
          dsimp [b]
          have := Nat.div_add_mod (n + a - 1) a
          have := Nat.mod_lt (n + a - 1) ha
          omega
        have hmul_le : a * b ≤ n + a - 1 := by
          dsimp [b]; rw [mul_comm]; exact Nat.div_mul_le_self _ _
        have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
        have ha_ge1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
        have hab_r : (a : ℝ) * b ≤ (n : ℝ) + a - 1 := by
          have hr : (a : ℝ) * b + 1 ≤ (n : ℝ) + a := by
            exact_mod_cast (by omega : a * b + 1 ≤ n + a)
          linarith
        have hb_le : (b : ℝ) ≤ ((n : ℝ) - 1) / a + 1 := by
          have heq : ((n : ℝ) - 1) / a + 1 = ((n : ℝ) + a - 1) / a := by
            field_simp [ha_pos.ne']; ring
          rw [heq, le_div_iff₀ ha_pos]; linarith
        have hxn_le : x / n ≤ 1 / x := by rw [div_le_div_iff₀ hn_pos hx_pos]; linarith [sq x]
        have hstep_b : (b : ℝ) * x / n ≤ (((n : ℝ) - 1) / a + 1) * (x / n) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hb_le (div_nonneg hx_pos.le hn_pos.le)
        have hrew1 : (((n : ℝ) - 1) / a + 1) * (x / n) =
            x / a + (((a : ℝ) - 1) / a) * (x / n) := by field_simp [ha_pos.ne', hn_pos.ne']; ring
        have hstep_x : (((a : ℝ) - 1) / a) * (x / n) ≤ (((a : ℝ) - 1) / a) * (1 / x) :=
          mul_le_mul_of_nonneg_left hxn_le (div_nonneg (by linarith) ha_pos.le)
        have hrew2 : (a : ℝ) / x + (x / a + (((a : ℝ) - 1) / a) * (1 / x)) =
            ((a : ℝ) + 1 - 1 / (a : ℝ)) / x + x / (a : ℝ) := by
          field_simp [ha_pos.ne', hx_pos.ne']; ring
        exact ⟨hb1, hmul_ge, by linarith⟩
      by_cases hmid : x ≤ (k : ℝ) + 1 / 2
      · obtain ⟨hb1, hmul, hle_env⟩ := henv k (by omega)
        refine ⟨k, (n + k - 1) / k, by omega, hb1, hmul, ?_⟩
        have hk_pos : (0 : ℝ) < k := by positivity
        have hk_r2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        have hP : 4 * x ^ 2 - 9 * (k : ℝ) * x + 4 * ((k : ℝ) ^ 2 + k - 1) ≤ 0 := by
          have hident : 4 * x ^ 2 - 9 * (k : ℝ) * x + 4 * ((k : ℝ) ^ 2 + k - 1) =
              -4 * (x - k) * ((k : ℝ) + 1 / 2 - x) -
                2 * ((k : ℝ) + 1 / 2 - x) * ((k : ℝ) - 2) ^ 2 -
                (x - k) * ((k : ℝ) - 2) * (2 * k - 3) := by ring
          nlinarith [mul_nonneg (sub_nonneg.mpr hkx) (sub_nonneg.mpr hmid),
            mul_nonneg (sub_nonneg.mpr hmid) (sq_nonneg ((k : ℝ) - 2)),
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hkx) (by linarith : 0 ≤ (k : ℝ) - 2))
              (by linarith : 0 ≤ 2 * (k : ℝ) - 3)]
        have h94 : ((k : ℝ) + 1 - 1 / (k : ℝ)) / x + x / (k : ℝ) ≤ 9 / 4 := by
          have hrew : ((k : ℝ) + 1 - 1 / (k : ℝ)) / x + x / (k : ℝ) - 9 / 4 =
              (4 * x ^ 2 - 9 * (k : ℝ) * x + 4 * ((k : ℝ) ^ 2 + k - 1)) / (4 * k * x) := by
            field_simp [hk_pos.ne', hx_pos.ne']; ring
          linarith [div_nonpos_of_nonpos_of_nonneg hP (by positivity : (0 : ℝ) ≤ 4 * k * x)]
        exact (hle_env.trans h94).trans
          ((by norm_num : (9 : ℝ) / 4 ≤ 23 / 10).trans twenty_three_div_ten_le_four_div_sqrt_three)
      · push Not at hmid
        let m : ℕ := k + 1
        obtain ⟨hb1, hmul, hle_env⟩ := henv m (by dsimp [m]; omega)
        refine ⟨m, (n + m - 1) / m, by dsimp [m]; omega, hb1, hmul, ?_⟩
        have hk_r2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        have hm3 : (3 : ℝ) ≤ m := by dsimp [m]; push_cast; linarith
        have hm_pos : (0 : ℝ) < m := by linarith
        have hxm_low : (m : ℝ) - 1 / 2 < x := by dsimp [m]; push_cast; linarith
        have hxm_hi : x < m := by dsimp [m]; push_cast; exact hxk1
        have hQ : 10 * x ^ 2 - 23 * (m : ℝ) * x + 10 * ((m : ℝ) ^ 2 + m - 1) ≤ 0 := by
          have hident : 10 * x ^ 2 - 23 * (m : ℝ) * x + 10 * ((m : ℝ) ^ 2 + m - 1) =
              -10 * (x - (m : ℝ) + 1 / 2) * ((m : ℝ) - x) -
                ((m : ℝ) - x) * ((m : ℝ) - 3) * (6 * m - 5) -
                2 * (x - (m : ℝ) + 1 / 2) *
                  (3 * ((m : ℝ) - 3) ^ 2 + 8 * ((m : ℝ) - 3) + 7) := by ring
          have ht1 : 0 ≤ (x - (m : ℝ) + 1 / 2) * ((m : ℝ) - x) :=
            mul_nonneg (by linarith) (by linarith)
          have ht2 : 0 ≤ ((m : ℝ) - x) * ((m : ℝ) - 3) * (6 * m - 5) :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
          have ht3 : 0 ≤ (x - (m : ℝ) + 1 / 2) *
              (3 * ((m : ℝ) - 3) ^ 2 + 8 * ((m : ℝ) - 3) + 7) :=
            mul_nonneg (by linarith) (by nlinarith [sq_nonneg ((m : ℝ) - 3)])
          linarith
        have h2310 : ((m : ℝ) + 1 - 1 / (m : ℝ)) / x + x / (m : ℝ) ≤ 23 / 10 := by
          have hrew : ((m : ℝ) + 1 - 1 / (m : ℝ)) / x + x / (m : ℝ) - 23 / 10 =
              (10 * x ^ 2 - 23 * (m : ℝ) * x + 10 * ((m : ℝ) ^ 2 + m - 1)) / (10 * m * x) := by
            field_simp [hm_pos.ne', hx_pos.ne']; ring
          linarith [div_nonpos_of_nonpos_of_nonneg hQ (by positivity : (0 : ℝ) ≤ 10 * m * x)]
        exact (hle_env.trans h2310).trans twenty_three_div_ten_le_four_div_sqrt_three

/-- **Convex rational envelope inequality for ceiling factorizations.**
For every integer `n ≥ 2` and every real `x ∈ [1, n]`, there exist integers `a ≥ 1` and `b ≥ 1`
with `n ≤ a * b` and `a / x + b * x / n ≤ 4 / Real.sqrt 3`. -/
theorem exists_nat_pos_mul_ge_and_bound (n : ℕ) (hn : 2 ≤ n) (x : ℝ)
    (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n ≤ a * b ∧
      (a : ℝ) / x + (b : ℝ) * x / n ≤ 4 / Real.sqrt 3 := by
  by_cases hx_sq : x ≤ Real.sqrt n
  · exact exists_nat_pos_mul_ge_and_bound_le_sqrt n hn x hx1 hx_sq
  · push Not at hx_sq
    have hx_pos : 0 < x := by linarith
    have hn_pos : (0 : ℝ) < n := by positivity
    let y : ℝ := (n : ℝ) / x
    have hy_sq : y ≤ Real.sqrt n := by
      dsimp [y]; rw [div_le_iff₀ hx_pos]
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
      linarith [mul_lt_mul_of_pos_left hx_sq (Real.sqrt_pos.mpr hn_pos)]
    obtain ⟨a, b, ha1, hb1, hmul, hbd⟩ :=
      exists_nat_pos_mul_ge_and_bound_le_sqrt n hn y ((one_le_div hx_pos).mpr hxn) hy_sq
    refine ⟨b, a, hb1, ha1, mul_comm a b ▸ hmul, ?_⟩
    have heq : (b : ℝ) / x + (a : ℝ) * x / n = (a : ℝ) / y + (b : ℝ) * y / n := by
      dsimp [y]; field_simp [hx_pos.ne', hn_pos.ne']; ring
    linarith

private lemma satisfiesAsymmetricDecomposition_multiplicative_zmod (n : ℕ) [NeZero n] :
    SatisfiesAsymmetricDecomposition (Multiplicative (ZMod n)) (4 / Real.sqrt 3) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  by_cases hn1 : n = 1
  · subst hn1; exact satisfiesAsymmetricDecomposition_of_subsingleton _
  · intro x hx1 hxn
    classical
    have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hcard] at hxn ⊢
    obtain ⟨a, b, ha1, hb1, hmul, hbd⟩ :=
      exists_nat_pos_mul_ge_and_bound n (by omega) x hx1 hxn
    let A : Finset (Multiplicative (ZMod n)) :=
      (Finset.range a).image (fun i : ℕ ↦ Multiplicative.ofAdd (i : ZMod n))
    let B : Finset (Multiplicative (ZMod n)) :=
      (Finset.range b).image (fun j : ℕ ↦ Multiplicative.ofAdd ((j * a : ℕ) : ZMod n))
    refine ⟨A, B, isSubsetFactorization_iff_forall.mpr fun y ↦ ?_, ?_⟩
    · let m : ℕ := (Multiplicative.toAdd y).val
      have hm_lt : m < n := ZMod.val_lt _
      let i : ℕ := m % a
      let j : ℕ := m / a
      have hi_lt : i < a := Nat.mod_lt m ha1
      have hj_lt : j < b := Nat.div_lt_of_lt_mul (by linarith [hm_lt, hmul, mul_comm a b])
      refine ⟨Multiplicative.ofAdd (i : ZMod n),
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt, rfl⟩),
        Multiplicative.ofAdd ((j * a : ℕ) : ZMod n),
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩), ?_⟩
      have hij : i + j * a = m := by dsimp [i, j]; rw [mul_comm, add_comm, Nat.div_add_mod]
      rw [← ofAdd_add, ← Nat.cast_add, hij, ZMod.natCast_zmod_val, ofAdd_toAdd]
    · have hA_le : (A.card : ℝ) ≤ a := by exact_mod_cast (Finset.card_image_le.trans (by simp))
      have hB_le : (B.card : ℝ) ≤ b := by exact_mod_cast (Finset.card_image_le.trans (by simp))
      have hx_pos : 0 < x := by linarith
      have hn_pos : (0 : ℝ) < n := by positivity
      exact (by gcongr : (A.card : ℝ) / x + (B.card : ℝ) * x / n ≤
        (a : ℝ) / x + (b : ℝ) * x / n).trans hbd

/-- **Asymmetric decomposition of finite cyclic groups (Kozma–Lev).**
Every finite cyclic group `G` satisfies `SatisfiesAsymmetricDecomposition G (4 / Real.sqrt 3)`. -/
theorem satisfiesAsymmetricDecomposition_of_isCyclic (G : Type*) [Group G] [Finite G]
    [IsCyclic G] : SatisfiesAsymmetricDecomposition G (4 / Real.sqrt 3) := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  exact (zmodCyclicMulEquiv (G := G) inferInstance).satisfiesAsymmetricDecomposition_iff.mp
    (satisfiesAsymmetricDecomposition_multiplicative_zmod (Nat.card G))

universe u in
/-- **Universe-monomorphic conditional general Kozma–Lev theorem.**
If `G : Type u` is a finite group and every finite nonabelian simple group `H : Type u` of order
`Nat.card H ≤ Nat.card G` satisfies `Group.SatisfiesSubquadraticMinimalIndex H`, then `G` satisfies
`Group.SatisfiesAsymmetricDecomposition G (4 / Real.sqrt 3)`. -/
theorem satisfiesAsymmetricDecomposition_of_forall_isNonabelianSimple {G : Type u}
    [Group G] [Finite G]
    (hsimple : ∀ (H : Type u) [Group H] [Finite H] [Group.IsNonabelianSimple H],
      Nat.card H ≤ Nat.card G → Group.SatisfiesSubquadraticMinimalIndex H) :
    Group.SatisfiesAsymmetricDecomposition G (4 / Real.sqrt 3) := by
  suffices hind : ∀ (m : ℕ),
      (∀ (H : Type u) [Group H] [Finite H] [Group.IsNonabelianSimple H],
        Nat.card H ≤ m → Group.SatisfiesSubquadraticMinimalIndex H) →
      ∀ (K : Type u) [Group K] [Finite K], Nat.card K = m →
        Group.SatisfiesAsymmetricDecomposition K (4 / Real.sqrt 3) from
    hind (Nat.card G) hsimple G rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm K _ _ hKcard
    by_cases hnt : Nontrivial K
    · by_cases hKsimp : IsSimpleGroup K
      · rcases IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple K with hcyc | hnab
        · have : IsCyclic K := hcyc.isCyclic
          exact satisfiesAsymmetricDecomposition_of_isCyclic K
        · refine satisfiesAsymmetricDecomposition_of_satisfiesSubquadraticMinimalIndex
            (hm K hKcard.le) fun L hLlt _ ↦ ?_
          have hL_pos : 0 < Nat.card L := Nat.card_pos
          have hL_idx_ne : L.index ≠ 1 := fun h1 ↦ hLlt.ne (Subgroup.index_eq_one.mp h1)
          have hL_idx_pos : 0 < L.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
          have hL_idx_ge2 : 2 ≤ L.index := by omega
          have hLmul : Nat.card L * L.index = m := hKcard ▸ Subgroup.card_mul_index L
          have hLlt_m : Nat.card L < m := by nlinarith
          exact ih (Nat.card L) hLlt_m (fun H _ _ _ hH ↦ hm H (hH.trans hLlt_m.le)) L rfl
      · have hexN : ∃ N : Subgroup K, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
          by_contra hall; push Not at hall
          exact hKsimp ⟨fun N hN ↦ (em (N = ⊥)).imp_right (hall N hN)⟩
        obtain ⟨N, hNnorm, hNbot, hNtop⟩ := hexN
        have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNbot
        have hN_gt1 : 1 < Nat.card N := Finite.one_lt_card
        have hQ_pos : 0 < Nat.card (K ⧸ N) := Nat.card_pos
        have hprod : Nat.card (K ⧸ N) * Nat.card N = m :=
          hKcard ▸ (Subgroup.card_eq_card_quotient_mul_card_subgroup N).symm
        have hQ_gt1 : 1 < Nat.card (K ⧸ N) := by
          have : Nontrivial (K ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNtop
          exact Finite.one_lt_card
        have hNlt_m : Nat.card N < m := by nlinarith
        have hQlt_m : Nat.card (K ⧸ N) < m := by nlinarith
        exact satisfiesAsymmetricDecomposition_of_normal_and_quotient N
          (ih (Nat.card N) hNlt_m (fun H _ _ _ hH ↦ hm H (hH.trans hNlt_m.le)) N rfl)
          (ih (Nat.card (K ⧸ N)) hQlt_m (fun H _ _ _ hH ↦ hm H (hH.trans hQlt_m.le)) (K ⧸ N) rfl)
    · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hnt
      exact satisfiesAsymmetricDecomposition_of_subsingleton K

/-- **Unconditional Solvable Kozma–Lev Theorem.**
Every finite solvable group `G` satisfies
`SatisfiesAsymmetricDecomposition G (4 / Real.sqrt 3)` under standard Lean axioms. -/
theorem satisfiesAsymmetricDecomposition_of_isSolvable {G : Type*} [Group G] [Finite G]
    [IsSolvable G] : SatisfiesAsymmetricDecomposition G (4 / Real.sqrt 3) := by
  suffices hind : ∀ (m : ℕ) (K : Type _) [Group K] [Finite K] [IsSolvable K],
      Nat.card K = m → SatisfiesAsymmetricDecomposition K (4 / Real.sqrt 3) from
    hind (Nat.card G) G rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K _ _ _ hKcard
    by_cases hnt : Nontrivial K
    · obtain ⟨N, hNnorm, hp⟩ := IsSolvable.exists_normal_index_prime K
      have hpQ : Fact (Nat.card (K ⧸ N)).Prime := ⟨(Subgroup.index_eq_card N).symm ▸ hp⟩
      have : IsCyclic (K ⧸ N) := isCyclic_of_prime_card rfl
      have hprod : Nat.card N * N.index = m := hKcard ▸ Subgroup.card_mul_index N
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      have hp_ge2 : 2 ≤ N.index := hp.two_le
      have hNlt_m : Nat.card N < m := by nlinarith
      exact satisfiesAsymmetricDecomposition_of_normal_and_quotient N
        (ih (Nat.card N) hNlt_m N rfl) (satisfiesAsymmetricDecomposition_of_isCyclic (K ⧸ N))
    · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hnt
      exact satisfiesAsymmetricDecomposition_of_subsingleton K

/-- For every finite solvable group `G`,
`(decompositionNumber G : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G)`. -/
theorem decompositionNumber_le_of_isSolvable {G : Type*} [Group G] [Finite G] [IsSolvable G] :
    (decompositionNumber G : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) :=
  satisfiesAsymmetricDecomposition_of_isSolvable.decompositionNumber_le

/-- Every finite solvable group `G` admits a finite product basis of cardinality
`≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G)`. -/
theorem exists_isProductBasis_card_le_of_isSolvable {G : Type*} [Group G] [Finite G]
    [IsSolvable G] :
    ∃ S : Finset G, IsProductBasis (S : Set G) ∧
      (S.card : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) :=
  satisfiesAsymmetricDecomposition_of_isSolvable.exists_isProductBasis_card_le

/-- Every finite solvable group `G` admits a finite difference basis of cardinality
`≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G)`. -/
theorem exists_isDifferenceBasis_card_le_of_isSolvable {G : Type*} [Group G] [Finite G]
    [IsSolvable G] :
    ∃ T : Finset G, IsDifferenceBasis (T : Set G) ∧
      (T.card : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) :=
  satisfiesAsymmetricDecomposition_of_isSolvable.exists_isDifferenceBasis_card_le

end CyclicAndSolvable

/-! ### 5. Exact Sharpness on `Multiplicative (ZMod 3)` and Verification on `A_5` -/

section Witnesses

private lemma zmod_three_basis_witness :
    let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    let S : Finset (Multiplicative (ZMod 3)) := {1, g}
    S.card = 2 ∧ IsProductBasis (S : Set (Multiplicative (ZMod 3))) ∧
      IsDifferenceBasis (S : Set (Multiplicative (ZMod 3))) := by
  intro g S
  refine ⟨Finset.card_pair (by decide : (1 : Multiplicative (ZMod 3)) ≠ g),
    isProductBasis_iff_forall.mpr fun x ↦ ?_, isDifferenceBasis_iff_forall.mpr fun x ↦ ?_⟩
  · fin_cases x
    · exact ⟨1, by simp [S], 1, by simp [S], by decide⟩
    · exact ⟨g, by simp [S], 1, by simp [S], by decide⟩
    · exact ⟨g, by simp [S], g, by simp [S], by decide⟩
  · fin_cases x
    · exact ⟨1, by simp [S], 1, by simp [S], by decide⟩
    · exact ⟨g, by simp [S], 1, by simp [S], by decide⟩
    · exact ⟨1, by simp [S], g, by simp [S], by decide⟩

/-- The cyclic group `Multiplicative (ZMod 3)` of order `3` has product basis size `2`. -/
theorem productBasisSize_multiplicative_zmod_three :
    productBasisSize (Multiplicative (ZMod 3)) = 2 := by
  obtain ⟨hcard, hp, _⟩ := zmod_three_basis_witness
  have hle : productBasisSize (Multiplicative (ZMod 3)) ≤ 2 := hcard ▸ productBasisSize_le_card hp
  have hsq := natCard_le_productBasisSize_sq (Multiplicative (ZMod 3))
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hsq
  nlinarith

/-- The cyclic group `Multiplicative (ZMod 3)` of order `3` has difference basis size `2`. -/
theorem differenceBasisSize_multiplicative_zmod_three :
    differenceBasisSize (Multiplicative (ZMod 3)) = 2 := by
  obtain ⟨hcard, _, hd⟩ := zmod_three_basis_witness
  have hle : differenceBasisSize (Multiplicative (ZMod 3)) ≤ 2 :=
    hcard ▸ differenceBasisSize_le_card hd
  have hsq := natCard_le_differenceBasisSize_sq (Multiplicative (ZMod 3))
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hsq
  nlinarith

/-- **Exact sharpness witness**: the cyclic group `Multiplicative (ZMod 3)` has subset
decomposition number `4`. -/
theorem decompositionNumber_multiplicative_zmod_three :
    decompositionNumber (Multiplicative (ZMod 3)) = 4 := by
  obtain ⟨hcard, hp, _⟩ := zmod_three_basis_witness
  have hle : decompositionNumber (Multiplicative (ZMod 3)) ≤ 4 := by
    simpa [hcard] using decompositionNumber_le_add_card
      (A := {1, Multiplicative.ofAdd 1}) (B := {1, Multiplicative.ofAdd 1}) hp
  obtain ⟨A, B, hAB, hc⟩ :=
    exists_isSubsetFactorization_add_card_eq_decompositionNumber (Multiplicative (ZMod 3))
  have hmul := hAB.natCard_le_mul_card
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hmul
  have hge : 4 ≤ A.card + B.card := by
    have hA1 : 1 ≤ A.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hAB.nonempty_left)
    have hB1 : 1 ≤ B.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hAB.nonempty_right)
    by_cases hA : A.card = 1
    · rw [hA, one_mul] at hmul; omega
    · by_cases hB : B.card = 1
      · rw [hB, mul_one] at hmul; omega
      · omega
  omega

/-- The constant `4 / Real.sqrt 3` in Kozma–Lev's inequality is attained with exact equality on
`Multiplicative (ZMod 3)`. -/
theorem decompositionNumber_multiplicative_zmod_three_eq_bound :
    (decompositionNumber (Multiplicative (ZMod 3)) : ℝ) =
      (4 / Real.sqrt 3) * Real.sqrt (Nat.card (Multiplicative (ZMod 3))) := by
  rw [decompositionNumber_multiplicative_zmod_three,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hs_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  push_cast; field_simp [hs_ne]

/-- **Unconditional nonabelian simple witness ($A_5$):**
`alternatingGroup (Fin 5)` satisfies `SatisfiesAsymmetricDecomposition · (4 / Real.sqrt 3)` in
standard Lean axioms, via its index-`5` solvable point stabilizer $A_4$. -/
theorem satisfiesAsymmetricDecomposition_alternatingGroup_fin_five :
    SatisfiesAsymmetricDecomposition (alternatingGroup (Fin 5)) (4 / Real.sqrt 3) := by
  let S := (MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)).subgroupOf
    (alternatingGroup (Fin 5))
  obtain ⟨_, hS_solv, _⟩ := Subgroup.isCoreFreeFactorization_alternatingGroup_fin_five_witness
  have hS_eq : S = MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5) := by
    ext ⟨_, _⟩; rfl
  have := Equiv.Perm.isPretransitive_alternatingGroup_fin_five
  have hS_idx : S.index = 5 := by
    rw [hS_eq, Subgroup.index_eq_card, ← Nat.card_congr
      (MulAction.orbitEquivQuotientStabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)),
      MulAction.orbit_eq_univ (alternatingGroup (Fin 5)) (0 : Fin 5),
      Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hsq : S.index ^ 2 ≤ Nat.card (alternatingGroup (Fin 5)) := by
    rw [hS_idx, Equiv.Perm.natCard_alternatingGroup_fin_five]; decide
  exact satisfiesAsymmetricDecomposition_of_subgroup_index_sq_le S hsq
    satisfiesAsymmetricDecomposition_of_isSolvable

/-- Unconditional subset decomposition bound `decompositionNumber (alternatingGroup (Fin 5)) ≤ 17`
under standard Lean axioms. -/
theorem decompositionNumber_alternatingGroup_fin_five_le :
    decompositionNumber (alternatingGroup (Fin 5)) ≤ 17 := by
  have hle := satisfiesAsymmetricDecomposition_alternatingGroup_fin_five.decompositionNumber_le
  rw [Equiv.Perm.natCard_alternatingGroup_fin_five] at hle
  have hlt18 : (4 / Real.sqrt 3) * Real.sqrt 60 < 18 := by
    have h4 : 0 ≤ 4 * Real.sqrt 60 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (4 * Real.sqrt 60) ^ 2 < (18 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hlt_nat : decompositionNumber (alternatingGroup (Fin 5)) < 18 := by
    exact_mod_cast hle.trans_lt hlt18
  omega

end Witnesses

end Group
