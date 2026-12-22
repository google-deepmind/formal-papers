/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

/-!
# Non-Pure Shellable Simplicial Complexes, Joins, Links, and Interval Partitions

Combinatorial theory of non-pure shellability (in the sense of Björner and Wachs) for
`PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`: non-pure shelling orders whose
facets form an antichain of nonempty finite vertex sets, prefix-attachment characterization of
dimension `card (F j) - 2`, pure specialization (`IsPure d → (IsNonpureShellable ↔ IsShellable d)`),
injective vertex-map transport, cone-vertex insertion and erasure invariance, shellability of
simplicial joins via lexicographic facet orders, Björner–Wachs link inheritance, the disjoint
maximum-cardinality facets obstruction, restriction-map criteria and Boolean interval partitions,
and non-pure shellable versus non-shellable witnesses, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PreAbstractSimplicialComplex.IsNonpureShellingOrder`,
  `PreAbstractSimplicialComplex.IsNonpureShellable`,
  `AbstractSimplicialComplex.IsNonpureShellable`.
- `PreAbstractSimplicialComplex.facetRestriction`: facet-indexed restriction map associated to a
  facet sequence `F : Fin m → Finset ι`.
- `PreAbstractSimplicialComplex.triangleUnionEdge`: non-pure shellable separation witness on
  `Fin 4`.

## Main results

- `PreAbstractSimplicialComplex.IsNonpureShellingOrder.nonempty`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.injective`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.maximal_mem_ofFacets`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.maximal_mem_ofFacets_iff`,
  `PreAbstractSimplicialComplex.isNonpureShellingOrder_iff_prefix_inf`.
- `PreAbstractSimplicialComplex.IsShellingOrder.isNonpureShellingOrder`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.isShellingOrder_of_card`,
  `PreAbstractSimplicialComplex.IsPure.isNonpureShellable_iff_isShellable`,
  `PreAbstractSimplicialComplex.isShellable_iff_isPure_and_isNonpureShellable`,
  `AbstractSimplicialComplex.IsPure.isNonpureShellable_iff_isShellable`,
  `AbstractSimplicialComplex.isShellable_iff_isPure_and_isNonpureShellable`.
- `PreAbstractSimplicialComplex.IsNonpureShellingOrder.image`,
  `PreAbstractSimplicialComplex.isNonpureShellable_map_iff`,
  `PreAbstractSimplicialComplex.isNonpureShellingOrder_insert_iff`,
  `PreAbstractSimplicialComplex.isNonpureShellingOrder_erase_iff`.
- `PreAbstractSimplicialComplex.IsShellable.join`,
  `PreAbstractSimplicialComplex.IsShellable.join_bot`,
  `PreAbstractSimplicialComplex.IsShellable.bot_join`,
  `PreAbstractSimplicialComplex.IsNonpureShellable.join`,
  `PreAbstractSimplicialComplex.IsNonpureShellable.join_bot`,
  `PreAbstractSimplicialComplex.IsNonpureShellable.bot_join`,
  `AbstractSimplicialComplex.IsShellable.join`,
  `AbstractSimplicialComplex.IsNonpureShellable.join`.
- `PreAbstractSimplicialComplex.IsNonpureShellable.link`,
  `PreAbstractSimplicialComplex.not_isNonpureShellable_of_disjoint_max_facets`.
- `PreAbstractSimplicialComplex.isNonpureShellingOrder_of_restriction_criterion`,
  `PreAbstractSimplicialComplex.isNonpureShellingOrder_iff_restriction_criterion`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.existsUnique_mem_Icc`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.pairwiseDisjoint_Icc`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.augFaces_eq_iUnion_Icc`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.existsUnique_mem_maximal_Icc`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.pairwiseDisjoint_maximal_Icc`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.augFaces_eq_biUnion_maximal_Icc`.
- `PreAbstractSimplicialComplex.isNonpureShellable_triangleUnionEdge`,
  `PreAbstractSimplicialComplex.not_isPure_triangleUnionEdge`,
  `PreAbstractSimplicialComplex.not_isNonpureShellable_disjointTwoEdges`.

## References

- A. Björner and M. L. Wachs, *Shellable Nonpure Complexes and Posets. I*, Transactions of the
  American Mathematical Society **348** (1996), no. 4, 1299–1327,
  `doi:10.1090/s0002-9947-96-01534-6`.
- A. Björner and M. L. Wachs, *Shellable nonpure complexes and posets. II*, Transactions of the
  American Mathematical Society **349** (1997), no. 10, 3945–3975,
  `doi:10.1090/s0002-9947-97-01838-2`.
- D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics
  **21**, Springer-Verlag, Berlin, 2007, `doi:10.1007/978-3-540-71962-5`.
- R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics **41**,
  Birkhäuser Boston, 1996, `doi:10.1007/b139094`.
* Stephen Lacina, Grace Stadnyk, *Equivalences and Distinctions in Lexicographic Shellability of
  Posets*, arXiv:2503.22110 (2025) (source licensed under CC BY 4.0).
## Tags

simplicial complex, non-pure shellability, Björner–Wachs, join, link, Boolean interval partition
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### 1. Non-pure shelling orders and non-pure shellability -/

section Definitions

variable {ι : Type*}

/-- A family `F : Fin m → Finset ι` is a non-pure shelling order if each `F j` is nonempty,
no `F j₁` is contained in another `F j₂` (`F j₁ ⊆ F j₂ → j₁ = j₂`), and for all `i < j` there
exist `k < j` and `x ∈ F j` with `F i ∩ F j ⊆ F k ∩ F j = F j \ {x}`. -/
def IsNonpureShellingOrder {m : ℕ} (F : Fin m → Finset ι) : Prop :=
  (∀ j : Fin m, (F j).Nonempty) ∧
  (∀ j₁ j₂ : Fin m, F j₁ ⊆ F j₂ → j₁ = j₂) ∧
  ∀ ⦃i j : Fin m⦄, i < j →
    ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
      ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
      ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x})

/-- Definitional characterization of `IsNonpureShellingOrder F`. -/
theorem isNonpureShellingOrder_def {m : ℕ} (F : Fin m → Finset ι) :
    IsNonpureShellingOrder F ↔
      (∀ j : Fin m, (F j).Nonempty) ∧
      (∀ j₁ j₂ : Fin m, F j₁ ⊆ F j₂ → j₁ = j₂) ∧
      ∀ ⦃i j : Fin m⦄, i < j →
        ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
          ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
          ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}) := by rfl

/-- Explicit-quantifier characterization of `IsNonpureShellingOrder F`. -/
theorem isNonpureShellingOrder_iff {m : ℕ} {F : Fin m → Finset ι} :
    IsNonpureShellingOrder F ↔
      (∀ j : Fin m, (F j).Nonempty) ∧
      (∀ j₁ j₂ : Fin m, F j₁ ⊆ F j₂ → j₁ = j₂) ∧
      ∀ i j : Fin m, i < j →
        ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
          ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
          ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}) := by
  rw [isNonpureShellingOrder_def]

/-- Under `[DecidableEq ι]`, `IsNonpureShellingOrder F` is characterized via `Finset`
intersections and `Finset.erase`. -/
theorem isNonpureShellingOrder_iff_finset [DecidableEq ι] {m : ℕ} {F : Fin m → Finset ι} :
    IsNonpureShellingOrder F ↔
      (∀ j : Fin m, (F j).Nonempty) ∧
      (∀ j₁ j₂ : Fin m, F j₁ ⊆ F j₂ → j₁ = j₂) ∧
      ∀ i j : Fin m, i < j →
        ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
          F i ∩ F j ⊆ F k ∩ F j ∧ F k ∩ F j = (F j).erase x := by
  rw [isNonpureShellingOrder_iff]
  refine and_congr_right' (and_congr_right' (forall₃_congr fun _ _ _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right' (and_congr_right' ?_)))
  rw [← Finset.coe_inter, ← Finset.coe_inter, Finset.coe_subset, ← Finset.coe_erase,
    Finset.coe_inj]

/-- An empty tuple of facets is vacuously a non-pure shelling order. -/
@[simp]
theorem isNonpureShellingOrder_zero (F : Fin 0 → Finset ι) : IsNonpureShellingOrder F :=
  ⟨fun j ↦ Fin.elim0 j, fun j₁ ↦ Fin.elim0 j₁, fun i ↦ Fin.elim0 i⟩

/-- Every facet in a non-pure shelling order is nonempty. -/
theorem IsNonpureShellingOrder.nonempty {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) (j : Fin m) : (F j).Nonempty :=
  hF.1 j

/-- Every non-pure shelling order `F : Fin m → Finset ι` is injective. -/
theorem IsNonpureShellingOrder.injective {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) : Function.Injective F := fun j₁ j₂ h ↦
  hF.2.1 j₁ j₂ h.subset

/-- Every facet `F j` in a non-pure shelling order belongs to `ofFacets F`. -/
theorem IsNonpureShellingOrder.mem_ofFacets {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) (j : Fin m) : F j ∈ ofFacets F :=
  mem_ofFacets_iff.mpr ⟨hF.nonempty j, j, Finset.Subset.rfl⟩

/-- Every indexed set `F j` in a non-pure shelling order is a facet (maximal face) of
`ofFacets F`. -/
theorem IsNonpureShellingOrder.maximal_mem_ofFacets {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) (j : Fin m) : Maximal (· ∈ ofFacets F) (F j) := by
  refine ⟨hF.mem_ofFacets j, fun τ hτ hsub ↦ ?_⟩
  obtain ⟨_, j₂, hj₂⟩ := mem_ofFacets_iff.mp hτ
  obtain rfl := hF.2.1 j j₂ (hsub.trans hj₂)
  exact hj₂

/-- In any non-pure shelling order `F`, the inclusion-maximal faces of `ofFacets F` are precisely
the sets `F j` (`j : Fin m`). -/
theorem IsNonpureShellingOrder.maximal_mem_ofFacets_iff {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {τ : Finset ι} :
    Maximal (· ∈ ofFacets F) τ ↔ ∃ j : Fin m, τ = F j := by
  refine ⟨fun hτ ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ hF.maximal_mem_ofFacets j⟩
  obtain ⟨_, j, hτj⟩ := mem_ofFacets_iff.mp hτ.prop
  exact ⟨j, Finset.Subset.antisymm hτj (hτ.2 (hF.mem_ofFacets j) hτj)⟩

/-- A simplicial precomplex `K` is non-pure shellable if `K = ofFacets F` for some non-pure
shelling order `F : Fin m → Finset ι`. -/
def IsNonpureShellable (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ (m : ℕ) (F : Fin m → Finset ι), IsNonpureShellingOrder F ∧ K = ofFacets F

/-- Definitional characterization of `K.IsNonpureShellable`. -/
theorem isNonpureShellable_def (K : PreAbstractSimplicialComplex ι) :
    K.IsNonpureShellable ↔
      ∃ (m : ℕ) (F : Fin m → Finset ι), IsNonpureShellingOrder F ∧ K = ofFacets F := by rfl

/-- Unfolding equivalence for `K.IsNonpureShellable`. -/
theorem isNonpureShellable_iff {K : PreAbstractSimplicialComplex ι} :
    K.IsNonpureShellable ↔
      ∃ (m : ℕ) (F : Fin m → Finset ι), IsNonpureShellingOrder F ∧ K = ofFacets F := by rfl

/-- The void simplicial precomplex `⊥` is non-pure shellable via the empty facet tuple. -/
@[simp]
theorem isNonpureShellable_bot : (⊥ : PreAbstractSimplicialComplex ι).IsNonpureShellable :=
  ⟨0, Fin.elim0, isNonpureShellingOrder_zero Fin.elim0, (ofFacets_zero Fin.elim0).symm⟩

/-- Every nonempty finite simplex `simplex V` is non-pure shellable. -/
theorem isNonpureShellable_simplex {V : Finset ι} (hV : V.Nonempty) :
    (simplex V).IsNonpureShellable :=
  ⟨1, fun _ ↦ V, ⟨fun _ ↦ hV, fun i j _ ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega),
    fun i j hij ↦ absurd hij (by have := i.isLt; have := j.isLt; omega)⟩,
    (ofFacets_singleton V).symm⟩

/-- Every non-pure shellable precomplex has finitely many faces. -/
theorem IsNonpureShellable.finite_faces {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsNonpureShellable) : K.faces.Finite := by
  obtain ⟨_, F, _, rfl⟩ := isNonpureShellable_iff.mp hK
  exact finite_faces_ofFacets F

end Definitions

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- An abstract simplicial complex `K` is non-pure shellable if its underlying simplicial
precomplex is non-pure shellable. -/
def IsNonpureShellable (K : AbstractSimplicialComplex ι) : Prop :=
  K.toPreAbstractSimplicialComplex.IsNonpureShellable

/-- Definitional bridge from `AbstractSimplicialComplex.IsNonpureShellable` to
`PreAbstractSimplicialComplex.IsNonpureShellable`. -/
theorem isNonpureShellable_def (K : AbstractSimplicialComplex ι) :
    K.IsNonpureShellable ↔ K.toPreAbstractSimplicialComplex.IsNonpureShellable := by rfl

/-- Explicit shelling-order characterization of `K.IsNonpureShellable`. -/
theorem isNonpureShellable_iff {K : AbstractSimplicialComplex ι} :
    K.IsNonpureShellable ↔
      ∃ (m : ℕ) (F : Fin m → Finset ι),
        PreAbstractSimplicialComplex.IsNonpureShellingOrder F ∧
        K.toPreAbstractSimplicialComplex = PreAbstractSimplicialComplex.ofFacets F := by
  rw [isNonpureShellable_def, PreAbstractSimplicialComplex.isNonpureShellable_iff]

/-- The underlying precomplex of `K` is non-pure shellable iff `K` is. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_isNonpureShellable (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.IsNonpureShellable ↔ K.IsNonpureShellable := by rfl

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

/-! ### 2. Prefix attachment characterization and pure equivalence -/

section PrefixAndPure

variable {ι : Type*}

/-- Prefix-attachment characterization of non-pure shelling orders: an antichain family
`F : Fin m → Finset ι` of nonempty sets is a non-pure shelling order iff for every `j` with
`0 < j.1` and `2 ≤ (F j).card`, `ofFacetsPrefix F j ⊓ simplex (F j)` is nonvoid and pure of
dimension `(F j).card - 2`. -/
theorem isNonpureShellingOrder_iff_prefix_inf {m : ℕ} {F : Fin m → Finset ι}
    (hne : ∀ j : Fin m, (F j).Nonempty)
    (hanti : ∀ j₁ j₂ : Fin m, F j₁ ⊆ F j₂ → j₁ = j₂) :
    IsNonpureShellingOrder F ↔ ∀ j : Fin m, 0 < j.val → 2 ≤ (F j).card →
      ofFacetsPrefix F j ⊓ simplex (F j) ≠ ⊥ ∧
      (ofFacetsPrefix F j ⊓ simplex (F j)).IsPure ((F j).card - 2) := by
  classical
  constructor
  · intro hF j hj hcard
    obtain ⟨_, _, hshell⟩ := isNonpureShellingOrder_iff_finset.mp hF
    obtain ⟨k₀, x₀, hk₀j, hx₀j, _, hk₀er⟩ := hshell ⟨0, hj.trans j.isLt⟩ j hj
    have hne_inf : ofFacetsPrefix F j ⊓ simplex (F j) ≠ ⊥ := fun hbot ↦ by
      have hρne : ((F j).erase x₀).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hx₀j]; omega)
      have hρmem : (F j).erase x₀ ∈ ofFacetsPrefix F j ⊓ simplex (F j) :=
        mem_inf.mpr ⟨mem_ofFacetsPrefix_iff.mpr ⟨hρne, k₀, hk₀j, hk₀er ▸ Finset.inter_subset_left⟩,
          mem_simplex.mpr ⟨hρne, Finset.erase_subset x₀ (F j)⟩⟩
      rw [hbot] at hρmem; exact hρmem.elim
    refine ⟨hne_inf, isPure_iff.mpr fun τ hτ ↦ ?_⟩
    obtain ⟨hτpre, hτsim⟩ := mem_inf.mp hτ
    obtain ⟨hτne, i, hij, hτi⟩ := mem_ofFacetsPrefix_iff.mp hτpre
    obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hshell i j hij
    have hτρ : τ ⊆ (F j).erase x := by
      rw [← hker]; exact (Finset.subset_inter hτi (mem_simplex.mp hτsim).2).trans hsub
    refine ⟨(F j).erase x, mem_inf.mpr ⟨mem_ofFacetsPrefix_iff.mpr
      ⟨hτne.mono hτρ, k, hkj, hker ▸ Finset.inter_subset_left⟩,
      mem_simplex.mpr ⟨hτne.mono hτρ, Finset.erase_subset x (F j)⟩⟩, hτρ, ?_⟩
    rw [Finset.card_erase_of_mem hxj]; omega
  · intro hatt
    refine isNonpureShellingOrder_iff_finset.mpr ⟨hne, hanti, fun i j hij ↦ ?_⟩
    by_cases hcard : 2 ≤ (F j).card
    · obtain ⟨hne_inf, hpure⟩ := hatt j (Nat.zero_lt_of_lt hij) hcard
      have hexτ : ∃ τ ∈ ofFacetsPrefix F j ⊓ simplex (F j), F i ∩ F j ⊆ τ := by
        rcases (F i ∩ F j).eq_empty_or_nonempty with hemp | hne_inter
        · have hexL : ∃ τ, τ ∈ ofFacetsPrefix F j ⊓ simplex (F j) := by
            by_contra hall; push Not at hall
            exact hne_inf (SetLike.ext fun τ ↦ ⟨fun h ↦ False.elim (hall τ h), False.elim⟩)
          obtain ⟨τ, hτ⟩ := hexL; exact ⟨τ, hτ, hemp ▸ Finset.empty_subset τ⟩
        · exact ⟨F i ∩ F j, mem_inf.mpr ⟨mem_ofFacetsPrefix_iff.mpr
            ⟨hne_inter, i, hij, Finset.inter_subset_left⟩,
            mem_simplex.mpr ⟨hne_inter, Finset.inter_subset_right⟩⟩, Finset.Subset.rfl⟩
      obtain ⟨τ, hτL, hsubτ⟩ := hexτ
      obtain ⟨ρ, hρL, hτρ, hρcard⟩ := isPure_iff.mp hpure τ hτL
      obtain ⟨hρpre, hρsim⟩ := mem_inf.mp hρL
      obtain ⟨_, k, hkj, hρk⟩ := mem_ofFacetsPrefix_iff.mp hρpre
      have hρj : ρ ⊆ F j := (mem_simplex.mp hρsim).2
      obtain ⟨x, hxj, hxρ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨hρj, fun heq ↦ by rw [heq] at hρcard; omega⟩)
      have hρeq : ρ = (F j).erase x := Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.mpr ⟨hρj, hxρ⟩)
        (by rw [Finset.card_erase_of_mem hxj, hρcard]; omega)
      have hxnotk : x ∉ F k ∩ F j := fun hxk ↦ by
        have hsub_jk : F j ⊆ F k := by
          rw [← Finset.insert_erase hxj, ← hρeq]
          exact Finset.insert_subset (Finset.mem_inter.mp hxk).1 hρk
        exact hkj.ne' (hanti j k hsub_jk)
      have hker : F k ∩ F j = (F j).erase x := Finset.Subset.antisymm
        (Finset.subset_erase.mpr ⟨Finset.inter_subset_right, hxnotk⟩)
        (hρeq ▸ Finset.subset_inter hρk hρj)
      exact ⟨k, x, hkj, hxj, (hsubτ.trans hτρ).trans (by rw [hρeq, hker]), hker⟩
    · have hcard1 : (F j).card = 1 := by
        have hpos : 0 < (F j).card := Finset.card_pos.mpr (hne j)
        omega
      obtain ⟨x, hFx⟩ := Finset.card_eq_one.mp hcard1
      have hxnoti : x ∉ F i := fun hxi ↦
        hij.ne' (hanti j i (by rw [hFx, Finset.singleton_subset_iff]; exact hxi))
      refine ⟨i, x, hij, hFx ▸ Finset.mem_singleton_self x, Finset.Subset.rfl, ?_⟩
      rw [hFx]; simp [hxnoti]

/-- Every pure shelling order `IsShellingOrder d F` is a non-pure shelling order. -/
theorem IsShellingOrder.isNonpureShellingOrder {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) : IsNonpureShellingOrder F := by
  have hFdef := isShellingOrder_def d F |>.mp hF
  refine ⟨fun j ↦ Finset.card_pos.mp (by rw [hFdef.1 j]; omega), fun j₁ j₂ hsub ↦ ?_, hFdef.2⟩
  exact hF.injective (Finset.eq_of_subset_of_card_le hsub (by rw [hFdef.1 j₁, hFdef.1 j₂]))

/-- A non-pure shelling order whose facets all have cardinality `d + 1` is a pure shelling order
of dimension `d`. -/
theorem IsNonpureShellingOrder.isShellingOrder_of_card {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) (hcard : ∀ j : Fin m, (F j).card = d + 1) :
    IsShellingOrder d F :=
  (isShellingOrder_def d F).mpr ⟨hcard, hF.2.2⟩

/-- Every shellable precomplex of dimension `d` is non-pure shellable. -/
theorem IsNonpureShellable.of_isShellable {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) : K.IsNonpureShellable := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hK
  exact isNonpureShellable_iff.mpr ⟨m, F, hF.isNonpureShellingOrder, rfl⟩

/-- Every precomplex that is pure shellable of dimension `d` is non-pure shellable. -/
theorem IsShellable.isNonpureShellable {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) : K.IsNonpureShellable :=
  IsNonpureShellable.of_isShellable hK

/-- A pure `d`-dimensional simplicial precomplex is non-pure shellable iff it is shellable of
dimension `d`. -/
theorem IsPure.isNonpureShellable_iff_isShellable {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hpure : K.IsPure d) : K.IsNonpureShellable ↔ K.IsShellable d := by
  refine ⟨fun hnp ↦ ?_, IsNonpureShellable.of_isShellable⟩
  obtain ⟨m, F, hF, hEq⟩ := isNonpureShellable_iff.mp hnp
  refine isShellable_iff.mpr ⟨m, F, hF.isShellingOrder_of_card fun j ↦ ?_, hEq⟩
  have hmax := hF.maximal_mem_ofFacets j
  rw [← hEq] at hmax
  exact hpure.card_eq_of_maximal hmax

/-- A simplicial precomplex `K` is pure shellable of dimension `d` iff `K` is pure of dimension `d`
and non-pure shellable. -/
theorem isShellable_iff_isPure_and_isNonpureShellable {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} : K.IsShellable d ↔ K.IsPure d ∧ K.IsNonpureShellable :=
  ⟨fun hK ↦ ⟨hK.isPure, hK.isNonpureShellable⟩,
    fun ⟨hpure, hnp⟩ ↦ hpure.isNonpureShellable_iff_isShellable.mp hnp⟩

end PrefixAndPure

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- Every shellable abstract simplicial complex of dimension `d` is non-pure shellable. -/
theorem IsNonpureShellable.of_isShellable {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) : K.IsNonpureShellable :=
  PreAbstractSimplicialComplex.IsNonpureShellable.of_isShellable
    ((isShellable_def K d).mp hK)

/-- Every abstract simplicial complex that is pure shellable of dimension `d` is non-pure
shellable. -/
theorem IsShellable.isNonpureShellable {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) : K.IsNonpureShellable :=
  IsNonpureShellable.of_isShellable hK

/-- A pure `d`-dimensional abstract simplicial complex is non-pure shellable iff it is shellable
of dimension `d`. -/
theorem IsPure.isNonpureShellable_iff_isShellable {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hpure : K.toPreAbstractSimplicialComplex.IsPure d) :
    K.IsNonpureShellable ↔ K.IsShellable d := by
  rw [isNonpureShellable_def, isShellable_def]
  exact hpure.isNonpureShellable_iff_isShellable

/-- An abstract simplicial complex `K` is pure shellable of dimension `d` iff its underlying
precomplex is pure of dimension `d` and `K` is non-pure shellable. -/
theorem isShellable_iff_isPure_and_isNonpureShellable {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.IsShellable d ↔ K.toPreAbstractSimplicialComplex.IsPure d ∧ K.IsNonpureShellable := by
  rw [isShellable_def, isNonpureShellable_def,
    PreAbstractSimplicialComplex.isShellable_iff_isPure_and_isNonpureShellable]

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

/-! ### 3. Relabeling transport and cone-vertex invariance -/

section TransportAndCone

variable {ι κ : Type*}

private theorem ofFacets_image_nonpure [DecidableEq κ] {m : ℕ} (F : Fin m → Finset ι)
    (f : ι → κ) : (ofFacets F).map f = ofFacets (fun j ↦ (F j).image f) := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_map_iff, mem_ofFacets_iff]
  refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ let ⟨hσne, j, hσj⟩ := mem_ofFacets_iff.mp hσ
      ⟨hEq ▸ hσne.image f, j, hEq ▸ Finset.image_subset_image hσj⟩,
    fun ⟨hτne, j, hτj⟩ ↦ ?_⟩
  let σ : Finset ι := (F j).filter fun x ↦ f x ∈ τ
  have himg : σ.image f = τ := by
    ext y; simp only [σ, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hy⟩, heq⟩ ↦ heq ▸ hy, fun hy ↦ by
      obtain ⟨x, hxFj, rfl⟩ := Finset.mem_image.mp (hτj hy); exact ⟨x, ⟨hxFj, hy⟩, rfl⟩⟩
  obtain ⟨y, hy⟩ := hτne; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
  exact ⟨σ, mem_ofFacets_iff.mpr ⟨⟨x, hx⟩, j, Finset.filter_subset _ _⟩, himg⟩

/-- Pushing a non-pure shelling order forward along an injective map `f : ι → κ` yields a
non-pure shelling order. -/
theorem IsNonpureShellingOrder.image [DecidableEq κ] {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {f : ι → κ} (hf : Function.Injective f) :
    IsNonpureShellingOrder (fun j ↦ (F j).image f) := by
  classical
  obtain ⟨hne, hanti, hshell⟩ := isNonpureShellingOrder_iff_finset.mp hF
  refine isNonpureShellingOrder_iff_finset.mpr
    ⟨fun j ↦ (hne j).image f,
     fun j₁ j₂ hsub ↦ hanti j₁ j₂ ((Finset.image_subset_image_iff hf).mp hsub),
     fun i j hij ↦ ?_⟩
  obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hshell i j hij
  exact ⟨k, f x, hkj, Finset.mem_image_of_mem f hxj,
    by rw [← Finset.image_inter _ _ hf, ← Finset.image_inter _ _ hf]
       exact Finset.image_subset_image hsub,
    by rw [← Finset.image_inter _ _ hf, hker, Finset.image_erase hf]⟩

/-- Injective vertex relabeling preserves and reflects non-pure shellability. -/
theorem isNonpureShellable_map_iff [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    {f : ι → κ} (hf : Function.Injective f) :
    (K.map f).IsNonpureShellable ↔ K.IsNonpureShellable := by
  classical
  rw [isNonpureShellable_iff, isNonpureShellable_iff]
  refine ⟨fun ⟨m, G, hG, hEq⟩ ↦ ?_,
    fun ⟨m, F, hF, hEq⟩ ↦ ⟨m, fun j ↦ (F j).image f, hF.image hf, hEq ▸ ofFacets_image_nonpure F f⟩⟩
  obtain ⟨hne, hanti, hshell⟩ := isNonpureShellingOrder_iff_finset.mp hG
  choose F hFK hFimg using fun j : Fin m ↦ mem_map_iff.mp (hEq ▸ mem_ofFacets_iff.mpr
    ⟨hne j, j, Finset.Subset.rfl⟩)
  have hFshell : IsNonpureShellingOrder F := by
    refine isNonpureShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun j₁ j₂ hsub ↦ ?_, fun i j hij ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hne j
      obtain ⟨x, hx, _⟩ := Finset.mem_image.mp (hFimg j ▸ hy)
      exact ⟨x, hx⟩
    · exact hanti j₁ j₂ (by rw [← hFimg j₁, ← hFimg j₂]; exact Finset.image_subset_image hsub)
    · obtain ⟨k, y, hkj, hyj, hsub, hker⟩ := hshell i j hij
      obtain ⟨x, hxFj, rfl⟩ := Finset.mem_image.mp (hFimg j ▸ hyj)
      refine ⟨k, x, hkj, hxFj, ?_, Finset.image_injective hf ?_⟩
      · rw [← Finset.image_subset_image_iff hf, Finset.image_inter _ _ hf,
          Finset.image_inter _ _ hf, hFimg i, hFimg j, hFimg k]; exact hsub
      · rw [Finset.image_inter _ _ hf, Finset.image_erase hf, hFimg k, hFimg j]; exact hker
  have hmap : K.map f = (ofFacets F).map f := by
    rw [hEq, ofFacets_image_nonpure]; simp only [hFimg]
  refine ⟨m, F, hFshell, SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩⟩
  · obtain ⟨σ', hσ', heq⟩ := mem_map_iff.mp (hmap ▸ mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    exact (Finset.image_injective hf heq) ▸ hσ'
  · obtain ⟨σ', hσ', heq⟩ := mem_map_iff.mp (hmap.symm ▸ mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    exact (Finset.image_injective hf heq) ▸ hσ'

/-- Inserting a fresh cone vertex `v` (`∀ j, v ∉ F j`) into every facet of a family of nonempty
sets preserves and reflects non-pure shelling orders. -/
theorem isNonpureShellingOrder_insert_iff [DecidableEq ι] {m : ℕ} (F : Fin m → Finset ι)
    (hne : ∀ j : Fin m, (F j).Nonempty) {v : ι} (hv : ∀ j : Fin m, v ∉ F j) :
    IsNonpureShellingOrder (fun j ↦ insert v (F j)) ↔ IsNonpureShellingOrder F := by
  simp only [isNonpureShellingOrder_iff_finset]
  constructor
  · rintro ⟨_, hanti, hshell⟩
    refine ⟨hne, fun j₁ j₂ hsub ↦ hanti j₁ j₂ (Finset.insert_subset_insert v hsub),
      fun i j hij ↦ ?_⟩
    obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hshell i j hij
    have hne_vx : x ≠ v := fun heq ↦ by
      have hv_mem : v ∈ insert v (F i) ∩ insert v (F j) :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_self v _, Finset.mem_insert_self v _⟩
      have hv_sub := hsub hv_mem
      rw [hker, heq] at hv_sub
      exact Finset.notMem_erase v _ hv_sub
    have hxFj : x ∈ F j := Finset.mem_of_mem_insert_of_ne hxj hne_vx
    refine ⟨k, x, hkj, hxFj, fun y hy ↦ ?_, ?_⟩
    · have hy' : y ∈ insert v (F i) ∩ insert v (F j) :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1,
          Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩
      have hyk := hsub hy'
      have hyne : y ≠ v := fun heq ↦ hv j (heq ▸ (Finset.mem_inter.mp hy).2)
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_of_mem_insert_of_ne (Finset.mem_inter.mp hyk).1 hyne,
          (Finset.mem_inter.mp hy).2⟩
    · ext y
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hyk, hyj⟩
        have hy' : y ∈ insert v (F k) ∩ insert v (F j) :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hyk, Finset.mem_insert_of_mem hyj⟩
        rw [hker] at hy'
        exact ⟨(Finset.mem_erase.mp hy').1, hyj⟩
      · rintro ⟨hyx, hyj⟩
        have hy' : y ∈ (insert v (F j)).erase x :=
          Finset.mem_erase.mpr ⟨hyx, Finset.mem_insert_of_mem hyj⟩
        rw [← hker] at hy'
        have hyne : y ≠ v := fun heq ↦ hv j (heq ▸ hyj)
        exact ⟨Finset.mem_of_mem_insert_of_ne (Finset.mem_inter.mp hy').1 hyne, hyj⟩
  · rintro ⟨_, hanti, hshell⟩
    refine ⟨fun j ↦ Finset.insert_nonempty v (F j), fun j₁ j₂ hsub ↦ hanti j₁ j₂ ?_,
      fun i j hij ↦ ?_⟩
    · intro y hy
      have hyne : y ≠ v := fun heq ↦ hv j₁ (heq ▸ hy)
      exact Finset.mem_of_mem_insert_of_ne (hsub (Finset.mem_insert_of_mem hy)) hyne
    · obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hshell i j hij
      have hne_xv : x ≠ v := fun heq ↦ hv j (heq ▸ hxj)
      refine ⟨k, x, hkj, Finset.mem_insert_of_mem hxj, fun y hy ↦ ?_, ?_⟩
      · rcases eq_or_ne y v with heq | hyne
        · subst heq
          exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self y _, Finset.mem_insert_self y _⟩
        · have hyij : y ∈ F i ∩ F j := Finset.mem_inter.mpr
            ⟨Finset.mem_of_mem_insert_of_ne (Finset.mem_inter.mp hy).1 hyne,
              Finset.mem_of_mem_insert_of_ne (Finset.mem_inter.mp hy).2 hyne⟩
          have hykj := hsub hyij
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hykj).1,
              Finset.mem_insert_of_mem (Finset.mem_inter.mp hykj).2⟩
      · ext y
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hyk | hyk, hyj | hyj⟩
          · exact ⟨hyk ▸ hne_xv.symm, Or.inl hyk⟩
          · exact absurd (hyk ▸ hyj) (hv j)
          · exact absurd (hyj ▸ hyk) (hv k)
          · have hy' : y ∈ F k ∩ F j := Finset.mem_inter.mpr ⟨hyk, hyj⟩
            rw [hker] at hy'
            exact ⟨(Finset.mem_erase.mp hy').1, Or.inr hyj⟩
        · rintro ⟨hyx, hyj | hyj⟩
          · exact ⟨Or.inl hyj, Or.inl hyj⟩
          · have hy' : y ∈ (F j).erase x := Finset.mem_erase.mpr ⟨hyx, hyj⟩
            rw [← hker] at hy'
            exact ⟨Or.inr (Finset.mem_inter.mp hy').1, Or.inr hyj⟩

/-- Erasing a cone vertex `v` contained in every facet (assuming each erased facet stays nonempty)
preserves and reflects non-pure shelling orders. -/
theorem isNonpureShellingOrder_erase_iff [DecidableEq ι] {m : ℕ} (G : Fin m → Finset ι)
    {v : ι} (hv : ∀ j : Fin m, v ∈ G j) (hnonempty : ∀ j : Fin m, ((G j).erase v).Nonempty) :
    IsNonpureShellingOrder (fun j ↦ (G j).erase v) ↔ IsNonpureShellingOrder G := by
  have hnot : ∀ j : Fin m, v ∉ (G j).erase v := fun j ↦ Finset.notMem_erase v (G j)
  have heq : (fun j ↦ insert v ((G j).erase v)) = G := funext fun j ↦ Finset.insert_erase (hv j)
  rw [← isNonpureShellingOrder_insert_iff (fun j ↦ (G j).erase v) hnonempty hnot, heq]

end TransportAndCone

/-! ### 4. Shellability of simplicial joins -/

section JoinShellability

variable {α β : Type*}

private lemma divNat_finProdFinEquiv {m₁ m₂ : ℕ} (i : Fin m₁) (j : Fin m₂) :
    (finProdFinEquiv (i, j)).divNat = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))

private lemma modNat_finProdFinEquiv {m₁ m₂ : ℕ} (i : Fin m₁) (j : Fin m₂) :
    (finProdFinEquiv (i, j)).modNat = j :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))

private lemma divNat_modNat_lt_of_lt {m₁ m₂ : ℕ} {q₁ q₂ : Fin (m₁ * m₂)} (hq : q₁ < q₂) :
    q₁.divNat < q₂.divNat ∨ (q₁.divNat = q₂.divNat ∧ q₁.modNat < q₂.modNat) := by
  have h₁ : q₁.modNat.val + m₂ * q₁.divNat.val = q₁.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply q₁)
  have h₂ : q₂.modNat.val + m₂ * q₂.divNat.val = q₂.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply q₂)
  rcases lt_trichotomy q₁.divNat q₂.divNat with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Fin.lt_def.mpr (by rw [heq] at h₁; omega)⟩
  · exfalso
    have hmul : m₂ * (q₂.divNat.val + 1) ≤ m₂ * q₁.divNat.val := Nat.mul_le_mul_left m₂ hgt
    have hj₂ : q₂.modNat.val < m₂ := q₂.modNat.isLt
    rw [Nat.mul_succ] at hmul
    omega

private theorem join_ofFacets_eq {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (F : Fin m₁ → Finset α) (G : Fin m₂ → Finset β) :
    (ofFacets F).join (ofFacets G) =
      ofFacets (fun q : Fin (m₁ * m₂) ↦ (F q.divNat).disjSum (G q.modNat)) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofFacets_iff, mem_join_iff]
  constructor
  · rintro ⟨hσne, hL, hR⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin m₁, σ.toLeft ⊆ F i :=
      hL.elim (fun h ↦ ⟨⟨0, hm₁⟩, h ▸ Finset.empty_subset _⟩) fun h ↦ (mem_ofFacets_iff.mp h).2
    obtain ⟨j, hj⟩ : ∃ j : Fin m₂, σ.toRight ⊆ G j :=
      hR.elim (fun h ↦ ⟨⟨0, hm₂⟩, h ▸ Finset.empty_subset _⟩) fun h ↦ (mem_ofFacets_iff.mp h).2
    refine ⟨hσne, finProdFinEquiv (i, j), ?_⟩
    rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv]
    conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := σ)]
    rintro (a | b) hz
    · exact Finset.mem_disjSum.mpr (Or.inl ⟨a, hi (by simpa using hz), rfl⟩)
    · exact Finset.mem_disjSum.mpr (Or.inr ⟨b, hj (by simpa using hz), rfl⟩)
  · rintro ⟨hσne, q, hsub⟩
    refine ⟨hσne, ?_, ?_⟩
    · by_cases hl : σ.toLeft = ∅
      · exact Or.inl hl
      · exact Or.inr <| mem_ofFacets_iff.mpr ⟨Finset.ne_empty_iff_nonempty.mp hl, q.divNat,
          by simpa only [Finset.toLeft_disjSum] using Finset.toLeft_subset_toLeft hsub⟩
    · by_cases hr : σ.toRight = ∅
      · exact Or.inl hr
      · exact Or.inr <| mem_ofFacets_iff.mpr ⟨Finset.ne_empty_iff_nonempty.mp hr, q.modNat,
          by simpa only [Finset.toRight_disjSum] using Finset.toRight_subset_toRight hsub⟩

private theorem joinLex_shelling_step [DecidableEq α] [DecidableEq β]
    {m₁ m₂ : ℕ} (hm₂ : 0 < m₂) {F : Fin m₁ → Finset α} {G : Fin m₂ → Finset β}
    (hF : ∀ i₁ i₂ : Fin m₁, i₁ < i₂ → ∃ (k : Fin m₁) (x : α), k < i₂ ∧ x ∈ F i₂ ∧
      F i₁ ∩ F i₂ ⊆ F k ∩ F i₂ ∧ F k ∩ F i₂ = (F i₂).erase x)
    (hG : ∀ j₁ j₂ : Fin m₂, j₁ < j₂ → ∃ (k : Fin m₂) (y : β), k < j₂ ∧ y ∈ G j₂ ∧
      G j₁ ∩ G j₂ ⊆ G k ∩ G j₂ ∧ G k ∩ G j₂ = (G j₂).erase y) :
    let H : Fin (m₁ * m₂) → Finset (α ⊕ β) :=
      fun q ↦ (F q.divNat).disjSum (G q.modNat)
    ∀ q₁ q₂ : Fin (m₁ * m₂), q₁ < q₂ → ∃ (k : Fin (m₁ * m₂)) (z : α ⊕ β),
      k < q₂ ∧ z ∈ H q₂ ∧ H q₁ ∩ H q₂ ⊆ H k ∩ H q₂ ∧ H k ∩ H q₂ = (H q₂).erase z := by
  intro H q₁ q₂ hq
  have hinter (s₁ s₂ : Finset α) (t₁ t₂ : Finset β) :
      (s₁.disjSum t₁) ∩ (s₂.disjSum t₂) = (s₁ ∩ s₂).disjSum (t₁ ∩ t₂) := by ext (a | b) <;> simp
  have hq₂_val : q₂.modNat.val + m₂ * q₂.divNat.val = q₂.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply q₂)
  rcases divNat_modNat_lt_of_lt hq with hlt | ⟨heq, hlt⟩
  · -- Step 1: First coordinate strictly increases; pull back along a shelling step in `F`.
    obtain ⟨k₁, x, hk₁, hx, hsub, hker⟩ := hF q₁.divNat q₂.divNat hlt
    refine ⟨finProdFinEquiv (k₁, q₂.modNat), Sum.inl x, ?_,
      Finset.mem_disjSum.mpr (Or.inl ⟨x, hx, rfl⟩), ?_, ?_⟩
    · exact Fin.lt_def.mpr (by
        change q₂.modNat.val + m₂ * k₁.val < q₂.val
        rw [← hq₂_val]
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hk₁ hm₂) _)
    · dsimp only [H]
      rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv, hinter, hinter, Finset.inter_self]
      rintro (a | b) hz
      · exact Finset.mem_disjSum.mpr (Or.inl ⟨a, hsub (by simpa using hz), rfl⟩)
      · exact Finset.mem_disjSum.mpr
          (Or.inr ⟨b, Finset.inter_subset_right (by simpa using hz), rfl⟩)
    · dsimp only [H]
      rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv, hinter, hker, Finset.inter_self]
      ext (a | b) <;> simp
  · -- Step 2: First coordinates agree and second increases; pull back along a shelling step in `G`.
    obtain ⟨k₂, y, hk₂, hy, hsub, hker⟩ := hG q₁.modNat q₂.modNat hlt
    refine ⟨finProdFinEquiv (q₂.divNat, k₂), Sum.inr y, ?_,
      Finset.mem_disjSum.mpr (Or.inr ⟨y, hy, rfl⟩), ?_, ?_⟩
    · exact Fin.lt_def.mpr (by
        change k₂.val + m₂ * q₂.divNat.val < q₂.val
        rw [← hq₂_val]
        exact Nat.add_lt_add_right hk₂ _)
    · dsimp only [H]
      rw [heq, divNat_finProdFinEquiv, modNat_finProdFinEquiv, hinter, hinter, Finset.inter_self]
      rintro (a | b) hz
      · exact Finset.mem_disjSum.mpr (Or.inl ⟨a, by simpa using hz, rfl⟩)
      · exact Finset.mem_disjSum.mpr (Or.inr ⟨b, hsub (by simpa using hz), rfl⟩)
    · dsimp only [H]
      rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv, hinter, hker, Finset.inter_self]
      ext (a | b) <;> simp

/-- If `K` and `L` are nonvoid simplicial precomplexes that are pure shellable of dimensions `d₁`
and `d₂`, then their join `K.join L` is pure shellable of dimension `d₁ + d₂ + 1`. -/
theorem IsShellable.join {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.IsShellable d₁) (hL : L.IsShellable d₂) (hK_ne : K ≠ ⊥) (hL_ne : L ≠ ⊥) :
    (K.join L).IsShellable (d₁ + d₂ + 1) := by
  classical
  obtain ⟨m₁, F, hF, rfl⟩ := isShellable_iff.mp hK
  obtain ⟨m₂, G, hG, rfl⟩ := isShellable_iff.mp hL
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁; · exact absurd (ofFacets_zero F) hK_ne
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂; · exact absurd (ofFacets_zero G) hL_ne
  obtain ⟨hFcard, hFshell⟩ := isShellingOrder_iff_finset.mp hF
  obtain ⟨hGcard, hGshell⟩ := isShellingOrder_iff_finset.mp hG
  refine isShellable_iff.mpr ⟨m₁ * m₂,
    fun q ↦ (F q.divNat).disjSum (G q.modNat),
    isShellingOrder_iff_finset.mpr ⟨fun q ↦ ?_, joinLex_shelling_step hm₂ hFshell hGshell⟩,
    join_ofFacets_eq hm₁ hm₂ F G⟩
  rw [Finset.card_disjSum, hFcard, hGcard]; omega

/-- If `K` and `L` are nonvoid non-pure shellable precomplexes, then their join `K.join L` is
non-pure shellable. -/
theorem IsNonpureShellable.join {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β}
    (hK : K.IsNonpureShellable) (hL : L.IsNonpureShellable) (hK_ne : K ≠ ⊥) (hL_ne : L ≠ ⊥) :
    (K.join L).IsNonpureShellable := by
  classical
  obtain ⟨m₁, F, hF, rfl⟩ := isNonpureShellable_iff.mp hK
  obtain ⟨m₂, G, hG, rfl⟩ := isNonpureShellable_iff.mp hL
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁; · exact absurd (ofFacets_zero F) hK_ne
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂; · exact absurd (ofFacets_zero G) hL_ne
  obtain ⟨hFne, hFanti, hFshell⟩ := isNonpureShellingOrder_iff_finset.mp hF
  obtain ⟨_, hGanti, hGshell⟩ := isNonpureShellingOrder_iff_finset.mp hG
  refine isNonpureShellable_iff.mpr ⟨m₁ * m₂,
    fun q ↦ (F q.divNat).disjSum (G q.modNat),
    isNonpureShellingOrder_iff_finset.mpr ⟨fun q ↦ ?_, fun q₁ q₂ hsub ↦ ?_,
      joinLex_shelling_step hm₂ hFshell hGshell⟩,
    join_ofFacets_eq hm₁ hm₂ F G⟩
  · obtain ⟨a, ha⟩ := hFne q.divNat
    exact ⟨Sum.inl a, Finset.mem_disjSum.mpr (Or.inl ⟨a, ha, rfl⟩)⟩
  · have h₁ := hFanti _ _
      (by simpa only [Finset.toLeft_disjSum] using Finset.toLeft_subset_toLeft hsub)
    have h₂ := hGanti _ _
      (by simpa only [Finset.toRight_disjSum] using Finset.toRight_subset_toRight hsub)
    rw [← finProdFinEquiv.apply_symm_apply q₁, ← finProdFinEquiv.apply_symm_apply q₂,
      finProdFinEquiv_symm_apply, finProdFinEquiv_symm_apply, h₁, h₂]

private theorem join_bot_eq_map_inl [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) :
    K.join (⊥ : PreAbstractSimplicialComplex β) = K.map Sum.inl := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_map_iff]
  refine ⟨fun hσ ↦ ?_, ?_⟩
  · obtain ⟨hσne, hL, hR⟩ := mem_join_iff.mp hσ
    have hR0 : σ.toRight = ∅ := hR.resolve_right False.elim
    have hLne : σ.toLeft ≠ ∅ := fun hL0 ↦ hσne.ne_empty <| by
      rw [← Finset.toLeft_disjSum_toRight (u := σ), hL0, hR0, Finset.empty_disjSum]; rfl
    refine ⟨σ.toLeft, hL.resolve_left hLne, ?_⟩
    conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := σ), hR0, Finset.disjSum_empty]
    rw [Finset.map_eq_image]; rfl
  · rintro ⟨s, hs, rfl⟩
    have hmap : s.image (Sum.inl : α → α ⊕ β) = s.map Function.Embedding.inl := by
      rw [Finset.map_eq_image]; rfl
    rw [hmap]; exact map_inl_mem_join hs

private theorem bot_join_eq_map_inr [DecidableEq α] [DecidableEq β]
    (L : PreAbstractSimplicialComplex β) :
    (⊥ : PreAbstractSimplicialComplex α).join L = L.map Sum.inr := by
  rw [← map_join_swap, join_bot_eq_map_inl, map_map]
  exact congrArg L.map (funext fun _ ↦ rfl)

/-- Joining a `d₁`-shellable precomplex `K` on the right with `⊥` preserves `d₁`-shellability. -/
theorem IsShellable.join_bot {K : PreAbstractSimplicialComplex α} {d₁ : ℕ}
    (hK : K.IsShellable d₁) :
    (K.join (⊥ : PreAbstractSimplicialComplex β)).IsShellable d₁ := by
  classical
  rwa [join_bot_eq_map_inl, isShellable_iff_isPure_and_isNonpureShellable,
    isPure_map_iff Sum.inl Sum.inl_injective, isNonpureShellable_map_iff Sum.inl_injective,
    ← isShellable_iff_isPure_and_isNonpureShellable]

/-- Joining `⊥` on the left with a `d₂`-shellable precomplex `L` preserves `d₂`-shellability. -/
theorem IsShellable.bot_join {L : PreAbstractSimplicialComplex β} {d₂ : ℕ}
    (hL : L.IsShellable d₂) :
    ((⊥ : PreAbstractSimplicialComplex α).join L).IsShellable d₂ := by
  classical
  rwa [bot_join_eq_map_inr, isShellable_iff_isPure_and_isNonpureShellable,
    isPure_map_iff Sum.inr Sum.inr_injective, isNonpureShellable_map_iff Sum.inr_injective,
    ← isShellable_iff_isPure_and_isNonpureShellable]

/-- Joining a non-pure shellable precomplex `K` on the right with `⊥` preserves non-pure
shellability. -/
theorem IsNonpureShellable.join_bot {K : PreAbstractSimplicialComplex α}
    (hK : K.IsNonpureShellable) :
    (K.join (⊥ : PreAbstractSimplicialComplex β)).IsNonpureShellable := by
  classical rwa [join_bot_eq_map_inl, isNonpureShellable_map_iff Sum.inl_injective]

/-- Joining `⊥` on the left with a non-pure shellable precomplex `L` preserves non-pure
shellability. -/
theorem IsNonpureShellable.bot_join {L : PreAbstractSimplicialComplex β}
    (hL : L.IsNonpureShellable) :
    ((⊥ : PreAbstractSimplicialComplex α).join L).IsNonpureShellable := by
  classical rwa [bot_join_eq_map_inr, isNonpureShellable_map_iff Sum.inr_injective]

end JoinShellability

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {α β : Type*}

private theorem toPre_ne_bot {γ : Type*} [Nonempty γ] (K : AbstractSimplicialComplex γ) :
    K.toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot ↦ by
  obtain ⟨c⟩ := ‹Nonempty γ›
  have hmem : ({c} : Finset γ) ∈ K.toPreAbstractSimplicialComplex := K.singleton_mem c
  rw [hbot] at hmem; exact hmem.elim

/-- On nonempty vertex types, the join of abstract simplicial complexes that are pure shellable of
dimensions `d₁` and `d₂` is pure shellable of dimension `d₁ + d₂ + 1`. -/
theorem IsShellable.join [Nonempty α] [Nonempty β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.IsShellable d₁) (hL : L.IsShellable d₂) :
    (K.join L).IsShellable (d₁ + d₂ + 1) := by
  rw [isShellable_def, join_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.IsShellable.join (isShellable_def K d₁ |>.mp hK)
    (isShellable_def L d₂ |>.mp hL) (toPre_ne_bot K) (toPre_ne_bot L)

/-- The join of any two non-pure shellable abstract simplicial complexes is non-pure shellable. -/
theorem IsNonpureShellable.join
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (hK : K.IsNonpureShellable) (hL : L.IsNonpureShellable) :
    (K.join L).IsNonpureShellable := by
  rw [isNonpureShellable_def, join_toPreAbstractSimplicialComplex]
  by_cases hα : Nonempty α
  · by_cases hβ : Nonempty β
    · exact PreAbstractSimplicialComplex.IsNonpureShellable.join
        (isNonpureShellable_def K |>.mp hK) (isNonpureShellable_def L |>.mp hL)
        (toPre_ne_bot K) (toPre_ne_bot L)
    · have hLbot : L.toPreAbstractSimplicialComplex = ⊥ :=
        eq_bot_iff.mpr fun σ hσ ↦ hβ ⟨(L.isRelLowerSet_faces hσ).1.choose⟩
      rw [hLbot]; exact (isNonpureShellable_def K |>.mp hK).join_bot
  · have hKbot : K.toPreAbstractSimplicialComplex = ⊥ :=
      eq_bot_iff.mpr fun σ hσ ↦ hα ⟨(K.isRelLowerSet_faces hσ).1.choose⟩
    rw [hKbot]; exact (isNonpureShellable_def L |>.mp hL).bot_join

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

/-! ### 5. Björner–Wachs link inheritance and disjoint top-facet obstruction -/

section LinkAndObstruction

variable {ι : Type*}

/-- **Björner–Wachs link inheritance (1996)**: every link `K.link σ` of a non-pure shellable
simplicial precomplex `K` is non-pure shellable. -/
theorem IsNonpureShellable.link [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsNonpureShellable) (σ : Finset ι) : (K.link σ).IsNonpureShellable := by
  obtain ⟨m, F, hF, rfl⟩ := isNonpureShellable_iff.mp hK
  obtain ⟨_, hFanti, hFshell⟩ := isNonpureShellingOrder_iff_finset.mp hF
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ σ ⊂ F j
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let G : Fin S.card → Finset ι := fun r ↦ F (e r).val \ σ
  have hsubF (r : Fin S.card) : σ ⊂ F (e r).val := (Finset.mem_filter.mp (e r).property).2
  -- Step 1: Verify the induced facet ordering `G r = F (e r) \ σ` is a non-pure shelling order.
  have hGshell : IsNonpureShellingOrder G := by
    refine isNonpureShellingOrder_iff_finset.mpr ⟨fun r ↦ ?_, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨x, hxF, hxσ⟩ := Finset.exists_of_ssubset (hsubF r)
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hxF, hxσ⟩⟩
    · have hFab : F (e a).val ⊆ F (e b).val := by
        rw [← Finset.sdiff_union_of_subset (hsubF a).subset,
          ← Finset.sdiff_union_of_subset (hsubF b).subset]
        exact Finset.union_subset_union hab Finset.Subset.rfl
      exact e.injective (Subtype.ext (hFanti _ _ hFab))
    · obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hFshell (e a).val (e b).val (e.strictMono hab)
      have hσ_inter : σ ⊆ F (e a).val ∩ F (e b).val :=
        Finset.subset_inter (hsubF a).subset (hsubF b).subset
      have hσ_er : σ ⊆ (F (e b).val).erase x := hker ▸ hσ_inter.trans hsub
      have hxσ : x ∉ σ := fun hx ↦ Finset.notMem_erase x (F (e b).val) (hσ_er hx)
      have hσk : σ ⊂ F k := Finset.ssubset_iff_subset_ne.mpr
        ⟨(hσ_inter.trans hsub).trans Finset.inter_subset_left,
          fun heq ↦ hkj.ne (hFanti _ _ (heq ▸ (hsubF b).subset))⟩
      let c : Fin S.card := e.symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hσk⟩⟩
      have hFc_val : (e c).val = k := congrArg Subtype.val (e.apply_symm_apply _)
      have hcb : c < b := e.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr (hFc_val ▸ hkj))
      refine ⟨c, x, hcb, Finset.mem_sdiff.mpr ⟨hxj, hxσ⟩, ?_, ?_⟩
      · intro y hy; dsimp only [G] at hy ⊢; rw [congrArg F hFc_val]
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hy ⊢
        exact ⟨⟨(Finset.mem_inter.mp (hsub (Finset.mem_inter.mpr ⟨hy.1.1, hy.2.1⟩))).1,
          hy.1.2⟩, hy.2⟩
      · dsimp only [G]; rw [congrArg F hFc_val]; ext y
        have hmem_er := congrArg (y ∈ ·) hker
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase] at hmem_er ⊢; tauto
  -- Step 2: Identify the link `K.link σ` with `ofFacets G`.
  refine isNonpureShellable_iff.mpr ⟨S.card, G, hGshell, SetLike.ext fun τ ↦ ?_⟩
  rw [mem_ofFacets_iff, mem_link_nonempty]
  refine ⟨?_, fun ⟨hτne, r, hτr⟩ ↦ ⟨hτne, Finset.sdiff_disjoint.mono_left hτr,
    mem_ofFacets_iff.mpr ⟨hτne.mono Finset.subset_union_left, (e r).val,
      Finset.union_subset (hτr.trans Finset.sdiff_subset) (hsubF r).subset⟩⟩⟩
  rintro ⟨hτne, hdis, hmem⟩
  obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hmem
  have ⟨y, hy⟩ := hτne
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right.trans hj,
      fun heq ↦ Finset.disjoint_left.mp hdis hy (heq ▸ hj (Finset.mem_union_left σ hy))⟩⟩
  refine ⟨hτne, e.symm ⟨j, hjS⟩, ?_⟩
  dsimp only [G]
  rw [show (e (e.symm ⟨j, hjS⟩)).val = j from congrArg Subtype.val (e.apply_symm_apply _)]
  exact Finset.subset_sdiff.mpr ⟨Finset.subset_union_left.trans hj, hdis⟩

private theorem disjoint_max_facets_lt_false {m c : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {i j : Fin m} (hij : i < j) (hc : 2 ≤ c)
    (hBc : (F j).card = c) (hdisj : Disjoint (F i) (F j))
    (hother : ∀ C : Finset ι, Maximal (· ∈ ofFacets F) C → C ≠ F i → C ≠ F j → C.card < c) :
    False := by
  classical
  obtain ⟨_, hanti, hshell⟩ := isNonpureShellingOrder_iff_finset.mp hF
  obtain ⟨k, x, hkj, hx, _, hker⟩ := hshell i j hij
  have hcard_inter : (F k ∩ F j).card = c - 1 := by rw [hker, Finset.card_erase_of_mem hx, hBc]
  have hFk_ne_i : F k ≠ F i := fun heq ↦ by
    rw [heq, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hcard_inter; omega
  have hFk_lt : (F k).card < c := hother (F k) (hF.maximal_mem_ofFacets_iff.mpr ⟨k, rfl⟩)
    hFk_ne_i (fun heq ↦ hkj.ne (hF.injective heq))
  have hFk_eq : F k ∩ F j = F k :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  exact hkj.ne (hanti k j (hFk_eq ▸ Finset.inter_subset_right))

/-- **Disjoint maximum-cardinality facets obstruction**: if `K` has two disjoint inclusion-maximal
faces `A` and `B` of cardinality `c ≥ 2` and every other inclusion-maximal face of `K` has
cardinality strictly less than `c`, then `K` is not non-pure shellable. -/
theorem not_isNonpureShellable_of_disjoint_max_facets {K : PreAbstractSimplicialComplex ι}
    {A B : Finset ι} {c : ℕ} (hA : Maximal (· ∈ K) A) (hB : Maximal (· ∈ K) B) (hc : 2 ≤ c)
    (hAc : A.card = c) (hBc : B.card = c) (hdisj : Disjoint A B)
    (hother : ∀ C : Finset ι, Maximal (· ∈ K) C → C ≠ A → C ≠ B → C.card < c) :
    ¬ K.IsNonpureShellable := by
  rintro ⟨m, F, hF, rfl⟩
  obtain ⟨i, rfl⟩ := hF.maximal_mem_ofFacets_iff.mp hA
  obtain ⟨j, rfl⟩ := hF.maximal_mem_ofFacets_iff.mp hB
  have hij_ne : i ≠ j := fun heq ↦ by
    obtain ⟨x, hx⟩ := hF.nonempty j
    exact Finset.disjoint_left.mp (heq ▸ hdisj) hx hx
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  · exact disjoint_max_facets_lt_false hF hij hc hBc hdisj hother
  · exact disjoint_max_facets_lt_false hF hji hc hAc hdisj.symm
      (fun C hC hCB hCA ↦ hother C hC hCA hCB)

end LinkAndObstruction

/-! ### 6. Restriction-map criterion and Boolean interval partitions -/

section RestrictionAndIntervalPartition

variable {ι : Type*}

/-- Facet-indexed restriction map associated to `F : Fin m → Finset ι`, assigning
`restrictionSet F j` when `F j = G` and `∅` outside `Set.range F`. -/
noncomputable def facetRestriction {m : ℕ} (F : Fin m → Finset ι) (G : Finset ι) : Finset ι :=
  @dite _ (∃ j : Fin m, F j = G) (Classical.propDecidable _)
    (fun h ↦ restrictionSet F (Classical.choose h)) (fun _ ↦ ∅)

/-- Definitional formula for `facetRestriction`. -/
theorem facetRestriction_def {m : ℕ} (F : Fin m → Finset ι) (G : Finset ι) :
    facetRestriction F G = @dite _ (∃ j : Fin m, F j = G) (Classical.propDecidable _)
      (fun h ↦ restrictionSet F (Classical.choose h)) (fun _ ↦ ∅) := by rfl

/-- Along any injective sequence `F`, `facetRestriction F (F j) = restrictionSet F j`. -/
@[simp]
theorem facetRestriction_apply_of_injective {m : ℕ} {F : Fin m → Finset ι}
    (hinj : Function.Injective F) (j : Fin m) :
    facetRestriction F (F j) = restrictionSet F j := by
  rw [facetRestriction_def]; split_ifs with hex
  · exact congrArg (restrictionSet F) (hinj (Classical.choose_spec hex))
  · exact absurd ⟨j, rfl⟩ hex

/-- Restriction-map criterion for non-pure shelling orders: if `F : Fin m → Finset ι` is an
antichain of nonempty sets and `R` matches `restrictionSet F` while satisfying `¬ R j ⊆ F i` for
all `i < j`, then `IsNonpureShellingOrder F` and `restrictionSet F j = R j` for all `j`. -/
theorem isNonpureShellingOrder_of_restriction_criterion {m : ℕ} {F R : Fin m → Finset ι}
    (hne : ∀ j : Fin m, (F j).Nonempty) (hanti : ∀ i j : Fin m, F i ⊆ F j → i = j)
    (hR : ∀ (j : Fin m) (x : ι),
      x ∈ R j ↔ x ∈ F j ∧ ∃ i < j, (F j : Set ι) \ {x} ⊆ (F i : Set ι))
    (hnot : ∀ ⦃i j : Fin m⦄, i < j → ¬ R j ⊆ F i) :
    IsNonpureShellingOrder F ∧ ∀ j : Fin m, restrictionSet F j = R j := by
  refine ⟨(isNonpureShellingOrder_def F).mpr ⟨hne, hanti, fun i j hij ↦ ?_⟩,
    fun j ↦ Finset.ext fun x ↦ by rw [mem_restrictionSet_iff, hR j x]⟩
  obtain ⟨x, hxR, hx_not_i⟩ := Finset.not_subset.mp (hnot hij)
  obtain ⟨hxj, k, hkj, hdiff_k⟩ := (hR j x).mp hxR
  have hx_not_k : x ∉ F k := fun hxk ↦ hkj.ne' (hanti j k fun y hyj ↦ by
    by_cases hyx : y = x
    · exact hyx ▸ hxk
    · exact hdiff_k ⟨hyj, hyx⟩)
  have hker : (F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x} :=
    Set.Subset.antisymm (fun y ⟨hyk, hyj⟩ ↦ ⟨hyj, fun hyx ↦ hx_not_k (hyx ▸ hyk)⟩)
      (fun y hy ↦ ⟨hdiff_k hy, hy.1⟩)
  exact ⟨k, x, hkj, hxj, hker.symm ▸ fun y ⟨hyi, hyj⟩ ↦ ⟨hyj, fun hyx ↦ hx_not_i (hyx ▸ hyi)⟩,
    hker⟩

private theorem exists_lt_subset_iff_aux {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {j : Fin m} {σ : Finset ι} (hσ : σ ⊆ F j) :
    (∃ i < j, σ ⊆ F i) ↔ ¬ restrictionSet F j ⊆ σ := by
  constructor
  · rintro ⟨i, hij, hσi⟩ hsub
    obtain ⟨k, x, hkj, hxj, hinter, hker⟩ := ((isNonpureShellingOrder_def F).mp hF).2.2 hij
    have hxR : x ∈ restrictionSet F j :=
      mem_restrictionSet_iff.mpr ⟨hxj, k, hkj, hker ▸ Set.inter_subset_left⟩
    exact (hker ▸ hinter ⟨hσi (hsub hxR), hσ (hsub hxR)⟩).2 rfl
  · intro hnot
    obtain ⟨x, hxR, hxσ⟩ := Finset.not_subset.mp hnot
    obtain ⟨_, k, hkj, hdiff⟩ := mem_restrictionSet_iff.mp hxR
    exact ⟨k, hkj, fun y hyσ ↦ hdiff ⟨hσ hyσ, fun hyx ↦ hxσ (hyx ▸ hyσ)⟩⟩

/-- In a non-pure shelling order `F`, no restriction set `restrictionSet F j` is contained in an
earlier facet `F i` (`i < j`). -/
theorem IsNonpureShellingOrder.not_restrictionSet_subset_of_lt {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {i j : Fin m} (hij : i < j) :
    ¬ restrictionSet F j ⊆ F i :=
  fun hsub ↦ (exists_lt_subset_iff_aux hF (restrictionSet_subset F j)).mp ⟨i, hij, hsub⟩
    Finset.Subset.rfl

/-- Exact restriction-set criterion: an antichain `F : Fin m → Finset ι` of nonempty sets is a
non-pure shelling order iff `¬ restrictionSet F j ⊆ F i` for all `i < j`. -/
theorem isNonpureShellingOrder_iff_restriction_criterion {m : ℕ} {F : Fin m → Finset ι}
    (hne : ∀ j : Fin m, (F j).Nonempty) (hanti : ∀ i j : Fin m, F i ⊆ F j → i = j) :
    IsNonpureShellingOrder F ↔ ∀ ⦃i j : Fin m⦄, i < j → ¬ restrictionSet F j ⊆ F i :=
  ⟨fun hF _ _ hij ↦ hF.not_restrictionSet_subset_of_lt hij,
    fun hnot ↦
      (isNonpureShellingOrder_of_restriction_criterion hne hanti
        (fun _ _ ↦ mem_restrictionSet_iff) hnot).1⟩

/-- Unique Boolean interval membership: for a non-pure shelling order `F`, every augmented face
`σ` (`(0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F`) belongs to a unique interval `[restrictionSet F j, F j]`.
-/
theorem IsNonpureShellingOrder.existsUnique_mem_Icc {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {σ : Finset ι}
    (hσ : (0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F) :
    ∃! j : Fin m, restrictionSet F j ⊆ σ ∧ σ ⊆ F j := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ σ ⊆ F j
  have hSne : S.Nonempty := by
    rcases hσ with ⟨hm, rfl⟩ | hσF
    · exact ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _⟩⟩
    · obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hσF
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ : Fin m := S.min' hSne
  have hj₀S : σ ⊆ F j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hno_lt : ¬ ∃ i < j₀, σ ⊆ F i := fun ⟨i, hij₀, hσi⟩ ↦
    hij₀.not_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hσi⟩))
  refine ⟨j₀, ⟨not_not.mp ((exists_lt_subset_iff_aux hF hj₀S).not.mp hno_lt), hj₀S⟩,
    fun j ⟨hRj, hσj⟩ ↦ ?_⟩
  have hj₀_le : j₀ ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hσj⟩)
  by_contra hjne
  exact (exists_lt_subset_iff_aux hF hσj).mp ⟨j₀, lt_of_le_of_ne hj₀_le (Ne.symm hjne), hj₀S⟩ hRj

/-- The Boolean intervals `Set.Icc (restrictionSet F j) (F j)` of a non-pure shelling order `F`
are pairwise disjoint across `j : Fin m`. -/
theorem IsNonpureShellingOrder.pairwiseDisjoint_Icc {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) :
    Pairwise (Function.onFun Disjoint fun j : Fin m ↦ Set.Icc (restrictionSet F j) (F j)) := by
  intro j₁ _ hne
  refine Set.disjoint_left.mpr fun σ h₁ h₂ ↦ hne ?_
  have hσ : (0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F := by
    rcases σ.eq_empty_or_nonempty with rfl | hσne
    · exact Or.inl ⟨Nat.zero_lt_of_lt j₁.isLt, rfl⟩
    · exact Or.inr (mem_ofFacets_iff.mpr ⟨hσne, j₁, h₁.2⟩)
  exact (hF.existsUnique_mem_Icc hσ).unique h₁ h₂

/-- Boolean-interval decomposition of a non-pure shellable complex: the augmented face set
`{σ | (0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F}` equals the union of `Set.Icc (restrictionSet F j) (F j)`
over `j : Fin m`. -/
theorem IsNonpureShellingOrder.augFaces_eq_iUnion_Icc {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) :
    {σ : Finset ι | (0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F} =
      ⋃ j : Fin m, Set.Icc (restrictionSet F j) (F j) := by
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Icc]
  refine ⟨fun hσ ↦ let ⟨j, hj, _⟩ := hF.existsUnique_mem_Icc hσ; ⟨j, hj⟩,
    fun ⟨j, _, hσj⟩ ↦ ?_⟩
  rcases σ.eq_empty_or_nonempty with rfl | hσne
  · exact Or.inl ⟨Nat.zero_lt_of_lt j.isLt, rfl⟩
  · exact Or.inr (mem_ofFacets_iff.mpr ⟨hσne, j, hσj⟩)

/-- For every maximal face `G` of `ofFacets F`, `facetRestriction F G ⊆ G`. -/
theorem IsNonpureShellingOrder.facetRestriction_subset {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {G : Finset ι} (hG : Maximal (· ∈ ofFacets F) G) :
    facetRestriction F G ⊆ G := by
  obtain ⟨j, rfl⟩ := hF.maximal_mem_ofFacets_iff.mp hG
  rw [facetRestriction_apply_of_injective hF.injective j]
  exact restrictionSet_subset F j

/-- Facet-indexed unique Boolean interval membership: for a non-pure shelling order `F`, every
augmented face `σ` belongs to `[facetRestriction F G, G]` for a unique facet `G` of `ofFacets F`.
-/
theorem IsNonpureShellingOrder.existsUnique_mem_maximal_Icc {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {σ : Finset ι}
    (hσ : (0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F) :
    ∃! G : Finset ι, Maximal (· ∈ ofFacets F) G ∧ facetRestriction F G ⊆ σ ∧ σ ⊆ G := by
  obtain ⟨j₀, hj₀, huniq⟩ := hF.existsUnique_mem_Icc hσ
  refine ⟨F j₀, ⟨hF.maximal_mem_ofFacets j₀, ?_⟩, fun G ⟨hGmax, hRG, hσG⟩ ↦ ?_⟩
  · rw [facetRestriction_apply_of_injective hF.injective j₀]; exact hj₀
  · obtain ⟨j, rfl⟩ := hF.maximal_mem_ofFacets_iff.mp hGmax
    rw [facetRestriction_apply_of_injective hF.injective j] at hRG
    exact congrArg F (huniq j ⟨hRG, hσG⟩)

/-- Facet-indexed pairwise disjointness of `Set.Icc (facetRestriction F G) G` over the maximal
faces `G` of `ofFacets F`. -/
theorem IsNonpureShellingOrder.pairwiseDisjoint_maximal_Icc {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) :
    Set.PairwiseDisjoint {G : Finset ι | Maximal (· ∈ ofFacets F) G}
      (fun G ↦ Set.Icc (facetRestriction F G) G) := by
  intro G₁ hG₁ G₂ hG₂ hne
  refine Set.disjoint_left.mpr fun σ h₁ h₂ ↦ hne ?_
  obtain ⟨j₁, rfl⟩ := hF.maximal_mem_ofFacets_iff.mp hG₁
  have hσ : (0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F := by
    rcases σ.eq_empty_or_nonempty with rfl | hσne
    · exact Or.inl ⟨Nat.zero_lt_of_lt j₁.isLt, rfl⟩
    · exact Or.inr (mem_ofFacets_iff.mpr ⟨hσne, j₁, h₁.2⟩)
  exact (hF.existsUnique_mem_maximal_Icc hσ).unique ⟨hG₁, h₁.1, h₁.2⟩ ⟨hG₂, h₂.1, h₂.2⟩

/-- Facet-indexed Boolean-interval decomposition: the augmented face set
`{σ | (0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F}` is the union of `Set.Icc (facetRestriction F G) G` over
all maximal faces `G` of `ofFacets F`. -/
theorem IsNonpureShellingOrder.augFaces_eq_biUnion_maximal_Icc {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) :
    {σ : Finset ι | (0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F} =
      ⋃ G ∈ {G : Finset ι | Maximal (· ∈ ofFacets F) G}, Set.Icc (facetRestriction F G) G := by
  rw [hF.augFaces_eq_iUnion_Icc]
  ext σ
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun ⟨j, hRj, hσj⟩ ↦ ⟨F j, hF.maximal_mem_ofFacets j,
      by rw [facetRestriction_apply_of_injective hF.injective j]; exact hRj, hσj⟩, ?_⟩
  rintro ⟨G, hG, hRG, hσG⟩
  obtain ⟨j, rfl⟩ := hF.maximal_mem_ofFacets_iff.mp hG
  rw [facetRestriction_apply_of_injective hF.injective j] at hRG
  exact ⟨j, hRG, hσG⟩

end RestrictionAndIntervalPartition

/-! ### 7. Non-pure shellable and non-shellable witnesses -/

section Witnesses

variable {ι : Type*}

/-- Non-pure witness on `Fin 4`: a triangle `{0, 1, 2}` glued at vertex `2` to an edge `{2, 3}`,
which is non-pure shellable yet not pure of any dimension. -/
def triangleUnionEdge : PreAbstractSimplicialComplex (Fin 4) :=
  simplex ({0, 1, 2} : Finset (Fin 4)) ⊔ simplex {2, 3}

/-- Definitional formula for `triangleUnionEdge`. -/
theorem triangleUnionEdge_def :
    triangleUnionEdge = simplex ({0, 1, 2} : Finset (Fin 4)) ⊔ simplex {2, 3} := by rfl

/-- Membership characterization for `triangleUnionEdge`. -/
@[simp, grind =]
theorem mem_triangleUnionEdge {σ : Finset (Fin 4)} :
    σ ∈ triangleUnionEdge ↔ σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {2, 3}) := by
  rw [triangleUnionEdge_def, mem_sup, mem_simplex, mem_simplex, and_or_left]

/-- `triangleUnionEdge` is non-pure shellable via `F = ![{0, 1, 2}, {2, 3}]`. -/
theorem isNonpureShellable_triangleUnionEdge : triangleUnionEdge.IsNonpureShellable := by
  let F : Fin 2 → Finset (Fin 4) := ![{0, 1, 2}, {2, 3}]
  refine ⟨2, F, isNonpureShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun j₁ j₂ hsub ↦ ?_,
    fun i j hij ↦ ?_⟩, SetLike.ext fun σ ↦ ?_⟩
  · fin_cases j <;> decide
  · fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd hsub (by decide)
    · exact absurd hsub (by decide)
    · rfl
  · obtain rfl : i = 0 := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    obtain rfl : j = 1 := Fin.ext (by have := j.isLt; omega)
    exact ⟨0, 3, by decide, by decide, Finset.Subset.rfl, by decide⟩
  · rw [mem_triangleUnionEdge, mem_ofFacets_iff]
    refine ⟨fun ⟨hσ, hsub⟩ ↦ ⟨hσ, hsub.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)⟩,
      fun ⟨hσ, j, hj⟩ ↦ ⟨hσ, ?_⟩⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj

/-- `triangleUnionEdge` is not pure of any dimension `d`. -/
theorem not_isPure_triangleUnionEdge (d : ℕ) : ¬ triangleUnionEdge.IsPure d := by
  intro hpure
  have hmax1 : Maximal (· ∈ triangleUnionEdge) ({0, 1, 2} : Finset (Fin 4)) := by
    refine ⟨mem_triangleUnionEdge.mpr ⟨by decide, Or.inl Finset.Subset.rfl⟩, fun τ hτ hsub ↦ ?_⟩
    obtain ⟨_, hτ0 | hτ1⟩ := mem_triangleUnionEdge.mp hτ
    · exact hτ0
    · exact False.elim (by have : (0 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := hτ1 (hsub (by decide))
                           simp at this)
  have hmax2 : Maximal (· ∈ triangleUnionEdge) ({2, 3} : Finset (Fin 4)) := by
    refine ⟨mem_triangleUnionEdge.mpr ⟨by decide, Or.inr Finset.Subset.rfl⟩, fun τ hτ hsub ↦ ?_⟩
    obtain ⟨_, hτ0 | hτ1⟩ := mem_triangleUnionEdge.mp hτ
    · exact False.elim (by have : (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) :=
                             hτ0 (hsub (by decide))
                           simp at this)
    · exact hτ1
  have hc1 := hpure.card_eq_of_maximal hmax1
  have hc2 := hpure.card_eq_of_maximal hmax2
  simp at hc1 hc2
  omega

/-- The disconnected pure one-complex `disjointTwoEdges` on `Fin 4` is not non-pure shellable. -/
theorem not_isNonpureShellable_disjointTwoEdges : ¬ disjointTwoEdges.IsNonpureShellable := by
  intro hnp
  exact not_isShellable_disjointTwoEdges
    ((isPure_disjointTwoEdges.isNonpureShellable_iff_isShellable).mp hnp)

end Witnesses

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- Non-vacuity positive witness: there exists a non-pure shellable abstract simplicial complex
on `Fin 4`. -/
theorem exists_isNonpureShellable_fin_four :
    ∃ K : AbstractSimplicialComplex (Fin 4), K.IsNonpureShellable := by
  let L : PreAbstractSimplicialComplex (Fin 4) := PreAbstractSimplicialComplex.triangleUnionEdge
  have hv : ∀ v : Fin 4, ({v} : Finset (Fin 4)) ∈ L.faces := fun v ↦ by
    fin_cases v <;> exact PreAbstractSimplicialComplex.mem_triangleUnionEdge.mpr
      ⟨by simp, by decide⟩
  exact ⟨⟨L, hv⟩, PreAbstractSimplicialComplex.isNonpureShellable_triangleUnionEdge⟩

/-- Non-tautology negative witness: there exists a finite abstract simplicial complex on `Fin 4`
that is not non-pure shellable. -/
theorem exists_not_isNonpureShellable_fin_four :
    ∃ K : AbstractSimplicialComplex (Fin 4), ¬ K.IsNonpureShellable := by
  let D : PreAbstractSimplicialComplex (Fin 4) := PreAbstractSimplicialComplex.disjointTwoEdges
  have hv : ∀ v : Fin 4, ({v} : Finset (Fin 4)) ∈ D.faces := fun v ↦ by
    fin_cases v <;> exact PreAbstractSimplicialComplex.mem_disjointTwoEdges.mpr
      ⟨by simp, by decide⟩
  exact ⟨⟨D, hv⟩, PreAbstractSimplicialComplex.not_isNonpureShellable_disjointTwoEdges⟩

end AbstractSimplicialComplex
