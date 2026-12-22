module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact

import Mathlib.LinearAlgebra.Countable

/-!
# Properness and fundamental-domain bridges for additive adelic translations

For a discrete additive subgroup $\Gamma$ of a Hausdorff topological group $G$, the translation
action of $\Gamma$ on $G$ is proper: for any two compact subsets $C, S \subset G$, only finitely
many translates $\gamma + C$ ($\gamma \in \Gamma$) meet $S$.

Specializing to the diagonal embedding of a number field $K$ into its adele ring $\mathbb{A}_K$,
this file establishes local finiteness of compact translates, countable disjoint pre-compact
covers from fundamental domains, the bridge from unique $K$-translate representatives to
`MeasureTheory.IsAddFundamentalDomain`, and the canonical bijection between the compact Hausdorff
quotient $\mathbb{A}_K / K$ and any strict fundamental domain.

## Main declarations

- `AddSubgroup.finite_translate_inter_nonempty_of_isCompact` and
  `AddSubgroup.finite_vadd_inter_nonempty_of_isCompact`: properness of the translation action of a
  discrete additive subgroup of a Hausdorff topological group.
- `NumberField.AdeleRing.countable_principalSubgroup`: countability of the diagonal copy of $K$
  in $\mathbb{A}_K$.
- `NumberField.AdeleRing.finite_translate_inter_nonempty_of_isCompact`,
  `NumberField.AdeleRing.finite_add_translate_inter_nonempty_of_isCompact`,
  `NumberField.AdeleRing.finite_vadd_inter_nonempty_of_isCompact`: local finiteness of
  $K$-translates of compact subsets of $\mathbb{A}_K$.
- `NumberField.AdeleRing.isCompact_closure_translate_of_isCompact_closure` and
  `NumberField.AdeleRing.exists_countable_precompact_disjoint_cover`: relative compactness of
  translates and countable disjoint pre-compact covers of $\mathbb{A}_K$.
- `NumberField.AdeleRing.isAddFundamentalDomain_of_existsUnique`: bridge from unique $K$-translate
  representatives to `MeasureTheory.IsAddFundamentalDomain`.
- `NumberField.AdeleRing.quotientEquivOfExistsUnique`,
  `NumberField.AdeleRing.continuous_quotientEquivOfExistsUnique_symm`, and
  `NumberField.AdeleRing.surjOn_quotientMk_of_cover`: bijection between $\mathbb{A}_K / K$ and
  a strict fundamental domain, together with surjectivity of the quotient map.
-/

public section

open NumberField
open scoped NumberField.AdeleRing Pointwise

namespace AddSubgroup

/-- **Local finiteness for discrete subgroups**: if $\Gamma$ is a discrete additive subgroup of a
Hausdorff topological group $G$ and $C, S \subset G$ are compact, then only finitely many
$\gamma \in \Gamma$ satisfy $(\gamma + C) \cap S \neq \emptyset$. -/
theorem finite_translate_inter_nonempty_of_isCompact {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    (Γ : AddSubgroup G) [DiscreteTopology Γ] {C S : Set G} (hC : IsCompact C) (hS : IsCompact S) :
    {γ : Γ | (((fun x : G ↦ (γ : G) + x) '' C) ∩ S).Nonempty}.Finite := by
  let D : Set G := (fun p : G × G ↦ p.1 - p.2) '' (S ×ˢ C)
  have hdiff : IsCompact D := (hS.prod hC).image continuous_sub
  have hclosed : IsClosed (Γ : Set G) := AddSubgroup.isClosed_of_discreteTopology
  have hpre : IsCompact (((↑) : Γ → G) ⁻¹' (D ∩ (Γ : Set G))) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_preimage_iff]
    · exact hdiff.inter_right hclosed
    · exact Set.inter_subset_right.trans (by simp)
  refine hpre.finite_of_discrete.subset fun γ hγ ↦ ?_
  rcases hγ with ⟨y, ⟨c, hc, rfl⟩, hyS⟩
  exact ⟨⟨((γ : G) + c, c), ⟨hyS, hc⟩, add_sub_cancel_right (γ : G) c⟩, γ.property⟩

/-- Pointwise-`vadd` formulation of `AddSubgroup.finite_translate_inter_nonempty_of_isCompact`. -/
theorem finite_vadd_inter_nonempty_of_isCompact {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    (Γ : AddSubgroup G) [DiscreteTopology Γ] {C S : Set G} (hC : IsCompact C) (hS : IsCompact S) :
    {γ : Γ | ((γ +ᵥ C) ∩ S).Nonempty}.Finite :=
  finite_translate_inter_nonempty_of_isCompact Γ hC hS

end AddSubgroup

namespace NumberField.AdeleRing

section Properness

variable (K : Type*) [Field K] [NumberField K]

/-- The principal additive subgroup $K \subset \mathbb{A}_K$ is countable. -/
theorem countable_principalSubgroup : Countable (AdeleRing.principalSubgroup (𝓞 K) K) := by
  have : Countable K := Countable.of_moduleFinite (R := ℚ)
  let f : K → AdeleRing.principalSubgroup (𝓞 K) K := fun ξ ↦ ⟨algebraMap K 𝔸[K] ξ, ⟨ξ, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, ξ, rfl⟩
    exact ⟨ξ, rfl⟩
  exact hf.countable

variable {K}

/-- **Local finiteness in $\mathbb{A}_K$**: for any two compact subsets $C, S \subset \mathbb{A}_K$,
only finitely many $\xi \in K$ satisfy $(\xi + C) \cap S \neq \emptyset$. -/
theorem finite_translate_inter_nonempty_of_isCompact {C S : Set 𝔸[K]}
    (hC : IsCompact C) (hS : IsCompact S) :
    {ξ : K | (((fun a : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + a) '' C) ∩ S).Nonempty}.Finite := by
  let _ : DiscreteTopology (AdeleRing.principalSubgroup (𝓞 K) K) :=
    TauCeti.GlobalNumberFields.discreteTopology_principalSubgroup K
  have hfin := AddSubgroup.finite_translate_inter_nonempty_of_isCompact
    (AdeleRing.principalSubgroup (𝓞 K) K) hC hS
  let f : K → AdeleRing.principalSubgroup (𝓞 K) K := fun ξ ↦ ⟨algebraMap K 𝔸[K] ξ, ⟨ξ, rfl⟩⟩
  have hinj : Function.Injective f := fun ξ₁ ξ₂ h ↦
    AdeleRing.algebraMap_injective (𝓞 K) K (congrArg Subtype.val h)
  exact hfin.preimage hinj.injOn

/-- Right-translation variant of `finite_translate_inter_nonempty_of_isCompact`. -/
theorem finite_add_translate_inter_nonempty_of_isCompact {C S : Set 𝔸[K]}
    (hC : IsCompact C) (hS : IsCompact S) :
    {ξ : K | (((fun a : 𝔸[K] ↦ a + algebraMap K 𝔸[K] ξ) '' C) ∩ S).Nonempty}.Finite := by
  simpa only [add_comm] using finite_translate_inter_nonempty_of_isCompact (K := K) hC hS

/-- Pointwise-`vadd` variant of `finite_translate_inter_nonempty_of_isCompact`. -/
theorem finite_vadd_inter_nonempty_of_isCompact {C S : Set 𝔸[K]}
    (hC : IsCompact C) (hS : IsCompact S) :
    {ξ : K | ((algebraMap K 𝔸[K] ξ +ᵥ C) ∩ S).Nonempty}.Finite :=
  finite_translate_inter_nonempty_of_isCompact (K := K) hC hS

/-- Any additive translate of a relatively compact subset of $\mathbb{A}_K$ is again relatively
compact. -/
theorem isCompact_closure_translate_of_isCompact_closure {D : Set 𝔸[K]}
    (hD : IsCompact (closure D)) (ξ : K) :
    IsCompact (closure ((fun a : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + a) '' D)) := by
  let h : 𝔸[K] ≃ₜ 𝔸[K] := Homeomorph.addLeft (algebraMap K 𝔸[K] ξ)
  change IsCompact (closure (h '' D))
  rw [← h.image_closure]
  exact hD.image h.continuous

/-- A relatively compact subset $D \subset \mathbb{A}_K$ whose $K$-translates partition
$\mathbb{A}_K$ exhibits $\mathbb{A}_K$ as a countable disjoint union of relatively compact
subsets. -/
theorem exists_countable_precompact_disjoint_cover {D : Set 𝔸[K]}
    (hD : IsCompact (closure D))
    (hcover : (⋃ ξ : K, (fun a : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + a) '' D) = Set.univ)
    (hdisj : Pairwise (Function.onFun Disjoint fun ξ : K ↦
      (fun a : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + a) '' D)) :
    ∃ S : ℕ → Set 𝔸[K],
      (∀ n, IsCompact (closure (S n))) ∧
      Pairwise (Function.onFun Disjoint S) ∧
      ⋃ n, S n = Set.univ := by
  have : Countable K := Countable.of_moduleFinite (R := ℚ)
  let _ : Encodable K := Encodable.ofCountable K
  let e : ℕ ≃ K := (Denumerable.ofEncodableOfInfinite K).eqv.symm
  refine ⟨fun n ↦ (fun a : 𝔸[K] ↦ algebraMap K 𝔸[K] (e n) + a) '' D, ?_, ?_, ?_⟩
  · intro n
    exact isCompact_closure_translate_of_isCompact_closure hD (e n)
  · intro m n hmn
    exact hdisj (fun h ↦ hmn (e.injective h))
  · rw [← hcover]
    exact e.surjective.iUnion_comp fun ξ ↦ (fun a : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + a) '' D

end Properness

section FundamentalDomainBridge

variable {K : Type*} [Field K] [NumberField K]

/-- Any measurable subset $D \subset \mathbb{A}_K$ meeting every additive coset of $K$ in a
unique point is a `MeasureTheory.IsAddFundamentalDomain` for the principal subgroup
$K \subset \mathbb{A}_K$ with respect to any measure on $\mathbb{A}_K$. -/
theorem isAddFundamentalDomain_of_existsUnique [MeasurableSpace 𝔸[K]] {D : Set 𝔸[K]}
    (hD : MeasurableSet D)
    (huniq : ∀ a : 𝔸[K], ∃! ξ : K, a - algebraMap K 𝔸[K] ξ ∈ D)
    (μ : MeasureTheory.Measure 𝔸[K]) :
    MeasureTheory.IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K) D μ := by
  refine MeasureTheory.IsAddFundamentalDomain.mk' hD.nullMeasurableSet fun a ↦ ?_
  obtain ⟨ξ, hξ, hξu⟩ := huniq a
  refine ⟨⟨algebraMap K 𝔸[K] (-ξ), ⟨-ξ, rfl⟩⟩, ?_, ?_⟩
  · change algebraMap K 𝔸[K] (-ξ) + a ∈ D
    simpa [map_neg, neg_add_eq_sub] using hξ
  · rintro ⟨_, η, rfl⟩ hη
    change algebraMap K 𝔸[K] η + a ∈ D at hη
    have hη' : a - algebraMap K 𝔸[K] (-η) ∈ D := by
      simpa [map_neg, sub_neg_eq_add, add_comm] using hη
    have heq : -η = ξ := hξu (-η) hη'
    apply Subtype.ext
    rw [show η = -ξ by rw [← neg_neg η, heq]]

/-- Canonical bijection between the additive adele class group $\mathbb{A}_K / K$ and any strict
fundamental domain $D \subset \mathbb{A}_K$, inverting the restriction of the quotient map
$\mathbb{A}_K \to \mathbb{A}_K / K$ to $D$. -/
noncomputable def quotientEquivOfExistsUnique {D : Set 𝔸[K]}
    (huniq : ∀ a : 𝔸[K], ∃! ξ : K, a - algebraMap K 𝔸[K] ξ ∈ D) :
    (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) ≃ D :=
  (Equiv.ofBijective
    (fun x : D ↦ (QuotientAddGroup.mk x.val : 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K))
    ⟨by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      rw [QuotientAddGroup.eq] at hxy
      rcases hxy with ⟨ξ, hξ⟩
      have h1 : y - algebraMap K 𝔸[K] ξ ∈ D := by
        have hyx : y - algebraMap K 𝔸[K] ξ = x := by
          have : -x + y = algebraMap K 𝔸[K] ξ := hξ.symm
          rw [← this]
          abel
        simpa [hyx] using hx
      have h2 : y - algebraMap K 𝔸[K] 0 ∈ D := by simpa using hy
      have hξ0 : ξ = 0 := (huniq y).unique h1 h2
      have : -x + y = 0 := by simpa [hξ0] using hξ.symm
      apply Subtype.ext
      calc x = x + (-x + y) := by rw [this, add_zero]
        _ = y := by abel,
     by
      intro q
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨ξ, hξ, -⟩ := huniq a
      refine ⟨⟨a - algebraMap K 𝔸[K] ξ, hξ⟩, ?_⟩
      rw [QuotientAddGroup.eq]
      refine ⟨ξ, ?_⟩
      change algebraMap K 𝔸[K] ξ = -(a - algebraMap K 𝔸[K] ξ) + a
      abel⟩).symm

@[simp]
theorem quotientEquivOfExistsUnique_symm_apply {D : Set 𝔸[K]}
    (huniq : ∀ a : 𝔸[K], ∃! ξ : K, a - algebraMap K 𝔸[K] ξ ∈ D) (x : D) :
    (quotientEquivOfExistsUnique huniq).symm x = QuotientAddGroup.mk x.val := by
  rw [quotientEquivOfExistsUnique]
  rfl

@[simp]
theorem quotientEquivOfExistsUnique_apply_mk_of_mem {D : Set 𝔸[K]}
    (huniq : ∀ a : 𝔸[K], ∃! ξ : K, a - algebraMap K 𝔸[K] ξ ∈ D) {a : 𝔸[K]} (ha : a ∈ D) :
    (quotientEquivOfExistsUnique huniq (QuotientAddGroup.mk a) : 𝔸[K]) = a := by
  have h := (quotientEquivOfExistsUnique huniq).apply_symm_apply ⟨a, ha⟩
  exact congrArg Subtype.val h

/-- The canonical bijection $D \to \mathbb{A}_K / K$ is continuous. -/
theorem continuous_quotientEquivOfExistsUnique_symm {D : Set 𝔸[K]}
    (huniq : ∀ a : 𝔸[K], ∃! ξ : K, a - algebraMap K 𝔸[K] ξ ∈ D) :
    Continuous (quotientEquivOfExistsUnique huniq).symm :=
  continuous_quot_mk.comp continuous_subtypeVal

/-- Any subset $D \subset \mathbb{A}_K$ whose $K$-translates cover $\mathbb{A}_K$ surjects onto
the additive adele class group $\mathbb{A}_K / K$. -/
theorem surjOn_quotientMk_of_cover {D : Set 𝔸[K]}
    (hcover : ∀ a : 𝔸[K], ∃ ξ : K, a - algebraMap K 𝔸[K] ξ ∈ D) :
    Set.SurjOn (QuotientAddGroup.mk : 𝔸[K] → 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K)
      D Set.univ := by
  intro q _
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨ξ, hξ⟩ := hcover a
  refine ⟨a - algebraMap K 𝔸[K] ξ, hξ, ?_⟩
  rw [QuotientAddGroup.eq]
  refine ⟨ξ, ?_⟩
  change algebraMap K 𝔸[K] ξ = -(a - algebraMap K 𝔸[K] ξ) + a
  abel

end FundamentalDomainBridge

end NumberField.AdeleRing
