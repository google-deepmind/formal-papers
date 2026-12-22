module

public import PaperLib.Algebra.SchurRing.Defs
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Schur Rings: Traditional Constructions and Wedge Products

This module develops the classical constructions and structural predicates for traditional Schur
rings over an arbitrary group `G` and field `F`: transport along group isomorphisms, discrete
and trivial Schur rings, external and internal tensor products, orbit Schur rings and the
symmetric Schur ring over commutative groups, wedge decompositions and wedge products, and the
finiteness of wedge-product kernels ruling out wedge products over torsion-free groups.

## Main declarations

* `SchurRing.mapEquiv`, `SchurRing.mem_mapEquiv_basicSets`, `SchurRing.mapEquiv_basicSet`,
  `SchurRing.mem_mapEquiv_iff`, `SchurRing.mapEquiv_refl`, `SchurRing.mapEquiv_trans`,
  `SchurRing.mapEquiv_symm_mapEquiv`: transport of Schur rings along group isomorphisms `G₁ ≃* G₂`.
* `SchurRing.discrete`, `SchurRing.mem_discrete_basicSets`, `SchurRing.discrete_basicSet`,
  `SchurRing.discrete_toSubalgebra`, `SchurRing.mem_discrete`: the discrete Schur ring `F[G]`.
* `SchurRing.trivial`, `SchurRing.mem_trivial_basicSets`, `SchurRing.trivial_basicSet_one`,
  `SchurRing.trivial_basicSet_of_ne_one`, `SchurRing.IsTrivial`, `SchurRing.isTrivial_iff`,
  `SchurRing.isTrivial_trivial`, `SchurRing.not_isTrivial_of_infinite`: the trivial Schur ring
  over finite groups and its nonexistence over infinite groups.
* `SchurRing.tensorProd`, `SchurRing.mem_tensorProd_basicSets`, `SchurRing.tensorProd_basicSet`,
  `SchurRing.IsTensorProduct`, `SchurRing.isTensorProduct_tensorProd`,
  `SchurRing.card_basicSet_eq_mul_of_isTensorProduct`: external and internal tensor products.
* `SchurRing.orbit`, `SchurRing.mem_orbit_basicSets`, `SchurRing.mem_orbit_basicSet_iff`,
  `SchurRing.mem_orbit_iff`, `SchurRing.orbit_bot`, `SchurRing.IsOrbit`,
  `SchurRing.isOrbit_orbit`, `SchurRing.isOrbit_discrete`: orbit Schur rings for finite
  subgroups of `MulAut G`.
* `SchurRing.invAut`, `SchurRing.invAutSubgroup`, `SchurRing.instFiniteInvAutSubgroup`,
  `SchurRing.symmetric`, `SchurRing.mem_symmetric_basicSet_iff`, `SchurRing.symmetric_basicSet`,
  `SchurRing.isOrbit_symmetric`: the symmetric Schur ring over commutative groups.
* `SchurRing.IsWedgeDecomposition`, `SchurRing.IsWedgeProduct`,
  `SchurRing.finite_of_isWedgeDecomposition`, `SchurRing.not_isWedgeProduct_of_torsionFree`,
  `SchurRing.not_isWedgeProduct_of_isMulTorsionFree`: wedge decompositions and finiteness of
  wedge-product kernels.
* `SchurRing.IsTraditional`, `SchurRing.isTraditional_discrete`, `SchurRing.isTraditional_trivial`,
  `SchurRing.isTraditional_orbit`, `SchurRing.isTraditional_symmetric`,
  `SchurRing.isTraditional_tensorProd`, `SchurRing.isTraditional_of_isWedgeProduct`,
  `SchurRing.isTraditional_iff_of_torsionFree`: traditional Schur rings.

## References

* Gang Chen, Jiawei He, Zhiman Wu, *Schur rings over free Abelian group of rank two*,
  arXiv:2402.00383 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Algebra.SchurRing

private lemma eq_of_basicSet_eq {F G : Type*} [Field F] [Group G] {A B : SchurRing F G}
    (h : ∀ g : G, A.basicSet g = B.basicSet g) : A = B := by
  refine SchurRing.ext (Set.ext fun D ↦ ⟨fun hD ↦ ?_, fun hD ↦ ?_⟩)
  · obtain ⟨g, hg⟩ := A.nonempty_of_mem D hD
    rw [← A.basicSet_eq_of_mem hD hg, h g]
    exact B.basicSet_mem g
  · obtain ⟨g, hg⟩ := B.nonempty_of_mem D hD
    rw [← B.basicSet_eq_of_mem hD hg, ← h g]
    exact A.basicSet_mem g

/-! ### Transport along `MulEquiv` -/

section MapEquiv

variable {F G₁ G₂ G₃ : Type*} [Field F] [Group G₁] [Group G₂] [Group G₃]

private lemma domCongr_simpleQuantity (e : G₁ ≃* G₂) (D : Finset G₁) :
    MonoidAlgebra.domCongr F F e (simpleQuantity F D) =
      simpleQuantity F (D.map e.toEquiv.toEmbedding) := by
  classical
  ext g
  rw [MonoidAlgebra.coeff_domCongr, coeff_simpleQuantity, coeff_simpleQuantity]
  simp

/-- Transport a Schur ring `A` over `G₁` along a group isomorphism `e : G₁ ≃* G₂`. -/
def mapEquiv (e : G₁ ≃* G₂) (A : SchurRing F G₁) : SchurRing F G₂ where
  basicSets := (fun D : Finset G₁ ↦ D.map e.toEquiv.toEmbedding) '' A.basicSets
  nonempty_of_mem := by
    rintro _ ⟨D, hD, rfl⟩
    exact Finset.map_nonempty.mpr (A.nonempty_of_mem D hD)
  pairwiseDisjoint := by
    rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩ hne
    have hD_ne : D₁ ≠ D₂ := fun h ↦ hne (by rw [h])
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hy₁
    obtain ⟨x₂, hx₂, hx_eq⟩ := Finset.mem_map.mp hy₂
    have hxeq : x₂ = x₁ := e.injective hx_eq
    exact Set.disjoint_left.mp (A.pairwiseDisjoint hD₁ hD₂ hD_ne) hx₁ (hxeq ▸ hx₂)
  exists_mem_basicSets g := by
    refine ⟨(A.basicSet (e.symm g)).map e.toEquiv.toEmbedding,
      ⟨A.basicSet (e.symm g), A.basicSet_mem (e.symm g), rfl⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨e.symm g, A.mem_basicSet_self (e.symm g), e.apply_symm_apply g⟩
  one_mem_basicSets := by
    refine ⟨{1}, A.one_mem_basicSets, ?_⟩
    ext g
    simp
  dual_mem_basicSets := by
    rintro _ ⟨D, hD, rfl⟩
    refine ⟨dual D, A.dual_mem_basicSets D hD, ?_⟩
    ext g
    simp only [mem_dual, Finset.mem_map_equiv, MulEquiv.toEquiv_eq_coe]
    have hinv : ((e : G₁ ≃ G₂).symm g)⁻¹ = (e : G₁ ≃ G₂).symm g⁻¹ := (map_inv e.symm g).symm
    rw [hinv]
  mul_mem_span := by
    rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩
    rw [← domCongr_simpleQuantity e D₁, ← domCongr_simpleQuantity e D₂, ← map_mul]
    refine Submodule.span_induction (fun _ ⟨C, hC, hCeq⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx)
      (A.mul_mem_span D₁ hD₁ D₂ hD₂)
    rw [← hCeq, domCongr_simpleQuantity]
    exact Submodule.subset_span ⟨_, ⟨C, hC, rfl⟩, rfl⟩

@[simp]
theorem mem_mapEquiv_basicSets (e : G₁ ≃* G₂) (A : SchurRing F G₁) (D : Finset G₂) :
    D ∈ (mapEquiv e A).basicSets ↔ D.map (e : G₁ ≃ G₂).symm.toEmbedding ∈ A.basicSets := by
  change (∃ C ∈ A.basicSets, C.map e.toEquiv.toEmbedding = D) ↔ _
  constructor
  · rintro ⟨C, hC, rfl⟩
    have hmap : (C.map e.toEquiv.toEmbedding).map (e : G₁ ≃ G₂).symm.toEmbedding = C := by
      ext x; simp
    rwa [hmap]
  · intro hD
    refine ⟨D.map (e : G₁ ≃ G₂).symm.toEmbedding, hD, ?_⟩
    ext x; simp

@[simp]
theorem mapEquiv_basicSet (e : G₁ ≃* G₂) (A : SchurRing F G₁) (g : G₂) :
    (mapEquiv e A).basicSet g = (A.basicSet (e.symm g)).map (e : G₁ ≃ G₂).toEmbedding := by
  refine (mapEquiv e A).basicSet_eq_of_mem ?_ ?_
  · rw [mem_mapEquiv_basicSets]
    have hmap : ((A.basicSet (e.symm g)).map (e : G₁ ≃ G₂).toEmbedding).map
        (e : G₁ ≃ G₂).symm.toEmbedding = A.basicSet (e.symm g) := by
      ext x; simp
    rw [hmap]
    exact A.basicSet_mem (e.symm g)
  · simp [A.mem_basicSet_self (e.symm g)]

/-- Evaluation of `(mapEquiv e A).basicSet` at `e g` for `g : G₁`. -/
theorem mapEquiv_basicSet_apply (e : G₁ ≃* G₂) (A : SchurRing F G₁) (g : G₁) :
    (mapEquiv e A).basicSet (e g) = (A.basicSet g).map (e : G₁ ≃ G₂).toEmbedding := by
  simp

/-- Membership in `mapEquiv e A` reduces to membership in `A` via `MonoidAlgebra.mapDomain`. -/
theorem mem_mapEquiv_iff (e : G₁ ≃* G₂) (A : SchurRing F G₁) (β : MonoidAlgebra F G₂) :
    β ∈ mapEquiv e A ↔ MonoidAlgebra.mapDomain e.symm β ∈ A := by
  rw [(mapEquiv e A).mem_iff_coeff_eq_basicSet, A.mem_iff_coeff_eq_basicSet]
  have hcoeff : ∀ x : G₁, (MonoidAlgebra.mapDomain e.symm β).coeff x = β.coeff (e x) := fun x ↦ by
    change (MonoidAlgebra.domCongr F F e.symm β).coeff x = β.coeff (e x)
    rw [MonoidAlgebra.coeff_domCongr]
    rfl
  constructor
  · intro hβ x y hy
    rw [hcoeff y, hcoeff x]
    exact hβ (e x) (e y) (by simpa [mapEquiv_basicSet] using hy)
  · intro hβ g h hh
    rw [mapEquiv_basicSet, Finset.mem_map_equiv] at hh
    have hc := hβ (e.symm g) (e.symm h) hh
    rwa [hcoeff (e.symm h), hcoeff (e.symm g), e.apply_symm_apply, e.apply_symm_apply] at hc

/-- Transport along the identity isomorphism fixes every Schur ring. -/
theorem mapEquiv_refl (A : SchurRing F G₁) : mapEquiv (MulEquiv.refl G₁) A = A := by
  refine eq_of_basicSet_eq fun g ↦ ?_
  ext x; simp

/-- Transport along a composition of group isomorphisms is the composition of transports. -/
theorem mapEquiv_trans (e₁ : G₁ ≃* G₂) (e₂ : G₂ ≃* G₃) (A : SchurRing F G₁) :
    mapEquiv (e₁.trans e₂) A = mapEquiv e₂ (mapEquiv e₁ A) := by
  refine eq_of_basicSet_eq fun g ↦ ?_
  ext x; simp [Finset.mem_map_equiv]

/-- Transporting along `e` and then `e.symm` recovers the original Schur ring. -/
theorem mapEquiv_symm_mapEquiv (e : G₁ ≃* G₂) (A : SchurRing F G₁) :
    mapEquiv e.symm (mapEquiv e A) = A := by
  refine eq_of_basicSet_eq fun g ↦ ?_
  ext x; simp

end MapEquiv

/-! ### Discrete and trivial Schur rings -/

section DiscreteTrivial

variable (F G : Type*) [Field F] [Group G]

/-- The **discrete Schur ring** `F[G]` over a group `G`, whose basic sets are the singletons
`{g}` for `g : G`. -/
def discrete : SchurRing F G where
  basicSets := { D : Finset G | ∃ g : G, D = {g} }
  nonempty_of_mem := by rintro _ ⟨g, rfl⟩; exact Finset.singleton_nonempty g
  pairwiseDisjoint := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ hne
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [Finset.mem_coe, Finset.mem_singleton] at hx₁ hx₂
      exact hne (by rw [← hx₁, ← hx₂])
  exists_mem_basicSets g := ⟨{g}, ⟨g, rfl⟩, Finset.mem_singleton_self g⟩
  one_mem_basicSets := ⟨1, rfl⟩
  dual_mem_basicSets := by rintro _ ⟨g, rfl⟩; exact ⟨g⁻¹, dual_singleton g⟩
  mul_mem_span := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    rw [simpleQuantity_singleton, simpleQuantity_singleton, MonoidAlgebra.single_mul_single,
      one_mul, ← simpleQuantity_singleton]
    exact Submodule.subset_span ⟨{g * h}, ⟨g * h, rfl⟩, rfl⟩

variable {G} in
/-- Characterization of the basic sets of the discrete Schur ring `discrete F G`. -/
theorem mem_discrete_basicSets (D : Finset G) :
    D ∈ (discrete F G).basicSets ↔ ∃ g : G, D = {g} :=
  Iff.rfl

variable {G} in
@[simp]
theorem discrete_basicSet (g : G) : (discrete F G).basicSet g = {g} :=
  (discrete F G).basicSet_eq_of_mem ((mem_discrete_basicSets F {g}).mpr ⟨g, rfl⟩)
    (Finset.mem_singleton_self g)

@[simp]
theorem discrete_toSubalgebra : (discrete F G).toSubalgebra = ⊤ := by
  refine _root_.eq_top_iff.mpr fun α _ ↦ (discrete F G).mem_toSubalgebra.mpr ?_
  rw [(discrete F G).mem_iff_const_on_basicSets]
  rintro D ⟨g, rfl⟩ x hx y hy
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]

variable {F G} in
@[simp]
theorem mem_discrete (α : MonoidAlgebra F G) : α ∈ discrete F G := by
  rw [← (discrete F G).mem_toSubalgebra, discrete_toSubalgebra]
  trivial

/-- The **trivial Schur ring** over a finite group `G`, whose basic sets are `{1}` and (when `G`
is nontrivial) `G \ {1}`. -/
def trivial [Finite G] : SchurRing F G where
  basicSets := { D : Finset G | D = {1} ∨ (D.Nonempty ∧ ∀ g : G, g ∈ D ↔ g ≠ 1) }
  nonempty_of_mem := by
    rintro D (rfl | ⟨hne, _⟩)
    · exact Finset.singleton_nonempty 1
    · exact hne
  pairwiseDisjoint := by
    rintro D₁ (rfl | ⟨_, h₁⟩) D₂ (rfl | ⟨_, h₂⟩) hne
    · exact (hne rfl).elim
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        (h₂ x).mp hx₂ (Finset.mem_singleton.mp hx₁)
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        (h₁ x).mp hx₁ (Finset.mem_singleton.mp hx₂)
    · exact (hne (Finset.ext fun x ↦ (h₁ x).trans (h₂ x).symm)).elim
  exists_mem_basicSets g := by
    classical
    have : Fintype G := Fintype.ofFinite G
    by_cases hg : g = 1
    · subst hg
      exact ⟨{1}, Or.inl rfl, Finset.mem_singleton_self 1⟩
    · refine ⟨Finset.univ.erase 1, Or.inr ⟨⟨g, Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩⟩,
        fun x ↦ ?_⟩, Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩⟩
      simp [Finset.mem_erase]
  one_mem_basicSets := Or.inl rfl
  dual_mem_basicSets := by
    rintro D (rfl | ⟨hne, hD⟩)
    · exact Or.inl (by simp)
    · refine Or.inr ⟨dual_nonempty.mpr hne, fun g ↦ ?_⟩
      rw [mem_dual, hD g⁻¹, inv_ne_one]
  mul_mem_span := by
    classical
    rintro D₁ hD₁ D₂ hD₂
    rcases hD₁ with rfl | ⟨hne₁, h₁⟩
    · rw [simpleQuantity_one, one_mul]
      exact Submodule.subset_span ⟨D₂, hD₂, rfl⟩
    rcases hD₂ with rfl | ⟨hne₂, h₂⟩
    · rw [simpleQuantity_one, mul_one]
      exact Submodule.subset_span ⟨D₁, Or.inr ⟨hne₁, h₁⟩, rfl⟩
    have hEq : D₁ = D₂ := Finset.ext fun x ↦ (h₁ x).trans (h₂ x).symm
    subst hEq
    have hmul : simpleQuantity F D₁ * simpleQuantity F D₁ =
        (D₁.card : F) • simpleQuantity F ({1} : Finset G) +
          ((D₁.card - 1 : ℕ) : F) • simpleQuantity F D₁ := by
      ext g
      rw [simpleQuantity_mul_coeff, MonoidAlgebra.coeff_add, add_apply,
        MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul, coeff_simpleQuantity, coeff_simpleQuantity]
      by_cases hg : g = 1
      · subst hg
        have h1not : (1 : G) ∉ D₁ := fun hmem ↦ (h₁ 1).mp hmem rfl
        simp only [Finset.mem_singleton_self, ↓reduceIte, mul_one, h1not, mul_zero, add_zero]
        congr 1
        refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
          (fun a ha ↦ ?_)
        · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · exact Prod.ext heq (mul_left_cancel ((Finset.mem_filter.mp hp₁).2.trans
            (heq ▸ (Finset.mem_filter.mp hp₂).2.symm)))
        · exact ⟨(a, a⁻¹), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨ha, (h₁ a⁻¹).mpr (inv_ne_one.mpr ((h₁ a).mp ha))⟩, mul_inv_cancel a⟩, rfl⟩
      · have hgD : g ∈ D₁ := (h₁ g).mpr hg
        have hg1 : g ∉ ({1} : Finset G) := by simpa using hg
        simp only [hg1, ↓reduceIte, mul_zero, zero_add, hgD, mul_one]
        rw [← Finset.card_erase_of_mem hgD]
        congr 1
        refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
          (fun a ha ↦ ?_)
        · obtain ⟨hab, hmulg⟩ := Finset.mem_filter.mp hp
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
          refine Finset.mem_erase.mpr ⟨fun hag ↦ ?_, ha⟩
          rw [hag, mul_eq_left] at hmulg
          exact (h₁ 1).mp (hmulg ▸ hb) rfl
        · exact Prod.ext heq (mul_left_cancel ((Finset.mem_filter.mp hp₁).2.trans
            (heq ▸ (Finset.mem_filter.mp hp₂).2.symm)))
        · obtain ⟨hane, haD⟩ := Finset.mem_erase.mp ha
          exact ⟨(a, a⁻¹ * g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haD,
            (h₁ (a⁻¹ * g)).mpr fun heq ↦ hane (inv_mul_eq_one.mp heq)⟩,
            mul_inv_cancel_left a g⟩, rfl⟩
    rw [hmul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨{1}, Or.inl rfl, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨D₁, Or.inr ⟨hne₁, h₁⟩, rfl⟩))

variable {G} in
/-- Characterization of the basic sets of the trivial Schur ring `trivial F G`. -/
theorem mem_trivial_basicSets [Finite G] (D : Finset G) :
    D ∈ (trivial F G).basicSets ↔ D = {1} ∨ (D.Nonempty ∧ ∀ g : G, g ∈ D ↔ g ≠ 1) :=
  Iff.rfl

variable {G} in
/-- The basic set of `1` in `trivial F G` is `{1}`. -/
theorem trivial_basicSet_one [Finite G] : (trivial F G).basicSet 1 = {1} :=
  (trivial F G).basicSet_one

variable {G} in
/-- In `trivial F G`, the basic set of any `g ≠ 1` consists of all non-identity elements of `G`. -/
theorem trivial_basicSet_of_ne_one [Finite G] {g : G} (hg : g ≠ 1) {x : G} :
    x ∈ (trivial F G).basicSet g ↔ x ≠ 1 := by
  rcases (mem_trivial_basicSets F ((trivial F G).basicSet g)).mp
      ((trivial F G).basicSet_mem g) with h1 | ⟨_, hD⟩
  · have hmem : g ∈ (trivial F G).basicSet g := (trivial F G).mem_basicSet_self g
    rw [h1, Finset.mem_singleton] at hmem
    exact (hg hmem).elim
  · exact hD x

variable {F G}

/-- A Schur ring `A : SchurRing F G` is **trivial** if `G` is finite and `A` coincides with
`trivial F G`. -/
@[expose]
def IsTrivial (A : SchurRing F G) : Prop :=
  ∃ h : Finite G, A = @trivial F G _ _ h

/-- Definitional characterization of `SchurRing.IsTrivial`: `A` is trivial iff `G` is finite
and every non-identity basic set contains all non-identity elements of `G`. -/
theorem isTrivial_iff (A : SchurRing F G) :
    A.IsTrivial ↔ Finite G ∧ ∀ g : G, g ≠ 1 → ∀ x : G, x ∈ A.basicSet g ↔ x ≠ 1 := by
  constructor
  · rintro ⟨hfin, rfl⟩
    exact ⟨hfin, fun g hg x ↦ trivial_basicSet_of_ne_one F hg⟩
  · rintro ⟨hfin, hA⟩
    refine ⟨hfin, eq_of_basicSet_eq fun g ↦ ?_⟩
    by_cases hg : g = 1
    · subst hg
      rw [A.basicSet_one, (trivial F G).basicSet_one]
    · ext x
      rw [hA g hg x, trivial_basicSet_of_ne_one F hg]

/-- Over a finite group `G`, `A.IsTrivial` is equivalent to `A = trivial F G`. -/
theorem isTrivial_iff_eq_trivial [Finite G] (A : SchurRing F G) :
    A.IsTrivial ↔ A = trivial F G :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨‹_›, h⟩⟩

/-- No Schur ring over an infinite group is trivial. -/
theorem not_isTrivial_of_infinite [Infinite G] (A : SchurRing F G) : ¬ A.IsTrivial := by
  rintro ⟨_, _⟩
  exact not_finite G

end DiscreteTrivial

/-- Every `trivial F G` satisfies `IsTrivial`. -/
theorem isTrivial_trivial (F G : Type*) [Field F] [Group G] [Finite G] :
    (trivial F G).IsTrivial :=
  ⟨‹_›, rfl⟩

/-! ### External and internal tensor products -/

section TensorProd

variable {F G₁ G₂ G : Type*} [Field F] [Group G₁] [Group G₂] [Group G]

private noncomputable def prodAlgebra (α : MonoidAlgebra F G₁) (β : MonoidAlgebra F G₂) :
    MonoidAlgebra F (G₁ × G₂) :=
  MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) α *
    MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) β

private lemma coeff_prodAlgebra (α : MonoidAlgebra F G₁) (β : MonoidAlgebra F G₂) (p : G₁ × G₂) :
    (prodAlgebra α β).coeff p = α.coeff p.1 * β.coeff p.2 := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp [prodAlgebra]
  | add x y hx hy =>
    simp only [prodAlgebra, MonoidAlgebra.mapDomain_add, add_mul, MonoidAlgebra.coeff_add,
      add_apply] at hx hy ⊢
    rw [hx, hy]
  | single a r =>
    induction β using MonoidAlgebra.induction_linear with
    | zero => simp [prodAlgebra]
    | add x y hx hy =>
      simp only [prodAlgebra, MonoidAlgebra.mapDomain_add, mul_add, MonoidAlgebra.coeff_add,
        add_apply] at hx hy ⊢
      rw [hx, hy]
    | single b s =>
      simp only [prodAlgebra, MonoidAlgebra.mapDomain_single, MonoidHom.inl_apply,
        MonoidHom.inr_apply, MonoidAlgebra.single_mul_single, Prod.mk_mul_mk, mul_one, one_mul,
        MonoidAlgebra.coeff_single]
      by_cases ha : a = p.1 <;> by_cases hb : b = p.2 <;> simp [Prod.ext_iff, ha, hb]

private lemma prodAlgebra_simpleQuantity (C : Finset G₁) (D : Finset G₂) :
    prodAlgebra (simpleQuantity F C) (simpleQuantity F D) = simpleQuantity F (C ×ˢ D) := by
  classical
  ext ⟨x, y⟩
  simp only [coeff_prodAlgebra, coeff_simpleQuantity, Finset.mem_product]
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ D <;> simp [hx, hy]

private lemma prodAlgebra_mul (α₁ α₂ : MonoidAlgebra F G₁) (β₁ β₂ : MonoidAlgebra F G₂) :
    prodAlgebra α₁ β₁ * prodAlgebra α₂ β₂ = prodAlgebra (α₁ * α₂) (β₁ * β₂) := by
  have hcomm : MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) β₁ *
      MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) α₂ =
      MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) α₂ *
        MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) β₁ := by
    induction β₁ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [MonoidAlgebra.mapDomain_add, add_mul, mul_add, hx, hy]
    | single b s =>
      induction α₂ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add]
        rw [hx, hy]
      | single a r =>
        simp [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, mul_comm]
  calc
    prodAlgebra α₁ β₁ * prodAlgebra α₂ β₂
      = MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) α₁ *
          (MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) β₁ *
            MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) α₂) *
          MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) β₂ := by simp only [prodAlgebra, mul_assoc]
    _ = (MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) α₁ *
          MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) α₂) *
          (MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) β₁ *
            MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) β₂) := by
          rw [hcomm]; simp only [mul_assoc]
    _ = prodAlgebra (α₁ * α₂) (β₁ * β₂) := by
          simp only [prodAlgebra, MonoidAlgebra.mapDomain_mul]

/-- The **external tensor product** `A₁ ⊗ A₂` of Schur rings `A₁` over `G₁` and `A₂` over `G₂`,
whose basic sets are products `C ×ˢ D` of basic sets `C ∈ A₁.basicSets` and `D ∈ A₂.basicSets`. -/
def tensorProd (A₁ : SchurRing F G₁) (A₂ : SchurRing F G₂) : SchurRing F (G₁ × G₂) where
  basicSets := { S : Finset (G₁ × G₂) | ∃ C ∈ A₁.basicSets, ∃ D ∈ A₂.basicSets, S = C ×ˢ D }
  nonempty_of_mem := by
    rintro _ ⟨C, hC, D, hD, rfl⟩
    exact (A₁.nonempty_of_mem C hC).product (A₂.nonempty_of_mem D hD)
  pairwiseDisjoint := by
    rintro _ ⟨C₁, hC₁, D₁, hD₁, rfl⟩ _ ⟨C₂, hC₂, D₂, hD₂, rfl⟩ hne
    refine Set.disjoint_left.mpr fun ⟨x, y⟩ h₁ h₂ ↦ ?_
    obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    have hC : C₁ = C₂ := by
      by_contra hCne
      exact Set.disjoint_left.mp (A₁.pairwiseDisjoint hC₁ hC₂ hCne) hx₁ hx₂
    have hD : D₁ = D₂ := by
      by_contra hDne
      exact Set.disjoint_left.mp (A₂.pairwiseDisjoint hD₁ hD₂ hDne) hy₁ hy₂
    exact hne (by rw [hC, hD])
  exists_mem_basicSets g :=
    ⟨A₁.basicSet g.1 ×ˢ A₂.basicSet g.2,
      ⟨A₁.basicSet g.1, A₁.basicSet_mem g.1, A₂.basicSet g.2, A₂.basicSet_mem g.2, rfl⟩,
      Finset.mem_product.mpr ⟨A₁.mem_basicSet_self g.1, A₂.mem_basicSet_self g.2⟩⟩
  one_mem_basicSets := by
    refine ⟨{1}, A₁.one_mem_basicSets, {1}, A₂.one_mem_basicSets, ?_⟩
    ext ⟨a, b⟩
    simp [Prod.ext_iff]
  dual_mem_basicSets := by
    rintro _ ⟨C, hC, D, hD, rfl⟩
    refine ⟨dual C, A₁.dual_mem_basicSets C hC, dual D, A₂.dual_mem_basicSets D hD, ?_⟩
    ext ⟨a, b⟩
    simp
  mul_mem_span := by
    rintro _ ⟨C₁, hC₁, D₁, hD₁, rfl⟩ _ ⟨C₂, hC₂, D₂, hD₂, rfl⟩
    rw [← prodAlgebra_simpleQuantity C₁ D₁, ← prodAlgebra_simpleQuantity C₂ D₂, prodAlgebra_mul]
    refine Submodule.span_induction
      (p := fun α _ ↦ prodAlgebra α (simpleQuantity F D₁ * simpleQuantity F D₂) ∈
        Submodule.span F (simpleQuantity F ''
          { S : Finset (G₁ × G₂) | ∃ C ∈ A₁.basicSets, ∃ D ∈ A₂.basicSets, S = C ×ˢ D }))
      ?_ (by simp [prodAlgebra])
      (fun _ _ _ _ hx hy ↦ by
        simpa [prodAlgebra, MonoidAlgebra.mapDomain_add, add_mul] using Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by
        simpa [prodAlgebra, MonoidAlgebra.mapDomain_smul] using Submodule.smul_mem _ c hx)
      (A₁.mul_mem_span C₁ hC₁ C₂ hC₂)
    rintro _ ⟨C, hC, rfl⟩
    refine Submodule.span_induction
      (p := fun β _ ↦ prodAlgebra (simpleQuantity F C) β ∈
        Submodule.span F (simpleQuantity F ''
          { S : Finset (G₁ × G₂) | ∃ C ∈ A₁.basicSets, ∃ D ∈ A₂.basicSets, S = C ×ˢ D }))
      ?_ (by simp [prodAlgebra])
      (fun _ _ _ _ hx hy ↦ by
        simpa [prodAlgebra, MonoidAlgebra.mapDomain_add, mul_add] using Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by
        simpa [prodAlgebra, MonoidAlgebra.mapDomain_smul] using Submodule.smul_mem _ c hx)
      (A₂.mul_mem_span D₁ hD₁ D₂ hD₂)
    rintro _ ⟨D, hD, rfl⟩
    rw [prodAlgebra_simpleQuantity]
    exact Submodule.subset_span ⟨C ×ˢ D, ⟨C, hC, D, hD, rfl⟩, rfl⟩

/-- Characterization of the basic sets of the external tensor product `A₁.tensorProd A₂`. -/
theorem mem_tensorProd_basicSets (A₁ : SchurRing F G₁) (A₂ : SchurRing F G₂)
    (S : Finset (G₁ × G₂)) :
    S ∈ (A₁.tensorProd A₂).basicSets ↔
      ∃ C ∈ A₁.basicSets, ∃ D ∈ A₂.basicSets, S = C ×ˢ D :=
  Iff.rfl

@[simp]
theorem tensorProd_basicSet (A₁ : SchurRing F G₁) (A₂ : SchurRing F G₂) (g : G₁ × G₂) :
    (A₁.tensorProd A₂).basicSet g = A₁.basicSet g.1 ×ˢ A₂.basicSet g.2 :=
  (A₁.tensorProd A₂).basicSet_eq_of_mem
    ((mem_tensorProd_basicSets A₁ A₂ _).mpr
      ⟨A₁.basicSet g.1, A₁.basicSet_mem g.1, A₂.basicSet g.2, A₂.basicSet_mem g.2, rfl⟩)
    (Finset.mem_product.mpr ⟨A₁.mem_basicSet_self g.1, A₂.mem_basicSet_self g.2⟩)

private lemma mem_restrict_basicSet_iff {A : SchurRing F G} {H : Subgroup G}
    (hH : A.IsASubgroup H) (h x : H) :
    x ∈ (A.restrict hH).basicSet h ↔ (x : G) ∈ A.basicSet (h : G) := by
  rw [← A.restrict_basicSet hH h]
  exact ⟨fun hx ↦ Finset.mem_map.mpr ⟨x, hx, rfl⟩,
    fun hx ↦ by obtain ⟨z, hz, hzeq⟩ := Finset.mem_map.mp hx; rwa [← Subtype.ext hzeq]⟩

/-- Given an internal direct product `e : H × K ≃* G` (`e (h, k) = h * k`) and Schur rings `A₁`
over `H` and `A₂` over `K`, `H` is an `A`-subgroup of `mapEquiv e (A₁.tensorProd A₂)`. -/
theorem isASubgroup_left_of_mapEquiv_tensorProd {H K : Subgroup G} (e : H × K ≃* G)
    (he : ∀ h k, e (h, k) = (h : G) * (k : G))
    (A₁ : SchurRing F H) (A₂ : SchurRing F K) :
    (mapEquiv e (A₁.tensorProd A₂)).IsASubgroup H := by
  intro g hg x hx
  have hsymm : e.symm g = (⟨g, hg⟩, 1) := e.injective (by simp [he ⟨g, hg⟩ 1])
  rw [mapEquiv_basicSet, hsymm, tensorProd_basicSet, basicSet_one] at hx
  obtain ⟨⟨h', k'⟩, hp, rfl⟩ := Finset.mem_map.mp hx
  have hk1 : k' = 1 := Finset.mem_singleton.mp (Finset.mem_product.mp hp).2
  subst hk1
  simp [he h' 1]

/-- Given an internal direct product `e : H × K ≃* G` (`e (h, k) = h * k`) and Schur rings `A₁`
over `H` and `A₂` over `K`, `K` is an `A`-subgroup of `mapEquiv e (A₁.tensorProd A₂)`. -/
theorem isASubgroup_right_of_mapEquiv_tensorProd {H K : Subgroup G} (e : H × K ≃* G)
    (he : ∀ h k, e (h, k) = (h : G) * (k : G))
    (A₁ : SchurRing F H) (A₂ : SchurRing F K) :
    (mapEquiv e (A₁.tensorProd A₂)).IsASubgroup K := by
  intro g hg x hx
  have hsymm : e.symm g = (1, ⟨g, hg⟩) := e.injective (by simp [he 1 ⟨g, hg⟩])
  rw [mapEquiv_basicSet, hsymm, tensorProd_basicSet, basicSet_one] at hx
  obtain ⟨⟨h', k'⟩, hp, rfl⟩ := Finset.mem_map.mp hx
  have hh1 : h' = 1 := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
  subst hh1
  simp [he 1 k']

/-- Restricting the internal tensor product `mapEquiv e (A₁.tensorProd A₂)` to `H` recovers
`A₁`. -/
theorem restrict_left_mapEquiv_tensorProd {H K : Subgroup G} (e : H × K ≃* G)
    (he : ∀ h k, e (h, k) = (h : G) * (k : G))
    (A₁ : SchurRing F H) (A₂ : SchurRing F K)
    (hH : (mapEquiv e (A₁.tensorProd A₂)).IsASubgroup H :=
      isASubgroup_left_of_mapEquiv_tensorProd e he A₁ A₂) :
    (mapEquiv e (A₁.tensorProd A₂)).restrict hH = A₁ := by
  refine eq_of_basicSet_eq fun h ↦ Finset.ext fun h' ↦ ?_
  have hsymm : e.symm (h : G) = (h, 1) := e.injective (by simp [he h 1])
  rw [mem_restrict_basicSet_iff hH h h', mapEquiv_basicSet, hsymm, tensorProd_basicSet,
    basicSet_one]
  refine ⟨fun hx ↦ ?_, fun hx ↦ Finset.mem_map.mpr
    ⟨(h', 1), Finset.mem_product.mpr ⟨hx, Finset.mem_singleton_self 1⟩, by simp [he h' 1]⟩⟩
  obtain ⟨⟨a, b⟩, hab, hab_eq⟩ := Finset.mem_map.mp hx
  have hbinj : (a, b) = (h', 1) := e.injective (by simpa [he h' 1] using hab_eq)
  obtain ⟨rfl, _⟩ := Prod.ext_iff.mp hbinj
  exact (Finset.mem_product.mp hab).1

/-- Restricting the internal tensor product `mapEquiv e (A₁.tensorProd A₂)` to `K` recovers
`A₂`. -/
theorem restrict_right_mapEquiv_tensorProd {H K : Subgroup G} (e : H × K ≃* G)
    (he : ∀ h k, e (h, k) = (h : G) * (k : G))
    (A₁ : SchurRing F H) (A₂ : SchurRing F K)
    (hK : (mapEquiv e (A₁.tensorProd A₂)).IsASubgroup K :=
      isASubgroup_right_of_mapEquiv_tensorProd e he A₁ A₂) :
    (mapEquiv e (A₁.tensorProd A₂)).restrict hK = A₂ := by
  refine eq_of_basicSet_eq fun k ↦ Finset.ext fun k' ↦ ?_
  have hsymm : e.symm (k : G) = (1, k) := e.injective (by simp [he 1 k])
  rw [mem_restrict_basicSet_iff hK k k', mapEquiv_basicSet, hsymm, tensorProd_basicSet,
    basicSet_one]
  refine ⟨fun hx ↦ ?_, fun hx ↦ Finset.mem_map.mpr
    ⟨(1, k'), Finset.mem_product.mpr ⟨Finset.mem_singleton_self 1, hx⟩, by simp [he 1 k']⟩⟩
  obtain ⟨⟨a, b⟩, hab, hab_eq⟩ := Finset.mem_map.mp hx
  have hbinj : (a, b) = (1, k') := e.injective (by simpa [he 1 k'] using hab_eq)
  obtain ⟨_, rfl⟩ := Prod.ext_iff.mp hbinj
  exact (Finset.mem_product.mp hab).2

/-- A Schur ring `A : SchurRing F G` is a **nontrivial internal tensor product** if `G` decomposes
as an internal direct product `H × K` of nontrivial `A`-subgroups `H, K` such that `A` is
the transported tensor product of `A.restrict hH` and `A.restrict hK`. -/
@[expose]
def IsTensorProduct (A : SchurRing F G) : Prop :=
  ∃ (H K : Subgroup G) (hH : A.IsASubgroup H) (hK : A.IsASubgroup K) (e : H × K ≃* G),
    H ≠ ⊥ ∧ K ≠ ⊥ ∧ (∀ h k, e (h, k) = (h : G) * (k : G)) ∧
      A = mapEquiv e ((A.restrict hH).tensorProd (A.restrict hK))

/-- The external tensor product of two Schur rings over nontrivial groups is a nontrivial
internal tensor product. -/
theorem isTensorProduct_tensorProd [Nontrivial G₁] [Nontrivial G₂]
    (A₁ : SchurRing F G₁) (A₂ : SchurRing F G₂) :
    (tensorProd A₁ A₂).IsTensorProduct := by
  let H : Subgroup (G₁ × G₂) :=
    { carrier := { p | p.2 = 1 }
      one_mem' := rfl
      mul_mem' := fun ha hb ↦ by simp_all
      inv_mem' := fun ha ↦ by simp_all }
  let K : Subgroup (G₁ × G₂) :=
    { carrier := { p | p.1 = 1 }
      one_mem' := rfl
      mul_mem' := fun ha hb ↦ by simp_all
      inv_mem' := fun ha ↦ by simp_all }
  have hH : (tensorProd A₁ A₂).IsASubgroup H := fun p hp q hq ↦ by
    rw [tensorProd_basicSet, show p.2 = 1 from hp, A₂.basicSet_one] at hq
    exact Finset.mem_singleton.mp (Finset.mem_product.mp hq).2
  have hK : (tensorProd A₁ A₂).IsASubgroup K := fun p hp q hq ↦ by
    rw [tensorProd_basicSet, show p.1 = 1 from hp, A₁.basicSet_one] at hq
    exact Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
  have hHne : H ≠ ⊥ := by
    obtain ⟨g₁, hg₁⟩ := exists_ne (1 : G₁)
    intro hbot
    have hmem : ((g₁, (1 : G₂)) : G₁ × G₂) ∈ H := rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hg₁ (congr_arg Prod.fst hmem)
  have hKne : K ≠ ⊥ := by
    obtain ⟨g₂, hg₂⟩ := exists_ne (1 : G₂)
    intro hbot
    have hmem : (((1 : G₁), g₂) : G₁ × G₂) ∈ K := rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hg₂ (congr_arg Prod.snd hmem)
  let e : H × K ≃* G₁ × G₂ :=
    { toFun := fun (h, k) ↦ (h : G₁ × G₂) * (k : G₁ × G₂)
      invFun := fun p ↦ (⟨(p.1, 1), rfl⟩, ⟨(1, p.2), rfl⟩)
      left_inv := fun ⟨h, k⟩ ↦ by
        ext <;> simp [show h.val.2 = 1 from h.property, show k.val.1 = 1 from k.property]
      right_inv := fun p ↦ by ext <;> simp
      map_mul' := fun ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ ↦ by
        ext <;> simp [show h₁.val.2 = 1 from h₁.property, show h₂.val.2 = 1 from h₂.property,
          show k₁.val.1 = 1 from k₁.property, show k₂.val.1 = 1 from k₂.property] }
  refine ⟨H, K, hH, hK, e, hHne, hKne, fun _ _ ↦ rfl,
    eq_of_basicSet_eq fun p ↦ Finset.ext fun q ↦ ?_⟩
  have hsymm : e.symm p = (⟨(p.1, 1), rfl⟩, ⟨(1, p.2), rfl⟩) := rfl
  have hmemH : ∀ x : H, x ∈ ((tensorProd A₁ A₂).restrict hH).basicSet ⟨(p.1, 1), rfl⟩ ↔
      x.val.1 ∈ A₁.basicSet p.1 := fun x ↦ by
    rw [mem_restrict_basicSet_iff hH ⟨(p.1, 1), rfl⟩ x, tensorProd_basicSet, A₂.basicSet_one,
      Finset.mem_product, Finset.mem_singleton]
    exact and_iff_left x.property
  have hmemK : ∀ y : K, y ∈ ((tensorProd A₁ A₂).restrict hK).basicSet ⟨(1, p.2), rfl⟩ ↔
      y.val.2 ∈ A₂.basicSet p.2 := fun y ↦ by
    rw [mem_restrict_basicSet_iff hK ⟨(1, p.2), rfl⟩ y, tensorProd_basicSet, A₁.basicSet_one,
      Finset.mem_product, Finset.mem_singleton]
    exact and_iff_right y.property
  rw [tensorProd_basicSet, mapEquiv_basicSet, Finset.mem_map_equiv, hsymm, tensorProd_basicSet,
    Finset.mem_product, Finset.mem_product, hmemH, hmemK]
  rfl

/-- In an internal tensor product decomposition `(H, K, hH, hK, e)` of `A`, the cardinality of
`A.basicSet (h * k)` is the product of the cardinalities of `A.basicSet h` and `A.basicSet k`. -/
theorem card_basicSet_eq_mul_of_isTensorProduct (A : SchurRing F G)
    {H K : Subgroup G} (hH : A.IsASubgroup H) (hK : A.IsASubgroup K)
    (e : H × K ≃* G) (he : ∀ h k, e (h, k) = (h : G) * (k : G))
    (hA : A = mapEquiv e ((A.restrict hH).tensorProd (A.restrict hK)))
    (h : H) (k : K) :
    (A.basicSet ((h : G) * (k : G))).card =
      (A.basicSet (h : G)).card * (A.basicSet (k : G)).card := by
  have h1 : ((A.restrict hH).basicSet h).card = (A.basicSet (h : G)).card := by
    rw [← A.restrict_basicSet hH h, Finset.card_map]
  have h2 : ((A.restrict hK).basicSet k).card = (A.basicSet (k : G)).card := by
    rw [← A.restrict_basicSet hK k, Finset.card_map]
  rw [← h1, ← h2, ← he h k]
  conv_lhs => rw [hA]
  rw [mapEquiv_basicSet, e.symm_apply_apply, tensorProd_basicSet, Finset.card_map,
    Finset.card_product]

end TensorProd

/-! ### Orbit Schur rings and the symmetric Schur ring -/

section Orbit

variable (F : Type*) [Field F] {G : Type*} [Group G]

private noncomputable def orbitFinset (K : Subgroup (MulAut G)) [Finite K] (g : G) : Finset G :=
  (Set.finite_range (fun σ : K ↦ σ.val g)).toFinset

private lemma mem_orbitFinset {K : Subgroup (MulAut G)} [Finite K] {g h : G} :
    h ∈ orbitFinset K g ↔ ∃ σ ∈ K, σ g = h := by
  simp [orbitFinset, Set.Finite.mem_toFinset, Set.mem_range, Subtype.exists]

private lemma orbitFinset_pairwiseDisjoint (K : Subgroup (MulAut G)) [Finite K] :
    (Set.range (orbitFinset K)).PairwiseDisjoint (fun D ↦ (D : Set G)) := by
  rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨σ₁, hσ₁, rfl⟩ := mem_orbitFinset.mp (Finset.mem_coe.mp hx₁)
  obtain ⟨σ₂, hσ₂, hx₂'⟩ := mem_orbitFinset.mp (Finset.mem_coe.mp hx₂)
  apply hne
  ext y
  rw [mem_orbitFinset, mem_orbitFinset]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨τ * σ₁⁻¹ * σ₂, K.mul_mem (K.mul_mem hτ (K.inv_mem hσ₁)) hσ₂, ?_⟩
    simp [hx₂']
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨τ * σ₂⁻¹ * σ₁, K.mul_mem (K.mul_mem hτ (K.inv_mem hσ₂)) hσ₁, ?_⟩
    have hσ₂' : σ₂⁻¹ (σ₁ g₁) = g₂ := by rw [← hx₂']; simp
    simp [hσ₂']

private lemma mem_orbitFinset_self (K : Subgroup (MulAut G)) [Finite K] (g : G) :
    g ∈ orbitFinset K g :=
  mem_orbitFinset.mpr ⟨1, K.one_mem, rfl⟩

private lemma mapDomain_orbitFinset (K : Subgroup (MulAut G)) [Finite K]
    {σ : MulAut G} (hσ : σ ∈ K) (g : G) :
    MonoidAlgebra.mapDomain σ (simpleQuantity F (orbitFinset K g)) =
      simpleQuantity F (orbitFinset K g) := by
  classical
  ext x
  change (MonoidAlgebra.domCongr F F σ (simpleQuantity F (orbitFinset K g))).coeff x = _
  rw [MonoidAlgebra.coeff_domCongr, coeff_simpleQuantity, coeff_simpleQuantity]
  have hiff : σ.symm x ∈ orbitFinset K g ↔ x ∈ orbitFinset K g := by
    rw [mem_orbitFinset, mem_orbitFinset]
    constructor
    · rintro ⟨τ, hτ, hτg⟩
      exact ⟨σ * τ, K.mul_mem hσ hτ, by simp [hτg]⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨σ⁻¹ * τ, K.mul_mem (K.inv_mem hσ) hτ, by simp⟩
  simp [hiff]

private lemma mem_span_orbitFinset_of_invariant (K : Subgroup (MulAut G)) [Finite K]
    {α : MonoidAlgebra F G} (hα : ∀ σ ∈ K, MonoidAlgebra.mapDomain σ α = α) :
    α ∈ Submodule.span F (simpleQuantity F '' Set.range (orbitFinset K)) := by
  classical
  have hconst : ∀ g h : G, h ∈ orbitFinset K g → α.coeff h = α.coeff g := by
    intro g h hh
    obtain ⟨σ, hσ, rfl⟩ := mem_orbitFinset.mp hh
    have hdom : (MonoidAlgebra.domCongr F F σ α).coeff (σ g) = α.coeff (σ g) := by
      change (MonoidAlgebra.mapDomain σ α).coeff (σ g) = α.coeff (σ g)
      rw [hα σ hσ]
    rwa [MonoidAlgebra.coeff_domCongr, σ.symm_apply_apply, eq_comm] at hdom
  have hdisj := orbitFinset_pairwiseDisjoint K
  have hpart_eq : ∀ g y : G, y ∈ orbitFinset K g → orbitFinset K g = orbitFinset K y := by
    intro g y hy
    by_contra hne
    exact Set.disjoint_left.mp (hdisj ⟨g, rfl⟩ ⟨y, rfl⟩ hne) hy (mem_orbitFinset_self K y)
  let S : Finset (Finset G) := α.coeff.support.image (orbitFinset K)
  let c (O : Finset G) : F := if h : O.Nonempty then α.coeff h.choose else 0
  have hα_eq : α = ∑ O ∈ S, c O • simpleQuantity F O := by
    ext x
    rw [MonoidAlgebra.coeff_sum, sum_apply]
    simp only [MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, coeff_simpleQuantity,
      mul_ite, mul_one, mul_zero]
    by_cases hx : orbitFinset K x ∈ S
    · rw [Finset.sum_eq_single (orbitFinset K x)]
      · have hne : (orbitFinset K x).Nonempty := ⟨x, mem_orbitFinset_self K x⟩
        simp only [mem_orbitFinset_self K x, ↓reduceIte, c, hne, ↓reduceDIte]
        exact (hconst x hne.choose hne.choose_spec).symm
      · intro O hOS hOne
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hOS
        have hxO : x ∉ orbitFinset K y := fun h ↦ hOne (hpart_eq y x h)
        simp only [hxO, ↓reduceIte]
      · exact fun hnot ↦ absurd hx hnot
    · rw [Finset.sum_eq_zero]
      · by_contra hne
        exact hx (Finset.mem_image.mpr ⟨x, Finsupp.mem_support_iff.mpr hne, rfl⟩)
      · intro O hOS
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hOS
        have hxO : x ∉ orbitFinset K y := fun h ↦ hx ((hpart_eq y x h) ▸ hOS)
        simp only [hxO, ↓reduceIte]
  rw [hα_eq]
  refine Submodule.sum_mem _ fun O hOS ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hOS
  exact Submodule.subset_span ⟨orbitFinset K y, ⟨y, rfl⟩, rfl⟩

/-- The **orbit Schur ring** `F[G]^K` associated to a finite subgroup `K ≤ MulAut G`, whose
basic sets are the `K`-orbits on `G`. -/
noncomputable def orbit (K : Subgroup (MulAut G)) [Finite K] : SchurRing F G where
  basicSets := Set.range fun g : G ↦ (Set.finite_range (fun σ : K ↦ σ.val g)).toFinset
  nonempty_of_mem := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g, mem_orbitFinset_self K g⟩
  pairwiseDisjoint := by exact orbitFinset_pairwiseDisjoint K
  exists_mem_basicSets g := by
    exact ⟨orbitFinset K g, ⟨g, rfl⟩, mem_orbitFinset_self K g⟩
  one_mem_basicSets := by
    refine ⟨1, ?_⟩
    change orbitFinset K 1 = {1}
    ext x
    rw [mem_orbitFinset, Finset.mem_singleton]
    exact ⟨fun ⟨σ, _, hσ⟩ ↦ by simpa using hσ.symm, fun hx ↦ ⟨1, K.one_mem, by simp [hx]⟩⟩
  dual_mem_basicSets := by
    rintro _ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    change orbitFinset K g⁻¹ = dual (orbitFinset K g)
    ext x
    rw [mem_dual, mem_orbitFinset, mem_orbitFinset]
    exact ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨σ, hσ, by rw [← h, map_inv, inv_inv]⟩,
      fun ⟨σ, hσ, h⟩ ↦ ⟨σ, hσ, by rw [map_inv, h, inv_inv]⟩⟩
  mul_mem_span := by
    rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
    change simpleQuantity F (orbitFinset K g₁) * simpleQuantity F (orbitFinset K g₂) ∈
      Submodule.span F (simpleQuantity F '' Set.range (orbitFinset K))
    refine mem_span_orbitFinset_of_invariant F K fun σ hσ ↦ ?_
    change MonoidAlgebra.domCongr F F σ
      (simpleQuantity F (orbitFinset K g₁) * simpleQuantity F (orbitFinset K g₂)) = _
    rw [map_mul]
    change MonoidAlgebra.mapDomain σ (simpleQuantity F (orbitFinset K g₁)) *
        MonoidAlgebra.mapDomain σ (simpleQuantity F (orbitFinset K g₂)) = _
    rw [mapDomain_orbitFinset F K hσ g₁, mapDomain_orbitFinset F K hσ g₂]

/-- Characterization of the basic sets of the orbit Schur ring `orbit F K`. -/
theorem mem_orbit_basicSets (K : Subgroup (MulAut G)) [Finite K] (D : Finset G) :
    D ∈ (orbit F K).basicSets ↔ ∃ g : G, ∀ h : G, h ∈ D ↔ ∃ σ ∈ K, σ g = h := by
  change (∃ g : G, orbitFinset K g = D) ↔ _
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, fun _ ↦ mem_orbitFinset⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, Finset.ext fun h ↦ mem_orbitFinset.trans (hg h).symm⟩

/-- An element `h` belongs to the basic set of `g` in `orbit F K` iff `h` lies in the `K`-orbit
of `g`. -/
theorem mem_orbit_basicSet_iff (K : Subgroup (MulAut G)) [Finite K] (g h : G) :
    h ∈ (orbit F K).basicSet g ↔ ∃ σ ∈ K, σ g = h := by
  have hbasic : (orbit F K).basicSet g = orbitFinset K g :=
    (orbit F K).basicSet_eq_of_mem (by exact ⟨g, rfl⟩) (mem_orbitFinset_self K g)
  rw [hbasic, mem_orbitFinset]

/-- An element of `MonoidAlgebra F G` belongs to `orbit F K` iff it is fixed by every
automorphism `σ ∈ K`. -/
theorem mem_orbit_iff (K : Subgroup (MulAut G)) [Finite K] (α : MonoidAlgebra F G) :
    α ∈ orbit F K ↔ ∀ σ ∈ K, MonoidAlgebra.mapDomain σ α = α := by
  rw [(orbit F K).mem_iff_coeff_eq_basicSet]
  constructor
  · intro hα σ hσ
    ext g
    change (MonoidAlgebra.domCongr F F σ α).coeff g = α.coeff g
    rw [MonoidAlgebra.coeff_domCongr]
    exact hα g (σ.symm g) ((mem_orbit_basicSet_iff F K g (σ.symm g)).mpr
      ⟨σ⁻¹, K.inv_mem hσ, MulAut.inv_apply G σ g⟩)
  · intro hα g h hh
    obtain ⟨σ, hσ, rfl⟩ := (mem_orbit_basicSet_iff F K g h).mp hh
    have hdom : (MonoidAlgebra.domCongr F F σ α).coeff (σ g) = α.coeff (σ g) := by
      change (MonoidAlgebra.mapDomain σ α).coeff (σ g) = α.coeff (σ g)
      rw [hα σ hσ]
    rwa [MonoidAlgebra.coeff_domCongr, σ.symm_apply_apply, eq_comm] at hdom

variable (G) in
/-- The orbit Schur ring of the trivial subgroup `⊥ ≤ MulAut G` is the discrete Schur ring. -/
@[simp]
theorem orbit_bot : orbit F (⊥ : Subgroup (MulAut G)) = discrete F G := by
  refine eq_of_basicSet_eq fun g ↦ ?_
  ext h
  rw [mem_orbit_basicSet_iff, discrete_basicSet, Finset.mem_singleton]
  exact ⟨fun ⟨σ, hσ, hσg⟩ ↦ by rw [Subgroup.mem_bot.mp hσ, MulAut.one_apply] at hσg; exact hσg.symm,
    fun hh ↦ ⟨1, Subgroup.one_mem _, by simp [hh]⟩⟩

end Orbit

/-- A Schur ring `A : SchurRing F G` is an **orbit Schur ring** if `A = orbit F K` for some
finite subgroup `K ≤ MulAut G`. -/
@[expose]
def IsOrbit {F G : Type*} [Field F] [Group G] (A : SchurRing F G) : Prop :=
  ∃ (K : Subgroup (MulAut G)) (_ : Finite K), A = orbit F K

/-- Every `orbit F K` is an orbit Schur ring. -/
theorem isOrbit_orbit (F : Type*) [Field F] {G : Type*} [Group G]
    (K : Subgroup (MulAut G)) [Finite K] : (orbit F K).IsOrbit :=
  ⟨K, ‹_›, rfl⟩

/-- The discrete Schur ring `discrete F G` is an orbit Schur ring. -/
theorem isOrbit_discrete (F G : Type*) [Field F] [Group G] : (discrete F G).IsOrbit :=
  ⟨⊥, inferInstance, (orbit_bot F G).symm⟩

section InvAut

variable (G : Type*) [CommGroup G]

/-- The inversion automorphism `g ↦ g⁻¹` on a commutative group `G`. -/
@[expose]
def invAut : MulAut G :=
  MulEquiv.inv G

/-- Definitional unfolding of `SchurRing.invAut`. -/
theorem invAut_def : invAut G = MulEquiv.inv G := rfl

@[simp]
theorem invAut_apply (g : G) : invAut G g = g⁻¹ := rfl

@[simp]
theorem invAut_sq : invAut G * invAut G = 1 := by
  ext g; simp

/-- The subgroup of `MulAut G` generated by the inversion automorphism `invAut G`. -/
@[expose]
def invAutSubgroup : Subgroup (MulAut G) :=
  Subgroup.zpowers (invAut G)

private lemma invAut_zpow_eq (k : ℤ) : (invAut G) ^ k = 1 ∨ (invAut G) ^ k = invAut G := by
  have hsq : (invAut G) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, invAut_sq]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    rw [← two_mul, zpow_mul, hsq, one_zpow]
  · right
    rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]

variable {G} in
/-- Membership in `invAutSubgroup G`: every element is either `1` or `invAut G`. -/
theorem mem_invAutSubgroup_iff (σ : MulAut G) :
    σ ∈ invAutSubgroup G ↔ σ = 1 ∨ σ = invAut G := by
  rw [invAutSubgroup, Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ invAut_zpow_eq G k, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨0, zpow_zero _⟩
  · exact ⟨1, zpow_one _⟩

/-- `invAutSubgroup G` is finite (of cardinality dividing `2`). -/
instance instFiniteInvAutSubgroup : Finite (invAutSubgroup G) := by
  have hfin : ({1, invAut G} : Set (MulAut G)).Finite :=
    (Set.finite_singleton (invAut G)).insert 1
  have hcoe : (invAutSubgroup G : Set (MulAut G)) = {1, invAut G} := by
    ext σ
    exact mem_invAutSubgroup_iff σ
  rw [← hcoe] at hfin
  exact hfin.to_subtype

end InvAut

section Symmetric

variable (F G : Type*) [Field F] [CommGroup G]

/-- The **symmetric Schur ring** `F[G]^±` over a commutative group `G`, defined as the orbit
Schur ring of `{1, invAut G}`. -/
@[expose]
noncomputable def symmetric : SchurRing F G :=
  orbit F (invAutSubgroup G)

/-- Definitional unfolding of `SchurRing.symmetric`. -/
theorem symmetric_def : symmetric F G = orbit F (invAutSubgroup G) := rfl

variable {G} in
/-- An element `h` belongs to `(symmetric F G).basicSet g` iff `h = g` or `h = g⁻¹`. -/
theorem mem_symmetric_basicSet_iff (g h : G) :
    h ∈ (symmetric F G).basicSet g ↔ h = g ∨ h = g⁻¹ := by
  rw [symmetric, mem_orbit_basicSet_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rcases (mem_invAutSubgroup_iff σ).mp hσ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨1, (invAutSubgroup G).one_mem, rfl⟩
    · exact ⟨invAut G, (mem_invAutSubgroup_iff (invAut G)).mpr (Or.inr rfl), rfl⟩

variable {G} in
@[simp]
theorem symmetric_basicSet [DecidableEq G] (g : G) :
    (symmetric F G).basicSet g = {g, g⁻¹} := by
  ext h
  simp [mem_symmetric_basicSet_iff]

/-- Every symmetric Schur ring is an orbit Schur ring. -/
theorem isOrbit_symmetric : (symmetric F G).IsOrbit :=
  isOrbit_orbit F (invAutSubgroup G)

end Symmetric

/-! ### Wedge products and traditional Schur rings -/

section WedgeAndTraditional

variable {F G : Type*} [Field F] [Group G]

/-- A pair `(K, H)` of subgroups of `G` forms a **wedge decomposition** of a Schur ring `A` if
`⊥ < K ≤ H < ⊤`, `K` is normal in `G`, `K` and `H` are `A`-subgroups, and every basic set outside
`H` is a union of `K`-cosets. -/
@[expose]
def IsWedgeDecomposition (A : SchurRing F G) (K H : Subgroup G) : Prop :=
  K ≠ ⊥ ∧ K ≤ H ∧ H ≠ ⊤ ∧ K.Normal ∧ A.IsASubgroup K ∧ A.IsASubgroup H ∧
    ∀ g : G, g ∉ H → ∀ k ∈ K, g * k ∈ A.basicSet g

/-- Definitional unfolding of `SchurRing.IsWedgeDecomposition`. -/
theorem isWedgeDecomposition_def (A : SchurRing F G) (K H : Subgroup G) :
    A.IsWedgeDecomposition K H =
      (K ≠ ⊥ ∧ K ≤ H ∧ H ≠ ⊤ ∧ K.Normal ∧ A.IsASubgroup K ∧ A.IsASubgroup H ∧
        ∀ g : G, g ∉ H → ∀ k ∈ K, g * k ∈ A.basicSet g) :=
  rfl

/-- A Schur ring `A` is a **wedge product** if it admits a wedge decomposition `(K, H)`. -/
@[expose]
def IsWedgeProduct (A : SchurRing F G) : Prop :=
  ∃ K H : Subgroup G, A.IsWedgeDecomposition K H

/-- Definitional unfolding of `SchurRing.IsWedgeProduct`. -/
theorem isWedgeProduct_def (A : SchurRing F G) :
    A.IsWedgeProduct = ∃ K H : Subgroup G, A.IsWedgeDecomposition K H :=
  rfl

/-- In a wedge decomposition `(K, H)` of `A`, the kernel `K` is finite. -/
theorem finite_of_isWedgeDecomposition (A : SchurRing F G) {K H : Subgroup G}
    (hW : A.IsWedgeDecomposition K H) : Finite K := by
  have hg : ∃ g : G, g ∉ H := by
    by_contra hall
    push Not at hall
    exact hW.2.2.1 (_root_.eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨g, hgH⟩ := hg
  let f : K → (A.basicSet g : Set G) := fun k ↦ ⟨g * k.val, hW.2.2.2.2.2.2 g hgH k.val k.property⟩
  have hf : Function.Injective f := fun k₁ k₂ heq ↦
    Subtype.ext (mul_left_cancel (congr_arg Subtype.val heq))
  exact Finite.of_injective f hf

/-- In a wedge decomposition `(K, H)` of `A`, `Nat.card K ≤ D.card` for every basic set `D` not
contained in `H`. -/
theorem natCard_le_card_of_isWedgeDecomposition (A : SchurRing F G) {K H : Subgroup G}
    (hW : A.IsWedgeDecomposition K H) {D : Finset G} (hD : D ∈ A.basicSets)
    (hnot : ¬ (D : Set G) ⊆ H) : Nat.card K ≤ D.card := by
  have : Finite K := finite_of_isWedgeDecomposition A hW
  obtain ⟨g, hgD, hgH⟩ := Set.not_subset.mp hnot
  have hDeq : A.basicSet g = D := A.basicSet_eq_of_mem hD hgD
  let f : K → D := fun k ↦ ⟨g * k.val, hDeq ▸ hW.2.2.2.2.2.2 g hgH k.val k.property⟩
  have hf : Function.Injective f := fun k₁ k₂ heq ↦
    Subtype.ext (mul_left_cancel (congr_arg Subtype.val heq))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f hf

/-- No Schur ring over a torsion-free group (one with no nontrivial elements of finite order) is a
wedge product. -/
theorem not_isWedgeProduct_of_torsionFree (A : SchurRing F G)
    (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) : ¬ A.IsWedgeProduct := by
  rintro ⟨K, H, hW⟩
  have : Finite K := finite_of_isWedgeDecomposition A hW
  obtain ⟨k, hk⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hW.1
  exact htf k.val (fun h1 ↦ hk (Subtype.ext h1)) (K.subtype.isOfFinOrder (isOfFinOrder_of_finite k))

/-- No Schur ring over an `IsMulTorsionFree` group is a wedge product. -/
theorem not_isWedgeProduct_of_isMulTorsionFree [IsMulTorsionFree G] (A : SchurRing F G) :
    ¬ A.IsWedgeProduct :=
  A.not_isWedgeProduct_of_torsionFree fun _ ↦ not_isOfFinOrder_of_isMulTorsionFree

/-- A Schur ring `A` is **traditional** if it is trivial, an orbit Schur ring, a nontrivial
internal tensor product, or a wedge product. -/
@[expose]
def IsTraditional (A : SchurRing F G) : Prop :=
  A.IsTrivial ∨ A.IsOrbit ∨ A.IsTensorProduct ∨ A.IsWedgeProduct

/-- Definitional unfolding of `SchurRing.IsTraditional`. -/
theorem isTraditional_def (A : SchurRing F G) :
    A.IsTraditional = (A.IsTrivial ∨ A.IsOrbit ∨ A.IsTensorProduct ∨ A.IsWedgeProduct) :=
  rfl

/-- Every wedge-product Schur ring is traditional. -/
theorem isTraditional_of_isWedgeProduct {A : SchurRing F G} (hA : A.IsWedgeProduct) :
    A.IsTraditional :=
  Or.inr (Or.inr (Or.inr hA))

/-- Over a nontrivial torsion-free group, a Schur ring is traditional iff it is either an orbit
Schur ring or a nontrivial internal tensor product. -/
theorem isTraditional_iff_of_torsionFree [Nontrivial G] (A : SchurRing F G)
    (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) :
    A.IsTraditional ↔ A.IsOrbit ∨ A.IsTensorProduct := by
  have : Infinite G := ⟨fun _ ↦ by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact htf g hg (isOfFinOrder_of_finite g)⟩
  have hnot_triv : ¬ A.IsTrivial := A.not_isTrivial_of_infinite
  have hnot_wedge : ¬ A.IsWedgeProduct := A.not_isWedgeProduct_of_torsionFree htf
  simp [IsTraditional, hnot_triv, hnot_wedge]

/-- Over a nontrivial `IsMulTorsionFree` group, a Schur ring is traditional iff it is either an
orbit Schur ring or a nontrivial internal tensor product. -/
theorem isTraditional_iff_of_isMulTorsionFree [Nontrivial G] [IsMulTorsionFree G]
    (A : SchurRing F G) : A.IsTraditional ↔ A.IsOrbit ∨ A.IsTensorProduct :=
  A.isTraditional_iff_of_torsionFree fun _ ↦ not_isOfFinOrder_of_isMulTorsionFree

end WedgeAndTraditional

/-- Every discrete Schur ring is traditional. -/
theorem isTraditional_discrete (F G : Type*) [Field F] [Group G] :
    (discrete F G).IsTraditional :=
  Or.inr (Or.inl (isOrbit_discrete F G))

/-- Every trivial Schur ring over a finite group is traditional. -/
theorem isTraditional_trivial (F G : Type*) [Field F] [Group G] [Finite G] :
    (trivial F G).IsTraditional :=
  Or.inl (isTrivial_trivial F G)

/-- Every orbit Schur ring is traditional. -/
theorem isTraditional_orbit (F : Type*) [Field F] {G : Type*} [Group G]
    (K : Subgroup (MulAut G)) [Finite K] : (orbit F K).IsTraditional :=
  Or.inr (Or.inl (isOrbit_orbit F K))

/-- Every symmetric Schur ring over a commutative group is traditional. -/
theorem isTraditional_symmetric (F G : Type*) [Field F] [CommGroup G] :
    (symmetric F G).IsTraditional :=
  Or.inr (Or.inl (isOrbit_symmetric F G))

/-- The external tensor product of two Schur rings over nontrivial groups is traditional. -/
theorem isTraditional_tensorProd {F G₁ G₂ : Type*} [Field F] [Group G₁] [Group G₂]
    [Nontrivial G₁] [Nontrivial G₂] (A₁ : SchurRing F G₁) (A₂ : SchurRing F G₂) :
    (tensorProd A₁ A₂).IsTraditional :=
  Or.inr (Or.inr (Or.inl (isTensorProduct_tensorProd A₁ A₂)))

end Algebra.SchurRing
