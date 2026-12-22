module

public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.GroupTheory.GeometricGroupTheory.VirtuallyFree

/-!
# Planar and Minor-Excluded Groups, Periodic Ribbons, and Babai's Contraction Theorem

This module defines planar groups, minor-excluded groups, and $K_\infty$-minor-free groups, proves
their generating-set normalization, isomorphism invariance, hierarchy, and concrete integer and
direct-product witnesses, and establishes Babai's contraction theorem via periodic ribbons and
Voronoi coset branch sets together with subgroup heredity to finitely generated subgroups:

1. **Planar, minor-excluded, and $K_\infty$-minor-free groups (`Group.IsPlanarGroup`,
   `Group.IsMinorExcludedGroup`, `Group.IsKInfMinorFreeGroup`)**: arbitrary finite generating-set
   characterizations, `MulEquiv` invariance, hierarchy
   `IsPlanarGroup → IsMinorExcludedGroup → IsKInfMinorFreeGroup → Group.FG`, finite group
   instances, `SimpleGraph.rightCayley Group.intSymmetricGenSet ≃g SimpleGraph.hasse ℤ`,
   `IsPlanarGroup (Multiplicative ℤ)`, and `¬ IsKInfMinorFreeGroup (ℕ → Multiplicative ℤ)`.
2. **Periodic ribbons and Voronoi coset branch sets (`Group.babaiCoreRadius`,
   `Group.babaiCoreBall`, `Group.babaiRibbon`, `Group.babaiRibbonGraph`, `Group.babaiCosetSet`,
   `Group.babaiCosetDist`, `Group.babaiCosetRep`, `Group.babaiBaseBranch`, `Group.babaiBranch`,
   `Group.babaiSubgroupGenSet`)**: recursive Voronoi coset representatives along shortest ribbon
   walks, connectedness of the ribbon graph and each Voronoi branch set, finiteness of the coset
   set and base branch, disjoint Voronoi partition of the ribbon, and the connected branch-set
   minor model of $\mathrm{Cay}(H, S')$ inside $\mathrm{Cay}(\Gamma, S)$.
3. **Babai's contraction theorem, sharpness, and subgroup heredity**:
   `Group.exists_cayley_isMinor_of_fg`, the sharpness counterexample on `Multiplicative ℤ` showing
   $\mathrm{Cay}(\mathbb{Z}, \{\pm 1, \pm 2\}) \npreceq_{\mathrm{m}}
   \mathrm{Cay}(\mathbb{Z}, \{\pm 1\})$, and subgroup heredity on finitely generated subgroups.

## Main declarations

* `Group.IsPlanarGroup`, `Group.IsMinorExcludedGroup`, `Group.IsKInfMinorFreeGroup`,
  `SimpleGraph.rightCayleyIntSymmetricGenSetIsoHasse`, `Group.isPlanarGroup_multiplicative_int`,
  `Group.not_isKInfMinorFreeGroup_pi_int`.
* `Group.babaiCoreRadius`, `Group.babaiCoreBall`, `Group.babaiRibbon`, `Group.babaiRibbonGraph`,
  `Group.babaiCosetSet`, `Group.babaiCosetDist`, `Group.babaiCosetRep`, `Group.babaiBaseBranch`,
  `Group.babaiBranch`, `Group.babaiSubgroupGenSet`.
* `Group.connected_babaiRibbonGraph`, `Group.isMinorModel_babaiBranch`,
  `Group.exists_cayley_isMinor_of_fg`, `Group.not_isMinor_rightCayley_intOneTwoGenSet`,
  `Group.IsPlanarGroup.subgroup`, `Group.IsMinorExcludedGroup.subgroup`,
  `Group.IsKInfMinorFreeGroup.subgroup`.
-/

public section

open scoped Pointwise

namespace Group

@[expose] section GroupMinorClasses
universe u

/-- A group $\Gamma$ is *planar* (`Group.IsPlanarGroup`) if it admits a finite symmetric generating
set $S \subseteq \Gamma$ whose Cayley graph `SimpleGraph.rightCayley S` is Wagner-planar. -/
class IsPlanarGroup (Γ : Type u) [Group Γ] : Prop where
  /-- Existence of a finite symmetric generating set with Wagner-planar Cayley graph. -/
  exists_planar_cayley : ∃ S : Set Γ, S.Finite ∧ IsSymmetricGeneratingSet S ∧
    (SimpleGraph.rightCayley S).IsWagnerPlanar

/-- Logical characterization of `Group.IsPlanarGroup`. -/
@[grind =] lemma isPlanarGroup_iff (Γ : Type u) [Group Γ] :
    IsPlanarGroup Γ ↔ ∃ S : Set Γ, S.Finite ∧ IsSymmetricGeneratingSet S ∧
      (SimpleGraph.rightCayley S).IsWagnerPlanar := ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- A group $\Gamma$ is *minor-excluded* (`Group.IsMinorExcludedGroup`) if there exist a finite
symmetric generating set $S \subseteq \Gamma$ and a finite simple graph $H$ not occurring as a
minor of `SimpleGraph.rightCayley S`. -/
class IsMinorExcludedGroup (Γ : Type u) [Group Γ] : Prop where
  /-- Existence of a finite symmetric generating set whose Cayley graph avoids a finite minor. -/
  exists_excluded_minor : ∃ (S : Set Γ) (W : Type) (_ : Finite W) (H : SimpleGraph W),
    S.Finite ∧ IsSymmetricGeneratingSet S ∧ ¬ SimpleGraph.IsMinor H (SimpleGraph.rightCayley S)

/-- Logical characterization of `Group.IsMinorExcludedGroup`. -/
@[grind =] lemma isMinorExcludedGroup_iff (Γ : Type u) [Group Γ] :
    IsMinorExcludedGroup Γ ↔ ∃ (S : Set Γ) (W : Type) (_ : Finite W) (H : SimpleGraph W),
      S.Finite ∧ IsSymmetricGeneratingSet S ∧
        ¬ SimpleGraph.IsMinor H (SimpleGraph.rightCayley S) := ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- `Group.IsMinorExcludedGroup` equivalently asserts avoidance of a simple graph on `Fin k`. -/
theorem isMinorExcludedGroup_iff_exists_fin (Γ : Type u) [Group Γ] :
    IsMinorExcludedGroup Γ ↔ ∃ (S : Set Γ) (k : ℕ) (H : SimpleGraph (Fin k)),
      S.Finite ∧ IsSymmetricGeneratingSet S ∧
        ¬ SimpleGraph.IsMinor H (SimpleGraph.rightCayley S) := by
  rw [isMinorExcludedGroup_iff]
  refine ⟨?_, fun ⟨S, k, H, hFin, hSymm, hnot⟩ ↦ ⟨S, Fin k, inferInstance, H, hFin, hSymm, hnot⟩⟩
  rintro ⟨S, W, _, H, hFin, hSymm, hnot⟩; cases nonempty_fintype W
  let e := Fintype.equivFin W; let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm
  have hiso : H ≃g H' := { toEquiv := e, map_rel_iff' := by intro a b; simp [H'] }
  exact ⟨S, Fintype.card W, H', hFin, hSymm, fun hm ↦ hnot (hiso.isMinor_congr_left.mpr hm)⟩

/-- A group $\Gamma$ is *$K_\infty$-minor-free* (`Group.IsKInfMinorFreeGroup`) if it admits a
finite symmetric generating set $S \subseteq \Gamma$ whose Cayley graph `SimpleGraph.rightCayley S`
is $K_\infty$-minor-free. -/
class IsKInfMinorFreeGroup (Γ : Type u) [Group Γ] : Prop where
  /-- Existence of a finite symmetric generating set with $K_\infty$-minor-free Cayley graph. -/
  exists_kInfMinorFree_cayley : ∃ S : Set Γ, S.Finite ∧ IsSymmetricGeneratingSet S ∧
    (SimpleGraph.rightCayley S).IsKInfMinorFree

/-- Logical characterization of `Group.IsKInfMinorFreeGroup`. -/
@[grind =] lemma isKInfMinorFreeGroup_iff (Γ : Type u) [Group Γ] :
    IsKInfMinorFreeGroup Γ ↔ ∃ S : Set Γ, S.Finite ∧ IsSymmetricGeneratingSet S ∧
      (SimpleGraph.rightCayley S).IsKInfMinorFree := ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

private lemma symm_gen_of_closure_eq_top {Γ : Type u} [Group Γ] {S : Set Γ}
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) :
    (S ∪ S⁻¹).Finite ∧ IsSymmetricGeneratingSet (S ∪ S⁻¹) :=
  ⟨hFin.union hFin.inv, ⟨by rw [Set.union_inv, inv_inv, Set.union_comm],
    eq_top_iff.mpr (hGen ▸ Subgroup.closure_mono Set.subset_union_left)⟩⟩

/-- Arbitrary-generating-set characterization of `Group.IsPlanarGroup`. -/
theorem isPlanarGroup_iff_exists_fg (Γ : Type u) [Group Γ] :
    IsPlanarGroup Γ ↔ ∃ S : Set Γ, S.Finite ∧ Subgroup.closure S = ⊤ ∧
      (SimpleGraph.rightCayley S).IsWagnerPlanar := by
  rw [isPlanarGroup_iff]
  refine ⟨fun ⟨S, hFin, hSymm, hpl⟩ ↦ ⟨S, hFin, hSymm.closure_eq_top, hpl⟩, ?_⟩
  rintro ⟨S, hFin, hGen, hpl⟩; obtain ⟨hUFin, hUSymm⟩ := symm_gen_of_closure_eq_top hFin hGen
  exact ⟨S ∪ S⁻¹, hUFin, hUSymm, by rwa [SimpleGraph.rightCayley_union_inv]⟩

/-- Arbitrary-generating-set characterization of `Group.IsMinorExcludedGroup`. -/
theorem isMinorExcludedGroup_iff_exists_fg (Γ : Type u) [Group Γ] :
    IsMinorExcludedGroup Γ ↔ ∃ (S : Set Γ) (W : Type) (_ : Finite W) (H : SimpleGraph W),
      S.Finite ∧ Subgroup.closure S = ⊤ ∧
        ¬ SimpleGraph.IsMinor H (SimpleGraph.rightCayley S) := by
  rw [isMinorExcludedGroup_iff]
  refine ⟨fun ⟨S, W, hW, H, hFin, hSymm, hnot⟩ ↦
    ⟨S, W, hW, H, hFin, hSymm.closure_eq_top, hnot⟩, ?_⟩
  rintro ⟨S, W, hW, H, hFin, hGen, hnot⟩
  obtain ⟨hUFin, hUSymm⟩ := symm_gen_of_closure_eq_top hFin hGen
  exact ⟨S ∪ S⁻¹, W, hW, H, hUFin, hUSymm, by rwa [SimpleGraph.rightCayley_union_inv]⟩

/-- Arbitrary-generating-set characterization of `Group.IsKInfMinorFreeGroup`. -/
theorem isKInfMinorFreeGroup_iff_exists_fg (Γ : Type u) [Group Γ] :
    IsKInfMinorFreeGroup Γ ↔ ∃ S : Set Γ, S.Finite ∧ Subgroup.closure S = ⊤ ∧
      (SimpleGraph.rightCayley S).IsKInfMinorFree := by
  rw [isKInfMinorFreeGroup_iff]
  refine ⟨fun ⟨S, hFin, hSymm, hk⟩ ↦ ⟨S, hFin, hSymm.closure_eq_top, hk⟩, ?_⟩
  rintro ⟨S, hFin, hGen, hk⟩; obtain ⟨hUFin, hUSymm⟩ := symm_gen_of_closure_eq_top hFin hGen
  exact ⟨S ∪ S⁻¹, hUFin, hUSymm, by rwa [SimpleGraph.rightCayley_union_inv]⟩

/-- Transfer of `Group.IsPlanarGroup` across a multiplicative isomorphism. -/
theorem IsPlanarGroup.of_mulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (φ : Γ₁ ≃* Γ₂) (h : IsPlanarGroup Γ₁) : IsPlanarGroup Γ₂ := by
  rcases h with ⟨S, hFin, hSymm, hpl⟩
  exact ⟨⟨φ '' S, hFin.image φ, hSymm.image_mulEquiv φ,
    (φ.rightCayleyIso S).isWagnerPlanar_iff.mp hpl⟩⟩

/-- Transfer of `Group.IsMinorExcludedGroup` across a multiplicative isomorphism. -/
theorem IsMinorExcludedGroup.of_mulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (φ : Γ₁ ≃* Γ₂) (h : IsMinorExcludedGroup Γ₁) : IsMinorExcludedGroup Γ₂ := by
  rcases h with ⟨S, W, hW, H, hFin, hSymm, hnot⟩
  exact ⟨⟨φ '' S, W, hW, H, hFin.image φ, hSymm.image_mulEquiv φ,
    fun hm ↦ hnot ((φ.rightCayleyIso S).isMinor_congr_right.mpr hm)⟩⟩

/-- Transfer of `Group.IsKInfMinorFreeGroup` across a multiplicative isomorphism. -/
theorem IsKInfMinorFreeGroup.of_mulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (φ : Γ₁ ≃* Γ₂) (h : IsKInfMinorFreeGroup Γ₁) : IsKInfMinorFreeGroup Γ₂ := by
  rcases h with ⟨S, hFin, hSymm, hk⟩
  exact ⟨⟨φ '' S, hFin.image φ, hSymm.image_mulEquiv φ,
    (φ.rightCayleyIso S).isKInfMinorFree_iff.mp hk⟩⟩

end GroupMinorClasses

end Group

namespace MulEquiv

/-- Invariance of `Group.IsPlanarGroup` under multiplicative group isomorphism. -/
theorem isPlanarGroup_iff {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (φ : Γ₁ ≃* Γ₂) :
    Group.IsPlanarGroup Γ₁ ↔ Group.IsPlanarGroup Γ₂ :=
  ⟨.of_mulEquiv φ, .of_mulEquiv φ.symm⟩

/-- Invariance of `Group.IsMinorExcludedGroup` under multiplicative group isomorphism. -/
theorem isMinorExcludedGroup_iff {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (φ : Γ₁ ≃* Γ₂) : Group.IsMinorExcludedGroup Γ₁ ↔ Group.IsMinorExcludedGroup Γ₂ :=
  ⟨.of_mulEquiv φ, .of_mulEquiv φ.symm⟩

/-- Invariance of `Group.IsKInfMinorFreeGroup` under multiplicative group isomorphism. -/
theorem isKInfMinorFreeGroup_iff {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (φ : Γ₁ ≃* Γ₂) : Group.IsKInfMinorFreeGroup Γ₁ ↔ Group.IsKInfMinorFreeGroup Γ₂ :=
  ⟨.of_mulEquiv φ, .of_mulEquiv φ.symm⟩

end MulEquiv

namespace Group

@[expose] section GroupMinorClasses
universe u

/-- Every planar group is minor-excluded (excluding $K_5$). -/
theorem IsPlanarGroup.isMinorExcludedGroup {Γ : Type u} [Group Γ] [h : IsPlanarGroup Γ] :
    IsMinorExcludedGroup Γ := by
  rcases h with ⟨S, hFin, hSymm, hpl⟩
  exact ⟨⟨S, Fin 5, inferInstance, SimpleGraph.completeGraph (Fin 5), hFin, hSymm,
    hpl.not_isMinor_completeGraph_fin5⟩⟩

/-- Every minor-excluded group is $K_\infty$-minor-free. -/
theorem IsMinorExcludedGroup.isKInfMinorFreeGroup {Γ : Type u} [Group Γ]
    [h : IsMinorExcludedGroup Γ] : IsKInfMinorFreeGroup Γ := by
  rcases h with ⟨S, W, _, H, hFin, hSymm, hnot⟩
  exact ⟨⟨S, hFin, hSymm, SimpleGraph.isKInfMinorFree_of_not_isMinor_of_finite hnot⟩⟩

/-- Every $K_\infty$-minor-free group is finitely generated (`Group.FG`). -/
theorem IsKInfMinorFreeGroup.fg {Γ : Type u} [Group Γ] [h : IsKInfMinorFreeGroup Γ] :
    Group.FG Γ := by
  rcases h with ⟨S, hFin, hSymm, _⟩; exact Group.fg_iff.mpr ⟨S, hSymm.closure_eq_top, hFin⟩

/-- Every finite group is minor-excluded. -/
theorem isMinorExcludedGroup_of_finite (Γ : Type u) [Group Γ] [Finite Γ] :
    IsMinorExcludedGroup Γ := by
  cases nonempty_fintype Γ
  refine (isMinorExcludedGroup_iff_exists_fin Γ).mpr ⟨Set.univ, Fintype.card Γ + 1,
    SimpleGraph.completeGraph _, Set.finite_univ, IsSymmetricGeneratingSet.univ, fun hm ↦ ?_⟩
  have hle := hm.card_le; simp only [Fintype.card_fin] at hle; omega

/-- Every finite group is $K_\infty$-minor-free. -/
theorem isKInfMinorFreeGroup_of_finite (Γ : Type u) [Group Γ] [Finite Γ] :
    IsKInfMinorFreeGroup Γ :=
  have := isMinorExcludedGroup_of_finite Γ; IsMinorExcludedGroup.isKInfMinorFreeGroup

/-- Every finite group of cardinality at most $4$ is planar. -/
theorem isPlanarGroup_of_card_le_four (Γ : Type u) [Group Γ] [Fintype Γ]
    (hcard : Fintype.card Γ ≤ 4) : IsPlanarGroup Γ :=
  ⟨⟨Set.univ, Set.finite_univ, IsSymmetricGeneratingSet.univ,
    SimpleGraph.isWagnerPlanar_of_card_le_four _ hcard⟩⟩

end GroupMinorClasses

end Group

namespace SimpleGraph

/-- Graph isomorphism between `SimpleGraph.rightCayley Group.intSymmetricGenSet` on
`Multiplicative ℤ` and the doubly infinite integer Hasse path `SimpleGraph.hasse ℤ`. -/
@[expose] def rightCayleyIntSymmetricGenSetIsoHasse :
    rightCayley Group.intSymmetricGenSet ≃g hasse ℤ where
  toEquiv := Multiplicative.toAdd
  map_rel_iff' {u v} := by
    rw [adj_hasse_int_iff,
      rightCayley_adj_of_symm Group.isSymmetricGeneratingSet_intSymmetricGenSet.inv_eq,
      Group.mem_intSymmetricGenSet]
    refine ⟨?_, ?_⟩
    · rintro (h1 | h2)
      · refine ⟨fun huv ↦ by subst huv; omega, Or.inl (Multiplicative.toAdd.injective ?_)⟩
        rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]; omega
      · refine ⟨fun huv ↦ by subst huv; omega, Or.inr (Multiplicative.toAdd.injective ?_)⟩
        rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]; omega
    · rintro ⟨_, h | h⟩ <;>
      · have h' := congrArg Multiplicative.toAdd h
        rw [toAdd_mul, toAdd_inv, toAdd_ofAdd] at h'; omega

/-- Forward evaluation of `SimpleGraph.rightCayleyIntSymmetricGenSetIsoHasse`. -/
@[simp] lemma rightCayleyIntSymmetricGenSetIsoHasse_apply (x : Multiplicative ℤ) :
    rightCayleyIntSymmetricGenSetIsoHasse x = Multiplicative.toAdd x := rfl

/-- Inverse evaluation of `SimpleGraph.rightCayleyIntSymmetricGenSetIsoHasse`. -/
@[simp] lemma rightCayleyIntSymmetricGenSetIsoHasse_symm_apply (n : ℤ) :
    rightCayleyIntSymmetricGenSetIsoHasse.symm n = Multiplicative.ofAdd n := rfl

end SimpleGraph

namespace Group

@[expose] section ConcreteGroupWitnesses

/-- The infinite cyclic group `Multiplicative ℤ` is a planar group. -/
theorem isPlanarGroup_multiplicative_int : IsPlanarGroup (Multiplicative ℤ) :=
  ⟨⟨intSymmetricGenSet, intSymmetricGenSet_finite, isSymmetricGeneratingSet_intSymmetricGenSet,
    SimpleGraph.rightCayleyIntSymmetricGenSetIsoHasse.isWagnerPlanar_iff.mpr
      SimpleGraph.isWagnerPlanar_hasse_int⟩⟩

/-- `Multiplicative ℤ` is a minor-excluded group. -/
theorem isMinorExcludedGroup_multiplicative_int : IsMinorExcludedGroup (Multiplicative ℤ) :=
  have := isPlanarGroup_multiplicative_int; IsPlanarGroup.isMinorExcludedGroup

/-- `Multiplicative ℤ` is a $K_\infty$-minor-free group. -/
theorem isKInfMinorFreeGroup_multiplicative_int : IsKInfMinorFreeGroup (Multiplicative ℤ) :=
  have := isMinorExcludedGroup_multiplicative_int; IsMinorExcludedGroup.isKInfMinorFreeGroup

/-- The uncountable direct product `ℕ → Multiplicative ℤ` is not $K_\infty$-minor-free. -/
theorem not_isKInfMinorFreeGroup_pi_int : ¬ IsKInfMinorFreeGroup (ℕ → Multiplicative ℤ) :=
  fun h ↦ not_fg_pi_multiplicative_int (@IsKInfMinorFreeGroup.fg _ _ h)

/-- The uncountable direct product `ℕ → Multiplicative ℤ` is not minor-excluded. -/
theorem not_isMinorExcludedGroup_pi_int : ¬ IsMinorExcludedGroup (ℕ → Multiplicative ℤ) :=
  fun h ↦ not_isKInfMinorFreeGroup_pi_int (@IsMinorExcludedGroup.isKInfMinorFreeGroup _ _ h)

/-- The uncountable direct product `ℕ → Multiplicative ℤ` is not planar. -/
theorem not_isPlanarGroup_pi_int : ¬ IsPlanarGroup (ℕ → Multiplicative ℤ) :=
  fun h ↦ not_isMinorExcludedGroup_pi_int (@IsPlanarGroup.isMinorExcludedGroup _ _ h)

end ConcreteGroupWitnesses

@[expose] section BabaiVoronoiInit
variable {Γ : Type*} [Group Γ]

/-- Core radius $D = \max(\{0\} \cup \{\mathrm{dist}_{\mathrm{Cay}(\Gamma, S)}(t, 1) : t \in T\})$
for a subset $S \subseteq \Gamma$ and finite subset $T \subseteq \Gamma$. -/
noncomputable def babaiCoreRadius (S : Set Γ) {T : Set Γ} (hTFin : T.Finite) : ℕ := by
  classical exact hTFin.toFinset.sup fun t ↦ (SimpleGraph.rightCayley S).dist t 1

/-- Every $t \in T$ lies within distance `babaiCoreRadius S hTFin` of $1_\Gamma$. -/
lemma dist_le_babaiCoreRadius (S : Set Γ) {T : Set Γ} (hTFin : T.Finite) {t : Γ} (ht : t ∈ T) :
    (SimpleGraph.rightCayley S).dist t 1 ≤ babaiCoreRadius S hTFin := by
  classical
  change (SimpleGraph.rightCayley S).dist t 1 ≤
    hTFin.toFinset.sup fun x ↦ (SimpleGraph.rightCayley S).dist x 1
  exact Finset.le_sup (f := fun x ↦ (SimpleGraph.rightCayley S).dist x 1)
    (hTFin.mem_toFinset.mpr ht)

/-- Core ball $K = \{g \in \Gamma : \mathrm{dist}_{\mathrm{Cay}(\Gamma, S)}(g, 1) \le D\}$. -/
def babaiCoreBall (S : Set Γ) {T : Set Γ} (hTFin : T.Finite) : Set Γ :=
  {g : Γ | (SimpleGraph.rightCayley S).dist g 1 ≤ babaiCoreRadius S hTFin}

/-- Definitional unfolding of `Group.babaiCoreBall`. -/
lemma babaiCoreBall_def (S : Set Γ) {T : Set Γ} (hTFin : T.Finite) :
    babaiCoreBall S hTFin =
      {g : Γ | (SimpleGraph.rightCayley S).dist g 1 ≤ babaiCoreRadius S hTFin} := rfl

/-- Membership characterization for `Group.babaiCoreBall`. -/
@[simp, grind =] lemma mem_babaiCoreBall_iff {S : Set Γ} {T : Set Γ} {hTFin : T.Finite} {g : Γ} :
    g ∈ babaiCoreBall S hTFin ↔
      (SimpleGraph.rightCayley S).dist g 1 ≤ babaiCoreRadius S hTFin := Iff.rfl

/-- The identity element $1_\Gamma$ belongs to `Group.babaiCoreBall S hTFin`. -/
lemma one_mem_babaiCoreBall (S : Set Γ) {T : Set Γ} (hTFin : T.Finite) :
    (1 : Γ) ∈ babaiCoreBall S hTFin := by simp

/-- Every generator $t \in T$ belongs to `Group.babaiCoreBall S hTFin`. -/
lemma subset_babaiCoreBall (S : Set Γ) {T : Set Γ} (hTFin : T.Finite) :
    T ⊆ babaiCoreBall S hTFin := fun _ ht ↦ dist_le_babaiCoreRadius S hTFin ht

/-- The $H$-periodic ribbon $W = K \cdot H \subseteq \Gamma$. -/
def babaiRibbon (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) : Set Γ :=
  babaiCoreBall S hTFin * (H : Set Γ)

/-- Definitional unfolding of `Group.babaiRibbon`. -/
lemma babaiRibbon_def (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    babaiRibbon S H hTFin = babaiCoreBall S hTFin * (H : Set Γ) := rfl

/-- Membership in `Group.babaiRibbon S H hTFin` holds iff $w = k \cdot h$ ($k \in K$, $h \in H$). -/
@[simp, grind =] lemma mem_babaiRibbon_iff {S : Set Γ} {H : Subgroup Γ} {T : Set Γ}
    {hTFin : T.Finite} {w : Γ} :
    w ∈ babaiRibbon S H hTFin ↔ ∃ k ∈ babaiCoreBall S hTFin, ∃ h ∈ H, k * h = w := Set.mem_mul

/-- The core ball $K$ is contained in the ribbon $W = K \cdot H$. -/
lemma babaiCoreBall_subset_babaiRibbon (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) : babaiCoreBall S hTFin ⊆ babaiRibbon S H hTFin :=
  fun k hk ↦ ⟨k, hk, 1, H.one_mem, mul_one k⟩

/-- Every element of $H$ belongs to the ribbon $W = K \cdot H$. -/
lemma coe_subset_babaiRibbon (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    (H : Set Γ) ⊆ babaiRibbon S H hTFin :=
  fun h hh ↦ ⟨1, one_mem_babaiCoreBall S hTFin, h, hh, one_mul h⟩

/-- The basepoint $1_\Gamma$ belongs to `Group.babaiRibbon S H hTFin`. -/
lemma one_mem_babaiRibbon (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    (1 : Γ) ∈ babaiRibbon S H hTFin := coe_subset_babaiRibbon S H hTFin H.one_mem

/-- Right multiplication by any $h \in H$ preserves `Group.babaiRibbon S H hTFin`. -/
lemma mul_mem_babaiRibbon {S : Set Γ} {H : Subgroup Γ} {T : Set Γ} {hTFin : T.Finite}
    {w : Γ} (hw : w ∈ babaiRibbon S H hTFin) {h : Γ} (hh : h ∈ H) :
    w * h ∈ babaiRibbon S H hTFin := by
  rcases mem_babaiRibbon_iff.mp hw with ⟨k, hk, h₀, hh₀, rfl⟩
  exact ⟨k, hk, h₀ * h, H.mul_mem hh₀ hh, (mul_assoc k h₀ h).symm⟩

/-- Induced ribbon graph $\mathcal{G} = \mathrm{Cay}(\Gamma, S)[W]$ on $W = K \cdot H$. -/
def babaiRibbonGraph (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    SimpleGraph (babaiRibbon S H hTFin) :=
  (SimpleGraph.rightCayley S).induce (babaiRibbon S H hTFin)

/-- Definitional unfolding of `Group.babaiRibbonGraph`. -/
lemma babaiRibbonGraph_def (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    babaiRibbonGraph S H hTFin = (SimpleGraph.rightCayley S).induce (babaiRibbon S H hTFin) := rfl

/-- Adjacency in `Group.babaiRibbonGraph` is adjacency in `SimpleGraph.rightCayley S`. -/
@[simp, grind =] lemma babaiRibbonGraph_adj {S : Set Γ} {H : Subgroup Γ} {T : Set Γ}
    {hTFin : T.Finite} {u v : babaiRibbon S H hTFin} :
    (babaiRibbonGraph S H hTFin).Adj u v ↔ (SimpleGraph.rightCayley S).Adj u.val v.val := Iff.rfl

/-- Basepoint $w_0 = \langle 1_\Gamma, \dots \rangle$ of `Group.babaiRibbonGraph`. -/
def babaiRibbonBasepoint (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    babaiRibbon S H hTFin := ⟨1, one_mem_babaiRibbon S H hTFin⟩

/-- Underlying group element of `Group.babaiRibbonBasepoint` is $1_\Gamma$. -/
@[simp] lemma coe_babaiRibbonBasepoint (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) : (babaiRibbonBasepoint S H hTFin : Γ) = 1 := rfl

/-- Right multiplication by $h \in H$ as a graph automorphism of `Group.babaiRibbonGraph`. -/
def babaiRibbonMulRightIso (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) (h : H) :
    babaiRibbonGraph S H hTFin ≃g babaiRibbonGraph S H hTFin where
  toFun u := ⟨u.val * h.val, mul_mem_babaiRibbon u.property h.property⟩
  invFun u := ⟨u.val * (h.val)⁻¹, mul_mem_babaiRibbon u.property (H.inv_mem h.property)⟩
  left_inv u := Subtype.ext (mul_inv_cancel_right u.val h.val)
  right_inv u := Subtype.ext (inv_mul_cancel_right u.val h.val)
  map_rel_iff' {u v} := SimpleGraph.rightCayley_adj_mul_right S h.val u.val v.val

/-- Underlying element of `babaiRibbonMulRightIso S H hTFin h u` is `u * h`. -/
@[simp] lemma coe_babaiRibbonMulRightIso_apply (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) (h : H) (u : babaiRibbon S H hTFin) :
    ((babaiRibbonMulRightIso S H hTFin h u : babaiRibbon S H hTFin) : Γ) = u.val * h.val := rfl

/-- Set $Q = \{w H : w \in W\} \subseteq \Gamma / H$ of left cosets meeting the ribbon $W$. -/
def babaiCosetSet (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) : Set (Γ ⧸ H) :=
  (fun w : babaiRibbon S H hTFin ↦ (w.val : Γ ⧸ H)) '' Set.univ

/-- Definitional unfolding of `Group.babaiCosetSet`. -/
lemma babaiCosetSet_def (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    babaiCosetSet S H hTFin = (fun w : babaiRibbon S H hTFin ↦ (w.val : Γ ⧸ H)) '' Set.univ := rfl

/-- Membership characterization for `Group.babaiCosetSet`. -/
@[simp, grind =] lemma mem_babaiCosetSet_iff {S : Set Γ} {H : Subgroup Γ} {T : Set Γ}
    {hTFin : T.Finite} {q : Γ ⧸ H} :
    q ∈ babaiCosetSet S H hTFin ↔ ∃ w : babaiRibbon S H hTFin, (w.val : Γ ⧸ H) = q := by
  simp [babaiCosetSet_def]

/-- Every left coset in $Q$ has a representative inside the core ball $K$. -/
theorem babaiCosetSet_eq_image_coreBall (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) :
    babaiCosetSet S H hTFin = QuotientGroup.mk '' babaiCoreBall S hTFin := by
  ext q; simp only [mem_babaiCosetSet_iff, Set.mem_image]; constructor
  · rintro ⟨⟨w, hw⟩, rfl⟩; rcases mem_babaiRibbon_iff.mp hw with ⟨k, hk, h, hh, rfl⟩
    exact ⟨k, hk, QuotientGroup.eq.mpr (by simpa using hh)⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, babaiCoreBall_subset_babaiRibbon S H hTFin hk⟩, rfl⟩

/-- When $S \subseteq \Gamma$ is a finite symmetric generating set, the coset set $Q$ is finite. -/
theorem finite_babaiCosetSet {S : Set Γ} (hS : IsSymmetricGeneratingSet S) (hSFin : S.Finite)
    (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    (babaiCosetSet S H hTFin).Finite := by
  rw [babaiCosetSet_eq_image_coreBall]
  exact (SimpleGraph.finite_closedBall_rightCayley hS hSFin (babaiCoreRadius S hTFin)).image _

/-- Ribbon coset distance $\delta(q) = \min \{\mathrm{dist}_{\mathcal{G}}(w, w_0) : w \in W,
w H = q\} \in \mathbb{N}$ for $q \in Q$. -/
noncomputable def babaiCosetDist {S : Set Γ} {H : Subgroup Γ} {T : Set Γ} {hTFin : T.Finite}
    (q : babaiCosetSet S H hTFin) : ℕ :=
  sInf {d : ℕ | ∃ w : babaiRibbon S H hTFin, (w.val : Γ ⧸ H) = q.val ∧
    (babaiRibbonGraph S H hTFin).dist w (babaiRibbonBasepoint S H hTFin) = d}

/-- Definitional unfolding of `Group.babaiCosetDist`. -/
lemma babaiCosetDist_def {S : Set Γ} {H : Subgroup Γ} {T : Set Γ} {hTFin : T.Finite}
    (q : babaiCosetSet S H hTFin) :
    babaiCosetDist q = sInf {d : ℕ | ∃ w : babaiRibbon S H hTFin, (w.val : Γ ⧸ H) = q.val ∧
      (babaiRibbonGraph S H hTFin).dist w (babaiRibbonBasepoint S H hTFin) = d} := rfl

/-- Lower bound $\delta(q) \le \mathrm{dist}_{\mathcal{G}}(w, w_0)$ whenever $w H = q$. -/
lemma babaiCosetDist_le {S : Set Γ} {H : Subgroup Γ} {T : Set Γ} {hTFin : T.Finite}
    {q : babaiCosetSet S H hTFin} {w : babaiRibbon S H hTFin} (hw : (w.val : Γ ⧸ H) = q.val) :
    babaiCosetDist q ≤
      (babaiRibbonGraph S H hTFin).dist w (babaiRibbonBasepoint S H hTFin) :=
  Nat.sInf_le ⟨w, hw, rfl⟩

/-- Existence of a ribbon element $w \in W$ attaining $\delta(q)$. -/
theorem exists_dist_eq_babaiCosetDist {S : Set Γ} {H : Subgroup Γ} {T : Set Γ} {hTFin : T.Finite}
    (q : babaiCosetSet S H hTFin) :
    ∃ w : babaiRibbon S H hTFin, (w.val : Γ ⧸ H) = q.val ∧
      (babaiRibbonGraph S H hTFin).dist w (babaiRibbonBasepoint S H hTFin) =
        babaiCosetDist q := by
  obtain ⟨w₀, hw₀⟩ := mem_babaiCosetSet_iff.mp q.property
  exact Nat.sInf_mem (s := {d : ℕ | ∃ w : babaiRibbon S H hTFin, (w.val : Γ ⧸ H) = q.val ∧
    (babaiRibbonGraph S H hTFin).dist w (babaiRibbonBasepoint S H hTFin) = d}) ⟨_, w₀, hw₀, rfl⟩

private lemma reachable_babaiRibbonGraph_of_mem_coreBall {S : Set Γ}
    (hS : IsSymmetricGeneratingSet S) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite)
    {k : Γ} (hk : k ∈ babaiCoreBall S hTFin) (h : H) :
    (babaiRibbonGraph S H hTFin).Reachable
      ⟨h.val, coe_subset_babaiRibbon S H hTFin h.property⟩
      ⟨k * h.val, ⟨k, hk, h.val, h.property, rfl⟩⟩ := by
  obtain ⟨p, hp⟩ := (SimpleGraph.connected_rightCayley hS).exists_walk_length_eq_dist 1 k
  have hsupp : ∀ x ∈ p.support, x ∈ babaiCoreBall S hTFin := fun x hx ↦ by
    obtain ⟨p₁, _, hp_eq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hx
    have hlen₁ : p₁.length ≤ p.length := by
      rw [hp_eq, SimpleGraph.Walk.length_append]; exact Nat.le_add_right _ _
    rw [mem_babaiCoreBall_iff, SimpleGraph.dist_comm]
    exact (SimpleGraph.dist_le p₁).trans (hlen₁.trans (hp.le.trans
      (by simpa only [SimpleGraph.dist_comm] using mem_babaiCoreBall_iff.mp hk)))
  let pW : (babaiRibbonGraph S H hTFin).Walk (babaiRibbonBasepoint S H hTFin)
      ⟨k, babaiCoreBall_subset_babaiRibbon S H hTFin hk⟩ :=
    p.induce (babaiRibbon S H hTFin) fun x hx ↦
      babaiCoreBall_subset_babaiRibbon S H hTFin (hsupp x hx)
  exact ⟨(pW.map (babaiRibbonMulRightIso S H hTFin h).toHom).copy (Subtype.ext (one_mul h.val)) rfl⟩

/-- When $S$ is a symmetric generating set of $\Gamma$ and $\langle T \rangle = H$, the ribbon
graph `Group.babaiRibbonGraph S H hTFin` is connected. -/
theorem connected_babaiRibbonGraph {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    {H : Subgroup Γ} {T : Set Γ} (hTFin : T.Finite) (hTGen : Subgroup.closure T = H) :
    (babaiRibbonGraph S H hTFin).Connected := by
  rw [SimpleGraph.connected_iff]; refine ⟨?_, ⟨babaiRibbonBasepoint S H hTFin⟩⟩
  suffices hbase : ∀ u : babaiRibbon S H hTFin,
      (babaiRibbonGraph S H hTFin).Reachable (babaiRibbonBasepoint S H hTFin) u from
    fun u v ↦ (hbase u).symm.trans (hbase v)
  have hH_reach : ∀ g (hg : g ∈ H),
      (babaiRibbonGraph S H hTFin).Reachable (babaiRibbonBasepoint S H hTFin)
        ⟨g, coe_subset_babaiRibbon S H hTFin hg⟩ := by
    let P : Subgroup Γ :=
      { carrier := {g : Γ | ∃ hg : g ∈ H,
          (babaiRibbonGraph S H hTFin).Reachable (babaiRibbonBasepoint S H hTFin)
            ⟨g, coe_subset_babaiRibbon S H hTFin hg⟩}
        one_mem' := ⟨H.one_mem, .refl _⟩
        mul_mem' := fun {a b} ⟨ha, ⟨pa⟩⟩ ⟨hb, hrb⟩ ↦
          ⟨H.mul_mem ha hb, hrb.trans ⟨(pa.map
            (babaiRibbonMulRightIso S H hTFin ⟨b, hb⟩).toHom).copy (Subtype.ext (one_mul b)) rfl⟩⟩
        inv_mem' := fun {a} ⟨ha, ⟨pa⟩⟩ ↦
          ⟨H.inv_mem ha, ⟨(pa.reverse.map
            (babaiRibbonMulRightIso S H hTFin ⟨a⁻¹, H.inv_mem ha⟩).toHom).copy
            (Subtype.ext (mul_inv_cancel a)) (Subtype.ext (one_mul a⁻¹))⟩⟩ }
    have hTP : T ⊆ P := fun t ht ↦ by
      have htH : t ∈ H := hTGen ▸ Subgroup.subset_closure ht
      obtain ⟨p⟩ := reachable_babaiRibbonGraph_of_mem_coreBall hS H hTFin
        (subset_babaiCoreBall S hTFin ht) ⟨1, H.one_mem⟩
      exact ⟨htH, ⟨p.copy rfl (Subtype.ext (mul_one t))⟩⟩
    exact fun g hg ↦ ((hTGen ▸ (Subgroup.closure_le P).mpr hTP) hg).2
  rintro ⟨w, hw⟩; rcases mem_babaiRibbon_iff.mp hw with ⟨k, hk, h, hh, rfl⟩
  exact (hH_reach h hh).trans (reachable_babaiRibbonGraph_of_mem_coreBall hS H hTFin hk ⟨h, hh⟩)

private lemma exists_pred_coset_step {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    {H : Subgroup Γ} {T : Set Γ} (hTFin : T.Finite) (hTGen : Subgroup.closure T = H)
    {q : babaiCosetSet S H hTFin} {n : ℕ} (hd : babaiCosetDist q = n + 1) :
    ∃ q' : babaiCosetSet S H hTFin, babaiCosetDist q' = n ∧
      ∀ r' : babaiRibbon S H hTFin, (r'.val : Γ ⧸ H) = q'.val →
        (babaiRibbonGraph S H hTFin).dist r' (babaiRibbonBasepoint S H hTFin) ≤ n →
          ∃ x : babaiRibbon S H hTFin, (x.val : Γ ⧸ H) = q.val ∧
            (babaiRibbonGraph S H hTFin).dist x (babaiRibbonBasepoint S H hTFin) = n + 1 ∧
            (babaiRibbonGraph S H hTFin).Adj x r' := by
  have hconn := connected_babaiRibbonGraph hS hTFin hTGen
  obtain ⟨y, hyq, hyd⟩ := exists_dist_eq_babaiCosetDist q; rw [hd] at hyd
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist y (babaiRibbonBasepoint S H hTFin)
  rw [hyd] at hp; cases p with
  | nil => simp at hp
  | @cons _ u _ hadj_yu p_rest =>
    have hp_rest_len : p_rest.length = n := Nat.succ.inj hp
    have hu_dist : (babaiRibbonGraph S H hTFin).dist u (babaiRibbonBasepoint S H hTFin) = n := by
      apply le_antisymm (hp_rest_len ▸ SimpleGraph.dist_le p_rest)
      have htri := hconn.dist_triangle (u := y) (v := u) (w := babaiRibbonBasepoint S H hTFin)
      have hyu1 : (babaiRibbonGraph S H hTFin).dist y u ≤ 1 := SimpleGraph.dist_le hadj_yu.toWalk
      omega
    let q' : babaiCosetSet S H hTFin := ⟨(u.val : Γ ⧸ H), mem_babaiCosetSet_iff.mpr ⟨u, rfl⟩⟩
    have hq'_eq : babaiCosetDist q' = n := by
      apply le_antisymm ((babaiCosetDist_le rfl).trans_eq hu_dist)
      obtain ⟨z, hzq', hzd⟩ := exists_dist_eq_babaiCosetDist q'
      let h₀ : H := ⟨u.val⁻¹ * z.val, QuotientGroup.eq.mp hzq'.symm⟩
      let y' := babaiRibbonMulRightIso S H hTFin h₀ y
      have hy'z_adj : (babaiRibbonGraph S H hTFin).Adj y' z := by
        have hmap := (babaiRibbonMulRightIso S H hTFin h₀).map_rel_iff.mpr hadj_yu
        have huz : babaiRibbonMulRightIso S H hTFin h₀ u = z :=
          Subtype.ext (mul_inv_cancel_left u.val z.val)
        rwa [huz] at hmap
      have hy'q : (y'.val : Γ ⧸ H) = q.val := by
        rw [← hyq]; apply QuotientGroup.eq.mpr; change (y.val * h₀.val)⁻¹ * y.val ∈ H
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact H.inv_mem h₀.property
      have hle_q := hd ▸ babaiCosetDist_le hy'q
      have htri := hconn.dist_triangle (u := y') (v := z) (w := babaiRibbonBasepoint S H hTFin)
      have hy'z1 : (babaiRibbonGraph S H hTFin).dist y' z ≤ 1 :=
        SimpleGraph.dist_le hy'z_adj.toWalk
      omega
    refine ⟨q', hq'_eq, fun r' hr' hr'd ↦ ?_⟩
    let h₁ : H := ⟨u.val⁻¹ * r'.val, QuotientGroup.eq.mp hr'.symm⟩
    let x := babaiRibbonMulRightIso S H hTFin h₁ y
    have hxr'_adj : (babaiRibbonGraph S H hTFin).Adj x r' := by
      have hmap := (babaiRibbonMulRightIso S H hTFin h₁).map_rel_iff.mpr hadj_yu
      have hur'_eq : babaiRibbonMulRightIso S H hTFin h₁ u = r' :=
        Subtype.ext (mul_inv_cancel_left u.val r'.val)
      rwa [hur'_eq] at hmap
    have hxq : (x.val : Γ ⧸ H) = q.val := by
      rw [← hyq]; apply QuotientGroup.eq.mpr; change (y.val * h₁.val)⁻¹ * y.val ∈ H
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact H.inv_mem h₁.property
    refine ⟨x, hxq, le_antisymm ?_ (hd ▸ babaiCosetDist_le hxq), hxr'_adj⟩
    have htri := hconn.dist_triangle (u := x) (v := r') (w := babaiRibbonBasepoint S H hTFin)
    have hxr'1 : (babaiRibbonGraph S H hTFin).dist x r' ≤ 1 :=
      SimpleGraph.dist_le hxr'_adj.toWalk
    omega
end BabaiVoronoiInit

section BabaiCosetRep
variable {Γ : Type*} [Group Γ]

private def IsBabaiPredStep (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite)
    (n : ℕ) (r : babaiCosetSet S H hTFin → babaiRibbon S H hTFin)
    (q q' : babaiCosetSet S H hTFin) (x : babaiRibbon S H hTFin) : Prop :=
  babaiCosetDist q' = n ∧ (x.val : Γ ⧸ H) = q.val ∧
    (babaiRibbonGraph S H hTFin).dist x (babaiRibbonBasepoint S H hTFin) = n + 1 ∧
    (babaiRibbonGraph S H hTFin).Adj x (r q')

private noncomputable def babaiCosetRepAux (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) : ℕ → babaiCosetSet S H hTFin → babaiRibbon S H hTFin
  | 0, q => by
    classical
    exact if (babaiRibbonBasepoint S H hTFin : Γ ⧸ H) = q.val
      then babaiRibbonBasepoint S H hTFin
      else (exists_dist_eq_babaiCosetDist q).choose
  | n + 1, q => by
    classical
    exact if hex : ∃ q' x, IsBabaiPredStep S H hTFin n (babaiCosetRepAux S H hTFin n) q q' x
      then hex.choose_spec.choose
      else (exists_dist_eq_babaiCosetDist q).choose

private lemma babaiCosetRepAux_succ_of_exists {S : Set Γ} {H : Subgroup Γ} {T : Set Γ}
    {hTFin : T.Finite} {n : ℕ} {q : babaiCosetSet S H hTFin}
    (hex : ∃ q' x, IsBabaiPredStep S H hTFin n (babaiCosetRepAux S H hTFin n) q q' x) :
    ∃ q' : babaiCosetSet S H hTFin, babaiCosetDist q' = n ∧
      (babaiRibbonGraph S H hTFin).Adj (babaiCosetRepAux S H hTFin (n + 1) q)
        (babaiCosetRepAux S H hTFin n q') := by
  classical
  have hdef : babaiCosetRepAux S H hTFin (n + 1) q = hex.choose_spec.choose := dite_eq_left hex
  have hspec := hex.choose_spec.choose_spec
  exact ⟨hex.choose, hspec.1, hdef ▸ hspec.2.2.2⟩

/-- Recursive Voronoi coset representative $r(q) \in W$ for $q \in Q$. -/
noncomputable def babaiCosetRep {S : Set Γ} {H : Subgroup Γ} {T : Set Γ} {hTFin : T.Finite}
    (q : babaiCosetSet S H hTFin) : babaiRibbon S H hTFin :=
  babaiCosetRepAux S H hTFin (babaiCosetDist q) q

private lemma babaiCosetRep_def {S : Set Γ} {H : Subgroup Γ} {T : Set Γ} {hTFin : T.Finite}
    (q : babaiCosetSet S H hTFin) :
    babaiCosetRep q = babaiCosetRepAux S H hTFin (babaiCosetDist q) q := rfl

private lemma babaiCosetRepAux_coset_and_dist (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) :
    ∀ (n : ℕ) (q : babaiCosetSet S H hTFin), babaiCosetDist q = n →
      ((babaiCosetRepAux S H hTFin n q).val : Γ ⧸ H) = q.val ∧
        (babaiRibbonGraph S H hTFin).dist (babaiCosetRepAux S H hTFin n q)
          (babaiRibbonBasepoint S H hTFin) = n
  | 0, q, hd => by
    classical
    by_cases h0 : (babaiRibbonBasepoint S H hTFin : Γ ⧸ H) = q.val
    · rw [show babaiCosetRepAux S H hTFin 0 q = _ from ite_eq_left h0]
      exact ⟨h0, SimpleGraph.dist_self⟩
    · rw [show babaiCosetRepAux S H hTFin 0 q = _ from ite_eq_right h0]
      have hspec := (exists_dist_eq_babaiCosetDist q).choose_spec
      exact ⟨hspec.1, hspec.2.trans hd⟩
  | n + 1, q, hd => by
    classical
    by_cases hex : ∃ q' x, IsBabaiPredStep S H hTFin n (babaiCosetRepAux S H hTFin n) q q' x
    · rw [show babaiCosetRepAux S H hTFin (n + 1) q = _ from dite_eq_left hex]
      have hspec := hex.choose_spec.choose_spec; exact ⟨hspec.2.1, hspec.2.2.1⟩
    · rw [show babaiCosetRepAux S H hTFin (n + 1) q = _ from dite_eq_right hex]
      have hspec := (exists_dist_eq_babaiCosetDist q).choose_spec
      exact ⟨hspec.1, hspec.2.trans hd⟩

/-- For every $q \in Q$, `Group.babaiCosetRep q` represents the coset $q$. -/
@[simp, grind =] theorem babaiCosetRep_mk {S : Set Γ} {H : Subgroup Γ} {T : Set Γ}
    {hTFin : T.Finite} (q : babaiCosetSet S H hTFin) :
    ((babaiCosetRep q).val : Γ ⧸ H) = q.val := by
  rw [babaiCosetRep_def]
  exact (babaiCosetRepAux_coset_and_dist S H hTFin (babaiCosetDist q) q rfl).1

/-- For every $q \in Q$, `Group.babaiCosetRep q` attains the minimal coset distance $\delta(q)$ in
`Group.babaiRibbonGraph`. -/
@[simp, grind =] theorem dist_babaiCosetRep {S : Set Γ} {H : Subgroup Γ} {T : Set Γ}
    {hTFin : T.Finite} (q : babaiCosetSet S H hTFin) :
    (babaiRibbonGraph S H hTFin).dist (babaiCosetRep q) (babaiRibbonBasepoint S H hTFin) =
      babaiCosetDist q := by
  rw [babaiCosetRep_def]
  exact (babaiCosetRepAux_coset_and_dist S H hTFin (babaiCosetDist q) q rfl).2

/-- When $\delta(q) = 0$ in a connected ribbon graph, `Group.babaiCosetRep q = w_0`. -/
theorem babaiCosetRep_eq_basepoint_of_zero {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    {H : Subgroup Γ} {T : Set Γ} (hTFin : T.Finite) (hTGen : Subgroup.closure T = H)
    {q : babaiCosetSet S H hTFin} (h0 : babaiCosetDist q = 0) :
    babaiCosetRep q = babaiRibbonBasepoint S H hTFin :=
  (connected_babaiRibbonGraph hS hTFin hTGen).dist_eq_zero_iff.mp ((dist_babaiCosetRep q).trans h0)

/-- When $\delta(q) = n + 1$, there exists $q' \in Q$ with $\delta(q') = n$ such that
`Group.babaiCosetRep q` is adjacent in `Group.babaiRibbonGraph` to `Group.babaiCosetRep q'`. -/
theorem exists_adj_babaiCosetRep_of_succ {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    {H : Subgroup Γ} {T : Set Γ} (hTFin : T.Finite) (hTGen : Subgroup.closure T = H)
    {q : babaiCosetSet S H hTFin} {n : ℕ} (hd : babaiCosetDist q = n + 1) :
    ∃ q' : babaiCosetSet S H hTFin, babaiCosetDist q' = n ∧
      (babaiRibbonGraph S H hTFin).Adj (babaiCosetRep q) (babaiCosetRep q') := by
  obtain ⟨q₀, hq₀_dist, hstep⟩ := exists_pred_coset_step hS hTFin hTGen hd
  have h₀ := babaiCosetRepAux_coset_and_dist S H hTFin n q₀ hq₀_dist
  obtain ⟨x, hxq, hxd, hxadj⟩ := hstep _ h₀.1 h₀.2.le
  obtain ⟨q', hq'n, hadj⟩ := babaiCosetRepAux_succ_of_exists ⟨q₀, x, hq₀_dist, hxq, hxd, hxadj⟩
  refine ⟨q', hq'n, ?_⟩
  rwa [babaiCosetRep_def, hd, babaiCosetRep_def, hq'n]

end BabaiCosetRep

@[expose] section BabaiVoronoi
variable {Γ : Type*} [Group Γ]

/-- Base Voronoi branch $B_1 = \{r(q) : q \in Q\} \subseteq \Gamma$. -/
noncomputable def babaiBaseBranch (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) : Set Γ :=
  Set.range fun q : babaiCosetSet S H hTFin ↦ (babaiCosetRep q).val

/-- Definitional unfolding of `Group.babaiBaseBranch`. -/
lemma babaiBaseBranch_def (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    babaiBaseBranch S H hTFin =
      Set.range fun q : babaiCosetSet S H hTFin ↦ (babaiCosetRep q).val := rfl

/-- Membership characterization for `Group.babaiBaseBranch`. -/
@[simp, grind =] lemma mem_babaiBaseBranch_iff {S : Set Γ} {H : Subgroup Γ} {T : Set Γ}
    {hTFin : T.Finite} {g : Γ} :
    g ∈ babaiBaseBranch S H hTFin ↔
      ∃ q : babaiCosetSet S H hTFin, (babaiCosetRep q).val = g := Iff.rfl

/-- Every element of `Group.babaiBaseBranch` lies in `Group.babaiRibbon`. -/
lemma babaiBaseBranch_subset_babaiRibbon (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) : babaiBaseBranch S H hTFin ⊆ babaiRibbon S H hTFin := by
  rintro _ ⟨q, rfl⟩; exact (babaiCosetRep q).property

/-- When $S \subseteq \Gamma$ is a finite symmetric generating set, `Group.babaiBaseBranch` is
finite. -/
theorem finite_babaiBaseBranch {S : Set Γ} (hS : IsSymmetricGeneratingSet S) (hSFin : S.Finite)
    (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    (babaiBaseBranch S H hTFin).Finite := by
  have : Finite (babaiCosetSet S H hTFin) := (finite_babaiCosetSet hS hSFin H hTFin).to_subtype
  exact Set.finite_range _

/-- The identity element $1_\Gamma$ belongs to `Group.babaiBaseBranch`. -/
theorem one_mem_babaiBaseBranch {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    {H : Subgroup Γ} {T : Set Γ} (hTFin : T.Finite) (hTGen : Subgroup.closure T = H) :
    (1 : Γ) ∈ babaiBaseBranch S H hTFin := by
  let q₀ : babaiCosetSet S H hTFin :=
    ⟨((1 : Γ) : Γ ⧸ H), mem_babaiCosetSet_iff.mpr ⟨babaiRibbonBasepoint S H hTFin, rfl⟩⟩
  have h0 : babaiCosetDist q₀ = 0 :=
    Nat.le_zero.mp ((babaiCosetDist_le (w := babaiRibbonBasepoint S H hTFin) rfl).trans_eq
      SimpleGraph.dist_self)
  exact ⟨q₀, congrArg Subtype.val (babaiCosetRep_eq_basepoint_of_zero hS hTFin hTGen h0)⟩

/-- Translated Voronoi coset branch set $B_h = B_1 \cdot h \subseteq \Gamma$ for $h \in H$. -/
noncomputable def babaiBranch (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) (h : H) : Set Γ :=
  (· * h.val) '' babaiBaseBranch S H hTFin

/-- Definitional unfolding of `Group.babaiBranch`. -/
lemma babaiBranch_def (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) (h : H) :
    babaiBranch S H hTFin h = (· * h.val) '' babaiBaseBranch S H hTFin := rfl

/-- Membership characterization for `Group.babaiBranch`. -/
@[simp, grind =] lemma mem_babaiBranch_iff {S : Set Γ} {H : Subgroup Γ} {T : Set Γ}
    {hTFin : T.Finite} {h : H} {g : Γ} :
    g ∈ babaiBranch S H hTFin h ↔ ∃ u ∈ babaiBaseBranch S H hTFin, u * h.val = g := Iff.rfl

/-- At $h = 1_H$, `Group.babaiBranch S H hTFin 1 = Group.babaiBaseBranch S H hTFin`. -/
@[simp] lemma babaiBranch_one (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    babaiBranch S H hTFin 1 = babaiBaseBranch S H hTFin := by ext g; simp

/-- Every element $h \in H$ lies in its own Voronoi branch $B_h$. -/
theorem self_mem_babaiBranch {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    {H : Subgroup Γ} {T : Set Γ} (hTFin : T.Finite) (hTGen : Subgroup.closure T = H) (h : H) :
    h.val ∈ babaiBranch S H hTFin h :=
  ⟨1, one_mem_babaiBaseBranch hS hTFin hTGen, one_mul h.val⟩

/-- Every Voronoi branch $B_h$ ($h \in H$) is nonempty. -/
theorem nonempty_babaiBranch {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    {H : Subgroup Γ} {T : Set Γ} (hTFin : T.Finite) (hTGen : Subgroup.closure T = H) (h : H) :
    (babaiBranch S H hTFin h).Nonempty := ⟨h.val, self_mem_babaiBranch hS hTFin hTGen h⟩

/-- Every Voronoi branch $B_h$ induces a connected subgraph of `SimpleGraph.rightCayley S`. -/
theorem connected_induce_babaiBranch {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    {H : Subgroup Γ} {T : Set Γ} (hTFin : T.Finite) (hTGen : Subgroup.closure T = H) (h : H) :
    ((SimpleGraph.rightCayley S).induce (babaiBranch S H hTFin h)).Connected := by
  have h1_mem := one_mem_babaiBaseBranch hS hTFin hTGen
  have hconn1 : ((SimpleGraph.rightCayley S).induce (babaiBaseBranch S H hTFin)).Connected := by
    rw [SimpleGraph.connected_iff]; refine ⟨?_, ⟨⟨1, h1_mem⟩⟩⟩
    suffices hreach_n : ∀ (n : ℕ) (q : babaiCosetSet S H hTFin), babaiCosetDist q = n →
        ((SimpleGraph.rightCayley S).induce (babaiBaseBranch S H hTFin)).Reachable
          ⟨1, h1_mem⟩ ⟨(babaiCosetRep q).val, ⟨q, rfl⟩⟩ by
      rintro ⟨_, ⟨q₁, rfl⟩⟩ ⟨_, ⟨q₂, rfl⟩⟩
      exact (hreach_n _ q₁ rfl).symm.trans (hreach_n _ q₂ rfl)
    intro n; induction n with
    | zero =>
      intro q h0
      have hval := congrArg Subtype.val (babaiCosetRep_eq_basepoint_of_zero hS hTFin hTGen h0)
      exact (Subtype.ext hval : (⟨_, ⟨q, rfl⟩⟩ : babaiBaseBranch S H hTFin) = ⟨1, h1_mem⟩) ▸
        SimpleGraph.Reachable.refl _
    | succ n ih =>
      intro q hd
      obtain ⟨q', hq'n, hadj⟩ := exists_adj_babaiCosetRep_of_succ hS hTFin hTGen hd
      have hadjB : ((SimpleGraph.rightCayley S).induce (babaiBaseBranch S H hTFin)).Adj
          ⟨(babaiCosetRep q').val, ⟨q', rfl⟩⟩ ⟨(babaiCosetRep q).val, ⟨q, rfl⟩⟩ := hadj.symm
      exact (ih q' hq'n).trans hadjB.reachable
  let iso : (SimpleGraph.rightCayley S).induce (babaiBaseBranch S H hTFin) ≃g
      (SimpleGraph.rightCayley S).induce (babaiBranch S H hTFin h) :=
    { toFun := fun x ↦ ⟨x.val * h.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨y.val * (h.val)⁻¹, by
        rcases mem_babaiBranch_iff.mp y.property with ⟨u, hu, huy⟩; rwa [← huy,
            mul_inv_cancel_right]⟩
      left_inv := fun x ↦ Subtype.ext (mul_inv_cancel_right x.val h.val)
      right_inv := fun y ↦ Subtype.ext (inv_mul_cancel_right y.val h.val)
      map_rel_iff' := fun {a b} ↦ SimpleGraph.rightCayley_adj_mul_right S h.val a.val b.val }
  rw [SimpleGraph.connected_iff]; refine ⟨fun u v ↦ ?_, ⟨iso ⟨1, h1_mem⟩⟩⟩
  simpa using (hconn1.preconnected (iso.symm u) (iso.symm v)).map iso.toHom

/-- The family $\{B_h\}_{h \in H}$ of Voronoi coset branch sets is pairwise disjoint. -/
theorem pairwise_disjoint_babaiBranch (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    Pairwise fun h₁ h₂ : H ↦ Disjoint (babaiBranch S H hTFin h₁) (babaiBranch S H hTFin h₂) := by
  intro h₁ h₂ hne; rw [Set.disjoint_left]; rintro x hx₁ hx₂
  rcases mem_babaiBranch_iff.mp hx₁ with ⟨_, ⟨q₁, rfl⟩, rfl⟩
  rcases mem_babaiBranch_iff.mp hx₂ with ⟨_, ⟨q₂, rfl⟩, heq⟩
  have hcoset : q₁ = q₂ := by
    apply Subtype.ext; rw [← babaiCosetRep_mk q₁, ← babaiCosetRep_mk q₂, QuotientGroup.eq]
    have hmul : ((babaiCosetRep q₁).val)⁻¹ * (babaiCosetRep q₂).val = h₁.val * (h₂.val)⁻¹ := by
      apply mul_right_cancel (b := h₂.val)
      rw [inv_mul_cancel_right, mul_assoc, heq, inv_mul_cancel_left]
    rw [hmul]; exact H.mul_mem h₁.property (H.inv_mem h₂.property)
  subst hcoset; exact hne (Subtype.ext (mul_left_cancel heq.symm))

/-- Unique Voronoi branch index $\pi(w) = r(w H)^{-1} w \in H$ for $w \in W$. -/
noncomputable def babaiRibbonCoord {S : Set Γ} {H : Subgroup Γ} {T : Set Γ} {hTFin : T.Finite}
    (w : babaiRibbon S H hTFin) : H :=
  let q : babaiCosetSet S H hTFin := ⟨(w.val : Γ ⧸ H), mem_babaiCosetSet_iff.mpr ⟨w, rfl⟩⟩
  ⟨((babaiCosetRep q).val)⁻¹ * w.val, QuotientGroup.eq.mp (babaiCosetRep_mk q)⟩

/-- Every $w \in W$ belongs to `babaiBranch S H hTFin (babaiRibbonCoord w)`. -/
lemma mem_babaiBranch_babaiRibbonCoord {S : Set Γ} {H : Subgroup Γ} {T : Set Γ}
    {hTFin : T.Finite} (w : babaiRibbon S H hTFin) :
    w.val ∈ babaiBranch S H hTFin (babaiRibbonCoord w) :=
  let q : babaiCosetSet S H hTFin := ⟨(w.val : Γ ⧸ H), mem_babaiCosetSet_iff.mpr ⟨w, rfl⟩⟩
  ⟨(babaiCosetRep q).val, ⟨q, rfl⟩, mul_inv_cancel_left (babaiCosetRep q).val w.val⟩

/-- If $w \in W$ belongs to $B_h$, then `babaiRibbonCoord w = h`. -/
lemma babaiRibbonCoord_eq_of_mem {S : Set Γ} {H : Subgroup Γ} {T : Set Γ} {hTFin : T.Finite}
    (w : babaiRibbon S H hTFin) {h : H} (hw : w.val ∈ babaiBranch S H hTFin h) :
    babaiRibbonCoord w = h := by
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_babaiBranch S H hTFin hne)
    (mem_babaiBranch_babaiRibbonCoord w) hw

/-- The Voronoi branch sets $\{B_h\}_{h \in H}$ partition the periodic ribbon $W$. -/
theorem iUnion_babaiBranch_eq_babaiRibbon (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) :
    (⋃ h : H, babaiBranch S H hTFin h) = babaiRibbon S H hTFin := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun h x hx ↦ ?_) fun w hw ↦
    Set.mem_iUnion.mpr ⟨babaiRibbonCoord ⟨w, hw⟩, mem_babaiBranch_babaiRibbonCoord ⟨w, hw⟩⟩
  rcases hx with ⟨u, hu, rfl⟩
  exact mul_mem_babaiRibbon (babaiBaseBranch_subset_babaiRibbon S H hTFin hu) h.property

/-- Induced subgroup generating set $S' \subseteq H \setminus \{1_H\}$. -/
noncomputable def babaiSubgroupGenSet (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) : Set H :=
  {s : H | s ≠ 1 ∧ ∃ u ∈ babaiBaseBranch S H hTFin, ∃ v ∈ babaiBranch S H hTFin s,
    (SimpleGraph.rightCayley S).Adj u v}

/-- Definitional unfolding of `Group.babaiSubgroupGenSet`. -/
lemma babaiSubgroupGenSet_def (S : Set Γ) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    babaiSubgroupGenSet S H hTFin =
      {s : H | s ≠ 1 ∧ ∃ u ∈ babaiBaseBranch S H hTFin, ∃ v ∈ babaiBranch S H hTFin s,
        (SimpleGraph.rightCayley S).Adj u v} := rfl

/-- Membership characterization for `Group.babaiSubgroupGenSet`. -/
@[grind =] lemma mem_babaiSubgroupGenSet_iff {S : Set Γ} {H : Subgroup Γ} {T : Set Γ}
    {hTFin : T.Finite} {s : H} :
    s ∈ babaiSubgroupGenSet S H hTFin ↔
      s ≠ 1 ∧ ∃ u ∈ babaiBaseBranch S H hTFin, ∃ v ∈ babaiBranch S H hTFin s,
        (SimpleGraph.rightCayley S).Adj u v := Iff.rfl

/-- $1_H \notin S'$ holds unconditionally for `Group.babaiSubgroupGenSet`. -/
theorem one_notMem_babaiSubgroupGenSet (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) : (1 : H) ∉ babaiSubgroupGenSet S H hTFin := by
  simp [mem_babaiSubgroupGenSet_iff]

/-- Symmetry $(S')^{-1} = S'$ of `Group.babaiSubgroupGenSet`. -/
@[simp] theorem inv_babaiSubgroupGenSet (S : Set Γ) (H : Subgroup Γ) {T : Set Γ}
    (hTFin : T.Finite) : (babaiSubgroupGenSet S H hTFin)⁻¹ = babaiSubgroupGenSet S H hTFin := by
  suffices hinv_mem : ∀ {s : H}, s ∈ babaiSubgroupGenSet S H hTFin →
      s⁻¹ ∈ babaiSubgroupGenSet S H hTFin by
    ext s; exact ⟨fun hs ↦ inv_inv s ▸ hinv_mem (Set.mem_inv.mp hs),
      fun hs ↦ Set.mem_inv.mpr (hinv_mem hs)⟩
  rintro s ⟨hs1, u, huB1, v, hvBs, hadj⟩
  rcases mem_babaiBranch_iff.mp hvBs with ⟨r, hrB1, rfl⟩
  refine ⟨inv_ne_one.mpr hs1, r, hrB1, u * (s.val)⁻¹, ⟨u, huB1, rfl⟩, ?_⟩
  have htr := (SimpleGraph.rightCayley_adj_mul_right S (s.val)⁻¹ u (r * s.val)).mpr hadj
  rw [mul_inv_cancel_right] at htr; exact htr.symm

/-- Finiteness of `Group.babaiSubgroupGenSet` when $S \subseteq \Gamma$ is finite and symmetric. -/
theorem finite_babaiSubgroupGenSet {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    (hSFin : S.Finite) (H : Subgroup Γ) {T : Set Γ} (hTFin : T.Finite) :
    (babaiSubgroupGenSet S H hTFin).Finite := by
  have hB1Fin := finite_babaiBaseBranch hS hSFin H hTFin
  let Nset : Set Γ := ⋃ u ∈ babaiBaseBranch S H hTFin, (SimpleGraph.rightCayley S).neighborSet u
  have hNFin : Nset.Finite :=
    hB1Fin.biUnion fun u _ ↦ SimpleGraph.finite_neighborSet_rightCayley hSFin u
  have hprodFin : ((fun p : Γ × Γ ↦ p.1⁻¹ * p.2) '' (babaiBaseBranch S H hTFin ×ˢ Nset)).Finite :=
    (hB1Fin.prod hNFin).image _
  refine (hprodFin.preimage Subtype.val_injective.injOn).subset fun s hs ↦ ?_
  rcases hs with ⟨_, u, huB1, v, hvBs, hadj⟩
  rcases mem_babaiBranch_iff.mp hvBs with ⟨r, hrB1, rfl⟩
  exact ⟨(r, r * s.val), ⟨hrB1, Set.mem_biUnion huB1 hadj⟩, inv_mul_cancel_left r s.val⟩

/-- `Group.babaiBranch` forms a connected branch-set minor model of
`SimpleGraph.rightCayley (babaiSubgroupGenSet S H hTFin)` in `SimpleGraph.rightCayley S`. -/
theorem isMinorModel_babaiBranch {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    {H : Subgroup Γ} {T : Set Γ} (hTFin : T.Finite) (hTGen : Subgroup.closure T = H) :
    SimpleGraph.IsMinorModel (SimpleGraph.rightCayley (babaiSubgroupGenSet S H hTFin))
      (SimpleGraph.rightCayley S) (babaiBranch S H hTFin) := by
  refine ⟨nonempty_babaiBranch hS hTFin hTGen, connected_induce_babaiBranch hS hTFin hTGen,
    pairwise_disjoint_babaiBranch S H hTFin, fun h₁ h₂ hadjH ↦ ?_⟩
  rw [SimpleGraph.rightCayley_adj_of_symm (inv_babaiSubgroupGenSet S H hTFin)] at hadjH
  rcases hadjH with ⟨_, -, u, huB1, v, hvBs, hadjS⟩
  rcases mem_babaiBranch_iff.mp hvBs with ⟨r, hrB1, rfl⟩
  refine ⟨u * h₁.val, ⟨u, huB1, rfl⟩, r * h₂.val, ⟨r, hrB1, rfl⟩, ?_⟩
  have hmul : (r * (h₂ * h₁⁻¹).val) * h₁.val = r * h₂.val := by
    change r * (h₂.val * (h₁.val)⁻¹) * h₁.val = r * h₂.val; rw [mul_assoc, inv_mul_cancel_right]
  rw [← hmul]
  exact (SimpleGraph.rightCayley_adj_mul_right S h₁.val u (r * (h₂ * h₁⁻¹).val)).mpr hadjS

/-- The induced subgroup generating set $S'$ generates $H$ (`Subgroup.closure S' = ⊤`). -/
theorem closure_babaiSubgroupGenSet {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    {H : Subgroup Γ} {T : Set Γ} (hTFin : T.Finite) (hTGen : Subgroup.closure T = H) :
    Subgroup.closure (babaiSubgroupGenSet S H hTFin) = ⊤ := by
  rw [eq_top_iff]; intro h _
  have hstep : ∀ {u w : babaiRibbon S H hTFin}, (babaiRibbonGraph S H hTFin).Adj u w →
      babaiRibbonCoord w * (babaiRibbonCoord u)⁻¹ ∈
        Subgroup.closure (babaiSubgroupGenSet S H hTFin) := fun {u w} hadj ↦ by
    by_cases heq : babaiRibbonCoord w = babaiRibbonCoord u
    · rw [heq, mul_inv_cancel]; exact Subgroup.one_mem _
    · apply Subgroup.subset_closure; refine ⟨mt mul_inv_eq_one.mp heq, ?_⟩
      rcases mem_babaiBranch_babaiRibbonCoord u with ⟨ru, hru, hu_eq⟩
      rcases mem_babaiBranch_babaiRibbonCoord w with ⟨rw', hrw', hw_eq⟩
      refine ⟨ru, hru, rw' * (babaiRibbonCoord w *
          (babaiRibbonCoord u)⁻¹).val, ⟨rw', hrw', rfl⟩, ?_⟩
      have htr := (SimpleGraph.rightCayley_adj_mul_right S
          ((babaiRibbonCoord u).val)⁻¹ u.val w.val).mpr
        hadj
      have hu_s : u.val * ((babaiRibbonCoord u).val)⁻¹ = ru := by rw [← hu_eq, mul_inv_cancel_right]
      have hw_s : w.val * ((babaiRibbonCoord u).val)⁻¹ =
          rw' * (babaiRibbonCoord w * (babaiRibbonCoord u)⁻¹).val := by
        rw [← hw_eq]; exact mul_assoc rw' (babaiRibbonCoord w).val ((babaiRibbonCoord u).val)⁻¹
      rwa [hu_s, hw_s] at htr
  have hwalk : ∀ {u v : babaiRibbon S H hTFin} (p : (babaiRibbonGraph S H hTFin).Walk u v),
      babaiRibbonCoord v * (babaiRibbonCoord u)⁻¹ ∈
        Subgroup.closure (babaiSubgroupGenSet S H hTFin) := by
    intro u v p; induction p with
    | nil => rw [mul_inv_cancel]; exact Subgroup.one_mem _
    | @cons a b c hadj _ ih =>
      have hmul : babaiRibbonCoord c * (babaiRibbonCoord a)⁻¹ =
          (babaiRibbonCoord c * (babaiRibbonCoord b)⁻¹) *
            (babaiRibbonCoord b * (babaiRibbonCoord a)⁻¹) := by group
      exact hmul ▸ Subgroup.mul_mem _ ih (hstep hadj)
  let wh : babaiRibbon S H hTFin := ⟨h.val, coe_subset_babaiRibbon S H hTFin h.property⟩
  obtain ⟨p⟩ := (connected_babaiRibbonGraph hS hTFin hTGen).preconnected
    (babaiRibbonBasepoint S H hTFin) wh
  have hc0 : babaiRibbonCoord (babaiRibbonBasepoint S H hTFin) = 1 :=
    babaiRibbonCoord_eq_of_mem _ (by simpa using one_mem_babaiBaseBranch hS hTFin hTGen)
  have hch : babaiRibbonCoord wh = h :=
    babaiRibbonCoord_eq_of_mem _ (self_mem_babaiBranch hS hTFin hTGen h)
  have hmem := hwalk p; rwa [hc0, hch, inv_one, mul_one] at hmem

/-- `Group.babaiSubgroupGenSet` is a symmetric generating set of $H$. -/
theorem isSymmetricGeneratingSet_babaiSubgroupGenSet {S : Set Γ} (hS : IsSymmetricGeneratingSet S)
    {H : Subgroup Γ} {T : Set Γ} (hTFin : T.Finite) (hTGen : Subgroup.closure T = H) :
    IsSymmetricGeneratingSet (babaiSubgroupGenSet S H hTFin) :=
  ⟨inv_babaiSubgroupGenSet S H hTFin, closure_babaiSubgroupGenSet hS hTFin hTGen⟩

/-- **Babai's Contraction Theorem**: for any group $\Gamma$ with an arbitrary finite generating set
$S \subseteq \Gamma$ ($\langle S \rangle = \Gamma$) and any finitely generated subgroup
$H \le \Gamma$, there exists a finite symmetric generating set $S' \subseteq H$ with $1_H \notin S'$
such that $\mathrm{Cay}(H, S')$ is a minor of $\mathrm{Cay}(\Gamma, S)$. -/
theorem exists_cayley_isMinor_of_fg {S : Set Γ} (hSFin : S.Finite) (hSGen : Subgroup.closure S = ⊤)
    (H : Subgroup Γ) [hHFG : Group.FG H] :
    ∃ S' : Set H, S'.Finite ∧ IsSymmetricGeneratingSet S' ∧ (1 : H) ∉ S' ∧
      SimpleGraph.IsMinor (SimpleGraph.rightCayley S') (SimpleGraph.rightCayley S) := by
  obtain ⟨T₀, hT₀Gen, hT₀Fin⟩ := Group.fg_iff.mp hHFG
  let T : Set Γ := Subtype.val '' T₀; have hTFin : T.Finite := hT₀Fin.image Subtype.val
  have hTGen : Subgroup.closure T = H := by
    have hmap := MonoidHom.map_closure H.subtype T₀
    rw [hT₀Gen] at hmap; simpa [T, Subgroup.map_top, H.range_subtype] using hmap.symm
  obtain ⟨hUFin, hUSymm⟩ := symm_gen_of_closure_eq_top hSFin hSGen
  refine ⟨babaiSubgroupGenSet (S ∪ S⁻¹) H hTFin,
    finite_babaiSubgroupGenSet hUSymm hUFin H hTFin,
    isSymmetricGeneratingSet_babaiSubgroupGenSet hUSymm hTFin hTGen,
    one_notMem_babaiSubgroupGenSet (S ∪ S⁻¹) H hTFin, ?_⟩
  rw [← SimpleGraph.rightCayley_union_inv S]
  exact ⟨babaiBranch (S ∪ S⁻¹) H hTFin, isMinorModel_babaiBranch hUSymm hTFin hTGen⟩

end BabaiVoronoi

@[expose] section BabaiSharpness

/-- Four-element symmetric generating set $\{\pm 1, \pm 2\}$ of `Multiplicative ℤ`. -/
def intOneTwoGenSet : Set (Multiplicative ℤ) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1),
    Multiplicative.ofAdd 2, Multiplicative.ofAdd (-2)}

/-- Definitional unfolding of `Group.intOneTwoGenSet`. -/
lemma intOneTwoGenSet_def :
    intOneTwoGenSet = {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1),
      Multiplicative.ofAdd 2, Multiplicative.ofAdd (-2)} := rfl

/-- Membership characterization for `Group.intOneTwoGenSet`. -/
@[simp, grind =] lemma mem_intOneTwoGenSet {x : Multiplicative ℤ} :
    x ∈ intOneTwoGenSet ↔ x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd (-1) ∨
      x = Multiplicative.ofAdd 2 ∨ x = Multiplicative.ofAdd (-2) := by
  simp only [intOneTwoGenSet_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Sharpness of Babai's contraction theorem: on `Multiplicative ℤ`, the Cayley graph over
$\{\pm 1, \pm 2\}$ is not a minor of the Cayley graph over $\{\pm 1\}$. -/
theorem not_isMinor_rightCayley_intOneTwoGenSet :
    ¬ SimpleGraph.IsMinor (SimpleGraph.rightCayley intOneTwoGenSet)
      (SimpleGraph.rightCayley intSymmetricGenSet) := by
  intro hmin
  have hK3 : SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 3))
      (SimpleGraph.rightCayley intOneTwoGenSet) := by
    let f : Fin 3 → Multiplicative ℤ := fun i ↦ Multiplicative.ofAdd (i : ℤ)
    have hf : Function.Injective f := fun i j h ↦
      Fin.ext (Int.ofNat.inj (Multiplicative.ofAdd.injective h))
    refine SimpleGraph.IsMinor.of_injective_of_adj hf fun i j hij ↦ ?_
    rw [SimpleGraph.rightCayley_adj]
    refine ⟨hf.ne hij, Multiplicative.ofAdd ((j : ℤ) - (i : ℤ)), ?_, Or.inl (by simp [f])⟩
    rw [mem_intOneTwoGenSet]; fin_cases i <;> fin_cases j <;> simp_all
  have hhasse : SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 3)) (SimpleGraph.hasse ℤ) :=
    SimpleGraph.rightCayleyIntSymmetricGenSetIsoHasse.isMinor_congr_right.mp (hK3.trans hmin)
  exact SimpleGraph.not_isMinor_completeGraph_fin3_hasse_int hhasse

end BabaiSharpness

@[expose] section SubgroupHeredity
variable {Γ : Type*} [Group Γ]

/-- Subgroup heredity for planar groups: every finitely generated subgroup $H \le \Gamma$ of a
planar group $\Gamma$ is planar. -/
theorem IsPlanarGroup.subgroup [hΓ : IsPlanarGroup Γ] (H : Subgroup Γ) [Group.FG H] :
    IsPlanarGroup H := by
  rcases hΓ with ⟨S, hSFin, hSSymm, hpl⟩
  obtain ⟨S', hS'Fin, hS'Symm, _, hmin⟩ :=
    exists_cayley_isMinor_of_fg hSFin hSSymm.closure_eq_top H
  exact ⟨⟨S', hS'Fin, hS'Symm, hpl.of_isMinor hmin⟩⟩

/-- Subgroup heredity for minor-excluded groups: every finitely generated subgroup $H \le \Gamma$
of a minor-excluded group $\Gamma$ is minor-excluded. -/
theorem IsMinorExcludedGroup.subgroup [hΓ : IsMinorExcludedGroup Γ] (H : Subgroup Γ) [Group.FG H] :
    IsMinorExcludedGroup H := by
  rcases hΓ with ⟨S, W, hW, F, hSFin, hSSymm, hnot⟩
  obtain ⟨S', hS'Fin, hS'Symm, _, hmin⟩ :=
    exists_cayley_isMinor_of_fg hSFin hSSymm.closure_eq_top H
  exact ⟨⟨S', W, hW, F, hS'Fin, hS'Symm, fun hm ↦ hnot (hm.trans hmin)⟩⟩

/-- Subgroup heredity for $K_\infty$-minor-free groups: every finitely generated subgroup
$H \le \Gamma$ of a $K_\infty$-minor-free group $\Gamma$ is $K_\infty$-minor-free. -/
theorem IsKInfMinorFreeGroup.subgroup [hΓ : IsKInfMinorFreeGroup Γ] (H : Subgroup Γ) [Group.FG H] :
    IsKInfMinorFreeGroup H := by
  rcases hΓ with ⟨S, hSFin, hSSymm, hk⟩
  obtain ⟨S', hS'Fin, hS'Symm, _, hmin⟩ :=
    exists_cayley_isMinor_of_fg hSFin hSSymm.closure_eq_top H
  exact ⟨⟨S', hS'Fin, hS'Symm, hk.of_isMinor hmin⟩⟩

end SubgroupHeredity

end Group

namespace Subgroup

variable {Γ : Type*} [Group Γ]

/-- Typeclass instance: every finitely generated subgroup of a planar group is planar. -/
instance instIsPlanarGroup [Group.IsPlanarGroup Γ] (H : Subgroup Γ) [Group.FG H] :
    Group.IsPlanarGroup H := Group.IsPlanarGroup.subgroup H

/-- Typeclass instance: every finitely generated subgroup of a minor-excluded group is
minor-excluded. -/
instance instIsMinorExcludedGroup [Group.IsMinorExcludedGroup Γ] (H : Subgroup Γ)
    [Group.FG H] : Group.IsMinorExcludedGroup H := Group.IsMinorExcludedGroup.subgroup H

/-- Typeclass instance: every finitely generated subgroup of a $K_\infty$-minor-free group is
$K_\infty$-minor-free. -/
instance instIsKInfMinorFreeGroup [Group.IsKInfMinorFreeGroup Γ] (H : Subgroup Γ)
    [Group.FG H] : Group.IsKInfMinorFreeGroup H := Group.IsKInfMinorFreeGroup.subgroup H

end Subgroup

end
