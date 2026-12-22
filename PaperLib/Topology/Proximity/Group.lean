module

public import PaperLib.Topology.Proximity.Product
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Proximal Groups, Induced Topological Groups, and Quotient Proximities

This module develops **proximal groups** (and additive proximal groups) in the sense of Leader
(1964) and Naimpally–Warrack: groups $G$ equipped with a Čech proximity $\zeta$ for which
multiplication $G \times G \to G$ (with respect to the Leader binary product proximity
$\zeta \times \zeta$) and inversion $G \to G$ are proximally continuous. We prove nearness
preservation under pointwise set multiplication and inversion, construct bundled proximal
equivalences for left and right translations and inversion, establish closure under subgroups,
binary products, finite discrete, indiscrete, and compact Hausdorff normal-space proximities,
prove that for Efremovič proximities the induced topology on a binary product agrees with the
product topology so that every Efremovič proximal group is a topological group whose Hausdorff
separation is characterized by $\{1\}\,\delta\,\{y\} \implies y = 1$, and construct surjective
quotient proximities together with the quotient proximal group structure and the Third Isomorphism
Theorem for proximal groups.

## Main declarations

- `CechProximity.IsProximalGroup`, `CechProximity.IsAddProximalGroup`,
  `CechProximity.isProximalGroup_def`, `CechProximity.isProximalGroup_iff`,
  `CechProximity.IsProximalGroup.isProximalContinuous_mul`,
  `CechProximity.IsProximalGroup.isProximalContinuous_inv`,
  `CechProximity.IsProximalGroup.rel_mul`, `CechProximity.IsProximalGroup.rel_inv`:
  proximal groups, additive proximal groups, and nearness preservation under pointwise
  multiplication and inversion.
- `CechProximity.IsProximalGroup.proximalEquivMulLeft`,
  `CechProximity.IsProximalGroup.proximalEquivMulRight`,
  `CechProximity.IsProximalGroup.proximalEquivInv`: left and right translations and inversion as
  bundled `ProximalEquiv` self-equivalences.
- `CechProximity.IsProximalGroup.subgroup`, `CechProximity.IsProximalGroup.prod`,
  `CechProximity.IsProximalGroup.discrete`, `CechProximity.IsProximalGroup.indiscrete`,
  `CechProximity.IsProximalGroup.ofNormalSpace`: subgroup, product, finite discrete, indiscrete,
  and compact Hausdorff normal-space proximal groups.
- `EfremovicProximity.toTopologicalSpace_prod`, `CechProximity.IsProximalGroup.isTopologicalGroup`,
  `CechProximity.IsProximalGroup.t2Space_iff_rel_singleton_one`: agreement of the topology induced
  by the Leader binary product of Efremovič proximities with the topological product, the induced
  `IsTopologicalGroup` structure, and the $\{1\}$-nearness criterion for Hausdorffness.
- `CechProximity.quotient`, `CechProximity.isProximalContinuous_quotient`,
  `CechProximity.isProximalContinuous_quotient_iff`, `CechProximity.IsProximalGroup.quotient`,
  `CechProximity.IsProximalGroup.quotientQuotientProximalEquiv`: quotient Čech proximities along
  surjective maps, universal property, quotient proximal groups, and the Third Isomorphism
  Theorem for proximal groups.
- `CechProximity.not_isAddProximalGroup_ofNormalSpace_real`,
  `CechProximity.not_isAddProximalGroup_discrete_int`: counterexamples on $\mathbb{R}$ and
  $\mathbb{Z}$ showing that `EfremovicProximity.ofNormalSpace` fails without compactness and
  `CechProximity.discrete` fails without finiteness.

## References

* Melih İs, *Topological Group Construction In Proximity And Descriptive Proximity Spaces*,
  arXiv:2309.00634 (2023) (source licensed under CC0 1.0).
-/

public section

universe u v

open Set Filter
open scoped Topology Pointwise

namespace CechProximity

/-! ### Proximal group predicate and basic nearness calculus -/

section Defs

/-- A Čech proximity $\zeta$ on a group $G$ makes $(G, \zeta)$ a **proximal group** if group
multiplication $G \times G \to G$ is proximally continuous with respect to the Leader binary
product proximity $\zeta \times \zeta$ and group inversion $G \to G$ is proximally continuous. -/
@[expose, to_additive IsAddProximalGroup
/-- A Čech proximity $\zeta$ on an additive group $G$ makes $(G, \zeta)$ an **additive proximal
group** if addition $G \times G \to G$ is proximally continuous with respect to the Leader binary
product proximity $\zeta \times \zeta$ and negation $G \to G$ is proximally continuous. -/]
def IsProximalGroup {G : Type u} [Group G] (ζ : CechProximity G) : Prop :=
  (ζ.prod ζ).IsProximalContinuous ζ (fun p : G × G ↦ p.1 * p.2) ∧
    ζ.IsProximalContinuous ζ Inv.inv

/-- Definitional unfolding of `CechProximity.IsProximalGroup`. -/
@[to_additive isAddProximalGroup_def
/-- Definitional unfolding of `CechProximity.IsAddProximalGroup`. -/]
lemma isProximalGroup_def {G : Type u} [Group G] (ζ : CechProximity G) :
    ζ.IsProximalGroup =
      ((ζ.prod ζ).IsProximalContinuous ζ (fun p : G × G ↦ p.1 * p.2) ∧
        ζ.IsProximalContinuous ζ Inv.inv) := rfl

/-- Characterization of `CechProximity.IsProximalGroup`. -/
@[to_additive (attr := grind =) isAddProximalGroup_iff
/-- Characterization of `CechProximity.IsAddProximalGroup`. -/]
lemma isProximalGroup_iff {G : Type u} [Group G] {ζ : CechProximity G} :
    ζ.IsProximalGroup ↔
      (ζ.prod ζ).IsProximalContinuous ζ (fun p : G × G ↦ p.1 * p.2) ∧
        ζ.IsProximalContinuous ζ Inv.inv := Iff.rfl

end Defs

section Calculus

variable {G : Type u} [Group G] {ζ : CechProximity G}

/-- In a proximal group $(G, \zeta)$, multiplication $G \times G \to G$ is proximally continuous
from $\zeta \times \zeta$ to $\zeta$. -/
@[to_additive
/-- In an additive proximal group $(G, \zeta)$, addition $G \times G \to G$ is proximally
continuous from $\zeta \times \zeta$ to $\zeta$. -/]
lemma IsProximalGroup.isProximalContinuous_mul (hG : ζ.IsProximalGroup) :
    (ζ.prod ζ).IsProximalContinuous ζ (fun p : G × G ↦ p.1 * p.2) := hG.1

/-- In a proximal group $(G, \zeta)$, inversion $G \to G$ is proximally continuous. -/
@[to_additive
/-- In an additive proximal group $(G, \zeta)$, negation $G \to G$ is proximally continuous. -/]
lemma IsProximalGroup.isProximalContinuous_inv (hG : ζ.IsProximalGroup) :
    ζ.IsProximalContinuous ζ Inv.inv := hG.2

/-- Pointwise set multiplication preserves proximity in a proximal group: if $B_1\,\zeta\,C_1$ and
$B_2\,\zeta\,C_2$, then $(B_1 B_2)\,\zeta\,(C_1 C_2)$. -/
@[to_additive
/-- Pointwise set addition preserves proximity in an additive proximal group: if $B_1\,\zeta\,C_1$
and $B_2\,\zeta\,C_2$, then $(B_1 + B_2)\,\zeta\,(C_1 + C_2)$. -/]
lemma IsProximalGroup.rel_mul (hG : ζ.IsProximalGroup) {B₁ C₁ B₂ C₂ : Set G}
    (h₁ : ζ.Rel B₁ C₁) (h₂ : ζ.Rel B₂ C₂) : ζ.Rel (B₁ * B₂) (C₁ * C₂) := by
  have hprod : (ζ.prod ζ).Rel (B₁ ×ˢ B₂) (C₁ ×ˢ C₂) := rel_prod_prod.mpr ⟨h₁, h₂⟩
  simpa only [Set.image_mul_prod] using hG.isProximalContinuous_mul hprod

/-- Pointwise set inversion preserves proximity in a proximal group: if $B_1\,\zeta\,B_2$, then
$B_1^{-1}\,\zeta\,B_2^{-1}$. -/
@[to_additive
/-- Pointwise set negation preserves proximity in an additive proximal group: if $B_1\,\zeta\,B_2$,
then $(-B_1)\,\zeta\,(-B_2)$. -/]
lemma IsProximalGroup.rel_inv (hG : ζ.IsProximalGroup) {B₁ B₂ : Set G} (h : ζ.Rel B₁ B₂) :
    ζ.Rel B₁⁻¹ B₂⁻¹ := by
  have h1 : Inv.inv '' B₁ = B₁⁻¹ := by
    ext x
    simp [Set.mem_inv]
  have h2 : Inv.inv '' B₂ = B₂⁻¹ := by
    ext x
    simp [Set.mem_inv]
  rw [← h1, ← h2]
  exact hG.isProximalContinuous_inv h

/-! ### Translations and inversion as proximal equivalences -/

/-- Left multiplication $y \mapsto x y$ is proximally continuous in a proximal group
$(G, \zeta)$. -/
@[to_additive
/-- Left addition $y \mapsto x + y$ is proximally continuous in an additive proximal group
$(G, \zeta)$. -/]
lemma IsProximalGroup.isProximalContinuous_mul_left (hG : ζ.IsProximalGroup) (x : G) :
    ζ.IsProximalContinuous ζ (fun y ↦ x * y) :=
  hG.isProximalContinuous_mul.comp
    (IsProximalContinuous.prodMk (isProximalContinuous_const ζ ζ x) (isProximalContinuous_id ζ))

/-- Right multiplication $y \mapsto y x$ is proximally continuous in a proximal group
$(G, \zeta)$. -/
@[to_additive
/-- Right addition $y \mapsto y + x$ is proximally continuous in an additive proximal group
$(G, \zeta)$. -/]
lemma IsProximalGroup.isProximalContinuous_mul_right (hG : ζ.IsProximalGroup) (x : G) :
    ζ.IsProximalContinuous ζ (fun y ↦ y * x) :=
  hG.isProximalContinuous_mul.comp
    (IsProximalContinuous.prodMk (isProximalContinuous_id ζ) (isProximalContinuous_const ζ ζ x))

/-- Left translation $y \mapsto x y$ in a proximal group $(G, \zeta)$ as a bundled
`ProximalEquiv`. -/
@[expose, to_additive
/-- Left translation $y \mapsto x + y$ in an additive proximal group $(G, \zeta)$ as a bundled
`ProximalEquiv`. -/]
def IsProximalGroup.proximalEquivMulLeft (hG : ζ.IsProximalGroup) (x : G) :
    ProximalEquiv ζ ζ where
  toEquiv := Equiv.mulLeft x
  proximalContinuous_toFun := hG.isProximalContinuous_mul_left x
  proximalContinuous_invFun := hG.isProximalContinuous_mul_left x⁻¹

/-- Pointwise evaluation of `IsProximalGroup.proximalEquivMulLeft`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `IsAddProximalGroup.proximalEquivAddLeft`. -/]
lemma IsProximalGroup.proximalEquivMulLeft_apply (hG : ζ.IsProximalGroup) (x y : G) :
    hG.proximalEquivMulLeft x y = x * y := rfl

/-- Pointwise evaluation of `(IsProximalGroup.proximalEquivMulLeft hG x).symm`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `(IsAddProximalGroup.proximalEquivAddLeft hG x).symm`. -/]
lemma IsProximalGroup.proximalEquivMulLeft_symm_apply (hG : ζ.IsProximalGroup) (x y : G) :
    (hG.proximalEquivMulLeft x).symm y = x⁻¹ * y := rfl

/-- Right translation $y \mapsto y x$ in a proximal group $(G, \zeta)$ as a bundled
`ProximalEquiv`. -/
@[expose, to_additive
/-- Right translation $y \mapsto y + x$ in an additive proximal group $(G, \zeta)$ as a bundled
`ProximalEquiv`. -/]
def IsProximalGroup.proximalEquivMulRight (hG : ζ.IsProximalGroup) (x : G) :
    ProximalEquiv ζ ζ where
  toEquiv := Equiv.mulRight x
  proximalContinuous_toFun := hG.isProximalContinuous_mul_right x
  proximalContinuous_invFun := hG.isProximalContinuous_mul_right x⁻¹

/-- Pointwise evaluation of `IsProximalGroup.proximalEquivMulRight`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `IsAddProximalGroup.proximalEquivAddRight`. -/]
lemma IsProximalGroup.proximalEquivMulRight_apply (hG : ζ.IsProximalGroup) (x y : G) :
    hG.proximalEquivMulRight x y = y * x := rfl

/-- Pointwise evaluation of `(IsProximalGroup.proximalEquivMulRight hG x).symm`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `(IsAddProximalGroup.proximalEquivAddRight hG x).symm`. -/]
lemma IsProximalGroup.proximalEquivMulRight_symm_apply (hG : ζ.IsProximalGroup) (x y : G) :
    (hG.proximalEquivMulRight x).symm y = y * x⁻¹ := rfl

/-- Group inversion $y \mapsto y^{-1}$ in a proximal group $(G, \zeta)$ as a bundled
`ProximalEquiv`. -/
@[expose, to_additive
/-- Additive negation $y \mapsto -y$ in an additive proximal group $(G, \zeta)$ as a bundled
`ProximalEquiv`. -/]
def IsProximalGroup.proximalEquivInv (hG : ζ.IsProximalGroup) : ProximalEquiv ζ ζ where
  toEquiv := Equiv.inv G
  proximalContinuous_toFun := hG.isProximalContinuous_inv
  proximalContinuous_invFun := hG.isProximalContinuous_inv

/-- Pointwise evaluation of `IsProximalGroup.proximalEquivInv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `IsAddProximalGroup.proximalEquivNeg`. -/]
lemma IsProximalGroup.proximalEquivInv_apply (hG : ζ.IsProximalGroup) (y : G) :
    hG.proximalEquivInv y = y⁻¹ := rfl

/-- Pointwise evaluation of `(IsProximalGroup.proximalEquivInv hG).symm`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `(IsAddProximalGroup.proximalEquivNeg hG).symm`. -/]
lemma IsProximalGroup.proximalEquivInv_symm_apply (hG : ζ.IsProximalGroup) (y : G) :
    hG.proximalEquivInv.symm y = y⁻¹ := rfl

end Calculus

/-! ### Subgroups, products, and canonical proximal group instances -/

section Constructions

/-- Any subgroup $H \le G$ of a proximal group $(G, \zeta)$ inherits a proximal group structure
under the subspace proximity $\zeta|_H = \iota^*\zeta$. -/
@[to_additive
/-- Any additive subgroup $H \le G$ of an additive proximal group $(G, \zeta)$ inherits an
additive proximal group structure under the subspace proximity $\zeta|_H = \iota^*\zeta$. -/]
theorem IsProximalGroup.subgroup {G : Type u} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (H : Subgroup G) :
    (ζ.comap (Subtype.val : H → G)).IsProximalGroup := by
  refine ⟨?_, ?_⟩
  · rw [isProximalContinuous_comap_iff]
    have hmap :
        ((ζ.comap (Subtype.val : H → G)).prod
          (ζ.comap (Subtype.val : H → G))).IsProximalContinuous
          (ζ.prod ζ) (Prod.map (Subtype.val : H → G) Subtype.val) :=
      (isProximalContinuous_comap Subtype.val ζ).prodMap
        (isProximalContinuous_comap Subtype.val ζ)
    exact hG.isProximalContinuous_mul.comp hmap
  · rw [isProximalContinuous_comap_iff]
    exact hG.isProximalContinuous_inv.comp (isProximalContinuous_comap Subtype.val ζ)

/-- The Leader binary product $\zeta_1 \times \zeta_2$ of two proximal groups $(G_1, \zeta_1)$ and
$(G_2, \zeta_2)$ is a proximal group on $G_1 \times G_2$. -/
@[to_additive
/-- The Leader binary product $\zeta_1 \times \zeta_2$ of two additive proximal groups
$(G_1, \zeta_1)$ and $(G_2, \zeta_2)$ is an additive proximal group on $G_1 \times G_2$. -/]
theorem IsProximalGroup.prod {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    {ζ₁ : CechProximity G₁} {ζ₂ : CechProximity G₂}
    (h₁ : ζ₁.IsProximalGroup) (h₂ : ζ₂.IsProximalGroup) :
    (ζ₁.prod ζ₂).IsProximalGroup := by
  refine ⟨?_, ?_⟩
  · rw [isProximalContinuous_prodMk_iff]
    refine ⟨?_, ?_⟩
    · have h1 : ((ζ₁.prod ζ₂).prod (ζ₁.prod ζ₂)).IsProximalContinuous (ζ₁.prod ζ₁)
          (fun p : (G₁ × G₂) × (G₁ × G₂) ↦ (p.1.1, p.2.1)) :=
        IsProximalContinuous.prodMk
          ((isProximalContinuous_fst ζ₁ ζ₂).comp (isProximalContinuous_fst _ _))
          ((isProximalContinuous_fst ζ₁ ζ₂).comp (isProximalContinuous_snd _ _))
      exact h₁.isProximalContinuous_mul.comp h1
    · have h2 : ((ζ₁.prod ζ₂).prod (ζ₁.prod ζ₂)).IsProximalContinuous (ζ₂.prod ζ₂)
          (fun p : (G₁ × G₂) × (G₁ × G₂) ↦ (p.1.2, p.2.2)) :=
        IsProximalContinuous.prodMk
          ((isProximalContinuous_snd ζ₁ ζ₂).comp (isProximalContinuous_fst _ _))
          ((isProximalContinuous_snd ζ₁ ζ₂).comp (isProximalContinuous_snd _ _))
      exact h₂.isProximalContinuous_mul.comp h2
  · exact h₁.isProximalContinuous_inv.prodMap h₂.isProximalContinuous_inv

private lemma isProximalContinuous_of_discrete {X : Type u} {Y : Type v} (ζY : CechProximity Y)
    (f : X → Y) : (CechProximity.discrete X).IsProximalContinuous ζY f := by
  intro A B hAB
  obtain ⟨x, hxA, hxB⟩ := rel_discrete_iff.mp hAB
  exact ζY.rel_of_inter_nonempty ⟨f x, ⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩

/-- Every finite group $G$ equipped with the discrete Čech proximity `CechProximity.discrete G`
is a proximal group. -/
@[to_additive
/-- Every finite additive group $G$ equipped with the discrete Čech proximity
`CechProximity.discrete G` is an additive proximal group. -/]
theorem IsProximalGroup.discrete (G : Type u) [Group G] [Finite G] :
    (CechProximity.discrete G).IsProximalGroup := by
  classical
  refine ⟨fun A B hAB ↦ ?_, isProximalContinuous_of_discrete (CechProximity.discrete G) _⟩
  let s : Finset (Set (G × G)) := A.toFinite.toFinset.image singleton
  let t : Finset (Set (G × G)) := B.toFinite.toFinset.image singleton
  have hs : A ⊆ ⋃ u ∈ s, u := by
    intro a ha
    simp only [s, Finset.mem_image, Set.Finite.mem_toFinset, mem_iUnion, exists_prop]
    exact ⟨{a}, ⟨a, ha, rfl⟩, rfl⟩
  have ht : B ⊆ ⋃ v ∈ t, v := by
    intro b hb
    simp only [t, Finset.mem_image, Set.Finite.mem_toFinset, mem_iUnion, exists_prop]
    exact ⟨{b}, ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨u, hus, v, hvt, hfst, hsnd⟩ := hAB s t hs ht
  simp only [s, Finset.mem_image, Set.Finite.mem_toFinset] at hus
  simp only [t, Finset.mem_image, Set.Finite.mem_toFinset] at hvt
  obtain ⟨a, haA, rfl⟩ := hus
  obtain ⟨b, hbB, rfl⟩ := hvt
  rw [image_singleton, image_singleton, rel_discrete_iff, singleton_inter_nonempty,
    mem_singleton_iff] at hfst hsnd
  have hab : a = b := Prod.ext hfst hsnd
  subst hab
  exact rel_discrete_iff.mpr ⟨a.1 * a.2, ⟨a, haA, rfl⟩, ⟨a, hbB, rfl⟩⟩

/-- Every group $G$ equipped with the indiscrete Čech proximity `CechProximity.indiscrete G` is a
proximal group. -/
@[to_additive
/-- Every additive group $G$ equipped with the indiscrete Čech proximity
`CechProximity.indiscrete G` is an additive proximal group. -/]
theorem IsProximalGroup.indiscrete (G : Type u) [Group G] :
    (CechProximity.indiscrete G).IsProximalGroup := by
  refine ⟨fun A B hAB ↦ ?_, fun A B hAB ↦ ?_⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      ((CechProximity.indiscrete G).prod (CechProximity.indiscrete G)).nonempty_of_rel hAB
    exact rel_indiscrete_iff.mpr ⟨⟨a.1 * a.2, ⟨a, ha, rfl⟩⟩, ⟨b.1 * b.2, ⟨b, hb, rfl⟩⟩⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := rel_indiscrete_iff.mp hAB
    exact rel_indiscrete_iff.mpr ⟨⟨a⁻¹, ⟨a, ha, rfl⟩⟩, ⟨b⁻¹, ⟨b, hb, rfl⟩⟩⟩

/-- Every compact Hausdorff topological group $G$ is a proximal group with respect to its canonical
normal-space Efremovič proximity `(EfremovicProximity.ofNormalSpace G).toCechProximity`. -/
@[to_additive
/-- Every compact Hausdorff additive topological group $G$ is an additive proximal group with
respect to its canonical normal-space Efremovič proximity
`(EfremovicProximity.ofNormalSpace G).toCechProximity`. -/]
theorem IsProximalGroup.ofNormalSpace (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    (EfremovicProximity.ofNormalSpace G).toCechProximity.IsProximalGroup := by
  refine ⟨?_, continuous_inv.isProximalContinuous_ofNormalSpace⟩
  rw [EfremovicProximity.prod_toCechProximity_ofNormalSpace]
  exact continuous_mul.isProximalContinuous_ofNormalSpace

end Constructions

end CechProximity

/-! ### Induced topological group and Hausdorff separation criterion -/

namespace EfremovicProximity

section ProductTopology

/-- For any two Efremovič proximity spaces $(X, \delta_1)$ and $(Y, \delta_2)$, the topology
induced by the Leader binary product $\delta_1 \times \delta_2$ coincides with the product
topology $\tau_{\delta_1} \times \tau_{\delta_2}$. -/
theorem toTopologicalSpace_prod {X : Type u} {Y : Type v}
    (δ₁ : EfremovicProximity X) (δ₂ : EfremovicProximity Y) :
    (δ₁.toCechProximity.prod δ₂.toCechProximity).toTopologicalSpace =
      @instTopologicalSpaceProd X Y δ₁.toTopologicalSpace δ₂.toTopologicalSpace := by
  classical
  let τ₁ : TopologicalSpace X := δ₁.toTopologicalSpace
  let τ₂ : TopologicalSpace Y := δ₂.toTopologicalSpace
  let τprod : TopologicalSpace (X × Y) :=
    (δ₁.toCechProximity.prod δ₂.toCechProximity).toTopologicalSpace
  let τtop : TopologicalSpace (X × Y) := @instTopologicalSpaceProd X Y τ₁ τ₂
  have hfst : @Continuous (X × Y) X τprod τ₁ Prod.fst := by
    have h :=
      (CechProximity.isProximalContinuous_fst δ₁.toCechProximity δ₂.toCechProximity).continuous
    rwa [δ₁.toTopologicalSpace_toCechProximity] at h
  have hsnd : @Continuous (X × Y) Y τprod τ₂ Prod.snd := by
    have h :=
      (CechProximity.isProximalContinuous_snd δ₁.toCechProximity δ₂.toCechProximity).continuous
    rwa [δ₂.toTopologicalSpace_toCechProximity] at h
  have hle : τprod ≤ τtop := by
    rw [TopologicalSpace.le_def]
    intro U hU
    rw [@isOpen_prod_iff X Y τ₁ τ₂] at hU
    rw [@isOpen_iff_mem_nhds (X × Y) τprod]
    intro p hp
    obtain ⟨u, v, hu, hv, hpu, hpv, huv⟩ := hU p.1 p.2 hp
    have hu_open : @IsOpen (X × Y) τprod (Prod.fst ⁻¹' u) :=
      @IsOpen.preimage (X × Y) X τprod τ₁ Prod.fst hfst u hu
    have hv_open : @IsOpen (X × Y) τprod (Prod.snd ⁻¹' v) :=
      @IsOpen.preimage (X × Y) Y τprod τ₂ Prod.snd hsnd v hv
    have huv_open : @IsOpen (X × Y) τprod (u ×ˢ v) := by
      rw [Set.prod_eq]
      exact @IsOpen.inter (X × Y) τprod _ _ hu_open hv_open
    exact @Filter.mem_of_superset (X × Y) (@nhds (X × Y) τprod p) (u ×ˢ v) U
      (@IsOpen.mem_nhds (X × Y) τprod p (u ×ˢ v) huv_open ⟨hpu, hpv⟩) huv
  have hge : τtop ≤ τprod := by
    rw [TopologicalSpace.le_def]
    intro U hU
    rw [@isOpen_iff_mem_nhds (X × Y) τtop]
    intro p hp
    rw [CechProximity.isOpen_toTopologicalSpace_iff_forall_isNhds] at hU
    have hnot : ¬ (δ₁.toCechProximity.prod δ₂.toCechProximity).Rel {p} Uᶜ := hU p hp
    rw [CechProximity.rel_prod_iff] at hnot
    push Not at hnot
    obtain ⟨s, t, hs, ht, hst⟩ := hnot
    obtain ⟨u₀, hu₀s, hpu₀⟩ : ∃ u ∈ s, p ∈ u := by
      simpa only [mem_iUnion, exists_prop] using hs (mem_singleton p)
    have hp₁ : p.1 ∈ Prod.fst '' u₀ := ⟨p, hpu₀, rfl⟩
    have hp₂ : p.2 ∈ Prod.snd '' u₀ := ⟨p, hpu₀, rfl⟩
    have hsplit : ∀ v ∈ t, ¬ δ₁.Rel {p.1} (Prod.fst '' v) ∨ ¬ δ₂.Rel {p.2} (Prod.snd '' v) := by
      intro v hvt
      by_cases h1 : δ₁.Rel (Prod.fst '' u₀) (Prod.fst '' v)
      · right
        intro h2
        exact hst u₀ hu₀s v hvt h1 (h2.mono (singleton_subset_iff.mpr hp₂) Subset.rfl)
      · left
        intro h1'
        exact h1 (h1'.mono (singleton_subset_iff.mpr hp₁) Subset.rfl)
    let t₁ : Finset (Set (X × Y)) := t.filter (fun v ↦ ¬ δ₁.Rel {p.1} (Prod.fst '' v))
    let t₂ : Finset (Set (X × Y)) := t.filter (fun v ↦ ¬ δ₂.Rel {p.2} (Prod.snd '' v))
    let W₁ : Set X := (⋃ v ∈ t₁, Prod.fst '' v)ᶜ
    let W₂ : Set Y := (⋃ v ∈ t₂, Prod.snd '' v)ᶜ
    have hW₁_nhds : W₁ ∈ @nhds X τ₁ p.1 := by
      rw [← isNhds_iff_mem_nhds, isNhds_iff, compl_compl,
        ← rel_toCechProximity_iff, CechProximity.biUnion_finset_right_iff]
      rintro ⟨v, hvt₁, hrel⟩
      rw [rel_toCechProximity_iff] at hrel
      exact (Finset.mem_filter.mp hvt₁).2 hrel
    have hW₂_nhds : W₂ ∈ @nhds Y τ₂ p.2 := by
      rw [← isNhds_iff_mem_nhds, isNhds_iff, compl_compl,
        ← rel_toCechProximity_iff, CechProximity.biUnion_finset_right_iff]
      rintro ⟨v, hvt₂, hrel⟩
      rw [rel_toCechProximity_iff] at hrel
      exact (Finset.mem_filter.mp hvt₂).2 hrel
    have hrect_sub : W₁ ×ˢ W₂ ⊆ U := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      by_contra habU
      obtain ⟨v, hvt, habv⟩ : ∃ v ∈ t, (a, b) ∈ v := by
        simpa only [mem_iUnion, exists_prop] using ht habU
      rcases hsplit v hvt with h1 | h2
      · apply ha
        simp only [mem_iUnion, exists_prop]
        exact ⟨v, Finset.mem_filter.mpr ⟨hvt, h1⟩, ⟨(a, b), habv, rfl⟩⟩
      · apply hb
        simp only [mem_iUnion, exists_prop]
        exact ⟨v, Finset.mem_filter.mpr ⟨hvt, h2⟩, ⟨(a, b), habv, rfl⟩⟩
    exact @Filter.mem_of_superset (X × Y) (@nhds (X × Y) τtop p) (W₁ ×ˢ W₂) U
      (@prod_mem_nhds X Y τ₁ τ₂ W₁ W₂ p.1 p.2 hW₁_nhds hW₂_nhds) hrect_sub
  exact le_antisymm hle hge

end ProductTopology

end EfremovicProximity

namespace CechProximity

section TopologyAndSeparation

/-- If $(G, \delta)$ is an Efremovič proximal group, then $(G, \tau_\delta)$ is a topological
group. -/
@[to_additive
/-- If $(G, \delta)$ is an additive Efremovič proximal group, then $(G, \tau_\delta)$ is an
additive topological group. -/]
theorem IsProximalGroup.isTopologicalGroup {G : Type u} [Group G]
    {δ : EfremovicProximity G} (hG : δ.toCechProximity.IsProximalGroup) :
    @IsTopologicalGroup G δ.toTopologicalSpace _ := by
  let _ : TopologicalSpace G := δ.toTopologicalSpace
  have hmul : Continuous (fun p : G × G ↦ p.1 * p.2) := by
    have h := hG.isProximalContinuous_mul.continuous
    rwa [δ.toTopologicalSpace_prod δ, δ.toTopologicalSpace_toCechProximity] at h
  have hinv : Continuous (Inv.inv : G → G) := by
    have h := hG.isProximalContinuous_inv.continuous
    rwa [δ.toTopologicalSpace_toCechProximity] at h
  exact @IsTopologicalGroup.mk G δ.toTopologicalSpace _ ⟨hmul⟩ ⟨hinv⟩

/-- In an Efremovič proximal group $(G, \delta)$, the induced topology $\tau_\delta$ is Hausdorff
($T_2$) if and only if $\{1\}$ is proximal only to $\{1\}$ among singletons:
$\{1\}\,\delta\,\{y\} \implies y = 1$. -/
@[to_additive
/-- In an additive Efremovič proximal group $(G, \delta)$, the induced topology $\tau_\delta$ is
Hausdorff ($T_2$) if and only if $\{0\}$ is proximal only to $\{0\}$ among singletons:
$\{0\}\,\delta\,\{y\} \implies y = 0$. -/]
theorem IsProximalGroup.t2Space_iff_rel_singleton_one {G : Type u} [Group G]
    {δ : EfremovicProximity G} (hG : δ.toCechProximity.IsProximalGroup) :
    @T2Space G δ.toTopologicalSpace ↔ ∀ y : G, δ.Rel {1} {y} → y = 1 := by
  let _ : TopologicalSpace G := δ.toTopologicalSpace
  refine ⟨fun ht2 y hy ↦ ?_, fun h1 ↦ ?_⟩
  · have hsep : δ.toCechProximity.IsSeparated := by
      rw [isSeparated_iff_t1Space, δ.toTopologicalSpace_toCechProximity]
      infer_instance
    exact (hsep hy).symm
  · have hsep : δ.toCechProximity.IsSeparated := by
      intro x y hxy
      have htrans := (hG.proximalEquivMulLeft x⁻¹).isProximalContinuous hxy
      rw [image_singleton, image_singleton, proximalEquivMulLeft_apply,
        proximalEquivMulLeft_apply, inv_mul_cancel,
        EfremovicProximity.rel_toCechProximity_iff] at htrans
      exact inv_mul_eq_one.mp (h1 (x⁻¹ * y) htrans)
    rw [t2_iff_nhds]
    intro x y hne
    by_contra hxy
    have hnot : ¬ δ.Rel {x} {y} := fun h ↦ hxy (hsep h)
    obtain ⟨E, hxE, hEy⟩ := δ.exists_split hnot
    have hEc_nhds : Eᶜ ∈ 𝓝 x := by
      rw [← δ.isNhds_iff_mem_nhds, δ.isNhds_iff, compl_compl]
      exact hxE
    have hE_nhds : E ∈ 𝓝 y := by
      rw [← δ.isNhds_iff_mem_nhds, δ.isNhds_iff]
      exact fun h ↦ hEy (δ.symm h)
    exact hne.ne
      (disjoint_iff.mp (Filter.disjoint_iff.mpr ⟨Eᶜ, hEc_nhds, E, hE_nhds, disjoint_compl_left⟩))

end TopologyAndSeparation

/-! ### Quotient Čech proximities and the Third Isomorphism Theorem -/

section Quotient

/-- The **quotient Čech proximity** `ζ.quotient hf` on $Y$ induced along a surjective map
$f : X \to Y$ from a Čech proximity space $(X, \zeta)$, declaring $A\,(\zeta / f)\,B$ iff
$f^{-1}(A)\,\zeta\,f^{-1}(B)$. -/
@[expose]
def quotient {X : Type u} {Y : Type v} (ζ : CechProximity X) {f : X → Y}
    (hf : Function.Surjective f) : CechProximity Y where
  Rel A B := ζ.Rel (f ⁻¹' A) (f ⁻¹' B)
  symm' _ _ h := ζ.symm h
  union_iff' A B C := by
    rw [preimage_union, ζ.union_iff]
  nonempty_of_rel' _ _ h := by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ζ.nonempty_of_rel h
    exact ⟨⟨f x, hx⟩, ⟨f y, hy⟩⟩
  rel_of_inter_nonempty' A B h := by
    obtain ⟨y, hyA, hyB⟩ := h
    obtain ⟨x, rfl⟩ := hf y
    exact ζ.rel_of_inter_nonempty ⟨x, hyA, hyB⟩

/-- Definitional unfolding of `CechProximity.quotient`. -/
lemma quotient_def {X : Type u} {Y : Type v} (ζ : CechProximity X) {f : X → Y}
    (hf : Function.Surjective f) (A B : Set Y) :
    (ζ.quotient hf).Rel A B = ζ.Rel (f ⁻¹' A) (f ⁻¹' B) := rfl

/-- Characterization of nearness in the quotient Čech proximity `ζ.quotient hf`. -/
@[simp, grind =]
lemma rel_quotient_iff {X : Type u} {Y : Type v} {ζ : CechProximity X} {f : X → Y}
    {hf : Function.Surjective f} {A B : Set Y} :
    (ζ.quotient hf).Rel A B ↔ ζ.Rel (f ⁻¹' A) (f ⁻¹' B) := Iff.rfl

/-- The quotient projection $f : (X, \zeta) \to (Y, \zeta / f)$ is proximally continuous. -/
lemma isProximalContinuous_quotient {X : Type u} {Y : Type v} (ζ : CechProximity X) {f : X → Y}
    (hf : Function.Surjective f) :
    ζ.IsProximalContinuous (ζ.quotient hf) f :=
  fun A B hAB ↦ hAB.mono (subset_preimage_image f A) (subset_preimage_image f B)

/-- Universal property of the quotient Čech proximity: a map $g : (Y, \zeta / f) \to (Z, \zeta_Z)$
is proximally continuous if and only if $g \circ f : (X, \zeta) \to (Z, \zeta_Z)$ is proximally
continuous. -/
theorem isProximalContinuous_quotient_iff {X : Type u} {Y : Type v} {Z : Type*}
    {ζ : CechProximity X} {ζZ : CechProximity Z} {f : X → Y} (hf : Function.Surjective f)
    {g : Y → Z} :
    (ζ.quotient hf).IsProximalContinuous ζZ g ↔ ζ.IsProximalContinuous ζZ (g ∘ f) := by
  refine ⟨fun hg ↦ hg.comp (isProximalContinuous_quotient ζ hf), fun hgf A B hAB ↦ ?_⟩
  have h := hgf hAB
  rwa [image_comp, hf.image_preimage, image_comp, hf.image_preimage] at h

/-- If $(G, \zeta)$ is a proximal group and $N \trianglelefteq G$ is a normal subgroup such that
the product projection $\pi \times \pi$ reflects product proximity from $(\zeta / \pi) \times
(\zeta / \pi)$ to $\zeta \times \zeta$, then $G / N$ equipped with $\zeta / \pi$ is a proximal
group. -/
@[to_additive
/-- If $(G, \zeta)$ is an additive proximal group and $N \trianglelefteq G$ is a normal additive
subgroup such that the product projection $\pi \times \pi$ reflects product proximity from
$(\zeta / \pi) \times (\zeta / \pi)$ to $\zeta \times \zeta$, then $G / N$ equipped with
$\zeta / \pi$ is an additive proximal group. -/]
theorem IsProximalGroup.quotient {G : Type u} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (N : Subgroup G) [N.Normal]
    (hprod_quot : ∀ ⦃U V : Set ((G ⧸ N) × (G ⧸ N))⦄,
      ((ζ.quotient (QuotientGroup.mk_surjective (s := N))).prod
        (ζ.quotient (QuotientGroup.mk_surjective (s := N)))).Rel U V →
      (ζ.prod ζ).Rel
        ((Prod.map (QuotientGroup.mk : G → G ⧸ N) QuotientGroup.mk) ⁻¹' U)
        ((Prod.map (QuotientGroup.mk : G → G ⧸ N) QuotientGroup.mk) ⁻¹' V)) :
    (ζ.quotient (QuotientGroup.mk_surjective (s := N))).IsProximalGroup := by
  let π : G → G ⧸ N := QuotientGroup.mk
  have hπ : Function.Surjective π := QuotientGroup.mk_surjective
  refine ⟨?_, ?_⟩
  · intro U V hUV
    rw [rel_quotient_iff]
    have hmul := hG.isProximalContinuous_mul (hprod_quot hUV)
    refine hmul.mono ?_ ?_
    · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨(π a, π b), hab, rfl⟩
    · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨(π a, π b), hab, rfl⟩
  · rw [isProximalContinuous_quotient_iff hπ]
    exact (isProximalContinuous_quotient ζ hπ).comp hG.isProximalContinuous_inv

/-- For any finite group $G$ with the discrete proximity and any normal subgroup $N \trianglelefteq
G$, the quotient group $G / N$ with the quotient proximity is a proximal group. -/
@[to_additive
/-- For any finite additive group $G$ with the discrete proximity and any normal additive subgroup
$N \trianglelefteq G$, the quotient group $G / N$ with the quotient proximity is an additive
proximal group. -/]
theorem IsProximalGroup.quotient_discrete (G : Type u) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    ((CechProximity.discrete G).quotient
      (QuotientGroup.mk_surjective (s := N))).IsProximalGroup := by
  have heq : (CechProximity.discrete G).quotient (QuotientGroup.mk_surjective (s := N)) =
      CechProximity.discrete (G ⧸ N) := by
    ext A B
    rw [rel_quotient_iff, rel_discrete_iff, rel_discrete_iff]
    refine ⟨fun ⟨x, hxA, hxB⟩ ↦ ⟨QuotientGroup.mk x, hxA, hxB⟩, fun ⟨q, hqA, hqB⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := N) q
    exact ⟨x, hqA, hqB⟩
  rw [heq]
  have _ : Finite (G ⧸ N) := Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  exact IsProximalGroup.discrete (G ⧸ N)

/-- For any group $G$ with the indiscrete proximity and any normal subgroup $N \trianglelefteq G$,
the quotient group $G / N$ with the quotient proximity is a proximal group. -/
@[to_additive
/-- For any additive group $G$ with the indiscrete proximity and any normal additive subgroup
$N \trianglelefteq G$, the quotient group $G / N$ with the quotient proximity is an additive
proximal group. -/]
theorem IsProximalGroup.quotient_indiscrete (G : Type u) [Group G]
    (N : Subgroup G) [N.Normal] :
    ((CechProximity.indiscrete G).quotient
      (QuotientGroup.mk_surjective (s := N))).IsProximalGroup := by
  have heq : (CechProximity.indiscrete G).quotient (QuotientGroup.mk_surjective (s := N)) =
      CechProximity.indiscrete (G ⧸ N) := by
    ext A B
    rw [rel_quotient_iff, rel_indiscrete_iff, rel_indiscrete_iff]
    refine ⟨fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨⟨QuotientGroup.mk x, hx⟩, ⟨QuotientGroup.mk y, hy⟩⟩,
      fun ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := N) q₁
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective (s := N) q₂
    exact ⟨⟨x, hq₁⟩, ⟨y, hq₂⟩⟩
  rw [heq]
  exact IsProximalGroup.indiscrete (G ⧸ N)

/-- **Third Isomorphism Theorem for proximal groups**: for normal subgroups $N \le K$ of a
proximal group $(G, \zeta)$, the canonical group isomorphism
$(G / N) / (K / N) \simeq^* G / K$ (`QuotientGroup.quotientQuotientEquivQuotient`) is a bundled
proximal equivalence between the iterated quotient proximity and the direct quotient proximity. -/
@[expose, to_additive
/-- **Third Isomorphism Theorem for additive proximal groups**: for normal additive subgroups
$N \le K$ of an additive proximal group $(G, \zeta)$, the canonical additive group isomorphism
$(G / N) / (K / N) \simeq+ G / K$ (`QuotientAddGroup.quotientQuotientEquivQuotient`) is a bundled
proximal equivalence between the iterated quotient proximity and the direct quotient proximity. -/]
def IsProximalGroup.quotientQuotientProximalEquiv {G : Type u} [Group G] {ζ : CechProximity G}
    (_hG : ζ.IsProximalGroup) (N K : Subgroup G) [N.Normal] [K.Normal] (hNK : N ≤ K) :
    ProximalEquiv
      ((ζ.quotient (QuotientGroup.mk_surjective (s := N))).quotient
        (QuotientGroup.mk_surjective (s := K.map (QuotientGroup.mk' N))))
      (ζ.quotient (QuotientGroup.mk_surjective (s := K))) where
  toEquiv := (QuotientGroup.quotientQuotientEquivQuotient N K hNK).toEquiv
  proximalContinuous_toFun := by
    rw [isProximalContinuous_quotient_iff QuotientGroup.mk_surjective,
      isProximalContinuous_quotient_iff QuotientGroup.mk_surjective]
    intro A B hAB
    rw [rel_quotient_iff]
    refine hAB.mono ?_ ?_
    · intro x hx
      exact ⟨x, hx, rfl⟩
    · intro x hx
      exact ⟨x, hx, rfl⟩
  proximalContinuous_invFun := by
    let e := QuotientGroup.quotientQuotientEquivQuotient N K hNK
    rw [isProximalContinuous_quotient_iff QuotientGroup.mk_surjective]
    intro A B hAB
    rw [rel_quotient_iff, rel_quotient_iff]
    refine hAB.mono ?_ ?_
    · intro x hx
      change QuotientGroup.mk (QuotientGroup.mk x) ∈ (e.symm ∘ QuotientGroup.mk) '' A
      exact ⟨x, hx, e.symm_apply_eq.mpr rfl⟩
    · intro x hx
      change QuotientGroup.mk (QuotientGroup.mk x) ∈ (e.symm ∘ QuotientGroup.mk) '' B
      exact ⟨x, hx, e.symm_apply_eq.mpr rfl⟩

/-- Pointwise evaluation of `IsProximalGroup.quotientQuotientProximalEquiv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `IsAddProximalGroup.quotientQuotientProximalEquiv`. -/]
lemma IsProximalGroup.quotientQuotientProximalEquiv_apply {G : Type u} [Group G]
    {ζ : CechProximity G} (hG : ζ.IsProximalGroup) (N K : Subgroup G) [N.Normal] [K.Normal]
    (hNK : N ≤ K) (x : (G ⧸ N) ⧸ K.map (QuotientGroup.mk' N)) :
    hG.quotientQuotientProximalEquiv N K hNK x =
      QuotientGroup.quotientQuotientEquivQuotient N K hNK x := rfl

/-- Pointwise evaluation of `(IsProximalGroup.quotientQuotientProximalEquiv ...).symm`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `(IsAddProximalGroup.quotientQuotientProximalEquiv ...).symm`. -/]
lemma IsProximalGroup.quotientQuotientProximalEquiv_symm_apply {G : Type u} [Group G]
    {ζ : CechProximity G} (hG : ζ.IsProximalGroup) (N K : Subgroup G) [N.Normal] [K.Normal]
    (hNK : N ≤ K) (y : G ⧸ K) :
    (hG.quotientQuotientProximalEquiv N K hNK).symm y =
      (QuotientGroup.quotientQuotientEquivQuotient N K hNK).symm y := rfl

end Quotient

/-! ### Counterexamples on `ℝ` and `ℤ` -/

section Counterexamples

private lemma exists_infinite_of_biUnion_finset {α ι : Type*} {F : Finset ι} {S : ι → Set α}
    (hinf : (⋃ i ∈ F, S i).Infinite) : ∃ i ∈ F, (S i).Infinite := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp at hinf
  | @insert a F ha ih =>
    rw [Finset.set_biUnion_insert, Set.infinite_union] at hinf
    rcases hinf with ha_inf | hF_inf
    · exact ⟨a, Finset.mem_insert_self a F, ha_inf⟩
    · obtain ⟨i, hiF, hi_inf⟩ := ih hF_inf
      exact ⟨i, Finset.mem_insert_of_mem hiF, hi_inf⟩

/-- On the non-compact additive topological group $\mathbb{R}$, the normal-space Efremovič
proximity `(EfremovicProximity.ofNormalSpace ℝ).toCechProximity` is **not** an additive proximal
group: the sets $A = \{(n, 0) \mid n \in \mathbb{N}\}$ and $B = \{(n, 1/(n+2)) \mid n \in
\mathbb{N}\}$ are proximal in $\delta_{\mathrm{norm}} \times \delta_{\mathrm{norm}}$, yet their
images under addition, $\mathbb{N}$ and $\{n + 1/(n+2) \mid n \in \mathbb{N}\}$, have disjoint
closures in $\mathbb{R}$. -/
theorem not_isAddProximalGroup_ofNormalSpace_real :
    ¬ CechProximity.IsAddProximalGroup (EfremovicProximity.ofNormalSpace ℝ).toCechProximity := by
  intro hR
  let δ := EfremovicProximity.ofNormalSpace ℝ
  let A : Set (ℝ × ℝ) := range fun n : ℕ ↦ ((n : ℝ), (0 : ℝ))
  let B : Set (ℝ × ℝ) := range fun n : ℕ ↦ ((n : ℝ), 1 / ((n : ℝ) + 2))
  have hAB : (δ.toCechProximity.prod δ.toCechProximity).Rel A B := by
    rw [rel_prod_iff]
    intro s t hs ht
    let P : Set (ℝ × ℝ) × Set (ℝ × ℝ) → Set ℕ := fun p ↦
      {n : ℕ | ((n : ℝ), (0 : ℝ)) ∈ p.1 ∧ ((n : ℝ), 1 / ((n : ℝ) + 2)) ∈ p.2}
    have hcov : (univ : Set ℕ) ⊆ ⋃ p ∈ (s ×ˢ t : Finset _), P p := by
      intro n _
      obtain ⟨u, hus, hnu⟩ : ∃ u ∈ s, ((n : ℝ), (0 : ℝ)) ∈ u := by
        simpa only [mem_iUnion, exists_prop] using hs ⟨n, rfl⟩
      obtain ⟨v, hvt, hnv⟩ : ∃ v ∈ t, ((n : ℝ), 1 / ((n : ℝ) + 2)) ∈ v := by
        simpa only [mem_iUnion, exists_prop] using ht ⟨n, rfl⟩
      simp only [mem_iUnion, Finset.mem_product, P, mem_ofPred_eq, exists_prop]
      exact ⟨(u, v), ⟨hus, hvt⟩, hnu, hnv⟩
    obtain ⟨⟨u, v⟩, huv, hinf_uv⟩ :=
      exists_infinite_of_biUnion_finset (infinite_univ.mono hcov)
    rw [Finset.mem_product] at huv
    refine ⟨u, huv.1, v, huv.2, ?_, ?_⟩
    · obtain ⟨n₀, hn₀⟩ := hinf_uv.nonempty
      rw [EfremovicProximity.rel_toCechProximity_iff]
      exact δ.rel_of_inter_nonempty
        ⟨(n₀ : ℝ), ⟨((n₀ : ℝ), 0), hn₀.1, rfl⟩, ⟨((n₀ : ℝ), 1 / ((n₀ : ℝ) + 2)), hn₀.2, rfl⟩⟩
    · rw [EfremovicProximity.rel_toCechProximity_iff, EfremovicProximity.rel_ofNormalSpace_iff]
      obtain ⟨n₀, hn₀⟩ := hinf_uv.nonempty
      refine ⟨0, _root_.subset_closure ⟨((n₀ : ℝ), 0), hn₀.1, rfl⟩, ?_⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn, hnk⟩ := hinf_uv.exists_gt (Nat.ceil (1 / ε))
      refine ⟨1 / ((n : ℝ) + 2), ⟨((n : ℝ), 1 / ((n : ℝ) + 2)), hn.2, rfl⟩, ?_⟩
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (1 / ε) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hnk
      calc 1 / ((n : ℝ) + 2) < 1 / (1 / ε) := by
            gcongr
            linarith
        _ = ε := one_div_one_div ε
  have hsum := hR.isProximalContinuous_add hAB
  rw [EfremovicProximity.rel_toCechProximity_iff, EfremovicProximity.rel_ofNormalSpace_iff] at hsum
  obtain ⟨x, hxA, hxB⟩ := hsum
  have hA_eq : (fun p : ℝ × ℝ ↦ p.1 + p.2) '' A = range (Nat.cast : ℕ → ℝ) := by
    ext z
    simp [A]
  have hB_eq : (fun p : ℝ × ℝ ↦ p.1 + p.2) '' B =
      range fun n : ℕ ↦ (n : ℝ) + 1 / ((n : ℝ) + 2) := by
    ext z
    simp [B]
  rw [hA_eq, Metric.mem_closure_iff] at hxA
  obtain ⟨_, ⟨m, rfl⟩, hxm0⟩ := hxA (1 / 4) (by norm_num)
  have hxm_eq : x = (m : ℝ) := by
    by_contra hne
    have hpos_dist : 0 < dist x (m : ℝ) := by
      rw [Real.dist_eq]
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨_, ⟨m', rfl⟩, hxm'⟩ :=
      hxA (min (1 / 4) (dist x (m : ℝ))) (lt_min (by norm_num) hpos_dist)
    have hmm' : m = m' := by
      rw [Real.dist_eq] at hxm0 hxm'
      have h1 : |(m' : ℝ) - (m : ℝ)| < 1 / 2 := by
        have htri := abs_add_le ((m' : ℝ) - x) (x - (m : ℝ))
        have hsub : (m' : ℝ) - x + (x - (m : ℝ)) = (m' : ℝ) - (m : ℝ) := by ring
        rw [hsub] at htri
        rw [abs_sub_comm] at hxm'
        linarith [lt_of_lt_of_le hxm' (min_le_left _ _)]
      rcases lt_trichotomy m m' with hlt | rfl | hgt
      · have : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_pos (by linarith)] at h1
        linarith
      · rfl
      · have : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_neg (by linarith)] at h1
        linarith
    subst hmm'
    exact lt_irrefl _ (lt_of_lt_of_le hxm' (min_le_right _ _))
  subst hxm_eq
  rw [hB_eq, Metric.mem_closure_iff] at hxB
  obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := hxB (1 / (2 * ((m : ℝ) + 2))) (by positivity)
  dsimp only at hxn
  rw [Real.dist_eq, abs_sub_comm] at hxn
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmn_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hle_half : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have heps_lt_half : 1 / (2 * ((m : ℝ) + 2)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnm
    rw [abs_of_nonpos (by linarith)] at hxn
    linarith
  · rw [abs_of_pos (by linarith)] at hxn
    have hgt : 1 / (2 * ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  · have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmn
    rw [abs_of_pos (by linarith)] at hxn
    linarith

/-- On the infinite additive group $\mathbb{Z}$, the discrete Čech proximity
`CechProximity.discrete ℤ` is **not** an additive proximal group with respect to the Leader binary
product: $A = \{(n, -n) \mid n \in \mathbb{N}\}$ and $B = \{(n, -m) \mid n, m \in \mathbb{N},\;
n \neq m\}$ are proximal in $\delta_{\mathrm{disc}} \times \delta_{\mathrm{disc}}$, yet their
images under addition, $\{0\}$ and $\mathbb{Z} \setminus \{0\}$, are disjoint. -/
theorem not_isAddProximalGroup_discrete_int :
    ¬ CechProximity.IsAddProximalGroup (CechProximity.discrete ℤ) := by
  intro hZ
  let A : Set (ℤ × ℤ) := range fun n : ℕ ↦ ((n : ℤ), -(n : ℤ))
  let B : Set (ℤ × ℤ) := {p : ℤ × ℤ | ∃ n m : ℕ, n ≠ m ∧ p = ((n : ℤ), -(m : ℤ))}
  have hAB : ((CechProximity.discrete ℤ).prod (CechProximity.discrete ℤ)).Rel A B := by
    rw [rel_prod_iff]
    intro s t hs ht
    have hcovA : (univ : Set ℕ) ⊆ ⋃ u ∈ s, {n : ℕ | ((n : ℤ), -(n : ℤ)) ∈ u} := by
      intro n _
      obtain ⟨u, hus, hnu⟩ : ∃ u ∈ s, ((n : ℤ), -(n : ℤ)) ∈ u := by
        simpa only [mem_iUnion, exists_prop] using hs ⟨n, rfl⟩
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      exact ⟨u, hus, hnu⟩
    obtain ⟨u, hus, hinf_u⟩ := exists_infinite_of_biUnion_finset (infinite_univ.mono hcovA)
    obtain ⟨n₀, hn₀u⟩ := hinf_u.nonempty
    let S : Set ℕ := {n : ℕ | ((n : ℤ), -(n : ℤ)) ∈ u} \ {n₀}
    have hS_inf : S.Infinite := hinf_u.sdiff (finite_singleton n₀)
    have hcovB : S ⊆ ⋃ v ∈ t, (S ∩ {m : ℕ | ((n₀ : ℤ), -(m : ℤ)) ∈ v}) := by
      intro m hm
      have hm_ne : n₀ ≠ m := fun h ↦ hm.2 (mem_singleton_iff.mpr h.symm)
      obtain ⟨v, hvt, hmv⟩ : ∃ v ∈ t, ((n₀ : ℤ), -(m : ℤ)) ∈ v := by
        simpa only [mem_iUnion, exists_prop] using ht ⟨n₀, m, hm_ne, rfl⟩
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
      exact ⟨v, hvt, hm, hmv⟩
    obtain ⟨v, hvt, hinf_v⟩ := exists_infinite_of_biUnion_finset (hS_inf.mono hcovB)
    obtain ⟨m₀, hm₀S, hm₀v⟩ := hinf_v.nonempty
    refine ⟨u, hus, v, hvt, ?_, ?_⟩
    · rw [rel_discrete_iff]
      exact ⟨(n₀ : ℤ), ⟨((n₀ : ℤ), -(n₀ : ℤ)), hn₀u, rfl⟩,
        ⟨((n₀ : ℤ), -(m₀ : ℤ)), hm₀v, rfl⟩⟩
    · rw [rel_discrete_iff]
      exact ⟨-(m₀ : ℤ), ⟨((m₀ : ℤ), -(m₀ : ℤ)), hm₀S.1, rfl⟩,
        ⟨((n₀ : ℤ), -(m₀ : ℤ)), hm₀v, rfl⟩⟩
  have hsum := hZ.isProximalContinuous_add hAB
  rw [rel_discrete_iff] at hsum
  obtain ⟨z, ⟨_, ⟨n, rfl⟩, rfl⟩, ⟨_, ⟨a, b, hab, rfl⟩, hzb⟩⟩ := hsum
  dsimp only at hzb
  have h0 : (n : ℤ) + -(n : ℤ) = 0 := add_neg_cancel _
  rw [h0] at hzb
  have hab_eq : (a : ℤ) = (b : ℤ) := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hzb)
  exact hab (Nat.cast_injective hab_eq)

end Counterexamples

end CechProximity
