/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.FineStructureDeterminacy.LargeCardinals
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.ExtremallyDisconnected

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod

/-!
# Extremally Disconnected Topological Groups, Malykhin's Theorem, and Isbell's Theorem

This module develops permanence properties of extremally disconnected spaces, the Frolík--Malykhin
clopen fixed-point theorem for continuous involutions, the algebraic structure of Boolean groups
(symmetric-difference representation on finite subsets of an $\mathbb{F}_2$-basis, cardinal
isomorphism classification, and countable embedding into $\mathbb{F}_2^{<\omega}$ and
$\mathbb{F}_2^{\mathbb{N}}$), Malykhin's 1975 open Boolean subgroup theorem for $T_0$ extremally
disconnected topological groups, Ulam measurable cardinals and Ulam's theorem on the least Ulam
measurable cardinal, and Isbell's 1955 theorem that every extremally disconnected Hausdorff
$P$-space of Ulam nonmeasurable cardinality is discrete.

## Main declarations

- `PaperLib.Topology.IsOpenEmbedding.extremallyDisconnected`,
  `PaperLib.IsOpen.extremallyDisconnected`, `PaperLib.IsOpenMap.closure_eq_image_closure_preimage`,
  `PaperLib.IsOpenMap.extremallyDisconnected_of_surjective`,
  `PaperLib.IsOpenMap.extremallyDisconnected_range`,
  `PaperLib.QuotientGroup.extremallyDisconnected`: permanence of extremally disconnected spaces
  under open embeddings, open maps, and group quotients.
- `PaperLib.ExtremallyDisconnected.exists_isClopen_disjoint_union_eq_ne_of_involutive`,
  `PaperLib.ExtremallyDisconnected.isClopen_fixedPoints_of_involutive`: Frolík--Malykhin
  fixed-point theorem.
- `PaperLib.Group.IsBooleanGroup`, `PaperLib.AddGroup.IsBooleanAddGroup`,
  `PaperLib.Group.IsBooleanGroup.mul_comm`,
  `PaperLib.AddGroup.IsBooleanAddGroup.exists_finset_symmDiff_equiv`,
  `PaperLib.AddGroup.IsBooleanAddGroup.nonempty_addEquiv_iff_mk_eq`,
  `PaperLib.AddGroup.IsBooleanAddGroup.nonempty_addEquiv_finsupp_ord_toType`,
  `PaperLib.AddGroup.IsBooleanAddGroup.exists_injective_addMonoidHom_finsupp_nat_zmod_two`,
  `PaperLib.AddGroup.IsBooleanAddGroup.exists_injective_addMonoidHom_pi_nat_zmod_two`: Boolean
  groups, symmetric-difference basis representation, cardinal classification, and countable
  embeddings.
- `PaperLib.TopologicalGroup.exists_openSubgroup_isBooleanGroup`,
  `PaperLib.TopologicalAddGroup.exists_openAddSubgroup_isBooleanAddGroup`,
  `PaperLib.TopologicalGroup.exists_extremallyDisconnected_no_openSubgroup_isBooleanGroup`:
  Malykhin's 1975 open Boolean subgroup theorem and $T_0$-sharpness counterexample.
- `PaperLib.Cardinal.IsUlamMeasurable`, `PaperLib.Cardinal.isUlamMeasurable_mk_iff`,
  `PaperLib.Cardinal.IsUlamMeasurable.mono`, `PaperLib.Cardinal.IsMeasurable.isUlamMeasurable`,
  `PaperLib.Cardinal.isMeasurable_sInf_isUlamMeasurable`,
  `PaperLib.Cardinal.exists_le_isMeasurable_of_isUlamMeasurable`,
  `PaperLib.Cardinal.not_isUlamMeasurable_two_power`,
  `PaperLib.Cardinal.not_isUlamMeasurable_mk_stoneCech_nat`: Ulam measurable cardinals, Ulam's
  theorem, and nonmeasurability under standard Lean axioms.
- `PaperLib.ExtremallyDisconnected.discreteTopology_of_isPSpace`,
  `PaperLib.ExtremallyDisconnected.not_isPSpace_of_not_discreteTopology`,
  `PaperLib.ExtremallyDisconnected.exists_isGδ_not_isOpen`,
  `PaperLib.StoneCech.not_isPSpace_nat`, `PaperLib.StoneCech.exists_isGδ_not_isOpen_nat`,
  `PaperLib.TopologicalSpace.exists_t1Space_extremallyDisconnected_isPSpace_not_discrete_aleph_one`:
  Isbell's 1955 theorem, application to `StoneCech ℕ`, and $T_2$-sharpness on $\aleph_1$.

## References

* Ol'ga Sipacheva, *On the cardinality of Extremally Disconnected Groups with Linear Topology*,
  arXiv:2104.11998 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped Cardinal Ordinal Pointwise

universe u

namespace PaperLib

/-! ### 1. Permanence of Extremally Disconnected Spaces and Fixed Points of Involutions -/

section Permanence
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The domain of any open embedding into an extremally disconnected space is extremally
disconnected. -/
theorem Topology.IsOpenEmbedding.extremallyDisconnected [ExtremallyDisconnected Y] {f : X → Y}
    (hf : IsOpenEmbedding f) : ExtremallyDisconnected X where
  open_closure U hU := by
    rw [hf.isInducing.closure_eq_preimage_closure_image U]
    exact (_root_.ExtremallyDisconnected.open_closure (f '' U) (hf.isOpenMap U hU)).preimage
      hf.continuous

/-- Every open subspace of an extremally disconnected space is extremally disconnected. -/
theorem IsOpen.extremallyDisconnected [ExtremallyDisconnected X] {U : Set X} (hU : IsOpen U) :
    ExtremallyDisconnected U :=
  Topology.IsOpenEmbedding.extremallyDisconnected hU.isOpenEmbedding_subtypeVal

/-- Under a continuous open surjection $f : X \to Y$, the closure of any subset $A \subseteq Y$
equals $f(\overline{f^{-1}(A)})$. -/
theorem IsOpenMap.closure_eq_image_closure_preimage {f : X → Y} (hfo : IsOpenMap f)
    (hfc : Continuous f) (hfs : Surjective f) (A : Set Y) :
    closure A = f '' closure (f ⁻¹' A) := by
  rw [← hfo.preimage_closure_eq_closure_preimage hfc A, hfs.image_preimage]

/-- Any continuous open surjection out of an extremally disconnected space has an extremally
disconnected codomain. -/
theorem IsOpenMap.extremallyDisconnected_of_surjective [ExtremallyDisconnected X] {f : X → Y}
    (hfo : IsOpenMap f) (hfc : Continuous f) (hfs : Surjective f) : ExtremallyDisconnected Y where
  open_closure U hU := by
    rw [IsOpenMap.closure_eq_image_closure_preimage hfo hfc hfs U]
    exact hfo _ (_root_.ExtremallyDisconnected.open_closure _ (hU.preimage hfc))

/-- The range of any continuous open map out of an extremally disconnected space is extremally
disconnected in the subspace topology. -/
theorem IsOpenMap.extremallyDisconnected_range [ExtremallyDisconnected X] {f : X → Y}
    (hfo : IsOpenMap f) (hfc : Continuous f) : ExtremallyDisconnected (Set.range f) := by
  have hopen : IsOpenMap (Set.rangeFactorization f) := fun V hV ↦ by
    rw [show Set.rangeFactorization f '' V = Subtype.val ⁻¹' (f '' V) by
      ext ⟨y, _⟩; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩⟩]
    exact (hfo V hV).preimage continuous_subtypeVal
  exact IsOpenMap.extremallyDisconnected_of_surjective hopen (hfc.subtype_mk fun x ↦ ⟨x, rfl⟩)
    fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

end Permanence

namespace QuotientGroup

/-- Every quotient coset space $G / N$ of an extremally disconnected group $G$ with separately
continuous multiplication is extremally disconnected. -/
@[to_additive PaperLib.QuotientAddGroup.extremallyDisconnected
  /-- Every quotient coset space $G / N$ of an extremally disconnected additive group $G$ with
  separately continuous addition is extremally disconnected. -/]
scoped instance extremallyDisconnected {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [ExtremallyDisconnected G] (N : Subgroup G) :
    ExtremallyDisconnected (G ⧸ N) :=
  IsOpenMap.extremallyDisconnected_of_surjective (_root_.QuotientGroup.isOpenMap_coe (N := N))
    _root_.QuotientGroup.continuous_mk _root_.QuotientGroup.mk_surjective

end QuotientGroup

namespace ExtremallyDisconnected

section Involution

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ExtremallyDisconnected X]

private lemma image_eq_preimage_of_involutive {α : Type*} {f : α → α} (hinv : Involutive f)
    (S : Set α) : f '' S = f ⁻¹' S := by
  ext y; refine ⟨?_, fun hy ↦ ⟨f y, hy, hinv y⟩⟩
  rintro ⟨x, hx, rfl⟩; simpa only [Set.mem_preimage, hinv x] using hx

/-- **Frolík--Malykhin decomposition for continuous involutions**: for any continuous involution
$f : X \to X$ on an extremally disconnected Hausdorff space $X$, there exists a clopen subset
$W \subseteq X$ disjoint from $f(W)$ such that $\{x \in X \mid f(x) \neq x\} = W \cup f(W)$. -/
theorem exists_isClopen_disjoint_union_eq_ne_of_involutive {f : X → X} (hf : Continuous f)
    (hinv : Involutive f) :
    ∃ W : Set X, IsClopen W ∧ Disjoint W (f '' W) ∧ {x : X | f x ≠ x} = W ∪ f '' W := by
  let e : X ≃ₜ X := ⟨⟨f, f, hinv, hinv⟩, hf, hf⟩
  have himg : ∀ S : Set X, f '' S = f ⁻¹' S := image_eq_preimage_of_involutive hinv
  let 𝒮 : Set (Set X) := {W : Set X | IsOpen W ∧ Disjoint W (f '' W)}
  have hzorn : ∃ W, Maximal (· ∈ 𝒮) W := by
    refine zorn_subset 𝒮 fun c hc hchain ↦ ⟨⋃₀ c, ⟨isOpen_sUnion fun W hW ↦ (hc hW).1, ?_⟩,
      fun _ ↦ Set.subset_sUnion_of_mem⟩
    rw [himg, Set.disjoint_left]; intro y hyU hfyU
    rcases Set.mem_sUnion.mp hyU with ⟨W₁, hW₁, hy₁⟩
    rcases Set.mem_sUnion.mp hfyU with ⟨W₂, hW₂, hfy₂⟩
    rcases hchain.total hW₁ hW₂ with h₁₂ | h₂₁
    · exact Set.disjoint_left.mp (hc hW₂).2 (h₁₂ hy₁) (by rw [himg]; exact hfy₂)
    · exact Set.disjoint_left.mp (hc hW₁).2 hy₁ (by rw [himg]; exact h₂₁ hfy₂)
  obtain ⟨W, hW_max⟩ := hzorn
  obtain ⟨hWo, hW_disj⟩ := hW_max.prop
  have hfWo : IsOpen (f '' W) := himg W ▸ hWo.preimage hf
  have hcl_mem : closure W ∈ 𝒮 := ⟨_root_.ExtremallyDisconnected.open_closure W hWo, by
    rw [show f '' closure W = closure (f '' W) from e.image_closure W]
    exact _root_.ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hW_disj hWo hfWo⟩
  have hW_eq : closure W = W := (hW_max.eq_of_subset hcl_mem subset_closure).symm
  have hW_clopen : IsClopen W := ⟨hW_eq ▸ isClosed_closure, hWo⟩
  have hfW_clopen : IsClopen (f '' W) := ⟨himg W ▸ hW_clopen.1.preimage hf, hfWo⟩
  refine ⟨W, hW_clopen, hW_disj, Set.Subset.antisymm (fun x (hx_ne : f x ≠ x) ↦ ?_) ?_⟩
  · by_contra hx_not
    obtain ⟨A, B, hAo, hBo, hxA, hfxB, hAB⟩ := t2_separation hx_ne.symm
    let V : Set X := A ∩ f ⁻¹' B ∩ (W ∪ f '' W)ᶜ
    have hVo : IsOpen V :=
      (hAo.inter (hBo.preimage hf)).inter (hW_clopen.1.union hfW_clopen.1).isOpen_compl
    have hxV : x ∈ V := ⟨⟨hxA, hfxB⟩, hx_not⟩
    have hVV : Disjoint V (f '' V) := by
      rw [himg, Set.disjoint_left]; intro z hz hfz
      exact Set.disjoint_left.mp hAB hz.1.1 (by simpa [hinv z] using hfz.1.2)
    have hVfW : Disjoint V (f '' W) := Set.disjoint_left.mpr fun z hz hzfW ↦ hz.2 (Or.inr hzfW)
    have hWfV : Disjoint W (f '' V) := by
      rw [himg, Set.disjoint_left]; exact fun z hzW hfzV ↦ hfzV.2 (Or.inr ⟨z, hzW, rfl⟩)
    have hWV_mem : W ∪ V ∈ 𝒮 := ⟨hWo.union hVo, by
      rw [Set.image_union]; exact (hW_disj.union_right hWfV).union_left (hVfW.union_right hVV)⟩
    have hWV_eq : W ∪ V = W := (hW_max.eq_of_subset hWV_mem Set.subset_union_left).symm
    exact hx_not (Or.inl (hWV_eq ▸ Or.inr hxV))
  · rintro x (hxW | ⟨z, hzW, rfl⟩) hfix
    · exact Set.disjoint_left.mp hW_disj hxW ⟨x, hxW, hfix⟩
    · have hz_eq : z = f z := (hinv z).symm.trans hfix
      exact Set.disjoint_left.mp hW_disj (hz_eq ▸ hzW) ⟨z, hzW, rfl⟩

/-- **Frolík--Malykhin fixed-point theorem**: the fixed-point set $\{x \in X \mid f(x) = x\}$ of
any continuous involution $f : X \to X$ on an extremally disconnected Hausdorff space $X$ is
clopen. -/
theorem isClopen_fixedPoints_of_involutive {f : X → X} (hf : Continuous f) (hinv : Involutive f) :
    IsClopen {x : X | f x = x} := by
  obtain ⟨W, hWc, _, hne⟩ := exists_isClopen_disjoint_union_eq_ne_of_involutive hf hinv
  have hfWc : IsClopen (f '' W) :=
    image_eq_preimage_of_involutive hinv W ▸ ⟨hWc.1.preimage hf, hWc.2.preimage hf⟩
  have heq : {x : X | f x = x} = (W ∪ f '' W)ᶜ := by rw [← hne]; ext x; simp
  exact heq ▸ (hWc.union hfWc).compl

end Involution

end ExtremallyDisconnected

/-! ### 2. Boolean Groups, Symmetric-Difference Bases, and Malykhin's Theorem -/

namespace Group

section Definitions

/-- A group $G$ is a *Boolean group* if every element satisfies $g^2 = 1$. -/
@[expose, to_additive PaperLib.AddGroup.IsBooleanAddGroup
  /-- An additive group $G$ is a *Boolean additive group* if every element satisfies
  $2 \cdot g = 0$. -/]
def IsBooleanGroup (G : Type*) [Group G] : Prop := ∀ g : G, g ^ 2 = 1

/-- Definitional expansion of `PaperLib.Group.IsBooleanGroup`. -/
@[to_additive PaperLib.AddGroup.isBooleanAddGroup_def
  /-- Definitional expansion of `PaperLib.AddGroup.IsBooleanAddGroup`. -/]
lemma isBooleanGroup_def (G : Type*) [Group G] : IsBooleanGroup G = (∀ g : G, g ^ 2 = 1) := rfl

/-- Characterization of `PaperLib.Group.IsBooleanGroup`: every element satisfies $g^2 = 1$. -/
@[to_additive (attr := grind =) PaperLib.AddGroup.isBooleanAddGroup_iff
  /-- Characterization of `PaperLib.AddGroup.IsBooleanAddGroup`:
  every element satisfies $2 \cdot g = 0$. -/]
theorem isBooleanGroup_iff {G : Type*} [Group G] : IsBooleanGroup G ↔ ∀ g : G, g ^ 2 = 1 := Iff.rfl

/-- A group $G$ is Boolean if and only if $g \cdot g = 1$ for every $g \in G$. -/
@[to_additive PaperLib.AddGroup.isBooleanAddGroup_iff_add_self_eq_zero
  /-- An additive group $G$ is Boolean iff $g + g = 0$ for every $g \in G$. -/]
theorem isBooleanGroup_iff_mul_self_eq_one {G : Type*} [Group G] :
    IsBooleanGroup G ↔ ∀ g : G, g * g = 1 := by simp [isBooleanGroup_iff, sq]

/-- A group $G$ is Boolean if and only if $g^{-1} = g$ for every $g \in G$. -/
@[to_additive PaperLib.AddGroup.isBooleanAddGroup_iff_neg_eq_self
  /-- An additive group $G$ is Boolean if and only if $-g = g$ for every $g \in G$. -/]
theorem isBooleanGroup_iff_inv_eq_self {G : Type*} [Group G] :
    IsBooleanGroup G ↔ ∀ g : G, g⁻¹ = g := by
  simp_rw [isBooleanGroup_iff_mul_self_eq_one, inv_eq_iff_mul_eq_one]

/-- A group $G$ is Boolean if and only if every non-identity element $g \neq 1$ has order $2$. -/
@[to_additive PaperLib.AddGroup.isBooleanAddGroup_iff_addOrderOf_eq_two
  /-- An additive group $G$ is Boolean if and only if every nonzero element $g \neq 0$
  has additive order $2$. -/]
theorem isBooleanGroup_iff_orderOf_eq_two {G : Type*} [Group G] :
    IsBooleanGroup G ↔ ∀ g : G, g ≠ 1 → orderOf g = 2 := by
  rw [isBooleanGroup_iff]; refine ⟨fun h g hg ↦ ?_, fun h g ↦ ?_⟩
  · exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one (h g))).resolve_left
      (mt orderOf_eq_one_iff.mp hg)
  · rcases eq_or_ne g 1 with rfl | hg
    · exact one_pow 2
    · rw [← h g hg, pow_orderOf_eq_one]

/-- In a Boolean group, $g \cdot g = 1$ for every element $g$. -/
@[to_additive /-- In a Boolean additive group, $g + g = 0$ for every element $g$. -/]
theorem IsBooleanGroup.mul_self {G : Type*} [Group G] (hG : IsBooleanGroup G) (g : G) :
    g * g = 1 := isBooleanGroup_iff_mul_self_eq_one.mp hG g

/-- In a Boolean group, $g^{-1} = g$ for every element $g$. -/
@[to_additive /-- In a Boolean additive group, $-g = g$ for every element $g$. -/]
theorem IsBooleanGroup.inv_eq_self {G : Type*} [Group G] (hG : IsBooleanGroup G) (g : G) :
    g⁻¹ = g := isBooleanGroup_iff_inv_eq_self.mp hG g

/-- Every Boolean group is commutative. -/
@[to_additive /-- Every Boolean additive group is commutative. -/]
theorem IsBooleanGroup.mul_comm {G : Type*} [Group G] (hG : IsBooleanGroup G) (x y : G) :
    x * y = y * x := by
  calc x * y = (x * y)⁻¹ := (hG.inv_eq_self (x * y)).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hG.inv_eq_self, hG.inv_eq_self]

/-- Any group admitting an injective monoid homomorphism into a Boolean group is Boolean. -/
@[to_additive /-- Any additive group admitting an injective additive monoid homomorphism into a
  Boolean additive group is Boolean. -/]
theorem IsBooleanGroup.of_injective {H G : Type*} [Group H] [Group G] (hG : IsBooleanGroup G)
    {f : H →* G} (hf : Injective f) : IsBooleanGroup H :=
  isBooleanGroup_iff.mpr fun h ↦ hf <| by rw [map_pow, hG (f h), map_one]

/-- Every subgroup of a Boolean group is Boolean. -/
@[to_additive /-- Every additive subgroup of a Boolean additive group is Boolean. -/]
theorem IsBooleanGroup.subgroup {G : Type*} [Group G] (hG : IsBooleanGroup G) (H : Subgroup G) :
    IsBooleanGroup H := hG.of_injective H.subtype_injective

/-- Any group receiving a surjective monoid homomorphism from a Boolean group is Boolean. -/
@[to_additive /-- Any additive group receiving a surjective additive monoid homomorphism from a
  Boolean additive group is Boolean. -/]
theorem IsBooleanGroup.of_surjective {G Q : Type*} [Group G] [Group Q] (hG : IsBooleanGroup G)
    {f : G →* Q} (hf : Surjective f) : IsBooleanGroup Q :=
  isBooleanGroup_iff.mpr <| hf.forall.mpr fun g ↦ by rw [← map_pow, hG g, map_one]

/-- Every quotient of a Boolean group by a normal subgroup is Boolean. -/
@[to_additive /-- Every quotient of a Boolean additive group by a normal additive subgroup is
  Boolean. -/]
theorem IsBooleanGroup.quotient {G : Type*} [Group G] (hG : IsBooleanGroup G) (N : Subgroup G)
    [N.Normal] : IsBooleanGroup (G ⧸ N) :=
  hG.of_surjective (f := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- The binary product of two Boolean groups is Boolean. -/
@[to_additive PaperLib.AddGroup.IsBooleanAddGroup.prod
  /-- The binary product of two Boolean additive groups is Boolean. -/]
theorem IsBooleanGroup.prod {G H : Type*} [Group G] [Group H] (hG : IsBooleanGroup G)
    (hH : IsBooleanGroup H) : IsBooleanGroup (G × H) :=
  isBooleanGroup_iff.mpr fun ⟨g, h⟩ ↦ Prod.ext (hG g) (hH h)

/-- An arbitrary Cartesian product of Boolean groups is Boolean. -/
@[to_additive /-- An arbitrary Cartesian product of Boolean additive groups is Boolean. -/]
theorem IsBooleanGroup.pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (h : ∀ i, IsBooleanGroup (G i)) : IsBooleanGroup (∀ i, G i) :=
  isBooleanGroup_iff.mpr fun f ↦ funext fun i ↦ h i (f i)

/-- Multiplicative group isomorphisms preserve `PaperLib.Group.IsBooleanGroup`. -/
@[to_additive PaperLib.AddGroup.isBooleanAddGroup_congr
  /-- Additive group isomorphisms preserve `PaperLib.AddGroup.IsBooleanAddGroup`. -/]
theorem isBooleanGroup_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsBooleanGroup G ↔ IsBooleanGroup H :=
  ⟨fun h ↦ h.of_surjective (f := e.toMonoidHom) e.surjective,
    fun h ↦ h.of_injective (f := e.toMonoidHom) e.injective⟩

end Definitions

end Group

namespace AddGroup

section BenchmarksAndStructure

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- Positive benchmark: `ZMod 2` is a Boolean additive group. -/
theorem isBooleanAddGroup_zmod_two : IsBooleanAddGroup (ZMod 2) :=
  isBooleanAddGroup_iff.mpr fun g ↦ by rcases zmod_two_eq_zero_or_one g with rfl | rfl <;> decide

/-- Positive benchmark: any product `ι → ZMod 2` is a Boolean additive group. -/
theorem isBooleanAddGroup_pi_zmod_two (ι : Type*) : IsBooleanAddGroup (ι → ZMod 2) :=
  IsBooleanAddGroup.pi fun _ ↦ isBooleanAddGroup_zmod_two

/-- Positive benchmark: any finitely supported direct sum `ι →₀ ZMod 2` is a Boolean additive
group. -/
theorem isBooleanAddGroup_finsupp_zmod_two (ι : Type*) : IsBooleanAddGroup (ι →₀ ZMod 2) :=
  (isBooleanAddGroup_pi_zmod_two ι).of_injective
    (f := FunLike.coeAddMonoidHom (ι →₀ ZMod 2) ι (fun _ ↦ ZMod 2)) DFunLike.coe_injective

/-- Negative benchmark: `ZMod 3` is not a Boolean additive group. -/
theorem not_isBooleanAddGroup_zmod_three : ¬ IsBooleanAddGroup (ZMod 3) := by
  rw [isBooleanAddGroup_iff]; exact fun h ↦ absurd (h 1) (by decide)

/-- Negative benchmark: `ℤ` is not a Boolean additive group. -/
theorem not_isBooleanAddGroup_int : ¬ IsBooleanAddGroup ℤ := by
  rw [isBooleanAddGroup_iff_add_self_eq_zero]
  intro h; have h1 : (1 : ℤ) + 1 = 0 := h 1; omega

private noncomputable def finsuppZModTwoEquivFinset (E : Type u) [DecidableEq E] :
    (E →₀ ZMod 2) ≃ Finset E where
  toFun f := f.support
  invFun s := Finsupp.indicator s (fun _ _ ↦ (1 : ZMod 2))
  left_inv f := by
    ext i; simp only [Finsupp.indicator_apply, Finsupp.mem_support_iff]
    rcases zmod_two_eq_zero_or_one (f i) with hi | hi <;> simp [hi]
  right_inv s := by
    ext i; simp only [Finsupp.mem_support_iff, Finsupp.indicator_apply]
    split_ifs with hi <;> simp [hi]

/-- Every Boolean additive group $B$ is isomorphic as an additive group to a finitely supported
direct sum $\bigoplus_{i \in E} \mathbb{Z}/2\mathbb{Z}$ for a type $E$ in the same universe. -/
theorem IsBooleanAddGroup.exists_finsupp_zmod_two_addEquiv {B : Type u} [AddGroup B]
    (hB : IsBooleanAddGroup B) : ∃ E : Type u, Nonempty (B ≃+ (E →₀ ZMod 2)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : AddCommGroup B := { ‹AddGroup B› with add_comm := hB.add_comm }
  let _ : Module (ZMod 2) B := AddCommGroup.zmodModule hB
  exact ⟨Module.Basis.ofVectorSpaceIndex (ZMod 2) B,
    ⟨(Module.Basis.ofVectorSpace (ZMod 2) B).repr.toAddEquiv⟩⟩

/-- **Symmetric-difference representation of Boolean additive groups**: every Boolean additive
group $B$ admits a bijection $e : B \simeq \mathrm{Finset}\,E$ onto finite subsets of a basis $E$
sending $0$ to $\emptyset$ and $x + y$ to $e(x) \mathbin{\triangle} e(y)$. -/
theorem IsBooleanAddGroup.exists_finset_symmDiff_equiv {B : Type u} [AddGroup B]
    (hB : IsBooleanAddGroup B) :
    ∃ (E : Type u) (_ : DecidableEq E) (e : B ≃ Finset E),
      e 0 = ∅ ∧ ∀ x y : B, e (x + y) = symmDiff (e x) (e y) := by
  obtain ⟨E, ⟨φ⟩⟩ := hB.exists_finsupp_zmod_two_addEquiv
  let decE : DecidableEq E := Classical.decEq E
  refine ⟨E, decE, φ.toEquiv.trans (finsuppZModTwoEquivFinset E), ?_, fun x y ↦ ?_⟩
  · change (φ 0).support = ∅; simp
  · change (φ (x + y)).support = symmDiff (φ x).support (φ y).support
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [map_add]; ext i
    simp only [Finset.mem_symmDiff, Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply]
    rcases zmod_two_eq_zero_or_one (φ x i) with hx | hx <;>
      rcases zmod_two_eq_zero_or_one (φ y i) with hy | hy <;> simp [hx, hy, h11]

private lemma mk_eq_of_mk_finset_eq {E₁ E₂ : Type u} (h : #(Finset E₁) = #(Finset E₂)) :
    #E₁ = #E₂ := by
  classical
  by_cases hfin₁ : Finite E₁
  · let _ : Fintype E₁ := Fintype.ofFinite E₁
    have h₁ : #(Finset E₁) = ((2 ^ Fintype.card E₁ : ℕ) : Cardinal.{u}) := by simp
    have hfin₂ : Finite E₂ := by
      by_contra hinf₂
      have _ : Infinite E₂ := not_finite_iff_infinite.mp hinf₂
      have hge : ℵ₀ ≤ #(Finset E₁) := by
        rw [h, Cardinal.mk_finset_of_infinite]; exact Cardinal.aleph0_le_mk E₂
      exact Cardinal.natCast_lt_aleph0.not_ge (h₁ ▸ hge)
    let _ : Fintype E₂ := Fintype.ofFinite E₂
    have h₂ : #(Finset E₂) = ((2 ^ Fintype.card E₂ : ℕ) : Cardinal.{u}) := by simp
    have hcard : Fintype.card E₁ = Fintype.card E₂ :=
      Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.cast_inj.mp (h₁.symm.trans (h.trans h₂)))
    simp [Cardinal.mk_fintype, hcard]
  · have _ : Infinite E₁ := not_finite_iff_infinite.mp hfin₁
    have _ : Infinite E₂ := by
      rw [← not_finite_iff_infinite]; intro hfin₂
      let _ : Fintype E₂ := Fintype.ofFinite E₂
      have hge : ℵ₀ ≤ #(Finset E₂) := by
        rw [← h, Cardinal.mk_finset_of_infinite]; exact Cardinal.aleph0_le_mk E₁
      rw [Cardinal.mk_finset_of_fintype] at hge
      exact (Cardinal.natCast_lt_aleph0 (n := 2 ^ Fintype.card E₂)).not_ge (by simpa using hge)
    rwa [Cardinal.mk_finset_of_infinite, Cardinal.mk_finset_of_infinite] at h

/-- **Cardinal isomorphism classification of Boolean additive groups**: two Boolean additive groups
in the same universe are isomorphic as additive groups if and only if they have the same
cardinality. -/
theorem IsBooleanAddGroup.nonempty_addEquiv_iff_mk_eq {B₁ B₂ : Type u} [AddGroup B₁] [AddGroup B₂]
    (hB₁ : IsBooleanAddGroup B₁) (hB₂ : IsBooleanAddGroup B₂) :
    Nonempty (B₁ ≃+ B₂) ↔ #B₁ = #B₂ := by
  refine ⟨fun ⟨e⟩ ↦ Cardinal.mk_congr e.toEquiv, fun hmk ↦ ?_⟩
  obtain ⟨E₁, ⟨φ₁⟩⟩ := hB₁.exists_finsupp_zmod_two_addEquiv
  obtain ⟨E₂, ⟨φ₂⟩⟩ := hB₂.exists_finsupp_zmod_two_addEquiv
  classical
  have hfin₁ : #B₁ = #(Finset E₁) :=
    Cardinal.mk_congr (φ₁.toEquiv.trans (finsuppZModTwoEquivFinset E₁))
  have hfin₂ : #B₂ = #(Finset E₂) :=
    Cardinal.mk_congr (φ₂.toEquiv.trans (finsuppZModTwoEquivFinset E₂))
  obtain ⟨σ⟩ := Cardinal.eq.mp (mk_eq_of_mk_finset_eq (hfin₁.symm.trans (hmk.trans hfin₂)))
  let _ : AddCommGroup B₁ := { ‹AddGroup B₁› with add_comm := hB₁.add_comm }
  let _ : AddCommGroup B₂ := { ‹AddGroup B₂› with add_comm := hB₂.add_comm }
  exact ⟨φ₁.trans ((Finsupp.domLCongr (R := ZMod 2) σ).toAddEquiv.trans φ₂.symm)⟩

/-- Every infinite Boolean additive group $B$ is isomorphic as an additive group to
`((#B).ord.ToType →₀ ZMod 2)`. -/
theorem IsBooleanAddGroup.nonempty_addEquiv_finsupp_ord_toType {B : Type u} [AddGroup B]
    [Infinite B] (hB : IsBooleanAddGroup B) :
    Nonempty (B ≃+ ((#B).ord.ToType →₀ ZMod 2)) := by
  classical
  rw [hB.nonempty_addEquiv_iff_mk_eq (isBooleanAddGroup_finsupp_zmod_two _)]
  have _ : Infinite (#B).ord.ToType := by
    rw [← Cardinal.aleph0_le_mk_iff, Cardinal.mk_ord_toType]; exact Cardinal.aleph0_le_mk B
  rw [Cardinal.mk_congr (finsuppZModTwoEquivFinset (#B).ord.ToType),
    Cardinal.mk_finset_of_infinite, Cardinal.mk_ord_toType]

/-- A Boolean additive group $B$ is isomorphic to `((#B).ord.ToType →₀ ZMod 2)` if and only if $B$
is infinite. -/
theorem IsBooleanAddGroup.nonempty_addEquiv_finsupp_ord_toType_iff_infinite {B : Type u}
    [AddGroup B] (hB : IsBooleanAddGroup B) :
    Nonempty (B ≃+ ((#B).ord.ToType →₀ ZMod 2)) ↔ Infinite B := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun _ ↦ hB.nonempty_addEquiv_finsupp_ord_toType⟩
  rw [← not_finite_iff_infinite]; intro hfin
  classical
  let _ : Fintype B := Fintype.ofFinite B
  have hfin_ord : Finite (#B).ord.ToType := by
    rw [← Cardinal.mk_lt_aleph0_iff, Cardinal.mk_ord_toType]
    exact Cardinal.mk_lt_aleph0 B
  let _ : Fintype (#B).ord.ToType := Fintype.ofFinite (#B).ord.ToType
  have hcard_ord : Fintype.card (#B).ord.ToType = Fintype.card B :=
    Nat.cast_inj.mp <| (Cardinal.mk_fintype _).symm.trans
      ((Cardinal.mk_ord_toType (#B)).trans (Cardinal.mk_fintype B))
  have hcard_eq : Fintype.card B = 2 ^ Fintype.card B := by
    simpa [Fintype.card_finset, hcard_ord] using
      Fintype.card_congr (e.toEquiv.trans (finsuppZModTwoEquivFinset (#B).ord.ToType))
  exact (Nat.lt_two_pow_self (n := Fintype.card B)).ne hcard_eq

/-- Every countable Boolean additive group embeds via an injective additive homomorphism into the
countable direct sum `ℕ →₀ ZMod 2`. -/
theorem IsBooleanAddGroup.exists_injective_addMonoidHom_finsupp_nat_zmod_two {B : Type*}
    [AddGroup B] [Countable B] (hB : IsBooleanAddGroup B) :
    ∃ ψ : B →+ (ℕ →₀ ZMod 2), Injective ψ := by
  obtain ⟨E, ⟨φ⟩⟩ := hB.exists_finsupp_zmod_two_addEquiv
  have _ : Countable (E →₀ ZMod 2) := φ.symm.injective.countable
  have _ : Countable E :=
    (Finsupp.single_left_injective (b := (1 : ZMod 2)) one_ne_zero).countable
  obtain ⟨ι, hι⟩ := exists_injective_nat E
  exact ⟨(Finsupp.mapDomain.addMonoidHom ι).comp φ.toAddMonoidHom,
    (Finsupp.mapDomain_injective hι).comp φ.injective⟩

/-- Every countable Boolean additive group embeds via an injective additive homomorphism into the
countable product `ℕ → ZMod 2`. -/
theorem IsBooleanAddGroup.exists_injective_addMonoidHom_pi_nat_zmod_two {B : Type*}
    [AddGroup B] [Countable B] (hB : IsBooleanAddGroup B) :
    ∃ ψ : B →+ (ℕ → ZMod 2), Injective ψ := by
  obtain ⟨ψ₀, hψ₀⟩ := hB.exists_injective_addMonoidHom_finsupp_nat_zmod_two
  exact ⟨(FunLike.coeAddMonoidHom (ℕ →₀ ZMod 2) ℕ (fun _ ↦ ZMod 2)).comp ψ₀,
    DFunLike.coe_injective.comp hψ₀⟩
end BenchmarksAndStructure
end AddGroup

namespace TopologicalGroup

/-- **Malykhin's theorem (1975)**: every $T_0$ extremally disconnected topological group contains
an open (and hence clopen) Boolean subgroup. -/
@[to_additive PaperLib.TopologicalAddGroup.exists_openAddSubgroup_isBooleanAddGroup
  /-- **Malykhin's theorem (1975), additive form**: every $T_0$ extremally disconnected additive
  topological group contains an open (and hence clopen) Boolean additive subgroup. -/]
theorem exists_openSubgroup_isBooleanGroup (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T0Space G] [ExtremallyDisconnected G] :
    ∃ B : OpenSubgroup G, Group.IsBooleanGroup B := by
  let F : Set G := {g : G | g⁻¹ = g}
  have hFc : IsClopen F :=
    ExtremallyDisconnected.isClopen_fixedPoints_of_involutive continuous_inv inv_inv
  obtain ⟨V, hVo, h1V, hVV⟩ := exists_open_nhds_one_mul_subset (hFc.2.mem_nhds inv_one)
  have hV_inv : ∀ ⦃x : G⦄, x ∈ V → x⁻¹ = x := fun x hx ↦ hVV ⟨x, hx, 1, h1V, mul_one x⟩
  have hV_sq : ∀ ⦃x : G⦄, x ∈ V → x ^ 2 = 1 := fun x hx ↦ by
    rw [sq, ← inv_eq_iff_mul_eq_one]; exact hV_inv hx
  have hV_comm : ∀ ⦃x y : G⦄, x ∈ V → y ∈ V → Commute x y := fun x y hx hy ↦ by
    change x * y = y * x
    calc x * y = (x * y)⁻¹ := (hVV (Set.mul_mem_mul hx hy)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hV_inv hy, hV_inv hx]
  let H : Subgroup G := Subgroup.closure V
  have hcommV : ∀ ⦃x : G⦄, x ∈ V → ∀ ⦃b : G⦄, b ∈ H → Commute x b := fun x hx b hb ↦
    Subgroup.closure_induction (fun y hy ↦ hV_comm hx hy) (Commute.one_right x)
      (fun _ _ _ _ ha hb' ↦ ha.mul_right hb') (fun _ _ ha ↦ ha.inv_right) hb
  have hcommH : ∀ ⦃a : G⦄, a ∈ H → ∀ ⦃b : G⦄, b ∈ H → Commute a b := fun a ha b hb ↦
    Subgroup.closure_induction (fun x hx ↦ hcommV hx hb) (Commute.one_left b)
      (fun _ _ _ _ ha₁ ha₂ ↦ ha₁.mul_left ha₂) (fun _ _ ha₁ ↦ ha₁.inv_left) ha
  have hsqH : ∀ ⦃a : G⦄, a ∈ H → a ^ 2 = 1 := fun a ha ↦
    Subgroup.closure_induction (fun x hx ↦ hV_sq hx) (one_pow 2)
      (fun x y hx hy ihx ihy ↦ by rw [(hcommH hx hy).mul_pow, ihx, ihy, mul_one])
      (fun x _ ihx ↦ by rw [inv_pow, ihx, inv_one]) ha
  have hHo : IsOpen (H : Set G) := by
    rw [show (H : Set G) = ⋃ h ∈ H, h • V by
      ext x; simp only [SetLike.mem_coe, Set.mem_iUnion, exists_prop]
      exact ⟨fun hx ↦ ⟨x, hx, 1, h1V, mul_one x⟩,
        fun ⟨h, hh, v, hv, hhv⟩ ↦ hhv ▸ H.mul_mem hh (Subgroup.subset_closure hv)⟩]
    exact isOpen_biUnion fun h _ ↦ hVo.smul h
  exact ⟨⟨H, hHo⟩, Group.isBooleanGroup_iff.mpr fun b ↦ Subtype.ext (hsqH b.property)⟩

private def IndiscreteZMod3 : Type := Multiplicative (ZMod 3)

private instance : Group IndiscreteZMod3 := inferInstanceAs (Group (Multiplicative (ZMod 3)))

private instance : Fintype IndiscreteZMod3 := inferInstanceAs (Fintype (Multiplicative (ZMod 3)))

private instance : Nontrivial IndiscreteZMod3 :=
  inferInstanceAs (Nontrivial (Multiplicative (ZMod 3)))

private instance : TopologicalSpace IndiscreteZMod3 where
  IsOpen U := U = ∅ ∨ U = Set.univ
  isOpen_univ := Or.inr rfl
  isOpen_inter := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  isOpen_sUnion S hS := by
    rcases (⋃₀ S).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
    · exact Or.inl hemp
    · rcases Set.mem_sUnion.mp hx with ⟨U, hUS, hxU⟩
      exact (hS U hUS).elim (fun h ↦ (h ▸ hxU).elim) fun h ↦
        Or.inr (Set.eq_univ_of_forall fun y ↦ Set.mem_sUnion_of_mem (h ▸ trivial) hUS)

/-- **Sharpness of `T0Space` in Malykhin's theorem**: `Multiplicative (ZMod 3)` equipped with the
indiscrete topology is a finite nontrivial extremally disconnected topological group failing
`T0Space` that possesses no open Boolean subgroup. -/
theorem exists_extremallyDisconnected_no_openSubgroup_isBooleanGroup :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      Finite G ∧ Nontrivial G ∧ IsTopologicalGroup G ∧ ExtremallyDisconnected G ∧
        ¬ T0Space G ∧ ¬ ∃ B : OpenSubgroup G, Group.IsBooleanGroup B := by
  have htop_grp : IsTopologicalGroup IndiscreteZMod3 :=
    { continuous_mul := continuous_def.mpr fun _ hU ↦ hU.elim (· ▸ isOpen_empty) (· ▸ isOpen_univ)
      continuous_inv := continuous_def.mpr fun _ hU ↦ hU.elim (· ▸ isOpen_empty) (· ▸ isOpen_univ) }
  have hed : ExtremallyDisconnected IndiscreteZMod3 := ⟨fun U _ ↦ by
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · rw [Set.eq_univ_of_forall fun y ↦ mem_closure_iff.mpr fun W hWo hyW ↦
        ⟨x, (hWo.resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨y, hyW⟩)) ▸ trivial, hx⟩]
      exact isOpen_univ⟩
  have hnot_t0 : ¬ T0Space IndiscreteZMod3 := fun _ ↦ by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne IndiscreteZMod3
    exact hxy <| (inseparable_iff_forall_isOpen.mpr fun U hUo ↦ by
      rcases hUo with rfl | rfl <;> simp).eq
  have hno_bool : ¬ ∃ B : OpenSubgroup IndiscreteZMod3, Group.IsBooleanGroup B := by
    rintro ⟨B, hB⟩
    have hBu : (B : Set IndiscreteZMod3) = Set.univ :=
      B.isOpen.resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨1, B.one_mem⟩)
    let g0 : IndiscreteZMod3 := Multiplicative.ofAdd (1 : ZMod 3)
    have hg0 : g0 ∈ B := SetLike.mem_coe.mp (hBu.symm ▸ Set.mem_univ g0)
    have hval : (1 : ZMod 3) + 1 = 0 :=
      Multiplicative.ofAdd.injective (congrArg Subtype.val (hB.mul_self ⟨g0, hg0⟩))
    exact absurd hval (by decide)
  exact ⟨IndiscreteZMod3, inferInstance, inferInstance, inferInstance, inferInstance,
    htop_grp, hed, hnot_t0, hno_bool⟩

end TopologicalGroup

/-! ### 3. Ulam Measurable Cardinals and Isbell's Theorem (1955) -/

namespace Cardinal

section UlamMeasurable

/-- A cardinal $\kappa$ is *Ulam measurable* if the canonical type `κ.ord.ToType` of cardinality
$\kappa$ carries a countably complete (`CountableInterFilter`) nonprincipal ultrafilter. -/
@[expose] def IsUlamMeasurable (κ : _root_.Cardinal.{u}) : Prop :=
  ∃ U : Ultrafilter κ.ord.ToType,
    CountableInterFilter (U : Filter κ.ord.ToType) ∧ (U : Filter κ.ord.ToType).IsNonprincipal

/-- Definitional expansion of `PaperLib.Cardinal.IsUlamMeasurable`. -/
lemma isUlamMeasurable_def (κ : _root_.Cardinal.{u}) :
    IsUlamMeasurable κ = (∃ U : Ultrafilter κ.ord.ToType,
      CountableInterFilter (U : Filter κ.ord.ToType) ∧
        (U : Filter κ.ord.ToType).IsNonprincipal) := rfl

/-- Characterization of `PaperLib.Cardinal.IsUlamMeasurable` via a countably complete nonprincipal
ultrafilter on `κ.ord.ToType`. -/
@[grind =] theorem isUlamMeasurable_iff {κ : _root_.Cardinal.{u}} :
    IsUlamMeasurable κ ↔ ∃ U : Ultrafilter κ.ord.ToType,
      CountableInterFilter (U : Filter κ.ord.ToType) ∧
        (U : Filter κ.ord.ToType).IsNonprincipal := Iff.rfl

private lemma countableInterFilter_map {α β : Type*} {F : Filter α} [CountableInterFilter F]
    (g : α → β) : CountableInterFilter (Filter.map g F) where
  countable_sInter_mem S hSc hS := by
    rw [Filter.mem_map, show g ⁻¹' ⋂₀ S = ⋂₀ ((fun s ↦ g ⁻¹' s) '' S) by ext; simp]
    exact (countable_sInter_mem (hSc.image _)).mpr (by rintro _ ⟨s, hs, rfl⟩; exact hS s hs)

/-- For any type `X`, its cardinality `#X` is Ulam measurable if and only if `X` carries a
countably complete nonprincipal ultrafilter. -/
theorem isUlamMeasurable_mk_iff {X : Type u} :
    IsUlamMeasurable (#X) ↔
      ∃ U : Ultrafilter X, CountableInterFilter (U : Filter X) ∧ (U : Filter X).IsNonprincipal := by
  obtain ⟨e⟩ := _root_.Cardinal.eq.mp (_root_.Cardinal.mk_ord_toType (#X))
  rw [isUlamMeasurable_iff]
  exact ⟨fun ⟨U, _, hUnp⟩ ↦ ⟨U.map e, countableInterFilter_map e,
      hUnp.map_of_injective e.injective⟩,
    fun ⟨U, _, hUnp⟩ ↦ ⟨U.map e.symm, countableInterFilter_map e.symm,
      hUnp.map_of_injective e.symm.injective⟩⟩

/-- Pushing along an injection preserves Ulam measurability of cardinalities. -/
theorem IsUlamMeasurable.of_injective {X Y : Type u} {f : X → Y} (hf : Injective f)
    (hX : IsUlamMeasurable (#X)) : IsUlamMeasurable (#Y) := by
  obtain ⟨U, _, hUnp⟩ := isUlamMeasurable_mk_iff.mp hX
  exact isUlamMeasurable_mk_iff.mpr ⟨U.map f, countableInterFilter_map f, hUnp.map_of_injective hf⟩

/-- Upward monotonicity of Ulam measurability. -/
theorem IsUlamMeasurable.mono {κ μ : _root_.Cardinal.{u}} (h : κ ≤ μ) (hκ : IsUlamMeasurable κ) :
    IsUlamMeasurable μ := by
  obtain ⟨f⟩ := (_root_.Cardinal.le_def _ _).mp
    (show #κ.ord.ToType ≤ #μ.ord.ToType by simpa [_root_.Cardinal.mk_ord_toType] using h)
  have hκ' : IsUlamMeasurable (#κ.ord.ToType) := by rwa [_root_.Cardinal.mk_ord_toType]
  have hμ' := hκ'.of_injective f.injective
  rwa [_root_.Cardinal.mk_ord_toType] at hμ'

/-- Every Ulam measurable cardinal is strictly uncountable ($\aleph_0 < \kappa$). -/
theorem IsUlamMeasurable.aleph0_lt {κ : _root_.Cardinal.{u}} (hκ : IsUlamMeasurable κ) :
    ℵ₀ < κ := by
  by_contra! hle
  obtain ⟨U, _, hUnp⟩ := hκ
  have _ : Countable κ.ord.ToType := by
    rw [← _root_.Cardinal.mk_le_aleph0_iff, _root_.Cardinal.mk_ord_toType]; exact hle
  have hinter : (⋂ x : κ.ord.ToType, ({x} : Set κ.ord.ToType)ᶜ) ∈ (U : Filter _) :=
    countable_iInter_mem.mpr fun x ↦ Filter.isNonprincipal_iff.mp hUnp x
  rw [show (⋂ x : κ.ord.ToType, ({x} : Set κ.ord.ToType)ᶜ) = ∅ by ext; simp] at hinter
  exact U.empty_notMem hinter

/-- `0` is not Ulam measurable. -/
theorem not_isUlamMeasurable_zero : ¬ IsUlamMeasurable (0 : _root_.Cardinal.{u}) :=
  fun h ↦ (_root_.Cardinal.aleph0_pos.trans h.aleph0_lt).false

/-- No finite cardinal `(n : Cardinal)` is Ulam measurable. -/
theorem not_isUlamMeasurable_natCast (n : ℕ) : ¬ IsUlamMeasurable (n : _root_.Cardinal.{u}) :=
  fun h ↦ ((_root_.Cardinal.natCast_lt_aleph0 (n := n)).trans h.aleph0_lt).false

/-- `ℵ₀` is not Ulam measurable. -/
theorem not_isUlamMeasurable_aleph0 : ¬ IsUlamMeasurable (ℵ₀ : _root_.Cardinal.{u}) :=
  fun h ↦ h.aleph0_lt.false

/-- Every measurable cardinal (`Cardinal.IsMeasurable`) is Ulam measurable. -/
theorem IsMeasurable.isUlamMeasurable {κ : _root_.Cardinal.{u}} (hκ : κ.IsMeasurable) :
    IsUlamMeasurable κ := by
  obtain ⟨hω, U, hcomp, hnp⟩ := _root_.Cardinal.isMeasurable_iff.mp hκ
  refine ⟨U, ⟨fun S hSc hS ↦ ?_⟩, hnp⟩
  rw [Set.sInter_eq_iInter]
  exact Filter.isKappaComplete_iff.mp hcomp
    ((_root_.Cardinal.le_aleph0_iff_set_countable.mpr hSc).trans_lt hω) (fun s : S ↦ s.val) fun s ↦
      hS s.val s.property

/-- **Ulam's theorem**: if at least one Ulam measurable cardinal $\mu$ exists in universe `u`, then
the least Ulam measurable cardinal `sInf {ν | IsUlamMeasurable ν}` is measurable
(`Cardinal.IsMeasurable`). -/
theorem isMeasurable_sInf_isUlamMeasurable {μ : _root_.Cardinal.{u}} (hμ : IsUlamMeasurable μ) :
    (sInf {ν : _root_.Cardinal.{u} | IsUlamMeasurable ν}).IsMeasurable := by
  let S : Set _root_.Cardinal.{u} := {ν : _root_.Cardinal.{u} | IsUlamMeasurable ν}
  set κ : _root_.Cardinal.{u} := sInf S
  have hne_S : S.Nonempty := ⟨μ, hμ⟩
  have hκ : IsUlamMeasurable κ := csInf_mem hne_S
  have hω : ℵ₀ < κ := IsUlamMeasurable.aleph0_lt hκ
  obtain ⟨U, hUc, hUnp⟩ := hκ
  refine _root_.Cardinal.isMeasurable_iff.mpr ⟨hω, U,
    Filter.isKappaComplete_iff.mpr fun {ι} hι f hf ↦ ?_, hUnp⟩
  by_contra hnot
  have hne_ι : Nonempty ι := by
    by_contra hemp; have _ : IsEmpty ι := not_nonempty_iff.mp hemp; exact hnot (by simp)
  obtain ⟨i₀⟩ := hne_ι
  have hE : (⋂ i, f i)ᶜ ∈ (U : Filter κ.ord.ToType) :=
    Ultrafilter.compl_mem_iff_notMem.mpr hnot
  classical
  let g (x : κ.ord.ToType) : ι := if hx : ∃ i : ι, x ∉ f i then hx.choose else i₀
  let V : Ultrafilter ι := U.map g
  have hnot_ι : ¬ IsUlamMeasurable (#ι) := fun hι_ulam ↦
    hι.not_ge (csInf_le (OrderBot.bddBelow S) hι_ulam)
  have hnot_np : ¬ (V : Filter ι).IsNonprincipal := fun hnpV ↦
    hnot_ι (isUlamMeasurable_mk_iff.mpr ⟨V, countableInterFilter_map g, hnpV⟩)
  rw [Filter.isNonprincipal_iff] at hnot_np
  push Not at hnot_np
  obtain ⟨j, hj⟩ := hnot_np
  have hg_mem : {x : κ.ord.ToType | g x = j} ∈ (U : Filter κ.ord.ToType) :=
    Ultrafilter.compl_notMem_iff.mp hj
  obtain ⟨x, ⟨hxE, hgx⟩, hxfj⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hE hg_mem) (hf j))
  have hex : ∃ i : ι, x ∉ f i := by simpa using hxE
  have hgx_eq : g x = hex.choose := dite_eq_left hex
  have hx_not : x ∉ f (g x) := hgx_eq ▸ hex.choose_spec
  exact hx_not (hgx.symm ▸ hxfj)

/-- **Ulam's theorem, existential form**: below every Ulam measurable cardinal $\mu$ lies a
measurable cardinal $\kappa \le \mu$. -/
theorem exists_le_isMeasurable_of_isUlamMeasurable {μ : _root_.Cardinal.{u}}
    (hμ : IsUlamMeasurable μ) : ∃ κ : _root_.Cardinal.{u}, κ ≤ μ ∧ κ.IsMeasurable :=
  ⟨sInf {ν : _root_.Cardinal.{u} | IsUlamMeasurable ν},
    csInf_le (OrderBot.bddBelow _) hμ, isMeasurable_sInf_isUlamMeasurable hμ⟩

/-- If $\mu$ is not Ulam measurable, then $2^\mu$ is not Ulam measurable. -/
theorem not_isUlamMeasurable_two_power {μ : _root_.Cardinal.{u}} (hμ : ¬ IsUlamMeasurable μ) :
    ¬ IsUlamMeasurable ((2 : _root_.Cardinal.{u}) ^ μ) := by
  intro h2
  obtain ⟨κ, hκ_le, hκ_meas⟩ := exists_le_isMeasurable_of_isUlamMeasurable h2
  have hμ_lt : μ < κ :=
    lt_of_not_ge fun hle ↦ hμ ((IsMeasurable.isUlamMeasurable hκ_meas).mono hle)
  exact (hκ_meas.isStrongLimit.isStrongPrelimit hμ_lt).not_ge hκ_le

/-- The continuum $\mathfrak{c} = 2^{\aleph_0}$ is not Ulam measurable. -/
theorem not_isUlamMeasurable_continuum : ¬ IsUlamMeasurable _root_.Cardinal.continuum.{u} := by
  rw [← _root_.Cardinal.two_power_aleph0]
  exact not_isUlamMeasurable_two_power not_isUlamMeasurable_aleph0

/-- $\aleph_1$ is not Ulam measurable. -/
theorem not_isUlamMeasurable_aleph_one :
    ¬ IsUlamMeasurable (_root_.Cardinal.aleph 1 : _root_.Cardinal.{u}) :=
  fun h ↦ not_isUlamMeasurable_continuum (h.mono _root_.Cardinal.aleph_one_le_continuum)

/-- The cardinality of the Stone--Čech compactification `StoneCech ℕ` is not Ulam measurable in
standard Lean axioms. -/
theorem not_isUlamMeasurable_mk_stoneCech_nat : ¬ IsUlamMeasurable (#(StoneCech ℕ)) := by
  let Ψ : StoneCech ℕ → Set (Set ℕ) := fun y ↦ {S : Set ℕ | y ∈ closure (stoneCechUnit '' S)}
  have hΨ : Injective Ψ := fun y₁ y₂ hEq ↦ by
    by_contra hne
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hy₁, hy₂, hdisj⟩ := t2_separation hne
    let S : Set ℕ := stoneCechUnit ⁻¹' U₁
    have hy₁S : S ∈ Ψ y₁ := mem_closure_iff.mpr fun W hWo hy₁W ↦ by
      obtain ⟨n, hn⟩ := denseRange_stoneCechUnit.exists_mem_open (hWo.inter hU₁o) ⟨y₁, hy₁W, hy₁⟩
      exact ⟨stoneCechUnit n, hn.1, n, hn.2, rfl⟩
    have hy₂S : S ∉ Ψ y₂ := fun hy₂cl ↦ by
      obtain ⟨z, hzU₂, hzS⟩ := mem_closure_iff.mp hy₂cl U₂ hU₂o hy₂
      exact Set.disjoint_left.mp hdisj (Set.image_preimage_subset stoneCechUnit U₁ hzS) hzU₂
    exact hy₂S (hEq ▸ hy₁S)
  intro hβ
  have hPP : IsUlamMeasurable (#(Set (Set ℕ))) := hβ.of_injective hΨ
  simp only [_root_.Cardinal.mk_set, _root_.Cardinal.mk_nat] at hPP
  exact not_isUlamMeasurable_two_power
    (not_isUlamMeasurable_two_power not_isUlamMeasurable_aleph0) hPP

end UlamMeasurable

end Cardinal

/-! ### Isbell's Theorem and Sharpness Witnesses -/

namespace ExtremallyDisconnected

/-- **Isbell's theorem (1955)**: every extremally disconnected Hausdorff $P$-space whose
cardinality is not Ulam measurable carries the discrete topology. -/
theorem discreteTopology_of_isPSpace {X : Type u} [TopologicalSpace X] [T2Space X]
    [ExtremallyDisconnected X] [_root_.TopologicalSpace.IsPSpace X]
    (hX : ¬ Cardinal.IsUlamMeasurable (#X)) : DiscreteTopology X := by
  by_contra hnd
  rw [discreteTopology_iff_isOpen_singleton] at hnd
  push Not at hnd
  obtain ⟨x₀, hx₀_not_open⟩ := hnd
  let 𝒜 : Set (Set X) := {C : Set X | IsClopen C ∧ C.Nonempty ∧ x₀ ∉ C}
  let ℱ : Set (Set (Set X)) := {M : Set (Set X) | M ⊆ 𝒜 ∧ M.PairwiseDisjoint id}
  have hzorn : ∃ M, Maximal (· ∈ ℱ) M := by
    refine zorn_subset ℱ fun c hc hchain ↦
      ⟨⋃₀ c, ⟨Set.sUnion_subset fun M hM ↦ (hc hM).1, ?_⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Set.mem_sUnion.mp hC₁ with ⟨M₁, hM₁, hC₁M₁⟩
    rcases Set.mem_sUnion.mp hC₂ with ⟨M₂, hM₂, hC₂M₂⟩
    rcases hchain.total hM₁ hM₂ with h₁₂ | h₂₁
    · exact (hc hM₂).2 (h₁₂ hC₁M₁) hC₂M₂ hne
    · exact (hc hM₁).2 hC₁M₁ (h₂₁ hC₂M₂) hne
  obtain ⟨M, hM_max⟩ := hzorn
  obtain ⟨hM_sub, hM_disj⟩ := hM_max.prop
  have hx₀_cl : x₀ ∈ closure (⋃₀ M) := by
    by_contra hx₀_not_cl
    have hUo : IsOpen (⋃₀ M) := isOpen_sUnion fun C hC ↦ (hM_sub hC).1.2
    have hW_cl : IsClopen (closure (⋃₀ M))ᶜ :=
      IsClopen.compl ⟨isClosed_closure, _root_.ExtremallyDisconnected.open_closure _ hUo⟩
    have hW_ne_sing : (closure (⋃₀ M))ᶜ ≠ {x₀} := fun heq ↦ hx₀_not_open (heq ▸ hW_cl.2)
    have hex_y : ∃ y ∈ (closure (⋃₀ M))ᶜ, y ≠ x₀ := by
      by_contra! hall
      exact hW_ne_sing (Set.Subset.antisymm hall (Set.singleton_subset_iff.mpr hx₀_not_cl))
    obtain ⟨y, hyW, hy_ne⟩ := hex_y
    obtain ⟨Uy, Ux, hUyo, hUxo, hyUy, hx₀Ux, hdisj_yx⟩ := t2_separation hy_ne
    let C₀ : Set X := (closure (⋃₀ M))ᶜ ∩ closure Uy
    have hC₀_clopen : IsClopen C₀ :=
      hW_cl.inter ⟨isClosed_closure, _root_.ExtremallyDisconnected.open_closure Uy hUyo⟩
    have hC₀_ne : C₀.Nonempty := ⟨y, hyW, subset_closure hyUy⟩
    have hx₀_not_C₀ : x₀ ∉ C₀ := fun hx₀C₀ ↦ by
      obtain ⟨z, hzUx, hzUy⟩ := mem_closure_iff.mp hx₀C₀.2 Ux hUxo hx₀Ux
      exact Set.disjoint_left.mp hdisj_yx hzUy hzUx
    have hC₀_disj : ∀ C ∈ M, Disjoint C₀ C := fun C hC ↦
      Set.disjoint_left.mpr fun _ hzC₀ hzC ↦ hzC₀.1 (subset_closure (Set.mem_sUnion_of_mem hzC hC))
    have hC₀_notMem : C₀ ∉ M := fun hC₀M ↦
      let ⟨z, hz⟩ := hC₀_ne; Set.disjoint_left.mp (hC₀_disj C₀ hC₀M) hz hz
    have hins_mem : insert C₀ M ∈ ℱ :=
      ⟨Set.insert_subset ⟨hC₀_clopen, hC₀_ne, hx₀_not_C₀⟩ hM_sub,
        hM_disj.insert fun C hC _ ↦ hC₀_disj C hC⟩
    exact hC₀_notMem ((hM_max.eq_of_subset hins_mem (Set.subset_insert C₀ M)).symm ▸
      Set.mem_insert C₀ M)
  let I : Type u := ↥M
  let V : Set I → Set X := fun S ↦ ⋃ i ∈ S, i.val
  have hVo : ∀ S : Set I, IsOpen (V S) := fun S ↦ isOpen_biUnion fun i _ ↦ (hM_sub i.property).1.2
  have hV_univ : V Set.univ = ⋃₀ M := by
    ext z
    simp only [V, Set.mem_iUnion, Set.mem_univ, exists_true_left, Set.mem_sUnion]
    exact ⟨fun ⟨i, hz⟩ ↦ ⟨i.val, i.property, hz⟩, fun ⟨t, ht, hz⟩ ↦ ⟨⟨t, ht⟩, hz⟩⟩
  have hV_union : ∀ S₁ S₂ : Set I, V (S₁ ∪ S₂) = V S₁ ∪ V S₂ := fun S₁ S₂ ↦
    Set.biUnion_union S₁ S₂ _
  have hV_disj : ∀ ⦃S₁ S₂ : Set I⦄, Disjoint S₁ S₂ →
      Disjoint (closure (V S₁)) (closure (V S₂)) := fun S₁ S₂ hdisj ↦ by
    refine _root_.ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen ?_ (hVo S₁) (hVo S₂)
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    rcases Set.mem_iUnion₂.mp hz₁ with ⟨i₁, hi₁, hzi₁⟩
    rcases Set.mem_iUnion₂.mp hz₂ with ⟨i₂, hi₂, hzi₂⟩
    by_cases heq : i₁ = i₂
    · exact Set.disjoint_left.mp hdisj hi₁ (heq ▸ hi₂)
    · exact Set.disjoint_left.mp (hM_disj i₁.property i₂.property
        (Subtype.coe_ne_coe.mpr heq)) hzi₁ hzi₂
  have hcl_or : ∀ S : Set I, x₀ ∈ closure (V S) ∨ x₀ ∈ closure (V Sᶜ) := fun S ↦ by
    have hu : x₀ ∈ closure (V (S ∪ Sᶜ)) := by rwa [Set.union_compl_self, hV_univ]
    rwa [hV_union, closure_union] at hu
  let F : Filter I :=
    { sets := {S : Set I | x₀ ∈ closure (V S)}
      univ_sets := by change x₀ ∈ closure (V Set.univ); rwa [hV_univ]
      sets_of_superset := fun hS hST ↦
        closure_mono (Set.biUnion_mono hST fun _ _ ↦ Subset.rfl) hS
      inter_sets := fun {S₁ S₂} h₁ h₂ ↦ by
        have hcl_split : x₀ ∈ closure (V (S₁ ∩ S₂)) ∪ closure (V (S₁ \ S₂)) := by
          rwa [← closure_union, ← hV_union, Set.inter_union_sdiff]
        exact hcl_split.resolve_right fun hx_diff ↦
          Set.disjoint_left.mp (hV_disj disjoint_sdiff_self_left) hx_diff h₂ }
  have hF_empty : ∅ ∉ F := by simp [F, V]
  let U : Ultrafilter I :=
    { toFilter := F
      neBot' := ⟨fun hbot ↦ hF_empty (Filter.empty_mem_iff_bot.mpr hbot)⟩
      le_of_le := fun G hG hGF s hsG ↦ (hcl_or s).resolve_right fun hscF ↦
        G.empty_notMem (Set.inter_compl_self s ▸ Filter.inter_mem hsG (hGF hscF)) }
  have hU_np : (U : Filter I).IsNonprincipal := Filter.isNonprincipal_iff.mpr fun i ↦
    (hcl_or {i}).resolve_left fun hi ↦ by
      rw [show V {i} = i.val by simp [V], (hM_sub i.property).1.1.closure_eq] at hi
      exact (hM_sub i.property).2.2 hi
  have hU_seq : ∀ S : ℕ → Set I, (∀ n, S n ∈ (U : Filter I)) → (⋂ n, S n) ∈ (U : Filter I) := by
    intro S hS
    let O : ℕ → Set X := fun n ↦ closure (V (S n))
    have hO_inter : IsOpen (⋂ n, O n) :=
      _root_.TopologicalSpace.isPSpace_iff_forall_isOpen_iInter.mp ‹_› O fun n ↦
        _root_.ExtremallyDisconnected.open_closure _ (hVo (S n))
    refine (hcl_or (⋂ n, S n)).resolve_right fun hx_cl ↦ ?_
    obtain ⟨z, hzO, hzV⟩ := mem_closure_iff.mp hx_cl (⋂ n, O n) hO_inter (Set.mem_iInter.mpr hS)
    rcases Set.mem_iUnion₂.mp hzV with ⟨i, hi_compl, hzi⟩
    obtain ⟨n, hin⟩ := Set.mem_iUnion.mp (Set.compl_iInter S ▸ hi_compl)
    exact Set.disjoint_left.mp (hV_disj disjoint_compl_right) (Set.mem_iInter.mp hzO n)
      (subset_closure (Set.mem_iUnion₂.mpr ⟨i, hin, hzi⟩))
  have hU_cnt : CountableInterFilter (U : Filter I) := ⟨fun 𝒮 h𝒮c h𝒮 ↦ by
    rcases 𝒮.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨f, hf⟩ := h𝒮c.exists_surjective hne
      refine Filter.mem_of_superset (hU_seq (fun n ↦ (f n).val) fun n ↦ h𝒮 (f n).val (f n).property)
        fun i hi t ht ↦ ?_
      obtain ⟨n, hn⟩ := hf ⟨t, ht⟩
      have hin : i ∈ (f n).val := Set.mem_iInter.mp hi n
      rwa [congrArg Subtype.val hn] at hin⟩
  have hI_ulam : Cardinal.IsUlamMeasurable (#I) :=
    Cardinal.isUlamMeasurable_mk_iff.mpr ⟨U, hU_cnt, hU_np⟩
  let φ : I → X := fun i ↦ (hM_sub i.property).2.1.some
  have hφ_inj : Injective φ := fun i₁ i₂ hφeq ↦ by
    by_contra hne
    have hmem₁ : φ i₁ ∈ i₁.val := (hM_sub i₁.property).2.1.some_mem
    rw [hφeq] at hmem₁
    exact Set.disjoint_left.mp (hM_disj i₁.property i₂.property (Subtype.coe_ne_coe.mpr hne))
      hmem₁ (hM_sub i₂.property).2.1.some_mem
  exact hX (hI_ulam.of_injective hφ_inj)

/-- Contrapositive form of Isbell's theorem: any nondiscrete extremally disconnected Hausdorff
space of Ulam nonmeasurable cardinality fails to be a $P$-space. -/
theorem not_isPSpace_of_not_discreteTopology {X : Type u} [TopologicalSpace X] [T2Space X]
    [ExtremallyDisconnected X] (hnd : ¬ DiscreteTopology X)
    (hX : ¬ Cardinal.IsUlamMeasurable (#X)) : ¬ _root_.TopologicalSpace.IsPSpace X :=
  fun hP ↦ hnd (@discreteTopology_of_isPSpace X _ _ _ hP hX)

/-- Every nondiscrete extremally disconnected Hausdorff space of Ulam nonmeasurable cardinality
possesses a $G_\delta$ subset that is not open. -/
theorem exists_isGδ_not_isOpen {X : Type u} [TopologicalSpace X] [T2Space X]
    [ExtremallyDisconnected X] (hnd : ¬ DiscreteTopology X)
    (hX : ¬ Cardinal.IsUlamMeasurable (#X)) : ∃ S : Set X, IsGδ S ∧ ¬ IsOpen S := by
  have hnot := not_isPSpace_of_not_discreteTopology hnd hX
  rw [_root_.TopologicalSpace.isPSpace_iff] at hnot; push Not at hnot; exact hnot

end ExtremallyDisconnected

namespace StoneCech

private lemma not_discreteTopology_nat : ¬ DiscreteTopology (_root_.StoneCech ℕ) := by
  have hinj : Injective (stoneCechUnit : ℕ → _root_.StoneCech ℕ) := fun m n hmn ↦ by
    by_contra hne
    let f : ℕ → Bool := fun k ↦ decide (k = m)
    have heq : f m = f n := eq_if_stoneCechUnit_eq continuous_of_discreteTopology hmn
    exact Bool.noConfusion ((decide_eq_true (rfl : m = m)).symm.trans
      (heq.trans (decide_eq_false (Ne.symm hne))))
  have _ : Infinite (_root_.StoneCech ℕ) := Infinite.of_injective _ hinj
  intro _
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : _root_.StoneCech ℕ ↦ ({x} : Set _))
    (fun x ↦ isOpen_discrete {x}) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Set.mem_singleton x⟩)
  exact Set.infinite_univ.not_finite
    ((t.finite_toSet.biUnion fun x _ ↦ Set.finite_singleton x).subset ht)

/-- `StoneCech ℕ` is not a $P$-space under standard Lean axioms, deduced directly from Isbell's
theorem and Ulam nonmeasurability of `#(StoneCech ℕ)`. -/
theorem not_isPSpace_nat : ¬ _root_.TopologicalSpace.IsPSpace (_root_.StoneCech ℕ) := by
  have _ : ExtremallyDisconnected (_root_.StoneCech ℕ) :=
    CompactT2.Projective.extremallyDisconnected _root_.StoneCech.projective
  exact ExtremallyDisconnected.not_isPSpace_of_not_discreteTopology
    not_discreteTopology_nat Cardinal.not_isUlamMeasurable_mk_stoneCech_nat

/-- `StoneCech ℕ` possesses a $G_\delta$ subset that is not open under standard Lean axioms. -/
theorem exists_isGδ_not_isOpen_nat : ∃ S : Set (_root_.StoneCech ℕ), IsGδ S ∧ ¬ IsOpen S := by
  have _ : ExtremallyDisconnected (_root_.StoneCech ℕ) :=
    CompactT2.Projective.extremallyDisconnected _root_.StoneCech.projective
  exact ExtremallyDisconnected.exists_isGδ_not_isOpen
    not_discreteTopology_nat Cardinal.not_isUlamMeasurable_mk_stoneCech_nat

end StoneCech

namespace TopologicalSpace

private def CocountableAlephOne : Type := (_root_.Cardinal.aleph 1 : _root_.Cardinal.{0}).ord.ToType

private instance : TopologicalSpace CocountableAlephOne where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hUc
    · exact Or.inl (Set.empty_inter V)
    · exact hV.elim (fun h ↦ Or.inl (h ▸ Set.inter_empty U))
        fun hVc ↦ Or.inr (Set.compl_inter U V ▸ hUc.union hVc)
  isOpen_sUnion S hS := by
    rcases (⋃₀ S).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
    · exact Or.inl hemp
    · rcases Set.mem_sUnion.mp hx with ⟨U, hUS, hxU⟩
      exact Or.inr (((hS U hUS).resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨x, hxU⟩)).mono
        (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS)))

/-- **Sharpness of `T2Space` in Isbell's theorem**: `(Cardinal.aleph 1 : Cardinal.{0}).ord.ToType`
equipped with the cocountable topology is a nondiscrete $T_1$ extremally disconnected $P$-space of
Ulam nonmeasurable cardinality $\aleph_1$. -/
theorem exists_t1Space_extremallyDisconnected_isPSpace_not_discrete_aleph_one :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T1Space X ∧ ExtremallyDisconnected X ∧ _root_.TopologicalSpace.IsPSpace X ∧
        ¬ DiscreteTopology X ∧ #X = _root_.Cardinal.aleph 1 ∧
        ¬ Cardinal.IsUlamMeasurable (#X) := by
  have hmk : #CocountableAlephOne = _root_.Cardinal.aleph 1 :=
    _root_.Cardinal.mk_ord_toType (_root_.Cardinal.aleph 1)
  have hnot_cnt : ¬ (Set.univ : Set CocountableAlephOne).Countable := fun hcnt ↦
    _root_.Cardinal.aleph0_lt_aleph_one.not_ge
      (hmk ▸ _root_.Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hcnt))
  have ht1 : T1Space CocountableAlephOne := ⟨fun x ↦ isOpen_compl_iff.mp <| by
    change ({x} : Set CocountableAlephOne)ᶜ = ∅ ∨ ({x} : Set CocountableAlephOne)ᶜᶜ.Countable
    rw [compl_compl]; exact Or.inr (Set.countable_singleton x)⟩
  have _ : PreirreducibleSpace CocountableAlephOne := ⟨fun U V hUo hVo hUne hVne ↦ by
    rw [Set.univ_inter] at hUne hVne ⊢
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have huniv : (Set.univ : Set CocountableAlephOne) = Uᶜ ∪ Vᶜ := by
      rw [← Set.compl_inter, hemp, Set.compl_empty]
    exact hnot_cnt (huniv ▸ (hUo.resolve_left hUne.ne_empty).union
      (hVo.resolve_left hVne.ne_empty))⟩
  have hed : ExtremallyDisconnected CocountableAlephOne := inferInstance
  have hpspace : _root_.TopologicalSpace.IsPSpace CocountableAlephOne :=
    _root_.TopologicalSpace.isPSpace_iff_forall_isOpen_iInter.mpr fun U hUo ↦ by
      by_cases hex : ∃ n, U n = ∅
      · obtain ⟨n, hn⟩ := hex
        exact Or.inl (Set.eq_empty_of_subset_empty ((Set.iInter_subset U n).trans_eq hn))
      · push Not at hex
        exact Or.inr (Set.compl_iInter U ▸
          Set.countable_iUnion fun n ↦ (hUo n).resolve_left (hex n).ne_empty)
  have hnot_disc : ¬ DiscreteTopology CocountableAlephOne := fun _ ↦ by
    have hne : Nonempty CocountableAlephOne := _root_.Cardinal.mk_ne_zero_iff.mp <|
      hmk.symm ▸ (_root_.Cardinal.aleph0_pos.trans _root_.Cardinal.aleph0_lt_aleph_one).ne'
    obtain ⟨x₀⟩ := hne
    have hopen : ({x₀} : Set CocountableAlephOne) = ∅ ∨
        ({x₀} : Set CocountableAlephOne)ᶜ.Countable := isOpen_discrete {x₀}
    exact hnot_cnt ((Set.union_compl_self {x₀}).symm ▸ (Set.countable_singleton x₀).union
      (hopen.resolve_left (Set.singleton_nonempty x₀).ne_empty))
  exact ⟨CocountableAlephOne, inferInstance, ht1, hed, hpspace, hnot_disc, hmk,
    hmk.symm ▸ Cardinal.not_isUlamMeasurable_aleph_one⟩

end TopologicalSpace

end PaperLib
