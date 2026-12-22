module

public import PaperLib.GroupTheory.LatticeNormalReflection.LatticeReflection
public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition

import PaperLib.GroupTheory.LatticeNormalReflection.Witnesses
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Binary Subgroup Permutability, Quasihamiltonian Groups, and Subgroup Commutativity Degree

This module develops binary subgroup permutability (`Subgroup.ArePermutable`), quasihamiltonian
(Iwasawa) groups (`Group.IsQuasihamiltonian`), permutable-partner sets
(`Group.permutableSubgroupSet`), and Tărnăuceanu's subgroup commutativity degree
(`Group.subgroupCommutativityDegree`) for finite groups, together with concrete witnesses on
`QuaternionGroup 2`, `DihedralGroup 3`, and `DihedralGroup 4`.

## Main declarations

- **Binary permutability**: `Subgroup.ArePermutable`, `Subgroup.arePermutable_def`,
  `Subgroup.arePermutable_iff`, `Subgroup.ArePermutable.symm`, `Subgroup.ArePermutable.refl`,
  `Subgroup.ArePermutable.of_le`, `Subgroup.ArePermutable.of_ge`,
  `Subgroup.ArePermutable.of_commutator_eq_bot`, `Subgroup.ArePermutable.of_normal_left`,
  `Subgroup.ArePermutable.of_normal_right`, `Subgroup.ArePermutable.of_le_normalizer_left`,
  `Subgroup.ArePermutable.of_le_normalizer_right`, `Subgroup.ArePermutable.coe_sup_eq_mul`,
  `Subgroup.arePermutable_iff_coe_sup_eq_mul`, `Subgroup.arePermutable_bot_left`,
  `Subgroup.arePermutable_bot_right`, `Subgroup.arePermutable_top_left`,
  `Subgroup.arePermutable_top_right`, `Subgroup.isPermutable_iff_forall_arePermutable`,
  `Subgroup.ArePermutable.map`, `Subgroup.arePermutable_comap_iff_of_surjective`,
  `Subgroup.arePermutable_map_mulEquiv_iff`, `Subgroup.arePermutable_map_subtype_iff`,
  `Subgroup.prod_arePermutable_iff`, `AreCoprimeMulTorsion.prod_arePermutable_iff`.
- **Quasihamiltonian groups**: `Group.IsQuasihamiltonian`, `Group.isQuasihamiltonian_iff`,
  `Group.isQuasihamiltonian_iff_forall_isPermutable`, `Group.IsQuasihamiltonian.isModularLattice`,
  `Group.IsQuasihamiltonian.of_isDedekind`, `Group.IsQuasihamiltonian.of_commGroup`,
  `Group.IsQuasihamiltonian.subgroup`, `Group.IsQuasihamiltonian.quotient`,
  `Group.IsQuasihamiltonian.of_surjective`, `Group.isQuasihamiltonian_congr`,
  `Group.IsQuasihamiltonian.prod_iff_of_areCoprimeMulTorsion`.
- **Subgroup commutativity degree**: `Group.permutableSubgroupSet`,
  `Group.permutableSubgroupSet_def`, `Group.mem_permutableSubgroupSet_iff`,
  `Group.bot_mem_permutableSubgroupSet`, `Group.top_mem_permutableSubgroupSet`,
  `Group.one_le_natCard_permutableSubgroupSet`, `Group.subgroupCommutativityDegree`,
  `Group.subgroupCommutativityDegree_def`,
  `Group.subgroupCommutativityDegree_eq_sum_natCard_permutableSubgroupSet`,
  `Group.subgroupCommutativityDegree_pos`, `Group.subgroupCommutativityDegree_nonneg`,
  `Group.subgroupCommutativityDegree_le_one`, `Group.subgroupCommutativityDegree_eq_one_iff`,
  `Group.subgroupCommutativityDegree_eq_one_of_isDedekind`,
  `Group.subgroupCommutativityDegree_eq_one_of_commGroup`,
  `Group.subgroupCommutativityDegree_congr`, `Group.subgroupCommutativityDegree_subgroup_mul_le`,
  `Group.subgroupCommutativityDegree_ge_of_normal`,
  `Group.subgroupCommutativityDegree_ge_of_normal_isQuasihamiltonian`,
  `Group.subgroupCommutativityDegree_ge_of_index_prime`,
  `Group.subgroupCommutativityDegree_prod_of_areCoprimeMulTorsion`.
- **Witnesses**: `Group.isQuasihamiltonian_quaternionGroup_two`,
  `Group.subgroupCommutativityDegree_quaternionGroup_two`,
  `Group.not_isQuasihamiltonian_dihedralGroup_three`,
  `Group.subgroupCommutativityDegree_dihedralGroup_three_lt_one`,
  `Group.not_isQuasihamiltonian_dihedralGroup_four`.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Binary Subgroup Permutability -/

namespace Subgroup

section ArePermutable

variable {G G' : Type*} [Group G] [Group G']

/-- Two subgroups $H$ and $K$ of a group $G$ are *permutable* if their pointwise products agree:
$HK = KH$ as subsets of $G$. -/
def ArePermutable (H K : Subgroup G) : Prop :=
  (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)

/-- Definitional equation for `Subgroup.ArePermutable`. -/
theorem arePermutable_def (H K : Subgroup G) :
    ArePermutable H K ↔ (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := Iff.rfl

/-- Unfolding characterization of `Subgroup.ArePermutable`. -/
@[grind =]
theorem arePermutable_iff {H K : Subgroup G} :
    ArePermutable H K ↔ (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := Iff.rfl

/-- Binary subgroup permutability is symmetric. -/
theorem ArePermutable.symm {H K : Subgroup G} (h : ArePermutable H K) : ArePermutable K H :=
  Eq.symm h

/-- Every subgroup permutes with itself. -/
theorem ArePermutable.refl (H : Subgroup G) : ArePermutable H H := rfl

/-- Comparable subgroups permute: if `H ≤ K`, then `H` and `K` permute. -/
theorem ArePermutable.of_le {H K : Subgroup G} (h : H ≤ K) : ArePermutable H K := by
  rw [arePermutable_iff]
  have h1 : (H : Set G) * (K : Set G) = (K : Set G) :=
    Set.Subset.antisymm (mul_subset h subset_rfl) fun k hk ↦ ⟨1, H.one_mem, k, hk, one_mul k⟩
  have h2 : (K : Set G) * (H : Set G) = (K : Set G) :=
    Set.Subset.antisymm (mul_subset subset_rfl h) fun k hk ↦ ⟨k, hk, 1, H.one_mem, mul_one k⟩
  rw [h1, h2]

/-- Comparable subgroups permute: if `K ≤ H`, then `H` and `K` permute. -/
theorem ArePermutable.of_ge {H K : Subgroup G} (h : K ≤ H) : ArePermutable H K :=
  (ArePermutable.of_le h).symm

/-- Subgroups with trivial commutator permute. -/
theorem ArePermutable.of_commutator_eq_bot {H K : Subgroup G} (h : ⁅H, K⁆ = ⊥) :
    ArePermutable H K :=
  set_mul_normalizer_comm (H : Set G) K
    ((commutator_eq_bot_iff_le_centralizer.mp h).trans (centralizer_le_normalizer (K : Set G)))

/-- If `H` normalizes `K` (i.e. `H ≤ normalizer K`), then `H` and `K` permute. -/
theorem ArePermutable.of_le_normalizer_left {H K : Subgroup G} (h : H ≤ normalizer (K : Set G)) :
    ArePermutable H K := set_mul_normalizer_comm (H : Set G) K h

/-- If `K` normalizes `H` (i.e. `K ≤ normalizer H`), then `H` and `K` permute. -/
theorem ArePermutable.of_le_normalizer_right {H K : Subgroup G} (h : K ≤ normalizer (H : Set G)) :
    ArePermutable H K := (set_mul_normalizer_comm (K : Set G) H h).symm

/-- A normal subgroup on the left permutes with every subgroup. -/
theorem ArePermutable.of_normal_left {H : Subgroup G} [H.Normal] (K : Subgroup G) :
    ArePermutable H K := (set_mul_normal_comm (K : Set G) H).symm

/-- A normal subgroup on the right permutes with every subgroup. -/
theorem ArePermutable.of_normal_right (H : Subgroup G) {K : Subgroup G} [K.Normal] :
    ArePermutable H K := set_mul_normal_comm (H : Set G) K

/-- The trivial subgroup `⊥` permutes on the left with every subgroup. -/
@[simp] theorem arePermutable_bot_left (K : Subgroup G) : ArePermutable ⊥ K :=
  ArePermutable.of_normal_left K

/-- The trivial subgroup `⊥` permutes on the right with every subgroup. -/
@[simp] theorem arePermutable_bot_right (H : Subgroup G) : ArePermutable H ⊥ :=
  ArePermutable.of_normal_right H

/-- The whole group `⊤` permutes on the left with every subgroup. -/
@[simp] theorem arePermutable_top_left (K : Subgroup G) : ArePermutable ⊤ K :=
  ArePermutable.of_normal_left K

/-- The whole group `⊤` permutes on the right with every subgroup. -/
@[simp] theorem arePermutable_top_right (H : Subgroup G) : ArePermutable H ⊤ :=
  ArePermutable.of_normal_right H

/-- If `H` and `K` permute, then the carrier of their join `H ⊔ K` is the pointwise product
`(H : Set G) * (K : Set G)`. -/
theorem ArePermutable.coe_sup_eq_mul {H K : Subgroup G} (h : ArePermutable H K) :
    ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) := by
  rw [sup_eq_closure_mul]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) subset_closure
  induction hx using closure_induction'' with
  | mem _ hx => exact hx
  | inv_mem y hy =>
    have hinv : y⁻¹ ∈ ((H : Set G) * (K : Set G))⁻¹ := Set.inv_mem_inv.mpr hy
    rwa [mul_inv_rev, inv_coe_set, inv_coe_set, ← h] at hinv
  | one => exact ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
  | mul u v _ _ ihu ihv =>
    have hmul : u * v ∈ ((H : Set G) * (K : Set G)) * ((H : Set G) * (K : Set G)) :=
      Set.mul_mem_mul ihu ihv
    rwa [mul_assoc, ← mul_assoc (K : Set G), ← h, mul_assoc (H : Set G),
      coe_mul_coe, ← mul_assoc, coe_mul_coe] at hmul

/-- Two subgroups `H` and `K` permute if and only if the carrier of their join `H ⊔ K` equals the
pointwise product `(H : Set G) * (K : Set G)`. -/
theorem arePermutable_iff_coe_sup_eq_mul {H K : Subgroup G} :
    ArePermutable H K ↔ ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) := by
  refine ⟨ArePermutable.coe_sup_eq_mul, fun h ↦ ?_⟩
  rw [arePermutable_iff]
  calc (H : Set G) * (K : Set G) = ((H ⊔ K : Subgroup G) : Set G) := h.symm
    _ = ((H ⊔ K : Subgroup G) : Set G)⁻¹ := inv_coe_set.symm
    _ = ((H : Set G) * (K : Set G))⁻¹ := by rw [h]
    _ = (K : Set G)⁻¹ * (H : Set G)⁻¹ := mul_inv_rev (H : Set G) (K : Set G)
    _ = (K : Set G) * (H : Set G) := by rw [inv_coe_set, inv_coe_set]

/-- Unary permutability (`Subgroup.IsPermutable`) is equivalent to permuting with every subgroup. -/
theorem isPermutable_iff_forall_arePermutable {M : Subgroup G} :
    M.IsPermutable ↔ ∀ K : Subgroup G, ArePermutable M K := isPermutable_iff

/-- Direct images along any group homomorphism preserve binary subgroup permutability. -/
theorem ArePermutable.map {H K : Subgroup G} (h : ArePermutable H K) (f : G →* G') :
    ArePermutable (H.map f) (K.map f) := by
  rw [arePermutable_iff, coe_map, coe_map, ← Set.image_mul, ← Set.image_mul, h]

/-- Along a surjective group homomorphism `f : G →* G'`, preimages of two subgroups permute if and
only if the subgroups themselves permute. -/
theorem arePermutable_comap_iff_of_surjective {f : G →* G'} (hf : Function.Surjective f)
    {H' K' : Subgroup G'} :
    ArePermutable (H'.comap f) (K'.comap f) ↔ ArePermutable H' K' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmap := h.map f
    rwa [map_comap_eq_self_of_surjective hf H', map_comap_eq_self_of_surjective hf K'] at hmap
  · rw [arePermutable_iff_coe_sup_eq_mul] at h ⊢
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (mul_subset (le_sup_left : H'.comap f ≤ H'.comap f ⊔ K'.comap f)
        (le_sup_right : K'.comap f ≤ H'.comap f ⊔ K'.comap f))
    have hfx : f x ∈ H' ⊔ K' := by
      have hle : (H'.comap f ⊔ K'.comap f).map f ≤ H' ⊔ K' := by
        rw [map_sup]; exact sup_le_sup (map_comap_le f H') (map_comap_le f K')
      exact hle (mem_map_of_mem f hx)
    rw [← SetLike.mem_coe, h] at hfx
    rcases Set.mem_mul.mp hfx with ⟨h', hh', k', hk', hmul⟩
    obtain ⟨g, rfl⟩ := hf h'
    refine ⟨g, hh', g⁻¹ * x, ?_, mul_inv_cancel_left g x⟩
    change f (g⁻¹ * x) ∈ K'
    have hfeq : f (g⁻¹ * x) = k' := by rw [map_mul, map_inv, ← hmul, inv_mul_cancel_left]
    rwa [hfeq]

/-- Group isomorphisms preserve and reflect binary subgroup permutability. -/
@[grind =]
theorem arePermutable_map_mulEquiv_iff (e : G ≃* G') (H K : Subgroup G) :
    ArePermutable (H.map (e : G →* G')) (K.map (e : G →* G')) ↔ ArePermutable H K := by
  rw [map_equiv_eq_comap_symm, map_equiv_eq_comap_symm,
    arePermutable_comap_iff_of_surjective e.symm.surjective]

/-- Two subgroups of a subgroup `H ≤ G` permute inside `H` if and only if their images under
`H.subtype` permute inside `G`. -/
@[grind =]
theorem arePermutable_map_subtype_iff {H : Subgroup G} (X Y : Subgroup H) :
    ArePermutable (X.map H.subtype) (Y.map H.subtype) ↔ ArePermutable X Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map H.subtype⟩
  rw [arePermutable_iff] at h ⊢
  rw [coe_map, coe_map, ← Set.image_mul, ← Set.image_mul] at h
  exact Set.image_injective.mpr H.subtype_injective h

/-- Two product subgroups `A₁.prod B₁` and `A₂.prod B₂` permute in `G₁ × G₂` if and only if
`A₁` permutes with `A₂` and `B₁` permutes with `B₂`. -/
theorem prod_arePermutable_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (A₁ A₂ : Subgroup G₁) (B₁ B₂ : Subgroup G₂) :
    ArePermutable (A₁.prod B₁) (A₂.prod B₂) ↔ ArePermutable A₁ A₂ ∧ ArePermutable B₁ B₂ := by
  rw [arePermutable_iff, arePermutable_iff, arePermutable_iff, coe_prod, coe_prod,
    Set.prod_mul_prod_comm, Set.prod_mul_prod_comm]
  refine ⟨fun h ↦ ⟨Set.ext fun x ↦ ?_, Set.ext fun y ↦ ?_⟩, fun ⟨hA, hB⟩ ↦ by rw [hA, hB]⟩
  · have hmem : (x, (1 : G₂)) ∈ ((A₁ : Set G₁) * (A₂ : Set G₁)) ×ˢ ((B₁ : Set G₂) * (B₂ : Set G₂)) ↔
        (x, (1 : G₂)) ∈ ((A₂ : Set G₁) * (A₁ : Set G₁)) ×ˢ ((B₂ : Set G₂) * (B₁ : Set G₂)) := by
      rw [h]
    have h1 : (1 : G₂) ∈ (B₁ : Set G₂) * (B₂ : Set G₂) := ⟨1, B₁.one_mem, 1, B₂.one_mem, mul_one 1⟩
    have h2 : (1 : G₂) ∈ (B₂ : Set G₂) * (B₁ : Set G₂) := ⟨1, B₂.one_mem, 1, B₁.one_mem, mul_one 1⟩
    simpa only [Set.mem_prod, h1, h2, and_true] using hmem
  · have hmem : ((1 : G₁), y) ∈ ((A₁ : Set G₁) * (A₂ : Set G₁)) ×ˢ ((B₁ : Set G₂) * (B₂ : Set G₂)) ↔
        ((1 : G₁), y) ∈ ((A₂ : Set G₁) * (A₁ : Set G₁)) ×ˢ ((B₂ : Set G₂) * (B₁ : Set G₂)) := by
      rw [h]
    have h1 : (1 : G₁) ∈ (A₁ : Set G₁) * (A₂ : Set G₁) := ⟨1, A₁.one_mem, 1, A₂.one_mem, mul_one 1⟩
    have h2 : (1 : G₁) ∈ (A₂ : Set G₁) * (A₁ : Set G₁) := ⟨1, A₂.one_mem, 1, A₁.one_mem, mul_one 1⟩
    simpa only [Set.mem_prod, h1, h2, true_and] using hmem

end ArePermutable

end Subgroup

/-- Under `AreCoprimeMulTorsion G₁ G₂`, two subgroups `L₁, L₂ ≤ G₁ × G₂` permute if and only if
their coordinate projections permute in `G₁` and `G₂`. -/
theorem AreCoprimeMulTorsion.prod_arePermutable_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h : AreCoprimeMulTorsion G₁ G₂) (L₁ L₂ : Subgroup (G₁ × G₂)) :
    Subgroup.ArePermutable L₁ L₂ ↔
      Subgroup.ArePermutable (L₁.map (MonoidHom.fst G₁ G₂)) (L₂.map (MonoidHom.fst G₁ G₂)) ∧
        Subgroup.ArePermutable (L₁.map (MonoidHom.snd G₁ G₂)) (L₂.map (MonoidHom.snd G₁ G₂)) := by
  conv_lhs => rw [h.eq_prod_map L₁, h.eq_prod_map L₂]
  exact Subgroup.prod_arePermutable_iff _ _ _ _

/-! ### 2. Quasihamiltonian Groups -/

namespace Group

/-- A group $G$ is *quasihamiltonian* (or *Iwasawa*) if every pair of subgroups of $G$ is
permutable, i.e., $HK = KH$ for all $H, K \le G$. -/
def IsQuasihamiltonian (G : Type*) [Group G] : Prop :=
  ∀ H K : Subgroup G, Subgroup.ArePermutable H K

section IsQuasihamiltonian

variable {G G' : Type*} [Group G] [Group G']

/-- Unfolding characterization of `Group.IsQuasihamiltonian`. -/
@[grind =] theorem isQuasihamiltonian_iff :
    IsQuasihamiltonian G ↔ ∀ H K : Subgroup G, Subgroup.ArePermutable H K := Iff.rfl

/-- A group is quasihamiltonian if and only if every subgroup is permutable. -/
theorem isQuasihamiltonian_iff_forall_isPermutable :
    IsQuasihamiltonian G ↔ ∀ H : Subgroup G, H.IsPermutable := by
  simp only [isQuasihamiltonian_iff, Subgroup.isPermutable_iff_forall_arePermutable]

/-- Every quasihamiltonian group has a modular subgroup lattice (via Ore's theorem). -/
theorem IsQuasihamiltonian.isModularLattice (hG : IsQuasihamiltonian G) :
    IsModularLattice (Subgroup G) :=
  (Order.isModularLattice_iff_forall_isModularElement (Subgroup G)).mpr fun H ↦
    let _ : H.IsPermutable := isQuasihamiltonian_iff_forall_isPermutable.mp hG H
    Subgroup.IsPermutable.isModularElement

/-- Every Dedekind group is quasihamiltonian. -/
theorem IsQuasihamiltonian.of_isDedekind [IsDedekind G] : IsQuasihamiltonian G :=
  fun H K ↦ let _ : H.Normal := IsDedekind.normal H; Subgroup.ArePermutable.of_normal_left K

/-- Every commutative group is quasihamiltonian. -/
theorem IsQuasihamiltonian.of_commGroup {A : Type*} [CommGroup A] : IsQuasihamiltonian A :=
  IsQuasihamiltonian.of_isDedekind

/-- Quasihamiltonian groups are closed under passing to arbitrary subgroups `H ≤ G`. -/
theorem IsQuasihamiltonian.subgroup (hG : IsQuasihamiltonian G) (H : Subgroup G) :
    IsQuasihamiltonian H :=
  fun X Y ↦ (Subgroup.arePermutable_map_subtype_iff X Y).mp (hG (X.map H.subtype) (Y.map H.subtype))

/-- Quasihamiltonian groups are preserved along surjective group homomorphisms. -/
theorem IsQuasihamiltonian.of_surjective {f : G →* G'} (hf : Function.Surjective f)
    (hG : IsQuasihamiltonian G) : IsQuasihamiltonian G' :=
  fun H' K' ↦ (Subgroup.arePermutable_comap_iff_of_surjective hf).mp (hG (H'.comap f) (K'.comap f))

/-- Quasihamiltonian groups are closed under quotients by normal subgroups. -/
theorem IsQuasihamiltonian.quotient (hG : IsQuasihamiltonian G) (N : Subgroup G) [N.Normal] :
    IsQuasihamiltonian (G ⧸ N) := hG.of_surjective (QuotientGroup.mk'_surjective N)

/-- Isomorphic groups are simultaneously quasihamiltonian or non-quasihamiltonian. -/
theorem isQuasihamiltonian_congr (e : G ≃* G') : IsQuasihamiltonian G ↔ IsQuasihamiltonian G' :=
  ⟨fun h ↦ h.of_surjective (f := (e : G →* G')) e.surjective,
    fun h ↦ h.of_surjective (f := (e.symm : G' →* G)) e.symm.surjective⟩

/-- A coprime periodic direct product `G₁ × G₂` is quasihamiltonian if and only if both factors
`G₁` and `G₂` are quasihamiltonian. -/
theorem IsQuasihamiltonian.prod_iff_of_areCoprimeMulTorsion {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hcop : AreCoprimeMulTorsion G₁ G₂) :
    IsQuasihamiltonian (G₁ × G₂) ↔ IsQuasihamiltonian G₁ ∧ IsQuasihamiltonian G₂ :=
  ⟨fun h ↦ ⟨h.of_surjective (f := MonoidHom.fst G₁ G₂) Prod.fst_surjective,
      h.of_surjective (f := MonoidHom.snd G₁ G₂) Prod.snd_surjective⟩,
    fun ⟨h₁, h₂⟩ L₁ L₂ ↦ (hcop.prod_arePermutable_iff L₁ L₂).mpr ⟨h₁ _ _, h₂ _ _⟩⟩

end IsQuasihamiltonian

/-! ### 3. Permutable Subgroup Set and Subgroup Commutativity Degree -/

/-- The set $\mathcal{C}(H) = \{K \le G \mid HK = KH\}$ of all subgroups of $G$ that permute
with a given subgroup $H \le G$. -/
def permutableSubgroupSet (G : Type*) [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  {K : Subgroup G | Subgroup.ArePermutable H K}

/-- Tărnăuceanu's *subgroup commutativity degree* of a finite group $G$: the probability
$$sd(G) = \frac{|\{(H, K) \in \mathcal{L}(G)^2 \mid HK = KH\}|}{|\mathcal{L}(G)|^2}$$
that two uniformly chosen subgroups of $G$ permute. -/
@[nolint unusedArguments]
noncomputable def subgroupCommutativityDegree (G : Type*) [Group G] [Finite G] : ℚ :=
  (Nat.card {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} : ℚ) /
    (Nat.card (Subgroup G) : ℚ) ^ 2

section SubgroupCommutativityDegree

variable {G G' : Type*} [Group G] [Group G']

/-- Definitional equation for `Group.permutableSubgroupSet`. -/
theorem permutableSubgroupSet_def (H : Subgroup G) :
    permutableSubgroupSet G H = {K : Subgroup G | Subgroup.ArePermutable H K} := rfl

/-- Membership characterization for `Group.permutableSubgroupSet`. -/
@[simp, grind =] theorem mem_permutableSubgroupSet_iff {H K : Subgroup G} :
    K ∈ permutableSubgroupSet G H ↔ Subgroup.ArePermutable H K := Iff.rfl

/-- The trivial subgroup `⊥` always belongs to `Group.permutableSubgroupSet G H`. -/
theorem bot_mem_permutableSubgroupSet (H : Subgroup G) : ⊥ ∈ permutableSubgroupSet G H :=
  Subgroup.arePermutable_bot_right H

/-- The whole group `⊤` always belongs to `Group.permutableSubgroupSet G H`. -/
theorem top_mem_permutableSubgroupSet (H : Subgroup G) : ⊤ ∈ permutableSubgroupSet G H :=
  Subgroup.arePermutable_top_right H

/-- For a finite group `G` and any `H ≤ G`, `permutableSubgroupSet G H` has at least one element. -/
theorem one_le_natCard_permutableSubgroupSet [Finite G] (H : Subgroup G) :
    1 ≤ Nat.card (permutableSubgroupSet G H) :=
  have : Nonempty (permutableSubgroupSet G H) := ⟨⟨⊥, bot_mem_permutableSubgroupSet H⟩⟩
  Nat.card_pos

/-- Definitional formula for `Group.subgroupCommutativityDegree`. -/
theorem subgroupCommutativityDegree_def [Finite G] :
    subgroupCommutativityDegree G =
      (Nat.card {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} : ℚ) /
        (Nat.card (Subgroup G) : ℚ) ^ 2 := rfl

/-- Fiberwise sum formula for `Group.subgroupCommutativityDegree`:
$sd(G) = \frac{1}{|\mathcal{L}(G)|^2} \sum_{H \le G} |\mathcal{C}(H)|$. -/
theorem subgroupCommutativityDegree_eq_sum_natCard_permutableSubgroupSet [Finite G] :
    subgroupCommutativityDegree G =
      (∑ᶠ H : Subgroup G, (Nat.card (permutableSubgroupSet G H) : ℚ)) /
        (Nat.card (Subgroup G) : ℚ) ^ 2 := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  rw [subgroupCommutativityDegree_def]
  congr 1
  have heq : {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} ≃
      Σ H : Subgroup G, permutableSubgroupSet G H :=
    ⟨fun ⟨⟨H, K⟩, h⟩ ↦ ⟨H, ⟨K, h⟩⟩, fun ⟨H, ⟨K, h⟩⟩ ↦ ⟨⟨H, K⟩, h⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  have hcard : Nat.card {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} =
      ∑ H : Subgroup G, Nat.card (permutableSubgroupSet G H) := by
    rw [Nat.card_congr heq]
    let _ : ∀ H : Subgroup G, Fintype (permutableSubgroupSet G H) :=
      fun H ↦ Fintype.ofFinite (permutableSubgroupSet G H)
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun H _ ↦ (Nat.card_eq_fintype_card).symm
  rw [hcard, finsum_eq_sum_of_fintype, Nat.cast_sum]

/-- The subgroup commutativity degree of any finite group is strictly positive. -/
theorem subgroupCommutativityDegree_pos [Finite G] : 0 < subgroupCommutativityDegree G := by
  rw [subgroupCommutativityDegree_def]
  have hnum : 0 < Nat.card {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} :=
    have : Nonempty {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} :=
      ⟨⟨(⊥, ⊥), Subgroup.arePermutable_bot_left ⊥⟩⟩
    Nat.card_pos
  have hden : 0 < Nat.card (Subgroup G) := Nat.card_pos
  positivity

/-- The subgroup commutativity degree of any finite group is nonnegative. -/
theorem subgroupCommutativityDegree_nonneg [Finite G] : 0 ≤ subgroupCommutativityDegree G :=
  subgroupCommutativityDegree_pos.le

/-- The subgroup commutativity degree of any finite group is at most `1`. -/
theorem subgroupCommutativityDegree_le_one [Finite G] : subgroupCommutativityDegree G ≤ 1 := by
  rw [subgroupCommutativityDegree_def]
  have hden_pos : (0 : ℚ) < (Nat.card (Subgroup G) : ℚ) ^ 2 := by
    have : 0 < Nat.card (Subgroup G) := Nat.card_pos; positivity
  rw [div_le_one hden_pos]
  have hle : Nat.card {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} ≤
      Nat.card (Subgroup G) ^ 2 := by
    calc Nat.card {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2}
        ≤ Nat.card (Subgroup G × Subgroup G) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.card (Subgroup G) * Nat.card (Subgroup G) := Nat.card_prod _ _
      _ = Nat.card (Subgroup G) ^ 2 := (sq _).symm
  exact_mod_cast hle

/-- A finite group `G` has `subgroupCommutativityDegree G = 1` if and only if `G` is
quasihamiltonian. -/
theorem subgroupCommutativityDegree_eq_one_iff [Finite G] :
    subgroupCommutativityDegree G = 1 ↔ IsQuasihamiltonian G := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  rw [subgroupCommutativityDegree_def]
  have hden_pos : (0 : ℚ) < (Nat.card (Subgroup G) : ℚ) ^ 2 := by
    have : 0 < Nat.card (Subgroup G) := Nat.card_pos; positivity
  rw [div_eq_one_iff_eq hden_pos.ne']
  have hsq : (Nat.card (Subgroup G) : ℚ) ^ 2 = (Nat.card (Subgroup G × Subgroup G) : ℚ) := by
    rw [Nat.card_prod, Nat.cast_mul, sq]
  rw [hsq, Nat.cast_inj]
  let _ : Fintype {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun h H K ↦ ?_, fun h ↦ ?_⟩
  · have hfilt :
        (Finset.univ.filter fun p : Subgroup G × Subgroup G ↦ Subgroup.ArePermutable p.1 p.2) =
          Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
    have hmem : (H, K) ∈ Finset.univ.filter
        fun p : Subgroup G × Subgroup G ↦ Subgroup.ArePermutable p.1 p.2 :=
      hfilt.symm ▸ Finset.mem_univ (H, K)
    exact (Finset.mem_filter.mp hmem).2
  · rw [Finset.filter_true_of_mem fun p _ ↦ h p.1 p.2, Finset.card_univ]

/-- Every finite Dedekind group has subgroup commutativity degree `1`. -/
theorem subgroupCommutativityDegree_eq_one_of_isDedekind [Finite G] [IsDedekind G] :
    subgroupCommutativityDegree G = 1 :=
  subgroupCommutativityDegree_eq_one_iff.mpr IsQuasihamiltonian.of_isDedekind

/-- Every finite commutative group has subgroup commutativity degree `1`. -/
theorem subgroupCommutativityDegree_eq_one_of_commGroup {A : Type*} [CommGroup A] [Finite A] :
    subgroupCommutativityDegree A = 1 :=
  subgroupCommutativityDegree_eq_one_iff.mpr IsQuasihamiltonian.of_commGroup

/-- Isomorphic finite groups have the same subgroup commutativity degree. -/
theorem subgroupCommutativityDegree_congr [Finite G] [Finite G'] (e : G ≃* G') :
    subgroupCommutativityDegree G = subgroupCommutativityDegree G' := by
  rw [subgroupCommutativityDegree_def, subgroupCommutativityDegree_def]
  let eSub : Subgroup G ≃ Subgroup G' :=
    ⟨Subgroup.map (e : G →* G'), Subgroup.map (e.symm : G' →* G),
      fun H ↦ by simp [Subgroup.map_map], fun H' ↦ by simp [Subgroup.map_map]⟩
  have hden : Nat.card (Subgroup G) = Nat.card (Subgroup G') := Nat.card_congr eSub
  have hnum : Nat.card {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} =
      Nat.card {p : Subgroup G' × Subgroup G' // Subgroup.ArePermutable p.1 p.2} :=
    Nat.card_congr
      ⟨fun ⟨⟨H, K⟩, h⟩ ↦ ⟨(eSub H, eSub K), (Subgroup.arePermutable_map_mulEquiv_iff e H K).mpr h⟩,
        fun ⟨⟨H', K'⟩, h'⟩ ↦ ⟨(eSub.symm H', eSub.symm K'),
          (Subgroup.arePermutable_map_mulEquiv_iff e.symm H' K').mpr h'⟩,
        fun ⟨⟨H, K⟩, _⟩ ↦ Subtype.ext (Prod.ext (eSub.left_inv H) (eSub.left_inv K)),
        fun ⟨⟨H', K'⟩, _⟩ ↦ Subtype.ext (Prod.ext (eSub.right_inv H') (eSub.right_inv K'))⟩
  rw [hnum, hden]

/-- Subgroup monotonicity bound: for any subgroup `H ≤ G` of a finite group `G`,
$(|\mathcal{L}(H)|^2 / |\mathcal{L}(G)|^2) \cdot sd(H) \le sd(G)$. -/
theorem subgroupCommutativityDegree_subgroup_mul_le [Finite G] (H : Subgroup G) :
    ((Nat.card (Subgroup H) : ℚ) ^ 2 / (Nat.card (Subgroup G) : ℚ) ^ 2) *
        subgroupCommutativityDegree H ≤
      subgroupCommutativityDegree G := by
  rw [subgroupCommutativityDegree_def, subgroupCommutativityDegree_def]
  have hH_ne : (Nat.card (Subgroup H) : ℚ) ≠ 0 := by
    have : 0 < Nat.card (Subgroup H) := Nat.card_pos; positivity
  have hG_pos : (0 : ℚ) < (Nat.card (Subgroup G) : ℚ) ^ 2 := by
    have : 0 < Nat.card (Subgroup G) := Nat.card_pos; positivity
  have hcancel :
      ((Nat.card (Subgroup H) : ℚ) ^ 2 / (Nat.card (Subgroup G) : ℚ) ^ 2) *
          ((Nat.card {p : Subgroup H × Subgroup H // Subgroup.ArePermutable p.1 p.2} : ℚ) /
            (Nat.card (Subgroup H) : ℚ) ^ 2) =
        (Nat.card {p : Subgroup H × Subgroup H // Subgroup.ArePermutable p.1 p.2} : ℚ) /
          (Nat.card (Subgroup G) : ℚ) ^ 2 := by field_simp [hH_ne]
  rw [hcancel]
  refine div_le_div_of_nonneg_right ?_ hG_pos.le
  have hinj : Function.Injective
      (fun p : {p : Subgroup H × Subgroup H // Subgroup.ArePermutable p.1 p.2} ↦
        (⟨(p.val.1.map H.subtype, p.val.2.map H.subtype),
          (Subgroup.arePermutable_map_subtype_iff p.val.1 p.val.2).mpr p.property⟩ :
          {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2})) := by
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ heq
    rcases Prod.mk.inj (congrArg Subtype.val heq) with ⟨hX, hY⟩
    exact Subtype.ext (Prod.ext (Subgroup.map_subtype_inj.mp hX) (Subgroup.map_subtype_inj.mp hY))
  exact_mod_cast Nat.card_le_card_of_injective _ hinj

private lemma natCard_permutablePairs_eq_filter_card {H : Type*} [Group H]
    [Fintype (Subgroup H)] [DecidableRel (Subgroup.ArePermutable (G := H))] :
    Nat.card {p : Subgroup H × Subgroup H // Subgroup.ArePermutable p.1 p.2} =
      (Finset.univ.filter
        fun p : Subgroup H × Subgroup H ↦ Subgroup.ArePermutable p.1 p.2).card := by
  let _ : Fintype {p : Subgroup H × Subgroup H // Subgroup.ArePermutable p.1 p.2} :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma card_permutablePairs_ge_of_normal [Finite G] (N : Subgroup G) [N.Normal] :
    Nat.card {p : Subgroup N × Subgroup N // Subgroup.ArePermutable p.1 p.2} +
        Nat.card {p : Subgroup (G ⧸ N) × Subgroup (G ⧸ N) // Subgroup.ArePermutable p.1 p.2} +
        2 * (Nat.card (Subgroup (G ⧸ N)) - 1) * (Nat.card (Subgroup N) - 1) ≤
      Nat.card {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} + 1 := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let _ : Fintype (Subgroup N) := Fintype.ofFinite (Subgroup N)
  let _ : Fintype (Subgroup (G ⧸ N)) := Fintype.ofFinite (Subgroup (G ⧸ N))
  rw [natCard_permutablePairs_eq_filter_card, natCard_permutablePairs_eq_filter_card,
    natCard_permutablePairs_eq_filter_card]
  let P := Finset.univ.filter fun p : Subgroup G × Subgroup G ↦ Subgroup.ArePermutable p.1 p.2
  let PN := Finset.univ.filter fun p : Subgroup N × Subgroup N ↦ Subgroup.ArePermutable p.1 p.2
  let PQ := Finset.univ.filter
    fun p : Subgroup (G ⧸ N) × Subgroup (G ⧸ N) ↦ Subgroup.ArePermutable p.1 p.2
  let B1 : Finset (Subgroup G) := Finset.univ.filter fun X ↦ N ≤ X
  let B2 : Finset (Subgroup G) := Finset.univ.filter fun X ↦ X < N
  let IicN : Finset (Subgroup G) := Finset.univ.filter fun X ↦ X ≤ N
  have hB1_card : B1.card = Nat.card (Subgroup (G ⧸ N)) := by
    rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
    refine (Fintype.card_congr ((QuotientGroup.comapMk'OrderIso N).toEquiv.trans
      ⟨fun X ↦ ⟨X.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, X.property⟩⟩,
        fun X ↦ ⟨X.val, (Finset.mem_filter.mp X.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)).symm
  have hIicN_card : IicN.card = Nat.card (Subgroup N) := by
    rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
    exact (Fintype.card_congr ((Subgroup.MapSubtype.orderIso N).toEquiv.trans
      { toFun := fun X ↦ ⟨X.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, X.property⟩⟩
        invFun := fun X : IicN ↦ ⟨X.val, (Finset.mem_filter.mp X.property).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })).symm
  have hIicN_eq : IicN = insert N B2 := by
    ext X; simp only [IicN, B2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      le_iff_eq_or_lt, eq_comm]
  have hN_not_B2 : N ∉ B2 := by simp [B2]
  have hB2_card : B2.card + 1 = Nat.card (Subgroup N) := by
    rw [← hIicN_card, hIicN_eq, Finset.card_insert_of_notMem hN_not_B2]
  have hB1_pos : 1 ≤ B1.card := hB1_card ▸ Nat.card_pos
  let S11 := (B1 ×ˢ B1).filter fun p ↦ Subgroup.ArePermutable p.1 p.2
  let S22 := (B2 ×ˢ B2).filter fun p ↦ Subgroup.ArePermutable p.1 p.2
  let SIic := (IicN ×ˢ IicN).filter fun p ↦ Subgroup.ArePermutable p.1 p.2
  have hP_ge : S11.card + S22.card + (B1 ×ˢ B2).card + (B2 ×ˢ B1).card ≤ P.card := by
    have hsub : ((S11 ∪ S22) ∪ (B1 ×ˢ B2)) ∪ (B2 ×ˢ B1) ⊆ P := by
      intro ⟨X, Y⟩ h
      simp only [S11, S22, B1, B2, P, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and] at h ⊢
      rcases h with ((⟨_, hP⟩ | ⟨_, hP⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact hP
      · exact hP
      · exact Subgroup.ArePermutable.of_ge (h2.le.trans h1)
      · exact Subgroup.ArePermutable.of_le (h1.le.trans h2)
    have hdisj : Disjoint S11 S22 ∧ Disjoint (S11 ∪ S22) (B1 ×ˢ B2) ∧
        Disjoint ((S11 ∪ S22) ∪ (B1 ×ˢ B2)) (B2 ×ˢ B1) := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro ⟨X, Y⟩ hL hR <;>
        simp only [S11, S22, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at hL hR
      · exact not_lt_of_ge hL.1.1 hR.1.1
      · rcases hL with h1 | h2
        · exact not_lt_of_ge h1.1.2 hR.2
        · exact not_lt_of_ge hR.1 h2.1.1
      · rcases hL with (h1 | h2) | h3
        · exact not_lt_of_ge h1.1.1 hR.1
        · exact not_lt_of_ge hR.2 h2.1.2
        · exact not_lt_of_ge h3.1 hR.1
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj.2.2, Finset.card_union_of_disjoint hdisj.2.1,
      Finset.card_union_of_disjoint hdisj.1] at hcard
  have hS11_card : S11.card = PQ.card := by
    refine (Finset.card_bij
      (fun q _ ↦ (q.1.comap (QuotientGroup.mk' N), q.2.comap (QuotientGroup.mk' N)))
      (fun q hq ↦ by
        simp only [S11, B1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨⟨(QuotientGroup.ker_mk' N).symm.trans_le (Subgroup.ker_le_comap _ q.1),
            (QuotientGroup.ker_mk' N).symm.trans_le (Subgroup.ker_le_comap _ q.2)⟩,
          (Subgroup.arePermutable_comap_iff_of_surjective (QuotientGroup.mk'_surjective N)).mpr
            (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ _ _ heq ↦ Prod.ext
        (Subgroup.comap_injective (QuotientGroup.mk'_surjective N) (congrArg Prod.fst heq))
        (Subgroup.comap_injective (QuotientGroup.mk'_surjective N) (congrArg Prod.snd heq)))
      (fun p hp ↦ ?_)).symm
    have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact ⟨(p.1.map (QuotientGroup.mk' N), p.2.map (QuotientGroup.mk' N)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hp).2.map (QuotientGroup.mk' N)⟩,
      Prod.ext (Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' N).trans_le
          (Finset.mem_filter.mp h1.1).2))
        (Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' N).trans_le
          (Finset.mem_filter.mp h1.2).2))⟩
  have hSIic_card : SIic.card = PN.card := by
    refine (Finset.card_bij (fun p _ ↦ (p.1.map N.subtype, p.2.map N.subtype))
      (fun p hp ↦ by
        simp only [SIic, IicN, PN, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact ⟨⟨Subgroup.map_subtype_le _, Subgroup.map_subtype_le _⟩,
          (Subgroup.arePermutable_map_subtype_iff p.1 p.2).mpr hp⟩)
      (fun _ _ _ _ heq ↦ Prod.ext (Subgroup.map_subtype_inj.mp (congrArg Prod.fst heq))
        (Subgroup.map_subtype_inj.mp (congrArg Prod.snd heq)))
      (fun q hq ↦ ?_)).symm
    have hq1 := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    have hle1 : q.1 ≤ N := (Finset.mem_filter.mp hq1.1).2
    have hle2 : q.2 ≤ N := (Finset.mem_filter.mp hq1.2).2
    refine ⟨(q.1.subgroupOf N, q.2.subgroupOf N), ?_,
      Prod.ext (Subgroup.map_subgroupOf_eq_of_le hle1) (Subgroup.map_subgroupOf_eq_of_le hle2)⟩
    simp only [PN, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Subgroup.arePermutable_map_subtype_iff, Subgroup.map_subgroupOf_eq_of_le hle1,
      Subgroup.map_subgroupOf_eq_of_le hle2]
    exact (Finset.mem_filter.mp hq).2
  have hS22_card : S22.card + B2.card + B2.card + 1 = PN.card := by
    have hSIic_eq : SIic = ((S22 ∪ (B2 ×ˢ {N})) ∪ ({N} ×ˢ B2)) ∪ {(N, N)} := by
      ext ⟨X, Y⟩
      simp only [SIic, S22, hIicN_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨⟨hX, hY⟩, hP⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hX with rfl | hX <;> rcases hY with rfl | hY
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl (Or.inr ⟨rfl, hY⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hX, rfl⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨⟨hX, hY⟩, hP⟩))
      · rcases h with ((⟨⟨hX, hY⟩, hP⟩ | ⟨hX, rfl⟩) | ⟨rfl, hY⟩) | ⟨rfl, rfl⟩
        · exact ⟨⟨Or.inr hX, Or.inr hY⟩, hP⟩
        · exact ⟨⟨Or.inr hX, Or.inl rfl⟩, Subgroup.ArePermutable.of_normal_right X⟩
        · exact ⟨⟨Or.inl rfl, Or.inr hY⟩, Subgroup.ArePermutable.of_normal_left Y⟩
        · exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, Subgroup.ArePermutable.refl _⟩
    have hd : Disjoint S22 (B2 ×ˢ {N}) ∧ Disjoint (S22 ∪ (B2 ×ˢ {N})) ({N} ×ˢ B2) ∧
        Disjoint ((S22 ∪ (B2 ×ˢ {N})) ∪ ({N} ×ˢ B2)) {(N, N)} := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro ⟨X, Y⟩ hL hR <;>
        simp only [S22, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_singleton, Prod.mk.injEq] at hL hR
      · exact hN_not_B2 (hR.2 ▸ hL.1.2)
      · rcases hL with h1 | h2
        · exact hN_not_B2 (hR.1 ▸ h1.1.1)
        · exact hN_not_B2 (hR.1 ▸ h2.1)
      · rcases hR with ⟨rfl, rfl⟩
        rcases hL with (h1 | h2) | h3
        · exact hN_not_B2 h1.1.1
        · exact hN_not_B2 h2.1
        · exact hN_not_B2 h3.2
    rw [← hSIic_card, hSIic_eq, Finset.card_union_of_disjoint hd.2.2,
      Finset.card_union_of_disjoint hd.2.1, Finset.card_union_of_disjoint hd.1]
    simp
  rw [Finset.card_product, Finset.card_product] at hP_ge
  change PN.card + PQ.card + 2 * (Nat.card (Subgroup (G ⧸ N)) - 1) *
      (Nat.card (Subgroup N) - 1) ≤ P.card + 1
  rw [← hB1_card, ← hB2_card, Nat.add_sub_cancel]
  have hsub : 2 * (B1.card - 1) * B2.card + 2 * B2.card = 2 * B1.card * B2.card := by
    have : 2 * (B1.card - 1) + 2 = 2 * B1.card := by omega
    calc 2 * (B1.card - 1) * B2.card + 2 * B2.card
        = (2 * (B1.card - 1) + 2) * B2.card := by ring
      _ = 2 * B1.card * B2.card := by rw [this]
  have heq : PN.card + PQ.card + 2 * (B1.card - 1) * B2.card =
      S11.card + S22.card + B1.card * B2.card + B2.card * B1.card + 1 := by
    rw [hS11_card, ← hS22_card]; linarith [hsub]
  omega

/-- **Tărnăuceanu's normal subgroup lower bound**: for any normal subgroup $N \trianglelefteq G$ of
a finite group $G$,
$$sd(G) \ge \frac{1}{|\mathcal{L}(G)|^2} \Big(
  (|\mathcal{L}(N)| + |\mathcal{L}(G/N)| - 1)^2
  + (sd(N) - 1)|\mathcal{L}(N)|^2
  + (sd(G/N) - 1)|\mathcal{L}(G/N)|^2 \Big).$$ -/
theorem subgroupCommutativityDegree_ge_of_normal [Finite G] (N : Subgroup G) [N.Normal] :
    (1 / (Nat.card (Subgroup G) : ℚ) ^ 2) *
        (((Nat.card (Subgroup N) : ℚ) + (Nat.card (Subgroup (G ⧸ N)) : ℚ) - 1) ^ 2 +
          (subgroupCommutativityDegree N - 1) * (Nat.card (Subgroup N) : ℚ) ^ 2 +
          (subgroupCommutativityDegree (G ⧸ N) - 1) *
            (Nat.card (Subgroup (G ⧸ N)) : ℚ) ^ 2) ≤
      subgroupCommutativityDegree G := by
  have hG_pos : (0 : ℚ) < (Nat.card (Subgroup G) : ℚ) ^ 2 := by
    have : 0 < Nat.card (Subgroup G) := Nat.card_pos; positivity
  have hN_pos : 1 ≤ Nat.card (Subgroup N) := Nat.card_pos
  have hQ_pos : 1 ≤ Nat.card (Subgroup (G ⧸ N)) := Nat.card_pos
  have hN_ne : (Nat.card (Subgroup N) : ℚ) ≠ 0 := by positivity
  have hQ_ne : (Nat.card (Subgroup (G ⧸ N)) : ℚ) ≠ 0 := by positivity
  have hq :
      (Nat.card {p : Subgroup N × Subgroup N // Subgroup.ArePermutable p.1 p.2} : ℚ) +
        (Nat.card {p : Subgroup (G ⧸ N) × Subgroup (G ⧸ N) // Subgroup.ArePermutable p.1 p.2} : ℚ) +
        2 * ((Nat.card (Subgroup (G ⧸ N)) - 1 : ℕ) : ℚ) * ((Nat.card (Subgroup N) - 1 : ℕ) : ℚ) ≤
      (Nat.card {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} : ℚ) + 1 := by
    exact_mod_cast card_permutablePairs_ge_of_normal N
  rw [Nat.cast_sub hQ_pos, Nat.cast_sub hN_pos, Nat.cast_one] at hq
  rw [subgroupCommutativityDegree_def, subgroupCommutativityDegree_def,
    subgroupCommutativityDegree_def]
  have hnum :
      ((Nat.card (Subgroup N) : ℚ) + (Nat.card (Subgroup (G ⧸ N)) : ℚ) - 1) ^ 2 +
        ((Nat.card {p : Subgroup N × Subgroup N // Subgroup.ArePermutable p.1 p.2} : ℚ) /
            (Nat.card (Subgroup N) : ℚ) ^ 2 - 1) * (Nat.card (Subgroup N) : ℚ) ^ 2 +
        ((Nat.card {p : Subgroup (G ⧸ N) × Subgroup (G ⧸ N) // Subgroup.ArePermutable p.1 p.2} :
            ℚ) / (Nat.card (Subgroup (G ⧸ N)) : ℚ) ^ 2 - 1) *
          (Nat.card (Subgroup (G ⧸ N)) : ℚ) ^ 2 =
      (Nat.card {p : Subgroup N × Subgroup N // Subgroup.ArePermutable p.1 p.2} : ℚ) +
        (Nat.card {p : Subgroup (G ⧸ N) × Subgroup (G ⧸ N) // Subgroup.ArePermutable p.1 p.2} : ℚ) +
        2 * ((Nat.card (Subgroup (G ⧸ N)) : ℚ) - 1) * ((Nat.card (Subgroup N) : ℚ) - 1) - 1 := by
    field_simp [hN_ne, hQ_ne]; ring
  rw [hnum, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hG_pos.le

/-- Corollary of Tărnăuceanu's normal subgroup lower bound when both `N` and `G ⧸ N` are
quasihamiltonian (in particular, when both are abelian or Dedekind). -/
theorem subgroupCommutativityDegree_ge_of_normal_isQuasihamiltonian [Finite G]
    (N : Subgroup G) [N.Normal] (hN : IsQuasihamiltonian N) (hQ : IsQuasihamiltonian (G ⧸ N)) :
    ((Nat.card (Subgroup N) : ℚ) + (Nat.card (Subgroup (G ⧸ N)) : ℚ) - 1) ^ 2 /
        (Nat.card (Subgroup G) : ℚ) ^ 2 ≤
      subgroupCommutativityDegree G := by
  have h := subgroupCommutativityDegree_ge_of_normal N
  rw [subgroupCommutativityDegree_eq_one_iff.mpr hN,
    subgroupCommutativityDegree_eq_one_iff.mpr hQ] at h
  simpa only [sub_self, zero_mul, add_zero, one_div_mul_eq_div] using h

/-- Corollary of Tărnăuceanu's normal subgroup lower bound when `N ⊴ G` has prime index
`N.index.Prime`. -/
theorem subgroupCommutativityDegree_ge_of_index_prime [Finite G] (N : Subgroup G) [N.Normal]
    (hp : N.index.Prime) :
    (subgroupCommutativityDegree N * (Nat.card (Subgroup N) : ℚ) ^ 2 +
        2 * (Nat.card (Subgroup N) : ℚ) + 1) /
        (Nat.card (Subgroup G) : ℚ) ^ 2 ≤
      subgroupCommutativityDegree G := by
  have : Fact N.index.Prime := ⟨hp⟩
  have hQcard : Nat.card (G ⧸ N) = N.index := N.index_eq_card.symm
  have hcyc : IsCyclic (G ⧸ N) := isCyclic_of_prime_card hQcard
  have hcomm : ∀ x y : G ⧸ N, x * y = y * x := by
    obtain ⟨g, hg⟩ := hcyc; intro x y
    obtain ⟨m, rfl⟩ := hg x; obtain ⟨n, rfl⟩ := hg y
    rw [← zpow_add, add_comm, zpow_add]
  have hQqh : IsQuasihamiltonian (G ⧸ N) := fun A B ↦ by
    rw [Subgroup.arePermutable_iff]; ext z; simp only [Set.mem_mul, SetLike.mem_coe]
    exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨b, hb, a, ha, (hcomm b a).trans hab⟩,
      fun ⟨b, hb, a, ha, hba⟩ ↦ ⟨a, ha, b, hb, (hcomm a b).trans hba⟩⟩
  have hQsub : Nat.card (Subgroup (G ⧸ N)) = 2 := by
    rw [TauCeti.card_subgroups_eq_card_divisors, hQcard, hp.divisors, Finset.card_pair hp.one_lt.ne]
  have h := subgroupCommutativityDegree_ge_of_normal N
  rw [subgroupCommutativityDegree_eq_one_iff.mpr hQqh, hQsub] at h
  have hlhs :
      (1 / (Nat.card (Subgroup G) : ℚ) ^ 2) *
          (((Nat.card (Subgroup N) : ℚ) + ((2 : ℕ) : ℚ) - 1) ^ 2 +
            (subgroupCommutativityDegree N - 1) * (Nat.card (Subgroup N) : ℚ) ^ 2 +
            (1 - 1) * ((2 : ℕ) : ℚ) ^ 2) =
        (subgroupCommutativityDegree N * (Nat.card (Subgroup N) : ℚ) ^ 2 +
          2 * (Nat.card (Subgroup N) : ℚ) + 1) / (Nat.card (Subgroup G) : ℚ) ^ 2 := by
    push_cast; ring
  rwa [hlhs] at h

/-- Multiplicativity of `Group.subgroupCommutativityDegree` across a binary coprime periodic direct
product: if `AreCoprimeMulTorsion G₁ G₂`, then `sd (G₁ × G₂) = sd G₁ * sd G₂`. -/
theorem subgroupCommutativityDegree_prod_of_areCoprimeMulTorsion {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] (hcop : AreCoprimeMulTorsion G₁ G₂) :
    subgroupCommutativityDegree (G₁ × G₂) =
      subgroupCommutativityDegree G₁ * subgroupCommutativityDegree G₂ := by
  rw [subgroupCommutativityDegree_def, subgroupCommutativityDegree_def,
    subgroupCommutativityDegree_def]
  have hden : Nat.card (Subgroup (G₁ × G₂)) = Nat.card (Subgroup G₁) * Nat.card (Subgroup G₂) := by
    rw [Nat.card_congr hcop.subgroupOrderIso.toEquiv, Nat.card_prod]
  let ePairs :
      {p : Subgroup (G₁ × G₂) × Subgroup (G₁ × G₂) // Subgroup.ArePermutable p.1 p.2} ≃
        {p : Subgroup G₁ × Subgroup G₁ // Subgroup.ArePermutable p.1 p.2} ×
          {p : Subgroup G₂ × Subgroup G₂ // Subgroup.ArePermutable p.1 p.2} :=
    { toFun := fun ⟨⟨L₁, L₂⟩, hL⟩ ↦
        have hP := (hcop.prod_arePermutable_iff L₁ L₂).mp hL
        (⟨(L₁.map (MonoidHom.fst G₁ G₂), L₂.map (MonoidHom.fst G₁ G₂)), hP.1⟩,
          ⟨(L₁.map (MonoidHom.snd G₁ G₂), L₂.map (MonoidHom.snd G₁ G₂)), hP.2⟩)
      invFun := fun ⟨⟨⟨A₁, A₂⟩, hA⟩, ⟨⟨B₁, B₂⟩, hB⟩⟩ ↦
        ⟨(A₁.prod B₁, A₂.prod B₂), (Subgroup.prod_arePermutable_iff A₁ A₂ B₁ B₂).mpr ⟨hA, hB⟩⟩
      left_inv := fun ⟨⟨L₁, L₂⟩, _⟩ ↦
        Subtype.ext (Prod.ext (hcop.eq_prod_map L₁).symm (hcop.eq_prod_map L₂).symm)
      right_inv := fun ⟨⟨⟨A₁, A₂⟩, _⟩, ⟨⟨B₁, B₂⟩, _⟩⟩ ↦ by
        have h1 := hcop.subgroupOrderIso.apply_symm_apply (A₁, B₁)
        have h2 := hcop.subgroupOrderIso.apply_symm_apply (A₂, B₂)
        simp only [AreCoprimeMulTorsion.subgroupOrderIso_apply,
          AreCoprimeMulTorsion.subgroupOrderIso_symm_apply, Prod.mk.injEq] at h1 h2
        exact Prod.ext (Subtype.ext (Prod.ext h1.1 h2.1)) (Subtype.ext (Prod.ext h1.2 h2.2)) }
  have hnum : Nat.card {p : Subgroup (G₁ × G₂) × Subgroup (G₁ × G₂) //
        Subgroup.ArePermutable p.1 p.2} =
      Nat.card {p : Subgroup G₁ × Subgroup G₁ // Subgroup.ArePermutable p.1 p.2} *
        Nat.card {p : Subgroup G₂ × Subgroup G₂ // Subgroup.ArePermutable p.1 p.2} := by
    rw [Nat.card_congr ePairs, Nat.card_prod]
  rw [hnum, hden, Nat.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]

end SubgroupCommutativityDegree

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) is quasihamiltonian (since it is Dedekind). -/
theorem isQuasihamiltonian_quaternionGroup_two : IsQuasihamiltonian (QuaternionGroup 2) :=
  IsQuasihamiltonian.of_isDedekind

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) has subgroup commutativity degree `1`. -/
theorem subgroupCommutativityDegree_quaternionGroup_two :
    subgroupCommutativityDegree (QuaternionGroup 2) = 1 :=
  subgroupCommutativityDegree_eq_one_iff.mpr isQuasihamiltonian_quaternionGroup_two

/-- The dihedral group $D_3$ (`DihedralGroup 3`, order `6`) is not quasihamiltonian, even though
its subgroup lattice is modular (`DihedralGroup.instIsModularLatticeSubgroupThree`). -/
theorem not_isQuasihamiltonian_dihedralGroup_three : ¬ IsQuasihamiltonian (DihedralGroup 3) :=
  fun h ↦ DihedralGroup.not_isPermutable_zpowers_sr_zero_three
    (isQuasihamiltonian_iff_forall_isPermutable.mp h _)

/-- The dihedral group $D_3$ (`DihedralGroup 3`) has subgroup commutativity degree strictly less
than `1`. -/
theorem subgroupCommutativityDegree_dihedralGroup_three_lt_one :
    subgroupCommutativityDegree (DihedralGroup 3) < 1 :=
  lt_of_le_of_ne subgroupCommutativityDegree_le_one
    (mt subgroupCommutativityDegree_eq_one_iff.mp not_isQuasihamiltonian_dihedralGroup_three)

/-- The dihedral group $D_4$ (`DihedralGroup 4`, order `8`) is not quasihamiltonian. -/
theorem not_isQuasihamiltonian_dihedralGroup_four : ¬ IsQuasihamiltonian (DihedralGroup 4) :=
  fun h ↦ DihedralGroup.not_isPermutable_zpowers_sr_zero_four
    (isQuasihamiltonian_iff_forall_isPermutable.mp h _)

end Witnesses

end Group
