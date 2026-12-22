module

public import PaperLib.GroupTheory.Torsion.PiCoprimeDecomposition
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Cyclicity Degree of Finite Groups and Coprime Product Multiplicativity

This module develops Tărnăuceanu and Tóth's *cyclicity degree* of finite groups
(`Group.cyclicityDegree`), its basic order-theoretic and isomorphism-invariance properties, its
coprime direct-product multiplicativity across binary and finite indexed families
(`AreCoprimeMulTorsion`, `ArePairwiseCoprimeMulTorsion`), and concrete non-modular witnesses
including the non-coprime sharpness counterexample $C_2 \times C_2$ and the order-$8$ dihedral
group $D_4$ (`DihedralGroup 4`).

## Main declarations

- **Cyclic subgroups and cyclicity degree**: `Group.cyclicSubgroupSet`,
  `Group.cyclicSubgroupSet_def`, `Group.mem_cyclicSubgroupSet_iff`,
  `Group.bot_mem_cyclicSubgroupSet`, `Group.one_le_natCard_cyclicSubgroupSet`,
  `Group.cyclicityDegree`, `Group.cyclicityDegree_def`, `Group.cyclicityDegree_eq_div`,
  `Group.cyclicityDegree_of_infinite`, `Group.cyclicityDegree_congr`, `Group.cyclicityDegree_pos`,
  `Group.cyclicityDegree_nonneg`, `Group.cyclicityDegree_le_one`,
  `Group.cyclicityDegree_eq_one_iff`, `Group.cyclicityDegree_eq_one_of_isCyclic`,
  `Group.cyclicityDegree_multiplicative_zmod`.
- **Coprime direct-product multiplicativity**: `AreCoprimeMulTorsion.isCyclic_prod_iff`,
  `AreCoprimeMulTorsion.isCyclic_subgroup_iff`, `AreCoprimeMulTorsion.cyclicSubgroupOrderIso`,
  `AreCoprimeMulTorsion.cyclicSubgroupOrderIso_def`,
  `AreCoprimeMulTorsion.cyclicSubgroupOrderIso_apply_fst`,
  `AreCoprimeMulTorsion.cyclicSubgroupOrderIso_apply_snd`,
  `AreCoprimeMulTorsion.cyclicSubgroupOrderIso_symm_apply`,
  `AreCoprimeMulTorsion.natCard_cyclicSubgroupSet_prod_eq`,
  `Group.cyclicityDegree_prod_of_areCoprimeMulTorsion`, `Group.cyclicityDegree_prod_of_coprime`,
  `ArePairwiseCoprimeMulTorsion.subgroup`, `ArePairwiseCoprimeMulTorsion.isCyclic_pi_iff`,
  `ArePairwiseCoprimeMulTorsion.isCyclic_pi_subgroup_iff`,
  `ArePairwiseCoprimeMulTorsion.isCyclic_subgroup_iff`,
  `ArePairwiseCoprimeMulTorsion.cyclicSubgroupEquiv`,
  `ArePairwiseCoprimeMulTorsion.cyclicSubgroupEquiv_def`,
  `ArePairwiseCoprimeMulTorsion.cyclicSubgroupEquiv_apply`,
  `ArePairwiseCoprimeMulTorsion.cyclicSubgroupEquiv_symm_apply`,
  `ArePairwiseCoprimeMulTorsion.natCard_cyclicSubgroupSet_pi_eq_prod`,
  `Group.cyclicityDegree_pi_of_arePairwiseCoprimeMulTorsion`,
  `Group.cyclicityDegree_pi_of_pairwise_coprime`.
- **Non-modular witnesses and sharpness counterexamples**:
  `Group.cyclicityDegree_dihedralGroup_two`, `Group.cyclicityDegree_zmod_two_prod`,
  `Group.cyclicityDegree_zmod_two_prod_ne_mul`, `Group.cyclicityDegree_dihedralGroup_four`.

## References

* Mihai-Silviu Lazorec, *Element orders in extraspecial groups*, arXiv:2405.04141 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Cyclic Subgroups and Cyclicity Degree -/

namespace Group

section CyclicSubgroups

variable (G : Type*) [Group G]

/-- The set $\mathcal{C}(G) = \{H \le G \mid H \text{ cyclic}\}$ of all cyclic subgroups of a
group $G$. -/
def cyclicSubgroupSet : Set (Subgroup G) :=
  {H : Subgroup G | IsCyclic H}

/-- Definitional equation for `Group.cyclicSubgroupSet`. -/
theorem cyclicSubgroupSet_def :
    cyclicSubgroupSet G = {H : Subgroup G | IsCyclic H} := rfl

/-- The *cyclicity degree* $\mathrm{cdeg}(G) = |\mathcal{C}(G)| / |\mathcal{L}(G)| \in \mathbb{Q}$
of a finite group $G$, equal to $0$ on infinite groups. -/
noncomputable def cyclicityDegree : ℚ :=
  @dite ℚ (Finite G) (Classical.propDecidable (Finite G))
    (fun _ ↦ (Nat.card (cyclicSubgroupSet G) : ℚ) / (Nat.card (Subgroup G) : ℚ))
    (fun _ ↦ 0)

/-- Definitional formula for `Group.cyclicityDegree`. -/
theorem cyclicityDegree_def :
    cyclicityDegree G =
      @dite ℚ (Finite G) (Classical.propDecidable (Finite G))
        (fun _ ↦ (Nat.card (cyclicSubgroupSet G) : ℚ) / (Nat.card (Subgroup G) : ℚ))
        (fun _ ↦ 0) := rfl

end CyclicSubgroups

section CyclicityDegreeAPI

variable {G H : Type*} [Group G] [Group H]

/-- Membership characterization for `Group.cyclicSubgroupSet`. -/
@[simp, grind =]
theorem mem_cyclicSubgroupSet_iff {K : Subgroup G} :
    K ∈ cyclicSubgroupSet G ↔ IsCyclic K := Iff.rfl

/-- The trivial subgroup `⊥` always belongs to `Group.cyclicSubgroupSet G`. -/
theorem bot_mem_cyclicSubgroupSet : (⊥ : Subgroup G) ∈ cyclicSubgroupSet G :=
  mem_cyclicSubgroupSet_iff.mpr inferInstance

/-- For every finite group `G`, `Group.cyclicSubgroupSet G` has at least one element. -/
theorem one_le_natCard_cyclicSubgroupSet [Finite G] :
    1 ≤ Nat.card (cyclicSubgroupSet G) :=
  have : Nonempty (cyclicSubgroupSet G) := ⟨⟨⊥, bot_mem_cyclicSubgroupSet⟩⟩
  Nat.card_pos

/-- Evaluation of `Group.cyclicityDegree G` on a finite group as the rational ratio
`Nat.card (cyclicSubgroupSet G) / Nat.card (Subgroup G)`. -/
theorem cyclicityDegree_eq_div [Finite G] :
    cyclicityDegree G = (Nat.card (cyclicSubgroupSet G) : ℚ) / (Nat.card (Subgroup G) : ℚ) := by
  rw [cyclicityDegree_def]; split_ifs; rfl

/-- On any infinite group `G`, `Group.cyclicityDegree G = 0`. -/
@[simp, grind =]
theorem cyclicityDegree_of_infinite [Infinite G] : cyclicityDegree G = 0 := by
  rw [cyclicityDegree_def]
  split_ifs with h
  · exact False.elim (not_finite_iff_infinite.mpr inferInstance h)
  · rfl

/-- Isomorphic groups have the same cyclicity degree. -/
theorem cyclicityDegree_congr (e : G ≃* H) : cyclicityDegree G = cyclicityDegree H := by
  by_cases hG : Finite G
  · have : Finite H := Finite.of_equiv G e.toEquiv
    rw [cyclicityDegree_eq_div, cyclicityDegree_eq_div]
    let eSub : Subgroup G ≃ Subgroup H := ⟨Subgroup.map (e : G →* H),
      Subgroup.map (e.symm : H →* G), fun K ↦ by simp [Subgroup.map_map],
      fun K' ↦ by simp [Subgroup.map_map]⟩
    let eCyc : cyclicSubgroupSet G ≃ cyclicSubgroupSet H :=
      ⟨fun ⟨K, hK⟩ ↦ ⟨eSub K, (e.subgroupMap K).isCyclic.mp hK⟩,
        fun ⟨K', hK'⟩ ↦ ⟨eSub.symm K', (e.symm.subgroupMap K').isCyclic.mp hK'⟩,
        fun ⟨K, _⟩ ↦ Subtype.ext (eSub.left_inv K), fun ⟨K', _⟩ ↦ Subtype.ext (eSub.right_inv K')⟩
    rw [Nat.card_congr eCyc, Nat.card_congr eSub]
  · have : Infinite G := not_finite_iff_infinite.mp hG
    have : Infinite H := (Equiv.infinite_iff e.toEquiv).mp inferInstance
    simp

/-- The cyclicity degree of any finite group is strictly positive. -/
theorem cyclicityDegree_pos [Finite G] : 0 < cyclicityDegree G := by
  rw [cyclicityDegree_eq_div]
  have hnum : 0 < Nat.card (cyclicSubgroupSet G) := one_le_natCard_cyclicSubgroupSet
  have hden : 0 < Nat.card (Subgroup G) := Nat.card_pos
  positivity

/-- The cyclicity degree of any group (finite or infinite) is nonnegative. -/
theorem cyclicityDegree_nonneg : 0 ≤ cyclicityDegree G := by
  by_cases hG : Finite G
  · exact cyclicityDegree_pos.le
  · have : Infinite G := not_finite_iff_infinite.mp hG; simp

/-- The cyclicity degree of any group (finite or infinite) is at most `1`. -/
theorem cyclicityDegree_le_one : cyclicityDegree G ≤ 1 := by
  by_cases hG : Finite G
  · rw [cyclicityDegree_eq_div]
    have hden_pos : (0 : ℚ) < (Nat.card (Subgroup G) : ℚ) := by
      have : 0 < Nat.card (Subgroup G) := Nat.card_pos; positivity
    rw [div_le_one hden_pos]
    exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · have : Infinite G := not_finite_iff_infinite.mp hG; simp

/-- A finite group `G` has `cyclicityDegree G = 1` if and only if `G` is cyclic. -/
theorem cyclicityDegree_eq_one_iff [Finite G] : cyclicityDegree G = 1 ↔ IsCyclic G := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let _ : Fintype (cyclicSubgroupSet G) := Fintype.ofFinite (cyclicSubgroupSet G)
  rw [cyclicityDegree_eq_div]
  have hden_pos : (0 : ℚ) < (Nat.card (Subgroup G) : ℚ) := by
    have : 0 < Nat.card (Subgroup G) := Nat.card_pos; positivity
  rw [div_eq_one_iff_eq hden_pos.ne', Nat.cast_inj, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hfilt : (Finset.univ.filter fun K : Subgroup G ↦ K ∈ cyclicSubgroupSet G) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
    have htop : (⊤ : Subgroup G) ∈ cyclicSubgroupSet G :=
      (Finset.mem_filter.mp (hfilt.symm ▸ Finset.mem_univ (⊤ : Subgroup G))).2
    exact Subgroup.topEquiv.isCyclic.mp htop
  · rw [Finset.filter_true_of_mem fun K _ ↦ mem_cyclicSubgroupSet_iff.mpr inferInstance,
      Finset.card_univ]

/-- Every finite cyclic group has cyclicity degree `1`. -/
theorem cyclicityDegree_eq_one_of_isCyclic [Finite G] [IsCyclic G] : cyclicityDegree G = 1 :=
  cyclicityDegree_eq_one_iff.mpr inferInstance

/-- For every nonzero `n : ℕ`, `Group.cyclicityDegree (Multiplicative (ZMod n)) = 1`. -/
@[simp]
theorem cyclicityDegree_multiplicative_zmod (n : ℕ) [NeZero n] :
    cyclicityDegree (Multiplicative (ZMod n)) = 1 :=
  cyclicityDegree_eq_one_of_isCyclic

end CyclicityDegreeAPI

end Group

/-! ### 2. Coprime Direct-Product Multiplicativity -/

section BinaryCoprime

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

private lemma finite_and_card_of_isMulTorsion_of_isCyclic {A : Type*} [Group A]
    (hT : IsMulTorsion A) [IsCyclic A] :
    Finite A ∧ ∃ g : A, Subgroup.zpowers g = ⊤ ∧ orderOf g = Nat.card A := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic A)
  have hpos : 0 < orderOf g := (hT g).orderOf_pos
  have hcard_eq : Nat.card A = orderOf g := by rw [← Nat.card_zpowers, hg, Subgroup.card_top]
  exact ⟨Nat.finite_of_card_ne_zero (hcard_eq ▸ hpos.ne'), g, hg, hcard_eq.symm⟩

/-- Under `AreCoprimeMulTorsion G₁ G₂`, the product `G₁ × G₂` is cyclic if and only if both `G₁`
and `G₂` are cyclic. -/
theorem AreCoprimeMulTorsion.isCyclic_prod_iff (hcop : AreCoprimeMulTorsion G₁ G₂) :
    IsCyclic (G₁ × G₂) ↔ IsCyclic G₁ ∧ IsCyclic G₂ := by
  refine ⟨fun _ ↦ ⟨isCyclic_left_of_prod G₁ G₂, isCyclic_right_of_prod G₁ G₂⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨_, g₁, _, hord₁⟩ := finite_and_card_of_isMulTorsion_of_isCyclic hcop.1
  obtain ⟨_, g₂, _, hord₂⟩ := finite_and_card_of_isMulTorsion_of_isCyclic hcop.2.1
  refine Group.isCyclic_prod_iff.mpr ⟨h₁, h₂, ?_⟩
  rw [← hord₁, ← hord₂]
  exact hcop.2.2 g₁ g₂

/-- Under `AreCoprimeMulTorsion G₁ G₂`, a subgroup `L ≤ G₁ × G₂` is cyclic if and only if both of
its coordinate projections `L.map fst` and `L.map snd` are cyclic. -/
theorem AreCoprimeMulTorsion.isCyclic_subgroup_iff (hcop : AreCoprimeMulTorsion G₁ G₂)
    (L : Subgroup (G₁ × G₂)) :
    IsCyclic L ↔
      IsCyclic (L.map (MonoidHom.fst G₁ G₂)) ∧ IsCyclic (L.map (MonoidHom.snd G₁ G₂)) := by
  let L₁ := L.map (MonoidHom.fst G₁ G₂)
  let L₂ := L.map (MonoidHom.snd G₁ G₂)
  have hL : L ≃* L₁ × L₂ := (MulEquiv.subgroupCongr (hcop.eq_prod_map L)).trans (L₁.prodEquiv L₂)
  have hcopL : AreCoprimeMulTorsion L₁ L₂ := ⟨fun x ↦ Submonoid.isOfFinOrder_coe.mp (hcop.1 x.val),
    fun y ↦ Submonoid.isOfFinOrder_coe.mp (hcop.2.1 y.val), fun x y ↦ by
      rw [← Subgroup.orderOf_coe x, ← Subgroup.orderOf_coe y]; exact hcop.2.2 x.val y.val⟩
  exact hL.isCyclic.trans hcopL.isCyclic_prod_iff

/-- Under `AreCoprimeMulTorsion G₁ G₂`, `hcop.subgroupOrderIso` restricts to an order isomorphism
between `Group.cyclicSubgroupSet (G₁ × G₂)` and
`Group.cyclicSubgroupSet G₁ × Group.cyclicSubgroupSet G₂`. -/
def AreCoprimeMulTorsion.cyclicSubgroupOrderIso (hcop : AreCoprimeMulTorsion G₁ G₂) :
    Group.cyclicSubgroupSet (G₁ × G₂) ≃o
      Group.cyclicSubgroupSet G₁ × Group.cyclicSubgroupSet G₂ where
  toFun L := have hL := (hcop.isCyclic_subgroup_iff L.val).mp L.property
    (⟨L.val.map (MonoidHom.fst G₁ G₂), hL.1⟩, ⟨L.val.map (MonoidHom.snd G₁ G₂), hL.2⟩)
  invFun P := ⟨P.1.val.prod P.2.val, by
    have h := hcop.subgroupOrderIso.apply_symm_apply (P.1.val, P.2.val)
    simp only [AreCoprimeMulTorsion.subgroupOrderIso_apply,
      AreCoprimeMulTorsion.subgroupOrderIso_symm_apply, Prod.mk.injEq] at h
    exact (hcop.isCyclic_subgroup_iff (P.1.val.prod P.2.val)).mpr
      ⟨by rw [h.1]; exact P.1.property, by rw [h.2]; exact P.2.property⟩⟩
  left_inv L := Subtype.ext (hcop.eq_prod_map L.val).symm
  right_inv P := by
    have h := hcop.subgroupOrderIso.apply_symm_apply (P.1.val, P.2.val)
    simp only [AreCoprimeMulTorsion.subgroupOrderIso_apply,
      AreCoprimeMulTorsion.subgroupOrderIso_symm_apply, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  map_rel_iff' {L₁ L₂} := by
    change L₁.val.map (MonoidHom.fst G₁ G₂) ≤ L₂.val.map (MonoidHom.fst G₁ G₂) ∧
        L₁.val.map (MonoidHom.snd G₁ G₂) ≤ L₂.val.map (MonoidHom.snd G₁ G₂) ↔ L₁ ≤ L₂
    exact hcop.subgroupOrderIso.map_rel_iff (a := L₁.val) (b := L₂.val)

/-- Definitional equation for `AreCoprimeMulTorsion.cyclicSubgroupOrderIso`. -/
lemma AreCoprimeMulTorsion.cyclicSubgroupOrderIso_def (hcop : AreCoprimeMulTorsion G₁ G₂) :
    hcop.cyclicSubgroupOrderIso = ⟨⟨hcop.cyclicSubgroupOrderIso.toFun,
      hcop.cyclicSubgroupOrderIso.invFun, hcop.cyclicSubgroupOrderIso.left_inv,
      hcop.cyclicSubgroupOrderIso.right_inv⟩, hcop.cyclicSubgroupOrderIso.map_rel_iff'⟩ := rfl

/-- First coordinate of `AreCoprimeMulTorsion.cyclicSubgroupOrderIso`. -/
@[simp, grind =]
lemma AreCoprimeMulTorsion.cyclicSubgroupOrderIso_apply_fst
    (hcop : AreCoprimeMulTorsion G₁ G₂) (L : Group.cyclicSubgroupSet (G₁ × G₂)) :
    ((hcop.cyclicSubgroupOrderIso L).1 : Subgroup G₁) = L.val.map (MonoidHom.fst G₁ G₂) := rfl

/-- Second coordinate of `AreCoprimeMulTorsion.cyclicSubgroupOrderIso`. -/
@[simp, grind =]
lemma AreCoprimeMulTorsion.cyclicSubgroupOrderIso_apply_snd
    (hcop : AreCoprimeMulTorsion G₁ G₂) (L : Group.cyclicSubgroupSet (G₁ × G₂)) :
    ((hcop.cyclicSubgroupOrderIso L).2 : Subgroup G₂) = L.val.map (MonoidHom.snd G₁ G₂) := rfl

/-- Inverse of `AreCoprimeMulTorsion.cyclicSubgroupOrderIso` forms the product subgroup. -/
@[simp, grind =]
lemma AreCoprimeMulTorsion.cyclicSubgroupOrderIso_symm_apply
    (hcop : AreCoprimeMulTorsion G₁ G₂)
    (P : Group.cyclicSubgroupSet G₁ × Group.cyclicSubgroupSet G₂) :
    ((hcop.cyclicSubgroupOrderIso.symm P : Group.cyclicSubgroupSet (G₁ × G₂)) :
        Subgroup (G₁ × G₂)) = P.1.val.prod P.2.val := rfl

/-- Under `AreCoprimeMulTorsion G₁ G₂`, the number of cyclic subgroups of `G₁ × G₂` factors as
`Nat.card (Group.cyclicSubgroupSet G₁) * Nat.card (Group.cyclicSubgroupSet G₂)`. -/
theorem AreCoprimeMulTorsion.natCard_cyclicSubgroupSet_prod_eq
    (hcop : AreCoprimeMulTorsion G₁ G₂) :
    Nat.card (Group.cyclicSubgroupSet (G₁ × G₂)) =
      Nat.card (Group.cyclicSubgroupSet G₁) * Nat.card (Group.cyclicSubgroupSet G₂) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr hcop.cyclicSubgroupOrderIso.toEquiv

/-- Binary coprime multiplicativity of `Group.cyclicityDegree`: if `AreCoprimeMulTorsion G₁ G₂`,
then `cyclicityDegree (G₁ × G₂) = cyclicityDegree G₁ * cyclicityDegree G₂`. -/
theorem Group.cyclicityDegree_prod_of_areCoprimeMulTorsion (hcop : AreCoprimeMulTorsion G₁ G₂) :
    Group.cyclicityDegree (G₁ × G₂) = Group.cyclicityDegree G₁ * Group.cyclicityDegree G₂ := by
  by_cases h₁ : Finite G₁
  · by_cases h₂ : Finite G₂
    · rw [Group.cyclicityDegree_eq_div, Group.cyclicityDegree_eq_div, Group.cyclicityDegree_eq_div,
        hcop.natCard_cyclicSubgroupSet_prod_eq, hcop.natCard_subgroup_prod_eq,
        Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]
    · have : Infinite G₂ := not_finite_iff_infinite.mp h₂
      have : Infinite (G₁ × G₂) := Prod.infinite_of_right
      simp
  · have : Infinite G₁ := not_finite_iff_infinite.mp h₁
    let _ : Infinite (G₁ × G₂) := Prod.infinite_of_left
    simp

/-- Binary coprime multiplicativity of `Group.cyclicityDegree` for finite groups of coprime
cardinalities. -/
theorem Group.cyclicityDegree_prod_of_coprime [Finite G₁] [Finite G₂]
    (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) :
    Group.cyclicityDegree (G₁ × G₂) = Group.cyclicityDegree G₁ * Group.cyclicityDegree G₂ :=
  Group.cyclicityDegree_prod_of_areCoprimeMulTorsion (areCoprimeMulTorsion_of_natCoprime_card hcop)

end BinaryCoprime

section IndexedCoprime

/-- Passing to coordinate subgroups preserves `ArePairwiseCoprimeMulTorsion`. -/
theorem ArePairwiseCoprimeMulTorsion.subgroup {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ArePairwiseCoprimeMulTorsion G) (H : ∀ i, Subgroup (G i)) :
    ArePairwiseCoprimeMulTorsion fun i ↦ H i :=
  ⟨fun i x ↦ Submonoid.isOfFinOrder_coe.mp (hG.1 i x.val), fun _ _ hij x y ↦ by
    rw [← Subgroup.orderOf_coe x, ← Subgroup.orderOf_coe y]; exact hG.2 hij x.val y.val⟩

private def piInsertMulEquiv {ι : Type*} [DecidableEq ι] (H : ι → Type*) [∀ i, Group (H i)]
    {a : ι} {s : Finset ι} (ha : a ∉ s) :
    (∀ i : ↥(insert a s), H i.val) ≃* H a × ∀ i : s, H i.val where
  toFun f := (f ⟨a, Finset.mem_insert_self a s⟩, fun i ↦ f ⟨i.val, Finset.mem_insert_of_mem
      i.property⟩)
  invFun p i := if hi : i.val = a then cast (congrArg H hi.symm) p.1
    else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hi⟩
  left_inv f := by
    ext ⟨i, hi⟩
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia]
  right_inv p := Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by
    have hne : i ≠ a := fun h ↦ ha (h ▸ hi); simp [hne])
  map_mul' _ _ := Prod.ext rfl rfl

private lemma isCyclic_pi_finset {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)]
    (hH : ArePairwiseCoprimeMulTorsion H) (hcyc : ∀ i, IsCyclic (H i)) (s : Finset ι) :
    IsCyclic (∀ i : s, H i.val) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : Subsingleton (∀ i : (∅ : Finset ι), H i.val) :=
      ⟨fun _ _ ↦ funext fun ⟨_, hi⟩ ↦ absurd hi (Finset.notMem_empty _)⟩
    exact isCyclic_of_subsingleton
  | @insert a s ha ih =>
    have hcop : AreCoprimeMulTorsion (H a) (∀ i : s, H i.val) := by
      refine ⟨hH.1 a, fun x ↦ isOfFinOrder_iff_pow_eq_one.mpr ?_, fun y x ↦ ?_⟩
      · refine ⟨∏ j ∈ s.attach, orderOf (x j),
          Finset.prod_pos fun j _ ↦ (hH.1 j.val (x j)).orderOf_pos, funext fun j ↦ ?_⟩
        rw [Pi.pow_apply, Pi.one_apply]
        exact orderOf_dvd_iff_pow_eq_one.mp
          (Finset.dvd_prod_of_mem (fun r : s ↦ orderOf (x r)) (Finset.mem_univ j))
      · have hx_pow : x ^ (∏ j ∈ s.attach, orderOf (x j)) = 1 := by
          ext j; rw [Pi.pow_apply, Pi.one_apply]
          exact orderOf_dvd_iff_pow_eq_one.mp
            (Finset.dvd_prod_of_mem (fun r : s ↦ orderOf (x r)) (Finset.mem_univ j))
        exact (Nat.Coprime.prod_right fun j _ ↦ hH.2 (fun h ↦ ha (by rw [h]; exact j.property)) y
          (x j)).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hx_pow)
    exact ((piInsertMulEquiv H ha).isCyclic).mpr (hcop.isCyclic_prod_iff.mpr ⟨hcyc a, ih⟩)

/-- Under `ArePairwiseCoprimeMulTorsion H` over a finite index type `ι`, the direct product
`∀ i, H i` is cyclic if and only if every factor `H i` is cyclic. -/
theorem ArePairwiseCoprimeMulTorsion.isCyclic_pi_iff {ι : Type*} [Finite ι] {H : ι → Type*}
    [∀ i, Group (H i)] (hH : ArePairwiseCoprimeMulTorsion H) :
    IsCyclic (∀ i, H i) ↔ ∀ i, IsCyclic (H i) := by
  let _ := Fintype.ofFinite ι
  refine ⟨fun _ i ↦ isCyclic_of_surjective (Pi.evalMonoidHom H i) (Function.surjective_eval i),
    fun hcyc ↦ ?_⟩
  let e : (∀ i : ι, H i) ≃* ∀ i : (Finset.univ : Finset ι), H i.val :=
    ⟨⟨fun f i ↦ f i.val, fun f i ↦ f ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩
  exact e.isCyclic.mpr (isCyclic_pi_finset hH hcyc Finset.univ)

/-- Under `ArePairwiseCoprimeMulTorsion G` over a finite index type `ι`, the direct product
`∀ i, H i` of a family of subgroups `H i ≤ G i` is cyclic iff every `H i` is cyclic. -/
theorem ArePairwiseCoprimeMulTorsion.isCyclic_pi_subgroup_iff {ι : Type*} [Finite ι]
    {G : ι → Type*} [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G)
    (H : ∀ i, Subgroup (G i)) : IsCyclic (∀ i, H i) ↔ ∀ i, IsCyclic (H i) :=
  (hG.subgroup H).isCyclic_pi_iff

/-- Under `ArePairwiseCoprimeMulTorsion G` over a finite index type `ι`, a subgroup
`L ≤ ∀ i, G i` is cyclic if and only if every coordinate projection `L.map (Pi.evalMonoidHom G i)`
is cyclic. -/
theorem ArePairwiseCoprimeMulTorsion.isCyclic_subgroup_iff {ι : Type*} [Finite ι]
    {G : ι → Type*} [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G)
    (L : Subgroup (∀ i, G i)) :
    IsCyclic L ↔ ∀ i, IsCyclic (L.map (Pi.evalMonoidHom G i)) := by
  let H : ∀ i, Subgroup (G i) := fun i ↦ L.map (Pi.evalMonoidHom G i)
  let e₁ : (Subgroup.pi Set.univ H : Subgroup (∀ i, G i)) ≃* ∀ i, H i :=
    ⟨⟨fun x i ↦ ⟨x.val i, x.property i trivial⟩, fun f ↦ ⟨fun i ↦ (f i).val, fun i _ ↦
        (f i).property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  exact ((MulEquiv.subgroupCongr (hG.eq_pi_map L)).trans e₁).isCyclic.trans
    (hG.isCyclic_pi_subgroup_iff H)

/-- Under `ArePairwiseCoprimeMulTorsion G` over a finite index type `ι`, `Group.cyclicSubgroupSet`
on `∀ i, G i` is equivalent to `∀ i, Group.cyclicSubgroupSet (G i)`. -/
def ArePairwiseCoprimeMulTorsion.cyclicSubgroupEquiv {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G) :
    Group.cyclicSubgroupSet (∀ i, G i) ≃ ∀ i, Group.cyclicSubgroupSet (G i) where
  toFun L i := ⟨L.val.map (Pi.evalMonoidHom G i), (hG.isCyclic_subgroup_iff L.val).mp L.property i⟩
  invFun H := ⟨Subgroup.pi Set.univ (fun i ↦ (H i).val), by
    let e₁ : (Subgroup.pi Set.univ (fun i ↦ (H i).val) : Subgroup (∀ i, G i)) ≃* ∀ i, (H i).val :=
      ⟨⟨fun x i ↦ ⟨x.val i, x.property i trivial⟩, fun f ↦ ⟨fun i ↦ (f i).val, fun i _ ↦
          (f i).property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact e₁.isCyclic.mpr ((hG.isCyclic_pi_subgroup_iff _).mpr fun i ↦ (H i).property)⟩
  left_inv L := Subtype.ext (hG.eq_pi_map L.val).symm
  right_inv H := by
    funext i; apply Subtype.ext
    have h := hG.piSubgroupOrderIso.apply_symm_apply (fun j ↦ (H j).val)
    simp only [ArePairwiseCoprimeMulTorsion.piSubgroupOrderIso_symm_apply] at h
    exact congr_fun h i

/-- Definitional equation for `ArePairwiseCoprimeMulTorsion.cyclicSubgroupEquiv`. -/
lemma ArePairwiseCoprimeMulTorsion.cyclicSubgroupEquiv_def {ι : Type*} [Finite ι]
    {G : ι → Type*} [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G) :
    hG.cyclicSubgroupEquiv = ⟨hG.cyclicSubgroupEquiv.toFun, hG.cyclicSubgroupEquiv.invFun,
      hG.cyclicSubgroupEquiv.left_inv, hG.cyclicSubgroupEquiv.right_inv⟩ := rfl

/-- Evaluation of `ArePairwiseCoprimeMulTorsion.cyclicSubgroupEquiv` at coordinate `i`. -/
@[simp, grind =]
lemma ArePairwiseCoprimeMulTorsion.cyclicSubgroupEquiv_apply {ι : Type*} [Finite ι]
    {G : ι → Type*} [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G)
    (L : Group.cyclicSubgroupSet (∀ i, G i)) (i : ι) :
    (hG.cyclicSubgroupEquiv L i : Subgroup (G i)) = L.val.map (Pi.evalMonoidHom G i) := rfl

/-- Inverse of `ArePairwiseCoprimeMulTorsion.cyclicSubgroupEquiv` forms `Subgroup.pi Set.univ`. -/
@[simp, grind =]
lemma ArePairwiseCoprimeMulTorsion.cyclicSubgroupEquiv_symm_apply {ι : Type*}
    [Finite ι] {G : ι → Type*} [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G)
    (H : ∀ i, Group.cyclicSubgroupSet (G i)) :
    ((hG.cyclicSubgroupEquiv.symm H : Group.cyclicSubgroupSet (∀ i, G i)) :
        Subgroup (∀ i, G i)) = Subgroup.pi Set.univ (fun i ↦ (H i).val) := rfl

/-- Under `ArePairwiseCoprimeMulTorsion G` over `[Fintype ι]`, the cyclic subgroup count of
`∀ i, G i` factors as `∏ i, Nat.card (Group.cyclicSubgroupSet (G i))`. -/
theorem ArePairwiseCoprimeMulTorsion.natCard_cyclicSubgroupSet_pi_eq_prod {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G) :
    Nat.card (Group.cyclicSubgroupSet (∀ i, G i)) =
      ∏ i, Nat.card (Group.cyclicSubgroupSet (G i)) := by
  rw [Nat.card_congr hG.cyclicSubgroupEquiv, Nat.card_pi]

/-- Indexed coprime multiplicativity of `Group.cyclicityDegree` under
`ArePairwiseCoprimeMulTorsion G`. -/
theorem Group.cyclicityDegree_pi_of_arePairwiseCoprimeMulTorsion {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G) :
    Group.cyclicityDegree (∀ i, G i) = ∏ i, Group.cyclicityDegree (G i) := by
  classical
  by_cases hfin : ∀ i, Finite (G i)
  · have : Finite (∀ i, G i) := inferInstance
    simp_rw [Group.cyclicityDegree_eq_div]
    rw [hG.natCard_cyclicSubgroupSet_pi_eq_prod, hG.natCard_subgroup_pi_eq_prod,
      Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
  · push Not at hfin
    obtain ⟨i₀, hi₀⟩ := hfin
    have hinf_pi : Infinite (∀ i, G i) := Infinite.of_injective
      (fun x : G i₀ ↦ Function.update (fun _ ↦ 1) i₀ x) fun _ _ hxy ↦ by
        simpa using congr_fun hxy i₀
    rw [Group.cyclicityDegree_of_infinite]
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) Group.cyclicityDegree_of_infinite).symm

/-- Indexed coprime multiplicativity of `Group.cyclicityDegree` for finite groups of pairwise
coprime cardinalities. -/
theorem Group.cyclicityDegree_pi_of_pairwise_coprime {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    Group.cyclicityDegree (∀ i, G i) = ∏ i, Group.cyclicityDegree (G i) :=
  Group.cyclicityDegree_pi_of_arePairwiseCoprimeMulTorsion
    (arePairwiseCoprimeMulTorsion_of_pairwise_natCoprime_card hcop)

end IndexedCoprime

/-! ### 3. Non-Modular Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- In `DihedralGroup 2` ($C_2 \times C_2$, order `4`), a subgroup is cyclic iff it is proper
(`H ≠ ⊤`), giving `4` cyclic subgroups out of `5` total subgroups and cyclicity degree `4 / 5`. -/
theorem Group.cyclicityDegree_dihedralGroup_two :
    Group.cyclicityDegree (DihedralGroup 2) = 4 / 5 := by
  classical
  have hmem_iff : ∀ H : Subgroup (DihedralGroup 2),
      H ∈ Group.cyclicSubgroupSet (DihedralGroup 2) ↔ H ≠ ⊤ := fun H ↦ by
    rw [Group.mem_cyclicSubgroupSet_iff]
    refine ⟨fun hcyc htop ↦ ?_, fun hne ↦ ?_⟩
    · have hcyc2 : IsCyclic (DihedralGroup 2) := Subgroup.topEquiv.isCyclic.mp (htop ▸ hcyc)
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := DihedralGroup 2)
      rw [DihedralGroup.nat_card] at hg
      have hsq : ∀ x : DihedralGroup 2, x ^ 2 = 1 := by decide
      have hle : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by decide) (hsq g)
      omega
    · have hdvd : Nat.card H ∣ 4 := by
        simpa [DihedralGroup.nat_card] using Subgroup.card_subgroup_dvd_card H
      have hne4 : Nat.card H ≠ 4 := fun h4 ↦
        hne (Subgroup.eq_top_of_card_eq H (by simpa [DihedralGroup.nat_card] using h4))
      have hdvd2 : Nat.card H ∣ 2 := by
        have : 0 < Nat.card H := Nat.card_pos
        have : Nat.card H ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        interval_cases hc : Nat.card H <;> simp_all
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact isCyclic_of_card_dvd_prime hdvd2
  have : Finite (Subgroup (DihedralGroup 2)) := Finite.of_injective
    (fun H : Subgroup (DihedralGroup 2) ↦ (H : Set (DihedralGroup 2))) SetLike.coe_injective
  have heq := Nat.card_congr (Equiv.sumCompl fun H : Subgroup (DihedralGroup 2) ↦ H = ⊤)
  rw [Nat.card_sum, DihedralGroup.card_subgroups_two] at heq
  have htop_card : Nat.card {H : Subgroup (DihedralGroup 2) // H = ⊤} = 1 :=
    (Nat.card_congr ⟨fun _ ↦ PUnit.unit.{1}, fun _ ↦ ⟨⊤, rfl⟩,
      fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm, fun _ ↦ rfl⟩).trans Nat.card_unique
  have hcyc_card : Nat.card (Group.cyclicSubgroupSet (DihedralGroup 2)) = 4 := by
    have heq2 : Nat.card (Group.cyclicSubgroupSet (DihedralGroup 2)) =
        Nat.card {H : Subgroup (DihedralGroup 2) // ¬ H = ⊤} := Nat.card_congr
      ⟨fun ⟨H, hH⟩ ↦ ⟨H, (hmem_iff H).mp hH⟩, fun ⟨H, hH⟩ ↦ ⟨H, (hmem_iff H).mpr hH⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [htop_card] at heq; omega
  rw [Group.cyclicityDegree_eq_div, hcyc_card, DihedralGroup.card_subgroups_two]; norm_num

/-- Non-coprime direct product $C_2 \times C_2$
(`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`) has cyclicity degree `4 / 5`. -/
theorem Group.cyclicityDegree_zmod_two_prod :
    Group.cyclicityDegree (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 / 5 := by
  let e : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ≃* DihedralGroup 2 :=
    ⟨⟨fun p ↦ if Multiplicative.toAdd p.2 = 0 then DihedralGroup.r (Multiplicative.toAdd p.1)
        else DihedralGroup.sr (Multiplicative.toAdd p.1),
      fun | .r i => (Multiplicative.ofAdd i, 1) | .sr i => (Multiplicative.ofAdd i, .ofAdd 1),
      by decide, by decide⟩, by decide⟩
  exact (Group.cyclicityDegree_congr e).trans Group.cyclicityDegree_dihedralGroup_two

/-- Sharpness of the coprimality hypothesis in direct-product multiplicativity:
$\mathrm{cdeg}(C_2 \times C_2) = 4/5 \neq 1 = \mathrm{cdeg}(C_2) \cdot \mathrm{cdeg}(C_2)$. -/
theorem Group.cyclicityDegree_zmod_two_prod_ne_mul :
    Group.cyclicityDegree (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≠
      Group.cyclicityDegree (Multiplicative (ZMod 2)) *
        Group.cyclicityDegree (Multiplicative (ZMod 2)) := by
  rw [Group.cyclicityDegree_zmod_two_prod, Group.cyclicityDegree_multiplicative_zmod 2]; norm_num

private lemma isCyclic_dihedralSubgroup_four_iff {d : ℕ} (hd : d ∣ 4) (j : ZMod 4) :
    IsCyclic (DihedralGroup.dihedralSubgroup 4 d j) ↔ d = 1 := by
  have hle4 : d ≤ 4 := Nat.le_of_dvd (by decide) hd; interval_cases d
  · exact iff_of_false (by intro h0; simp_all) (by decide)
  · refine iff_of_true ?_ rfl
    rw [DihedralGroup.dihedralSubgroup_def, Nat.div_one, ZMod.natCast_self]
    have heq : Subgroup.closure ({DihedralGroup.r 0, DihedralGroup.sr j} :
        Set (DihedralGroup 4)) = Subgroup.zpowers (DihedralGroup.sr j) := by
      refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
      rw [Subgroup.closure_le]; rintro x (rfl | rfl)
      · rw [← DihedralGroup.one_def]; exact one_mem _
      · exact Subgroup.mem_zpowers _
    rw [heq]; exact Subgroup.isCyclic_zpowers _
  · refine iff_of_false (fun hcyc ↦ ?_) (by decide)
    let H := DihedralGroup.dihedralSubgroup 4 2 j
    have hr2 : (DihedralGroup.r 2 : DihedralGroup 4) ∈ H :=
      DihedralGroup.r_div_mem_dihedralSubgroup 4 2 j
    have hsr : DihedralGroup.sr j ∈ H := DihedralGroup.sr_mem_dihedralSubgroup 4 2 j
    have hr2_ord : orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 := by
      change orderOf (DihedralGroup.r ((2 : ℕ) : ZMod 4)) = 2
      rw [← DihedralGroup.r_one_pow 2, orderOf_pow, DihedralGroup.orderOf_r_one]; decide
    have hsub_eq : (Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)).subgroupOf H =
        (Subgroup.zpowers (DihedralGroup.sr j)).subgroupOf H := by
      rw [@IsCyclic.subgroup_eq_iff_card_eq _ _ hcyc _ _ inferInstance inferInstance,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr hr2)).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr hsr)).toEquiv,
        Nat.card_zpowers, Nat.card_zpowers, DihedralGroup.orderOf_sr, hr2_ord]
    have hmap := congrArg (Subgroup.map H.subtype) hsub_eq
    rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.zpowers_le.mpr hr2),
      Subgroup.map_subgroupOf_eq_of_le (Subgroup.zpowers_le.mpr hsr)] at hmap
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp
        (hmap ▸ Subgroup.mem_zpowers (DihedralGroup.r 2 : DihedralGroup 4)) with h1 | h1
    · rw [DihedralGroup.one_def] at h1; revert h1; decide
    · nomatch h1
  · exfalso; revert hd; decide
  · refine iff_of_false (fun hcyc ↦ ?_) (by decide)
    let H := DihedralGroup.dihedralSubgroup 4 4 j
    have hr1 : (DihedralGroup.r 1 : DihedralGroup 4) ∈ H :=
      DihedralGroup.r_div_mem_dihedralSubgroup 4 4 j
    have hsr : DihedralGroup.sr j ∈ H := DihedralGroup.sr_mem_dihedralSubgroup 4 4 j
    have hcomm : (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr j =
        DihedralGroup.sr j * DihedralGroup.r 1 :=
      congrArg Subtype.val ((@IsCyclic.commGroup _ _ hcyc).mul_comm ⟨_, hr1⟩ ⟨_, hsr⟩)
    clear hcyc H hr1 hsr; revert j hcomm; decide

/-- In `DihedralGroup 4` (order `8`), there are `7` cyclic subgroups (`3` rotation subgroups and `4`
order-`2` reflection subgroups) out of `10` total subgroups, so `cyclicityDegree = 7 / 10`. -/
theorem Group.cyclicityDegree_dihedralGroup_four :
    Group.cyclicityDegree (DihedralGroup 4) = 7 / 10 := by
  classical
  let R := TauCeti.dihedralRotations 4; have hpos : (0 : ℕ) < 4 := by decide
  let eNR := DihedralGroup.nonRotationSubgroupEquiv hpos
  have hNR_cyc : ∀ p : (d : Nat.divisors 4) × ZMod (4 / d.val),
      IsCyclic (eNR.symm p : Subgroup (DihedralGroup 4)) ↔ p.1.val = 1 := fun p ↦ by
    rw [DihedralGroup.nonRotationSubgroupEquiv_symm_apply]
    exact isCyclic_dihedralSubgroup_four_iff (Nat.mem_divisors.mp p.1.property).1 _
  let eCyc : Group.cyclicSubgroupSet (DihedralGroup 4) ≃
      Set.Iic R ⊕ {p : (d : Nat.divisors 4) × ZMod (4 / d.val) // p.1.val = 1} :=
    ⟨fun ⟨H, _⟩ ↦ if hR : H ≤ R then Sum.inl ⟨H, hR⟩ else Sum.inr ⟨eNR ⟨H, hR⟩, (hNR_cyc _).mp <| by
        have heq : (eNR.symm (eNR ⟨H, hR⟩) : Subgroup (DihedralGroup 4)) = H :=
          congrArg Subtype.val (eNR.left_inv ⟨H, hR⟩)
        rwa [heq]⟩,
      fun | Sum.inl ⟨H, hR⟩ => ⟨H, @Subgroup.isCyclic_of_le _ _ _ _ hR inferInstance⟩
          | Sum.inr ⟨p, hp⟩ => ⟨eNR.symm p, (hNR_cyc p).mpr hp⟩,
      fun ⟨H, _⟩ ↦ Subtype.ext <| by
        by_cases hR : H ≤ R; · simp [hR]
        · simp only [hR, ↓reduceDIte]; exact congrArg Subtype.val (eNR.left_inv ⟨H, hR⟩),
      fun | Sum.inl ⟨_, hR⟩ => by dsimp only; exact dite_eq_left_of_eq_true (eq_true hR)
          | Sum.inr ⟨p, _⟩ => by
              have hnot : ¬ (eNR.symm p : Subgroup (DihedralGroup 4)) ≤ R := (eNR.symm p).property
              dsimp only; rw [dite_eq_right_of_eq_false (eq_false hnot)]
              exact congrArg Sum.inr (Subtype.ext (eNR.right_inv p))⟩
  let d₁ : Nat.divisors 4 := ⟨1, by decide⟩
  let e4 : ZMod (4 / d₁.val) ≃ {p : (d : Nat.divisors 4) × ZMod (4 / d.val) // p.1.val = 1} :=
    ⟨fun j ↦ ⟨⟨d₁, j⟩, rfl⟩, fun ⟨⟨_, j⟩, hd1⟩ ↦
      cast (congrArg (fun x : Nat.divisors 4 ↦ ZMod (4 / x.val)) (Subtype.ext hd1)) j, fun _ ↦ rfl,
      fun ⟨⟨d, j⟩, hd1⟩ ↦ by have hd_eq : d = d₁ := Subtype.ext hd1; subst hd_eq; rfl⟩
  have : NeZero (4 / d₁.val) := ⟨by decide⟩
  have : Finite {p : (d : Nat.divisors 4) × ZMod (4 / d.val) // p.1.val = 1} := Finite.of_equiv _ e4
  have hcyc_card : Nat.card (Group.cyclicSubgroupSet (DihedralGroup 4)) = 7 := by
    rw [Nat.card_congr eCyc, Nat.card_sum, DihedralGroup.natCard_rotationSubgroups hpos,
      ← Nat.card_congr e4, show 4 / d₁.val = 4 by decide, Nat.card_zmod,
      show ArithmeticFunction.sigma 0 4 = 3 by decide]
  rw [Group.cyclicityDegree_eq_div, hcyc_card, DihedralGroup.card_subgroups_four]; norm_num

end Witnesses

end
