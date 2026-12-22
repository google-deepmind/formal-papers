module

public import PaperLib.GroupTheory.FreeGroup.HallSeparability
public import Mathlib.GroupTheory.PresentedGroup

import PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar

/-!
# Subgroup Separability in Direct Products: Mal'cev's, Stebe's, and Mihailova's Theorems

This module develops the theory of subgroup separability in direct products of groups, extending
`PaperLib.GroupTheory.Geometric.SubgroupSeparability`,
`PaperLib.GroupTheory.FreeGroup.HallSeparability`, and
`PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar`:

1. **ERF and $\Pi_c$ groups**: strongly subgroup separable (`Group.IsERF`) and cyclic subgroup
   separable (`Group.IsCyclicSubgroupSeparable`) groups, the implication hierarchy
   $\text{ERF} \implies \text{LERF} \implies \Pi_c \implies \text{RF}$, sufficiency of finiteness,
   pullback along injective homomorphisms, `MulEquiv` invariance, subgroup inheritance, and direct
   product factor descent (including `Group.IsLERF.of_prod_left` / `of_prod_right`).
2. **Mal'cev's Direct Product Theorem (`Group.IsERF.prod`)**: the direct product `G × H` of two
   ERF groups is ERF, proved via Goursat-style projection and finite-index coset separation.
3. **Stebe's Direct Product Theorem (`Group.IsCyclicSubgroupSeparable.prod`)**: the direct product
   `G × H` of two $\Pi_c$ groups is $\Pi_c$, splitting on whether either coordinate generator has
   finite or infinite order (using prime-power separation and Bézout's identity).
4. **Mihailova's Non-LERF Theorem (`PresentedGroup.mihailovaSubgroup`)**: for any finitely
   presented non-residually-finite group `PresentedGroup R`, the Mihailova fiber-product subgroup
   `{(u, v) | PresentedGroup.mk R u = PresentedGroup.mk R v} ≤ FreeGroup α × FreeGroup α` is
   finitely generated yet non-separable, yielding `¬ Group.IsLERF (FreeGroup α × FreeGroup α)`;
   instantiated on `BaumslagSolitar 2 3` to prove
   `Group.not_isLERF_freeGroup_fin_two_prod` and `Group.exists_isLERF_and_not_isLERF_prod`.
5. **`[Nontrivial]` witnesses** strictly separating ERF, LERF, $\Pi_c$, and non-$\Pi_c$ across
   `Multiplicative ℤ`, `FreeGroup (Fin 2)`, `FreeGroup (Fin 2) × FreeGroup (Fin 2)`, and
   `Multiplicative ℚ`.

## Main declarations

- `Group.IsERF`, `Group.isERF_def`, `Group.isERF_iff`, `Group.isERF_of_finite`,
  `Group.IsERF.isLERF`, `Group.IsERF.isCyclicSubgroupSeparable`, `Group.IsERF.of_injective`,
  `Group.isERF_congr`, `Group.IsERF.subgroup`, `Group.IsERF.of_prod_left`,
  `Group.IsERF.of_prod_right`: extended residual finiteness (ERF) and permanence.
- `Group.IsCyclicSubgroupSeparable`, `Group.isCyclicSubgroupSeparable_def`,
  `Group.isCyclicSubgroupSeparable_iff`, `Group.isCyclicSubgroupSeparable_of_finite`,
  `Group.IsLERF.isCyclicSubgroupSeparable`, `Group.IsCyclicSubgroupSeparable.residuallyFinite`,
  `Group.IsCyclicSubgroupSeparable.of_injective`, `Group.isCyclicSubgroupSeparable_congr`,
  `Group.IsCyclicSubgroupSeparable.subgroup`, `Group.IsCyclicSubgroupSeparable.of_prod_left`,
  `Group.IsCyclicSubgroupSeparable.of_prod_right`: cyclic subgroup separability ($\Pi_c$).
- `Group.IsLERF.of_prod_left`, `Group.IsLERF.of_prod_right`: factor descent for LERF.
- `Group.IsERF.prod`, `Group.isERF_prod_iff`: Mal'cev's direct product theorem for ERF.
- `Group.IsCyclicSubgroupSeparable.prod`, `Group.isCyclicSubgroupSeparable_prod_iff`:
  Stebe's direct product theorem for $\Pi_c$.
- `PresentedGroup.mihailovaSubgroup`, `PresentedGroup.mihailovaSubgroup_def`,
  `PresentedGroup.mem_mihailovaSubgroup_iff`, `PresentedGroup.mihailovaSubgroup_fg`,
  `PresentedGroup.not_isSeparable_mihailovaSubgroup`,
  `PresentedGroup.not_isLERF_freeGroup_prod`: Mihailova's fiber-product theorem.
- `Group.not_isLERF_freeGroup_fin_two_prod`, `Group.exists_isLERF_and_not_isLERF_prod`,
  `PresentedGroup.not_isSeparable_normalClosure`, `Group.not_isERF_freeGroup_fin_two`,
  `Group.isERF_multiplicative_int`, `Group.isCyclicSubgroupSeparable_multiplicative_int`,
  `Group.isLERF_freeGroup_fin_two`, `Group.isCyclicSubgroupSeparable_freeGroup_fin_two_prod`,
  `Group.not_isCyclicSubgroupSeparable_multiplicative_rat`, `Group.not_isERF_multiplicative_rat`:
  `BaumslagSolitar 2 3` instantiation and `[Nontrivial]` separating witnesses.
-/

public section

open scoped Pointwise

universe u v

/-! ### 1. Extended Residual Finiteness (ERF) and Cyclic Subgroup Separability (Πc) -/

namespace Group

private lemma fg_zpowers {G : Type u} [Group G] (g : G) : (Subgroup.zpowers g).FG :=
  (Subgroup.fg_iff _).mpr ⟨{g}, (Subgroup.zpowers_eq_closure g).symm, Set.finite_singleton g⟩

private lemma inl_injective (G : Type u) (H : Type v) [Group G] [Group H] :
    Function.Injective (MonoidHom.inl G H) := fun _ _ h ↦ congrArg Prod.fst h

private lemma inr_injective (G : Type u) (H : Type v) [Group G] [Group H] :
    Function.Injective (MonoidHom.inr G H) := fun _ _ h ↦ congrArg Prod.snd h

private lemma prod_eq_comap_inf {G : Type u} {H : Type v} [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) :
    A.prod B = A.comap (MonoidHom.fst G H) ⊓ B.comap (MonoidHom.snd G H) := rfl

private lemma finiteIndex_prod {G : Type u} {H : Type v} [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) [A.FiniteIndex] [B.FiniteIndex] :
    (A.prod B).FiniteIndex := by
  rw [prod_eq_comap_inf]; infer_instance

private noncomputable def finNormalProd {G : Type u} {H : Type v} [Group G] [Group H]
    (N : FiniteIndexNormalSubgroup G) (M : FiniteIndexNormalSubgroup H) :
    FiniteIndexNormalSubgroup (G × H) :=
  have := finiteIndex_prod N.toSubgroup M.toSubgroup
  .ofSubgroup (N.toSubgroup.prod M.toSubgroup)

/-- A group `G` is extended residually finite (`Group.IsERF`), or strongly subgroup separable,
if every subgroup of `G` is separable in `G`. -/
def IsERF (G : Type u) [Group G] : Prop := ∀ H : Subgroup G, H.IsSeparable

/-- Unfolding lemma for `Group.IsERF`. -/
theorem isERF_def (G : Type u) [Group G] : IsERF G ↔ ∀ H : Subgroup G, H.IsSeparable := Iff.rfl

/-- Characterization of `Group.IsERF` via separability of all subgroups. -/
@[simp, grind =]
theorem isERF_iff {G : Type u} [Group G] : IsERF G ↔ ∀ H : Subgroup G, H.IsSeparable := Iff.rfl

/-- A group `G` is cyclic subgroup separable (`Group.IsCyclicSubgroupSeparable`, a $\Pi_c$ group)
if every cyclic subgroup `Subgroup.zpowers g` of `G` is separable in `G`. -/
def IsCyclicSubgroupSeparable (G : Type u) [Group G] : Prop :=
  ∀ g : G, (Subgroup.zpowers g).IsSeparable

/-- Unfolding lemma for `Group.IsCyclicSubgroupSeparable`. -/
theorem isCyclicSubgroupSeparable_def (G : Type u) [Group G] :
    IsCyclicSubgroupSeparable G ↔ ∀ g : G, (Subgroup.zpowers g).IsSeparable := Iff.rfl

/-- Characterization of `Group.IsCyclicSubgroupSeparable` via separability of cyclic subgroups. -/
@[simp, grind =]
theorem isCyclicSubgroupSeparable_iff {G : Type u} [Group G] :
    IsCyclicSubgroupSeparable G ↔ ∀ g : G, (Subgroup.zpowers g).IsSeparable := Iff.rfl

/-- Every finite group is extended residually finite (`Group.IsERF`). -/
theorem isERF_of_finite {G : Type u} [Group G] [Finite G] : IsERF G :=
  fun H ↦ Subgroup.IsSeparable.of_finiteIndex H

/-- Every ERF group is subgroup separable (`Group.IsLERF`). -/
theorem IsERF.isLERF {G : Type u} [Group G] (hG : IsERF G) : IsLERF G := ⟨fun H _ ↦ hG H⟩

/-- Every subgroup separable (`Group.IsLERF`) group is cyclic subgroup separable ($\Pi_c$). -/
theorem IsLERF.isCyclicSubgroupSeparable {G : Type u} [Group G] [IsLERF G] :
    IsCyclicSubgroupSeparable G := fun g ↦ (fg_zpowers g).isSeparable

/-- Every ERF group is cyclic subgroup separable ($\Pi_c$). -/
theorem IsERF.isCyclicSubgroupSeparable {G : Type u} [Group G] (hG : IsERF G) :
    IsCyclicSubgroupSeparable G := fun g ↦ hG (Subgroup.zpowers g)

/-- Every finite group is cyclic subgroup separable ($\Pi_c$). -/
theorem isCyclicSubgroupSeparable_of_finite {G : Type u} [Group G] [Finite G] :
    IsCyclicSubgroupSeparable G := (isERF_of_finite (G := G)).isCyclicSubgroupSeparable

/-- Every cyclic subgroup separable ($\Pi_c$) group is residually finite. -/
theorem IsCyclicSubgroupSeparable.residuallyFinite {G : Type u} [Group G]
    (hG : IsCyclicSubgroupSeparable G) : ResiduallyFinite G :=
  Subgroup.isSeparable_bot_iff.mp (Subgroup.zpowers_one_eq_bot (G := G) ▸ hG 1)

/-- Extended residual finiteness (`Group.IsERF`) pulls back along injective homomorphisms. -/
theorem IsERF.of_injective {G : Type u} {G' : Type v} [Group G] [Group G']
    (hG : IsERF G) (f : G' →* G) (hf : Function.Injective f) : IsERF G' := fun H' ↦ by
  simpa only [Subgroup.comap_map_eq_self_of_injective hf H'] using (hG (H'.map f)).comap f

/-- Extended residual finiteness (`Group.IsERF`) is invariant under group isomorphism. -/
theorem isERF_congr {G : Type u} {G' : Type v} [Group G] [Group G'] (e : G ≃* G') :
    IsERF G ↔ IsERF G' :=
  ⟨fun h ↦ h.of_injective e.symm.toMonoidHom e.symm.injective,
   fun h ↦ h.of_injective e.toMonoidHom e.injective⟩

/-- Cyclic subgroup separability ($\Pi_c$) pulls back along injective homomorphisms. -/
theorem IsCyclicSubgroupSeparable.of_injective {G : Type u} {G' : Type v} [Group G] [Group G']
    (hG : IsCyclicSubgroupSeparable G) (f : G' →* G) (hf : Function.Injective f) :
    IsCyclicSubgroupSeparable G' := fun g ↦ by
  have hcomap : (Subgroup.zpowers (f g)).comap f = Subgroup.zpowers g := by
    rw [← MonoidHom.map_zpowers f g, Subgroup.comap_map_eq_self_of_injective hf]
  exact hcomap ▸ (hG (f g)).comap f

/-- Cyclic subgroup separability ($\Pi_c$) is invariant under group isomorphism. -/
theorem isCyclicSubgroupSeparable_congr {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') : IsCyclicSubgroupSeparable G ↔ IsCyclicSubgroupSeparable G' :=
  ⟨fun h ↦ h.of_injective e.symm.toMonoidHom e.symm.injective,
   fun h ↦ h.of_injective e.toMonoidHom e.injective⟩

/-- Every subgroup of an ERF group is ERF. -/
theorem IsERF.subgroup {G : Type u} [Group G] (hG : IsERF G) (M : Subgroup G) : IsERF M :=
  hG.of_injective M.subtype M.subtype_injective

/-- Every subgroup of a cyclic subgroup separable ($\Pi_c$) group is $\Pi_c$. -/
theorem IsCyclicSubgroupSeparable.subgroup {G : Type u} [Group G]
    (hG : IsCyclicSubgroupSeparable G) (M : Subgroup G) : IsCyclicSubgroupSeparable M :=
  hG.of_injective M.subtype M.subtype_injective

/-- If `G × H` is ERF, then the left factor `G` is ERF. -/
theorem IsERF.of_prod_left {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsERF (G × H)) : IsERF G := h.of_injective (MonoidHom.inl G H) (inl_injective G H)

/-- If `G × H` is ERF, then the right factor `H` is ERF. -/
theorem IsERF.of_prod_right {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsERF (G × H)) : IsERF H := h.of_injective (MonoidHom.inr G H) (inr_injective G H)

/-- If `G × H` is subgroup separable (`Group.IsLERF`), then the left factor `G` is LERF. -/
theorem IsLERF.of_prod_left {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsLERF (G × H)) : IsLERF G := IsLERF.of_injective (MonoidHom.inl G H) (inl_injective G H)

/-- If `G × H` is subgroup separable (`Group.IsLERF`), then the right factor `H` is LERF. -/
theorem IsLERF.of_prod_right {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsLERF (G × H)) : IsLERF H := IsLERF.of_injective (MonoidHom.inr G H) (inr_injective G H)

/-- If `G × H` is cyclic subgroup separable ($\Pi_c$), then the left factor `G` is $\Pi_c$. -/
theorem IsCyclicSubgroupSeparable.of_prod_left {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsCyclicSubgroupSeparable (G × H)) : IsCyclicSubgroupSeparable G :=
  h.of_injective (MonoidHom.inl G H) (inl_injective G H)

/-- If `G × H` is cyclic subgroup separable ($\Pi_c$), then the right factor `H` is $\Pi_c$. -/
theorem IsCyclicSubgroupSeparable.of_prod_right {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsCyclicSubgroupSeparable (G × H)) : IsCyclicSubgroupSeparable H :=
  h.of_injective (MonoidHom.inr G H) (inr_injective G H)

/-! ### 2. Mal'cev's Direct Product Theorem for ERF -/

/-- **Mal'cev's Theorem**: the direct product `G × H` of two extended residually finite (ERF)
groups is ERF. -/
theorem IsERF.prod {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsERF G) (hH : IsERF H) : IsERF (G × H) := by
  intro K
  rw [Subgroup.isSeparable_iff]
  rintro ⟨g, h⟩ hghK
  let P : Subgroup G := K.map (MonoidHom.fst G H)
  by_cases hgP : g ∈ P
  · obtain ⟨⟨g', h₀⟩, hgh₀K, hg'⟩ := hgP
    dsimp only [MonoidHom.coe_fst] at hg'
    rw [hg'] at hgh₀K
    let K₂ : Subgroup H := K.comap (MonoidHom.inr G H)
    have hdK₂ : h₀⁻¹ * h ∉ K₂ := fun hd ↦ by
      have hmul : (g, h₀) * (1, h₀⁻¹ * h) ∈ K := K.mul_mem hgh₀K hd
      rw [Prod.mk_mul_mk, mul_one, mul_inv_cancel_left] at hmul
      exact hghK hmul
    obtain ⟨M, hdM⟩ := (Subgroup.isSeparable_iff_exists_finiteIndexNormalSubgroup K₂).mp
      (hH K₂) (h₀⁻¹ * h) hdK₂
    let TM : Subgroup (G × H) := (⊤ : Subgroup G).prod M.toSubgroup
    have := finiteIndex_prod (⊤ : Subgroup G) M.toSubgroup
    let S : Subgroup G := (K ⊓ TM).map (MonoidHom.fst G H)
    have hmap_eq : (TM.subgroupOf K).map ((MonoidHom.fst G H).subgroupMap K) = S.subgroupOf P := by
      ext ⟨x, hxP⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subtype.exists]
      exact ⟨fun ⟨a, haK, haTM, hax⟩ ↦ ⟨a, ⟨haK, haTM⟩, congrArg Subtype.val hax⟩,
        fun ⟨a, ⟨haK, haTM⟩, hax⟩ ↦ ⟨a, haK, haTM, Subtype.ext hax⟩⟩
    have := Subgroup.instFiniteIndex_subgroupOf TM K
    have : (S.subgroupOf P).FiniteIndex := hmap_eq ▸
      Subgroup.FiniteIndex.map_of_surjective _ ((MonoidHom.fst G H).subgroupMap_surjective K)
    have : Finite (P ⧸ S.subgroupOf P) := Subgroup.finite_quotient_of_finiteIndex
    let Q := { q : P ⧸ S.subgroupOf P // q.out.val ∉ S }
    have hLq : ∀ q : Q, ∃ Lq : Subgroup G, Lq.FiniteIndex ∧ S ≤ Lq ∧ q.val.out.val ∉ Lq :=
      fun q ↦ (Subgroup.isSeparable_iff S).mp (hG S) q.val.out.val q.property
    choose L hL_fi hS_le hL_notMem using hLq
    let L₀ : Subgroup G := ⨅ q : Q, L q
    have := Subgroup.finiteIndex_iInf hL_fi
    let N : FiniteIndexNormalSubgroup G := .ofSubgroup L₀.normalCore
    have hPN_le : P ⊓ N.toSubgroup ≤ S := fun x ⟨hxP, hxN⟩ ↦ by
      let q : P ⧸ S.subgroupOf P := QuotientGroup.mk ⟨x, hxP⟩
      have hrel' : (q.out⁻¹ * ⟨x, hxP⟩ : P) ∈ S.subgroupOf P :=
        QuotientGroup.eq.mp (Quotient.out_eq q)
      have hrel : q.out.val⁻¹ * x ∈ S := hrel'
      by_cases hqS : q.out.val ∈ S
      · simpa only [mul_inv_cancel_left] using S.mul_mem hqS hrel
      · exfalso
        have hxLq := (Subgroup.mem_iInf.mp (L₀.normalCore_le hxN)) ⟨q, hqS⟩
        have hqLq : q.out.val ∈ L ⟨q, hqS⟩ := by
          have hmem := (L ⟨q, hqS⟩).mul_mem hxLq
            ((L ⟨q, hqS⟩).inv_mem (hS_le ⟨q, hqS⟩ hrel))
          simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using hmem
        exact hL_notMem ⟨q, hqS⟩ hqLq
    have := finiteIndex_prod N.toSubgroup M.toSubgroup
    refine ⟨K ⊔ (N.toSubgroup.prod M.toSubgroup), Subgroup.finiteIndex_of_le le_sup_right,
      le_sup_left, ?_⟩
    rw [Subgroup.mem_sup_of_normal_right]
    rintro ⟨⟨k₁, k₂⟩, hkK, ⟨n, m⟩, ⟨hnN, hmM⟩, hprod⟩
    have hn_eq : n = k₁⁻¹ * g := by
      have hfst : k₁ * n = g := congrArg Prod.fst hprod
      rw [← hfst, inv_mul_cancel_left]
    have hk_eq : k₂ * m = h := congrArg Prod.snd hprod
    have hnP : n ∈ P := by
      rw [hn_eq]
      exact P.mul_mem (P.inv_mem ⟨(k₁, k₂), hkK, rfl⟩) ⟨(g, h₀), hgh₀K, rfl⟩
    obtain ⟨⟨k'₁, k'₂⟩, ⟨hk'K, -, hk'M⟩, hk'n⟩ := hPN_le ⟨hnP, hnN⟩
    have hkm_K₂ : h₀⁻¹ * (k₂ * k'₂) ∈ K₂ := by
      have hmem := K.mul_mem (K.inv_mem hgh₀K) (K.mul_mem hkK hk'K)
      have hfst1 : g⁻¹ * (k₁ * k'₁) = 1 := by
        dsimp only [MonoidHom.coe_fst] at hk'n
        rw [hk'n, hn_eq, mul_inv_cancel_left, inv_mul_cancel]
      have hmem' : (g⁻¹ * (k₁ * k'₁), h₀⁻¹ * (k₂ * k'₂)) ∈ K := hmem
      rwa [hfst1] at hmem'
    refine hdM ⟨h₀⁻¹ * (k₂ * k'₂), hkm_K₂, k'₂⁻¹ * m,
      M.toSubgroup.mul_mem (M.toSubgroup.inv_mem hk'M) hmM, ?_⟩
    rw [← hk_eq]
    group
  · obtain ⟨Q, _, hPQ, hgQ⟩ := (Subgroup.isSeparable_iff P).mp (hG P) g hgP
    exact ⟨Q.comap (MonoidHom.fst G H), inferInstance, Subgroup.map_le_iff_le_comap.mp hPQ, hgQ⟩

/-- Characterization of ERF direct products: `G × H` is ERF if and only if both `G` and `H` are
ERF. -/
theorem isERF_prod_iff {G : Type u} {H : Type v} [Group G] [Group H] :
    IsERF (G × H) ↔ IsERF G ∧ IsERF H :=
  ⟨fun h ↦ ⟨h.of_prod_left, h.of_prod_right⟩, fun ⟨hG, hH⟩ ↦ hG.prod hH⟩

/-! ### 3. Stebe's Direct Product Theorem for Πc -/

private lemma exists_fin_normal_dvd_of_orderOf_pos {G : Type u} [Group G] [ResiduallyFinite G]
    (a : G) (ha : 0 < orderOf a) :
    ∃ N : FiniteIndexNormalSubgroup G,
      ∀ r : ℤ, a ^ r ∈ N.toSubgroup → (orderOf a : ℤ) ∣ r := by
  let I := { i : Fin (orderOf a) // 0 < i.val }
  have hNi : ∀ i : I, ∃ Ni : FiniteIndexNormalSubgroup G, a ^ i.val.val ∉ Ni := fun i ↦
    exists_finiteIndexNormalSubgroup_notMem (a ^ i.val.val)
      (pow_ne_one_of_lt_orderOf i.property.ne' i.val.isLt)
  choose Ni hNi using hNi
  let N₀ : Subgroup G := ⨅ i : I, (Ni i).toSubgroup
  have := Subgroup.finiteIndex_iInf fun i ↦ (Ni i).isFiniteIndex'
  have := Subgroup.normal_iInf_normal fun i ↦ (Ni i).isNormal'
  refine ⟨.ofSubgroup N₀, fun r hr ↦ ?_⟩
  by_contra hdvd
  let m : ℤ := r % (orderOf a : ℤ)
  have hd_pos : (0 : ℤ) < orderOf a := Int.natCast_pos.mpr ha
  have hm0 : 0 ≤ m := Int.emod_nonneg r hd_pos.ne'
  have hm_lt : m < orderOf a := Int.emod_lt_of_pos r hd_pos
  have hm_nat_lt : m.natAbs < orderOf a := by
    rw [← Int.natAbs_of_nonneg hm0] at hm_lt
    exact Int.ofNat_lt.mp hm_lt
  let i : I := ⟨⟨m.natAbs, hm_nat_lt⟩,
    Int.natAbs_pos.mpr fun h0 ↦ hdvd (Int.dvd_iff_emod_eq_zero.mpr h0)⟩
  have ha_eq : a ^ i.val.val = a ^ r := by
    rw [← zpow_natCast, show (i.val.val : ℤ) = m from Int.natAbs_of_nonneg hm0, zpow_mod_orderOf]
  exact hNi i (ha_eq ▸ Subgroup.mem_iInf.mp hr i)

private lemma zpow_sub_mem_of_zpow_mul_eq {G : Type u} [Group G] {a n : G} {N : Subgroup G}
    {m k : ℤ} (hmul : a ^ m * n = a ^ k) (hn : n ∈ N) : a ^ (k - m) ∈ N := by
  have heq : a ^ (k - m) = n := by
    rw [sub_eq_neg_add, zpow_add, zpow_neg, ← hmul, inv_mul_cancel_left]
  exact heq ▸ hn

private lemma separable_zpow_of_orderOf_pos_left {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsCyclicSubgroupSeparable G) (hH : IsCyclicSubgroupSeparable H)
    {a : G} {b : H} {k l : ℤ} (ha : 0 < orderOf a)
    (hnot : (a ^ k, b ^ l) ∉ Subgroup.zpowers (a, b)) :
    ∃ NM : FiniteIndexNormalSubgroup (G × H),
      (a ^ k, b ^ l) ∉ (Subgroup.zpowers (a, b) : Set (G × H)) * (NM : Set (G × H)) := by
  let d : ℕ := orderOf a
  have hb_not : b ^ (l - k) ∉ Subgroup.zpowers (b ^ (d : ℤ)) := by
    rintro ⟨q, hq⟩
    have hbq : (b ^ (d : ℤ)) ^ q = b ^ (l - k) := hq
    refine hnot ⟨k + (d : ℤ) * q, Prod.ext ?_ ?_⟩
    · change a ^ (k + (d : ℤ) * q) = a ^ k
      rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    · change b ^ (k + (d : ℤ) * q) = b ^ l
      rw [zpow_add, zpow_mul, hbq, ← zpow_add, add_sub_cancel]
  have := hG.residuallyFinite
  obtain ⟨N, hN⟩ := exists_fin_normal_dvd_of_orderOf_pos a ha
  obtain ⟨M, hM⟩ := (Subgroup.isSeparable_iff_exists_finiteIndexNormalSubgroup _).mp
    (hH (b ^ (d : ℤ))) (b ^ (l - k)) hb_not
  refine ⟨finNormalProd N M, ?_⟩
  rintro ⟨_, ⟨m, rfl⟩, ⟨n, y⟩, ⟨hnN, hyM⟩, hprod⟩
  have hfst : a ^ m * n = a ^ k := congrArg Prod.fst hprod
  have hsnd : b ^ m * y = b ^ l := congrArg Prod.snd hprod
  obtain ⟨q, hq⟩ := hN (k - m) (zpow_sub_mem_of_zpow_mul_eq hfst hnN)
  refine hM ⟨(b ^ (d : ℤ)) ^ (-q), ⟨-q, rfl⟩, y, hyM, ?_⟩
  have hpow_eq : (b ^ (d : ℤ)) ^ (-q) = b ^ (m - k) := by
    rw [← zpow_mul, show (d : ℤ) * -q = m - k by
      change (orderOf a : ℤ) * -q = m - k; rw [mul_neg, ← hq, neg_sub]]
  have hprod_b : b ^ (m - k) * y = b ^ (l - k) := by
    rw [sub_eq_neg_add m k, zpow_add, mul_assoc, hsnd, ← zpow_add, neg_add_eq_sub]
  exact hpow_eq ▸ hprod_b

private lemma notMem_zpowers_zpow_prime_of_orderOf_eq_zero {G : Type u} [Group G] {x : G}
    (hx : orderOf x = 0) {p : ℕ} (hp : p.Prime) : x ∉ Subgroup.zpowers (x ^ (p : ℤ)) := by
  rintro ⟨q, hq⟩
  have hxq : (x ^ (p : ℤ)) ^ q = x := hq
  rw [← zpow_mul] at hxq
  have hdvd : ((orderOf x : ℤ) ∣ (p : ℤ) * q - 1) :=
    orderOf_dvd_sub_iff_zpow_eq_zpow.mpr (by rw [hxq, zpow_one])
  rw [hx, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at hdvd
  exact hp.not_dvd_one (Int.natCast_dvd.mp ⟨q, hdvd.symm⟩)

private lemma dvd_of_zpow_mem_of_notMem_zpowers_prime_mul {G : Type u} [Group G]
    {x : G} {N : FiniteIndexNormalSubgroup G} {p : ℕ} (hp : p.Prime)
    (hx : x ∉ (Subgroup.zpowers (x ^ (p : ℤ)) : Set G) * (N : Set G)) {r : ℤ}
    (hr : x ^ r ∈ N.toSubgroup) : (p : ℤ) ∣ r := by
  by_contra hdvd
  have hcop : Nat.Coprime p r.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ hdvd (Int.natCast_dvd.mpr h)
  have hbez := Int.gcd_eq_gcd_ab (p : ℤ) r
  change ((Nat.gcd p r.natAbs : ℕ) : ℤ) =
    (p : ℤ) * Int.gcdA (p : ℤ) r + r * Int.gcdB (p : ℤ) r at hbez
  rw [hcop, Nat.cast_one] at hbez
  refine hx ⟨(x ^ (p : ℤ)) ^ Int.gcdA (p : ℤ) r, ⟨Int.gcdA (p : ℤ) r, rfl⟩,
    (x ^ r) ^ Int.gcdB (p : ℤ) r, N.toSubgroup.zpow_mem hr _, ?_⟩
  change (x ^ (p : ℤ)) ^ Int.gcdA (p : ℤ) r * (x ^ r) ^ Int.gcdB (p : ℤ) r = x
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez, zpow_one]

/-- **Stebe's Theorem (1968)**: the direct product `G × H` of two cyclic subgroup separable
($\Pi_c$) groups is cyclic subgroup separable ($\Pi_c$). -/
theorem IsCyclicSubgroupSeparable.prod {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsCyclicSubgroupSeparable G) (hH : IsCyclicSubgroupSeparable H) :
    IsCyclicSubgroupSeparable (G × H) := by
  rintro ⟨a, b⟩
  rw [Subgroup.isSeparable_iff]
  rintro ⟨g, h⟩ hgh
  by_cases hg : g ∈ Subgroup.zpowers a
  · by_cases hh : h ∈ Subgroup.zpowers b
    · obtain ⟨k, rfl⟩ := hg
      obtain ⟨l, rfl⟩ := hh
      suffices ∃ NM : FiniteIndexNormalSubgroup (G × H),
          (a ^ k, b ^ l) ∉
            (Subgroup.zpowers (a, b) : Set (G × H)) * (NM : Set (G × H)) by
        obtain ⟨NM, hNM⟩ := this
        exact ⟨Subgroup.zpowers (a, b) ⊔ NM.toSubgroup,
          Subgroup.finiteIndex_of_le le_sup_right, le_sup_left, fun hmem ↦ hNM (by
            rwa [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _
              Subgroup.le_normalizer_of_normal] at hmem)⟩
      by_cases ha : 0 < orderOf a
      · exact separable_zpow_of_orderOf_pos_left hG hH ha hgh
      · by_cases hb : 0 < orderOf b
        · have hnot' : (b ^ l, a ^ k) ∉ Subgroup.zpowers (b, a) := fun ⟨m, hm⟩ ↦
            hgh ⟨m, Prod.ext (congrArg Prod.snd hm) (congrArg Prod.fst hm)⟩
          obtain ⟨NM, hNM⟩ := separable_zpow_of_orderOf_pos_left hH hG hb hnot'
          refine ⟨NM.comap (MulEquiv.prodComm : G × H ≃* H × G).toMonoidHom, ?_⟩
          rintro ⟨_, ⟨m, rfl⟩, nm, hnm, hprod⟩
          refine hNM ⟨(b, a) ^ m, ⟨m, rfl⟩, MulEquiv.prodComm nm, hnm, ?_⟩
          simpa only [map_mul, map_zpow, MulEquiv.coe_toMonoidHom, MulEquiv.coe_prodComm,
            Prod.swap_prod_mk] using congrArg MulEquiv.prodComm hprod
        · have hkl : k ≠ l := fun hkl_eq ↦ hgh ⟨k, by simp [hkl_eq]⟩
          obtain ⟨p, hp_le, hp⟩ := Nat.exists_infinite_primes ((k - l).natAbs + 1)
          have hnot_dvd : ¬ (p : ℤ) ∣ (k - l) := fun hdiv ↦ by
            have := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hkl))
              (Int.natCast_dvd.mp hdiv)
            omega
          obtain ⟨N, hN⟩ := (Subgroup.isSeparable_iff_exists_finiteIndexNormalSubgroup _).mp
            (hG (a ^ (p : ℤ))) a (notMem_zpowers_zpow_prime_of_orderOf_eq_zero
              (Nat.eq_zero_of_not_pos ha) hp)
          obtain ⟨M, hM⟩ := (Subgroup.isSeparable_iff_exists_finiteIndexNormalSubgroup _).mp
            (hH (b ^ (p : ℤ))) b (notMem_zpowers_zpow_prime_of_orderOf_eq_zero
              (Nat.eq_zero_of_not_pos hb) hp)
          refine ⟨finNormalProd N M, ?_⟩
          rintro ⟨_, ⟨m, rfl⟩, ⟨n, y⟩, ⟨hnN, hyM⟩, hprod⟩
          have hfst := zpow_sub_mem_of_zpow_mul_eq (congrArg Prod.fst hprod) hnN
          have hsnd := zpow_sub_mem_of_zpow_mul_eq (congrArg Prod.snd hprod) hyM
          have hsub := Int.dvd_sub (dvd_of_zpow_mem_of_notMem_zpowers_prime_mul hp hN hfst)
            (dvd_of_zpow_mem_of_notMem_zpowers_prime_mul hp hM hsnd)
          exact hnot_dvd (by simpa only [sub_sub_sub_cancel_right] using hsub)
    · obtain ⟨Q, _, hbQ, hhQ⟩ := (Subgroup.isSeparable_iff _).mp (hH b) h hh
      exact ⟨Q.comap (MonoidHom.snd G H), inferInstance,
        Subgroup.zpowers_le.mpr (hbQ (Subgroup.mem_zpowers b)), hhQ⟩
  · obtain ⟨Q, _, haQ, hgQ⟩ := (Subgroup.isSeparable_iff _).mp (hG a) g hg
    exact ⟨Q.comap (MonoidHom.fst G H), inferInstance,
      Subgroup.zpowers_le.mpr (haQ (Subgroup.mem_zpowers a)), hgQ⟩

/-- Characterization of cyclic subgroup separable direct products: `G × H` is $\Pi_c$ if and only
if both `G` and `H` are $\Pi_c$. -/
theorem isCyclicSubgroupSeparable_prod_iff {G : Type u} {H : Type v} [Group G] [Group H] :
    IsCyclicSubgroupSeparable (G × H) ↔
      IsCyclicSubgroupSeparable G ∧ IsCyclicSubgroupSeparable H :=
  ⟨fun h ↦ ⟨h.of_prod_left, h.of_prod_right⟩, fun ⟨hG, hH⟩ ↦ hG.prod hH⟩

end Group

/-! ### 4. Mihailova's Non-LERF Theorem and Baumslag–Solitar Instantiation -/

namespace PresentedGroup

/-- The **Mihailova fiber-product subgroup** of `FreeGroup α × FreeGroup α` associated with a
group presentation `PresentedGroup R`: pairs `(u, v)` having equal image in `PresentedGroup R`. -/
def mihailovaSubgroup {α : Type u} (R : Set (FreeGroup α)) :
    Subgroup (FreeGroup α × FreeGroup α) where
  carrier := { p | mk R p.1 = mk R p.2 }
  mul_mem' hx hy := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, map_mul] at *
    rw [hx, hy]
  one_mem' := rfl
  inv_mem' hx := by
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv, map_inv] at *
    rw [hx]

/-- Unfolding lemma for `PresentedGroup.mihailovaSubgroup`. -/
theorem mihailovaSubgroup_def {α : Type u} (R : Set (FreeGroup α)) :
    (mihailovaSubgroup R : Set (FreeGroup α × FreeGroup α)) = { p | mk R p.1 = mk R p.2 } := by
  ext p; rfl

/-- Membership characterization for `PresentedGroup.mihailovaSubgroup`. -/
@[simp, grind =]
theorem mem_mihailovaSubgroup_iff {α : Type u} {R : Set (FreeGroup α)}
    {p : FreeGroup α × FreeGroup α} :
    p ∈ mihailovaSubgroup R ↔ mk R p.1 = mk R p.2 := Iff.rfl

/-- When the generator alphabet `α` and relator set `R` are both finite, the Mihailova subgroup
`PresentedGroup.mihailovaSubgroup R ≤ FreeGroup α × FreeGroup α` is finitely generated. -/
theorem mihailovaSubgroup_fg {α : Type u} [Finite α] {R : Set (FreeGroup α)} (hR : R.Finite) :
    (mihailovaSubgroup R).FG := by
  let S : Set (FreeGroup α × FreeGroup α) :=
    Set.range (fun a : α ↦ (FreeGroup.of a, FreeGroup.of a)) ∪
      (fun r : FreeGroup α ↦ (r, (1 : FreeGroup α))) '' R
  refine (Subgroup.fg_iff _).mpr ⟨S, le_antisymm ?_ ?_, (Set.finite_range _).union (hR.image _)⟩
  · rw [Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact rfl
    · exact (one_of_mem hr).trans (map_one _).symm
  · let H : Subgroup (FreeGroup α × FreeGroup α) := Subgroup.closure S
    have hdiag : ∀ w : FreeGroup α, (w, w) ∈ H := fun w ↦ by
      induction w with
      | one => exact H.one_mem
      | of a => exact Subgroup.subset_closure (Set.mem_union_left _ ⟨a, rfl⟩)
      | inv_of a ha => exact H.inv_mem ha
      | mul x y hx hy => exact H.mul_mem hx hy
    have : (H.comap (MonoidHom.inl (FreeGroup α) (FreeGroup α))).Normal := ⟨fun n hn w ↦ by
      have hconj := H.mul_mem (H.mul_mem (hdiag w) hn) (H.inv_mem (hdiag w))
      simpa only [Subgroup.mem_comap, MonoidHom.inl_apply, Prod.mk_mul_mk, mul_one,
        Prod.inv_mk, mul_inv_cancel] using hconj⟩
    have hnc : Subgroup.normalClosure R ≤ H.comap (MonoidHom.inl (FreeGroup α) (FreeGroup α)) :=
      Subgroup.normalClosure_le_normal fun r hr ↦ Subgroup.subset_closure
        (Set.mem_union_right _ ⟨r, hr, rfl⟩)
    rintro ⟨u, v⟩ huv
    have huv_nc : u * v⁻¹ ∈ Subgroup.normalClosure R :=
      mk_eq_one_iff.mp (by rw [map_mul, map_inv, huv, mul_inv_cancel])
    have hmul : (u * v⁻¹, (1 : FreeGroup α)) * (v, v) ∈ H := H.mul_mem (hnc huv_nc) (hdiag v)
    simpa only [Prod.mk_mul_mk, inv_mul_cancel_right, one_mul] using hmul

/-- **Mihailova's Non-Separability Theorem**: if `PresentedGroup R` is not residually finite,
then `PresentedGroup.mihailovaSubgroup R` is not separable in `FreeGroup α × FreeGroup α`. -/
theorem not_isSeparable_mihailovaSubgroup {α : Type u} (R : Set (FreeGroup α))
    (hnrf : ¬ Group.ResiduallyFinite (PresentedGroup R)) :
    ¬ (mihailovaSubgroup R).IsSeparable := by
  rw [Group.residuallyFinite_iff_forall_finiteIndex] at hnrf
  push Not at hnrf
  obtain ⟨x, hx_all, hx1⟩ := hnrf
  obtain ⟨u₀, rfl⟩ := mk_surjective R x
  have hu₀_not : (u₀, (1 : FreeGroup α)) ∉ mihailovaSubgroup R := by
    rw [mem_mihailovaSubgroup_iff, map_one]; exact hx1
  rw [Subgroup.isSeparable_iff]
  intro hsep
  obtain ⟨K, _, hMK, hu₀K⟩ := hsep (u₀, 1) hu₀_not
  let L : Subgroup (FreeGroup α) := K.comap (MonoidHom.inl (FreeGroup α) (FreeGroup α))
  have := Subgroup.FiniteIndex.map_of_surjective L (mk_surjective R)
  obtain ⟨u₁, hu₁L, hu₁_eq⟩ := Subgroup.mem_map.mp (hx_all (L.map (mk R)))
  have hrel : (u₁⁻¹ * u₀, (1 : FreeGroup α)) ∈ mihailovaSubgroup R := by
    rw [mem_mihailovaSubgroup_iff, map_mul, map_inv, hu₁_eq, inv_mul_cancel, map_one]
  have hmul : (u₁, (1 : FreeGroup α)) * (u₁⁻¹ * u₀, (1 : FreeGroup α)) ∈ K :=
    K.mul_mem hu₁L (hMK hrel)
  exact hu₀K (by simpa only [Prod.mk_mul_mk, mul_inv_cancel_left, mul_one] using hmul)

/-- **General Mihailova Non-LERF Theorem**: if `α` is finite, `R` is finite, and
`PresentedGroup R` is not residually finite, then `FreeGroup α × FreeGroup α` is not LERF. -/
theorem not_isLERF_freeGroup_prod {α : Type u} [Finite α] {R : Set (FreeGroup α)}
    (hR : R.Finite) (hnrf : ¬ Group.ResiduallyFinite (PresentedGroup R)) :
    ¬ Group.IsLERF (FreeGroup α × FreeGroup α) := fun _ ↦
  not_isSeparable_mihailovaSubgroup R hnrf (mihailovaSubgroup_fg hR).isSeparable

end PresentedGroup

namespace Group

/-- **Allenby–Gregorac / Mihailova Counterexample**: `FreeGroup (Fin 2) × FreeGroup (Fin 2)` is
not subgroup separable (`¬ Group.IsLERF`), obtained from non-residual finiteness of
`BaumslagSolitar 2 3`. -/
theorem not_isLERF_freeGroup_fin_two_prod :
    ¬ IsLERF (FreeGroup (Fin 2) × FreeGroup (Fin 2)) :=
  PresentedGroup.not_isLERF_freeGroup_prod (Set.finite_singleton (baumslagSolitarRelator 2 3))
    BaumslagSolitar.not_residuallyFinite_two_three

/-- Subgroup separability (`Group.IsLERF`) is not preserved under direct products: there exist
LERF groups `G` and `H` whose direct product `G × H` is not LERF. -/
theorem exists_isLERF_and_not_isLERF_prod :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      IsLERF G ∧ IsLERF H ∧ ¬ IsLERF (G × H) :=
  ⟨FreeGroup (Fin 2), FreeGroup (Fin 2), inferInstance, inferInstance,
    FreeGroup.instIsLERF (Fin 2), FreeGroup.instIsLERF (Fin 2), not_isLERF_freeGroup_fin_two_prod⟩

end Group

/-! ### 5. Nontrivial Separating Witnesses -/

namespace PresentedGroup

/-- If `PresentedGroup R` is not residually finite, then `Subgroup.normalClosure R` is not
separable in `FreeGroup α`. -/
theorem not_isSeparable_normalClosure {α : Type u} (R : Set (FreeGroup α))
    (hnrf : ¬ Group.ResiduallyFinite (PresentedGroup R)) :
    ¬ (Subgroup.normalClosure R).IsSeparable := by
  rw [Group.residuallyFinite_iff_forall_finiteIndex] at hnrf
  push Not at hnrf
  obtain ⟨x, hx_all, hx1⟩ := hnrf
  obtain ⟨w, rfl⟩ := mk_surjective R x
  have hw_not : w ∉ Subgroup.normalClosure R := fun hw ↦ hx1 (mk_eq_one_iff.mpr hw)
  rw [Subgroup.isSeparable_iff]
  intro hsep
  obtain ⟨K, _, hRK, hwK⟩ := hsep w hw_not
  have := Subgroup.FiniteIndex.map_of_surjective K (mk_surjective R)
  obtain ⟨k, hkK, hk_eq⟩ := Subgroup.mem_map.mp (hx_all (K.map (mk R)))
  have hnc : k⁻¹ * w ∈ Subgroup.normalClosure R :=
    mk_eq_one_iff.mp (by rw [map_mul, map_inv, hk_eq, inv_mul_cancel])
  exact hwK (by simpa only [mul_inv_cancel_left] using K.mul_mem hkK (hRK hnc))

end PresentedGroup

namespace Group

/-- The infinite cyclic group `Multiplicative ℤ` is extended residually finite (`Group.IsERF`). -/
theorem isERF_multiplicative_int : IsERF (Multiplicative ℤ) := fun H ↦ by
  obtain ⟨g, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq H).mp inferInstance
  exact (fg_zpowers g).isSeparable

/-- The infinite cyclic group `Multiplicative ℤ` is cyclic subgroup separable ($\Pi_c$). -/
theorem isCyclicSubgroupSeparable_multiplicative_int :
    IsCyclicSubgroupSeparable (Multiplicative ℤ) :=
  isERF_multiplicative_int.isCyclicSubgroupSeparable

/-- The free group `FreeGroup (Fin 2)` of rank `2` is subgroup separable (`Group.IsLERF`). -/
theorem isLERF_freeGroup_fin_two : IsLERF (FreeGroup (Fin 2)) := FreeGroup.instIsLERF (Fin 2)

/-- The free group `FreeGroup (Fin 2)` is LERF yet not extended residually finite (`¬ IsERF`). -/
theorem not_isERF_freeGroup_fin_two : ¬ IsERF (FreeGroup (Fin 2)) := fun h ↦
  PresentedGroup.not_isSeparable_normalClosure {baumslagSolitarRelator 2 3}
    BaumslagSolitar.not_residuallyFinite_two_three (h _)

/-- By Stebe's theorem, `FreeGroup (Fin 2) × FreeGroup (Fin 2)` is cyclic subgroup separable
($\Pi_c$), even though it fails to be LERF (`Group.not_isLERF_freeGroup_fin_two_prod`). -/
theorem isCyclicSubgroupSeparable_freeGroup_fin_two_prod :
    IsCyclicSubgroupSeparable (FreeGroup (Fin 2) × FreeGroup (Fin 2)) :=
  IsCyclicSubgroupSeparable.prod IsLERF.isCyclicSubgroupSeparable IsLERF.isCyclicSubgroupSeparable

/-- The nontrivial divisible group `Multiplicative ℚ` is not cyclic subgroup separable
(`¬ Group.IsCyclicSubgroupSeparable`). -/
theorem not_isCyclicSubgroupSeparable_multiplicative_rat :
    ¬ IsCyclicSubgroupSeparable (Multiplicative ℚ) :=
  fun h ↦ not_residuallyFinite_multiplicative_rat h.residuallyFinite

/-- The nontrivial divisible group `Multiplicative ℚ` is not extended residually finite
(`¬ Group.IsERF`). -/
theorem not_isERF_multiplicative_rat : ¬ IsERF (Multiplicative ℚ) :=
  fun h ↦ not_isLERF_multiplicative_rat h.isLERF

end Group
