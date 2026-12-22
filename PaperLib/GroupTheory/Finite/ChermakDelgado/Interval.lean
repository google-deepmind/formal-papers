/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.Finite.ChermakDelgado.ProductHeight
import PaperLib.GroupTheory.Finite.ChermakDelgado.Subnormality
import TauCeti.Algebra.Group.Subgroup.ModularLaw

/-!
# Interval Restriction in the Chermak–Delgado Lattice

Under standard Lean axioms, this module formalizes Lijian An's interval restriction theorem for
finite groups: for any Chermak–Delgado subgroup $H \in \mathcal{CD}(G)$, $\top \in \mathcal{CD}(H)$
with $m^*(H) = \lvert H \rvert \cdot \lvert Z(H) \rvert$, a subgroup $K \le H$ belongs to
$\mathcal{CD}(H)$ iff $Z(H) \le K$ and $K.\mathrm{map}\; H.\mathrm{subtype} \in \mathcal{CD}(G)$,
and `ChermakDelgado.intervalOrderIso` identifies $\{K \in \mathcal{CD}(G) \mid Z(H) \le K \le H\}$
with $\mathcal{CD}(H)$. Concrete singleton (`A_3 \le S_3`) and nontrivial (`D_8`) interval
witnesses are also provided.

## Main definitions

- `ChermakDelgado.intervalOrderIso`: the order isomorphism between the restricted interval
  $\{K \in \mathcal{CD}(G) \mid Z(H)' \le K \le H\}$ and $\mathcal{CD}(H)$ for
  $H \in \mathcal{CD}(G)$.

## Main results

- `Subgroup.centralizer_le_centralizer_map_subtype`, `Subgroup.coe_map_subtype_mul_centralizer`,
  `Subgroup.map_subtype_inf_centralizer`,
  `Subgroup.IsChermakDelgado.centralizer_map_subtype_sup_centralizer`: relative centralizer and
  product/meet identities for subgroups $K \le H \le G$.
- `Subgroup.chermakDelgadoMeasure_subgroup_mul_natCard_centralizer`,
  `Subgroup.chermakDelgadoMeasure_le_top_of_isChermakDelgado`: interval measure product identity
  and maximality of $\top \le H$.
- `Subgroup.IsChermakDelgado.top_subgroup`, `Group.maxChermakDelgadoMeasure_of_isChermakDelgado`,
  `Subgroup.IsChermakDelgado.isChermakDelgado_subgroup_iff`: An's subgroup characterization and
  maximum measure formula $m^*(H) = \lvert H \rvert \cdot \lvert Z(H) \rvert$.
- `ChermakDelgado.subsingleton_of_isMulCommutative`,
  `ChermakDelgado.subsingleton_alternatingGroup_fin_three`,
  `Group.maxChermakDelgadoMeasure_dihedralGroup_four`,
  `ChermakDelgado.nontrivial_interval_dihedralGroup_four`: singleton and nontrivial separation
  witnesses.

## References

- L. An, *On Chermak–Delgado lattices of finite groups*, Comm. Algebra **50** (2022), Theorem 3.4.
- L. An, *Chermak–Delgado lattice extension theorems*, J. Algebra **604** (2022), Theorem 4.4.
- A. Chermak and A. Delgado, *A measuring argument for finite groups*, Proc. Amer. Math. Soc.
  **107** (1989), 907–914.
- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, AMS (2008),
  Section 1G.
* David Burrell, William Cocke, Ryan McCulloch, *On groups with few subgroups not in the
  Chermak-Delgado lattice*, arXiv:2211.14910 (2022) (source licensed under CC BY 4.0).

## Tags

Chermak-Delgado lattice, interval restriction, finite group, modular lattice
-/

public section

open scoped Pointwise

/-! ### 1. Centralizer, Measure, and Subgroup Interval Characterization -/

namespace Subgroup

section CentralizerIdentities

variable {G : Type*} [Group G]

/-- For $H \le G$ and $K \le H$, $C_G(H) \le C_G(K.\mathrm{map}\; H.\mathrm{subtype})$. -/
theorem centralizer_le_centralizer_map_subtype (H : Subgroup G) (K : Subgroup H) :
    centralizer (H : Set G) ≤ centralizer ((K.map H.subtype : Subgroup G) : Set G) :=
  centralizer_le fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.property

/-- Product $K' C_G(H) = K' \sqcup C_G(H)$ for $K' = K.\mathrm{map}\; H.\mathrm{subtype}$. -/
theorem coe_map_subtype_mul_centralizer (H : Subgroup G) (K : Subgroup H) :
    ((K.map H.subtype : Subgroup G) : Set G) * (centralizer (H : Set G) : Set G) =
      ((K.map H.subtype ⊔ centralizer (H : Set G) : Subgroup G) : Set G) :=
  (coe_mul_of_right_le_normalizer_left (K.map H.subtype) (centralizer (H : Set G))
    ((centralizer_le_centralizer_map_subtype H K).trans (centralizer_le_normalizer _))).symm

/-- Meet identity $K' \sqcap C_G(H) = (Z(H) \sqcap K).\mathrm{map}\; H.\mathrm{subtype}$. -/
theorem map_subtype_inf_centralizer (H : Subgroup G) (K : Subgroup H) :
    K.map H.subtype ⊓ centralizer (H : Set G) = (center H ⊓ K).map H.subtype := by
  ext x; refine ⟨fun ⟨⟨k, hk, hkx⟩, hxC⟩ ↦ ⟨k, ⟨?_, hk⟩, hkx⟩, ?_⟩
  · change k ∈ center H; rw [mem_center_iff]
    intro y; rw [← hkx] at hxC; exact Subtype.ext (mem_centralizer_iff.mp hxC (y : G) y.property)
  · rintro ⟨k, ⟨hkZ, hk⟩, rfl⟩
    exact ⟨⟨k, hk, rfl⟩, mem_centralizer_iff.mpr fun h hh ↦
      congrArg Subtype.val (mem_center_iff.mp hkZ ⟨h, hh⟩)⟩

private lemma centralizer_map_subtype_inf (H : Subgroup G) (K : Subgroup H) :
    centralizer ((K.map H.subtype : Subgroup G) : Set G) ⊓ H =
      (centralizer (K : Set H)).map H.subtype := by
  ext x
  refine ⟨fun ⟨hxC, hxH⟩ ↦ ⟨⟨x, hxH⟩, mem_centralizer_iff.mpr fun k hk ↦
    Subtype.ext (mem_centralizer_iff.mp hxC (k : G) ⟨k, hk, rfl⟩), rfl⟩, ?_⟩
  rintro ⟨h, hhC, rfl⟩
  exact ⟨mem_centralizer_iff.mpr fun _ ⟨k, hk, hk'⟩ ↦
    hk' ▸ congrArg Subtype.val (mem_centralizer_iff.mp hhC k hk), h.property⟩

end CentralizerIdentities

variable {G : Type*} [Group G] [Finite G]

/-- For $H \in \mathcal{CD}(G)$ and $K \le H$,
$C_G(K' \sqcup C_G(H)) = C_H(K).\mathrm{map}\; H.\mathrm{subtype}$. -/
theorem IsChermakDelgado.centralizer_map_subtype_sup_centralizer
    {H : Subgroup G} (hH : H.IsChermakDelgado) (K : Subgroup H) :
    Subgroup.centralizer ((K.map H.subtype ⊔
        Subgroup.centralizer (H : Set G) : Subgroup G) : Set G) =
      (Subgroup.centralizer (K : Set H)).map H.subtype := by
  rw [centralizer_sup, hH.centralizer_centralizer]; exact centralizer_map_subtype_inf H K

/-- **Interval measure product identity**: for $H \in \mathcal{CD}(G)$ and $K \le H$,
$m_H(K) \cdot \lvert C_G(H) \rvert =
m_G(K.\mathrm{map}\; H.\mathrm{subtype} \sqcup C_G(H)) \cdot \lvert K \sqcap Z(H) \rvert$. -/
theorem chermakDelgadoMeasure_subgroup_mul_natCard_centralizer
    {H : Subgroup G} (hH : H.IsChermakDelgado) (K : Subgroup H) :
    K.chermakDelgadoMeasure * Nat.card ↥(centralizer (H : Set G)) =
      (K.map H.subtype ⊔ centralizer (H : Set G)).chermakDelgadoMeasure *
        Nat.card ↥(K ⊓ center H) := by
  let C := centralizer (H : Set G); let K' := K.map H.subtype
  have hprod := ncard_mul_mul_card_inf K' C
  rw [coe_map_subtype_mul_centralizer H K,
    ← Nat.card_coe_set_eq ((K' ⊔ C : Subgroup G) : Set G)] at hprod
  have hsup : Nat.card ↥(K' ⊔ C) * Nat.card ↥(K' ⊓ C) = Nat.card K' * Nat.card C := hprod
  rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def,
    hH.centralizer_map_subtype_sup_centralizer K, card_subtype, ← card_subtype H K, mul_assoc,
    mul_comm (Nat.card ↥(centralizer (K : Set H))), ← mul_assoc, ← hsup,
    map_subtype_inf_centralizer H K, card_subtype, inf_comm]; ac_rfl

/-- For any $H \in \mathcal{CD}(G)$ and $K \le H$, $m_H(K) \le m_H(\top)$. -/
theorem chermakDelgadoMeasure_le_top_of_isChermakDelgado
    {H : Subgroup G} (hH : H.IsChermakDelgado) (K : Subgroup H) :
    K.chermakDelgadoMeasure ≤ (⊤ : Subgroup H).chermakDelgadoMeasure := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := ↥(centralizer (H : Set G))))
  rw [chermakDelgadoMeasure_subgroup_mul_natCard_centralizer hH K, chermakDelgadoMeasure_top,
    mul_assoc, mul_comm (Nat.card ↥(center H)), ← mul_assoc, ← chermakDelgadoMeasure_def]
  exact Nat.mul_le_mul ((isChermakDelgado_iff.mp hH) ▸ Group.chermakDelgadoMeasure_le_max _)
    (card_le_of_le inf_le_right)

/-- For $H \in \mathcal{CD}(G)$, $\top \le H$ is a Chermak–Delgado subgroup of $H$. -/
theorem IsChermakDelgado.top_subgroup {H : Subgroup G} (hH : H.IsChermakDelgado) :
    (⊤ : Subgroup H).IsChermakDelgado :=
  isChermakDelgado_iff_forall_le.mpr (chermakDelgadoMeasure_le_top_of_isChermakDelgado hH)

end Subgroup

/-- For $H \in \mathcal{CD}(G)$, $m^*(H) = \lvert H \rvert \cdot \lvert Z(H) \rvert$. -/
theorem Group.maxChermakDelgadoMeasure_of_isChermakDelgado
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : H.IsChermakDelgado) :
    Group.maxChermakDelgadoMeasure H = Nat.card H * Nat.card ↥(Subgroup.center H) := by
  rw [← Subgroup.isChermakDelgado_iff.mp hH.top_subgroup, Subgroup.chermakDelgadoMeasure_top]

/-- **Lijian An's Subgroup Characterization**: for $H \in \mathcal{CD}(G)$ and $K \le H$,
$K \in \mathcal{CD}(H)$ iff $Z(H) \le K$ and $K.\mathrm{map}\; H.\mathrm{subtype} \in
\mathcal{CD}(G)$. -/
theorem Subgroup.IsChermakDelgado.isChermakDelgado_subgroup_iff
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : H.IsChermakDelgado) {K : Subgroup H} :
    K.IsChermakDelgado ↔ Subgroup.center H ≤ K ∧ (K.map H.subtype).IsChermakDelgado := by
  let C := Subgroup.centralizer (H : Set G)
  let K' := K.map H.subtype
  have htop_mul : Group.maxChermakDelgadoMeasure H * Nat.card C =
      Group.maxChermakDelgadoMeasure G * Nat.card ↥(Subgroup.center H) := by
    rw [Group.maxChermakDelgadoMeasure_of_isChermakDelgado hH, ← isChermakDelgado_iff.mp hH,
      chermakDelgadoMeasure_def]
    ac_rfl
  refine ⟨fun hK ↦ ?_, fun ⟨hZ, hK'⟩ ↦ ?_⟩
  · -- Step 1: Forward direction (`K ∈ CD(H) → Z(H) ≤ K ∧ K' ∈ CD(G)`).
    have hprod := (chermakDelgadoMeasure_subgroup_mul_natCard_centralizer hH K).symm.trans
      (by rw [isChermakDelgado_iff.mp hK, htop_mul])
    have hinf_eq : Nat.card ↥(K ⊓ Subgroup.center H) = Nat.card ↥(Subgroup.center H) := by
      by_contra hne
      exact (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Group.chermakDelgadoMeasure_le_max _))
        (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (card_le_of_le inf_le_right) hne)
          (Group.maxChermakDelgadoMeasure_pos G))).ne hprod
    have hZ : Subgroup.center H ≤ K := inf_eq_right.mp (eq_of_le_of_card_ge inf_le_right hinf_eq.ge)
    have hsup : (K' ⊔ C).IsChermakDelgado := isChermakDelgado_iff.mpr
      (Nat.eq_of_mul_eq_mul_right Nat.card_pos (hinf_eq ▸ hprod.symm)).symm
    have hHC : H ⊓ C ≤ K' := by
      have h := map_subtype_inf_centralizer H (⊤ : Subgroup H)
      rw [(MonoidHom.range_eq_map H.subtype).symm.trans H.range_subtype, inf_top_eq] at h
      exact h.trans_le (map_mono hZ)
    have hmod : (K' ⊔ C) ⊓ H = K' := by
      rw [inf_comm, sup_comm, ← inf_sup_assoc_of_le (coe_mul_of_left_le_normalizer_right C K'
        ((centralizer_le_centralizer_map_subtype H K).trans (centralizer_le_normalizer _)))
        (map_subtype_le K), sup_eq_right.mpr hHC]
    exact ⟨hZ, by have h := hsup.inf hH; rwa [hmod] at h⟩
  · -- Step 2: Reverse direction (`Z(H) ≤ K ∧ K' ∈ CD(G) → K ∈ CD(H)`).
    have hmul : K.chermakDelgadoMeasure * Nat.card C =
        Group.maxChermakDelgadoMeasure H * Nat.card C := by
      rw [chermakDelgadoMeasure_subgroup_mul_natCard_centralizer hH K,
        isChermakDelgado_iff.mp (hK'.sup hH.centralizer), inf_eq_right.mpr hZ, htop_mul]
    exact isChermakDelgado_iff.mpr (Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul)

/-! ### 2. The Interval Order Isomorphism -/

namespace ChermakDelgado

variable {G : Type*} [Group G] [Finite G]

/-- **Lijian An's Interval Restriction Theorem**: for $H \in \mathcal{CD}(G)$, the interval
$\{K \in \mathcal{CD}(G) \mid Z(H) \le K \le H\}$ is order-isomorphic to $\mathcal{CD}(H)$. -/
@[expose]
def intervalOrderIso {H : Subgroup G} (hH : H.IsChermakDelgado) :
    {K : ChermakDelgado G //
        (Subgroup.center H).map H.subtype ≤ K.toSubgroup ∧ K.toSubgroup ≤ H} ≃o
      ChermakDelgado H where
  toFun K := ⟨K.val.toSubgroup.subgroupOf H, hH.isChermakDelgado_subgroup_iff.mpr
    ⟨Subgroup.map_le_iff_le_comap.mp K.property.1,
      (Subgroup.map_subgroupOf_eq_of_le K.property.2).symm ▸ K.val.isChermakDelgado⟩⟩
  invFun M := ⟨⟨M.toSubgroup.map H.subtype,
    (hH.isChermakDelgado_subgroup_iff.mp M.isChermakDelgado).2⟩,
    Subgroup.map_mono (hH.isChermakDelgado_subgroup_iff.mp M.isChermakDelgado).1,
    Subgroup.map_subtype_le M.toSubgroup⟩
  left_inv K := Subtype.ext (ChermakDelgado.ext (Subgroup.map_subgroupOf_eq_of_le K.property.2))
  right_inv M := ChermakDelgado.ext
    (Subgroup.comap_map_eq_self_of_injective H.subtype_injective M.toSubgroup)
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ toSubgroup_le.mp (Subgroup.subgroupOf_mono H (toSubgroup_le.mpr h))⟩
    have hmap := Subgroup.map_mono (f := H.subtype)
      (show K₁.val.toSubgroup.subgroupOf H ≤ K₂.val.toSubgroup.subgroupOf H from h)
    rwa [Subgroup.map_subgroupOf_eq_of_le K₁.property.2, Subgroup.map_subgroupOf_eq_of_le
        K₂.property.2] at hmap

/-- Definitional expansion of `ChermakDelgado.intervalOrderIso`. -/
theorem intervalOrderIso_def {H : Subgroup G} (hH : H.IsChermakDelgado) :
    intervalOrderIso hH =
      { toFun := fun K ↦ ⟨K.val.toSubgroup.subgroupOf H, hH.isChermakDelgado_subgroup_iff.mpr
          ⟨Subgroup.map_le_iff_le_comap.mp K.property.1,
            (Subgroup.map_subgroupOf_eq_of_le K.property.2).symm ▸ K.val.isChermakDelgado⟩⟩
        invFun := fun M ↦ ⟨⟨M.toSubgroup.map H.subtype,
          (hH.isChermakDelgado_subgroup_iff.mp M.isChermakDelgado).2⟩,
          Subgroup.map_mono (hH.isChermakDelgado_subgroup_iff.mp M.isChermakDelgado).1,
          Subgroup.map_subtype_le M.toSubgroup⟩
        left_inv := fun K ↦ Subtype.ext (toSubgroup_inj.mp
            (Subgroup.map_subgroupOf_eq_of_le K.property.2))
        right_inv := fun M ↦ ChermakDelgado.ext
          (Subgroup.comap_map_eq_self_of_injective H.subtype_injective M.toSubgroup)
        map_rel_iff' := fun {K₁ K₂} ↦ by
          refine ⟨fun h ↦ ?_,
            fun h ↦ toSubgroup_le.mp (Subgroup.subgroupOf_mono H (toSubgroup_le.mpr h))⟩
          have hmap := Subgroup.map_mono (f := H.subtype)
            (show K₁.val.toSubgroup.subgroupOf H ≤ K₂.val.toSubgroup.subgroupOf H from h)
          rwa [Subgroup.map_subgroupOf_eq_of_le K₁.property.2,
            Subgroup.map_subgroupOf_eq_of_le K₂.property.2] at hmap } := by
  rfl

/-- Evaluation of `ChermakDelgado.intervalOrderIso`. -/
@[simp, grind =]
theorem intervalOrderIso_apply {H : Subgroup G} (hH : H.IsChermakDelgado)
    (K : {K : ChermakDelgado G //
        (Subgroup.center H).map H.subtype ≤ K.toSubgroup ∧ K.toSubgroup ≤ H}) :
    intervalOrderIso hH K = ⟨K.val.toSubgroup.subgroupOf H, hH.isChermakDelgado_subgroup_iff.mpr
      ⟨Subgroup.map_le_iff_le_comap.mp K.property.1,
        (Subgroup.map_subgroupOf_eq_of_le K.property.2).symm ▸ K.val.isChermakDelgado⟩⟩ := by
  rfl

/-- Evaluation of `(ChermakDelgado.intervalOrderIso hH).symm`. -/
@[simp, grind =]
theorem intervalOrderIso_symm_apply {H : Subgroup G} (hH : H.IsChermakDelgado)
    (M : ChermakDelgado H) :
    (intervalOrderIso hH).symm M = ⟨⟨M.toSubgroup.map H.subtype,
      (hH.isChermakDelgado_subgroup_iff.mp M.isChermakDelgado).2⟩,
      Subgroup.map_mono (hH.isChermakDelgado_subgroup_iff.mp M.isChermakDelgado).1,
      Subgroup.map_subtype_le M.toSubgroup⟩ := by
  rfl

end ChermakDelgado

/-! ### 3. Domain-Authentic Nontrivial Separation Witnesses -/

section Witnesses

/-- In any finite abelian group $A$, `ChermakDelgado A` is a singleton (`Subsingleton`). -/
theorem ChermakDelgado.subsingleton_of_isMulCommutative
    (A : Type*) [Group A] [Finite A] [IsMulCommutative A] : Subsingleton (ChermakDelgado A) :=
  ⟨fun H K ↦ ChermakDelgado.ext
    ((Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative.mp H.isChermakDelgado).trans
      (Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative.mp K.isChermakDelgado).symm)⟩

/-- In $\mathrm{Sym}(\mathrm{Fin}\, 3)$, $A_3 \in \mathcal{CD}(S_3)$ has singleton
$\mathcal{CD}(A_3) = \{\top\}$. -/
theorem ChermakDelgado.subsingleton_alternatingGroup_fin_three :
    Subsingleton (ChermakDelgado (alternatingGroup (Fin 3))) :=
  @ChermakDelgado.subsingleton_of_isMulCommutative _ _ _
    (alternatingGroup.isMulCommutative_of_card_le_three (by simp))

/-- Every element of $\mathcal{CD}(A_3)$ equals $\top$. -/
theorem ChermakDelgado.eq_top_alternatingGroup_fin_three
    (K : ChermakDelgado (alternatingGroup (Fin 3))) : K = ⊤ :=
  @Subsingleton.elim _ subsingleton_alternatingGroup_fin_three K ⊤

/-- The restricted interval in $\mathcal{CD}(\mathrm{Sym}(\mathrm{Fin}\, 3))$ below $A_3$ is
a singleton. -/
theorem ChermakDelgado.subsingleton_interval_alternatingGroup_fin_three :
    Subsingleton {K : ChermakDelgado (Equiv.Perm (Fin 3)) //
      (Subgroup.center (alternatingGroup (Fin 3))).map (alternatingGroup (Fin 3)).subtype ≤
        K.toSubgroup ∧ K.toSubgroup ≤ alternatingGroup (Fin 3)} :=
  @Equiv.subsingleton _ _
    (ChermakDelgado.intervalOrderIso Subgroup.isChermakDelgado_alternatingGroup_fin_three).toEquiv
    ChermakDelgado.subsingleton_alternatingGroup_fin_three

private lemma natCard_center_dihedralGroup_four :
    Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2 := by
  rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide), Nat.card_zpowers,
    DihedralGroup.orderOf_r]; decide

/-- On $\mathrm{DihedralGroup}\; 4$ of order $8$, $m^*(\mathrm{DihedralGroup}\; 4) = 16$. -/
theorem Group.maxChermakDelgadoMeasure_dihedralGroup_four :
    Group.maxChermakDelgadoMeasure (DihedralGroup 4) = 16 := by
  have h8 : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
  have hb : ∀ J : Subgroup (DihedralGroup 4), J < ⊤ → Nat.card J ≤ 4 := fun J hJ ↦ by
    have hlt := (Subgroup.card_lt_of_lt hJ).trans_eq (by rw [Subgroup.card_top, h8])
    rcases (h8 ▸ Subgroup.card_subgroup_dvd_card J) with ⟨_ | _ | k, hk⟩ <;> try omega
    have hm := Nat.mul_le_mul_left (Nat.card J) (Nat.le_add_left 2 k); rw [← hk] at hm; omega
  have htop : (⊤ : Subgroup (DihedralGroup 4)).chermakDelgadoMeasure = 16 := by
    rw [Subgroup.chermakDelgadoMeasure_top, h8, natCard_center_dihedralGroup_four]
  refine le_antisymm ?_ (htop ▸ Group.chermakDelgadoMeasure_le_max ⊤)
  obtain ⟨K, hK⟩ := Group.exists_chermakDelgadoMeasure_eq_max (DihedralGroup 4)
  rw [← hK]
  rcases eq_or_lt_of_le (le_top : K ≤ ⊤) with rfl | hK_lt
  · exact htop.le
  · by_cases hC : Subgroup.centralizer (K : Set (DihedralGroup 4)) = ⊤
    · rw [Subgroup.chermakDelgadoMeasure_def, hC, Subgroup.card_top, h8]
      exact Nat.mul_le_mul_right 8 (natCard_center_dihedralGroup_four ▸
        Subgroup.card_le_of_le (Subgroup.centralizer_eq_top_iff_subset.mp hC))
    · rw [Subgroup.chermakDelgadoMeasure_def]
      exact Nat.mul_le_mul (hb K hK_lt) (hb _ (lt_of_le_of_ne le_top hC))

/-- On $\mathrm{DihedralGroup}\; 4$, $\top$ is a Chermak–Delgado subgroup. -/
theorem Subgroup.isChermakDelgado_top_dihedralGroup_four :
    (⊤ : Subgroup (DihedralGroup 4)).IsChermakDelgado := by
  rw [Subgroup.isChermakDelgado_iff, Subgroup.chermakDelgadoMeasure_top, DihedralGroup.nat_card,
    natCard_center_dihedralGroup_four, Group.maxChermakDelgadoMeasure_dihedralGroup_four]

/-- On $\mathrm{DihedralGroup}\; 4$, $\langle r_1 \rangle$ of order $4$ is Chermak–Delgado. -/
theorem Subgroup.isChermakDelgado_zpowers_r_one_dihedralGroup_four :
    (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))).IsChermakDelgado := by
  let R := Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))
  have h4 : Nat.card R = 4 := by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  refine Subgroup.isChermakDelgado_iff.mpr (le_antisymm (Group.chermakDelgadoMeasure_le_max R) ?_)
  rw [Group.maxChermakDelgadoMeasure_dihedralGroup_four, Subgroup.chermakDelgadoMeasure_def, h4]
  exact Nat.mul_le_mul_left 4
    (h4.symm.le.trans (Subgroup.card_le_of_le (Subgroup.le_centralizer R)))

/-- On $\mathrm{DihedralGroup}\; 4$ with $H = \top$, $\mathcal{CD}(H)$ is nontrivial. -/
theorem ChermakDelgado.nontrivial_top_dihedralGroup_four :
    Nontrivial (ChermakDelgado (⊤ : Subgroup (DihedralGroup 4))) := by
  have hZ : (Subgroup.center ↥(⊤ : Subgroup (DihedralGroup 4))).IsChermakDelgado := by
    rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top]
    exact Subgroup.isChermakDelgado_top_dihedralGroup_four.top_subgroup.centralizer
  refine ⟨⟨⊤, Subgroup.isChermakDelgado_top_dihedralGroup_four.top_subgroup⟩, ⟨_, hZ⟩, fun h ↦ ?_⟩
  have hc := congrArg (fun X : ChermakDelgado _ ↦ Nat.card X.toSubgroup) h; dsimp only at hc
  rw [show Nat.card ↥(⊤ : Subgroup ↥(⊤ : Subgroup (DihedralGroup 4))) = 8 by
      rw [Subgroup.card_top, Nat.card_congr Subgroup.topEquiv.toEquiv, DihedralGroup.nat_card],
    show Nat.card ↥(Subgroup.center ↥(⊤ : Subgroup (DihedralGroup 4))) = 2 by
      rw [Nat.card_congr (Subgroup.centerCongr Subgroup.topEquiv).toEquiv,
        natCard_center_dihedralGroup_four]] at hc; omega

/-- On $\mathrm{DihedralGroup}\; 4$ with $H = \top$, the restricted interval in
$\mathcal{CD}(\mathrm{DihedralGroup}\; 4)$ is nontrivial. -/
theorem ChermakDelgado.nontrivial_interval_dihedralGroup_four :
    Nontrivial {K : ChermakDelgado (DihedralGroup 4) //
      (Subgroup.center (⊤ : Subgroup (DihedralGroup 4))).map
          (⊤ : Subgroup (DihedralGroup 4)).subtype ≤ K.toSubgroup ∧ K.toSubgroup ≤ ⊤} :=
  @Equiv.nontrivial _ _
    (ChermakDelgado.intervalOrderIso Subgroup.isChermakDelgado_top_dihedralGroup_four).toEquiv
    ChermakDelgado.nontrivial_top_dihedralGroup_four

end Witnesses
