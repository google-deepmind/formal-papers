module

public import PaperLib.GroupTheory.Centralizer.Invariant
public import PaperLib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.Centralizer.PrimeQuotient
import PaperLib.GroupTheory.Centralizer.SmallCount
import Mathlib.Algebra.Field.ZMod

/-!
# Elementary Abelian $C_2^4$ and Metacyclic $D_3$ Central Quotients

Structural, commutator-order, and isoclinism theorems for $6$-centralizer groups with central
quotient $C_2^4$ and for groups whose central quotient is isomorphic to $S_3 \cong D_3$:

1. **Elementary abelian $C_2^4$ central quotient**: if $G / Z(G) \cong (\mathbb{Z} / 2\mathbb{Z})^4$
   and $G$ is $6$-centralizer, then $|G'| = 4$
   (`Group.natCard_commutator_eq_four_of_quotient_center_fin_four_zmod_two`).
2. **$S_3$ ($D_3$) isoclinism**: every group $G$ with $G / Z(G) \cong D_3$ is isoclinic to $D_3$
   (`Group.isIsoclinic_dihedralGroup_three_of_quotient_center_dihedralGroup_three`).

## Main declarations

* `Group.natCard_commutator_eq_four_of_quotient_center_fin_four_zmod_two`:
  $|G'| = 4$ when $G / Z(G) \cong (\mathbb{Z} / 2\mathbb{Z})^4$ and $|\mathrm{Cent}(G)| = 6$.
* `Group.isIsoclinic_dihedralGroup_three_of_quotient_center_dihedralGroup_three`:
  isoclinism with $D_3$ for any group with central quotient $D_3$.

## References

* Sekhar Jyoti Baishya, *On groups with same number of centralizers*, arXiv:2305.17621 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement IsMulCommutative Pointwise

namespace Group

/-! ### 1. Elementary Abelian $C_2^4$ Central Quotient with $6$ Centralizers -/

section ZModTwoFour

private lemma lift_mem_of_center_le {G : Type*} [Group G] {C : Subgroup G}
    (hZC : Subgroup.center G ≤ C) {g : G}
    (hg : (g : G ⧸ Subgroup.center G) ∈ C.map (QuotientGroup.mk' (Subgroup.center G))) :
    g ∈ C := by
  obtain ⟨c, hc, hce⟩ := Subgroup.mem_map.mp hg
  have hzc : c⁻¹ * g ∈ Subgroup.center G := QuotientGroup.eq.mp hce
  rw [show g = c * (c⁻¹ * g) from (mul_inv_cancel_left c g).symm]
  exact C.mul_mem hc (hZC hzc)

private lemma mulEquiv_graph_of_disjoint_sup_eq_top {Q : Type*} [CommGroup Q] [Finite Q]
    (W₁ W₂ W₃ : Subgroup Q) (hcard₁ : Nat.card W₁ = 4) (hcard₂ : Nat.card W₂ = 4)
    (hcard₃ : Nat.card W₃ = 4) (hQ16 : Nat.card Q = 16)
    (h12 : W₁ ⊓ W₂ = ⊥) (h31 : W₃ ⊓ W₁ = ⊥) (h32 : W₃ ⊓ W₂ = ⊥) :
    ∃ φ : W₁ ≃* W₂, ∀ w : W₃, ∃ u : W₁, (w : Q) = (u : Q) * (φ u : Q) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let μ : W₁ × W₂ →* Q :=
    { toFun := fun p ↦ (p.1 : Q) * (p.2 : Q)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [mul_mul_mul_comm] }
  have hμ_inj : Function.Injective μ :=
    (injective_iff_map_eq_one μ).mpr fun ⟨u, v⟩ h1 ↦ by
      change (u : Q) * (v : Q) = 1 at h1
      have hv : (v : Q) = (u : Q)⁻¹ := eq_inv_of_mul_eq_one_right h1
      have hmem : (v : Q) ∈ W₁ ⊓ W₂ := ⟨hv ▸ W₁.inv_mem u.property, v.property⟩
      rw [h12, Subgroup.mem_bot] at hmem
      have hu1 : (u : Q) = 1 := by simpa [hmem] using h1
      exact Prod.ext (Subtype.ext hu1) (Subtype.ext hmem)
  have hcard_prod : Fintype.card (W₁ × W₂) = Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
      hcard₁, hcard₂, hQ16]
  let eProd : W₁ × W₂ ≃* Q :=
    MulEquiv.ofBijective μ ⟨hμ_inj, (Fintype.bijective_iff_injective_and_card μ).mpr
      ⟨hμ_inj, hcard_prod⟩ |>.2⟩
  let p₁ : W₃ →* W₁ := (MonoidHom.fst W₁ W₂).comp (eProd.symm.toMonoidHom.comp W₃.subtype)
  let p₂ : W₃ →* W₂ := (MonoidHom.snd W₁ W₂).comp (eProd.symm.toMonoidHom.comp W₃.subtype)
  have hp_eq : ∀ w : W₃, (w : Q) = (p₁ w : Q) * (p₂ w : Q) := fun w ↦
    (eProd.apply_symm_apply (w : Q)).symm
  have hp₁_inj : Function.Injective p₁ :=
    (injective_iff_map_eq_one p₁).mpr fun w hw ↦ by
      have heq := hp_eq w; rw [hw, OneMemClass.coe_one, one_mul] at heq
      have hmem : (w : Q) ∈ W₃ ⊓ W₂ := ⟨w.property, heq ▸ (p₂ w).property⟩
      rw [h32, Subgroup.mem_bot] at hmem; exact Subtype.ext hmem
  have hp₂_inj : Function.Injective p₂ :=
    (injective_iff_map_eq_one p₂).mpr fun w hw ↦ by
      have heq := hp_eq w; rw [hw, OneMemClass.coe_one, mul_one] at heq
      have hmem : (w : Q) ∈ W₃ ⊓ W₁ := ⟨w.property, heq ▸ (p₁ w).property⟩
      rw [h31, Subgroup.mem_bot] at hmem; exact Subtype.ext hmem
  let e₁ : W₃ ≃* W₁ := MulEquiv.ofBijective p₁
    ((Fintype.bijective_iff_injective_and_card p₁).mpr ⟨hp₁_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard₃, hcard₁]⟩)
  let e₂ : W₃ ≃* W₂ := MulEquiv.ofBijective p₂
    ((Fintype.bijective_iff_injective_and_card p₂).mpr ⟨hp₂_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard₃, hcard₂]⟩)
  refine ⟨e₁.symm.trans e₂, fun w ↦ ⟨e₁ w, ?_⟩⟩
  change (w : Q) = (p₁ w : Q) * (e₂ (e₁.symm (e₁ w)) : Q)
  rw [e₁.symm_apply_apply]; exact hp_eq w

private lemma exists_generators_of_fixedPointFree_four {W : Type*} [CommGroup W] [Finite W]
    (hcard : Nat.card W = 4) (hexp2 : ∀ w : W, w ^ 2 = 1)
    (τ : W ≃* W) (hfpf : ∀ w : W, w ≠ 1 → τ w ≠ w) :
    ∃ u₁ u₂ : W, u₁ ≠ 1 ∧ u₂ ≠ 1 ∧ u₁ ≠ u₂ ∧
      (∀ w : W, w = 1 ∨ w = u₁ ∨ w = u₂ ∨ w = u₁ * u₂) ∧
      τ u₁ = u₂ ∧ τ u₂ = u₁ * u₂ := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have h1lt : 1 < Fintype.card W := by rw [← Nat.card_eq_fintype_card, hcard]; decide
  obtain ⟨a, ha1⟩ := Fintype.exists_ne_of_one_lt_card h1lt (1 : W)
  let b := τ a
  have hb1 : b ≠ 1 := fun h ↦ ha1 (τ.injective (h.trans (map_one τ).symm))
  have hab : a ≠ b := (hfpf a ha1).symm
  have hab_ne1 : a * b ≠ 1 := fun h ↦ hab <| by
    calc a = a * (b * b) := by rw [← sq, hexp2 b, mul_one]
      _ = (a * b) * b := (mul_assoc a b b).symm
      _ = b := by rw [h, one_mul]
  have hab_nea : a * b ≠ a := fun h ↦ hb1 (mul_left_cancel (h.trans (mul_one a).symm))
  have hab_neb : a * b ≠ b := fun h ↦ ha1 (mul_right_cancel (h.trans (one_mul b).symm))
  let S4 : Finset W := {1, a, b, a * b}
  have hS4_card : S4.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [ha1.symm, hb1.symm, hab_ne1.symm]),
      Finset.card_insert_of_notMem (by simp [hab, hab_nea.symm]),
      Finset.card_pair hab_neb.symm]
  have hS4_univ : S4 = Finset.univ := Finset.eq_univ_of_card S4
    (hS4_card.trans (Nat.card_eq_fintype_card.symm.trans hcard).symm)
  have hall : ∀ w : W, w = 1 ∨ w = a ∨ w = b ∨ w = a * b := fun w ↦ by
    simpa [S4] using (hS4_univ.symm ▸ Finset.mem_univ w : w ∈ S4)
  have hτb : τ b = a * b := by
    rcases hall (τ b) with h1 | ha_eq | hb_eq | hab_eq
    · exact absurd (τ.injective (h1.trans (map_one τ).symm)) hb1
    · exfalso
      have hfix : τ (a * b) = a * b := by rw [map_mul, show τ a = b from rfl, ha_eq, mul_comm]
      exact hfpf (a * b) hab_ne1 hfix
    · exact absurd hb_eq (hfpf b hb1)
    · exact hab_eq
  exact ⟨a, b, ha1, hb1, hab, hall, rfl, hτb⟩

/-- If `G ⧸ Subgroup.center G` is isomorphic to `Multiplicative (Fin 4 → ZMod 2)` and $G$ has $6$
element centralizers, then `Nat.card (_root_.commutator G) = 4`. -/
theorem natCard_commutator_eq_four_of_quotient_center_fin_four_zmod_two
    {G : Type*} [Group G]
    (hQ : Nonempty (G ⧸ Subgroup.center G ≃* Multiplicative (Fin 4 → ZMod 2)))
    (hcnt : HasCentralizerCount G 6) :
    Nat.card (_root_.commutator G) = 4 := by
  classical
  obtain ⟨eG⟩ := hQ
  obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hcnt.finite_centSet
  obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
  let V := Multiplicative (Fin 4 → ZMod 2)
  let eV : H ⧸ Subgroup.center H ≃* V := eIso.quotCenterEquiv.symm.trans eG
  have hcntH : HasCentralizerCount H 6 := hiso.hasCentralizerCount_iff.mp hcnt
  have hCA : IsCAGroup H := isCAGroup_of_hasCentralizerCount_le_nine hcntH (by decide)
  let _ : Fintype H := Fintype.ofFinite H
  let π := QuotientGroup.mk' (Subgroup.center H)
  let Q := H ⧸ Subgroup.center H
  have hV_card : Nat.card V = 16 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    decide
  have hQ_card : Nat.card Q = 16 := (Nat.card_congr eV.toEquiv).trans hV_card
  have hV_exp2 : ∀ v : V, v ^ 2 = 1 := fun v ↦ by
    rw [sq, ← ofAdd_toAdd v, ← ofAdd_add]
    have h0 : Multiplicative.toAdd v + Multiplicative.toAdd v = 0 := by
      ext i
      exact CharTwo.add_self_eq_zero (Multiplicative.toAdd v i)
    rw [h0, ofAdd_zero]
  have hQ_exp2 : ∀ q : Q, q ^ 2 = 1 := fun q ↦
    eV.injective (by rw [map_pow, hV_exp2, map_one])
  have hQ_comm : IsMulCommutative Q :=
    ⟨⟨fun a b ↦ eV.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  let _ : CommGroup Q := { mul_comm := fun a b ↦ mul_comm' a b }
  have hH_cl2 : _root_.commutator H ≤ Subgroup.center H := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm (π a) (π b)
  have hcomm_sq : ∀ x y : H, ⁅x, y⁆ ^ 2 = 1 := fun x y ↦ by
    rw [← Subgroup.commutatorElement_pow_left_of_commutator_le_center hH_cl2 x y 2]
    have hx2 : x ^ 2 ∈ Subgroup.center H :=
      (QuotientGroup.eq_one_iff (x ^ 2)).mp (by rw [QuotientGroup.mk_pow]; exact hQ_exp2 (π x))
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hx2 y).symm
  obtain ⟨H₁, hH₁, hq_eq, ha₁_ge2, hr₁_ge2, ha₁_le, hr₁_le, hle_a₁, hle_r₁, hsum_le_a₁⟩ :=
    exists_max_natCard_quotientCentSet hCA hcntH (by decide : 4 ≤ 6)
  rw [hQ_card] at hq_eq hsum_le_a₁
  have ha₁_4 : Nat.card ↥H₁ = 4 := by omega
  have hsum_A := sum_natCard_quotientCentSet_eq hCA hcntH (by decide : 4 ≤ 6)
  let A := (ncard_quotientCentSet_eq_sub_one hcntH).1.toFinset
  have hA_card : A.card = 5 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact (ncard_quotientCentSet_eq_sub_one hcntH).2
  have hcard_4 : ∀ W ∈ quotientCentSet H, Nat.card ↥W = 4 := fun W hW ↦ by
    have hW_le4 : Nat.card ↥W ≤ 4 := (hle_a₁ W hW).trans ha₁_4.le
    by_contra hne4
    have hW_lt4 : Nat.card ↥W ≤ 3 := by omega
    have hW_A : W ∈ A := (Set.Finite.mem_toFinset _).mpr hW
    have her := Finset.add_sum_erase A (fun x : Subgroup Q ↦ Nat.card ↥x) hW_A
    have hsum_eq : ∑ x ∈ A, Nat.card ↥x = 20 := by
      have hs := hsum_A.symm; rw [hQ_card] at hs; exact hs
    have hrest : ∑ x ∈ A.erase W, Nat.card ↥x ≤ 16 := by
      calc ∑ x ∈ A.erase W, Nat.card ↥x
          ≤ ∑ _x ∈ A.erase W, 4 := Finset.sum_le_sum fun x hx ↦
            (hle_a₁ x ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hx))).trans ha₁_4.le
        _ = 16 := by rw [Finset.sum_const, Finset.card_erase_of_mem hW_A, hA_card]; rfl
    linarith
  let _ : Fintype ↥(quotientCentSet H) := (ncard_quotientCentSet_eq_sub_one hcntH).1.fintype
  have hqcent_card : Fintype.card ↥(quotientCentSet H) = 5 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (ncard_quotientCentSet_eq_sub_one hcntH).2
  let eFin5 : Fin 5 ≃ ↥(quotientCentSet H) :=
    (Fin.castOrderIso hqcent_card.symm).toEquiv.trans (Fintype.equivFin _).symm
  let W (i : Fin 5) : Subgroup Q := (eFin5 i).val
  have hW_mem : ∀ i : Fin 5, W i ∈ quotientCentSet H := fun i ↦ (eFin5 i).property
  have hW_card4 : ∀ i : Fin 5, Nat.card ↥(W i) = 4 := fun i ↦ hcard_4 (W i) (hW_mem i)
  have hW_inf : ∀ {i j : Fin 5}, i ≠ j → W i ⊓ W j = ⊥ := fun {i j} hne ↦
    pairwise_inf_eq_bot_quotientCentSet hCA (hW_mem i) (hW_mem j) fun heq ↦
      hne (eFin5.injective (Subtype.ext heq))
  have hW_witness : ∀ i : Fin 5,
      ∃ C : Subgroup H, (∃ x : H, x ∉ Subgroup.center H ∧ Subgroup.centralizer {x} = C) ∧
        C.map π = W i := fun i ↦ by
    obtain ⟨C, ⟨x, rfl⟩, hne_top, hmap⟩ := mem_quotientCentSet_iff.mp (hW_mem i)
    exact ⟨Subgroup.centralizer {x},
      ⟨x, fun hz ↦ hne_top (Subgroup.centralizer_eq_top_iff_subset.mpr
        (Set.singleton_subset_iff.mpr hz)), rfl⟩, hmap⟩
  have hlow : 4 ≤ Nat.card (_root_.commutator H) := by
    obtain ⟨C₀, ⟨x₀, hx₀Z, rfl⟩, hmap₀⟩ := hW_witness 0
    let f₀ : H →* ↥(_root_.commutator H) :=
      { toFun := fun g ↦ ⟨⁅g, x₀⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x₀)⟩
        map_one' := Subtype.ext (commutatorElement_one_left x₀)
        map_mul' := fun a b ↦ Subtype.ext <| by
          have hval := congrArg Subtype.val <| DFunLike.congr_fun
            (map_mul (QuotientGroup.centralCommutatorHom hH_cl2) (a : Q) (b : Q)) (x₀ : Q)
          simpa [← QuotientGroup.mk_mul, QuotientGroup.coe_centralCommutatorHom_apply_mk]
            using hval }
    have hf₀_ker : f₀.ker = Subgroup.centralizer ({x₀} : Set H) := by
      ext g; rw [MonoidHom.mem_ker, Subtype.ext_iff]
      change ⁅g, x₀⁆ = 1 ↔ g ∈ Subgroup.centralizer ({x₀} : Set H)
      rw [commutatorElement_eq_one_iff_mul_comm, Subgroup.mem_centralizer_singleton_iff]
      rfl
    have hidx : (Subgroup.centralizer ({x₀} : Set H)).index = 4 := by
      have hmap_idx : (W 0).index = 4 := by
        have hm := (W 0).card_mul_index; rw [hW_card4 0, hQ_card] at hm; omega
      have hcomap_eq : (W 0).comap π = Subgroup.centralizer ({x₀} : Set H) := by
        rw [← hmap₀]
        exact Subgroup.comap_map_eq_self (by
          rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _)
      rw [← hcomap_eq, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _),
        hmap_idx]
    have hrange_card : Nat.card ↥f₀.range = 4 := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f₀).toEquiv, hf₀_ker,
        ← Subgroup.index_eq_card, hidx]
    have hle := Subgroup.card_dvd_of_le (le_top : f₀.range ≤ ⊤)
    rw [Subgroup.card_top, hrange_card] at hle
    exact Nat.le_of_dvd Nat.card_pos hle
  have hupp : Nat.card (_root_.commutator H) ≤ 4 := by
    obtain ⟨φ₃, hφ₃⟩ := mulEquiv_graph_of_disjoint_sup_eq_top (W 0) (W 1) (W 2)
      (hW_card4 0) (hW_card4 1) (hW_card4 2) hQ_card
      (hW_inf (by decide)) (hW_inf (by decide)) (hW_inf (by decide))
    obtain ⟨φ₄, hφ₄⟩ := mulEquiv_graph_of_disjoint_sup_eq_top (W 0) (W 1) (W 3)
      (hW_card4 0) (hW_card4 1) (hW_card4 3) hQ_card
      (hW_inf (by decide)) (hW_inf (by decide)) (hW_inf (by decide))
    let τ : W 0 ≃* W 0 := φ₄.trans φ₃.symm
    have hW0_exp2 : ∀ u : W 0, u ^ 2 = 1 := fun u ↦ Subtype.ext (hQ_exp2 u.val)
    let _ : Fintype Q := Fintype.ofFinite Q
    have hin_W2 : ∀ u : W 0, (u : Q) * (φ₃ u : Q) ∈ W 2 := fun u ↦ by
      let e2 : W 2 → W 0 := fun w ↦ (hφ₃ w).choose
      have he2_spec : ∀ w : W 2, (w : Q) = (e2 w : Q) * (φ₃ (e2 w) : Q) :=
        fun w ↦ (hφ₃ w).choose_spec
      have he2_inj : Function.Injective e2 := fun w₁ w₂ heq ↦ Subtype.ext <| by
        rw [he2_spec w₁, he2_spec w₂, heq]
      obtain ⟨w, rfl⟩ := ((Fintype.bijective_iff_injective_and_card e2).mpr ⟨he2_inj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          hW_card4 2, hW_card4 0]⟩).2 u
      exact (he2_spec w) ▸ w.property
    have hin_W3 : ∀ u : W 0, (u : Q) * (φ₄ u : Q) ∈ W 3 := fun u ↦ by
      let e3 : W 3 → W 0 := fun w ↦ (hφ₄ w).choose
      have he3_spec : ∀ w : W 3, (w : Q) = (e3 w : Q) * (φ₄ (e3 w) : Q) :=
        fun w ↦ (hφ₄ w).choose_spec
      have he3_inj : Function.Injective e3 := fun w₁ w₂ heq ↦ Subtype.ext <| by
        rw [he3_spec w₁, he3_spec w₂, heq]
      obtain ⟨w, rfl⟩ := ((Fintype.bijective_iff_injective_and_card e3).mpr ⟨he3_inj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          hW_card4 3, hW_card4 0]⟩).2 u
      exact (he3_spec w) ▸ w.property
    have hfpf : ∀ u : W 0, u ≠ 1 → τ u ≠ u := fun u hu hfix ↦ hu <| by
      have hφ_eq : φ₄ u = φ₃ u := by simpa [τ] using congrArg φ₃ hfix
      have hmem3 : (u : Q) * (φ₃ u : Q) ∈ W 3 := hφ_eq ▸ hin_W3 u
      have hbot : (u : Q) * (φ₃ u : Q) ∈ W 2 ⊓ W 3 := ⟨hin_W2 u, hmem3⟩
      rw [hW_inf (by decide), Subgroup.mem_bot] at hbot
      have hφ_inv : (φ₃ u : Q) = (u : Q)⁻¹ := eq_inv_of_mul_eq_one_right hbot
      have hbot01 : (φ₃ u : Q) ∈ W 0 ⊓ W 1 := ⟨hφ_inv ▸ (W 0).inv_mem u.property, (φ₃ u).property⟩
      rw [hW_inf (by decide), Subgroup.mem_bot] at hbot01
      exact φ₃.injective ((Subtype.ext hbot01).trans (map_one φ₃).symm)
    obtain ⟨u₁, u₂, _, _, _, hu_all, hτ₁, hτ₂⟩ :=
      exists_generators_of_fixedPointFree_four (hW_card4 0) hW0_exp2 τ hfpf
    let v₁ : W 1 := φ₃ u₁
    let v₂ : W 1 := φ₃ u₂
    have hφ₄_u₁ : φ₄ u₁ = v₂ := by simpa [τ, v₂] using congrArg φ₃ hτ₁
    have hφ₄_u₂ : φ₄ u₂ = v₁ * v₂ := by simpa [τ, map_mul, v₁, v₂] using congrArg φ₃ hτ₂
    let C_i (i : Fin 5) : Subgroup H := (hW_witness i).choose
    have hCi_wit : ∀ i : Fin 5,
        (∃ x : H, x ∉ Subgroup.center H ∧ Subgroup.centralizer {x} = C_i i) ∧
          (C_i i).map π = W i := fun i ↦ (hW_witness i).choose_spec
    have hmem_lift : ∀ {i : Fin 5} (w : W i), ∃ x : H, x ∈ C_i i ∧ π x = (w : Q) := fun {i} w ↦ by
      have hw : (w : Q) ∈ (C_i i).map π := by rw [(hCi_wit i).2]; exact w.property
      exact Subgroup.mem_map.mp hw
    obtain ⟨e₁, he₁C, he₁π⟩ := hmem_lift u₁
    obtain ⟨e₂, he₂C, he₂π⟩ := hmem_lift u₂
    obtain ⟨f₁, hf₁C, hf₁π⟩ := hmem_lift v₁
    obtain ⟨f₂, hf₂C, hf₂π⟩ := hmem_lift v₂
    have hC_comm : ∀ i : Fin 5, IsMulCommutative ↥(C_i i) := fun i ↦ by
      obtain ⟨x, hxZ, hxC⟩ := (hCi_wit i).1; exact hxC ▸ hCA x hxZ
    have hcomm_in : ∀ {i : Fin 5} {a b : H}, a ∈ C_i i → b ∈ C_i i → ⁅a, b⁆ = 1 :=
      fun {i a b} ha hb ↦ commutatorElement_eq_one_iff_mul_comm.mpr
        (congrArg Subtype.val (@mul_comm' _ _ (hC_comm i) ⟨a, ha⟩ ⟨b, hb⟩))
    have hZ_le : ∀ i : Fin 5, Subgroup.center H ≤ C_i i := fun i ↦ by
      obtain ⟨x, _, hxC⟩ := (hCi_wit i).1; exact hxC ▸ Subgroup.center_le_centralizer _
    have hef11_C2 : e₁ * f₁ ∈ C_i 2 := lift_mem_of_center_le (hZ_le 2) <| by
      rw [(hCi_wit 2).2]; change π (e₁ * f₁) ∈ W 2; rw [map_mul, he₁π, hf₁π]; exact hin_W2 u₁
    have hef22_C2 : e₂ * f₂ ∈ C_i 2 := lift_mem_of_center_le (hZ_le 2) <| by
      rw [(hCi_wit 2).2]; change π (e₂ * f₂) ∈ W 2; rw [map_mul, he₂π, hf₂π]; exact hin_W2 u₂
    have hef12_C3 : e₁ * f₂ ∈ C_i 3 := lift_mem_of_center_le (hZ_le 3) <| by
      rw [(hCi_wit 3).2]; change π (e₁ * f₂) ∈ W 3
      rw [map_mul, he₁π, hf₂π, ← Subtype.coe_inj.mpr hφ₄_u₁]; exact hin_W3 u₁
    have hef212_C3 : e₂ * (f₁ * f₂) ∈ C_i 3 := lift_mem_of_center_le (hZ_le 3) <| by
      rw [(hCi_wit 3).2]; change π (e₂ * (f₁ * f₂)) ∈ W 3
      rw [map_mul, map_mul, he₂π, hf₁π, hf₂π, ← Subgroup.coe_mul, ← Subtype.coe_inj.mpr hφ₄_u₂]
      exact hin_W3 u₂
    let B := QuotientGroup.centralCommutatorHom hH_cl2
    have hB_mk : ∀ x y : H, (B (π x) (π y) : H) = ⁅x, y⁆ :=
      fun x y ↦ QuotientGroup.coe_centralCommutatorHom_apply_mk hH_cl2 x y
    have hB_sq : ∀ q₁ q₂ : Q, B q₁ q₂ ^ 2 = 1 := fun q₁ q₂ ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
      exact Subtype.ext (by change ((B (π x) (π y) : H) ^ 2) = 1; rw [hB_mk]; exact hcomm_sq x y)
    have hB_inv : ∀ q₁ q₂ : Q, (B q₁ q₂)⁻¹ = B q₁ q₂ := fun q₁ q₂ ↦
      inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hB_sq q₁ q₂)
    have hB_swap : ∀ q₁ q₂ : Q, B q₂ q₁ = B q₁ q₂ := fun q₁ q₂ ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
      have h1 : B (π y) (π x) = (B (π x) (π y))⁻¹ := Subtype.ext (by
        change (B (π y) (π x) : H) = (B (π x) (π y) : H)⁻¹
        rw [hB_mk, hB_mk, commutatorElement_def, commutatorElement_def]; group)
      exact h1.trans (hB_inv _ _)
    let c₁ : ↥(Subgroup.center H) := B (π e₁) (π f₁)
    let c₂ : ↥(Subgroup.center H) := B (π e₁) (π f₂)
    have hB_ee : ∀ x y : H, x ∈ C_i 0 → y ∈ C_i 0 → B (π x) (π y) = 1 := fun x y hx hy ↦
      Subtype.ext (by change (B (π x) (π y) : H) = 1; rw [hB_mk]; exact hcomm_in hx hy)
    have hB_ff : ∀ x y : H, x ∈ C_i 1 → y ∈ C_i 1 → B (π x) (π y) = 1 := fun x y hx hy ↦
      Subtype.ext (by change (B (π x) (π y) : H) = 1; rw [hB_mk]; exact hcomm_in hx hy)
    have hrel₁ : B (π e₂) (π f₁) = c₂ := by
      have h1 : B (π (e₁ * f₁)) (π (e₂ * f₂)) = 1 := Subtype.ext (by
        change (B (π (e₁ * f₁)) (π (e₂ * f₂)) : H) = 1
        rw [hB_mk]; exact hcomm_in hef11_C2 hef22_C2)
      rw [map_mul π, map_mul π, map_mul B, MonoidHom.mul_apply, map_mul (B (π e₁)),
        map_mul (B (π f₁)), hB_ee e₁ e₂ he₁C he₂C, hB_ff f₁ f₂ hf₁C hf₂C, one_mul, mul_one,
        hB_swap (π e₂) (π f₁)] at h1
      calc B (π e₂) (π f₁) = c₂ * (c₂ * B (π e₂) (π f₁)) := by
            rw [← mul_assoc, ← sq, hB_sq, one_mul]
        _ = c₂ := by rw [h1, mul_one]
    have hrel₂ : B (π e₂) (π f₂) = c₁ * c₂ := by
      have h1 : B (π (e₁ * f₂)) (π (e₂ * (f₁ * f₂))) = 1 := Subtype.ext (by
        change (B (π (e₁ * f₂)) (π (e₂ * (f₁ * f₂))) : H) = 1
        rw [hB_mk]; exact hcomm_in hef12_C3 hef212_C3)
      rw [map_mul π, map_mul π, map_mul π f₁ f₂, map_mul B, MonoidHom.mul_apply,
        map_mul (B (π e₁)), map_mul (B (π e₁)), map_mul (B (π f₂)), map_mul (B (π f₂)),
        hB_ee e₁ e₂ he₁C he₂C, hB_ff f₂ f₁ hf₂C hf₁C, hB_ff f₂ f₂ hf₂C hf₂C,
        one_mul, mul_one, mul_one, hB_swap (π e₂) (π f₂)] at h1
      change (c₁ * c₂) * B (π e₂) (π f₂) = 1 at h1
      have h12_sq : (c₁ * c₂) * (c₁ * c₂) = 1 := by
        rw [mul_mul_mul_comm c₁ c₂ c₁ c₂, ← sq, ← sq, hB_sq, hB_sq, one_mul]
      calc B (π e₂) (π f₂) = (c₁ * c₂) * ((c₁ * c₂) * B (π e₂) (π f₂)) := by
            rw [← mul_assoc, h12_sq, one_mul]
        _ = c₁ * c₂ := by rw [h1, mul_one]
    let S_sub : Subgroup H :=
      { carrier := {1, (c₁ : H), (c₂ : H), (c₁ : H) * (c₂ : H)}
        one_mem' := by simp
        inv_mem' := by
          have hc₁_inv : (c₁ : H)⁻¹ = (c₁ : H) := congrArg Subtype.val (hB_inv _ _)
          have hc₂_inv : (c₂ : H)⁻¹ = (c₂ : H) := congrArg Subtype.val (hB_inv _ _)
          have hc12_comm : (c₂ : H) * (c₁ : H) = (c₁ : H) * (c₂ : H) :=
            congrArg Subtype.val (mul_comm c₂ c₁)
          rintro x (rfl | rfl | rfl | rfl)
          · simp
          · rw [hc₁_inv]; simp
          · rw [hc₂_inv]; simp
          · rw [mul_inv_rev, hc₂_inv, hc₁_inv, hc12_comm]; simp
        mul_mem' := by
          have hc₁_sq : (c₁ : H) * (c₁ : H) = 1 := by
            simpa [sq] using congrArg Subtype.val (hB_sq (π e₁) (π f₁))
          have hc₂_sq : (c₂ : H) * (c₂ : H) = 1 := by
            simpa [sq] using congrArg Subtype.val (hB_sq (π e₁) (π f₂))
          have hc12_comm : (c₂ : H) * (c₁ : H) = (c₁ : H) * (c₂ : H) :=
            congrArg Subtype.val (mul_comm c₂ c₁)
          rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
          · simp
          · simp
          · simp
          · simp
          · simp
          · rw [hc₁_sq]; simp
          · simp
          · rw [← mul_assoc, hc₁_sq, one_mul]; simp
          · simp
          · rw [hc12_comm]; simp
          · rw [hc₂_sq]; simp
          · rw [← mul_assoc, hc12_comm, mul_assoc, hc₂_sq, mul_one]; simp
          · simp
          · rw [mul_assoc, hc12_comm, ← mul_assoc, hc₁_sq, one_mul]; simp
          · rw [mul_assoc, hc₂_sq, mul_one]; simp
          · rw [mul_assoc (c₁ : H) (c₂ : H), ← mul_assoc (c₂ : H), hc12_comm,
              mul_assoc (c₁ : H), hc₂_sq, mul_one, hc₁_sq]; simp }
    have hv_all : ∀ v : W 1, v = 1 ∨ v = v₁ ∨ v = v₂ ∨ v = v₁ * v₂ := fun v ↦ by
      rcases hu_all (φ₃.symm v) with h1 | hu1 | hu2 | hu12
      · exact Or.inl (φ₃.symm.injective (h1.trans (map_one _).symm))
      · exact Or.inr (Or.inl (by simpa [v₁] using congrArg φ₃ hu1))
      · exact Or.inr (Or.inr (Or.inl (by simpa [v₂] using congrArg φ₃ hu2)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [map_mul, v₁, v₂] using congrArg φ₃ hu12)))
    have hQ_decomp : ∀ q : Q, ∃ u : W 0, ∃ v : W 1, q = (u : Q) * (v : Q) := fun q ↦ by
      let μ : W 0 × W 1 → Q := fun p ↦ (p.1 : Q) * (p.2 : Q)
      have hμ_inj : Function.Injective μ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦ by
        change (a₁ : Q) * b₁ = (a₂ : Q) * b₂ at heq
        have ha_eq : (a₂ : Q)⁻¹ * a₁ = b₂ * (b₁ : Q)⁻¹ := by
          calc (a₂ : Q)⁻¹ * a₁ = (a₂ : Q)⁻¹ * (a₁ * b₁) * (b₁ : Q)⁻¹ := by group
            _ = (a₂ : Q)⁻¹ * (a₂ * b₂) * (b₁ : Q)⁻¹ := by rw [heq]
            _ = b₂ * (b₁ : Q)⁻¹ := by group
        have hm : (a₂ : Q)⁻¹ * a₁ ∈ W 0 ⊓ W 1 :=
          ⟨(W 0).mul_mem ((W 0).inv_mem a₂.property) a₁.property,
            ha_eq ▸ (W 1).mul_mem b₂.property ((W 1).inv_mem b₁.property)⟩
        rw [hW_inf (by decide), Subgroup.mem_bot] at hm
        have ha12 : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp hm).symm
        subst ha12; exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
      obtain ⟨⟨u, v⟩, rfl⟩ := ((Fintype.bijective_iff_injective_and_card μ).mpr ⟨hμ_inj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
          hW_card4 0, hW_card4 1, hQ_card]⟩).2 q
      exact ⟨u, v, rfl⟩
    have hB_in_S : ∀ q₁ q₂ : Q, (B q₁ q₂ : H) ∈ S_sub := by
      have hgen : ∀ u : W 0, ∀ v : W 1, (B (u : Q) (v : Q) : H) ∈ S_sub := fun u v ↦ by
        have hc₁_mem : (c₁ : H) ∈ S_sub := by simp [S_sub]
        have hc₂_mem : (c₂ : H) ∈ S_sub := by simp [S_sub]
        have hc12_mem : ((c₁ * c₂ : ↥(Subgroup.center H)) : H) ∈ S_sub := by simp [S_sub]
        have hu_cases : (u : Q) = 1 ∨ (u : Q) = π e₁ ∨ (u : Q) = π e₂ ∨ (u : Q) = π e₁ * π e₂ := by
          rcases hu_all u with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl he₁π.symm)
          · exact Or.inr (Or.inr (Or.inl he₂π.symm))
          · exact Or.inr (Or.inr (Or.inr (by rw [Subgroup.coe_mul, he₁π, he₂π])))
        have hv_cases : (v : Q) = 1 ∨ (v : Q) = π f₁ ∨ (v : Q) = π f₂ ∨ (v : Q) = π f₁ * π f₂ := by
          rcases hv_all v with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hf₁π.symm)
          · exact Or.inr (Or.inr (Or.inl hf₂π.symm))
          · exact Or.inr (Or.inr (Or.inr (by rw [Subgroup.coe_mul, hf₁π, hf₂π])))
        rcases hu_cases with hu0 | hu0 | hu0 | hu0 <;>
          rcases hv_cases with hv0 | hv0 | hv0 | hv0 <;>
          rw [hu0, hv0]
        · rw [map_one B]; exact one_mem S_sub
        · rw [map_one B]; exact one_mem S_sub
        · rw [map_one B]; exact one_mem S_sub
        · rw [map_one B]; exact one_mem S_sub
        · rw [map_one]; exact one_mem S_sub
        · exact hc₁_mem
        · exact hc₂_mem
        · rw [map_mul]; exact S_sub.mul_mem hc₁_mem hc₂_mem
        · rw [map_one]; exact one_mem S_sub
        · rw [hrel₁]; exact hc₂_mem
        · rw [hrel₂]; exact hc12_mem
        · rw [map_mul, hrel₁, hrel₂]; exact S_sub.mul_mem hc₂_mem hc12_mem
        · rw [map_one]; exact one_mem S_sub
        · rw [map_mul B, MonoidHom.mul_apply, hrel₁]; exact S_sub.mul_mem hc₁_mem hc₂_mem
        · rw [map_mul B, MonoidHom.mul_apply, hrel₂]; exact S_sub.mul_mem hc₂_mem hc12_mem
        · rw [map_mul B, MonoidHom.mul_apply, map_mul, map_mul, hrel₁, hrel₂]
          exact S_sub.mul_mem (S_sub.mul_mem hc₁_mem hc₂_mem) (S_sub.mul_mem hc₂_mem hc12_mem)
      intro q₁ q₂
      obtain ⟨a₁, b₁, rfl⟩ := hQ_decomp q₁
      obtain ⟨a₂, b₂, rfl⟩ := hQ_decomp q₂
      rw [map_mul B, MonoidHom.mul_apply, map_mul, map_mul]
      obtain ⟨x₁, hx₁, hx₁π⟩ := hmem_lift a₁
      obtain ⟨x₂, hx₂, hx₂π⟩ := hmem_lift a₂
      obtain ⟨y₁, hy₁, hy₁π⟩ := hmem_lift b₁
      obtain ⟨y₂, hy₂, hy₂π⟩ := hmem_lift b₂
      have haa : B (a₁ : Q) (a₂ : Q) = 1 := by rw [← hx₁π, ← hx₂π]; exact hB_ee x₁ x₂ hx₁ hx₂
      have hbb : B (b₁ : Q) (b₂ : Q) = 1 := by rw [← hy₁π, ← hy₂π]; exact hB_ff y₁ y₂ hy₁ hy₂
      have hba : (B (b₁ : Q) (a₂ : Q) : H) ∈ S_sub := by rw [hB_swap]; exact hgen a₂ b₁
      rw [haa, hbb, one_mul, mul_one]
      exact S_sub.mul_mem (hgen a₁ b₂) hba
    have hcomm_le : _root_.commutator H ≤ S_sub := by
      rw [_root_.commutator_def, Subgroup.commutator_le]
      intro x _ y _
      rw [← hB_mk x y]
      exact hB_in_S (π x) (π y)
    have hS_le4 : Nat.card ↥S_sub ≤ 4 := by
      let f4 : Fin 4 → ↥S_sub
        | 0 => ⟨1, by simp [S_sub]⟩
        | 1 => ⟨c₁, by simp [S_sub]⟩
        | 2 => ⟨c₂, by simp [S_sub]⟩
        | 3 => ⟨(c₁ : H) * (c₂ : H), by simp [S_sub]⟩
      have hf4_surj : Function.Surjective f4 := by
        rintro ⟨s, hs⟩
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      exact (Nat.card_le_card_of_surjective f4 hf4_surj).trans (le_of_eq (Nat.card_fin 4))
    exact (Subgroup.card_le_of_le hcomm_le).trans hS_le4
  have hcommH_eq : Nat.card (_root_.commutator H) = 4 := le_antisymm hupp hlow
  exact (Nat.card_congr eIso.commutatorEquiv.toEquiv).trans hcommH_eq

end ZModTwoFour

/-! ### 2. Central Quotient $S_3$ -/

section DihedralThree

/-- Every group $G$ whose central quotient `G ⧸ Subgroup.center G` is isomorphic to
`DihedralGroup 3` ($S_3$) is isoclinic to `DihedralGroup 3`. -/
theorem isIsoclinic_dihedralGroup_three_of_quotient_center_dihedralGroup_three
    {G : Type*} [Group G]
    (hQ : Nonempty (G ⧸ Subgroup.center G ≃* DihedralGroup 3)) :
    IsIsoclinic G (DihedralGroup 3) := by
  obtain ⟨eQ⟩ := hQ
  have hD3_card : Nat.card (DihedralGroup 3) = 2 * 3 := DihedralGroup.nat_card
  have hcard : Nat.card (G ⧸ Subgroup.center G) = 2 * 3 :=
    (Nat.card_congr eQ.toEquiv).trans hD3_card
  obtain ⟨_, _, _, hcommG_card⟩ :=
    isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime
      Nat.prime_two Nat.prime_three (by decide) hcard
  have hcommD3_card : Nat.card (_root_.commutator (DihedralGroup 3)) = 3 :=
    DihedralGroup.natCard_commutator_of_odd (by decide : Odd 3)
  let π : G →* DihedralGroup 3 := eQ.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center G))
  have hπ_surj : Function.Surjective π :=
    eQ.surjective.comp (QuotientGroup.mk'_surjective (Subgroup.center G))
  have hmap_comm : (_root_.commutator G).map π = _root_.commutator (DihedralGroup 3) := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective π hπ_surj]
  let ψ : _root_.commutator G →* _root_.commutator (DihedralGroup 3) :=
    (π.comp (_root_.commutator G).subtype).codRestrict _ fun c ↦
      hmap_comm ▸ Subgroup.mem_map_of_mem π c.property
  have hψ_surj : Function.Surjective ψ := fun ⟨d, hd⟩ ↦ by
    rw [← hmap_comm, Subgroup.mem_map] at hd
    obtain ⟨c, hc, rfl⟩ := hd
    exact ⟨⟨c, hc⟩, Subtype.ext rfl⟩
  have hfin_commG : Finite ↥(_root_.commutator G) :=
    Nat.finite_of_card_ne_zero (by rw [hcommG_card]; decide)
  have hfin_commD3 : Finite ↥(_root_.commutator (DihedralGroup 3)) :=
    Nat.finite_of_card_ne_zero (by rw [hcommD3_card]; decide)
  let _ := Fintype.ofFinite ↥(_root_.commutator G)
  let _ := Fintype.ofFinite ↥(_root_.commutator (DihedralGroup 3))
  have hψ_inj : Function.Injective ψ :=
    ((Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hψ_surj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hcommG_card, hcommD3_card]⟩).1
  have hdisj : Subgroup.center G ⊓ _root_.commutator G = ⊥ :=
    le_bot_iff.mp fun g ⟨hgZ, hgC⟩ ↦ by
      have h1 : ψ ⟨g, hgC⟩ = 1 := Subtype.ext <| by
        change eQ (QuotientGroup.mk' (Subgroup.center G) g) = 1
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hgZ, map_one]
      exact congrArg Subtype.val (hψ_inj (h1.trans (map_one ψ).symm))
  exact (isIsoclinic_quotient_of_disjoint_commutator hdisj).trans (IsIsoclinic.of_mulEquiv eQ)

end DihedralThree

end Group

end
