module

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Basic
public import Mathlib.Order.ModularLattice

import TauCeti.Algebra.Group.Subgroup.ModularLaw

/-!
# The Chermak–Delgado Self-Dual Modular Lattice and Characteristic Extremes

Supermodularity, setwise permutability, modular lattice structure, centralizer duality, and
characteristic extremal subgroups for the Chermak–Delgado lattice `ChermakDelgado G` of a finite
group $G$:

- **Supermodularity, permutability, and modular lattice structure**: from
  $\lvert H K \rvert \cdot \lvert H \cap K \rvert = \lvert H \rvert \cdot \lvert K \rvert$ and
  centralizer duality on joins and meets, one obtains
  $m_G(H) \cdot m_G(K) \le m_G(H \sqcup K) \cdot m_G(H \cap K)$, closing $\mathcal{CD}(G)$ under
  $\sqcup$ and $\sqcap$, forcing $H K = H \sqcup K = K H$ on $\mathcal{CD}(G)$, and equipping
  `ChermakDelgado G` with `Lattice`, `BoundedOrder`, and `IsModularLattice`.
- **Centralizer duality and characteristic extremes**: centralizer defines an involutive order
  anti-isomorphism `ChermakDelgado.centralizerOrderIso` on `ChermakDelgado G`; the top and bottom
  elements $M(G) = \mathrm{chermakDelgadoMax}(G)$ and $L(G) = \mathrm{chermakDelgadoMin}(G)$ are
  characteristic (hence normal), satisfy $L(G) = C_G(M(G))$ and $M(G) = C_G(L(G))$, and $L(G)$ is
  abelian with $Z(G) \le L(G)$.

## Main declarations

- `Subgroup.ncard_mul_mul_card_inf`, `Subgroup.card_mul_card_le_card_sup_mul_card_inf`,
  `Subgroup.card_mul_card_eq_card_sup_mul_card_inf_iff`, `Subgroup.chermakDelgadoMeasure_mul_le`,
  `Subgroup.IsChermakDelgado.sup`, `Subgroup.IsChermakDelgado.inf`,
  `Subgroup.IsChermakDelgado.coe_mul_eq_sup`, `Subgroup.IsChermakDelgado.mul_comm`,
  `ChermakDelgado.instLattice`, `ChermakDelgado.instBoundedOrder`,
  `ChermakDelgado.instIsModularLattice`.
- `Subgroup.IsChermakDelgado.centralizer`, `Subgroup.IsChermakDelgado.centralizer_centralizer`,
  `ChermakDelgado.centralizerOrderIso`, `Group.chermakDelgadoMax`, `Group.chermakDelgadoMin`,
  `Group.chermakDelgadoMin_eq_centralizer_max`, `Group.chermakDelgadoMax_eq_centralizer_min`,
  `Group.instIsMulCommutativeChermakDelgadoMin`, `Group.center_le_chermakDelgadoMin`.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Pointwise-Product Cardinality, Supermodularity, Permutability, and Modular Lattice -/

private lemma mul_comm_set_of_coe_mul_eq_sup {G : Type*} [Group G] {A B : Subgroup G}
    (hsup : (A : Set G) * (B : Set G) = ((A ⊔ B : Subgroup G) : Set G)) :
    (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G) := by
  calc (A : Set G) * (B : Set G)
      = ((A ⊔ B : Subgroup G) : Set G)⁻¹ := by rw [hsup, inv_coe_set]
    _ = (B : Set G) * (A : Set G) := by rw [← hsup, mul_inv_rev, inv_coe_set, inv_coe_set]

namespace Subgroup

section SupermodularityAndLattice

variable {G : Type*} [Group G]

/-- In any group $G$, $C_G(H \sqcup K) = C_G(H) \sqcap C_G(K)$. -/
theorem centralizer_sup (H K : Subgroup G) :
    centralizer ((H ⊔ K : Subgroup G) : Set G) =
      centralizer (H : Set G) ⊓ centralizer (K : Set G) := by
  have hunion : H ⊔ K = closure ((H : Set G) ∪ (K : Set G)) := by
    rw [closure_union, closure_eq, closure_eq]
  rw [hunion, centralizer_closure]
  exact SetLike.coe_injective Set.centralizer_union

/-- Dual inclusion for centralizers of intersections: $C_G(H) \sqcup C_G(K) \le C_G(H \sqcap K)$. -/
theorem sup_centralizer_le_centralizer_inf (H K : Subgroup G) :
    centralizer (H : Set G) ⊔ centralizer (K : Set G) ≤
      centralizer ((H ⊓ K : Subgroup G) : Set G) :=
  sup_le (centralizer_le Set.inter_subset_left) (centralizer_le Set.inter_subset_right)

/-- **Pointwise-product cardinality formula**: for any subgroups $H, K$ of an arbitrary group $G$,
$\lvert H K \rvert \cdot \lvert H \cap K \rvert = \lvert H \rvert \cdot \lvert K \rvert$. -/
theorem ncard_mul_mul_card_inf (H K : Subgroup G) :
    ((H : Set G) * (K : Set G)).ncard * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  let S : Set G := (H : Set G) * (K : Set G)
  let φ : H × K → S := fun p ↦ ⟨(p.1 : G) * (p.2 : G), Set.mul_mem_mul p.1.property p.2.property⟩
  have hsurj : Function.Surjective φ := fun ⟨_, hx⟩ ↦
    let ⟨h, hh, k, hk, hhk⟩ := Set.mem_mul.mp hx; ⟨(⟨h, hh⟩, ⟨k, hk⟩), Subtype.ext hhk⟩
  let hfiber : ∀ z : S, {p : H × K // φ p = z} ≃ ↥(H ⊓ K) := fun z ↦ by
    let p₀ := Classical.choose (hsurj z)
    have hp₀ : φ p₀ = z := Classical.choose_spec (hsurj z)
    exact
      { toFun := fun q ↦ ⟨(p₀.1 : G)⁻¹ * (q.val.1 : G),
        ⟨H.mul_mem (H.inv_mem p₀.1.property) q.val.1.property, by
          have heq := congrArg Subtype.val (q.property.trans hp₀.symm)
          change (q.val.1 : G) * (q.val.2 : G) = (p₀.1 : G) * (p₀.2 : G) at heq
          have hk : (p₀.1 : G)⁻¹ * (q.val.1 : G) = (p₀.2 : G) * (q.val.2 : G)⁻¹ := by
            rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, heq]
          exact hk ▸ K.mul_mem p₀.2.property (K.inv_mem q.val.2.property)⟩⟩
        invFun := fun u ↦
          ⟨(⟨(p₀.1 : G) * (u : G), H.mul_mem p₀.1.property u.property.1⟩,
            ⟨(u : G)⁻¹ * (p₀.2 : G), K.mul_mem (K.inv_mem u.property.2) p₀.2.property⟩),
            Subtype.ext (Eq.trans (by
              change ((p₀.1 : G) * (u : G)) * ((u : G)⁻¹ * (p₀.2 : G)) = (p₀.1 : G) * (p₀.2 : G)
              rw [mul_assoc, mul_inv_cancel_left]) (congrArg Subtype.val hp₀))⟩
        left_inv := fun ⟨⟨h, k⟩, hq⟩ ↦ by
          have heq := congrArg Subtype.val (hq.trans hp₀.symm)
          change (h : G) * (k : G) = (p₀.1 : G) * (p₀.2 : G) at heq
          ext
          · exact mul_inv_cancel_left (p₀.1 : G) (h : G)
          · change ((p₀.1 : G)⁻¹ * (h : G))⁻¹ * (p₀.2 : G) = (k : G)
            rw [mul_inv_rev, inv_inv, mul_assoc]; exact inv_mul_eq_of_eq_mul heq.symm
        right_inv := fun u ↦ Subtype.ext (inv_mul_cancel_left (p₀.1 : G) (u : G)) }
  have hbij : H × K ≃ S × ↥(H ⊓ K) :=
    (Equiv.sigmaFiberEquiv φ).symm.trans
      ((Equiv.sigmaCongrRight hfiber).trans (Equiv.sigmaEquivProd S ↥(H ⊓ K)))
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using (Nat.card_congr hbij).symm

variable [Finite G]

/-- For any subgroups $H, K$ of a finite group $G$,
$\lvert H \rvert \cdot \lvert K \rvert \le
\lvert H \sqcup K \rvert \cdot \lvert H \cap K \rvert$. -/
theorem card_mul_card_le_card_sup_mul_card_inf (H K : Subgroup G) :
    Nat.card H * Nat.card K ≤ Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) := by
  have hcard_sup : Nat.card ↥(H ⊔ K) = ((H ⊔ K : Subgroup G) : Set G).ncard :=
    (Nat.card_coe_set_eq ((H ⊔ K : Subgroup G) : Set G)).symm
  rw [← ncard_mul_mul_card_inf H K, hcard_sup]
  exact Nat.mul_le_mul_right _ (Set.ncard_le_ncard
    (mul_subset (le_sup_left : H ≤ H ⊔ K) (le_sup_right : K ≤ H ⊔ K)) (Set.toFinite _))

/-- Equality $\lvert H \rvert \cdot \lvert K \rvert =
\lvert H \sqcup K \rvert \cdot \lvert H \cap K \rvert$ holds iff $H K = H \sqcup K$. -/
theorem card_mul_card_eq_card_sup_mul_card_inf_iff (H K : Subgroup G) :
    Nat.card H * Nat.card K = Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) ↔
      (H : Set G) * (K : Set G) = ((H ⊔ K : Subgroup G) : Set G) := by
  have hsub := mul_subset (le_sup_left : H ≤ H ⊔ K) (le_sup_right : K ≤ H ⊔ K)
  have hcard_sup : Nat.card ↥(H ⊔ K) = ((H ⊔ K : Subgroup G) : Set G).ncard :=
    (Nat.card_coe_set_eq ((H ⊔ K : Subgroup G) : Set G)).symm
  rw [← ncard_mul_mul_card_inf H K, hcard_sup]
  exact ⟨fun heq ↦ Set.eq_of_subset_of_ncard_le hsub
    (Nat.eq_of_mul_eq_mul_right Nat.card_pos heq).ge (Set.toFinite _), fun hset ↦ by rw [hset]⟩

/-- **Join–Meet Supermodular Inequality (Chermak–Delgado, 1989)**: for any subgroups $H, K$ of a
finite group $G$,
$m_G(H) \cdot m_G(K) \le m_G(H \sqcup K) \cdot m_G(H \cap K)$. -/
theorem chermakDelgadoMeasure_mul_le (H K : Subgroup G) :
    H.chermakDelgadoMeasure * K.chermakDelgadoMeasure ≤
      (H ⊔ K).chermakDelgadoMeasure * (H ⊓ K).chermakDelgadoMeasure := by
  let CH := centralizer (H : Set G)
  let CK := centralizer (K : Set G)
  have h3 : Nat.card ↥(CH ⊔ CK) ≤ Nat.card ↥(centralizer ((H ⊓ K : Subgroup G) : Set G)) :=
    Nat.card_le_card_of_injective (inclusion (sup_centralizer_le_centralizer_inf H K))
      (inclusion_injective _)
  calc H.chermakDelgadoMeasure * K.chermakDelgadoMeasure
      = (Nat.card H * Nat.card K) * (Nat.card CH * Nat.card CK) := by
          rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def]; ac_rfl
    _ ≤ (Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)) * (Nat.card ↥(CH ⊔ CK) * Nat.card ↥(CH ⊓ CK)) :=
          Nat.mul_le_mul (card_mul_card_le_card_sup_mul_card_inf H K)
            (card_mul_card_le_card_sup_mul_card_inf CH CK)
    _ ≤ (Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)) *
          (Nat.card ↥(centralizer ((H ⊓ K : Subgroup G) : Set G)) *
            Nat.card ↥(centralizer ((H ⊔ K : Subgroup G) : Set G))) := by
          rw [centralizer_sup H K]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
    _ = (H ⊔ K).chermakDelgadoMeasure * (H ⊓ K).chermakDelgadoMeasure := by
          rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def]; ac_rfl

private lemma chermakDelgado_sup_inf_eq {H K : Subgroup G}
    (hH : H.IsChermakDelgado) (hK : K.IsChermakDelgado) :
    (H ⊔ K).IsChermakDelgado ∧ (H ⊓ K).IsChermakDelgado ∧
      Nat.card H * Nat.card K = Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) := by
  have hm_pos := Group.maxChermakDelgadoMeasure_pos G
  have hsup_le := Group.chermakDelgadoMeasure_le_max (H ⊔ K)
  have hinf_le := Group.chermakDelgadoMeasure_le_max (H ⊓ K)
  have hsuper : Group.maxChermakDelgadoMeasure G * Group.maxChermakDelgadoMeasure G ≤
      (H ⊔ K).chermakDelgadoMeasure * (H ⊓ K).chermakDelgadoMeasure :=
    (congrArg₂ (· * ·) (isChermakDelgado_iff.mp hH).symm (isChermakDelgado_iff.mp hK).symm).trans_le
      (chermakDelgadoMeasure_mul_le H K)
  have hsup_eq : (H ⊔ K).chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G := by
    by_contra hne
    exact (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hinf_le)
      (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hsup_le hne) hm_pos))) hsuper
  have hinf_eq : (H ⊓ K).chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G := by
    by_contra hne
    have hmul_lt : (H ⊔ K).chermakDelgadoMeasure * (H ⊓ K).chermakDelgadoMeasure <
        Group.maxChermakDelgadoMeasure G * Group.maxChermakDelgadoMeasure G := by
      rw [hsup_eq]; exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hinf_le hne) hm_pos
    exact (not_le_of_gt hmul_lt) hsuper
  refine ⟨hsup_eq, hinf_eq, ?_⟩
  let CH := centralizer (H : Set G)
  let CK := centralizer (K : Set G)
  have hC_le : Nat.card CH * Nat.card CK ≤
      Nat.card ↥(centralizer ((H ⊓ K : Subgroup G) : Set G)) *
        Nat.card ↥(centralizer ((H ⊔ K : Subgroup G) : Set G)) := by
    rw [centralizer_sup H K]
    exact (card_mul_card_le_card_sup_mul_card_inf CH CK).trans (Nat.mul_le_mul_right _
      (Nat.card_le_card_of_injective (inclusion (sup_centralizer_le_centralizer_inf H K))
        (inclusion_injective _)))
  have hprod_eq : (Nat.card H * Nat.card K) * (Nat.card CH * Nat.card CK) =
      (Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)) *
        (Nat.card ↥(centralizer ((H ⊓ K : Subgroup G) : Set G)) *
          Nat.card ↥(centralizer ((H ⊔ K : Subgroup G) : Set G))) := by
    calc (Nat.card H * Nat.card K) * (Nat.card CH * Nat.card CK)
        = H.chermakDelgadoMeasure * K.chermakDelgadoMeasure := by
            rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def]; ac_rfl
      _ = (H ⊔ K).chermakDelgadoMeasure * (H ⊓ K).chermakDelgadoMeasure := by
            rw [isChermakDelgado_iff.mp hH, isChermakDelgado_iff.mp hK, hsup_eq, hinf_eq]
      _ = (Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)) *
            (Nat.card ↥(centralizer ((H ⊓ K : Subgroup G) : Set G)) *
              Nat.card ↥(centralizer ((H ⊔ K : Subgroup G) : Set G))) := by
            rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def]; ac_rfl
  by_contra hcard_ne
  exact (lt_of_le_of_lt (Nat.mul_le_mul_left _ hC_le)
    (Nat.mul_lt_mul_of_pos_right
      (lt_of_le_of_ne (card_mul_card_le_card_sup_mul_card_inf H K) hcard_ne)
      (Nat.mul_pos Nat.card_pos Nat.card_pos))).ne hprod_eq

/-- Binary joins of Chermak–Delgado subgroups are Chermak–Delgado subgroups. -/
theorem IsChermakDelgado.sup {H K : Subgroup G}
    (hH : H.IsChermakDelgado) (hK : K.IsChermakDelgado) : (H ⊔ K).IsChermakDelgado :=
  (chermakDelgado_sup_inf_eq hH hK).1

/-- Binary meets of Chermak–Delgado subgroups are Chermak–Delgado subgroups. -/
theorem IsChermakDelgado.inf {H K : Subgroup G}
    (hH : H.IsChermakDelgado) (hK : K.IsChermakDelgado) : (H ⊓ K).IsChermakDelgado :=
  (chermakDelgado_sup_inf_eq hH hK).2.1

/-- Any two Chermak–Delgado subgroups $H, K \le G$ satisfy $H K = H \sqcup K$. -/
theorem IsChermakDelgado.coe_mul_eq_sup {H K : Subgroup G}
    (hH : H.IsChermakDelgado) (hK : K.IsChermakDelgado) :
    (H : Set G) * (K : Set G) = ((H ⊔ K : Subgroup G) : Set G) :=
  (card_mul_card_eq_card_sup_mul_card_inf_iff H K).mp (chermakDelgado_sup_inf_eq hH hK).2.2

/-- Any two Chermak–Delgado subgroups $H, K \le G$ permute setwise: $H K = K H$. -/
theorem IsChermakDelgado.mul_comm {H K : Subgroup G}
    (hH : H.IsChermakDelgado) (hK : K.IsChermakDelgado) :
    (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) :=
  mul_comm_set_of_coe_mul_eq_sup (hH.coe_mul_eq_sup hK)

/-- The supremum `sSup {H : Subgroup G | H.IsChermakDelgado}` in `Subgroup G` is a
Chermak–Delgado subgroup. -/
theorem isChermakDelgado_sSup_all :
    (sSup {H : Subgroup G | H.IsChermakDelgado}).IsChermakDelgado := by
  classical
  let instSub : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter IsChermakDelgado
  obtain ⟨H₀, hH₀⟩ := Group.exists_chermakDelgadoMeasure_eq_max G
  have hS_ne : S.Nonempty := ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ H₀, hH₀⟩⟩
  have heq : sSup {H : Subgroup G | H.IsChermakDelgado} = S.sup' hS_ne id :=
    le_antisymm
      (sSup_le fun H hH ↦ Finset.le_sup' (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩))
      (Finset.sup'_le hS_ne id fun H hH ↦ le_sSup (Finset.mem_filter.mp hH).2)
  rw [heq]
  exact Finset.sup'_induction (p := IsChermakDelgado) hS_ne id
    (fun _ ha _ hb ↦ ha.sup hb) (fun H hH ↦ (Finset.mem_filter.mp hH).2)

/-- The infimum `sInf {H : Subgroup G | H.IsChermakDelgado}` in `Subgroup G` is a
Chermak–Delgado subgroup. -/
theorem isChermakDelgado_sInf_all :
    (sInf {H : Subgroup G | H.IsChermakDelgado}).IsChermakDelgado := by
  classical
  let instSub : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter IsChermakDelgado
  obtain ⟨H₀, hH₀⟩ := Group.exists_chermakDelgadoMeasure_eq_max G
  have hS_ne : S.Nonempty := ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ H₀, hH₀⟩⟩
  have heq : sInf {H : Subgroup G | H.IsChermakDelgado} = S.inf' hS_ne id :=
    le_antisymm
      (Finset.le_inf' hS_ne id fun H hH ↦ sInf_le (Finset.mem_filter.mp hH).2)
      (le_sInf fun H hH ↦ Finset.inf'_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩))
  rw [heq]
  exact Finset.inf'_induction (p := IsChermakDelgado) hS_ne id
    (fun _ ha _ hb ↦ ha.inf hb) (fun H hH ↦ (Finset.mem_filter.mp hH).2)

end SupermodularityAndLattice

end Subgroup

namespace ChermakDelgado

section LatticeInstances

variable {G : Type*} [Group G] [Finite G]

/-- Binary join $H \sqcup K$ on `ChermakDelgado G`. -/
instance instMax : Max (ChermakDelgado G) where
  max H K := ⟨H.toSubgroup ⊔ K.toSubgroup, H.isChermakDelgado.sup K.isChermakDelgado⟩

/-- Binary meet $H \sqcap K$ on `ChermakDelgado G`. -/
instance instMin : Min (ChermakDelgado G) where
  min H K := ⟨H.toSubgroup ⊓ K.toSubgroup, H.isChermakDelgado.inf K.isChermakDelgado⟩

/-- Greatest Chermak–Delgado subgroup $\top$ in `ChermakDelgado G`. -/
instance instTop : Top (ChermakDelgado G) where
  top := ⟨sSup {H : Subgroup G | H.IsChermakDelgado}, Subgroup.isChermakDelgado_sSup_all⟩

/-- Least Chermak–Delgado subgroup $\bot$ in `ChermakDelgado G`. -/
instance instBot : Bot (ChermakDelgado G) where
  bot := ⟨sInf {H : Subgroup G | H.IsChermakDelgado}, Subgroup.isChermakDelgado_sInf_all⟩

/-- `Inhabited` instance on `ChermakDelgado G` defaulted to $\bot$. -/
instance instInhabited : Inhabited (ChermakDelgado G) where default := ⊥

/-- The join in `ChermakDelgado G` has underlying subgroup equal to the subgroup join. -/
@[simp, grind =]
theorem toSubgroup_sup (H K : ChermakDelgado G) :
    (H ⊔ K).toSubgroup = H.toSubgroup ⊔ K.toSubgroup := rfl

/-- The meet in `ChermakDelgado G` has underlying subgroup equal to the subgroup meet. -/
@[simp, grind =]
theorem toSubgroup_inf (H K : ChermakDelgado G) :
    (H ⊓ K).toSubgroup = H.toSubgroup ⊓ K.toSubgroup := rfl

/-- The top element of `ChermakDelgado G` has underlying subgroup equal to the join of all
Chermak–Delgado subgroups. -/
theorem toSubgroup_top :
    (⊤ : ChermakDelgado G).toSubgroup = sSup {H : Subgroup G | H.IsChermakDelgado} := rfl

/-- The bottom element of `ChermakDelgado G` has underlying subgroup equal to the intersection of
all Chermak–Delgado subgroups. -/
theorem toSubgroup_bot :
    (⊥ : ChermakDelgado G).toSubgroup = sInf {H : Subgroup G | H.IsChermakDelgado} := rfl

/-- Lattice structure on `ChermakDelgado G` inherited as a sublattice of `Subgroup G`. -/
instance instLattice : Lattice (ChermakDelgado G) where
  sup := Max.max
  inf := Min.min
  le_sup_left H K := toSubgroup_le.mp (le_sup_left : H.toSubgroup ≤ H.toSubgroup ⊔ K.toSubgroup)
  le_sup_right H K := toSubgroup_le.mp (le_sup_right : K.toSubgroup ≤ H.toSubgroup ⊔ K.toSubgroup)
  sup_le _ _ _ h1 h2 := toSubgroup_le.mp (sup_le (toSubgroup_le.mpr h1) (toSubgroup_le.mpr h2))
  inf_le_left H K := toSubgroup_le.mp (inf_le_left : H.toSubgroup ⊓ K.toSubgroup ≤ H.toSubgroup)
  inf_le_right H K := toSubgroup_le.mp (inf_le_right : H.toSubgroup ⊓ K.toSubgroup ≤ K.toSubgroup)
  le_inf _ _ _ h1 h2 := toSubgroup_le.mp (le_inf (toSubgroup_le.mpr h1) (toSubgroup_le.mpr h2))

/-- Bounded order structure on `ChermakDelgado G`. -/
instance instBoundedOrder : BoundedOrder (ChermakDelgado G) where
  le_top H := toSubgroup_le.mp (le_sSup H.isChermakDelgado)
  bot_le H := toSubgroup_le.mp (sInf_le H.isChermakDelgado)

/-- **Modularity of the Chermak–Delgado lattice**: Dedekind's modular law equips `ChermakDelgado G`
with `IsModularLattice`. -/
instance instIsModularLattice : IsModularLattice (ChermakDelgado G) where
  sup_inf_le_assoc_of_le {x y z} hxz := by
    have hded := Subgroup.inf_sup_assoc_of_le
      (y.isChermakDelgado.coe_mul_eq_sup x.isChermakDelgado).symm (toSubgroup_le.mpr hxz)
    have heq : (x.toSubgroup ⊔ y.toSubgroup) ⊓ z.toSubgroup =
        x.toSubgroup ⊔ (y.toSubgroup ⊓ z.toSubgroup) := by
      rw [sup_comm x.toSubgroup, inf_comm _ z.toSubgroup, ← hded, sup_comm, inf_comm z.toSubgroup]
    exact toSubgroup_le.mp heq.le

end LatticeInstances

end ChermakDelgado

/-! ### 2. Centralizer Duality and Characteristic Extremes -/

namespace Subgroup

section CentralizerDuality

variable {G : Type*} [Group G] [Finite G]

/-- If $H \le G$ is a Chermak–Delgado subgroup, then $C_G(H)$ is also a Chermak–Delgado subgroup. -/
theorem IsChermakDelgado.centralizer {H : Subgroup G} (hH : H.IsChermakDelgado) :
    (Subgroup.centralizer (H : Set G)).IsChermakDelgado := by
  rw [isChermakDelgado_iff] at hH ⊢
  exact le_antisymm (Group.chermakDelgadoMeasure_le_max _)
    (hH ▸ H.chermakDelgadoMeasure_le_centralizer)

/-- Every Chermak–Delgado subgroup $H \le G$ satisfies $C_G(C_G(H)) = H$. -/
theorem IsChermakDelgado.centralizer_centralizer {H : Subgroup G} (hH : H.IsChermakDelgado) :
    Subgroup.centralizer (Subgroup.centralizer (H : Set G) : Set G) = H := by
  refine (chermakDelgadoMeasure_centralizer_eq_iff H).mp ?_
  rw [isChermakDelgado_iff.mp hH.centralizer, isChermakDelgado_iff.mp hH]

end CentralizerDuality

end Subgroup

namespace ChermakDelgado

section OrderIsoDuality

variable {G : Type*} [Group G] [Finite G]

/-- Centralizer operation on bundled Chermak–Delgado subgroups. -/
def centralizer (H : ChermakDelgado G) : ChermakDelgado G :=
  ⟨Subgroup.centralizer (H.toSubgroup : Set G), H.isChermakDelgado.centralizer⟩

/-- Definitional expansion of `ChermakDelgado.centralizer`. -/
theorem centralizer_def (H : ChermakDelgado G) :
    H.centralizer = ⟨Subgroup.centralizer (H.toSubgroup : Set G), H.isChermakDelgado.centralizer⟩ :=
  rfl

/-- The underlying subgroup of `H.centralizer` is the centralizer of `H.toSubgroup` in $G$. -/
@[simp, grind =]
theorem toSubgroup_centralizer (H : ChermakDelgado G) :
    H.centralizer.toSubgroup = Subgroup.centralizer (H.toSubgroup : Set G) := rfl

/-- Double centralizer is strictly involutive on `ChermakDelgado G`. -/
@[simp, grind =]
theorem centralizer_centralizer (H : ChermakDelgado G) : H.centralizer.centralizer = H :=
  ChermakDelgado.ext H.isChermakDelgado.centralizer_centralizer

/-- The centralizer operator on `ChermakDelgado G` is involutive. -/
theorem centralizer_involutive : Function.Involutive (centralizer (G := G)) :=
  centralizer_centralizer

/-- Taking centralizers on `ChermakDelgado G` reverses inclusion. -/
@[simp, grind =]
theorem centralizer_le_centralizer_iff {H K : ChermakDelgado G} :
    H.centralizer ≤ K.centralizer ↔ K ≤ H := by
  refine ⟨fun h ↦ ?_, fun h ↦ toSubgroup_le.mp (Subgroup.centralizer_le (toSubgroup_le.mpr h))⟩
  rw [← H.centralizer_centralizer, ← K.centralizer_centralizer]
  exact toSubgroup_le.mp (Subgroup.centralizer_le (toSubgroup_le.mpr h))

variable (G) in
/-- **Chermak–Delgado Centralizer Duality**: taking the centralizer in $G$ defines an explicit
involutive order anti-isomorphism $((\mathrm{ChermakDelgado}\;G)^{\mathrm{od}}) \simeq_o
\mathrm{ChermakDelgado}\;G$. -/
def centralizerOrderIso : (ChermakDelgado G)ᵒᵈ ≃o ChermakDelgado G where
  toFun H := (OrderDual.ofDual H).centralizer
  invFun H := OrderDual.toDual H.centralizer
  left_inv H := congrArg OrderDual.toDual (OrderDual.ofDual H).centralizer_centralizer
  right_inv H := H.centralizer_centralizer
  map_rel_iff' {H K} := by
    change (OrderDual.ofDual H).centralizer ≤ (OrderDual.ofDual K).centralizer ↔
      OrderDual.ofDual K ≤ OrderDual.ofDual H
    exact centralizer_le_centralizer_iff

/-- Definitional expansion of `ChermakDelgado.centralizerOrderIso`. -/
theorem centralizerOrderIso_def :
    centralizerOrderIso G =
      { toFun := fun H ↦ (OrderDual.ofDual H).centralizer
        invFun := fun H ↦ OrderDual.toDual H.centralizer
        left_inv := fun H ↦ congrArg OrderDual.toDual (OrderDual.ofDual H).centralizer_centralizer
        right_inv := fun H ↦ H.centralizer_centralizer
        map_rel_iff' := centralizer_le_centralizer_iff } := rfl

/-- Evaluation of `ChermakDelgado.centralizerOrderIso` at an element of the dual lattice. -/
@[simp, grind =]
theorem centralizerOrderIso_apply (H : (ChermakDelgado G)ᵒᵈ) :
    centralizerOrderIso G H = (OrderDual.ofDual H).centralizer := rfl

/-- Evaluation of `(ChermakDelgado.centralizerOrderIso G).symm` at a Chermak–Delgado subgroup. -/
@[simp, grind =]
theorem centralizerOrderIso_symm_apply (H : ChermakDelgado G) :
    (centralizerOrderIso G).symm H = OrderDual.toDual H.centralizer := rfl

/-- Applying `centralizerOrderIso G` twice (via `OrderDual.toDual`) is the identity. -/
theorem centralizerOrderIso_toDual_centralizerOrderIso_toDual (H : ChermakDelgado G) :
    centralizerOrderIso G (OrderDual.toDual (centralizerOrderIso G (OrderDual.toDual H))) = H :=
  H.centralizer_centralizer

/-- The centralizer of the greatest Chermak–Delgado subgroup is the least one. -/
@[simp]
theorem centralizer_top : (⊤ : ChermakDelgado G).centralizer = ⊥ := (centralizerOrderIso G).map_bot

/-- The centralizer of the least Chermak–Delgado subgroup is the greatest one. -/
@[simp]
theorem centralizer_bot : (⊥ : ChermakDelgado G).centralizer = ⊤ := (centralizerOrderIso G).map_top

end OrderIsoDuality

end ChermakDelgado

namespace Group

section CharacteristicExtremes

variable (G : Type*) [Group G] [Finite G]

/-- The **Chermak–Delgado subgroup** $M(G)$ (`Group.chermakDelgadoMax G`), the unique greatest
element of $\mathcal{CD}(G)$. -/
def chermakDelgadoMax : Subgroup G := (⊤ : ChermakDelgado G).toSubgroup

/-- Definitional expansion of `Group.chermakDelgadoMax`. -/
theorem chermakDelgadoMax_def : chermakDelgadoMax G = (⊤ : ChermakDelgado G).toSubgroup := rfl

/-- The **least Chermak–Delgado subgroup** $L(G)$ (`Group.chermakDelgadoMin G`), the unique least
element of $\mathcal{CD}(G)$. -/
def chermakDelgadoMin : Subgroup G := (⊥ : ChermakDelgado G).toSubgroup

/-- Definitional expansion of `Group.chermakDelgadoMin`. -/
theorem chermakDelgadoMin_def : chermakDelgadoMin G = (⊥ : ChermakDelgado G).toSubgroup := rfl

/-- $M(G)$ belongs to $\mathcal{CD}(G)$. -/
theorem isChermakDelgado_chermakDelgadoMax : (chermakDelgadoMax G).IsChermakDelgado :=
  (⊤ : ChermakDelgado G).isChermakDelgado

/-- $L(G)$ belongs to $\mathcal{CD}(G)$. -/
theorem isChermakDelgado_chermakDelgadoMin : (chermakDelgadoMin G).IsChermakDelgado :=
  (⊥ : ChermakDelgado G).isChermakDelgado

variable {G} in
/-- Every Chermak–Delgado subgroup $H \le G$ is contained in $M(G)$. -/
theorem le_chermakDelgadoMax {H : Subgroup G} (hH : H.IsChermakDelgado) :
    H ≤ chermakDelgadoMax G :=
  ChermakDelgado.toSubgroup_le.mpr (le_top : (⟨H, hH⟩ : ChermakDelgado G) ≤ ⊤)

variable {G} in
/-- $L(G)$ is contained in every Chermak–Delgado subgroup $H \le G$. -/
theorem chermakDelgadoMin_le {H : Subgroup G} (hH : H.IsChermakDelgado) :
    chermakDelgadoMin G ≤ H :=
  ChermakDelgado.toSubgroup_le.mpr (bot_le : (⊥ : ChermakDelgado G) ≤ ⟨H, hH⟩)

/-- $L(G) \le M(G)$ in every finite group $G$. -/
theorem chermakDelgadoMin_le_chermakDelgadoMax : chermakDelgadoMin G ≤ chermakDelgadoMax G :=
  chermakDelgadoMin_le (isChermakDelgado_chermakDelgadoMax G)

/-- $M(G)$ is a characteristic subgroup of $G$. -/
instance instCharacteristicChermakDelgadoMax : (chermakDelgadoMax G).Characteristic := by
  refine Subgroup.characteristic_iff_comap_le.mpr fun ϕ x hx ↦ ?_
  have hsymm := (isChermakDelgado_chermakDelgadoMax G).map_equiv ϕ.symm
  have hϕx : ϕ x ∈ chermakDelgadoMax G := hx
  have hmem : ϕ.symm (ϕ x) ∈ (chermakDelgadoMax G).map ϕ.symm.toMonoidHom :=
    Subgroup.mem_map_of_mem ϕ.symm.toMonoidHom hϕx
  rw [ϕ.symm_apply_apply] at hmem
  exact le_chermakDelgadoMax hsymm hmem

/-- $M(G)$ is a normal subgroup of $G$. -/
instance instNormalChermakDelgadoMax : (chermakDelgadoMax G).Normal := inferInstance

/-- $L(G)$ is a characteristic subgroup of $G$. -/
instance instCharacteristicChermakDelgadoMin : (chermakDelgadoMin G).Characteristic := by
  refine Subgroup.characteristic_iff_comap_le.mpr fun ϕ x hx ↦ ?_
  rcases chermakDelgadoMin_le ((isChermakDelgado_chermakDelgadoMin G).map_equiv ϕ) hx with
    ⟨y, hy, hyx⟩
  exact ϕ.injective hyx ▸ hy

/-- $L(G)$ is a normal subgroup of $G$. -/
instance instNormalChermakDelgadoMin : (chermakDelgadoMin G).Normal := inferInstance

/-- The least Chermak–Delgado subgroup $L(G)$ equals $C_G(M(G))$. -/
theorem chermakDelgadoMin_eq_centralizer_max :
    chermakDelgadoMin G = Subgroup.centralizer (chermakDelgadoMax G : Set G) := by
  rw [chermakDelgadoMin_def, chermakDelgadoMax_def, ← ChermakDelgado.centralizer_top]; rfl

/-- The greatest Chermak–Delgado subgroup $M(G)$ equals $C_G(L(G))$. -/
theorem chermakDelgadoMax_eq_centralizer_min :
    chermakDelgadoMax G = Subgroup.centralizer (chermakDelgadoMin G : Set G) := by
  rw [chermakDelgadoMax_def, chermakDelgadoMin_def, ← ChermakDelgado.centralizer_bot]; rfl

/-- The least Chermak–Delgado subgroup $L(G)$ is abelian (`IsMulCommutative`). -/
instance instIsMulCommutativeChermakDelgadoMin : IsMulCommutative (chermakDelgadoMin G) := by
  rw [← Subgroup.le_centralizer_iff_isMulCommutative, ← chermakDelgadoMax_eq_centralizer_min]
  exact chermakDelgadoMin_le_chermakDelgadoMax G

/-- The center $Z(G)$ is contained in $L(G)$. -/
theorem center_le_chermakDelgadoMin : Subgroup.center G ≤ chermakDelgadoMin G := by
  rw [chermakDelgadoMin_eq_centralizer_max]
  exact Subgroup.center_le_centralizer (chermakDelgadoMax G : Set G)

end CharacteristicExtremes

end Group
