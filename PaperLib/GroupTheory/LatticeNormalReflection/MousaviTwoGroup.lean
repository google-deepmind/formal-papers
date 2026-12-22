module

public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviClassTwo

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries

/-!
# Classification of Finite $2$-Groups with $|G'| = 2$ and $\gamma(G) = 2$

This module completes the classification of finite $p$-groups $G$ with prime-order derived
subgroup ($|G'| = p$) and $\gamma(G) = 2$ by classifying the $p = 2$ case according to the
minimal order $2^e$ ($e = 1$, $e = 2$, or $e \ge 3$) of an element generating a non-normal cyclic
subgroup.

## Main declarations

- `Group.mousavi_of_commutator_card_prime`: every finite $p$-group $G$ with
  $\mathrm{Nat.card}(\mathrm{commutator}\ G) = p$ and $\gamma(G) = 2$ has $p = 2$ and is
  isomorphic to `DihedralGroup 4`, `SplitMetacyclicGroup 4 4 (-1) _`, or
  `SplitMetacyclicGroup (2 ^ n) 4 u hu` ($n \ge 3$, $u = 1 + 2^{n-1}$).
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Group

section TwoPrimeClassTwo

variable {G : Type*} [Group G]

/-- Helper for $p = 2$: if `¬ Commute a b` and `z ∉ ⟨a⟩, ⟨b⟩, ⟨a * b⟩`, then `⟨a⟩, ⟨b⟩, ⟨a * b⟩`
give three pairwise non-conjugate non-normal subgroups. -/
private lemma two_kill_pair_prod [Finite G] {z : G}
    (hcomm : commutator G = Subgroup.zpowers z) (hcz : commutator G ≤ Subgroup.center G)
    (hz_ord : orderOf z = 2)
    (hkill3 : ∀ K₁ K₂ K₃ : Subgroup G, ¬ K₁.Normal → ¬ K₂.Normal → ¬ K₃.Normal →
      K₁ ⊔ commutator G ≠ K₂ ⊔ commutator G →
      K₁ ⊔ commutator G ≠ K₃ ⊔ commutator G →
      K₂ ⊔ commutator G ≠ K₃ ⊔ commutator G → False)
    {a b : G} (hab : ¬ Commute a b)
    (hza : z ∉ Subgroup.zpowers a) (hzb : z ∉ Subgroup.zpowers b)
    (hzab : z ∉ Subgroup.zpowers (a * b)) : False := by
  have hnn_a : ¬ (Subgroup.zpowers a).Normal :=
    (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
      ⟨hza, fun hle ↦ hab (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers a)) b).symm⟩
  have hnn_b : ¬ (Subgroup.zpowers b).Normal :=
    (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
      ⟨hzb, fun hle ↦ hab (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers b)) a)⟩
  have hnn_ab : ¬ (Subgroup.zpowers (a * b)).Normal :=
    (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
      ⟨hzab, fun hle ↦ hab <| by
        have hcomm1 : ⁅a, a * b⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr
          (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers (a * b))) a)
        rw [comm_mul_right hcz, commutatorElement_self, one_mul] at hcomm1
        exact commutatorElement_eq_one_iff_commute.mp hcomm1⟩
  have hcomm_sup : ∀ (u g : G), g ∈ Subgroup.zpowers u ⊔ commutator G → ⁅u, g⁆ = 1 := by
    intro u g hg
    have hle : Subgroup.zpowers u ⊔ commutator G ≤ Subgroup.centralizer {u} := sup_le
      (Subgroup.zpowers_le.mpr fun _ h ↦ by rw [Set.mem_singleton_iff.mp h])
      (hcz.trans fun c hc _ h ↦ by
        rw [Set.mem_singleton_iff.mp h]; exact Subgroup.mem_center_iff.mp hc u)
    exact commutatorElement_eq_one_iff_commute.mpr (hle hg u rfl)
  have hab_ne : ⁅a, b⁆ ≠ 1 := fun h1 ↦ hab (commutatorElement_eq_one_iff_commute.mp h1)
  refine hkill3 _ _ _ hnn_a hnn_b hnn_ab
    (fun h ↦ hab_ne (hcomm_sup a b (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers b))))
    (fun h ↦ ?_)
    (fun h ↦ ?_)
  · have h1 := hcomm_sup a (a * b) (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _))
    rw [comm_mul_right hcz, commutatorElement_self, one_mul] at h1
    exact hab_ne h1
  · have h1 := hcomm_sup b (a * b) (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _))
    rw [comm_mul_right hcz, commutatorElement_self, mul_one] at h1
    exact hab (commutatorElement_eq_one_iff_commute.mp h1).symm

/-- Helper for $p = 2$: if $a$ has order $2^k$ ($k \ge 1$) and $z \in \langle a \rangle$, then
$a^{2^{k-1}} = z$. -/
private lemma two_pow_pred_eq_z [Finite G] {k : ℕ} (hk : 1 ≤ k) {a z : G}
    (ha_ord : orderOf a = 2 ^ k) (hz_ord : orderOf z = 2) (hza : z ∈ Subgroup.zpowers a) :
    a ^ (2 ^ (k - 1)) = z := by
  have hap_ord : orderOf (a ^ (2 ^ (k - 1))) = 2 := by
    rw [orderOf_pow' a (pow_ne_zero _ (by decide)), ha_ord,
      Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
      Nat.pow_div (by omega) (by decide : 0 < 2), show k - (k - 1) = 1 by omega, pow_one]
  exact eq_of_mem_zpowers_ord_two hz_ord
    (pow_pred_mem_zpowers_of_mem Nat.prime_two hk ha_ord hz_ord hza)
    (fun h1 ↦ by rw [h1, orderOf_one] at hap_ord; omega)

/-- Case E1 ($e = 1$, `orderOf x = 2`): classifies `G` as `DihedralGroup 4`. -/
private lemma mousavi_commutator_two_ord_two [Finite G] (hG : IsPGroup 2 G)
    (hc : Nat.card (commutator G) = 2) (hγ : nonNormalConjClassCount G = 2)
    {z x y : G} (hcomm : commutator G = Subgroup.zpowers z)
    (hcz : commutator G ≤ Subgroup.center G) (hz_ord : orderOf z = 2)
    (hz_center : z ∈ Subgroup.center G) (hc2 : ∀ a b : G, ⁅a, b⁆ ^ 2 = 1)
    (hsq_center : ∀ a : G, a ^ 2 ∈ Subgroup.center G)
    (hcomm_eq_z : ∀ a b : G, ¬ Commute a b → ⁅a, b⁆ = z)
    (hkill3 : ∀ K₁ K₂ K₃ : Subgroup G, ¬ K₁.Normal → ¬ K₂.Normal → ¬ K₃.Normal →
      K₁ ⊔ commutator G ≠ K₂ ⊔ commutator G →
      K₁ ⊔ commutator G ≠ K₃ ⊔ commutator G →
      K₂ ⊔ commutator G ≠ K₃ ⊔ commutator G → False)
    (hx_nn : ¬ (Subgroup.zpowers x).Normal) (hz_not_x : z ∉ Subgroup.zpowers x)
    (hx_not_c : x ∉ Subgroup.center G) (hx_ord : orderOf x = 2)
    (hxy : ¬ Commute x y) {f : ℕ} (hf_pos : 1 ≤ f) (hf_ord : orderOf y = 2 ^ f)
    (hy_min : ∀ b : G, ¬ Commute x b → orderOf y ≤ orderOf b) :
    Nonempty (G ≃* DihedralGroup 4) := by
  have hz_sq : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
  have hz_ne1 : z ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hz_ord; omega
  have hz_norm : (Subgroup.zpowers z).Normal := hcomm ▸ inferInstance
  have hx_sq : x ^ 2 = 1 := hx_ord ▸ pow_orderOf_eq_one x
  have hyx_z : ⁅y, x⁆ = z := hcomm_eq_z y x (fun h ↦ hxy h.symm)
  by_cases hf1 : f = 1
  · have hy_ord : orderOf y = 2 := by rw [hf_ord, hf1, pow_one]
    have hy_sq : y ^ 2 = 1 := hy_ord ▸ pow_orderOf_eq_one y
    have hxy_sq : (x * y) ^ 2 = z := by
      rw [mul_sq_of_commutator_card_two hcz, hyx_z, hx_sq, hy_sq, mul_one, mul_one]
    have hxy_ord : orderOf (x * y) = 4 := by
      have h4 : (x * y) ^ 2 ^ 2 = 1 := by
        rw [show (2 ^ 2 : ℕ) = 2 * 2 by decide, pow_mul, hxy_sq, hz_sq]
      obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h4)
      have hkeq : k = 2 := by
        by_contra hne
        have h2 : (x * y) ^ 2 = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hk ▸ show 2 ^ k ∣ 2 ^ 1 from Nat.pow_dvd_pow 2 (by omega))
        exact hz_ne1 (hxy_sq.symm.trans h2)
      rw [hk, hkeq]; decide
    let M : Subgroup G := Subgroup.zpowers x ⊔ Subgroup.zpowers y
    by_cases hM_top : M = ⊤
    · have hM_eq : Subgroup.zpowers (x * y) ⊔ Subgroup.zpowers x = ⊤ := by
        rw [← hM_top]
        refine le_antisymm (sup_le (Subgroup.zpowers_le.mpr (mul_mem
          (le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers x))
          (le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers y)))) le_sup_left)
          (sup_le le_sup_right (Subgroup.zpowers_le.mpr ?_))
        have h1 : x⁻¹ * (x * y) ∈ Subgroup.zpowers (x * y) ⊔ Subgroup.zpowers x :=
          mul_mem (inv_mem (le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers x)))
            (le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers (x * y)))
        simpa only [inv_mul_cancel_left] using h1
      have hconj_xy : x * (x * y) * x⁻¹ = (x * y)⁻¹ := by
        have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hx_sq)
        have h1 : x * (x * y) * x⁻¹ = y * x := by rw [hx_inv, ← mul_assoc, ← sq, hx_sq, one_mul]
        have h2 : (x * y) * (y * x) = 1 := by
          calc (x * y) * (y * x) = x * y ^ 2 * x := by rw [sq]; group
            _ = x ^ 2 := by rw [hy_sq, mul_one, sq]
            _ = 1 := hx_sq
        rw [h1]; exact (inv_eq_of_mul_eq_one_right h2).symm
      have hdisj : Subgroup.zpowers (x * y) ⊓ Subgroup.zpowers x = ⊥ := by
        by_contra hne
        have hdvd : Nat.card (Subgroup.zpowers (x * y) ⊓ Subgroup.zpowers x : Subgroup G) ∣ 2 := by
          have h1 := Subgroup.card_dvd_of_le
            (inf_le_right : Subgroup.zpowers (x * y) ⊓ Subgroup.zpowers x ≤ Subgroup.zpowers x)
          rwa [Nat.card_zpowers, hx_ord] at h1
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
        · exact hne ((Subgroup.eq_bot_iff_card _).mpr h1)
        · have heq : Subgroup.zpowers (x * y) ⊓ Subgroup.zpowers x = Subgroup.zpowers x :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h2, Nat.card_zpowers, hx_ord])
          have hx_in : x ∈ Subgroup.zpowers (x * y) := (heq ▸ Subgroup.mem_zpowers x).1
          have hz_in : z ∈ Subgroup.zpowers (x * y) := hxy_sq ▸ pow_mem (Subgroup.mem_zpowers _) 2
          have heq_sub : (Subgroup.zpowers x).subgroupOf (Subgroup.zpowers (x * y)) =
              (Subgroup.zpowers z).subgroupOf (Subgroup.zpowers (x * y)) := by
            rw [IsCyclic.subgroup_eq_iff_card_eq,
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr hx_in)).toEquiv,
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr hz_in)).toEquiv,
              Nat.card_zpowers, Nat.card_zpowers, hx_ord, hz_ord]
          have hmap := congrArg (Subgroup.map (Subgroup.zpowers (x * y)).subtype) heq_sub
          rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.zpowers_le.mpr hx_in),
            Subgroup.map_subgroupOf_eq_of_le (Subgroup.zpowers_le.mpr hz_in)] at hmap
          have hx_eq_z : x = z := eq_of_mem_zpowers_ord_two hz_ord
            (hmap ▸ Subgroup.mem_zpowers x) (fun h1 ↦ by rw [h1, orderOf_one] at hx_ord; omega)
          exact hx_not_c (hx_eq_z ▸ hz_center)
      have hxy_norm : (Subgroup.zpowers (x * y)).Normal :=
        Subgroup.Normal.of_commutator_le (G := G) (by
          rw [hcomm]; exact Subgroup.zpowers_le.mpr (hxy_sq ▸ pow_mem (Subgroup.mem_zpowers _) 2))
      have hG_card : Nat.card G = 4 * 2 := by
        have h1 := card_sup_mul_card_inf_of_normal (Subgroup.zpowers (x * y)) (Subgroup.zpowers x)
        rw [hM_eq, Subgroup.card_top, hdisj, Subgroup.card_bot, mul_one,
          Nat.card_zpowers, Nat.card_zpowers, hxy_ord, hx_ord] at h1
        exact h1
      let eM : ModularMaximalCyclicGroup 2 0 ≃* G :=
        SplitMetacyclicGroup.mulEquivOfOrder (by decide) (by decide)
          (ModularMaximalCyclicGroup.scaleUnit_pow 2 0)
          (a := x * y) (b := x) hxy_ord hx_ord
          (by
            rw [hconj_xy]
            have hcast :
                (ZMod.cast (ModularMaximalCyclicGroup.scaleUnit 2 0 : ZMod 4) : ℤ) = 3 := by
              decide
            rw [hcast, show (3 : ℤ) = 4 - 1 by rfl, zpow_sub, zpow_one,
              show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, ← hxy_ord,
              pow_orderOf_eq_one, one_mul])
          hdisj hG_card
      exact ⟨eM.symm.trans ModularMaximalCyclicGroup.mulEquivDihedralFour⟩
    · exfalso
      have hM_lt : M < ⊤ := lt_of_le_of_ne le_top hM_top
      obtain ⟨w, hwC, hwM⟩ := exists_centralizer_not_mem_of_lt Nat.prime_two hcomm hcz hz_ord
        hxy hM_lt
      have hwx : Commute w x :=
        (Subgroup.mem_centralizer_iff.mp hwC x (le_sup_left (α := Subgroup G)
          (Subgroup.mem_zpowers x))).symm
      have hwy : Commute w y :=
        (Subgroup.mem_centralizer_iff.mp hwC y (le_sup_right (α := Subgroup G)
          (Subgroup.mem_zpowers y))).symm
      obtain ⟨d, hd_ord⟩ := (IsPGroup.iff_orderOf.mp hG) w
      have hd_pos : 1 ≤ d := by
        by_contra h0; have hd0 : d = 0 := by omega
        rw [hd0, pow_zero] at hd_ord; exact hwM (orderOf_eq_one_iff.mp hd_ord ▸ one_mem M)
      have hnn_y : ¬ (Subgroup.zpowers y).Normal :=
        (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
          ⟨fun hzy ↦ by
            have heq : Subgroup.zpowers z = Subgroup.zpowers y :=
              Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hzy)
                (by rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord, hy_ord])
            exact hxy (Subgroup.mem_center_iff.mp
              ((Subgroup.zpowers_le.mpr hz_center) (heq.symm ▸ Subgroup.mem_zpowers y)) x),
           fun hle ↦ hxy (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers y)) x)⟩
      have hcomm_sup : ∀ (u g : G), g ∈ Subgroup.zpowers u ⊔ commutator G → ⁅u, g⁆ = 1 := by
        intro u g hg
        have hle : Subgroup.zpowers u ⊔ commutator G ≤ Subgroup.centralizer {u} := sup_le
          (Subgroup.zpowers_le.mpr fun _ h ↦ by rw [Set.mem_singleton_iff.mp h])
          (hcz.trans fun c hc _ h ↦ by
            rw [Set.mem_singleton_iff.mp h]; exact Subgroup.mem_center_iff.mp hc u)
        exact commutatorElement_eq_one_iff_commute.mpr (hle hg u rfl)
      have hneq_xy : Subgroup.zpowers x ⊔ commutator G ≠ Subgroup.zpowers y ⊔ commutator G :=
        fun h ↦ hz_ne1 (hyx_z.symm.trans (by
          have := hcomm_sup x y (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers y))
          rw [← commutatorElement_inv, this, inv_one]))
      by_cases hz_mem_w : z ∈ Subgroup.zpowers w
      · have hd_ge2 : 2 ≤ d := by
          by_contra hlt; have hd1 : d = 1 := by omega
          rw [hd1, pow_one] at hd_ord
          have heq : Subgroup.zpowers z = Subgroup.zpowers w :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_mem_w)
              (by rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord, hd_ord])
          have hz_in_M : z ∈ M := hxy_sq ▸ pow_mem (mul_mem
            (le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers x))
            (le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers y))) 2
          exact hwM ((Subgroup.zpowers_le.mpr hz_in_M) (heq.symm ▸ Subgroup.mem_zpowers w))
        let u : G := w ^ (2 ^ (d - 2))
        have hu_sq : u ^ 2 = z := by
          have h1 : u ^ 2 = w ^ (2 ^ (d - 1)) := by
            dsimp only [u]; rw [← pow_mul, ← pow_succ, show d - 2 + 1 = d - 1 by omega]
          rw [h1]; exact two_pow_pred_eq_z hd_pos hd_ord hz_ord hz_mem_w
        have hu_xy : Commute (x * y) u := (hwx.symm.mul_left hwy.symm).pow_right _
        let g3 : G := x * y * u
        have hg3_sq : g3 ^ 2 = 1 := by
          dsimp only [g3]; rw [hu_xy.mul_pow, hxy_sq, hu_sq, ← sq, hz_sq]
        have hg3_comm_x : ⁅x, g3⁆ = z := by
          dsimp only [g3]
          rw [mul_assoc, comm_mul_right hcz, commutatorElement_self, one_mul, comm_mul_right hcz,
            commutatorElement_eq_one_iff_commute.mpr (hwx.symm.pow_right _), mul_one,
            hcomm_eq_z x y hxy]
        have hg3_comm_y : ⁅y, g3⁆ = z := by
          dsimp only [g3]
          rw [comm_mul_right hcz, comm_mul_right hcz, commutatorElement_self, mul_one,
            commutatorElement_eq_one_iff_commute.mpr (hwy.symm.pow_right _), mul_one, hyx_z]
        have hg3_nn : ¬ (Subgroup.zpowers g3).Normal := by
          refine (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
            ⟨fun hzg3 ↦ ?_, fun hle ↦ hz_ne1 (hg3_comm_x.symm.trans
              (commutatorElement_eq_one_iff_commute.mpr
                (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers g3)) x)))⟩
          have hg3_ord : orderOf g3 = 2 :=
            orderOf_eq_prime hg3_sq (fun h1 ↦ hz_ne1 (hg3_comm_x.symm.trans (by rw [h1]; simp)))
          have heq : Subgroup.zpowers z = Subgroup.zpowers g3 :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hzg3)
              (by rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord, hg3_ord])
          exact hz_ne1 (hg3_comm_x.symm.trans (commutatorElement_eq_one_iff_commute.mpr
            (Subgroup.mem_center_iff.mp
              ((Subgroup.zpowers_le.mpr hz_center) (heq.symm ▸ Subgroup.mem_zpowers g3)) x)))
        exact hkill3 _ _ _ hx_nn hnn_y hg3_nn hneq_xy
          (fun h ↦ hz_ne1 (hg3_comm_x.symm.trans
            (hcomm_sup x g3 (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers g3)))))
          (fun h ↦ hz_ne1 (hg3_comm_y.symm.trans
            (hcomm_sup y g3 (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers g3)))))
      · let u : G := w ^ (2 ^ (d - 1))
        have hu_ord : orderOf u = 2 := by
          rw [orderOf_pow' w (pow_ne_zero _ (by decide)), hd_ord,
            Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
            Nat.pow_div (by omega) (by decide : 0 < 2), show d - (d - 1) = 1 by omega, pow_one]
        have hu_sq : u ^ 2 = 1 := hu_ord ▸ pow_orderOf_eq_one u
        have hu_not_z : u ∉ Subgroup.zpowers z :=
          pow_pred_not_mem_zpowers Nat.prime_two hd_pos hd_ord hz_ord hz_mem_w
        have hux : Commute u x := hwx.pow_left _
        have huy : Commute u y := hwy.pow_left _
        have hxu_sq : (x * u) ^ 2 = 1 := by rw [hux.symm.mul_pow, hx_sq, hu_sq, mul_one]
        have hxu_comm_y : ⁅y, x * u⁆ = z := by
          rw [comm_mul_right hcz, hyx_z, commutatorElement_eq_one_iff_commute.mpr huy.symm, mul_one]
        have hxu_nn : ¬ (Subgroup.zpowers (x * u)).Normal := by
          refine (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
            ⟨fun hz_in ↦ ?_, fun hle ↦ hz_ne1 (hxu_comm_y.symm.trans
              (commutatorElement_eq_one_iff_commute.mpr
                (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers _)) y)))⟩
          have hord : orderOf (x * u) = 2 :=
            orderOf_eq_prime hxu_sq (fun h1 ↦ hz_ne1 (hxu_comm_y.symm.trans (by rw [h1]; simp)))
          have heq : Subgroup.zpowers z = Subgroup.zpowers (x * u) :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_in)
              (by rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord, hord])
          exact hz_ne1 (hxu_comm_y.symm.trans (commutatorElement_eq_one_iff_commute.mpr
            (Subgroup.mem_center_iff.mp
              ((Subgroup.zpowers_le.mpr hz_center) (heq.symm ▸ Subgroup.mem_zpowers _)) y)))
        have hneq_x_xu :
            Subgroup.zpowers x ⊔ commutator G ≠ Subgroup.zpowers (x * u) ⊔ commutator G := by
          intro h
          have hmem : x * u ∈ (Subgroup.zpowers x : Set G) * (Subgroup.zpowers z : Set G) := by
            rw [← Subgroup.mul_normal, ← hcomm]
            exact h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _)
          rcases Set.mem_mul.mp hmem with ⟨a, ha, b, hb, hab⟩
          by_cases ha1 : a = 1
          · rw [ha1, one_mul] at hab
            exact hz_ne1 (hxu_comm_y.symm.trans (by
              rw [← hab, commutatorElement_eq_one_iff_commute.mpr
                (Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hz_center) hb) y)]))
          · rw [eq_of_mem_zpowers_ord_two hx_ord ha ha1] at hab
            exact hu_not_z ((mul_left_cancel hab.symm) ▸ hb)
        exact hkill3 _ _ _ hx_nn hnn_y hxu_nn hneq_xy hneq_x_xu
          (fun h ↦ hz_ne1 (hxu_comm_y.symm.trans
            (hcomm_sup y (x * u) (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _)))))
  · exfalso
    have hf_ge2 : 2 ≤ f := by omega
    by_cases hz_mem_y : z ∈ Subgroup.zpowers y
    · by_cases hf2 : f = 2
      · have hy_sq : y ^ 2 = z := by
          simpa [hf2] using two_pow_pred_eq_z hf_pos hf_ord hz_ord hz_mem_y
        have hxy_sq : (x * y) ^ 2 = 1 := by
          rw [mul_sq_of_commutator_card_two hcz, hyx_z, hx_sq, hy_sq, one_mul, ← sq, hz_sq]
        have hxy_nc : ¬ Commute x (x * y) := fun hc' ↦ hxy <| by
          have hy_eq : y = x⁻¹ * (x * y) := by group
          exact hy_eq ▸ (Commute.refl x).inv_right.mul_right hc'
        have hle := hy_min (x * y) hxy_nc
        have hle2 : orderOf (x * y) ≤ 2 :=
          Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hxy_sq)
        rw [hf_ord, hf2] at hle; omega
      · have hf_ge3 : 3 ≤ f := by omega
        let M : Subgroup G := Subgroup.zpowers x ⊔ Subgroup.zpowers y
        have hyp_eq_z : y ^ (2 ^ (f - 1)) = z := two_pow_pred_eq_z hf_pos hf_ord hz_ord hz_mem_y
        have hM_lt : M < ⊤ := lt_of_le_of_ne le_top fun hM_top ↦ by
          have hzy_norm : (Subgroup.zpowers y).Normal :=
            Subgroup.Normal.of_commutator_le (G := G) (by
              rw [hcomm]; exact Subgroup.zpowers_le.mpr hz_mem_y)
          have hdisj : Subgroup.zpowers y ⊓ Subgroup.zpowers x = ⊥ := by
            by_contra hne
            have hdvd : Nat.card (Subgroup.zpowers y ⊓ Subgroup.zpowers x : Subgroup G) ∣ 2 := by
              have h1 := Subgroup.card_dvd_of_le
                (inf_le_right : Subgroup.zpowers y ⊓ Subgroup.zpowers x ≤ Subgroup.zpowers x)
              rwa [Nat.card_zpowers, hx_ord] at h1
            rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
            · exact hne ((Subgroup.eq_bot_iff_card _).mpr h1)
            · have heq : Subgroup.zpowers y ⊓ Subgroup.zpowers x = Subgroup.zpowers x :=
                Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h2, Nat.card_zpowers, hx_ord])
              obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers x).1
              exact hxy (hj ▸ Commute.zpow_left (Commute.refl y) j)
          have hG_card : Nat.card G = 2 ^ f * 2 := by
            have h1 := card_sup_mul_card_inf_of_normal (Subgroup.zpowers y) (Subgroup.zpowers x)
            rw [sup_comm, show Subgroup.zpowers x ⊔ Subgroup.zpowers y = ⊤ from hM_top,
              Subgroup.card_top, hdisj, Subgroup.card_bot, mul_one,
              Nat.card_zpowers, Nat.card_zpowers, hf_ord, hx_ord] at h1
            exact h1
          have hconj : x * y * x⁻¹ = y ^ ((1 + 2 ^ (f - 1) : ℕ) : ℤ) := by
            have h1 : x * y * x⁻¹ = ⁅x, y⁆ * y := by rw [commutatorElement_def]; group
            rw [h1, hcomm_eq_z x y hxy, ← hyp_eq_z, ← pow_succ,
              show 2 ^ (f - 1) + 1 = 1 + 2 ^ (f - 1) by omega, zpow_natCast]
          obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_add_of_le' hf_ge3
          have hf_eq : f = (k₀ + 1) + 2 := by omega
          let eM : ModularMaximalCyclicGroup 2 (k₀ + 1) ≃* G :=
            SplitMetacyclicGroup.mulEquivOfOrder (pow_ne_zero _ (by decide)) (by decide)
              (ModularMaximalCyclicGroup.scaleUnit_pow 2 (k₀ + 1))
              (a := y) (b := x) (by rw [hf_ord, hf_eq]) hx_ord
              (by
                rw [hconj]
                have hlt : 1 + 2 ^ (k₀ + 1 + 1) < 2 ^ (k₀ + 1 + 2) := by
                  have h2 : 2 * 2 ^ (k₀ + 1 + 1) = 2 ^ (k₀ + 1 + 2) := by rw [← pow_succ']
                  have hpos : 1 < 2 ^ (k₀ + 1 + 1) := one_lt_pow₀ (by decide) (by omega)
                  omega
                have hval : (ModularMaximalCyclicGroup.scaleUnit 2 (k₀ + 1) :
                    ZMod (2 ^ (k₀ + 1 + 2))).val = 1 + 2 ^ (k₀ + 1 + 1) := by
                  have hcoe : (ModularMaximalCyclicGroup.scaleUnit 2 (k₀ + 1) :
                      ZMod (2 ^ (k₀ + 1 + 2))) =
                      ((1 + 2 ^ (k₀ + 1 + 1) : ℕ) : ZMod (2 ^ (k₀ + 1 + 2))) := by
                    simp [ModularMaximalCyclicGroup.val_scaleUnit]
                  rw [hcoe, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
                rw [ZMod.cast_eq_val, hval, show f - 1 = k₀ + 1 + 1 by omega])
              hdisj (by rw [hG_card, hf_eq])
          have hγ1 := (nonNormalConjClassCount_congr eM).symm.trans
            (ModularMaximalCyclicGroup.nonNormalConjClassCount_eq_one Nat.prime_two
              (Or.inr (by omega)))
          omega
        classical
        let _ := Fintype.ofFinite G
        let C : Subgroup G := Subgroup.centralizer (M : Set G)
        let Sw : Finset G := Finset.univ.filter fun w ↦ w ∈ C ∧ w ∉ M
        have hSw_ne : Sw.Nonempty := by
          obtain ⟨w, hwC, hwM⟩ := exists_centralizer_not_mem_of_lt Nat.prime_two hcomm hcz hz_ord
            hxy hM_lt
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwC, hwM⟩⟩
        obtain ⟨w, hw_mem, hw_min⟩ := Sw.exists_min_image orderOf hSw_ne
        have ⟨hwC, hwM⟩ := (Finset.mem_filter.mp hw_mem).2
        have hwx : Commute w x :=
          (Subgroup.mem_centralizer_iff.mp hwC x (le_sup_left (α := Subgroup G)
            (Subgroup.mem_zpowers x))).symm
        have hwy : Commute w y :=
          (Subgroup.mem_centralizer_iff.mp hwC y (le_sup_right (α := Subgroup G)
            (Subgroup.mem_zpowers y))).symm
        obtain ⟨d, hd_ord⟩ := (IsPGroup.iff_orderOf.mp hG) w
        have hd_pos : 1 ≤ d := by
          by_contra h0; have hd0 : d = 0 := by omega
          rw [hd0, pow_zero] at hd_ord; exact hwM (orderOf_eq_one_iff.mp hd_ord ▸ one_mem M)
        by_cases hz_mem_w : z ∈ Subgroup.zpowers w
        · have hwp_eq_z : w ^ (2 ^ (d - 1)) = z := two_pow_pred_eq_z hd_pos hd_ord hz_ord hz_mem_w
          have hd_ge2 : 2 ≤ d := by
            by_contra hlt; have hd1 : d = 1 := by omega
            rw [hd1, Nat.sub_self, pow_zero, pow_one] at hwp_eq_z
            exact hwM (hwp_eq_z ▸ le_sup_right (α := Subgroup G) hz_mem_y)
          by_cases hdf : d < f
          · let y0 : G := y ^ (2 ^ (f - d))
            have hy0C : y0 ∈ C := by
              obtain ⟨t, ht⟩ := dvd_pow_self 2 (by omega : f - d ≠ 0)
              have hy0_c : y0 ∈ Subgroup.center G := by
                rw [show y0 = (y ^ 2) ^ t by dsimp only [y0]; rw [← pow_mul, ht]]
                exact pow_mem (hsq_center y) t
              exact fun m _ ↦ Subgroup.mem_center_iff.mp hy0_c m
            let w' : G := w * y0
            have hw'C : w' ∈ C := mul_mem hwC hy0C
            have hw'M : w' ∉ M := fun hm ↦ hwM <| by
              have h1 : w = w' * y0⁻¹ := by dsimp only [w']; group
              exact h1 ▸ mul_mem hm (inv_mem (pow_mem
                (le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers y)) _))
            have hw'_pow : w' ^ (2 ^ (d - 1)) = 1 := by
              have hwy0 : Commute w y0 := hwy.pow_right _
              rw [hwy0.mul_pow, hwp_eq_z,
                show y0 ^ 2 ^ (d - 1) = y ^ (2 ^ (f - 1)) by
                  dsimp only [y0]; rw [← pow_mul, ← pow_add, show f - d + (d - 1) = f - 1 by omega],
                hyp_eq_z, ← sq, hz_sq]
            have hle := hw_min w' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'C, hw'M⟩)
            have hord_le : orderOf w' ≤ 2 ^ (d - 1) :=
              Nat.le_of_dvd (pow_pos (by decide) _) (orderOf_dvd_of_pow_eq_one hw'_pow)
            have hlt : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by decide) (by omega)
            rw [hd_ord] at hle; omega
          · let w0 : G := w ^ (2 ^ (d - f))
            let y' : G := y * w0
            have hxy' : ¬ Commute x y' := fun hc' ↦ hxy <| by
              have hy_eq : y = y' * w0⁻¹ := by dsimp only [y']; group
              exact hy_eq ▸ hc'.mul_right (hwx.symm.pow_right _).inv_right
            have hy'_pow : y' ^ (2 ^ (f - 1)) = 1 := by
              have hyw0 : Commute y w0 := hwy.symm.pow_right _
              rw [hyw0.mul_pow, hyp_eq_z,
                show w0 ^ 2 ^ (f - 1) = w ^ (2 ^ (d - 1)) by
                  dsimp only [w0]; rw [← pow_mul, ← pow_add, show d - f + (f - 1) = d - 1 by omega],
                hwp_eq_z, ← sq, hz_sq]
            have hle := hy_min y' hxy'
            have hord_le : orderOf y' ≤ 2 ^ (f - 1) :=
              Nat.le_of_dvd (pow_pos (by decide) _) (orderOf_dvd_of_pow_eq_one hy'_pow)
            have hlt : 2 ^ (f - 1) < 2 ^ f := Nat.pow_lt_pow_right (by decide) (by omega)
            rw [hf_ord] at hle; omega
        · let u : G := w ^ (2 ^ (d - 1))
          have hu_ord : orderOf u = 2 := by
            rw [orderOf_pow' w (pow_ne_zero _ (by decide)), hd_ord,
              Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
              Nat.pow_div (by omega) (by decide : 0 < 2), show d - (d - 1) = 1 by omega, pow_one]
          have hu_sq : u ^ 2 = 1 := hu_ord ▸ pow_orderOf_eq_one u
          have hu_not_z : u ∉ Subgroup.zpowers z :=
            pow_pred_not_mem_zpowers Nat.prime_two hd_pos hd_ord hz_ord hz_mem_w
          have hux : Commute u x := hwx.pow_left _
          have huy : Commute u y := hwy.pow_left _
          have hxu_sq : (x * u) ^ 2 = 1 := by rw [hux.symm.mul_pow, hx_sq, hu_sq, mul_one]
          have hxu_comm_y : ⁅y, x * u⁆ = z := by
            rw [comm_mul_right hcz, hyx_z,
              commutatorElement_eq_one_iff_commute.mpr huy.symm, mul_one]
          have hxu_nn : ¬ (Subgroup.zpowers (x * u)).Normal := by
            refine (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
              ⟨fun hz_in ↦ ?_, fun hle ↦ hz_ne1 (hxu_comm_y.symm.trans
                (commutatorElement_eq_one_iff_commute.mpr
                  (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers _)) y)))⟩
            have hord : orderOf (x * u) = 2 :=
              orderOf_eq_prime hxu_sq (fun h1 ↦ hz_ne1 (hxu_comm_y.symm.trans (by rw [h1]; simp)))
            have heq : Subgroup.zpowers z = Subgroup.zpowers (x * u) :=
              Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_in)
                (by rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord, hord])
            exact hz_ne1 (hxu_comm_y.symm.trans (commutatorElement_eq_one_iff_commute.mpr
              (Subgroup.mem_center_iff.mp
                ((Subgroup.zpowers_le.mpr hz_center) (heq.symm ▸ Subgroup.mem_zpowers _)) y)))
          let K3 : Subgroup G := Subgroup.zpowers x ⊔ Subgroup.zpowers u
          have hK3_mem : ∀ g ∈ K3, g = 1 ∨ g = x ∨ g = u ∨ g = x * u := by
            let S4 : Subgroup G :=
              { carrier := {g : G | g = 1 ∨ g = x ∨ g = u ∨ g = x * u}
                one_mem' := Or.inl rfl
                mul_mem' := by
                  rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
                  · exact Or.inl (one_mul _)
                  · exact Or.inr (Or.inl (one_mul _))
                  · exact Or.inr (Or.inr (Or.inl (one_mul _)))
                  · exact Or.inr (Or.inr (Or.inr (one_mul _)))
                  · exact Or.inr (Or.inl (mul_one _))
                  · exact Or.inl (by simpa [sq] using hx_sq)
                  · exact Or.inr (Or.inr (Or.inr rfl))
                  · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, ← sq, hx_sq, one_mul])))
                  · exact Or.inr (Or.inr (Or.inl (mul_one _)))
                  · exact Or.inr (Or.inr (Or.inr hux.eq))
                  · exact Or.inl (by simpa [sq] using hu_sq)
                  · exact Or.inr (Or.inl (by
                      rw [← mul_assoc, hux.eq, mul_assoc, ← sq, hu_sq, mul_one]))
                  · exact Or.inr (Or.inr (Or.inr (mul_one _)))
                  · exact Or.inr (Or.inr (Or.inl (by
                      rw [mul_assoc, hux.eq, ← mul_assoc, ← sq, hx_sq, one_mul])))
                  · exact Or.inr (Or.inl (by rw [mul_assoc, ← sq, hu_sq, mul_one]))
                  · exact Or.inl (by simpa [sq] using hxu_sq)
                inv_mem' := by
                  rintro a (rfl | rfl | rfl | rfl)
                  · exact Or.inl inv_one
                  · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_right (by simpa [sq] using hx_sq)))
                  · exact Or.inr (Or.inr (Or.inl
                      (inv_eq_of_mul_eq_one_right (by simpa [sq] using hu_sq))))
                  · exact Or.inr (Or.inr (Or.inr
                      (inv_eq_of_mul_eq_one_right (by simpa [sq] using hxu_sq)))) }
            have hle : K3 ≤ S4 := sup_le (Subgroup.zpowers_le.mpr (Or.inr (Or.inl rfl)))
              (Subgroup.zpowers_le.mpr (Or.inr (Or.inr (Or.inl rfl))))
            exact fun g hg ↦ hle hg
          have hK3_nn : ¬ K3.Normal := by
            refine (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
              ⟨fun hz_in ↦ ?_, fun hle ↦ hx_not_c (hle (le_sup_left (α := Subgroup G)
                (Subgroup.mem_zpowers x)))⟩
            rcases hK3_mem z hz_in with h | h | h | h
            · exact hz_ne1 h
            · exact hx_not_c (h ▸ hz_center)
            · exact hu_not_z (h ▸ Subgroup.mem_zpowers z)
            · exact hz_ne1 (hxu_comm_y.symm.trans (by
                rw [← h, commutatorElement_eq_one_iff_commute.mpr
                  (Subgroup.mem_center_iff.mp hz_center y)]))
          have hneq_x_xu :
              Subgroup.zpowers x ⊔ commutator G ≠ Subgroup.zpowers (x * u) ⊔ commutator G := by
            intro h
            have hmem : x * u ∈ (Subgroup.zpowers x : Set G) * (Subgroup.zpowers z : Set G) := by
              rw [← Subgroup.mul_normal, ← hcomm]
              exact h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _)
            rcases Set.mem_mul.mp hmem with ⟨a, ha, b, hb, hab⟩
            by_cases ha1 : a = 1
            · rw [ha1, one_mul] at hab
              exact hz_ne1 (hxu_comm_y.symm.trans (by
                rw [← hab, commutatorElement_eq_one_iff_commute.mpr
                  (Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hz_center) hb) y)]))
            · rw [eq_of_mem_zpowers_ord_two hx_ord ha ha1] at hab
              exact hu_not_z ((mul_left_cancel hab.symm) ▸ hb)
          have hcard_zsup : ∀ a : G, orderOf a = 2 → z ∉ Subgroup.zpowers a →
              Nat.card (Subgroup.zpowers a ⊔ commutator G : Subgroup G) = 4 := fun a ha hza ↦ by
            have hinf : Subgroup.zpowers a ⊓ commutator G = ⊥ := by
              rw [hcomm]; by_contra hne
              have hdvd : Nat.card (Subgroup.zpowers a ⊓ Subgroup.zpowers z : Subgroup G) ∣ 2 := by
                have h2 := Subgroup.card_dvd_of_le
                  (inf_le_right : Subgroup.zpowers a ⊓ Subgroup.zpowers z ≤ Subgroup.zpowers z)
                rwa [Nat.card_zpowers, hz_ord] at h2
              rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h2 | h2
              · exact hne ((Subgroup.eq_bot_iff_card _).mpr h2)
              · have heq : Subgroup.zpowers a ⊓ Subgroup.zpowers z = Subgroup.zpowers z :=
                  Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h2, Nat.card_zpowers, hz_ord])
                exact hza (heq ▸ Subgroup.mem_zpowers z).1
            have h1 := card_sup_mul_card_inf_of_normal (commutator G) (Subgroup.zpowers a)
            rw [sup_comm, inf_comm, hinf, Subgroup.card_bot, mul_one,
              Nat.card_zpowers, ha, hc] at h1
            exact h1
          have hcard_xZ : Nat.card (Subgroup.zpowers x ⊔ commutator G : Subgroup G) = 4 :=
            hcard_zsup x hx_ord hz_not_x
          have hcard_xuZ : Nat.card (Subgroup.zpowers (x * u) ⊔ commutator G : Subgroup G) = 4 :=
            hcard_zsup (x * u)
              (orderOf_eq_prime hxu_sq (fun h1 ↦ hz_ne1 (hxu_comm_y.symm.trans (by rw [h1]; simp))))
              ((not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mp hxu_nn).1
          have hcard_K3Z_gt : 4 < Nat.card (K3 ⊔ commutator G : Subgroup G) := by
            have hlt : Subgroup.zpowers x ⊔ commutator G < K3 ⊔ commutator G := by
              refine lt_of_le_of_ne (sup_le_sup_right le_sup_left _) fun hEq ↦ ?_
              have hu_mem : u ∈ (Subgroup.zpowers x : Set G) * (Subgroup.zpowers z : Set G) := by
                rw [← Subgroup.mul_normal, ← hcomm]
                exact hEq ▸ le_sup_left (α := Subgroup G) (le_sup_right (α := Subgroup G)
                  (Subgroup.mem_zpowers u))
              rcases Set.mem_mul.mp hu_mem with ⟨a, ha, b, hb, hab⟩
              by_cases ha1 : a = 1
              · rw [ha1, one_mul] at hab; exact hu_not_z (hab ▸ hb)
              · rw [eq_of_mem_zpowers_ord_two hx_ord ha ha1] at hab
                have h1 : ⁅y, u⁆ = ⁅y, x * b⁆ := congrArg (⁅y, ·⁆) hab.symm
                rw [commutatorElement_eq_one_iff_commute.mpr huy.symm, comm_mul_right hcz, hyx_z,
                  commutatorElement_eq_one_iff_commute.mpr
                    (Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hz_center) hb) y),
                  mul_one] at h1
                exact hz_ne1 h1.symm
            rw [← hcard_xZ]; exact card_lt_of_lt hlt
          exact hkill3 _ _ _ hx_nn hxu_nn hK3_nn hneq_x_xu
            (fun h ↦ by rw [← h, hcard_xZ] at hcard_K3Z_gt; omega)
            (fun h ↦ by rw [← h, hcard_xuZ] at hcard_K3Z_gt; omega)
    · have hz_not_xy : z ∉ Subgroup.zpowers (x * y) := by
        refine not_mem_zpowers_of_pow_pred_not_mem Nat.prime_two hf_pos ?_ ?_ hz_ord
        · rw [mul_pow_two_pow_of_ge_two hcz hc2 _ _ hf_ge2,
            orderOf_dvd_iff_pow_eq_one.mp (by rw [hx_ord]; exact dvd_pow_self 2 (by omega)),
            one_mul, ← hf_ord, pow_orderOf_eq_one]
        · by_cases hf2 : f = 2
          · rw [hf2, show 2 - 1 = 1 by rfl, pow_one, mul_sq_of_commutator_card_two hcz,
              hyx_z, hx_sq, one_mul]
            intro hmem
            have hy2_in : y ^ 2 ∈ Subgroup.zpowers z := by
              have h1 : y ^ 2 = z⁻¹ * (z * y ^ 2) := by group
              exact h1 ▸ mul_mem (inv_mem (Subgroup.mem_zpowers z)) hmem
            exact pow_pred_not_mem_zpowers Nat.prime_two hf_pos hf_ord hz_ord hz_mem_y
              (by simpa [hf2] using hy2_in)
          · rw [mul_pow_two_pow_of_ge_two hcz hc2 _ _ (by omega),
              orderOf_dvd_iff_pow_eq_one.mp (by rw [hx_ord]; exact dvd_pow_self 2 (by omega)),
              one_mul]
            exact pow_pred_not_mem_zpowers Nat.prime_two hf_pos hf_ord hz_ord hz_mem_y
      exact two_kill_pair_prod hcomm hcz hz_ord hkill3 hxy hz_not_x hz_mem_y hz_not_xy

/-- Case E2 ($e = 2$, `orderOf x = 4`): classifies `G` as Family (6) or Family (8). -/
private lemma mousavi_commutator_two_ord_four [Finite G] (hG : IsPGroup 2 G)
    {z x y : G} (hcomm : commutator G = Subgroup.zpowers z)
    (hcz : commutator G ≤ Subgroup.center G) (hz_ord : orderOf z = 2)
    (hz_center : z ∈ Subgroup.center G) (hc2 : ∀ a b : G, ⁅a, b⁆ ^ 2 = 1)
    (hsq_center : ∀ a : G, a ^ 2 ∈ Subgroup.center G)
    (hcomm_eq_z : ∀ a b : G, ¬ Commute a b → ⁅a, b⁆ = z)
    (hkill3 : ∀ K₁ K₂ K₃ : Subgroup G, ¬ K₁.Normal → ¬ K₂.Normal → ¬ K₃.Normal →
      K₁ ⊔ commutator G ≠ K₂ ⊔ commutator G →
      K₁ ⊔ commutator G ≠ K₃ ⊔ commutator G →
      K₂ ⊔ commutator G ≠ K₃ ⊔ commutator G → False)
    (hsq_eq_one_center : ∀ g : G, g ^ 2 = 1 → g ∈ Subgroup.center G)
    (hx_nn : ¬ (Subgroup.zpowers x).Normal) (hz_not_x : z ∉ Subgroup.zpowers x)
    (hx_ord : orderOf x = 4)
    (hxy : ¬ Commute x y) {f : ℕ} (hf_pos : 1 ≤ f) (hf_ord : orderOf y = 2 ^ f)
    (hy_min : ∀ b : G, ¬ Commute x b → orderOf y ≤ orderOf b) :
    Nonempty (G ≃* SplitMetacyclicGroup 4 4 (-1 : (ZMod 4)ˣ) (by decide)) ∨
    ∃ (n : ℕ) (_ : 3 ≤ n) (u : (ZMod (2 ^ n))ˣ)
      (_ : (u : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1)) (hu : u ^ 4 = 1),
      Nonempty (G ≃* SplitMetacyclicGroup (2 ^ n) 4 u hu) := by
  have hz_sq : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
  have hz_ne1 : z ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hz_ord; omega
  have hz_norm : (Subgroup.zpowers z).Normal := hcomm ▸ inferInstance
  have hx4 : x ^ 4 = 1 := hx_ord ▸ pow_orderOf_eq_one x
  have hx2_not_z : x ^ 2 ∉ Subgroup.zpowers z := by
    simpa using pow_pred_not_mem_zpowers Nat.prime_two (by decide : 1 ≤ 2)
      (by simpa using hx_ord) hz_ord hz_not_x
  have hx2_sq : (x ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hx4
  have hf_ge2 : 2 ≤ f := by
    by_contra hlt; have hf1 : f = 1 := by omega
    rw [hf1, pow_one] at hf_ord
    exact hxy (Subgroup.mem_center_iff.mp (hsq_eq_one_center y (hf_ord ▸ pow_orderOf_eq_one y)) x)
  have hex_y1 : ∃ y₁ : G, ¬ Commute x y₁ ∧ z ∈ Subgroup.zpowers y₁ ∧
      ∀ b : G, ¬ Commute x b → orderOf y₁ ≤ orderOf b := by
    by_cases hz_mem_y : z ∈ Subgroup.zpowers y
    · exact ⟨y, hxy, hz_mem_y, hy_min⟩
    · by_cases hf2 : f = 2
      · have hy_ord : orderOf y = 4 := by rw [hf_ord, hf2]; decide
        have hy4 : y ^ 4 = 1 := hy_ord ▸ pow_orderOf_eq_one y
        have hxy_nc : ¬ Commute x (x * y) := fun hc' ↦ hxy <| by
          have hy_eq : y = x⁻¹ * (x * y) := by group
          exact hy_eq ▸ (Commute.refl x).inv_right.mul_right hc'
        by_cases hxy_eq_z : (x * y) ^ 2 = z
        · refine ⟨x * y, hxy_nc, hxy_eq_z ▸ pow_mem (Subgroup.mem_zpowers _) 2, fun b hb ↦ ?_⟩
          have hxy_ord : orderOf (x * y) = 4 := by
            have h4 : (x * y) ^ 2 ^ 2 = 1 := by
              rw [show (2 ^ 2 : ℕ) = 2 * 2 by decide, pow_mul, hxy_eq_z, hz_sq]
            obtain ⟨k, hk2, hk⟩ :=
              (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h4)
            have hkeq : k = 2 := by
              by_contra hne
              have h2 : (x * y) ^ 2 = 1 :=
                orderOf_dvd_iff_pow_eq_one.mp
                  (hk ▸ show 2 ^ k ∣ 2 ^ 1 from Nat.pow_dvd_pow 2 (by omega))
              exact hz_ne1 (hxy_eq_z.symm.trans h2)
            rw [hk, hkeq]; decide
          rw [hxy_ord, ← hy_ord]; exact hy_min b hb
        · exfalso
          have hxy_sq_ne1 : (x * y) ^ 2 ≠ 1 := fun h1 ↦
            hxy_nc (Subgroup.mem_center_iff.mp (hsq_eq_one_center (x * y) h1) x)
          have hxy_sq_not_z : (x * y) ^ 2 ∉ Subgroup.zpowers z := fun hmem ↦
            hxy_eq_z (eq_of_mem_zpowers_ord_two hz_ord hmem hxy_sq_ne1)
          have hz_not_xy : z ∉ Subgroup.zpowers (x * y) :=
            not_mem_zpowers_of_pow_pred_not_mem Nat.prime_two (by decide : 1 ≤ 2)
              (by rw [show 2 ^ 2 = 4 by decide, mul_pow_four_of_commutator_card_two hcz hc2,
                hx4, hy4, mul_one])
              (by simpa using hxy_sq_not_z) hz_ord
          exact two_kill_pair_prod hcomm hcz hz_ord hkill3 hxy hz_not_x hz_mem_y hz_not_xy
      · exfalso
        have hf_ge3 : 3 ≤ f := by omega
        have hz_not_xy : z ∉ Subgroup.zpowers (x * y) := by
          refine not_mem_zpowers_of_pow_pred_not_mem Nat.prime_two hf_pos ?_ ?_ hz_ord
          · rw [mul_pow_two_pow_of_ge_two hcz hc2 _ _ (by omega),
              orderOf_dvd_iff_pow_eq_one.mp
                (by rw [hx_ord]; exact Nat.pow_dvd_pow 2 (by omega : 2 ≤ f)),
              one_mul, ← hf_ord, pow_orderOf_eq_one]
          · rw [mul_pow_two_pow_of_ge_two hcz hc2 _ _ (by omega),
              orderOf_dvd_iff_pow_eq_one.mp
                (by rw [hx_ord]; exact Nat.pow_dvd_pow 2 (by omega : 2 ≤ f - 1)),
              one_mul]
            exact pow_pred_not_mem_zpowers Nat.prime_two hf_pos hf_ord hz_ord hz_mem_y
        exact two_kill_pair_prod hcomm hcz hz_ord hkill3 hxy hz_not_x hz_mem_y hz_not_xy
  obtain ⟨y₁, hxy₁, hz_mem_y₁, hy₁_min⟩ := hex_y1
  obtain ⟨f₁, hf₁_ord⟩ := (IsPGroup.iff_orderOf.mp hG) y₁
  have hf₁_ge2 : 2 ≤ f₁ := by
    by_contra hlt; have hf₁_le1 : f₁ ≤ 1 := by omega
    have hy₁_sq : y₁ ^ 2 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hf₁_ord ▸ show 2 ^ f₁ ∣ 2 ^ 1 from Nat.pow_dvd_pow 2 hf₁_le1)
    exact hxy₁ (Subgroup.mem_center_iff.mp (hsq_eq_one_center y₁ hy₁_sq) x)
  have hy₁p_eq_z : y₁ ^ (2 ^ (f₁ - 1)) = z := two_pow_pred_eq_z (by omega) hf₁_ord hz_ord hz_mem_y₁
  have hy₁x_z : ⁅y₁, x⁆ = z := hcomm_eq_z y₁ x (fun h ↦ hxy₁ h.symm)
  let M : Subgroup G := Subgroup.zpowers x ⊔ Subgroup.zpowers y₁
  have hdisj : Subgroup.zpowers y₁ ⊓ Subgroup.zpowers x = ⊥ := by
    by_contra hne
    have h2dvd : 2 ^ 1 ∣ Nat.card (Subgroup.zpowers y₁ ⊓ Subgroup.zpowers x : Subgroup G) := by
      rw [pow_one]
      exact (hG.to_subgroup _).card_eq_or_dvd.resolve_left
        ((Subgroup.one_lt_card_iff_ne_bot _).mpr hne).ne'
    obtain ⟨L, hL_card, hL_le⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two
      (Subgroup.zpowers y₁ ⊓ Subgroup.zpowers x) h2dvd
    have hL_le_y : L ≤ Subgroup.zpowers y₁ := hL_le.trans inf_le_left
    have hz_le_y : Subgroup.zpowers z ≤ Subgroup.zpowers y₁ := Subgroup.zpowers_le.mpr hz_mem_y₁
    have heq_sub : L.subgroupOf (Subgroup.zpowers y₁) =
        (Subgroup.zpowers z).subgroupOf (Subgroup.zpowers y₁) := by
      rw [IsCyclic.subgroup_eq_iff_card_eq,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hL_le_y).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hz_le_y).toEquiv,
        hL_card, pow_one, Nat.card_zpowers, hz_ord]
    have hmap := congrArg (Subgroup.map (Subgroup.zpowers y₁).subtype) heq_sub
    rw [Subgroup.map_subgroupOf_eq_of_le hL_le_y, Subgroup.map_subgroupOf_eq_of_le hz_le_y] at hmap
    exact hz_not_x ((hL_le.trans inf_le_right) (hmap.symm ▸ Subgroup.mem_zpowers z))
  by_cases hM_top : M = ⊤
  · have hzy₁_norm : (Subgroup.zpowers y₁).Normal :=
      Subgroup.Normal.of_commutator_le (G := G)
        (by rw [hcomm]; exact Subgroup.zpowers_le.mpr hz_mem_y₁)
    have hG_card : Nat.card G = 2 ^ f₁ * 4 := by
      have h1 := card_sup_mul_card_inf_of_normal (Subgroup.zpowers y₁) (Subgroup.zpowers x)
      rw [sup_comm, show Subgroup.zpowers x ⊔ Subgroup.zpowers y₁ = ⊤ from hM_top,
        Subgroup.card_top, hdisj, Subgroup.card_bot, mul_one,
        Nat.card_zpowers, Nat.card_zpowers, hf₁_ord, hx_ord] at h1
      exact h1
    have hconj : x * y₁ * x⁻¹ = y₁ ^ ((1 + 2 ^ (f₁ - 1) : ℕ) : ℤ) := by
      have h1 : x * y₁ * x⁻¹ = ⁅x, y₁⁆ * y₁ := by rw [commutatorElement_def]; group
      rw [h1, hcomm_eq_z x y₁ hxy₁, ← hy₁p_eq_z, ← pow_succ,
        show 2 ^ (f₁ - 1) + 1 = 1 + 2 ^ (f₁ - 1) by omega, zpow_natCast]
    by_cases hf₁2 : f₁ = 2
    · left
      let eM : SplitMetacyclicGroup 4 4 (-1 : (ZMod 4)ˣ) (by decide) ≃* G :=
        SplitMetacyclicGroup.mulEquivOfOrder (by decide) (by decide) (by decide)
          (a := y₁) (b := x) (by rw [hf₁_ord, hf₁2]; decide) hx_ord
          (by rw [hconj, hf₁2]; rfl) hdisj (by rw [hG_card, hf₁2]; decide)
      exact ⟨eM.symm⟩
    · right
      have hf₁_ge3 : 3 ≤ f₁ := by omega
      have h2m0 : (2 : ZMod (2 ^ f₁)) * (2 : ZMod (2 ^ f₁)) ^ (f₁ - 1) = 0 := by
        rw [← pow_succ', show f₁ - 1 + 1 = f₁ by omega]
        exact_mod_cast ZMod.natCast_self (2 ^ f₁)
      have hsq0 : ((2 : ZMod (2 ^ f₁)) ^ (f₁ - 1)) ^ 2 = 0 := by
        rw [← pow_mul]
        exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 (by omega))
      let u : (ZMod (2 ^ f₁))ˣ :=
        { val := 1 + (2 : ZMod (2 ^ f₁)) ^ (f₁ - 1)
          inv := 1 + (2 : ZMod (2 ^ f₁)) ^ (f₁ - 1)
          val_inv := by linear_combination h2m0 + hsq0
          inv_val := by linear_combination h2m0 + hsq0 }
      have hu_val : (u : ZMod (2 ^ f₁)) = 1 + (2 : ZMod (2 ^ f₁)) ^ (f₁ - 1) := rfl
      have hu4 : u ^ 4 = 1 := by
        have hu2 : u ^ 2 = 1 := Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_one, hu_val]; linear_combination h2m0 + hsq0)
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu2, one_pow]
      have hcast : (ZMod.cast (u : ZMod (2 ^ f₁)) : ℤ) = ((1 + 2 ^ (f₁ - 1) : ℕ) : ℤ) := by
        have hlt : 1 + 2 ^ (f₁ - 1) < 2 ^ f₁ := by
          have h2 : 2 * 2 ^ (f₁ - 1) = 2 ^ f₁ := by rw [← pow_succ', show f₁ - 1 + 1 = f₁ by omega]
          have hpos : 1 < 2 ^ (f₁ - 1) := one_lt_pow₀ (by decide) (by omega)
          omega
        have hval : (u : ZMod (2 ^ f₁)).val = 1 + 2 ^ (f₁ - 1) := by
          have hcoe : (u : ZMod (2 ^ f₁)) = ((1 + 2 ^ (f₁ - 1) : ℕ) : ZMod (2 ^ f₁)) := by
            rw [hu_val]; push_cast; rfl
          rw [hcoe, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [ZMod.cast_eq_val, hval]
      let eM : SplitMetacyclicGroup (2 ^ f₁) 4 u hu4 ≃* G :=
        SplitMetacyclicGroup.mulEquivOfOrder (pow_ne_zero _ (by decide)) (by decide) hu4
          (a := y₁) (b := x) hf₁_ord hx_ord (by rw [hconj, hcast]) hdisj hG_card
      exact ⟨f₁, hf₁_ge3, u, hu_val, hu4, ⟨eM.symm⟩⟩
  · exfalso
    have hM_lt : M < ⊤ := lt_of_le_of_ne le_top hM_top
    let g₂ : G := y₁ ^ (2 ^ (f₁ - 2)) * x
    have hg₂_sq : g₂ ^ 2 = x ^ 2 ∨ g₂ ^ 2 = z * x ^ 2 := by
      dsimp only [g₂]
      by_cases hf₁2 : f₁ = 2
      · left
        rw [hf₁2, Nat.sub_self, pow_zero, pow_one, mul_sq_of_commutator_card_two hcz,
          hcomm_eq_z x y₁ hxy₁]
        have hy₁_sq : y₁ ^ 2 = z := by simpa [hf₁2] using hy₁p_eq_z
        rw [hy₁_sq, ← mul_assoc, ← sq, hz_sq, one_mul]
      · right
        obtain ⟨t, ht⟩ := dvd_pow_self 2 (by omega : f₁ - 2 ≠ 0)
        have hy_c : y₁ ^ (2 ^ (f₁ - 2)) ∈ Subgroup.center G := by
          rw [ht, pow_mul]; exact pow_mem (hsq_center y₁) t
        have hc_yx : Commute (y₁ ^ (2 ^ (f₁ - 2))) x := (Subgroup.mem_center_iff.mp hy_c x).symm
        rw [hc_yx.mul_pow, ← pow_mul, ← pow_succ, show f₁ - 2 + 1 = f₁ - 1 by omega, hy₁p_eq_z]
    have hg₂_pow4 : g₂ ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      rcases hg₂_sq with h | h
      · rw [h, hx2_sq]
      · have hczx : Commute z (x ^ 2) := (Subgroup.mem_center_iff.mp hz_center _).symm
        rw [h, hczx.mul_pow, hz_sq, hx2_sq, mul_one]
    have hg₂_sq_not_z : g₂ ^ 2 ∉ Subgroup.zpowers z := by
      rcases hg₂_sq with h | h
      · exact h ▸ hx2_not_z
      · rw [h]; intro hm
        have hx2_in : x ^ 2 ∈ Subgroup.zpowers z := by
          have h1 : x ^ 2 = z⁻¹ * (z * x ^ 2) := by group
          exact h1 ▸ mul_mem (inv_mem (Subgroup.mem_zpowers z)) hm
        exact hx2_not_z hx2_in
    have hz_not_g₂ : z ∉ Subgroup.zpowers g₂ :=
      not_mem_zpowers_of_pow_pred_not_mem Nat.prime_two (by decide : 1 ≤ 2)
        (by simpa using hg₂_pow4) (by simpa using hg₂_sq_not_z) hz_ord
    have hg₂_comm_y₁ : ⁅y₁, g₂⁆ = z := by
      dsimp only [g₂]
      rw [comm_mul_right hcz, comm_pow_right hcz, commutatorElement_self, one_pow, one_mul, hy₁x_z]
    have hg₂_nn : ¬ (Subgroup.zpowers g₂).Normal :=
      (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
        ⟨hz_not_g₂, fun hle ↦ hz_ne1 (hg₂_comm_y₁.symm.trans
          (commutatorElement_eq_one_iff_commute.mpr
            (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers g₂)) y₁)))⟩
    have hneq_x_g₂ : Subgroup.zpowers x ⊔ commutator G ≠ Subgroup.zpowers g₂ ⊔ commutator G := by
      intro h
      have hmem : g₂ ∈ (Subgroup.zpowers x : Set G) * (Subgroup.zpowers z : Set G) := by
        rw [← Subgroup.mul_normal, ← hcomm]
        exact h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers g₂)
      rcases Set.mem_mul.mp hmem with ⟨_, ⟨m, rfl⟩, _, ⟨r, rfl⟩, heq⟩
      dsimp only at heq
      have hy_eq : y₁ ^ (2 ^ (f₁ - 2)) = x ^ (m - 1) * z ^ r := by
        have h1 := congrArg (fun g ↦ g * x⁻¹) heq
        dsimp only [g₂] at h1
        have hcx : Commute (z ^ r) x⁻¹ :=
          (show Commute z x⁻¹ from (Subgroup.mem_center_iff.mp hz_center _).symm).zpow_left r
        rw [mul_inv_cancel_right, mul_assoc, hcx.eq, ← mul_assoc, ← zpow_sub_one] at h1
        exact h1.symm
      have hsq := congrArg (fun g : G ↦ g ^ 2) hy_eq
      have h1 : (y₁ ^ (2 ^ (f₁ - 2))) ^ 2 = z := by
        rw [← pow_mul, ← pow_succ, show f₁ - 2 + 1 = f₁ - 1 by omega, hy₁p_eq_z]
      have h2 : (x ^ (m - 1) * z ^ r) ^ 2 = (x ^ (m - 1)) ^ 2 := by
        have hc_xz : Commute (x ^ (m - 1)) (z ^ r) :=
          (show Commute _ z from Subgroup.mem_center_iff.mp hz_center _).zpow_right r
        rw [hc_xz.mul_pow, ← zpow_natCast (z ^ r), ← zpow_mul, mul_comm r, zpow_mul, zpow_natCast,
          hz_sq, one_zpow, mul_one]
      rw [h1, h2] at hsq
      exact hz_not_x (hsq ▸ pow_mem (Subgroup.zpow_mem_zpowers x (m - 1)) 2)
    classical
    let _ := Fintype.ofFinite G
    let C : Subgroup G := Subgroup.centralizer (M : Set G)
    let Sw : Finset G := Finset.univ.filter fun w ↦ w ∈ C ∧ w ∉ M
    have hSw_ne : Sw.Nonempty := by
      obtain ⟨w, hwC, hwM⟩ := exists_centralizer_not_mem_of_lt Nat.prime_two hcomm hcz hz_ord
        hxy₁ hM_lt
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwC, hwM⟩⟩
    obtain ⟨w, hw_mem, hw_min⟩ := Sw.exists_min_image orderOf hSw_ne
    have ⟨hwC, hwM⟩ := (Finset.mem_filter.mp hw_mem).2
    have hwx : Commute w x :=
      (Subgroup.mem_centralizer_iff.mp hwC x (le_sup_left (α := Subgroup G)
        (Subgroup.mem_zpowers x))).symm
    have hwy₁ : Commute w y₁ :=
      (Subgroup.mem_centralizer_iff.mp hwC y₁ (le_sup_right (α := Subgroup G)
        (Subgroup.mem_zpowers y₁))).symm
    obtain ⟨d, hd_ord⟩ := (IsPGroup.iff_orderOf.mp hG) w
    have hd_pos : 1 ≤ d := by
      by_contra h0; have hd0 : d = 0 := by omega
      rw [hd0, pow_zero] at hd_ord; exact hwM (orderOf_eq_one_iff.mp hd_ord ▸ one_mem M)
    by_cases hd1 : d = 1
    · have hw_sq : w ^ 2 = 1 := by rw [← pow_one 2, ← hd1, ← hd_ord]; exact pow_orderOf_eq_one w
      have hxw_sq : (x * w) ^ 2 = x ^ 2 := by rw [hwx.symm.mul_pow, hw_sq, mul_one]
      have hxw_pow4 : (x * w) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hxw_sq, hx2_sq]
      have hz_not_xw : z ∉ Subgroup.zpowers (x * w) :=
        not_mem_zpowers_of_pow_pred_not_mem Nat.prime_two (by decide : 1 ≤ 2)
          (by simpa using hxw_pow4) (by simpa [hxw_sq] using hx2_not_z) hz_ord
      have hxw_comm_y₁ : ⁅y₁, x * w⁆ = z := by
        rw [comm_mul_right hcz, hy₁x_z, commutatorElement_eq_one_iff_commute.mpr hwy₁.symm, mul_one]
      have hxw_nn : ¬ (Subgroup.zpowers (x * w)).Normal :=
        (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
          ⟨hz_not_xw, fun hle ↦ hz_ne1 (hxw_comm_y₁.symm.trans
            (commutatorElement_eq_one_iff_commute.mpr
              (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers _)) y₁)))⟩
      have hZ_le_M : commutator G ≤ M := by
        rw [hcomm]; exact Subgroup.zpowers_le.mpr (le_sup_right (α := Subgroup G) hz_mem_y₁)
      have hH1_le_M : Subgroup.zpowers x ⊔ commutator G ≤ M := sup_le le_sup_left hZ_le_M
      have hH2_le_M : Subgroup.zpowers g₂ ⊔ commutator G ≤ M :=
        sup_le (Subgroup.zpowers_le.mpr (mul_mem
          (pow_mem (le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers y₁)) _)
          (le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers x)))) hZ_le_M
      have hxw_not_M : x * w ∉ M := fun hm ↦ hwM <| by
        have h1 : w = x⁻¹ * (x * w) := by group
        exact h1 ▸ mul_mem (inv_mem (le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers x))) hm
      exact hkill3 _ _ _ hx_nn hg₂_nn hxw_nn hneq_x_g₂
        (fun h ↦ hxw_not_M (hH1_le_M (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _))))
        (fun h ↦ hxw_not_M (hH2_le_M (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _))))
    · have hd_ge2 : 2 ≤ d := by omega
      let u : G := w ^ (2 ^ (d - 1))
      have hu_ord : orderOf u = 2 := by
        rw [orderOf_pow' w (pow_ne_zero _ (by decide)), hd_ord,
          Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
          Nat.pow_div (by omega) (by decide : 0 < 2), show d - (d - 1) = 1 by omega, pow_one]
      have hu_ne1 : u ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hu_ord; omega
      have hu_sq : u ^ 2 = 1 := hu_ord ▸ pow_orderOf_eq_one u
      have hu_in_M : u ∈ M := by
        by_contra huM
        have hle := hw_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_mem hwC _, huM⟩)
        rw [hd_ord, hu_ord] at hle
        have h4 : 4 ≤ 2 ^ d := calc
          4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_ge2
        omega
      have hu_cases : u = z ∨ u = x ^ 2 ∨ u = z * x ^ 2 := by
        have hzy₁_norm : (Subgroup.zpowers y₁).Normal :=
          Subgroup.Normal.of_commutator_le (G := G) (by
            rw [hcomm]; exact Subgroup.zpowers_le.mpr hz_mem_y₁)
        have hmem_mul : u ∈ (Subgroup.zpowers y₁ : Set G) * (Subgroup.zpowers x : Set G) := by
          rw [← Subgroup.normal_mul, sup_comm]; exact hu_in_M
        rcases Set.mem_mul.mp hmem_mul with ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩
        dsimp only at hab
        have hu_cx : ⁅u, x⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr (hwx.pow_left _)
        have hu_cy : ⁅y₁, u⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr (hwy₁.symm.pow_right _)
        rw [← hab, comm_mul_left hcz, comm_zpow_left hcz, comm_zpow_left hcz,
          commutatorElement_self, one_zpow, mul_one, hy₁x_z] at hu_cx
        rw [← hab, comm_mul_right hcz, comm_zpow_right hcz, comm_zpow_right hcz,
          commutatorElement_self, one_zpow, one_mul, hy₁x_z] at hu_cy
        obtain ⟨b', hb'⟩ := (show (2 : ℤ) ∣ b by
          simpa [hz_ord] using orderOf_dvd_iff_zpow_eq_one.mpr hu_cy)
        have hxb_cases : x ^ b = 1 ∨ x ^ b = x ^ 2 := by
          rw [hb', zpow_mul, zpow_two, ← sq]
          have hmod : (Int.toNat (b' % 2) : ℤ) = b' % 2 :=
            Int.toNat_of_nonneg (Int.emod_nonneg b' (by decide))
          have hval : (x ^ 2) ^ b' = (x ^ 2) ^ (Int.toNat (b' % 2)) := by
            rw [← zpow_natCast (x ^ 2), hmod]
            calc (x ^ 2) ^ b' = (x ^ 2) ^ (((2 : ℕ) : ℤ) * (b' / 2) + b' % 2) := by
                  congr 1; exact (Int.mul_ediv_add_emod b' 2).symm
              _ = (x ^ 2) ^ (b' % 2) := by
                  rw [zpow_add, zpow_mul, zpow_natCast, hx2_sq, one_zpow, one_mul]
          rw [hval]
          have hlt : Int.toNat (b' % 2) < 2 := by omega
          interval_cases Int.toNat (b' % 2)
          · left; simp
          · right; simp
        have hya_sq : (y₁ ^ a) ^ 2 = 1 := by
          have hc_ab : Commute (y₁ ^ a) (x ^ b) := by
            rw [hb', zpow_mul, zpow_two, ← sq]
            exact (show Commute (y₁ ^ a) (x ^ 2) from
              Subgroup.mem_center_iff.mp (hsq_center x) _).zpow_right b'
          have hxb_sq : (x ^ b) ^ 2 = 1 := by
            rcases hxb_cases with h | h <;> rw [h]
            · exact one_pow 2
            · exact hx2_sq
          have h1 := congrArg (fun g : G ↦ g ^ 2) hab
          rw [hc_ab.mul_pow, hxb_sq, mul_one, hu_sq] at h1; exact h1
        have hya_cases : y₁ ^ a = 1 ∨ y₁ ^ a = z := by
          by_cases h1 : y₁ ^ a = 1
          · exact Or.inl h1
          · right
            have hord2 : orderOf (y₁ ^ a) = 2 := orderOf_eq_prime hya_sq h1
            have hle1 : Subgroup.zpowers (y₁ ^ a) ≤ Subgroup.zpowers y₁ :=
              Subgroup.zpowers_le.mpr (Subgroup.zpow_mem_zpowers y₁ a)
            have hle2 : Subgroup.zpowers z ≤ Subgroup.zpowers y₁ :=
              Subgroup.zpowers_le.mpr hz_mem_y₁
            have heq_sub : (Subgroup.zpowers (y₁ ^ a)).subgroupOf (Subgroup.zpowers y₁) =
                (Subgroup.zpowers z).subgroupOf (Subgroup.zpowers y₁) := by
              rw [IsCyclic.subgroup_eq_iff_card_eq,
                Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle1).toEquiv,
                Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle2).toEquiv,
                Nat.card_zpowers, Nat.card_zpowers, hord2, hz_ord]
            have hmap := congrArg (Subgroup.map (Subgroup.zpowers y₁).subtype) heq_sub
            rw [Subgroup.map_subgroupOf_eq_of_le hle1,
              Subgroup.map_subgroupOf_eq_of_le hle2] at hmap
            exact eq_of_mem_zpowers_ord_two hz_ord (hmap ▸ Subgroup.mem_zpowers _) h1
        rcases hya_cases with h1 | h1 <;> rcases hxb_cases with h2 | h2
        · rw [h1, h2, mul_one] at hab; exact absurd hab.symm hu_ne1
        · rw [h1, h2, one_mul] at hab; exact Or.inr (Or.inl hab.symm)
        · rw [h1, h2, mul_one] at hab; exact Or.inl hab.symm
        · rw [h1, h2] at hab; exact Or.inr (Or.inr hab.symm)
      let v : G := w ^ (2 ^ (d - 2))
      have hv_sq : v ^ 2 = u := by
        dsimp only [v, u]; rw [← pow_mul, ← pow_succ, show d - 2 + 1 = d - 1 by omega]
      have hvx : Commute v x := hwx.pow_left _
      have hvy₁ : Commute v y₁ := hwy₁.pow_left _
      rcases hu_cases with hu_z | hu_x2 | hu_zx2
      · by_cases hdf : d < f₁
        · let y0 : G := y₁ ^ (2 ^ (f₁ - d))
          have hy0C : y0 ∈ C := by
            obtain ⟨t, ht⟩ := dvd_pow_self 2 (by omega : f₁ - d ≠ 0)
            have hy0_c : y0 ∈ Subgroup.center G := by
              rw [show y0 = (y₁ ^ 2) ^ t by dsimp only [y0]; rw [← pow_mul, ht]]
              exact pow_mem (hsq_center y₁) t
            exact fun m _ ↦ Subgroup.mem_center_iff.mp hy0_c m
          let w' : G := w * y0
          have hw'C : w' ∈ C := mul_mem hwC hy0C
          have hw'M : w' ∉ M := fun hm ↦ hwM <| by
            have h1 : w = w' * y0⁻¹ := by dsimp only [w']; group
            exact h1 ▸ mul_mem hm (inv_mem (pow_mem
              (le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers y₁)) _))
          have hw'_pow : w' ^ (2 ^ (d - 1)) = 1 := by
            have hwy0 : Commute w y0 := hwy₁.pow_right _
            rw [hwy0.mul_pow, show w ^ 2 ^ (d - 1) = z from hu_z,
              show y0 ^ 2 ^ (d - 1) = y₁ ^ (2 ^ (f₁ - 1)) by
                dsimp only [y0]; rw [← pow_mul, ← pow_add, show f₁ - d + (d - 1) = f₁ - 1 by omega],
              hy₁p_eq_z, ← sq, hz_sq]
          have hle := hw_min w' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'C, hw'M⟩)
          have hord_le : orderOf w' ≤ 2 ^ (d - 1) :=
            Nat.le_of_dvd (pow_pos (by decide) _) (orderOf_dvd_of_pow_eq_one hw'_pow)
          have hlt : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by decide) (by omega)
          rw [hd_ord] at hle; omega
        · let w0 : G := w ^ (2 ^ (d - f₁))
          let y' : G := y₁ * w0
          have hxy' : ¬ Commute x y' := fun hc' ↦ hxy₁ <| by
            have hy_eq : y₁ = y' * w0⁻¹ := by dsimp only [y']; group
            exact hy_eq ▸ hc'.mul_right (hwx.symm.pow_right _).inv_right
          have hy'_pow : y' ^ (2 ^ (f₁ - 1)) = 1 := by
            have hyw0 : Commute y₁ w0 := hwy₁.symm.pow_right _
            rw [hyw0.mul_pow, hy₁p_eq_z,
              show w0 ^ 2 ^ (f₁ - 1) = w ^ (2 ^ (d - 1)) by
                dsimp only [w0]; rw [← pow_mul, ← pow_add, show d - f₁ + (f₁ - 1) = d - 1 by omega],
              show w ^ 2 ^ (d - 1) = z from hu_z, ← sq, hz_sq]
          have hle := hy₁_min y' hxy'
          have hord_le : orderOf y' ≤ 2 ^ (f₁ - 1) :=
            Nat.le_of_dvd (pow_pos (by decide) _) (orderOf_dvd_of_pow_eq_one hy'_pow)
          have hlt : 2 ^ (f₁ - 1) < 2 ^ f₁ := Nat.pow_lt_pow_right (by decide) (by omega)
          rw [hf₁_ord] at hle; omega
      · have hxv_sq : (x * v) ^ 2 = 1 := by rw [hvx.symm.mul_pow, hv_sq, hu_x2, ← sq, hx2_sq]
        have hxv_c := hsq_eq_one_center (x * v) hxv_sq
        have h1 : ⁅y₁, x * v⁆ = 1 :=
          commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hxv_c y₁)
        rw [comm_mul_right hcz, hy₁x_z, commutatorElement_eq_one_iff_commute.mpr hvy₁.symm,
          mul_one] at h1
        exact hz_ne1 h1
      · rcases hg₂_sq with hg₂_x2 | hg₂_zx2
        · have hf₁2 : f₁ = 2 := by
            by_contra hne
            obtain ⟨t, ht⟩ := dvd_pow_self 2 (by omega : f₁ - 2 ≠ 0)
            have hy_c : y₁ ^ (2 ^ (f₁ - 2)) ∈ Subgroup.center G := by
              rw [ht, pow_mul]; exact pow_mem (hsq_center y₁) t
            have hc_yx : Commute (y₁ ^ (2 ^ (f₁ - 2))) x := (Subgroup.mem_center_iff.mp hy_c x).symm
            have h2 : g₂ ^ 2 = z * x ^ 2 := by
              dsimp only [g₂]
              rw [hc_yx.mul_pow, ← pow_mul, ← pow_succ, show f₁ - 2 + 1 = f₁ - 1 by omega,
                hy₁p_eq_z]
            exact hz_ne1 (mul_right_cancel (h2.symm.trans (hg₂_x2.trans (one_mul _).symm)))
          have hy₁_sq : y₁ ^ 2 = z := by simpa [hf₁2] using hy₁p_eq_z
          let g₃ : G := y₁ * v
          have hg₃_sq : g₃ ^ 2 = x ^ 2 := by
            dsimp only [g₃]
            rw [hvy₁.symm.mul_pow, hy₁_sq, hv_sq, hu_zx2, ← mul_assoc, ← sq, hz_sq, one_mul]
          have hg₃_pow4 : g₃ ^ 4 = 1 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hg₃_sq, hx2_sq]
          have hz_not_g₃ : z ∉ Subgroup.zpowers g₃ :=
            not_mem_zpowers_of_pow_pred_not_mem Nat.prime_two (by decide : 1 ≤ 2)
              (by simpa using hg₃_pow4) (by simpa [hg₃_sq] using hx2_not_z) hz_ord
          have hg₃_comm_x : ⁅x, g₃⁆ = z := by
            dsimp only [g₃]
            rw [comm_mul_right hcz, hcomm_eq_z x y₁ hxy₁,
              commutatorElement_eq_one_iff_commute.mpr hvx.symm, mul_one]
          have hg₃_comm_y₁ : ⁅y₁, g₃⁆ = 1 := by
            dsimp only [g₃]
            rw [comm_mul_right hcz, commutatorElement_self, one_mul,
              commutatorElement_eq_one_iff_commute.mpr hvy₁.symm]
          have hg₃_nn : ¬ (Subgroup.zpowers g₃).Normal :=
            (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
              ⟨hz_not_g₃, fun hle ↦ hz_ne1 (hg₃_comm_x.symm.trans
                (commutatorElement_eq_one_iff_commute.mpr
                  (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers g₃)) x)))⟩
          have hkill_g₃_mem : ∀ a : G, ⁅y₁, a⁆ = z →
              Subgroup.zpowers a ⊔ commutator G ≠ Subgroup.zpowers g₃ ⊔ commutator G := by
            intro a ha hEq
            have hmem : g₃ ∈ (Subgroup.zpowers a : Set G) * (Subgroup.zpowers z : Set G) := by
              rw [← Subgroup.mul_normal, ← hcomm]
              exact hEq ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers g₃)
            rcases Set.mem_mul.mp hmem with ⟨_, ⟨m, rfl⟩, _, ⟨r, rfl⟩, heq⟩
            dsimp only at heq
            have h1 : ⁅y₁, g₃⁆ = ⁅y₁, a ^ m * z ^ r⁆ := congrArg (⁅y₁, ·⁆) heq.symm
            have hzy1 : ⁅y₁, z⁆ = 1 :=
              commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hz_center y₁)
            rw [hg₃_comm_y₁, comm_mul_right hcz, comm_zpow_right hcz, comm_zpow_right hcz, ha,
              hzy1, one_zpow, mul_one] at h1
            obtain ⟨t, ht⟩ := (show (2 : ℤ) ∣ m by
              simpa [hz_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h1.symm)
            have hg₃_c : g₃ ∈ Subgroup.center G := by
              rw [← heq, ht, zpow_mul, zpow_two, ← sq]
              exact mul_mem (zpow_mem (hsq_center a) t) (zpow_mem hz_center r)
            exact hz_ne1 (hg₃_comm_x.symm.trans (commutatorElement_eq_one_iff_commute.mpr
              (Subgroup.mem_center_iff.mp hg₃_c x)))
          exact hkill3 _ _ _ hx_nn hg₂_nn hg₃_nn hneq_x_g₂
            (hkill_g₃_mem x hy₁x_z) (hkill_g₃_mem g₂ hg₂_comm_y₁)
        · have hvg₂ : Commute g₂ v := (hvy₁.symm.pow_left _).mul_left hvx.symm
          have hczx : Commute z (x ^ 2) := (Subgroup.mem_center_iff.mp hz_center _).symm
          have hg₂v_sq : (g₂ * v) ^ 2 = 1 := by
            rw [hvg₂.mul_pow, hg₂_zx2, hv_sq, hu_zx2, ← sq, hczx.mul_pow, hz_sq, hx2_sq, mul_one]
          have hg₂v_c := hsq_eq_one_center (g₂ * v) hg₂v_sq
          have h1 : ⁅y₁, g₂ * v⁆ = 1 :=
            commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hg₂v_c y₁)
          rw [comm_mul_right hcz, hg₂_comm_y₁,
            commutatorElement_eq_one_iff_commute.mpr hvy₁.symm, mul_one] at h1
          exact hz_ne1 h1

/-- Case E3 ($e \ge 3$, `orderOf x = 2 ^ e ≥ 8`): always impossible for $\gamma(G) = 2$. -/
private lemma mousavi_commutator_two_ord_ge_eight [Finite G] (hG : IsPGroup 2 G)
    {z x y : G} (hcomm : commutator G = Subgroup.zpowers z)
    (hcz : commutator G ≤ Subgroup.center G) (hz_ord : orderOf z = 2)
    (hz_center : z ∈ Subgroup.center G) (hc2 : ∀ a b : G, ⁅a, b⁆ ^ 2 = 1)
    (hsq_center : ∀ a : G, a ^ 2 ∈ Subgroup.center G)
    (hcomm_eq_z : ∀ a b : G, ¬ Commute a b → ⁅a, b⁆ = z)
    (hkill3 : ∀ K₁ K₂ K₃ : Subgroup G, ¬ K₁.Normal → ¬ K₂.Normal → ¬ K₃.Normal →
      K₁ ⊔ commutator G ≠ K₂ ⊔ commutator G →
      K₁ ⊔ commutator G ≠ K₃ ⊔ commutator G →
      K₂ ⊔ commutator G ≠ K₃ ⊔ commutator G → False)
    (hsq_eq_one_center : ∀ g : G, g ^ 2 = 1 → g ∈ Subgroup.center G)
    (hx_min : ∀ a : G, ¬ (Subgroup.zpowers a).Normal → orderOf x ≤ orderOf a)
    (hz_not_x : z ∉ Subgroup.zpowers x)
    {e : ℕ} (he_ge3 : 3 ≤ e) (he_ord : orderOf x = 2 ^ e) (hxy : ¬ Commute x y) : False := by
  have hz_sq : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
  have hz_ne1 : z ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hz_ord; omega
  have hz_norm : (Subgroup.zpowers z).Normal := hcomm ▸ inferInstance
  have hex_y1 : ∃ y₁ : G, ¬ Commute x y₁ ∧ z ∈ Subgroup.zpowers y₁ := by
    by_cases hz_mem_y : z ∈ Subgroup.zpowers y
    · exact ⟨y, hxy, hz_mem_y⟩
    · have hxy_nc : ¬ Commute x (x * y) := fun hc' ↦ hxy <| by
        have hy_eq : y = x⁻¹ * (x * y) := by group
        exact hy_eq ▸ (Commute.refl x).inv_right.mul_right hc'
      by_cases hz_mem_xy : z ∈ Subgroup.zpowers (x * y)
      · exact ⟨x * y, hxy_nc, hz_mem_xy⟩
      · exact absurd (two_kill_pair_prod hcomm hcz hz_ord hkill3 hxy hz_not_x hz_mem_y hz_mem_xy) id
  obtain ⟨y₁, hxy₁, hz_mem_y₁⟩ := hex_y1
  obtain ⟨f₁, hf₁_ord⟩ := (IsPGroup.iff_orderOf.mp hG) y₁
  have hf₁_ge2 : 2 ≤ f₁ := by
    by_contra hlt; have hf₁_le1 : f₁ ≤ 1 := by omega
    have hy₁_sq : y₁ ^ 2 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hf₁_ord ▸ show 2 ^ f₁ ∣ 2 ^ 1 from Nat.pow_dvd_pow 2 hf₁_le1)
    exact hxy₁ (Subgroup.mem_center_iff.mp (hsq_eq_one_center y₁ hy₁_sq) x)
  have hy₁p_eq_z : y₁ ^ (2 ^ (f₁ - 1)) = z := two_pow_pred_eq_z (by omega) hf₁_ord hz_ord hz_mem_y₁
  have hy₁x_z : ⁅y₁, x⁆ = z := hcomm_eq_z y₁ x (fun h ↦ hxy₁ h.symm)
  by_cases hf₁2 : f₁ = 2
  · have hy₁_sq : y₁ ^ 2 = z := by simpa [hf₁2] using hy₁p_eq_z
    let w : G := y₁ * x ^ 2
    have hwx_nc : ¬ Commute x w := fun hc' ↦ hxy₁ <| by
      have hy_eq : y₁ = w * (x ^ 2)⁻¹ := by dsimp only [w]; group
      exact hy_eq ▸ hc'.mul_right ((Commute.refl x).pow_right 2).inv_right
    have hc_y1x2 : Commute y₁ (x ^ 2) := Subgroup.mem_center_iff.mp (hsq_center x) y₁
    have hw_pow : w ^ (2 ^ (e - 1)) = 1 := by
      dsimp only [w]
      rw [hc_y1x2.mul_pow, ← pow_mul, show 2 * 2 ^ (e - 1) = 2 ^ e by
        rw [← pow_succ', show e - 1 + 1 = e by omega],
        show x ^ 2 ^ e = 1 from he_ord ▸ pow_orderOf_eq_one x, mul_one,
        orderOf_dvd_iff_pow_eq_one.mp (hf₁_ord ▸ show 2 ^ f₁ ∣ 2 ^ (e - 1) from
          Nat.pow_dvd_pow 2 (by omega))]
    have hw_pred : w ^ (2 ^ (e - 2)) ∉ Subgroup.zpowers z := by
      dsimp only [w]
      rw [hc_y1x2.mul_pow, ← pow_mul, show 2 * 2 ^ (e - 2) = 2 ^ (e - 1) by
        rw [← pow_succ', show e - 2 + 1 = e - 1 by omega]]
      have hy₁_term : y₁ ^ (2 ^ (e - 2)) ∈ Subgroup.zpowers z := by
        by_cases he3 : e = 3
        · rw [he3, show 3 - 2 = 1 by rfl, pow_one, hy₁_sq]; exact Subgroup.mem_zpowers z
        · rw [orderOf_dvd_iff_pow_eq_one.mp (hf₁_ord ▸ show 2 ^ f₁ ∣ 2 ^ (e - 2) from
            Nat.pow_dvd_pow 2 (by omega))]
          exact one_mem _
      intro hmem
      have hx_term : x ^ (2 ^ (e - 1)) ∈ Subgroup.zpowers z := by
        have h1 : x ^ (2 ^ (e - 1)) = (y₁ ^ (2 ^ (e - 2)))⁻¹ *
            (y₁ ^ (2 ^ (e - 2)) * x ^ (2 ^ (e - 1))) := by group
        exact h1 ▸ mul_mem (inv_mem hy₁_term) hmem
      exact pow_pred_not_mem_zpowers Nat.prime_two (by omega) he_ord hz_ord hz_not_x hx_term
    have hz_not_w : z ∉ Subgroup.zpowers w :=
      not_mem_zpowers_of_pow_pred_not_mem Nat.prime_two (by omega : 1 ≤ e - 1) hw_pow
        (by simpa [show e - 1 - 1 = e - 2 by omega] using hw_pred) hz_ord
    have hw_nn : ¬ (Subgroup.zpowers w).Normal :=
      (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
        ⟨hz_not_w, fun hle ↦ hwx_nc (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers w)) x)⟩
    have hle := hx_min w hw_nn
    have hord_le : orderOf w ≤ 2 ^ (e - 1) :=
      Nat.le_of_dvd (pow_pos (by decide) _) (orderOf_dvd_of_pow_eq_one hw_pow)
    have hlt : 2 ^ (e - 1) < 2 ^ e := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [he_ord] at hle; omega
  · have hf₁_ge3 : 3 ≤ f₁ := by omega
    let v : G := y₁ ^ (2 ^ (f₁ - 3))
    have hv4 : v ^ 4 = z := by
      dsimp only [v]
      rw [← pow_mul, show 2 ^ (f₁ - 3) * 4 = 2 ^ (f₁ - 1) by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega, hy₁p_eq_z]
    have hv8 : v ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hv4, hz_sq]
    have hvy₁ : Commute v y₁ := (Commute.refl y₁).pow_left _
    have hxvj_pow4 : ∀ j : ℕ, (x * v ^ j) ^ 4 = x ^ 4 * z ^ j := fun j ↦ by
      rw [mul_pow_four_of_commutator_card_two hcz hc2, ← pow_mul, mul_comm j, pow_mul, hv4]
    have hxvj_nn : ∀ j : ℕ, ¬ (Subgroup.zpowers (x * v ^ j)).Normal := fun j ↦ by
      have hpow_e : (x * v ^ j) ^ (2 ^ e) = 1 := by
        rw [mul_pow_two_pow_of_ge_two hcz hc2 _ _ (by omega),
          show x ^ 2 ^ e = 1 from he_ord ▸ pow_orderOf_eq_one x, one_mul,
          ← pow_mul, mul_comm j, pow_mul,
          orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_of_pow_eq_one hv8)
            (show 2 ^ 3 ∣ 2 ^ e from Nat.pow_dvd_pow 2 he_ge3)),
          one_pow]
      have hpred : (x * v ^ j) ^ (2 ^ (e - 1)) ∉ Subgroup.zpowers z := by
        rw [mul_pow_two_pow_of_ge_two hcz hc2 _ _ (by omega)]
        have hv_term : (v ^ j) ^ (2 ^ (e - 1)) ∈ Subgroup.zpowers z := by
          rw [← pow_mul, mul_comm j, pow_mul]
          by_cases he3 : e = 3
          · rw [he3, show 3 - 1 = 2 by rfl, show 2 ^ 2 = 4 by rfl, hv4]
            exact pow_mem (Subgroup.mem_zpowers z) j
          · rw [orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_of_pow_eq_one hv8)
              (show 2 ^ 3 ∣ 2 ^ (e - 1) from Nat.pow_dvd_pow 2 (by omega))), one_pow]
            exact one_mem _
        intro hmem
        have hx_term : x ^ (2 ^ (e - 1)) ∈ Subgroup.zpowers z := by
          have h1 : x ^ (2 ^ (e - 1)) = (x ^ (2 ^ (e - 1)) * (v ^ j) ^ (2 ^ (e - 1))) *
              ((v ^ j) ^ (2 ^ (e - 1)))⁻¹ := by group
          exact h1 ▸ mul_mem hmem (inv_mem hv_term)
        exact pow_pred_not_mem_zpowers Nat.prime_two (by omega) he_ord hz_ord hz_not_x hx_term
      have hz_not : z ∉ Subgroup.zpowers (x * v ^ j) :=
        not_mem_zpowers_of_pow_pred_not_mem Nat.prime_two (by omega) hpow_e hpred hz_ord
      refine (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
        ⟨hz_not, fun hle ↦ ?_⟩
      have h1 : ⁅y₁, x * v ^ j⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr
        (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers _)) y₁)
      have hvy1 : ⁅y₁, v⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr hvy₁.symm
      rw [comm_mul_right hcz, hy₁x_z, comm_pow_right hcz, hvy1, one_pow, mul_one] at h1
      exact hz_ne1 h1
    have hneq_ij : ∀ i j : ℕ, i < j → j ≤ 2 →
        Subgroup.zpowers (x * v ^ i) ⊔ commutator G ≠
          Subgroup.zpowers (x * v ^ j) ⊔ commutator G := fun i j hij hj2 hEq ↦ by
      have hmem : x * v ^ i ∈ (Subgroup.zpowers (x * v ^ j) : Set G) *
          (Subgroup.zpowers z : Set G) := by
        rw [← Subgroup.mul_normal, ← hcomm]
        exact hEq ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _)
      rcases Set.mem_mul.mp hmem with ⟨_, ⟨m, rfl⟩, _, ⟨r, rfl⟩, heq⟩
      dsimp only at heq
      have hcm : ⁅y₁, x * v ^ i⁆ = ⁅y₁, (x * v ^ j) ^ m * z ^ r⁆ := congrArg (⁅y₁, ·⁆) heq.symm
      have hvy1 : ⁅y₁, v⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr hvy₁.symm
      have hzy1 : ⁅y₁, z⁆ = 1 :=
        commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hz_center y₁)
      rw [comm_mul_right hcz, comm_mul_right hcz, comm_zpow_right hcz, comm_zpow_right hcz,
        comm_mul_right hcz, comm_pow_right hcz y₁ v i, comm_pow_right hcz y₁ v j, hy₁x_z, hvy1,
        hzy1, one_pow, one_pow, one_zpow, mul_one, mul_one] at hcm
      have hm_odd : (2 : ℤ) ∣ m - 1 := by
        have h1 : z ^ (m - 1) = 1 := by rw [zpow_sub, zpow_one, ← hcm, mul_inv_cancel]
        simpa [hz_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h1
      obtain ⟨t, ht⟩ := hm_odd
      have hcancel : v ^ (j - i) * (((x * v ^ j) ^ 2) ^ t * z ^ r) = 1 := by
        rw [show m = 1 + (2 : ℤ) * t by linarith, zpow_add, zpow_one, zpow_mul, zpow_two, ← sq,
          mul_assoc, mul_assoc] at heq
        have h1 : v ^ j * (((x * v ^ j) ^ 2) ^ t * z ^ r) = v ^ i := by
          have := congrArg (fun g ↦ x⁻¹ * g) heq; simpa [mul_assoc] using this
        have h2 : v ^ j = v ^ i * v ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
        have h1' : v ^ i * (v ^ (j - i) * (((x * v ^ j) ^ 2) ^ t * z ^ r)) = v ^ i * 1 := by
          rw [← mul_assoc, ← h2, mul_one]; exact h1
        exact mul_left_cancel h1'
      have hveq : v ^ (j - i) = (((x * v ^ j) ^ 2) ^ t * z ^ r)⁻¹ :=
        eq_inv_of_mul_eq_one_left hcancel
      have hc_sq : Commute (((x * v ^ j) ^ 2) ^ t) (z ^ r) :=
        (show Commute _ z from Subgroup.mem_center_iff.mp hz_center _).zpow_right r
      have hsq_eq : (v ^ (j - i)) ^ 2 = (x ^ 4 * z ^ j) ^ (-t) := by
        rw [hveq, inv_pow, hc_sq.mul_pow, ← zpow_natCast (z ^ r), ← zpow_mul, mul_comm r,
          zpow_mul, zpow_natCast, hz_sq, one_zpow, mul_one, ← zpow_natCast, ← zpow_mul,
          mul_comm t, zpow_mul, zpow_natCast, ← pow_mul, show 2 * 2 = 4 by rfl,
          hxvj_pow4 j, ← zpow_neg]
      have hji_cases : j - i = 1 ∨ (j - i = 2 ∧ j = 2) := by omega
      rcases hji_cases with hji1 | ⟨hji2, hj_eq2⟩
      · have h4 := congrArg (fun g : G ↦ g ^ 2) hsq_eq
        have hcxz : Commute (x ^ 4) (z ^ j) :=
          (show Commute _ z from Subgroup.mem_center_iff.mp hz_center _).pow_right j
        rw [hji1, pow_one, ← pow_mul, show 2 * 2 = 4 by rfl, hv4, ← zpow_natCast, ← zpow_mul,
          mul_comm (-t), zpow_mul, zpow_natCast, hcxz.mul_pow, ← pow_mul x 4 2, ← pow_mul z j 2,
          mul_comm j 2, pow_mul z 2 j, hz_sq, one_pow, mul_one] at h4
        have hmem8 : (x ^ 8) ^ (-t) ∈ Subgroup.zpowers x := by
          simpa [zpow_mul, zpow_natCast] using Subgroup.zpow_mem_zpowers x (8 * (-t))
        exact hz_not_x (h4 ▸ hmem8)
      · rw [hji2, hj_eq2, ← pow_mul, show 2 * 2 = 4 by rfl, hv4, hz_sq, mul_one] at hsq_eq
        have hmem4 : (x ^ 4) ^ (-t) ∈ Subgroup.zpowers x := by
          simpa [zpow_mul, zpow_natCast] using Subgroup.zpow_mem_zpowers x (4 * (-t))
        exact hz_not_x (hsq_eq ▸ hmem4)
    exact hkill3 _ _ _ (hxvj_nn 0) (hxvj_nn 1) (hxvj_nn 2)
      (hneq_ij 0 1 (by decide) (by decide))
      (hneq_ij 0 2 (by decide) (by decide))
      (hneq_ij 1 2 (by decide) (by decide))

/-- **Classification of finite $p$-groups with $|G'| = p$ and $\gamma(G) = 2$**: every finite
$p$-group $G$ whose derived subgroup has cardinality $p$ and satisfies
`Group.nonNormalConjClassCount G = 2` has $p = 2$ and is isomorphic to `DihedralGroup 4`,
`SplitMetacyclicGroup 4 4 (-1) _`, or `SplitMetacyclicGroup (2 ^ n) 4 u hu` with $n \ge 3$ and
$u = 1 + 2^{n-1}$. -/
theorem mousavi_of_commutator_card_prime [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (hc : Nat.card (commutator G) = p)
    (hγ : nonNormalConjClassCount G = 2) :
    p = 2 ∧
      (Nonempty (G ≃* DihedralGroup 4) ∨
       Nonempty (G ≃* SplitMetacyclicGroup 4 4 (-1 : (ZMod 4)ˣ) (by decide)) ∨
       ∃ (n : ℕ) (_ : 3 ≤ n) (u : (ZMod (2 ^ n))ˣ)
         (_ : (u : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1)) (hu : u ^ 4 = 1),
         Nonempty (G ≃* SplitMetacyclicGroup (2 ^ n) 4 u hu)) := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨rfl, ?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcz : commutator G ≤ Subgroup.center G :=
      commutator_le_center_of_card_prime Nat.prime_two hG hc
    have hZ_cyc : IsCyclic (commutator G) := isCyclic_of_prime_card hc
    obtain ⟨z_sub, hz_ord_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := commutator G)
    let z : G := z_sub
    have hz_mem_c : z ∈ commutator G := z_sub.property
    have hz_ord : orderOf z = 2 := by rw [Subgroup.orderOf_coe, hz_ord_sub, hc]
    have hz_sq : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
    have hz_center : z ∈ Subgroup.center G := hcz hz_mem_c
    have hcomm : commutator G = Subgroup.zpowers z :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_mem_c)
        (by rw [Nat.card_zpowers, hz_ord, hc])).symm
    have hcomm_eq_z : ∀ a b : G, ¬ Commute a b → ⁅a, b⁆ = z := fun a b hab ↦
      eq_of_mem_zpowers_ord_two hz_ord
        (hcomm ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
        (fun h1 ↦ hab (commutatorElement_eq_one_iff_commute.mp h1))
    have hc2 : ∀ a b : G, ⁅a, b⁆ ^ 2 = 1 := fun a b ↦ by
      by_cases h : Commute a b
      · rw [commutatorElement_eq_one_iff_commute.mpr h, one_pow]
      · rw [hcomm_eq_z a b h, hz_sq]
    have hsq_center : ∀ a : G, a ^ 2 ∈ Subgroup.center G := fun a ↦ by
      rw [Subgroup.mem_center_iff]; intro b
      exact (commutatorElement_eq_one_iff_commute.mp (by rw [comm_pow_right hcz, hc2])).eq
    obtain ⟨H₁, H₂, _, _, _, hall⟩ := nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hγ
    have hkill3 : ∀ K₁ K₂ K₃ : Subgroup G, ¬ K₁.Normal → ¬ K₂.Normal → ¬ K₃.Normal →
        K₁ ⊔ commutator G ≠ K₂ ⊔ commutator G →
        K₁ ⊔ commutator G ≠ K₃ ⊔ commutator G →
        K₂ ⊔ commutator G ≠ K₃ ⊔ commutator G → False :=
      fun K₁ K₂ K₃ h1 h2 h3 d12 d13 d23 ↦
        not_three_nonNormal_orbits hall h1 h2 h3
          (fun hm ↦ d12 (sup_commutator_eq_of_mem_orbit hm).symm)
          (fun hm ↦ d13 (sup_commutator_eq_of_mem_orbit hm).symm)
          (fun hm ↦ d23 (sup_commutator_eq_of_mem_orbit hm).symm)
    have hex_nn : ∃ a : G, ¬ (Subgroup.zpowers a).Normal := by
      by_contra h; push Not at h
      have hded : IsDedekind G := isDedekind_iff_forall_zpowers_normal.mpr h
      rw [nonNormalConjClassCount_eq_zero_of_isDedekind] at hγ; omega
    classical
    let _ := Fintype.ofFinite G
    let Sx : Finset G := Finset.univ.filter fun a ↦ ¬ (Subgroup.zpowers a).Normal
    have hSx_ne : Sx.Nonempty := by
      obtain ⟨a, ha⟩ := hex_nn; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    obtain ⟨x, hx_mem, hx_min⟩ := Sx.exists_min_image orderOf hSx_ne
    have hx_nn : ¬ (Subgroup.zpowers x).Normal := (Finset.mem_filter.mp hx_mem).2
    have ⟨hz_not_x, hx_nc⟩ :=
      (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mp hx_nn
    have hx_not_c : x ∉ Subgroup.center G := fun hxc ↦ hx_nc (Subgroup.zpowers_le.mpr hxc)
    obtain ⟨e, he_ord⟩ := (IsPGroup.iff_orderOf.mp hG) x
    have he_pos : 1 ≤ e := by
      by_contra h0; have he0 : e = 0 := by omega
      rw [he0, pow_zero] at he_ord
      exact hx_not_c (orderOf_eq_one_iff.mp he_ord ▸ one_mem _)
    let Sy : Finset G := Finset.univ.filter fun b ↦ ¬ Commute x b
    have hSy_ne : Sy.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hx_not_c; rw [Subgroup.mem_center_iff]; intro b
      by_contra hnc
      have : b ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hc ↦ hnc hc.symm.eq⟩
      rw [h] at this; exact Finset.notMem_empty _ this
    obtain ⟨y, hy_mem, hy_min⟩ := Sy.exists_min_image orderOf hSy_ne
    have hxy : ¬ Commute x y := (Finset.mem_filter.mp hy_mem).2
    obtain ⟨f, hf_ord⟩ := (IsPGroup.iff_orderOf.mp hG) y
    have hf_pos : 1 ≤ f := by
      by_contra h0; have hf0 : f = 0 := by omega
      rw [hf0, pow_zero] at hf_ord
      exact hxy (orderOf_eq_one_iff.mp hf_ord ▸ Commute.one_right x)
    have hsq_eq_one_center : 2 ≤ e → ∀ g : G, g ^ 2 = 1 → g ∈ Subgroup.center G :=
      fun he2 g hg2 ↦ by
        by_contra hnc
        have hz_not_g : z ∉ Subgroup.zpowers g := fun hzg ↦ by
          have hg_ord : orderOf g = 2 := orderOf_eq_prime hg2 (fun h1 ↦ hnc (h1 ▸ one_mem _))
          have heq : Subgroup.zpowers z = Subgroup.zpowers g :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hzg)
              (by rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord, hg_ord])
          exact hnc ((Subgroup.zpowers_le.mpr hz_center) (heq.symm ▸ Subgroup.mem_zpowers g))
        have hg_nn : ¬ (Subgroup.zpowers g).Normal :=
          (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord Nat.prime_two _).mpr
            ⟨hz_not_g, fun hle ↦ hnc (hle (Subgroup.mem_zpowers g))⟩
        have hle := hx_min g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_nn⟩)
        have hg_le2 : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hg2)
        have h4 : 4 ≤ 2 ^ e := calc
          4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he2
        rw [he_ord] at hle; omega
    by_cases he1 : e = 1
    · left
      exact mousavi_commutator_two_ord_two hG hc hγ hcomm hcz hz_ord hz_center hc2 hsq_center
        hcomm_eq_z hkill3 hx_nn hz_not_x hx_not_c (by rw [he_ord, he1, pow_one]) hxy hf_pos hf_ord
        (fun b hb ↦ hy_min b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
    · by_cases he2 : e = 2
      · right
        exact mousavi_commutator_two_ord_four hG hcomm hcz hz_ord hz_center hc2 hsq_center
          hcomm_eq_z hkill3 (hsq_eq_one_center (by omega)) hx_nn hz_not_x
          (by rw [he_ord, he2]; decide) hxy hf_pos hf_ord
          (fun b hb ↦ hy_min b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
      · exfalso
        exact mousavi_commutator_two_ord_ge_eight hG hcomm hcz hz_ord hz_center hc2 hsq_center
          hcomm_eq_z hkill3 (hsq_eq_one_center (by omega))
          (fun a ha ↦ hx_min a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
          hz_not_x (by omega) he_ord hxy
  · exact absurd (not_gamma_two_of_commutator_card_prime_odd hp hp2 hG hc hγ) id

end TwoPrimeClassTwo

end Group
