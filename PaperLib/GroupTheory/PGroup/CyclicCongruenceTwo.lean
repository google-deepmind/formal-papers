module

public import PaperLib.GroupTheory.Order.CyclicSubgroups
public import PaperLib.GroupTheory.PGroup.MaximalClass

import Mathlib.GroupTheory.IndexNormal
import PaperLib.GroupTheory.PGroup.CommutatorIndex
import PaperLib.GroupTheory.PGroup.CyclicCongruenceOdd
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.MaximalClassTwo
import PaperLib.GroupTheory.PGroup.NormalAbelian

/-!
# Prime-Two Cyclic Subgroup Congruences in Finite $2$-Groups (Berkovich Theorem 1.17)

This module proves the modulo-$2$ cyclic-subgroup parity theorems for finite $2$-groups
(Berkovich, *Groups of Prime Power Order*, Vol. 1, Theorem 1.17):

1. **Order-$2$ cyclic subgroups**: in every nontrivial finite $2$-group $G$, the number of
   involutions $|C_2(G)|$ is odd (`IsPGroup.odd_natCard_cyclicSubgroupsOfOrder_two`).
2. **Higher-order cyclic subgroups**: in every non-cyclic finite $2$-group $G$ that does not have
   maximal nilpotency class, $2 \mid |C_{2^k}(G)|$ for all $k \ge 2$
   (`IsPGroup.even_natCard_cyclicSubgroupsOfOrder_two_pow`).
   The proof proceeds by induction on $|G| = 2^n$:
   - If $G$ possesses a cyclic maximal subgroup, Suzuki's classification restricts $G$ to
     $C_2 \times C_{2^{n-1}}$ or $\mathrm{Mod}_{2, n-3}$ ($n \ge 4$), in both of which
     $|C_{2^k}(G)| = 2 |C_{2^k}(C_{2^{n-1}})|$ is even for $k \ge 2$.
   - If $G$ has no cyclic maximal subgroup, Hall's congruence reduces $|C_{2^k}(G)| \pmod 2$ to the
     sum over maximal subgroups $M \lessdot G$. Non-maximal-class maximal subgroups contribute
     even terms by induction; maximal-class maximal subgroups contribute $1 \pmod 2$ for
     $2 \le k < n - 1$ (by Taussky's classification) and occur in even number (since passing to
     $G / \mho_1(2, G')$ yields an order-$16$ group with $|Z| = 4$ in which a maximal subgroup is
     abelian iff it contains $Z$, leaving an even number of non-abelian maximal subgroups).
3. **Total cyclic-subgroup parity**: combining both results yields $2 \mid |C(G)|$ for every
   non-cyclic finite $2$-group not of maximal nilpotency class
   (`IsPGroup.even_natCard_cyclicSubgroups_of_not_isMaximalClass`).
4. **Sharpness witness**: $C_2 \times C_2$ has even $|C(C_2 \times C_2)|$.

## Main declarations

* `IsPGroup.odd_natCard_cyclicSubgroupsOfOrder_two`: $|C_2(G)|$ is odd for every nontrivial
  finite $2$-group $G$.
* `IsPGroup.even_natCard_cyclicSubgroupsOfOrder_two_pow`: $2 \mid |C_{2^k}(G)|$ for $k \ge 2$ in
  every non-cyclic, non-maximal-class finite $2$-group $G$.
* `IsPGroup.even_natCard_cyclicSubgroups_of_not_isMaximalClass`: $2 \mid |C(G)|$ in every
  non-cyclic, non-maximal-class finite $2$-group $G$.
* `IsPGroup.natCard_cyclicSubgroups_zmod_two_prod`: sharpness witness $C_2 \times C_2$.

## References

* Iulia Cătălina Pleşca, Marius Tărnăuceanu, *Finite groups with integer harmonic mean of
  element orders*, arXiv:2310.00181 (2023) (source licensed under CC BY 4.0).
-/

public section

open Subgroup
open scoped commutatorElement

namespace IsPGroup

section PrimeTwo

private lemma sum_nat_modEq_two {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD 2]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD 2] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma mod_two_natCard_cyclicSubgroupsOfOrder_of_isMaximalClass {M : Type*} [Group M]
    [Finite M] {m k : ℕ} (hM : IsMaximalClassPGroup 2 M) (hcard : Nat.card M = 2 ^ m) (hk : 2 ≤ k) :
    Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k) M) % 2 = if k < m then 1 else 0 := by
  have hm3 : 3 ≤ m := hM.three_le_of_natCard_eq_pow hcard
  have hzero_of_ge : m ≤ k → Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k) M) = 0 := fun hge ↦ by
    have hemp : Group.cyclicSubgroupsOfOrder (2 ^ k) M = ∅ := by
      ext H
      simp only [Group.mem_cyclicSubgroupsOfOrder_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hHcyc, hHcard⟩
      have hle : 2 ^ k ≤ 2 ^ m := by
        rw [← hHcard, ← hcard]
        exact Nat.le_of_dvd Nat.card_pos H.card_subgroup_dvd_card
      have hkm : k = m := le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle) hge
      subst hkm
      have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (hHcard.trans hcard.symm)
      have : IsCyclic (⊤ : Subgroup M) := htop ▸ hHcyc
      have hMcyc : IsCyclic M :=
        isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective
      exact hM.not_isMulCommutative hMcyc.isMulCommutative
    rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]
  split_ifs with hlt
  · have hcyc_slice : ∀ r : ℕ, k ≤ r →
        Nat.card (Monoid.orderSlice (2 ^ k) (Multiplicative (ZMod (2 ^ r)))) = (2 ^ k).totient := by
      intro r hkr
      classical
      let _ := Fintype.ofFinite (Multiplicative (ZMod (2 ^ r)))
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      have heq : (Monoid.orderSlice (2 ^ k) (Multiplicative (ZMod (2 ^ r)))).toFinset =
          Finset.univ.filter fun x : Multiplicative (ZMod (2 ^ r)) ↦ orderOf x = 2 ^ k := by
        ext; simp
      rw [heq]
      exact IsCyclic.card_orderOf_eq_totient <| by
        rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        exact Nat.pow_dvd_pow 2 hkr
    have htot_pos : 0 < (2 ^ k).totient := Nat.totient_pos.mpr (pow_pos (by decide) k)
    rcases hM.nonempty_mulEquiv_two hcard with hD | hQ | ⟨hm4, ⟨e⟩⟩
    · rcases hD with ⟨e⟩
      rw [e.natCard_cyclicSubgroupsOfOrder_eq (2 ^ k)]
      have hslice : Nat.card (Monoid.orderSlice (2 ^ k) (DihedralGroup (2 ^ (m - 1)))) =
          (2 ^ k).totient := by
        have h2k_ne2 : 2 ^ k ≠ 2 := by
          have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; omega
        let eS : Monoid.orderSlice (2 ^ k) (DihedralGroup (2 ^ (m - 1))) ≃
            Monoid.orderSlice (2 ^ k) (Multiplicative (ZMod (2 ^ (m - 1)))) :=
          { toFun := fun ⟨x, hx⟩ ↦
              match x, hx with
              | DihedralGroup.r i, hx =>
                ⟨Multiplicative.ofAdd i, by
                  rw [Monoid.mem_orderSlice_iff] at hx ⊢
                  have heq : DihedralGroup.r i =
                      ((TauCeti.dihedralRotationsMulEquiv (2 ^ (m - 1))).symm
                        (Multiplicative.ofAdd i) : DihedralGroup (2 ^ (m - 1))) :=
                    (TauCeti.coe_dihedralRotationsMulEquiv_symm (Multiplicative.ofAdd i)).symm
                  rw [heq, Subgroup.orderOf_coe,
                    (TauCeti.dihedralRotationsMulEquiv (2 ^ (m - 1))).symm.orderOf_eq] at hx
                  exact hx⟩
              | DihedralGroup.sr i, hx =>
                False.elim (h2k_ne2 (by
                  rw [Monoid.mem_orderSlice_iff, DihedralGroup.orderOf_sr] at hx
                  exact hx.symm))
            invFun := fun ⟨u, hu⟩ ↦
              ⟨DihedralGroup.r (Multiplicative.toAdd u), by
                rw [Monoid.mem_orderSlice_iff] at hu ⊢
                have heq : DihedralGroup.r (Multiplicative.toAdd u) =
                    ((TauCeti.dihedralRotationsMulEquiv (2 ^ (m - 1))).symm u :
                      DihedralGroup (2 ^ (m - 1))) :=
                  (TauCeti.coe_dihedralRotationsMulEquiv_symm u).symm
                rw [heq, Subgroup.orderOf_coe,
                  (TauCeti.dihedralRotationsMulEquiv (2 ^ (m - 1))).symm.orderOf_eq]
                exact hu⟩
            left_inv := fun ⟨x, hx⟩ ↦ by
              cases x with
              | r i => rfl
              | sr i =>
                exfalso; apply h2k_ne2
                rw [Monoid.mem_orderSlice_iff, DihedralGroup.orderOf_sr] at hx; exact hx.symm
            right_inv := fun ⟨u, _⟩ ↦ rfl }
        rw [Nat.card_congr eS, hcyc_slice (m - 1) (by omega)]
      have hord := Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder
        (G := DihedralGroup (2 ^ (m - 1))) (2 ^ k)
      rw [hslice] at hord
      have h1 : Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k) (DihedralGroup (2 ^ (m - 1)))) = 1 :=
        Nat.mul_left_cancel htot_pos (hord.symm.trans (mul_one _).symm)
      rw [h1]
    · rcases hQ with ⟨e⟩
      rw [e.natCard_cyclicSubgroupsOfOrder_eq (2 ^ k)]
      have hord_xa : ∀ i : ZMod (2 * 2 ^ (m - 2)),
          orderOf (QuaternionGroup.xa i : QuaternionGroup (2 ^ (m - 2))) = 4 := fun i ↦ by
        have hpos : 0 < 2 ^ (m - 2) := pow_pos (by decide) _
        have h2 : (QuaternionGroup.xa i : QuaternionGroup (2 ^ (m - 2))) ^ 2 =
            QuaternionGroup.a ((2 ^ (m - 2) : ℕ) : ZMod (2 * 2 ^ (m - 2))) := by
          rw [sq, QuaternionGroup.xa_mul_xa, add_sub_cancel_right]
        have h2_ne : (QuaternionGroup.xa i : QuaternionGroup (2 ^ (m - 2))) ^ 2 ≠ 1 := by
          rw [h2, QuaternionGroup.one_def, ne_eq, QuaternionGroup.a.injEq]
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff (2 ^ (m - 2)) (2 * 2 ^ (m - 2))).mp h0
          have := Nat.le_of_dvd hpos hdvd
          omega
        have h4 : (QuaternionGroup.xa i : QuaternionGroup (2 ^ (m - 2))) ^ 4 = 1 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, sq, QuaternionGroup.a_mul_a,
            ← Nat.cast_add, show 2 ^ (m - 2) + 2 ^ (m - 2) = 2 * 2 ^ (m - 2) by ring,
            ZMod.natCast_self, QuaternionGroup.a_zero]
        obtain ⟨r, hr, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (show orderOf (QuaternionGroup.xa i : QuaternionGroup (2 ^ (m - 2))) ∣ 2 ^ 2 from
            orderOf_dvd_of_pow_eq_one h4)
        have hndvd : ¬ orderOf (QuaternionGroup.xa i : QuaternionGroup (2 ^ (m - 2))) ∣ 2 :=
          fun h ↦ h2_ne (orderOf_dvd_iff_pow_eq_one.mp h)
        have hr2 : r = 2 := by
          by_contra hne
          exact hndvd (hord ▸ pow_one 2 ▸ Nat.pow_dvd_pow 2 (by omega))
        rw [hord, hr2]; rfl
      have h2m : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      by_cases hk2 : k = 2
      · subst hk2
        let eS : Monoid.orderSlice 4 (QuaternionGroup (2 ^ (m - 2))) ≃
            Monoid.orderSlice 4 (Multiplicative (ZMod (2 * 2 ^ (m - 2)))) ⊕
              ZMod (2 * 2 ^ (m - 2)) :=
          { toFun := fun ⟨x, hx⟩ ↦
              match x, hx with
              | QuaternionGroup.a i, hx =>
                Sum.inl ⟨Multiplicative.ofAdd i, by
                  rw [Monoid.mem_orderSlice_iff] at hx ⊢
                  have heq : QuaternionGroup.a i =
                      ((TauCeti.quaternionRotationsMulEquiv (2 ^ (m - 2))).symm
                        (Multiplicative.ofAdd i) : QuaternionGroup (2 ^ (m - 2))) :=
                    (TauCeti.coe_quaternionRotationsMulEquiv_symm (Multiplicative.ofAdd i)).symm
                  rw [heq, Subgroup.orderOf_coe,
                    (TauCeti.quaternionRotationsMulEquiv (2 ^ (m - 2))).symm.orderOf_eq] at hx
                  exact hx⟩
              | QuaternionGroup.xa i, _ => Sum.inr i
            invFun := fun s ↦ match s with
              | Sum.inl ⟨u, hu⟩ =>
                ⟨QuaternionGroup.a (Multiplicative.toAdd u), by
                  rw [Monoid.mem_orderSlice_iff] at hu ⊢
                  have heq : QuaternionGroup.a (Multiplicative.toAdd u) =
                      ((TauCeti.quaternionRotationsMulEquiv (2 ^ (m - 2))).symm u :
                        QuaternionGroup (2 ^ (m - 2))) :=
                    (TauCeti.coe_quaternionRotationsMulEquiv_symm u).symm
                  rw [heq, Subgroup.orderOf_coe,
                    (TauCeti.quaternionRotationsMulEquiv (2 ^ (m - 2))).symm.orderOf_eq]
                  exact hu⟩
              | Sum.inr i => ⟨QuaternionGroup.xa i, hord_xa i⟩
            left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
            right_inv := fun s ↦ by rcases s with ⟨u, _⟩ | i <;> rfl }
        have hslice : Nat.card (Monoid.orderSlice 4 (QuaternionGroup (2 ^ (m - 2)))) =
            2 + 2 ^ (m - 1) := by
          rw [Nat.card_congr eS, Nat.card_sum, Nat.card_zmod, h2m]
          congr 1
          have h4 := hcyc_slice (m - 1) (by omega)
          rw [show (2 ^ 2 : ℕ) = 4 from rfl, show (4 : ℕ).totient = 2 by decide] at h4
          exact h4
        have hord := Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder
          (G := QuaternionGroup (2 ^ (m - 2))) 4
        rw [hslice, show (4 : ℕ).totient = 2 by decide] at hord
        have hval : Nat.card (Group.cyclicSubgroupsOfOrder 4 (QuaternionGroup (2 ^ (m - 2)))) =
            1 + 2 ^ (m - 2) := by
          refine Nat.mul_left_cancel (by decide : 0 < 2) ?_
          rw [← hord, mul_add, mul_one, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
        rw [show (2 ^ 2 : ℕ) = 4 from rfl, hval]
        obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (m - 2) := dvd_pow_self 2 (by omega)
        omega
      · have h2k_ne4 : 2 ^ k ≠ 4 := by
          have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega); omega
        let eS : Monoid.orderSlice (2 ^ k) (QuaternionGroup (2 ^ (m - 2))) ≃
            Monoid.orderSlice (2 ^ k) (Multiplicative (ZMod (2 * 2 ^ (m - 2)))) :=
          { toFun := fun ⟨x, hx⟩ ↦
              match x, hx with
              | QuaternionGroup.a i, hx =>
                ⟨Multiplicative.ofAdd i, by
                  rw [Monoid.mem_orderSlice_iff] at hx ⊢
                  have heq : QuaternionGroup.a i =
                      ((TauCeti.quaternionRotationsMulEquiv (2 ^ (m - 2))).symm
                        (Multiplicative.ofAdd i) : QuaternionGroup (2 ^ (m - 2))) :=
                    (TauCeti.coe_quaternionRotationsMulEquiv_symm (Multiplicative.ofAdd i)).symm
                  rw [heq, Subgroup.orderOf_coe,
                    (TauCeti.quaternionRotationsMulEquiv (2 ^ (m - 2))).symm.orderOf_eq] at hx
                  exact hx⟩
              | QuaternionGroup.xa i, hx =>
                False.elim (h2k_ne4
                  (by rw [Monoid.mem_orderSlice_iff, hord_xa i] at hx; exact hx.symm))
            invFun := fun ⟨u, hu⟩ ↦
              ⟨QuaternionGroup.a (Multiplicative.toAdd u), by
                rw [Monoid.mem_orderSlice_iff] at hu ⊢
                have heq : QuaternionGroup.a (Multiplicative.toAdd u) =
                    ((TauCeti.quaternionRotationsMulEquiv (2 ^ (m - 2))).symm u :
                      QuaternionGroup (2 ^ (m - 2))) :=
                  (TauCeti.coe_quaternionRotationsMulEquiv_symm u).symm
                rw [heq, Subgroup.orderOf_coe,
                  (TauCeti.quaternionRotationsMulEquiv (2 ^ (m - 2))).symm.orderOf_eq]
                exact hu⟩
            left_inv := fun ⟨x, hx⟩ ↦ by
              cases x with
              | a i => rfl
              | xa i =>
                exfalso; apply h2k_ne4
                rw [Monoid.mem_orderSlice_iff, hord_xa i] at hx; exact hx.symm
            right_inv := fun ⟨u, _⟩ ↦ rfl }
        have hslice : Nat.card (Monoid.orderSlice (2 ^ k) (QuaternionGroup (2 ^ (m - 2)))) =
            (2 ^ k).totient := by
          rw [Nat.card_congr eS, h2m]
          exact hcyc_slice (m - 1) (by omega)
        have hord := Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder
          (G := QuaternionGroup (2 ^ (m - 2))) (2 ^ k)
        rw [hslice] at hord
        have h1 : Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k)
              (QuaternionGroup (2 ^ (m - 2)))) = 1 :=
          Nat.mul_left_cancel htot_pos (hord.symm.trans (mul_one _).symm)
        rw [h1]
    · rw [e.natCard_cyclicSubgroupsOfOrder_eq (2 ^ k)]
      set s := m - 4
      have : Finite (SemidihedralGroup s) :=
        Nat.finite_of_card_ne_zero (by rw [SemidihedralGroup.nat_card]; positivity)
      have hcoset_ord : ∀ i : ZMod (2 ^ (s + 3)),
          orderOf (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : SemidihedralGroup s) =
            if Even i.val then 2 else 4 := fun i ↦ by
        split_ifs with he
        · exact SemidihedralGroup.orderOf_coset_of_even s he
        · exact SemidihedralGroup.orderOf_coset_of_odd s (Nat.not_even_iff_odd.mp he)
      by_cases hk2 : k = 2
      · subst hk2
        let eS : Monoid.orderSlice 4 (SemidihedralGroup s) ≃
            Monoid.orderSlice 4 (Multiplicative (ZMod (2 ^ (s + 3)))) ⊕
              {i : ZMod (2 ^ (s + 3)) // Odd i.val} :=
          { toFun := fun ⟨⟨u, v⟩, h⟩ ↦
              if hv : v = 1 then
                Sum.inl ⟨u, by
                  rw [Monoid.mem_orderSlice_iff] at h ⊢
                  subst hv
                  have heq : (⟨u, 1⟩ : SemidihedralGroup s) = SemidirectProduct.inl u := rfl
                  rw [heq, orderOf_injective _ SemidirectProduct.inl_injective] at h
                  exact h⟩
              else
                Sum.inr ⟨Multiplicative.toAdd u, by
                  have hv1 : v = Multiplicative.ofAdd (1 : ZMod 2) := by
                    have : ∀ w : Multiplicative (ZMod 2), w = 1 ∨ w = Multiplicative.ofAdd 1 := by
                      decide
                    exact (this v).resolve_left hv
                  subst hv1
                  have hord := hcoset_ord (Multiplicative.toAdd u)
                  simp only [ofAdd_toAdd] at hord
                  rw [Monoid.mem_orderSlice_iff, hord] at h
                  split_ifs at h with he
                  · exact absurd h (by decide)
                  · exact Nat.not_even_iff_odd.mp he⟩
            invFun := fun s' ↦ match s' with
              | Sum.inl ⟨u, hu⟩ =>
                ⟨SemidirectProduct.inl u, by
                  rw [Monoid.mem_orderSlice_iff,
                    orderOf_injective _ SemidirectProduct.inl_injective]
                  exact hu⟩
              | Sum.inr ⟨i, hi⟩ =>
                ⟨⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩,
                  SemidihedralGroup.orderOf_coset_of_odd s hi⟩
            left_inv := fun ⟨⟨u, v⟩, h⟩ ↦ by
              dsimp only
              by_cases hv : v = 1
              · rw [dite_eq_left hv]
                subst hv; rfl
              · rw [dite_eq_right hv]
                have hv1 : v = Multiplicative.ofAdd (1 : ZMod 2) := by
                  have : ∀ w : Multiplicative (ZMod 2), w = 1 ∨ w = Multiplicative.ofAdd 1 := by
                    decide
                  exact (this v).resolve_left hv
                subst hv1
                exact Subtype.ext (SemidirectProduct.ext (by simp) rfl)
            right_inv := fun s' ↦ by
              rcases s' with ⟨u, hu⟩ | ⟨i, hi⟩
              · dsimp only
                have h1 : (SemidirectProduct.inl u : SemidihedralGroup s).right = 1 := rfl
                rw [dite_eq_left h1]
                rfl
              · dsimp only
                rw [dite_eq_right (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1)]
                simp }
        have hodd_card : Nat.card {i : ZMod (2 ^ (s + 3)) // Odd i.val} = 2 ^ (s + 2) := by
          have hpow : 2 ^ (s + 3) = 2 * 2 ^ (s + 2) := by ring
          let eOdd : Fin (2 ^ (s + 2)) ≃ {i : ZMod (2 ^ (s + 3)) // Odd i.val} :=
            { toFun := fun j ↦ ⟨((2 * j.val + 1 : ℕ) : ZMod (2 ^ (s + 3))), by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
                exact ⟨j.val, rfl⟩⟩
              invFun := fun ⟨i, _⟩ ↦ ⟨i.val / 2, by have := i.val_lt; omega⟩
              left_inv := fun j ↦ Fin.ext <| by
                change (((2 * j.val + 1 : ℕ) : ZMod (2 ^ (s + 3)))).val / 2 = j.val
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
              right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| by
                change ((2 * (i.val / 2) + 1 : ℕ) : ZMod (2 ^ (s + 3))) = i
                obtain ⟨q, hq⟩ := hi
                rw [show 2 * (i.val / 2) + 1 = i.val by omega, ZMod.natCast_zmod_val] }
          rw [← Nat.card_congr eOdd, Nat.card_fin]
        have hslice : Nat.card (Monoid.orderSlice 4 (SemidihedralGroup s)) =
            2 + 2 ^ (s + 2) := by
          rw [Nat.card_congr eS, Nat.card_sum, hodd_card]
          congr 1
          have h4 := hcyc_slice (s + 3) (by omega)
          rw [show (2 ^ 2 : ℕ) = 4 from rfl, show (4 : ℕ).totient = 2 by decide] at h4
          exact h4
        have hord := Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder
          (G := SemidihedralGroup s) 4
        rw [hslice, show (4 : ℕ).totient = 2 by decide] at hord
        have hval : Nat.card (Group.cyclicSubgroupsOfOrder 4 (SemidihedralGroup s)) =
            1 + 2 ^ (s + 1) := by
          refine Nat.mul_left_cancel (by decide : 0 < 2) ?_
          rw [← hord, mul_add, mul_one, ← pow_succ']
        rw [show (2 ^ 2 : ℕ) = 4 from rfl, hval]
        obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (s + 1) := dvd_pow_self 2 (by omega)
        omega
      · have h2k_gt4 : 4 < 2 ^ k := by
          have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega); omega
        let eS : Monoid.orderSlice (2 ^ k) (SemidihedralGroup s) ≃
            Monoid.orderSlice (2 ^ k) (Multiplicative (ZMod (2 ^ (s + 3)))) :=
          { toFun := fun ⟨⟨u, v⟩, h⟩ ↦
              ⟨u, by
                have hv : v = 1 := by
                  by_contra hne
                  have hv1 : v = Multiplicative.ofAdd (1 : ZMod 2) := by
                    have : ∀ w : Multiplicative (ZMod 2), w = 1 ∨ w = Multiplicative.ofAdd 1 := by
                      decide
                    exact (this v).resolve_left hne
                  subst hv1
                  have hord := hcoset_ord (Multiplicative.toAdd u)
                  simp only [ofAdd_toAdd] at hord
                  rw [Monoid.mem_orderSlice_iff, hord] at h
                  split_ifs at h <;> omega
                subst hv
                rw [Monoid.mem_orderSlice_iff] at h ⊢
                have heq : (⟨u, 1⟩ : SemidihedralGroup s) = SemidirectProduct.inl u := rfl
                rw [heq, orderOf_injective _ SemidirectProduct.inl_injective] at h
                exact h⟩
            invFun := fun ⟨u, hu⟩ ↦
              ⟨SemidirectProduct.inl u, by
                rw [Monoid.mem_orderSlice_iff, orderOf_injective _ SemidirectProduct.inl_injective]
                exact hu⟩
            left_inv := fun ⟨⟨u, v⟩, h⟩ ↦ by
              have hv : v = 1 := by
                by_contra hne
                have hv1 : v = Multiplicative.ofAdd (1 : ZMod 2) := by
                  have : ∀ w : Multiplicative (ZMod 2), w = 1 ∨ w = Multiplicative.ofAdd 1 := by
                    decide
                  exact (this v).resolve_left hne
                subst hv1
                have hord := hcoset_ord (Multiplicative.toAdd u)
                simp only [ofAdd_toAdd] at hord
                rw [Monoid.mem_orderSlice_iff, hord] at h
                split_ifs at h <;> omega
              subst hv; rfl
            right_inv := fun ⟨u, _⟩ ↦ rfl }
        have hslice : Nat.card (Monoid.orderSlice (2 ^ k) (SemidihedralGroup s)) =
            (2 ^ k).totient := by
          rw [Nat.card_congr eS]
          exact hcyc_slice (s + 3) (by omega)
        have hord := Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder
          (G := SemidihedralGroup s) (2 ^ k)
        rw [hslice] at hord
        have h1 : Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k) (SemidihedralGroup s)) = 1 :=
          Nat.mul_left_cancel htot_pos (hord.symm.trans (mul_one _).symm)
        rw [h1]
  · rw [hzero_of_ge (by omega)]

private lemma even_natCard_isCoatom_isMaximalClass {G : Type*} [Group G] [Finite G] {m : ℕ}
    (hm3 : 3 ≤ m) (hcard : Nat.card G = 2 ^ (m + 1)) (hnmc : ¬ IsMaximalClassPGroup 2 G)
    {M₀ : Subgroup G} (hM₀co : IsCoatom M₀) (hM₀mc : IsMaximalClassPGroup 2 M₀) :
    2 ∣ Nat.card {M : Subgroup G | IsCoatom M ∧ IsMaximalClassPGroup 2 M} := by
  classical
  have hG2 : IsPGroup 2 G := IsPGroup.of_card hcard
  have : Group.IsNilpotent G := hG2.isNilpotent
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G ↦ (K : Set G)) SetLike.coe_injective
  have hM₀idx : M₀.index = 2 := (hG2.normal_and_index_eq_prime_of_isCoatom hM₀co).2
  have hM₀card : Nat.card M₀ = 2 ^ m := by
    have hmul := M₀.card_mul_index
    rw [hM₀idx, hcard, pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul
  have hM₀comm_card : Nat.card (commutator M₀) = 2 ^ (m - 2) := hM₀mc.natCard_commutator hM₀card
  have hM₀'_le_G' : (commutator M₀).map M₀.subtype ≤ commutator G := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  have hM₀'_card : Nat.card ((commutator M₀).map M₀.subtype) = 2 ^ (m - 2) := by
    rw [← Nat.card_congr (Subgroup.equivMapOfInjective _ M₀.subtype M₀.subtype_injective).toEquiv,
      hM₀comm_card]
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (hcard ▸ (commutator G).card_subgroup_dvd_card)
  have hc_ge : m - 2 ≤ c := by
    have hdvd : 2 ^ (m - 2) ∣ 2 ^ c := by
      rw [← hM₀'_card, ← hc]; exact Subgroup.card_dvd_of_le hM₀'_le_G'
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
  have hG'_idx_ge4 : 4 ≤ (commutator G).index := by
    have hG_nc : ¬ IsCyclic G := fun hcyc ↦
      hM₀mc.not_isMulCommutative ⟨⟨fun x y ↦ Subtype.ext (mul_comm' x.val y.val)⟩⟩
    have hPhi_le : commutator G ≤ frattini G := hG2.commutator_le_frattini
    have hPhi_idx : 4 ≤ (frattini G).index := by
      rw [hG2.index_frattini_eq_pow_rank]
      have hr2 : 2 ≤ Group.rank G := by
        by_contra hlt; exact hG_nc (Group.isCyclic_iff_rank_le_one.mpr (by omega))
      exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hr2)
    have hidx_pos : 0 < (commutator G).index := by
      rw [Subgroup.index_eq_card]; exact Nat.card_pos
    exact le_trans hPhi_idx (Nat.le_of_dvd hidx_pos (Subgroup.index_dvd_of_le hPhi_le))
  have hG'_idx_ne4 : (commutator G).index ≠ 4 := fun h4 ↦
    hnmc (IsMaximalClassPGroup.of_index_commutator_eq_four (by omega) hcard h4)
  have hc_eq : c = m - 2 := by
    have hmul := (commutator G).card_mul_index
    rw [hc, hcard] at hmul
    have hidx_gt : 4 < (commutator G).index := by omega
    have hlt_pow : 2 ^ c * 4 < 2 ^ (m + 1) := by
      calc 2 ^ c * 4 < 2 ^ c * (commutator G).index :=
            Nat.mul_lt_mul_of_pos_left hidx_gt (by positivity)
        _ = 2 ^ (m + 1) := hmul
    rw [show 2 ^ c * 4 = 2 ^ (c + 2) by rw [pow_add]; norm_num] at hlt_pow
    have hclt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
    omega
  have hG'_eq : commutator G = (commutator M₀).map M₀.subtype :=
    (Subgroup.eq_of_le_of_card_ge hM₀'_le_G' (by rw [hc, hc_eq, hM₀'_card])).symm
  have hG'_card : Nat.card (commutator G) = 2 ^ (m - 2) := by rw [hc, hc_eq]
  have hG'_cyc : IsCyclic (commutator G) := by
    obtain ⟨A, hAcyc, hAidx⟩ := hM₀mc.exists_isCyclic_index_eq_two
    have hAnorm : A.Normal := Subgroup.normal_of_index_eq_two hAidx
    have hcomm_le_A : commutator M₀ ≤ A := by
      have hQcomm : IsMulCommutative (M₀ ⧸ A) :=
        (isCyclic_of_prime_card (p := 2) (A.index_eq_card.symm.trans hAidx)).isMulCommutative
      rw [_root_.commutator_def, Subgroup.commutator_le]
      intro x _ y _
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' A (x * y * x⁻¹ * y⁻¹) = 1
      simp only [map_mul, map_inv, mul_comm' (QuotientGroup.mk' A x) (QuotientGroup.mk' A y)]
      group
    have hcomm_cyc : IsCyclic (commutator M₀) := by
      have : IsCyclic ((commutator M₀).subgroupOf A) := inferInstance
      exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hcomm_le_A)
        (Subgroup.subgroupOfEquivOfLe hcomm_le_A).surjective
    rw [hG'_eq]
    let eM := Subgroup.equivMapOfInjective (commutator M₀) M₀.subtype M₀.subtype_injective
    exact isCyclic_of_surjective eM eM.surjective
  let N : Subgroup G := (commutator G).agemo 2 1
  have hN_le_G' : N ≤ commutator G := Subgroup.agemo_le_self
  have hN_norm : N.Normal := Subgroup.agemo_normal (H := commutator G) (p := 2) (k := 1)
  have hN_card : Nat.card N = 2 ^ (m - 3) := by
    obtain ⟨w, hw⟩ := hG'_cyc.exists_generator
    have hw_ord : orderOf (w : G) = 2 ^ (m - 2) := by
      rw [Subgroup.orderOf_coe, ← Nat.card_zpowers,
        show Subgroup.zpowers w = ⊤ from eq_top_iff.mpr fun y _ ↦ hw y,
        Nat.card_congr Subgroup.topEquiv.toEquiv, hG'_card]
    have hN_eq : N = Subgroup.zpowers ((w : G) ^ 2) := by
      refine le_antisymm ?_ ?_
      · rw [Subgroup.agemo_le_iff]
        intro y hy
        obtain ⟨t, ht⟩ := hw ⟨y, hy⟩
        have hy_eq : y = (w : G) ^ t := (congrArg Subtype.val ht).symm
        rw [pow_one, hy_eq, show ((w : G) ^ t) ^ (2 : ℕ) = ((w : G) ^ (2 : ℕ)) ^ t by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]]
        exact Subgroup.zpow_mem_zpowers _ t
      · rw [Subgroup.zpowers_le]
        simpa using Subgroup.pow_mem_agemo (p := 2) (k := 1) w.property
    rw [hN_eq, Nat.card_zpowers, orderOf_pow, hw_ord,
      Nat.gcd_eq_right (dvd_pow_self 2 (by omega)),
      show 2 ^ (m - 2) / 2 = 2 ^ (m - 3) by
        conv_lhs => rw [show m - 2 = (m - 3) + 1 by omega, pow_succ]
        exact Nat.mul_div_cancel _ (by decide)]
  let π := QuotientGroup.mk' N
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hQcard : Nat.card (G ⧸ N) = 16 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [hcard, hN_card, show 2 ^ (m + 1) = 16 * 2 ^ (m - 3) by
      have : m + 1 = 4 + (m - 3) := by omega
      rw [this, pow_add]; norm_num] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) _) hmul.symm
  have hQcomm_map : commutator (G ⧸ N) = (commutator G).map π := by
    rw [_root_.commutator_def, _root_.commutator_def,
      ← Subgroup.map_top_of_surjective π hπ_surj, Subgroup.map_commutator]
  have hQcomm_card : Nat.card (commutator (G ⧸ N)) = 2 := by
    have hmul := Subgroup.relIndex_mul_card (H := N) (K := commutator G)
    rw [inf_of_le_left hN_le_G', hN_card, hG'_card,
      show 2 ^ (m - 2) = 2 * 2 ^ (m - 3) by rw [← pow_succ']; congr 1; omega] at hmul
    have hrel : N.relIndex (commutator G) = 2 :=
      Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) _) hmul
    have hker := Subgroup.relIndex_ker π (K := commutator G)
    rw [QuotientGroup.ker_mk', hrel] at hker
    rw [hQcomm_map, ← hker]
  have hQ2 : IsPGroup 2 (G ⧸ N) := hG2.to_quotient N
  have hQnilp : Group.IsNilpotent (G ⧸ N) := hQ2.isNilpotent
  have hQcomm_le_center : commutator (G ⧸ N) ≤ Subgroup.center (G ⧸ N) := by
    have hne : commutator (G ⧸ N) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Subgroup.card_bot] at hQcomm_card; omega
    obtain ⟨z, ⟨hz1, hz2⟩, hord⟩ :=
      hQ2.exists_mem_inf_center_orderOf_eq_prime (N := commutator (G ⧸ N)) hne
    have heq : commutator (G ⧸ N) = Subgroup.zpowers z :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz1)
        (by rw [Nat.card_zpowers, hord, hQcomm_card])).symm
    rw [heq, Subgroup.zpowers_le]; exact hz2
  have hQ_sq_center : ∀ x : G ⧸ N, x ^ 2 ∈ Subgroup.center (G ⧸ N) := by
    intro x
    rw [Subgroup.mem_center_iff]
    intro y
    have hcomm_mem : x⁻¹ * y⁻¹ * x * y ∈ commutator (G ⧸ N) := by
      have : x⁻¹ * y⁻¹ * x * y = ⁅x⁻¹, y⁻¹⁆ := by rw [commutatorElement_def]; group
      rw [this]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    set c := x⁻¹ * y⁻¹ * x * y
    have hxy : y * x = x * y * c⁻¹ := by simp only [c]; group
    have hc_z : ∀ g, g * c⁻¹ = c⁻¹ * g :=
      Subgroup.mem_center_iff.mp (hQcomm_le_center ((commutator (G ⧸ N)).inv_mem hcomm_mem))
    have hc2 : c⁻¹ ^ 2 = 1 := by
      have hdvd := orderOf_dvd_natCard (⟨c⁻¹, (commutator (G ⧸ N)).inv_mem hcomm_mem⟩ :
        commutator (G ⧸ N))
      rw [← Subgroup.orderOf_coe, hQcomm_card] at hdvd
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd
    calc y * x ^ 2 = (y * x) * x := by rw [sq]; group
      _ = x * y * (c⁻¹ * x) := by rw [hxy]; group
      _ = x * (y * x) * c⁻¹ := by rw [← hc_z x]; group
      _ = x * (x * y * c⁻¹) * c⁻¹ := by rw [hxy]
      _ = x ^ 2 * y * (c⁻¹ ^ 2) := by rw [sq, sq]; group
      _ = x ^ 2 * y := by rw [hc2, mul_one]
  have hM_mc_iff : ∀ M : Subgroup G, IsCoatom M →
      (IsMaximalClassPGroup 2 M ↔ ¬ IsMulCommutative (M.map π)) := by
    intro M hMco
    have hMidx : M.index = 2 := (hG2.normal_and_index_eq_prime_of_isCoatom hMco).2
    have hMcard : Nat.card M = 2 ^ m := by
      have hmul := M.card_mul_index
      rw [hMidx, hcard, pow_succ] at hmul
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul
    have hM'_le_G' : (commutator M).map M.subtype ≤ commutator G := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    have hM'_card_eq : Nat.card ((commutator M).map M.subtype) = Nat.card (commutator M) :=
      (Nat.card_congr (Subgroup.equivMapOfInjective _ M.subtype M.subtype_injective).toEquiv).symm
    rw [IsMaximalClassPGroup.two_iff_index_commutator_eq_four hm3 hMcard]
    have hidx4_iff : (commutator M).index = 4 ↔ (commutator M).map M.subtype = commutator G := by
      constructor
      · intro h4
        have hMc : Nat.card (commutator M) = 2 ^ (m - 2) := by
          have hmul := (commutator M).card_mul_index
          rw [h4, hMcard, show 2 ^ m = 2 ^ (m - 2) * 4 by
            conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
            norm_num] at hmul
          exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) hmul
        exact Subgroup.eq_of_le_of_card_ge hM'_le_G' (by rw [hM'_card_eq, hMc, hG'_card])
      · intro heq
        have hMc : Nat.card (commutator M) = 2 ^ (m - 2) := by
          rw [← hM'_card_eq, heq, hG'_card]
        have hmul := (commutator M).card_mul_index
        rw [hMc, hMcard, show 2 ^ m = 2 ^ (m - 2) * 4 by
          conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
          norm_num] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) _) hmul
    rw [hidx4_iff]
    have heq_iff_not_le_N : (commutator M).map M.subtype = commutator G ↔
        ¬ (commutator M).map M.subtype ≤ N := by
      constructor
      · intro heq hle
        rw [heq] at hle
        have hle_card := Subgroup.card_le_of_le hle
        rw [hG'_card, hN_card] at hle_card
        have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : m - 3 < m - 2)
        omega
      · intro hnot
        have hle_sub := hM'_le_G'
        by_contra hne
        have hlt_card : Nat.card ((commutator M).map M.subtype) < 2 ^ (m - 2) := by
          rw [← hG'_card]
          exact Nat.lt_of_le_of_ne (Subgroup.card_le_of_le hle_sub) fun hceq ↦
            hne (Subgroup.eq_of_le_of_card_ge hle_sub hceq.ge)
        obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (hG'_card ▸ Subgroup.card_dvd_of_le hle_sub)
        have hr_le : r ≤ m - 3 := by
          have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hr ▸ hlt_card); omega
        apply hnot
        intro x hx
        have hxG' : x ∈ commutator G := hle_sub hx
        have hord_x : orderOf x ∣ 2 ^ (m - 3) := by
          have h1 := orderOf_dvd_natCard (⟨x, hx⟩ : (commutator M).map M.subtype)
          rw [← Subgroup.orderOf_coe, hr] at h1
          exact h1.trans (Nat.pow_dvd_pow 2 hr_le)
        obtain ⟨w, hw⟩ := hG'_cyc.exists_generator
        have hw_ord : orderOf (w : G) = 2 ^ (m - 2) := by
          rw [Subgroup.orderOf_coe, ← Nat.card_zpowers,
            show Subgroup.zpowers w = ⊤ from eq_top_iff.mpr fun y _ ↦ hw y,
            Nat.card_congr Subgroup.topEquiv.toEquiv, hG'_card]
        obtain ⟨t, ht⟩ := hw ⟨x, hxG'⟩
        have hx_eq : x = (w : G) ^ t := (congrArg Subtype.val ht).symm
        have hpow1 : (w : G) ^ (t * ((2 ^ (m - 3) : ℕ) : ℤ)) = 1 := by
          rw [zpow_mul, ← hx_eq, zpow_natCast]
          exact orderOf_dvd_iff_pow_eq_one.mp hord_x
        have h2m2_dvd : ((2 ^ (m - 2) : ℕ) : ℤ) ∣ t * ((2 ^ (m - 3) : ℕ) : ℤ) := by
          have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hpow1
          simpa [hw_ord] using h1
        have h2dvd_t : (2 : ℤ) ∣ t := by
          rw [show ((2 ^ (m - 2) : ℕ) : ℤ) = ((2 ^ (m - 3) : ℕ) : ℤ) * 2 by
            push_cast; rw [← pow_succ]; congr 1; omega, mul_comm t] at h2m2_dvd
          exact (mul_dvd_mul_iff_left (by positivity : ((2 ^ (m - 3) : ℕ) : ℤ) ≠ 0)).mp h2m2_dvd
        obtain ⟨s, rfl⟩ := h2dvd_t
        rw [hx_eq, zpow_mul, zpow_two, ← sq]
        have hw2 : (w : G) ^ 2 ∈ N := by
          simpa using Subgroup.pow_mem_agemo (p := 2) (k := 1) w.property
        exact N.zpow_mem hw2 s
    rw [heq_iff_not_le_N]
    constructor
    · intro hnot hcomm
      apply hnot
      rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.commutator_le]
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
      rw [← QuotientGroup.eq_one_iff, commutatorElement_def]
      change π ((x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹) = 1
      have hxy : π (x : G) * π (y : G) = π (y : G) * π (x : G) :=
        congrArg Subtype.val
          (mul_comm' (⟨π x.val, ⟨x.val, x.property, rfl⟩⟩ : M.map π)
            ⟨π y.val, ⟨y.val, y.property, rfl⟩⟩)
      simp only [map_mul, map_inv, hxy]; group
    · intro hnot hle
      apply hnot
      refine ⟨⟨fun ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ ↦ Subtype.ext ?_⟩⟩
      change π x * π y = π y * π x
      have hcomm_mem : ⁅x, y⁆ ∈ (commutator M).map M.subtype := by
        rw [_root_.commutator_def, Subgroup.map_commutator]
        exact Subgroup.commutator_mem_commutator ⟨⟨x, hx⟩, trivial, rfl⟩ ⟨⟨y, hy⟩, trivial, rfl⟩
      have h1 : π (x * y * x⁻¹ * y⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (hle hcomm_mem)
      simp only [map_mul, map_inv] at h1
      calc π x * π y = (π x * π y * (π x)⁻¹ * (π y)⁻¹) * (π y * π x) := by group
        _ = 1 * (π y * π x) := by rw [h1]
        _ = π y * π x := one_mul _
  have hQ_not_comm : ¬ IsMulCommutative (G ⧸ N) := fun hcomm ↦
    (hM_mc_iff M₀ hM₀co).mp hM₀mc ⟨⟨fun x y ↦ Subtype.ext (mul_comm' x.val y.val)⟩⟩
  have hN_le_Phi : N ≤ frattini G := le_trans hN_le_G' hG2.commutator_le_frattini
  have hker_π : π.ker = N := QuotientGroup.ker_mk' N
  let eMax : {M : Subgroup G | IsCoatom M ∧ IsMaximalClassPGroup 2 M} ≃
      {L : Subgroup (G ⧸ N) | IsCoatom L ∧ ¬ IsMulCommutative L} :=
    { toFun := fun ⟨M, hMco, hMmc⟩ ↦
        have hNM : π.ker ≤ M := by
          rw [hker_π]; exact le_trans hN_le_Phi (frattini_le_coatom hMco)
        have hLco : IsCoatom (M.map π) := by
          refine ⟨fun htop ↦ hMco.1 ?_, fun L hL ↦ ?_⟩
          · rw [← Subgroup.comap_map_eq_self hNM, htop, Subgroup.comap_top]
          · have hML : M < L.comap π := lt_of_le_of_ne
              (by rw [← Subgroup.comap_map_eq_self hNM]; exact Subgroup.comap_mono hL.le)
              (fun heq ↦ hL.ne
                (by rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj L, ← heq]))
            rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj L, hMco.2 _ hML,
              Subgroup.map_top_of_surjective π hπ_surj]
        ⟨M.map π, hLco, (hM_mc_iff M hMco).mp hMmc⟩
      invFun := fun ⟨L, hLco, hLnc⟩ ↦
        have hMco : IsCoatom (L.comap π) := by
          refine ⟨fun htop ↦ hLco.1 ?_, fun M hM ↦ ?_⟩
          · rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj L, htop,
              Subgroup.map_top_of_surjective π hπ_surj]
          · have hNM : π.ker ≤ M := le_trans (Subgroup.ker_le_comap π L) hM.le
            have hLM : L < M.map π := lt_of_le_of_ne
              (by
                rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj L]
                exact Subgroup.map_mono hM.le)
              (fun heq ↦ hM.ne (by rw [← Subgroup.comap_map_eq_self hNM, ← heq]))
            rw [← Subgroup.comap_map_eq_self hNM, hLco.2 _ hLM, Subgroup.comap_top]
        ⟨L.comap π, hMco, (hM_mc_iff (L.comap π) hMco).mpr
          (by rwa [Subgroup.map_comap_eq_self_of_surjective hπ_surj L])⟩
      left_inv := fun ⟨M, hMco, _⟩ ↦ Subtype.ext <|
        Subgroup.comap_map_eq_self (by
          rw [hker_π]; exact le_trans hN_le_Phi (frattini_le_coatom hMco))
      right_inv := fun ⟨L, _, _⟩ ↦
        Subtype.ext (Subgroup.map_comap_eq_self_of_surjective hπ_surj L) }
  rw [Nat.card_congr eMax]
  have hZ_card : Nat.card (Subgroup.center (G ⧸ N)) = 4 := by
    have hdvd : Nat.card (Subgroup.center (G ⧸ N)) ∣ 2 ^ 4 := by
      simpa [hQcard] using (Subgroup.center (G ⧸ N)).card_subgroup_dvd_card
    obtain ⟨z, hz_le, hz⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hz_ge1 : 1 ≤ z := by
      have : 2 ∣ 2 ^ z := by
        rw [← hz, ← hQcomm_card]; exact Subgroup.card_dvd_of_le hQcomm_le_center
      exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (by simpa using this)
    have hz_le2 : z ≤ 2 := by
      by_contra h3
      have hcard_q : Nat.card ((G ⧸ N) ⧸ Subgroup.center (G ⧸ N)) ≤ 2 := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (G ⧸ N))
        rw [hQcard, hz] at hmul
        have h8 : 8 ≤ 2 ^ z :=
          le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
        by_contra hgt
        have h3q : 3 ≤ Nat.card ((G ⧸ N) ⧸ Subgroup.center (G ⧸ N)) := by omega
        have : 24 ≤ Nat.card ((G ⧸ N) ⧸ Subgroup.center (G ⧸ N)) * 2 ^ z :=
          le_trans (by decide : 24 ≤ 3 * 8) (Nat.mul_le_mul h3q h8)
        omega
      have hcyc_q : IsCyclic ((G ⧸ N) ⧸ Subgroup.center (G ⧸ N)) := by
        have hpos : 0 < Nat.card ((G ⧸ N) ⧸ Subgroup.center (G ⧸ N)) := Nat.card_pos
        interval_cases hq : Nat.card ((G ⧸ N) ⧸ Subgroup.center (G ⧸ N))
        · have : Subsingleton ((G ⧸ N) ⧸ Subgroup.center (G ⧸ N)) :=
            Finite.card_le_one_iff_subsingleton.mp hq.le
          infer_instance
        · exact isCyclic_of_prime_card (p := 2) hq
      exact hQ_not_comm (isMulCommutative_of_isCyclic_quotient_center_self (G ⧸ N))
    have hz_ne1 : z ≠ 1 := fun hz1 ↦ by
      have hZ2 : Nat.card (Subgroup.center (G ⧸ N)) = 2 := by rw [hz, hz1, pow_one]
      have hZeq : commutator (G ⧸ N) = Subgroup.center (G ⧸ N) :=
        Subgroup.eq_of_le_of_card_ge hQcomm_le_center (by rw [hQcomm_card, hZ2])
      have hPhi_eq : frattini (G ⧸ N) = Subgroup.center (G ⧸ N) := by
        rw [hQ2.frattini_eq_top_agemo_sup_commutator]
        refine le_antisymm (sup_le ?_ hQcomm_le_center) (le_trans hZeq.ge le_sup_right)
        rw [Subgroup.agemo_le_iff]
        intro x _; simpa using hQ_sq_center x
      have hextra : IsExtraspecialPGroup 2 (G ⧸ N) :=
        isExtraspecialPGroup_iff.mpr ⟨hQ2, hPhi_eq.trans hZeq.symm, hZeq, hZ2⟩
      obtain ⟨r, -, -, -, hr_card⟩ := hextra.exists_rank_and_natCard
      rw [hQcard] at hr_card
      have h4 : 2 * r + 1 = 4 :=
        Nat.pow_right_injective (by decide : 1 < 2) (hr_card.symm.trans (by decide : 16 = 2 ^ 4))
      omega
    have hz2 : z = 2 := by omega
    rw [hz, hz2]
    decide
  have hL_ab_iff : ∀ L : Subgroup (G ⧸ N), IsCoatom L →
      (IsMulCommutative L ↔ Subgroup.center (G ⧸ N) ≤ L) := by
    intro L hLco
    have hLidx : L.index = 2 := (hQ2.normal_and_index_eq_prime_of_isCoatom hLco).2
    have hLcard : Nat.card L = 8 := by
      have hmul := L.card_mul_index
      rw [hLidx, hQcard] at hmul; omega
    constructor
    · intro hLcomm
      by_contra hnot
      obtain ⟨u, huZ, huL⟩ : ∃ u ∈ Subgroup.center (G ⧸ N), u ∉ L := by
        by_contra hall; push Not at hall; exact hnot hall
      have hcoset_u : ∀ g : G ⧸ N, g ∈ L ∨ ∃ x ∈ L, g = x * u := by
        intro g
        by_cases hg : g ∈ L
        · exact Or.inl hg
        · right
          have hLnorm : L.Normal := Subgroup.normal_of_index_eq_two hLidx
          have hcardQL : Nat.card ((G ⧸ N) ⧸ L) = 2 := L.index_eq_card.symm.trans hLidx
          have hgu : QuotientGroup.mk' L g = QuotientGroup.mk' L u := by
            have hne_g : QuotientGroup.mk' L g ≠ 1 := fun h1 ↦
              hg ((QuotientGroup.eq_one_iff g).mp h1)
            have hne_u : QuotientGroup.mk' L u ≠ 1 := fun h1 ↦
              huL ((QuotientGroup.eq_one_iff u).mp h1)
            by_contra hne
            have h3 : 3 ≤ Nat.card ((G ⧸ N) ⧸ L) := by
              let _ := Fintype.ofFinite ((G ⧸ N) ⧸ L)
              rw [Nat.card_eq_fintype_card]
              have hsub : ({1, QuotientGroup.mk' L g, QuotientGroup.mk' L u} :
                  Finset ((G ⧸ N) ⧸ L)).card ≤ Fintype.card ((G ⧸ N) ⧸ L) := Finset.card_le_univ _
              have hcard3 : ({1, QuotientGroup.mk' L g, QuotientGroup.mk' L u} :
                  Finset ((G ⧸ N) ⧸ L)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hne_g.symm, hne_u.symm⟩
              omega
            omega
          have hmem : g * u⁻¹ ∈ L := by
            rw [← QuotientGroup.eq_one_iff]
            change QuotientGroup.mk' L (g * u⁻¹) = 1
            rw [map_mul, map_inv, hgu, mul_inv_cancel]
          exact ⟨g * u⁻¹, hmem, by group⟩
      have hcommL : ∀ {x y : G ⧸ N}, x ∈ L → y ∈ L → x * y = y * x := fun {x y} hx hy ↦
        congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : L) ⟨y, hy⟩)
      exact hQ_not_comm ⟨⟨fun g₁ g₂ ↦ by
        have hu_c : ∀ x : G ⧸ N, x * u = u * x := Subgroup.mem_center_iff.mp huZ
        rcases hcoset_u g₁ with hg₁ | ⟨x₁, hx₁, rfl⟩ <;>
          rcases hcoset_u g₂ with hg₂ | ⟨x₂, hx₂, rfl⟩
        · exact hcommL hg₁ hg₂
        · calc g₁ * (x₂ * u) = (g₁ * x₂) * u := by group
            _ = (x₂ * g₁) * u := by rw [hcommL hg₁ hx₂]
            _ = x₂ * (g₁ * u) := by group
            _ = x₂ * (u * g₁) := by rw [hu_c g₁]
            _ = x₂ * u * g₁ := by group
        · calc x₁ * u * g₂ = x₁ * (u * g₂) := by group
            _ = x₁ * (g₂ * u) := by rw [← hu_c g₂]
            _ = (x₁ * g₂) * u := by group
            _ = (g₂ * x₁) * u := by rw [hcommL hx₁ hg₂]
            _ = g₂ * (x₁ * u) := by group
        · calc x₁ * u * (x₂ * u) = x₁ * (u * x₂) * u := by group
            _ = x₁ * (x₂ * u) * u := by rw [← hu_c x₂]
            _ = (x₁ * x₂) * (u * u) := by group
            _ = (x₂ * x₁) * (u * u) := by rw [hcommL hx₁ hx₂]
            _ = x₂ * (x₁ * u) * u := by group
            _ = x₂ * (u * x₁) * u := by rw [hu_c x₁]
            _ = x₂ * u * (x₁ * u) := by group⟩⟩
    · intro hZL
      let Zsub : Subgroup L := (Subgroup.center (G ⧸ N)).subgroupOf L
      have hZsub_le : Zsub ≤ Subgroup.center L := fun ⟨x, _⟩ hx ↦
        Subgroup.mem_center_iff.mpr fun ⟨y, _⟩ ↦ Subtype.ext (Subgroup.mem_center_iff.mp hx y)
      have hZsub_norm : Zsub.Normal := Subgroup.normal_of_le_center hZsub_le
      have hQ_card2 : Nat.card (L ⧸ Zsub) = 2 := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Zsub
        rw [hLcard, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZL).toEquiv, hZ_card] at hmul
        omega
      have hcyc_Q : IsCyclic (L ⧸ Zsub) := isCyclic_of_prime_card (p := 2) hQ_card2
      exact (QuotientGroup.mk' Zsub).isMulCommutative_of_isCyclic_of_ker_le_center
        (by rwa [QuotientGroup.ker_mk'])
  have hZ_lt_top : Subgroup.center (G ⧸ N) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have h1 : Nat.card (Subgroup.center (G ⧸ N)) = 16 := by
      rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hQcard]
    omega
  have htot_odd : Nat.card {L : Subgroup (G ⧸ N) | IsCoatom L} ≡ 1 [MOD 2] := by
    have hbot_lt : (⊥ : Subgroup (G ⧸ N)) < ⊤ := lt_top_iff_ne_top.mpr fun hbot ↦ by
      have : Nat.card (⊥ : Subgroup (G ⧸ N)) = 16 := by
        rw [hbot, Nat.card_congr Subgroup.topEquiv.toEquiv, hQcard]
      rw [Subgroup.card_bot] at this; omega
    have h := hQ2.natCard_isCoatom_ge_modEq_one hbot_lt
    have heq : {L : Subgroup (G ⧸ N) | IsCoatom L ∧ ⊥ ≤ L} =
        {L : Subgroup (G ⧸ N) | IsCoatom L} := by
      ext L; simp
    rwa [heq] at h
  have hab_odd : Nat.card {L : Subgroup (G ⧸ N) | IsCoatom L ∧ Subgroup.center (G ⧸ N) ≤ L} ≡
      1 [MOD 2] := hQ2.natCard_isCoatom_ge_modEq_one hZ_lt_top
  have hfinQSub : Finite (Subgroup (G ⧸ N)) :=
    Finite.of_injective (fun K : Subgroup (G ⧸ N) ↦ (K : Set (G ⧸ N))) SetLike.coe_injective
  let eSplit : {L : Subgroup (G ⧸ N) | IsCoatom L} ≃
      {L : Subgroup (G ⧸ N) | IsCoatom L ∧ Subgroup.center (G ⧸ N) ≤ L} ⊕
      {L : Subgroup (G ⧸ N) | IsCoatom L ∧ ¬ IsMulCommutative L} :=
    { toFun := fun ⟨L, hL⟩ ↦
        if hZ : Subgroup.center (G ⧸ N) ≤ L then Sum.inl ⟨L, hL, hZ⟩
        else Sum.inr ⟨L, hL, mt (hL_ab_iff L hL).mp hZ⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨L, hL, _⟩ => ⟨L, hL⟩
        | Sum.inr ⟨L, hL, _⟩ => ⟨L, hL⟩
      left_inv := fun ⟨L, hL⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨L, hL, hZ⟩ | ⟨L, hL, hnc⟩
        · dsimp only; exact dite_eq_left hZ
        · dsimp only
          have hnot : ¬ Subgroup.center (G ⧸ N) ≤ L := fun hZ ↦ hnc ((hL_ab_iff L hL).mpr hZ)
          exact dite_eq_right hnot }
  have hsum := Nat.card_congr eSplit
  rw [Nat.card_sum] at hsum
  rw [Nat.ModEq] at htot_odd hab_odd
  omega

private lemma two_group_congruences_aux :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Finite G],
      Nat.card G = 2 ^ n → ¬ IsCyclic G → ¬ IsMaximalClassPGroup 2 G →
        Nat.card (Group.cyclicSubgroupsOfOrder 2 G) % 2 = 1 ∧
        ∀ k : ℕ, 2 ≤ k → 2 ∣ Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k) G) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ hcard hnc _
    exfalso
    rw [pow_zero] at hcard
    have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcard.le
    exact hnc inferInstance
  | succ m ih =>
    intro G _ _ hcard hnc hnmc
    have hG : IsPGroup 2 G := IsPGroup.of_card hcard
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, zero_add, pow_one] at hcard
      exact hnc (isCyclic_of_prime_card hcard)
    have hC2_odd : Nat.card (Group.cyclicSubgroupsOfOrder 2 G) % 2 = 1 := by
      have hpart := Group.natCard_eq_sum_divisors_totient_mul_cyclicSubgroupsOfOrder (G := G)
      rw [hcard, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map] at hpart
      simp only [Function.Embedding.coeFn_mk] at hpart
      obtain ⟨r, hr⟩ : ∃ r, m + 1 + 1 = r + 2 := ⟨m, by omega⟩
      rw [hr, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_one,
        Nat.totient_one, one_mul, Group.natCard_cyclicSubgroupsOfOrder_one,
        Nat.totient_two, one_mul] at hpart
      have htail_even : 2 ∣ ∑ i ∈ Finset.range r,
          (2 ^ (i + 1 + 1)).totient *
            Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ (i + 1 + 1)) G) := by
        refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left ?_ _
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
        simp only [Nat.reduceSub, mul_one]
        exact dvd_pow_self 2 (by omega)
      obtain ⟨a, ha⟩ : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
      obtain ⟨b, hb⟩ := htail_even
      omega
    refine ⟨hC2_odd, fun k hk ↦ ?_⟩
    by_cases hm : m = 1
    · subst hm
      have hemp : Group.cyclicSubgroupsOfOrder (2 ^ k) G = ∅ := by
        ext H
        simp only [Group.mem_cyclicSubgroupsOfOrder_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hHcyc, hHcard⟩
        have hle : 2 ^ k ≤ 2 ^ 2 := by
          rw [← hHcard, ← hcard]
          exact Nat.le_of_dvd Nat.card_pos H.card_subgroup_dvd_card
        have hk2 : k = 2 := by
          have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle; omega
        subst hk2
        have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (hHcard.trans hcard.symm)
        have : IsCyclic (⊤ : Subgroup G) := htop ▸ hHcyc
        exact hnc (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)
      rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]
      exact dvd_zero 2
    classical
    have : Group.IsNilpotent G := hG.isNilpotent
    have hfinSub : Finite (Subgroup G) :=
      Finite.of_injective (fun K : Subgroup G ↦ (K : Set G)) SetLike.coe_injective
    let Ms := (Set.toFinite {M : Subgroup G | IsCoatom M}).toFinset
    have hM_info : ∀ M ∈ Ms, IsPGroup 2 M ∧ Nat.card M = 2 ^ m := fun M hM ↦ by
      have hMco : IsCoatom M := (Set.Finite.mem_toFinset _).mp hM
      have hMidx : M.index = 2 := (hG.normal_and_index_eq_prime_of_isCoatom hMco).2
      have hmul := M.card_mul_index
      rw [hMidx, hcard, pow_succ] at hmul
      exact ⟨hG.to_subgroup M, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul⟩
    by_cases hcycM : ∃ M ∈ Ms, IsCyclic M
    · obtain ⟨M₀, hM₀s, hM₀cyc⟩ := hcycM
      have hM₀idx : M₀.index = 2 :=
        (hG.normal_and_index_eq_prime_of_isCoatom ((Set.Finite.mem_toFinset _).mp hM₀s)).2
      rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hnc hM₀idx with
        hP | ⟨hn4, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨hn4, ⟨e⟩⟩
      · rcases hP with ⟨e⟩
        rw [e.natCard_cyclicSubgroupsOfOrder_eq (2 ^ k)]
        have hord_eq : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (m + 1 - 1))),
            orderOf x = 2 ^ k ↔ orderOf x.2 = 2 ^ k := by
          intro ⟨u, v⟩
          rw [Prod.orderOf_mk]
          have hu_dvd : orderOf u ∣ 2 := by
            simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using
              _root_.orderOf_dvd_natCard u
          constructor
          · intro hlcm
            obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hlcm ▸ Nat.dvd_lcm_right _ _)
            have hr_eq : r = k := by
              by_contra hne
              have hr_le : r ≤ k := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
                (hr ▸ hlcm ▸ Nat.dvd_lcm_right _ _)
              have hv_dvd' : orderOf v ∣ 2 ^ (k - 1) := hr ▸ Nat.pow_dvd_pow 2 (by omega)
              have hu_dvd' : orderOf u ∣ 2 ^ (k - 1) :=
                hu_dvd.trans (Nat.pow_dvd_pow 2 (by omega : 1 ≤ k - 1))
              have hlcm_dvd : 2 ^ k ∣ 2 ^ (k - 1) := hlcm ▸ Nat.lcm_dvd hu_dvd' hv_dvd'
              have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hlcm_dvd
              omega
            rw [hr, hr_eq]
          · intro hv
            rw [hv, Nat.lcm_eq_right (hu_dvd.trans (dvd_pow_self 2 (by omega)))]
        have hslice_prod : Nat.card (Monoid.orderSlice (2 ^ k)
              (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (m + 1 - 1))))) =
            2 * Nat.card (Monoid.orderSlice (2 ^ k) (Multiplicative (ZMod (2 ^ (m + 1 - 1))))) := by
          let eS : Monoid.orderSlice (2 ^ k)
              (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (m + 1 - 1)))) ≃
              Multiplicative (ZMod 2) ×
                Monoid.orderSlice (2 ^ k) (Multiplicative (ZMod (2 ^ (m + 1 - 1)))) :=
            { toFun := fun ⟨⟨u, v⟩, h⟩ ↦ ⟨u, ⟨v, (hord_eq ⟨u, v⟩).mp h⟩⟩
              invFun := fun ⟨u, ⟨v, h⟩⟩ ↦ ⟨⟨u, v⟩, (hord_eq ⟨u, v⟩).mpr h⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [Nat.card_congr eS, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        rw [Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder,
          Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder] at hslice_prod
        have htot_pos : 0 < (2 ^ k).totient := Nat.totient_pos.mpr (pow_pos (by decide) k)
        have hcancel : Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k)
              (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (m + 1 - 1))))) =
            2 * Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k)
              (Multiplicative (ZMod (2 ^ (m + 1 - 1))))) :=
          Nat.mul_left_cancel htot_pos (by linarith)
        rw [hcancel]
        exact dvd_mul_right 2 _
      · rw [e.natCard_cyclicSubgroupsOfOrder_eq (2 ^ k)]
        set t : ℕ := m + 1 - 3
        have ht1 : 1 ≤ t := by omega
        have : Finite (ModularMaximalCyclicGroup 2 t) :=
          Nat.finite_of_card_ne_zero (by rw [ModularMaximalCyclicGroup.nat_card]; positivity)
        have hmod_ord : ∀ i : ZMod (2 ^ (t + 2)),
            orderOf (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ :
              ModularMaximalCyclicGroup 2 t) =
              if orderOf (Multiplicative.ofAdd i : Multiplicative (ZMod (2 ^ (t + 2)))) ≤ 2 then 2
              else orderOf (Multiplicative.ofAdd i : Multiplicative (ZMod (2 ^ (t + 2)))) := by
          intro i
          let g : ModularMaximalCyclicGroup 2 t := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
          have hg2 : g ^ 2 = SemidirectProduct.inl
              (Multiplicative.ofAdd (((2 + 2 ^ (t + 1) : ℕ) : ZMod (2 ^ (t + 2))) * i)) := by
            have hcast1 : (ZMod.cast (1 : ZMod 2) : ℤ) = 1 := rfl
            rw [sq]
            refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
            · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, toAdd_mul,
                SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd, hcast1, zpow_one,
                ModularMaximalCyclicGroup.val_scaleUnit, g]
              push_cast; ring
            · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
              rw [← ofAdd_add]; decide
          have hg_ne1 : g ≠ 1 := fun h1 ↦
            absurd (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h1))
              (by decide : (1 : ZMod 2) ≠ 0)
          have hu_odd : Nat.Coprime (1 + 2 ^ t) (2 ^ (t + 2)) :=
            Nat.Coprime.pow_right (t + 2) <| by
              rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
              have h2t : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
              omega
          have hord_g2 : orderOf (g ^ 2) =
              orderOf ((Multiplicative.ofAdd i : Multiplicative (ZMod (2 ^ (t + 2)))) ^ 2) := by
            rw [hg2, orderOf_injective _ SemidirectProduct.inl_injective]
            have hmul_eq : ((2 + 2 ^ (t + 1) : ℕ) : ZMod (2 ^ (t + 2))) * i =
                ((1 + 2 ^ t : ℕ) : ZMod (2 ^ (t + 2))) * (2 * i) := by
              have hnat : 2 + 2 ^ (t + 1) = (1 + 2 ^ t) * 2 := by rw [pow_succ]; ring
              rw [hnat]; push_cast; ring
            rw [hmul_eq, ← nsmul_eq_mul, ofAdd_nsmul, orderOf_pow]
            have h2i : (Multiplicative.ofAdd (2 * i) : Multiplicative (ZMod (2 ^ (t + 2)))) =
                (Multiplicative.ofAdd i) ^ 2 := by
              rw [← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
            rw [h2i]
            have hdvd_ord : orderOf ((Multiplicative.ofAdd i :
                Multiplicative (ZMod (2 ^ (t + 2)))) ^ 2) ∣ 2 ^ (t + 2) := by
              simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using
                _root_.orderOf_dvd_natCard ((Multiplicative.ofAdd i :
                  Multiplicative (ZMod (2 ^ (t + 2)))) ^ 2)
            rw [(hu_odd.coprime_dvd_right hdvd_ord).symm.gcd_eq_one, Nat.div_one]
          have hord_g_even : 2 ∣ orderOf g := by
            have hcardM : Nat.card (ModularMaximalCyclicGroup 2 t) = 2 ^ (t + 3) := by
              rw [ModularMaximalCyclicGroup.nat_card]
            obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
              (hcardM ▸ _root_.orderOf_dvd_natCard g)
            have hr0 : r ≠ 0 := fun h0 ↦ hg_ne1 (orderOf_eq_one_iff.mp (by rw [hr, h0, pow_zero]))
            exact hr ▸ dvd_pow_self 2 hr0
          have hord_g_eq : orderOf g = 2 * orderOf (g ^ 2) := by
            rw [orderOf_pow, Nat.gcd_eq_right hord_g_even, Nat.mul_div_cancel' hord_g_even]
          rw [hord_g_eq, hord_g2, orderOf_pow]
          have hord_i_dvd : orderOf (Multiplicative.ofAdd i :
              Multiplicative (ZMod (2 ^ (t + 2)))) ∣ 2 ^ (t + 2) := by
            simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using
              _root_.orderOf_dvd_natCard
                (Multiplicative.ofAdd i : Multiplicative (ZMod (2 ^ (t + 2))))
          obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_i_dvd
          rw [hr]
          split_ifs with hle
          · cases r with
            | zero => simp
            | succ r =>
              have hr0 : r = 0 := by
                by_contra hne
                have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ r + 1 by omega)
                omega
              subst hr0; simp
          · have hr2 : 2 ≤ r := by
              by_contra hlt
              have := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 1 by omega)
              omega
            have h2dvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
            rw [Nat.gcd_eq_right h2dvd, Nat.mul_div_cancel' h2dvd]
        have h2k_gt2 : ¬ 2 ^ k ≤ 2 := by
          have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; omega
        have hzmod2_cases : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
        let eS : Monoid.orderSlice (2 ^ k) (ModularMaximalCyclicGroup 2 t) ≃
            ZMod 2 × Monoid.orderSlice (2 ^ k) (Multiplicative (ZMod (2 ^ (t + 2)))) :=
          { toFun := fun ⟨⟨u, v⟩, h⟩ ↦
              ⟨Multiplicative.toAdd v, ⟨u, by
                rcases hzmod2_cases (Multiplicative.toAdd v) with hv0 | hv1
                · have hv1' : v = 1 := Multiplicative.toAdd.injective (by simpa using hv0)
                  subst hv1'
                  have heq : (⟨u, 1⟩ : ModularMaximalCyclicGroup 2 t) =
                      SemidirectProduct.inl u := rfl
                  rw [Monoid.mem_orderSlice_iff] at h ⊢
                  rw [heq, orderOf_injective _ SemidirectProduct.inl_injective] at h
                  exact h
                · have hv1' : v = Multiplicative.ofAdd 1 :=
                    Multiplicative.toAdd.injective (by simpa using hv1)
                  subst hv1'
                  have hord := hmod_ord (Multiplicative.toAdd u)
                  simp only [ofAdd_toAdd] at hord
                  rw [Monoid.mem_orderSlice_iff] at h ⊢
                  rw [hord] at h
                  split_ifs at h with hle
                  · exact absurd h.symm (by
                      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; omega)
                  · exact h⟩⟩
            invFun := fun ⟨b, ⟨u, h⟩⟩ ↦
              ⟨⟨u, Multiplicative.ofAdd b⟩, by
                rcases hzmod2_cases b with rfl | rfl
                · change orderOf (SemidirectProduct.inl u : ModularMaximalCyclicGroup 2 t) = 2 ^ k
                  rw [orderOf_injective _ SemidirectProduct.inl_injective]; exact h
                · rw [Monoid.mem_orderSlice_iff] at h ⊢
                  have hord := hmod_ord (Multiplicative.toAdd u)
                  simp only [ofAdd_toAdd] at hord
                  rw [hord, h, ite_eq_right h2k_gt2]⟩
            left_inv := fun ⟨⟨u, v⟩, _⟩ ↦ Subtype.ext (SemidirectProduct.ext rfl (by simp))
            right_inv := fun ⟨b, ⟨u, _⟩⟩ ↦ Prod.ext (by simp) rfl }
        have hslice : Nat.card (Monoid.orderSlice (2 ^ k) (ModularMaximalCyclicGroup 2 t)) =
            2 * Nat.card (Monoid.orderSlice (2 ^ k) (Multiplicative (ZMod (2 ^ (t + 2))))) := by
          rw [Nat.card_congr eS, Nat.card_prod, Nat.card_zmod]
        rw [Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder,
          Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder] at hslice
        have htot_pos : 0 < (2 ^ k).totient := Nat.totient_pos.mpr (pow_pos (by decide) k)
        have hcancel : Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k)
              (ModularMaximalCyclicGroup 2 t)) =
            2 * Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k)
              (Multiplicative (ZMod (2 ^ (t + 2))))) :=
          Nat.mul_left_cancel htot_pos (by linarith)
        rw [hcancel]
        exact dvd_mul_right 2 _
      · exact absurd ((isMaximalClassPGroup_two_dihedralGroup_two_pow (m := m + 1 - 1)
          (by omega)).of_mulEquiv e.symm) hnmc
      · exact absurd ((QuaternionGroup.isMaximalClassPGroup_two_pow (k := m + 1 - 2)
          (by omega)).of_mulEquiv e.symm) hnmc
      · exact absurd ((SemidihedralGroup.isMaximalClassPGroup (m + 1 - 4)).of_mulEquiv e.symm) hnmc
    · push Not at hcycM
      have hhall := hG.natCard_cyclicSubgroupsOfOrder_modEq_sum_maximal hnc (2 ^ k)
      rw [← Nat.modEq_zero_iff_dvd]
      refine hhall.trans ?_
      rw [Nat.modEq_zero_iff_dvd]
      let MsMC : Finset (Subgroup G) := Ms.filter fun M : Subgroup G ↦ IsMaximalClassPGroup 2 M
      rw [← Finset.sum_filter_add_sum_filter_not Ms (fun M : Subgroup G ↦ IsMaximalClassPGroup 2 M)]
      refine dvd_add ?_ ?_
      · change 2 ∣ ∑ M ∈ MsMC, Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k) M)
        by_cases hne : MsMC.Nonempty
        · obtain ⟨M₀, hM₀⟩ := hne
          have hM₀s : M₀ ∈ Ms := (Finset.mem_filter.mp hM₀).1
          have hM₀mc : IsMaximalClassPGroup 2 M₀ := (Finset.mem_filter.mp hM₀).2
          have hm3 : 3 ≤ m := hM₀mc.three_le_of_natCard_eq_pow (hM_info M₀ hM₀s).2
          have hpar : ∀ M ∈ MsMC,
              Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k) M) % 2 = if k < m then 1 else 0 := by
            intro M hM
            have hMs := (Finset.mem_filter.mp hM).1
            have hMmc := (Finset.mem_filter.mp hM).2
            exact mod_two_natCard_cyclicSubgroupsOfOrder_of_isMaximalClass hMmc
              (hM_info M hMs).2 hk
          have hsum_mod : (∑ M ∈ MsMC, Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k) M)) ≡
              ∑ _M ∈ MsMC, (if k < m then 1 else 0) [MOD 2] :=
            sum_nat_modEq_two fun M hM ↦ by
              rw [Nat.ModEq, hpar M hM]
              split_ifs <;> rfl
          rw [← Nat.modEq_zero_iff_dvd]
          refine hsum_mod.trans ?_
          rw [Finset.sum_const, smul_eq_mul, Nat.modEq_zero_iff_dvd]
          have heven_card : 2 ∣ MsMC.card := by
            have hcard_eq : MsMC.card =
                Nat.card {M : Subgroup G | IsCoatom M ∧ IsMaximalClassPGroup 2 M} := by
              rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
              refine Nat.card_congr
                { toFun := fun ⟨M, hM⟩ ↦
                    ⟨M, (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hM).1,
                      (Finset.mem_filter.mp hM).2⟩
                  invFun := fun ⟨M, h1, h2⟩ ↦
                    ⟨M, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr h1, h2⟩⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
            rw [hcard_eq]
            exact even_natCard_isCoatom_isMaximalClass hm3 hcard hnmc
              ((Set.Finite.mem_toFinset _).mp hM₀s) hM₀mc
          exact dvd_mul_of_dvd_left heven_card _
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          exact dvd_zero 2
      · refine Finset.dvd_sum fun M hM ↦ ?_
        have hMs := (Finset.mem_filter.mp hM).1
        have hMnmc := (Finset.mem_filter.mp hM).2
        exact (ih M (hM_info M hMs).2 (hcycM M hMs) hMnmc).2 k hk

/-- In any nontrivial finite $2$-group $G$, the number of cyclic subgroups of order $2$ (i.e.
involutions) is odd. -/
theorem odd_natCard_cyclicSubgroupsOfOrder_two {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) [Nontrivial G] :
    Odd (Nat.card (Group.cyclicSubgroupsOfOrder 2 G)) := by
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, pow_zero] at hcard
    exact not_subsingleton G (Finite.card_le_one_iff_subsingleton.mp hcard.le)
  have hpart := Group.natCard_eq_sum_divisors_totient_mul_cyclicSubgroupsOfOrder (G := G)
  rw [hcard, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map] at hpart
  simp only [Function.Embedding.coeFn_mk] at hpart
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = r + 2 := ⟨n - 1, by omega⟩
  rw [hr, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_one,
    Nat.totient_one, one_mul, Group.natCard_cyclicSubgroupsOfOrder_one,
    Nat.totient_two, one_mul] at hpart
  have htail_even : 2 ∣ ∑ i ∈ Finset.range r,
      (2 ^ (i + 1 + 1)).totient * Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ (i + 1 + 1)) G) := by
    refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left ?_ _
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp only [Nat.reduceSub, mul_one]
    exact dvd_pow_self 2 (by omega)
  obtain ⟨a, ha⟩ : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  obtain ⟨b, hb⟩ := htail_even
  rw [Nat.odd_iff]
  omega

/-- **Berkovich Theorem 1.17 (higher-order cyclic subgroups)**: for any non-cyclic finite $2$-group
$G$ that does not have maximal nilpotency class, $2 \mid |C_{2^k}(G)|$ for every $k \ge 2$. -/
theorem even_natCard_cyclicSubgroupsOfOrder_two_pow {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (hnc : ¬ IsCyclic G) (hnmc : ¬ IsMaximalClassPGroup 2 G)
    {k : ℕ} (hk : 2 ≤ k) :
    2 ∣ Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ k) G) := by
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
  exact (two_group_congruences_aux n G hcard hnc hnmc).2 k hk

/-- **Total cyclic-subgroup parity for non-cyclic, non-maximal-class $2$-groups**: if $G$ is a
non-cyclic finite $2$-group that does not have maximal nilpotency class, then $2 \mid |C(G)|$. -/
theorem even_natCard_cyclicSubgroups_of_not_isMaximalClass {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (hnc : ¬ IsCyclic G) (hnmc : ¬ IsMaximalClassPGroup 2 G) :
    2 ∣ Nat.card (Group.cyclicSubgroups G) := by
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
  have hn2 : 2 ≤ n := by
    by_contra hlt
    interval_cases n
    · rw [pow_zero] at hcard
      have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcard.le
      exact hnc inferInstance
    · rw [pow_one] at hcard
      exact hnc (isCyclic_of_prime_card hcard)
  rw [Group.natCard_cyclicSubgroups_eq_sum_range_of_card_prime_pow Nat.prime_two hcard]
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = r + 2 := ⟨n - 1, by omega⟩
  rw [hr, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_one,
    Group.natCard_cyclicSubgroupsOfOrder_one]
  have htail : 2 ∣ ∑ i ∈ Finset.range r,
      Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ (i + 1 + 1)) G) :=
    Finset.dvd_sum fun i _ ↦
      hG.even_natCard_cyclicSubgroupsOfOrder_two_pow hnc hnmc (by omega)
  have hC2 := (two_group_congruences_aux n G hcard hnc hnmc).1
  obtain ⟨b, hb⟩ := htail
  omega

end PrimeTwo

/-! ### 4. Concrete Witness -/

section Witnesses

/-- Prime-two witness: $C_2 \times C_2$ is a non-cyclic, non-maximal-class $2$-group with even
$|C(C_2 \times C_2)|$. -/
theorem natCard_cyclicSubgroups_zmod_two_prod :
    2 ∣ Nat.card (Group.cyclicSubgroups (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) := by
  have hcard : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 2 ^ 2 := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide
  have hG : IsPGroup 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := IsPGroup.of_card hcard
  have hnc : ¬ IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
    intro hcyc
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hpow2 : ∀ u : Multiplicative (ZMod 2), u ^ 2 = 1 := fun u ↦ by
      have h : (2 : ℕ) • Multiplicative.toAdd u = 0 := by
        rw [nsmul_eq_mul, Nat.cast_ofNat]; exact ZMod.natCast_self 2 ▸ zero_mul _
      exact Multiplicative.toAdd.injective (by rw [toAdd_pow, h, toAdd_one])
    have hpow : g ^ 2 = 1 := Prod.ext (hpow2 g.1) (hpow2 g.2)
    have hord : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
    have hcard_g : Nat.card (Subgroup.zpowers g) = 2 ^ 2 := by
      rw [show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ ↦ hg x,
        Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
    rw [Nat.card_zpowers] at hcard_g
    have hle := Nat.le_of_dvd (by decide) hord
    omega
  have hnmc : ¬ IsMaximalClassPGroup 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    fun hmc ↦ hmc.not_isMulCommutative inferInstance
  exact hG.even_natCard_cyclicSubgroups_of_not_isMaximalClass hnc hnmc

end Witnesses

end IsPGroup

end
