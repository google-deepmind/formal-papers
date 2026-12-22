module

public import PaperLib.GroupTheory.SylowIntersection.WreathBound
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Prime-Order Intersections of Sylow Subgroups in Symmetric and Alternating Groups

This module derives the uniform $O(1/n)$ bound on nontrivial conjugate intersections of Sylow
$p$-subgroups of `Equiv.Perm (Fin n)` and `alternatingGroup (Fin n)` for odd primes $p$, the
asymptotic $\le 99/100$ bound for $p = 2$, and the prime-counting helper $\pi(n)/n \to 0$,
re-exporting the wreath generating and ratio bounds from `WreathBound`.

## Main declarations

- `Equiv.Perm.sylow_conjInter_ne_bot_prob_le_of_odd_prime`,
  `alternatingGroup.sylow_conjInter_ne_bot_prob_le_of_odd_prime`: uniform $O(1/n)$ conjugate
  intersection bounds for odd primes $p$.
- `Equiv.Perm.exists_sylow_two_conjInter_ne_bot_prob_le`,
  `alternatingGroup.exists_sylow_two_conjInter_ne_bot_prob_le`: asymptotic $\le 99/100$ bounds for
  Sylow $2$-subgroups.
- `Nat.tendsto_primeCounting_div_atTop_zero`: $\pi(n) / n \to 0$ via Chebyshev's bound.

## References

* Francesca Lisi, Luca Sabatini, *Sylow subgroups for distinct primes and intersection of
  nilpotent subgroups*, arXiv:2505.21222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Pointwise Polynomial

/-! ### 1. Shared conjugation, alternating-injection, and geometric-tail helpers -/

private lemma subgroup_smul_inf {G : Type*} [Group G] (h : G) (A B : Subgroup G) :
    MulAut.conj h • (A ⊓ B) = MulAut.conj h • A ⊓ MulAut.conj h • B :=
  Subgroup.map_inf A B (MulAut.conj h).toMonoidHom (MulAut.conj h).injective

private lemma subgroup_smul_bot {G : Type*} [Group G] (h : G) :
    MulAut.conj h • (⊥ : Subgroup G) = ⊥ :=
  Subgroup.map_bot (MulAut.conj h).toMonoidHom

private lemma card_conjInter_ne_bot_eq_of_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P Q : Sylow p G) :
    Nat.card {g : G | (P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G) ≠ ⊥} =
      Nat.card {g : G | (Q : Subgroup G) ⊓ ((g • Q : Sylow p G) : Subgroup G) ≠ ⊥} := by
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G Q P
  refine Nat.card_congr
    { toFun := fun g ↦ ⟨h⁻¹ * g.val * h, fun hbot ↦ g.property ?_⟩
      invFun := fun g ↦ ⟨h * g.val * h⁻¹, fun hbot ↦ g.property ?_⟩
      left_inv := fun _ ↦ Subtype.ext (by group), right_inv := fun _ ↦ Subtype.ext (by group) }
  · have h1 : MulAut.conj h • ((Q : Subgroup G) ⊓
          (((h⁻¹ * g.val * h) • Q : Sylow p G) : Subgroup G)) =
        ((h • Q : Sylow p G) : Subgroup G) ⊓ ((g.val • (h • Q) : Sylow p G) : Subgroup G) := by
      rw [subgroup_smul_inf, ← Sylow.coe_subgroup_smul, ← Sylow.coe_subgroup_smul,
        smul_smul, smul_smul]
      congr 2; group
    rw [← h1, hbot, subgroup_smul_bot]
  · have h1 : MulAut.conj h⁻¹ • (((h • Q : Sylow p G) : Subgroup G) ⊓
          (((h * g.val * h⁻¹) • (h • Q) : Sylow p G) : Subgroup G)) =
        (Q : Subgroup G) ⊓ ((g.val • Q : Sylow p G) : Subgroup G) := by
      rw [subgroup_smul_inf, ← Sylow.coe_subgroup_smul, ← Sylow.coe_subgroup_smul,
        smul_smul, smul_smul, inv_mul_cancel, one_smul]
      congr 2; rw [smul_smul]; congr 1; group
    rw [← h1, hbot, subgroup_smul_bot]

private lemma card_alt_sylow_cycleType_le_wreath {n p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p (alternatingGroup (Fin n))) (k : ℕ) :
    Nat.card {σ : P.toSubgroup |
        ((σ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).cycleType =
          Multiset.replicate k p} ≤
      Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup p n |
        (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} := by
  obtain ⟨Q, hQ⟩ := (P.isPGroup.map (alternatingGroup (Fin n)).subtype).exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin n))
    (PaperLib.PermutationWreathProduct.sylowWreath p n) Q
  let f : {σ : P.toSubgroup |
        ((σ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).cycleType =
          Multiset.replicate k p} →
      {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup p n |
        (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} := fun σ ↦
    ⟨⟨h⁻¹ * (σ.val : Equiv.Perm (Fin n)) * h, by
      have hmemQ : (σ.val : Equiv.Perm (Fin n)) ∈ (Q : Subgroup (Equiv.Perm (Fin n))) :=
        hQ ⟨σ.val.val, σ.val.property, rfl⟩
      rw [← hh, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmemQ
      simpa [MulAut.conj_apply, mul_assoc] using hmemQ⟩, by
      have hconj : IsConj (h⁻¹ * (σ.val : Equiv.Perm (Fin n)) * h) (σ.val : Equiv.Perm (Fin n)) :=
        isConj_iff.mpr ⟨h, by group⟩
      exact (Equiv.Perm.isConj_iff_cycleType_eq.mp hconj).trans σ.property⟩
  refine Nat.card_le_card_of_injective f fun a b hab ↦ ?_
  have hval : h⁻¹ * (a.val : Equiv.Perm (Fin n)) * h = h⁻¹ * (b.val : Equiv.Perm (Fin n)) * h :=
    congrArg (fun x ↦ (x.val : Equiv.Perm (Fin n))) hab
  have hval' : (a.val : Equiv.Perm (Fin n)) = (b.val : Equiv.Perm (Fin n)) := by
    simpa [mul_assoc] using congrArg (fun x ↦ h * x * h⁻¹) hval
  exact Subtype.ext (Subtype.ext (Subtype.ext hval'))

private lemma sum_Icc_pow_le_two_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, r ^ k ≤ 2 * r ^ a := by
  by_cases hab : a ≤ b
  · have h1 : ∑ k ∈ Finset.Icc a b, r ^ k = r ^ a * ∑ i ∈ Finset.range (b - a + 1), r ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - a)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun _ hk₁ _ hk₂ h ↦ by
          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun i hi ↦ ⟨a + i, Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hi; omega⟩, Nat.add_sub_cancel_left a i⟩)
        (fun k hk ↦ by rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hk).1])
    have hsum : (1 - r) * ∑ k ∈ Finset.Icc a b, r ^ k = r ^ a - r ^ (b + 1) := by
      rw [h1, ← mul_assoc, mul_comm (1 - r), mul_assoc,
        show (1 - r) * ∑ i ∈ Finset.range (b - a + 1), r ^ i =
          (∑ i ∈ Finset.range (b - a + 1), r ^ i) * (1 - r) by ring,
        geom_sum_mul_neg, mul_sub, mul_one, ← pow_add, show a + (b - a + 1) = b + 1 by omega]
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc a b, r ^ k := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _
    have hpnn : 0 ≤ r ^ (b + 1) := pow_nonneg hr0 _
    nlinarith
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
    exact mul_nonneg (by positivity) (pow_nonneg hr0 a)

private lemma exp_nat_lt {m : ℕ} {B : ℝ} (hm : m ≠ 0) (hB : (2.7182818286 : ℝ) ^ m < B) :
    Real.exp (m : ℝ) < B := by
  rw [show Real.exp (m : ℝ) = (Real.exp 1) ^ m by rw [← Real.exp_natCast_mul, mul_one]]
  exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le hm).trans hB

/-! ### 2. Uniform $O(1/n)$ bound for odd primes -/

private lemma sylowWreath_odd_prime_sum_le {n p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hn : 900 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n / p),
      (Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup p n |
          (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} : ℝ) ^ 2 /
        (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} : ℝ) ≤
      900 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnR : (900 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hpn : p ≤ n
  · have hratio : Real.exp (p + 2 : ℝ) * (p : ℝ) / (n : ℝ) ^ (p - 2) ≤ 450 / (n : ℝ) := by
      have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      by_cases hp3_eq : p = 3
      · subst hp3_eq
        have h5 : Real.exp 5 < 150 := by
          simpa using exp_nat_lt (m := 5) (B := 150) (by decide) (by norm_num)
        rw [show ((3 : ℕ) : ℝ) + 2 = 5 by norm_num, show (3 : ℕ) - 2 = 1 by decide, pow_one,
          div_le_div_iff₀ hn_pos hn_pos]
        norm_num; nlinarith
      · have hp5 : 5 ≤ p := by
          have : p ≠ 4 := fun h4 ↦ (by decide : ¬ Nat.Prime 4) (h4 ▸ hp.out)
          omega
        have h7 : Real.exp 7 < 1100 := by
          simpa using exp_nat_lt (m := 7) (B := 1100) (by decide) (by norm_num)
        have hsplit_exp : Real.exp (p + 2 : ℝ) = Real.exp 7 * (Real.exp 1) ^ (p - 5) := by
          rw [← Real.exp_natCast_mul, mul_one, ← Real.exp_add]
          congr 1; have : ((p - 5 : ℕ) : ℝ) + 7 = (p : ℝ) + 2 := by
            exact_mod_cast (show p - 5 + 7 = p + 2 by omega)
          linarith
        have hsplit_n : (n : ℝ) ^ (p - 2) = (n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ (p - 5) := by
          rw [← pow_succ', ← pow_add, show 3 + (p - 5) = p - 2 by omega]
        rw [hsplit_exp, hsplit_n,
          show Real.exp 7 * (Real.exp 1) ^ (p - 5) * (p : ℝ) /
              ((n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ (p - 5)) =
            (Real.exp 7 / (n : ℝ) ^ 2) * ((p : ℝ) / (n : ℝ)) * (Real.exp 1 / (n : ℝ)) ^ (p - 5) by
              rw [div_pow]; field_simp]
        have hp_div_n : (p : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hpn)
        have hpow_le : (Real.exp 1 / (n : ℝ)) ^ (p - 5) ≤ 1 :=
          pow_le_one₀ (by positivity) ((div_le_one hn_pos).mpr (by linarith [Real.exp_one_lt_d9]))
        have h2 : Real.exp 7 / (n : ℝ) ^ 2 ≤ 450 / (n : ℝ) := by
          rw [div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]; nlinarith
        calc (Real.exp 7 / (n : ℝ) ^ 2) * ((p : ℝ) / (n : ℝ)) * (Real.exp 1 / (n : ℝ)) ^ (p - 5)
            ≤ (Real.exp 7 / (n : ℝ) ^ 2) * 1 * 1 := by gcongr
          _ ≤ 450 / (n : ℝ) := by linarith
    have hterm : ∀ k ∈ Finset.Icc 1 (n / p),
        (Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup p n |
            (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} : ℝ) ^ 2 /
          (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} : ℝ) ≤
          (450 / (n : ℝ)) ^ k := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpk : p * k ≤ n := by
        have := (Nat.le_div_iff_mul_le hp.out.pos).mp (Finset.mem_Icc.mp hk).2; linarith
      refine (TauCeti.PermutationWreathProduct.sylowWreath_cycleType_ratio_le hk1 hpk).trans
        (pow_le_pow_left₀ (by positivity) ?_ k)
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      calc Real.exp (p + 2 : ℝ) * (p : ℝ) / ((k : ℝ) * (n : ℝ) ^ (p - 2))
          ≤ Real.exp (p + 2 : ℝ) * (p : ℝ) / (1 * (n : ℝ) ^ (p - 2)) := by gcongr
        _ = Real.exp (p + 2 : ℝ) * (p : ℝ) / (n : ℝ) ^ (p - 2) := by rw [one_mul]
        _ ≤ 450 / (n : ℝ) := hratio
    refine (Finset.sum_le_sum hterm).trans ?_
    have hle_half : (450 : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    calc ∑ k ∈ Finset.Icc 1 (n / p), (450 / (n : ℝ)) ^ k
        ≤ 2 * (450 / (n : ℝ)) ^ 1 := sum_Icc_pow_le_two_mul_pow (by positivity) hle_half 1 (n / p)
      _ = 900 / (n : ℝ) := by ring
  · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge hpn), Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

namespace Equiv.Perm

/-- **Uniform $O(1/n)$ conjugate-intersection bound for odd primes in $\mathfrak{S}_n$**:
for all `n ≥ 1`, all odd primes `p`, and all `P : Sylow p (Equiv.Perm (Fin n))`, the proportion
of `g : Equiv.Perm (Fin n)` with `P ⊓ g • P ≠ ⊥` is at most `900 / n`. -/
theorem sylow_conjInter_ne_bot_prob_le_of_odd_prime {n p : ℕ} (hn : 1 ≤ n) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (P : Sylow p (Equiv.Perm (Fin n))) :
    (Nat.card {g : Equiv.Perm (Fin n) |
        (P : Subgroup (Equiv.Perm (Fin n))) ⊓ ((g • P : Sylow p (Equiv.Perm (Fin n))) :
          Subgroup (Equiv.Perm (Fin n))) ≠ ⊥} : ℝ) /
        (Nat.card (Equiv.Perm (Fin n)) : ℝ) ≤ 900 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hn900 : 900 ≤ n
  · rw [card_conjInter_ne_bot_eq_of_sylow P (PaperLib.PermutationWreathProduct.sylowWreath p n)]
    simp_rw [Sylow.coe_subgroup_smul, PaperLib.PermutationWreathProduct.coe_sylowWreath]
    exact (card_conjInter_ne_bot_le_sum_cycleType
      (PaperLib.PermutationWreathProduct.sylowWreathSubgroup p n)
      (PaperLib.PermutationWreathProduct.sylowWreath p n).isPGroup).trans
        (sylowWreath_odd_prime_sum_le hp2 hn900)
  · have hG_pos : (0 : ℝ) < (Nat.card (Equiv.Perm (Fin n)) : ℝ) := by
      rw [Nat.card_perm, Nat.card_fin]; exact_mod_cast Nat.factorial_pos n
    have hle1 : (Nat.card {g : Equiv.Perm (Fin n) |
        (P : Subgroup (Equiv.Perm (Fin n))) ⊓ ((g • P : Sylow p (Equiv.Perm (Fin n))) :
          Subgroup (Equiv.Perm (Fin n))) ≠ ⊥} : ℝ) / (Nat.card (Equiv.Perm (Fin n)) : ℝ) ≤ 1 := by
      rw [div_le_one hG_pos]
      exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    refine hle1.trans (by rw [le_div_iff₀ hn_pos, one_mul]; exact_mod_cast (show n ≤ 900 by omega))

end Equiv.Perm

namespace alternatingGroup

/-- **Uniform $O(1/n)$ conjugate-intersection bound for odd primes in $\mathrm{Alt}(n)$**:
for all `n ≥ 1`, all odd primes `p`, and all `P : Sylow p (alternatingGroup (Fin n))`, the
proportion of `g : alternatingGroup (Fin n)` with `P ⊓ g • P ≠ ⊥` is at most `1800 / n`. -/
theorem sylow_conjInter_ne_bot_prob_le_of_odd_prime {n p : ℕ} (hn : 1 ≤ n) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (P : Sylow p (alternatingGroup (Fin n))) :
    (Nat.card {g : alternatingGroup (Fin n) |
        (P : Subgroup (alternatingGroup (Fin n))) ⊓
          ((g • P : Sylow p (alternatingGroup (Fin n))) :
            Subgroup (alternatingGroup (Fin n))) ≠ ⊥} : ℝ) /
        (Nat.card (alternatingGroup (Fin n)) : ℝ) ≤ 1800 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hn900 : 900 ≤ n
  · simp_rw [Sylow.coe_subgroup_smul]
    refine (card_conjInter_ne_bot_le_sum_cycleType (by omega) P.toSubgroup P.isPGroup).trans ?_
    rw [show (Finset.Icc 1 (n / p)).filter (fun k ↦ p = 2 → Even k) = Finset.Icc 1 (n / p) by
      ext k; simp [hp2]]
    calc 2 * ∑ k ∈ Finset.Icc 1 (n / p), _
        ≤ 2 * ∑ k ∈ Finset.Icc 1 (n / p),
            (Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup p n |
                (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} : ℝ) ^ 2 /
              (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
            gcongr; exact_mod_cast card_alt_sylow_cycleType_le_wreath P k) (by positivity)
      _ ≤ 2 * (900 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (sylowWreath_odd_prime_sum_le hp2 hn900) (by positivity)
      _ = 1800 / (n : ℝ) := by ring
  · have hle1 : (Nat.card {g : alternatingGroup (Fin n) |
        (P : Subgroup (alternatingGroup (Fin n))) ⊓
          ((g • P : Sylow p (alternatingGroup (Fin n))) :
            Subgroup (alternatingGroup (Fin n))) ≠ ⊥} : ℝ) /
        (Nat.card (alternatingGroup (Fin n)) : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast Nat.card_pos (α := alternatingGroup (Fin n)))]
      exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    refine hle1.trans (by rw [le_div_iff₀ hn_pos, one_mul]; exact_mod_cast (show n ≤ 1800 by omega))

end alternatingGroup

/-! ### 3. Asymptotic $\le 99/100$ bound for $p = 2$ -/

private lemma coeff_two_higher_factor_le {n : ℕ} (hn : 16 ≤ n) (m : ℕ) :
    ((∏ j ∈ Finset.Icc 2 n,
      (1 + Polynomial.C (2 ^ (2 ^ (j - 1) - 1)) * Polynomial.X ^ (2 ^ (j - 1))) ^
        (n / 2 ^ j)).coeff m : ℝ) ≤ Real.exp 1 * (Real.sqrt (n : ℝ)) ^ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ge4 : 4 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  let t : ℝ := 1 / Real.sqrt (n : ℝ)
  have ht_pos : 0 < t := one_div_pos.mpr hsqrt_pos
  have h2t_le : 2 * t ≤ 1 / 2 := by
    rw [show 2 * t = 2 / Real.sqrt (n : ℝ) by simp [t]; ring,
      div_le_div_iff₀ hsqrt_pos (by norm_num)]; linarith
  let H : Polynomial ℕ := ∏ j ∈ Finset.Icc 2 n,
    (1 + Polynomial.C (2 ^ (2 ^ (j - 1) - 1)) * Polynomial.X ^ (2 ^ (j - 1))) ^ (n / 2 ^ j)
  have heval : (H.map (Nat.castRingHom ℝ)).eval t ≤ Real.exp 1 := by
    have hmap : (H.map (Nat.castRingHom ℝ)).eval t = ∏ j ∈ Finset.Icc 2 n,
        (1 + (2 : ℝ) ^ (2 ^ (j - 1) - 1) * t ^ (2 ^ (j - 1))) ^ (n / 2 ^ j) := by
      simp [H, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.map_prod, Polynomial.map_pow,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_one]
    rw [hmap]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ by
      calc (1 + (2 : ℝ) ^ (2 ^ (j - 1) - 1) * t ^ (2 ^ (j - 1))) ^ (n / 2 ^ j)
          ≤ (Real.exp ((2 : ℝ) ^ (2 ^ (j - 1) - 1) * t ^ (2 ^ (j - 1)))) ^ (n / 2 ^ j) := by
            gcongr; linarith [Real.add_one_le_exp
              ((2 : ℝ) ^ (2 ^ (j - 1) - 1) * t ^ (2 ^ (j - 1)))]
        _ = Real.exp _ := by rw [← Real.exp_natCast_mul])).trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp]
    have hterm : ∀ j ∈ Finset.Icc 2 n,
        ((n / 2 ^ j : ℕ) : ℝ) * ((2 : ℝ) ^ (2 ^ (j - 1) - 1) * t ^ (2 ^ (j - 1))) ≤
          2 * (1 / 2 : ℝ) ^ j := fun j hj ↦ by
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hdiv_le : ((n / 2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ j := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self n (2 ^ j)
      have hpow2 : 2 ≤ 2 ^ (j - 1) :=
        (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hsplit : (2 : ℝ) ^ (2 ^ (j - 1) - 1) * t ^ (2 ^ (j - 1)) =
          2 * t ^ 2 * (2 * t) ^ (2 ^ (j - 1) - 2) := by
        have h2a : (2 : ℝ) ^ (2 ^ (j - 1) - 1) = 2 * (2 : ℝ) ^ (2 ^ (j - 1) - 2) := by
          conv_lhs => rw [show 2 ^ (j - 1) - 1 = (2 ^ (j - 1) - 2) + 1 by omega, pow_succ']
        have hta : t ^ (2 ^ (j - 1)) = t ^ 2 * t ^ (2 ^ (j - 1) - 2) := by
          conv_lhs => rw [show 2 ^ (j - 1) = 2 + (2 ^ (j - 1) - 2) by omega, pow_add]
        rw [h2a, hta, mul_pow]; ring
      have ht2 : t ^ 2 = 1 / (n : ℝ) := by simp only [t, one_div, inv_pow, Real.sq_sqrt hn_pos.le]
      calc ((n / 2 ^ j : ℕ) : ℝ) * ((2 : ℝ) ^ (2 ^ (j - 1) - 1) * t ^ (2 ^ (j - 1)))
          ≤ ((n : ℝ) / (2 : ℝ) ^ j) * (2 * t ^ 2 * 1) := by
            rw [hsplit]
            exact mul_le_mul hdiv_le (mul_le_mul_of_nonneg_left
              (pow_le_one₀ (by positivity) (by linarith)) (by positivity))
              (by positivity) (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ j := by rw [ht2, one_div_pow]; field_simp
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    calc 2 * ∑ j ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ j
        ≤ 2 * (2 * (1 / 2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le_two_mul_pow (by positivity) le_rfl 2 n)
            (by positivity)
      _ = 1 := by norm_num
  have hmul := (Polynomial.mul_pow_coeff_le_eval H ht_pos.le m).trans heval
  rw [← le_div_iff₀ (pow_pos ht_pos m), div_eq_mul_inv,
    show (t ^ m)⁻¹ = (Real.sqrt (n : ℝ)) ^ m by simp only [t, one_div, inv_pow, inv_inv]] at hmul
  exact hmul

private lemma coeff_two_small_k_le {n k : ℕ} (hn : 10 ^ 10 ≤ n) (hk220 : k < 220) :
    ((∏ j ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (2 ^ (2 ^ (j - 1) - 1)) * Polynomial.X ^ (2 ^ (j - 1))) ^
        (n / 2 ^ j)).coeff k : ℝ) ≤
      (103 / 100 : ℝ) * ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) := by
  let H : Polynomial ℕ := ∏ j ∈ Finset.Icc 2 n,
    (1 + Polynomial.C (2 ^ (2 ^ (j - 1) - 1)) * Polynomial.X ^ (2 ^ (j - 1))) ^ (n / 2 ^ j)
  have hfac : (∏ j ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (2 ^ (2 ^ (j - 1) - 1)) * Polynomial.X ^ (2 ^ (j - 1))) ^ (n / 2 ^ j)) =
      (1 + Polynomial.X) ^ (n / 2) * H := by
    rw [show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.prod_insert (by simp)]
    simp [H]
  have hH0 : H.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_eq_one fun j _ ↦ by
      rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_X_pow, zero_pow (pow_ne_zero (j - 1) (by decide : 2 ≠ 0)), mul_zero,
        add_zero, one_pow]
  rw [hfac, Polynomial.coeff_mul, Nat.cast_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (add_zero k) :
      (k, 0) ∈ Finset.antidiagonal k),
    Nat.cast_mul, hH0, Nat.cast_one, mul_one]
  dsimp only
  have hbinom : ∀ i, (((1 + Polynomial.X : Polynomial ℕ) ^ (n / 2)).coeff i : ℝ) ≤
      ((n : ℝ) / 2) ^ i / (i.factorial : ℝ) := fun i ↦ by
    have hc : ((1 + Polynomial.X : Polynomial ℕ) ^ (n / 2)).coeff i = (n / 2).choose i := by
      rw [add_comm, Polynomial.coeff_X_add_one_pow]; rfl
    rw [hc, le_div_iff₀ (by exact_mod_cast Nat.factorial_pos i)]
    have h1 : ((n / 2).choose i : ℝ) * (i.factorial : ℝ) ≤ ((n / 2 : ℕ) : ℝ) ^ i := by
      rw [← Nat.cast_mul, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast Nat.descFactorial_le_pow (n / 2) i
    have h2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 2
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2 i)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ge : (10 ^ 5 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 ^ 5)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  have htail_term : ∀ xy ∈ (Finset.antidiagonal k).erase (k, 0),
      ((((1 + Polynomial.X : Polynomial ℕ) ^ (n / 2)).coeff xy.1 * H.coeff xy.2 : ℕ) : ℝ) ≤
        ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) * (3 * (440 / Real.sqrt (n : ℝ)) ^ xy.2) := by
    intro xy hxy; rw [Nat.cast_mul]
    have hsum : xy.1 + xy.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hxy)
    have hfac_ratio : (k.factorial : ℝ) / (xy.1.factorial : ℝ) ≤ (k : ℝ) ^ xy.2 := by
      have hdesc : xy.1.factorial * k.descFactorial xy.2 = k.factorial := by
        have := Nat.factorial_mul_descFactorial (show xy.2 ≤ k by omega)
        rwa [show k - xy.2 = xy.1 by omega] at this
      have hdescR : (xy.1.factorial : ℝ) * (k.descFactorial xy.2 : ℝ) = (k.factorial : ℝ) := by
        exact_mod_cast hdesc
      rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos xy.1), ← hdescR, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow k xy.2)
        (by positivity)
    have hpow_n : ((n : ℝ) / 2) ^ xy.1 * (Real.sqrt (n : ℝ)) ^ xy.2 =
        ((n : ℝ) / 2) ^ k * (2 / Real.sqrt (n : ℝ)) ^ xy.2 := by
      rw [← hsum, pow_add, mul_assoc, ← mul_pow]
      congr 2; have hsq := Real.mul_self_sqrt hn_pos.le
      field_simp; linarith
    calc (((1 + Polynomial.X : Polynomial ℕ) ^ (n / 2)).coeff xy.1 : ℝ) * (H.coeff xy.2 : ℝ)
        ≤ (((n : ℝ) / 2) ^ xy.1 / (xy.1.factorial : ℝ)) *
            (Real.exp 1 * (Real.sqrt (n : ℝ)) ^ xy.2) :=
          mul_le_mul (hbinom xy.1) (coeff_two_higher_factor_le (by omega) xy.2)
            (by positivity) (by positivity)
      _ = ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) *
            (Real.exp 1 * ((2 / Real.sqrt (n : ℝ)) ^ xy.2 *
              ((k.factorial : ℝ) / (xy.1.factorial : ℝ)))) := by
          have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
          have hxf : (xy.1.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos xy.1).ne'
          calc (((n : ℝ) / 2) ^ xy.1 / (xy.1.factorial : ℝ)) *
                (Real.exp 1 * (Real.sqrt (n : ℝ)) ^ xy.2)
              = (((n : ℝ) / 2) ^ xy.1 * (Real.sqrt (n : ℝ)) ^ xy.2) *
                  (Real.exp 1 / (xy.1.factorial : ℝ)) := by ring
            _ = (((n : ℝ) / 2) ^ k * (2 / Real.sqrt (n : ℝ)) ^ xy.2) *
                  (Real.exp 1 / (xy.1.factorial : ℝ)) := by rw [hpow_n]
            _ = _ := by field_simp [hkf, hxf]
      _ ≤ ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) * (3 * (440 / Real.sqrt (n : ℝ)) ^ xy.2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_one_lt_d9.le.trans (by norm_num))
            ?_ (by positivity) (by norm_num)) (by positivity)
          calc (2 / Real.sqrt (n : ℝ)) ^ xy.2 * ((k.factorial : ℝ) / (xy.1.factorial : ℝ))
              ≤ (2 / Real.sqrt (n : ℝ)) ^ xy.2 * (220 : ℝ) ^ xy.2 :=
                mul_le_mul_of_nonneg_left (hfac_ratio.trans
                  (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk220.le) xy.2))
                  (by positivity)
            _ = (440 / Real.sqrt (n : ℝ)) ^ xy.2 := by rw [← mul_pow]; congr 1; ring
  have htail_sum : ∑ xy ∈ (Finset.antidiagonal k).erase (k, 0),
      ((((1 + Polynomial.X : Polynomial ℕ) ^ (n / 2)).coeff xy.1 * H.coeff xy.2 : ℕ) : ℝ) ≤
      (3 / 100 : ℝ) * ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) := by
    refine (Finset.sum_le_sum htail_term).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hreidx : ∑ xy ∈ (Finset.antidiagonal k).erase (k, 0),
        (440 / Real.sqrt (n : ℝ)) ^ xy.2 = ∑ m ∈ Finset.Icc 1 k, (440 / Real.sqrt (n : ℝ)) ^ m :=
      Finset.sum_bij (fun xy _ ↦ xy.2)
        (fun xy hxy ↦ Finset.mem_Icc.mpr ⟨by
          have := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hxy)
          by_contra h0; exact (Finset.ne_of_mem_erase hxy) (Prod.ext (by omega) (by omega)),
          by have := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hxy); omega⟩)
        (fun _ ha _ hb h ↦ Prod.ext (by
          have := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase ha)
          have := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hb); omega) h)
        (fun m hm ↦ ⟨(k - m, m), Finset.mem_erase.mpr ⟨fun heq ↦ by
            have := (Finset.mem_Icc.mp hm).1; have := congrArg Prod.snd heq; omega,
          Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel (Finset.mem_Icc.mp hm).2)⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hreidx]
    have hr_le : (440 : ℝ) / Real.sqrt (n : ℝ) ≤ 440 / 10 ^ 5 := by gcongr
    have hgs := sum_Icc_pow_le_two_mul_pow (by positivity)
      (hr_le.trans (by norm_num : (440 : ℝ) / 10 ^ 5 ≤ 1 / 2)) 1 k
    have hbound : 3 * ∑ m ∈ Finset.Icc 1 k, (440 / Real.sqrt (n : ℝ)) ^ m ≤ 3 / 100 := by
      calc 3 * ∑ m ∈ Finset.Icc 1 k, (440 / Real.sqrt (n : ℝ)) ^ m
          ≤ 3 * (2 * (440 / Real.sqrt (n : ℝ)) ^ 1) := by linarith
        _ ≤ 3 * (2 * (440 / 10 ^ 5)) := by nlinarith
        _ ≤ 3 / 100 := by norm_num
    rw [mul_div_assoc]
    have : 0 ≤ ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) := by positivity
    nlinarith
  have hmain := hbinom k
  calc (((1 + Polynomial.X : Polynomial ℕ) ^ (n / 2)).coeff k : ℝ) +
        ∑ xy ∈ (Finset.antidiagonal k).erase (k, 0),
          ((((1 + Polynomial.X : Polynomial ℕ) ^ (n / 2)).coeff xy.1 * H.coeff xy.2 : ℕ) : ℝ)
      ≤ ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) +
          (3 / 100 : ℝ) * ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) := add_le_add hmain htail_sum
    _ = (103 / 100 : ℝ) * ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) := by ring

private lemma falling_factorial_two_small_k_ge {n k : ℕ} (hn : 10 ^ 10 ≤ n) (hk : k < 220) :
    (99 / 100 : ℝ) * (n : ℝ) ^ (2 * k) * ((n - 2 * k).factorial : ℝ) ≤ (n.factorial : ℝ) := by
  have hdescR : ((n - 2 * k).factorial : ℝ) * (n.descFactorial (2 * k) : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial (show 2 * k ≤ n by omega)
  rw [← hdescR, mul_comm ((n - 2 * k).factorial : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hlb : ∀ m ≤ 440, ((n - 440 : ℕ) : ℝ) ^ m ≤ (n.descFactorial m : ℝ) := fun m hm ↦ by
    induction m with
    | zero => rw [pow_zero, Nat.descFactorial_zero, Nat.cast_one]
    | succ m ihm =>
      rw [pow_succ', Nat.descFactorial_succ]; push_cast
      exact mul_le_mul (by exact_mod_cast (show n - 440 ≤ n - m by omega)) (ihm (by omega))
        (by positivity) (by positivity)
  refine le_trans ?_ (hlb (2 * k) (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnR : (10 ^ 10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub : ((n - 440 : ℕ) : ℝ) = (n : ℝ) * (1 - 440 / (n : ℝ)) := by
    rw [Nat.cast_sub (by omega : 440 ≤ n)]; push_cast; field_simp
  rw [hsub, mul_pow, mul_comm ((n : ℝ) ^ (2 * k))]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hbern : 1 - ((2 * k : ℕ) : ℝ) * (440 / (n : ℝ)) ≤ (1 - 440 / (n : ℝ)) ^ (2 * k) := by
    have hge : (-2 : ℝ) ≤ -(440 / (n : ℝ)) := by
      have : 440 / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hn_pos]; linarith
      linarith
    simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hge (2 * k)
  refine le_trans ?_ hbern
  have hprod : ((2 * k : ℕ) : ℝ) * (440 / (n : ℝ)) ≤ 440 * 440 / 10 ^ 10 := by
    calc ((2 * k : ℕ) : ℝ) * (440 / (n : ℝ))
        ≤ 440 * (440 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * k ≤ 440 by omega)) (by positivity)
      _ = 440 * 440 / (n : ℝ) := by ring
      _ ≤ 440 * 440 / 10 ^ 10 := by gcongr
  linarith

private lemma sylowWreath_two_small_k_ratio_le {n k : ℕ} (hn : 10 ^ 10 ≤ n) (hk220 : k < 220) :
    (Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup 2 n |
        (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k 2} : ℝ) ^ 2 /
      (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) ≤
      (108 / 100 : ℝ) * (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : (Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup 2 n |
      (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k 2} : ℝ) ≤
      (103 / 100 : ℝ) * ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) := by
    have hP' : (Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup 2 n |
        (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k 2} : ℝ) ≤
        ((∏ j ∈ Finset.Icc 1 n,
          (1 + Polynomial.C (2 ^ (2 ^ (j - 1) - 1)) * Polynomial.X ^ (2 ^ (j - 1))) ^
            (n / 2 ^ j)).coeff k : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr
        (TauCeti.PermutationWreathProduct.natCard_sylowWreath_cycleType_le_coeff_prod 2 n k)
    exact hP'.trans (coeff_two_small_k_le hn hk220)
  have hCeq : (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) *
      ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) = (n.factorial : ℝ) := by
    exact_mod_cast Equiv.Perm.natCard_cycleType_replicate_prime Nat.prime_two (by omega)
  have hCpos : (0 : ℝ) <
      (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) = 0 :=
      le_antisymm hle (by positivity)
    rw [h0, zero_mul] at hCeq
    have : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    linarith
  have hinv_le :
      1 / (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) ≤
        (2 : ℝ) ^ k * (k.factorial : ℝ) / ((99 / 100 : ℝ) * (n : ℝ) ^ (2 * k)) := by
    rw [one_div, inv_le_iff_one_le_mul₀' hCpos, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hpos : (0 : ℝ) < ((n - 2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    nlinarith [falling_factorial_two_small_k_ge hn hk220, hCeq]
  rw [div_eq_mul_one_div]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hP 2) hinv_le
    (by positivity) (by positivity)).trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hsimp : ((103 / 100 : ℝ) * ((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) ^ 2 *
      ((2 : ℝ) ^ k * (k.factorial : ℝ) / ((99 / 100 : ℝ) * (n : ℝ) ^ (2 * k))) =
      ((103 / 100 : ℝ) ^ 2 / (99 / 100 : ℝ)) * (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [show (n : ℝ) ^ (2 * k) = ((n : ℝ) ^ k) ^ 2 by rw [mul_comm, pow_mul],
      div_pow, mul_pow, div_pow, div_pow, one_div, inv_pow]
    field_simp
  rw [hsimp]
  have hconst : (103 / 100 : ℝ) ^ 2 / (99 / 100 : ℝ) ≤ 108 / 100 := by norm_num
  gcongr

private lemma sylowWreath_two_tail_sum_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 220 (n / 2),
      (Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup 2 n |
          (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k 2} : ℝ) ^ 2 /
        (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) ≤
      1 / 1000 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : Real.exp 4 < 55 := by
    simpa using exp_nat_lt (m := 4) (B := 55) (by decide) (by norm_num)
  have hterm : ∀ k ∈ Finset.Icc 220 (n / 2),
      (Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup 2 n |
          (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k 2} : ℝ) ^ 2 /
        (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) ≤
        (1 / 2 : ℝ) ^ k := fun k hk ↦ by
    have hk220 : 220 ≤ k := (Finset.mem_Icc.mp hk).1
    have h2k : 2 * k ≤ n := by
      have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (Finset.mem_Icc.mp hk).2; linarith
    refine (TauCeti.PermutationWreathProduct.sylowWreath_cycleType_ratio_le (by omega) h2k).trans
      (pow_le_pow_left₀ (by positivity) ?_ k)
    have hkR : (220 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk220
    rw [show ((2 : ℕ) : ℝ) + 2 = 4 by norm_num, Nat.sub_self, pow_zero, mul_one,
      div_le_div_iff₀ (by linarith) (by norm_num)]
    norm_num; linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  calc ∑ k ∈ Finset.Icc 220 (n / 2), (1 / 2 : ℝ) ^ k
      ≤ 2 * (1 / 2 : ℝ) ^ 220 := sum_Icc_pow_le_two_mul_pow (by positivity) le_rfl 220 (n / 2)
    _ ≤ 1 / 1000 := by norm_num

private lemma sum_half_pow_div_factorial_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) ≤ 7 / 10 := by
  have hsub : Finset.Icc 1 M ⊆ {1, 2, 3} ∪ Finset.Icc 4 M := fun k hk ↦ by
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans ?_
  rw [Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega)]
  have h123 : ∑ k ∈ ({1, 2, 3} : Finset ℕ), (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) =
      1 / 2 + 1 / 8 + 1 / 48 := by norm_num [Nat.factorial]
  have h4 : ∑ k ∈ Finset.Icc 4 M, (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) ≤
      (∑ k ∈ Finset.Icc 4 M, (1 / 2 : ℝ) ^ k) / 24 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
    exact_mod_cast (show Nat.factorial 4 ≤ k.factorial from
      Nat.factorial_le (Finset.mem_Icc.mp hk).1)
  rw [h123]
  have hgs := sum_Icc_pow_le_two_mul_pow (by positivity) (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2) 4 M
  linarith [show 2 * (1 / 2 : ℝ) ^ 4 / 24 = 1 / 192 by norm_num]

private lemma sum_even_half_pow_div_factorial_le (M : ℕ) :
    ∑ k ∈ (Finset.Icc 1 M).filter Even, (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) ≤ 1 / 5 := by
  have hsub : (Finset.Icc 1 M).filter Even ⊆ {2} ∪ Finset.Icc 4 M := fun k hk ↦ by
    have h1 := Finset.mem_filter.mp hk; have hIcc := Finset.mem_Icc.mp h1.1
    obtain ⟨m, hm⟩ := h1.2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans ?_
  rw [Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega), Finset.sum_singleton]
  have h2 : (1 / 2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) = 1 / 8 := by norm_num
  have h4 : ∑ k ∈ Finset.Icc 4 M, (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) ≤
      (∑ k ∈ Finset.Icc 4 M, (1 / 2 : ℝ) ^ k) / 24 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
    exact_mod_cast (show Nat.factorial 4 ≤ k.factorial from
      Nat.factorial_le (Finset.mem_Icc.mp hk).1)
  rw [h2]
  have hgs := sum_Icc_pow_le_two_mul_pow (by positivity) (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2) 4 M
  linarith [show 2 * (1 / 2 : ℝ) ^ 4 / 24 = 1 / 192 by norm_num]

namespace Equiv.Perm

/-- **Asymptotic $\le 99/100$ conjugate-intersection bound for Sylow $2$-subgroups of
$\mathfrak{S}_n$**: there exists $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and all
$P \in \mathrm{Syl}_2(\mathrm{Perm}(\mathrm{Fin}\,n))$, the proportion of $g$ with
$P \cap g P g^{-1} \ne \{1\}$ is at most $99 / 100$. -/
theorem exists_sylow_two_conjInter_ne_bot_prob_le :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ P : Sylow 2 (Equiv.Perm (Fin n)),
      (Nat.card {g : Equiv.Perm (Fin n) |
          (P : Subgroup (Equiv.Perm (Fin n))) ⊓
            ((g • P : Sylow 2 (Equiv.Perm (Fin n))) : Subgroup (Equiv.Perm (Fin n))) ≠ ⊥} : ℝ) /
        (Nat.card (Equiv.Perm (Fin n)) : ℝ) ≤ 99 / 100 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨10 ^ 10, fun n hn P ↦ ?_⟩
  rw [card_conjInter_ne_bot_eq_of_sylow P (PaperLib.PermutationWreathProduct.sylowWreath 2 n)]
  simp_rw [Sylow.coe_subgroup_smul, PaperLib.PermutationWreathProduct.coe_sylowWreath]
  refine (card_conjInter_ne_bot_le_sum_cycleType
    (PaperLib.PermutationWreathProduct.sylowWreathSubgroup 2 n)
    (PaperLib.PermutationWreathProduct.sylowWreath 2 n).isPGroup).trans ?_
  rw [show Finset.Icc 1 (n / 2) = Finset.Icc 1 219 ∪ Finset.Icc 220 (n / 2) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
  have hhead : ∑ k ∈ Finset.Icc 1 219,
      (Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup 2 n |
          (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k 2} : ℝ) ^ 2 /
        (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) ≤
      (108 / 100 : ℝ) * (7 / 10) := by
    calc ∑ k ∈ Finset.Icc 1 219, _
        ≤ ∑ k ∈ Finset.Icc 1 219, (108 / 100 : ℝ) * (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ sylowWreath_two_small_k_ratio_le hn
            (by have := (Finset.mem_Icc.mp hk).2; omega)
      _ = (108 / 100 : ℝ) * ∑ k ∈ Finset.Icc 1 219, (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (108 / 100 : ℝ) * (7 / 10) :=
          mul_le_mul_of_nonneg_left (sum_half_pow_div_factorial_le 219) (by norm_num)
  linarith [hhead, sylowWreath_two_tail_sum_le n]

end Equiv.Perm

namespace alternatingGroup

/-- **Asymptotic $\le 99/100$ conjugate-intersection bound for Sylow $2$-subgroups of
$\mathrm{Alt}(n)$**: there exists $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and all
$P \in \mathrm{Syl}_2(\mathrm{Alt}(n))$, the proportion of $g \in \mathrm{Alt}(n)$ with
$P \cap g P g^{-1} \ne \{1\}$ is at most $99 / 100$. -/
theorem exists_sylow_two_conjInter_ne_bot_prob_le :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ P : Sylow 2 (alternatingGroup (Fin n)),
      (Nat.card {g : alternatingGroup (Fin n) |
          (P : Subgroup (alternatingGroup (Fin n))) ⊓
            ((g • P : Sylow 2 (alternatingGroup (Fin n))) :
              Subgroup (alternatingGroup (Fin n))) ≠ ⊥} : ℝ) /
        (Nat.card (alternatingGroup (Fin n)) : ℝ) ≤ 99 / 100 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨10 ^ 10, fun n hn P ↦ ?_⟩
  simp_rw [Sylow.coe_subgroup_smul]
  refine (card_conjInter_ne_bot_le_sum_cycleType (by omega) P.toSubgroup P.isPGroup).trans ?_
  rw [show (Finset.Icc 1 (n / 2)).filter (fun k ↦ (2 : ℕ) = 2 → Even k) =
      (Finset.Icc 1 (n / 2)).filter Even by ext k; simp]
  have hsub : (Finset.Icc 1 (n / 2)).filter Even ⊆
      (Finset.Icc 1 219).filter Even ∪ Finset.Icc 220 (n / 2) := fun k hk ↦ by
    have h1 := Finset.mem_filter.mp hk; have h2 := Finset.mem_Icc.mp h1.1
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    by_cases hk219 : k ≤ 219
    · left; exact ⟨⟨h2.1, hk219⟩, h1.2⟩
    · right; exact ⟨by omega, h2.2⟩
  have hsum_le : ∑ k ∈ (Finset.Icc 1 (n / 2)).filter Even,
      (Nat.card {σ : P.toSubgroup |
          ((σ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).cycleType =
            Multiset.replicate k 2} : ℝ) ^ 2 /
        (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) ≤
      (108 / 100 : ℝ) * (1 / 5) + 1 / 1000 := by
    have hstep1 : ∑ k ∈ (Finset.Icc 1 (n / 2)).filter Even,
        (Nat.card {σ : P.toSubgroup |
            ((σ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).cycleType =
              Multiset.replicate k 2} : ℝ) ^ 2 /
          (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) ≤
        ∑ k ∈ (Finset.Icc 1 (n / 2)).filter Even,
          (Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup 2 n |
              (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k 2} : ℝ) ^ 2 /
            (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) :=
      Finset.sum_le_sum fun k _ ↦ by
        gcongr; exact_mod_cast card_alt_sylow_cycleType_le_wreath P k
    refine hstep1.trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans ?_
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega)]
    have hhead : ∑ k ∈ (Finset.Icc 1 219).filter Even,
        (Nat.card {σ : PaperLib.PermutationWreathProduct.sylowWreathSubgroup 2 n |
            (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k 2} : ℝ) ^ 2 /
          (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k 2} : ℝ) ≤
        (108 / 100 : ℝ) * (1 / 5) := by
      calc ∑ k ∈ (Finset.Icc 1 219).filter Even, _
          ≤ ∑ k ∈ (Finset.Icc 1 219).filter Even,
              (108 / 100 : ℝ) * (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ sylowWreath_two_small_k_ratio_le hn
              (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2; omega)
        _ = (108 / 100 : ℝ) *
              ∑ k ∈ (Finset.Icc 1 219).filter Even, (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (108 / 100 : ℝ) * (1 / 5) :=
            mul_le_mul_of_nonneg_left (sum_even_half_pow_div_factorial_le 219) (by norm_num)
    exact add_le_add hhead (sylowWreath_two_tail_sum_le n)
  linarith

end alternatingGroup

/-! ### 4. Prime counting $o(n)$ helper -/

namespace Nat

/-- Prime counting density tends to zero: `(n.primeCounting : ℝ) / (n : ℝ) → 0` as `n → ∞`,
proved from Chebyshev's explicit bound `Chebyshev.pi_le_log4_mul_div`. -/
theorem tendsto_primeCounting_div_atTop_zero :
    Filter.Tendsto (fun n : ℕ ↦ (n.primeCounting : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ Real.log 4 / Real.log (Real.sqrt (n : ℝ)) +
      1 / Real.sqrt (n : ℝ)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [Real.norm_of_nonneg (by positivity)]
    have hcheb := Chebyshev.pi_le_log4_mul_div hn1
    rw [Nat.floor_natCast] at hcheb
    rw [div_le_iff₀ hn_pos]
    refine hcheb.trans (le_of_eq ?_)
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have h2 : Real.sqrt (n : ℝ) = (n : ℝ) / Real.sqrt (n : ℝ) :=
      (eq_div_iff hsqrt_pos.ne').mpr hsq
    calc Real.log 4 * (n : ℝ) / Real.log (Real.sqrt (n : ℝ)) + Real.sqrt (n : ℝ)
        = Real.log 4 / Real.log (Real.sqrt (n : ℝ)) * (n : ℝ) + Real.sqrt (n : ℝ) := by
          rw [div_mul_eq_mul_div]
      _ = Real.log 4 / Real.log (Real.sqrt (n : ℝ)) * (n : ℝ) + (n : ℝ) / Real.sqrt (n : ℝ) :=
          congrArg (_ + ·) h2
      _ = (Real.log 4 / Real.log (Real.sqrt (n : ℝ)) + 1 / Real.sqrt (n : ℝ)) * (n : ℝ) := by
          ring
  · have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.mpr fun b ↦ ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max b 0 ^ 2))] with n hn
      calc b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt
            ((Nat.le_ceil _).trans (by exact_mod_cast hn))
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log 4 / Real.log (Real.sqrt (n : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hsqrt)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    simpa using h1.add h2

end Nat
