module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Conjugacy Class Cardinalities and Markov Prime-Order Sylow Intersection Bounds

This module proves the conjugacy-class size formula for products of $k$ disjoint $p$-cycles in
`Equiv.Perm (Fin n)`, order-$p$ and alternating-group sign characterizations, Markov's prime-order
conjugate-intersection bounds for $p$-subgroups of `Equiv.Perm (Fin n)` and
`alternatingGroup (Fin n)`, and a concrete witness in $\mathfrak{S}_5$.

## Main declarations

- `Equiv.Perm.natCard_cycleType_replicate_prime`,
  `Equiv.Perm.pow_prime_eq_one_and_ne_one_iff`,
  `Equiv.Perm.card_support_of_cycleType_replicate`,
  `Equiv.Perm.sign_of_cycleType_replicate_two`,
  `Equiv.Perm.mem_alternatingGroup_of_cycleType_replicate_two`.
- `Equiv.Perm.card_conjInter_ne_bot_le_sum_cycleType`,
  `alternatingGroup.card_conjInter_ne_bot_le_sum_cycleType`.
- `Equiv.Perm.natCard_cycleType_replicate_three_fin_five`.

## References

* Francesca Lisi, Luca Sabatini, *Sylow subgroups for distinct primes and intersection of
  nilpotent subgroups*, arXiv:2505.21222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Pointwise

/-! ### 1. Conjugacy class sizes and characterizations for products of disjoint $p$-cycles -/

namespace Equiv.Perm

/-- The cardinality of the conjugacy class of products of `k` disjoint `p`-cycles in
`Equiv.Perm (Fin n)` satisfies `|C_{p, k}| * (p ^ k * k! * (n - p * k)!) = n!` whenever `p` is
prime and `p * k ≤ n`. -/
theorem natCard_cycleType_replicate_prime {n p k : ℕ} (hp : p.Prime) (hpk : p * k ≤ n) :
    Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} *
      (p ^ k * k.factorial * (n - p * k).factorial) = n.factorial := by
  classical
  have hmul := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) (Multiset.replicate k p)
  rw [ite_eq_left ⟨by simpa [mul_comm] using hpk,
    fun a ha ↦ (Multiset.mem_replicate.mp ha).2 ▸ hp.two_le⟩, Fintype.card_fin] at hmul
  have hcount : (∏ m ∈ (Multiset.replicate k p).toFinset,
      ((Multiset.replicate k p).count m).factorial) = k.factorial := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [show (Multiset.replicate k p).toFinset = {p} by ext m; simp [hk],
        Finset.prod_singleton, Multiset.count_replicate_self]
  rw [show (Multiset.replicate k p).sum = p * k by simp [mul_comm],
    show (Multiset.replicate k p).prod = p ^ k by simp, hcount] at hmul
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ({g : Equiv.Perm (Fin n) | g.cycleType = Multiset.replicate k p} : Finset _).card * _ = _
  rw [← hmul]
  ac_rfl

/-- A permutation `σ : Equiv.Perm (Fin n)` has prime order `p` (`σ ^ p = 1 ∧ σ ≠ 1`) if and only
if its cycle type is `Multiset.replicate k p` for some `1 ≤ k` with `p * k ≤ n`. -/
theorem pow_prime_eq_one_and_ne_one_iff {n p : ℕ} [hp : Fact p.Prime] {σ : Equiv.Perm (Fin n)} :
    (σ ^ p = 1 ∧ σ ≠ 1) ↔
      ∃ k, 1 ≤ k ∧ p * k ≤ n ∧ σ.cycleType = Multiset.replicate k p := by
  refine ⟨fun ⟨hpow, hne⟩ ↦ ⟨σ.cycleType.card,
    Nat.succ_le_iff.mpr (Equiv.Perm.card_cycleType_pos.mpr hne), ?_,
    Equiv.Perm.cycleType_of_pow_prime_eq_one hpow⟩, fun ⟨k, hk1, _, hct⟩ ↦
    ⟨Equiv.Perm.pow_prime_eq_one_iff.mpr fun c hc ↦ (Multiset.mem_replicate.mp (hct ▸ hc)).2,
      fun h1 ↦ by
        rw [h1, Equiv.Perm.cycleType_one] at hct
        have := congrArg Multiset.card hct; simp at this; omega⟩⟩
  have hle := Equiv.Perm.sum_cycleType_le σ
  rwa [Equiv.Perm.cycleType_of_pow_prime_eq_one hpow, Fintype.card_fin,
    Multiset.sum_replicate, smul_eq_mul, mul_comm] at hle

/-- If `σ : Equiv.Perm (Fin n)` has cycle type `Multiset.replicate k p`, then its support has
cardinality `p * k`. -/
theorem card_support_of_cycleType_replicate {n p k : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ.cycleType = Multiset.replicate k p) : σ.supportFinset.card = p * k := by
  rw [← Equiv.Perm.sum_cycleType, hσ, Multiset.sum_replicate, smul_eq_mul, mul_comm]

/-- A product of `k` disjoint transpositions has sign `(-1 : ℤˣ) ^ k`. -/
theorem sign_of_cycleType_replicate_two {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ.cycleType = Multiset.replicate k 2) : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ k := by
  rw [Equiv.Perm.sign_of_cycleType', hσ, Multiset.map_replicate, Multiset.prod_replicate]; simp

/-- A product of `k` disjoint transpositions lies in `alternatingGroup (Fin n)` if and only if
`k` is even. -/
theorem mem_alternatingGroup_of_cycleType_replicate_two {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ.cycleType = Multiset.replicate k 2) : σ ∈ alternatingGroup (Fin n) ↔ Even k := by
  rw [Equiv.Perm.mem_alternatingGroup, sign_of_cycleType_replicate_two hσ,
    neg_one_pow_eq_one_iff_even]; decide

/-! ### 2. Markov prime-order intersection bounds -/

private lemma card_conj_eq_fiber {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hct : σ.cycleType = τ.cycleType) :
    Nat.card {g : Equiv.Perm (Fin n) | g * τ * g⁻¹ = σ} *
      Nat.card {ρ : Equiv.Perm (Fin n) | ρ.cycleType = τ.cycleType} =
      Nat.card (Equiv.Perm (Fin n)) := by
  classical
  obtain ⟨g₀, hg₀⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct.symm)
  have hfib : Nat.card {g : Equiv.Perm (Fin n) | g * τ * g⁻¹ = σ} =
      Nat.card (Subgroup.centralizer ({τ} : Set (Equiv.Perm (Fin n)))) :=
    Nat.card_congr
      { toFun := fun g ↦ ⟨g₀⁻¹ * g.val, Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
          rw [Set.mem_singleton_iff] at hx; subst hx
          have h4 : g.val * x * g.val⁻¹ = g₀ * x * g₀⁻¹ := g.property.trans hg₀.symm
          calc x * (g₀⁻¹ * g.val) = g₀⁻¹ * (g₀ * x * g₀⁻¹) * g.val := by group
            _ = g₀⁻¹ * (g.val * x * g.val⁻¹) * g.val := by rw [← h4]
            _ = (g₀⁻¹ * g.val) * x := by group⟩
        invFun := fun c ↦ ⟨g₀ * c.val, by
          have hc : τ * c.val = c.val * τ := Subgroup.mem_centralizer_iff.mp c.property τ rfl
          calc (g₀ * c.val) * τ * (g₀ * c.val)⁻¹ = g₀ * (c.val * τ) * c.val⁻¹ * g₀⁻¹ := by group
            _ = g₀ * (τ * c.val) * c.val⁻¹ * g₀⁻¹ := by rw [← hc]
            _ = g₀ * τ * g₀⁻¹ := by group
            _ = σ := hg₀⟩
        left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp) }
  rw [hfib, Nat.card_perm, Nat.card_fin,
    show {ρ : Equiv.Perm (Fin n) | ρ.cycleType = τ.cycleType} =
      {ρ : Equiv.Perm (Fin n) | IsConj τ ρ} by
        ext ρ; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Equiv.Perm.isConj_iff_cycleType_eq,
          eq_comm],
    mul_comm, Equiv.Perm.nat_card_centralizer τ]
  simpa [Fintype.card_fin] using Equiv.Perm.card_isConj_mul_eq τ

private lemma exists_prime_order_of_isPGroup_ne_bot {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] {H : Subgroup G} (hH : IsPGroup p H) (hne : H ≠ ⊥) :
    ∃ x ∈ H, x ^ p = 1 ∧ x ≠ 1 := by
  have : Nontrivial H := by
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne; exact ⟨⟨x, 1, hx⟩⟩
  have hcard : 1 < Nat.card H := Finite.one_lt_card
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hk; omega
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) p (hk ▸ dvd_pow_self p hkpos.ne')
  exact ⟨y.val, y.property, by exact_mod_cast congrArg Subtype.val (show y ^ p = 1 by
    rw [← hy, pow_orderOf_eq_one]),
    fun h1 ↦ hp.out.ne_one (by rw [← hy, show y = 1 from Subtype.ext h1, orderOf_one])⟩

/-- Markov prime-order intersection bound in `Equiv.Perm (Fin n)`: for any prime `p` and any
`p`-subgroup `P ≤ Equiv.Perm (Fin n)`, the proportion of `g` with `P ⊓ MulAut.conj g • P ≠ ⊥` is
at most `∑ k ∈ Finset.Icc 1 (n / p), |P ∩ C_{p, k}| ^ 2 / |C_{p, k}|`. -/
theorem card_conjInter_ne_bot_le_sum_cycleType {n p : ℕ} [hp : Fact p.Prime]
    (P : Subgroup (Equiv.Perm (Fin n))) (hP : IsPGroup p P) :
    (Nat.card {g : Equiv.Perm (Fin n) | P ⊓ MulAut.conj g • P ≠ ⊥} : ℝ) /
        (Nat.card (Equiv.Perm (Fin n)) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 (n / p),
        (Nat.card {σ : P | (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} : ℝ) ^ 2 /
          (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} : ℝ) := by
  classical
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun g ↦ P ⊓ MulAut.conj g • P ≠ ⊥
  let Pk (k : ℕ) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ ↦
    σ ∈ P ∧ σ.cycleType = Multiset.replicate k p
  let Ck (k : ℕ) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ ↦
    σ.cycleType = Multiset.replicate k p
  have hS_sub : S ⊆ (Finset.Icc 1 (n / p)).biUnion fun k ↦ (Pk k ×ˢ Pk k).biUnion fun st ↦
      Finset.univ.filter fun g : Equiv.Perm (Fin n) ↦ g * st.2 * g⁻¹ = st.1 := by
    intro g hg; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨σ, hσmem, hσpow, hσne⟩ :=
      exists_prime_order_of_isPGroup_ne_bot (hP.to_inf_left (K := MulAut.conj g • P)) hg
    obtain ⟨k, hk1, hpk, hct⟩ := pow_prime_eq_one_and_ne_one_iff.mp ⟨hσpow, hσne⟩
    let τ : Equiv.Perm (Fin n) := g⁻¹ * σ * g
    have hτP : τ ∈ P := by
      simpa [τ, MulAut.conj_apply, mul_assoc] using
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hσmem.2
    have hτct : τ.cycleType = Multiset.replicate k p := by
      have hconj : IsConj τ σ := isConj_iff.mpr ⟨g, by simp [τ, mul_assoc]⟩
      rw [Equiv.Perm.isConj_iff_cycleType_eq.mp hconj, hct]
    exact Finset.mem_biUnion.mpr ⟨k,
      Finset.mem_Icc.mpr
        ⟨hk1, (Nat.le_div_iff_mul_le hp.out.pos).mpr (by rw [mul_comm]; exact hpk)⟩,
      Finset.mem_biUnion.mpr ⟨(σ, τ),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσmem.1, hct⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτP, hτct⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [τ, mul_assoc]⟩⟩⟩
  have hCk_eq : ∀ k, (Ck k).card =
      Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} := fun k ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hcard_le : (S.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (n / p),
      ((Pk k).card : ℝ) ^ 2 * ((Nat.card (Equiv.Perm (Fin n)) : ℝ) / ((Ck k).card : ℝ)) := by
    have h1 : (S.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (n / p), ∑ st ∈ Pk k ×ˢ Pk k,
        ((Finset.univ.filter fun g : Equiv.Perm (Fin n) ↦ g * st.2 * g⁻¹ = st.1).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS_sub).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    refine h1.trans (le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_))
    have hpk : p * k ≤ n := by
      have := (Nat.le_div_iff_mul_le hp.out.pos).mp (Finset.mem_Icc.mp hk).2
      rwa [mul_comm]
    have hCk_pos : (0 : ℝ) < ((Ck k).card : ℝ) := by
      have hmul := natCard_cycleType_replicate_prime hp.out hpk
      rw [hCk_eq k]
      exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦
        (Nat.factorial_pos n).ne (by rwa [h0, zero_mul] at hmul)
    have hfib : ∀ st ∈ Pk k ×ˢ Pk k,
        ((Finset.univ.filter fun g : Equiv.Perm (Fin n) ↦ g * st.2 * g⁻¹ = st.1).card : ℝ) =
          (Nat.card (Equiv.Perm (Fin n)) : ℝ) / ((Ck k).card : ℝ) := fun st hst ↦ by
      simp only [Finset.mem_product, Pk, Finset.mem_filter, Finset.mem_univ, true_and] at hst
      have hmul := card_conj_eq_fiber (hst.1.2.trans hst.2.2.symm); rw [hst.2.2] at hmul
      rw [show (Finset.univ.filter fun g : Equiv.Perm (Fin n) ↦ g * st.2 * g⁻¹ = st.1).card =
          Nat.card {g : Equiv.Perm (Fin n) | g * st.2 * g⁻¹ = st.1} by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl,
        eq_div_iff hCk_pos.ne', hCk_eq k]; exact_mod_cast hmul
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    push_cast; rw [sq]
  have hG_pos : (0 : ℝ) < (Nat.card (Equiv.Perm (Fin n)) : ℝ) := by
    rw [Nat.card_perm, Nat.card_fin]; exact_mod_cast Nat.factorial_pos n
  rw [show (Nat.card {g : Equiv.Perm (Fin n) | P ⊓ MulAut.conj g • P ≠ ⊥} : ℝ) = (S.card : ℝ) by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl, div_le_iff₀ hG_pos]
  refine hcard_le.trans (le_of_eq (by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hPk_eq : (Pk k).card =
        Nat.card {σ : P | (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun σ ↦ ⟨⟨σ.val, (Finset.mem_filter.mp σ.property).2.1⟩,
          (Finset.mem_filter.mp σ.property).2.2⟩
          invFun := fun σ ↦ ⟨σ.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.val.property,
            σ.property⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    rw [hPk_eq, hCk_eq k, div_mul_eq_mul_div, mul_div_assoc']))

/-- Concrete `[Nontrivial]` witness: in `Equiv.Perm (Fin 5)`, there are exactly `20` 3-cycles
(`cycleType = Multiset.replicate 1 3`). -/
theorem natCard_cycleType_replicate_three_fin_five :
    Nat.card {σ : Equiv.Perm (Fin 5) | σ.cycleType = Multiset.replicate 1 3} = 20 := by
  have h := natCard_cycleType_replicate_prime (n := 5) (p := 3) (k := 1) Nat.prime_three (by omega)
  have h6 : 3 ^ 1 * (1 : ℕ).factorial * (5 - 3 * 1).factorial = 6 := by decide
  have h120 : (5 : ℕ).factorial = 120 := by decide
  rw [h6, h120] at h
  omega

end Equiv.Perm

namespace alternatingGroup

/-- Markov prime-order intersection bound in `alternatingGroup (Fin n)` for `2 ≤ n`: for any
prime `p` and any `p`-subgroup `P_A ≤ alternatingGroup (Fin n)`, the conjugate-intersection
probability in `alternatingGroup (Fin n)` is bounded by `2` times the cycle-type sum (restricted
to even `k` when `p = 2`). -/
theorem card_conjInter_ne_bot_le_sum_cycleType {n p : ℕ} (hn : 2 ≤ n) [hp : Fact p.Prime]
    (P_A : Subgroup (alternatingGroup (Fin n))) (hP : IsPGroup p P_A) :
    (Nat.card {g : alternatingGroup (Fin n) | P_A ⊓ MulAut.conj g • P_A ≠ ⊥} : ℝ) /
        (Nat.card (alternatingGroup (Fin n)) : ℝ) ≤
      2 * ∑ k ∈ (Finset.Icc 1 (n / p)).filter (fun k ↦ p = 2 → Even k),
        (Nat.card {σ : P_A | ((σ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).cycleType =
            Multiset.replicate k p} : ℝ) ^ 2 /
          (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} : ℝ) := by
  classical
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let P : Subgroup (Equiv.Perm (Fin n)) := P_A.map (alternatingGroup (Fin n)).subtype
  have hcard_le :
      Nat.card {g : alternatingGroup (Fin n) | P_A ⊓ MulAut.conj g • P_A ≠ ⊥} ≤
        Nat.card {g : Equiv.Perm (Fin n) | P ⊓ MulAut.conj g • P ≠ ⊥} := by
    let mapG : {g : alternatingGroup (Fin n) | P_A ⊓ MulAut.conj g • P_A ≠ ⊥} →
        {g : Equiv.Perm (Fin n) | P ⊓ MulAut.conj g • P ≠ ⊥} := fun g ↦
      ⟨g.val.val, fun hbot ↦ g.property <| (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ by
        obtain ⟨y, hy, hyx⟩ := hx.2
        have hxP : (x : Equiv.Perm (Fin n)) ∈ P ⊓ MulAut.conj g.val.val • P :=
          ⟨⟨x, hx.1, rfl⟩, y.val, ⟨y, hy, rfl⟩, congrArg Subtype.val hyx⟩
        rw [hbot] at hxP; exact Subtype.ext hxP⟩
    exact Nat.card_le_card_of_injective mapG fun _ _ hab ↦
      Subtype.ext (Subtype.ext (congrArg (fun x :
        {g : Equiv.Perm (Fin n) | P ⊓ MulAut.conj g • P ≠ ⊥} ↦ x.val) hab))
  have hAcard : (Nat.card (alternatingGroup (Fin n)) : ℝ) =
      (Nat.card (Equiv.Perm (Fin n)) : ℝ) / 2 := by
    have h2R : (2 : ℝ) * (Nat.card (alternatingGroup (Fin n)) : ℝ) =
        (Nat.card (Equiv.Perm (Fin n)) : ℝ) := by
      exact_mod_cast two_mul_nat_card_alternatingGroup (α := Fin n)
    rw [← h2R, mul_comm (2 : ℝ), mul_div_cancel_right₀ _ (by norm_num)]
  have hstep1 : (Nat.card {g : alternatingGroup (Fin n) | P_A ⊓ MulAut.conj g • P_A ≠ ⊥} : ℝ) /
        (Nat.card (alternatingGroup (Fin n)) : ℝ) ≤
      2 * ((Nat.card {g : Equiv.Perm (Fin n) | P ⊓ MulAut.conj g • P ≠ ⊥} : ℝ) /
        (Nat.card (Equiv.Perm (Fin n)) : ℝ)) := by
    rw [hAcard, div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc]; gcongr
  refine hstep1.trans ((mul_le_mul_of_nonneg_left
    (Equiv.Perm.card_conjInter_ne_bot_le_sum_cycleType P (hP.map _))
    (by positivity)).trans (le_of_eq ?_))
  congr 1; symm; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbij : Nat.card {σ : P_A | ((σ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).cycleType =
          Multiset.replicate k p} =
      Nat.card {σ : P | (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} :=
    Nat.card_congr
      { toFun := fun σ ↦ ⟨⟨σ.val.val.val, ⟨σ.val.val, σ.val.property, rfl⟩⟩, σ.property⟩
        invFun := fun σ ↦
          have hmemA : (σ.val : Equiv.Perm (Fin n)) ∈ alternatingGroup (Fin n) := by
            obtain ⟨y, _, hy⟩ := σ.val.property; exact hy ▸ y.property
          have hmemPA : (⟨σ.val.val, hmemA⟩ : alternatingGroup (Fin n)) ∈ P_A := by
            obtain ⟨y, hy, hy'⟩ := σ.val.property
            exact (show (⟨σ.val.val, hmemA⟩ : alternatingGroup (Fin n)) = y from
              Subtype.ext hy'.symm).symm ▸ hy
          ⟨⟨⟨σ.val.val, hmemA⟩, hmemPA⟩, σ.property⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  split_ifs with hcond
  · rw [hbij]
  · push Not at hcond; rcases hcond with ⟨rfl, hodd⟩
    have hemp : IsEmpty {σ : P | (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k 2} :=
      ⟨fun σ ↦ by
        obtain ⟨y, _, hy⟩ := σ.val.property
        exact Nat.not_even_iff_odd.mpr hodd
          ((Equiv.Perm.mem_alternatingGroup_of_cycleType_replicate_two σ.property).mp
            (hy ▸ y.property))⟩
    rw [Nat.card_of_isEmpty]; simp

end alternatingGroup
