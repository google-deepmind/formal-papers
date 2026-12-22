module

public import PaperLib.GroupTheory.LatticeNormalReflection.NonnormalConjClasses
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.Torsion.PiCoprimeDecomposition
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Explicit Families of Finite Groups with $\gamma(G) = 2$

This module characterizes finite groups with $\gamma(G) = 2$ in terms of two distinct conjugacy
orbits of non-normal subgroups and proves that all five explicit infinite/sporadic families in
Mousavi's classification outside the $p$-group case satisfy
`Group.nonNormalConjClassCount G = 2`:

1. The alternating group $A_4$ (`Group.nonNormalConjClassCount_alternatingGroup_four`).
2. Split metacyclic groups $\mathbb{Z}_q \rtimes \mathbb{Z}_{p^n}$ with $p, q$ prime, $n \ge 2$,
   and acting unit of order $p^2$ (`Group.nonNormalConjClassCount_splitMetacyclic_prime_pow_sq`).
3. Direct products $(\mathbb{Z}_r \rtimes \mathbb{Z}_{p^n}) \times \mathbb{Z}_q$ with $p, q, r$
   prime, $p \neq q$, $q \neq r$, $n \ge 1$, and acting unit of order $p$
   (`Group.nonNormalConjClassCount_splitMetacyclic_prod_zmod`).
4. Split metacyclic groups $\mathbb{Z}_{q^2} \rtimes \mathbb{Z}_{p^n}$ with distinct primes $p, q$,
   $n \ge 1$, and acting unit of order $p$
   (`Group.nonNormalConjClassCount_splitMetacyclic_prime_sq`).
5. Direct products $\mathrm{Mod}_{p, k} \times \mathbb{Z}_q$ with distinct primes $p, q$ and
   $p \neq 2 \lor 0 < k$ (`Group.nonNormalConjClassCount_modularMaximalCyclic_prod_zmod`).

## Main declarations

- `Group.nonNormalConjClassCount_eq_two_iff_exists_orbits`
- `Group.nonNormalConjClassCount_alternatingGroup_four`
- `Group.nonNormalConjClassCount_splitMetacyclic_prime_pow_sq`
- `Group.nonNormalConjClassCount_splitMetacyclic_prod_zmod`
- `Group.nonNormalConjClassCount_splitMetacyclic_prime_sq`
- `Group.nonNormalConjClassCount_modularMaximalCyclic_prod_zmod`

## Source correspondence

- Mousavi (1999), *On finite groups with few non-normal subgroups*, Comm. Algebra 27 (1999),
  3143–3151.
- Lazorec & Tărnăuceanu (2018), *Finite groups with two relative subgroup commutativity degrees*
  (`arXiv:1801.09133`).
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Group

section OrbitCharacterization

variable {G : Type*} [Group G]

/-- Two Sylow `p`-subgroups of a finite group lie in the same `ConjAct G`-orbit as subgroups. -/
private lemma sylow_mem_orbit [Finite G] {p : ℕ} [Fact p.Prime] (P Q : Sylow p G) :
    (Q : Subgroup G) ∈ MulAction.orbit (ConjAct G) (P : Subgroup G) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  refine ⟨ConjAct.toConjAct g, ?_⟩
  have hsub := congrArg (fun R : Sylow p G ↦ (R : Set G)) hg
  rw [Sylow.coe_smul] at hsub
  ext x
  have hx : x ∈ (Q : Set G) ↔ x ∈ (Q : Subgroup G) := Iff.rfl
  rw [← hx, ← hsub, mem_toConjAct_smul_iff, Set.mem_smul_set]
  constructor
  · intro hmem
    exact ⟨g⁻¹ * x * g, hmem, by rw [MulAut.smul_def, MulAut.conj_apply]; group⟩
  · rintro ⟨y, hy, rfl⟩
    rw [MulAut.smul_def, MulAut.conj_apply]
    have hyP : y ∈ (P : Subgroup G) := hy
    simpa [mul_assoc] using hyP

/-- A finite group `G` has `nonNormalConjClassCount G = 2` if and only if there exist two
non-normal subgroups `H₁, H₂ ≤ G` in distinct conjugacy orbits such that every non-normal
subgroup of `G` is conjugate to `H₁` or `H₂`. -/
theorem nonNormalConjClassCount_eq_two_iff_exists_orbits :
    nonNormalConjClassCount G = 2 ↔
      ∃ H₁ H₂ : Subgroup G, ¬ H₁.Normal ∧ ¬ H₂.Normal ∧
        H₂ ∉ MulAction.orbit (ConjAct G) H₁ ∧
        ∀ K : Subgroup G, ¬ K.Normal →
          K ∈ MulAction.orbit (ConjAct G) H₁ ∨ K ∈ MulAction.orbit (ConjAct G) H₂ := by
  rw [nonNormalConjClassCount_def, Nat.card_eq_two_iff]
  constructor
  · rintro ⟨⟨S₁, H₁, hH₁, rfl⟩, ⟨S₂, H₂, hH₂, rfl⟩, hne, huniv⟩
    refine ⟨H₁, H₂, hH₁, hH₂, ?_, fun K hK ↦ ?_⟩
    · intro hmem
      apply hne
      apply Subtype.ext
      exact (MulAction.orbit_eq_iff.mpr hmem).symm
    · have hmem : (⟨MulAction.orbit (ConjAct G) K, K, hK, rfl⟩ : nonNormalConjClasses G) ∈
          ({⟨MulAction.orbit (ConjAct G) H₁, H₁, hH₁, rfl⟩,
            ⟨MulAction.orbit (ConjAct G) H₂, H₂, hH₂, rfl⟩} :
              Set (nonNormalConjClasses G)) := by
        rw [huniv]; exact Set.mem_univ _
      rcases hmem with h1 | h2
      · left
        have horb : MulAction.orbit (ConjAct G) K = MulAction.orbit (ConjAct G) H₁ :=
          congrArg Subtype.val h1
        rw [← horb]; exact MulAction.mem_orbit_self K
      · right
        have horb : MulAction.orbit (ConjAct G) K = MulAction.orbit (ConjAct G) H₂ :=
          congrArg Subtype.val h2
        rw [← horb]; exact MulAction.mem_orbit_self K
  · rintro ⟨H₁, H₂, hH₁, hH₂, hnot, hall⟩
    refine ⟨⟨MulAction.orbit (ConjAct G) H₁, H₁, hH₁, rfl⟩,
      ⟨MulAction.orbit (ConjAct G) H₂, H₂, hH₂, rfl⟩, ?_, ?_⟩
    · intro hEq
      have horb : MulAction.orbit (ConjAct G) H₁ = MulAction.orbit (ConjAct G) H₂ :=
        congrArg Subtype.val hEq
      exact hnot (MulAction.orbit_eq_iff.mp horb.symm)
    · ext ⟨S, K, hK, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases hall K hK with h1 | h2
      · left; exact Subtype.ext (MulAction.orbit_eq_iff.mpr h1)
      · right; exact Subtype.ext (MulAction.orbit_eq_iff.mpr h2)

/-- A cyclic group of prime order `q` has exactly `2` subgroups. -/
private lemma natCard_subgroup_zmod_prime {q : ℕ} (hq : q.Prime) :
    Nat.card (Subgroup (Multiplicative (ZMod q))) = 2 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod q)) = q := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [TauCeti.card_subgroups_eq_card_divisors, hcard, hq.divisors]
  exact Finset.card_pair hq.one_lt.ne

end OrbitCharacterization

section TypeOne

/-- The alternating group $A_4$ has exactly two conjugacy classes of non-normal subgroups
(the three subgroups of order $2$ and the four Sylow $3$-subgroups):
$\gamma(A_4) = 2$. -/
theorem nonNormalConjClassCount_alternatingGroup_four :
    nonNormalConjClassCount (alternatingGroup (Fin 4)) = 2 := by
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := Nat.prime_three
  have : Fact (Nat.Prime 2) := ⟨h2⟩
  have : Fact (Nat.Prime 3) := ⟨h3⟩
  let t₀ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.sign_swap (by decide)]; rfl⟩
  let c₀ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.sign_swap (by decide)]; rfl⟩
  have ht₀_ne : t₀ ≠ 1 := by decide
  have ht₀_sq : t₀ ^ 2 = 1 := by decide
  have ht₀_ord : orderOf t₀ = 2 := orderOf_eq_prime ht₀_sq ht₀_ne
  have hc₀_ne : c₀ ≠ 1 := by decide
  have hc₀_cube : c₀ ^ 3 = 1 := by decide
  have hc₀_ord : orderOf c₀ = 3 := orderOf_eq_prime hc₀_cube hc₀_ne
  let H₂ : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers t₀
  let H₃ : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers c₀
  have hH₂_card : Nat.card H₂ = 2 := by rw [Nat.card_zpowers, ht₀_ord]
  have hH₃_card : Nat.card H₃ = 3 := by rw [Nat.card_zpowers, hc₀_ord]
  have hH₂_not_norm : ¬ H₂.Normal := by
    intro hN
    have hmem : c₀ * t₀ * c₀⁻¹ ∈ H₂ := hN.conj_mem t₀ (Subgroup.mem_zpowers t₀) c₀
    have hne1 : c₀ * t₀ * c₀⁻¹ ≠ 1 := by decide
    have heq : c₀ * t₀ * c₀⁻¹ = t₀ := eq_of_mem_zpowers_orderOf_two ht₀_ord hmem hne1
    exact absurd heq (by decide)
  have hH₃_not_norm : ¬ H₃.Normal := by
    intro hN
    have hmem : t₀ * c₀ * t₀⁻¹ ∈ H₃ := hN.conj_mem c₀ (Subgroup.mem_zpowers c₀) t₀
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hmod : (Int.toNat (j % 3) : ℤ) = j % 3 :=
      Int.toNat_of_nonneg (Int.emod_nonneg j (by decide))
    have hj' : c₀ ^ (Int.toNat (j % 3)) = t₀ * c₀ * t₀⁻¹ := by
      rw [← zpow_natCast, hmod]
      calc c₀ ^ (j % 3) = c₀ ^ (((3 : ℕ) : ℤ) * (j / 3) + j % 3) := by
            rw [zpow_add, zpow_mul, zpow_natCast, hc₀_cube, one_zpow, one_mul]
        _ = c₀ ^ j := by norm_num; rw [Int.mul_ediv_add_emod]
        _ = t₀ * c₀ * t₀⁻¹ := hj
    have hlt3 : Int.toNat (j % 3) < 3 := by omega
    interval_cases Int.toNat (j % 3) <;> exact absurd hj' (by decide)
  have hH₃_not_orb : H₃ ∉ MulAction.orbit (ConjAct (alternatingGroup (Fin 4))) H₂ := by
    intro hmem
    have hEq := natCard_eq_of_mem_orbit hmem
    rw [hH₃_card, hH₂_card] at hEq
    omega
  have hconj2 : ∀ x : alternatingGroup (Fin 4),
      x ≠ 1 → x ^ 2 = 1 → ∃ g : alternatingGroup (Fin 4), g * t₀ * g⁻¹ = x := by
    decide
  rw [nonNormalConjClassCount_eq_two_iff_exists_orbits]
  refine ⟨H₂, H₃, hH₂_not_norm, hH₃_not_norm, hH₃_not_orb, fun K hK ↦ ?_⟩
  have hKdvd : Nat.card K ∣ 12 := hcardA4 ▸ Subgroup.card_subgroup_dvd_card K
  have hKpos : 0 < Nat.card K := Nat.card_pos
  have hKle : Nat.card K ≤ 12 := Nat.le_of_dvd (by decide) hKdvd
  interval_cases hKc : Nat.card K
  · exact absurd ((Subgroup.eq_bot_iff_card K).mpr hKc ▸ Subgroup.normal_bot) hK
  · left
    have hKcyc : IsCyclic K := isCyclic_of_prime_card hKc
    obtain ⟨x_sub, hx_ord_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
    let x : alternatingGroup (Fin 4) := x_sub
    have hx_ord : orderOf x = 2 := by rw [Subgroup.orderOf_coe, hx_ord_sub, hKc]
    have hx_ne : x ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hx_ord; omega
    have hx_sq : x ^ 2 = 1 := hx_ord ▸ pow_orderOf_eq_one x
    obtain ⟨g, hg⟩ := hconj2 x hx_ne hx_sq
    have hK_eq : K = Subgroup.zpowers x :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x_sub.property)
        (by rw [Nat.card_zpowers, hx_ord, hKc])).symm
    refine ⟨ConjAct.toConjAct g, ?_⟩
    rw [hK_eq]
    ext y
    rw [mem_toConjAct_smul_iff, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc x ^ k = (g * t₀ * g⁻¹) ^ k := by rw [hg]
        _ = g * t₀ ^ k * g⁻¹ :=
              by simpa only [MulAut.conj_apply] using (map_zpow (MulAut.conj g) t₀ k).symm
        _ = y := by rw [hk]; group
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc t₀ ^ k = (g⁻¹ * x * g) ^ k := by rw [← hg]; group
        _ = g⁻¹ * x ^ k * g := by
              have h1 := (map_zpow (MulAut.conj g⁻¹) x k).symm
              simpa only [MulAut.conj_apply, inv_inv] using h1
        _ = g⁻¹ * y * g := by rw [hk]
  · right
    have hfact3 : (Nat.card (alternatingGroup (Fin 4))).factorization 3 = 1 := by
      rw [hcardA4, show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
      simp
    let P₃ : Sylow 3 (alternatingGroup (Fin 4)) :=
      Sylow.ofCard H₃ (by rw [hH₃_card, hfact3, pow_one])
    let PK : Sylow 3 (alternatingGroup (Fin 4)) :=
      Sylow.ofCard K (by rw [hKc, hfact3, pow_one])
    exact sylow_mem_orbit P₃ PK
  · exfalso
    have hfact2 : (Nat.card (alternatingGroup (Fin 4))).factorization 2 = 2 := by
      rw [hcardA4, show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
      simp
    let PK : Sylow 2 (alternatingGroup (Fin 4)) :=
      Sylow.ofCard K (by rw [hKc, hfact2]; norm_num)
    have hKe : (PK : Subgroup (alternatingGroup (Fin 4))) = alternatingGroup.kleinFour (Fin 4) :=
      alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four (by simp) PK
    have hKn : (PK : Subgroup (alternatingGroup (Fin 4))).Normal :=
      hKe ▸ alternatingGroup.normal_kleinFour (by simp)
    exact hK hKn
  · exfalso; norm_num at hKdvd
  · exfalso
    have hidx : K.index = 2 := by
      have hmul := Subgroup.card_mul_index K
      rw [hKc, hcardA4] at hmul
      omega
    exact hK (Subgroup.normal_of_index_eq_two hidx)
  · exfalso; norm_num at hKdvd
  · exfalso; norm_num at hKdvd
  · exfalso; norm_num at hKdvd
  · exfalso; norm_num at hKdvd
  · exfalso; norm_num at hKdvd
  · exfalso
    exact hK ((Subgroup.eq_top_of_card_eq K (hKc.trans hcardA4.symm)) ▸ Subgroup.normal_top)

end TypeOne

section TypeTwo

/-- If $x \in \mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$ satisfies $x^{p^m} = 1$ with
$m + k \le n$, then $p^k$ divides $\mathrm{toAdd}(x).\mathrm{val}$. -/
private lemma zmod_prime_pow_dvd_val_of_pow_eq_one {p n m k : ℕ} (hp : p.Prime)
    (hmk : m + k ≤ n) {x : Multiplicative (ZMod (p ^ n))} (hx : x ^ (p ^ m) = 1) :
    p ^ k ∣ (Multiplicative.toAdd x).val := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hx_add : p ^ m • Multiplicative.toAdd x = 0 := by
    have := congrArg Multiplicative.toAdd hx
    simpa using this
  have hdvd : p ^ n ∣ p ^ m * (Multiplicative.toAdd x).val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    simpa [nsmul_eq_mul] using hx_add
  have hpn_split : p ^ n = p ^ m * p ^ (n - m) := by
    rw [← pow_add]; congr 1; omega
  have h1 : p ^ (n - m) ∣ (Multiplicative.toAdd x).val :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos m)).mp (hpn_split ▸ hdvd)
  exact dvd_trans (pow_dvd_pow p (by omega)) h1

/-- Left coordinate of `k ^ r` in `SplitMetacyclicGroup` when the right coordinate acts
trivially. -/
private lemma splitMetacyclic_pow_left {m d : ℕ} {u : (ZMod m)ˣ} {hu : u ^ d = 1}
    (k : SplitMetacyclicGroup m d u hu)
    (hu_kr : u ^ (ZMod.cast (Multiplicative.toAdd k.right) : ℤ) = 1) (r : ℕ) :
    (k ^ r).left = k.left ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ' k r, SemidirectProduct.mul_left, ih]
    apply Multiplicative.toAdd.injective
    simp [SplitMetacyclicGroup.action_apply_toAdd, hu_kr, pow_succ']

/-- Helper for Type (2): a subgroup `K` of `SplitMetacyclicGroup m d u hu` whose order is coprime
to `m` and whose right projection acts trivially lies in the center. -/
private lemma splitMetacyclic_le_center_of_card_dvd {m d : ℕ} [NeZero m] [NeZero d]
    {u : (ZMod m)ˣ} {hu : u ^ d = 1} (K : Subgroup (SplitMetacyclicGroup m d u hu)) (kcard : ℕ)
    (hK : Nat.card K = kcard)
    (hkr : ∀ k ∈ K, u ^ (ZMod.cast (Multiplicative.toAdd k.right) : ℤ) = 1)
    (hcop : Nat.Coprime m kcard) :
    K ≤ Subgroup.center (SplitMetacyclicGroup m d u hu) := by
  have : Finite (SplitMetacyclicGroup m d u hu) :=
    Nat.finite_of_card_ne_zero (by
      rw [SplitMetacyclicGroup.nat_card]; exact mul_ne_zero (NeZero.ne m) (NeZero.ne d))
  intro k hk
  rw [Subgroup.mem_center_iff]
  have hu_kr := hkr k hk
  have hk_pow : k ^ kcard = 1 := by
    have h1 : (⟨k, hk⟩ : K) ^ Nat.card K = 1 := by
      obtain ⟨c, hc⟩ := orderOf_dvd_natCard (⟨k, hk⟩ : K)
      rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [hK] at h1
    exact congrArg Subtype.val h1
  have hkl_one : k.left = 1 := by
    have hkl_pow : k.left ^ kcard = 1 := by
      rw [← splitMetacyclic_pow_left k hu_kr kcard, hk_pow]; rfl
    have hkl_m : k.left ^ m = 1 := by
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    exact orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes hcop
      (orderOf_dvd_of_pow_eq_one hkl_m) (orderOf_dvd_of_pow_eq_one hkl_pow)
  intro g
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by
    simp [SemidirectProduct.mul_right, mul_comm])
  simp only [SemidirectProduct.mul_left, hkl_one, toAdd_mul, toAdd_one,
    SplitMetacyclicGroup.action_apply_toAdd, hu_kr, Units.val_one, one_mul, mul_zero,
    add_zero]

/-- Helper for Type (2): every non-normal subgroup `K` lies in the orbit of `S` or `S₁`. -/
private lemma typeTwo_classify_nonNormal {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 2 ≤ n)
    {u : (ZMod q)ˣ} (hu_ord : orderOf u = p ^ 2) (hu : u ^ (p ^ n) = 1) (hpq_ne : q ≠ p)
    (hcomm_eq : commutator (SplitMetacyclicGroup q (p ^ n) u hu) =
      SplitMetacyclicGroup.baseSubgroup q (p ^ n) u hu)
    (hS₁_card : Nat.card (Subgroup.zpowers ((SplitMetacyclicGroup.s q (p ^ n) u hu) ^ p)) =
      p ^ (n - 1))
    (hB_card : Nat.card (SplitMetacyclicGroup.baseSubgroup q (p ^ n) u hu) = q)
    (hfact_p : (Nat.card (SplitMetacyclicGroup q (p ^ n) u hu)).factorization p = n)
    (PS : Sylow p (SplitMetacyclicGroup q (p ^ n) u hu))
    (hPS : (PS : Subgroup (SplitMetacyclicGroup q (p ^ n) u hu)) =
      Subgroup.zpowers (SplitMetacyclicGroup.s q (p ^ n) u hu))
    {K : Subgroup (SplitMetacyclicGroup q (p ^ n) u hu)} (hK : ¬ K.Normal) :
    K ∈ MulAction.orbit (ConjAct (SplitMetacyclicGroup q (p ^ n) u hu))
        (Subgroup.zpowers (SplitMetacyclicGroup.s q (p ^ n) u hu)) ∨
      K ∈ MulAction.orbit (ConjAct (SplitMetacyclicGroup q (p ^ n) u hu))
        (Subgroup.zpowers ((SplitMetacyclicGroup.s q (p ^ n) u hu) ^ p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (p ^ n) := ⟨hpn_pos.ne'⟩
  have : Finite (SplitMetacyclicGroup q (p ^ n) u hu) :=
    Nat.finite_of_card_ne_zero (by
      rw [SplitMetacyclicGroup.nat_card]; exact mul_ne_zero hq.ne_zero hpn_pos.ne')
  let s := SplitMetacyclicGroup.s q (p ^ n) u hu
  let B := SplitMetacyclicGroup.baseSubgroup q (p ^ n) u hu
  let S : Subgroup (SplitMetacyclicGroup q (p ^ n) u hu) := Subgroup.zpowers s
  let S₁ : Subgroup (SplitMetacyclicGroup q (p ^ n) u hu) := Subgroup.zpowers (s ^ p)
  have hBK : B ⊓ K = ⊥ := by
    have hdvd : Nat.card (B ⊓ K : Subgroup _) ∣ q :=
      Nat.dvd_trans (Subgroup.card_dvd_of_le inf_le_left) hB_card.dvd
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq_eq
    · exact (Subgroup.eq_bot_iff_card _).mpr h1
    · exfalso
      have hBK_eq : B ⊓ K = B :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hq_eq, hB_card])
      have hle : B ≤ K := hBK_eq ▸ inf_le_right
      exact hK (Subgroup.Normal.of_commutator_le (G := SplitMetacyclicGroup q (p ^ n) u hu)
        (hcomm_eq ▸ hle))
  have hK_dvd_pn : Nat.card K ∣ p ^ n := by
    have hinj : Function.Injective ((SemidirectProduct.rightHom
        (φ := SplitMetacyclicGroup.action q (p ^ n) u hu)).domRestrict K) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro ⟨x, hx⟩ hker
      rw [Subgroup.mem_bot, Subtype.ext_iff]
      have hxinf : x ∈ B ⊓ K := ⟨hker, hx⟩
      rwa [hBK, Subgroup.mem_bot] at hxinf
    have hcard : Nat.card K = Nat.card (K.map (SemidirectProduct.rightHom
        (φ := SplitMetacyclicGroup.action q (p ^ n) u hu))) :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : K ↦ (⟨x.val.right, ⟨x.val, x.property, rfl⟩⟩ :
          K.map (SemidirectProduct.rightHom
            (φ := SplitMetacyclicGroup.action q (p ^ n) u hu))))
        ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
          fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
    rw [hcard]
    have hsub := Subgroup.card_subgroup_dvd_card
      (K.map (SemidirectProduct.rightHom (φ := SplitMetacyclicGroup.action q (p ^ n) u hu)))
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hsub
  obtain ⟨m, hm_le, hKm⟩ := (Nat.dvd_prime_pow hp).mp hK_dvd_pn
  by_cases hmn : m = n
  · left
    rw [hmn] at hKm
    let PK : Sylow p (SplitMetacyclicGroup q (p ^ n) u hu) :=
      Sylow.ofCard K (by rw [hKm, hfact_p])
    exact hPS ▸ sylow_mem_orbit PS PK
  · by_cases hm1 : m = n - 1
    · right
      have hK_p : IsPGroup p K := IsPGroup.iff_card.mpr ⟨m, hKm⟩
      obtain ⟨PK, hK_le_PK⟩ := hK_p.exists_le_sylow
      obtain ⟨g, hg⟩ := sylow_mem_orbit PK PS
      rw [hPS] at hg
      change g • (PK : Subgroup _) = S at hg
      have hgK_le : g • K ≤ S := by
        rw [← hg]; exact Set.smul_set_mono hK_le_PK
      have hgK_card : Nat.card (g • K : Subgroup _) = p ^ (n - 1) := by
        rw [natCard_eq_of_mem_orbit ⟨g, rfl⟩, hKm, hm1]
      have hS₁_le : S₁ ≤ S := Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers s) p)
      have hcyc_S : IsCyclic S := inferInstance
      have hgK_eq_S₁ : g • K = S₁ := by
        have hsub : (g • K).subgroupOf S = S₁.subgroupOf S := by
          rw [IsCyclic.subgroup_eq_iff_card_eq,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hgK_le).toEquiv,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS₁_le).toEquiv,
            hgK_card, hS₁_card]
        have hmap := congrArg (Subgroup.map S.subtype) hsub
        rwa [Subgroup.map_subgroupOf_eq_of_le hgK_le,
          Subgroup.map_subgroupOf_eq_of_le hS₁_le] at hmap
      refine ⟨g⁻¹, ?_⟩
      change g⁻¹ • S₁ = K
      rw [← hgK_eq_S₁, inv_smul_smul]
    · exfalso
      apply hK
      have hm_le2 : m + 2 ≤ n := by omega
      have hK_le_center : K ≤ Subgroup.center (SplitMetacyclicGroup q (p ^ n) u hu) :=
        splitMetacyclic_le_center_of_card_dvd K (p ^ m) hKm
          (fun k hk ↦ by
            have hkr_pow : k.right ^ (p ^ m) = 1 := by
              have h1 : (⟨k, hk⟩ : K) ^ Nat.card K = 1 := by
                obtain ⟨c, hc⟩ := orderOf_dvd_natCard (⟨k, hk⟩ : K)
                rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
              rw [hKm] at h1
              have h2 := congrArg (SemidirectProduct.rightHom
                (φ := SplitMetacyclicGroup.action q (p ^ n) u hu))
                (congrArg Subtype.val h1)
              rw [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one] at h2
              exact h2
            have hkr_add : p ^ m • Multiplicative.toAdd k.right = 0 := by
              have := congrArg Multiplicative.toAdd hkr_pow
              simpa using this
            have hp2_dvd_r : p ^ 2 ∣ (Multiplicative.toAdd k.right).val := by
              have hdvd : p ^ n ∣ p ^ m * (Multiplicative.toAdd k.right).val := by
                rw [← ZMod.natCast_eq_zero_iff]
                simpa [nsmul_eq_mul] using hkr_add
              have hpn_split : p ^ n = p ^ m * p ^ (n - m) := by
                rw [← pow_add]; congr 1; omega
              have h1 : p ^ (n - m) ∣ (Multiplicative.toAdd k.right).val :=
                (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos m)).mp (hpn_split ▸ hdvd)
              exact dvd_trans (Nat.pow_dvd_pow p (by omega)) h1
            rw [ZMod.cast_eq_val, zpow_natCast]
            obtain ⟨t, ht⟩ := hp2_dvd_r
            rw [ht, pow_mul, ← hu_ord, pow_orderOf_eq_one, one_pow])
          ((hq.coprime_iff_not_dvd.mpr fun h ↦
            hpq_ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)).pow_right m)
      exact Subgroup.normal_of_le_center hK_le_center

/-- For primes $p, q$, integer $n \ge 2$, and a unit $u \in (\mathbb{Z}/q\mathbb{Z})^\times$ of
order $p^2$ (with $u^{p^n} = 1$), the split metacyclic group
$\mathbb{Z}_q \rtimes \mathbb{Z}_{p^n}$ satisfies $\gamma(G) = 2$: its two conjugacy classes of
non-normal subgroups are the Sylow $p$-subgroups (order $p^n$) and their unique maximal subgroups
(order $p^{n-1}$). -/
theorem nonNormalConjClassCount_splitMetacyclic_prime_pow_sq {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hn : 2 ≤ n)
    {u : (ZMod q)ˣ} (hu_ord : orderOf u = p ^ 2) (hu : u ^ (p ^ n) = 1) :
    nonNormalConjClassCount (SplitMetacyclicGroup q (p ^ n) u hu) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (p ^ n) := ⟨hpn_pos.ne'⟩
  have : Finite (SplitMetacyclicGroup q (p ^ n) u hu) :=
    Nat.finite_of_card_ne_zero (by
      rw [SplitMetacyclicGroup.nat_card]; exact mul_ne_zero hq.ne_zero hpn_pos.ne')
  have hu_ne : u ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hu_ord
    have : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
    omega
  have hu_pow_p_ne : u ^ p ≠ 1 := fun h1 ↦ by
    have hdvd : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one h1
    rw [hu_ord] at hdvd
    have hle := Nat.le_of_dvd hp.pos hdvd
    have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
    omega
  have hu_sub_ne : (u : ZMod q) - 1 ≠ 0 := fun h0 ↦ hu_ne (Units.ext (sub_eq_zero.mp h0))
  have hup_sub_ne : ((u ^ p : (ZMod q)ˣ) : ZMod q) - 1 ≠ 0 :=
    fun h0 ↦ hu_pow_p_ne (Units.ext (sub_eq_zero.mp h0))
  have hpq_ne : q ≠ p := by
    intro heq
    subst heq
    have h1 : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
    rw [hu_ord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at h1
    have h2 : q ∣ q - 1 := dvd_trans (dvd_pow_self q (by decide)) h1
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.one_lt)
      (Nat.sub_lt hq.pos Nat.one_pos)) h2
  have hcomm_eq :
      commutator (SplitMetacyclicGroup q (p ^ n) u hu) =
        SplitMetacyclicGroup.baseSubgroup q (p ^ n) u hu := by
    rw [SplitMetacyclicGroup.commutator_eq_zpowers]
    refine le_antisymm
      (Subgroup.zpowers_le.mpr (by rw [SplitMetacyclicGroup.mem_baseSubgroup_iff]; rfl)) ?_
    intro g hg
    rw [SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
    refine ⟨((u : ZMod q) - 1)⁻¹ * Multiplicative.toAdd g.left, ?_⟩
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (by simpa [SplitMetacyclicGroup.mem_baseSubgroup_iff] using hg)
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd]
    rw [← mul_assoc, mul_inv_cancel₀ hu_sub_ne, one_mul]
  let s := SplitMetacyclicGroup.s q (p ^ n) u hu
  let a := SplitMetacyclicGroup.a q (p ^ n) u hu
  let B := SplitMetacyclicGroup.baseSubgroup q (p ^ n) u hu
  let S : Subgroup (SplitMetacyclicGroup q (p ^ n) u hu) := Subgroup.zpowers s
  let S₁ : Subgroup (SplitMetacyclicGroup q (p ^ n) u hu) := Subgroup.zpowers (s ^ p)
  have hs_ord : orderOf s = p ^ n := by
    change orderOf (SplitMetacyclicGroup.s q (p ^ n) u hu) = p ^ n
    rw [SplitMetacyclicGroup.s_def, orderOf_injective SemidirectProduct.inr
      SemidirectProduct.inr_injective]
    change addOrderOf (1 : ZMod (p ^ n)) = p ^ n
    exact ZMod.addOrderOf_one (p ^ n)
  have hS_card : Nat.card S = p ^ n := by rw [Nat.card_zpowers, hs_ord]
  have hS₁_card : Nat.card S₁ = p ^ (n - 1) := by
    rw [Nat.card_zpowers, orderOf_pow' s hp.ne_zero, hs_ord,
      Nat.gcd_eq_right (dvd_pow_self p (by omega))]
    calc p ^ n / p = p ^ (n - 1 + 1) / p := by congr 2; omega
      _ = (p ^ (n - 1) * p) / p := by rw [pow_succ]
      _ = p ^ (n - 1) := Nat.mul_div_cancel _ hp.pos
  have hB_card : Nat.card B = q := by
    rw [Nat.card_congr (SplitMetacyclicGroup.baseSubgroupMulEquiv q (p ^ n) u hu).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hS_not_norm : ¬ S.Normal := by
    intro hN
    have hconj : a * s⁻¹ * a⁻¹ ∈ S := hN.conj_mem _ (inv_mem (Subgroup.mem_zpowers _)) _
    have hcomm_mem : ⁅s, a⁆ ∈ S := by
      have hmul : s * (a * s⁻¹ * a⁻¹) = ⁅s, a⁆ := by rw [commutatorElement_def]; group
      exact hmul ▸ S.mul_mem (Subgroup.mem_zpowers _) hconj
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hcomm_mem
    have hsz : s ^ z = SemidirectProduct.inr ((Multiplicative.ofAdd (1 : ZMod (p ^ n))) ^ z) := by
      dsimp only [s]; rw [SplitMetacyclicGroup.s_def, map_zpow]
    have hcom := SplitMetacyclicGroup.commutatorElement_s_inl q (p ^ n) u hu 1
    rw [mul_one] at hcom
    have hl := congrArg (fun g : SplitMetacyclicGroup q (p ^ n) u hu ↦
        Multiplicative.toAdd g.left) (hcom.symm.trans (hz.symm.trans hsz))
    simp only [SemidirectProduct.left_inl, SemidirectProduct.left_inr, toAdd_ofAdd,
      toAdd_one] at hl
    exact hu_sub_ne hl
  have hS₁_not_norm : ¬ S₁.Normal := by
    intro hN
    have hconj : a * (s ^ p)⁻¹ * a⁻¹ ∈ S₁ := hN.conj_mem _ (inv_mem (Subgroup.mem_zpowers _)) _
    have hcomm_mem : ⁅s ^ p, a⁆ ∈ S₁ := by
      have hmul : s ^ p * (a * (s ^ p)⁻¹ * a⁻¹) = ⁅s ^ p, a⁆ := by
        rw [commutatorElement_def]; group
      exact hmul ▸ S₁.mul_mem (Subgroup.mem_zpowers _) hconj
    have hcomm_left : Multiplicative.toAdd (⁅s ^ p, a⁆).left =
        ((u ^ p : (ZMod q)ˣ) : ZMod q) - 1 := by
      have hsp_eq : s ^ p = SemidirectProduct.inr (Multiplicative.ofAdd (p : ZMod (p ^ n))) := by
        dsimp only [s]
        rw [SplitMetacyclicGroup.s_def, ← map_pow]
        congr 1; apply Multiplicative.toAdd.injective; simp
      have hconj_sp : s ^ p * a * (s ^ p)⁻¹ =
          SemidirectProduct.inl (Multiplicative.ofAdd (((u ^ p : (ZMod q)ˣ) : ZMod q))) := by
        dsimp only [a]
        rw [hsp_eq, SplitMetacyclicGroup.a_def, ← SemidirectProduct.inr.map_inv,
          ← SemidirectProduct.inl_aut]
        have hact := SplitMetacyclicGroup.action_ofAdd_intCast hu (p : ℤ) (1 : ZMod q)
        simp only [Int.cast_natCast, zpow_natCast, mul_one] at hact
        rw [hact]
      have hcomm_val : ⁅s ^ p, a⁆ = (s ^ p * a * (s ^ p)⁻¹) * a⁻¹ := by
        rw [commutatorElement_def]
      rw [hcomm_val, hconj_sp]
      change Multiplicative.toAdd (SemidirectProduct.inl
        (Multiplicative.ofAdd (((u ^ p : (ZMod q)ˣ) : ZMod q))) *
        (SplitMetacyclicGroup.a q (p ^ n) u hu)⁻¹).left = _
      rw [SplitMetacyclicGroup.a_def, ← SemidirectProduct.inl.map_inv, ← map_mul,
        SemidirectProduct.left_inl, toAdd_mul, toAdd_ofAdd, toAdd_inv, toAdd_ofAdd,
        sub_eq_add_neg]
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hcomm_mem
    have hsz : (s ^ p) ^ z =
        SemidirectProduct.inr (((Multiplicative.ofAdd (1 : ZMod (p ^ n))) ^ p) ^ z) := by
      dsimp only [s]; rw [SplitMetacyclicGroup.s_def, ← map_pow, map_zpow]
    have hl := congrArg (fun g : SplitMetacyclicGroup q (p ^ n) u hu ↦
        Multiplicative.toAdd g.left) (hz.symm.trans hsz)
    rw [hcomm_left, SemidirectProduct.left_inr, toAdd_one] at hl
    exact hup_sub_ne hl
  have hS₁_not_orb : S₁ ∉ MulAction.orbit (ConjAct (SplitMetacyclicGroup q (p ^ n) u hu)) S := by
    intro hmem
    have hEq := natCard_eq_of_mem_orbit hmem
    rw [hS₁_card, hS_card] at hEq
    have := Nat.pow_right_injective hp.two_le hEq
    omega
  have hfact_p : (Nat.card (SplitMetacyclicGroup q (p ^ n) u hu)).factorization p = n := by
    rw [SplitMetacyclicGroup.nat_card, Nat.factorization_mul hq.ne_zero hpn_pos.ne',
      add_apply, hq.factorization, Finsupp.single_eq_of_ne hpq_ne.symm,
      Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, zero_add]
  let PS : Sylow p (SplitMetacyclicGroup q (p ^ n) u hu) :=
    Sylow.ofCard S (by rw [hS_card, hfact_p])
  rw [nonNormalConjClassCount_eq_two_iff_exists_orbits]
  exact ⟨S, S₁, hS_not_norm, hS₁_not_norm, hS₁_not_orb, fun _ hK ↦
    typeTwo_classify_nonNormal hp hq hn hu_ord hu hpq_ne hcomm_eq hS₁_card hB_card hfact_p
      PS rfl hK⟩

end TypeTwo

section TypeThree

/-- For primes $p, q, r$ with $p \neq q$, $q \neq r$, integer $n \ge 1$, and a unit
$u \in (\mathbb{Z}/r\mathbb{Z})^\times$ of order $p$ (with $u^{p^n} = 1$), the direct product
$(\mathbb{Z}_r \rtimes \mathbb{Z}_{p^n}) \times \mathbb{Z}_q$ satisfies $\gamma(G) = 2$. -/
theorem nonNormalConjClassCount_splitMetacyclic_prod_zmod {p q r n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r) (hn : 1 ≤ n)
    {u : (ZMod r)ˣ} (hu_ord : orderOf u = p) (hu : u ^ (p ^ n) = 1) :
    nonNormalConjClassCount
      (SplitMetacyclicGroup r (p ^ n) u hu × Multiplicative (ZMod q)) = 2 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (p ^ n) := ⟨hpn_pos.ne'⟩
  have : Finite (SplitMetacyclicGroup r (p ^ n) u hu) :=
    Nat.finite_of_card_ne_zero (by
      rw [SplitMetacyclicGroup.nat_card]; exact mul_ne_zero hr.ne_zero hpn_pos.ne')
  have hcop_card :
      Nat.Coprime (Nat.card (SplitMetacyclicGroup r (p ^ n) u hu))
        (Nat.card (Multiplicative (ZMod q))) := by
    rw [SplitMetacyclicGroup.nat_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (hq.coprime_iff_not_dvd.mpr fun h ↦
        hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)).symm
    · exact ((hq.coprime_iff_not_dvd.mpr fun h ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).symm).pow_left n
  have hcop : AreCoprimeMulTorsion (SplitMetacyclicGroup r (p ^ n) u hu)
      (Multiplicative (ZMod q)) :=
    areCoprimeMulTorsion_of_natCoprime_card hcop_card
  rw [nonNormalConjClassCount_prod_of_isDedekind_right hcop,
    SplitMetacyclicGroup.nonNormalConjClassCount_eq_one hr hp hn hu_ord hu,
    natCard_subgroup_zmod_prime hq, one_mul]

end TypeThree

section TypeFour

/-- If `q` is prime and `u : (ZMod (q ^ 2))ˣ` reduces to `1` modulo `q`, then `u ^ q = 1`. -/
private lemma zmod_prime_sq_pow_eq_one_of_dvd {q : ℕ} (hq : q.Prime) {u : (ZMod (q ^ 2))ˣ}
    (hdvd : q ∣ ((u : ZMod (q ^ 2)) - 1).val) : u ^ q = 1 := by
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  obtain ⟨c, hc⟩ := hdvd
  have hu_eq : (u : ZMod (q ^ 2)) = 1 + (c : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) := by
    have h1 : (((u : ZMod (q ^ 2)) - 1).val : ZMod (q ^ 2)) = (u : ZMod (q ^ 2)) - 1 :=
      ZMod.natCast_zmod_val _
    rw [hc, Nat.cast_mul] at h1
    calc (u : ZMod (q ^ 2)) = 1 + ((u : ZMod (q ^ 2)) - 1) := by ring
      _ = 1 + (c : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) := by rw [← h1]; ring
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, hu_eq, add_comm, add_pow]
  have hsplit := Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos q)
    (f := fun j ↦
      ((c : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) ^ j * (1 : ZMod (q ^ 2)) ^ (q - j) *
        (q.choose j : ZMod (q ^ 2)))
  rw [Finset.range_eq_Ico, hsplit]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  suffices hzero : ∑ j ∈ Finset.Ico 1 (q + 1),
      ((c : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) ^ j * (q.choose j : ZMod (q ^ 2)) = 0 by
    have hsum_eq : ∑ j ∈ Finset.Ico (0 + 1) q.succ,
        ((c : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) ^ j * (q.choose j : ZMod (q ^ 2)) =
        ∑ j ∈ Finset.Ico 1 (q + 1),
          ((c : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) ^ j * (q.choose j : ZMod (q ^ 2)) := rfl
    rw [hsum_eq, hzero, add_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · simp only [pow_one, Nat.choose_one_right]
    have hq2 : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    rw [mul_assoc, hq2, mul_zero]
  · rw [mul_pow]
    have hqj : (q : ZMod (q ^ 2)) ^ j = 0 := by
      have hd : q ^ 2 ∣ q ^ j := Nat.pow_dvd_pow q (by omega)
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact hd
    rw [hqj, mul_zero, zero_mul]

/-- `SplitMetacyclicGroup m d u hu` is finite whenever `m ≠ 0` and `d ≠ 0`. -/
private lemma splitMetacyclic_finite {m d : ℕ} (hm : m ≠ 0) (hd : d ≠ 0)
    {u : (ZMod m)ˣ} {hu : u ^ d = 1} : Finite (SplitMetacyclicGroup m d u hu) := by
  have : NeZero m := ⟨hm⟩
  have : NeZero d := ⟨hd⟩
  exact Nat.finite_of_card_ne_zero (by
    rw [SplitMetacyclicGroup.nat_card]; exact mul_ne_zero hm hd)

/-- Helper for Type (4): handles the case $B \sqcap K = \bot$ inside
`nonNormalConjClassCount_splitMetacyclic_prime_sq`. -/
private lemma typeFour_case_bot {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {u : (ZMod (q ^ 2))ˣ} (hu_ord : orderOf u = p) (hu : u ^ (p ^ n) = 1)
    {K : Subgroup (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)} (hK : ¬ K.Normal)
    (hBK_bot : SplitMetacyclicGroup.baseSubgroup (q ^ 2) (p ^ n) u hu ⊓ K = ⊥)
    (PS : Sylow p (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu))
    (hS_eq : (PS : Subgroup (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)) =
      Subgroup.zpowers (SplitMetacyclicGroup.s (q ^ 2) (p ^ n) u hu))
    (hfact_p : (Nat.card (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)).factorization p = n) :
    K ∈ MulAction.orbit (ConjAct (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu))
      (Subgroup.zpowers (SplitMetacyclicGroup.s (q ^ 2) (p ^ n) u hu)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (q ^ 2) := ⟨(pow_pos hq.pos 2).ne'⟩
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : Finite (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) :=
    splitMetacyclic_finite (NeZero.ne _) (NeZero.ne _)
  let B := SplitMetacyclicGroup.baseSubgroup (q ^ 2) (p ^ n) u hu
  have hK_dvd_pn : Nat.card K ∣ p ^ n := by
    have hinj : Function.Injective ((SemidirectProduct.rightHom
        (φ := SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu)).domRestrict K) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro ⟨x, hx⟩ hker
      rw [Subgroup.mem_bot, Subtype.ext_iff]
      have hxinf : x ∈ B ⊓ K := ⟨hker, hx⟩
      rwa [hBK_bot, Subgroup.mem_bot] at hxinf
    have hcard : Nat.card K = Nat.card (K.map (SemidirectProduct.rightHom
        (φ := SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu))) :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : K ↦ (⟨x.val.right, ⟨x.val, x.property, rfl⟩⟩ :
          K.map (SemidirectProduct.rightHom
            (φ := SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu))))
        ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
          fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
    rw [hcard]
    have hsub := Subgroup.card_subgroup_dvd_card
      (K.map (SemidirectProduct.rightHom
        (φ := SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu)))
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hsub
  obtain ⟨m, hm_le, hKm⟩ := (Nat.dvd_prime_pow hp).mp hK_dvd_pn
  rcases eq_or_lt_of_le hm_le with hmn | hm_lt
  · rw [hmn] at hKm
    let PK : Sylow p (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) :=
      Sylow.ofCard K (by rw [hKm, hfact_p])
    exact hS_eq ▸ sylow_mem_orbit PS PK
  · exfalso
    apply hK
    exact Subgroup.normal_of_le_center <|
      splitMetacyclic_le_center_of_card_dvd K (p ^ m) hKm (fun k hk ↦ by
        have hk_pow : k ^ (p ^ m) = 1 := by
          have h1 : (⟨k, hk⟩ : K) ^ Nat.card K = 1 := by
            obtain ⟨c, hc⟩ := orderOf_dvd_natCard (⟨k, hk⟩ : K)
            rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
          rw [hKm] at h1
          exact congrArg Subtype.val h1
        have hkr_pow : k.right ^ (p ^ m) = 1 := by
          have h1 := congrArg (SemidirectProduct.rightHom
            (φ := SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu)) hk_pow
          rwa [map_pow, map_one] at h1
        have hp_dvd_r : p ∣ (Multiplicative.toAdd k.right).val := by
          simpa using zmod_prime_pow_dvd_val_of_pow_eq_one hp (k := 1) (by omega) hkr_pow
        rw [ZMod.cast_eq_val, zpow_natCast]
        obtain ⟨t, ht⟩ := hp_dvd_r
        rw [ht, pow_mul, ← hu_ord, pow_orderOf_eq_one, one_pow])
      (((hq.coprime_iff_not_dvd.mpr fun h ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).pow_left 2).pow_right m)

/-- Helper for Type (4): handles the case $B \sqcap K = B_1$ inside
`nonNormalConjClassCount_splitMetacyclic_prime_sq`. -/
private lemma typeFour_case_B₁ {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {u : (ZMod (q ^ 2))ˣ} (hu_ord : orderOf u = p) (hu : u ^ (p ^ n) = 1)
    {K : Subgroup (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)} (hK : ¬ K.Normal)
    (B₁ : Subgroup (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu))
    (hB₁_le_B : B₁ ≤ SplitMetacyclicGroup.baseSubgroup (q ^ 2) (p ^ n) u hu)
    (hB₁_card : Nat.card B₁ = q)
    (hB₁_mem_iff : ∀ g : SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu,
      g ∈ B₁ ↔ g.right = 1 ∧ q ∣ (Multiplicative.toAdd g.left).val)
    (hB₁_norm : B₁.Normal)
    (hBK_B₁ : SplitMetacyclicGroup.baseSubgroup (q ^ 2) (p ^ n) u hu ⊓ K = B₁)
    (PS : Sylow p (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu))
    (hS_eq : (PS : Subgroup (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)) =
      Subgroup.zpowers (SplitMetacyclicGroup.s (q ^ 2) (p ^ n) u hu))
    (hfact_p : (Nat.card (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)).factorization p = n) :
    K ∈ MulAction.orbit (ConjAct (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu))
      (B₁ ⊔ Subgroup.zpowers (SplitMetacyclicGroup.s (q ^ 2) (p ^ n) u hu)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq2_pos : 0 < q ^ 2 := pow_pos hq.pos 2
  have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (q ^ 2) := ⟨hq2_pos.ne'⟩
  have : NeZero (p ^ n) := ⟨hpn_pos.ne'⟩
  have : Finite (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) :=
    Nat.finite_of_card_ne_zero (by
      rw [SplitMetacyclicGroup.nat_card]; exact mul_ne_zero hq2_pos.ne' hpn_pos.ne')
  let B := SplitMetacyclicGroup.baseSubgroup (q ^ 2) (p ^ n) u hu
  let S := Subgroup.zpowers (SplitMetacyclicGroup.s (q ^ 2) (p ^ n) u hu)
  have hcop_qp : Nat.Coprime q (p ^ n) :=
    (hq.coprime_iff_not_dvd.mpr fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).pow_right n
  have hB₁_le_K : B₁ ≤ K := hBK_B₁ ▸ inf_le_right
  let φ := (SemidirectProduct.rightHom
    (φ := SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu)).domRestrict K
  have hker : φ.ker = B₁.subgroupOf K := by
    ext ⟨x, hx⟩
    simp only [φ, MonoidHom.mem_ker, MonoidHom.domRestrict_apply, Subgroup.mem_subgroupOf]
    change x ∈ B ↔ x ∈ B₁
    constructor
    · intro hxB; exact hBK_B₁ ▸ ⟨hxB, hx⟩
    · intro hxB₁; exact hB₁_le_B hxB₁
  have hcard_K : Nat.card K = q * Nat.card φ.range := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hq_eq : Nat.card (K ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    have hker_card : Nat.card φ.ker = q := by
      rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB₁_le_K).toEquiv, hB₁_card]
    rw [h1, hq_eq, hker_card, mul_comm]
  have hrange_dvd : Nat.card φ.range ∣ p ^ n := by
    have hsub := Subgroup.card_subgroup_dvd_card φ.range
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hsub
  obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp hrange_dvd
  rcases eq_or_lt_of_le hm_le with hmn | hm_lt
  · rw [hmn] at hm_eq
    have hK_card : Nat.card K = q * p ^ n := by rw [hcard_K, hm_eq]
    have hK_fact : (Nat.card K).factorization p = n := by
      rw [hK_card, Nat.factorization_mul hq.ne_zero hpn_pos.ne', add_apply,
        hq.factorization, Finsupp.single_eq_of_ne hpq, Nat.Prime.factorization_pow hp,
        Finsupp.single_eq_same, zero_add]
    obtain PK_sub : Sylow p K := Classical.arbitrary ..
    let PK : Subgroup (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) :=
      (PK_sub : Subgroup K).map K.subtype
    have hPK_card : Nat.card PK = p ^ n := by
      rw [Subgroup.card_map_of_injective K.subtype_injective, PK_sub.card_eq_multiplicity,
        hK_fact]
    have hPK_le_K : PK ≤ K := Subgroup.map_subtype_le _
    have hB₁_inf_PK : B₁ ⊓ PK = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr <| Nat.eq_one_of_dvd_coprimes hcop_qp
        (Nat.dvd_trans (Subgroup.card_dvd_of_le inf_le_left) hB₁_card.dvd)
        (Nat.dvd_trans (Subgroup.card_dvd_of_le inf_le_right) hPK_card.dvd)
    have hB₁PK_card : Nat.card (B₁ ⊔ PK : Subgroup _) = q * p ^ n := by
      have h1 := card_sup_mul_card_inf_of_normal B₁ PK
      rwa [hB₁_inf_PK, Subgroup.card_bot, mul_one, hB₁_card, hPK_card] at h1
    have hK_eq_sup : K = B₁ ⊔ PK :=
      (Subgroup.eq_of_le_of_card_ge (sup_le hB₁_le_K hPK_le_K)
        (by rw [hB₁PK_card, hK_card])).symm
    let PK_syl : Sylow p (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) :=
      Sylow.ofCard PK (by rw [hPK_card, hfact_p])
    obtain ⟨g, hg⟩ := sylow_mem_orbit PS PK_syl
    rw [hS_eq] at hg
    refine ⟨g, ?_⟩
    change g • (B₁ ⊔ S) = K
    rw [hK_eq_sup, Subgroup.smul_sup]
    have hgB₁ : g • B₁ = B₁ := by
      ext x
      rw [← ConjAct.toConjAct_ofConjAct g, mem_toConjAct_smul_iff]
      exact ⟨fun hx ↦ by simpa [mul_assoc] using hB₁_norm.conj_mem _ hx (ConjAct.ofConjAct g),
        fun hx ↦ hB₁_norm.conj_mem' _ hx (ConjAct.ofConjAct g)⟩
    change g • S = PK at hg
    rw [hgB₁, hg]
  · exfalso
    apply hK
    refine ⟨fun k hk g ↦ ?_⟩
    have hkr_pow : k.right ^ (p ^ m) = 1 := by
      have h1 : (⟨k.right, ⟨⟨k, hk⟩, rfl⟩⟩ : φ.range) ^ Nat.card φ.range = 1 := by
        obtain ⟨c, hc⟩ := orderOf_dvd_natCard (⟨k.right, ⟨⟨k, hk⟩, rfl⟩⟩ : φ.range)
        rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
      rw [hm_eq] at h1
      exact congrArg Subtype.val h1
    have hp_dvd_r : p ∣ (Multiplicative.toAdd k.right).val := by
      simpa using zmod_prime_pow_dvd_val_of_pow_eq_one hp (k := 1) (by omega) hkr_pow
    have hu_kr : u ^ (ZMod.cast (Multiplicative.toAdd k.right) : ℤ) = 1 := by
      rw [ZMod.cast_eq_val, zpow_natCast]
      obtain ⟨t, ht⟩ := hp_dvd_r
      rw [ht, pow_mul, ← hu_ord, pow_orderOf_eq_one, one_pow]
    have hkpm_B₁ : k ^ (p ^ m) ∈ B₁ := by
      have hmem_B : k ^ (p ^ m) ∈ B := by
        rw [SplitMetacyclicGroup.mem_baseSubgroup_iff]
        exact (map_pow (SemidirectProduct.rightHom
          (φ := SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu)) k (p ^ m)).trans hkr_pow
      exact hBK_B₁ ▸ ⟨hmem_B, pow_mem hk (p ^ m)⟩
    have hq_dvd_kl : q ∣ (Multiplicative.toAdd k.left).val := by
      have h1 := ((hB₁_mem_iff _).mp hkpm_B₁).2
      rw [splitMetacyclic_pow_left k hu_kr (p ^ m)] at h1
      have h0 : ((p ^ m * (Multiplicative.toAdd k.left).val : ℕ) : ZMod q) = 0 := by
        let π := ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)
        have h2 : π (Multiplicative.toAdd (k.left ^ (p ^ m))) = 0 := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd (k.left ^ (p ^ m)))]
          rw [map_natCast, ZMod.natCast_eq_zero_iff]
          exact h1
        have h3 : π (Multiplicative.toAdd (k.left ^ (p ^ m))) =
            ((p ^ m * (Multiplicative.toAdd k.left).val : ℕ) : ZMod q) := by
          rw [toAdd_pow, nsmul_eq_mul, map_mul, map_natCast, Nat.cast_mul]
          congr 1
          conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd k.left)]
          rw [map_natCast]
        exact h3.symm.trans h2
      have hqdvd := (ZMod.natCast_eq_zero_iff _ q).mp h0
      have hcop_qpm : Nat.Coprime q (p ^ m) :=
        (hq.coprime_iff_not_dvd.mpr fun h ↦
          hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).pow_right m
      exact hcop_qpm.dvd_of_dvd_mul_left hqdvd
    have hkl_B₁ : SemidirectProduct.inl k.left ∈ B₁ :=
      (hB₁_mem_iff _).mpr ⟨rfl, hq_dvd_kl⟩
    have hconj_eq : g * k * g⁻¹ =
        (g * SemidirectProduct.inl k.left * g⁻¹) * (SemidirectProduct.inl k.left)⁻¹ * k := by
      have hact_kr : SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu k.right = 1 := by
        ext x
        apply Multiplicative.toAdd.injective
        simp [SplitMetacyclicGroup.action_apply_toAdd, hu_kr]
      have hcancel :
          SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu g.right
            (SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu g.right⁻¹ g.left⁻¹) =
          g.left⁻¹ := by
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      have hleft_g : (g * k * g⁻¹).left =
          SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu g.right k.left := by
        have hinv_l : (g⁻¹).left =
            SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu g.right⁻¹ g.left⁻¹ := rfl
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hinv_l,
          map_mul, MulAut.mul_apply, hact_kr, MulAut.one_apply, hcancel]
        rw [mul_comm g.left, mul_assoc, mul_inv_cancel, mul_one]
      have hleft_inl : (g * SemidirectProduct.inl k.left * g⁻¹).left =
          SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu g.right k.left := by
        have hinv_l : (g⁻¹).left =
            SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu g.right⁻¹ g.left⁻¹ := rfl
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
          SemidirectProduct.left_inl, SemidirectProduct.right_inl, hinv_l, mul_one,
          hcancel]
        rw [mul_comm g.left, mul_assoc, mul_inv_cancel, mul_one]
      refine SemidirectProduct.ext ?_ ?_
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
          SemidirectProduct.right_inl, mul_one, hleft_g, hleft_inl]
        simp [mul_assoc, inv_mul_cancel]
      · simp [SemidirectProduct.mul_right, mul_comm]
    rw [hconj_eq]
    exact K.mul_mem
      (hB₁_le_K (B₁.mul_mem (hB₁_norm.conj_mem _ hkl_B₁ g) (inv_mem hkl_B₁))) hk

/-- Membership characterization and normality of the unique order-$q$ subgroup $B_1$ inside
`SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu`. -/
private lemma typeFour_baseSub_props {p q n : ℕ} (hq : q.Prime)
    {u : (ZMod (q ^ 2))ˣ} (hu : u ^ (p ^ n) = 1) :
    let B₁ : Subgroup (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) :=
      Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd (q : ZMod (q ^ 2))))
    B₁ ≤ SplitMetacyclicGroup.baseSubgroup (q ^ 2) (p ^ n) u hu ∧
      Nat.card B₁ = q ∧
      (∀ g : SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu,
        g ∈ B₁ ↔ g.right = 1 ∧ q ∣ (Multiplicative.toAdd g.left).val) ∧
      B₁.Normal := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2_pos : 0 < q ^ 2 := pow_pos hq.pos 2
  have : NeZero (q ^ 2) := ⟨hq2_pos.ne'⟩
  let b₁ : SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu :=
    SemidirectProduct.inl (Multiplicative.ofAdd (q : ZMod (q ^ 2)))
  let B₁ : Subgroup (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) := Subgroup.zpowers b₁
  have hB₁_le_B : B₁ ≤ SplitMetacyclicGroup.baseSubgroup (q ^ 2) (p ^ n) u hu :=
    Subgroup.zpowers_le.mpr rfl
  have hB₁_card : Nat.card B₁ = q := by
    rw [Nat.card_zpowers, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    change addOrderOf (q : ZMod (q ^ 2)) = q
    rw [ZMod.addOrderOf_coe q hq2_pos.ne', Nat.gcd_eq_right (dvd_pow_self q (by decide)),
      sq, Nat.mul_div_cancel _ hq.pos]
  have hB₁_mem_iff : ∀ g : SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu,
      g ∈ B₁ ↔ g.right = 1 ∧ q ∣ (Multiplicative.toAdd g.left).val := by
    intro g
    constructor
    · intro hg
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      have hpow : b₁ ^ j = SemidirectProduct.inl
          (Multiplicative.ofAdd ((j : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)))) := by
        dsimp only [b₁]
        rw [← map_zpow]
        congr 1; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul]
      rw [hpow]
      refine ⟨rfl, ?_⟩
      simp only [SemidirectProduct.left_inl, toAdd_ofAdd]
      have h0 : (((j : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))).val : ZMod q) = 0 := by
        let π := ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)
        have h1 : π ((j : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) = 0 := by
          rw [map_mul, map_natCast, ZMod.natCast_self, mul_zero]
        have h2 : π ((j : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) =
            (((j : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))).val : ZMod q) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val ((j : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)))]
          rw [map_natCast]
        exact h2.symm.trans h1
      exact (ZMod.natCast_eq_zero_iff _ q).mp h0
    · rintro ⟨hr, c, hc⟩
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨(c : ℤ), ?_⟩
      dsimp only [b₁]
      rw [← map_zpow]
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) hr.symm
      simp only [SemidirectProduct.left_inl, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul,
        Int.cast_natCast]
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left), hc, Nat.cast_mul, mul_comm]
  have hB₁_norm : B₁.Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    rw [hB₁_mem_iff] at hx ⊢
    rcases hx with ⟨hxr, c, hc⟩
    refine ⟨by simp [SemidirectProduct.mul_right, hxr], ?_⟩
    have hconj_l : Multiplicative.toAdd (g * x * g⁻¹).left =
        ((u ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) *
          Multiplicative.toAdd x.left := by
      have hx_inl : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl hxr
      rw [hx_inl]
      have h1 : g * SemidirectProduct.inl x.left * g⁻¹ = SemidirectProduct.inl
          (SplitMetacyclicGroup.action (q ^ 2) (p ^ n) u hu g.right x.left) := by
        apply SemidirectProduct.ext
        · simp [SemidirectProduct.mul_left, mul_assoc, mul_comm (g.left)]
        · simp [SemidirectProduct.mul_right]
      rw [h1, SemidirectProduct.left_inl, SplitMetacyclicGroup.action_apply_toAdd,
        SemidirectProduct.left_inl]
    rw [hconj_l]
    let π := ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)
    have h0 : ((((u ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) :
        (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) * Multiplicative.toAdd x.left).val : ZMod q) = 0 := by
      have h2 : π (((u ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) :
          (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) * Multiplicative.toAdd x.left) =
          ((((u ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) :
            (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) * Multiplicative.toAdd x.left).val : ZMod q) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val
          (((u ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) *
            Multiplicative.toAdd x.left)]
        rw [map_natCast]
      rw [← h2, map_mul, ← ZMod.natCast_zmod_val (Multiplicative.toAdd x.left), hc, Nat.cast_mul,
        map_mul, map_natCast, ZMod.natCast_self, zero_mul, mul_zero]
    exact (ZMod.natCast_eq_zero_iff _ q).mp h0
  exact ⟨hB₁_le_B, hB₁_card, hB₁_mem_iff, hB₁_norm⟩

/-- For distinct primes $p, q$, integer $n$, and a unit
$u \in (\mathbb{Z}/q^2\mathbb{Z})^\times$ of order $p$ (with $u^{p^n} = 1$, forcing $n \ge 1$), the
split metacyclic group $\mathbb{Z}_{q^2} \rtimes \mathbb{Z}_{p^n}$ satisfies $\gamma(G) = 2$: its
two conjugacy classes of non-normal subgroups are the Sylow $p$-subgroups (order $p^n$) and their
joins with the unique order-$q$ subgroup of the base (order $q p^n$). -/
theorem nonNormalConjClassCount_splitMetacyclic_prime_sq {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {u : (ZMod (q ^ 2))ˣ} (hu_ord : orderOf u = p) (hu : u ^ (p ^ n) = 1) :
    nonNormalConjClassCount (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hq2_pos : 0 < q ^ 2 := pow_pos hq.pos 2
  have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (q ^ 2) := ⟨hq2_pos.ne'⟩
  have : NeZero (p ^ n) := ⟨hpn_pos.ne'⟩
  have : Finite (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) :=
    Nat.finite_of_card_ne_zero (by
      rw [SplitMetacyclicGroup.nat_card]; exact mul_ne_zero hq2_pos.ne' hpn_pos.ne')
  have hndvd_sub : ¬ q ∣ ((u : ZMod (q ^ 2)) - 1).val := fun hdvd ↦ by
    have huq : u ^ q = 1 := zmod_prime_sq_pow_eq_one_of_dvd hq hdvd
    have hpdvd : p ∣ q := hu_ord ▸ orderOf_dvd_of_pow_eq_one huq
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpdvd)
  have hu_sub_unit : IsUnit ((u : ZMod (q ^ 2)) - 1) := by
    rw [← ZMod.natCast_zmod_val ((u : ZMod (q ^ 2)) - 1), ZMod.isUnit_iff_coprime]
    exact (hq.coprime_iff_not_dvd.mpr hndvd_sub).symm.pow_right 2
  obtain ⟨v, hv⟩ := hu_sub_unit
  let B := SplitMetacyclicGroup.baseSubgroup (q ^ 2) (p ^ n) u hu
  let s := SplitMetacyclicGroup.s (q ^ 2) (p ^ n) u hu
  let a := SplitMetacyclicGroup.a (q ^ 2) (p ^ n) u hu
  have hcomm_eq : commutator (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) = B := by
    rw [SplitMetacyclicGroup.commutator_eq_zpowers]
    refine le_antisymm
      (Subgroup.zpowers_le.mpr (by rw [SplitMetacyclicGroup.mem_baseSubgroup_iff]; rfl)) ?_
    intro g hg
    rw [SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
    refine ⟨((v⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) * Multiplicative.toAdd g.left, ?_⟩
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (by simpa [B, SplitMetacyclicGroup.mem_baseSubgroup_iff] using hg)
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd]
    rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]
  have hB_card : Nat.card B = q ^ 2 := by
    rw [Nat.card_congr (SplitMetacyclicGroup.baseSubgroupMulEquiv (q ^ 2) (p ^ n) u hu).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB_cyc : IsCyclic B :=
    isCyclic_of_surjective _ (SplitMetacyclicGroup.baseSubgroupMulEquiv _ _ _ _).symm.surjective
  let B₁ : Subgroup (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) :=
    Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd (q : ZMod (q ^ 2))))
  obtain ⟨hB₁_le_B, hB₁_card, hB₁_mem_iff, hB₁_norm⟩ := typeFour_baseSub_props hq hu
  let S : Subgroup (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) := Subgroup.zpowers s
  let T : Subgroup (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) := B₁ ⊔ S
  have hs_ord : orderOf s = p ^ n := by
    change orderOf (SplitMetacyclicGroup.s (q ^ 2) (p ^ n) u hu) = p ^ n
    rw [SplitMetacyclicGroup.s_def, orderOf_injective SemidirectProduct.inr
      SemidirectProduct.inr_injective]
    change addOrderOf (1 : ZMod (p ^ n)) = p ^ n
    exact ZMod.addOrderOf_one (p ^ n)
  have hS_card : Nat.card S = p ^ n := by rw [Nat.card_zpowers, hs_ord]
  have hcop_qp : Nat.Coprime q (p ^ n) :=
    (hq.coprime_iff_not_dvd.mpr fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).pow_right n
  have hB₁_inf_S : B₁ ⊓ S = ⊥ :=
    (Subgroup.eq_bot_iff_card _).mpr <| Nat.eq_one_of_dvd_coprimes hcop_qp
      (Nat.dvd_trans (Subgroup.card_dvd_of_le inf_le_left) hB₁_card.dvd)
      (Nat.dvd_trans (Subgroup.card_dvd_of_le inf_le_right) hS_card.dvd)
  have hT_card : Nat.card T = q * p ^ n := by
    have h1 := card_sup_mul_card_inf_of_normal B₁ S
    rwa [hB₁_inf_S, Subgroup.card_bot, mul_one, hB₁_card, hS_card] at h1
  have hS_not_norm : ¬ S.Normal := by
    intro hN
    have hconj : a * s⁻¹ * a⁻¹ ∈ S := hN.conj_mem _ (inv_mem (Subgroup.mem_zpowers _)) _
    have hcomm_mem : ⁅s, a⁆ ∈ S := by
      have hmul : s * (a * s⁻¹ * a⁻¹) = ⁅s, a⁆ := by rw [commutatorElement_def]; group
      exact hmul ▸ S.mul_mem (Subgroup.mem_zpowers _) hconj
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hcomm_mem
    have hsz : s ^ z = SemidirectProduct.inr ((Multiplicative.ofAdd (1 : ZMod (p ^ n))) ^ z) := by
      dsimp only [s]; rw [SplitMetacyclicGroup.s_def, map_zpow]
    have hcom := SplitMetacyclicGroup.commutatorElement_s_inl (q ^ 2) (p ^ n) u hu 1
    rw [mul_one] at hcom
    have hl := congrArg (fun g : SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu ↦
        Multiplicative.toAdd g.left) (hcom.symm.trans (hz.symm.trans hsz))
    simp only [SemidirectProduct.left_inl, SemidirectProduct.left_inr, toAdd_ofAdd,
      toAdd_one] at hl
    exact hndvd_sub (by rw [hl, ZMod.val_zero]; exact dvd_zero q)
  have hT_not_norm : ¬ T.Normal := by
    intro hN
    have hsT : s ∈ T := le_sup_right (α := Subgroup _) (Subgroup.mem_zpowers s)
    have hcomm_mem : ⁅s, a⁆ ∈ T := by
      have hmul : s * (a * s⁻¹ * a⁻¹) = ⁅s, a⁆ := by rw [commutatorElement_def]; group
      exact hmul ▸ T.mul_mem hsT (hN.conj_mem _ (inv_mem hsT) a)
    have hcomm_B : ⁅s, a⁆ ∈ B := by
      have hcom : ⁅s, a⁆ = SemidirectProduct.inl
          (Multiplicative.ofAdd (((u : ZMod (q ^ 2)) - 1) * 1)) :=
        SplitMetacyclicGroup.commutatorElement_s_inl (q ^ 2) (p ^ n) u hu 1
      rw [hcom]; rfl
    have hB_inf_S : B ⊓ S = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr <| Nat.eq_one_of_dvd_coprimes (hcop_qp.pow_left 2)
        (Nat.dvd_trans (Subgroup.card_dvd_of_le inf_le_left) hB_card.dvd)
        (Nat.dvd_trans (Subgroup.card_dvd_of_le inf_le_right) hS_card.dvd)
    have hB_inf_T : B ⊓ T = B₁ := by
      have h1 := Subgroup.inf_sup_assoc_of_le (H := S) (K := B) (N := B₁)
        (Subgroup.mul_normal S B₁) hB₁_le_B
      change B ⊓ (B₁ ⊔ S) = B₁
      rw [sup_comm B₁ S, ← h1, hB_inf_S, bot_sup_eq]
    have hcomm_B₁ : ⁅s, a⁆ ∈ B₁ := hB_inf_T ▸ ⟨hcomm_B, hcomm_mem⟩
    have hcom : ⁅s, a⁆ =
        SemidirectProduct.inl (Multiplicative.ofAdd ((u : ZMod (q ^ 2)) - 1)) := by
      have h1 : ⁅s, a⁆ = SemidirectProduct.inl
          (Multiplicative.ofAdd (((u : ZMod (q ^ 2)) - 1) * 1)) :=
        SplitMetacyclicGroup.commutatorElement_s_inl (q ^ 2) (p ^ n) u hu 1
      rwa [mul_one] at h1
    rw [hcom, hB₁_mem_iff] at hcomm_B₁
    exact hndvd_sub hcomm_B₁.2
  have hT_not_orb :
      T ∉ MulAction.orbit (ConjAct (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)) S := by
    intro hmem
    have hEq := natCard_eq_of_mem_orbit hmem
    rw [hT_card, hS_card] at hEq
    have : 1 < q := hq.one_lt
    nlinarith
  have hfact_p : (Nat.card (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)).factorization p = n := by
    rw [SplitMetacyclicGroup.nat_card, Nat.factorization_mul hq2_pos.ne' hpn_pos.ne',
      add_apply, Nat.Prime.factorization_pow hq, Finsupp.single_eq_of_ne hpq,
      Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, zero_add]
  let PS : Sylow p (SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu) :=
    Sylow.ofCard S (by rw [hS_card, hfact_p])
  rw [nonNormalConjClassCount_eq_two_iff_exists_orbits]
  refine ⟨S, T, hS_not_norm, hT_not_norm, hT_not_orb, fun K hK ↦ ?_⟩
  have hBK_sub : (B ⊓ K : Subgroup _).subgroupOf B = ⊥ ∨
      (B ⊓ K : Subgroup _).subgroupOf B = B₁.subgroupOf B ∨
      (B ⊓ K : Subgroup _).subgroupOf B = ⊤ := by
    have hcard_B₁_sub : Nat.card (B₁.subgroupOf B) = q := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB₁_le_B).toEquiv, hB₁_card]
    exact TauCeti.subgroup_eq_bot_or_eq_or_eq_top_of_card_eq_prime_sq hq hB_card
      (B₁.subgroupOf B) hcard_B₁_sub ((B ⊓ K).subgroupOf B)
  have hBK_cases : B ⊓ K = ⊥ ∨ B ⊓ K = B₁ ∨ B ⊓ K = B := by
    rcases hBK_sub with h | h | h
    · left
      have hm := congrArg (Subgroup.map B.subtype) h
      rwa [Subgroup.map_subgroupOf_eq_of_le inf_le_left, Subgroup.map_bot] at hm
    · right; left
      have hm := congrArg (Subgroup.map B.subtype) h
      rwa [Subgroup.map_subgroupOf_eq_of_le inf_le_left,
        Subgroup.map_subgroupOf_eq_of_le hB₁_le_B] at hm
    · right; right
      have hm := congrArg (Subgroup.map B.subtype) h
      rwa [Subgroup.map_subgroupOf_eq_of_le inf_le_left, Subgroup.map_top,
        Subgroup.range_subtype] at hm
  rcases hBK_cases with hBK_bot | hBK_B₁ | hBK_B
  · left
    exact typeFour_case_bot hp hq hpq hu_ord hu hK hBK_bot PS rfl hfact_p
  · right
    exact typeFour_case_B₁ hp hq hpq hu_ord hu hK B₁ hB₁_le_B hB₁_card hB₁_mem_iff hB₁_norm
      hBK_B₁ PS rfl hfact_p
  · exfalso
    exact hK (Subgroup.Normal.of_commutator_le (G := SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)
      (hcomm_eq ▸ (hBK_B ▸ inf_le_right)))

end TypeFour

section TypeFive

/-- For distinct primes $p, q$ and $k \in \mathbb{N}$ with $p \neq 2 \lor 0 < k$, the direct
product $\mathrm{Mod}_{p, k} \times \mathbb{Z}_q$ satisfies $\gamma(G) = 2$. -/
theorem nonNormalConjClassCount_modularMaximalCyclic_prod_zmod {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (h : p ≠ 2 ∨ 0 < k) :
    nonNormalConjClassCount (ModularMaximalCyclicGroup p k × Multiplicative (ZMod q)) = 2 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Finite (ModularMaximalCyclicGroup p k) := ModularMaximalCyclicGroup.finite hp k
  have hcop_card :
      Nat.Coprime (Nat.card (ModularMaximalCyclicGroup p k))
        (Nat.card (Multiplicative (ZMod q))) := by
    rw [ModularMaximalCyclicGroup.nat_card p k, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
    exact (hp.coprime_iff_not_dvd.mpr fun hd ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)).pow_left (k + 3)
  have hcop : AreCoprimeMulTorsion (ModularMaximalCyclicGroup p k) (Multiplicative (ZMod q)) :=
    areCoprimeMulTorsion_of_natCoprime_card hcop_card
  rw [nonNormalConjClassCount_prod_of_isDedekind_right hcop,
    ModularMaximalCyclicGroup.nonNormalConjClassCount_eq_one hp h,
    natCard_subgroup_zmod_prime hq, one_mul]

end TypeFive

end Group
