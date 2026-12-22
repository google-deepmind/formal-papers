module

public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral

import Mathlib.GroupTheory.IndexNormal
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import TauCeti.Data.ZMod.MulCastHom

/-!
# Burnside–Blackburn–Taussky Classification of $2$-Groups of Maximal Class

Whereas maximal-class $p$-groups for odd primes $p \ge 5$ admit exceptional families beyond two-step
centralizer uniformity, maximal-class $2$-groups exhibit complete structural rigidity: every
maximal-class $2$-group possesses a cyclic subgroup of index $2$, and the Burnside–Blackburn–Taussky
theorem classifies all maximal-class $2$-groups of order $2^n$ ($n \ge 3$) up to isomorphism into
the dihedral, generalized quaternion, and (for $n \ge 4$) semidihedral families.

We establish:

1. **Existence of a cyclic maximal subgroup (`IsMaximalClassPGroup.exists_isCyclic_index_eq_two`)**:
   by elementary induction on $n \ge 3$ (`Nat.card G = 2 ^ n`) along central quotient descent
   $G \twoheadrightarrow G / Z(G)$, every maximal-class $2$-group $G$ admits a cyclic subgroup
   $A \le G$ of index $2$.
2. **Burnside–Blackburn–Taussky classification and order-$8$ specialization**: combining
   `IsMaximalClassPGroup.exists_isCyclic_index_eq_two` with Suzuki's classification of $2$-groups
   with a cyclic maximal subgroup (`IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two`)
   and eliminating the commutative product $C_2 \times C_{2^{n-1}}$ and the class-$2$ modular family
   $\mathrm{Mod}_{2, n-3}$ ($n \ge 4$), we prove `IsMaximalClassPGroup.nonempty_mulEquiv_two`, the
   order-$8$ theorem `IsMaximalClassPGroup.nonempty_mulEquiv_two_of_card_eight` (together with
   `isMaximalClassPGroup_two_iff_of_natCard_eq_eight` and
   `not_isMulCommutative_iff_of_natCard_eq_eight`), and the full equivalence
   `isMaximalClassPGroup_two_iff_of_natCard_eq_pow`.
3. **Dihedral central quotients and Taussky's theorem**: for every $m \ge 2$, the central quotient
   $D_{2m} / Z(D_{2m})$ is isomorphic to $D_m$ (`DihedralGroup.quotientCenterMulEquiv`), and hence
   every maximal-class $2$-group $G$ of order $2^n$ ($n \ge 4$) has dihedral central quotient
   $G / Z(G) \simeq* D_{2^{n-2}}$
   (`IsMaximalClassPGroup.nonempty_quotient_center_mulEquiv_dihedralGroup`).
4. **Modular separation and $k = 0$ boundary sharpness**: for every $k \ge 1$,
   `ModularMaximalCyclicGroup 2 k` is a noncommutative $2$-group of order $2^{k+3} \ge 16$ with a
   cyclic subgroup of index $2$ that fails `IsMaximalClassPGroup 2`
   (`not_isMaximalClassPGroup_two_modularMaximalCyclicGroup`), whereas at $k = 0$
   `ModularMaximalCyclicGroup 2 0` has order $8$ and maximal class.

## Main declarations

* `IsMaximalClassPGroup.exists_isCyclic_index_eq_two`: every maximal-class $2$-group admits a cyclic
  subgroup of index $2$.
* `IsMaximalClassPGroup.nonempty_mulEquiv_two`,
  `isMaximalClassPGroup_two_iff_of_natCard_eq_pow`: Burnside–Blackburn–Taussky classification and
  full equivalence for maximal-class $2$-groups of order $2^n$ ($n \ge 3$).
* `IsMaximalClassPGroup.nonempty_mulEquiv_two_of_card_eight`,
  `isMaximalClassPGroup_two_iff_of_natCard_eq_eight`,
  `not_isMulCommutative_iff_of_natCard_eq_eight`: specialization to groups of order $8$.
* `DihedralGroup.toHalfHom`, `DihedralGroup.ker_toHalfHom`,
  `DihedralGroup.quotientCenterMulEquiv`,
  `IsMaximalClassPGroup.nonempty_quotient_center_mulEquiv_dihedralGroup`: dihedral central quotient
  isomorphism and Taussky's theorem that $G / Z(G) \simeq* D_{2^{n-2}}$ for $n \ge 4$.
* `not_isMaximalClassPGroup_two_modularMaximalCyclicGroup`,
  `modularMaximalCyclicGroup_two_separation_witness`,
  `isMaximalClassPGroup_two_modularMaximalCyclicGroup_zero`: modular separation witness for
  $k \ge 1$ and boundary sharpness at $k = 0$.

## References

* William Cocke, Mark L. Lewis, Ryan McCulloch, *The category of centralizer lattices of
  groups*, arXiv:2605.14095 (2026) (source licensed under CC BY 4.0).
-/

public section

open Subgroup

/-! ### 1. Existence of a Cyclic Maximal Subgroup in Maximal-Class $2$-Groups -/

namespace IsMaximalClassPGroup

section CyclicMaximalSubgroup

private lemma isMulCommutative_of_forall_sq_eq_one {G : Type*} [Group G]
    (hsq : ∀ g : G, g ^ 2 = 1) : IsMulCommutative G := by
  have hinv : ∀ g : G, g⁻¹ = g := fun g ↦ inv_eq_of_mul_eq_one_right (by rw [← sq, hsq])
  exact ⟨⟨fun x y ↦ by
    calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv, hinv]⟩⟩

private lemma exists_isCyclic_index_eq_two_of_card_eight {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnc : ¬ IsMulCommutative G) :
    ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hex : ∃ x : G, orderOf x = 4 := by
    by_contra hall
    push Not at hall
    refine hnc (isMulCommutative_of_forall_sq_eq_one fun g ↦ ?_)
    have hdvd : orderOf g ∣ 2 ^ 3 := by simpa [hcard] using orderOf_dvd_natCard g
    obtain ⟨k, hk_le, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    interval_cases k
    · rw [pow_zero] at hord
      rw [orderOf_eq_one_iff.mp hord, one_pow]
    · rw [pow_one] at hord
      exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hord)
    · exact absurd hord (hall g)
    · exact absurd (isCyclic_of_orderOf_eq_card g (by rw [hord, hcard]; rfl)).isMulCommutative hnc
  obtain ⟨x, hx⟩ := hex
  refine ⟨Subgroup.zpowers x, inferInstance, ?_⟩
  have hmul := (Subgroup.zpowers x).card_mul_index
  rw [Nat.card_zpowers, hx, hcard] at hmul
  omega

private lemma le_zpowers_of_natCard_eq_two {G : Type*} [Group G] {Z : Subgroup G}
    (hcardZ : Nat.card Z = 2) {z : G} (hz : z ∈ Z) (hne : z ≠ 1) :
    Z ≤ Subgroup.zpowers z := by
  have : Finite Z := Nat.finite_of_card_ne_zero (by omega)
  let z₀ : Z := ⟨z, hz⟩
  have hz₀_ne : z₀ ≠ 1 := fun h ↦ hne (congrArg Subtype.val h)
  have hord : orderOf z₀ = 2 :=
    (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two _
      (hcardZ ▸ orderOf_dvd_natCard z₀)).resolve_left (orderOf_eq_one_iff.not.mpr hz₀_ne)
  have htop : Subgroup.zpowers z₀ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcardZ])
  intro w hw
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top (⟨w, hw⟩ : Z))
  exact Subgroup.mem_zpowers_iff.mpr ⟨t, congrArg Subtype.val ht⟩

private lemma sq_eq_one_of_mem_natCard_eq_two {G : Type*} [Group G] {Z : Subgroup G}
    (hcardZ : Nat.card Z = 2) {z : G} (hz : z ∈ Z) : z ^ 2 = 1 := by
  have : Finite Z := Nat.finite_of_card_ne_zero (by omega)
  have hdvd : orderOf (⟨z, hz⟩ : Z) ∣ 2 := hcardZ ▸ orderOf_dvd_natCard (⟨z, hz⟩ : Z)
  exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp hdvd)

private lemma exists_isCyclic_index_eq_two_of_natCard_eq_pow (n : ℕ) :
    ∀ {G : Type*} [Group G], IsMaximalClassPGroup 2 G → Nat.card G = 2 ^ n →
      ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n with
  | zero =>
    intro G _ hG hcard
    have hn3 := hG.three_le_of_natCard_eq_pow hcard
    omega
  | succ m ih =>
    intro G _ hG hcard
    have hn3 : 3 ≤ m + 1 := hG.three_le_of_natCard_eq_pow hcard
    rcases eq_or_lt_of_le hn3 with hm3 | hn4'
    · exact exists_isCyclic_index_eq_two_of_card_eight
        (by rw [hcard, ← hm3]; rfl) hG.not_isMulCommutative
    · have hn4 : 4 ≤ m + 1 := by omega
      have : Finite G := hG.finite
      let Z := Subgroup.center G
      have hcardZ : Nat.card Z = 2 := hG.natCard_center
      have hQ : IsMaximalClassPGroup 2 (G ⧸ Z) := hG.quotient_center hcard hn4
      have hcardQ : Nat.card (G ⧸ Z) = 2 ^ m := hG.natCard_quotient_center hcard
      obtain ⟨B, hB_cyc, hB_idx⟩ := ih hQ hcardQ
      let π : G →* G ⧸ Z := QuotientGroup.mk' Z
      have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective Z
      let M : Subgroup G := B.comap π
      have hM_idx : M.index = 2 := by rw [Subgroup.index_comap_of_surjective B hπ_surj, hB_idx]
      have : M.Normal := Subgroup.normal_of_index_eq_two hM_idx
      have hcardM : Nat.card M = 2 ^ m := by
        have hmul := M.card_mul_index
        rw [hM_idx, hcard, pow_succ] at hmul
        omega
      have hcardB : Nat.card B = 2 ^ (m - 1) := by
        have : Finite (G ⧸ Z) := hQ.finite
        have hmul := B.card_mul_index
        rw [hB_idx, hcardQ, show 2 ^ m = 2 ^ (m - 1) * 2 by rw [← pow_succ]; congr 1; omega] at hmul
        omega
      obtain ⟨b₀, hb₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hB_cyc
      let b : G ⧸ Z := b₀.val
      have hB_eq : B = Subgroup.zpowers b := by
        ext q
        refine ⟨fun hq ↦ ?_, fun hq ↦ Subgroup.zpowers_le.mpr b₀.property hq⟩
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hb₀.symm ▸ Subgroup.mem_top (⟨q, hq⟩ : B))
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
      have hord_b : orderOf b = 2 ^ (m - 1) := by rw [← Nat.card_zpowers, ← hB_eq, hcardB]
      obtain ⟨x, hx_pi⟩ := hπ_surj b
      have hxM : x ∈ M := by rw [Subgroup.mem_comap, hx_pi]; exact b₀.property
      have hM_decomp : ∀ y ∈ M, ∃ k : ℤ, ∃ z ∈ Z, y = x ^ k * z := by
        intro y hy
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hB_eq ▸ hy : π y ∈ Subgroup.zpowers b)
        refine ⟨k, (x ^ k)⁻¹ * y, ?_, by group⟩
        rw [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hx_pi, hk,
          inv_mul_cancel]
      have hM_eq_of_Z_le : Z ≤ Subgroup.zpowers x → M = Subgroup.zpowers x := fun hZx ↦ by
        refine le_antisymm (fun y hy ↦ ?_) (Subgroup.zpowers_le.mpr hxM)
        obtain ⟨k, z, hz, rfl⟩ := hM_decomp y hy
        exact mul_mem (Subgroup.zpow_mem_zpowers x k) (hZx hz)
      have hx_pow_Z : x ^ (2 ^ (m - 1)) ∈ Z := by
        rw [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker, map_pow, hx_pi, ← hord_b,
          pow_orderOf_eq_one]
      by_cases hx_pow_ne : x ^ (2 ^ (m - 1)) ≠ 1
      · have hZx : Z ≤ Subgroup.zpowers x :=
          (le_zpowers_of_natCard_eq_two hcardZ hx_pow_Z hx_pow_ne).trans
            (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers x) _))
        have hM_eq := hM_eq_of_Z_le hZx
        exact ⟨M, hM_eq ▸ inferInstance, hM_idx⟩
      · push Not at hx_pow_ne
        exfalso
        have hord_x : orderOf x = 2 ^ (m - 1) := by
          have hdvd_up : orderOf x ∣ 2 ^ (m - 1) := orderOf_dvd_of_pow_eq_one hx_pow_ne
          have hdvd_dn : 2 ^ (m - 1) ∣ orderOf x := by
            rw [← hord_b]
            exact orderOf_dvd_of_pow_eq_one
              (by rw [← hx_pi, ← map_pow, pow_orderOf_eq_one, map_one])
          exact Nat.dvd_antisymm hdvd_up hdvd_dn
        let u : G := x ^ (2 ^ (m - 2))
        have hu_mem : u ∈ Subgroup.zpowers x := pow_mem (Subgroup.mem_zpowers x) _
        have hu_sq : u ^ 2 = 1 := by
          dsimp only [u]
          rw [← pow_mul, ← pow_succ, show m - 2 + 1 = m - 1 by omega, hx_pow_ne]
        have hu_ne : u ≠ 1 := fun hu1 ↦ by
          have hdvd : 2 ^ (m - 1) ∣ 2 ^ (m - 2) := hord_x ▸ orderOf_dvd_of_pow_eq_one hu1
          have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
          omega
        have hu_notZ : u ∉ Z := fun huZ ↦ by
          have hZx : Z ≤ Subgroup.zpowers x :=
            (le_zpowers_of_natCard_eq_two hcardZ huZ hu_ne).trans (Subgroup.zpowers_le.mpr hu_mem)
          have hcard_eq : Nat.card M = Nat.card (Subgroup.zpowers x) := by rw [hM_eq_of_Z_le hZx]
          rw [hcardM, Nat.card_zpowers, hord_x] at hcard_eq
          have hm_eq := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard_eq
          omega
        refine hu_notZ (Subgroup.mem_center_iff.mpr fun g ↦ ?_)
        have hgM : g * x * g⁻¹ ∈ M := (inferInstance : M.Normal).conj_mem x hxM g
        obtain ⟨k, z, hz, hgx⟩ := hM_decomp (g * x * g⁻¹) hgM
        have hz_comm : Commute (x ^ k) z := Subgroup.mem_center_iff.mp hz (x ^ k)
        have hz_pow : z ^ (2 ^ (m - 2)) = 1 := by
          rw [show 2 ^ (m - 2) = 2 * 2 ^ (m - 3) by rw [← pow_succ']; congr 1; omega, pow_mul,
            sq_eq_one_of_mem_natCard_eq_two hcardZ hz, one_pow]
        have hxk_pow : (x ^ k) ^ (2 ^ (m - 2)) = u ^ k := by
          dsimp only [u]
          rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast]
        have hconj_u : g * u * g⁻¹ = u ^ k := by
          have hpow := congrArg (· ^ (2 ^ (m - 2))) hgx
          have hlhs : (g * x * g⁻¹) ^ (2 ^ (m - 2)) = g * u * g⁻¹ :=
            (map_pow (MulAut.conj g) x (2 ^ (m - 2))).symm
          rw [hlhs, hz_comm.mul_pow, hxk_pow, hz_pow, mul_one] at hpow
          exact hpow
        rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have huk1 : u ^ (r + r) = 1 := by
            rw [← two_mul, zpow_mul, zpow_two, ← sq, hu_sq, one_zpow]
          rw [huk1] at hconj_u
          have hu1 : u = 1 :=
            (MulAut.conj g).injective (by simpa only [MulAut.conj_apply, map_one] using hconj_u)
          exact absurd hu1 hu_ne
        · have huku : u ^ (2 * r + 1) = u := by
            rw [zpow_add, zpow_one, zpow_mul, zpow_two, ← sq, hu_sq, one_zpow, one_mul]
          rw [huku] at hconj_u
          exact mul_inv_eq_iff_eq_mul.mp hconj_u

/-- Every $2$-group of maximal nilpotency class possesses a cyclic subgroup of index $2$. -/
theorem exists_isCyclic_index_eq_two {G : Type*} [Group G] (hG : IsMaximalClassPGroup 2 G) :
    ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2 := by
  obtain ⟨n, -, hcard, -⟩ := isMaximalClassPGroup_iff.mp hG
  exact exists_isCyclic_index_eq_two_of_natCard_eq_pow n hG hcard

end CyclicMaximalSubgroup

end IsMaximalClassPGroup

/-! ### 2. Modular Separation and Burnside–Blackburn–Taussky Classification -/

section Classification

namespace ModularMaximalCyclicGroup

/-- Separation witness: for every $k \ge 1$, the modular maximal-cyclic $2$-group
`ModularMaximalCyclicGroup 2 k` (of order $2^{k+3} \ge 16$ and nilpotency class $2$) does not have
maximal nilpotency class. -/
theorem not_isMaximalClassPGroup_two {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsMaximalClassPGroup 2 (ModularMaximalCyclicGroup 2 k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hG
  have hcl := hG.nilpotencyClass_eq_of_natCard_eq_pow (ModularMaximalCyclicGroup.nat_card 2 k)
  rw [ModularMaximalCyclicGroup.nilpotencyClass_eq_two Nat.prime_two k] at hcl
  omega

/-- Combined separation witness: for every $k \ge 1$, `ModularMaximalCyclicGroup 2 k` is a
nontrivial noncommutative $2$-group of order $2^{k+3}$ possessing a cyclic subgroup of index $2$
that fails `IsMaximalClassPGroup 2`. -/
theorem two_separation_witness {k : ℕ} (hk : 1 ≤ k) :
    Nontrivial (ModularMaximalCyclicGroup 2 k) ∧
      Nat.card (ModularMaximalCyclicGroup 2 k) = 2 ^ (k + 3) ∧
      ¬ IsMulCommutative (ModularMaximalCyclicGroup 2 k) ∧
      (∃ A : Subgroup (ModularMaximalCyclicGroup 2 k), IsCyclic A ∧ A.index = 2) ∧
      ¬ IsMaximalClassPGroup 2 (ModularMaximalCyclicGroup 2 k) := by
  have hnc := ModularMaximalCyclicGroup.not_isMulCommutative Nat.prime_two k
  have hnt : Nontrivial (ModularMaximalCyclicGroup 2 k) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hnc inferInstance
  exact ⟨hnt, ModularMaximalCyclicGroup.nat_card 2 k, hnc,
    ⟨SplitMetacyclicGroup.baseSubgroup _ _ _ _, inferInstance,
      SplitMetacyclicGroup.index_baseSubgroup _ _ _ _⟩,
    not_isMaximalClassPGroup_two hk⟩

/-- Boundary sharpness at $k = 0$: `ModularMaximalCyclicGroup 2 0` (of order $8$ and nilpotency
class $2$) is a maximal-class $2$-group. -/
theorem isMaximalClassPGroup_two_zero :
    IsMaximalClassPGroup 2 (ModularMaximalCyclicGroup 2 0) :=
  ModularMaximalCyclicGroup.isMaximalClassPGroup_zero Nat.prime_two

end ModularMaximalCyclicGroup

namespace IsMaximalClassPGroup

/-- **Burnside–Blackburn–Taussky classification of maximal-class $2$-groups**: every maximal-class
$2$-group $G$ of order $2^n$ is isomorphic to `DihedralGroup (2 ^ (n - 1))`,
`QuaternionGroup (2 ^ (n - 2))`, or (when $n \ge 4$) `SemidihedralGroup (n - 4)`. -/
theorem nonempty_mulEquiv_two {G : Type*} [Group G] {n : ℕ} (hG : IsMaximalClassPGroup 2 G)
    (hcard : Nat.card G = 2 ^ n) :
    Nonempty (G ≃* DihedralGroup (2 ^ (n - 1))) ∨
      Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))) ∨
      (4 ≤ n ∧ Nonempty (G ≃* SemidihedralGroup (n - 4))) := by
  have hnc_comm : ¬ IsMulCommutative G := hG.not_isMulCommutative
  have hnc : ¬ IsCyclic G := fun h ↦ hnc_comm h.isMulCommutative
  obtain ⟨A, hA_cyc, hA_idx⟩ := hG.exists_isCyclic_index_eq_two
  have : IsCyclic A := hA_cyc
  rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hnc hA_idx with
    hprod | ⟨hn4, ⟨e⟩⟩ | ⟨-, hD⟩ | ⟨-, hQ⟩ | hSD
  · obtain ⟨e⟩ := hprod
    exact absurd ⟨⟨fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩ hnc_comm
  · exact absurd (hG.of_mulEquiv e)
      (ModularMaximalCyclicGroup.not_isMaximalClassPGroup_two (by omega : 1 ≤ n - 3))
  · exact Or.inl hD
  · exact Or.inr (Or.inl hQ)
  · exact Or.inr (Or.inr hSD)

/-- **Order-$8$ maximal-class classification**: every maximal-class $2$-group of order $8$ is
isomorphic to `DihedralGroup 4` ($D_8$) or `QuaternionGroup 2` ($Q_8$). -/
theorem nonempty_mulEquiv_two_of_card_eight {G : Type*} [Group G]
    (hG : IsMaximalClassPGroup 2 G) (hcard : Nat.card G = 8) :
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  rcases hG.nonempty_mulEquiv_two (n := 3) (by simpa using hcard) with hD | hQ | ⟨hn4, -⟩
  · exact Or.inl hD
  · exact Or.inr hQ
  · omega

/-- **Full equivalence of the Burnside–Blackburn–Taussky classification**: for $n \ge 3$, a group
$G$ of order $2^n$ has maximal nilpotency class as a $2$-group if and only if $G$ is isomorphic to
`DihedralGroup (2 ^ (n - 1))`, `QuaternionGroup (2 ^ (n - 2))`, or (for $n \ge 4$)
`SemidihedralGroup (n - 4)`. -/
theorem two_iff_of_natCard_eq_pow {G : Type*} [Group G] {n : ℕ}
    (hn : 3 ≤ n) (hcard : Nat.card G = 2 ^ n) :
    IsMaximalClassPGroup 2 G ↔
      Nonempty (G ≃* DihedralGroup (2 ^ (n - 1))) ∨
        Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))) ∨
        (4 ≤ n ∧ Nonempty (G ≃* SemidihedralGroup (n - 4))) := by
  refine ⟨fun hG ↦ hG.nonempty_mulEquiv_two hcard, ?_⟩
  rintro (hD | hQ | ⟨-, ⟨e⟩⟩)
  · obtain ⟨e⟩ := hD
    exact (isMaximalClassPGroup_two_dihedralGroup_two_pow (by omega : 2 ≤ n - 1)).of_mulEquiv e.symm
  · obtain ⟨e⟩ := hQ
    exact (QuaternionGroup.isMaximalClassPGroup_two_pow (by omega : 1 ≤ n - 2)).of_mulEquiv e.symm
  · exact (SemidihedralGroup.isMaximalClassPGroup (n - 4)).of_mulEquiv e.symm

/-- A group $G$ of order $8$ is a maximal-class $2$-group if and only if $G$ is isomorphic to
`DihedralGroup 4` or `QuaternionGroup 2`. -/
theorem two_iff_of_natCard_eq_eight {G : Type*} [Group G]
    (hcard : Nat.card G = 8) :
    IsMaximalClassPGroup 2 G ↔
      Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  refine ⟨fun hG ↦ hG.nonempty_mulEquiv_two_of_card_eight hcard, ?_⟩
  rintro (hD | hQ)
  · obtain ⟨e⟩ := hD
    exact (isMaximalClassPGroup_two_dihedralGroup_two_pow (m := 2) le_rfl).of_mulEquiv e.symm
  · obtain ⟨e⟩ := hQ
    exact (QuaternionGroup.isMaximalClassPGroup_two_pow (k := 1) le_rfl).of_mulEquiv e.symm

end IsMaximalClassPGroup

namespace Group

/-- **Classification of noncommutative groups of order $8$**: a group $G$ of order $8$ is
noncommutative if and only if $G$ is isomorphic to `DihedralGroup 4` or `QuaternionGroup 2`. -/
theorem not_isMulCommutative_iff_of_natCard_eq_eight {G : Type*} [Group G]
    (hcard : Nat.card G = 8) :
    ¬ IsMulCommutative G ↔
      Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
    (p := 2) (by simpa using hcard)).symm.trans
    (IsMaximalClassPGroup.two_iff_of_natCard_eq_eight hcard)

end Group

end Classification

/-! ### 3. Dihedral Central Quotients and Taussky's Theorem -/

namespace DihedralGroup

/-- Canonical quotient homomorphism $D_{2m} \to D_m$ reducing rotation and reflection indices
modulo $m$: `r i ↦ r (i mod m)` and `sr i ↦ sr (i mod m)`. -/
def toHalfHom (m : ℕ) : DihedralGroup (2 * m) →* DihedralGroup m where
  toFun
    | r i => r (ZMod.castHom (dvd_mul_left m 2) (ZMod m) i)
    | sr i => sr (ZMod.castHom (dvd_mul_left m 2) (ZMod m) i)
  map_one' := by rw [one_def]; simp
  map_mul' := by
    rintro (i | i) (j | j) <;> simp [map_add, map_sub]

/-- Evaluation of `DihedralGroup.toHalfHom` on rotations. -/
@[simp, grind =]
theorem toHalfHom_r (m : ℕ) (i : ZMod (2 * m)) :
    toHalfHom m (r i) = r (ZMod.castHom (dvd_mul_left m 2) (ZMod m) i) := by rfl

/-- Evaluation of `DihedralGroup.toHalfHom` on reflections. -/
@[simp, grind =]
theorem toHalfHom_sr (m : ℕ) (i : ZMod (2 * m)) :
    toHalfHom m (sr i) = sr (ZMod.castHom (dvd_mul_left m 2) (ZMod m) i) := by rfl

private def toHalfRightInv (m : ℕ) : DihedralGroup m → DihedralGroup (2 * m)
  | r j => r ((ZMod.cast j : ℤ) : ZMod (2 * m))
  | sr j => sr ((ZMod.cast j : ℤ) : ZMod (2 * m))

private lemma toHalfRightInv_spec (m : ℕ) :
    Function.RightInverse (toHalfRightInv m) (toHalfHom m) := by
  rintro (j | j) <;> simp [toHalfRightInv, toHalfHom_r, toHalfHom_sr]

/-- For every $m \in \mathbb{N}$, the kernel of `DihedralGroup.toHalfHom m` is
$\langle r_m \rangle$. -/
theorem ker_toHalfHom (m : ℕ) :
    (toHalfHom m).ker = Subgroup.zpowers (r (m : ZMod (2 * m))) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  rcases g with i | i
  · rw [toHalfHom_r, one_def, r.injEq,
      ZMod.exact_mulCastHom_castHom m (rfl : 2 * m = 2 * m), Set.mem_range,
      ZMod.intCast_surjective.exists]
    exact exists_congr fun k ↦ by
      rw [ZMod.mulCastHom_intCast, r_zpow, r.injEq, mul_comm (k : ZMod (2 * m))]
  · rw [toHalfHom_sr, one_def]
    exact ⟨fun h ↦ (nomatch h), fun ⟨_, hk⟩ ↦ by rw [r_zpow] at hk; nomatch hk⟩

/-- For every $m \ge 2$, the central quotient `DihedralGroup (2 * m) ⧸ Subgroup.center _` is
isomorphic to `DihedralGroup m` via `DihedralGroup.toHalfHom m`. -/
def quotientCenterMulEquiv {m : ℕ} (hm : 2 ≤ m) :
    DihedralGroup (2 * m) ⧸ Subgroup.center (DihedralGroup (2 * m)) ≃* DihedralGroup m :=
  have hcenter : Subgroup.center (DihedralGroup (2 * m)) =
      Subgroup.zpowers (r (m : ZMod (2 * m))) := by
    rw [center_eq_closure_of_even_ne_two ⟨m, by ring⟩ (by omega),
      Nat.mul_div_right m (by decide : 0 < 2)]
  (QuotientGroup.quotientMulEquivOfEq (hcenter.trans (ker_toHalfHom m).symm)).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (toHalfHom m) (toHalfRightInv m)
      (toHalfRightInv_spec m))

/-- Evaluation of `DihedralGroup.quotientCenterMulEquiv` on a coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem quotientCenterMulEquiv_mk {m : ℕ} (hm : 2 ≤ m) (g : DihedralGroup (2 * m)) :
    quotientCenterMulEquiv hm (QuotientGroup.mk g) = toHalfHom m g := by
  simp [quotientCenterMulEquiv]

end DihedralGroup

namespace IsMaximalClassPGroup

private def quotientCenterCongr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H :=
  QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e <| by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
    constructor
    · rintro ⟨g, hg, rfl⟩ y
      obtain ⟨z, rfl⟩ := e.surjective y
      change e z * e g = e g * e z
      rw [← map_mul, ← map_mul, hg z]
    · intro hx
      refine ⟨e.symm x, fun g ↦ e.injective ?_, e.apply_symm_apply x⟩
      rw [map_mul, map_mul, e.apply_symm_apply, hx (e g)]

/-- **Taussky's central quotient theorem for maximal-class $2$-groups**: for every maximal-class
$2$-group $G$ of order $2^n$ with $n \ge 4$, the central quotient $G / Z(G)$ is isomorphic to
`DihedralGroup (2 ^ (n - 2))`. -/
theorem nonempty_quotient_center_mulEquiv_dihedralGroup {G : Type*} [Group G] {n : ℕ}
    (hG : IsMaximalClassPGroup 2 G) (hcard : Nat.card G = 2 ^ n) (hn : 4 ≤ n) :
    Nonempty ((G ⧸ Subgroup.center G) ≃* DihedralGroup (2 ^ (n - 2))) := by
  have hm2 : 2 ≤ 2 ^ (n - 2) :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases hG.nonempty_mulEquiv_two hcard with hD | hQ | ⟨-, ⟨e⟩⟩
  · obtain ⟨e⟩ := hD
    have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
    let eD : G ≃* DihedralGroup (2 * 2 ^ (n - 2)) := hpow ▸ e
    exact ⟨(quotientCenterCongr eD).trans (DihedralGroup.quotientCenterMulEquiv hm2)⟩
  · obtain ⟨e⟩ := hQ
    exact ⟨(quotientCenterCongr e).trans (QuaternionGroup.quotientCenterMulEquiv hm2)⟩
  · have hsd : (SemidihedralGroup (n - 4) ⧸ Subgroup.center (SemidihedralGroup (n - 4))) ≃*
        DihedralGroup (2 ^ (n - 2)) :=
      (show 2 ^ ((n - 4) + 2) = 2 ^ (n - 2) by congr 1; omega) ▸
        SemidihedralGroup.quotientCenterMulEquiv (n - 4)
    exact ⟨(quotientCenterCongr e).trans hsd⟩

end IsMaximalClassPGroup

end
