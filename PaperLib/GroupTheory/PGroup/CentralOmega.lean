/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import PaperLib.GroupTheory.PGroup.Frattini

import Mathlib.Data.Nat.Choose.Dvd
import PaperLib.GroupTheory.PGroup.NormalAbelianExponent
import TauCeti.GroupTheory.Commutator.Basic

/-!
# Central Ohm Subgroups and Rank–Order Bounds for Finite $p$-Groups

This module develops Laffey's structural theory of finite $p$-groups whose bottom ohm subgroup is
central, together with the resulting order–rank–exponent bounds for maximal normal elementary
abelian subgroups:

1. **Laffey's central-ohm theory (1974)**: Let $G$ be a finite $p$-group ($p$ prime) and set
   $s_0 = 2$ if $p = 2$ and $s_0 = 1$ if $p > 2$. Under the hypothesis
   $\Omega_{s_0}(G) \le Z(G)$ (equivalently, $\Omega_s(G) \le Z(G)$ for some $s$ with $p^s > 2$):
   - Whenever $x^p = y^p$ in $G$, we have $(x^{-1} y)^p = 1$.
   - The centrality hypothesis descends to the quotient $G / \Omega_1(G)$:
     $\Omega_{s_0}(G / \Omega_1(G)) \le Z(G / \Omega_1(G))$.
   - Every ohm subgroup $\Omega_i(G)$ consists precisely of the elements of order dividing $p^i$:
     $x \in \Omega_i(G) \iff x^{p^i} = 1$.
   - Every consecutive quotient $\Omega_{i+1}(G) / \Omega_i(G)$ is elementary abelian of exponent
     dividing $p$, so $\Phi(\Omega_{i+1}(G)) \le \Omega_i(G)$.
   - The generator rank of $G$ is bounded by that of $\Omega_1(G)$:
     $[G : \Phi(G)] \le |\Omega_1(G)|$ and $d(G) \le d(\Omega_1(G))$.
2. **Index bound for central ohm subgroups (Laffey, 1980)**: If $\mathrm{exp}(G) \mid p^e$,
   $p^s > 2$, and $\Omega_s(G) \le Z(G)$, then $|G| \le |\Omega_s(G)| \cdot |\Omega_1(G)|^{e - s}$
   and $|G| / |\Omega_s(G)| \le |\Omega_1(G)|^{e - s}$.
3. **Maximal normal elementary abelian subgroup bounds (Laffey, 1980)**: If $G$ is a finite
   $p$-group of order $p^n$ and exponent $p^e$, and $A \trianglelefteq G$ is a maximal normal
   elementary abelian subgroup of order $p^r$, then:
   - $2n \le r(r - 1) + 2er$ when $p > 2$;
   - $2n \le r(3r - 1) + 2er$ when $p = 2$.

## Main results

* `IsPGroup.pow_prime_inv_mul_eq_one_of_ohm_le_center`,
  `IsPGroup.pow_prime_inv_mul_eq_one_of_ohm_le_center_of_two_lt`: if $\Omega_{s_0}(G) \le Z(G)$
  and $x^p = y^p$, then $(x^{-1} y)^p = 1$.
* `IsPGroup.ohm_quotient_ohm_one_le_center`: quotient heredity of $\Omega_{s_0}(G) \le Z(G)$ to
  $G / \Omega_1(G)$.
* `IsPGroup.mem_top_ohm_iff_pow_eq_one`, `IsPGroup.mem_top_ohm_iff_pow_eq_one_of_two_lt`:
  $x \in \Omega_i(G) \iff x^{p^i} = 1$.
* `IsPGroup.isMulCommutative_quotient_ohm_succ`, `IsPGroup.quotient_ohm_succ_pow_prime_eq_one`,
  `IsPGroup.frattini_ohm_succ_le_ohm`: consecutive quotients $\Omega_{i+1}(G) / \Omega_i(G)$ are
  elementary abelian of exponent dividing $p$, so $\Phi(\Omega_{i+1}(G)) \le \Omega_i(G)$.
* `IsPGroup.natCard_quotient_frattini_le_natCard_ohm_one`, `IsPGroup.rank_le_rank_ohm_one`,
  `IsPGroup.rank_le_rank_ohm_one_of_two_lt`: $[G : \Phi(G)] \le |\Omega_1(G)|$ and
  $d(G) \le d(\Omega_1(G))$.
* `IsPGroup.natCard_le_natCard_ohm_mul_pow`, `IsPGroup.natCard_div_natCard_ohm_le`:
  $|G| \le |\Omega_s(G)| \cdot |\Omega_1(G)|^{e - s}$ when $\mathrm{exp}(G) \mid p^e$, $p^s > 2$,
  and $\Omega_s(G) \le Z(G)$.
* `IsPGroup.two_mul_le_of_maximal_normal_elemAbelian_odd`,
  `IsPGroup.two_mul_le_of_maximal_normal_elemAbelian_two`: Laffey's order bounds for maximal
  normal elementary abelian subgroups for odd primes $p > 2$ and for $p = 2$.

## References

* T. J. Laffey, *A lemma on finite $p$-groups and some consequences*, Math. Proc. Cambridge
  Philos. Soc. **75** (1974), 133–137, doi:10.1017/S0305004100048350.
* T. J. Laffey, *Bounding the order of a finite $p$-group*, Proc. Roy. Irish Acad. Sect. A **80**
  (1980), 131–134.
* Y. Berkovich and Z. Janko, *Groups of Prime Power Order, Volume 1*, De Gruyter, Berlin, 2008,
  doi:10.1515/9783110208221.
* Stefanos Aivazidis, Maria Loukaki, *Subgroup congruences for groups of prime power order*,
  arXiv:2201.07504 (2022) (source licensed under CC BY 4.0).

## Tags

p-group, ohm subgroup, Frattini subgroup, rank bound, elementary abelian subgroup
-/

public section

namespace IsPGroup

universe u

/-! ### Private utilities -/

section Helpers

variable {G : Type u} [Group G] {p : ℕ}

private lemma minExp_le_of_two_lt {p s : ℕ} (hp : p.Prime) (hs : 2 < p ^ s) :
    (if p = 2 then 2 else 1) ≤ s := by
  split_ifs with hp2
  · subst hp2
    by_contra hlt
    have : 2 ^ s ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · by_contra hlt
    have hs0 : s = 0 := by omega
    subst hs0
    simp at hs

private lemma one_le_minExp (p : ℕ) : 1 ≤ (if p = 2 then 2 else 1) := by
  split_ifs <;> omega

private lemma top_ohm_minExp_le_center_of_two_lt {p s : ℕ} [hp : Fact p.Prime] (hs : 2 < p ^ s)
    (hΩ : (⊤ : Subgroup G).ohm p s ≤ Subgroup.center G) :
    (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G :=
  (Subgroup.ohm_le_ohm_of_le (minExp_le_of_two_lt hp.out hs)).trans hΩ

private lemma top_ohm_one_le_center
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G) :
    (⊤ : Subgroup G).ohm p 1 ≤ Subgroup.center G :=
  (Subgroup.ohm_le_ohm_of_le (one_le_minExp p)).trans hΩ

private lemma top_ohm_le_center_subgroup {k : ℕ}
    (hΩ : (⊤ : Subgroup G).ohm p k ≤ Subgroup.center G) (H : Subgroup G) :
    (⊤ : Subgroup ↥H).ohm p k ≤ Subgroup.center ↥H := by
  rw [Subgroup.ohm_le_iff]
  intro a _ ha
  have haG : (a : G) ∈ (⊤ : Subgroup G).ohm p k :=
    Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top _)
      (by simpa using congrArg Subtype.val ha)
  have hcent : (a : G) ∈ Subgroup.center G := hΩ haG
  exact Subgroup.mem_center_iff.mpr fun b ↦
    Subtype.ext (Subgroup.mem_center_iff.mp hcent b.val)

private lemma mem_top_ohm_one_iff_pow_eq_one
    (hΩ₁ : (⊤ : Subgroup G).ohm p 1 ≤ Subgroup.center G) (x : G) :
    x ∈ (⊤ : Subgroup G).ohm p 1 ↔ x ^ p = 1 := by
  constructor
  · intro hx
    rw [Subgroup.ohm_def] at hx
    refine Subgroup.closure_induction (p := fun y _ ↦ y ^ p = 1)
      (fun y hy ↦ by simpa using hy.2) (one_pow p)
      (fun a b ha _ ha_pow hb_pow ↦ ?_)
      (fun a _ ha_pow ↦ by rw [inv_pow, ha_pow, inv_one]) hx
    have haΩ : a ∈ (⊤ : Subgroup G).ohm p 1 := by
      rw [Subgroup.ohm_def]; exact ha
    have hcomm : Commute a b := (Subgroup.mem_center_iff.mp (hΩ₁ haΩ) b).symm
    rw [hcomm.mul_pow, ha_pow, hb_pow, one_mul]
  · intro hpow
    exact Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top x) (by simpa using hpow)

private lemma natCard_subgroup_lt_of_lt [Finite G] {H : Subgroup G} (hH : H < ⊤) :
    Nat.card ↥H < Nat.card G := by
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have hpos : 0 < Nat.card ↥H := Nat.card_pos
  have hq : 1 < Nat.card (G ⧸ H) := by
    have hne : H.index ≠ 1 := mt Subgroup.index_eq_one.mp hH.ne
    have hqpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
    rw [Subgroup.index_eq_card] at hne
    omega
  nlinarith

private lemma natCard_subgroupOf_eq {H K : Subgroup G} (hHK : H ≤ K) :
    Nat.card ↥(H.subgroupOf K) = Nat.card ↥H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv

private lemma natCard_map_subtype {K : Subgroup G} (L : Subgroup ↥K) :
    Nat.card ↥(L.map K.subtype) = Nat.card ↥L :=
  Nat.card_congr (Subgroup.equivMapOfInjective L K.subtype Subtype.val_injective).symm.toEquiv

private lemma exponent_subgroup_dvd {H : Subgroup G} {m : ℕ}
    (hGexp : Monoid.exponent G ∣ m) : Monoid.exponent ↥H ∣ m := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one] at hGexp ⊢
  exact fun x ↦ Subtype.ext (by simpa using hGexp x.val)

private lemma eq_zero_of_natCard_eq_pow_of_exponent_eq_one [hp : Fact p.Prime] {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hexp : Monoid.exponent G = 1) : n = 0 := by
  have hsub : Subsingleton G := by
    refine ⟨fun a b ↦ ?_⟩
    have h1 : ∀ g : G, g = 1 := fun g ↦ by
      simpa [hexp] using Monoid.pow_exponent_eq_one g
    rw [h1 a, h1 b]
  have h1 : p ^ n = p ^ 0 := by rw [← hcard, Nat.card_unique, pow_zero]
  exact Nat.pow_right_injective hp.out.two_le h1

private lemma map_top_ohm_subtype {H K : Subgroup G} {s : ℕ} (hohm : H.ohm p s = K) :
    ((⊤ : Subgroup ↥H).ohm p s).map H.subtype = K := by
  rw [Subgroup.map_ohm_of_injective H.subtype_injective, Subgroup.map_top,
    Subgroup.range_subtype, hohm]

private lemma top_ohm_le_center_of_ohm_centralizer_eq {A : Subgroup G} {s : ℕ}
    (hohm : (Subgroup.centralizer (A : Set G)).ohm p s = A) :
    (⊤ : Subgroup ↥(Subgroup.centralizer (A : Set G))).ohm p s ≤
      Subgroup.center ↥(Subgroup.centralizer (A : Set G)) := by
  set C : Subgroup G := Subgroup.centralizer (A : Set G)
  have hmap : ((⊤ : Subgroup ↥C).ohm p s).map C.subtype = A := map_top_ohm_subtype hohm
  intro x hx
  have hxA : x.val ∈ A := by
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  exact Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (y.property x.val hxA).symm

end Helpers

/-! ### Part 1: Laffey (1974) Central Ohm Subgroup Theory -/

open scoped commutatorElement in
private lemma pow_prime_inv_mul_eq_one_aux {p : ℕ} [hp : Fact p.Prime] :
    ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n → IsPGroup p G →
      (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G →
      ∀ {x y : G}, x ^ p = y ^ p → (x⁻¹ * y) ^ p = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hGn hG hΩ x y hxy
    -- Step 1: Reduce to `G = ⟨x, y⟩` and dispose of the cyclic case `G = ⟨x⟩`.
    set H : Subgroup G := Subgroup.closure ({x, y} : Set G)
    by_cases hH : H < ⊤
    · have hcardH : Nat.card ↥H < n := hGn ▸ natCard_subgroup_lt_of_lt hH
      have hxH : x ∈ H := Subgroup.subset_closure (by simp)
      have hyH : y ∈ H := Subgroup.subset_closure (by simp)
      have hres := ih (Nat.card ↥H) hcardH ↥H rfl (hG.to_subgroup H)
        (top_ohm_le_center_subgroup hΩ H) (x := ⟨x, hxH⟩) (y := ⟨y, hyH⟩)
        (Subtype.ext (by simpa using hxy))
      simpa using congrArg Subtype.val hres
    · by_cases hzx : Subgroup.zpowers x = ⊤
      · have hyz : y ∈ Subgroup.zpowers x := hzx.symm ▸ Subgroup.mem_top y
        rcases Subgroup.mem_zpowers_iff.mp hyz with ⟨k, rfl⟩
        have hcomm : Commute x⁻¹ (x ^ k) := (Commute.self_zpow x k).inv_left
        rw [hcomm.mul_pow, inv_pow, hxy, inv_mul_cancel]
      · -- Step 2: Embed `⟨x⟩` in a maximal normal subgroup `M` to force `[x, y] ∈ Z(G)`.
        rcases IsCoatomic.eq_top_or_exists_le_coatom (Subgroup.zpowers x) with
          htop | ⟨M, hMco, hleM⟩
        · exact absurd htop hzx
        · have : Group.IsNilpotent G := hG.isNilpotent
          have hMnorm : M.Normal := (hG.normal_and_index_eq_prime_of_isCoatom hMco).1
          have hMlt : M < ⊤ := lt_top_iff_ne_top.mpr hMco.1
          have hcardM : Nat.card ↥M < n := hGn ▸ natCard_subgroup_lt_of_lt hMlt
          have hxM : x ∈ M := hleM (Subgroup.mem_zpowers x)
          have hyxyM : y * x * y⁻¹ ∈ M := hMnorm.conj_mem x hxM y
          have hconj_pow : (y * x * y⁻¹) ^ p = x ^ p := by
            rw [conj_pow, hxy, ← pow_succ', pow_succ, mul_inv_cancel_right]
          have hIH := ih (Nat.card ↥M) hcardM ↥M rfl (hG.to_subgroup M)
            (top_ohm_le_center_subgroup hΩ M) (x := ⟨x, hxM⟩) (y := ⟨y * x * y⁻¹, hyxyM⟩)
            (Subtype.ext (by simpa using hconj_pow.symm))
          set c : G := x⁻¹ * (y * x * y⁻¹)
          have hc_pow : c ^ p = 1 := by simpa [c] using congrArg Subtype.val hIH
          have hc_cent : c ∈ Subgroup.center G :=
            top_ohm_one_le_center hΩ (Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top c)
              (by simpa using hc_pow))
          have hcinv_cent : c⁻¹ ∈ Subgroup.center G := (Subgroup.center G).inv_mem hc_cent
          have hcomm_eq : ⁅y, x⁻¹⁆ = c⁻¹ := by
            simp only [commutatorElement_def, c]
            group
          have hcomm_x : Commute x⁻¹ ⁅y, x⁻¹⁆ := by
            rw [hcomm_eq]
            exact Subgroup.mem_center_iff.mp hcinv_cent x⁻¹
          have hcomm_y : Commute y ⁅y, x⁻¹⁆ := by
            rw [hcomm_eq]
            exact Subgroup.mem_center_iff.mp hcinv_cent y
          have hexp :=
            hcomm_x.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hcomm_y p
          rw [hcomm_eq, inv_pow, hxy, inv_mul_cancel, one_mul] at hexp
          by_cases hp2 : p = 2
          · subst hp2
            have hsq : (x⁻¹ * y) ^ 2 = c⁻¹ := by simpa using hexp
            have h4 : (x⁻¹ * y) ^ (2 ^ 2) = 1 := by
              calc (x⁻¹ * y) ^ (2 ^ 2) = ((x⁻¹ * y) ^ 2) ^ 2 := by rw [← pow_mul]; rfl
                _ = (c⁻¹) ^ 2 := by rw [hsq]
                _ = (c ^ 2)⁻¹ := inv_pow c 2
                _ = 1 := by rw [hc_pow, inv_one]
            have hxy_cent : x⁻¹ * y ∈ Subgroup.center G :=
              hΩ (Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top _) h4)
            have hcomm_xy : x * y = y * x := by
              have h1 : (x⁻¹ * y) * x = x * (x⁻¹ * y) :=
                (Subgroup.mem_center_iff.mp hxy_cent x).symm
              calc x * y = x * (x * (x⁻¹ * y)) := by group
                _ = x * ((x⁻¹ * y) * x) := by rw [h1]
                _ = y * x := by group
            have hcomm_inv : Commute x⁻¹ y := by
              change x⁻¹ * y = y * x⁻¹
              calc x⁻¹ * y = x⁻¹ * (y * x) * x⁻¹ := by group
                _ = x⁻¹ * (x * y) * x⁻¹ := by rw [← hcomm_xy]
                _ = y * x⁻¹ := by group
            rw [hcomm_inv.mul_pow, inv_pow, hxy, inv_mul_cancel]
          · have h2lt : 2 < p := by
              have h2le : 2 ≤ p := hp.out.two_le
              omega
            rcases hp.out.dvd_choose_self (by decide) h2lt with ⟨m, hm⟩
            rw [hexp, hm, pow_mul, inv_pow, hc_pow, inv_one, one_pow]

/-- Laffey (1974), Lemma 1: if `G` is a finite `p`-group with `Ω_{s₀}(G) ≤ Z(G)` (where `s₀ = 2`
for `p = 2` and `s₀ = 1` for `p > 2`), then `x ^ p = y ^ p` implies `(x⁻¹ * y) ^ p = 1`. -/
theorem pow_prime_inv_mul_eq_one_of_ohm_le_center
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G)
    {x y : G} (hxy : x ^ p = y ^ p) :
    (x⁻¹ * y) ^ p = 1 :=
  pow_prime_inv_mul_eq_one_aux (Nat.card G) G rfl hG hΩ hxy

/-- If `G` is a finite `p`-group with `Ω_s(G) ≤ Z(G)` and `2 < p ^ s`, then `x ^ p = y ^ p`
implies `(x⁻¹ * y) ^ p = 1`. -/
theorem pow_prime_inv_mul_eq_one_of_ohm_le_center_of_two_lt
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    {s : ℕ} (hs : 2 < p ^ s) (hΩ : (⊤ : Subgroup G).ohm p s ≤ Subgroup.center G)
    {x y : G} (hxy : x ^ p = y ^ p) :
    (x⁻¹ * y) ^ p = 1 :=
  pow_prime_inv_mul_eq_one_of_ohm_le_center hG (top_ohm_minExp_le_center_of_two_lt hs hΩ) hxy

/-- Quotient heredity (Laffey 1974): if `G` is a finite `p`-group with `Ω_{s₀}(G) ≤ Z(G)`,
then the quotient `G ⧸ Ω₁(G)` also satisfies `Ω_{s₀}(G ⧸ Ω₁(G)) ≤ Z(G ⧸ Ω₁(G))`. -/
theorem ohm_quotient_ohm_one_le_center
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G) :
    (⊤ : Subgroup (G ⧸ (⊤ : Subgroup G).ohm p 1)).ohm p (if p = 2 then 2 else 1) ≤
      Subgroup.center (G ⧸ (⊤ : Subgroup G).ohm p 1) := by
  set Ω₁ : Subgroup G := (⊤ : Subgroup G).ohm p 1
  have hΩ₁ : Ω₁ ≤ Subgroup.center G := top_ohm_one_le_center hΩ
  rw [Subgroup.ohm_le_iff]
  intro q _ hq
  rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro r
  rcases QuotientGroup.mk_surjective r with ⟨y, rfl⟩
  have hxp_cent : x ^ p ∈ Subgroup.center G := by
    by_cases hp2 : p = 2
    · subst hp2
      have hq4 : (QuotientGroup.mk' Ω₁) (x ^ 4) = 1 := by
        simpa [map_pow] using hq
      have hx4_mem : x ^ 4 ∈ Ω₁ := by
        rwa [← QuotientGroup.ker_mk' Ω₁, MonoidHom.mem_ker]
      have hx4_sq : (x ^ 4) ^ 2 = 1 :=
        (mem_top_ohm_one_iff_pow_eq_one hΩ₁ (x ^ 4)).mp hx4_mem
      have hx2_4 : (x ^ 2) ^ (2 ^ 2) = 1 := by
        calc (x ^ 2) ^ (2 ^ 2) = (x ^ 4) ^ 2 := by rw [← pow_mul, ← pow_mul]; rfl
          _ = 1 := hx4_sq
      exact hΩ (Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top _) hx2_4)
    · have hqp : (QuotientGroup.mk' Ω₁) (x ^ p) = 1 := by
        simpa [hp2, map_pow] using hq
      have hxp_mem : x ^ p ∈ Ω₁ := by
        rwa [← QuotientGroup.ker_mk' Ω₁, MonoidHom.mem_ker]
      exact hΩ₁ hxp_mem
  have hconj_pow : x ^ p = (y * x * y⁻¹) ^ p := by
    rw [conj_pow, Subgroup.mem_center_iff.mp hxp_cent y, mul_inv_cancel_right]
  have hcomm_pow : (x⁻¹ * (y * x * y⁻¹)) ^ p = 1 :=
    pow_prime_inv_mul_eq_one_of_ohm_le_center hG hΩ hconj_pow
  have hcomm_mem : x⁻¹ * (y * x * y⁻¹) ∈ Ω₁ :=
    (mem_top_ohm_one_iff_pow_eq_one hΩ₁ _).mpr hcomm_pow
  have hmk : (QuotientGroup.mk' Ω₁) (x⁻¹ * (y * x * y⁻¹)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hcomm_mem
  change (QuotientGroup.mk' Ω₁ y) * (QuotientGroup.mk' Ω₁ x) =
    (QuotientGroup.mk' Ω₁ x) * (QuotientGroup.mk' Ω₁ y)
  simp only [map_mul, map_inv] at hmk
  calc (QuotientGroup.mk' Ω₁ y) * (QuotientGroup.mk' Ω₁ x)
      = (QuotientGroup.mk' Ω₁ x) *
          ((QuotientGroup.mk' Ω₁ x)⁻¹ *
            ((QuotientGroup.mk' Ω₁ y) * (QuotientGroup.mk' Ω₁ x) *
              (QuotientGroup.mk' Ω₁ y)⁻¹)) *
          (QuotientGroup.mk' Ω₁ y) := by group
    _ = (QuotientGroup.mk' Ω₁ x) * 1 * (QuotientGroup.mk' Ω₁ y) := by rw [hmk]
    _ = (QuotientGroup.mk' Ω₁ x) * (QuotientGroup.mk' Ω₁ y) := by rw [mul_one]

private lemma mem_top_ohm_iff_pow_eq_one_aux {p : ℕ} [Fact p.Prime] :
    ∀ i : ℕ, ∀ (G : Type u) [Group G] [Finite G], IsPGroup p G →
      (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G →
      ∀ x : G, x ∈ (⊤ : Subgroup G).ohm p i ↔ x ^ (p ^ i) = 1 := by
  intro i
  induction i with
  | zero =>
    intro G _ _ _ _ x
    simp [Subgroup.ohm_zero_right]
  | succ i ih =>
    intro G _ _ hG hΩ x
    constructor
    · intro hx
      set Ω₁ : Subgroup G := (⊤ : Subgroup G).ohm p 1
      have hΩ₁ : Ω₁ ≤ Subgroup.center G := top_ohm_one_le_center hΩ
      set π : G →* G ⧸ Ω₁ := QuotientGroup.mk' Ω₁
      have hle : (⊤ : Subgroup G).ohm p (i + 1) ≤
          ((⊤ : Subgroup (G ⧸ Ω₁)).ohm p i).comap π := by
        rw [Subgroup.ohm_le_iff]
        intro g _ hg
        change π g ∈ (⊤ : Subgroup (G ⧸ Ω₁)).ohm p i
        refine Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top _) ?_
        rw [← map_pow]
        refine (QuotientGroup.eq_one_iff _).mpr ?_
        refine (mem_top_ohm_one_iff_pow_eq_one hΩ₁ _).mpr ?_
        rw [← pow_mul, ← pow_succ]
        exact hg
      have hπx : π x ∈ (⊤ : Subgroup (G ⧸ Ω₁)).ohm p i := hle hx
      have hπpow : (π x) ^ (p ^ i) = 1 :=
        (ih (G ⧸ Ω₁) (hG.to_quotient Ω₁) (ohm_quotient_ohm_one_le_center hG hΩ) (π x)).mp hπx
      rw [← map_pow] at hπpow
      have hxpi_mem : x ^ (p ^ i) ∈ Ω₁ := (QuotientGroup.eq_one_iff _).mp hπpow
      have hxp : (x ^ (p ^ i)) ^ p = 1 :=
        (mem_top_ohm_one_iff_pow_eq_one hΩ₁ _).mp hxpi_mem
      rwa [← pow_mul, ← pow_succ] at hxp
    · intro hpow
      exact Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top x) hpow

/-- Laffey (1974), Corollary 1: if `G` is a finite `p`-group with `Ω_{s₀}(G) ≤ Z(G)`, then for
every `i : ℕ`, `x ∈ Ω_i(G) ↔ x ^ (p ^ i) = 1`. -/
theorem mem_top_ohm_iff_pow_eq_one
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G)
    (i : ℕ) (x : G) :
    x ∈ (⊤ : Subgroup G).ohm p i ↔ x ^ (p ^ i) = 1 :=
  mem_top_ohm_iff_pow_eq_one_aux i G hG hΩ x

/-- If `G` is a finite `p`-group with `Ω_s(G) ≤ Z(G)` and `2 < p ^ s`, then for every `i : ℕ`,
`x ∈ Ω_i(G) ↔ x ^ (p ^ i) = 1`. -/
theorem mem_top_ohm_iff_pow_eq_one_of_two_lt
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    {s : ℕ} (hs : 2 < p ^ s) (hΩ : (⊤ : Subgroup G).ohm p s ≤ Subgroup.center G)
    (i : ℕ) (x : G) :
    x ∈ (⊤ : Subgroup G).ohm p i ↔ x ^ (p ^ i) = 1 :=
  mem_top_ohm_iff_pow_eq_one hG (top_ohm_minExp_le_center_of_two_lt hs hΩ) i x

private lemma comap_mk'_top_ohm_eq_succ
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G) (i : ℕ) :
    ((⊤ : Subgroup (G ⧸ (⊤ : Subgroup G).ohm p 1)).ohm p i).comap
        (QuotientGroup.mk' ((⊤ : Subgroup G).ohm p 1)) =
      (⊤ : Subgroup G).ohm p (i + 1) := by
  set Ω₁ : Subgroup G := (⊤ : Subgroup G).ohm p 1
  have hΩ₁ : Ω₁ ≤ Subgroup.center G := top_ohm_one_le_center hΩ
  ext x
  simp only [Subgroup.mem_comap]
  rw [mem_top_ohm_iff_pow_eq_one (hG.to_quotient Ω₁) (ohm_quotient_ohm_one_le_center hG hΩ),
    mem_top_ohm_iff_pow_eq_one hG hΩ, ← map_pow, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, mem_top_ohm_one_iff_pow_eq_one hΩ₁, ← pow_mul, ← pow_succ]

private lemma commutator_mem_top_ohm_of_mem_succ {p : ℕ} [Fact p.Prime] :
    ∀ i : ℕ, ∀ (G : Type u) [Group G] [Finite G], IsPGroup p G →
      (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G →
      ∀ {x : G}, x ∈ (⊤ : Subgroup G).ohm p (i + 1) → ∀ y : G,
        x * y * x⁻¹ * y⁻¹ ∈ (⊤ : Subgroup G).ohm p i := by
  intro i
  induction i with
  | zero =>
    intro G _ _ _ hΩ x hx y
    rw [Subgroup.ohm_zero_right, Subgroup.mem_bot]
    have hcomm : x * y = y * x :=
      (Subgroup.mem_center_iff.mp (top_ohm_one_le_center hΩ hx) y).symm
    rw [hcomm]; group
  | succ i ih =>
    intro G _ _ hG hΩ x hx y
    set Ω₁ : Subgroup G := (⊤ : Subgroup G).ohm p 1
    set π : G →* G ⧸ Ω₁ := QuotientGroup.mk' Ω₁
    have hcomap := comap_mk'_top_ohm_eq_succ hG hΩ
    have hπx : π x ∈ (⊤ : Subgroup (G ⧸ Ω₁)).ohm p (i + 1) := by
      have : x ∈ ((⊤ : Subgroup (G ⧸ Ω₁)).ohm p (i + 1)).comap π := by
        rwa [hcomap (i + 1)]
      exact this
    have hcomm := ih (G ⧸ Ω₁) (hG.to_quotient Ω₁) (ohm_quotient_ohm_one_le_center hG hΩ) hπx (π y)
    have hmem : x * y * x⁻¹ * y⁻¹ ∈ ((⊤ : Subgroup (G ⧸ Ω₁)).ohm p i).comap π := by
      change π (x * y * x⁻¹ * y⁻¹) ∈ (⊤ : Subgroup (G ⧸ Ω₁)).ohm p i
      simpa [map_mul, map_inv] using hcomm
    rwa [hcomap i] at hmem

/-- If `G` is a finite `p`-group with `Ω_{s₀}(G) ≤ Z(G)`, then every consecutive ohm quotient
`Ω_{i+1}(G) ⧸ Ω_i(G)` is commutative. -/
theorem isMulCommutative_quotient_ohm_succ
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G) (i : ℕ) :
    IsMulCommutative
      (↥((⊤ : Subgroup G).ohm p (i + 1)) ⧸
        ((⊤ : Subgroup G).ohm p i).subgroupOf ((⊤ : Subgroup G).ohm p (i + 1))) := by
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  rcases QuotientGroup.mk_surjective a with ⟨x, rfl⟩
  rcases QuotientGroup.mk_surjective b with ⟨y, rfl⟩
  change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
  rw [QuotientGroup.eq]
  change ((x * y)⁻¹ * (y * x) : ↥((⊤ : Subgroup G).ohm p (i + 1))).val ∈ (⊤ : Subgroup G).ohm p i
  have hcomm := commutator_mem_top_ohm_of_mem_succ i G hG hΩ
    (((⊤ : Subgroup G).ohm p (i + 1)).inv_mem y.property) x.val⁻¹
  have heq : y.val⁻¹ * x.val⁻¹ * (y.val⁻¹)⁻¹ * (x.val⁻¹)⁻¹ =
      ((x * y)⁻¹ * (y * x) : ↥((⊤ : Subgroup G).ohm p (i + 1))).val := by
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
    group
  rwa [← heq]

/-- If `G` is a finite `p`-group with `Ω_{s₀}(G) ≤ Z(G)`, then every element of the consecutive
ohm quotient `Ω_{i+1}(G) ⧸ Ω_i(G)` has `p`-th power equal to `1`. -/
theorem quotient_ohm_succ_pow_prime_eq_one
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G) (i : ℕ)
    (q : ↥((⊤ : Subgroup G).ohm p (i + 1)) ⧸
      ((⊤ : Subgroup G).ohm p i).subgroupOf ((⊤ : Subgroup G).ohm p (i + 1))) :
    q ^ p = 1 := by
  rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
  change (QuotientGroup.mk' _ x) ^ p = 1
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  change (x ^ p : ↥((⊤ : Subgroup G).ohm p (i + 1))).val ∈ (⊤ : Subgroup G).ohm p i
  rw [SubmonoidClass.coe_pow, mem_top_ohm_iff_pow_eq_one hG hΩ]
  rw [← pow_mul, ← pow_succ']
  exact (mem_top_ohm_iff_pow_eq_one hG hΩ (i + 1) x.val).mp x.property

/-- If `G` is a finite `p`-group with `Ω_{s₀}(G) ≤ Z(G)`, then the Frattini subgroup of
`Ω_{i+1}(G)` is contained in `Ω_i(G)`. -/
theorem frattini_ohm_succ_le_ohm
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G) (i : ℕ) :
    frattini ↥((⊤ : Subgroup G).ohm p (i + 1)) ≤
      ((⊤ : Subgroup G).ohm p i).subgroupOf ((⊤ : Subgroup G).ohm p (i + 1)) :=
  (frattini_le_iff (hG.to_subgroup _)).mpr
    ⟨isMulCommutative_quotient_ohm_succ hG hΩ i, quotient_ohm_succ_pow_prime_eq_one hG hΩ i⟩

/-- If `G` is a finite `p`-group with `Ω_{s₀}(G) ≤ Z(G)`, then
`|G ⧸ Φ(G)| ≤ |Ω₁(G)|`. -/
theorem natCard_quotient_frattini_le_natCard_ohm_one
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G) :
    Nat.card (G ⧸ frattini G) ≤ Nat.card ↥((⊤ : Subgroup G).ohm p 1) := by
  set Ω₁ : Subgroup G := (⊤ : Subgroup G).ohm p 1
  have hΩ₁ : Ω₁ ≤ Subgroup.center G := top_ohm_one_le_center hΩ
  let f : G → ↥(frattini G) := fun x ↦
    ⟨x ^ p, top_agemo_one_le_frattini hG
      (by simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) (H := ⊤) (Subgroup.mem_top x))⟩
  have hresp : ∀ a b : G, (QuotientGroup.leftRel Ω₁) a b → f a = f b := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have hcomm : Commute a (a⁻¹ * b) := (Subgroup.mem_center_iff.mp (hΩ₁ hab) a)
    have hpow : (a⁻¹ * b) ^ p = 1 := (mem_top_ohm_one_iff_pow_eq_one hΩ₁ _).mp hab
    apply Subtype.ext
    change a ^ p = b ^ p
    calc a ^ p = a ^ p * (a⁻¹ * b) ^ p := by rw [hpow, mul_one]
      _ = (a * (a⁻¹ * b)) ^ p := (hcomm.mul_pow p).symm
      _ = b ^ p := by rw [mul_inv_cancel_left]
  let fbar : G ⧸ Ω₁ → ↥(frattini G) := Quotient.lift f hresp
  have hfbar_inj : Function.Injective fbar := by
    intro q₁ q₂ hEq
    rcases QuotientGroup.mk_surjective q₁ with ⟨x, rfl⟩
    rcases QuotientGroup.mk_surjective q₂ with ⟨y, rfl⟩
    have hxy : x ^ p = y ^ p := congrArg Subtype.val hEq
    have hpow : (x⁻¹ * y) ^ p = 1 := pow_prime_inv_mul_eq_one_of_ohm_le_center hG hΩ hxy
    exact QuotientGroup.eq.mpr ((mem_top_ohm_one_iff_pow_eq_one hΩ₁ _).mpr hpow)
  have hle : Nat.card (G ⧸ Ω₁) ≤ Nat.card ↥(frattini G) :=
    Nat.card_le_card_of_injective fbar hfbar_inj
  have hmul₁ := Subgroup.card_eq_card_quotient_mul_card_subgroup Ω₁
  have hmul₂ := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G)
  have hpos : 0 < Nat.card ↥(frattini G) := Nat.card_pos
  have hprod : Nat.card (G ⧸ frattini G) * Nat.card ↥(frattini G) ≤
      Nat.card ↥Ω₁ * Nat.card ↥(frattini G) := by
    calc Nat.card (G ⧸ frattini G) * Nat.card ↥(frattini G) = Nat.card G := hmul₂.symm
      _ = Nat.card (G ⧸ Ω₁) * Nat.card ↥Ω₁ := hmul₁
      _ ≤ Nat.card ↥(frattini G) * Nat.card ↥Ω₁ := Nat.mul_le_mul_right _ hle
      _ = Nat.card ↥Ω₁ * Nat.card ↥(frattini G) := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hprod hpos

private lemma natCard_eq_pow_rank_of_isElemAbelian {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G] (hG : IsPGroup p G) {E : Subgroup G} (hE : E.IsElemAbelian p) :
    Nat.card ↥E = p ^ Group.rank ↥E := by
  have hfratt : frattini ↥E = ⊥ :=
    (frattini_eq_bot_iff (hG.to_subgroup E)).mpr
      ⟨hE.1, fun x ↦ Subtype.ext (hE.2 x.val x.property)⟩
  have hcard := natCard_quotient_frattini_eq_pow_rank (hG.to_subgroup E)
  have hq : Nat.card (↥E ⧸ frattini ↥E) = Nat.card ↥E := by
    rw [hfratt]
    exact Nat.card_congr (QuotientGroup.quotientBot.toEquiv)
  rwa [hq] at hcard

/-- Laffey (1974), Corollary 2: if `G` is a finite `p`-group with `Ω_{s₀}(G) ≤ Z(G)`, then
`Group.rank G ≤ Group.rank ↥((⊤ : Subgroup G).ohm p 1)`. -/
theorem rank_le_rank_ohm_one
    {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G) :
    Group.rank G ≤ Group.rank ↥((⊤ : Subgroup G).ohm p 1) := by
  set Ω₁ : Subgroup G := (⊤ : Subgroup G).ohm p 1
  have hΩ₁ : Ω₁ ≤ Subgroup.center G := top_ohm_one_le_center hΩ
  have hElem : Ω₁.IsElemAbelian p :=
    ⟨⟨⟨fun a b ↦ Subtype.ext ((Subgroup.mem_center_iff.mp (hΩ₁ a.property) b.val).symm)⟩⟩,
      fun x hx ↦ (mem_top_ohm_one_iff_pow_eq_one hΩ₁ x).mp hx⟩
  have hle := natCard_quotient_frattini_le_natCard_ohm_one hG hΩ
  rw [hG.natCard_quotient_frattini_eq_pow_rank,
    natCard_eq_pow_rank_of_isElemAbelian hG hElem] at hle
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle

/-- If `G` is a finite `p`-group with `Ω_s(G) ≤ Z(G)` and `2 < p ^ s`, then
`Group.rank G ≤ Group.rank ↥((⊤ : Subgroup G).ohm p 1)`. -/
theorem rank_le_rank_ohm_one_of_two_lt
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    {s : ℕ} (hs : 2 < p ^ s) (hΩ : (⊤ : Subgroup G).ohm p s ≤ Subgroup.center G) :
    Group.rank G ≤ Group.rank ↥((⊤ : Subgroup G).ohm p 1) :=
  rank_le_rank_ohm_one hG (top_ohm_minExp_le_center_of_two_lt hs hΩ)

/-! ### Part 2: Laffey (1980) Index Bound for Central Ohm Subgroups -/

private lemma natCard_top_ohm_succ_le
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G) (i : ℕ) :
    Nat.card ↥((⊤ : Subgroup G).ohm p (i + 1)) ≤
      Nat.card ↥((⊤ : Subgroup G).ohm p i) * Nat.card ↥((⊤ : Subgroup G).ohm p 1) := by
  set Ωᵢ : Subgroup G := (⊤ : Subgroup G).ohm p i
  set Ωₛ : Subgroup G := (⊤ : Subgroup G).ohm p (i + 1)
  have hle : Ωᵢ ≤ Ωₛ := Subgroup.ohm_le_succ i
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Ωᵢ.subgroupOf Ωₛ)
  have hsub : Nat.card ↥(Ωᵢ.subgroupOf Ωₛ) = Nat.card ↥Ωᵢ := natCard_subgroupOf_eq hle
  have hfratt_le : frattini ↥Ωₛ ≤ Ωᵢ.subgroupOf Ωₛ := frattini_ohm_succ_le_ohm hG hΩ i
  have hq_le : Nat.card (↥Ωₛ ⧸ Ωᵢ.subgroupOf Ωₛ) ≤ Nat.card (↥Ωₛ ⧸ frattini ↥Ωₛ) := by
    let π : ↥Ωₛ ⧸ frattini ↥Ωₛ →* ↥Ωₛ ⧸ Ωᵢ.subgroupOf Ωₛ :=
      QuotientGroup.lift (frattini ↥Ωₛ) (QuotientGroup.mk' (Ωᵢ.subgroupOf Ωₛ))
        (fun x hx ↦ (QuotientGroup.eq_one_iff x).mpr (hfratt_le hx))
    refine Nat.card_le_card_of_surjective π fun q ↦ ?_
    rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hfratt_ohm := natCard_quotient_frattini_le_natCard_ohm_one (hG.to_subgroup Ωₛ)
    (top_ohm_le_center_subgroup hΩ Ωₛ)
  have hohm_le : Nat.card ↥((⊤ : Subgroup ↥Ωₛ).ohm p 1) ≤
      Nat.card ↥((⊤ : Subgroup G).ohm p 1) := by
    rw [← natCard_map_subtype]
    have hmap : ((⊤ : Subgroup ↥Ωₛ).ohm p 1).map Ωₛ.subtype ≤ (⊤ : Subgroup G).ohm p 1 :=
      (Subgroup.map_ohm_le Ωₛ.subtype).trans (Subgroup.ohm_mono le_top)
    exact Nat.card_le_card_of_injective (Subgroup.inclusion hmap)
      (Subgroup.inclusion_injective hmap)
  calc Nat.card ↥Ωₛ = Nat.card (↥Ωₛ ⧸ Ωᵢ.subgroupOf Ωₛ) * Nat.card ↥(Ωᵢ.subgroupOf Ωₛ) := hmul
    _ = Nat.card (↥Ωₛ ⧸ Ωᵢ.subgroupOf Ωₛ) * Nat.card ↥Ωᵢ := by rw [hsub]
    _ ≤ Nat.card (↥Ωₛ ⧸ frattini ↥Ωₛ) * Nat.card ↥Ωᵢ := Nat.mul_le_mul_right _ hq_le
    _ ≤ Nat.card ↥((⊤ : Subgroup ↥Ωₛ).ohm p 1) * Nat.card ↥Ωᵢ :=
      Nat.mul_le_mul_right _ hfratt_ohm
    _ ≤ Nat.card ↥((⊤ : Subgroup G).ohm p 1) * Nat.card ↥Ωᵢ :=
      Nat.mul_le_mul_right _ hohm_le
    _ = Nat.card ↥Ωᵢ * Nat.card ↥((⊤ : Subgroup G).ohm p 1) := mul_comm _ _

private lemma natCard_top_ohm_add_le
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    (hΩ : (⊤ : Subgroup G).ohm p (if p = 2 then 2 else 1) ≤ Subgroup.center G) (s k : ℕ) :
    Nat.card ↥((⊤ : Subgroup G).ohm p (s + k)) ≤
      Nat.card ↥((⊤ : Subgroup G).ohm p s) * Nat.card ↥((⊤ : Subgroup G).ohm p 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc Nat.card ↥((⊤ : Subgroup G).ohm p (s + (k + 1)))
        = Nat.card ↥((⊤ : Subgroup G).ohm p ((s + k) + 1)) := by rw [add_assoc]
      _ ≤ Nat.card ↥((⊤ : Subgroup G).ohm p (s + k)) *
            Nat.card ↥((⊤ : Subgroup G).ohm p 1) := natCard_top_ohm_succ_le hG hΩ (s + k)
      _ ≤ (Nat.card ↥((⊤ : Subgroup G).ohm p s) *
            Nat.card ↥((⊤ : Subgroup G).ohm p 1) ^ k) *
            Nat.card ↥((⊤ : Subgroup G).ohm p 1) := Nat.mul_le_mul_right _ ih
      _ = Nat.card ↥((⊤ : Subgroup G).ohm p s) *
            Nat.card ↥((⊤ : Subgroup G).ohm p 1) ^ (k + 1) := by rw [pow_succ, mul_assoc]

/-- Laffey (1980), Lemma 1 (multiplication form): if `G` is a finite `p`-group with
`Monoid.exponent G ∣ p ^ e`, `2 < p ^ s`, and `Ω_s(G) ≤ Z(G)`, then
`|G| ≤ |Ω_s(G)| * |Ω₁(G)| ^ (e - s)`. -/
theorem natCard_le_natCard_ohm_mul_pow
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    {e s : ℕ} (hexp : Monoid.exponent G ∣ p ^ e) (hs : 2 < p ^ s)
    (hΩ : (⊤ : Subgroup G).ohm p s ≤ Subgroup.center G) :
    Nat.card G ≤
      Nat.card ↥((⊤ : Subgroup G).ohm p s) * Nat.card ↥((⊤ : Subgroup G).ohm p 1) ^ (e - s) := by
  have hΩ₀ := top_ohm_minExp_le_center_of_two_lt hs hΩ
  have hohm_e : (⊤ : Subgroup G).ohm p e = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hpow : x ^ (p ^ e) = 1 :=
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp) x
    exact Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top x) hpow
  by_cases hes : e ≤ s
  · have hohm_s : (⊤ : Subgroup G).ohm p s = ⊤ :=
      eq_top_iff.mpr (le_trans (le_of_eq hohm_e.symm) (Subgroup.ohm_le_ohm_of_le hes))
    rw [Nat.sub_eq_zero_of_le hes, pow_zero, mul_one, hohm_s]
    exact le_of_eq (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
  · have hse : s ≤ e := by omega
    have hbound := natCard_top_ohm_add_le hG hΩ₀ s (e - s)
    rw [Nat.add_sub_cancel' hse, hohm_e] at hbound
    have htop : Nat.card ↥(⊤ : Subgroup G) = Nat.card G :=
      Nat.card_congr Subgroup.topEquiv.toEquiv
    rwa [htop] at hbound

/-- Laffey (1980), Lemma 1 (index form): if `G` is a finite `p`-group with
`Monoid.exponent G ∣ p ^ e`, `2 < p ^ s`, and `Ω_s(G) ≤ Z(G)`, then
`|G| / |Ω_s(G)| ≤ |Ω₁(G)| ^ (e - s)`. -/
theorem natCard_div_natCard_ohm_le
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    {e s : ℕ} (hexp : Monoid.exponent G ∣ p ^ e) (hs : 2 < p ^ s)
    (hΩ : (⊤ : Subgroup G).ohm p s ≤ Subgroup.center G) :
    Nat.card G / Nat.card ↥((⊤ : Subgroup G).ohm p s) ≤
      Nat.card ↥((⊤ : Subgroup G).ohm p 1) ^ (e - s) :=
  Nat.div_le_of_le_mul (natCard_le_natCard_ohm_mul_pow hG hexp hs hΩ)

/-! ### Part 3: Laffey (1980) Theorem 1 (Maximal Normal Elementary Abelian Subgroups) -/

private lemma two_mul_natCard_quotient_centralizer_le
    {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    {A : Subgroup G} [A.Normal] (hAelem : A.IsElemAbelian p) {r m : ℕ}
    (hAcard : Nat.card ↥A = p ^ r)
    (hCcard : Nat.card (G ⧸ Subgroup.centralizer (A : Set G)) = p ^ m) :
    2 * m ≤ r * (r - 1) := by
  set C : Subgroup G := Subgroup.centralizer (A : Set G)
  have hker : (MulAut.conjNormal (H := A)).ker = C := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff, C]
    constructor
    · intro hg a ha
      have h1 : (MulAut.conjNormal g ⟨a, ha⟩ : ↥A).val = a := by
        simpa using congrArg (fun f : MulAut ↥A ↦ (f ⟨a, ha⟩).val) hg
      simp only [MulAut.conjNormal_apply] at h1
      calc a * g = (g * a * g⁻¹) * g := by rw [h1]
        _ = g * a := by group
    · intro hg
      ext ⟨a, ha⟩
      simp only [MulAut.conjNormal_apply, MulAut.one_apply]
      calc g * a * g⁻¹ = a * g * g⁻¹ := by rw [hg a ha]
        _ = a := by group
  have hCnorm : C.Normal := hker ▸ (MulAut.conjNormal (H := A)).normal_ker
  have hdvd : Nat.card (G ⧸ C) ∣ Nat.card (MulAut ↥A) := by
    let φ : G ⧸ C →* MulAut ↥A :=
      QuotientGroup.lift C (MulAut.conjNormal (H := A)) (fun g hg ↦ hker.symm ▸ hg)
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, ← hker]
      exact hq
    have heq : Nat.card (G ⧸ C) = Nat.card ↥φ.range :=
      Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
        ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h),
          fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)
    rw [heq]
    exact Subgroup.card_subgroup_dvd_card φ.range
  rw [hCcard] at hdvd
  have hm_le : m ≤ (Nat.card (MulAut ↥A)).factorization p :=
    (hp.out.pow_dvd_iff_le_factorization (Nat.card_pos (α := MulAut ↥A)).ne').mp hdvd
  have hrank : Group.rank ↥A = r := by
    have h1 := natCard_eq_pow_rank_of_isElemAbelian hG hAelem
    rw [hAcard] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  have hall := two_mul_factorization_mulAut_le (hG.to_subgroup A) hAcard
  rw [hrank, show 2 * r - r - 1 = r - 1 by omega] at hall
  omega

private lemma natCard_monoidHom_elemAbelian_two_le {Q A : Type u} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) [IsMulCommutative Q] (hQ2 : ∀ q : Q, q ^ 2 = 1)
    {t : ℕ} (hQcard : Nat.card Q = 2 ^ t) [CommGroup A] [Finite A] :
    Nat.card (Q →* A) ≤ Nat.card A ^ t := by
  have hfratt : frattini Q = ⊥ := (frattini_eq_bot_iff hQ).mpr ⟨inferInstance, hQ2⟩
  have hrank : Group.rank Q = t := by
    have h1 := hQ.natCard_quotient_frattini_eq_pow_rank
    have hq : Nat.card (Q ⧸ frattini Q) = Nat.card Q := by
      rw [hfratt]; exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
    rw [hq, hQcard] at h1
    exact (Nat.pow_right_injective (by decide) h1).symm
  rcases hQ.nonempty_quotient_frattini_mulEquiv with ⟨e₁⟩
  have eQ : Q ≃* Multiplicative (Fin t → ZMod 2) := by
    have e₀ : Q ⧸ frattini Q ≃* Q :=
      (QuotientGroup.quotientMulEquivOfEq hfratt).trans QuotientGroup.quotientBot
    exact e₀.symm.trans (hrank ▸ e₁)
  let eval : (Q →* A) → (Fin t → A) :=
    fun f i ↦ f (eQ.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2))))
  have heval_inj : Function.Injective eval := by
    intro f g hfg
    ext x
    have hcomp : ∀ v : Fin t → ZMod 2,
        (f.comp eQ.symm.toMonoidHom) (Multiplicative.ofAdd v) =
          (g.comp eQ.symm.toMonoidHom) (Multiplicative.ofAdd v) := by
      intro v
      have hv : v = ∑ i : Fin t, (v i).val • Pi.single i (1 : ZMod 2) := by
        ext j
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      have hof : Multiplicative.ofAdd v =
          ∏ i : Fin t, Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)) ^ (v i).val := by
        conv_lhs => rw [hv]
        rw [ofAdd_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [ofAdd_nsmul]
      rw [hof, map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, map_pow]
      exact congrArg (· ^ (v i).val) (congrFun hfg i)
    simpa using hcomp (Multiplicative.toAdd (eQ x))
  calc Nat.card (Q →* A) ≤ Nat.card (Fin t → A) := Nat.card_le_card_of_injective eval heval_inj
    _ = Nat.card A ^ t := by rw [Nat.card_fun, Nat.card_fin]

/-- Laffey (1980), Theorem 1 (odd prime case): if `G` is a finite `p`-group (`p > 2`) of order
`p ^ n` and exponent `p ^ e`, and `A` is a maximal normal elementary abelian subgroup of `G` of
order `p ^ r`, then `2 * n ≤ r * (r - 1) + 2 * e * r`. -/
theorem two_mul_le_of_maximal_normal_elemAbelian_odd
    {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    {n e r : ℕ} (hcard : Nat.card G = p ^ n) (hexp : Monoid.exponent G = p ^ e)
    {A : Subgroup G}
    (hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian p) A)
    (hAcard : Nat.card ↥A = p ^ r) :
    2 * n ≤ r * (r - 1) + 2 * e * r := by
  rcases Nat.eq_zero_or_pos e with rfl | he_pos
  · have hn0 : n = 0 :=
      eq_zero_of_natCard_eq_pow_of_exponent_eq_one hcard (by simpa using hexp)
    omega
  · have hAnorm : A.Normal := hmax.prop.1
    have hAelem : A.IsElemAbelian p := hmax.prop.2
    have hmax_exp : Maximal
        (fun H : Subgroup G ↦ H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H ∣ p ^ 1) A := by
      refine ⟨⟨hAnorm, hAelem.1, ?_⟩, fun H hH hAH ↦ ?_⟩
      · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one, pow_one]
        exact fun x ↦ Subtype.ext (hAelem.2 x.val x.property)
      · refine hmax.le_of_ge ⟨hH.1, hH.2.1, fun x hx ↦ ?_⟩ hAH
        have := (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hH.2.2) ⟨x, hx⟩
        simpa using congrArg Subtype.val this
    set C : Subgroup G := Subgroup.centralizer (A : Set G)
    have hCohm : C.ohm p 1 = A :=
      ohm_centralizer_eq_of_maximal_normal_abelian_exponent_dvd hG (s := 1)
        (by simpa using hp2) hmax_exp
    have hCohm_map : ((⊤ : Subgroup ↥C).ohm p 1).map C.subtype = A := map_top_ohm_subtype hCohm
    have hCohm_cent : (⊤ : Subgroup ↥C).ohm p 1 ≤ Subgroup.center ↥C :=
      top_ohm_le_center_of_ohm_centralizer_eq hCohm
    have hCohm_card : Nat.card ↥((⊤ : Subgroup ↥C).ohm p 1) = p ^ r := by
      rw [← natCard_map_subtype, hCohm_map, hAcard]
    have hC_bound : Nat.card ↥C ≤ p ^ (e * r) := by
      have h1 := natCard_le_natCard_ohm_mul_pow (hG.to_subgroup C)
        (exponent_subgroup_dvd (by rw [hexp])) (by simpa using hp2) hCohm_cent
      rw [hCohm_card, ← pow_mul, ← pow_add] at h1
      have hre : r + r * (e - 1) = e * r := by
        calc r + r * (e - 1) = r * (1 + (e - 1)) := by ring
          _ = r * e := by rw [Nat.add_sub_cancel' he_pos]
          _ = e * r := mul_comm r e
      rwa [hre] at h1
    rcases IsPGroup.iff_card.mp (hG.to_subgroup C) with ⟨c, hc⟩
    rcases IsPGroup.iff_card.mp (hG.to_quotient C) with ⟨m, hm⟩
    have hnmc : n = m + c := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup C
      rw [hcard, hm, hc, ← pow_add] at hmul
      exact Nat.pow_right_injective hp.out.two_le hmul
    have hm_bound : 2 * m ≤ r * (r - 1) :=
      two_mul_natCard_quotient_centralizer_le hG hAelem hAcard hm
    have hc_bound : c ≤ e * r := by
      rw [hc] at hC_bound
      exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hC_bound
    rw [mul_assoc 2 e r]
    omega

private lemma natCard_quotient_centralizer_le_of_sq_mem
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {A B : Subgroup G} (hAB : A ≤ B) (hBnorm : B.Normal) [hBcomm : IsMulCommutative ↥B]
    (hAelem : A.IsElemAbelian 2) (hBohm1 : B.ohm 2 1 = A)
    (hsq_mem_A : ∀ {x : G}, x ∈ B → x ^ 2 ∈ A)
    {r t : ℕ} (hAcard : Nat.card ↥A = 2 ^ r)
    (ht : Nat.card (↥B ⧸ A.subgroupOf B) = 2 ^ t) :
    Nat.card (↥(Subgroup.centralizer (A : Set G)) ⧸
      (Subgroup.centralizer (B : Set G)).subgroupOf (Subgroup.centralizer (A : Set G))) ≤
        2 ^ (r * t) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set C : Subgroup G := Subgroup.centralizer (A : Set G)
  set D : Subgroup G := Subgroup.centralizer (B : Set G)
  have hBcomm_val : ∀ {x y : G}, x ∈ B → y ∈ B → x * y = y * x := fun {x y} hx hy ↦
    congrArg Subtype.val (hBcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hcomm_mem_A : ∀ {g b : G}, g ∈ C → b ∈ B → g * b * g⁻¹ * b⁻¹ ∈ A := by
    intro g b hg hb
    have hconjB : g * b * g⁻¹ ∈ B := hBnorm.conj_mem b hb g
    have hmemB : g * b * g⁻¹ * b⁻¹ ∈ B := B.mul_mem hconjB (B.inv_mem hb)
    rw [← hBohm1]
    refine Subgroup.mem_ohm_of_pow_eq_one hmemB ?_
    rw [pow_one]
    have hc : Commute (g * b * g⁻¹) b⁻¹ := hBcomm_val hconjB (B.inv_mem hb)
    rw [hc.mul_pow, conj_pow, inv_pow]
    have hb2A : b ^ 2 ∈ A := hsq_mem_A hb
    have hg_b2 : g * b ^ 2 * g⁻¹ = b ^ 2 := by
      calc g * b ^ 2 * g⁻¹ = b ^ 2 * g * g⁻¹ := by rw [hg (b ^ 2) hb2A]
        _ = b ^ 2 := by group
    rw [hg_b2, mul_inv_cancel]
  let _ : CommGroup ↥A := hAelem.commGroup
  let φB (g : ↥C) : ↥B →* ↥A :=
    { toFun := fun b ↦ ⟨g.val * b.val * g.val⁻¹ * b.val⁻¹, hcomm_mem_A g.property b.property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun b₁ b₂ ↦ by
        apply Subtype.ext
        have hc₂ : g.val * b₂.val * g.val⁻¹ ∈ B := hBnorm.conj_mem b₂.val b₂.property g.val
        have h2 : (g.val * b₂.val * g.val⁻¹ * b₂.val⁻¹) * b₁.val⁻¹ =
            b₁.val⁻¹ * (g.val * b₂.val * g.val⁻¹ * b₂.val⁻¹) :=
          hBcomm_val (B.mul_mem hc₂ (B.inv_mem b₂.property)) (B.inv_mem b₁.property)
        change g.val * (b₁.val * b₂.val) * g.val⁻¹ * (b₁.val * b₂.val)⁻¹ =
          (g.val * b₁.val * g.val⁻¹ * b₁.val⁻¹) * (g.val * b₂.val * g.val⁻¹ * b₂.val⁻¹)
        calc g.val * (b₁.val * b₂.val) * g.val⁻¹ * (b₁.val * b₂.val)⁻¹
            = (g.val * b₁.val * g.val⁻¹) *
                ((g.val * b₂.val * g.val⁻¹ * b₂.val⁻¹) * b₁.val⁻¹) := by group
          _ = (g.val * b₁.val * g.val⁻¹) *
                (b₁.val⁻¹ * (g.val * b₂.val * g.val⁻¹ * b₂.val⁻¹)) := by rw [h2]
          _ = (g.val * b₁.val * g.val⁻¹ * b₁.val⁻¹) *
                (g.val * b₂.val * g.val⁻¹ * b₂.val⁻¹) := by group }
  let φQ (g : ↥C) : (↥B ⧸ A.subgroupOf B) →* ↥A :=
    QuotientGroup.lift (A.subgroupOf B) (φB g) fun b hb ↦ by
      apply Subtype.ext
      change g.val * b.val * g.val⁻¹ * b.val⁻¹ = 1
      calc g.val * b.val * g.val⁻¹ * b.val⁻¹
          = b.val * g.val * g.val⁻¹ * b.val⁻¹ := by rw [g.property b.val hb]
        _ = 1 := by group
  let φ : ↥C →* ((↥B ⧸ A.subgroupOf B) →* ↥A) :=
    { toFun := φQ
      map_one' := by
        ext b
        change (1 : G) * b.val * (1 : G)⁻¹ * b.val⁻¹ = 1
        simp
      map_mul' := fun g₁ g₂ ↦ by
        ext b
        have hA2 : g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹ ∈ A := hcomm_mem_A g₂.property b.property
        have hA1 : g₁.val * b.val * g₁.val⁻¹ * b.val⁻¹ ∈ A := hcomm_mem_A g₁.property b.property
        have hconj2 : g₁.val * (g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹) * g₁.val⁻¹ =
            g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹ := by
          calc g₁.val * (g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹) * g₁.val⁻¹
              = (g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹) * g₁.val * g₁.val⁻¹ := by
                rw [g₁.property _ hA2]
            _ = g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹ := by group
        have hcomm12 : (g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹) *
              (g₁.val * b.val * g₁.val⁻¹ * b.val⁻¹) =
            (g₁.val * b.val * g₁.val⁻¹ * b.val⁻¹) *
              (g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹) :=
          hBcomm_val (hAB hA2) (hAB hA1)
        change (g₁.val * g₂.val) * b.val * (g₁.val * g₂.val)⁻¹ * b.val⁻¹ =
          (g₁.val * b.val * g₁.val⁻¹ * b.val⁻¹) * (g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹)
        calc (g₁.val * g₂.val) * b.val * (g₁.val * g₂.val)⁻¹ * b.val⁻¹
            = (g₁.val * (g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹) * g₁.val⁻¹) *
                (g₁.val * b.val * g₁.val⁻¹ * b.val⁻¹) := by group
          _ = (g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹) *
                (g₁.val * b.val * g₁.val⁻¹ * b.val⁻¹) := by rw [hconj2]
          _ = (g₁.val * b.val * g₁.val⁻¹ * b.val⁻¹) *
                (g₂.val * b.val * g₂.val⁻¹ * b.val⁻¹) := hcomm12 }
  have hφ_ker : φ.ker = D.subgroupOf C := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, D]
    constructor
    · intro hg b hb
      have h1 : g.val * b * g.val⁻¹ * b⁻¹ = 1 :=
        congrArg (fun f : (↥B ⧸ A.subgroupOf B) →* ↥A ↦ (f (QuotientGroup.mk ⟨b, hb⟩)).val) hg
      calc b * g.val = (g.val * b * g.val⁻¹ * b⁻¹)⁻¹ * (g.val * b) := by group
        _ = 1⁻¹ * (g.val * b) := by rw [h1]
        _ = g.val * b := by simp
    · intro hg
      ext b
      change g.val * b.val * g.val⁻¹ * b.val⁻¹ = 1
      calc g.val * b.val * g.val⁻¹ * b.val⁻¹
          = b.val * g.val * g.val⁻¹ * b.val⁻¹ := by rw [hg b.val b.property]
        _ = 1 := by group
  have hQcomm : IsMulCommutative (↥B ⧸ A.subgroupOf B) := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    rcases QuotientGroup.mk_surjective a with ⟨x, rfl⟩
    rcases QuotientGroup.mk_surjective b with ⟨y, rfl⟩
    exact congrArg QuotientGroup.mk (hBcomm.is_comm.comm x y)
  have hQ2 : ∀ q : ↥B ⧸ A.subgroupOf B, q ^ 2 = 1 := by
    intro q
    rcases QuotientGroup.mk_surjective q with ⟨b, rfl⟩
    change (QuotientGroup.mk' (A.subgroupOf B) b) ^ 2 = 1
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hsq_mem_A b.property
  have : (D.subgroupOf C).Normal := hφ_ker ▸ φ.normal_ker
  have : Finite ((↥B ⧸ A.subgroupOf B) →* ↥A) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  rw [← hφ_ker]
  have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  rw [heq]
  calc Nat.card ↥φ.range ≤ Nat.card ((↥B ⧸ A.subgroupOf B) →* ↥A) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ Nat.card ↥A ^ t :=
        natCard_monoidHom_elemAbelian_two_le
          ((hG.to_subgroup B).to_quotient (A.subgroupOf B)) hQ2 ht
    _ = 2 ^ (r * t) := by rw [hAcard, ← pow_mul]

/-- Laffey (1980), Theorem 1 (`p = 2` case): if `G` is a finite `2`-group of order `2 ^ n` and
exponent `2 ^ e`, and `A` is a maximal normal elementary abelian subgroup of `G` of order `2 ^ r`,
then `2 * n ≤ r * (3 * r - 1) + 2 * e * r`. -/
theorem two_mul_le_of_maximal_normal_elemAbelian_two
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {n e r : ℕ} (hcard : Nat.card G = 2 ^ n) (hexp : Monoid.exponent G = 2 ^ e)
    {A : Subgroup G}
    (hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian 2) A)
    (hAcard : Nat.card ↥A = 2 ^ r) :
    2 * n ≤ r * (3 * r - 1) + 2 * e * r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: Dispose of the low-exponent cases `e = 0` and `e = 1`.
  by_cases he0 : e = 0
  · subst he0
    have hn0 : n = 0 :=
      eq_zero_of_natCard_eq_pow_of_exponent_eq_one hcard (by simpa using hexp)
    omega
  · by_cases he1 : e = 1
    · subst he1
      have hsq : ∀ g : G, g ^ 2 = 1 := fun g ↦ by
        simpa [hexp] using Monoid.pow_exponent_eq_one g
      have hcomm : IsMulCommutative G := by
        refine ⟨⟨fun a b ↦ ?_⟩⟩
        have hinv : ∀ g : G, g⁻¹ = g := fun g ↦
          inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq g)
        calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
          _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
          _ = b * a := by rw [hinv b, hinv a]
      have htop_elem : (⊤ : Subgroup G).IsElemAbelian 2 :=
        ⟨inferInstance, fun x _ ↦ hsq x⟩
      have hAtop : A = ⊤ := eq_top_iff.mpr (hmax.le_of_ge ⟨inferInstance, htop_elem⟩ le_top)
      have hnr : n = r := by
        have h1 : 2 ^ n = 2 ^ r := by
          rw [← hcard, ← hAcard, hAtop]
          exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
        exact Nat.pow_right_injective (by decide) h1
      omega
    · -- Step 2: Choose a maximal normal abelian subgroup `B ≥ A` of exponent dividing `4`.
      have he2 : 2 ≤ e := by omega
      have hAnorm : A.Normal := hmax.prop.1
      have hAelem : A.IsElemAbelian 2 := hmax.prop.2
      let P : Subgroup G → Prop := fun H ↦
        H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H ∣ 2 ^ 2 ∧ A ≤ H
      have hAP : P A := by
        refine ⟨hAnorm, hAelem.1, ?_, le_rfl⟩
        rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
        intro x
        have hx2 : x ^ 2 = 1 := Subtype.ext (hAelem.2 x.val x.property)
        calc x ^ (2 ^ 2) = (x ^ 2) ^ 2 := by rw [← pow_mul]; rfl
          _ = 1 := by rw [hx2, one_pow]
      rcases Set.Finite.exists_le_maximal (Set.toFinite {H : Subgroup G | P H}) hAP with
        ⟨B, hAB, hBmaxP⟩
      have hBnorm : B.Normal := hBmaxP.prop.1
      have hBcomm : IsMulCommutative ↥B := hBmaxP.prop.2.1
      have hBexp : Monoid.exponent ↥B ∣ 2 ^ 2 := hBmaxP.prop.2.2.1
      have hBmax : Maximal
          (fun H : Subgroup G ↦ H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H ∣ 2 ^ 2) B :=
        ⟨⟨hBnorm, hBcomm, hBexp⟩, fun H hH hBH ↦
          hBmaxP.le_of_ge ⟨hH.1, hH.2.1, hH.2.2, hAB.trans hBH⟩ hBH⟩
      have hBcomm_val : ∀ {x y : G}, x ∈ B → y ∈ B → x * y = y * x := fun {x y} hx hy ↦
        congrArg Subtype.val (hBcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
      have hBpow4 : ∀ {x : G}, x ∈ B → x ^ 4 = 1 := fun {x} hx ↦ by
        have := (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hBexp) ⟨x, hx⟩
        simpa using congrArg Subtype.val this
      have hBohm1 : B.ohm 2 1 = A := by
        have hAle : A ≤ B.ohm 2 1 := fun a ha ↦
          Subgroup.mem_ohm_of_pow_eq_one (hAB ha) (by simpa using hAelem.2 a ha)
        have hElem : (B.ohm 2 1).IsElemAbelian 2 := by
          refine ⟨⟨⟨fun a b ↦ Subtype.ext (hBcomm_val (Subgroup.ohm_le_self a.property)
            (Subgroup.ohm_le_self b.property))⟩⟩, fun x hx ↦ ?_⟩
          rw [Subgroup.ohm_def] at hx
          refine Subgroup.closure_induction (p := fun y _ ↦ y ^ 2 = 1)
            (fun y hy ↦ by simpa using hy.2) (one_pow 2)
            (fun a b ha hb ha2 hb2 ↦ ?_)
            (fun a _ ha2 ↦ by rw [inv_pow, ha2, inv_one]) hx
          have haB : a ∈ B := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact ha)
          have hbB : b ∈ B := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact hb)
          have hc : Commute a b := hBcomm_val haB hbB
          rw [hc.mul_pow, ha2, hb2, one_mul]
        exact le_antisymm (hmax.le_of_ge ⟨Subgroup.ohm_normal, hElem⟩ hAle) hAle
      have hsq_mem_A : ∀ {x : G}, x ∈ B → x ^ 2 ∈ A := fun {x} hx ↦ by
        rw [← hBohm1]
        refine Subgroup.mem_ohm_of_pow_eq_one (B.pow_mem hx 2) ?_
        rw [pow_one, ← pow_mul]
        exact hBpow4 hx
      -- Step 3: Bound `|B / A| = 2 ^ t ≤ 2 ^ r` via the squaring endomorphism of `B`.
      let sqHom : ↥B →* ↥B :=
        { toFun := fun b ↦ b ^ 2
          map_one' := one_pow 2
          map_mul' := fun x y ↦ Commute.mul_pow (hBcomm.is_comm.comm x y) 2 }
      have hsq_ker : sqHom.ker = A.subgroupOf B := by
        ext b
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, sqHom, MonoidHom.coe_mk,
          OneHom.coe_mk]
        constructor
        · intro hb
          rw [← hBohm1]
          exact Subgroup.mem_ohm_of_pow_eq_one b.property
            (by simpa using congrArg Subtype.val hb)
        · intro hb
          exact Subtype.ext (by simpa using hAelem.2 b.val hb)
      have hsq_range : sqHom.range ≤ A.subgroupOf B := by
        rintro _ ⟨b, rfl⟩
        exact hsq_mem_A b.property
      have hBA_le : Nat.card (↥B ⧸ A.subgroupOf B) ≤ 2 ^ r := by
        rw [← hsq_ker]
        have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
        rw [heq]
        calc Nat.card ↥sqHom.range ≤ Nat.card ↥(A.subgroupOf B) :=
              Nat.card_le_card_of_injective (Subgroup.inclusion hsq_range)
                (Subgroup.inclusion_injective hsq_range)
          _ = Nat.card ↥A := natCard_subgroupOf_eq hAB
          _ = 2 ^ r := hAcard
      rcases IsPGroup.iff_card.mp ((hG.to_subgroup B).to_quotient (A.subgroupOf B)) with ⟨t, ht⟩
      have ht_le : t ≤ r := by
        rw [ht] at hBA_le
        exact (Nat.pow_le_pow_iff_right (by decide)).mp hBA_le
      have hBcard : Nat.card ↥B = 2 ^ (t + r) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf B)
        rw [ht, natCard_subgroupOf_eq hAB, hAcard, ← pow_add] at hmul
        exact hmul
      -- Step 4: Bound `[C_G(A) : C_G(B)]` via `Hom(B / A, A)` and `|C_G(B)|` via Alperin + Laffey.
      set C : Subgroup G := Subgroup.centralizer (A : Set G)
      set D : Subgroup G := Subgroup.centralizer (B : Set G)
      have hDC : D ≤ C := Subgroup.centralizer_le hAB
      have hBD : B ≤ D := fun b hb a ha ↦ hBcomm_val ha hb
      have hCD_bound : Nat.card (↥C ⧸ D.subgroupOf C) ≤ 2 ^ (r * t) :=
        natCard_quotient_centralizer_le_of_sq_mem hG hAB hBnorm hAelem hBohm1 hsq_mem_A hAcard ht
      have hDohm2 : D.ohm 2 2 = B :=
        ohm_centralizer_eq_of_maximal_normal_abelian_exponent_dvd hG (s := 2) (by decide) hBmax
      have hDohm2_map : ((⊤ : Subgroup ↥D).ohm 2 2).map D.subtype = B :=
        map_top_ohm_subtype hDohm2
      have hDohm2_cent : (⊤ : Subgroup ↥D).ohm 2 2 ≤ Subgroup.center ↥D :=
        top_ohm_le_center_of_ohm_centralizer_eq hDohm2
      have hDohm1_map : ((⊤ : Subgroup ↥D).ohm 2 1).map D.subtype = A := by
        rw [Subgroup.map_ohm_of_injective D.subtype_injective, Subgroup.map_top,
          Subgroup.range_subtype, ← hBohm1]
        refine le_antisymm ?_ (Subgroup.ohm_mono hBD)
        rw [Subgroup.ohm_le_iff]
        intro x hx hx2
        have hx2' : x ^ 2 = 1 := by simpa using hx2
        have hx4 : x ^ (2 ^ 2) = 1 := by
          calc x ^ (2 ^ 2) = (x ^ 2) ^ 2 := by rw [← pow_mul]; rfl
            _ = 1 := by rw [hx2', one_pow]
        have hxB : x ∈ B := hDohm2 ▸ Subgroup.mem_ohm_of_pow_eq_one hx hx4
        exact Subgroup.mem_ohm_of_pow_eq_one hxB hx2
      have hD_bound : Nat.card ↥D ≤ 2 ^ (t + r + r * (e - 2)) := by
        have h1 := natCard_le_natCard_ohm_mul_pow (hG.to_subgroup D)
          (exponent_subgroup_dvd (by rw [hexp])) (by decide) hDohm2_cent
        have h2card : Nat.card ↥((⊤ : Subgroup ↥D).ohm 2 2) = 2 ^ (t + r) := by
          rw [← natCard_map_subtype, hDohm2_map, hBcard]
        have h1card : Nat.card ↥((⊤ : Subgroup ↥D).ohm 2 1) = 2 ^ r := by
          rw [← natCard_map_subtype, hDohm1_map, hAcard]
        rw [h2card, h1card, ← pow_mul, ← pow_add] at h1
        exact h1
      -- Step 5: Combine the three exponent bounds along `G ≥ C_G(A) ≥ C_G(B) ≥ 1`.
      rcases IsPGroup.iff_card.mp (hG.to_quotient C) with ⟨m, hm⟩
      rcases IsPGroup.iff_card.mp ((hG.to_subgroup C).to_quotient (D.subgroupOf C)) with ⟨c, hc⟩
      rcases IsPGroup.iff_card.mp (hG.to_subgroup D) with ⟨d, hd⟩
      have hnmcd : n = m + c + d := by
        have hmul₁ := Subgroup.card_eq_card_quotient_mul_card_subgroup C
        have hmul₂ := Subgroup.card_eq_card_quotient_mul_card_subgroup (D.subgroupOf C)
        rw [natCard_subgroupOf_eq hDC, hc, hd, ← pow_add] at hmul₂
        rw [hcard, hm, hmul₂, ← pow_add, ← add_assoc] at hmul₁
        exact Nat.pow_right_injective (by decide) hmul₁
      have hm_bound : 2 * m ≤ r * (r - 1) :=
        two_mul_natCard_quotient_centralizer_le hG hAelem hAcard hm
      have hc_bound : c ≤ r * t := by
        rw [hc] at hCD_bound
        exact (Nat.pow_le_pow_iff_right (by decide)).mp hCD_bound
      have hd_bound : d ≤ t + r + r * (e - 2) := by
        rw [hd] at hD_bound
        exact (Nat.pow_le_pow_iff_right (by decide)).mp hD_bound
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · have ht0 : t = 0 := by omega
        subst ht0
        simp only [mul_zero, zero_mul, add_zero] at hm_bound hc_bound hd_bound ⊢
        omega
      · have hrt : r * t ≤ r * r := Nat.mul_le_mul_left r ht_le
        have h2n : 2 * n ≤ r * (r - 1) + 2 * (r * r) + 2 * (r + r + r * (e - 2)) := by
          omega
        have hring1 : r * (r - 1) + 2 * (r * r) = r * (3 * r - 1) := by
          have hsub : r - 1 + 2 * r = 3 * r - 1 := by omega
          calc r * (r - 1) + 2 * (r * r) = r * (r - 1 + 2 * r) := by ring
            _ = r * (3 * r - 1) := by rw [hsub]
        have hring2 : r + r + r * (e - 2) = e * r := by
          calc r + r + r * (e - 2) = r * (2 + (e - 2)) := by ring
            _ = r * e := by rw [Nat.add_sub_cancel' he2]
            _ = e * r := mul_comm r e
        rw [mul_assoc 2 e r]
        omega

end IsPGroup

end
