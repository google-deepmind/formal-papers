/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Data.Nat.Choose.Dvd
import PaperLib.GroupTheory.Commutator.HallPetrescu
import PaperLib.GroupTheory.PGroup.NormalAbelian

/-!
# Regular $p$-Groups and Philip Hall's Power–Torsion Criterion

Following Philip Hall (1934), Huppert (*Endliche Gruppen* I, Ch. III, §10), and
Fernández-Alcober (2001), a group $G$ is **$p$-regular** (`IsRegularPGroup p G`) for
$p \in \mathbb{N}$ if for all $x, y \in G$ there exists
$d \in \mho_1(p, [\langle x, y \rangle, \langle x, y \rangle])$ such that
$(x y)^p = x^p y^p d$. Regularity isolates the exact commutator-power obstruction separating
abelian power laws from nonabelian $p$-group arithmetic:

1. **Closure and functoriality**: every commutative group (and hence every subsingleton group) is
   $p$-regular, and $p$-regularity transfers backward along injective homomorphisms and forward
   along surjective homomorphisms, passing to all subgroups, quotients, and isomorphic groups.
2. **Small nilpotency class and order $\le p^p$ criteria**: for prime $p$, the Hall–Petrescu
   collection formula $x^p y^p = (x y)^p \prod_{k=2}^p c_k^{\binom{p}{k}}$ combined with
   $p \mid \binom{p}{k}$ ($2 \le k < p$) shows that every group $G$ with $\gamma_{p-1}(G) = \bot$
   — in particular every nilpotent group of nilpotency class $\mathrm{cl}(G) < p$, and every
   finite $p$-group of order $|G| \le p^p$ — is $p$-regular.
3. **Hall's power–torsion subgroup and exponent criterion**: in any finite $p$-group $G$ ($p$
   prime) satisfying `IsRegularPGroup p G`, strong induction on $|[H, H]|$ across subgroups
   $H \le G$ proves that $p$-torsion elements are closed under multiplication and commutators.
   Consequently $\Omega_1(p, H) = \{x \in H \mid x^p = 1\}$ without group closure, and whenever a
   subset $S \subseteq G$ of elements of order dividing $p$ generates $G$, every element of $G$
   satisfies $x^p = 1$ (so $\mathrm{exp}(G) = p$ when $G$ is nontrivial).
4. **Odd-prime Heisenberg witnesses and dihedral sharpness at $p = 2$**: for every odd prime
   $p \ge 3$, `TauCeti.HeisenbergGroup (ZMod p)` is a noncommutative regular $p$-group of order
   $p^3 \le p^p$ and exponent $p$; at $p = 2$, both `DihedralGroup 4` (of order $8 = 2^{2+1}$ with
   $\Omega_1(2, D_8) = \top$ yet $r^2 \neq 1$) and `TauCeti.HeisenbergGroup (ZMod 2)` fail to be
   $2$-regular, demonstrating sharpness of $|G| \le p^p$ and $p \ge 3$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Group.IsRegularPGroup`: Philip Hall's $p$-regularity predicate on groups.

## Main results

* `Group.isRegularPGroup_def`, `Group.isRegularPGroup_iff`: definitional and pointwise
  characterizations of `IsRegularPGroup`.
* `Group.IsRegularPGroup.of_isMulCommutative`, `Group.IsRegularPGroup.of_subsingleton`,
  `Group.IsRegularPGroup.of_injective`, `Group.IsRegularPGroup.of_surjective`,
  `Group.IsRegularPGroup.of_mulEquiv`, `Group.isRegularPGroup_congr`,
  `Group.IsRegularPGroup.subgroup`, `Group.IsRegularPGroup.quotient`: commutative base cases,
  functoriality, subgroup inheritance, and quotient inheritance.
* `Group.IsRegularPGroup.of_lowerCentralSeries_pred_eq_bot`,
  `Group.IsRegularPGroup.of_nilpotencyClass_lt`, `IsPGroup.isRegularPGroup_of_natCard_le_pow_self`:
  sufficient conditions for $p$-regularity from $\gamma_{p-1}(G) = \bot$, $\mathrm{cl}(G) < p$,
  and $|G| \le p^p$.
* `Group.IsRegularPGroup.mul_pow_prime_eq_one`,
  `Group.IsRegularPGroup.commutatorElement_pow_prime_eq_one`,
  `Group.IsRegularPGroup.mem_ohm_one_iff`, `Group.IsRegularPGroup.mem_top_ohm_one_iff`,
  `Group.IsRegularPGroup.pow_prime_eq_one_of_closure`,
  `Group.IsRegularPGroup.exponent_dvd_prime_of_closure`,
  `Group.IsRegularPGroup.exponent_eq_prime_of_closure`: Hall's $p$-torsion closure, exact
  membership in $\Omega_1(p, H)$, and generating-set exponent criterion.
* `Group.isRegularPGroup_heisenbergGroup_zmod`,
  `Group.not_isMulCommutative_heisenbergGroup_zmod`, `Group.exponent_heisenbergGroup_zmod`,
  `Group.not_isRegularPGroup_two_heisenbergGroup_zmod`,
  `Group.not_isRegularPGroup_two_dihedralGroup_four`: positive odd-prime Heisenberg witnesses and
  $p = 2$ sharpness counterexamples.

## References

* P. Hall, *A contribution to the theory of groups of prime-power order*, Proc. London Math. Soc.
  (2) **36** (1934), 29–95, doi:10.1112/plms/s2-36.1.29.
* B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften **134**,
  Springer, Berlin, 1967, Ch. III, §10, doi:10.1007/978-3-642-64981-3.
* G. A. Fernández-Alcober, *An introduction to finite $p$-groups: regular $p$-groups and groups
  of maximal class*, Mat. Contemp. **20** (2001), 155–226.
* Elena Maini, *Multi-EGS-groups: exponent of congruence quotients*, arXiv:2403.13715 (2024)
  (source licensed under CC BY 4.0).

## Tags

p-group, regular p-group, Hall-Petrescu, agemo, ohm, exponent
-/

public section

open Subgroup
open scoped commutatorElement

namespace Group

/-! ### 1. Definition, Commutative Base Cases, and Functorial Closure -/

section Definition

/-- For $p \in \mathbb{N}$, a group $G$ satisfies `IsRegularPGroup p G` (is **$p$-regular** in the
sense of Philip Hall) if for all $x, y \in G$ there exists an element
$d \in \mho_1(p, [\langle x, y \rangle, \langle x, y \rangle])$ such that
$(x y)^p = x^p y^p d$. -/
def IsRegularPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ x y : G,
    ∃ d ∈ (⁅Subgroup.closure ({x, y} : Set G), Subgroup.closure ({x, y} : Set G)⁆).agemo p 1,
      (x * y) ^ p = x ^ p * y ^ p * d

/-- Unfolding equation for `IsRegularPGroup`. -/
theorem isRegularPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsRegularPGroup p G =
      (∀ x y : G,
        ∃ d ∈ (⁅Subgroup.closure ({x, y} : Set G), Subgroup.closure ({x, y} : Set G)⁆).agemo p 1,
          (x * y) ^ p = x ^ p * y ^ p * d) := by
  rfl

/-- Pointwise characterization of `IsRegularPGroup p G` via the agemo commutator error term for
$(x y)^p$. -/
@[simp, grind =]
theorem isRegularPGroup_iff {p : ℕ} {G : Type*} [Group G] :
    IsRegularPGroup p G ↔
      ∀ x y : G,
        ∃ d ∈ (⁅Subgroup.closure ({x, y} : Set G), Subgroup.closure ({x, y} : Set G)⁆).agemo p 1,
          (x * y) ^ p = x ^ p * y ^ p * d :=
  Iff.rfl

private lemma map_commutator_closure_pair_agemo {p : ℕ} {G H : Type*} [Group G] [Group H]
    (f : G →* H) (x y : G) :
    ((⁅Subgroup.closure ({x, y} : Set G), Subgroup.closure ({x, y} : Set G)⁆).agemo p 1).map f =
      (⁅Subgroup.closure ({f x, f y} : Set H),
        Subgroup.closure ({f x, f y} : Set H)⁆).agemo p 1 := by
  rw [Subgroup.map_agemo, Subgroup.map_commutator, MonoidHom.map_closure, Set.image_pair]

/-- Every commutative group satisfies `IsRegularPGroup p G` for all $p \in \mathbb{N}$ (with trivial
commutator error factor $d = 1$). -/
theorem IsRegularPGroup.of_isMulCommutative {p : ℕ} {G : Type*} [Group G] [IsMulCommutative G] :
    IsRegularPGroup p G := by
  open scoped IsMulCommutative in
  exact fun x y ↦ ⟨1, one_mem _, by rw [mul_one, mul_pow]⟩

/-- Every group with at most one element satisfies `IsRegularPGroup p G`. -/
theorem IsRegularPGroup.of_subsingleton {p : ℕ} {G : Type*} [Group G] [Subsingleton G] :
    IsRegularPGroup p G :=
  of_isMulCommutative

/-- $p$-regularity pulls back along injective group homomorphisms. -/
theorem IsRegularPGroup.of_injective {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsRegularPGroup p G) (f : H →* G) (hf : Function.Injective f) :
    IsRegularPGroup p H := by
  intro x y
  obtain ⟨d, hd, hpow⟩ := hG (f x) (f y)
  rw [← map_commutator_closure_pair_agemo f x y] at hd
  obtain ⟨d₀, hd₀, rfl⟩ := hd
  refine ⟨d₀, hd₀, hf ?_⟩
  simpa only [map_pow, map_mul] using hpow

/-- $p$-regularity pushes forward along surjective group homomorphisms. -/
theorem IsRegularPGroup.of_surjective {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsRegularPGroup p G) (f : G →* H) (hf : Function.Surjective f) :
    IsRegularPGroup p H := by
  intro x₀ y₀
  obtain ⟨x, rfl⟩ := hf x₀
  obtain ⟨y, rfl⟩ := hf y₀
  obtain ⟨d, hd, hpow⟩ := hG x y
  refine ⟨f d, ?_, ?_⟩
  · rw [← map_commutator_closure_pair_agemo f x y]
    exact Subgroup.mem_map_of_mem f hd
  · simpa only [map_pow, map_mul] using congrArg f hpow

/-- $p$-regularity transfers across multiplicative group equivalences. -/
theorem IsRegularPGroup.of_mulEquiv {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsRegularPGroup p G) (e : G ≃* H) : IsRegularPGroup p H :=
  hG.of_surjective e.toMonoidHom e.surjective

/-- Isomorphic groups are $p$-regular simultaneously. -/
theorem isRegularPGroup_congr {p : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsRegularPGroup p G ↔ IsRegularPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every subgroup of a $p$-regular group is $p$-regular. -/
theorem IsRegularPGroup.subgroup {p : ℕ} {G : Type*} [Group G] (hG : IsRegularPGroup p G)
    (H : Subgroup G) : IsRegularPGroup p H :=
  hG.of_injective H.subtype H.subtype_injective

/-- Every quotient group of a $p$-regular group by a normal subgroup is $p$-regular. -/
theorem IsRegularPGroup.quotient {p : ℕ} {G : Type*} [Group G] (hG : IsRegularPGroup p G)
    (N : Subgroup G) [N.Normal] : IsRegularPGroup p (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

end Definition

/-! ### 2. Small Nilpotency Class and Order $\le p^p$ Criteria -/

section SmallClassAndOrder

private lemma lowerCentralSeries_one_eq_commutator {G : Type*} [Group G] (H : Subgroup G) :
    H.lowerCentralSeries 1 = ⁅H, H⁆ := by
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]

/-- If $p$ is prime and the $(p - 1)$-th term of the $0$-indexed lower central series of $G$ is
trivial ($\gamma_{p-1}(G) = \bot$), then $G$ is $p$-regular. -/
theorem IsRegularPGroup.of_lowerCentralSeries_pred_eq_bot {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (h : (⊤ : Subgroup G).lowerCentralSeries (p - 1) = ⊥) :
    IsRegularPGroup p G := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  intro x y
  let L : Subgroup G := Subgroup.closure ({x, y} : Set G)
  obtain ⟨c, hc_mem, hhp⟩ := Group.exists_hallPetrescu x y p
  let prod : G := ((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod
  refine ⟨prod⁻¹, inv_mem (((⁅L, L⁆).agemo p 1).list_prod_mem ?_), eq_mul_inv_of_mul_eq hhp.symm⟩
  intro z hz
  obtain ⟨k, hk_range, rfl⟩ := List.mem_map.mp hz
  obtain ⟨i, hi, hk_eq⟩ := List.mem_range'.mp hk_range
  have hk2 : 2 ≤ k := by omega
  have hkp : k ≤ p := by omega
  rcases lt_or_eq_of_le hkp with hk_lt | rfl
  · obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega) hk_lt
    have hcL : c k ∈ ⁅L, L⁆ := by
      have hmem := hc_mem k hk2 hkp
      have hle : L.lowerCentralSeries (k - 1) ≤ L.lowerCentralSeries 1 :=
        L.lowerCentralSeries_antitone (by omega)
      exact (lowerCentralSeries_one_eq_commutator L) ▸ hle hmem
    rw [hq, mul_comm, pow_mul]
    simpa only [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) ((⁅L, L⁆).pow_mem hcL q)
  · have hc_bot : c k ∈ (⊥ : Subgroup G) := by
      rw [← h]
      exact Subgroup.lowerCentralSeries_mono (k - 1) (le_top : L ≤ ⊤) (hc_mem k hk2 le_rfl)
    rw [Subgroup.mem_bot.mp hc_bot, one_pow]
    exact one_mem _

/-- Every nilpotent group $G$ of nilpotency class strictly less than a prime $p$ satisfies
`IsRegularPGroup p G`. -/
theorem IsRegularPGroup.of_nilpotencyClass_lt {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Group.IsNilpotent G] (hcl : Group.nilpotencyClass G < p) :
    IsRegularPGroup p G :=
  of_lowerCentralSeries_pred_eq_bot <|
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)

end SmallClassAndOrder

end Group

/-- Every finite $p$-group ($p$ prime) of order $|G| \le p^p$ satisfies
`Group.IsRegularPGroup p G`. -/
theorem IsPGroup.isRegularPGroup_of_natCard_le_pow_self {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) (hcard : Nat.card G ≤ p ^ p) :
    Group.IsRegularPGroup p G := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hG.exists_card_eq
  have hmp : m ≤ p := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hm ▸ hcard)
  rcases m with _ | _ | m'
  · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by rw [hm, pow_zero])
    exact Group.IsRegularPGroup.of_subsingleton
  · have : IsCyclic G :=
      isCyclic_of_prime_card (p := p) (by simpa only [zero_add, pow_one] using hm)
    exact Group.IsRegularPGroup.of_isMulCommutative
  · have : Group.IsNilpotent G := hG.isNilpotent
    have hcl := IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow (by omega : 2 ≤ m' + 2) hm
    exact Group.IsRegularPGroup.of_nilpotencyClass_lt (by omega)

namespace Group

/-! ### 3. Hall's Power–Torsion Subgroup and Exponent Criterion -/

namespace IsRegularPGroup

section HallPowerTorsion

private lemma conj_pow_eq_one {G : Type*} [Group G] (g : G) {x : G} {n : ℕ} (hx : x ^ n = 1) :
    (g * x * g⁻¹) ^ n = 1 := by
  rw [conj_pow, hx, mul_one, mul_inv_cancel]

private def primePowSubgroup (p : ℕ) {G : Type*} [Group G] (H : Subgroup G)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a ^ p = 1 → b ^ p = 1 → (a * b) ^ p = 1) :
    Subgroup G where
  carrier := {g ∈ (H : Set G) | g ^ p = 1}
  mul_mem' := fun {a b} ⟨ha, hap⟩ ⟨hb, hbp⟩ ↦ ⟨H.mul_mem ha hb, hmul a ha b hb hap hbp⟩
  one_mem' := ⟨H.one_mem, one_pow p⟩
  inv_mem' := fun {a} ⟨ha, hap⟩ ↦ ⟨H.inv_mem ha, by rw [inv_pow, hap, inv_one]⟩

private lemma card_commutator_self_lt_of_ne_bot {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {H : Subgroup G} (hne : ⁅H, H⁆ ≠ ⊥) :
    Nat.card ↥⁅⁅H, H⁆, H⁆ < Nat.card ↥⁅H, H⁆ := by
  have hl1 : H.lowerCentralSeries 1 = ⁅H, H⁆ := lowerCentralSeries_one_eq_commutator H
  have hl2 : H.lowerCentralSeries 2 = ⁅⁅H, H⁆, H⁆ := by
    rw [Subgroup.lowerCentralSeries_succ, hl1]
  have hlt : ⁅⁅H, H⁆, H⁆ < ⁅H, H⁆ := by
    refine lt_of_le_of_ne (hl2 ▸ hl1 ▸ H.lowerCentralSeries_antitone (by decide : 1 ≤ 2))
      fun heq ↦ hne ?_
    have hstab : ∀ k : ℕ, H.lowerCentralSeries (k + 1) = ⁅H, H⁆ := by
      intro k
      induction k with
      | zero => exact hl1
      | succ k ih => rw [Subgroup.lowerCentralSeries_succ, ih, heq]
    obtain ⟨m, hm⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries H).mp inferInstance
    exact le_bot_iff.mp <| by
      rw [← hstab m, ← hm]
      exact H.lowerCentralSeries_antitone (Nat.le_succ m)
  exact lt_of_le_of_ne (Subgroup.card_le_of_le hlt.le) fun heq ↦
    hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le heq.symm.le)

private lemma closure_pair_subtype_eq_top {G : Type*} [Group G] (x y : G) :
    Subgroup.closure
      ({(⟨x, Subgroup.subset_closure (by simp)⟩ : Subgroup.closure ({x, y} : Set G)),
        ⟨y, Subgroup.subset_closure (by simp)⟩} :
        Set ↥(Subgroup.closure ({x, y} : Set G))) = ⊤ := by
  let L := Subgroup.closure ({x, y} : Set G)
  apply Subgroup.map_injective L.subtype_injective
  rw [MonoidHom.map_closure, Set.image_pair, ← MonoidHom.range_eq_map, L.range_subtype]
  rfl

private lemma commutator_closure_pair_eq_closure_conj {G : Type*} [Group G] (a b : G) :
    let L := Subgroup.closure ({a, b} : Set G)
    ⁅L, L⁆ = Subgroup.closure {x : G | ∃ g ∈ L, g * ⁅a, b⁆ * g⁻¹ = x} := by
  intro L
  let aL : L := ⟨a, Subgroup.subset_closure (by simp)⟩
  let bL : L := ⟨b, Subgroup.subset_closure (by simp)⟩
  let T₀ : Set L := {z : L | ∃ g : L, g * ⁅aL, bL⁆ * g⁻¹ = z}
  have hnorm : (Subgroup.closure T₀).Normal := ⟨fun z hz h ↦ by
    have hle : (Subgroup.closure T₀).map (MulAut.conj h : L →* L) ≤ Subgroup.closure T₀ := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact Subgroup.subset_closure ⟨h * g, by simp [MulAut.conj_apply, mul_assoc]⟩
    exact hle ⟨z, hz, rfl⟩⟩
  have heqL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = Subgroup.closure T₀ := by
    refine le_antisymm ?_ ?_
    · rw [← closure_pair_subtype_eq_top a b]
      exact Subgroup.commutator_closure_pair_le_of_normal
        (Subgroup.subset_closure ⟨1, by simp [aL, bL]⟩)
    · rw [Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      have hconj : g * ⁅aL, bL⁆ * g⁻¹ = ⁅g * aL * g⁻¹, g * bL * g⁻¹⁆ := by
        simp [commutatorElement_def, mul_assoc]
      rw [hconj]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hmap := congrArg (Subgroup.map L.subtype) heqL
  rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, L.range_subtype,
    MonoidHom.map_closure] at hmap
  refine hmap.trans (congrArg Subgroup.closure ?_)
  ext x
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g.val, g.property, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩ * ⁅aL, bL⁆ * ⟨g, hg⟩⁻¹, ⟨⟨g, hg⟩, rfl⟩, rfl⟩

private lemma commutator_closure_conj_inv_le {G : Type*} [Group G] {H : Subgroup G} {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) :
    let M := Subgroup.closure ({a * b * a⁻¹, b⁻¹} : Set G)
    ⁅M, M⁆ ≤ ⁅⁅H, H⁆, H⁆ := by
  intro M
  have huv : (a * b * a⁻¹) * b⁻¹ = ⁅a, b⁆ := by simp [commutatorElement_def, mul_assoc]
  have hM : M = Subgroup.closure ({⁅a, b⁆, b⁻¹} : Set G) := by
    refine le_antisymm ?_ ?_ <;> (rw [Subgroup.closure_le]; rintro z (rfl | rfl))
    · rw [show a * b * a⁻¹ = ⁅a, b⁆ * (b⁻¹)⁻¹ by simp [commutatorElement_def, mul_assoc]]
      exact mul_mem (Subgroup.subset_closure (by simp))
        (inv_mem (Subgroup.subset_closure (by simp)))
    · exact Subgroup.subset_closure (by simp)
    · rw [← huv]
      exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    · exact Subgroup.subset_closure (by simp)
  have habH_mem : ⁅a, b⁆ ∈ H := by
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
  let abH : H := ⟨⁅a, b⁆, habH_mem⟩
  let vH : H := ⟨b⁻¹, H.inv_mem hb⟩
  have habH_lcs : abH ∈ (⊤ : Subgroup H).lowerCentralSeries 1 := by
    rw [lowerCentralSeries_one_eq_commutator]
    exact Subgroup.commutator_mem_commutator (G := H)
      (g₁ := ⟨a, ha⟩) (g₂ := ⟨b, hb⟩) (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hcomm_mem : ⁅abH, vH⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries 2 := by
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator habH_lcs (Subgroup.mem_top vH)
  have hleH :
      ⁅Subgroup.closure ({abH, vH} : Set H), Subgroup.closure ({abH, vH} : Set H)⁆ ≤
        (⊤ : Subgroup H).lowerCentralSeries 2 :=
    Subgroup.commutator_closure_pair_le_of_normal hcomm_mem
  have hmap := Subgroup.map_mono (f := H.subtype) hleH
  rw [Subgroup.map_commutator, MonoidHom.map_closure, Set.image_pair,
    H.top_subtype_lowerCentralSeries, Subgroup.lowerCentralSeries_succ,
    lowerCentralSeries_one_eq_commutator] at hmap
  exact hM ▸ hmap

private lemma pow_eq_one_of_closure_eq {p : ℕ} {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hreg : IsRegularPGroup p G) :
    ∀ n : ℕ, ∀ {H : Subgroup G}, Nat.card ↥⁅H, H⁆ = n →
      ∀ {S : Set G}, Subgroup.closure S = H → (∀ s ∈ S, s ^ p = 1) →
        ∀ z ∈ H, z ^ p = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hcard S hS hpow z hz
    -- Step 1: prove `p`-th power multiplicativity on `H` by splitting on whether `⁅H, H⁆ = ⊥`.
    have hmul : ∀ a ∈ H, ∀ b ∈ H, a ^ p = 1 → b ^ p = 1 → (a * b) ^ p = 1 := by
      by_cases hHH : ⁅H, H⁆ = ⊥
      · intro a ha b hb hap hbp
        have hcomm : Commute a b :=
          commutatorElement_eq_one_iff_mul_comm.mp
            (Subgroup.mem_bot.mp (hHH ▸ Subgroup.commutator_mem_commutator ha hb))
        rw [hcomm.mul_pow, hap, hbp, mul_one]
      · have hlt_H : Nat.card ↥⁅⁅H, H⁆, H⁆ < n :=
          hcard ▸ card_commutator_self_lt_of_ne_bot hHH
        intro a ha b hb hap hbp
        -- Step 2: deduce `⁅a, b⁆ ^ p = 1` from the strong IH on `M = ⟨a * b * a⁻¹, b⁻¹⟩`.
        let u := a * b * a⁻¹
        let v := b⁻¹
        let M := Subgroup.closure ({u, v} : Set G)
        have hMM_lt : Nat.card ↥⁅M, M⁆ < n :=
          (Subgroup.card_le_of_le (commutator_closure_conj_inv_le ha hb)).trans_lt hlt_H
        have huv_pow : ∀ s ∈ ({u, v} : Set G), s ^ p = 1 := by
          rintro s (rfl | rfl)
          · exact conj_pow_eq_one a hbp
          · rw [inv_pow, hbp, inv_one]
        have huv_mem : ⁅a, b⁆ ∈ M := by
          have heq : u * v = ⁅a, b⁆ := by simp [u, v, commutatorElement_def, mul_assoc]
          exact heq ▸ mul_mem (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))
        have hab_pow : ⁅a, b⁆ ^ p = 1 :=
          ih (Nat.card ↥⁅M, M⁆) hMM_lt rfl rfl huv_pow ⁅a, b⁆ huv_mem
        -- Step 3: deduce `℧₁(p, ⁅L, L⁆) = ⊥` for `L = ⟨a, b⟩` via the strong IH on `⁅L, L⁆`.
        let L := Subgroup.closure ({a, b} : Set G)
        have hLH : L ≤ H := by
          rw [Subgroup.closure_le]
          rintro s (rfl | rfl)
          · exact ha
          · exact hb
        have hLL_le_L : ⁅L, L⁆ ≤ L :=
          Subgroup.commutator_le.mpr fun x hx y hy ↦ by
            rw [commutatorElement_def]
            exact L.mul_mem (L.mul_mem (L.mul_mem hx hy) (L.inv_mem hx)) (L.inv_mem hy)
        have hLLLL_le : ⁅⁅L, L⁆, ⁅L, L⁆⁆ ≤ ⁅⁅H, H⁆, H⁆ :=
          Subgroup.commutator_mono (Subgroup.commutator_mono hLH hLH) (hLL_le_L.trans hLH)
        have hLLLL_lt : Nat.card ↥⁅⁅L, L⁆, ⁅L, L⁆⁆ < n :=
          (Subgroup.card_le_of_le hLLLL_le).trans_lt hlt_H
        have hLL_pow : ∀ w ∈ ⁅L, L⁆, w ^ p = 1 := by
          refine ih (Nat.card ↥⁅⁅L, L⁆, ⁅L, L⁆⁆) hLLLL_lt rfl
            (commutator_closure_pair_eq_closure_conj a b).symm ?_
          rintro _ ⟨g, -, rfl⟩
          exact conj_pow_eq_one g hab_pow
        have hagemo_bot : (⁅L, L⁆).agemo p 1 = ⊥ :=
          le_bot_iff.mp <| Subgroup.agemo_le_iff.mpr fun w hw ↦ by
            rw [pow_one, Subgroup.mem_bot]
            exact hLL_pow w hw
        obtain ⟨d, hd, habd⟩ := hreg a b
        rw [hagemo_bot, Subgroup.mem_bot] at hd
        rw [habd, hap, hbp, hd, mul_one, mul_one]
    -- Step 4: conclude via the subgroup `primePowSubgroup p H hmul` containing the generators `S`.
    let P : Subgroup G := primePowSubgroup p H hmul
    have hHP : H ≤ P := by
      rw [← hS, Subgroup.closure_le]
      exact fun s hs ↦ ⟨hS ▸ Subgroup.subset_closure hs, hpow s hs⟩
    exact (hHP hz).2

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- In a finite regular $p$-group ($p$ prime), the product of any two elements whose $p$-th powers
equal $1$ again has $p$-th power equal to $1$. -/
theorem mul_pow_prime_eq_one (hreg : IsRegularPGroup p G) (hpG : IsPGroup p G) {x y : G}
    (hx : x ^ p = 1) (hy : y ^ p = 1) : (x * y) ^ p = 1 := by
  have : Group.IsNilpotent G := hpG.isNilpotent
  refine pow_eq_one_of_closure_eq hreg _ rfl (S := ({x, y} : Set G)) rfl ?_ (x * y) ?_
  · rintro s (rfl | rfl)
    · exact hx
    · exact hy
  · exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

/-- In a finite regular $p$-group ($p$ prime), the commutator $[x, y]$ satisfies $[x, y]^p = 1$
whenever $x^p = 1$ or $y^p = 1$. -/
theorem commutatorElement_pow_prime_eq_one (hreg : IsRegularPGroup p G) (hpG : IsPGroup p G)
    {x y : G} (hxy : x ^ p = 1 ∨ y ^ p = 1) : ⁅x, y⁆ ^ p = 1 := by
  have hright : ∀ (a b : G), b ^ p = 1 → ⁅a, b⁆ ^ p = 1 := by
    intro a b hb
    have heq : ⁅a, b⁆ = (a * b * a⁻¹) * b⁻¹ := by simp [commutatorElement_def, mul_assoc]
    rw [heq]
    exact hreg.mul_pow_prime_eq_one hpG (conj_pow_eq_one a hb) (by rw [inv_pow, hb, inv_one])
  rcases hxy with hx | hy
  · rw [← commutatorElement_inv y x, inv_pow, hright y x hx, inv_one]
  · exact hright x y hy

/-- **Hall's power–torsion subgroup theorem**: in a finite regular $p$-group ($p$ prime), for every
subgroup $H \le G$, the first ohm subgroup `H.ohm p 1` consists strictly of the elements of $H$
whose $p$-th power is $1$, without needing subgroup closure. -/
theorem mem_ohm_one_iff (hreg : IsRegularPGroup p G) (hpG : IsPGroup p G) {H : Subgroup G}
    {x : G} : x ∈ H.ohm p 1 ↔ x ∈ H ∧ x ^ p = 1 := by
  let S : Subgroup G :=
    primePowSubgroup p H fun a _ b _ hap hbp ↦ hreg.mul_pow_prime_eq_one hpG hap hbp
  have hS : H.ohm p 1 = S :=
    le_antisymm
      (Subgroup.ohm_le_iff.mpr fun y hy hpow ↦ ⟨hy, by simpa only [pow_one] using hpow⟩)
      (fun y hy ↦ Subgroup.mem_ohm_of_pow_eq_one hy.1 (by simpa only [pow_one] using hy.2))
  exact SetLike.ext_iff.mp hS x

/-- In a finite regular $p$-group ($p$ prime), an element $x \in G$ belongs to `(⊤).ohm p 1` if and
only if $x^p = 1$. -/
theorem mem_top_ohm_one_iff (hreg : IsRegularPGroup p G) (hpG : IsPGroup p G) {x : G} :
    x ∈ (⊤ : Subgroup G).ohm p 1 ↔ x ^ p = 1 := by
  simp only [hreg.mem_ohm_one_iff hpG, Subgroup.mem_top, true_and]

/-- If a finite regular $p$-group $G$ ($p$ prime) is generated by a subset $S \subseteq G$ whose
elements satisfy $s^p = 1$, then every element $x \in G$ satisfies $x^p = 1$. -/
theorem pow_prime_eq_one_of_closure (hreg : IsRegularPGroup p G) (hpG : IsPGroup p G) {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hpow : ∀ s ∈ S, s ^ p = 1) (x : G) : x ^ p = 1 := by
  have hle : Subgroup.closure S ≤ (⊤ : Subgroup G).ohm p 1 := by
    rw [Subgroup.closure_le]
    exact fun s hs ↦ Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top s)
      (by rw [pow_one]; exact hpow s hs)
  rw [hS] at hle
  exact (hreg.mem_top_ohm_one_iff hpG).mp (hle (Subgroup.mem_top x))

/-- If a finite regular $p$-group $G$ ($p$ prime) is generated by a subset $S \subseteq G$ whose
elements satisfy $s^p = 1$, then the exponent of $G$ divides $p$. -/
theorem exponent_dvd_prime_of_closure (hreg : IsRegularPGroup p G) (hpG : IsPGroup p G)
    {S : Set G} (hS : Subgroup.closure S = ⊤) (hpow : ∀ s ∈ S, s ^ p = 1) :
    Monoid.exponent G ∣ p :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (hreg.pow_prime_eq_one_of_closure hpG hS hpow)

/-- **Hall's exponent criterion**: if a nontrivial finite regular $p$-group $G$ ($p$ prime) is
generated by a subset $S \subseteq G$ whose elements satisfy $s^p = 1$, then
$\mathrm{exp}(G) = p$. -/
theorem exponent_eq_prime_of_closure [Nontrivial G] (hreg : IsRegularPGroup p G)
    (hpG : IsPGroup p G) {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hpow : ∀ s ∈ S, s ^ p = 1) : Monoid.exponent G = p := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_one_or_self_of_dvd _ (hreg.exponent_dvd_prime_of_closure hpG hS hpow) with h1 | hp_eq
  · obtain ⟨x, hx⟩ := exists_ne (1 : G)
    have hx1 : x ^ Monoid.exponent G = 1 := Monoid.pow_exponent_eq_one x
    rw [h1, pow_one] at hx1
    exact False.elim (hx hx1)
  · exact hp_eq

end HallPowerTorsion

end IsRegularPGroup

/-! ### 4. Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

private lemma closure_pair_heisenbergGroup_zmod (p : ℕ) [NeZero p] :
    Subgroup.closure ({(⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)), ⟨0, 1, 0⟩} :
      Set (TauCeti.HeisenbergGroup (ZMod p))) = ⊤ := by
  let e₁ : TauCeti.HeisenbergGroup (ZMod p) := ⟨1, 0, 0⟩
  let e₂ : TauCeti.HeisenbergGroup (ZMod p) := ⟨0, 1, 0⟩
  let C := Subgroup.closure ({e₁, e₂} : Set (TauCeti.HeisenbergGroup (ZMod p)))
  have he₁ : e₁ ∈ C := Subgroup.subset_closure (by simp [e₁])
  have he₂ : e₂ ∈ C := Subgroup.subset_closure (by simp [e₂])
  have he₃ : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup (ZMod p)) ∈ C := by
    have hc : ⁅e₁, e₂⁆ = ⟨0, 0, 1⟩ := by
      rw [TauCeti.HeisenbergGroup.commutatorElement_eq]
      ext <;> simp [e₁, e₂]
    rw [← hc, commutatorElement_def]
    exact C.mul_mem (C.mul_mem (C.mul_mem he₁ he₂) (C.inv_mem he₁)) (C.inv_mem he₂)
  rw [Subgroup.eq_top_iff']
  intro g
  have hx : (⟨g.x, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)) ∈ C := by
    have hp1 : e₁ ^ g.x.val = ⟨g.x, 0, 0⟩ := by
      rw [TauCeti.HeisenbergGroup.pow_eq]
      ext <;> simp [e₁, nsmul_eq_mul]
    exact hp1 ▸ C.pow_mem he₁ g.x.val
  have hy : (⟨0, g.y, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)) ∈ C := by
    have hp2 : e₂ ^ g.y.val = ⟨0, g.y, 0⟩ := by
      rw [TauCeti.HeisenbergGroup.pow_eq]
      ext <;> simp [e₂, nsmul_eq_mul]
    exact hp2 ▸ C.pow_mem he₂ g.y.val
  have hz : (⟨0, 0, g.z⟩ : TauCeti.HeisenbergGroup (ZMod p)) ∈ C := by
    have hp3 : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup (ZMod p)) ^ g.z.val = ⟨0, 0, g.z⟩ := by
      rw [TauCeti.HeisenbergGroup.pow_eq]
      ext <;> simp [nsmul_eq_mul]
    exact hp3 ▸ C.pow_mem he₃ g.z.val
  have hprod :
      (⟨0, g.y, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)) * ⟨g.x, 0, 0⟩ * ⟨0, 0, g.z⟩ = g := by
    ext <;> simp
  exact hprod ▸ C.mul_mem (C.mul_mem hy hx) hz

/-- For every odd prime $p \ge 3$, the Heisenberg group `TauCeti.HeisenbergGroup (ZMod p)` of order
$p^3 \le p^p$ is $p$-regular. -/
theorem isRegularPGroup_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    IsRegularPGroup p (TauCeti.HeisenbergGroup (ZMod p)) := by
  refine (TauCeti.HeisenbergGroup.isPGroup_zmod p).isRegularPGroup_of_natCard_le_pow_self ?_
  rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hp3

/-- For every prime $p$, the Heisenberg group `TauCeti.HeisenbergGroup (ZMod p)` is
noncommutative. -/
theorem not_isMulCommutative_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod p)) := by
  intro hcomm
  have hz := congrArg TauCeti.HeisenbergGroup.z
    (mul_comm' (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)) ⟨0, 1, 0⟩)
  simp only [TauCeti.HeisenbergGroup.mul_z, zero_add, mul_one, mul_zero] at hz
  exact one_ne_zero hz

/-- For every odd prime $p \ge 3$, the noncommutative regular $p$-group
`TauCeti.HeisenbergGroup (ZMod p)` has exact exponent $p$. -/
theorem exponent_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    Monoid.exponent (TauCeti.HeisenbergGroup (ZMod p)) = p := by
  have : Nontrivial (TauCeti.HeisenbergGroup (ZMod p)) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact not_isMulCommutative_heisenbergGroup_zmod (p := p) inferInstance
  refine (isRegularPGroup_heisenbergGroup_zmod hp3).exponent_eq_prime_of_closure
    (TauCeti.HeisenbergGroup.isPGroup_zmod p) (closure_pair_heisenbergGroup_zmod p) ?_
  rintro s (rfl | rfl) <;>
  · rw [TauCeti.HeisenbergGroup.pow_eq]
    ext <;> simp [nsmul_eq_mul]

/-- At $p = 2$, `TauCeti.HeisenbergGroup (ZMod 2)` of order $8 = 2^3$ fails to be $2$-regular,
demonstrating that the odd-prime hypothesis $3 \le p$ in `isRegularPGroup_heisenbergGroup_zmod` is
sharp. -/
theorem not_isRegularPGroup_two_heisenbergGroup_zmod :
    ¬ IsRegularPGroup 2 (TauCeti.HeisenbergGroup (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hreg
  let e₁ : TauCeti.HeisenbergGroup (ZMod 2) := ⟨1, 0, 0⟩
  let e₂ : TauCeti.HeisenbergGroup (ZMod 2) := ⟨0, 1, 0⟩
  have he₁ : e₁ ^ 2 = 1 := by
    rw [TauCeti.HeisenbergGroup.pow_eq]
    ext <;> decide
  have he₂ : e₂ ^ 2 = 1 := by
    rw [TauCeti.HeisenbergGroup.pow_eq]
    ext <;> decide
  have hmul := hreg.mul_pow_prime_eq_one (TauCeti.HeisenbergGroup.isPGroup_zmod 2) he₁ he₂
  have hne : (e₁ * e₂) ^ 2 ≠ 1 := by
    intro h1
    have hz := congrArg TauCeti.HeisenbergGroup.z h1
    rw [TauCeti.HeisenbergGroup.pow_eq] at hz
    revert hz
    decide
  exact hne hmul

/-- The dihedral $2$-group `DihedralGroup 4` of order $8 = 2^{2+1}$ satisfies
`IsPGroup 2 (DihedralGroup 4)` and `(⊤).ohm 2 1 = ⊤`, yet is not $2$-regular, witnessing that the
order bound $|G| \le p^p$ in `IsPGroup.isRegularPGroup_of_natCard_le_pow_self` cannot be weakened
to $p^{p+1}$. -/
theorem not_isRegularPGroup_two_dihedralGroup_four :
    ¬ IsRegularPGroup 2 (DihedralGroup 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hreg
  have hmem : (DihedralGroup.r 1 : DihedralGroup 4) ∈
      (⊤ : Subgroup (DihedralGroup 4)).ohm 2 1 :=
    top_ohm_two_one_dihedralGroup_four.symm ▸ Subgroup.mem_top _
  exact dihedralGroup_four_r_one_sq_ne_one
    ((hreg.mem_top_ohm_one_iff IsPGroup.isPGroup_two_dihedralGroup_four).mp hmem)

end Witnesses

end Group

end
