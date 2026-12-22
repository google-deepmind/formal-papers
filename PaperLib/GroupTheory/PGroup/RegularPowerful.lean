/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Order.FrobeniusCount
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup

/-!
# Regular and Powerful $p$-Groups

This module develops Philip Hall's regular $p$-groups (`IsRegularPGroup`),
Lubotzky–Mann's powerful $p$-groups (`IsPowerfulPGroup`), the odd-prime power
endomorphism and $\Omega_k / \Omega_{\{k\}}$ cardinality bridge for nilpotency-class-$\le 2$
groups with elementary-abelian derived subgroup, and separating positive and negative witnesses.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `IsRegularPGroup`: Philip Hall's regular $p$-group predicate.
* `IsPowerfulPGroup`: Lubotzky–Mann's powerful $p$-group predicate (distinguishing
  $p = 2$ and $p \neq 2$).
* `Group.powPrimeHom`: the $p$-th power endomorphism $x \mapsto x^p$ for odd primes
  $p \neq 2$ when $[G, G] \le Z(G)$ and $c^p = 1$ for all $c \in [G, G]$.
* `dihedralFourZModEightCenterEquiv` and `DihedralFourCentralZModEight`: the
  central product $D_8 \circ C_8$ of order $32$.

## Main results

* `IsRegularPGroup.of_mulEquiv`, `isRegularPGroup_congr`,
  `IsRegularPGroup.of_isMulCommutative`,
  `IsPGroup.isRegularPGroup_of_commutator_le_center`: isomorphism invariance,
  commutative base case, and regularity of odd nilpotency-class-$\le 2$ $p$-groups.
* `isPowerfulPGroup_two_iff`, `isPowerfulPGroup_iff_of_ne_two`,
  `IsPowerfulPGroup.of_mulEquiv`, `isPowerfulPGroup_congr`,
  `IsPowerfulPGroup.of_isMulCommutative`,
  `IsPGroup.commutator_eq_top_agemo_one_of_frattini_eq_commutator`,
  `IsPGroup.isPowerfulPGroup_of_frattini_eq_commutator_of_odd`: parity-split
  characterizations, isomorphism invariance, and Frattini-to-powerful criterion for odd $p$-groups
  with $\Phi(G) = [G, G]$ of order $p$ and exponent $\neq p$.
* `Group.pow_prime_mul_of_commutator_le_center_of_odd`, `Group.ker_powPrimeHom`,
  `Group.range_powPrimeHom`,
  `Group.coe_top_ohm_one_eq_powSolSet_of_commutator_le_center_of_odd`,
  `Group.index_top_ohm_one_eq_natCard_top_agemo_of_commutator_le_center_of_odd`,
  `IsPGroup.natCard_powSolSet_prime_pow_of_ohm`: odd-prime $p$-th power endomorphism,
  $\Omega_1(G) = \Omega_{\{1\}}(G)$ identification, index-agemo cardinality equality, and
  power-solution cardinality formula.
* `isRegularPGroup_heisenbergGroup_zmod`,
  `not_isPowerfulPGroup_heisenbergGroup_zmod`,
  `isPowerfulPGroup_modularMaximalCyclicGroup_zero_of_odd`,
  `isRegularPGroup_modularMaximalCyclicGroup_zero_of_odd`,
  `natCard_powSolSet_modularMaximalCyclicGroup_zero_of_odd`,
  `not_isPowerfulPGroup_two_dihedralGroup_four`,
  `not_isPowerfulPGroup_two_almostExtraspecialTwo_one`,
  `natCard_dihedralFourCentralZModEight`,
  `isPowerfulPGroup_two_dihedralFourCentralZModEight`,
  `natCard_powSolSet_two_dihedralFourCentralZModEight`,
  `natCard_top_ohm_two_one_dihedralFourCentralZModEight`: separating witnesses on
  `TauCeti.HeisenbergGroup (ZMod p)`, `ModularMaximalCyclicGroup p 0`, `DihedralGroup 4`,
  `AlmostExtraspecialTwo 1` ($D_8 \circ C_4$), and $D_8 \circ C_8$ (a powerful $2$-group with
  $\Omega_1(2, G) \neq \Omega_{\{1\}}(2, G)$).

## References

* P. Hall, *A contribution to the theory of groups of prime-power order*, Proc. London Math. Soc.
  (2) **36** (1934), 29–95, doi:10.1112/plms/s2-36.1.29.
* A. Lubotzky and A. Mann, *Powerful $p$-groups. I. Finite groups*, J. Algebra **105** (1987),
  484–505, doi:10.1016/0021-8693(87)90211-0.
* J. D. Dixon, M. P. F. du Sautoy, A. Mann, and D. Segal, *Analytic Pro-$p$ Groups*, 2nd ed.,
  Cambridge Studies in Advanced Mathematics **61**, Cambridge University Press, 1999,
  doi:10.1017/cbo9780511470882.
* Mihai-Silviu Lazorec, *Element orders in extraspecial groups*, arXiv:2405.04141 (2024) (source
  licensed under CC BY 4.0).

## Tags

p-group, regular p-group, powerful p-group, agemo, ohm, central product
-/

public section

open scoped commutatorElement

/-! ### 1. Regular $p$-Groups -/

section RegularPGroup

/-- A group $G$ is a **regular $p$-group** (Philip Hall) if it is a $p$-group such that for every
$n \ge 1$ and every $a, b \in G$, there exist finitely many elements
$c_1, \dots, c_r \in [\langle a, b \rangle, \langle a, b \rangle]$ satisfying
$(a b)^{p^n} = a^{p^n} b^{p^n} \prod_{i=1}^r c_i^{p^n}$. -/
@[expose]
def IsRegularPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  IsPGroup p G ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ a b : G, ∃ cs : List G,
      (∀ c ∈ cs,
        c ∈ ⁅Subgroup.closure ({a, b} : Set G), Subgroup.closure ({a, b} : Set G)⁆) ∧
      (a * b) ^ (p ^ n) = a ^ (p ^ n) * b ^ (p ^ n) * (cs.map (fun c ↦ c ^ (p ^ n))).prod

/-- Definitional unfolding of `IsRegularPGroup`. -/
theorem isRegularPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsRegularPGroup p G = (IsPGroup p G ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ a b : G, ∃ cs : List G,
        (∀ c ∈ cs,
          c ∈ ⁅Subgroup.closure ({a, b} : Set G), Subgroup.closure ({a, b} : Set G)⁆) ∧
        (a * b) ^ (p ^ n) =
          a ^ (p ^ n) * b ^ (p ^ n) * (cs.map (fun c ↦ c ^ (p ^ n))).prod) :=
  rfl

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

/-- Characterization of `IsRegularPGroup p G`. -/
@[simp, grind =]
theorem isRegularPGroup_iff :
    IsRegularPGroup p G ↔ IsPGroup p G ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ a b : G, ∃ cs : List G,
        (∀ c ∈ cs,
          c ∈ ⁅Subgroup.closure ({a, b} : Set G), Subgroup.closure ({a, b} : Set G)⁆) ∧
        (a * b) ^ (p ^ n) =
          a ^ (p ^ n) * b ^ (p ^ n) * (cs.map (fun c ↦ c ^ (p ^ n))).prod :=
  Iff.rfl

/-- Every regular $p$-group is a $p$-group. -/
theorem IsRegularPGroup.isPGroup (hG : IsRegularPGroup p G) : IsPGroup p G :=
  hG.1

/-- Regularity of a $p$-group transfers along multiplicative group equivalences. -/
theorem IsRegularPGroup.of_mulEquiv (hG : IsRegularPGroup p G) (e : G ≃* H) :
    IsRegularPGroup p H := by
  refine ⟨hG.1.of_equiv e, fun n hn a' b' ↦ ?_⟩
  obtain ⟨cs, hcs_mem, hcs_eq⟩ := hG.2 n hn (e.symm a') (e.symm b')
  refine ⟨cs.map e, fun c' hc' ↦ ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    have hmap :
        (⁅Subgroup.closure ({e.symm a', e.symm b'} : Set G),
            Subgroup.closure ({e.symm a', e.symm b'} : Set G)⁆).map (e : G →* H) =
          ⁅Subgroup.closure ({a', b'} : Set H), Subgroup.closure ({a', b'} : Set H)⁆ := by
      rw [Subgroup.map_commutator, MonoidHom.map_closure, Set.image_pair]
      simp [e.apply_symm_apply]
    exact hmap ▸ Subgroup.mem_map_of_mem (e : G →* H) (hcs_mem c hc)
  · rw [List.map_map]
    simpa only [map_mul, map_pow, e.apply_symm_apply, map_list_prod, List.map_map,
      Function.comp_def] using congrArg e hcs_eq

/-- Multiplicative group equivalences preserve `IsRegularPGroup`. -/
theorem isRegularPGroup_congr (e : G ≃* H) :
    IsRegularPGroup p G ↔ IsRegularPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every commutative $p$-group is a regular $p$-group. -/
theorem IsRegularPGroup.of_isMulCommutative [IsMulCommutative G] (hP : IsPGroup p G) :
    IsRegularPGroup p G := by
  refine ⟨hP, fun n _ a b ↦ ⟨[], by simp, ?_⟩⟩
  open scoped IsMulCommutative in
  rw [mul_pow, List.map_nil, List.prod_nil, mul_one]

/-- For an odd prime $p \neq 2$, any $p$-group $G$ of nilpotency class at most $2$
($[G, G] \le Z(G)$) is a regular $p$-group. -/
theorem IsPGroup.isRegularPGroup_of_commutator_le_center [Fact p.Prime] (hP : IsPGroup p G)
    (hp2 : p ≠ 2) (hc : commutator G ≤ Subgroup.center G) : IsRegularPGroup p G := by
  refine ⟨hP, fun n _ a b ↦ ?_⟩
  have hodd : Odd (p ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp2).pow
  have hch : (p ^ n).choose 2 = p ^ n * ((p ^ n - 1) / 2) := by
    rw [Nat.choose_two_right, Nat.mul_div_assoc _ (Nat.Odd.sub_odd hodd odd_one).two_dvd]
  have hbaZ : ⁅b, a⁆ ∈ Subgroup.center G :=
    hc (_root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a))
  have hba_cl : ⁅b, a⁆ ∈
      ⁅Subgroup.closure ({a, b} : Set G), Subgroup.closure ({a, b} : Set G)⁆ :=
    Subgroup.commutator_mem_commutator
      (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  refine ⟨[⁅b, a⁆ ^ ((p ^ n - 1) / 2)], ?_, ?_⟩
  · intro c hc_mem
    rw [List.mem_singleton.mp hc_mem]
    exact Subgroup.pow_mem _ hba_cl _
  · rw [Commute.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two
        (Subgroup.mem_center_iff.mp hbaZ a) (Subgroup.mem_center_iff.mp hbaZ b) (p ^ n),
      hch, mul_comm (p ^ n), pow_mul, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]

end RegularPGroup

/-! ### 2. Powerful $p$-Groups -/

section PowerfulPGroup

/-- A group $G$ is a **powerful $p$-group** (Lubotzky–Mann) if it is a $p$-group such that
$[G, G] \le \mho_1(p, G)$ when $p \neq 2$, and $[G, G] \le \mho_2(2, G)$ when $p = 2$. -/
@[expose]
def IsPowerfulPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  IsPGroup p G ∧
    if p = 2 then commutator G ≤ (⊤ : Subgroup G).agemo 2 2
    else commutator G ≤ (⊤ : Subgroup G).agemo p 1

/-- Definitional unfolding of `IsPowerfulPGroup`. -/
theorem isPowerfulPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsPowerfulPGroup p G = (IsPGroup p G ∧
      if p = 2 then commutator G ≤ (⊤ : Subgroup G).agemo 2 2
      else commutator G ≤ (⊤ : Subgroup G).agemo p 1) :=
  rfl

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

/-- Characterization of `IsPowerfulPGroup p G`. -/
@[simp, grind =]
theorem isPowerfulPGroup_iff :
    IsPowerfulPGroup p G ↔ IsPGroup p G ∧
      if p = 2 then commutator G ≤ (⊤ : Subgroup G).agemo 2 2
      else commutator G ≤ (⊤ : Subgroup G).agemo p 1 :=
  Iff.rfl

/-- Characterization of powerful $2$-groups: $G$ is a $2$-group with
$[G, G] \le \mho_2(2, G)$. -/
theorem isPowerfulPGroup_two_iff :
    IsPowerfulPGroup 2 G ↔ IsPGroup 2 G ∧ commutator G ≤ (⊤ : Subgroup G).agemo 2 2 := by
  simp

/-- Characterization of powerful $p$-groups for $p \neq 2$: $G$ is a $p$-group with
$[G, G] \le \mho_1(p, G)$. -/
theorem isPowerfulPGroup_iff_of_ne_two (hp : p ≠ 2) :
    IsPowerfulPGroup p G ↔ IsPGroup p G ∧ commutator G ≤ (⊤ : Subgroup G).agemo p 1 := by
  simp [hp]

/-- Every powerful $p$-group is a $p$-group. -/
theorem IsPowerfulPGroup.isPGroup (hG : IsPowerfulPGroup p G) : IsPGroup p G :=
  hG.1

private lemma map_commutator_le_top_agemo_of_mulEquiv {k : ℕ} (e : G ≃* H)
    (hle : commutator G ≤ (⊤ : Subgroup G).agemo p k) :
    commutator H ≤ (⊤ : Subgroup H).agemo p k := by
  have hcomm : (commutator G).map (e : G →* H) = commutator H := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective]
  have hag : ((⊤ : Subgroup G).agemo p k).map (e : G →* H) = (⊤ : Subgroup H).agemo p k := by
    rw [Subgroup.map_agemo, Subgroup.map_top_of_surjective _ e.surjective]
  rw [← hcomm, ← hag]
  exact Subgroup.map_mono hle

/-- Powerfulness of a $p$-group transfers along multiplicative group equivalences. -/
theorem IsPowerfulPGroup.of_mulEquiv (hG : IsPowerfulPGroup p G) (e : G ≃* H) :
    IsPowerfulPGroup p H := by
  rcases eq_or_ne p 2 with rfl | hp
  · rw [isPowerfulPGroup_two_iff] at hG ⊢
    exact ⟨hG.1.of_equiv e, map_commutator_le_top_agemo_of_mulEquiv e hG.2⟩
  · rw [isPowerfulPGroup_iff_of_ne_two hp] at hG ⊢
    exact ⟨hG.1.of_equiv e, map_commutator_le_top_agemo_of_mulEquiv e hG.2⟩

/-- Multiplicative group equivalences preserve `IsPowerfulPGroup`. -/
theorem isPowerfulPGroup_congr (e : G ≃* H) :
    IsPowerfulPGroup p G ↔ IsPowerfulPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every commutative $p$-group is a powerful $p$-group. -/
theorem IsPowerfulPGroup.of_isMulCommutative [IsMulCommutative G] (hP : IsPGroup p G) :
    IsPowerfulPGroup p G := by
  refine ⟨hP, ?_⟩
  split_ifs <;> simp [commutator_eq_bot]

/-- In a finite $p$-group $G$ ($p$ prime) with $\Phi(G) = [G, G]$, $|[G, G]| = p$, and
$\exists g \in G,\, g^p \neq 1$, one has $[G, G] = \mho_1(p, G)$. -/
theorem IsPGroup.commutator_eq_top_agemo_one_of_frattini_eq_commutator [Fact p.Prime] [Finite G]
    (hP : IsPGroup p G) (hΦ : frattini G = commutator G)
    (hcard : Nat.card ↥(commutator G) = p) (hex : ∃ g : G, g ^ p ≠ 1) :
    commutator G = (⊤ : Subgroup G).agemo p 1 := by
  have hp : p.Prime := Fact.out
  have hle : (⊤ : Subgroup G).agemo p 1 ≤ commutator G :=
    hΦ ▸ hP.top_agemo_one_le_frattini
  have hne : (⊤ : Subgroup G).agemo p 1 ≠ ⊥ := by
    obtain ⟨g, hg⟩ := hex
    intro hbot
    have hmem : g ^ (p ^ 1) ∈ (⊤ : Subgroup G).agemo p 1 :=
      Subgroup.pow_mem_agemo (Subgroup.mem_top g)
    rw [hbot, Subgroup.mem_bot, pow_one] at hmem
    exact hg hmem
  have hdvd : Nat.card ↥((⊤ : Subgroup G).agemo p 1) ∣ p := by
    simpa only [hcard] using Subgroup.card_dvd_of_le hle
  have hcard_ag : Nat.card ↥((⊤ : Subgroup G).agemo p 1) = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦
      hne (Subgroup.eq_bot_of_card_eq _ h1)
  exact (Subgroup.eq_of_le_of_card_ge hle (hcard.trans hcard_ag.symm).le).symm

/-- For an odd prime $p \neq 2$, any finite $p$-group $G$ with $\Phi(G) = [G, G]$, $|[G, G]| = p$,
and $\exists g \in G,\, g^p \neq 1$ satisfies `IsPowerfulPGroup p G`. -/
theorem IsPGroup.isPowerfulPGroup_of_frattini_eq_commutator_of_odd [Fact p.Prime]
    (hP : IsPGroup p G) (hp2 : p ≠ 2) [Finite G] (hΦ : frattini G = commutator G)
    (hcard : Nat.card ↥(commutator G) = p) (hex : ∃ g : G, g ^ p ≠ 1) :
    IsPowerfulPGroup p G :=
  (isPowerfulPGroup_iff_of_ne_two hp2).mpr
    ⟨hP, (hP.commutator_eq_top_agemo_one_of_frattini_eq_commutator hΦ hcard hex).le⟩

end PowerfulPGroup

/-! ### 3. Odd-Prime Power Homomorphism and $\Omega_k / \Omega_{\{k\}}$ Counting Bridge -/

section PowerOmegaBridge

private lemma prime_dvd_choose_two_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ p.choose 2 := by
  rw [Nat.choose_two_right,
    Nat.mul_div_assoc _ (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one).two_dvd]
  exact dvd_mul_right p _

/-- In a group $G$ satisfying $[G, G] \le Z(G)$ and $c^p = 1$ for all $c \in [G, G]$ where $p$ is
an odd prime, raising to the $p$-th power is multiplicative: $(x y)^p = x^p y^p$. -/
theorem Group.pow_prime_mul_of_commutator_le_center_of_odd {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hp2 : p ≠ 2) (hZ : commutator G ≤ Subgroup.center G)
    (hcp : ∀ c ∈ commutator G, c ^ p = 1) (x y : G) :
    (x * y) ^ p = x ^ p * y ^ p := by
  have hc : ⁅y, x⁆ ∈ commutator G :=
    _root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x)
  have hcZ : ⁅y, x⁆ ∈ Subgroup.center G := hZ hc
  rw [Commute.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two
    (Subgroup.mem_center_iff.mp hcZ x) (Subgroup.mem_center_iff.mp hcZ y) p]
  obtain ⟨k, hk⟩ := prime_dvd_choose_two_of_ne_two Fact.out hp2
  rw [hk, pow_mul, hcp _ hc, one_pow, mul_one]

namespace Group

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- The $p$-th power endomorphism $x \mapsto x^p$ on a group $G$ satisfying $[G, G] \le Z(G)$ and
$c^p = 1$ for all $c \in [G, G]$, for an odd prime $p \neq 2$. -/
@[expose]
def powPrimeHom (hp2 : p ≠ 2) (hZ : commutator G ≤ Subgroup.center G)
    (hcp : ∀ c ∈ commutator G, c ^ p = 1) : G →* G where
  toFun x := x ^ p
  map_one' := one_pow p
  map_mul' := pow_prime_mul_of_commutator_le_center_of_odd hp2 hZ hcp

/-- Unfolding equation for the underlying function of `Group.powPrimeHom`. -/
theorem powPrimeHom_def (hp2 : p ≠ 2) (hZ : commutator G ≤ Subgroup.center G)
    (hcp : ∀ c ∈ commutator G, c ^ p = 1) :
    (powPrimeHom hp2 hZ hcp : G → G) = fun x ↦ x ^ p :=
  rfl

/-- Pointwise evaluation of `Group.powPrimeHom`. -/
@[simp, grind =]
theorem powPrimeHom_apply (hp2 : p ≠ 2) (hZ : commutator G ≤ Subgroup.center G)
    (hcp : ∀ c ∈ commutator G, c ^ p = 1) (x : G) :
    powPrimeHom hp2 hZ hcp x = x ^ p :=
  rfl

/-- The kernel of `Group.powPrimeHom` equals `(⊤ : Subgroup G).ohm p 1`. -/
@[simp]
theorem ker_powPrimeHom (hp2 : p ≠ 2) (hZ : commutator G ≤ Subgroup.center G)
    (hcp : ∀ c ∈ commutator G, c ^ p = 1) :
    (powPrimeHom hp2 hZ hcp).ker = (⊤ : Subgroup G).ohm p 1 := by
  refine le_antisymm ?_ (Subgroup.ohm_le_iff.mpr fun x _ hx ↦ by simpa using hx)
  intro x hx
  rw [MonoidHom.mem_ker, powPrimeHom_apply] at hx
  exact Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top x) (by simpa [pow_one] using hx)

/-- The range of `Group.powPrimeHom` equals `(⊤ : Subgroup G).agemo p 1`. -/
@[simp]
theorem range_powPrimeHom (hp2 : p ≠ 2) (hZ : commutator G ≤ Subgroup.center G)
    (hcp : ∀ c ∈ commutator G, c ^ p = 1) :
    (powPrimeHom hp2 hZ hcp).range = (⊤ : Subgroup G).agemo p 1 := by
  refine le_antisymm ?_ (Subgroup.agemo_le_iff.mpr fun x _ ↦ ⟨x, by simp⟩)
  rintro _ ⟨x, rfl⟩
  simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top x)

/-- The underlying carrier set of `(Group.powPrimeHom hp2 hZ hcp).ker` is `Monoid.powSolSet p G`.
-/
theorem coe_ker_powPrimeHom (hp2 : p ≠ 2) (hZ : commutator G ≤ Subgroup.center G)
    (hcp : ∀ c ∈ commutator G, c ^ p = 1) :
    ((powPrimeHom hp2 hZ hcp).ker : Set G) = Monoid.powSolSet p G := by
  ext x
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, powPrimeHom_apply, Monoid.mem_powSolSet_iff]

/-- In a group $G$ ($p$ odd prime) with $[G, G] \le Z(G)$ and $c^p = 1$ for all $c \in [G, G]$,
the underlying set of $\Omega_1(p, G)$ equals `Monoid.powSolSet p G`. -/
theorem coe_top_ohm_one_eq_powSolSet_of_commutator_le_center_of_odd
    (hp2 : p ≠ 2) (hZ : commutator G ≤ Subgroup.center G)
    (hcp : ∀ c ∈ commutator G, c ^ p = 1) :
    ((⊤ : Subgroup G).ohm p 1 : Set G) = Monoid.powSolSet p G := by
  rw [← ker_powPrimeHom hp2 hZ hcp, coe_ker_powPrimeHom]

/-- In a group $G$ ($p$ odd prime) with $[G, G] \le Z(G)$ and $c^p = 1$ for all $c \in [G, G]$,
the index $[G : \Omega_1(p, G)]$ equals $|\mho_1(p, G)|$. -/
theorem index_top_ohm_one_eq_natCard_top_agemo_of_commutator_le_center_of_odd
    (hp2 : p ≠ 2) (hZ : commutator G ≤ Subgroup.center G)
    (hcp : ∀ c ∈ commutator G, c ^ p = 1) :
    ((⊤ : Subgroup G).ohm p 1).index = Nat.card ↥((⊤ : Subgroup G).agemo p 1) := by
  let φ := powPrimeHom hp2 hZ hcp
  have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  rwa [← Subgroup.index_eq_card, ker_powPrimeHom, range_powPrimeHom] at heq

end Group

namespace IsPGroup

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- If $|G| = p^n$ ($p$ prime), $\Omega_k(p, G) = \Omega_{\{k\}}(p, G)$, and
$[G : \Omega_k(p, G)] = p^j$ with $j \le n$, then $|\Omega_{\{k\}}(p, G)| = p^{n - j}$. -/
theorem natCard_powSolSet_prime_pow_of_ohm {n k j : ℕ} (hcard : Nat.card G = p ^ n)
    (hohm : ((⊤ : Subgroup G).ohm p k : Set G) = Monoid.powSolSet (p ^ k) G)
    (hidx : ((⊤ : Subgroup G).ohm p k).index = p ^ j) (hjn : j ≤ n) :
    Nat.card (Monoid.powSolSet (p ^ k) G) = p ^ (n - j) := by
  have hmul := ((⊤ : Subgroup G).ohm p k).card_mul_index
  rw [hidx, hcard, show p ^ n = p ^ (n - j) * p ^ j by rw [← pow_add, Nat.sub_add_cancel hjn]]
    at hmul
  have hcard_ohm : Nat.card ↥((⊤ : Subgroup G).ohm p k) = p ^ (n - j) :=
    Nat.mul_right_cancel (pow_pos (Fact.out : p.Prime).pos j) hmul
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.ext_iff.mp hohm.symm x)).trans
    hcard_ohm

end IsPGroup

end PowerOmegaBridge

/-! ### 4. Domain-Authentic Witnesses -/

section Witnesses

/-- For any odd prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` is a regular $p$-group. -/
theorem isRegularPGroup_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsRegularPGroup p (TauCeti.HeisenbergGroup (ZMod p)) :=
  (TauCeti.HeisenbergGroup.isPGroup_zmod p).isRegularPGroup_of_commutator_le_center hp2
    (TauCeti.HeisenbergGroup.commutator_eq_zAxis.trans_le
      TauCeti.HeisenbergGroup.zAxis_le_center)

/-- For any odd prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` has exponent $p$, so its agemo
subgroup $\mho_1(p, G)$ is trivial and it is not a powerful $p$-group. -/
theorem not_isPowerfulPGroup_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ IsPowerfulPGroup p (TauCeti.HeisenbergGroup (ZMod p)) := by
  intro hpow
  have hp : p.Prime := Fact.out
  have hcomm_le := ((isPowerfulPGroup_iff_of_ne_two hp2).mp hpow).2
  have hag_bot : (⊤ : Subgroup (TauCeti.HeisenbergGroup (ZMod p))).agemo p 1 = ⊥ := by
    rw [eq_bot_iff, Subgroup.agemo_le_iff]
    intro a _
    rw [pow_one, Subgroup.mem_bot, TauCeti.HeisenbergGroup.pow_eq]
    have hch : (p.choose 2 : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (prime_dvd_choose_two_of_ne_two hp hp2)
    ext <;> simp [nsmul_eq_mul, hch]
  have hmem : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup (ZMod p)) ∈
      commutator (TauCeti.HeisenbergGroup (ZMod p)) := by
    rw [TauCeti.HeisenbergGroup.commutator_eq_zAxis, TauCeti.HeisenbergGroup.mem_zAxis_iff]
    exact ⟨rfl, rfl⟩
  have h1 := Subgroup.mem_bot.mp (hag_bot ▸ hcomm_le hmem)
  exact one_ne_zero (congrArg TauCeti.HeisenbergGroup.z h1)

private lemma modularMaximalCyclicGroup_zero_a_pow_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (SplitMetacyclicGroup.a (p ^ 2) p (ModularMaximalCyclicGroup.scaleUnit p 0)
      (ModularMaximalCyclicGroup.scaleUnit_pow p 0)) ^ p ≠ 1 := by
  have hp : p.Prime := Fact.out
  intro h1
  rw [ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2)] at h1
  have hl := congrArg (fun g : ModularMaximalCyclicGroup p 0 ↦ Multiplicative.toAdd g.left) h1
  simp only [SplitMetacyclicGroup.left_a, SemidirectProduct.left_inl,
    SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one, mul_one] at hl
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hl)
  nlinarith [hp.two_le]

/-- For any odd prime $p$, `ModularMaximalCyclicGroup p 0` is a powerful $p$-group. -/
theorem isPowerfulPGroup_modularMaximalCyclicGroup_zero_of_odd {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) : IsPowerfulPGroup p (ModularMaximalCyclicGroup p 0) := by
  have hp : p.Prime := Fact.out
  let _ : Finite (ModularMaximalCyclicGroup p 0) := ModularMaximalCyclicGroup.finite hp 0
  exact (ModularMaximalCyclicGroup.isPGroup p 0).isPowerfulPGroup_of_frattini_eq_commutator_of_odd
    hp2 (ModularMaximalCyclicGroup.isMaximalClassPGroup_zero hp).frattini_eq_commutator
    (ModularMaximalCyclicGroup.natCard_commutator hp 0)
    ⟨_, modularMaximalCyclicGroup_zero_a_pow_ne_one hp2⟩

private lemma modularMaximalCyclicGroup_zero_commutator_le_center {p : ℕ} [Fact p.Prime] :
    commutator (ModularMaximalCyclicGroup p 0) ≤
      Subgroup.center (ModularMaximalCyclicGroup p 0) := by
  rw [ModularMaximalCyclicGroup.commutator_eq_zpowers,
    ModularMaximalCyclicGroup.center_eq_zpowers Fact.out 0, Subgroup.zpowers_le,
    SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
  exact ⟨1, by rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one, mul_one]⟩

/-- For any odd prime $p$, `ModularMaximalCyclicGroup p 0` is a regular $p$-group. -/
theorem isRegularPGroup_modularMaximalCyclicGroup_zero_of_odd {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) : IsRegularPGroup p (ModularMaximalCyclicGroup p 0) :=
  (ModularMaximalCyclicGroup.isPGroup p 0).isRegularPGroup_of_commutator_le_center hp2
    modularMaximalCyclicGroup_zero_commutator_le_center

/-- For any odd prime $p$, `ModularMaximalCyclicGroup p 0` of order $p^3$ has exactly $p^2$
solutions to $x^p = 1$. -/
theorem natCard_powSolSet_modularMaximalCyclicGroup_zero_of_odd {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    Nat.card (Monoid.powSolSet p (ModularMaximalCyclicGroup p 0)) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  let _ : Finite (ModularMaximalCyclicGroup p 0) := ModularMaximalCyclicGroup.finite hp 0
  have hP := ModularMaximalCyclicGroup.isPGroup p 0
  have hZ : commutator (ModularMaximalCyclicGroup p 0) ≤
      Subgroup.center (ModularMaximalCyclicGroup p 0) :=
    modularMaximalCyclicGroup_zero_commutator_le_center
  have hcp : ∀ c ∈ commutator (ModularMaximalCyclicGroup p 0), c ^ p = 1 := fun c hc ↦ by
    rw [ModularMaximalCyclicGroup.commutator_eq_zpowers] at hc
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      show (0 : ℕ) + 1 = 1 from rfl, pow_one, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
      ← sq, ← Nat.cast_pow, ZMod.natCast_self, ofAdd_zero, map_one, one_zpow]
  have hohm : ((⊤ : Subgroup (ModularMaximalCyclicGroup p 0)).ohm p 1 :
      Set (ModularMaximalCyclicGroup p 0)) =
      Monoid.powSolSet (p ^ 1) (ModularMaximalCyclicGroup p 0) := by
    simpa only [pow_one] using
      Group.coe_top_ohm_one_eq_powSolSet_of_commutator_le_center_of_odd hp2 hZ hcp
  have hcomm_eq := hP.commutator_eq_top_agemo_one_of_frattini_eq_commutator
    (ModularMaximalCyclicGroup.isMaximalClassPGroup_zero hp).frattini_eq_commutator
    (ModularMaximalCyclicGroup.natCard_commutator hp 0)
    ⟨_, modularMaximalCyclicGroup_zero_a_pow_ne_one hp2⟩
  have hidx : ((⊤ : Subgroup (ModularMaximalCyclicGroup p 0)).ohm p 1).index = p ^ 1 := by
    rw [Group.index_top_ohm_one_eq_natCard_top_agemo_of_commutator_le_center_of_odd hp2 hZ hcp,
      ← hcomm_eq, ModularMaximalCyclicGroup.natCard_commutator hp 0, pow_one]
  simpa only [pow_one] using IsPGroup.natCard_powSolSet_prime_pow_of_ohm
    (ModularMaximalCyclicGroup.nat_card p 0) hohm hidx (by decide)

/-- The dihedral group `DihedralGroup 4` of order $8$ is not a powerful $2$-group. -/
theorem not_isPowerfulPGroup_two_dihedralGroup_four :
    ¬ IsPowerfulPGroup 2 (DihedralGroup 4) := by
  intro hpow
  have hcomm_le := (isPowerfulPGroup_two_iff.mp hpow).2
  have hag_bot : (⊤ : Subgroup (DihedralGroup 4)).agemo 2 2 = ⊥ := by
    rw [eq_bot_iff, Subgroup.agemo_le_iff]
    intro x _
    rw [Subgroup.mem_bot]
    exact (by decide : ∀ g : DihedralGroup 4, g ^ (2 ^ 2) = 1) x
  have hcomm_mem : ⁅DihedralGroup.r (1 : ZMod 4), DihedralGroup.sr 0⁆ ∈
      commutator (DihedralGroup 4) :=
    _root_.commutator_def (DihedralGroup 4) ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h1 := Subgroup.mem_bot.mp (hag_bot ▸ hcomm_le hcomm_mem)
  revert h1
  decide

/-- The almost extraspecial $2$-group `AlmostExtraspecialTwo 1` ($D_8 \circ C_4$, order $16$) has
exponent $4$, hence $\mho_2(2, G) = \bot$, and is therefore not a powerful $2$-group. -/
theorem not_isPowerfulPGroup_two_almostExtraspecialTwo_one :
    ¬ IsPowerfulPGroup 2 (AlmostExtraspecialTwo 1) := by
  intro hpow
  have hcomm_le := (isPowerfulPGroup_two_iff.mp hpow).2
  have hag_bot : (⊤ : Subgroup (AlmostExtraspecialTwo 1)).agemo 2 2 = ⊥ := by
    rw [eq_bot_iff, Subgroup.agemo_le_iff]
    intro x _
    rw [Subgroup.mem_bot, show (2 ^ 2 : ℕ) = 2 * 2 by decide, pow_mul, AlmostExtraspecialTwo.sq_eq,
      AlmostExtraspecialTwo.sq_eq]
    ext i
    · rfl
    · rfl
    · simp only [symplecticCocycle_zero_left, zmodTwoToFour_zero, add_zero,
        AlmostExtraspecialTwo.one_z]
      ring_nf
      rw [show (4 : ZMod 4) = 0 from rfl, mul_zero, zero_add, mul_comm _ 2,
        two_mul_zmodTwoToFour]
  have hcomm_mem : AlmostExtraspecialTwo.centralGen 1 ∈ commutator (AlmostExtraspecialTwo 1) := by
    rw [AlmostExtraspecialTwo.commutator_eq le_rfl]
    exact Subgroup.mem_zpowers _
  have h1 := Subgroup.mem_bot.mp (hag_bot ▸ hcomm_le hcomm_mem)
  have hz : (2 : ZMod 4) = 0 := congrArg AlmostExtraspecialTwo.z h1
  revert hz
  decide

private lemma mem_zpowers_iff_of_sq_eq_one {G : Type*} [Group G] {a x : G} (ha : a ^ 2 = 1) :
    x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
  have haz : a ^ (2 : ℤ) = 1 := by exact_mod_cast ha
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ ⟨0, by simp [h1]⟩) (fun ha' ↦ ⟨1, by simp [ha']⟩)⟩
  rintro ⟨k, rfl⟩
  rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · left; rw [← two_mul, zpow_mul, haz, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_one, haz, one_zpow, one_mul]

/-- Canonical isomorphism between the center $\langle r_2 \rangle \le D_8$ and the order-$2$
central subgroup $\langle 4 \rangle \le \mathbb{Z}/8\mathbb{Z}$. -/
@[expose]
def dihedralFourZModEightCenterEquiv :
    ↥(Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (4 : ZMod 8))) where
  toFun x := if x.val = 1 then 1 else ⟨Multiplicative.ofAdd 4, Subgroup.mem_zpowers _⟩
  invFun y := if y.val = 1 then 1 else ⟨DihedralGroup.r 2, Subgroup.mem_zpowers _⟩
  left_inv x := by
    have hne1 : (DihedralGroup.r (2 : ZMod 4)) ≠ 1 := by decide
    have hne2 : (Multiplicative.ofAdd (4 : ZMod 8)) ≠ 1 := by decide
    rcases (mem_zpowers_iff_of_sq_eq_one (by decide : (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1)).mp
      x.property with h1 | hr
    · apply Subtype.ext; simp [h1]
    · apply Subtype.ext; simp [hr, hne1, hne2]
  right_inv y := by
    have hne1 : (DihedralGroup.r (2 : ZMod 4)) ≠ 1 := by decide
    have hne2 : (Multiplicative.ofAdd (4 : ZMod 8)) ≠ 1 := by decide
    rcases (mem_zpowers_iff_of_sq_eq_one
      (by decide : (Multiplicative.ofAdd (4 : ZMod 8)) ^ 2 = 1)).mp y.property with h1 | h4
    · apply Subtype.ext; simp [h1]
    · apply Subtype.ext; simp [h4, hne1, hne2]
  map_mul' x₁ x₂ := by
    have hsq1 : (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1 := by decide
    have hmul2 : (Multiplicative.ofAdd (4 : ZMod 8)) * Multiplicative.ofAdd 4 = 1 := by decide
    have hne : (DihedralGroup.r (2 : ZMod 4)) ≠ 1 := by decide
    have hmul1 : (DihedralGroup.r (2 : ZMod 4)) * DihedralGroup.r 2 = 1 := by decide
    rcases (mem_zpowers_iff_of_sq_eq_one hsq1).mp x₁.property with h1 | h1 <;>
      rcases (mem_zpowers_iff_of_sq_eq_one hsq1).mp x₂.property with h2 | h2
    · apply Subtype.ext; simp [h1, h2]
    · apply Subtype.ext; simp [h1, h2, hne]
    · apply Subtype.ext; simp [h1, h2, hne]
    · apply Subtype.ext
      simp only [Subgroup.coe_mul, h1, h2, hne, hmul1, ↓reduceIte, OneMemClass.coe_one, hmul2]

/-- Evaluation of `dihedralFourZModEightCenterEquiv` on the central involution `DihedralGroup.r 2`.
-/
@[simp]
theorem dihedralFourZModEightCenterEquiv_r_two :
    (dihedralFourZModEightCenterEquiv
      ⟨DihedralGroup.r 2, Subgroup.mem_zpowers _⟩ : Multiplicative (ZMod 8)) =
      Multiplicative.ofAdd 4 := by
  have hne : (DihedralGroup.r (2 : ZMod 4)) ≠ 1 := by decide
  simp [dihedralFourZModEightCenterEquiv, hne]

/-- The central product $D_8 \circ C_8$ amalgamating $\langle r_2 \rangle \le D_8$ with
$\langle 4 \rangle \le \mathbb{Z}/8\mathbb{Z}$, a genuine powerful $2$-group of order $32$ in
which $\Omega_1(G) \neq \Omega_{\{1\}}(G)$. -/
abbrev DihedralFourCentralZModEight : Type :=
  Group.CentralProduct
    (Subgroup.zpowers_le.mpr (by rw [Subgroup.mem_center_iff]; decide))
    (by rw [Subgroup.center_eq_top]; exact le_top)
    dihedralFourZModEightCenterEquiv

private lemma cpZ1 :
    Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4)) ≤ Subgroup.center (DihedralGroup 4) :=
  Subgroup.zpowers_le.mpr (by rw [Subgroup.mem_center_iff]; decide)

private lemma cpZ2 :
    Subgroup.zpowers (Multiplicative.ofAdd (4 : ZMod 8)) ≤
      Subgroup.center (Multiplicative (ZMod 8)) := by
  rw [Subgroup.center_eq_top]; exact le_top

private lemma inl_r_two_eq_inr_four :
    Group.CentralProduct.inl cpZ1 cpZ2 dihedralFourZModEightCenterEquiv (DihedralGroup.r 2) =
      Group.CentralProduct.inr cpZ1 cpZ2 dihedralFourZModEightCenterEquiv
        (Multiplicative.ofAdd 4) := by
  have h := Group.CentralProduct.inl_coe_eq_inr_theta cpZ1 cpZ2
    dihedralFourZModEightCenterEquiv ⟨DihedralGroup.r 2, Subgroup.mem_zpowers _⟩
  simpa using h

private lemma natCard_zpowers_r_two :
    Nat.card ↥(Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

private lemma mem_centralProductDiag_d8_c8_iff
    {q : DihedralGroup 4 × Multiplicative (ZMod 8)} :
    q ∈ Subgroup.centralProductDiag cpZ1 cpZ2 dihedralFourZModEightCenterEquiv ↔
      q = 1 ∨ q = (DihedralGroup.r 2, Multiplicative.ofAdd 4) := by
  rw [Subgroup.mem_centralProductDiag_iff]
  constructor
  · rintro ⟨z, hz⟩
    rcases (mem_zpowers_iff_of_sq_eq_one (by decide : (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1)).mp
      z.property with h1 | hr
    · left
      have hz1 : z = 1 := Subtype.ext h1
      rw [hz1, OneMemClass.coe_one, map_one, OneMemClass.coe_one, inv_one] at hz
      exact hz.symm
    · right
      have hz_eq : z = ⟨DihedralGroup.r 2, Subgroup.mem_zpowers _⟩ := Subtype.ext hr
      have hθ : (dihedralFourZModEightCenterEquiv z : Multiplicative (ZMod 8)) =
          Multiplicative.ofAdd 4 := by rw [hz_eq, dihedralFourZModEightCenterEquiv_r_two]
      rw [hr, hθ, show (Multiplicative.ofAdd (4 : ZMod 8))⁻¹ = Multiplicative.ofAdd 4 by decide]
        at hz
      exact hz.symm
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · refine ⟨⟨DihedralGroup.r 2, Subgroup.mem_zpowers _⟩, ?_⟩
      rw [dihedralFourZModEightCenterEquiv_r_two,
        show (Multiplicative.ofAdd (4 : ZMod 8))⁻¹ = Multiplicative.ofAdd 4 by decide]

/-- The central product `DihedralFourCentralZModEight` ($D_8 \circ C_8$) has order $32$. -/
theorem natCard_dihedralFourCentralZModEight :
    Nat.card DihedralFourCentralZModEight = 32 := by
  have hmul := Group.CentralProduct.natCard_centralProduct_mul_natCard
    cpZ1 cpZ2 dihedralFourZModEightCenterEquiv
  have hcard1 : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  have hcard2 : Nat.card (Multiplicative (ZMod 8)) = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [natCard_zpowers_r_two, hcard1, hcard2] at hmul
  change Nat.card DihedralFourCentralZModEight * 2 = 8 * 8 at hmul
  omega

/-- The central product `DihedralFourCentralZModEight` ($D_8 \circ C_8$) is a powerful $2$-group.
-/
theorem isPowerfulPGroup_two_dihedralFourCentralZModEight :
    IsPowerfulPGroup 2 DihedralFourCentralZModEight := by
  let π := Group.CentralProduct.mkHom cpZ1 cpZ2 dihedralFourZModEightCenterEquiv
  let ι₁ := Group.CentralProduct.inl cpZ1 cpZ2 dihedralFourZModEightCenterEquiv
  let ι₂ := Group.CentralProduct.inr cpZ1 cpZ2 dihedralFourZModEightCenterEquiv
  have hP : IsPGroup 2 DihedralFourCentralZModEight :=
    IsPGroup.of_card (n := 5) (by rw [natCard_dihedralFourCentralZModEight]; decide)
  refine isPowerfulPGroup_two_iff.mpr ⟨hP, ?_⟩
  have hcomm_prod :
      commutator (DihedralGroup 4 × Multiplicative (ZMod 8)) =
        (Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))).prod ⊥ := by
    have hcomm1 : ∀ a₁ b₁ : DihedralGroup 4, ⁅a₁, b₁⁆ = 1 ∨ ⁅a₁, b₁⁆ = DihedralGroup.r 2 := by
      decide
    refine le_antisymm ?_ ?_
    · rw [_root_.commutator_def, Subgroup.commutator_le]
      rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _
      have h1 : ⁅a₁, b₁⁆ ∈ Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4)) := by
        rcases hcomm1 a₁ b₁ with h | h
        · exact h ▸ one_mem _
        · exact h ▸ Subgroup.mem_zpowers _
      have h2 : ⁅a₂, b₂⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' a₂ b₂)
      exact ⟨h1, Subgroup.mem_bot.mpr h2⟩
    · rw [Subgroup.prod_le_iff]
      refine ⟨?_, ?_⟩
      · rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le, Subgroup.mem_comap,
          MonoidHom.inl_apply]
        have hr : ⁅(DihedralGroup.r (1 : ZMod 4), (1 : Multiplicative (ZMod 8))),
            (DihedralGroup.sr (0 : ZMod 4), (1 : Multiplicative (ZMod 8)))⁆ =
            (DihedralGroup.r 2, 1) :=
          Prod.ext (by decide) (by simp [commutatorElement_def])
        rw [← hr, _root_.commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      · simp
  have hcomm_G : commutator DihedralFourCentralZModEight =
      Subgroup.zpowers (ι₁ (DihedralGroup.r 2)) := by
    change commutator (Group.CentralProduct cpZ1 cpZ2 dihedralFourZModEightCenterEquiv) = _
    rw [_root_.commutator_def (Group.CentralProduct cpZ1 cpZ2 dihedralFourZModEightCenterEquiv),
      ← Subgroup.map_top_of_surjective π (Group.CentralProduct.mkHom_surjective _ _ _),
      ← Subgroup.map_commutator, ← _root_.commutator_def, hcomm_prod]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      dsimp only at hx hy
      rw [Subgroup.mem_bot.mp hy]
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      refine ⟨k, ?_⟩
      change ι₁ (DihedralGroup.r 2) ^ k = π (DihedralGroup.r 2 ^ k, 1)
      rw [← map_zpow, Group.CentralProduct.inl_apply]
    · rw [Subgroup.zpowers_le]
      exact ⟨(DihedralGroup.r 2, 1), ⟨Subgroup.mem_zpowers _, rfl⟩,
        (Group.CentralProduct.inl_apply cpZ1 cpZ2 dihedralFourZModEightCenterEquiv _).symm⟩
  rw [hcomm_G, Subgroup.zpowers_le]
  have hpow4 : (ι₂ (Multiplicative.ofAdd (1 : ZMod 8))) ^ (2 ^ 2) = ι₁ (DihedralGroup.r 2) := by
    rw [← map_pow, show (Multiplicative.ofAdd (1 : ZMod 8)) ^ (2 ^ 2) =
      Multiplicative.ofAdd (4 : ZMod 8) by decide, ← inl_r_two_eq_inr_four]
  exact hpow4 ▸ Subgroup.pow_mem_agemo (Subgroup.mem_top _)

private lemma natCard_preimage_eq_natCard_mul_ker {A B : Type*} [Group A] [Group B] [Finite A]
    (π : A →* B) (hπ : Function.Surjective π) (S : Set B) :
    Nat.card ↥(π ⁻¹' S) = Nat.card S * Nat.card ↥π.ker := by
  classical
  let _ := Fintype.ofFinite A
  have _ : Finite B := Finite.of_surjective π hπ
  let _ := Fintype.ofFinite B
  let f : ↥(π ⁻¹' S) → ↥S := fun x ↦ ⟨π x.val, x.property⟩
  have hfib : ∀ y : ↥S, Fintype.card {x : ↥(π ⁻¹' S) // f x = y} = Nat.card ↥π.ker := by
    intro y
    obtain ⟨a₀, ha₀⟩ := hπ y.val
    let e : {x : ↥(π ⁻¹' S) // f x = y} ≃ ↥π.ker :=
      { toFun := fun x ↦ ⟨a₀⁻¹ * x.val.val, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, ha₀,
            show π x.val.val = y.val from congrArg Subtype.val x.property, inv_mul_cancel]⟩
        invFun := fun k ↦ ⟨⟨a₀ * k.val, by
          change π (a₀ * k.val) ∈ S
          rw [map_mul, MonoidHom.mem_ker.mp k.property, mul_one, ha₀]
          exact y.property⟩, Subtype.ext (by
          change π (a₀ * k.val) = y.val
          rw [map_mul, MonoidHom.mem_ker.mp k.property, mul_one, ha₀])⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (by group))
        right_inv := fun k ↦ Subtype.ext (by group) }
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr e
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv f),
    Fintype.card_sigma]
  simp [hfib, Nat.card_eq_fintype_card]

/-- In `DihedralFourCentralZModEight` ($D_8 \circ C_8$), there are exactly $8$ elements satisfying
$x^2 = 1$ (so $|\Omega_{\{1\}}(G)| = 8$). -/
theorem natCard_powSolSet_two_dihedralFourCentralZModEight :
    Nat.card (Monoid.powSolSet 2 DihedralFourCentralZModEight) = 8 := by
  let π := Group.CentralProduct.mkHom cpZ1 cpZ2 dihedralFourZModEightCenterEquiv
  let A₁ : Set (DihedralGroup 4) := {a | a ^ 2 = 1}
  let B₁ : Set (Multiplicative (ZMod 8)) := {b | b ^ 2 = 1}
  let A₂ : Set (DihedralGroup 4) := {a | a ^ 2 = DihedralGroup.r 2}
  let B₂ : Set (Multiplicative (ZMod 8)) := {b | b ^ 2 = Multiplicative.ofAdd 4}
  have hpre : π ⁻¹' Monoid.powSolSet 2 DihedralFourCentralZModEight = A₁ ×ˢ B₁ ∪ A₂ ×ˢ B₂ := by
    ext ⟨a, b⟩
    rw [Set.mem_preimage, Monoid.mem_powSolSet_iff, ← map_pow, ← MonoidHom.mem_ker,
      Group.CentralProduct.ker_mkHom, mem_centralProductDiag_d8_c8_iff, Prod.pow_mk]
    simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Prod.ext_iff, Prod.fst_one,
      Prod.snd_one, A₁, B₁, A₂, B₂]
  have hdisj : Disjoint (A₁ ×ˢ B₁) (A₂ ×ˢ B₂) := by
    rw [Set.disjoint_left]
    intro q hq1 hq2
    exact (by decide : (1 : DihedralGroup 4) ≠ DihedralGroup.r 2) (hq1.1.symm.trans hq2.1)
  have hfib := natCard_preimage_eq_natCard_mul_ker π (Group.CentralProduct.mkHom_surjective _ _ _)
    (Monoid.powSolSet 2 DihedralFourCentralZModEight)
  have hker_card : Nat.card ↥π.ker = 2 := by
    rw [Group.CentralProduct.ker_mkHom, Subgroup.natCard_centralProductDiag, natCard_zpowers_r_two]
  have hA1 : Nat.card ↥A₁ = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have hB1 : Nat.card ↥B₁ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hA2 : Nat.card ↥A₂ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hB2 : Nat.card ↥B₂ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hpre_card : Nat.card ↥(π ⁻¹' Monoid.powSolSet 2 DihedralFourCentralZModEight) = 16 := by
    rw [hpre, Nat.card_congr (Equiv.Set.union hdisj), Nat.card_sum,
      Nat.card_congr (Equiv.Set.prod A₁ B₁), Nat.card_prod,
      Nat.card_congr (Equiv.Set.prod A₂ B₂), Nat.card_prod, hA1, hB1, hA2, hB2]
  rw [hpre_card, hker_card] at hfib
  omega

/-- In `DihedralFourCentralZModEight` ($D_8 \circ C_8$), the subgroup $\Omega_1(2, G)$ has
cardinality $16$ (strictly larger than $|\Omega_{\{1\}}(2, G)| = 8$). -/
theorem natCard_top_ohm_two_one_dihedralFourCentralZModEight :
    Nat.card ↥((⊤ : Subgroup DihedralFourCentralZModEight).ohm 2 1) = 16 := by
  let π := Group.CentralProduct.mkHom cpZ1 cpZ2 dihedralFourZModEightCenterEquiv
  let ι₁ := Group.CentralProduct.inl cpZ1 cpZ2 dihedralFourZModEightCenterEquiv
  let ι₂ := Group.CentralProduct.inr cpZ1 cpZ2 dihedralFourZModEightCenterEquiv
  -- Step 1: Define the surjective parity homomorphism `ψ : D₈ ∘ C₈ →* Multiplicative (ZMod 2)`.
  let mod2 : DihedralGroup 4 × Multiplicative (ZMod 8) →* Multiplicative (ZMod 2) :=
    { toFun := fun q ↦
        Multiplicative.ofAdd
          (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd q.2))
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [← ofAdd_add] }
  have hdiag_le :
      Subgroup.centralProductDiag cpZ1 cpZ2 dihedralFourZModEightCenterEquiv ≤ mod2.ker := by
    intro q hq
    rw [mem_centralProductDiag_d8_c8_iff] at hq
    rw [MonoidHom.mem_ker]
    rcases hq with rfl | rfl
    · exact map_one mod2
    · change Multiplicative.ofAdd
        (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
          (Multiplicative.toAdd (Multiplicative.ofAdd (4 : ZMod 8)))) = 1
      decide
  let ψ : Group.CentralProduct cpZ1 cpZ2 dihedralFourZModEightCenterEquiv →*
      Multiplicative (ZMod 2) :=
    QuotientGroup.lift _ mod2 hdiag_le
  have hψ_mk : ∀ q, ψ (π q) = mod2 q := fun q ↦ by
    dsimp only [ψ, π]
    rw [Group.CentralProduct.mkHom_def]
    exact QuotientGroup.lift_mk' _ hdiag_le q
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd y) with hy | hy
    · exact ⟨1, by rw [map_one, ← ofAdd_toAdd y, hy, ofAdd_zero]⟩
    · refine ⟨π (1, Multiplicative.ofAdd 1), ?_⟩
      rw [hψ_mk, ← ofAdd_toAdd y, hy]
      decide
  -- Step 2: Identify `Ω₁(2, D₈ ∘ C₈)` with `ψ.ker`.
  have hohm_eq_ker : (⊤ : Subgroup DihedralFourCentralZModEight).ohm 2 1 = ψ.ker := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.ohm_le_iff]
      intro x _ hx
      rw [pow_one] at hx
      obtain ⟨⟨a₁, a₂⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective cpZ1 cpZ2
        dihedralFourZModEightCenterEquiv x
      change (π (a₁, a₂)) ^ 2 = 1 at hx
      rw [← map_pow, ← MonoidHom.mem_ker, Group.CentralProduct.ker_mkHom,
        mem_centralProductDiag_d8_c8_iff] at hx
      have hsq2 : a₂ ^ 2 = 1 ∨ a₂ ^ 2 = Multiplicative.ofAdd 4 := by
        rcases hx with h1 | h2
        · left; exact congrArg Prod.snd h1
        · right; exact congrArg Prod.snd h2
      have heven : ∀ u : Multiplicative (ZMod 8),
          (u ^ 2 = 1 ∨ u ^ 2 = Multiplicative.ofAdd 4) →
          ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd u) = 0 := by decide
      rw [MonoidHom.mem_ker, hψ_mk]
      change Multiplicative.ofAdd
        (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd a₂)) = 1
      rw [heven a₂ hsq2, ofAdd_zero]
    · intro x hx
      obtain ⟨⟨a₁, a₂⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective cpZ1 cpZ2
        dihedralFourZModEightCenterEquiv x
      rw [MonoidHom.mem_ker, hψ_mk] at hx
      change Multiplicative.ofAdd
        (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd a₂)) = 1 at hx
      have ha₂_zpow : a₂ ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 8)) := by
        have hcases : ∀ u : Multiplicative (ZMod 8),
            Multiplicative.ofAdd
              (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd u)) = 1 →
            u = 1 ∨ u = Multiplicative.ofAdd 2 ∨ u = Multiplicative.ofAdd 4 ∨
              u = Multiplicative.ofAdd 6 := by decide
        rcases hcases a₂ hx with rfl | rfl | rfl | rfl
        · exact one_mem _
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨3, by decide⟩
      have hinl_le : ι₁.range ≤ (⊤ : Subgroup DihedralFourCentralZModEight).ohm 2 1 := by
        rw [MonoidHom.range_eq_map, ← top_ohm_two_one_dihedralGroup_four]
        exact (Subgroup.map_ohm_le ι₁).trans (Subgroup.ohm_mono le_top)
      have hinr2_mem : ι₂ (Multiplicative.ofAdd 2) ∈
          (⊤ : Subgroup DihedralFourCentralZModEight).ohm 2 1 := by
        have hprod_sq : (ι₁ (DihedralGroup.r 1) * ι₂ (Multiplicative.ofAdd 2)) ^ (2 ^ 1) = 1 := by
          rw [pow_one, (Group.CentralProduct.commute_inl_inr _ _ _ _ _).mul_pow]
          have h12 : (DihedralGroup.r (1 : ZMod 4)) ^ 2 = DihedralGroup.r 2 := by decide
          have h22 : (Multiplicative.ofAdd (2 : ZMod 8)) ^ 2 = Multiplicative.ofAdd 4 := by decide
          rw [← map_pow, h12, ← map_pow, h22, ← inl_r_two_eq_inr_four, ← map_mul,
            show (DihedralGroup.r (2 : ZMod 4)) * DihedralGroup.r 2 = 1 by decide, map_one]
        have hprod_mem : ι₁ (DihedralGroup.r 1) * ι₂ (Multiplicative.ofAdd 2) ∈
            (⊤ : Subgroup DihedralFourCentralZModEight).ohm 2 1 :=
          Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top _) hprod_sq
        have hr1_mem : ι₁ (DihedralGroup.r 1) ∈
            (⊤ : Subgroup DihedralFourCentralZModEight).ohm 2 1 :=
          hinl_le ⟨DihedralGroup.r 1, rfl⟩
        simpa using mul_mem (inv_mem hr1_mem) hprod_mem
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha₂_zpow
      change π (a₁, (Multiplicative.ofAdd (2 : ZMod 8)) ^ k) ∈
        (⊤ : Subgroup DihedralFourCentralZModEight).ohm 2 1
      rw [show π (a₁, (Multiplicative.ofAdd (2 : ZMod 8)) ^ k) =
        ι₁ a₁ * ι₂ ((Multiplicative.ofAdd (2 : ZMod 8)) ^ k) by
        rw [Group.CentralProduct.inl_apply, Group.CentralProduct.inr_apply, ← map_mul,
          Prod.mk_mul_mk, mul_one, one_mul]]
      exact mul_mem (hinl_le ⟨a₁, rfl⟩) (by rw [map_zpow]; exact zpow_mem hinr2_mem k)
  -- Step 3: Compute `[D₈ ∘ C₈ : Ω₁(2, D₈ ∘ C₈)] = 2` and deduce `|Ω₁(2, D₈ ∘ C₈)| = 16`.
  have hidx : ((⊤ : Subgroup DihedralFourCentralZModEight).ohm 2 1).index = 2 := by
    change ((⊤ : Subgroup (Group.CentralProduct cpZ1 cpZ2 dihedralFourZModEightCenterEquiv)).ohm
      2 1).index = 2
    rw [hohm_eq_ker, Subgroup.index_ker, ψ.range_eq_top_of_surjective hψ_surj, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hmul := ((⊤ : Subgroup DihedralFourCentralZModEight).ohm 2 1).card_mul_index
  rw [hidx, natCard_dihedralFourCentralZModEight] at hmul
  omega

end Witnesses

end
