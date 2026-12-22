/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.LatticeNormalReflection.CyclicityDegree
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup

import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Subgroup Classification and Cyclicity Degree of Modular Maximal-Cyclic $p$-Groups

For a prime $p$ and $k \in \mathbb{N}$ satisfying $p \neq 2 \lor 0 < k$, this module completely
classifies the cyclic and non-cyclic subgroups of the modular maximal-cyclic $p$-group
$\mathrm{Mod}_{p, k}$ (`ModularMaximalCyclicGroup p k`, of order $p^{k+3}$) relative to its
index-$p$ cyclic base subgroup $B = \langle a \rangle \simeq_* \mathbb{Z}/p^{k+2}\mathbb{Z}$ and
first ohm subgroup $\Omega_1(\mathrm{Mod}_{p, k}) = \langle a^{p^{k+1}} \rangle \vee \langle s
\rangle$:

1. **First ohm subgroup**: $\Omega_1(\mathrm{Mod}_{p, k}) = \langle a^{p^{k+1}} \rangle \vee
   \langle s \rangle$, and every non-cyclic subgroup of $\mathrm{Mod}_{p, k}$ contains
   $\Omega_1(\mathrm{Mod}_{p, k})$.
2. **Complete subgroup classification**: every subgroup $H \le \mathrm{Mod}_{p, k}$ lies in one
   of four mutually disjoint families:
   - $k + 3$ cyclic subgroups contained in $B$;
   - $p$ cyclic subgroups $\langle (c p^{k+1}, 1) \rangle$ of order $p$ meeting $B$ trivially;
   - $(k + 1)(p - 1)$ cyclic non-base subgroups $\langle (m p^{k-r}, 1) \rangle$ ($0 \le r \le k$,
     $m \in (\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$) meeting $B$ nontrivially;
   - $k + 2$ non-cyclic subgroups $\langle a^{p^{k+1-r}}, s \rangle$ ($0 \le r \le k + 1$).
3. **Exact counts and Tărnăuceanu–Tóth formula**: $|\mathcal{C}(\mathrm{Mod}_{p, k})| =
   (k + 2)p + 2$, $|\mathcal{L}(\mathrm{Mod}_{p, k})| = (k + 2)p + k + 4$, and
   $$\mathrm{cdeg}(\mathrm{Mod}_{p, k}) = \frac{(k + 2)p + 2}{(k + 2)p + k + 4},$$
   specializing at $k = 0$ (odd $p$) to $\frac{p+1}{p+2}$ and in order-$p^n$ parameterization
   ($M_{p^n} = \mathrm{Mod}_{p, n - 3}$) to $\frac{(n-1)p + 2}{(n-1)p + n + 1}$.
4. **Parameter-sharpness and positive witnesses**: $(p, k) = (2, 0)$ gives $\mathrm{Mod}_{2, 0}
   \simeq_* D_4$ with $\mathrm{cdeg}(\mathrm{Mod}_{2, 0}) = 7/10 \neq 3/4$, contrasted with
   $\mathrm{Mod}_{2, 1}$ ($8/11$) and $\mathrm{Mod}_{3, 0}$ ($4/5$).

All results are proved unconditionally under standard Lean axioms.

## Main results

* `ModularMaximalCyclicGroup.top_ohm_one_eq`,
  `ModularMaximalCyclicGroup.top_ohm_one_le_of_not_isCyclic`,
  `ModularMaximalCyclicGroup.not_isCyclic_subgroup_iff`: first ohm subgroup and classification of
  non-cyclic subgroups.
* `ModularMaximalCyclicGroup.natCard_cyclicSubgroupSet`,
  `ModularMaximalCyclicGroup.natCard_subgroups`,
  `ModularMaximalCyclicGroup.cyclicityDegree`,
  `ModularMaximalCyclicGroup.cyclicityDegree_zero_of_odd`,
  `ModularMaximalCyclicGroup.cyclicityDegree_sub_three`: exact cyclic/total subgroup counts and
  cyclicity degree formulas.
* `ModularMaximalCyclicGroup.cyclicityDegree_two_zero`,
  `ModularMaximalCyclicGroup.cyclicityDegree_two_zero_ne`,
  `ModularMaximalCyclicGroup.cyclicityDegree_two_one`,
  `ModularMaximalCyclicGroup.cyclicityDegree_three_zero`: sharpness and positive witnesses.

## References

* [D. Gorenstein, *Finite Groups*][Gorenstein1968] (2007), American Mathematical Society 301, Ch. 5,
  Theorem 5.4.4, ISBN 978-0-8218-4342-0.
* M. Tărnăuceanu and L. Tóth, *Cyclicity degrees of finite groups*, Acta Mathematica Hungarica 145
  (2015), no. 2, 489--504, Theorem 3.3.2.
* Mihai-Silviu Lazorec, *Element orders in extraspecial groups*, arXiv:2405.04141 (2024) (source
  licensed under CC BY 4.0).

## Tags

modular maximal-cyclic group, p-group, ohm subgroup, subgroup lattice, cyclicity degree
-/

public section

namespace ModularMaximalCyclicGroup

private abbrev modBase (p k : ℕ) : Subgroup (ModularMaximalCyclicGroup p k) :=
  SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)

private abbrev modA (p k : ℕ) : ModularMaximalCyclicGroup p k :=
  SplitMetacyclicGroup.a (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)

private abbrev modS (p k : ℕ) : ModularMaximalCyclicGroup p k :=
  SplitMetacyclicGroup.s (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)

private abbrev modInl (p k : ℕ) (x : ZMod (p ^ (k + 2))) : ModularMaximalCyclicGroup p k :=
  SemidirectProduct.inl (Multiplicative.ofAdd x)

section Helpers

private lemma pow_prime_eq {p k : ℕ} (hp : p.Prime) (h : p ≠ 2 ∨ 0 < k)
    (g : ModularMaximalCyclicGroup p k) :
    ∃ u : (ZMod (p ^ (k + 2)))ˣ,
      g ^ p = modInl p k
        ((p : ZMod (p ^ (k + 2))) * Multiplicative.toAdd g.left * (u : ZMod (p ^ (k + 2)))) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · obtain ⟨u, hu⟩ := isUnit_one_add_val_mul_two_pow (h.resolve_left (by decide))
      (Multiplicative.toAdd g.right)
    exact ⟨u, by rw [sq_two, hu]; rfl⟩
  · exact ⟨1, by rw [pow_of_odd (hp.odd_of_ne_two hp2), Units.val_one, mul_one]⟩

private lemma prime_pow_succ_dvd_mul_iff {p k a : ℕ} (hp : p.Prime) :
    p ^ (k + 2) ∣ p * a ↔ p ^ (k + 1) ∣ a := by
  rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos]

private lemma pow_prime_eq_one_iff {p k : ℕ} (hp : p.Prime) (h : p ≠ 2 ∨ 0 < k)
    (g : ModularMaximalCyclicGroup p k) :
    g ^ p = 1 ↔ p ^ (k + 1) ∣ (Multiplicative.toAdd g.left).val := by
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨u, hu⟩ := pow_prime_eq hp h g
  rw [hu, ← SemidirectProduct.inl.map_one, SemidirectProduct.inl_injective.eq_iff, ← ofAdd_zero,
    Multiplicative.ofAdd.injective.eq_iff, Units.mul_left_eq_zero]
  have hmul : (p : ZMod (p ^ (k + 2))) * Multiplicative.toAdd g.left =
      ((p * (Multiplicative.toAdd g.left).val : ℕ) : ZMod (p ^ (k + 2))) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hmul, ZMod.natCast_eq_zero_iff, prime_pow_succ_dvd_mul_iff hp]

private lemma a_pow_prime_pow_eq_inl (p k t : ℕ) :
    (modA p k) ^ (p ^ t) = modInl p k ((p : ZMod (p ^ (k + 2))) ^ t) := by
  rw [modA, SplitMetacyclicGroup.a_def, ← map_pow]; congr 1
  apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]

private lemma natCard_zpowers_inl_prime_pow {p k t : ℕ} (hp : p.Prime) (ht : t ≤ k + 2) :
    Nat.card (Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ t))) = p ^ (k + 2 - t) := by
  have hp_ne : p ^ (k + 2) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have : NeZero (p ^ (k + 2)) := ⟨hp_ne⟩
  rw [Nat.card_zpowers, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  change addOrderOf ((p : ZMod (p ^ (k + 2))) ^ t) = p ^ (k + 2 - t)
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe (p ^ t) hp_ne,
    Nat.gcd_eq_right (Nat.pow_dvd_pow p ht), Nat.pow_div ht hp.pos]

private lemma mem_zpowers_inl_prime_pow_iff {p k t : ℕ} (hp : p.Prime) (ht : t ≤ k + 2)
    (x : ZMod (p ^ (k + 2))) :
    modInl p k x ∈ Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ t)) ↔
      p ^ t ∣ x.val := by
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨(q : ZMod (p ^ (k + 2))), ?_⟩⟩
  · have hx : x = ((p ^ t * i.val : ℕ) : ZMod (p ^ (k + 2))) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using
        Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective hi)
    rw [hx, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p ht)).mpr (dvd_mul_right _ _)
  · congr 2; rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul, Nat.cast_pow]

private lemma zpowers_inl_unit_mul {p k : ℕ} (u : (ZMod (p ^ (k + 2)))ˣ)
    (w : ZMod (p ^ (k + 2))) :
    Subgroup.zpowers (modInl p k ((u : ZMod (p ^ (k + 2))) * w)) =
      Subgroup.zpowers (modInl p k w) := by
  refine le_antisymm (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
  · rw [SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
    exact ⟨(u : ZMod (p ^ (k + 2))), by rw [mul_comm w]⟩
  · rw [SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
    refine ⟨((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))), ?_⟩
    congr 2; calc w = ((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) *
          ((u : ZMod (p ^ (k + 2))) * w) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := mul_comm _ _

private lemma normal_of_le_base {p k : ℕ} {A : Subgroup (ModularMaximalCyclicGroup p k)}
    (hA : A ≤ modBase p k) : A.Normal := by
  refine ⟨fun b hb g ↦ ?_⟩
  have hbr : b.right = 1 := (SplitMetacyclicGroup.mem_baseSubgroup_iff b).mp (hA hb)
  have hb_eq : b = SemidirectProduct.inl b.left := SemidirectProduct.ext rfl hbr
  have hg_eq : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
    SemidirectProduct.ext (by simp) (by simp)
  have hconj : g * b * g⁻¹ = SemidirectProduct.inl (SplitMetacyclicGroup.action (p ^ (k + 2)) p
      (scaleUnit p k) (scaleUnit_pow p k) g.right b.left) := by
    calc g * b * g⁻¹ = SemidirectProduct.inl g.left * (SemidirectProduct.inr g.right *
          SemidirectProduct.inl b.left * (SemidirectProduct.inr g.right)⁻¹) *
          (SemidirectProduct.inl g.left)⁻¹ := by
          conv_lhs => rw [hb_eq, hg_eq]
          rw [mul_inv_rev, mul_assoc, mul_assoc, mul_assoc]
          congr 1; rw [← mul_assoc (SemidirectProduct.inr g.right), ← mul_assoc]
      _ = SemidirectProduct.inl g.left * SemidirectProduct.inl (SplitMetacyclicGroup.action
            (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k) g.right b.left) *
            (SemidirectProduct.inl g.left)⁻¹ := by
          rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut]
      _ = SemidirectProduct.inl (SplitMetacyclicGroup.action (p ^ (k + 2)) p
            (scaleUnit p k) (scaleUnit_pow p k) g.right b.left) := by
          rw [← map_inv, ← map_mul, ← map_mul]
          exact congrArg SemidirectProduct.inl (mul_inv_cancel_comm _ _)
  rw [hconj]; refine Subgroup.zpowers_le.mpr (hb_eq ▸ hb) ?_
  rw [← ofAdd_toAdd b.left, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
  refine ⟨((scaleUnit p k ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) :
      (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))), ?_⟩
  congr 1; apply Multiplicative.toAdd.injective
  simp only [SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd, mul_comm]

private lemma natCard_modBase {p k : ℕ} (hp : p.Prime) :
    Nat.card (modBase p k) = p ^ (k + 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_congr (SplitMetacyclicGroup.baseSubgroupMulEquiv (p ^ (k + 2)) p
      (scaleUnit p k) (scaleUnit_pow p k)).toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

private lemma not_le_modBase_of_mem_right_one {p k : ℕ} (hp : p.Prime)
    {H : Subgroup (ModularMaximalCyclicGroup p k)} {g : ModularMaximalCyclicGroup p k}
    (hgH : g ∈ H) (hgr : g.right = Multiplicative.ofAdd (1 : ZMod p)) :
    ¬ H ≤ modBase p k := fun hle ↦ by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  have h1 : g.right = 1 := (SplitMetacyclicGroup.mem_baseSubgroup_iff g).mp (hle hgH)
  exact one_ne_zero (Multiplicative.ofAdd.injective (hgr.symm.trans h1))

private lemma prime_dvd_of_zpow_mem_modBase {p k : ℕ} {y : ModularMaximalCyclicGroup p k}
    (hyr : y.right = Multiplicative.ofAdd (1 : ZMod p)) {z : ℤ}
    (hyz : y ^ z ∈ modBase p k) : (p : ℤ) ∣ z := by
  have h1 : SemidirectProduct.rightHom (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p
      (scaleUnit p k) (scaleUnit_pow p k)) (y ^ z) = 1 :=
    (SplitMetacyclicGroup.mem_baseSubgroup_iff _).mp hyz
  rw [map_zpow] at h1
  change y.right ^ z = 1 at h1
  have hz_add : z • (1 : ZMod p) = 0 := by
    have h2 := congrArg Multiplicative.toAdd h1
    rwa [toAdd_zpow, hyr, toAdd_ofAdd, toAdd_one] at h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp (by simpa [zsmul_eq_mul] using hz_add)

private lemma inv_inl_mul_eq_modS {p k : ℕ} {g : ModularMaximalCyclicGroup p k}
    (hgr : g.right = Multiplicative.ofAdd (1 : ZMod p)) :
    (SemidirectProduct.inl (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p
      (scaleUnit p k) (scaleUnit_pow p k)) g.left)⁻¹ * g = modS p k := by
  rw [inv_mul_eq_iff_eq_mul]
  exact SemidirectProduct.ext (by simp) (by simp [hgr])

private lemma eq_zpowers_of_le_base {p k : ℕ} (hp : p.Prime)
    {A : Subgroup (ModularMaximalCyclicGroup p k)} (hA : A ≤ modBase p k) :
    ∃ r : Fin (k + 3), Nat.card A = p ^ r.val ∧
      A = Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 2 - r.val))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdvd : Nat.card A ∣ p ^ (k + 2) := by
    have hle := (A.subgroupOf (modBase p k)).card_subgroup_dvd_card
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv, natCard_modBase hp] at hle
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  let Z : Subgroup (ModularMaximalCyclicGroup p k) :=
    Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 2 - r)))
  have hZ_le : Z ≤ modBase p k :=
    Subgroup.zpowers_le.mpr (by rw [SplitMetacyclicGroup.mem_baseSubgroup_iff]; rfl)
  have hsubEq : A.subgroupOf (modBase p k) = Z.subgroupOf (modBase p k) := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le).toEquiv,
      natCard_zpowers_inl_prime_pow hp (by omega), show k + 2 - (k + 2 - r) = r by omega, hr]
  have hmap := congrArg (Subgroup.map (modBase p k).subtype) hsubEq
  rw [Subgroup.map_subgroupOf_eq_of_le hA, Subgroup.map_subgroupOf_eq_of_le hZ_le] at hmap
  exact ⟨⟨r, by omega⟩, hr, hmap⟩

private lemma rightHom_map_eq_top_of_not_le_base {p k : ℕ} (hp : p.Prime)
    {H : Subgroup (ModularMaximalCyclicGroup p k)} (hH : ¬ H ≤ modBase p k) :
    H.map (SemidirectProduct.rightHom (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p
      (scaleUnit p k) (scaleUnit_pow p k))) = ⊤ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hne : H.map (SemidirectProduct.rightHom (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p
      (scaleUnit p k) (scaleUnit_pow p k))) ≠ ⊥ := fun hbot ↦ hH fun x hx ↦
    (SplitMetacyclicGroup.mem_baseSubgroup_iff x).mpr
      (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem _ hx))
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let instF : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by rw [hcard]; exact hp⟩
  exact (@Subgroup.eq_bot_or_eq_top_of_prime_card (Multiplicative (ZMod p)) _ _ instF).resolve_left
    hne

private lemma natCard_eq_mul_prime_of_not_le_base {p k : ℕ} (hp : p.Prime)
    {H : Subgroup (ModularMaximalCyclicGroup p k)} (hH : ¬ H ≤ modBase p k) :
    Nat.card H = Nat.card ↥(H ⊓ modBase p k) * p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let φ := (SemidirectProduct.rightHom (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p
    (scaleUnit p k) (scaleUnit_pow p k))).domRestrict H
  have hsurj : Function.Surjective φ := fun y ↦ by
    rcases (rightHom_map_eq_top_of_not_le_base hp hH ▸ Subgroup.mem_top y) with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, hxy⟩
  have hker : φ.ker = (H ⊓ modBase p k).subgroupOf H := by
    ext ⟨x, hx⟩; exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  have hker_card : Nat.card φ.ker = Nat.card ↥(H ⊓ modBase p k) := by
    rw [hker]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  have hq_card : Nat.card (H ⧸ φ.ker) = p := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rwa [hq_card, hker_card, mul_comm] at hmul

private lemma inf_base_sup_zpowers_eq {p k : ℕ} {A : Subgroup (ModularMaximalCyclicGroup p k)}
    (hA : A ≤ modBase p k) {y : ModularMaximalCyclicGroup p k}
    (hyr : y.right = Multiplicative.ofAdd (1 : ZMod p)) (hyp : y ^ p ∈ A) :
    (A ⊔ Subgroup.zpowers y) ⊓ modBase p k = A := by
  have : A.Normal := normal_of_le_base hA; refine le_antisymm ?_ (le_inf le_sup_left hA)
  intro w ⟨hw_sup, hw_B⟩
  have hperm := Subgroup.ArePermutable.of_normal_left (H := A) (Subgroup.zpowers y)
  change w ∈ ((A ⊔ Subgroup.zpowers y : Subgroup (ModularMaximalCyclicGroup p k)) :
    Set (ModularMaximalCyclicGroup p k)) at hw_sup
  rw [hperm.coe_sup_eq_mul] at hw_sup; rcases Set.mem_mul.mp hw_sup with ⟨a₀, ha₀, b₀, hb₀, rfl⟩
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb₀
  have hyz_B : y ^ z ∈ modBase p k := by
    have hmul := (modBase p k).mul_mem ((modBase p k).inv_mem (hA ha₀)) hw_B
    simpa [inv_mul_cancel_left] using hmul
  obtain ⟨q, rfl⟩ := prime_dvd_of_zpow_mem_modBase hyr hyz_B
  exact A.mul_mem ha₀ (by rw [zpow_mul, zpow_natCast]; exact A.zpow_mem hyp q)

private lemma not_isCyclic_ohm_one_aux {p k : ℕ} (hp : p.Prime) :
    ¬ IsCyclic ((Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 1))) ⊔
      Subgroup.zpowers (modS p k) : Subgroup (ModularMaximalCyclicGroup p k))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let Ω : Subgroup (ModularMaximalCyclicGroup p k) :=
    Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 1))) ⊔
      Subgroup.zpowers (modS p k)
  intro hcyc
  have hs_card : Nat.card (Subgroup.zpowers (modS p k)) = p := by
    rw [Nat.card_zpowers, modS, SplitMetacyclicGroup.s_def,
      orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    exact ZMod.addOrderOf_one p
  have hsub_eq : (Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 1)))).subgroupOf
      Ω = (Subgroup.zpowers (modS p k)).subgroupOf Ω := by
    rw [@IsCyclic.subgroup_eq_iff_card_eq _ _ hcyc _ _ inferInstance inferInstance,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : _ ≤ Ω)).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : _ ≤ Ω)).toEquiv,
      ← commutator_eq_zpowers, natCard_commutator hp k, hs_card]
  have hmap := congrArg (Subgroup.map Ω.subtype) hsub_eq
  rw [Subgroup.map_subgroupOf_eq_of_le le_sup_left, Subgroup.map_subgroupOf_eq_of_le le_sup_right]
    at hmap
  have hsr : (modS p k).right = 1 := (SplitMetacyclicGroup.mem_baseSubgroup_iff (modS p k)).mp
    (Subgroup.zpowers_le.mpr rfl (hmap.symm ▸ Subgroup.mem_zpowers (modS p k)))
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  exact one_ne_zero (Multiplicative.ofAdd.injective hsr)

end Helpers

/-- For every prime $p$ and $k \in \mathbb{N}$ with $p \neq 2 \lor 0 < k$, the first ohm
subgroup $\Omega_1(\mathrm{Mod}_{p, k})$ equals
$\langle a^{p^{k+1}} \rangle \sqcup \langle s \rangle$. -/
theorem top_ohm_one_eq {p k : ℕ} [Fact p.Prime] (h : p ≠ 2 ∨ 0 < k) :
    (⊤ : Subgroup (ModularMaximalCyclicGroup p k)).ohm p 1 =
      Subgroup.zpowers
          ((SplitMetacyclicGroup.a (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)) ^
            (p ^ (k + 1))) ⊔
        Subgroup.zpowers
          (SplitMetacyclicGroup.s (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)) := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  refine le_antisymm ?_ (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
  · rw [Subgroup.ohm_le_iff]; intro g _ hg_pow
    rw [pow_one, pow_prime_eq_one_iff hp h] at hg_pow; obtain ⟨c, hc⟩ := hg_pow
    have hz_pow : (modA p k ^ (p ^ (k + 1))) ^ c = modInl p k
        ((c : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) := by
      rw [a_pow_prime_pow_eq_inl, ← map_pow]; congr 1
      apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul, mul_comm]
    have hs_pow : modS p k ^ (Multiplicative.toAdd g.right).val =
        SemidirectProduct.inr g.right := by
      rw [modS, SplitMetacyclicGroup.s_def, ← map_pow]; congr 1
      apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
    have hg_eq : g = (modA p k ^ (p ^ (k + 1))) ^ c *
        modS p k ^ (Multiplicative.toAdd g.right).val := by
      rw [hz_pow, hs_pow]
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by simp)
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, toAdd_mul, toAdd_ofAdd, SemidirectProduct.left_inr,
        toAdd_one, add_zero]
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left), hc, Nat.cast_mul, Nat.cast_pow]
      ring
    rw [hg_eq]; exact mul_mem (le_sup_left (α := Subgroup (ModularMaximalCyclicGroup p k))
      (pow_mem (Subgroup.mem_zpowers _) c)) (le_sup_right
        (α := Subgroup (ModularMaximalCyclicGroup p k)) (pow_mem (Subgroup.mem_zpowers _) _))
  · refine Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top _) ?_
    rw [pow_one, pow_prime_eq_one_iff hp h, a_pow_prime_pow_eq_inl]
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd]
    rw [← Nat.cast_pow, ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega))]
  · refine Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top _) ?_
    rw [pow_one, pow_prime_eq_one_iff hp h]; simp

section ClassificationFamilies

private def orderPSubgroup (p k : ℕ) (c : ZMod p) : Subgroup (ModularMaximalCyclicGroup p k) :=
  Subgroup.zpowers ⟨Multiplicative.ofAdd
    ((c.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)), Multiplicative.ofAdd 1⟩

private lemma orderPSubgroup_props {p k : ℕ} (hp : p.Prime) (h : p ≠ 2 ∨ 0 < k) (c : ZMod p) :
    ¬ orderPSubgroup p k c ≤ modBase p k ∧ orderPSubgroup p k c ⊓ modBase p k = ⊥ ∧
      Nat.card (orderPSubgroup p k c) = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let g : ModularMaximalCyclicGroup p k := ⟨Multiplicative.ofAdd
    ((c.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)), Multiplicative.ofAdd 1⟩
  have hg_pow : g ^ p = 1 := by
    rw [pow_prime_eq_one_iff hp h]
    simp only [g, toAdd_ofAdd]
    rw [← Nat.cast_pow, ← Nat.cast_mul, mul_comm c.val, ZMod.val_natCast_of_lt (by
      have hlt := c.val_lt
      nlinarith [pow_pos hp.pos (k + 1),
        show p ^ (k + 2) = p * p ^ (k + 1) from pow_succ' p (k + 1)])]
    exact dvd_mul_right _ _
  have hg_ne : g ≠ 1 := fun h1 ↦ by
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
    exact one_ne_zero (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h1))
  have hcard : Nat.card (orderPSubgroup p k c) = p := by
    change Nat.card (Subgroup.zpowers g) = p
    rw [Nat.card_zpowers]
    exact ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hg_pow)).resolve_left
      fun h1 ↦ hg_ne (orderOf_eq_one_iff.mp h1)
  have hnotB : ¬ orderPSubgroup p k c ≤ modBase p k :=
    not_le_modBase_of_mem_right_one hp (Subgroup.mem_zpowers g) rfl
  have hinf : orderPSubgroup p k c ⊓ modBase p k = ⊥ := by
    have hdvd := Subgroup.card_dvd_of_le
      (inf_le_left : orderPSubgroup p k c ⊓ modBase p k ≤ orderPSubgroup p k c)
    rw [hcard] at hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exact (Subgroup.eq_bot_iff_card _).mpr h1
    · have heq : orderPSubgroup p k c ⊓ modBase p k = orderPSubgroup p k c :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp_eq, hcard])
      exact absurd (heq ▸ inf_le_right) hnotB
  exact ⟨hnotB, hinf, hcard⟩

private lemma orderPSubgroup_injective {p k : ℕ} (hp : p.Prime) (h : p ≠ 2 ∨ 0 < k) :
    Function.Injective (orderPSubgroup p k) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro c₁ c₂ heq
  let g₁ : ModularMaximalCyclicGroup p k := ⟨Multiplicative.ofAdd
    ((c₁.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)), Multiplicative.ofAdd 1⟩
  let g₂ : ModularMaximalCyclicGroup p k := ⟨Multiplicative.ofAdd
    ((c₂.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)), Multiplicative.ofAdd 1⟩
  have hprod : g₂ * g₁⁻¹ ∈ orderPSubgroup p k c₁ ⊓ modBase p k :=
    Subgroup.mem_inf.mpr ⟨(orderPSubgroup p k c₁).mul_mem (heq ▸ Subgroup.mem_zpowers g₂)
      ((orderPSubgroup p k c₁).inv_mem (Subgroup.mem_zpowers g₁)),
      (SplitMetacyclicGroup.mem_baseSubgroup_iff _).mpr
        (by rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right]; exact mul_inv_cancel _)⟩
  rw [(orderPSubgroup_props (k := k) hp h c₁).2.1, Subgroup.mem_bot] at hprod
  have hleft := congrArg (fun x : ModularMaximalCyclicGroup p k ↦ Multiplicative.toAdd x.left)
    (eq_of_mul_inv_eq_one hprod)
  simp only [g₁, g₂, toAdd_ofAdd] at hleft
  have hdvd : ((p ^ (k + 2) : ℕ) : ℤ) ∣
      (c₂.val : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) - (c₁.val : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (k + 2))).mp (by push_cast; rw [hleft, sub_self])
  have hp_dvd : (p : ℤ) ∣ (c₂.val : ℤ) - c₁.val := by
    rw [pow_succ', Nat.cast_mul, ← sub_mul] at hdvd
    exact (mul_dvd_mul_iff_right (pow_pos (Nat.cast_pos.mpr hp.pos) (k + 1)).ne').mp hdvd
  have hmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
  push_cast at hmod
  simp only [ZMod.natCast_zmod_val] at hmod
  exact (sub_eq_zero.mp hmod).symm

private def cyclicNonBaseGen (p k : ℕ) (r : Fin (k + 1)) (m : {x : ZMod p // x ≠ 0}) :
    ModularMaximalCyclicGroup p k :=
  ⟨Multiplicative.ofAdd ((m.val.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k - r.val)),
    Multiplicative.ofAdd 1⟩

private def cyclicNonBaseSubgroup (p k : ℕ) (r : Fin (k + 1)) (m : {x : ZMod p // x ≠ 0}) :
    Subgroup (ModularMaximalCyclicGroup p k) := Subgroup.zpowers (cyclicNonBaseGen p k r m)

private lemma cyclicNonBaseSubgroup_props {p k : ℕ} (hp : p.Prime) (h : p ≠ 2 ∨ 0 < k)
    (r : Fin (k + 1)) (m : {x : ZMod p // x ≠ 0}) :
    ¬ cyclicNonBaseSubgroup p k r m ≤ modBase p k ∧
      cyclicNonBaseSubgroup p k r m ⊓ modBase p k =
        Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 1 - r.val))) ∧
      Nat.card (cyclicNonBaseSubgroup p k r m) = p ^ (r.val + 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let g := cyclicNonBaseGen p k r m
  have hm_unit : IsUnit (m.val.val : ZMod (p ^ (k + 2))) := by
    rw [ZMod.isUnit_iff_coprime]
    have hm_pos : 0 < m.val.val :=
        Nat.pos_of_ne_zero fun h0 ↦ m.property ((ZMod.val_eq_zero _).mp h0)
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm_pos m.val.val_lt)).symm.pow_right
      (k + 2)
  obtain ⟨u, hu⟩ := pow_prime_eq hp h g
  obtain ⟨u_m, hu_m⟩ := hm_unit
  have hgp_eq : g ^ p = modInl p k (((u_m * u : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) *
      (p : ZMod (p ^ (k + 2))) ^ (k + 1 - r.val)) := by
    have hpow : (p : ZMod (p ^ (k + 2))) ^ (k + 1 - r.val) =
        (p : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k - r.val) := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, show p ^ (k + 1 - r.val) =
        p * p ^ (k - r.val) from by rw [show k + 1 - r.val = (k - r.val) + 1 by omega, pow_succ']]
    have hmul_eq : (p : ZMod (p ^ (k + 2))) * Multiplicative.toAdd g.left *
        (u : ZMod (p ^ (k + 2))) = ((u_m * u : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1 - r.val) := by
      simp only [g, cyclicNonBaseGen, toAdd_ofAdd]
      rw [Units.val_mul, hu_m, hpow]
      ring
    rw [hu, hmul_eq]
  have hgp_zp : Subgroup.zpowers (g ^ p) =
      Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 1 - r.val))) :=
    hgp_eq ▸ zpowers_inl_unit_mul (u_m * u) _
  have hnotB : ¬ cyclicNonBaseSubgroup p k r m ≤ modBase p k :=
    not_le_modBase_of_mem_right_one hp (Subgroup.mem_zpowers g) rfl
  have hinf : cyclicNonBaseSubgroup p k r m ⊓ modBase p k =
      Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 1 - r.val))) := by
    rw [← hgp_zp]
    refine le_antisymm ?_
      (le_inf (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers g) p))
        (Subgroup.zpowers_le.mpr (by rw [SplitMetacyclicGroup.mem_baseSubgroup_iff, hgp_eq]; rfl)))
    intro x ⟨hx_g, hx_B⟩
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx_g
    obtain ⟨q, rfl⟩ := prime_dvd_of_zpow_mem_modBase (y := g) rfl hx_B
    rw [zpow_mul, zpow_natCast]
    exact Subgroup.zpow_mem_zpowers _ q
  have hcard : Nat.card (cyclicNonBaseSubgroup p k r m) = p ^ (r.val + 2) := by
    rw [natCard_eq_mul_prime_of_not_le_base hp hnotB, hinf,
      natCard_zpowers_inl_prime_pow hp (by omega),
      show k + 2 - (k + 1 - r.val) = r.val + 1 by omega, ← pow_succ]
  exact ⟨hnotB, hinf, hcard⟩

private lemma cyclicNonBaseSubgroup_injective {p k : ℕ} (hp : p.Prime) (h : p ≠ 2 ∨ 0 < k) :
    Function.Injective (fun p' : Fin (k + 1) × {x : ZMod p // x ≠ 0} ↦
      cyclicNonBaseSubgroup p k p'.1 p'.2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rintro ⟨r₁, m₁⟩ ⟨r₂, m₂⟩ heq
  dsimp only at heq
  have hc₁ := (cyclicNonBaseSubgroup_props hp h r₁ m₁).2.2
  rw [heq, (cyclicNonBaseSubgroup_props hp h r₂ m₂).2.2] at hc₁
  have hr_eq : r₁ = r₂ := Fin.ext (by have := Nat.pow_right_injective hp.one_lt hc₁; omega)
  subst hr_eq
  let b := cyclicNonBaseGen p k r₁ m₂ * (cyclicNonBaseGen p k r₁ m₁)⁻¹
  have hprod_in_B : b ∈ cyclicNonBaseSubgroup p k r₁ m₁ ⊓ modBase p k :=
    Subgroup.mem_inf.mpr ⟨(cyclicNonBaseSubgroup p k r₁ m₁).mul_mem (heq ▸ Subgroup.mem_zpowers _)
      ((cyclicNonBaseSubgroup p k r₁ m₁).inv_mem (Subgroup.mem_zpowers _)),
      (SplitMetacyclicGroup.mem_baseSubgroup_iff _).mpr
        (by rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right]; exact mul_inv_cancel _)⟩
  rw [(cyclicNonBaseSubgroup_props hp h r₁ m₁).2.1] at hprod_in_B
  have hbr : b.right = 1 := (SplitMetacyclicGroup.mem_baseSubgroup_iff b).mp <|
    (Subgroup.zpowers_le.mpr rfl : Subgroup.zpowers (modInl p k
      ((p : ZMod (p ^ (k + 2))) ^ (k + 1 - r₁.val))) ≤ modBase p k) hprod_in_B
  have hb_eq : b = SemidirectProduct.inl b.left := SemidirectProduct.ext rfl hbr
  rw [hb_eq, ← ofAdd_toAdd b.left] at hprod_in_B
  have hb_dvd := (mem_zpowers_inl_prime_pow_iff hp (by omega) _).mp hprod_in_B
  have hleft_b : Multiplicative.toAdd b.left =
      ((m₂.val.val : ZMod (p ^ (k + 2))) - m₁.val.val) * (p : ZMod (p ^ (k +
          2))) ^ (k - r₁.val) := by
    have hmul : cyclicNonBaseGen p k r₁ m₂ = b * cyclicNonBaseGen p k r₁ m₁ := by
      dsimp only [b]; group
    have hl := congrArg (fun x : ModularMaximalCyclicGroup p k ↦ Multiplicative.toAdd x.left) hmul
    rw [SemidirectProduct.mul_left, hbr, map_one, MulAut.one_apply, toAdd_mul] at hl
    change Multiplicative.toAdd (cyclicNonBaseGen p k r₁ m₂).left =
      Multiplicative.toAdd b.left + Multiplicative.toAdd (cyclicNonBaseGen p k r₁ m₁).left at hl
    simp only [cyclicNonBaseGen, toAdd_ofAdd] at hl
    exact (eq_sub_of_add_eq hl.symm).trans (by ring)
  let π := ZMod.castHom (Nat.pow_dvd_pow p (by omega : k + 1 - r₁.val ≤ k + 2))
    (ZMod (p ^ (k + 1 - r₁.val)))
  have hπ0 : π (Multiplicative.toAdd b.left) = 0 := by
    obtain ⟨q, hq⟩ := hb_dvd
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd b.left), hq, map_natCast]
    simp
  rw [hleft_b] at hπ0
  have hdvd_diff : ((p ^ (k + 1 - r₁.val) : ℕ) : ℤ) ∣
      ((m₂.val.val : ℤ) - m₁.val.val) * ((p ^ (k - r₁.val) : ℕ) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast : ((((m₂.val.val : ℤ) - m₁.val.val) * ((p ^ (k - r₁.val) : ℕ) : ℤ) : ℤ) :
        ZMod (p ^ (k + 1 - r₁.val))) = π (((m₂.val.val : ZMod (p ^ (k + 2))) - m₁.val.val) *
          (p : ZMod (p ^ (k + 2))) ^ (k - r₁.val)) := by
      rw [map_mul, map_sub, map_pow, map_natCast, map_natCast, map_natCast]
      push_cast
      rfl
    exact hcast.trans hπ0
  have hp_dvd : (p : ℤ) ∣ (m₂.val.val : ℤ) - m₁.val.val := by
    rw [show k + 1 - r₁.val = (k - r₁.val) + 1 by omega, pow_succ', Nat.cast_mul] at hdvd_diff
    exact (mul_dvd_mul_iff_right
      (pow_pos (Nat.cast_pos.mpr hp.pos) (k - r₁.val)).ne').mp hdvd_diff
  have hmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
  push_cast at hmod
  simp only [ZMod.natCast_zmod_val, sub_eq_zero] at hmod
  exact Prod.ext rfl (Subtype.ext hmod.symm)

private def nonCyclicSubgroup (p k : ℕ) (r : Fin (k + 2)) :
    Subgroup (ModularMaximalCyclicGroup p k) :=
  Subgroup.zpowers ((modA p k) ^ (p ^ (k + 1 - r.val))) ⊔ Subgroup.zpowers (modS p k)

private lemma pow_prime_pow_succ_mem_nonCyclicSubgroup {p k : ℕ} (r : Fin (k + 2)) :
    modA p k ^ (p ^ (k + 1)) ∈ nonCyclicSubgroup p k r := by
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p (by omega : k + 1 - r.val ≤ k + 1)
  rw [hq, pow_mul]
  exact le_sup_left (α := Subgroup (ModularMaximalCyclicGroup p k))
    (pow_mem (Subgroup.mem_zpowers _) q)

private lemma nonCyclicSubgroup_props {p k : ℕ} (hp : p.Prime) (r : Fin (k + 2)) :
    ¬ IsCyclic (nonCyclicSubgroup p k r) ∧ ¬ nonCyclicSubgroup p k r ≤ modBase p k ∧
      Nat.card (nonCyclicSubgroup p k r) = p ^ (r.val + 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hnotCyc : ¬ IsCyclic (nonCyclicSubgroup p k r) := fun hcyc ↦ by
    have hΩ_le : Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 1))) ⊔
        Subgroup.zpowers (modS p k) ≤ nonCyclicSubgroup p k r :=
      sup_le (Subgroup.zpowers_le.mpr (by
        rw [← a_pow_prime_pow_eq_inl]
        exact pow_prime_pow_succ_mem_nonCyclicSubgroup r)) le_sup_right
    exact not_isCyclic_ohm_one_aux hp (@Subgroup.isCyclic_of_le _ _ _ _ hΩ_le hcyc)
  have hnotB : ¬ nonCyclicSubgroup p k r ≤ modBase p k :=
    not_le_modBase_of_mem_right_one hp (le_sup_right (α := Subgroup (ModularMaximalCyclicGroup p k))
      (Subgroup.mem_zpowers (modS p k))) rfl
  have hs_pow : modS p k ^ p = 1 := by
    rw [modS, SplitMetacyclicGroup.s_def, ← map_pow, ← SemidirectProduct.inr.map_one]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [nsmul_eq_mul]
  have hle_B : Subgroup.zpowers ((modA p k) ^ (p ^ (k + 1 - r.val))) ≤ modBase p k := by
    rw [a_pow_prime_pow_eq_inl, Subgroup.zpowers_le, SplitMetacyclicGroup.mem_baseSubgroup_iff]
    rfl
  have hinf : nonCyclicSubgroup p k r ⊓ modBase p k =
      Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 1 - r.val))) := by
    rw [nonCyclicSubgroup, inf_base_sup_zpowers_eq hle_B rfl (hs_pow ▸ one_mem _),
      a_pow_prime_pow_eq_inl]
  have hcard : Nat.card (nonCyclicSubgroup p k r) = p ^ (r.val + 2) := by
    rw [natCard_eq_mul_prime_of_not_le_base hp hnotB, hinf,
      natCard_zpowers_inl_prime_pow hp (by omega),
      show k + 2 - (k + 1 - r.val) = r.val + 1 by omega, ← pow_succ]
  exact ⟨hnotCyc, hnotB, hcard⟩

private lemma nonCyclicSubgroup_injective {p k : ℕ} (hp : p.Prime) :
    Function.Injective (nonCyclicSubgroup p k) := fun r₁ r₂ heq ↦ by
  have hc₁ := (nonCyclicSubgroup_props hp r₁).2.2
  rw [heq, (nonCyclicSubgroup_props hp r₂).2.2] at hc₁
  exact Fin.ext (by have := Nat.pow_right_injective hp.one_lt hc₁; omega)

private lemma prime_pow_dvd_left_of_pow_prime_mem_zpowers {p k : ℕ} (hp : p.Prime)
    (h : p ≠ 2 ∨ 0 < k) (r : Fin (k + 1)) {g : ModularMaximalCyclicGroup p k}
    (hgp : g ^ p ∈ Subgroup.zpowers (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 1 - r.val)))) :
    p ^ (k - r.val) ∣ (Multiplicative.toAdd g.left).val := by
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨u, hu⟩ := pow_prime_eq hp h g
  rw [hu] at hgp
  have hgp_dvd := (mem_zpowers_inl_prime_pow_iff hp (by omega) _).mp hgp
  let π := ZMod.castHom (Nat.pow_dvd_pow p (by omega : k + 1 - r.val ≤ k + 2))
    (ZMod (p ^ (k + 1 - r.val)))
  have hπ_y : π ((p : ZMod (p ^ (k + 2))) * Multiplicative.toAdd g.left *
      (u : ZMod (p ^ (k + 2)))) = 0 := by
    obtain ⟨q₁, hq₁⟩ := hgp_dvd
    rw [← ZMod.natCast_zmod_val ((p : ZMod (p ^ (k + 2))) * Multiplicative.toAdd g.left *
      (u : ZMod (p ^ (k + 2)))), hq₁, map_natCast]
    simp
  have hπ_px : π ((p : ZMod (p ^ (k + 2))) * Multiplicative.toAdd g.left) = 0 := by
    rw [map_mul] at hπ_y
    exact (u.map π).isUnit.mul_left_eq_zero.mp (by simpa using hπ_y)
  have hdvd_px : p ^ (k + 1 - r.val) ∣ p * (Multiplicative.toAdd g.left).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hπ_px
  rw [show k + 1 - r.val = (k - r.val) + 1 by omega, pow_succ'] at hdvd_px
  exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd_px

private lemma subgroup_not_le_base_dichotomy {p k : ℕ} (hp : p.Prime) (h : p ≠ 2 ∨ 0 < k)
    {H : Subgroup (ModularMaximalCyclicGroup p k)} (hH : ¬ H ≤ modBase p k) :
    (H ⊓ modBase p k = ⊥ ∧ ∃ c : ZMod p, H = orderPSubgroup p k c) ∨
    (H ⊓ modBase p k ≠ ⊥ ∧ IsCyclic H ∧
      ∃ r : Fin (k + 1), ∃ m : {x : ZMod p // x ≠ 0}, H = cyclicNonBaseSubgroup p k r m) ∨
    (¬ IsCyclic H ∧ ∃ r : Fin (k + 2), H = nonCyclicSubgroup p k r) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  -- Step 1: pick a lift `g ∈ H` projecting to `1 ∈ ZMod p` and parametrize `H ⊓ B` by its order.
  obtain ⟨g, hgH, hgr⟩ : ∃ g ∈ H, g.right = Multiplicative.ofAdd (1 : ZMod p) := by
    rcases (rightHom_map_eq_top_of_not_le_base hp hH ▸ Subgroup.mem_top
      (Multiplicative.ofAdd (1 : ZMod p))) with ⟨g, hg, hgr⟩
    exact ⟨g, hg, hgr⟩
  obtain ⟨t, ht_card, ht_eq⟩ := eq_zpowers_of_le_base hp (inf_le_right : H ⊓ modBase p k ≤ _)
  have hH_card : Nat.card H = p ^ t.val * p := by
    rw [natCard_eq_mul_prime_of_not_le_base hp hH, ht_card]
  rcases Nat.eq_zero_or_pos t.val with ht0 | ht_pos
  -- Case 1: `t = 0`, so `H ⊓ B = ⊥` and `H` is cyclic of order `p`.
  · left
    have hinf_bot : H ⊓ modBase p k = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr (by rw [ht_card, ht0, pow_zero])
    have hH_p : Nat.card H = p := by rw [hH_card, ht0, pow_zero, one_mul]
    have hg_pow : g ^ p = 1 := by
      have h1 : (⟨g, hgH⟩ : H) ^ Nat.card H = 1 := by
        let _ := Fintype.ofFinite H
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      exact congrArg Subtype.val (hH_p ▸ h1)
    obtain ⟨c₀, hc₀⟩ := (pow_prime_eq_one_iff hp h g).mp hg_pow
    have hc₀_lt : c₀ < p := by
      have hlt : (Multiplicative.toAdd g.left).val < p ^ (k + 2) := ZMod.val_lt _
      rw [hc₀] at hlt
      nlinarith [pow_pos hp.pos (k + 1),
        show p ^ (k + 2) = p * p ^ (k + 1) from pow_succ' p (k + 1)]
    let c : ZMod p := (c₀ : ZMod p)
    have hg_eq : g = ⟨Multiplicative.ofAdd
        ((c.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)),
        Multiplicative.ofAdd 1⟩ := by
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) hgr
      have hcval : c.val = c₀ := ZMod.val_natCast_of_lt hc₀_lt
      simp only [toAdd_ofAdd, hcval]
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left), hc₀, Nat.cast_mul, Nat.cast_pow,
        mul_comm]
    have hle_H : orderPSubgroup p k c ≤ H := Subgroup.zpowers_le.mpr (hg_eq ▸ hgH)
    have hcard_eq : Nat.card (orderPSubgroup p k c) = Nat.card H := by
      rw [(orderPSubgroup_props (k := k) hp h c).2.2, hH_p]
    exact ⟨hinf_bot, c, (Subgroup.eq_of_le_of_card_ge hle_H hcard_eq.ge).symm⟩
  · have hinf_ne : H ⊓ modBase p k ≠ ⊥ := fun hbot ↦ by
      have h1 : p ^ t.val = p ^ 0 := by rw [← ht_card, hbot, Subgroup.card_bot, pow_zero]
      have := Nat.pow_right_injective hp.one_lt h1
      omega
    rcases eq_or_lt_of_le (show t.val ≤ k + 2 by omega) with htk2 | htk2
    -- Case 2: `t = k + 2`, so `B ≤ H` and `H = K_{k + 1}` is the full group.
    · right; right
      have hB_le : modBase p k ≤ H := by
        have heq_B : H ⊓ modBase p k = modBase p k := by
          rw [ht_eq, htk2, Nat.sub_self, pow_zero]
          refine le_antisymm (Subgroup.zpowers_le.mpr rfl) fun x hx ↦ ?_
          have hx_eq : x = SemidirectProduct.inl x.left :=
            SemidirectProduct.ext rfl ((SplitMetacyclicGroup.mem_baseSubgroup_iff x).mp hx)
          rw [hx_eq, ← ofAdd_toAdd x.left, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
          exact ⟨Multiplicative.toAdd x.left, by rw [one_mul]⟩
        exact heq_B ▸ inf_le_left
      have hs_mem : modS p k ∈ H :=
        inv_inl_mul_eq_modS hgr ▸ H.mul_mem (H.inv_mem (hB_le rfl)) hgH
      let r : Fin (k + 2) := ⟨k + 1, by omega⟩
      have hle_H : nonCyclicSubgroup p k r ≤ H := sup_le (Subgroup.zpowers_le.mpr (by
        simpa [r] using (hB_le rfl : modA p k ∈ H))) (Subgroup.zpowers_le.mpr hs_mem)
      have heq_H : H = nonCyclicSubgroup p k r := (Subgroup.eq_of_le_of_card_ge hle_H (by
        rw [(nonCyclicSubgroup_props hp r).2.2, hH_card, htk2, show k + 1 + 2 = k + 3 by omega,
          ← pow_succ])).symm
      exact ⟨heq_H ▸ (nonCyclicSubgroup_props hp r).1, r, heq_H⟩
    -- Case 3: `1 ≤ t ≤ k + 1`; write `r = t - 1` and split on whether `p` divides `q`.
    · let r : Fin (k + 1) := ⟨t.val - 1, by omega⟩
      have htr : t.val = r.val + 1 := (Nat.sub_add_cancel ht_pos).symm
      rw [show k + 2 - t.val = k + 1 - r.val by omega] at ht_eq
      have hgp_mem : g ^ p ∈ Subgroup.zpowers
          (modInl p k ((p : ZMod (p ^ (k + 2))) ^ (k + 1 - r.val))) := by
        obtain ⟨u, hu⟩ := pow_prime_eq hp h g
        exact ht_eq ▸ Subgroup.mem_inf.mpr ⟨H.pow_mem hgH p,
          (SplitMetacyclicGroup.mem_baseSubgroup_iff _).mpr (by rw [hu]; rfl)⟩
      obtain ⟨q, hq⟩ := prime_pow_dvd_left_of_pow_prime_mem_zpowers hp h r hgp_mem
      by_cases hm₀ : (q : ZMod p) = 0
      -- Subcase 3a: `p ∣ q`, so `s ∈ H` and `H = K_r` is non-cyclic.
      · right; right
        obtain ⟨q', hq'⟩ := (ZMod.natCast_eq_zero_iff q p).mp hm₀
        have hgl_dvd : p ^ (k + 1 - r.val) ∣ (Multiplicative.toAdd g.left).val :=
          ⟨q', by rw [hq, hq', show k + 1 - r.val = (k - r.val) + 1 by omega, pow_succ']; ring⟩
        have hgl_mem : SemidirectProduct.inl (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p
            (scaleUnit p k) (scaleUnit_pow p k)) g.left ∈ H := by
          have hm : SemidirectProduct.inl (φ := SplitMetacyclicGroup.action (p ^ (k + 2)) p
              (scaleUnit p k) (scaleUnit_pow p k)) g.left ∈ H ⊓ modBase p k := by
            rw [ht_eq, ← ofAdd_toAdd g.left]
            exact (mem_zpowers_inl_prime_pow_iff hp (by omega) _).mpr hgl_dvd
          exact hm.1
        have hs_mem : modS p k ∈ H :=
          inv_inl_mul_eq_modS hgr ▸ H.mul_mem (H.inv_mem hgl_mem) hgH
        let r' : Fin (k + 2) := ⟨r.val, by omega⟩
        have hle_H : nonCyclicSubgroup p k r' ≤ H := sup_le (Subgroup.zpowers_le.mpr (by
          rw [a_pow_prime_pow_eq_inl]; exact (ht_eq ▸ Subgroup.mem_zpowers _).1))
          (Subgroup.zpowers_le.mpr hs_mem)
        have heq_H : H = nonCyclicSubgroup p k r' := (Subgroup.eq_of_le_of_card_ge hle_H (by
          rw [(nonCyclicSubgroup_props hp r').2.2, hH_card, htr,
            show r.val + 1 = r'.val + 1 by rfl,
            show p ^ (r'.val + 1) * p = p ^ (r'.val + 2) by rfl])).symm
        exact ⟨heq_H ▸ (nonCyclicSubgroup_props hp r').1, r', heq_H⟩
      -- Subcase 3b: `p ∤ q`, so shifting `g` by an element of `H ⊓ B` produces a cyclic generator.
      · right; left
        let qd : ℕ := q / p
        let m : {x : ZMod p // x ≠ 0} := ⟨(q : ZMod p), hm₀⟩
        have hq_split : q = m.val.val + p * qd := by
          dsimp only [m, qd]
          rw [ZMod.val_natCast, Nat.mod_add_div]
        let b := modInl p k (-(qd : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1 - r.val))
        have hb_mem : b ∈ H ⊓ modBase p k := by
          rw [ht_eq, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
          refine ⟨-(qd : ZMod (p ^ (k + 2))), ?_⟩
          dsimp only [b]
          exact congrArg (fun t ↦ SemidirectProduct.inl (Multiplicative.ofAdd t)) (mul_comm _ _)
        have hbg_eq : b * g = cyclicNonBaseGen p k r m := by
          refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
            (by simp [b, cyclicNonBaseGen, hgr])
          simp only [b, cyclicNonBaseGen, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
            SemidirectProduct.right_inl, map_one, MulAut.one_apply, toAdd_mul, toAdd_ofAdd]
          conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left), hq, hq_split]
          have hpow_sub : (p : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k - r.val) =
              (p : ZMod (p ^ (k + 2))) ^ (k + 1 - r.val) := by
            rw [← pow_succ', show k - r.val + 1 = k + 1 - r.val by omega]
          push_cast
          linear_combination (qd : ZMod (p ^ (k + 2))) * hpow_sub
        have hle_H : cyclicNonBaseSubgroup p k r m ≤ H :=
          Subgroup.zpowers_le.mpr (hbg_eq ▸ H.mul_mem hb_mem.1 hgH)
        have heq_H : H = cyclicNonBaseSubgroup p k r m := (Subgroup.eq_of_le_of_card_ge hle_H (by
          rw [(cyclicNonBaseSubgroup_props hp h r m).2.2, hH_card, htr]; rfl)).symm
        exact ⟨hinf_ne, by rw [heq_H]; exact Subgroup.isCyclic_zpowers _, r, m, heq_H⟩

end ClassificationFamilies

section MainTheorems

/-- For every prime $p$ and $k \in \mathbb{N}$ with $p \neq 2 \lor 0 < k$, every non-cyclic
subgroup $H \le \mathrm{Mod}_{p, k}$ contains the first ohm subgroup
$\Omega_1(\mathrm{Mod}_{p, k})$. -/
theorem top_ohm_one_le_of_not_isCyclic {p k : ℕ} [Fact p.Prime] (h : p ≠ 2 ∨ 0 < k)
    {H : Subgroup (ModularMaximalCyclicGroup p k)} (hH : ¬ IsCyclic H) :
    (⊤ : Subgroup (ModularMaximalCyclicGroup p k)).ohm p 1 ≤ H := by
  have hp : p.Prime := Fact.out
  have hcycB : IsCyclic (modBase p k) := SplitMetacyclicGroup.isCyclic_baseSubgroup _ _ _ _
  have hnotB : ¬ H ≤ modBase p k := fun hle ↦ hH (@Subgroup.isCyclic_of_le _ _ _ _ hle hcycB)
  rcases subgroup_not_le_base_dichotomy hp h hnotB with
    ⟨_, c, rfl⟩ | ⟨_, hcyc, _⟩ | ⟨_, r, rfl⟩
  · exact absurd (Subgroup.isCyclic_zpowers _) hH
  · exact absurd hcyc hH
  · rw [top_ohm_one_eq h]
    exact sup_le (Subgroup.zpowers_le.mpr (pow_prime_pow_succ_mem_nonCyclicSubgroup r)) le_sup_right

/-- Classification of non-cyclic subgroups of `ModularMaximalCyclicGroup p k`: for prime $p$ and
$k \in \mathbb{N}$ with $p \neq 2 \lor 0 < k$, a subgroup $H \le \mathrm{Mod}_{p, k}$ is
non-cyclic if and only if $H = \langle a^{p^{k+1-r}}, s \rangle$ for some $0 \le r \le k + 1$. -/
theorem not_isCyclic_subgroup_iff {p k : ℕ} [Fact p.Prime] (h : p ≠ 2 ∨ 0 < k)
    (H : Subgroup (ModularMaximalCyclicGroup p k)) :
    ¬ IsCyclic H ↔ ∃ r : Fin (k + 2), H = Subgroup.zpowers ((SplitMetacyclicGroup.a (p ^ (k + 2)) p
        (scaleUnit p k) (scaleUnit_pow p k)) ^ (p ^ (k + 1 - r.val))) ⊔
      Subgroup.zpowers (SplitMetacyclicGroup.s (p ^ (k + 2)) p (scaleUnit p k)
        (scaleUnit_pow p k)) := by
  have hp : p.Prime := Fact.out
  have hcycB : IsCyclic (modBase p k) := SplitMetacyclicGroup.isCyclic_baseSubgroup _ _ _ _
  refine ⟨fun hH ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ (nonCyclicSubgroup_props hp r).1⟩
  have hnotB : ¬ H ≤ modBase p k := fun hle ↦ hH (@Subgroup.isCyclic_of_le _ _ _ _ hle hcycB)
  rcases subgroup_not_le_base_dichotomy hp h hnotB with ⟨_, _, rfl⟩ | ⟨_, hcyc, _⟩ | ⟨_, r, rfl⟩
  · exact absurd (Subgroup.isCyclic_zpowers _) hH
  · exact absurd hcyc hH
  · exact ⟨r, rfl⟩

private noncomputable def cyclicSubgroupClassifyEquiv {p k : ℕ} (hp : p.Prime)
    (h : p ≠ 2 ∨ 0 < k) :
    Group.cyclicSubgroupSet (ModularMaximalCyclicGroup p k) ≃
      Subgroup (modBase p k) ⊕ ZMod p ⊕ (Fin (k + 1) × {x : ZMod p // x ≠ 0}) := by
  classical
  have hEx1 : ∀ H : Subgroup (ModularMaximalCyclicGroup p k), ¬ H ≤ modBase p k →
      H ⊓ modBase p k = ⊥ → ∃ c : ZMod p, H = orderPSubgroup p k c := fun H hnot hbot ↦ by
    rcases subgroup_not_le_base_dichotomy hp h hnot with ⟨_, c, hc⟩ | ⟨hne, _⟩ | ⟨_, r, hr⟩
    · exact ⟨c, hc⟩
    · exact absurd hbot hne
    · exfalso
      have hle : Subgroup.zpowers (modA p k ^ (p ^ (k + 1))) ≤
          nonCyclicSubgroup p k r ⊓ modBase p k :=
        le_inf (Subgroup.zpowers_le.mpr (pow_prime_pow_succ_mem_nonCyclicSubgroup r))
          (Subgroup.zpowers_le.mpr (by
            rw [a_pow_prime_pow_eq_inl, SplitMetacyclicGroup.mem_baseSubgroup_iff]; rfl))
      have hcard_z : Nat.card (Subgroup.zpowers (modA p k ^ (p ^ (k + 1)))) = p := by
        rw [a_pow_prime_pow_eq_inl, ← commutator_eq_zpowers, natCard_commutator hp k]
      rw [le_bot_iff.mp (hle.trans (hr ▸ hbot).le), Subgroup.card_bot] at hcard_z
      exact hp.ne_one hcard_z.symm
  have hEx2 : ∀ H : Subgroup (ModularMaximalCyclicGroup p k), IsCyclic H → ¬ H ≤ modBase p k →
      H ⊓ modBase p k ≠ ⊥ →
      ∃ p' : Fin (k + 1) × {x : ZMod p // x ≠ 0}, H = cyclicNonBaseSubgroup p k p'.1 p'.2 :=
    fun H hcyc hnot hne ↦ by
      rcases subgroup_not_le_base_dichotomy hp h hnot with ⟨hbot, _⟩ | ⟨_, _, r, m, hrm⟩ |
        ⟨hnc, _⟩
      · exact absurd hbot hne
      · exact ⟨(r, m), hrm⟩
      · exact absurd hcyc hnc
  exact
    { toFun := fun ⟨H, hH⟩ ↦ if hB : H ≤ modBase p k then Sum.inl (H.subgroupOf (modBase p k))
        else if hbot : H ⊓ modBase p k = ⊥ then
          Sum.inr (Sum.inl (Classical.choose (hEx1 H hB hbot)))
        else Sum.inr (Sum.inr (Classical.choose (hEx2 H hH hB hbot)))
      invFun := fun s ↦ match s with
        | Sum.inl K => ⟨K.map (modBase p k).subtype, isCyclic_of_surjective _
            (Subgroup.equivMapOfInjective K (modBase p k).subtype
              (modBase p k).subtype_injective).surjective⟩
        | Sum.inr (Sum.inl c) => ⟨orderPSubgroup p k c, Subgroup.isCyclic_zpowers _⟩
        | Sum.inr (Sum.inr p') => ⟨cyclicNonBaseSubgroup p k p'.1 p'.2, Subgroup.isCyclic_zpowers _⟩
      left_inv := fun ⟨H, hH⟩ ↦ Subtype.ext <| by
        by_cases hB : H ≤ modBase p k
        · simp [hB]
        · by_cases hbot : H ⊓ modBase p k = ⊥
          · simp only [hB, ↓reduceDIte, hbot]
            exact (Classical.choose_spec (hEx1 H hB hbot)).symm
          · simp only [hB, ↓reduceDIte, hbot]
            exact (Classical.choose_spec (hEx2 H hH hB hbot)).symm
      right_inv := fun s ↦ by
        rcases s with K | c | p'
        · have hKB : K.map (modBase p k).subtype ≤ modBase p k := Subgroup.map_subtype_le K
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hKB), ← Subgroup.comap_subtype,
            Subgroup.comap_map_eq_self_of_injective (modBase p k).subtype_injective]
        · have hp' := orderPSubgroup_props (k := k) hp h c
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hp'.1),
            dite_eq_left_of_eq_true (eq_true hp'.2.1)]
          exact congrArg (Sum.inr ∘ Sum.inl)
            (orderPSubgroup_injective hp h (Classical.choose_spec (hEx1 _ hp'.1 hp'.2.1)).symm)
        · have hp' := cyclicNonBaseSubgroup_props hp h p'.1 p'.2
          have hne : cyclicNonBaseSubgroup p k p'.1 p'.2 ⊓ modBase p k ≠ ⊥ := fun hbot ↦ by
            have h1 : p ^ (p'.1.val + 1) = 1 := by
              have h2 := congrArg (fun S : Subgroup (ModularMaximalCyclicGroup p k) ↦
                Nat.card S) hbot
              rw [hp'.2.1, natCard_zpowers_inl_prime_pow hp (by omega),
                show k + 2 - (k + 1 - p'.1.val) = p'.1.val + 1 by omega, Subgroup.card_bot] at h2
              exact h2
            have hlt : 1 < p ^ (p'.1.val + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)
            omega
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hp'.1),
            dite_eq_right_of_eq_false (eq_false hne)]
          exact congrArg (Sum.inr ∘ Sum.inr) (cyclicNonBaseSubgroup_injective hp h
            (Classical.choose_spec (hEx2 _ (Subgroup.isCyclic_zpowers _) hp'.1 hne)).symm) }

private noncomputable def nonCyclicSubgroupClassifyEquiv {p k : ℕ} (hp : p.Prime)
    (h : p ≠ 2 ∨ 0 < k) :
    {H : Subgroup (ModularMaximalCyclicGroup p k) // ¬ IsCyclic H} ≃ Fin (k + 2) := by
  classical
  have hcycB : IsCyclic (modBase p k) := SplitMetacyclicGroup.isCyclic_baseSubgroup _ _ _ _
  have hEx : ∀ H : Subgroup (ModularMaximalCyclicGroup p k),
      ¬ IsCyclic H → ∃ r : Fin (k + 2), H = nonCyclicSubgroup p k r := fun H hH ↦ by
    have hnotB : ¬ H ≤ modBase p k := fun hle ↦ hH (@Subgroup.isCyclic_of_le _ _ _ _ hle hcycB)
    rcases subgroup_not_le_base_dichotomy hp h hnotB with ⟨_, _, rfl⟩ | ⟨_, hcyc, _⟩ | ⟨_, r, hr⟩
    · exact absurd (Subgroup.isCyclic_zpowers _) hH
    · exact absurd hcyc hH
    · exact ⟨r, hr⟩
  exact ⟨fun ⟨H, hH⟩ ↦ Classical.choose (hEx H hH),
    fun r ↦ ⟨nonCyclicSubgroup p k r, (nonCyclicSubgroup_props hp r).1⟩,
    fun ⟨H, hH⟩ ↦ Subtype.ext (Classical.choose_spec (hEx H hH)).symm,
    fun r ↦ nonCyclicSubgroup_injective hp
      (Classical.choose_spec (hEx _ (nonCyclicSubgroup_props hp r).1)).symm⟩

/-- Number of cyclic subgroups of `ModularMaximalCyclicGroup p k` for prime $p$ and
$k \in \mathbb{N}$ satisfying $p \neq 2 \lor 0 < k$:
$|\mathcal{C}(\mathrm{Mod}_{p, k})| = (k + 2) p + 2$. -/
theorem natCard_cyclicSubgroupSet {p k : ℕ} [Fact p.Prime] (h : p ≠ 2 ∨ 0 < k) :
    Nat.card (Group.cyclicSubgroupSet (ModularMaximalCyclicGroup p k)) = (k + 2) * p + 2 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcardB : Nat.card (Subgroup (modBase p k)) = k + 3 := by
    rw [TauCeti.card_subgroups_eq_card_divisors, natCard_modBase hp, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range]
  have hcardM : Nat.card {x : ZMod p // x ≠ 0} = p - 1 := by
    have heq := Nat.card_congr (Equiv.sumCompl fun x : ZMod p ↦ x = 0)
    rw [Nat.card_sum, Nat.card_zmod] at heq
    have h1 : Nat.card {x : ZMod p // x = 0} = 1 :=
      (Nat.card_congr ⟨fun _ ↦ PUnit.unit.{1}, fun _ ↦ ⟨0, rfl⟩,
        fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm, fun _ ↦ rfl⟩).trans Nat.card_unique
    rw [h1] at heq
    exact Nat.eq_sub_of_add_eq' (by simpa only [ne_eq] using heq)
  rw [Nat.card_congr (cyclicSubgroupClassifyEquiv hp h), Nat.card_sum, Nat.card_sum, Nat.card_prod,
    hcardB, Nat.card_zmod, Nat.card_fin, hcardM]
  have hp1 : 1 ≤ p := hp.one_lt.le
  zify [hp1]
  ring

/-- Total number of subgroups of `ModularMaximalCyclicGroup p k` for prime $p$ and
$k \in \mathbb{N}$ satisfying $p \neq 2 \lor 0 < k$:
$|\mathcal{L}(\mathrm{Mod}_{p, k})| = (k + 2) p + k + 4$. -/
theorem natCard_subgroups {p k : ℕ} [Fact p.Prime] (h : p ≠ 2 ∨ 0 < k) :
    Nat.card (Subgroup (ModularMaximalCyclicGroup p k)) = (k + 2) * p + k + 4 := by
  classical
  have hp : p.Prime := Fact.out
  have hfin : Finite (Subgroup (ModularMaximalCyclicGroup p k)) := Finite.of_injective
    (fun H : Subgroup (ModularMaximalCyclicGroup p k) ↦ (H : Set (ModularMaximalCyclicGroup p k)))
    SetLike.coe_injective
  have eCyc : Group.cyclicSubgroupSet (ModularMaximalCyclicGroup p k) ≃
      {H : Subgroup (ModularMaximalCyclicGroup p k) // IsCyclic H} :=
    ⟨fun ⟨H, hH⟩ ↦ ⟨H, (Group.mem_cyclicSubgroupSet_iff.mp hH)⟩,
      fun ⟨H, hH⟩ ↦ ⟨H, (Group.mem_cyclicSubgroupSet_iff.mpr hH)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_congr (Equiv.sumCompl fun H : Subgroup (ModularMaximalCyclicGroup p k) ↦
      IsCyclic H), Nat.card_sum, ← Nat.card_congr eCyc,
    natCard_cyclicSubgroupSet h, Nat.card_congr (nonCyclicSubgroupClassifyEquiv hp h),
    Nat.card_fin]
  omega

/-- **Exact cyclicity degree of modular maximal-cyclic $p$-groups** (Tărnăuceanu–Tóth 2015,
Theorem 3.3.2): for every prime $p$ and $k \in \mathbb{N}$ with $p \neq 2 \lor 0 < k$,
$$\mathrm{cdeg}(\mathrm{Mod}_{p, k}) = \frac{(k + 2) p + 2}{(k + 2) p + k + 4}.$$ -/
theorem cyclicityDegree {p k : ℕ} [Fact p.Prime] (h : p ≠ 2 ∨ 0 < k) :
    Group.cyclicityDegree (ModularMaximalCyclicGroup p k) =
      ((k + 2) * p + 2 : ℚ) / ((k + 2) * p + k + 4 : ℚ) := by
  rw [Group.cyclicityDegree_eq_div, natCard_cyclicSubgroupSet h, natCard_subgroups h]
  push_cast; ring

/-- Specialization of `ModularMaximalCyclicGroup.cyclicityDegree` at $k = 0$ for an odd prime $p$:
$$\mathrm{cdeg}(\mathrm{Mod}_{p, 0}) = \frac{p + 1}{p + 2}.$$ -/
theorem cyclicityDegree_zero_of_odd {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    Group.cyclicityDegree (ModularMaximalCyclicGroup p 0) = ((p : ℚ) + 1) / ((p : ℚ) + 2) := by
  have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hp
  rw [cyclicityDegree (Or.inl hp2)]; have hden : (p : ℚ) + 2 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Order-$p^n$ form of `ModularMaximalCyclicGroup.cyclicityDegree` for $M_{p^n} =
\mathrm{Mod}_{p, n - 3}$ ($n \ge 3$ if $p \neq 2$, $n \ge 4$ if $p = 2$):
$$\mathrm{cdeg}(M_{p^n}) = \frac{(n - 1) p + 2}{(n - 1) p + n + 1}.$$ -/
theorem cyclicityDegree_sub_three {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (h : p ≠ 2 ∨ 4 ≤ n) :
    Group.cyclicityDegree (ModularMaximalCyclicGroup p (n - 3)) =
      (((n - 1 : ℕ) : ℚ) * p + 2) / (((n - 1 : ℕ) : ℚ) * p + n + 1) := by
  have hk : p ≠ 2 ∨ 0 < n - 3 := h.imp id (fun h4 ↦ by omega)
  have hn3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub hn]; norm_num
  have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [cyclicityDegree hk, hn3, hn1]
  congr 1 <;> ring

end MainTheorems

/-! ### Witnesses and Parameter Sharpness -/

section Witnesses

/-- Sharpness witness at $(p, k) = (2, 0)$: `ModularMaximalCyclicGroup 2 0` ($\simeq_* D_4$) has
cyclicity degree `7 / 10`. -/
theorem cyclicityDegree_two_zero :
    Group.cyclicityDegree (ModularMaximalCyclicGroup 2 0) = 7 / 10 :=
  (Group.cyclicityDegree_congr mulEquivDihedralFour).trans
    Group.cyclicityDegree_dihedralGroup_four

/-- The hypothesis $p \neq 2 \lor 0 < k$ in `ModularMaximalCyclicGroup.cyclicityDegree` is sharp:
at $(p, k) = (2, 0)$, $\mathrm{cdeg}(\mathrm{Mod}_{2, 0}) = 7/10 \neq 3/4$. -/
theorem cyclicityDegree_two_zero_ne :
    Group.cyclicityDegree (ModularMaximalCyclicGroup 2 0) ≠
      (((0 + 2) * 2 + 2 : ℕ) : ℚ) / (((0 + 2) * 2 + 0 + 4 : ℕ) : ℚ) := by
  rw [cyclicityDegree_two_zero]; norm_num

/-- Positive $2$-group witness at $(p, k) = (2, 1)$: `ModularMaximalCyclicGroup 2 1` (order `16`)
has cyclicity degree `8 / 11`. -/
theorem cyclicityDegree_two_one :
    Group.cyclicityDegree (ModularMaximalCyclicGroup 2 1) = 8 / 11 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [cyclicityDegree (p := 2) (k := 1) (Or.inr Nat.one_pos)]; norm_num

/-- Positive odd-prime witness at $(p, k) = (3, 0)$: `ModularMaximalCyclicGroup 3 0` (order `27`)
has cyclicity degree `4 / 5`. -/
theorem cyclicityDegree_three_zero :
    Group.cyclicityDegree (ModularMaximalCyclicGroup 3 0) = 4 / 5 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [cyclicityDegree_zero_of_odd (p := 3) (by decide)]; norm_num

end Witnesses

end ModularMaximalCyclicGroup
