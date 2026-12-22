module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.TrivialIntersection

import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.Subgroup.TrivialIntersection
import PaperLib.GroupTheory.Subgroup.Cover.Splitting
import Mathlib.Order.Atoms.Finite
import Mathlib.Tactic.IntervalCases

/-!
# Abelian Maximal Subgroups and Minimal Non-Abelian Groups

This module establishes the Frobenius-complement structure of core-free abelian maximal subgroups
and develops the foundational theory of minimal non-abelian groups (Miller–Moreno, 1903):
solvability (via Herstein's theorem in `PaperLib.GroupTheory.Subgroup.Cover.Splitting`), maximal
subgroups, the nilpotency / normal-Sylow / prime-power characterization, Miller–Moreno's
prime-divisor bound $|\pi(|G|)| \le 2$, small-order criteria, and concrete positive and negative
separation witnesses.

## Main declarations

- **Core-free abelian maximal subgroups**:
  - `IsCoatom.isFrobeniusComplement_of_isMulCommutative_of_normalCore_eq_bot`: in an arbitrary
    group, a non-normal commutative maximal subgroup with trivial normal core is a Frobenius
    complement (`TauCeti.IsFrobeniusComplement`).
  - `TauCeti.IsFrobeniusComplement.isCyclic_of_isMulCommutative`: every commutative Frobenius
    complement in a finite group is cyclic.
- **Minimal non-abelian groups (`Group.IsMinimalNonAbelian`)**:
  - `Group.IsMinimalNonAbelian`, `Group.isMinimalNonAbelian_def`,
    `Group.isMinimalNonAbelian_iff`, `Group.IsMinimalNonAbelian.not_isMulCommutative`,
    `Group.IsMinimalNonAbelian.nontrivial`, `Group.IsMinimalNonAbelian.isMulCommutative_of_lt_top`,
    `Group.IsMinimalNonAbelian.isMulCommutative_of_isCoatom`,
    `Group.IsMinimalNonAbelian.of_mulEquiv`, `MulEquiv.isMinimalNonAbelian_congr`.
  - `Group.isMinimalNonAbelian_of_natCard_eq_prime_mul_prime`,
    `Group.isMinimalNonAbelian_of_natCard_eq_prime_cube`: every non-commutative group of order $p q$
    ($p, q$ prime) or $p^3$ ($p$ prime) is minimal non-abelian.
  - `Subgroup.exists_isCoatom`, `Group.IsMinimalNonAbelian.exists_isCoatom`,
    `Group.IsMinimalNonAbelian.isSolvable`: maximal subgroup existence and solvability of finite
    minimal non-abelian groups.
  - `Group.IsMinimalNonAbelian.isNilpotent_iff_card_primeFactors_eq_one`,
    `Group.IsMinimalNonAbelian.isNilpotent_iff_exists_prime_isPGroup`,
    `Group.IsMinimalNonAbelian.forall_sylow_normal_iff_exists_prime_isPGroup`,
    `Group.IsMinimalNonAbelian.isNilpotent_tfae`: four-way nilpotency / normal-Sylow / prime-power
    equivalence for finite minimal non-abelian groups.
  - `Group.IsMinimalNonAbelian.one_le_card_primeFactors`,
    `Group.IsMinimalNonAbelian.card_primeFactors_le_two`,
    `Group.IsMinimalNonAbelian.card_primeFactors_eq_one_or_two`: **Miller–Moreno prime-divisor
    bound** ($1 \le |\pi(|G|)| \le 2$).
- **Concrete `[Nontrivial]` separation witnesses**:
  - `DihedralGroup.isMinimalNonAbelian_three`, `Equiv.Perm.isMinimalNonAbelian_fin_three`,
    `DihedralGroup.isMinimalNonAbelian_four`, `QuaternionGroup.isMinimalNonAbelian_two`,
    `alternatingGroup.isMinimalNonAbelian_fin_four`,
    `Group.not_isMinimalNonAbelian_multiplicative_zmod`,
    `DihedralGroup.not_isMinimalNonAbelian_six`,
    `Equiv.Perm.not_isMinimalNonAbelian_fin_four`.

## References

* Simon R. Blackburn, William Cocke, Andrew Misseldine, Geetha Venkataraman, *Exponent-Critical
  Groups*, arXiv:2401.07834 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped IsMulCommutative Pointwise

/-! ### 1. Core-Free Abelian Maximal Subgroups -/

section CoreFreeAbelianMaximal

private lemma isMulCommutative_of_surjective {G G' : Type*} [Group G] [Group G']
    [IsMulCommutative G] {f : G →* G'} (hf : Function.Surjective f) :
    IsMulCommutative G' :=
  ⟨⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    rw [← map_mul, ← map_mul, mul_comm']⟩⟩

private lemma isMulCommutative_of_injective {G G' : Type*} [Group G] [Group G']
    [IsMulCommutative G'] {f : G →* G'} (hf : Function.Injective f) :
    IsMulCommutative G :=
  ⟨⟨fun a b ↦ hf (by rw [map_mul, map_mul, mul_comm'])⟩⟩

private lemma isMulCommutative_map {G G' : Type*} [Group G] [Group G']
    (H : Subgroup G) [IsMulCommutative H] (f : G →* G') :
    IsMulCommutative (H.map f) := by
  rw [← H.range_subtype, MonoidHom.map_range]
  exact isMulCommutative_of_surjective (f.comp H.subtype).rangeRestrict_surjective

private lemma mem_conj_smul_iff {G : Type*} [Group G] {H : Subgroup G} {g y : G} :
    y ∈ MulAut.conj g • H ↔ g⁻¹ * y * g ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def]

private lemma not_isMulCommutative_quaternionGroup_two_pow {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsMulCommutative (QuaternionGroup (2 ^ k)) := by
  intro hcomm
  have hmul :
      (QuaternionGroup.a 1 : QuaternionGroup (2 ^ k)) * QuaternionGroup.xa 0 =
        QuaternionGroup.xa 0 * QuaternionGroup.a 1 :=
    mul_comm' _ _
  simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, zero_sub, zero_add] at hmul
  have heq : (-1 : ZMod (2 * 2 ^ k)) = 1 := QuaternionGroup.xa.inj hmul
  have htwo : ((2 : ℕ) : ZMod (2 * 2 ^ k)) = 0 := by
    have hsum : (1 : ZMod (2 * 2 ^ k)) + 1 = 0 := by
      calc (1 : ZMod (2 * 2 ^ k)) + 1 = 1 + (-1) := by rw [heq]
        _ = 0 := add_neg_cancel 1
    exact_mod_cast hsum
  have hdvd : 2 * 2 ^ k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * 2 ^ k)).mp htwo
  have hle : 2 * 2 ^ k ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have hge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

/-- If $M$ is a commutative maximal subgroup (`IsCoatom M`) of an arbitrary group $G$ such that $M$
is not normal in $G$ and $M$ has trivial normal core (`M.normalCore = ⊥`), then $M$ is a Frobenius
complement (`TauCeti.IsFrobeniusComplement M`). -/
theorem IsCoatom.isFrobeniusComplement_of_isMulCommutative_of_normalCore_eq_bot
    {G : Type*} [Group G] {M : Subgroup G} (hM : IsCoatom M) [IsMulCommutative M]
    (hnorm : ¬ M.Normal) (hcore : M.normalCore = ⊥) :
    TauCeti.IsFrobeniusComplement M := by
  suffices hTI : M.IsTrivialIntersection from
    (hM.isTrivialIntersection_iff_normal_or_isFrobeniusComplement.mp hTI).resolve_left hnorm
  rw [Subgroup.isTrivialIntersection_iff_inf_conj_smul_eq_bot_of_notMem_normalizer]
  intro g hg
  let M₂ : Subgroup G := MulAut.conj g • M
  have hM₂_comm : IsMulCommutative M₂ := isMulCommutative_map M (MulAut.conj g).toMonoidHom
  have hnot_le : ¬ M₂ ≤ M := by
    intro hle
    have hle_inv : M ≤ MulAut.conj g⁻¹ • M := by
      intro x hx
      rw [mem_conj_smul_iff, inv_inv]
      exact hle (Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) M hx)
    rcases eq_or_lt_of_le hle_inv with heq | hlt
    · refine hg (Subgroup.mem_normalizer_iff.mpr fun x ↦ ?_)
      have hiff : x ∈ M ↔ x ∈ MulAut.conj g⁻¹ • M := by rw [← heq]
      rwa [mem_conj_smul_iff, inv_inv] at hiff
    · have htop_inv : MulAut.conj g⁻¹ • M = ⊤ := hM.2 _ hlt
      have hM_top : M = ⊤ := by
        have hsmul := congrArg (fun K : Subgroup G ↦ MulAut.conj g • K) htop_inv
        simpa [← mul_smul] using hsmul
      exact hM.1 hM_top
  have hsup_top : M ⊔ M₂ = ⊤ := by
    refine hM.2 (M ⊔ M₂) (lt_of_le_of_ne le_sup_left fun heq ↦ hnot_le ?_)
    exact le_sup_right.trans heq.symm.le
  let I : Subgroup G := M ⊓ M₂
  have hI_center : I ≤ Subgroup.center G := by
    intro x hx
    have hle_cent : M ⊔ M₂ ≤ Subgroup.centralizer ({x} : Set G) := by
      refine sup_le (fun m hm ↦ ?_) (fun m hm ↦ ?_)
      · rw [Subgroup.mem_centralizer_iff]
        rintro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (mul_comm' (⟨x, hx.1⟩ : M) ⟨m, hm⟩)
      · rw [Subgroup.mem_centralizer_iff]
        rintro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (mul_comm' (⟨x, hx.2⟩ : M₂) ⟨m, hm⟩)
    have hmem_cent : ∀ y : G, y ∈ Subgroup.centralizer ({x} : Set G) := fun y ↦
      (hsup_top ▸ hle_cent) (Subgroup.mem_top y)
    rw [Subgroup.mem_center_iff]
    intro g'
    have hg' := (Subgroup.mem_centralizer_iff.mp (hmem_cent g')) x rfl
    exact hg'.symm
  have hI_norm : I.Normal :=
    ⟨fun x hx u ↦ by
      have hux : u * x = x * u := Subgroup.mem_center_iff.mp (hI_center hx) u
      have hconj : u * x * u⁻¹ = x := by rw [hux, mul_inv_cancel_right]
      exact hconj.symm ▸ hx⟩
  have hI_le_core : I ≤ M.normalCore := Subgroup.normal_le_normalCore.mpr inf_le_left
  exact le_bot_iff.mp (hcore ▸ hI_le_core)

/-- Every commutative Frobenius complement in a finite group is cyclic. -/
theorem TauCeti.IsFrobeniusComplement.isCyclic_of_isMulCommutative
    {G : Type*} [Group G] [Finite G] {M : Subgroup G}
    (hM : TauCeti.IsFrobeniusComplement M) [IsMulCommutative M] :
    IsCyclic M := by
  have hZ : IsZGroup M := by
    refine ⟨fun p hp P ↦ ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      rcases hM.isCyclic_or_quaternion_sylow_two P with hcyc | ⟨k, hk, ⟨e⟩⟩
      · exact hcyc
      · exfalso
        have hP_comm : IsMulCommutative P :=
          isMulCommutative_of_injective (P : Subgroup M).subtype_injective
        have hQ_comm : IsMulCommutative (QuaternionGroup (2 ^ k)) :=
          isMulCommutative_of_surjective (f := e.toMonoidHom) e.surjective
        exact not_isMulCommutative_quaternionGroup_two_pow hk hQ_comm
    · exact hM.isCyclic_sylow_of_odd hp2 P
  infer_instance

end CoreFreeAbelianMaximal

/-! ### 2. Minimal Non-Abelian Groups and Miller–Moreno's Prime-Divisor Bound -/

section MinimalNonAbelian

/-- Every finite nontrivial group possesses at least one maximal subgroup (`IsCoatom M`). -/
theorem Subgroup.exists_isCoatom {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    ∃ M : Subgroup G, IsCoatom M := by
  obtain ⟨M, hM, _⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  exact ⟨M, hM⟩

namespace Group

/-- A group $G$ is **minimal non-abelian** if $G$ is non-commutative and every proper subgroup
$H < \top$ of $G$ is commutative. -/
def IsMinimalNonAbelian (G : Type*) [Group G] : Prop :=
  ¬ IsMulCommutative G ∧ ∀ H : Subgroup G, H < ⊤ → IsMulCommutative H

/-- Definitional expansion of `Group.IsMinimalNonAbelian`. -/
theorem isMinimalNonAbelian_def (G : Type*) [Group G] :
    IsMinimalNonAbelian G =
      (¬ IsMulCommutative G ∧ ∀ H : Subgroup G, H < ⊤ → IsMulCommutative H) := by
  rfl

/-- Characterization unfolding `Group.IsMinimalNonAbelian`. -/
@[simp, grind =]
theorem isMinimalNonAbelian_iff {G : Type*} [Group G] :
    IsMinimalNonAbelian G ↔
      ¬ IsMulCommutative G ∧ ∀ H : Subgroup G, H < ⊤ → IsMulCommutative H := by
  rfl

/-- Every minimal non-abelian group is non-commutative. -/
theorem IsMinimalNonAbelian.not_isMulCommutative {G : Type*} [Group G]
    (hG : IsMinimalNonAbelian G) : ¬ IsMulCommutative G := by
  exact hG.1

/-- Every minimal non-abelian group is nontrivial. -/
theorem IsMinimalNonAbelian.nontrivial {G : Type*} [Group G]
    (hG : IsMinimalNonAbelian G) : Nontrivial G := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hG.not_isMulCommutative ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩

/-- Every proper subgroup of a minimal non-abelian group is commutative. -/
theorem IsMinimalNonAbelian.isMulCommutative_of_lt_top {G : Type*} [Group G]
    (hG : IsMinimalNonAbelian G) {H : Subgroup G} (hH : H < ⊤) : IsMulCommutative H :=
  hG.2 H hH

/-- Every maximal subgroup (`IsCoatom M`) of a minimal non-abelian group is commutative. -/
theorem IsMinimalNonAbelian.isMulCommutative_of_isCoatom {G : Type*} [Group G]
    (hG : IsMinimalNonAbelian G) {M : Subgroup G} (hM : IsCoatom M) : IsMulCommutative M :=
  hG.isMulCommutative_of_lt_top hM.lt_top

/-- Transport of `Group.IsMinimalNonAbelian` along a group isomorphism `e : G ≃* G'`. -/
theorem IsMinimalNonAbelian.of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (hG : IsMinimalNonAbelian G) (e : G ≃* G') : IsMinimalNonAbelian G' := by
  refine ⟨fun hcomm ↦ hG.not_isMulCommutative
    (isMulCommutative_of_injective (f := e.toMonoidHom) e.injective), fun H hH ↦ ?_⟩
  let H₀ : Subgroup G := H.comap e.toMonoidHom
  have hH₀_lt : H₀ < ⊤ := by
    refine lt_of_le_of_ne le_top fun heq ↦ hH.ne ?_
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∈ H₀ := heq ▸ Subgroup.mem_top x
    exact hx
  have hH₀_comm : IsMulCommutative H₀ := hG.isMulCommutative_of_lt_top hH₀_lt
  have heq_map : H₀.map e.toMonoidHom = H := Subgroup.map_comap_eq_self_of_surjective e.surjective H
  exact heq_map ▸ isMulCommutative_map H₀ e.toMonoidHom

end Group

/-- Group isomorphisms preserve `Group.IsMinimalNonAbelian`. -/
theorem MulEquiv.isMinimalNonAbelian_congr {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.IsMinimalNonAbelian G ↔ Group.IsMinimalNonAbelian G' :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

namespace Group

/-- Every non-commutative group of order $p q$ ($p, q$ prime) is minimal non-abelian. -/
theorem isMinimalNonAbelian_of_natCard_eq_prime_mul_prime {G : Type*} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q) (hnc : ¬ IsMulCommutative G) :
    IsMinimalNonAbelian G := by
  have hfin : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact mul_ne_zero hp.ne_zero hq.ne_zero)
  refine ⟨hnc, fun H hH ↦ ?_⟩
  have hdvd : Nat.card H ∣ p * q := hcard ▸ H.card_subgroup_dvd_card
  have hne : Nat.card H ≠ p * q := fun heq ↦
    hH.ne (Subgroup.eq_top_of_card_eq H (heq.trans hcard.symm))
  have hcop_or : Nat.card H ∣ p ∨ Nat.card H ∣ q := by
    by_cases hpH : p ∣ Nat.card H
    · obtain ⟨k, hk⟩ := hpH
      have hk_dvd : k ∣ q := by
        rw [hk, mul_dvd_mul_iff_left hp.ne_zero] at hdvd
        exact hdvd
      rcases hq.eq_one_or_self_of_dvd k hk_dvd with rfl | rfl
      · exact Or.inl (by rw [hk, mul_one])
      · exact absurd hk hne
    · exact Or.inr ((hp.coprime_iff_not_dvd.mpr hpH).symm.dvd_of_dvd_mul_left hdvd)
  rcases hcop_or with hdvd_p | hdvd_q
  · have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic H := isCyclic_of_card_dvd_prime hdvd_p
    infer_instance
  · have : Fact q.Prime := ⟨hq⟩
    have : IsCyclic H := isCyclic_of_card_dvd_prime hdvd_q
    infer_instance

/-- Every non-commutative group of order $p^3$ ($p$ prime) is minimal non-abelian. -/
theorem isMinimalNonAbelian_of_natCard_eq_prime_cube {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ 3) (hnc : ¬ IsMulCommutative G) :
    IsMinimalNonAbelian G := by
  have : Fact p.Prime := ⟨hp⟩
  have hfin : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  refine ⟨hnc, fun H hH ↦ ?_⟩
  have hdvd : Nat.card H ∣ p ^ 3 := hcard ▸ H.card_subgroup_dvd_card
  have hne : Nat.card H ≠ p ^ 3 := fun heq ↦
    hH.ne (Subgroup.eq_top_of_card_eq H (heq.trans hcard.symm))
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk_lt : k < 3 := lt_of_le_of_ne hk_le fun hk3 ↦ hne (hk3 ▸ hk_eq)
  interval_cases k
  · have hdvd_p : Nat.card H ∣ p := by rw [hk_eq, pow_zero]; exact one_dvd p
    have : IsCyclic H := isCyclic_of_card_dvd_prime hdvd_p
    infer_instance
  · have hdvd_p : Nat.card H ∣ p := by rw [hk_eq, pow_one]
    have : IsCyclic H := isCyclic_of_card_dvd_prime hdvd_p
    infer_instance
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hk_eq

/-- Every finite minimal non-abelian group possesses a commutative maximal subgroup. -/
theorem IsMinimalNonAbelian.exists_isCoatom {G : Type*} [Group G] [Finite G]
    (hG : IsMinimalNonAbelian G) :
    ∃ M : Subgroup G, IsCoatom M ∧ IsMulCommutative M := by
  have : Nontrivial G := hG.nontrivial
  obtain ⟨M, hM⟩ := Subgroup.exists_isCoatom (G := G)
  exact ⟨M, hM, hG.isMulCommutative_of_isCoatom hM⟩

/-- Every finite minimal non-abelian group is solvable. -/
theorem IsMinimalNonAbelian.isSolvable {G : Type*} [Group G] [Finite G]
    (hG : IsMinimalNonAbelian G) : Group.IsSolvable G := by
  obtain ⟨M, hM, _⟩ := hG.exists_isCoatom
  exact PaperLib.Group.isSolvable_of_isCoatom_isMulCommutative hM

/-- The order of a finite minimal non-abelian group is divisible by at least one prime. -/
theorem IsMinimalNonAbelian.one_le_card_primeFactors {G : Type*} [Group G] [Finite G]
    (hG : IsMinimalNonAbelian G) :
    1 ≤ (Nat.card G).primeFactors.card := by
  have : Nontrivial G := hG.nontrivial
  have h1lt : 1 < Nat.card G := Finite.one_lt_card
  exact Finset.card_pos.mpr ⟨(Nat.card G).minFac,
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1lt.ne', Nat.minFac_dvd _, Nat.card_pos.ne'⟩⟩

private lemma exists_prime_isPGroup_of_card_primeFactors_eq_one {G : Type*} [Group G] [Finite G]
    (h1 : (Nat.card G).primeFactors.card = 1) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
  have hp_mem : p ∈ (Nat.card G).primeFactors := hp_eq ▸ Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hcard_pow : Nat.card G = p ^ (Nat.card G).factorization p := by
    have hprod := Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := G)).ne'
    rw [hp_eq, Finset.prod_singleton] at hprod
    exact hprod
  exact ⟨p, hp, IsPGroup.of_card hcard_pow⟩

/-- For a finite minimal non-abelian group $G$, $G$ is nilpotent if and only if $|G|$ has a unique
prime divisor (`(Nat.card G).primeFactors.card = 1`). -/
theorem IsMinimalNonAbelian.isNilpotent_iff_card_primeFactors_eq_one {G : Type*} [Group G]
    [Finite G] (hG : IsMinimalNonAbelian G) :
    Group.IsNilpotent G ↔ (Nat.card G).primeFactors.card = 1 := by
  constructor
  · intro hnilp
    have h1le : 1 ≤ (Nat.card G).primeFactors.card := hG.one_le_card_primeFactors
    by_contra hne1
    have h1lt_pf : 1 < (Nat.card G).primeFactors.card := by omega
    obtain ⟨p, q, hp_mem, hq_mem, hpq⟩ := Finset.one_lt_card_iff.mp h1lt_pf
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hq_mem
    let A : Subgroup G := Subgroup.piCore ({p} : Set ℕ) G
    let B : Subgroup G := Subgroup.piCore ({p} : Set ℕ)ᶜ G
    have hA_lt : A < ⊤ := by
      refine lt_of_le_of_ne le_top fun htop ↦ hpq ?_
      have hq_mem_set : q ∈ ({p} : Set ℕ) :=
        (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({p} : Set ℕ) G)) q hq
          (by change q ∣ Nat.card A; rwa [htop, Subgroup.card_top])
      exact (Set.mem_singleton_iff.mp hq_mem_set).symm
    have hB_lt : B < ⊤ := by
      refine lt_of_le_of_ne le_top fun htop ↦ ?_
      have hp_mem_compl : p ∈ ({p} : Set ℕ)ᶜ :=
        (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({p} : Set ℕ)ᶜ G)) p hp
          (by change p ∣ Nat.card B; rwa [htop, Subgroup.card_top])
      exact hp_mem_compl (Set.mem_singleton p)
    have : IsMulCommutative A := hG.isMulCommutative_of_lt_top hA_lt
    have : IsMulCommutative B := hG.isMulCommutative_of_lt_top hB_lt
    have hprod_comm : IsMulCommutative (A × B) :=
      ⟨⟨fun x y ↦ Prod.ext (mul_comm' x.1 y.1) (mul_comm' x.2 y.2)⟩⟩
    let e := Subgroup.piCoreProdComplMulEquiv ({p} : Set ℕ) G
    exact hG.not_isMulCommutative (isMulCommutative_of_surjective (f := e.toMonoidHom) e.surjective)
  · intro h1
    obtain ⟨p, hp, hP⟩ := exists_prime_isPGroup_of_card_primeFactors_eq_one h1
    have : Fact p.Prime := ⟨hp⟩
    exact hP.isNilpotent

/-- A finite minimal non-abelian group $G$ is nilpotent if and only if $G$ is a $p$-group for some
prime $p$. -/
theorem IsMinimalNonAbelian.isNilpotent_iff_exists_prime_isPGroup {G : Type*} [Group G] [Finite G]
    (hG : IsMinimalNonAbelian G) :
    Group.IsNilpotent G ↔ ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  rw [hG.isNilpotent_iff_card_primeFactors_eq_one]
  refine ⟨exists_prime_isPGroup_of_card_primeFactors_eq_one, ?_⟩
  rintro ⟨p, hp, hP⟩
  have : Fact p.Prime := ⟨hp⟩
  exact hG.isNilpotent_iff_card_primeFactors_eq_one.mp hP.isNilpotent

private lemma isNilpotent_iff_forall_sylow_normal_aux {G : Type*} [Group G] [Finite G] :
    Group.IsNilpotent G ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal := by
  have htfae := (Group.isNilpotent_of_finite_tfae (G := G)).out 1 4 rfl rfl
  exact ⟨fun h p hp P ↦ htfae.mp h p hp P, fun h ↦ htfae.mpr fun p hp P ↦ @h p hp P⟩

/-- Every Sylow subgroup of a finite minimal non-abelian group $G$ is normal in $G$ if and only if
$G$ is a $p$-group for some prime $p$. -/
theorem IsMinimalNonAbelian.forall_sylow_normal_iff_exists_prime_isPGroup {G : Type*} [Group G]
    [Finite G] (hG : IsMinimalNonAbelian G) :
    (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal) ↔
      ∃ p : ℕ, p.Prime ∧ IsPGroup p G :=
  isNilpotent_iff_forall_sylow_normal_aux.symm.trans hG.isNilpotent_iff_exists_prime_isPGroup

/-- Four-way nilpotency / normal-Sylow / prime-power equivalence (`List.TFAE`) for a finite minimal
non-abelian group $G$. -/
theorem IsMinimalNonAbelian.isNilpotent_tfae {G : Type*} [Group G] [Finite G]
    (hG : IsMinimalNonAbelian G) :
    List.TFAE
      [ Group.IsNilpotent G
      , ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal
      , ∃ p : ℕ, p.Prime ∧ IsPGroup p G
      , (Nat.card G).primeFactors.card = 1 ] := by
  tfae_have 1 ↔ 2 := isNilpotent_iff_forall_sylow_normal_aux
  tfae_have 1 ↔ 3 := hG.isNilpotent_iff_exists_prime_isPGroup
  tfae_have 1 ↔ 4 := hG.isNilpotent_iff_card_primeFactors_eq_one
  tfae_finish

/-- **Miller–Moreno prime-divisor bound** (1903): the order of a finite minimal non-abelian group is
divisible by at most two distinct primes (`(Nat.card G).primeFactors.card ≤ 2`). -/
theorem IsMinimalNonAbelian.card_primeFactors_le_two {G : Type*} [Group G] [Finite G]
    (hG : IsMinimalNonAbelian G) :
    (Nat.card G).primeFactors.card ≤ 2 := by
  classical
  by_contra hlt
  have _h3 : 3 ≤ (Nat.card G).primeFactors.card := by omega
  have : Group.IsSolvable G := hG.isSolvable
  have hsylow_center : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      (P : Subgroup G) ≤ Subgroup.center G := by
    intro p hp_fact P
    have hp : p.Prime := hp_fact.out
    let C : Subgroup G := Subgroup.centralizer (P : Set G)
    suffices hC_top : C = ⊤ by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro g
      have hgC : g ∈ C := hC_top ▸ Subgroup.mem_top g
      exact ((Subgroup.mem_centralizer_iff.mp hgC) x hx).symm
    rw [← Subgroup.index_eq_one]
    by_contra hC_idx_ne1
    have hC_idx_ne0 : C.index ≠ 0 := C.index_ne_zero_of_finite
    obtain ⟨q, hq, hq_dvd_C⟩ := Nat.exists_prime_and_dvd hC_idx_ne1
    let S : Finset ℕ := insert p {q}
    have hS_card : S.card ≤ 2 := by
      calc S.card ≤ ({q} : Finset ℕ).card + 1 := Finset.card_insert_le p {q}
        _ = 2 := rfl
    have hnot_sub : ¬ (Nat.card G).primeFactors ⊆ S := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨r, hr_mem, hr_not_S⟩ := Finset.not_subset.mp hnot_sub
    have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd_G : r ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hr_mem
    let π : Set ℕ := {p, q}
    obtain ⟨H₀, hH₀⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) π
    have hP_pi : IsPiGroup π (P : Subgroup G) :=
      (isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup).mono
        (fun _ hx ↦ Or.inl (Set.mem_singleton_iff.mp hx))
    obtain ⟨g, hg_le⟩ := hH₀.exists_conj_le_of_isPiGroup hP_pi
    let H : Subgroup G := MulAut.conj g⁻¹ • H₀
    have hH_hall : H.IsHallPiSubgroup π := hH₀.conj_smul g⁻¹
    have hP_le_H : (P : Subgroup G) ≤ H := by
      intro x hx
      rw [mem_conj_smul_iff, inv_inv]
      exact hg_le (Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) (P : Subgroup G) hx)
    have hH_lt_top : H < ⊤ := by
      refine lt_of_le_of_ne le_top fun htop ↦ hr_not_S ?_
      have hr_π : r ∈ π :=
        (isPiGroup_iff_prime_dvd_card.mp hH_hall.isPiGroup) r hr (by rwa [htop, Subgroup.card_top])
      rcases hr_π with rfl | rfl <;> simp [S]
    have : IsMulCommutative H := hG.isMulCommutative_of_lt_top hH_lt_top
    have hH_le_C : H ≤ C := by
      intro y hy
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      exact congrArg Subtype.val (mul_comm' (⟨x, hP_le_H hx⟩ : H) ⟨y, hy⟩)
    have hidx_dvd : C.index ∣ H.index := Subgroup.index_dvd_of_le hH_le_C
    exact hH_hall.not_dvd_index hq (Or.inr rfl) (hq_dvd_C.trans hidx_dvd)
  have hZ_top : Subgroup.center G = ⊤ := by
    rw [← Subgroup.index_eq_one]
    by_contra hZ_ne1
    obtain ⟨p, hp, hp_dvd_Z⟩ := Nat.exists_prime_and_dvd hZ_ne1
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := default
    have hP_le_Z : (P : Subgroup G) ≤ Subgroup.center G := hsylow_center p P
    exact P.not_dvd_index (hp_dvd_Z.trans (Subgroup.index_dvd_of_le hP_le_Z))
  have hG_comm : IsMulCommutative G :=
    ⟨⟨fun a b ↦ (Subgroup.mem_center_iff.mp (hZ_top ▸ Subgroup.mem_top b) a)⟩⟩
  exact hG.not_isMulCommutative hG_comm

/-- The number of distinct prime divisors of the order of a finite minimal non-abelian group equals
either $1$ or $2$. -/
theorem IsMinimalNonAbelian.card_primeFactors_eq_one_or_two {G : Type*} [Group G] [Finite G]
    (hG : IsMinimalNonAbelian G) :
    (Nat.card G).primeFactors.card = 1 ∨ (Nat.card G).primeFactors.card = 2 := by
  have h1 := hG.one_le_card_primeFactors
  have h2 := hG.card_primeFactors_le_two
  omega

end Group

end MinimalNonAbelian

/-! ### 3. Concrete `[Nontrivial]` Separation Witnesses -/

section ConcreteWitnesses

/-- The dihedral group `DihedralGroup 3` of order $6$ ($\cong S_3$) is minimal non-abelian. -/
theorem DihedralGroup.isMinimalNonAbelian_three :
    Group.IsMinimalNonAbelian (DihedralGroup 3) := by
  refine Group.isMinimalNonAbelian_of_natCard_eq_prime_mul_prime Nat.prime_two Nat.prime_three
    (DihedralGroup.nat_card (n := 3)) ?_
  intro hcomm
  have hmul :
      (DihedralGroup.r 1 : DihedralGroup 3) * DihedralGroup.sr 0 =
        DihedralGroup.sr 0 * DihedralGroup.r 1 :=
    mul_comm' _ _
  revert hmul
  decide

/-- The symmetric group `Equiv.Perm (Fin 3)` ($S_3$) of order $6$ is minimal non-abelian. -/
theorem Equiv.Perm.isMinimalNonAbelian_fin_three :
    Group.IsMinimalNonAbelian (Equiv.Perm (Fin 3)) := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 2 * 3 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  refine Group.isMinimalNonAbelian_of_natCard_eq_prime_mul_prime Nat.prime_two Nat.prime_three
    hcard ?_
  intro hcomm
  have hmul :
      (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2 =
        (Equiv.swap (1 : Fin 3) 2) * Equiv.swap 0 1 :=
    mul_comm' _ _
  revert hmul
  decide

/-- The dihedral group `DihedralGroup 4` ($D_8$) of order $8 = 2^3$ is minimal non-abelian. -/
theorem DihedralGroup.isMinimalNonAbelian_four :
    Group.IsMinimalNonAbelian (DihedralGroup 4) := by
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [DihedralGroup.nat_card]
    decide
  refine Group.isMinimalNonAbelian_of_natCard_eq_prime_cube Nat.prime_two hcard ?_
  intro hcomm
  have hmul :
      (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 =
        DihedralGroup.sr 0 * DihedralGroup.r 1 :=
    mul_comm' _ _
  revert hmul
  decide

/-- The quaternion group `QuaternionGroup 2` ($Q_8$) of order $8 = 2^3$ is minimal non-abelian. -/
theorem QuaternionGroup.isMinimalNonAbelian_two :
    Group.IsMinimalNonAbelian (QuaternionGroup 2) := by
  have hcard : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    decide
  exact Group.isMinimalNonAbelian_of_natCard_eq_prime_cube Nat.prime_two hcard
    (not_isMulCommutative_quaternionGroup_two_pow (k := 1) le_rfl)

/-- The alternating group `alternatingGroup (Fin 4)` ($A_4$) of order $12$ is minimal
non-abelian. -/
theorem alternatingGroup.isMinimalNonAbelian_fin_four :
    Group.IsMinimalNonAbelian (alternatingGroup (Fin 4)) := by
  have hnc : ¬ IsMulCommutative (alternatingGroup (Fin 4)) := by
    intro hcomm
    let x : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    let y : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    have hxy : x * y = y * x := mul_comm' x y
    revert hxy
    decide
  refine ⟨hnc, fun H hH ↦ ?_⟩
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hdvd : Nat.card H ∣ 12 := hcardA4 ▸ H.card_subgroup_dvd_card
  have hne12 : Nat.card H ≠ 12 := fun heq ↦
    hH.ne (Subgroup.eq_top_of_card_eq H (heq.trans hcardA4.symm))
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hle12 : Nat.card H ≤ 12 := Nat.le_of_dvd (by omega) hdvd
  have hcases :
      Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨ Nat.card H = 6 := by
    have : ∀ d : ℕ, 0 < d → d ≤ 12 → d ≠ 12 → d ∣ 12 →
        d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 := by
      intro d hd0 hd12 hdne hddvd
      interval_cases d <;> omega
    exact this (Nat.card H) hpos hle12 hne12 hdvd
  rcases hcases with h1 | h2 | h3 | h4 | h6
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic H := isCyclic_of_card_dvd_prime (p := 2) (by rw [h1]; exact one_dvd 2)
    infer_instance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic H := isCyclic_of_prime_card h2
    infer_instance
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclic H := isCyclic_of_prime_card h3
    infer_instance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h4
  · exfalso
    have hidx2 : H.index = 2 := by
      have hm := H.card_mul_index
      rw [h6, hcardA4] at hm
      omega
    have hsq_mem : ∀ g : alternatingGroup (Fin 4), g ^ 2 ∈ H := fun g ↦
      sq g ▸ (H.mul_mem_iff_of_index_two hidx2).mpr Iff.rfl
    let u : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    let v : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    have hu_eq : (u ^ 2) ^ 2 = u := by decide
    have hv_eq : (v ^ 2) ^ 2 = v := by decide
    have hu_mem : u ∈ H := hu_eq ▸ hsq_mem (u ^ 2)
    have hv_mem : v ∈ H := hv_eq ▸ hsq_mem (v ^ 2)
    let a : alternatingGroup (Fin 4) := u * (v * v)
    let b : alternatingGroup (Fin 4) := (v * v) * u
    let c : alternatingGroup (Fin 4) := a * b
    have ha : a ∈ H := H.mul_mem hu_mem (H.mul_mem hv_mem hv_mem)
    have hb : b ∈ H := H.mul_mem (H.mul_mem hv_mem hv_mem) hu_mem
    have hc : c ∈ H := H.mul_mem ha hb
    have hcover : ∀ g : alternatingGroup (Fin 4),
        g = 1 ∨ g = u ∨ g = u * u ∨ g = a ∨ g = b ∨ g = c ∨
          g = a * u ∨ g = a * (u * u) ∨ g = b * u ∨ g = b * (u * u) ∨
          g = c * u ∨ g = c * (u * u) := by
      decide
    refine hH.ne (eq_top_iff.mpr fun g _ ↦ ?_)
    rcases hcover g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact hu_mem
    · exact H.mul_mem hu_mem hu_mem
    · exact ha
    · exact hb
    · exact hc
    · exact H.mul_mem ha hu_mem
    · exact H.mul_mem ha (H.mul_mem hu_mem hu_mem)
    · exact H.mul_mem hb hu_mem
    · exact H.mul_mem hb (H.mul_mem hu_mem hu_mem)
    · exact H.mul_mem hc hu_mem
    · exact H.mul_mem hc (H.mul_mem hu_mem hu_mem)

namespace Group

/-- Negative abelian witness: for every $n \in \mathbb{N}$, the cyclic group
`Multiplicative (ZMod n)` is commutative and therefore not minimal non-abelian. -/
theorem not_isMinimalNonAbelian_multiplicative_zmod (n : ℕ) :
    ¬ IsMinimalNonAbelian (Multiplicative (ZMod n)) :=
  fun h ↦ h.not_isMulCommutative inferInstance

end Group

/-- Negative non-abelian witness: the dihedral group `DihedralGroup 6` ($D_{12}$) of order $12$ is
not minimal non-abelian, since its index-$2$ subgroup generated by `r 2` and `sr 0` is isomorphic to
$D_6$ and non-commutative. -/
theorem DihedralGroup.not_isMinimalNonAbelian_six :
    ¬ Group.IsMinimalNonAbelian (DihedralGroup 6) := by
  intro hG
  let cast₂ : ZMod 6 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom
  let parity₆ : DihedralGroup 6 →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ match g with
        | DihedralGroup.r i => Multiplicative.ofAdd (cast₂ i)
        | DihedralGroup.sr i => Multiplicative.ofAdd (cast₂ i)
      map_one' := by
        change Multiplicative.ofAdd (cast₂ 0) = 1
        rw [map_zero, ofAdd_zero]
      map_mul' := by
        have hsub : ∀ a b : ZMod 2, b - a = a + b := by decide
        rintro (i | i) (j | j) <;>
          simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
            DihedralGroup.sr_mul_sr, map_add, map_sub, hsub, ofAdd_add] }
  let H : Subgroup (DihedralGroup 6) := parity₆.ker
  have hH_lt : H < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hmem : DihedralGroup.r 1 ∈ H := htop ▸ Subgroup.mem_top _
    have hker : parity₆ (DihedralGroup.r 1) = 1 := MonoidHom.mem_ker.mp hmem
    revert hker
    decide
  have hH_comm : IsMulCommutative H := hG.isMulCommutative_of_lt_top hH_lt
  have hr2 : DihedralGroup.r 2 ∈ H := by
    rw [MonoidHom.mem_ker]
    decide
  have hsr0 : DihedralGroup.sr 0 ∈ H := by
    rw [MonoidHom.mem_ker]
    decide
  have hmul :
      (⟨DihedralGroup.r 2, hr2⟩ : H) * ⟨DihedralGroup.sr 0, hsr0⟩ =
        ⟨DihedralGroup.sr 0, hsr0⟩ * ⟨DihedralGroup.r 2, hr2⟩ :=
    mul_comm' _ _
  have hval : (DihedralGroup.r 2 : DihedralGroup 6) * DihedralGroup.sr 0 =
      DihedralGroup.sr 0 * DihedralGroup.r 2 :=
    congrArg Subtype.val hmul
  revert hval
  decide

/-- Negative non-abelian witness: the symmetric group `Equiv.Perm (Fin 4)` ($S_4$) of order $24$ is
not minimal non-abelian, since its proper alternating subgroup $A_4$ is non-commutative. -/
theorem Equiv.Perm.not_isMinimalNonAbelian_fin_four :
    ¬ Group.IsMinimalNonAbelian (Equiv.Perm (Fin 4)) := by
  intro hG
  have hlt : alternatingGroup (Fin 4) < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hmem : Equiv.swap (0 : Fin 4) 1 ∈ alternatingGroup (Fin 4) :=
      htop ▸ Subgroup.mem_top _
    have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp hmem
    revert hsign
    decide
  exact alternatingGroup.isMinimalNonAbelian_fin_four.not_isMulCommutative
    (hG.isMulCommutative_of_lt_top hlt)

end ConcreteWitnesses
