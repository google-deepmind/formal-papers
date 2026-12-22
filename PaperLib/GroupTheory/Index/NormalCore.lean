module

public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.Fin.VecNotation
import TauCeti.GroupTheory.Index.Three

/-!
# Normal Core Algebra, Stabilizer-Reduced Poincaré Bounds, and Index-Three Dichotomy

This file develops the lattice algebra of the normal core `Subgroup.normalCore`, refines Poincaré's
factorial index bound by dividing out the stabilizer factor `H.index` to obtain
`H.normalCore.relIndex H ∣ (H.index - 1)!`, deduces coprime-factorial and prime-divisor normality
criteria, establishes unconditional factorial product bounds for normal cores of binary and finite
indexed intersections, and proves the index-three normal core dichotomy together with the normal
converse of `Subgroup.index_eq_three_of_sq_notMem` from `TauCeti.GroupTheory.Index.Three`.

## Main declarations

- `Subgroup.normalCore_top`, `AddSubgroup.normalCore_top`: the normal core of `⊤` is `⊤`.
- `Subgroup.normalCore_bot`, `AddSubgroup.normalCore_bot`: the normal core of `⊥` is `⊥`.
- `Subgroup.normalCore_inf`, `AddSubgroup.normalCore_inf`: `normalCore` commutes with binary
  intersections.
- `Subgroup.normalCore_iInf`, `AddSubgroup.normalCore_iInf`: `normalCore` commutes with arbitrary
  indexed infima.
- `Subgroup.normal_iff_normalCore_eq_self`, `AddSubgroup.normal_iff_normalCore_eq_self`: a subgroup
  is normal if and only if it equals its normal core.
- `Subgroup.le_normalCore_self_iff`, `AddSubgroup.le_normalCore_self_iff`: `H ≤ H.normalCore` holds
  if and only if `H` is normal.
- `Subgroup.relIndex_normalCore_eq_one_iff`, `AddSubgroup.relIndex_normalCore_eq_one_iff`: the
  relative index of `H.normalCore` in `H` equals `1` if and only if `H` is normal.
- `Subgroup.index_normalCore_eq_iff_normal`, `AddSubgroup.index_normalCore_eq_iff_normal`: for a
  finite-index subgroup `H`, `H.normalCore.index = H.index` if and only if `H` is normal.
- `Subgroup.relIndex_normalCore_dvd_factorial_pred`,
  `AddSubgroup.relIndex_normalCore_dvd_factorial_pred`: for a finite-index subgroup `H`,
  `H.normalCore.relIndex H ∣ (H.index - 1)!`.
- `Subgroup.relIndex_normalCore_le_factorial_pred`,
  `AddSubgroup.relIndex_normalCore_le_factorial_pred`: for a finite-index subgroup `H`,
  `H.normalCore.relIndex H ≤ (H.index - 1)!`.
- `Subgroup.normal_of_coprime_relIndex_factorial_pred`,
  `AddSubgroup.normal_of_coprime_relIndex_factorial_pred`: normality of a finite-index subgroup `H`
  when `H.normalCore.relIndex H` is coprime to `(H.index - 1)!`.
- `Subgroup.normal_of_coprime_natCard_factorial_pred`,
  `AddSubgroup.normal_of_coprime_natCard_factorial_pred`: normality of a finite-index subgroup `H`
  when `Nat.card H` is coprime to `(H.index - 1)!`.
- `Subgroup.normal_of_forall_prime_le_index`, `AddSubgroup.normal_of_forall_prime_le_index`:
  normality of a finite-index subgroup `H` whenever every prime divisor of `Nat.card H` is at least
  `H.index`.
- `Subgroup.index_normalCore_inf_le`, `AddSubgroup.index_normalCore_inf_le`: unconditional product
  bound `(H ⊓ K).normalCore.index ≤ H.normalCore.index * K.normalCore.index`.
- `Subgroup.index_normalCore_inf_le_mul_factorial`,
  `AddSubgroup.index_normalCore_inf_le_mul_factorial`: unconditional factorial product bound
  `(H ⊓ K).normalCore.index ≤ H.index ! * K.index !`.
- `Subgroup.index_normalCore_iInf_le_prod_factorial`,
  `AddSubgroup.index_normalCore_iInf_le_prod_factorial`: unconditional finite product bound
  `(⨅ i, f i).normalCore.index ≤ ∏ i, (f i).index !`.
- `Subgroup.relIndex_normalCore_eq_one_or_two_of_index_three`,
  `AddSubgroup.relIndex_normalCore_eq_one_or_two_of_index_three`: for `H.index = 3`,
  `H.normalCore.relIndex H` is `1` or `2`.
- `Subgroup.normal_or_index_normalCore_eq_six_of_index_three`,
  `AddSubgroup.normal_or_index_normalCore_eq_six_of_index_three`: dichotomy between normality with
  core index `3` and non-normality with core index `6` when `H.index = 3`.
- `Subgroup.index_eq_three_iff_of_normal`, `AddSubgroup.index_eq_three_iff_of_normal`: a normal
  subgroup `H` has index `3` if and only if some `g` satisfies `g ^ 2 ∉ H` and `1, g, g⁻¹` cover
  all cosets of `H`.
- `Subgroup.dihedral_zero_relIndex_normalCore_sharpness_witness`: `[Nontrivial]` sharpness witness
  on `DihedralGroup 0` showing that `[H.FiniteIndex]` cannot be omitted in
  `Subgroup.relIndex_normalCore_dvd_factorial_pred` and
  `Subgroup.relIndex_normalCore_le_factorial_pred`.
- `AddSubgroup.int_index_three_normal_witness`: `[Nontrivial]` witness for the normal branch of the
  index-three dichotomy on `ℤ`.
- `Subgroup.perm_fin_three_index_three_nonnormal_witness`: `[Nontrivial]` witness for the
  non-normal branch of the index-three dichotomy on `Equiv.Perm (Fin 3)`.

## References

* Nir Lazarovich, *Finite index rigidity of hyperbolic groups*, arXiv:2302.04484 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace Subgroup

section Group

variable {G : Type*} [Group G]

/-- The normal core of the top subgroup `⊤` is `⊤`. -/
@[to_additive (attr := simp high, grind =) /-- The normal core of the top additive subgroup `⊤` is
`⊤`. -/, simp high, grind =]
theorem normalCore_top : (⊤ : Subgroup G).normalCore = ⊤ :=
  normalCore_eq_self ⊤

/-- The normal core of the bottom subgroup `⊥` is `⊥`. -/
@[to_additive (attr := simp high, grind =) /-- The normal core of the bottom additive subgroup `⊥`
is `⊥`. -/, simp high, grind =]
theorem normalCore_bot : (⊥ : Subgroup G).normalCore = ⊥ :=
  normalCore_eq_self ⊥

/-- The normal core of the intersection of two subgroups is the intersection of their normal
cores. -/
@[to_additive /-- The normal core of the intersection of two additive subgroups is the intersection
of their normal cores. -/]
theorem normalCore_inf (H K : Subgroup G) :
    (H ⊓ K).normalCore = H.normalCore ⊓ K.normalCore :=
  le_antisymm (le_inf (normalCore_mono inf_le_left) (normalCore_mono inf_le_right))
    (normal_le_normalCore.mpr (inf_le_inf H.normalCore_le K.normalCore_le))

/-- The normal core of an indexed infimum of subgroups is the infimum of their normal cores. -/
@[to_additive /-- The normal core of an indexed infimum of additive subgroups is the infimum of
their normal cores. -/]
theorem normalCore_iInf {ι : Sort*} (f : ι → Subgroup G) :
    (⨅ i, f i).normalCore = ⨅ i, (f i).normalCore := by
  have : (⨅ i, (f i).normalCore).Normal := normal_iInf_normal fun i ↦ (f i).normalCore_normal
  refine le_antisymm (le_iInf fun i ↦ normalCore_mono (iInf_le f i)) ?_
  exact normal_le_normalCore.mpr (iInf_mono fun i ↦ (f i).normalCore_le)

/-- A subgroup `H` is normal if and only if its normal core equals `H`. -/
@[to_additive /-- An additive subgroup `H` is normal if and only if its normal core equals `H`. -/]
theorem normal_iff_normalCore_eq_self {H : Subgroup G} :
    H.Normal ↔ H.normalCore = H :=
  ⟨fun _ ↦ H.normalCore_eq_self, fun h ↦ h ▸ H.normalCore_normal⟩

/-- A subgroup `H` is contained in `H.normalCore` if and only if `H` is normal. -/
@[to_additive (attr := simp, grind =) /-- An additive subgroup `H` is contained in `H.normalCore`
if and only if `H` is normal. -/, simp, grind =]
theorem le_normalCore_self_iff {H : Subgroup G} :
    H ≤ H.normalCore ↔ H.Normal :=
  ⟨fun h ↦ normal_iff_normalCore_eq_self.mpr (le_antisymm H.normalCore_le h),
    fun h ↦ (normal_iff_normalCore_eq_self.mp h).ge⟩

/-- The relative index of `H.normalCore` in `H` equals `1` if and only if `H` is normal, with no
finiteness hypothesis on `G` or `H.index`. -/
@[to_additive (attr := simp high, grind =) relIndex_normalCore_eq_one_iff
  /-- The relative index of `H.normalCore` in `H` equals `1` if and only if `H` is normal, with no
  finiteness hypothesis on `G` or `H.index`. -/, simp high, grind =]
theorem relIndex_normalCore_eq_one_iff {H : Subgroup G} :
    H.normalCore.relIndex H = 1 ↔ H.Normal := by
  rw [relIndex_eq_one, le_normalCore_self_iff]

/-- For a finite-index subgroup `H`, the index of `H.normalCore` equals `H.index` if and only if
`H` is normal. -/
@[to_additive /-- For a finite-index additive subgroup `H`, the index of `H.normalCore` equals
`H.index` if and only if `H` is normal. -/]
theorem index_normalCore_eq_iff_normal {H : Subgroup G} [H.FiniteIndex] :
    H.normalCore.index = H.index ↔ H.Normal := by
  rw [← relIndex_normalCore_eq_one_iff, ← relIndex_mul_index H.normalCore_le,
    mul_eq_right₀ H.index_ne_zero]

/-- **Stabilizer-reduced Poincaré theorem.** For a finite-index subgroup `H`, the relative index of
`H.normalCore` in `H` divides `(H.index - 1)!`. -/
@[to_additive /-- **Stabilizer-reduced Poincaré theorem.** For a finite-index additive subgroup
`H`, the relative index of `H.normalCore` in `H` divides `(H.index - 1)!`. -/]
theorem relIndex_normalCore_dvd_factorial_pred (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore.relIndex H ∣ (H.index - 1)! := by
  refine Nat.dvd_of_mul_dvd_mul_right H.index_pos ?_
  rw [relIndex_mul_index H.normalCore_le, mul_comm, Nat.mul_factorial_pred H.index_ne_zero]
  exact H.index_normalCore_dvd_factorial_index

/-- For a finite-index subgroup `H`, the relative index of `H.normalCore` in `H` is at most
`(H.index - 1)!`. -/
@[to_additive /-- For a finite-index additive subgroup `H`, the relative index of `H.normalCore` in
`H` is at most `(H.index - 1)!`. -/]
theorem relIndex_normalCore_le_factorial_pred (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore.relIndex H ≤ (H.index - 1)! :=
  Nat.le_of_dvd (Nat.factorial_pos _) (relIndex_normalCore_dvd_factorial_pred H)

/-- A finite-index subgroup `H` is normal whenever `H.normalCore.relIndex H` is coprime to
`(H.index - 1)!`. -/
@[to_additive /-- A finite-index additive subgroup `H` is normal whenever
`H.normalCore.relIndex H` is coprime to `(H.index - 1)!`. -/]
theorem normal_of_coprime_relIndex_factorial_pred {H : Subgroup G} [H.FiniteIndex]
    (h : (H.normalCore.relIndex H).Coprime (H.index - 1)!) : H.Normal :=
  relIndex_normalCore_eq_one_iff.mp <|
    Nat.eq_one_of_dvd_coprimes h dvd_rfl (relIndex_normalCore_dvd_factorial_pred H)

/-- A finite-index subgroup `H` is normal whenever `Nat.card H` is coprime to `(H.index - 1)!`. -/
@[to_additive /-- A finite-index additive subgroup `H` is normal whenever `Nat.card H` is coprime
to `(H.index - 1)!`. -/]
theorem normal_of_coprime_natCard_factorial_pred {H : Subgroup G} [H.FiniteIndex]
    (h : (Nat.card H).Coprime (H.index - 1)!) : H.Normal :=
  normal_of_coprime_relIndex_factorial_pred <|
    h.coprime_dvd_left (relIndex_dvd_card H.normalCore H)

/-- A finite-index subgroup `H` is normal if every prime divisor `p` of `Nat.card H` satisfies
`H.index ≤ p` (including when `H` is infinite, where `Nat.card H = 0` forces `H.index ≤ 2`). -/
@[to_additive /-- A finite-index additive subgroup `H` is normal if every prime divisor `p` of
`Nat.card H` satisfies `H.index ≤ p` (including when `H` is infinite, where `Nat.card H = 0` forces
`H.index ≤ 2`). -/]
theorem normal_of_forall_prime_le_index {H : Subgroup G} [H.FiniteIndex]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → H.index ≤ p) : H.Normal := by
  refine normal_of_coprime_natCard_factorial_pred ?_
  by_contra hnc
  obtain ⟨p, hp, hpH, hpF⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hp_le : p ≤ H.index - 1 := hp.dvd_factorial.mp hpF
  have hidx_le : H.index ≤ p := h p hp hpH
  have hidx_pos : 0 < H.index := H.index_pos
  omega

/-- Unconditional product bound for the index of the normal core of a binary intersection. -/
@[to_additive /-- Unconditional product bound for the index of the normal core of a binary
intersection of additive subgroups. -/]
theorem index_normalCore_inf_le (H K : Subgroup G) :
    (H ⊓ K).normalCore.index ≤ H.normalCore.index * K.normalCore.index := by
  rw [normalCore_inf]
  exact index_inf_le

/-- Unconditional factorial product bound for the index of the normal core of a binary
intersection: `(H ⊓ K).normalCore.index ≤ H.index ! * K.index !`. -/
@[to_additive index_normalCore_inf_le_mul_factorial
  /-- Unconditional factorial product bound for the index of the normal core of a binary
  intersection of additive subgroups: `(H ⊓ K).normalCore.index ≤ H.index ! * K.index !`. -/]
theorem index_normalCore_inf_le_mul_factorial (H K : Subgroup G) :
    (H ⊓ K).normalCore.index ≤ H.index ! * K.index ! :=
  (index_normalCore_inf_le H K).trans <|
    Nat.mul_le_mul H.index_normalCore_le_factorial_index K.index_normalCore_le_factorial_index

/-- Unconditional factorial product bound for the index of the normal core of a finite indexed
infimum: `(⨅ i, f i).normalCore.index ≤ ∏ i, (f i).index !`. -/
@[to_additive index_normalCore_iInf_le_prod_factorial
  /-- Unconditional factorial product bound for the index of the normal core of a finite indexed
  infimum of additive subgroups: `(⨅ i, f i).normalCore.index ≤ ∏ i, (f i).index !`. -/]
theorem index_normalCore_iInf_le_prod_factorial {ι : Type*} [Fintype ι] (f : ι → Subgroup G) :
    (⨅ i, f i).normalCore.index ≤ ∏ i, (f i).index ! := by
  rw [normalCore_iInf]
  exact (index_iInf_le fun i ↦ (f i).normalCore).trans <|
    Finset.prod_le_prod fun i _ ↦ (f i).index_normalCore_le_factorial_index

/-- If `H` has index `3`, then `H.normalCore.relIndex H` is either `1` or `2`. -/
@[to_additive relIndex_normalCore_eq_one_or_two_of_index_three
  /-- If an additive subgroup `H` has index `3`, then `H.normalCore.relIndex H` is either `1` or
  `2`. -/]
theorem relIndex_normalCore_eq_one_or_two_of_index_three {H : Subgroup G} (hH : H.index = 3) :
    H.normalCore.relIndex H = 1 ∨ H.normalCore.relIndex H = 2 := by
  have : H.FiniteIndex := ⟨by omega⟩
  have hdvd : H.normalCore.relIndex H ∣ 2 := by
    simpa [hH] using relIndex_normalCore_dvd_factorial_pred H
  exact (Nat.dvd_prime Nat.prime_two).mp hdvd

/-- **Index-three normal core dichotomy.** If `H` has index `3`, then either `H` is normal with
`H.normalCore.index = 3`, or `H` is non-normal with `H.normalCore.index = 6`. -/
@[to_additive /-- **Index-three normal core dichotomy.** If an additive subgroup `H` has index `3`,
then either `H` is normal with `H.normalCore.index = 3`, or `H` is non-normal with
`H.normalCore.index = 6`. -/]
theorem normal_or_index_normalCore_eq_six_of_index_three {H : Subgroup G} (hH : H.index = 3) :
    (H.Normal ∧ H.normalCore.index = 3) ∨ (¬ H.Normal ∧ H.normalCore.index = 6) := by
  have hmul : H.normalCore.relIndex H * 3 = H.normalCore.index := by
    rw [← hH, relIndex_mul_index H.normalCore_le]
  rcases relIndex_normalCore_eq_one_or_two_of_index_three hH with h1 | h2
  · left
    exact ⟨relIndex_normalCore_eq_one_iff.mp h1, by omega⟩
  · right
    refine ⟨fun hn ↦ ?_, by omega⟩
    have := relIndex_normalCore_eq_one_iff.mpr hn
    omega

/-- A normal subgroup `H` has index `3` if and only if there exists `g : G` with `g ^ 2 ∉ H` such
that every `a : G` lies in one of the three left cosets `H`, `g H`, or `g⁻¹ H`. -/
@[to_additive /-- A normal additive subgroup `H` has index `3` if and only if there exists `g : G`
with `2 • g ∉ H` such that every `a : G` lies in one of the three cosets `H`, `g + H`, or
`-g + H`. -/]
theorem index_eq_three_iff_of_normal {H : Subgroup G} [H.Normal] :
    H.index = 3 ↔ ∃ g : G, g ^ 2 ∉ H ∧ ∀ a : G, a ∈ H ∨ g⁻¹ * a ∈ H ∨ g * a ∈ H := by
  refine ⟨fun hH ↦ ?_, fun ⟨g, hg, ha⟩ ↦ index_eq_three_of_sq_notMem hg ha⟩
  have hcard : Nat.card (G ⧸ H) = 3 := hH
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial (G ⧸ H) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q, hq1⟩ := exists_ne (1 : G ⧸ H)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hpow3 : ((g : G ⧸ H)) ^ 3 = 1 := by
    simpa [hcard] using pow_card_eq_one' (x := (g : G ⧸ H))
  have hsq1 : ((g : G ⧸ H)) ^ 2 ≠ 1 := by
    intro h2
    apply hq1
    have hmul : (g : G ⧸ H) ^ 2 * (g : G ⧸ H) = (g : G ⧸ H) ^ 3 := (pow_succ _ 2).symm
    rw [h2, hpow3, one_mul] at hmul
    exact hmul
  have hg2 : g ^ 2 ∉ H := by
    intro hmem
    apply hsq1
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hmem
  let e : Fin 3 → G ⧸ H := ![1, (g : G ⧸ H), (g : G ⧸ H)⁻¹]
  have hne12 : (g : G ⧸ H) ≠ (g : G ⧸ H)⁻¹ := by
    intro h
    apply hsq1
    rw [sq, ← mul_eq_one_iff_eq_inv.mpr h]
  have hinj : Function.Injective e := by
    simp [e, Function.Injective, Fin.forall_fin_succ, hq1, hq1.symm, hne12, hne12.symm]
  have hbij : Function.Bijective e :=
    (Nat.bijective_iff_injective_and_card e).mpr ⟨hinj, by simp [hcard]⟩
  refine ⟨g, hg2, fun a ↦ ?_⟩
  obtain ⟨i, hi⟩ := hbij.2 (a : G ⧸ H)
  fin_cases i
  · left
    exact (QuotientGroup.eq_one_iff a).mp hi.symm
  · right; left
    exact QuotientGroup.eq.mp hi
  · right; right
    have hi' : ((g⁻¹ : G) : G ⧸ H) = (a : G ⧸ H) := by simpa [e] using hi
    simpa using QuotientGroup.eq.mp hi'

end Group

/-- Authentic `[Nontrivial]` witness for the non-normal branch of the index-three normal core
dichotomy: in `Equiv.Perm (Fin 3)`, the stabilizer `H` of `0` has index `3`, is not normal, has
`H.normalCore.relIndex H = 2`, and has `H.normalCore.index = 6`. -/
theorem perm_fin_three_index_three_nonnormal_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      let H := MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
      H.index = 3 ∧ ¬ H.Normal ∧ H.normalCore.relIndex H = 2 ∧ H.normalCore.index = 6 := by
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩, ?_⟩
  dsimp only
  set H := MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
  have hidx : H.index = 3 := by
    rw [MulAction.index_stabilizer_of_transitive, Nat.card_fin]
  have hnotnorm : ¬ H.Normal := by
    intro hN
    have hmem : Equiv.swap (1 : Fin 3) 2 ∈ H := by
      rw [MulAction.mem_stabilizer_iff]
      decide
    have hconj := hN.conj_mem _ hmem (Equiv.swap (0 : Fin 3) 1)
    rw [MulAction.mem_stabilizer_iff] at hconj
    exact absurd hconj (by decide)
  have hrel : H.normalCore.relIndex H = 2 := by
    rcases relIndex_normalCore_eq_one_or_two_of_index_three hidx with h1 | h2
    · exact (hnotnorm (relIndex_normalCore_eq_one_iff.mp h1)).elim
    · exact h2
  have hcore : H.normalCore.index = 6 := by
    rcases normal_or_index_normalCore_eq_six_of_index_three hidx with ⟨hn, _⟩ | ⟨_, h6⟩
    · exact (hnotnorm hn).elim
    · exact h6
  exact ⟨hidx, hnotnorm, hrel, hcore⟩

/-- Authentic `[Nontrivial]` sharpness witness for `[H.FiniteIndex]` in
`relIndex_normalCore_dvd_factorial_pred` and `relIndex_normalCore_le_factorial_pred`: in the
infinite dihedral group `DihedralGroup 0`, the reflection subgroup
`H = Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 0))` has infinite index `H.index = 0`, trivial
normal core `H.normalCore = ⊥`, and relative index `H.normalCore.relIndex H = 2`, so neither
`H.normalCore.relIndex H ∣ (H.index - 1)!` nor `H.normalCore.relIndex H ≤ (H.index - 1)!` holds. -/
theorem dihedral_zero_relIndex_normalCore_sharpness_witness :
    Nontrivial (DihedralGroup 0) ∧
      let H := Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 0))
      H.index = 0 ∧ H.normalCore = ⊥ ∧ H.normalCore.relIndex H = 2 ∧
        ¬ (H.normalCore.relIndex H ∣ (H.index - 1)!) ∧
        ¬ (H.normalCore.relIndex H ≤ (H.index - 1)!) := by
  refine ⟨inferInstance, ?_⟩
  dsimp only
  set H := Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 0))
  have hcard : Nat.card H = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hidx : H.index = 0 := by
    have hmul := H.card_mul_index
    rw [hcard, DihedralGroup.nat_card] at hmul
    omega
  have hmem : ∀ x ∈ H, x = 1 ∨ x = DihedralGroup.sr 0 := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hsq : (DihedralGroup.sr (0 : ZMod 0)) ^ (2 : ℤ) = 1 := by
      rw [zpow_two, DihedralGroup.sr_mul_self]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      calc (DihedralGroup.sr (0 : ZMod 0)) ^ (m + m)
          = ((DihedralGroup.sr (0 : ZMod 0)) ^ (2 : ℤ)) ^ m := by rw [← two_mul, zpow_mul]
        _ = 1 := by rw [hsq, one_zpow]
    · right
      calc (DihedralGroup.sr (0 : ZMod 0)) ^ (2 * m + 1)
          = ((DihedralGroup.sr (0 : ZMod 0)) ^ (2 : ℤ)) ^ m * DihedralGroup.sr 0 := by
            rw [zpow_add, zpow_mul, zpow_one]
        _ = DihedralGroup.sr 0 := by rw [hsq, one_zpow, one_mul]
  have hcore : H.normalCore = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    rcases hmem x (H.normalCore_le hx) with rfl | rfl
    · rfl
    · have hconj : DihedralGroup.r 1 * DihedralGroup.sr (0 : ZMod 0) * (DihedralGroup.r 1)⁻¹ ∈ H :=
        H.normalCore_le (H.normalCore_normal.conj_mem _ hx (DihedralGroup.r 1))
      rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hconj
      rcases hmem _ hconj with h1 | h2
      · rw [← DihedralGroup.r_zero] at h1
        nomatch h1
      · injection h2 with h2
        exact absurd h2 (by decide)
  have hrel : H.normalCore.relIndex H = 2 := by
    rw [hcore, Subgroup.relIndex_bot_left, hcard]
  exact ⟨hidx, hcore, hrel, by rw [hrel, hidx]; decide, by rw [hrel, hidx]; decide⟩

end Subgroup

namespace AddSubgroup

/-- Authentic `[Nontrivial]` witness for the normal branch of the index-three normal core
dichotomy: in `ℤ`, the subgroup `H = AddSubgroup.zmultiples (3 : ℤ)` has index `3`, is normal, and
satisfies `H.normalCore.index = 3`. -/
theorem int_index_three_normal_witness :
    Nontrivial ℤ ∧
      let H := AddSubgroup.zmultiples (3 : ℤ)
      H.index = 3 ∧ H.Normal ∧ H.normalCore.index = 3 := by
  refine ⟨inferInstance, ?_⟩
  dsimp only
  set H := AddSubgroup.zmultiples (3 : ℤ)
  have hidx : H.index = 3 := by
    simp [H]
  have hnorm : H.Normal := inferInstance
  have hcore : H.normalCore.index = 3 := by
    rw [H.normalCore_eq_self, hidx]
  exact ⟨hidx, hnorm, hcore⟩

end AddSubgroup
