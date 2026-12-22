module

public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.GroupTheory.Torsion
import TauCeti.GroupTheory.ResiduallyFinite
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Congruence Subgroups, Residual Finiteness, and Minkowski's Torsion Theorem

For a finite index type `ι` and a commutative ring `R`, this module develops the theory of
principal congruence subgroups and congruence subgroups of `GL(ι, R)` and `SL(ι, R)`, proves
residual finiteness and Malcev Hopfianity for integral linear groups and their finitely generated
subgroups, establishes Minkowski's torsion-freeness theorem (1887) at level `N ≥ 3` together with
the sharp exponent-`2` classification at level `N = 2`, and derives finite-subgroup reduction
injectivity, order divisibility bounds, and Selberg-type virtual torsion-freeness for subgroups of
`GL(ι, ℤ)` and `SL(ι, ℤ)`.

## Main declarations

* `Matrix.GeneralLinearGroup.principalCongruenceSubgroup`,
  `Matrix.SpecialLinearGroup.principalCongruenceSubgroup`,
  `Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod`,
  `Matrix.SpecialLinearGroup.principalCongruenceSubgroupZMod`: principal congruence subgroups of
  ideal level `I : Ideal R` and integer level `N : ℕ`, bridged to principal ideals, to `GL` via
  `SpecialLinearGroup.toGL`, and to `CongruenceSubgroup.Gamma` on `Fin 2`.
* Lattice, level, normality, and finite-index laws: `principalCongruenceSubgroup_mono`,
  `principalCongruenceSubgroup_top`, `principalCongruenceSubgroup_bot`,
  `principalCongruenceSubgroup_inf`, `principalCongruenceSubgroup_iInf`,
  `principalCongruenceSubgroupZMod_one`, `principalCongruenceSubgroupZMod_zero`,
  `principalCongruenceSubgroupZMod_anti_of_dvd`, `principalCongruenceSubgroupZMod_lcm`, and
  `FiniteIndex` instances for both `Matrix.GeneralLinearGroup` and `Matrix.SpecialLinearGroup`.
* `Matrix.GeneralLinearGroup.IsCongruenceSubgroup`,
  `Matrix.SpecialLinearGroup.IsCongruenceSubgroup`: congruence subgroup predicates on `GL(ι, ℤ)`
  and `SL(ι, ℤ)`, with closure under upward containment, binary intersection, and conjugation,
  finite-index corollaries, equivalence `Matrix.SpecialLinearGroup.isCongruenceSubgroup_fin_two_iff`
  with `CongruenceSubgroup.IsCongruenceSubgroup`, and `[Nontrivial]` non-congruence witnesses
  `Matrix.GeneralLinearGroup.not_isCongruenceSubgroup_bot_fin_two` and
  `Matrix.SpecialLinearGroup.not_isCongruenceSubgroup_bot_fin_two`.
* Residual finiteness and Malcev Hopfianity:
  `Matrix.GeneralLinearGroup.iInf_principalCongruenceSubgroupZMod_ne_zero`,
  `Matrix.SpecialLinearGroup.iInf_principalCongruenceSubgroupZMod_ne_zero`, global instances
  `Matrix.GeneralLinearGroup.instResiduallyFiniteInt` and
  `Matrix.SpecialLinearGroup.instResiduallyFiniteInt`, and Hopfian corollaries
  `Matrix.GeneralLinearGroup.injective_of_surjective_subgroup` and
  `Matrix.SpecialLinearGroup.injective_of_surjective_subgroup`.
* Minkowski's torsion theorem (`3 ≤ N`) and level-`2` sharpness:
  `isMulTorsionFree_principalCongruenceSubgroupZMod`,
  `eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder`,
  `sq_eq_one_of_mem_principalCongruenceSubgroupZMod_two`,
  `neg_one_mem_and_orderOf_eq_two_principalCongruenceSubgroupZMod_two`,
  `Matrix.GeneralLinearGroup.not_isMulTorsionFree_principalCongruenceSubgroupZMod_two`,
  `neg_one_mem_and_orderOf_eq_two_principalCongruenceSubgroupZMod_fin_two_two`, and
  `Matrix.SpecialLinearGroup.not_isMulTorsionFree_principalCongruenceSubgroupZMod_fin_two_two`.
* Finite-subgroup injection, order divisibility, and Selberg-type virtual torsion-freeness:
  `injOn_map_intCast_zmod_of_isOfFinOrder_inv_mul`, `injOn_map_intCast_zmod_of_finite`,
  `injective_domRestrict_map_intCast_zmod_of_finite`, `card_subgroup_dvd_card_zmod`,
  `orderOf_dvd_card_zmod`,
  `normal_finiteIndex_isMulTorsionFree_inf_principalCongruenceSubgroupZMod`, and
  `exists_normal_finiteIndex_isMulTorsionFree_subgroup`.

## References

* Ian Short, Matty Van Son, Andrei Zabolotskii, *Frieze patterns and Farey complexes*,
  arXiv:2312.12953 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Pointwise

namespace Matrix
/-! ### Private arithmetic helpers for Minkowski's torsion theorem -/

private lemma exists_max_pow_dvd_matrix {ι : Type*} {q : ℕ} (hq : 1 < q) {A : Matrix ι ι ℤ}
    (hA : A ≠ 0) {r : ℕ} (hr : ∀ i j, ((q : ℤ) ^ r) ∣ A i j) :
    ∃ t : ℕ, r ≤ t ∧ (∀ i j, ((q : ℤ) ^ t) ∣ A i j) ∧ ¬ ∀ i j, ((q : ℤ) ^ (t + 1)) ∣ A i j := by
  have hne : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext h)
  obtain ⟨i₀, j₀, hij₀⟩ := hne
  have hbdd : BddAbove {t : ℕ | ∀ i j, ((q : ℤ) ^ t) ∣ A i j} := by
    refine ⟨(A i₀ j₀).natAbs, fun t ht ↦ ?_⟩
    have hdvd : (q ^ t : ℕ) ∣ (A i₀ j₀).natAbs := by
      rw [← Int.natCast_dvd]
      simpa using ht i₀ j₀
    exact (Nat.lt_pow_self hq).le.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hij₀) hdvd)
  have hnonempty : ({t : ℕ | ∀ i j, ((q : ℤ) ^ t) ∣ A i j}).Nonempty := ⟨r, hr⟩
  exact ⟨sSup {t : ℕ | ∀ i j, ((q : ℤ) ^ t) ∣ A i j}, le_csSup hbdd hr,
    Nat.sSup_mem hnonempty hbdd, fun hsucc ↦ (Nat.lt_succ_self _).not_ge (le_csSup hbdd hsucc)⟩

private lemma pow_prime_ne_one_of_prime_pow_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr1 : 1 ≤ r) (hr2 : q = 2 → 2 ≤ r)
    {h : GeneralLinearGroup ι ℤ} (hh1 : h ≠ 1)
    (hh_dvd : ∀ i j, ((q : ℤ) ^ r) ∣ ((h : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j)) :
    h ^ p ≠ 1 := by
  intro hhp
  let A : Matrix ι ι ℤ := (h : Matrix ι ι ℤ) - 1
  have hA0 : A ≠ 0 := sub_ne_zero.mpr fun hmat ↦ hh1 (Units.ext hmat)
  obtain ⟨t, hrt, ht, htsucc⟩ := exists_max_pow_dvd_matrix hq.one_lt hA0 hh_dvd
  have ht1 : 1 ≤ t := hr1.trans hrt
  let B : Matrix ι ι ℤ := fun i j ↦ A i j / ((q : ℤ) ^ t)
  have hAB : ((q : ℤ) ^ t) • B = A := Matrix.ext fun i j ↦ Int.mul_ediv_cancel' (ht i j)
  have hB_not_dvd : ¬ ∀ i j, (q : ℤ) ∣ B i j := fun hBdvd ↦ htsucc fun i j ↦ by
    rw [pow_succ, ← hAB, Matrix.smul_apply, smul_eq_mul]
    exact mul_dvd_mul_left _ (hBdvd i j)
  have hhM : (h : Matrix ι ι ℤ) = 1 + ((q : ℤ) ^ t) • B := by
    rw [hAB, add_comm]
    exact (sub_add_cancel (h : Matrix ι ι ℤ) 1).symm
  have hpow1 : (1 + ((q : ℤ) ^ t) • B) ^ p = 1 := by
    rw [← hhM, ← Units.val_pow_eq_pow_val, hhp, Units.val_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hexp : (1 + ((q : ℤ) ^ t) • B) ^ (m + 1) =
      1 + ∑ k ∈ range (m + 1), ((m + 1).choose (k + 1) : ℤ) • (((q : ℤ) ^ t) • B) ^ (k + 1) := by
    rw [add_comm 1, (Commute.one_right (((q : ℤ) ^ t) • B)).add_pow, sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, one_pow, mul_one, one_mul, add_comm]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [(Nat.commute_cast _ _).eq, ← nsmul_eq_mul, ← natCast_zsmul]
  have hsum0 : ∑ k ∈ range (m + 1),
      ((m + 1).choose (k + 1) : ℤ) • (((q : ℤ) ^ t) • B) ^ (k + 1) = 0 :=
    add_left_cancel ((hexp.symm.trans hpow1).trans (add_zero 1).symm)
  rw [sum_range_succ', Nat.choose_one_right, pow_one, add_eq_zero_iff_eq_neg] at hsum0
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine hB_not_dvd fun i j ↦ ?_
  have hentry :
      ∑ x ∈ range m,
          ((m + 1).choose (x + 2) : ℤ) * ((q : ℤ) ^ (t * (x + 2)) * (B ^ (x + 2)) i j) =
        -(((m + 1 : ℕ) : ℤ) * ((q : ℤ) ^ t * B i j)) := by
    simpa only [Matrix.neg_apply, Matrix.sum_apply, smul_pow, ← pow_mul, Matrix.smul_apply,
      smul_eq_mul] using congrArg (fun X : Matrix ι ι ℤ ↦ X i j) hsum0
  rcases eq_or_ne (m + 1) q with hpq | hpq
  · have hdvd_lhs : ((q : ℤ) ^ (t + 1) * (q : ℤ)) ∣
        ∑ x ∈ range m,
          ((m + 1).choose (x + 2) : ℤ) * ((q : ℤ) ^ (t * (x + 2)) * (B ^ (x + 2)) i j) := by
      refine dvd_sum fun k _ ↦ ?_
      by_cases htk : t = 1 ∧ k = 0
      · rcases htk with ⟨rfl, rfl⟩
        have hq2 : 2 < q := lt_of_le_of_ne hq.two_le fun h2 ↦ by have := hr2 h2.symm; omega
        obtain ⟨c, hc⟩ := Int.natCast_dvd_natCast.mpr (hq.dvd_choose_self (by decide : 2 ≠ 0) hq2)
        refine ⟨c * (B ^ 2) i j, ?_⟩
        rw [hpq]
        simp only [Nat.reduceAdd, one_mul, hc]
        ring
      · have hle : t + 2 ≤ t * (k + 2) := by
          rcases eq_or_ne t 1 with rfl | htne
          · omega
          · have : 2 ≤ t := by omega
            nlinarith
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        exact ⟨((m + 1).choose (k + 2) : ℤ) * (q : ℤ) ^ d * (B ^ (k + 2)) i j, by
          rw [hd, pow_add, pow_succ]; ring⟩
    rw [hentry, dvd_neg, hpq, show (q : ℤ) * ((q : ℤ) ^ t * B i j) = (q : ℤ) ^ (t + 1) * B i j by
      rw [pow_succ', mul_assoc]] at hdvd_lhs
    exact (mul_dvd_mul_iff_left (pow_ne_zero (t + 1) hq0)).mp hdvd_lhs
  · have hdvd_lhs : ((q : ℤ) ^ t * (q : ℤ)) ∣
        ∑ x ∈ range m,
          ((m + 1).choose (x + 2) : ℤ) * ((q : ℤ) ^ (t * (x + 2)) * (B ^ (x + 2)) i j) := by
      refine dvd_sum fun k _ ↦ ?_
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show t + 1 ≤ t * (k + 2) by nlinarith)
      exact ⟨((m + 1).choose (k + 2) : ℤ) * (q : ℤ) ^ d * (B ^ (k + 2)) i j, by
        rw [hd, pow_add, pow_succ]; ring⟩
    rw [hentry, dvd_neg, show ((m + 1 : ℕ) : ℤ) * ((q : ℤ) ^ t * B i j) =
        (q : ℤ) ^ t * (((m + 1 : ℕ) : ℤ) * B i j) by ring] at hdvd_lhs
    have hcop : IsCoprime (q : ℤ) ((m + 1 : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hq.coprime_iff_not_dvd.mpr fun hdvd ↦
        hpq ((hp.dvd_iff_eq hq.ne_one).mp hdvd))
    exact hcop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (pow_ne_zero t hq0)).mp hdvd_lhs)
/-! ### Principal congruence subgroups and congruence subgroups of `GL(ι, R)` -/

namespace GeneralLinearGroup

/-- The principal congruence subgroup of `GL(ι, R)` of level `I : Ideal R`, defined as the kernel
of entrywise reduction `GL(ι, R) →* GL(ι, R ⧸ I)`. -/
def principalCongruenceSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (I : Ideal R) : Subgroup (GeneralLinearGroup ι R) :=
  (map (Ideal.Quotient.mk I)).ker

/-- The integral principal congruence subgroup of `GL(ι, ℤ)` of level `N : ℕ`, defined as the
kernel of entrywise reduction `GL(ι, ℤ) →* GL(ι, ZMod N)`. -/
def principalCongruenceSubgroupZMod (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    Subgroup (GeneralLinearGroup ι ℤ) :=
  (map (Int.castRingHom (ZMod N))).ker

section CommRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- `principalCongruenceSubgroup ι I` is the kernel of `GL(ι, R) →* GL(ι, R ⧸ I)`. -/
theorem principalCongruenceSubgroup_def (I : Ideal R) :
    principalCongruenceSubgroup ι I = (map (Ideal.Quotient.mk I)).ker := by rfl

/-- An element `g : GL(ι, R)` lies in `principalCongruenceSubgroup ι I` iff `g - 1` has all entries
in `I`. -/
@[simp, grind =]
theorem mem_principalCongruenceSubgroup_iff {I : Ideal R} {g : GeneralLinearGroup ι R} :
    g ∈ principalCongruenceSubgroup ι I ↔
      ∀ i j, (g : Matrix ι ι R) i j - (1 : Matrix ι ι R) i j ∈ I := by
  rw [principalCongruenceSubgroup_def, MonoidHom.mem_ker, GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  have h1 : (1 : Matrix ι ι (R ⧸ I)) i j = Ideal.Quotient.mk I ((1 : Matrix ι ι R) i j) := by
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  change Ideal.Quotient.mk I ((g : Matrix ι ι R) i j) = (1 : Matrix ι ι (R ⧸ I)) i j ↔ _
  rw [h1, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]

/-- Every principal congruence subgroup of `GL(ι, R)` is normal. -/
instance instNormalPrincipalCongruenceSubgroup (I : Ideal R) :
    (principalCongruenceSubgroup ι I).Normal :=
  (map (Ideal.Quotient.mk I)).normal_ker

/-- `principalCongruenceSubgroup ι` is monotone in the defining ideal `I`. -/
theorem principalCongruenceSubgroup_mono :
    Monotone (principalCongruenceSubgroup ι (R := R)) :=
  fun _ _ hIJ _ hg ↦ mem_principalCongruenceSubgroup_iff.mpr fun i j ↦
    hIJ (mem_principalCongruenceSubgroup_iff.mp hg i j)

/-- The principal congruence subgroup of `GL(ι, R)` at the unit ideal `⊤` is `⊤`. -/
@[simp] theorem principalCongruenceSubgroup_top :
    principalCongruenceSubgroup ι (⊤ : Ideal R) = ⊤ := by ext g; simp

/-- The principal congruence subgroup of `GL(ι, R)` at the zero ideal `⊥` is `⊥`. -/
@[simp] theorem principalCongruenceSubgroup_bot :
    principalCongruenceSubgroup ι (⊥ : Ideal R) = ⊥ := by
  ext g; simp [GeneralLinearGroup.ext_iff, sub_eq_zero]

/-- `principalCongruenceSubgroup ι` preserves binary infima of ideals in `GL(ι, R)`. -/
@[simp] theorem principalCongruenceSubgroup_inf (I J : Ideal R) :
    principalCongruenceSubgroup ι (I ⊓ J) =
      principalCongruenceSubgroup ι I ⊓ principalCongruenceSubgroup ι J := by
  ext g; simp [forall_and]

/-- `principalCongruenceSubgroup ι` preserves arbitrary infima of ideals in `GL(ι, R)`. -/
@[simp] theorem principalCongruenceSubgroup_iInf {α : Sort*} (I : α → Ideal R) :
    principalCongruenceSubgroup ι (⨅ a, I a) = ⨅ a, principalCongruenceSubgroup ι (I a) := by
  ext g
  simp only [mem_principalCongruenceSubgroup_iff, Ideal.mem_iInf, Subgroup.mem_iInf]
  exact ⟨fun h a i j ↦ h i j a, fun h i j a ↦ h a i j⟩

/-- When the quotient ring `R ⧸ I` is finite, `principalCongruenceSubgroup ι I` has finite index in
`GL(ι, R)`. -/
instance instFiniteIndexPrincipalCongruenceSubgroup (I : Ideal R) [Finite (R ⧸ I)] :
    (principalCongruenceSubgroup ι I).FiniteIndex :=
  Subgroup.finiteIndex_ker _
end CommRing

section Int
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `principalCongruenceSubgroupZMod ι N` is the kernel of `GL(ι, ℤ) →* GL(ι, ZMod N)`. -/
theorem principalCongruenceSubgroupZMod_def (N : ℕ) :
    principalCongruenceSubgroupZMod ι N = (map (Int.castRingHom (ZMod N))).ker := by rfl

/-- An element `g : GL(ι, ℤ)` lies in `principalCongruenceSubgroupZMod ι N` iff `g` reduces
entrywise to `1` modulo `N`. -/
@[simp, grind =]
theorem mem_principalCongruenceSubgroupZMod_iff {N : ℕ} {g : GeneralLinearGroup ι ℤ} :
    g ∈ principalCongruenceSubgroupZMod ι N ↔
      ∀ i j, (((g : Matrix ι ι ℤ) i j : ZMod N)) = (((1 : Matrix ι ι ℤ) i j : ZMod N)) := by
  rw [principalCongruenceSubgroupZMod_def, MonoidHom.mem_ker, GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  change (((g : Matrix ι ι ℤ) i j : ZMod N)) = (1 : Matrix ι ι (ZMod N)) i j ↔ _
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- An element of `GL(ι, ℤ)` belongs to the principal congruence subgroup of level `N` if and only
if `N` divides every entry of `g - 1`. -/
theorem mem_principalCongruenceSubgroupZMod_iff_dvd {N : ℕ} {g : GeneralLinearGroup ι ℤ} :
    g ∈ principalCongruenceSubgroupZMod ι N ↔
      ∀ i j, (N : ℤ) ∣ ((g : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j) := by
  rw [mem_principalCongruenceSubgroupZMod_iff]
  exact forall₂_congr fun i j ↦ by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The level-`N` principal congruence subgroup of `GL(ι, ℤ)` coincides with the ideal-level
principal congruence subgroup attached to `Ideal.span {(N : ℤ)}`. -/
theorem principalCongruenceSubgroupZMod_eq_principalCongruenceSubgroup_span (N : ℕ) :
    principalCongruenceSubgroupZMod ι N = principalCongruenceSubgroup ι (Ideal.span {(N : ℤ)}) := by
  ext g
  simp only [mem_principalCongruenceSubgroupZMod_iff_dvd, mem_principalCongruenceSubgroup_iff,
    Ideal.mem_span_singleton]

/-- Every integral principal congruence subgroup of `GL(ι, ℤ)` is normal. -/
instance instNormalPrincipalCongruenceSubgroupZMod (N : ℕ) :
    (principalCongruenceSubgroupZMod ι N).Normal :=
  (map (Int.castRingHom (ZMod N))).normal_ker

/-- The level-`1` principal congruence subgroup of `GL(ι, ℤ)` is `⊤`. -/
@[simp] theorem principalCongruenceSubgroupZMod_one :
    principalCongruenceSubgroupZMod ι 1 = ⊤ := by
  rw [principalCongruenceSubgroupZMod_eq_principalCongruenceSubgroup_span, Nat.cast_one,
    Ideal.span_singleton_one, principalCongruenceSubgroup_top]

/-- The level-`0` principal congruence subgroup of `GL(ι, ℤ)` is `⊥`. -/
@[simp] theorem principalCongruenceSubgroupZMod_zero :
    principalCongruenceSubgroupZMod ι 0 = ⊥ := by
  rw [principalCongruenceSubgroupZMod_eq_principalCongruenceSubgroup_span, Nat.cast_zero,
    Ideal.span_singleton_zero, principalCongruenceSubgroup_bot]

/-- Divisibility of levels reverses inclusion of integral principal congruence subgroups of
`GL(ι, ℤ)`. -/
theorem principalCongruenceSubgroupZMod_anti_of_dvd {M N : ℕ} (hMN : M ∣ N) :
    principalCongruenceSubgroupZMod ι N ≤ principalCongruenceSubgroupZMod ι M :=
  fun _ hg ↦ mem_principalCongruenceSubgroupZMod_iff_dvd.mpr fun i j ↦
    (Int.natCast_dvd_natCast.mpr hMN).trans (mem_principalCongruenceSubgroupZMod_iff_dvd.mp hg i j)

/-- In `GL(ι, ℤ)`, the principal congruence subgroup of level `Nat.lcm M N` is the intersection of
levels `M` and `N`. -/
@[simp] theorem principalCongruenceSubgroupZMod_lcm (M N : ℕ) :
    principalCongruenceSubgroupZMod ι (Nat.lcm M N) =
      principalCongruenceSubgroupZMod ι M ⊓ principalCongruenceSubgroupZMod ι N := by
  refine le_antisymm (le_inf
    (principalCongruenceSubgroupZMod_anti_of_dvd (Nat.dvd_lcm_left M N))
    (principalCongruenceSubgroupZMod_anti_of_dvd (Nat.dvd_lcm_right M N))) fun g ⟨hM, hN⟩ ↦ ?_
  refine mem_principalCongruenceSubgroupZMod_iff_dvd.mpr fun i j ↦ ?_
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact Nat.lcm_dvd
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
      (mem_principalCongruenceSubgroupZMod_iff_dvd.mp hM i j)))
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
      (mem_principalCongruenceSubgroupZMod_iff_dvd.mp hN i j)))

/-- For every nonzero level `N`, `principalCongruenceSubgroupZMod ι N` has finite index in
`GL(ι, ℤ)`. -/
instance instFiniteIndexPrincipalCongruenceSubgroupZMod (N : ℕ) [NeZero N] :
    (principalCongruenceSubgroupZMod ι N).FiniteIndex :=
  Subgroup.finiteIndex_ker _

/-- A subgroup `Γ` of `GL(ι, ℤ)` is a congruence subgroup if it contains the principal congruence
subgroup of some nonzero level `N`. -/
def IsCongruenceSubgroup (Γ : Subgroup (GeneralLinearGroup ι ℤ)) : Prop :=
  ∃ N ≠ 0, principalCongruenceSubgroupZMod ι N ≤ Γ

/-- A subgroup `Γ ≤ GL(ι, ℤ)` is a congruence subgroup iff it contains
`principalCongruenceSubgroupZMod ι N` for some `N ≠ 0`. -/
@[simp, grind =] theorem isCongruenceSubgroup_iff {Γ : Subgroup (GeneralLinearGroup ι ℤ)} :
    IsCongruenceSubgroup Γ ↔ ∃ N ≠ 0, principalCongruenceSubgroupZMod ι N ≤ Γ := by rfl

/-- Every principal congruence subgroup of nonzero level in `GL(ι, ℤ)` is a congruence subgroup. -/
theorem isCongruenceSubgroup_principalCongruenceSubgroupZMod (N : ℕ) [NeZero N] :
    IsCongruenceSubgroup (principalCongruenceSubgroupZMod ι N) :=
  ⟨N, NeZero.ne N, le_rfl⟩

/-- The full group `⊤ : Subgroup (GL(ι, ℤ))` is a congruence subgroup. -/
theorem isCongruenceSubgroup_top :
    IsCongruenceSubgroup (⊤ : Subgroup (GeneralLinearGroup ι ℤ)) :=
  ⟨1, one_ne_zero, le_top⟩

/-- Any subgroup of `GL(ι, ℤ)` containing a congruence subgroup is itself a congruence subgroup. -/
theorem IsCongruenceSubgroup.mono {Γ Δ : Subgroup (GeneralLinearGroup ι ℤ)}
    (hΓ : IsCongruenceSubgroup Γ) (hΓΔ : Γ ≤ Δ) : IsCongruenceSubgroup Δ :=
  let ⟨N, hN, hle⟩ := hΓ
  ⟨N, hN, hle.trans hΓΔ⟩

/-- The intersection of two congruence subgroups of `GL(ι, ℤ)` is a congruence subgroup. -/
theorem IsCongruenceSubgroup.inf {Γ Δ : Subgroup (GeneralLinearGroup ι ℤ)}
    (hΓ : IsCongruenceSubgroup Γ) (hΔ : IsCongruenceSubgroup Δ) :
    IsCongruenceSubgroup (Γ ⊓ Δ) := by
  obtain ⟨M, hM, hleM⟩ := hΓ
  obtain ⟨N, hN, hleN⟩ := hΔ
  exact ⟨Nat.lcm M N, Nat.lcm_ne_zero hM hN,
    (principalCongruenceSubgroupZMod_lcm M N).le.trans (inf_le_inf hleM hleN)⟩

/-- Being a congruence subgroup of `GL(ι, ℤ)` is invariant under conjugation. -/
theorem isCongruenceSubgroup_conj_smul_iff (g : GeneralLinearGroup ι ℤ)
    (Γ : Subgroup (GeneralLinearGroup ι ℤ)) :
    IsCongruenceSubgroup (MulAut.conj g • Γ) ↔ IsCongruenceSubgroup Γ := by
  refine ⟨fun ⟨N, hN, hle⟩ ↦ ⟨N, hN, ?_⟩, fun ⟨N, hN, hle⟩ ↦ ⟨N, hN, ?_⟩⟩ <;>
    have hnorm : MulAut.conj g • principalCongruenceSubgroupZMod ι N =
        principalCongruenceSubgroupZMod ι N := Subgroup.Normal.conj_smul_eq_self g _
  · rwa [← hnorm, Subgroup.pointwise_smul_le_pointwise_smul_iff] at hle
  · rwa [← hnorm, Subgroup.pointwise_smul_le_pointwise_smul_iff]

/-- Every congruence subgroup of `GL(ι, ℤ)` has finite index. -/
theorem IsCongruenceSubgroup.finiteIndex {Γ : Subgroup (GeneralLinearGroup ι ℤ)}
    (hΓ : IsCongruenceSubgroup Γ) : Γ.FiniteIndex := by
  obtain ⟨N, hN, hle⟩ := hΓ
  have : NeZero N := ⟨hN⟩
  exact Subgroup.finiteIndex_of_le hle

/-- The intersection of the principal congruence subgroups of `GL(ι, ℤ)` over all nonzero levels is
trivial. -/
theorem iInf_principalCongruenceSubgroupZMod_ne_zero :
    (⨅ N : {N : ℕ // N ≠ 0}, principalCongruenceSubgroupZMod ι N.val) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  ext i j
  by_contra hij
  have hsub : (g : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j ≠ 0 := sub_ne_zero.mpr hij
  let M := ((g : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j).natAbs + 1
  have hdvd := mem_principalCongruenceSubgroupZMod_iff_dvd.mp
    (Subgroup.mem_iInf.mp hg ⟨M, Nat.succ_ne_zero _⟩) i j
  exact (Nat.lt_succ_self _).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hsub) (Int.ofNat_dvd_left.mp hdvd))

/-- `GL(ι, ℤ)` is residually finite for every finite index type `ι`. -/
instance instResiduallyFiniteInt : Group.ResiduallyFinite (GeneralLinearGroup ι ℤ) := by
  refine Group.residuallyFinite_iff_forall_finiteIndex.mpr fun g hg ↦ ?_
  rw [← Subgroup.mem_bot, ← iInf_principalCongruenceSubgroupZMod_ne_zero, Subgroup.mem_iInf]
  intro ⟨N, hN⟩
  have : NeZero N := ⟨hN⟩
  exact hg (principalCongruenceSubgroupZMod ι N)

/-- **Malcev's Hopfian theorem for finitely generated subgroups of `GL(ι, ℤ)`**: every surjective
endomorphism of a finitely generated subgroup `Γ` of `GL(ι, ℤ)` is injective. -/
theorem injective_of_surjective_subgroup {Γ : Subgroup (GeneralLinearGroup ι ℤ)} [Group.FG Γ]
    {f : Γ →* Γ} (hf : Function.Surjective f) : Function.Injective f :=
  Group.ResiduallyFinite.injective_of_surjective hf
/-! ### Minkowski's torsion theorem and consequences for `GL(ι, ℤ)` -/

/-- **Minkowski's torsion theorem for `GL(ι, ℤ)`** (1887): for every level `N ≥ 3`, the principal
congruence subgroup `principalCongruenceSubgroupZMod ι N` is torsion-free. -/
theorem isMulTorsionFree_principalCongruenceSubgroupZMod {N : ℕ} (hN : 3 ≤ N) :
    IsMulTorsionFree (principalCongruenceSubgroupZMod ι N) := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun g hg1 hfin ↦ ?_
  have hg_val_ne : (g : GeneralLinearGroup ι ℤ) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
  have hfin_val : IsOfFinOrder (g : GeneralLinearGroup ι ℤ) :=
    (principalCongruenceSubgroupZMod ι N).subtype.isOfFinOrder hfin
  let d := orderOf (g : GeneralLinearGroup ι ℤ)
  have hd_pos : 0 < d := hfin_val.orderOf_pos
  have hd_ne_one : d ≠ 1 := fun h1 ↦ hg_val_ne (orderOf_eq_one_iff.mp h1)
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd_ne_one
  have hp_dvd : p ∣ d := Nat.minFac_dvd d
  let h : GeneralLinearGroup ι ℤ := (g : GeneralLinearGroup ι ℤ) ^ (d / p)
  have hh1 : h ≠ 1 := fun hh ↦
    (Nat.div_lt_self hd_pos hp.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hd_pos hp_dvd) hp.pos)
        (orderOf_dvd_of_pow_eq_one hh))
  have hhp : h ^ p = 1 := by
    dsimp [h]
    rw [← pow_mul, Nat.div_mul_cancel hp_dvd, pow_orderOf_eq_one]
  have hh_N : ∀ i j, (N : ℤ) ∣ ((h : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j) :=
    mem_principalCongruenceSubgroupZMod_iff_dvd.mp
      ((principalCongruenceSubgroupZMod ι N).pow_mem g.property (d / p))
  rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt (by omega : 2 < N) with
    h4 | ⟨q, hq, hqN, hq_odd⟩
  · exact pow_prime_ne_one_of_prime_pow_dvd hp Nat.prime_two (by decide) (fun _ ↦ le_rfl) hh1
      (fun i j ↦ (show ((2 : ℤ) ^ 2) ∣ (N : ℤ) by exact_mod_cast h4).trans (hh_N i j)) hhp
  · have hq_ne_two : q ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hq_odd) (h2 ▸ even_two)
    exact pow_prime_ne_one_of_prime_pow_dvd hp hq le_rfl (fun h2 ↦ absurd h2 hq_ne_two) hh1
      (fun i j ↦ by rw [pow_one]; exact (Int.natCast_dvd_natCast.mpr hqN).trans (hh_N i j)) hhp

/-- Any torsion element of `GL(ι, ℤ)` lying in `principalCongruenceSubgroupZMod ι N` for `N ≥ 3`
is equal to `1`. -/
theorem eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder {N : ℕ} (hN : 3 ≤ N)
    {g : GeneralLinearGroup ι ℤ} (hg : g ∈ principalCongruenceSubgroupZMod ι N)
    (hfin : IsOfFinOrder g) : g = 1 := by
  have := isMulTorsionFree_principalCongruenceSubgroupZMod (ι := ι) hN
  by_contra hg1
  have hne : (⟨g, hg⟩ : principalCongruenceSubgroupZMod ι N) ≠ 1 :=
    fun h ↦ hg1 (congrArg Subtype.val h)
  have hfin_sub : IsOfFinOrder (⟨g, hg⟩ : principalCongruenceSubgroupZMod ι N) := by
    rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
    obtain ⟨m, hm0, hm⟩ := hfin
    exact ⟨m, hm0, Subtype.ext (by simpa using hm)⟩
  exact not_isOfFinOrder_of_isMulTorsionFree hne hfin_sub

/-- Squaring maps the level-`2` principal congruence subgroup of `GL(ι, ℤ)` into the level-`4`
principal congruence subgroup. -/
theorem sq_mem_principalCongruenceSubgroupZMod_four {g : GeneralLinearGroup ι ℤ}
    (hg : g ∈ principalCongruenceSubgroupZMod ι 2) :
    g ^ 2 ∈ principalCongruenceSubgroupZMod ι 4 := by
  let B : Matrix ι ι ℤ := fun i j ↦ ((g : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j) / 2
  have hB : (g : Matrix ι ι ℤ) = 1 + (2 : ℤ) • B := by
    ext i j
    have hmul : (2 : ℤ) * B i j = (g : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j :=
      Int.mul_ediv_cancel' (mem_principalCongruenceSubgroupZMod_iff_dvd.mp hg i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hmul, add_sub_cancel]
  have hsq : ((g ^ 2 : GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) - 1 = (4 : ℤ) • (B + B ^ 2) := by
    rw [Units.val_pow_eq_pow_val, hB]
    ext i j
    simp only [sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  refine mem_principalCongruenceSubgroupZMod_iff_dvd.mpr fun i j ↦ ⟨(B + B ^ 2) i j, ?_⟩
  simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat] using
    congrArg (fun X : Matrix ι ι ℤ ↦ X i j) hsq

/-- **Minkowski's level-`2` exponent theorem for `GL(ι, ℤ)`**: every torsion element in the
principal congruence subgroup of level `2` has exponent dividing `2`, i.e. satisfies `g ^ 2 = 1`. -/
theorem sq_eq_one_of_mem_principalCongruenceSubgroupZMod_two {g : GeneralLinearGroup ι ℤ}
    (hg : g ∈ principalCongruenceSubgroupZMod ι 2) (hfin : IsOfFinOrder g) :
    g ^ 2 = 1 :=
  eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder (by decide : 3 ≤ 4)
    (sq_mem_principalCongruenceSubgroupZMod_four hg) hfin.pow

/-- **Sharpness of `3 ≤ N` in Minkowski's theorem for `GL(ι, ℤ)`** (witness): when `ι` is
nonempty, `-1` belongs to `principalCongruenceSubgroupZMod ι 2` and has order `2` in `GL(ι, ℤ)`. -/
theorem neg_one_mem_and_orderOf_eq_two_principalCongruenceSubgroupZMod_two [Nonempty ι] :
    (-1 : GeneralLinearGroup ι ℤ) ∈ principalCongruenceSubgroupZMod ι 2 ∧
      orderOf (-1 : GeneralLinearGroup ι ℤ) = 2 := by
  refine ⟨mem_principalCongruenceSubgroupZMod_iff_dvd.mpr fun i j ↦ ?_,
    orderOf_eq_prime (by ext : 1; simp) fun h1 ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; exact ⟨-1, by simp⟩
    · simp [hij]
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    simpa using congrArg (fun g : GeneralLinearGroup ι ℤ ↦ (g : Matrix ι ι ℤ) i₀ i₀) h1

/-- **Sharpness of `3 ≤ N` in Minkowski's theorem for `GL(ι, ℤ)`**: when `ι` is nonempty, the
principal congruence subgroup of level `2` is not torsion-free, as witnessed by `-1`. -/
theorem not_isMulTorsionFree_principalCongruenceSubgroupZMod_two [Nonempty ι] :
    ¬ IsMulTorsionFree (principalCongruenceSubgroupZMod ι 2) := fun htf ↦ by
  obtain ⟨hm, ho⟩ := neg_one_mem_and_orderOf_eq_two_principalCongruenceSubgroupZMod_two (ι := ι)
  simpa [ho] using htf.orderOf_le_one ⟨-1, hm⟩

/-- For `N ≥ 3`, reduction modulo `N` is injective on any subset `S` of `GL(ι, ℤ)` whose pairwise
quotients `g⁻¹ * h` have finite order. -/
theorem injOn_map_intCast_zmod_of_isOfFinOrder_inv_mul {N : ℕ} (hN : 3 ≤ N)
    {S : Set (GeneralLinearGroup ι ℤ)}
    (hS : ∀ g ∈ S, ∀ h ∈ S, IsOfFinOrder (g⁻¹ * h)) :
    Set.InjOn (map (Int.castRingHom (ZMod N))) S := by
  intro g hg h hh heq
  have hker : g⁻¹ * h ∈ principalCongruenceSubgroupZMod ι N := by
    rw [principalCongruenceSubgroupZMod_def, MonoidHom.mem_ker, map_mul, map_inv, heq,
      inv_mul_cancel]
  exact inv_mul_eq_one.mp
    (eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder hN hker (hS g hg h hh))

/-- **Minkowski's finite-subgroup injection theorem for `GL(ι, ℤ)`** (`InjOn` form): for `N ≥ 3`,
reduction modulo `N` is injective on every finite subgroup `F` of `GL(ι, ℤ)`. -/
theorem injOn_map_intCast_zmod_of_finite {N : ℕ} (hN : 3 ≤ N)
    (F : Subgroup (GeneralLinearGroup ι ℤ)) [Finite F] :
    Set.InjOn (map (Int.castRingHom (ZMod N))) (F : Set (GeneralLinearGroup ι ℤ)) :=
  injOn_map_intCast_zmod_of_isOfFinOrder_inv_mul hN fun a ha b hb ↦
    Submonoid.isOfFinOrder_coe.mpr
      (isOfFinOrder_of_finite (⟨a⁻¹ * b, F.mul_mem (F.inv_mem ha) hb⟩ : F))

/-- **Minkowski's finite-subgroup injection theorem for `GL(ι, ℤ)`** (`domRestrict` form): for
`N ≥ 3`, the restriction of `GL(ι, ℤ) →* GL(ι, ZMod N)` to any finite subgroup `F` is injective. -/
theorem injective_domRestrict_map_intCast_zmod_of_finite {N : ℕ} (hN : 3 ≤ N)
    (F : Subgroup (GeneralLinearGroup ι ℤ)) [Finite F] :
    Function.Injective ((map (Int.castRingHom (ZMod N))).domRestrict F) :=
  fun x y hxy ↦ Subtype.ext (injOn_map_intCast_zmod_of_finite hN F x.property y.property hxy)

/-- For `N ≥ 3`, the cardinality of any finite subgroup `F` of `GL(ι, ℤ)` divides the cardinality
of the finite group `GL(ι, ZMod N)`. -/
theorem card_subgroup_dvd_card_zmod {N : ℕ} (hN : 3 ≤ N)
    (F : Subgroup (GeneralLinearGroup ι ℤ)) [Finite F] :
    Nat.card F ∣ Nat.card (GeneralLinearGroup ι (ZMod N)) :=
  Subgroup.card_dvd_of_injective _ (injective_domRestrict_map_intCast_zmod_of_finite hN F)

/-- For `N ≥ 3`, the order of every torsion element `g` of `GL(ι, ℤ)` divides the cardinality of
`GL(ι, ZMod N)`. -/
theorem orderOf_dvd_card_zmod {N : ℕ} (hN : 3 ≤ N) {g : GeneralLinearGroup ι ℤ}
    (hfin : IsOfFinOrder g) :
    orderOf g ∣ Nat.card (GeneralLinearGroup ι (ZMod N)) := by
  have : Finite (Subgroup.zpowers g) := hfin.finite_zpowers
  rw [← Nat.card_zpowers]
  exact card_subgroup_dvd_card_zmod hN (Subgroup.zpowers g)

/-- For every `N ≥ 3` and every subgroup `Γ` of `GL(ι, ℤ)`, the intersection
`Γ ⊓ principalCongruenceSubgroupZMod ι N` is normal and of finite index in `Γ`, and torsion-free. -/
theorem normal_finiteIndex_isMulTorsionFree_inf_principalCongruenceSubgroupZMod {N : ℕ}
    (hN : 3 ≤ N) (Γ : Subgroup (GeneralLinearGroup ι ℤ)) :
    ((Γ ⊓ principalCongruenceSubgroupZMod ι N).subgroupOf Γ).Normal ∧
      ((Γ ⊓ principalCongruenceSubgroupZMod ι N).subgroupOf Γ).FiniteIndex ∧
      IsMulTorsionFree ↥(Γ ⊓ principalCongruenceSubgroupZMod ι N) := by
  have : NeZero N := ⟨by omega⟩
  have : IsMulTorsionFree (principalCongruenceSubgroupZMod ι N) :=
    isMulTorsionFree_principalCongruenceSubgroupZMod hN
  have hle : Γ ⊓ principalCongruenceSubgroupZMod ι N ≤ principalCongruenceSubgroupZMod ι N :=
    inf_le_right
  exact ⟨by rw [Subgroup.inf_subgroupOf_left]; infer_instance,
    by rw [Subgroup.inf_subgroupOf_left]; infer_instance,
    (Subgroup.inclusion_injective hle).isMulTorsionFree (Subgroup.inclusion hle)⟩

/-- **Selberg-type virtual torsion-freeness for subgroups of `GL(ι, ℤ)`**: every subgroup `Γ` of
`GL(ι, ℤ)` contains a torsion-free subgroup `Δ ≤ Γ` that is normal and of finite index in `Γ`. -/
theorem exists_normal_finiteIndex_isMulTorsionFree_subgroup
    (Γ : Subgroup (GeneralLinearGroup ι ℤ)) :
    ∃ Δ : Subgroup (GeneralLinearGroup ι ℤ),
      Δ ≤ Γ ∧ (Δ.subgroupOf Γ).Normal ∧ (Δ.subgroupOf Γ).FiniteIndex ∧ IsMulTorsionFree Δ :=
  ⟨Γ ⊓ principalCongruenceSubgroupZMod ι 3, inf_le_left,
    normal_finiteIndex_isMulTorsionFree_inf_principalCongruenceSubgroupZMod (le_refl 3) Γ⟩
end Int

/-- The trivial subgroup of `GL(Fin 2, ℤ)` is not a congruence subgroup. -/
theorem not_isCongruenceSubgroup_bot_fin_two :
    ¬ IsCongruenceSubgroup (⊥ : Subgroup (GeneralLinearGroup (Fin 2) ℤ)) := by
  rintro ⟨N, hN0, hle⟩
  let u : SpecialLinearGroup (Fin 2) ℤ :=
    ⟨Matrix.of ![![1, (N : ℤ)], ![0, 1]], by simp [Matrix.det_fin_two]⟩
  have hu : SpecialLinearGroup.toGL u ∈ principalCongruenceSubgroupZMod (Fin 2) N := by
    rw [mem_principalCongruenceSubgroupZMod_iff_dvd]
    intro i j
    rw [SpecialLinearGroup.coe_GL_coe_matrix]
    fin_cases i <;> fin_cases j <;> simp [u]
  have hu1 : u = 1 :=
    SpecialLinearGroup.toGL_injective (by simpa using Subgroup.mem_bot.mp (hle hu))
  have h01 := congrArg (fun g : SpecialLinearGroup (Fin 2) ℤ ↦
    (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hu1
  exact hN0 (by simpa [u] using h01)
end GeneralLinearGroup
/-! ### Principal congruence subgroups and congruence subgroups of `SL(ι, R)` -/

namespace SpecialLinearGroup

/-- The principal congruence subgroup of `SL(ι, R)` of level `I : Ideal R`, defined as the kernel
of entrywise reduction `SL(ι, R) →* SL(ι, R ⧸ I)`. -/
def principalCongruenceSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (I : Ideal R) : Subgroup (SpecialLinearGroup ι R) :=
  (map (Ideal.Quotient.mk I)).ker

/-- The integral principal congruence subgroup of `SL(ι, ℤ)` of level `N : ℕ`, defined as the
kernel of entrywise reduction `SL(ι, ℤ) →* SL(ι, ZMod N)`. -/
def principalCongruenceSubgroupZMod (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    Subgroup (SpecialLinearGroup ι ℤ) :=
  (map (Int.castRingHom (ZMod N))).ker

section CommRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- `principalCongruenceSubgroup ι I` is the kernel of `SL(ι, R) →* SL(ι, R ⧸ I)`. -/
theorem principalCongruenceSubgroup_def (I : Ideal R) :
    principalCongruenceSubgroup ι I = (map (Ideal.Quotient.mk I)).ker := by rfl

/-- The principal congruence subgroup of `SL(ι, R)` is the preimage under `toGL` of the principal
congruence subgroup of `GL(ι, R)`. -/
theorem principalCongruenceSubgroup_eq_comap_toGL (I : Ideal R) :
    principalCongruenceSubgroup ι I =
      (GeneralLinearGroup.principalCongruenceSubgroup ι I).comap toGL := by
  ext g
  simp only [principalCongruenceSubgroup_def, Subgroup.mem_comap,
    GeneralLinearGroup.principalCongruenceSubgroup_def, MonoidHom.mem_ker, ← toGL_map,
    ← map_one toGL, toGL_injective.eq_iff]

/-- An element `g : SL(ι, R)` lies in `principalCongruenceSubgroup ι I` iff `g - 1` has all entries
in `I`. -/
@[simp, grind =]
theorem mem_principalCongruenceSubgroup_iff {I : Ideal R} {g : SpecialLinearGroup ι R} :
    g ∈ principalCongruenceSubgroup ι I ↔
      ∀ i j, (g : Matrix ι ι R) i j - (1 : Matrix ι ι R) i j ∈ I := by
  rw [principalCongruenceSubgroup_eq_comap_toGL, Subgroup.mem_comap,
    GeneralLinearGroup.mem_principalCongruenceSubgroup_iff]
  rfl

/-- Every principal congruence subgroup of `SL(ι, R)` is normal. -/
instance instNormalPrincipalCongruenceSubgroup (I : Ideal R) :
    (principalCongruenceSubgroup ι I).Normal :=
  (map (Ideal.Quotient.mk I)).normal_ker

/-- `SpecialLinearGroup.principalCongruenceSubgroup ι` is monotone in the defining ideal `I`. -/
theorem principalCongruenceSubgroup_mono :
    Monotone (principalCongruenceSubgroup ι (R := R)) :=
  fun _ _ hIJ ↦ by
    simpa only [principalCongruenceSubgroup_eq_comap_toGL] using
      Subgroup.comap_mono (GeneralLinearGroup.principalCongruenceSubgroup_mono hIJ)

/-- The principal congruence subgroup of `SL(ι, R)` at the unit ideal `⊤` is `⊤`. -/
@[simp] theorem principalCongruenceSubgroup_top :
    principalCongruenceSubgroup ι (⊤ : Ideal R) = ⊤ := by
  rw [principalCongruenceSubgroup_eq_comap_toGL,
    GeneralLinearGroup.principalCongruenceSubgroup_top, Subgroup.comap_top]

/-- The principal congruence subgroup of `SL(ι, R)` at the zero ideal `⊥` is `⊥`. -/
@[simp] theorem principalCongruenceSubgroup_bot :
    principalCongruenceSubgroup ι (⊥ : Ideal R) = ⊥ := by
  rw [principalCongruenceSubgroup_eq_comap_toGL,
    GeneralLinearGroup.principalCongruenceSubgroup_bot]
  ext g
  simp only [Subgroup.mem_comap, Subgroup.mem_bot, ← map_one toGL, toGL_injective.eq_iff]

/-- `principalCongruenceSubgroup ι` preserves binary infima of ideals in `SL(ι, R)`. -/
@[simp] theorem principalCongruenceSubgroup_inf (I J : Ideal R) :
    principalCongruenceSubgroup ι (I ⊓ J) =
      principalCongruenceSubgroup ι I ⊓ principalCongruenceSubgroup ι J := by
  simp only [principalCongruenceSubgroup_eq_comap_toGL,
    GeneralLinearGroup.principalCongruenceSubgroup_inf, Subgroup.comap_inf]

/-- `principalCongruenceSubgroup ι` preserves arbitrary infima of ideals in `SL(ι, R)`. -/
@[simp] theorem principalCongruenceSubgroup_iInf {α : Sort*} (I : α → Ideal R) :
    principalCongruenceSubgroup ι (⨅ a, I a) = ⨅ a, principalCongruenceSubgroup ι (I a) := by
  simp only [principalCongruenceSubgroup_eq_comap_toGL,
    GeneralLinearGroup.principalCongruenceSubgroup_iInf, Subgroup.comap_iInf]

/-- When the quotient ring `R ⧸ I` is finite, `principalCongruenceSubgroup ι I` has finite index in
`SL(ι, R)`. -/
instance instFiniteIndexPrincipalCongruenceSubgroup (I : Ideal R) [Finite (R ⧸ I)] :
    (principalCongruenceSubgroup ι I).FiniteIndex :=
  Subgroup.finiteIndex_ker _
end CommRing

section Int
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `principalCongruenceSubgroupZMod ι N` is the kernel of `SL(ι, ℤ) →* SL(ι, ZMod N)`. -/
theorem principalCongruenceSubgroupZMod_def (N : ℕ) :
    principalCongruenceSubgroupZMod ι N = (map (Int.castRingHom (ZMod N))).ker := by rfl

/-- The level-`N` principal congruence subgroup of `SL(ι, ℤ)` is the preimage under `toGL` of the
level-`N` principal congruence subgroup of `GL(ι, ℤ)`. -/
theorem principalCongruenceSubgroupZMod_eq_comap_toGL (N : ℕ) :
    principalCongruenceSubgroupZMod ι N =
      (GeneralLinearGroup.principalCongruenceSubgroupZMod ι N).comap toGL := by
  ext g
  simp only [principalCongruenceSubgroupZMod_def, Subgroup.mem_comap,
    GeneralLinearGroup.principalCongruenceSubgroupZMod_def, MonoidHom.mem_ker, ← toGL_map,
    ← map_one toGL, toGL_injective.eq_iff]

/-- An element `g : SL(ι, ℤ)` lies in `principalCongruenceSubgroupZMod ι N` iff `g` reduces
entrywise to `1` modulo `N`. -/
@[simp, grind =]
theorem mem_principalCongruenceSubgroupZMod_iff {N : ℕ} {g : SpecialLinearGroup ι ℤ} :
    g ∈ principalCongruenceSubgroupZMod ι N ↔
      ∀ i j, (((g : Matrix ι ι ℤ) i j : ZMod N)) = (((1 : Matrix ι ι ℤ) i j : ZMod N)) := by
  rw [principalCongruenceSubgroupZMod_eq_comap_toGL, Subgroup.mem_comap,
    GeneralLinearGroup.mem_principalCongruenceSubgroupZMod_iff]
  rfl

/-- An element of `SL(ι, ℤ)` belongs to the principal congruence subgroup of level `N` if and only
if `N` divides every entry of `g - 1`. -/
theorem mem_principalCongruenceSubgroupZMod_iff_dvd {N : ℕ} {g : SpecialLinearGroup ι ℤ} :
    g ∈ principalCongruenceSubgroupZMod ι N ↔
      ∀ i j, (N : ℤ) ∣ ((g : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j) := by
  rw [principalCongruenceSubgroupZMod_eq_comap_toGL, Subgroup.mem_comap,
    GeneralLinearGroup.mem_principalCongruenceSubgroupZMod_iff_dvd]
  rfl

/-- The level-`N` principal congruence subgroup of `SL(ι, ℤ)` coincides with the ideal-level
principal congruence subgroup attached to `Ideal.span {(N : ℤ)}`. -/
theorem principalCongruenceSubgroupZMod_eq_principalCongruenceSubgroup_span (N : ℕ) :
    principalCongruenceSubgroupZMod ι N = principalCongruenceSubgroup ι (Ideal.span {(N : ℤ)}) := by
  rw [principalCongruenceSubgroupZMod_eq_comap_toGL, principalCongruenceSubgroup_eq_comap_toGL,
    GeneralLinearGroup.principalCongruenceSubgroupZMod_eq_principalCongruenceSubgroup_span]

/-- Every integral principal congruence subgroup of `SL(ι, ℤ)` is normal. -/
instance instNormalPrincipalCongruenceSubgroupZMod (N : ℕ) :
    (principalCongruenceSubgroupZMod ι N).Normal :=
  (map (Int.castRingHom (ZMod N))).normal_ker

/-- The level-`1` principal congruence subgroup of `SL(ι, ℤ)` is `⊤`. -/
@[simp] theorem principalCongruenceSubgroupZMod_one :
    principalCongruenceSubgroupZMod ι 1 = ⊤ := by
  rw [principalCongruenceSubgroupZMod_eq_comap_toGL,
    GeneralLinearGroup.principalCongruenceSubgroupZMod_one, Subgroup.comap_top]

/-- The level-`0` principal congruence subgroup of `SL(ι, ℤ)` is `⊥`. -/
@[simp] theorem principalCongruenceSubgroupZMod_zero :
    principalCongruenceSubgroupZMod ι 0 = ⊥ := by
  rw [principalCongruenceSubgroupZMod_eq_comap_toGL,
    GeneralLinearGroup.principalCongruenceSubgroupZMod_zero]
  ext g
  simp only [Subgroup.mem_comap, Subgroup.mem_bot, ← map_one toGL, toGL_injective.eq_iff]

/-- Divisibility of levels reverses inclusion of integral principal congruence subgroups of
`SL(ι, ℤ)`. -/
theorem principalCongruenceSubgroupZMod_anti_of_dvd {M N : ℕ} (hMN : M ∣ N) :
    principalCongruenceSubgroupZMod ι N ≤ principalCongruenceSubgroupZMod ι M := by
  simpa only [principalCongruenceSubgroupZMod_eq_comap_toGL] using
    Subgroup.comap_mono (GeneralLinearGroup.principalCongruenceSubgroupZMod_anti_of_dvd hMN)

/-- In `SL(ι, ℤ)`, the principal congruence subgroup of level `Nat.lcm M N` is the intersection of
levels `M` and `N`. -/
@[simp] theorem principalCongruenceSubgroupZMod_lcm (M N : ℕ) :
    principalCongruenceSubgroupZMod ι (Nat.lcm M N) =
      principalCongruenceSubgroupZMod ι M ⊓ principalCongruenceSubgroupZMod ι N := by
  simp only [principalCongruenceSubgroupZMod_eq_comap_toGL,
    GeneralLinearGroup.principalCongruenceSubgroupZMod_lcm, Subgroup.comap_inf]

/-- For every nonzero level `N`, `principalCongruenceSubgroupZMod ι N` has finite index in
`SL(ι, ℤ)`. -/
instance instFiniteIndexPrincipalCongruenceSubgroupZMod (N : ℕ) [NeZero N] :
    (principalCongruenceSubgroupZMod ι N).FiniteIndex :=
  Subgroup.finiteIndex_ker _

/-- A subgroup `Γ` of `SL(ι, ℤ)` is a congruence subgroup if it contains the principal congruence
subgroup of some nonzero level `N`. -/
def IsCongruenceSubgroup (Γ : Subgroup (SpecialLinearGroup ι ℤ)) : Prop :=
  ∃ N ≠ 0, principalCongruenceSubgroupZMod ι N ≤ Γ

/-- A subgroup `Γ ≤ SL(ι, ℤ)` is a congruence subgroup iff it contains
`principalCongruenceSubgroupZMod ι N` for some `N ≠ 0`. -/
@[simp, grind =] theorem isCongruenceSubgroup_iff {Γ : Subgroup (SpecialLinearGroup ι ℤ)} :
    IsCongruenceSubgroup Γ ↔ ∃ N ≠ 0, principalCongruenceSubgroupZMod ι N ≤ Γ := by rfl

/-- Every principal congruence subgroup of nonzero level in `SL(ι, ℤ)` is a congruence subgroup. -/
theorem isCongruenceSubgroup_principalCongruenceSubgroupZMod (N : ℕ) [NeZero N] :
    IsCongruenceSubgroup (principalCongruenceSubgroupZMod ι N) :=
  ⟨N, NeZero.ne N, le_rfl⟩

/-- The full group `⊤ : Subgroup (SL(ι, ℤ))` is a congruence subgroup. -/
theorem isCongruenceSubgroup_top :
    IsCongruenceSubgroup (⊤ : Subgroup (SpecialLinearGroup ι ℤ)) :=
  ⟨1, one_ne_zero, le_top⟩

/-- Any subgroup of `SL(ι, ℤ)` containing a congruence subgroup is itself a congruence subgroup. -/
theorem IsCongruenceSubgroup.mono {Γ Δ : Subgroup (SpecialLinearGroup ι ℤ)}
    (hΓ : IsCongruenceSubgroup Γ) (hΓΔ : Γ ≤ Δ) : IsCongruenceSubgroup Δ :=
  let ⟨N, hN, hle⟩ := hΓ
  ⟨N, hN, hle.trans hΓΔ⟩

/-- The intersection of two congruence subgroups of `SL(ι, ℤ)` is a congruence subgroup. -/
theorem IsCongruenceSubgroup.inf {Γ Δ : Subgroup (SpecialLinearGroup ι ℤ)}
    (hΓ : IsCongruenceSubgroup Γ) (hΔ : IsCongruenceSubgroup Δ) :
    IsCongruenceSubgroup (Γ ⊓ Δ) := by
  obtain ⟨M, hM, hleM⟩ := hΓ
  obtain ⟨N, hN, hleN⟩ := hΔ
  exact ⟨Nat.lcm M N, Nat.lcm_ne_zero hM hN,
    (principalCongruenceSubgroupZMod_lcm M N).le.trans (inf_le_inf hleM hleN)⟩

/-- The preimage under `toGL` of a congruence subgroup of `GL(ι, ℤ)` is a congruence subgroup of
`SL(ι, ℤ)`. -/
theorem IsCongruenceSubgroup.comap_toGL {Γ : Subgroup (GeneralLinearGroup ι ℤ)}
    (hΓ : GeneralLinearGroup.IsCongruenceSubgroup Γ) :
    IsCongruenceSubgroup (Γ.comap toGL) := by
  obtain ⟨N, hN, hle⟩ := hΓ
  exact ⟨N, hN,
    (principalCongruenceSubgroupZMod_eq_comap_toGL N).le.trans (Subgroup.comap_mono hle)⟩

/-- Being a congruence subgroup of `SL(ι, ℤ)` is invariant under conjugation. -/
theorem isCongruenceSubgroup_conj_smul_iff (g : SpecialLinearGroup ι ℤ)
    (Γ : Subgroup (SpecialLinearGroup ι ℤ)) :
    IsCongruenceSubgroup (MulAut.conj g • Γ) ↔ IsCongruenceSubgroup Γ := by
  refine ⟨fun ⟨N, hN, hle⟩ ↦ ⟨N, hN, ?_⟩, fun ⟨N, hN, hle⟩ ↦ ⟨N, hN, ?_⟩⟩ <;>
    have hnorm : MulAut.conj g • principalCongruenceSubgroupZMod ι N =
        principalCongruenceSubgroupZMod ι N := Subgroup.Normal.conj_smul_eq_self g _
  · rwa [← hnorm, Subgroup.pointwise_smul_le_pointwise_smul_iff] at hle
  · rwa [← hnorm, Subgroup.pointwise_smul_le_pointwise_smul_iff]

/-- Every congruence subgroup of `SL(ι, ℤ)` has finite index. -/
theorem IsCongruenceSubgroup.finiteIndex {Γ : Subgroup (SpecialLinearGroup ι ℤ)}
    (hΓ : IsCongruenceSubgroup Γ) : Γ.FiniteIndex := by
  obtain ⟨N, hN, hle⟩ := hΓ
  have : NeZero N := ⟨hN⟩
  exact Subgroup.finiteIndex_of_le hle

/-- The intersection of the principal congruence subgroups of `SL(ι, ℤ)` over all nonzero levels is
trivial. -/
theorem iInf_principalCongruenceSubgroupZMod_ne_zero :
    (⨅ N : {N : ℕ // N ≠ 0}, principalCongruenceSubgroupZMod ι N.val) = ⊥ := by
  simp_rw [principalCongruenceSubgroupZMod_eq_comap_toGL, ← Subgroup.comap_iInf,
    GeneralLinearGroup.iInf_principalCongruenceSubgroupZMod_ne_zero]
  ext g
  simp only [Subgroup.mem_comap, Subgroup.mem_bot, ← map_one toGL, toGL_injective.eq_iff]

/-- `SL(ι, ℤ)` is residually finite for every finite index type `ι`. -/
instance instResiduallyFiniteInt : Group.ResiduallyFinite (SpecialLinearGroup ι ℤ) := by
  refine Group.residuallyFinite_iff_forall_finiteIndex.mpr fun g hg ↦ ?_
  rw [← Subgroup.mem_bot, ← iInf_principalCongruenceSubgroupZMod_ne_zero, Subgroup.mem_iInf]
  intro ⟨N, hN⟩
  have : NeZero N := ⟨hN⟩
  exact hg (principalCongruenceSubgroupZMod ι N)

/-- **Malcev's Hopfian theorem for finitely generated subgroups of `SL(ι, ℤ)`**: every surjective
endomorphism of a finitely generated subgroup `Γ` of `SL(ι, ℤ)` is injective. -/
theorem injective_of_surjective_subgroup {Γ : Subgroup (SpecialLinearGroup ι ℤ)} [Group.FG Γ]
    {f : Γ →* Γ} (hf : Function.Surjective f) : Function.Injective f :=
  Group.ResiduallyFinite.injective_of_surjective hf
/-! ### Minkowski's torsion theorem and consequences for `SL(ι, ℤ)` -/

/-- **Minkowski's torsion theorem for `SL(ι, ℤ)`** (1887): for every level `N ≥ 3`, the principal
congruence subgroup `principalCongruenceSubgroupZMod ι N` is torsion-free. -/
theorem isMulTorsionFree_principalCongruenceSubgroupZMod {N : ℕ} (hN : 3 ≤ N) :
    IsMulTorsionFree (principalCongruenceSubgroupZMod ι N) := by
  have := GeneralLinearGroup.isMulTorsionFree_principalCongruenceSubgroupZMod (ι := ι) hN
  let φ : principalCongruenceSubgroupZMod ι N →*
      GeneralLinearGroup.principalCongruenceSubgroupZMod ι N :=
    (toGL.domRestrict (principalCongruenceSubgroupZMod ι N)).codRestrict
      (GeneralLinearGroup.principalCongruenceSubgroupZMod ι N) fun x ↦ by
        rw [MonoidHom.domRestrict_apply, ← Subgroup.mem_comap,
          ← principalCongruenceSubgroupZMod_eq_comap_toGL]
        exact x.property
  have hφ : Function.Injective φ := fun x y hxy ↦
    Subtype.ext (toGL_injective (congrArg Subtype.val hxy))
  exact hφ.isMulTorsionFree φ

/-- Any torsion element of `SL(ι, ℤ)` lying in `principalCongruenceSubgroupZMod ι N` for `N ≥ 3`
is equal to `1`. -/
theorem eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder {N : ℕ} (hN : 3 ≤ N)
    {g : SpecialLinearGroup ι ℤ} (hg : g ∈ principalCongruenceSubgroupZMod ι N)
    (hfin : IsOfFinOrder g) : g = 1 := by
  apply toGL_injective; rw [map_one]
  refine GeneralLinearGroup.eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder hN ?_
    (toGL.isOfFinOrder hfin)
  rwa [principalCongruenceSubgroupZMod_eq_comap_toGL, Subgroup.mem_comap] at hg

/-- Squaring maps the level-`2` principal congruence subgroup of `SL(ι, ℤ)` into the level-`4`
principal congruence subgroup. -/
theorem sq_mem_principalCongruenceSubgroupZMod_four {g : SpecialLinearGroup ι ℤ}
    (hg : g ∈ principalCongruenceSubgroupZMod ι 2) :
    g ^ 2 ∈ principalCongruenceSubgroupZMod ι 4 := by
  rw [principalCongruenceSubgroupZMod_eq_comap_toGL, Subgroup.mem_comap] at hg ⊢
  rw [map_pow]
  exact GeneralLinearGroup.sq_mem_principalCongruenceSubgroupZMod_four hg

/-- **Minkowski's level-`2` exponent theorem for `SL(ι, ℤ)`**: every torsion element in the
principal congruence subgroup of level `2` has exponent dividing `2`, i.e. satisfies `g ^ 2 = 1`. -/
theorem sq_eq_one_of_mem_principalCongruenceSubgroupZMod_two {g : SpecialLinearGroup ι ℤ}
    (hg : g ∈ principalCongruenceSubgroupZMod ι 2) (hfin : IsOfFinOrder g) :
    g ^ 2 = 1 :=
  eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder (by decide : 3 ≤ 4)
    (sq_mem_principalCongruenceSubgroupZMod_four hg) hfin.pow

/-- For `N ≥ 3`, reduction modulo `N` is injective on any subset `S` of `SL(ι, ℤ)` whose pairwise
quotients `g⁻¹ * h` have finite order. -/
theorem injOn_map_intCast_zmod_of_isOfFinOrder_inv_mul {N : ℕ} (hN : 3 ≤ N)
    {S : Set (SpecialLinearGroup ι ℤ)}
    (hS : ∀ g ∈ S, ∀ h ∈ S, IsOfFinOrder (g⁻¹ * h)) :
    Set.InjOn (map (Int.castRingHom (ZMod N))) S := by
  intro g hg h hh heq
  have hker : g⁻¹ * h ∈ principalCongruenceSubgroupZMod ι N := by
    rw [principalCongruenceSubgroupZMod_def, MonoidHom.mem_ker, map_mul, map_inv, heq,
      inv_mul_cancel]
  exact inv_mul_eq_one.mp
    (eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder hN hker (hS g hg h hh))

/-- **Minkowski's finite-subgroup injection theorem for `SL(ι, ℤ)`** (`InjOn` form): for `N ≥ 3`,
reduction modulo `N` is injective on every finite subgroup `F` of `SL(ι, ℤ)`. -/
theorem injOn_map_intCast_zmod_of_finite {N : ℕ} (hN : 3 ≤ N)
    (F : Subgroup (SpecialLinearGroup ι ℤ)) [Finite F] :
    Set.InjOn (map (Int.castRingHom (ZMod N))) (F : Set (SpecialLinearGroup ι ℤ)) :=
  injOn_map_intCast_zmod_of_isOfFinOrder_inv_mul hN fun a ha b hb ↦
    Submonoid.isOfFinOrder_coe.mpr
      (isOfFinOrder_of_finite (⟨a⁻¹ * b, F.mul_mem (F.inv_mem ha) hb⟩ : F))

/-- **Minkowski's finite-subgroup injection theorem for `SL(ι, ℤ)`** (`domRestrict` form): for
`N ≥ 3`, the restriction of `SL(ι, ℤ) →* SL(ι, ZMod N)` to any finite subgroup `F` is injective. -/
theorem injective_domRestrict_map_intCast_zmod_of_finite {N : ℕ} (hN : 3 ≤ N)
    (F : Subgroup (SpecialLinearGroup ι ℤ)) [Finite F] :
    Function.Injective ((map (Int.castRingHom (ZMod N))).domRestrict F) :=
  fun x y hxy ↦ Subtype.ext (injOn_map_intCast_zmod_of_finite hN F x.property y.property hxy)

/-- For `N ≥ 3`, the cardinality of any finite subgroup `F` of `SL(ι, ℤ)` divides the cardinality
of the finite group `SL(ι, ZMod N)`. -/
theorem card_subgroup_dvd_card_zmod {N : ℕ} (hN : 3 ≤ N)
    (F : Subgroup (SpecialLinearGroup ι ℤ)) [Finite F] :
    Nat.card F ∣ Nat.card (SpecialLinearGroup ι (ZMod N)) :=
  Subgroup.card_dvd_of_injective _ (injective_domRestrict_map_intCast_zmod_of_finite hN F)

/-- For `N ≥ 3`, the order of every torsion element `g` of `SL(ι, ℤ)` divides the cardinality of
`SL(ι, ZMod N)`. -/
theorem orderOf_dvd_card_zmod {N : ℕ} (hN : 3 ≤ N) {g : SpecialLinearGroup ι ℤ}
    (hfin : IsOfFinOrder g) :
    orderOf g ∣ Nat.card (SpecialLinearGroup ι (ZMod N)) := by
  have : Finite (Subgroup.zpowers g) := hfin.finite_zpowers
  rw [← Nat.card_zpowers]
  exact card_subgroup_dvd_card_zmod hN (Subgroup.zpowers g)

/-- For every `N ≥ 3` and every subgroup `Γ` of `SL(ι, ℤ)`, the intersection
`Γ ⊓ principalCongruenceSubgroupZMod ι N` is normal and of finite index in `Γ`, and torsion-free. -/
theorem normal_finiteIndex_isMulTorsionFree_inf_principalCongruenceSubgroupZMod {N : ℕ}
    (hN : 3 ≤ N) (Γ : Subgroup (SpecialLinearGroup ι ℤ)) :
    ((Γ ⊓ principalCongruenceSubgroupZMod ι N).subgroupOf Γ).Normal ∧
      ((Γ ⊓ principalCongruenceSubgroupZMod ι N).subgroupOf Γ).FiniteIndex ∧
      IsMulTorsionFree ↥(Γ ⊓ principalCongruenceSubgroupZMod ι N) := by
  have : NeZero N := ⟨by omega⟩
  have : IsMulTorsionFree (principalCongruenceSubgroupZMod ι N) :=
    isMulTorsionFree_principalCongruenceSubgroupZMod hN
  have hle : Γ ⊓ principalCongruenceSubgroupZMod ι N ≤ principalCongruenceSubgroupZMod ι N :=
    inf_le_right
  exact ⟨by rw [Subgroup.inf_subgroupOf_left]; infer_instance,
    by rw [Subgroup.inf_subgroupOf_left]; infer_instance,
    (Subgroup.inclusion_injective hle).isMulTorsionFree (Subgroup.inclusion hle)⟩

/-- **Selberg-type virtual torsion-freeness for subgroups of `SL(ι, ℤ)`**: every subgroup `Γ` of
`SL(ι, ℤ)` contains a torsion-free subgroup `Δ ≤ Γ` that is normal and of finite index in `Γ`. -/
theorem exists_normal_finiteIndex_isMulTorsionFree_subgroup
    (Γ : Subgroup (SpecialLinearGroup ι ℤ)) :
    ∃ Δ : Subgroup (SpecialLinearGroup ι ℤ),
      Δ ≤ Γ ∧ (Δ.subgroupOf Γ).Normal ∧ (Δ.subgroupOf Γ).FiniteIndex ∧ IsMulTorsionFree Δ :=
  ⟨Γ ⊓ principalCongruenceSubgroupZMod ι 3, inf_le_left,
    normal_finiteIndex_isMulTorsionFree_inf_principalCongruenceSubgroupZMod (le_refl 3) Γ⟩
end Int

/-- On `Fin 2`, `SpecialLinearGroup.principalCongruenceSubgroupZMod (Fin 2) N` coincides with
Mathlib's modular principal congruence subgroup `CongruenceSubgroup.Gamma N`. -/
theorem principalCongruenceSubgroupZMod_fin_two (N : ℕ) :
    principalCongruenceSubgroupZMod (Fin 2) N = CongruenceSubgroup.Gamma N := by rfl

/-- On `SL(Fin 2, ℤ)`, `SpecialLinearGroup.IsCongruenceSubgroup` agrees with Mathlib's
`CongruenceSubgroup.IsCongruenceSubgroup`. -/
theorem isCongruenceSubgroup_fin_two_iff {Γ : Subgroup (SpecialLinearGroup (Fin 2) ℤ)} :
    IsCongruenceSubgroup Γ ↔ CongruenceSubgroup.IsCongruenceSubgroup Γ := by rfl

/-- The trivial subgroup of `SL(Fin 2, ℤ)` is not a congruence subgroup, witnessed at every nonzero
level `N` by the unipotent shear `Matrix.of ![![1, N], ![0, 1]]`. -/
theorem not_isCongruenceSubgroup_bot_fin_two :
    ¬ IsCongruenceSubgroup (⊥ : Subgroup (SpecialLinearGroup (Fin 2) ℤ)) := by
  rintro ⟨N, hN0, hle⟩
  let u : SpecialLinearGroup (Fin 2) ℤ :=
    ⟨Matrix.of ![![1, (N : ℤ)], ![0, 1]], by simp [Matrix.det_fin_two]⟩
  have hu : u ∈ principalCongruenceSubgroupZMod (Fin 2) N := by
    rw [mem_principalCongruenceSubgroupZMod_iff_dvd]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u]
  have h01 := congrArg (fun g : SpecialLinearGroup (Fin 2) ℤ ↦
    (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) (Subgroup.mem_bot.mp (hle hu))
  exact hN0 (by simpa [u] using h01)

/-- **Sharpness of `3 ≤ N` in Minkowski's theorem for `SL(Fin 2, ℤ)`** (witness): `-1` belongs to
`principalCongruenceSubgroupZMod (Fin 2) 2` and has order `2` in `SL(Fin 2, ℤ)`. -/
theorem neg_one_mem_and_orderOf_eq_two_principalCongruenceSubgroupZMod_fin_two_two :
    (-1 : SpecialLinearGroup (Fin 2) ℤ) ∈ principalCongruenceSubgroupZMod (Fin 2) 2 ∧
      orderOf (-1 : SpecialLinearGroup (Fin 2) ℤ) = 2 :=
  ⟨by rw [principalCongruenceSubgroupZMod_fin_two, CongruenceSubgroup.Gamma_mem]; decide,
    orderOf_eq_prime (by simp) fun h1 ↦ by
      simpa using congrArg (fun g : SpecialLinearGroup (Fin 2) ℤ ↦
        (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h1⟩

/-- **Sharpness of `3 ≤ N` in Minkowski's theorem for `SL(Fin 2, ℤ)`**: the principal congruence
subgroup `Γ(2)` of level `2` is not torsion-free, as witnessed by `-1`. -/
theorem not_isMulTorsionFree_principalCongruenceSubgroupZMod_fin_two_two :
    ¬ IsMulTorsionFree (principalCongruenceSubgroupZMod (Fin 2) 2) := fun htf ↦ by
  obtain ⟨hm, ho⟩ := neg_one_mem_and_orderOf_eq_two_principalCongruenceSubgroupZMod_fin_two_two
  simpa [ho] using htf.orderOf_le_one ⟨-1, hm⟩
end SpecialLinearGroup

end Matrix
