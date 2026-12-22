module

public import PaperLib.NumberTheory.TwoPowerCyclotomic.GroupRingUnit
public import PaperLib.NumberTheory.TwoPowerCyclotomic.Sequences
public import PaperLib.NumberTheory.TwoPowerCyclotomic.SinnottIndex

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Circular Units of Two-Power Cyclotomic Fields

Develops the circular difference subgroup `P(α_n)` and circular unit group `K(α_n)` in
`CyclotomicField (2 ^ n) ℚ` and `K⁺ = realCyclotomicFieldTwoPow n`, constructs canonical generators
`β_l` and `d_{2l+1}(n)` in `(𝓞 K)ˣ` and `(𝓞 K⁺)ˣ`, identifies `realCyclotomicUnitSubgroup n`
(`C_n⁺`) with `⟨-1⟩ ⊔ D(n)`, and proves unconditionally for all `3 ≤ n` (via `SinnottIndex.lean`
and Dirichlet's unit theorem) the multiplicative independence of `{d_{2l+1}(n)}` and the
direct-product decompositions `K(α_n) ≃* ⟨α_n⟩ × D(n)` and `C_n⁺ ≃* ⟨-1⟩ × D(n)`.

## Main declarations

- `twoPowCircularDiffSubgroup`, `twoPowCircularUnitSubgroup`, `mem_twoPowCircularUnitSubgroup_iff`,
  `twoPowZetaUnit_mem_twoPowCircularUnitSubgroup`, `twoPowCircularDiffSubgroup_eq_*`,
  `exists_eq_pow_mul_threePowProd_of_mem`, `norm_one_sub_twoPowZeta_pow_odd`,
  `zpow_mul_threePowProd_mem_twoPowCircularUnitSubgroup_iff`.
- `twoPowDUnit`, `val_twoPowDUnit`, `twoPowBetaUnit`, `twoPowBetaUnit_eq_zeta_mul_dUnit`,
  `prod_twoPowBetaUnit_eq_one`, `twoPowCircularUnitSubgroup_eq_zpowers_sup_beta`,
  `twoPowCircularUnitSubgroup_eq_zpowers_sup_betaPunctured`.
- `circularDIdx`, `twoPowDOddUnit`, `realCircularDSubgroup`, `circularDRealUnitHom`,
  `range_circularDRealUnitHom`,
  `twoPowCircularUnitSubgroup_eq_zpowers_sup_map_realCircularDSubgroup`,
  `realCyclotomicUnitSubgroup_eq_zpowers_sup_realCircularDSubgroup`.
- `circularDRealUnitHom_injective`, `disjoint_zpowers_neg_one_realCircularDSubgroup`,
  `disjoint_zpowers_twoPowZetaUnit_map_realCircularDSubgroup`, `realCircularDMulEquiv`,
  `twoPowCircularUnitMulEquiv`, `realCyclotomicUnitMulEquiv`, `realCircularDSubgroup_pow_relIndex`.
- `realCircularESubgroup`, `mem_realCircularESubgroup_iff`.

## References

* Rifkhat Zh. Aleeev, Olga V. Mitina, Aleksandra D. Godova, *Units of integral group rings of
  cyclic $2$-groups*, arXiv:2109.00717 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace NumberField.TwoPowerCyclotomic

open Complex IntermediateField IsCyclotomicExtension.Rat Multiplicative NumberField
open NumberField.Units
open scoped ComplexConjugate NumberField

local notation "K2(" n ")" => CyclotomicField (2 ^ n) ℚ
local notation "Kp(" n ")" => realCyclotomicFieldTwoPow n
local notation "ιK(" n ")" =>
  Units.map (RingHom.toMonoidHom
    (algebraMap (𝓞 (CyclotomicField (2 ^ n) ℚ)) (CyclotomicField (2 ^ n) ℚ)))
local notation "ιR(" n ")" =>
  Units.map (RingHom.toMonoidHom (realRingOfIntegersMapTwoPow n))

/-! ### 1. Circular Difference Subgroup `P(α_n)` and Circular Unit Group `K(α_n)` -/

/-- The canonical `2 ^ n`-th root of unity viewed as a unit of `CyclotomicField (2 ^ n) ℚ`. -/
@[expose] noncomputable def twoPowFieldZetaUnit (n : ℕ) : (K2(n))ˣ :=
  ιK(n) (twoPowZetaUnit n)

@[simp, grind =] theorem coe_twoPowFieldZetaUnit (n : ℕ) :
    (twoPowFieldZetaUnit n : K2(n)) = twoPowZeta n := rfl

private lemma zetaUnit_modEq {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (2 : ℤ) ^ n]) :
    twoPowFieldZetaUnit n ^ a = twoPowFieldZetaUnit n ^ b := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  rw [show a = b + ((2 ^ n : ℕ) : ℤ) * k by push_cast; linarith, zpow_add, zpow_mul, zpow_natCast,
    show twoPowFieldZetaUnit n ^ (2 ^ n) = 1 from Units.ext (by simp), one_zpow, mul_one]

private lemma zeta_modEq {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (2 : ℤ) ^ n]) :
    twoPowZeta n ^ a = twoPowZeta n ^ b := by simpa using congrArg Units.val (zetaUnit_modEq h)

private lemma exists_nat_modEq (n : ℕ) (j : ℤ) :
    ∃ r : ℕ, r < 2 ^ n ∧ j ≡ (r : ℤ) [ZMOD (2 : ℤ) ^ n] := by
  have hpos : (0 : ℤ) < ((2 ^ n : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hr := Int.toNat_of_nonneg (Int.emod_nonneg j hpos.ne')
  refine ⟨(j % ((2 ^ n : ℕ) : ℤ)).toNat, Int.ofNat_lt.mp (hr ▸ Int.emod_lt_of_pos j hpos),
    Int.modEq_iff_dvd.mpr ⟨-(j / ((2 ^ n : ℕ) : ℤ)), ?_⟩⟩
  have := Int.mul_ediv_add_emod j ((2 ^ n : ℕ) : ℤ); rw [← hr] at this
  push_cast at this ⊢; linarith

private lemma odd_of_modEq {n : ℕ} (hn : 1 ≤ n) {j : ℤ} {r : ℕ} (hj : Odd j)
    (h : j ≡ (r : ℤ) [ZMOD (2 : ℤ) ^ n]) : Odd r := by
  obtain ⟨k, hk⟩ := h.symm.dvd; obtain ⟨m, rfl⟩ := hj
  obtain ⟨t, ht⟩ : (2 : ℤ) ∣ (2 : ℤ) ^ n := dvd_pow_self 2 (by omega : n ≠ 0)
  rw [ht] at hk; have hr : (r : ℤ) = 2 * (m - t * k) + 1 := by linarith
  exact Nat.odd_iff.mpr (by omega)

private lemma one_sub_pow_ne_zero {n k : ℕ} (hk0 : 0 < k) (hkn : k < 2 ^ n) :
    (1 : K2(n)) - twoPowZeta n ^ k ≠ 0 :=
  sub_ne_zero.mpr ((twoPowZeta_spec n).pow_ne_one_of_pos_of_lt hk0.ne' hkn).symm

private lemma one_sub_zpow_ne_zero {n : ℕ} {j : ℤ} (hndvd : ¬ ((2 ^ n : ℕ) : ℤ) ∣ j) :
    (1 : K2(n)) - twoPowZeta n ^ j ≠ 0 := fun h ↦ hndvd <| by
  have hu : twoPowFieldZetaUnit n ^ j = 1 := Units.ext (by simpa using (sub_eq_zero.mp h).symm)
  have hord : orderOf (twoPowFieldZetaUnit n) = 2 ^ n := by
    rw [← orderOf_units, coe_twoPowFieldZetaUnit]; exact ((twoPowZeta_spec n).eq_orderOf).symm
  rwa [← orderOf_dvd_iff_zpow_eq_one, hord] at hu

private lemma not_two_pow_dvd_odd {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : Odd j) :
    ¬ ((2 ^ n : ℕ) : ℤ) ∣ j := fun hdvd ↦ (Int.not_even_iff_odd.mpr hj) (even_iff_two_dvd.mpr
  (dvd_trans (by exact_mod_cast dvd_pow_self 2 (by omega : n ≠ 0)) hdvd))

private lemma odd_three_pow (l : ℕ) : Odd ((3 : ℤ) ^ l) := (by decide : Odd (3 : ℤ)).pow

/-- For `1 ≤ n` and `l : ℕ`, `1 - twoPowZeta n ^ (3 ^ l) ≠ 0`. -/
theorem one_sub_twoPowZeta_pow_three_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (1 : K2(n)) - twoPowZeta n ^ (3 ^ l) ≠ 0 := by
  rw [← zpow_natCast, show ((3 ^ l : ℕ) : ℤ) = (3 : ℤ) ^ l by push_cast; rfl]
  exact one_sub_zpow_ne_zero (not_two_pow_dvd_odd hn (odd_three_pow l))

/-- The circular difference unit `1 - α_n ^ (3 ^ l)` in `(CyclotomicField (2 ^ n) ℚ)ˣ`. -/
noncomputable def threePowDiffUnit (n : ℕ) (hn : 1 ≤ n) (l : ℕ) : (K2(n))ˣ :=
  Units.mk0 (1 - twoPowZeta n ^ (3 ^ l)) (one_sub_twoPowZeta_pow_three_pow_ne_zero hn l)

@[simp, grind =] theorem coe_threePowDiffUnit (n : ℕ) (hn : 1 ≤ n) (l : ℕ) :
    (threePowDiffUnit n hn l : K2(n)) = 1 - twoPowZeta n ^ (3 ^ l) := by rfl

/-- The circular difference subgroup `P(α_n) ≤ (CyclotomicField (2 ^ n) ℚ)ˣ`. -/
@[expose] noncomputable def twoPowCircularDiffSubgroup (n : ℕ) : Subgroup (K2(n))ˣ :=
  Subgroup.closure {u : (K2(n))ˣ | ∃ k ∈ Set.Ioo 0 (2 ^ n), (u : K2(n)) = 1 - twoPowZeta n ^ k}

lemma twoPowCircularDiffSubgroup_def (n : ℕ) :
    twoPowCircularDiffSubgroup n = Subgroup.closure
      {u : (K2(n))ˣ | ∃ k ∈ Set.Ioo 0 (2 ^ n), (u : K2(n)) = 1 - twoPowZeta n ^ k} := rfl

/-- The circular unit subgroup `K(α_n) ≤ (𝓞 (CyclotomicField (2 ^ n) ℚ))ˣ`. -/
@[expose] noncomputable def twoPowCircularUnitSubgroup (n : ℕ) : Subgroup (𝓞 (K2(n)))ˣ :=
  (twoPowCircularDiffSubgroup n).comap ιK(n)

lemma twoPowCircularUnitSubgroup_def (n : ℕ) :
    twoPowCircularUnitSubgroup n = (twoPowCircularDiffSubgroup n).comap ιK(n) := rfl

@[simp, grind =] theorem mem_twoPowCircularUnitSubgroup_iff {n : ℕ} {u : (𝓞 (K2(n)))ˣ} :
    u ∈ twoPowCircularUnitSubgroup n ↔ ιK(n) u ∈ twoPowCircularDiffSubgroup n := Iff.rfl

private lemma one_sub_zpow_mem_diff {n : ℕ} {j : ℤ} (hndvd : ¬ ((2 ^ n : ℕ) : ℤ) ∣ j) :
    Units.mk0 (1 - twoPowZeta n ^ j) (one_sub_zpow_ne_zero hndvd) ∈
      twoPowCircularDiffSubgroup n := by
  obtain ⟨r, hr_lt, hmod⟩ := exists_nat_modEq n j
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hndvd (by
    have h := hmod.symm.dvd; rw [h0, Nat.cast_zero, sub_zero] at h; exact_mod_cast h)
  exact Subgroup.subset_closure ⟨r, ⟨hr0, hr_lt⟩, by
    simp [show twoPowZeta n ^ j = twoPowZeta n ^ r by rw [← zpow_natCast]; exact zeta_modEq hmod]⟩

private lemma one_sub_neg_zpow {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    (1 : K2(n)) - twoPowZeta n ^ j =
      twoPowZeta n ^ (((2 ^ (n - 1) : ℕ) : ℤ) + j) * (1 - twoPowZeta n ^ (-j)) := by
  have hz := twoPowZeta_ne_zero n
  rw [zpow_add₀ hz, zpow_natCast, twoPowZeta_pow_half n hn, neg_one_mul, neg_mul, mul_sub, mul_one,
    ← zpow_add₀ hz, add_neg_cancel, zpow_zero]; ring

/-- For `2 ≤ n`, `twoPowFieldZetaUnit n` belongs to `twoPowCircularDiffSubgroup n`. -/
theorem twoPowFieldZetaUnit_mem_twoPowCircularDiffSubgroup {n : ℕ} (hn : 2 ≤ n) :
    twoPowFieldZetaUnit n ∈ twoPowCircularDiffSubgroup n := by
  have h2n : 2 < 2 ^ n := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
  have hneg : -twoPowFieldZetaUnit n ∈ twoPowCircularDiffSubgroup n := by
    let u1 := Units.mk0 (1 - twoPowZeta n ^ 1) (one_sub_pow_ne_zero one_pos (by omega))
    let u2 := Units.mk0 (1 - twoPowZeta n ^ (2 ^ n - 1)) (one_sub_pow_ne_zero (by omega) (by omega))
    exact (show -twoPowFieldZetaUnit n = u1 * u2⁻¹ from Units.ext <| by
      have hu2 : (u2 : K2(n)) = 1 - (twoPowZeta n)⁻¹ := by simp [u2, twoPowZeta_inv_eq_pow_pred]
      rw [Units.val_neg, coe_twoPowFieldZetaUnit, Units.val_mul, Units.val_inv_eq_inv_val,
        show (u1 : K2(n)) = 1 - twoPowZeta n by simp [u1], hu2,
        eq_mul_inv_iff_mul_eq₀ (by rw [← hu2]; exact u2.ne_zero), neg_mul, mul_sub, mul_one,
        mul_inv_cancel₀ (twoPowZeta_ne_zero n)]; ring) ▸
      (twoPowCircularDiffSubgroup n).mul_mem (Subgroup.subset_closure ⟨1, ⟨one_pos, by omega⟩, rfl⟩)
        ((twoPowCircularDiffSubgroup n).inv_mem
          (Subgroup.subset_closure ⟨2 ^ n - 1, ⟨by omega, by omega⟩, rfl⟩))
  have hhalf : (-1 : (K2(n))ˣ) ∈ twoPowCircularDiffSubgroup n :=
    (show (-twoPowFieldZetaUnit n) ^ (2 ^ (n - 1)) = -1 by
      rw [neg_pow, (Nat.even_pow.mpr ⟨even_two, by omega⟩).neg_one_pow, one_mul]
      exact Units.ext (by simpa using twoPowZeta_pow_half n (by omega))) ▸
      (twoPowCircularDiffSubgroup n).pow_mem hneg (2 ^ (n - 1))
  rw [show twoPowFieldZetaUnit n = (-1) * (-twoPowFieldZetaUnit n) by simp]
  exact (twoPowCircularDiffSubgroup n).mul_mem hhalf hneg

/-- For `2 ≤ n`, `twoPowZetaUnit n` lies in `twoPowCircularUnitSubgroup n`. -/
theorem twoPowZetaUnit_mem_twoPowCircularUnitSubgroup {n : ℕ} (hn : 2 ≤ n) :
    twoPowZetaUnit n ∈ twoPowCircularUnitSubgroup n :=
  twoPowFieldZetaUnit_mem_twoPowCircularDiffSubgroup hn

/-- Sharpness witness for `n = 1`: `twoPowZetaUnit 1 = -1 ∉ K(α_1)`. -/
theorem twoPowZetaUnit_one_notMem_twoPowCircularUnitSubgroup :
    twoPowZetaUnit 1 ∉ twoPowCircularUnitSubgroup 1 := by
  intro hmem; let two : (K2(1))ˣ := Units.mk0 2 (by norm_num)
  have hle : twoPowCircularDiffSubgroup 1 ≤ Subgroup.zpowers two := by
    rw [twoPowCircularDiffSubgroup_def, Subgroup.closure_le]; rintro u ⟨k, ⟨hk0, hk2⟩, hu⟩
    obtain rfl : k = 1 := by omega
    exact (Units.ext (by rw [hu, show twoPowZeta 1 ^ 1 = -1 by simp]; norm_num [two]) :
      u = two) ▸ Subgroup.mem_zpowers two
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hle hmem)
  have hcoe : (2 : ℚ) ^ m = -1 := (algebraMap ℚ (K2(1))).injective <| by
    have hv := congrArg Units.val hm; rw [Units.val_zpow_eq_zpow_val] at hv
    change (two : K2(1)) ^ m = twoPowZeta 1 at hv; simpa [two] using hv
  have : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  linarith

/-- Odd-exponent generation of `P(α_n)`: for `1 ≤ n`,
`P(α_n) = ⟨1 - α_n^{2k+1} | 0 ≤ k < 2^{n-1}⟩`. -/
theorem twoPowCircularDiffSubgroup_eq_odd {n : ℕ} (hn : 1 ≤ n) :
    twoPowCircularDiffSubgroup n = Subgroup.closure
      {u : (K2(n))ˣ | ∃ k : Fin (2 ^ (n - 1)),
        (u : K2(n)) = 1 - twoPowZeta n ^ (2 * (k : ℕ) + 1)} := by
  let S : Subgroup (K2(n))ˣ := Subgroup.closure
    {u : (K2(n))ˣ | ∃ k : Fin (2 ^ (n - 1)), (u : K2(n)) = 1 - twoPowZeta n ^ (2 * (k : ℕ) + 1)}
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  refine le_antisymm ?_ (by
    rw [Subgroup.closure_le]; rintro u ⟨k, hu⟩
    exact Subgroup.subset_closure ⟨2 * (k : ℕ) + 1, ⟨Nat.succ_pos _, by have := k.isLt; omega⟩, hu⟩)
  have hpow : ∀ a r : ℕ, Odd r → 2 ^ a * r < 2 ^ n → ∀ v : (K2(n))ˣ,
      (v : K2(n)) = 1 - twoPowZeta n ^ (2 ^ a * r) → v ∈ S := fun a ↦ by
    induction a with
    | zero =>
      intro r hr _ v hv; obtain ⟨q, rfl⟩ := hr
      exact Subgroup.subset_closure ⟨⟨q, by omega⟩, by simpa using hv⟩
    | succ a ih =>
      intro r hr hlt v hv
      have hr0 : 0 < r := by obtain ⟨q, rfl⟩ := hr; omega
      have hq : 2 ^ a * r < 2 ^ (n - 1) := by rw [pow_succ', mul_assoc] at hlt; omega
      have ha : a < n - 1 := by
        by_contra hge
        have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : n - 1 ≤ a)
        have := Nat.le_mul_of_pos_right (2 ^ a) hr0; omega
      have hsplit : 2 ^ a * r + 2 ^ (n - 1) = 2 ^ a * (r + 2 ^ (n - 1 - a)) := by
        rw [mul_add, ← pow_add, Nat.add_sub_cancel' (by omega)]
      have hmul : v = Units.mk0 (1 - twoPowZeta n ^ (2 ^ a * r))
            (one_sub_pow_ne_zero (by positivity) (by omega)) *
          Units.mk0 (1 - twoPowZeta n ^ (2 ^ a * (r + 2 ^ (n - 1 - a))))
            (one_sub_pow_ne_zero (by positivity) (by omega)) := Units.ext <| by
        rw [hv, Units.val_mul, Units.val_mk0, Units.val_mk0, ← hsplit,
          show twoPowZeta n ^ (2 ^ a * r + 2 ^ (n - 1)) = -(twoPowZeta n ^ (2 ^ a * r)) by
            rw [pow_add, twoPowZeta_pow_half n hn, mul_neg, mul_one],
          show 2 ^ (a + 1) * r = (2 ^ a * r) * 2 by rw [pow_succ]; ring, pow_mul, sq]; ring
      exact hmul ▸ S.mul_mem (ih r hr (by omega) _ rfl)
        (ih _ (hr.add_even (Nat.even_pow.mpr ⟨even_two, by omega⟩)) (by omega) _ rfl)
  rw [twoPowCircularDiffSubgroup_def, Subgroup.closure_le]; rintro u ⟨k, ⟨hk0, hkn⟩, hu⟩
  obtain ⟨a, r, hr, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk0.ne'; exact hpow a r hr hkn u hu

/-- Signed odd-exponent generation of `P(α_n)`: for `2 ≤ n` and any sign family
`ε : Fin (2 ^ (n - 2)) → ℤ` with `∀ l, ε l = 1 ∨ ε l = -1`,
`P(α_n) = ⟨α_n⟩ ⊔ ⟨1 - α_n^{ε_l * (2l + 1)} | 0 ≤ l < 2^{n-2}⟩`. -/
theorem twoPowCircularDiffSubgroup_eq_zpowers_sup_signedOdd {n : ℕ} (hn : 2 ≤ n)
    (ε : Fin (2 ^ (n - 2)) → ℤ) (hε : ∀ l, ε l = 1 ∨ ε l = -1) :
    twoPowCircularDiffSubgroup n = Subgroup.zpowers (twoPowFieldZetaUnit n) ⊔
      Subgroup.closure {u : (K2(n))ˣ | ∃ l : Fin (2 ^ (n - 2)),
        (u : K2(n)) = 1 - twoPowZeta n ^ (ε l * (2 * (l : ℤ) + 1))} := by
  let S : Subgroup (K2(n))ˣ := Subgroup.closure {u : (K2(n))ˣ | ∃ l : Fin (2 ^ (n - 2)),
    (u : K2(n)) = 1 - twoPowZeta n ^ (ε l * (2 * (l : ℤ) + 1))}
  have hn1 : 1 ≤ n := by omega
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn1]
  have h2h : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [mul_comm, ← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hodd (l : Fin (2 ^ (n - 2))) : Odd (ε l * (2 * (l : ℤ) + 1)) := by
    rcases hε l with h | h <;> [exact ⟨l, by rw [h]; ring⟩; exact ⟨-(l : ℤ) - 1, by rw [h]; ring⟩]
  have hgen (l : Fin (2 ^ (n - 2))) : Units.mk0 (1 - twoPowZeta n ^ (2 * (l : ℕ) + 1))
      (one_sub_pow_ne_zero (Nat.succ_pos _) (by have := l.isLt; omega)) ∈
      Subgroup.zpowers (twoPowFieldZetaUnit n) ⊔ S := by
    let s := Units.mk0 (1 - twoPowZeta n ^ (ε l * (2 * (l : ℤ) + 1)))
      (one_sub_zpow_ne_zero (not_two_pow_dvd_odd hn1 (hodd l)))
    have hs : s ∈ S := Subgroup.subset_closure ⟨l, rfl⟩
    rcases hε l with h1 | hm1
    · convert Subgroup.mem_sup_right (S := Subgroup.zpowers (twoPowFieldZetaUnit n)) hs using 1
      ext; simp only [Units.val_mk0, s, h1, one_mul]; rw [← zpow_natCast]; push_cast; rfl
    · convert Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers (twoPowFieldZetaUnit n)
        (((2 ^ (n - 1) : ℕ) : ℤ) + (2 * (l : ℤ) + 1))) hs using 1
      ext; rw [Units.val_mul, Units.val_mk0, Units.val_zpow_eq_zpow_val, coe_twoPowFieldZetaUnit,
        Units.val_mk0, hm1, neg_one_mul, ← zpow_natCast, show ((2 * (l : ℕ) + 1 : ℕ) : ℤ) =
          2 * (l : ℤ) + 1 by push_cast; rfl]
      exact one_sub_neg_zpow hn1 (2 * (l : ℤ) + 1)
  refine le_antisymm ?_ (sup_le (Subgroup.zpowers_le.mpr
    (twoPowFieldZetaUnit_mem_twoPowCircularDiffSubgroup hn)) (by
      rw [Subgroup.closure_le]; rintro u ⟨l, hu⟩
      exact (Units.ext hu : u = Units.mk0 _ _).symm ▸
        one_sub_zpow_mem_diff (not_two_pow_dvd_odd hn1 (hodd l))))
  rw [twoPowCircularDiffSubgroup_eq_odd hn1, Subgroup.closure_le]; rintro u ⟨k, hu⟩
  by_cases hk : (k : ℕ) < 2 ^ (n - 2)
  · exact (Units.ext hu : u = Units.mk0 _ _).symm ▸ hgen ⟨k, hk⟩
  · let l : Fin (2 ^ (n - 2)) := ⟨2 ^ (n - 1) - 1 - k, by have := k.isLt; omega⟩
    have hpow_k : twoPowZeta n ^ (2 * (k : ℕ) + 1) =
        twoPowZeta n ^ (-((2 * (l : ℕ) + 1 : ℕ) : ℤ)) := by
      rw [← zpow_natCast]; exact zeta_modEq (Int.modEq_iff_dvd.mpr ⟨-1, by
        have hsum : ((2 * (k : ℕ) + 1 : ℕ) : ℤ) + ((2 * (l : ℕ) + 1 : ℕ) : ℤ) =
            ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast (by have := k.isLt; dsimp [l]; omega)
        push_cast at hsum ⊢; linarith⟩)
    have hu_eq : u = twoPowFieldZetaUnit n ^
        (((2 ^ (n - 1) : ℕ) : ℤ) + -((2 * (l : ℕ) + 1 : ℕ) : ℤ)) *
        Units.mk0 (1 - twoPowZeta n ^ (2 * (l : ℕ) + 1))
          (one_sub_pow_ne_zero (Nat.succ_pos _) (by have := l.isLt; omega)) := Units.ext <| by
      rw [hu, hpow_k, Units.val_mul, Units.val_zpow_eq_zpow_val, coe_twoPowFieldZetaUnit,
        Units.val_mk0, ← zpow_natCast]
      simpa using one_sub_neg_zpow hn1 (-((2 * (l : ℕ) + 1 : ℕ) : ℤ))
    exact hu_eq ▸ (Subgroup.zpowers (twoPowFieldZetaUnit n) ⊔ S).mul_mem
      (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers _ _)) (hgen l)

private noncomputable def unitThreeTwoPowSignHom {n : ℕ} (hn : 3 ≤ n) (l : Fin (2 ^ (n - 2))) :
    { p : ℤ × Fin (2 ^ (n - 2)) // (p.1 = 1 ∨ p.1 = -1) ∧
        (((2 * (l : ℤ) + 1 : ℤ) : ZMod (2 ^ n)) =
          (p.1 : ZMod (2 ^ n)) * (3 ^ (p.2 : ℕ) : ZMod (2 ^ n))) } := by
  let a : (ZMod (2 ^ n))ˣ := ZMod.unitOfCoprime (2 * (l : ℕ) + 1)
    (((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right n)
  let sk := (unitsTwoPowEquivThree n hn a).toAdd
  have ha_eq : a = (-1) ^ sk.1.val * unitThreeTwoPow n ^ sk.2.val := by
    have h1 := congrArg (unitsTwoPowEquivThree n hn).symm
      (show unitsTwoPowEquivThree n hn a = ofAdd sk from rfl)
    rwa [MulEquiv.symm_apply_apply, unitsTwoPowEquivThree_symm_apply] at h1
  let ε : ℤ := if sk.1.val = 0 then 1 else -1
  have hcast : ((2 * (l : ℤ) + 1 : ℤ) : ZMod (2 ^ n)) =
      (ε : ZMod (2 ^ n)) * (3 ^ sk.2.val : ZMod (2 ^ n)) := by
    have hcoe := congrArg (fun x : (ZMod (2 ^ n))ˣ ↦ (x : ZMod (2 ^ n))) ha_eq
    simp only [a, ZMod.coe_unitOfCoprime, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, coe_unitThreeTwoPow] at hcoe
    have hs : sk.1.val < 2 := ZMod.val_lt sk.1
    have hε : ((-1 : ZMod (2 ^ n)) ^ sk.1.val) = (ε : ZMod (2 ^ n)) := by
      dsimp [ε]; rcases (by omega : sk.1.val = 0 ∨ sk.1.val = 1) with h0 | h1 <;>
        [simp [h0]; simp [h1]]
    push_cast at hcoe ⊢; rw [hcoe, hε]
  exact ⟨⟨ε, ⟨sk.2.val, by simpa [ZMod.card] using ZMod.val_lt sk.2⟩⟩,
    by dsimp [ε]; split_ifs <;> simp, hcast⟩

private noncomputable def gaussOddThreeEquiv {n : ℕ} (hn : 3 ≤ n) :
    Fin (2 ^ (n - 2)) ≃ Fin (2 ^ (n - 2)) := by
  refine Equiv.ofBijective (fun l ↦ (unitThreeTwoPowSignHom hn l).val.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun l₁ l₂ h ↦ ?_, rfl⟩)
  have h1 := (unitThreeTwoPowSignHom hn l₁).property.2; have h2 :=
      (unitThreeTwoPowSignHom hn l₂).property.2
  have hε1 := (unitThreeTwoPowSignHom hn l₁).property.1; have hε2 :=
      (unitThreeTwoPowSignHom hn l₂).property.1
  dsimp only at h; rw [h] at h1; have hl1 := l₁.isLt; have hl2 := l₂.isLt
  have h2n : 2 ^ n = 4 * 2 ^ (n - 2) := by
    calc 2 ^ n = 2 ^ (n - 2 + 2) := by congr 1; omega
      _ = 4 * 2 ^ (n - 2) := by rw [pow_add]; ring
  have hpm : ((2 * (l₁ : ℕ) + 1 : ℕ) : ZMod (2 ^ n)) = ((2 * (l₂ : ℕ) + 1 : ℕ) : ZMod (2 ^ n)) ∨
      ((2 * (l₁ : ℕ) + 1 + (2 * (l₂ : ℕ) + 1) : ℕ) : ZMod (2 ^ n)) = 0 := by
    push_cast at h1 h2 ⊢
    rcases hε1 with he1 | he1 <;> rcases hε2 with he2 | he2 <;>
      simp only [he1, he2, Int.cast_one, Int.cast_neg, one_mul, neg_mul] at h1 h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (by rw [h1, h2, add_neg_cancel])
    · exact Or.inr (by rw [h1, h2, neg_add_cancel])
    · exact Or.inl (h1.trans h2.symm)
  rcases hpm with hpos | hneg
  · have := congrArg ZMod.val hpos
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this; exact Fin.ext (by omega)
  · have := congrArg ZMod.val hneg
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this; omega

/-- Gauss's `3`-power generation of `P(α_n)`: for `2 ≤ n`,
`P(α_n) = ⟨α_n⟩ ⊔ ⟨1 - α_n^{3^k} | 0 ≤ k < 2^{n-2}⟩`. -/
theorem twoPowCircularDiffSubgroup_eq_zpowers_sup_threePow {n : ℕ} (hn : 2 ≤ n) :
    twoPowCircularDiffSubgroup n = Subgroup.zpowers (twoPowFieldZetaUnit n) ⊔
      Subgroup.closure {u : (K2(n))ˣ | ∃ k : Fin (2 ^ (n - 2)),
        (u : K2(n)) = 1 - twoPowZeta n ^ (3 ^ (k : ℕ))} := by
  by_cases hn3 : 3 ≤ n
  · let ε : Fin (2 ^ (n - 2)) → ℤ := fun l ↦ (unitThreeTwoPowSignHom hn3 l).val.1
    have hε : ∀ l, ε l = 1 ∨ ε l = -1 := fun l ↦ (unitThreeTwoPowSignHom hn3 l).property.1
    rw [twoPowCircularDiffSubgroup_eq_zpowers_sup_signedOdd hn ε hε]; congr 2; ext u
    have hpow_l (l : Fin (2 ^ (n - 2))) : twoPowZeta n ^ (ε l * (2 * (l : ℤ) + 1)) =
        twoPowZeta n ^ (3 ^ ((gaussOddThreeEquiv hn3 l : ℕ))) := by
      have hmod : ε l * (2 * (l : ℤ) + 1) ≡ (3 ^ ((gaussOddThreeEquiv hn3 l : ℕ)) : ℤ)
          [ZMOD (2 : ℤ) ^ n] := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ n)).mp <| by
        rw [Int.cast_mul, (unitThreeTwoPowSignHom hn3 l).property.2, ← mul_assoc]
        change ((ε l : ZMod (2 ^ n)) * (ε l : ZMod (2 ^ n))) *
          (3 ^ ((gaussOddThreeEquiv hn3 l : ℕ)) : ZMod (2 ^ n)) = _
        rcases hε l with h | h <;> simp [h]
      rw [← zpow_natCast, show ((3 ^ ((gaussOddThreeEquiv hn3 l : ℕ)) : ℕ) : ℤ) =
        (3 : ℤ) ^ ((gaussOddThreeEquiv hn3 l : ℕ)) by push_cast; rfl]
      exact zeta_modEq hmod
    exact ⟨fun ⟨l, hu⟩ ↦ ⟨gaussOddThreeEquiv hn3 l, hu.trans (by rw [hpow_l l])⟩,
      fun ⟨k, hu⟩ ↦ ⟨(gaussOddThreeEquiv hn3).symm k, hu.trans <| by
        have heq := hpow_l ((gaussOddThreeEquiv hn3).symm k); rw [Equiv.apply_symm_apply] at heq
        rw [heq]⟩⟩
  · obtain rfl : n = 2 := by omega
    rw [twoPowCircularDiffSubgroup_eq_zpowers_sup_signedOdd le_rfl (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)]
    congr 2; ext u; simp

/-- Product representation in `P(α_n)`: for `2 ≤ n`, every `μ ∈ P(α_n)` factors as
`α_n ^ k * ∏ l : Fin (2 ^ (n - 2)), (1 - α_n ^ (3 ^ l)) ^ (e l)` with `k < 2 ^ n`. -/
theorem exists_eq_pow_mul_threePowProd_of_mem {n : ℕ} (hn : 2 ≤ n) {μ : (K2(n))ˣ}
    (hμ : μ ∈ twoPowCircularDiffSubgroup n) :
    ∃ (k : ℕ) (_ : k < 2 ^ n) (e : Fin (2 ^ (n - 2)) → ℤ),
      μ = twoPowFieldZetaUnit n ^ k *
        ∏ l : Fin (2 ^ (n - 2)), threePowDiffUnit n (by omega) l ^ (e l) := by
  rw [twoPowCircularDiffSubgroup_eq_zpowers_sup_threePow hn, Subgroup.mem_sup] at hμ
  obtain ⟨y, hy, w, hw, rfl⟩ := hμ; obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hw_prod : ∃ e : Fin (2 ^ (n - 2)) → ℤ,
      w = ∏ l : Fin (2 ^ (n - 2)), threePowDiffUnit n (by omega) l ^ (e l) := by
    refine Subgroup.closure_induction ?_ ⟨0, by simp⟩ ?_ ?_ hw
    · rintro x ⟨l, hx⟩; refine ⟨Pi.single l 1, ?_⟩
      rw [Finset.prod_eq_single l (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ l) h)]
      simp only [Pi.single_eq_same, zpow_one]; exact Units.ext hx
    · rintro _ _ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
      exact ⟨e₁ + e₂, by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by simp [zpow_add]⟩
    · rintro _ _ ⟨e, rfl⟩
      exact ⟨-e, by
        rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by simp [zpow_neg]⟩
  obtain ⟨e, rfl⟩ := hw_prod; obtain ⟨k, hk_lt, hmod⟩ := exists_nat_modEq n r
  exact ⟨k, hk_lt, e, by rw [← zpow_natCast, zetaUnit_modEq hmod]⟩

private lemma finrank_even {n : ℕ} (hn : 2 ≤ n) : Even (Module.finrank ℚ (K2(n))) := by
  rw [finrank_twoPowCyclotomic n (by omega)]
  exact ⟨2 ^ (n - 2), by rw [show n - 1 = n - 2 + 1 by omega, pow_succ']; ring⟩

/-- Norm formula: for `2 ≤ n` and any odd integer `j`,
`Algebra.norm ℚ (1 - twoPowZeta n ^ j) = 2`. -/
theorem norm_one_sub_twoPowZeta_pow_odd {n : ℕ} (hn : 2 ≤ n) {j : ℤ} (hj : Odd j) :
    Algebra.norm ℚ (1 - twoPowZeta n ^ j) = 2 := by
  obtain ⟨r, _, hmod⟩ := exists_nat_modEq n j
  have hrcop : Nat.Coprime r (2 ^ n) := ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
    (Nat.not_even_iff_odd.mpr (odd_of_modEq (by omega) hj hmod))
      (even_iff_two_dvd.mpr h2)).symm).pow_right n
  rw [show twoPowZeta n ^ j = twoPowZeta n ^ r by rw [← zpow_natCast]; exact zeta_modEq hmod,
    show Algebra.norm ℚ (1 - twoPowZeta n ^ r) = Algebra.norm ℚ (twoPowZeta n ^ r - 1) by
      rw [show (1 : K2(n)) - twoPowZeta n ^ r = algebraMap ℚ _ (-1) * (twoPowZeta n ^ r - 1) by
        simp, map_mul, Algebra.norm_algebraMap, (finrank_even hn).neg_one_pow, one_mul]]
  exact ((twoPowZeta_spec n).pow_of_coprime r hrcop).norm_sub_one_two hn
    (Polynomial.cyclotomic.irreducible_rat (Nat.two_pow_pos n))

private lemma norm_zeta_eq_one {n : ℕ} (hn : 2 ≤ n) : Algebra.norm ℚ (twoPowZeta n) = 1 := by
  have hnorm := congrArg (Algebra.norm ℚ) (show (1 - twoPowZeta n ^ (1 : ℤ)) =
      algebraMap ℚ _ (-1) * twoPowZeta n * (1 - twoPowZeta n ^ (-1 : ℤ)) by
    simp only [map_neg, map_one, zpow_one, zpow_neg, neg_mul, one_mul, mul_sub, mul_one]
    rw [mul_inv_cancel₀ (twoPowZeta_ne_zero n)]; ring)
  rw [map_mul, map_mul, Algebra.norm_algebraMap, (finrank_even hn).neg_one_pow, one_mul,
    norm_one_sub_twoPowZeta_pow_odd hn odd_one,
    norm_one_sub_twoPowZeta_pow_odd hn (by decide : Odd (-1 : ℤ))] at hnorm; linarith

/-! ### 2. Canonical Circular Units `d_j(n)` and `β_l(n)` in `(𝓞 K⁺)ˣ` and `(𝓞 K)ˣ` -/

/-- For `1 ≤ n` and any odd `j : ℤ`, `twoPowD n j` is a unit of
`𝓞 (realCyclotomicFieldTwoPow n)`. -/
theorem isUnit_twoPowD_of_odd {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : Odd j) : IsUnit (twoPowD n j) := by
  by_cases hn2 : 2 ≤ n
  · have hfac := congrArg (Algebra.norm ℚ) (one_sub_twoPowZeta_zpow_three_mul n j)
    rw [map_mul, map_mul, norm_one_sub_twoPowZeta_pow_odd hn2 ((by decide : Odd (3 : ℤ)).mul hj),
      norm_one_sub_twoPowZeta_pow_odd hn2 hj] at hfac
    have hNz : Algebra.norm ℚ (twoPowZeta n ^ j) = 1 := by
      have h1 : Units.map (Algebra.norm ℚ) (twoPowFieldZetaUnit n ^ j) = 1 := by
        rw [map_zpow, show Units.map (Algebra.norm ℚ) (twoPowFieldZetaUnit n) = 1 from
          Units.ext (norm_zeta_eq_one hn2), one_zpow]
      simpa only [Units.coe_map, Units.val_zpow_eq_zpow_val, coe_twoPowFieldZetaUnit,
        Units.val_one] using congrArg Units.val h1
    have htower : Algebra.norm ℚ (((twoPowD n j : Kp(n)) : K2(n))) =
        Algebra.norm ℚ (twoPowD n j : Kp(n)) ^ 2 := by
      change Algebra.norm ℚ (algebraMap (Kp(n)) (K2(n)) (twoPowD n j : Kp(n))) = _
      rw [← Algebra.norm_norm (R := ℚ) (S := Kp(n)), Algebra.norm_algebraMap,
        finrank_over_realCyclotomicFieldTwoPow n hn2, map_pow]
    have hNint : (NumberField.RingOfIntegers.norm ℚ (twoPowD n j) : ℚ) ^ 2 = 1 := by
      rw [RingOfIntegers.coe_norm, ← htower]; rw [hNz, one_mul] at hfac; linarith
    exact NumberField.isUnit_iff_norm.mpr (by rcases sq_eq_one_iff.mp hNint with h | h <;> simp [h])
  · obtain rfl : n = 1 := by omega
    obtain ⟨m, rfl⟩ := hj
    have hd : twoPowD 1 (2 * m + 1) = -1 := by
      rw [twoPowD_eq_of_modEq (show 2 * m + 1 ≡ 1 [ZMOD (2 : ℤ) ^ 1] from
        Int.modEq_iff_dvd.mpr ⟨-m, by ring⟩)]
      simpa using twoPowD_half (n := 1) le_rfl
    exact hd ▸ isUnit_one.neg

/-- For `1 ≤ n` and odd `j : ℤ`, `twoPowDUnit n hn j hj` is `d_j(n) = 1 + α_n^j + α_n^{-j}`
in `(𝓞 (realCyclotomicFieldTwoPow n))ˣ`. -/
noncomputable def twoPowDUnit (n : ℕ) (hn : 1 ≤ n) (j : ℤ) (hj : Odd j) : (𝓞 (Kp(n)))ˣ :=
  (isUnit_twoPowD_of_odd hn hj).unit

@[simp, grind =] theorem val_twoPowDUnit (n : ℕ) (hn : 1 ≤ n) (j : ℤ) (hj : Odd j) :
    (twoPowDUnit n hn j hj : 𝓞 (Kp(n))) = twoPowD n j :=
  IsUnit.unit_spec (isUnit_twoPowD_of_odd hn hj)

/-- Sharpness witness for `n = 0`: `twoPowD 0 1 = 3` is not a unit in `𝓞 K_0⁺`. -/
theorem not_isUnit_twoPowD_zero_one : ¬ IsUnit (twoPowD 0 1) := by
  have hd : twoPowD 0 1 = 3 := NumberField.RingOfIntegers.coe_injective <| Subtype.ext <| by
    change ((twoPowD 0 1 : Kp(0)) : K2(0)) = algebraMap (𝓞 (Kp(0))) (K2(0)) 3
    rw [coe_twoPowD, map_ofNat, twoPowZeta_zero]; norm_num
  rw [hd, NumberField.isUnit_iff_norm]
  have hfin : Module.finrank ℚ (Kp(0)) = 1 := by
    have hmul := Module.finrank_mul_finrank ℚ (Kp(0)) (K2(0))
    rw [finrank_twoPowCyclotomic_zero] at hmul; exact (mul_eq_one.mp hmul).1
  have hN : (NumberField.RingOfIntegers.norm ℚ (3 : 𝓞 (Kp(0))) : ℚ) = 3 := by
    rw [RingOfIntegers.coe_norm, show ((3 : 𝓞 (Kp(0))) : Kp(0)) = algebraMap ℚ _ 3 from rfl,
      Algebra.norm_algebraMap, hfin, pow_one]
  intro h; have hq : |(NumberField.RingOfIntegers.norm ℚ (3 : 𝓞 (Kp(0))) : ℚ)| = 1 := by
    exact_mod_cast h
  rw [hN] at hq; norm_num at hq

/-- The canonical circular unit `β_l(n) = α_n^{3^l} * d_{3^l}(n)` in `(𝓞 K)ˣ` for `1 ≤ n`. -/
noncomputable def twoPowBetaUnit (n : ℕ) (hn : 1 ≤ n) (l : ℕ) : (𝓞 (K2(n)))ˣ :=
  twoPowZetaUnit n ^ (3 ^ l) * ιR(n) (twoPowDUnit n hn ((3 : ℤ) ^ l) (odd_three_pow l))

/-- Decomposition `β_l(n) = α_n^{3^l} * d_{3^l}(n)` in `(𝓞 K)ˣ`. -/
theorem twoPowBetaUnit_eq_zeta_mul_dUnit (n : ℕ) (hn : 1 ≤ n) (l : ℕ) :
    twoPowBetaUnit n hn l = twoPowZetaUnit n ^ (3 ^ l) *
      ιR(n) (twoPowDUnit n hn ((3 : ℤ) ^ l) ((by decide : Odd (3 : ℤ)).pow)) := by rfl

@[simp] theorem coe_twoPowBetaUnit (n : ℕ) (hn : 1 ≤ n) (l : ℕ) :
    ((twoPowBetaUnit n hn l : 𝓞 (K2(n))) : K2(n)) =
      1 + twoPowZeta n ^ (3 ^ l) + twoPowZeta n ^ (2 * 3 ^ l) := by
  rw [twoPowBetaUnit_eq_zeta_mul_dUnit]
  change (twoPowZeta n) ^ (3 ^ l) * (((twoPowDUnit n hn ((3 : ℤ) ^ l) _ : 𝓞 (Kp(n))) : Kp(n)) :
    K2(n)) = _
  rw [val_twoPowDUnit, coe_twoPowD, show ((3 : ℤ) ^ l) = ((3 ^ l : ℕ) : ℤ) by push_cast; rfl]
  have hz := twoPowZeta_ne_zero n
  have h1 : twoPowZeta n ^ (3 ^ l) * twoPowZeta n ^ (-((3 ^ l : ℕ) : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hz]; simp
  have h2 : twoPowZeta n ^ (3 ^ l) * twoPowZeta n ^ ((3 ^ l : ℕ) : ℤ) =
      twoPowZeta n ^ (2 * 3 ^ l) := by
    rw [← zpow_natCast, ← zpow_add₀ hz, show ((3 ^ l : ℕ) : ℤ) + ((3 ^ l : ℕ) : ℤ) =
      ((2 * 3 ^ l : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  linear_combination h1 + h2

private lemma map_beta_eq_div (n : ℕ) (hn : 1 ≤ n) (l : ℕ) :
    ιK(n) (twoPowBetaUnit n hn l) =
      threePowDiffUnit n hn (l + 1) * (threePowDiffUnit n hn l)⁻¹ := Units.ext <| by
  change ((twoPowBetaUnit n hn l : 𝓞 (K2(n))) : K2(n)) = _
  rw [coe_twoPowBetaUnit, Units.val_mul, Units.val_inv_eq_inv_val, coe_threePowDiffUnit,
    coe_threePowDiffUnit, eq_mul_inv_iff_mul_eq₀ (one_sub_twoPowZeta_pow_three_pow_ne_zero hn l),
    pow_succ', pow_mul]; ring

/-- Membership `β_l(n) ∈ K(α_n)` for all `1 ≤ n` and `l : ℕ`. -/
theorem twoPowBetaUnit_mem_twoPowCircularUnitSubgroup {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    twoPowBetaUnit n hn l ∈ twoPowCircularUnitSubgroup n := by
  have hmem (k : ℕ) : threePowDiffUnit n hn k ∈ twoPowCircularDiffSubgroup n := by
    convert one_sub_zpow_mem_diff (not_two_pow_dvd_odd hn (odd_three_pow k)) using 1
    ext; simp only [coe_threePowDiffUnit, Units.val_mk0, ← zpow_natCast, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [mem_twoPowCircularUnitSubgroup_iff, map_beta_eq_div]
  exact (twoPowCircularDiffSubgroup n).mul_mem (hmem (l + 1))
    ((twoPowCircularDiffSubgroup n).inv_mem (hmem l))

/-- Telescoping product identity: for `3 ≤ n`,
`∏ l : Fin (2 ^ (n - 2)), β_l(n) = 1`. -/
theorem prod_twoPowBetaUnit_eq_one {n : ℕ} (hn : 3 ≤ n) :
    ∏ l : Fin (2 ^ (n - 2)), twoPowBetaUnit n (by omega) l = 1 := by
  apply Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 (K2(n))) (K2(n)))
  rw [map_prod, map_one]
  simp_rw [map_beta_eq_div, ← div_eq_mul_inv, Fin.prod_univ_eq_prod_range
    (fun l ↦ threePowDiffUnit n (by omega) (l + 1) / threePowDiffUnit n (by omega) l)]
  rw [Finset.prod_range_div (fun l ↦ threePowDiffUnit n (by omega) l) (2 ^ (n - 2))]
  have hper : threePowDiffUnit n (by omega) (2 ^ (n - 2)) = threePowDiffUnit n (by omega) 0 := by
    ext; simp only [coe_threePowDiffUnit]
    have hcoe := congrArg (fun x : (ZMod (2 ^ n))ˣ ↦ (x : ZMod (2 ^ n)))
      (show (unitThreeTwoPow n) ^ (2 ^ (n - 2)) = 1 by
        rw [← orderOf_unitThreeTwoPow n hn, pow_orderOf_eq_one])
    simp only [Units.val_pow_eq_pow_val, coe_unitThreeTwoPow, Units.val_one] at hcoe
    have h3 : ((3 ^ (2 ^ (n - 2)) : ℕ) : ℤ) ≡ ((3 ^ 0 : ℕ) : ℤ) [ZMOD (2 : ℤ) ^ n] :=
      (ZMod.intCast_eq_intCast_iff _ _ (2 ^ n)).mp (by push_cast; simpa using hcoe)
    rw [← zpow_natCast, ← zpow_natCast, zeta_modEq h3]
  rw [hper, div_self']

private lemma exists_div_prod_of_sum_eq_zero {G : Type*} [CommGroup G] (u : ℕ → G) :
    ∀ (N : ℕ) (e : Fin N → ℤ), ∑ i : Fin N, e i = 0 →
      ∃ f : Fin N → ℤ, ∏ j : Fin N, (u (j + 1) * (u j)⁻¹) ^ f j = ∏ i : Fin N, u i ^ e i
  | 0, _, _ => ⟨0, by simp⟩
  | 1, e, hsum => ⟨0, by simp [show e 0 = 0 by simpa using hsum]⟩
  | m + 2, e, hsum => by
    let c : ℤ := e (Fin.last (m + 1))
    let e' : Fin (m + 1) → ℤ := fun i ↦ e i.castSucc + if i = Fin.last m then c else 0
    have hsum' : ∑ i : Fin (m + 1), e' i = 0 := by
      simp only [e', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rwa [Fin.sum_univ_castSucc] at hsum
    obtain ⟨f', hf'⟩ := exists_div_prod_of_sum_eq_zero u (m + 1) e' hsum'
    refine ⟨Fin.snoc (fun i : Fin (m + 1) ↦ f' i + if i = Fin.last m then c else 0) 0, ?_⟩
    have hδ (g : Fin (m + 1) → G) :
        ∏ i : Fin (m + 1), g i ^ (if i = Fin.last m then c else 0) = g (Fin.last m) ^ c :=
      (Finset.prod_eq_single (Fin.last m) (fun _ _ hi ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last, zpow_zero, mul_one, Fin.snoc_castSucc, Fin.val_castSucc, zpow_add,
      Finset.prod_mul_distrib, hδ, Fin.val_last]
    rw [hf']
    simp only [e', zpow_add, Finset.prod_mul_distrib, hδ, Fin.val_last, mul_zpow, inv_zpow]
    rw [mul_assoc, mul_left_comm (u m ^ c), mul_inv_cancel, mul_one]
    symm; rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rfl

/-- Zero-sum exponent criterion: for `2 ≤ n`,
`α_n^r * ∏ (1 - α_n^{3^l})^{e_l} ∈ K(α_n) ↔ ∑ e_l = 0`. -/
theorem zpow_mul_threePowProd_mem_twoPowCircularUnitSubgroup_iff {n : ℕ} (hn : 2 ≤ n)
    (r : ℤ) (e : Fin (2 ^ (n - 2)) → ℤ) :
    (∃ u ∈ twoPowCircularUnitSubgroup n,
      ιK(n) u = twoPowFieldZetaUnit n ^ r *
        ∏ l : Fin (2 ^ (n - 2)), threePowDiffUnit n (by omega) l ^ (e l)) ↔
      ∑ l : Fin (2 ^ (n - 2)), e l = 0 := by
  let μ : (K2(n))ˣ :=
    twoPowFieldZetaUnit n ^ r * ∏ l : Fin (2 ^ (n - 2)), threePowDiffUnit n (by omega) l ^ (e l)
  have hnorm_μ : Algebra.norm ℚ (μ : K2(n)) = (2 : ℚ) ^ (∑ l : Fin (2 ^ (n - 2)), e l) := by
    let N : (K2(n))ˣ →* ℚˣ := Units.map (Algebra.norm ℚ)
    have hNz : N (twoPowFieldZetaUnit n) = 1 := Units.ext (norm_zeta_eq_one hn)
    have hN3 (l : Fin (2 ^ (n - 2))) : (N (threePowDiffUnit n (by omega) l) : ℚ) = 2 := by
      change Algebra.norm ℚ (1 - twoPowZeta n ^ (3 ^ (l : ℕ))) = 2
      rw [← zpow_natCast, show ((3 ^ (l : ℕ) : ℕ) : ℤ) = (3 : ℤ) ^ (l : ℕ) by push_cast; rfl]
      exact norm_one_sub_twoPowZeta_pow_odd hn (odd_three_pow (l : ℕ))
    have h2prod : ∀ s : Finset (Fin (2 ^ (n - 2))),
        ∏ l ∈ s, (2 : ℚ) ^ e l = (2 : ℚ) ^ (∑ l ∈ s, e l) := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num)]
    have hNμ : (N μ : ℚ) = (2 : ℚ) ^ (∑ l : Fin (2 ^ (n - 2)), e l) := by
      dsimp only [μ]; rw [map_mul, map_zpow, hNz, one_zpow, one_mul, map_prod,
        ← Units.coeHom_apply, map_prod]
      simp_rw [Units.coeHom_apply, map_zpow, Units.val_zpow_eq_zpow_val, hN3]
      exact h2prod Finset.univ
    simpa [N] using hNμ
  constructor
  · rintro ⟨u, _, hu⟩
    have huN : |(NumberField.RingOfIntegers.norm ℚ (u : 𝓞 (K2(n))) : ℚ)| = 1 := by
      exact_mod_cast NumberField.isUnit_iff_norm.mp u.isUnit
    have hval : Algebra.norm ℚ (μ : K2(n)) = (NumberField.RingOfIntegers.norm ℚ (u : 𝓞 (K2(n))) :
      ℚ) := by
      rw [RingOfIntegers.coe_norm]; exact congrArg (Algebra.norm ℚ) (congrArg Units.val hu.symm)
    have hnorm_one : (2 : ℚ) ^ (∑ l : Fin (2 ^ (n - 2)), e l) = 1 := by
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (∑ l, e l) := by positivity
      rw [← abs_of_pos hpos, ← hnorm_μ, hval, huN]
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := zpow_lt_one_of_neg₀ (by norm_num : (1 : ℚ) < 2) hlt; linarith
    · have := one_lt_zpow₀ (by norm_num : (1 : ℚ) < 2) hgt; linarith
  · intro hsum
    obtain ⟨f, hf⟩ := exists_div_prod_of_sum_eq_zero (threePowDiffUnit n (by omega)) _ e hsum
    refine ⟨twoPowZetaUnit n ^ r * ∏ j : Fin (2 ^ (n - 2)), twoPowBetaUnit n (by omega) j ^ (f j),
      (twoPowCircularUnitSubgroup n).mul_mem
        ((twoPowCircularUnitSubgroup n).zpow_mem
          (twoPowZetaUnit_mem_twoPowCircularUnitSubgroup hn) r)
        ((twoPowCircularUnitSubgroup n).prod_mem fun j _ ↦ (twoPowCircularUnitSubgroup n).zpow_mem
          (twoPowBetaUnit_mem_twoPowCircularUnitSubgroup (by omega) j) (f j)),
      by rw [map_mul, map_zpow, map_prod]; simp_rw [map_zpow, map_beta_eq_div]; rw [hf]; rfl⟩

/-- Generation of `K(α_n)` by `α_n` and `{β_l | 0 ≤ l < 2^{n-2}}`. -/
theorem twoPowCircularUnitSubgroup_eq_zpowers_sup_beta {n : ℕ} (hn : 2 ≤ n) :
    twoPowCircularUnitSubgroup n = Subgroup.zpowers (twoPowZetaUnit n) ⊔
      Subgroup.closure (Set.range fun l : Fin (2 ^ (n - 2)) ↦ twoPowBetaUnit n (by omega) l) := by
  refine le_antisymm ?_ (sup_le (Subgroup.zpowers_le.mpr
    (twoPowZetaUnit_mem_twoPowCircularUnitSubgroup hn)) (by
      rw [Subgroup.closure_le]; rintro _ ⟨l, rfl⟩
      exact twoPowBetaUnit_mem_twoPowCircularUnitSubgroup (by omega) l))
  intro u hu; obtain ⟨k, _, e, hμ⟩ := exists_eq_pow_mul_threePowProd_of_mem hn hu
  have hsum := (zpow_mul_threePowProd_mem_twoPowCircularUnitSubgroup_iff hn k e).mp
    ⟨u, hu, by simpa using hμ⟩
  obtain ⟨f, hf⟩ := exists_div_prod_of_sum_eq_zero (threePowDiffUnit n (by omega)) _ e hsum
  have hu_eq : u = twoPowZetaUnit n ^ k *
      ∏ j : Fin (2 ^ (n - 2)), twoPowBetaUnit n (by omega) j ^ (f j) :=
    Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 (K2(n))) (K2(n)))
      (by rw [map_mul, map_pow, map_prod]; simp_rw [map_zpow, map_beta_eq_div]; rw [hf]; exact hμ)
  exact hu_eq ▸ Subgroup.mul_mem_sup (Subgroup.npow_mem_zpowers _ k)
    (Subgroup.prod_mem _ fun j _ ↦
      Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self j)) _)

/-- Punctured `β`-generation of `K(α_n)`: for `3 ≤ n` and any
`j : Fin (2 ^ (n - 2))`, omitting `β_j` leaves `K(α_n)` unchanged. -/
theorem twoPowCircularUnitSubgroup_eq_zpowers_sup_betaPunctured {n : ℕ} (hn : 3 ≤ n)
    (j : Fin (2 ^ (n - 2))) :
    twoPowCircularUnitSubgroup n = Subgroup.zpowers (twoPowZetaUnit n) ⊔
      Subgroup.closure
        {u | ∃ l : Fin (2 ^ (n - 2)), l ≠ j ∧ u = twoPowBetaUnit n (by omega) l} := by
  rw [twoPowCircularUnitSubgroup_eq_zpowers_sup_beta (by omega)]; congr 1
  refine le_antisymm ?_ (Subgroup.closure_mono fun _ ⟨l, _, hu⟩ ↦ ⟨l, hu.symm⟩)
  rw [Subgroup.closure_le]; rintro _ ⟨l, rfl⟩
  by_cases hlj : l = j
  · subst hlj; have hprod := prod_twoPowBetaUnit_eq_one hn
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)] at hprod
    dsimp only; rw [eq_inv_of_mul_eq_one_left hprod]
    exact Subgroup.inv_mem _ (Subgroup.prod_mem _ fun i hi ↦
      Subgroup.subset_closure ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩)
  · exact Subgroup.subset_closure ⟨l, hlj, rfl⟩

/-! ### 3. Real Circular Subgroup `D(n)` and Identification with `C_n⁺` -/

/-- Index type `Fin (2 ^ (n - 2) - 1)` for the real circular generators `d_{2l+1}(n)`. -/
abbrev circularDIdx (n : ℕ) : Type := Fin (2 ^ (n - 2) - 1)

/-- The `l`-th odd-indexed real circular generator `d_{2l+1}(n)` in `(𝓞 K⁺)ˣ` for `1 ≤ n`. -/
noncomputable def twoPowDOddUnit (n : ℕ) (hn : 1 ≤ n) (l : circularDIdx n) : (𝓞 (Kp(n)))ˣ :=
  twoPowDUnit n hn (2 * (l : ℤ) + 1) ⟨l, rfl⟩

@[simp, grind =] theorem val_twoPowDOddUnit (n : ℕ) (hn : 1 ≤ n) (l : circularDIdx n) :
    (twoPowDOddUnit n hn l : 𝓞 (Kp(n))) = twoPowD n (2 * (l : ℤ) + 1) :=
  val_twoPowDUnit n hn (2 * (l : ℤ) + 1) ⟨l, rfl⟩

/-- The real circular unit subgroup `D(n) = ⟨d_{2l+1}(n) | 0 ≤ l < 2^{n-2} - 1⟩`. -/
noncomputable def realCircularDSubgroup (n : ℕ) (hn : 1 ≤ n) : Subgroup (𝓞 (Kp(n)))ˣ :=
  Subgroup.closure (Set.range (twoPowDOddUnit n hn))

lemma realCircularDSubgroup_def (n : ℕ) (hn : 1 ≤ n) :
    realCircularDSubgroup n hn = Subgroup.closure (Set.range (twoPowDOddUnit n hn)) := by rfl

/-- Evaluation homomorphism `(circularDIdx n → Multiplicative ℤ) →* (𝓞 K⁺)ˣ`. -/
noncomputable def circularDRealUnitHom (n : ℕ) (hn : 1 ≤ n) :
    (circularDIdx n → Multiplicative ℤ) →* (𝓞 (Kp(n)))ˣ :=
  Subgroup.evalPiZPow (twoPowDOddUnit n hn)

lemma circularDRealUnitHom_def (n : ℕ) (hn : 1 ≤ n) :
    circularDRealUnitHom n hn = Subgroup.evalPiZPow (twoPowDOddUnit n hn) := by rfl

@[simp, grind =] theorem circularDRealUnitHom_apply (n : ℕ) (hn : 1 ≤ n)
    (e : circularDIdx n → Multiplicative ℤ) :
    circularDRealUnitHom n hn e = ∏ l : circularDIdx n, twoPowDOddUnit n hn l ^ (e l).toAdd := by
  rw [circularDRealUnitHom_def, Subgroup.evalPiZPow_apply]

/-- The range of `circularDRealUnitHom n hn` is `realCircularDSubgroup n hn`. -/
theorem range_circularDRealUnitHom (n : ℕ) (hn : 1 ≤ n) :
    (circularDRealUnitHom n hn).range = realCircularDSubgroup n hn := by
  rw [circularDRealUnitHom_def, Subgroup.range_evalPiZPow_eq_iSup_zpowers,
    realCircularDSubgroup_def]
  refine le_antisymm (iSup_le fun l ↦ Subgroup.zpowers_le.mpr (Subgroup.subset_closure ⟨l, rfl⟩)) ?_
  rw [Subgroup.closure_le]; rintro _ ⟨l, rfl⟩
  exact Subgroup.mem_iSup_of_mem l (Subgroup.mem_zpowers _)

private lemma dUnit_modEq {n : ℕ} (hn : 1 ≤ n) {j₁ j₂ : ℤ}
    (hj₁ : Odd j₁) (hj₂ : Odd j₂) (h : j₁ ≡ j₂ [ZMOD (2 : ℤ) ^ n]) :
    twoPowDUnit n hn j₁ hj₁ = twoPowDUnit n hn j₂ hj₂ := Units.ext (by simp [twoPowD_eq_of_modEq h])

private lemma map_dUnit_eq_zpow_mul_beta {n : ℕ} (hn : 3 ≤ n) (l : Fin (2 ^ (n - 2))) :
    ιR(n) (twoPowDUnit n (by omega) (2 * (l : ℤ) + 1) ⟨l, rfl⟩) =
      twoPowZetaUnit n ^ (-((3 ^ ((gaussOddThreeEquiv hn l : ℕ)) : ℕ) : ℤ)) *
        twoPowBetaUnit n (by omega) (gaussOddThreeEquiv hn l) := by
  have hcongr : ((2 * (l : ℤ) + 1 : ℤ) : ZMod (2 ^ n)) =
      ((unitThreeTwoPowSignHom hn l).val.1 : ZMod (2 ^ n)) *
        (3 ^ ((gaussOddThreeEquiv hn l : ℕ)) : ZMod (2 ^ n)) :=
            (unitThreeTwoPowSignHom hn l).property.2
  have hd_eq : twoPowDUnit n (by omega) (2 * (l : ℤ) + 1) ⟨l, rfl⟩ =
      twoPowDUnit n (by omega) ((3 : ℤ) ^ ((gaussOddThreeEquiv hn l : ℕ)))
        (odd_three_pow (gaussOddThreeEquiv hn l)) := by
    rcases (unitThreeTwoPowSignHom hn l).property.1 with h1 | hm1
    · refine dUnit_modEq (by omega) ⟨l, rfl⟩ _ ((ZMod.intCast_eq_intCast_iff _ _ (2 ^ n)).mp ?_)
      rw [h1] at hcongr; simpa using hcongr
    · rw [← show twoPowDUnit n (by omega) (-((3 : ℤ) ^ ((gaussOddThreeEquiv hn l : ℕ))))
          (odd_three_pow _).neg = twoPowDUnit n (by omega)
            ((3 : ℤ) ^ ((gaussOddThreeEquiv hn l : ℕ))) (odd_three_pow _) from Units.ext (by simp)]
      refine dUnit_modEq (by omega) ⟨l, rfl⟩ (odd_three_pow _).neg
        ((ZMod.intCast_eq_intCast_iff _ _ (2 ^ n)).mp ?_)
      rw [hm1] at hcongr; simpa using hcongr
  rw [hd_eq, twoPowBetaUnit_eq_zeta_mul_dUnit, ← mul_assoc, ← zpow_natCast, ← zpow_add,
    neg_add_cancel, zpow_zero, one_mul]

/-- Generation of `K(α_n)` by `α_n` and `D(n)`: for `3 ≤ n`,
`K(α_n) = ⟨α_n⟩ ⊔ D(n)`. -/
theorem twoPowCircularUnitSubgroup_eq_zpowers_sup_map_realCircularDSubgroup
    {n : ℕ} (hn : 3 ≤ n) :
    twoPowCircularUnitSubgroup n =
      Subgroup.zpowers (twoPowZetaUnit n) ⊔ (realCircularDSubgroup n (by omega)).map ιR(n) := by
  let lastIdx : Fin (2 ^ (n - 2)) := ⟨2 ^ (n - 2) - 1, by have := Nat.two_pow_pos (n - 2); omega⟩
  let j₀ : Fin (2 ^ (n - 2)) := gaussOddThreeEquiv hn lastIdx
  rw [twoPowCircularUnitSubgroup_eq_zpowers_sup_betaPunctured hn j₀]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rw [Subgroup.closure_le]; rintro _ ⟨k, hkj, rfl⟩
    let lf := (gaussOddThreeEquiv hn).symm k
    have hlt : (lf : ℕ) < 2 ^ (n - 2) - 1 := by
      have := lf.isLt
      have hne : (lf : ℕ) ≠ 2 ^ (n - 2) - 1 := fun h ↦ hkj (by
        have := congrArg (gaussOddThreeEquiv hn) (Fin.ext h : lf = lastIdx)
        rwa [Equiv.apply_symm_apply] at this)
      omega
    have hrel := map_dUnit_eq_zpow_mul_beta hn lf; rw [Equiv.apply_symm_apply] at hrel
    have hβ : twoPowBetaUnit n (by omega) k = twoPowZetaUnit n ^ ((3 ^ (k : ℕ) : ℕ) : ℤ) *
        ιR(n) (twoPowDOddUnit n (by omega) ⟨lf, hlt⟩) := by
      change _ = _ * ιR(n) (twoPowDUnit n (by omega) (2 * (lf : ℤ) + 1) ⟨lf, rfl⟩)
      rw [hrel, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
    exact hβ ▸ Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers _ _)
      (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨⟨lf, hlt⟩, rfl⟩))
  · rw [Subgroup.map_le_iff_le_comap, realCircularDSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨l, rfl⟩; let lf : Fin (2 ^ (n - 2)) := ⟨l, by have := l.isLt; omega⟩
    have hne : gaussOddThreeEquiv hn lf ≠ j₀ := fun h ↦ by
      have := congrArg Fin.val ((gaussOddThreeEquiv hn).injective h)
      dsimp [lf, lastIdx] at this; have := l.isLt; omega
    rw [SetLike.mem_coe, Subgroup.mem_comap, show twoPowDOddUnit n (by omega) l =
      twoPowDUnit n (by omega) (2 * (lf : ℤ) + 1) ⟨lf, rfl⟩ from rfl,
      map_dUnit_eq_zpow_mul_beta hn lf]
    exact Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers _ _)
      (Subgroup.subset_closure ⟨gaussOddThreeEquiv hn lf, hne, rfl⟩)

private lemma realUnit_pm_one_of_map_eq_zeta_zpow {n : ℕ} {k : ℤ} {u : (𝓞 (Kp(n)))ˣ}
    (h : ιR(n) u = twoPowZetaUnit n ^ k) : u = 1 ∨ u = -1 := by
  have hcoe : (((u : 𝓞 (Kp(n))) : Kp(n)) : K2(n)) = twoPowZeta n ^ k :=
    (congrArg (fun x : (𝓞 (K2(n)))ˣ ↦ ((x : 𝓞 (K2(n))) : K2(n))) h).trans <|
      (congrArg Units.val (map_zpow ιK(n) (twoPowZetaUnit n) k)).trans
        (by rw [Units.val_zpow_eq_zpow_val]; rfl)
  have hconj := (mem_realCyclotomicFieldTwoPow_iff n _).mp (hcoe ▸ u.val.val.property)
  rw [map_zpow₀, twoPowComplexConj_zeta, inv_zpow, ← zpow_neg] at hconj
  have hsq : (twoPowZeta n ^ k) ^ 2 = 1 := by
    calc (twoPowZeta n ^ k) ^ 2 = twoPowZeta n ^ (-k) * twoPowZeta n ^ k := by rw [sq, hconj]
      _ = 1 := by rw [← zpow_add₀ (twoPowZeta_ne_zero n), neg_add_cancel, zpow_zero]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact Or.inl <| Units.ext <| NumberField.RingOfIntegers.coe_injective <|
      Subtype.ext (hcoe.trans h1)
  · exact Or.inr <| Units.ext <| NumberField.RingOfIntegers.coe_injective <|
      Subtype.ext (by simpa using hcoe.trans hm1)

private lemma dUnit_mem_realCyc {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : Odd j) :
    twoPowDUnit n hn j hj ∈ realCyclotomicUnitSubgroup n := by
  obtain ⟨r, hr_lt, hmod_r⟩ := exists_nat_modEq n j
  have hr_odd : Odd r := odd_of_modEq hn hj hmod_r
  have hr_int : Odd (r : ℤ) := by obtain ⟨m, hm⟩ := hr_odd; exact ⟨m, by exact_mod_cast hm⟩
  let a : (ZMod (2 ^ n))ˣ := ZMod.unitOfCoprime r (((Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
    (Nat.not_even_iff_odd.mpr hr_odd) (even_iff_two_dvd.mpr h2)).symm).pow_right n)
  let b : (ZMod (2 ^ n))ˣ := unitThreeTwoPow n * a
  let v := realCyclotomicUnitTwoPow n b * (realCyclotomicUnitTwoPow n a)⁻¹
  have hv : v ∈ realCyclotomicUnitSubgroup n := (realCyclotomicUnitSubgroup n).mul_mem
    (realCyclotomicUnitTwoPow_mem_realCyclotomicUnitSubgroup n b)
    ((realCyclotomicUnitSubgroup n).inv_mem
      (realCyclotomicUnitTwoPow_mem_realCyclotomicUnitSubgroup n a))
  rw [dUnit_modEq hn hj hr_int hmod_r]; set mb := (b : ZMod (2 ^ n)).val
  have hmb : (mb : ℤ) ≡ 3 * (r : ℤ) [ZMOD (2 : ℤ) ^ n] :=
    (ZMod.intCast_eq_intCast_iff _ _ (2 ^ n)).mp
      (by simp [mb, b, a, ZMod.coe_unitOfCoprime, coe_unitThreeTwoPow])
  obtain ⟨q, hq⟩ : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ (((mb / 2 : ℕ) : ℤ) - ((r / 2 : ℕ) : ℤ) - r) := by
    have hdvd := hmb.symm.dvd
    have hmb_odd : 2 * (mb / 2) + 1 = mb := by
      have : ¬ 2 ∣ mb := fun h2 ↦ absurd ((ZMod.val_coe_unit_coprime b).gcd_eq_one ▸
        Nat.dvd_gcd h2 (dvd_pow_self 2 (by omega))) (by decide)
      omega
    have hpow2 : (2 : ℤ) ^ n = 2 * ((2 ^ (n - 1) : ℕ) : ℤ) := by
      exact_mod_cast (show 2 ^ n = 2 * 2 ^ (n - 1) by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn])
    have hr_odd' : 2 * (r / 2) + 1 = r := by obtain ⟨m, hm⟩ := hr_odd; omega
    rw [show (mb : ℤ) - 3 * r = 2 * (((mb / 2 : ℕ) : ℤ) - ((r / 2 : ℕ) : ℤ) - r) by
      have : (2 : ℤ) * (mb / 2 : ℕ) + 1 = mb := by exact_mod_cast hmb_odd
      have : (2 : ℤ) * (r / 2 : ℕ) + 1 = r := by exact_mod_cast hr_odd'
      linarith, hpow2] at hdvd
    exact (Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hdvd
  have hrel : (((twoPowDUnit n hn (r : ℤ) hr_int * realCyclotomicUnitTwoPow n a : (𝓞 (Kp(n)))ˣ) :
      𝓞 (Kp(n))) : K2(n)) = (-1 : K2(n)) ^ q * (((realCyclotomicUnitTwoPow n b : 𝓞 (Kp(n))) :
        Kp(n)) : K2(n)) := by
    apply mul_right_cancel₀ (show (1 : K2(n)) - twoPowZeta n ≠ 0 by
      simpa using one_sub_pow_ne_zero one_pos (one_lt_pow₀ (by decide) (by omega)))
    have ha_mul := realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta hn a
    rw [show (a : ZMod (2 ^ n)).val = r by
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]] at ha_mul
    have hz := twoPowZeta_ne_zero n
    have hshift : (twoPowZeta n)⁻¹ ^ (r / 2) =
        (-1 : K2(n)) ^ q * (twoPowZeta n)⁻¹ ^ (mb / 2) * twoPowZeta n ^ r := by
      rw [inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg,
        mul_assoc, ← zpow_add₀ hz, show -((r / 2 : ℕ) : ℤ) =
          ((2 ^ (n - 1) : ℕ) : ℤ) * q + (-((mb / 2 : ℕ) : ℤ) + r) by linarith,
        zpow_add₀ hz, zpow_mul, zpow_natCast, twoPowZeta_pow_half n hn]
    have hL : (((twoPowDUnit n hn (r : ℤ) hr_int * realCyclotomicUnitTwoPow n a : (𝓞 (Kp(n)))ˣ) :
        𝓞 (Kp(n))) : K2(n)) * (1 - twoPowZeta n) =
        (((twoPowD n (r : ℤ) : Kp(n)) : K2(n))) *
          ((twoPowZeta n)⁻¹ ^ (r / 2) * (1 - twoPowZeta n ^ r)) := by
      push_cast [val_twoPowDUnit]; rw [mul_assoc, ha_mul]
    rw [hL, mul_assoc, realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta hn b,
      show twoPowZeta n ^ mb = twoPowZeta n ^ (3 * (r : ℤ)) by
        rw [← zpow_natCast]; exact zeta_modEq hmb,
      one_sub_twoPowZeta_zpow_three_mul n (r : ℤ), zpow_natCast, hshift]; ring
  rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (-1 : K2(n)) ^ (k + k) = 1 by rw [show k + k = 2 * k by ring, zpow_mul]; norm_num,
      one_mul] at hrel
    exact (eq_mul_inv_iff_mul_eq.mpr (Units.ext (NumberField.RingOfIntegers.coe_injective
      (Subtype.ext hrel))) : twoPowDUnit n hn (r : ℤ) hr_int = v) ▸ hv
  · rw [show (-1 : K2(n)) ^ (2 * k + 1) = -1 by rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num,
      neg_one_mul] at hrel
    have heq : twoPowDUnit n hn (r : ℤ) hr_int = (-1) * v := by
      rw [show (-1 : (𝓞 (Kp(n)))ˣ) * v = (-realCyclotomicUnitTwoPow n b) *
        (realCyclotomicUnitTwoPow n a)⁻¹ from Units.ext (by simp [v])]
      exact eq_mul_inv_iff_mul_eq.mpr (Units.ext (NumberField.RingOfIntegers.coe_injective
        (Subtype.ext (by simpa using hrel))))
    exact heq ▸ (realCyclotomicUnitSubgroup n).mul_mem (neg_one_mem_realCyclotomicUnitSubgroup n) hv

/-- Identification of Sinnott's real cyclotomic unit subgroup `C_n⁺` with `⟨-1⟩ ⊔ D(n)` for
`3 ≤ n`. -/
theorem realCyclotomicUnitSubgroup_eq_zpowers_sup_realCircularDSubgroup
    {n : ℕ} (hn : 3 ≤ n) :
    realCyclotomicUnitSubgroup n =
      Subgroup.zpowers (-1 : (𝓞 (Kp(n)))ˣ) ⊔ realCircularDSubgroup n (by omega) := by
  refine le_antisymm ?_ (sup_le (Subgroup.zpowers_le.mpr (neg_one_mem_realCyclotomicUnitSubgroup n))
    (by rw [realCircularDSubgroup_def, Subgroup.closure_le]; rintro _ ⟨l, rfl⟩
        exact dUnit_mem_realCyc (by omega) ⟨l, rfl⟩))
  rw [realCyclotomicUnitSubgroup_le_iff, torsion_realCyclotomicFieldTwoPow_eq_zpowers_neg_one]
  refine ⟨fun a ↦ ?_, le_sup_left⟩
  have hmem : ιR(n) (realCyclotomicUnitTwoPow n a) ∈ twoPowCircularUnitSubgroup n := by
    rw [mem_twoPowCircularUnitSubgroup_iff]; set m := (a : ZMod (2 ^ n)).val with hm_def
    have hm_lt : m < 2 ^ n := ZMod.val_lt _
    have h2_gt : 1 < 2 ^ n := one_lt_pow₀ (by decide) (by omega)
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
      have hcop := ZMod.val_coe_unit_coprime a
      rw [← hm_def, h0, Nat.coprime_zero_left] at hcop; omega
    let u1 := Units.mk0 (1 - twoPowZeta n ^ 1) (one_sub_pow_ne_zero one_pos h2_gt)
    let um := Units.mk0 (1 - twoPowZeta n ^ m) (one_sub_pow_ne_zero hm_pos hm_lt)
    rw [show ιK(n) (ιR(n) (realCyclotomicUnitTwoPow n a)) =
        (twoPowFieldZetaUnit n)⁻¹ ^ (m / 2) * um * u1⁻¹ from Units.ext <| by
      change (((realCyclotomicUnitTwoPow n a : 𝓞 (Kp(n))) : Kp(n)) : K2(n)) = _
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        Units.val_inv_eq_inv_val, coe_twoPowFieldZetaUnit]
      have hu1 : (u1 : K2(n)) = 1 - twoPowZeta n := by simp [u1]
      rw [hu1, show (um : K2(n)) = 1 - twoPowZeta n ^ m from rfl,
        eq_mul_inv_iff_mul_eq₀ (by rw [← hu1]; exact u1.ne_zero)]
      exact realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta (by omega) a]
    exact (twoPowCircularDiffSubgroup n).mul_mem ((twoPowCircularDiffSubgroup n).mul_mem
        ((twoPowCircularDiffSubgroup n).pow_mem ((twoPowCircularDiffSubgroup n).inv_mem
          (twoPowFieldZetaUnit_mem_twoPowCircularDiffSubgroup (by omega))) _)
        (Subgroup.subset_closure ⟨m, ⟨hm_pos, hm_lt⟩, rfl⟩))
      ((twoPowCircularDiffSubgroup n).inv_mem (Subgroup.subset_closure ⟨1, ⟨one_pos, h2_gt⟩, rfl⟩))
  rw [twoPowCircularUnitSubgroup_eq_zpowers_sup_map_realCircularDSubgroup hn, Subgroup.mem_sup]
    at hmem
  obtain ⟨z, hz, d', hd', hmul⟩ := hmem
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz; obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.mp hd'
  have hinv : ιR(n) (realCyclotomicUnitTwoPow n a * d⁻¹) = twoPowZetaUnit n ^ k := by
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul]; exact hmul.symm
  rcases realUnit_pm_one_of_map_eq_zeta_zpow hinv with h1 | hm1
  · rw [eq_of_mul_inv_eq_one h1]; exact Subgroup.mem_sup_right hd
  · rw [mul_inv_eq_iff_eq_mul.mp hm1]; exact Subgroup.mul_mem_sup (Subgroup.mem_zpowers (-1)) hd

/-! ### 4. Unconditional Multiplicative Independence & Direct Product Decompositions -/

private theorem quotientMk_comp_circularD_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective ((QuotientGroup.mk' (NumberField.Units.torsion (Kp(n)))).comp
      (circularDRealUnitHom n (by omega))) := by
  let r : ℕ := 2 ^ (n - 2) - 1
  let b := (NumberField.Units.basisModTorsion (Kp(n))).reindex
    (finCongr (rank_units_realCyclotomicFieldTwoPow n (by omega)))
  let q := QuotientGroup.mk' (NumberField.Units.torsion (Kp(n)))
  let φ_add : (Fin r → ℤ) →+ Additive ((𝓞 (Kp(n)))ˣ ⧸ NumberField.Units.torsion (Kp(n))) :=
    { toFun := fun v ↦ Additive.ofMul (q (circularDRealUnitHom n (by omega)
        (fun i ↦ Multiplicative.ofAdd (v i))))
      map_zero' := by
        change Additive.ofMul (q (circularDRealUnitHom n (by omega) 1)) = 0
        rw [map_one, map_one]; rfl
      map_add' := fun v w ↦ by
        change Additive.ofMul (q (circularDRealUnitHom n (by omega)
          ((fun i ↦ Multiplicative.ofAdd (v i)) * (fun i ↦ Multiplicative.ofAdd (w i))))) = _
        rw [map_mul, map_mul, ofMul_mul] }
  let f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) := b.equivFun.toLinearMap.comp φ_add.toIntLinearMap
  have hmult : ∀ i : Fin r, ∃ m : ℕ, 0 < m ∧ ∃ v : Fin r → ℤ,
      f v = m • Pi.single i (1 : ℤ) := fun i ↦ by
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (NumberField.Units.torsion (Kp(n))) (b i).toMul
    obtain ⟨m, hm_pos, _, hpow⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (index_realCyclotomicUnitSubgroup_ne_zero n) u
    rw [realCyclotomicUnitSubgroup_eq_zpowers_sup_realCircularDSubgroup hn, Subgroup.mem_sup]
      at hpow
    obtain ⟨t, ht, d, hd, htd⟩ := hpow
    rw [← range_circularDRealUnitHom] at hd; obtain ⟨e, rfl⟩ := hd
    refine ⟨m, hm_pos, fun j ↦ (e j).toAdd, ?_⟩
    have hqt : q t = 1 :=
      (QuotientGroup.eq_one_iff t).mpr (torsion_realCyclotomicFieldTwoPow_eq_zpowers_neg_one n ▸ ht)
    have hq_eq : q (circularDRealUnitHom n (by omega) e) = (b i).toMul ^ m := by
      have h1 := congrArg q htd; rwa [map_mul, hqt, one_mul, map_pow, hu] at h1
    change b.equivFun (Additive.ofMul (q (circularDRealUnitHom n (by omega) e))) = _
    rw [hq_eq, ofMul_pow, ofMul_toMul, map_nsmul]; congr 1; ext j
    simp [b.equivFun_self, Pi.single_apply, eq_comm]
  choose m hm_pos v hv using hmult
  let M : Matrix (Fin r) (Fin r) ℤ := LinearMap.toMatrix' f
  let Mℚ : Matrix (Fin r) (Fin r) ℚ := M.map (Int.castRingHom ℚ)
  have hsurjℚ : Function.Surjective Mℚ.mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff]; intro w _
    rw [show w = ∑ i : Fin r, w i • Pi.single i (1 : ℚ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (w i)
      ⟨((m i : ℚ)⁻¹) • (fun j ↦ (v i j : ℚ)), ?_⟩
    have hmul_rat : Mℚ.mulVec (fun j ↦ (v i j : ℚ)) = (m i : ℚ) • Pi.single i (1 : ℚ) := by
      ext j; have hcast := congrArg (Int.cast (R := ℚ))
        (congrFun (LinearMap.toMatrix'_mulVec f (v i) ▸ hv i) j)
      simp only [Mℚ, M, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
        Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        at hcast ⊢
      convert hcast using 1; by_cases hji : j = i <;> simp [hji]
    change Mℚ.mulVec (((m i : ℚ)⁻¹) • (fun j ↦ (v i j : ℚ))) = Pi.single i 1
    rw [Matrix.mulVec_smul, hmul_rat, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hm_pos i).ne'), one_smul]
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have hxyℚ : Mℚ.mulVecLin (fun j ↦ (x j : ℚ)) = Mℚ.mulVecLin (fun j ↦ (y j : ℚ)) := by
      ext j; have hcast := congrArg (Int.cast (R := ℚ)) (show M.mulVec x j = M.mulVec y j by
        rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, hxy])
      simp only [Mℚ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Int.coe_castRingHom, Int.cast_sum, Int.cast_mul] at hcast ⊢; exact hcast
    ext j
    exact Int.cast_injective (congrFun (LinearMap.injective_iff_surjective.mpr hsurjℚ hxyℚ) j)
  intro e₁ e₂ he
  have hfe : f (fun j ↦ (e₁ j).toAdd) = f (fun j ↦ (e₂ j).toAdd) :=
    congrArg (fun x ↦ b.equivFun (Additive.ofMul x)) he
  ext j; exact Multiplicative.toAdd.injective (congrFun (hf_inj hfe) j)

/-- Unconditional multiplicative independence of `{d_{2l+1}(n)}` for all `3 ≤ n`. -/
theorem circularDRealUnitHom_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (circularDRealUnitHom n (by omega)) :=
  Function.Injective.of_comp (quotientMk_comp_circularD_injective hn)

/-- Unconditional disjointness `⟨-1⟩ ∩ D(n) = 1` in `(𝓞 K⁺)ˣ` for `3 ≤ n`. -/
theorem disjoint_zpowers_neg_one_realCircularDSubgroup {n : ℕ} (hn : 3 ≤ n) :
    Disjoint (Subgroup.zpowers (-1 : (𝓞 (Kp(n)))ˣ)) (realCircularDSubgroup n (by omega)) := by
  rw [Subgroup.disjoint_def]; intro x hx1 hx2
  rw [← range_circularDRealUnitHom] at hx2; obtain ⟨e, rfl⟩ := hx2
  have hq : (QuotientGroup.mk' (NumberField.Units.torsion (Kp(n))))
      (circularDRealUnitHom n (by omega) e) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (torsion_realCyclotomicFieldTwoPow_eq_zpowers_neg_one n ▸ hx1)
  rw [quotientMk_comp_circularD_injective hn (hq.trans (map_one _).symm), map_one]

/-- Unconditional disjointness `⟨α_n⟩ ∩ D(n) = 1` in `(𝓞 K)ˣ` for `3 ≤ n`. -/
theorem disjoint_zpowers_twoPowZetaUnit_map_realCircularDSubgroup {n : ℕ} (hn : 3 ≤ n) :
    Disjoint (Subgroup.zpowers (twoPowZetaUnit n))
      ((realCircularDSubgroup n (by omega)).map ιR(n)) := by
  rw [Subgroup.disjoint_def]; intro x hxz hxd
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxz; obtain ⟨d, hd, hdx⟩ := Subgroup.mem_map.mp hxd
  have hd_mem : d ∈ Subgroup.zpowers (-1 : (𝓞 (Kp(n)))ˣ) := by
    rcases realUnit_pm_one_of_map_eq_zeta_zpow hdx with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers (-1)
  rw [← hdx, Subgroup.disjoint_def.mp (disjoint_zpowers_neg_one_realCircularDSubgroup hn) hd_mem hd,
    map_one]

/-- Direct-product isomorphism `(circularDIdx n → Multiplicative ℤ) ≃* D(n)` for `3 ≤ n`. -/
noncomputable def realCircularDMulEquiv {n : ℕ} (hn : 3 ≤ n) :
    (circularDIdx n → Multiplicative ℤ) ≃* realCircularDSubgroup n (by omega) :=
  (Subgroup.mulEquivPiZPowOfInjective
    (circularDRealUnitHom_def n (by omega) ▸ circularDRealUnitHom_injective hn)).trans
    (MulEquiv.subgroupCongr (by
      rw [← range_circularDRealUnitHom, circularDRealUnitHom_def,
        Subgroup.range_evalPiZPow_eq_iSup_zpowers]))

@[simp] theorem coe_realCircularDMulEquiv_apply {n : ℕ} (hn : 3 ≤ n)
    (e : circularDIdx n → Multiplicative ℤ) :
    ((realCircularDMulEquiv hn e : realCircularDSubgroup n (by omega)) : (𝓞 (Kp(n)))ˣ) =
      circularDRealUnitHom n (by omega) e := by
  rw [realCircularDMulEquiv, MulEquiv.trans_apply]
  change ((Subgroup.mulEquivPiZPowOfInjective
      (circularDRealUnitHom_def n (by omega) ▸ circularDRealUnitHom_injective hn) e :
      (𝓞 (Kp(n)))ˣ)) = _
  rw [Subgroup.coe_mulEquivPiZPowOfInjective_apply, circularDRealUnitHom_def]

private noncomputable def mulEquivProdOfSupDisjoint {G H : Type*} [CommGroup G] [CommGroup H]
    (A : Subgroup G) (B : Subgroup H) (C : Subgroup G) (ι : H →* G) (hι : Function.Injective ι)
    (hsup : C = A ⊔ B.map ι) (hdisj : Disjoint A (B.map ι)) : A × B ≃* C := by
  let φ : A × B →* G := A.subtype.coprod (ι.comp B.subtype)
  have hrange : φ.range = C := by
    rw [hsup]; refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨⟨a, b⟩, rfl⟩; exact Subgroup.mul_mem_sup a.property
        (Subgroup.mem_map_of_mem _ b.property)
    · rintro x hx; exact ⟨(⟨x, hx⟩, 1), by simp [φ]⟩
    · rintro _ ⟨b, hb, rfl⟩; exact ⟨(1, ⟨b, hb⟩), by simp [φ]⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
    have hmul : a * ι b = 1 := hab
    have ha1 : a = 1 := Subgroup.disjoint_def.mp hdisj ha
      ((eq_inv_of_mul_eq_one_left hmul) ▸ Subgroup.inv_mem _ (Subgroup.mem_map_of_mem _ hb))
    have hb1 : b = 1 := hι (by rw [map_one]; rwa [ha1, one_mul] at hmul)
    ext <;> simp [ha1, hb1]
  exact (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)

/-- Direct-product decomposition `⟨α_n⟩ × D(n) ≃* K(α_n)` for `3 ≤ n`. -/
noncomputable def twoPowCircularUnitMulEquiv {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.zpowers (twoPowZetaUnit n) × realCircularDSubgroup n (by omega) ≃*
      twoPowCircularUnitSubgroup n :=
  mulEquivProdOfSupDisjoint _ _ _ ιR(n)
    (Units.map_injective (realRingOfIntegersMapTwoPow_injective n))
    (twoPowCircularUnitSubgroup_eq_zpowers_sup_map_realCircularDSubgroup hn)
    (disjoint_zpowers_twoPowZetaUnit_map_realCircularDSubgroup hn)

@[simp] theorem coe_twoPowCircularUnitMulEquiv_apply {n : ℕ} (hn : 3 ≤ n)
    (p : Subgroup.zpowers (twoPowZetaUnit n) × realCircularDSubgroup n (by omega)) :
    ((twoPowCircularUnitMulEquiv hn p : twoPowCircularUnitSubgroup n) : (𝓞 (K2(n)))ˣ) =
      (p.1 : (𝓞 (K2(n)))ˣ) * ιR(n) p.2 := by rfl

/-- Direct-product decomposition `⟨-1⟩ × D(n) ≃* C_n⁺` for `3 ≤ n`. -/
noncomputable def realCyclotomicUnitMulEquiv {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.zpowers (-1 : (𝓞 (Kp(n)))ˣ) × realCircularDSubgroup n (by omega) ≃*
      realCyclotomicUnitSubgroup n :=
  mulEquivProdOfSupDisjoint _ _ _ (MonoidHom.id _) Function.injective_id
    (by
      rw [Subgroup.map_id]
      exact realCyclotomicUnitSubgroup_eq_zpowers_sup_realCircularDSubgroup hn)
    (by rw [Subgroup.map_id]; exact disjoint_zpowers_neg_one_realCircularDSubgroup hn)

@[simp] theorem coe_realCyclotomicUnitMulEquiv_apply {n : ℕ} (hn : 3 ≤ n)
    (p : Subgroup.zpowers (-1 : (𝓞 (Kp(n)))ˣ) × realCircularDSubgroup n (by omega)) :
    ((realCyclotomicUnitMulEquiv hn p : realCyclotomicUnitSubgroup n) : (𝓞 (Kp(n)))ˣ) =
      (p.1 : (𝓞 (Kp(n)))ˣ) * p.2 := by rfl

/-- Exact `k`-th power relative index inside `D(n)`: for `3 ≤ n` and `1 ≤ k`,
`|D(n) : ⟨d_{2l+1}(n)^k⟩| = k ^ (2 ^ (n - 2) - 1)`. -/
theorem realCircularDSubgroup_pow_relIndex {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    (⨆ l : circularDIdx n, Subgroup.zpowers (twoPowDOddUnit n (by omega) l ^ k)).relIndex
        (realCircularDSubgroup n (by omega)) = k ^ (2 ^ (n - 2) - 1) := by
  rw [← range_circularDRealUnitHom, circularDRealUnitHom_def,
    Subgroup.range_evalPiZPow_eq_iSup_zpowers]
  simpa [circularDIdx] using
    Subgroup.index_powSubgroup_of_injective_evalPiZPow (circularDRealUnitHom_injective hn) hk

/-! ### 5. Mod-2 Kernel Subgroup `E(n)` and Concrete `[Nontrivial]` Witnesses -/

/-- The subgroup `E(n) = {u ∈ D(n) | u ≡ 1 (mod 2)}` of real circular units congruent to `1`
modulo `2` in `𝓞 (realCyclotomicFieldTwoPow n)`. -/
noncomputable def realCircularESubgroup (n : ℕ) (hn : 1 ≤ n) : Subgroup (𝓞 (Kp(n)))ˣ :=
  (Units.map (twoPowModTwoMk n).toMonoidHom).ker ⊓ realCircularDSubgroup n hn

lemma realCircularESubgroup_def (n : ℕ) (hn : 1 ≤ n) :
    realCircularESubgroup n hn =
      (Units.map (twoPowModTwoMk n).toMonoidHom).ker ⊓ realCircularDSubgroup n hn := by rfl

@[simp, grind =] theorem mem_realCircularESubgroup_iff {n : ℕ} (hn : 1 ≤ n) {u : (𝓞 (Kp(n)))ˣ} :
    u ∈ realCircularESubgroup n hn ↔
      twoPowModTwoMk n (u : 𝓞 (Kp(n))) = 1 ∧ u ∈ realCircularDSubgroup n hn := by
  rw [realCircularESubgroup_def, Subgroup.mem_inf, MonoidHom.mem_ker, Units.ext_iff]; rfl

/-- Concrete `[Nontrivial]` witness at `n = 3`: `d_1(3) ^ 2 ∈ E(3)` and `d_1(3) ^ 2 ≠ 1`. -/
theorem exists_nontrivial_mem_realCircularESubgroup_three :
    ∃ u : (𝓞 (Kp(3)))ˣ, u ∈ realCircularESubgroup 3 (by decide) ∧ u ≠ 1 := by
  let l0 : circularDIdx 3 := ⟨0, by decide⟩
  refine ⟨twoPowDOddUnit 3 (by decide) l0 ^ 2, ?_, fun h1 ↦ ?_⟩
  · rw [mem_realCircularESubgroup_iff]
    refine ⟨?_, (realCircularDSubgroup 3 (by decide)).pow_mem
      (Subgroup.subset_closure ⟨l0, rfl⟩) 2⟩
    rw [Units.val_pow_eq_pow_val, map_pow, val_twoPowDOddUnit]
    simpa using twoPowModTwoMk_twoPowD_pow_quarter (n := 3) (by decide) (2 * (l0 : ℤ) + 1)
  · have he1 : circularDRealUnitHom 3 (by decide) (Pi.mulSingle l0 (Multiplicative.ofAdd 2)) =
        circularDRealUnitHom 3 (by decide) 1 := by
      rw [circularDRealUnitHom_def, Subgroup.evalPiZPow_single, map_one]; simpa using h1
    have := congrFun (circularDRealUnitHom_injective (n := 3) (by decide) he1) l0
    rw [Pi.mulSingle_eq_same, Pi.one_apply] at this
    exact (by decide : (2 : ℤ) ≠ 0) (ofAdd_eq_one.mp this)

end NumberField.TwoPowerCyclotomic
