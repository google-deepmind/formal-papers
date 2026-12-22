module

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map

import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Formal Laurent Summability, Infinite $q$-Pochhammer Symbols, and $q$-Brackets

This module develops formal Laurent $q$-series foundations in `R⸨X⸩` and `K⸨X⸩`:

1. **Formal Laurent summability and power-series conversion** (`LaurentSeries`):
   `summableFamilyOfOrderTopFinite` and `toPowerSeries`.
2. **Formal Laurent infinite $q$-Pochhammer symbols, $q$-brackets, and $J$-series**
   (`LaurentSeries`): `qPochInf`, `qBracketUnit`, `qBracket`, `jSeries`, and `jPair`.

## Main declarations

* `LaurentSeries.summableFamilyOfOrderTopFinite`, `LaurentSeries.toPowerSeries`,
  `LaurentSeries.toPowerSeries_coe`, `LaurentSeries.constantCoeff_toPowerSeries_eq_zero`.
* `LaurentSeries.qPochInf`, `LaurentSeries.qPochInf_def`, `LaurentSeries.qPochInf_coe_powerSeries`,
  `LaurentSeries.qPochInf_succ_left`, `LaurentSeries.isUnit_qPochInf_of_orderTop_pos`,
  `LaurentSeries.qPochInf_ne_zero_iff`, `LaurentSeries.qPochInf_mul_qPochInf_neg`,
  `LaurentSeries.qPochInf_mod_split`, `LaurentSeries.qPochInf_even_odd_split`,
  `LaurentSeries.qPochInf_self_X`, `LaurentSeries.qPochInf_X_pow`,
  `LaurentSeries.orderTop_sub_prod_range_qPochInf`, `LaurentSeries.map_qPochInf`.
* `LaurentSeries.qBracketUnit`, `LaurentSeries.qBracket`, `LaurentSeries.qBracket_eq_qBracketUnit`,
  `LaurentSeries.qBracketUnit_symm`, `LaurentSeries.qBracket_symm`,
  `LaurentSeries.qBracketUnit_mul_q`, `LaurentSeries.qBracket_mul_q`,
  `LaurentSeries.qBracketUnit_one`, `LaurentSeries.qBracket_one`,
  `LaurentSeries.qBracket_ne_zero_iff`, `LaurentSeries.qBracketUnit_mul_neg`,
  `LaurentSeries.qBracket_mul_neg`, `LaurentSeries.qBracketUnit_mod_split`,
  `LaurentSeries.qBracket_mod_split`, `LaurentSeries.map_qBracketUnit`.
* `LaurentSeries.jSeries`, `LaurentSeries.jPair`, `LaurentSeries.isUnit_jSeries`,
  `LaurentSeries.jSeries_ne_zero`, `LaurentSeries.jSeries_X`, `LaurentSeries.jPair_symm`,
  `LaurentSeries.jPair_eq_qBracket_mul_jSeries`.

## References

* Renrong Mao, Ernest X. W. Xia, *A proof of a conjecture of Mao on Beck's partition statistics
  modulo 8*, arXiv:2307.09853 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace LaurentSeries

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology

/-! ### Part 1: Formal Laurent Summability and Power-Series Conversion -/

section SummabilityAndConversion

/-- Construct a `HahnSeries.SummableFamily ℤ R ι` from any family `f : ι → R⸨X⸩` whose orders
tend to `⊤` cofinally (for every `D : ℤ`, only finitely many indices fail `D ≤ (f i).orderTop`). -/
noncomputable def summableFamilyOfOrderTopFinite {R ι : Type*} [AddCommMonoid R]
    (f : ι → R⸨X⸩) (hf : ∀ D : ℤ, {i : ι | ¬ ((D : ℤ) : WithTop ℤ) ≤ (f i).orderTop}.Finite) :
    HahnSeries.SummableFamily ℤ R ι where
  toFun := f
  isPWO_iUnion_support' := by
    have h0 : {i : ι | ¬ ((0 : ℤ) : WithTop ℤ) ≤ (f i).orderTop}.Finite := hf 0
    have hsub : (⋃ i : ι, (f i).support) ⊆
        (⋃ i ∈ h0.toFinset, (f i).support) ∪ Set.Ici (0 : ℤ) := by
      rintro g hg; rw [Set.mem_iUnion] at hg; obtain ⟨i, hi⟩ := hg
      by_cases hi0 : ((0 : ℤ) : WithTop ℤ) ≤ (f i).orderTop
      · exact Or.inr (WithTop.coe_le_coe.mp
          (hi0.trans (orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp hi))))
      · exact Or.inl (Set.mem_biUnion (h0.mem_toFinset.mpr hi0) hi)
    exact ((h0.toFinset.isPWO_bUnion.mpr fun i _ ↦ (f i).isPWO_support).union
      bddBelow_Ici.isWF.isPWO).mono hsub
  finite_co_support' g := (hf (g + 1)).subset fun i hi ↦ by
    simp only [Set.mem_ofPred_eq, not_le] at hi ⊢
    exact (orderTop_le_of_coeff_ne_zero hi).trans_lt (WithTop.coe_lt_coe.mpr (lt_add_one g))

@[simp, grind =]
theorem summableFamilyOfOrderTopFinite_apply {R ι : Type*} [AddCommMonoid R]
    (f : ι → R⸨X⸩) (hf : ∀ D : ℤ, {i : ι | ¬ ((D : ℤ) : WithTop ℤ) ≤ (f i).orderTop}.Finite)
    (i : ι) : summableFamilyOfOrderTopFinite f hf i = f i := rfl

/-- Extract the nonnegative-degree coefficients of `f : R⸨X⸩` as `PowerSeries.mk (f.coeff ·)`. -/
noncomputable def toPowerSeries {R : Type*} [Semiring R] (f : R⸨X⸩) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ f.coeff n

/-- Defining formula for `LaurentSeries.toPowerSeries`. -/
theorem toPowerSeries_def {R : Type*} [Semiring R] (f : R⸨X⸩) :
    LaurentSeries.toPowerSeries f = PowerSeries.mk fun n ↦ f.coeff n := rfl

@[simp, grind =]
theorem coeff_toPowerSeries {R : Type*} [Semiring R] (f : R⸨X⸩) (n : ℕ) :
    PowerSeries.coeff n (LaurentSeries.toPowerSeries f) = f.coeff n := PowerSeries.coeff_mk n _

@[simp, grind =]
theorem toPowerSeries_ofPowerSeries {R : Type*} [Semiring R] (p : R⟦X⟧) :
    LaurentSeries.toPowerSeries (p : R⸨X⸩) = p := by ext n; simp

/-- When `0 ≤ f.orderTop`, coercing `LaurentSeries.toPowerSeries f` back to `R⸨X⸩` recovers `f`. -/
@[simp, grind =]
theorem toPowerSeries_coe {R : Type*} [Semiring R] {f : R⸨X⸩} (hf : 0 ≤ f.orderTop) :
    ((LaurentSeries.toPowerSeries f : R⟦X⟧) : R⸨X⸩) = f := by
  ext n; rw [PowerSeries.coeff_coe]; split_ifs with hn
  · exact (coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hn).trans_le hf)).symm
  · rw [coeff_toPowerSeries, Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hn)]

/-- When `0 < f.orderTop`, the constant coefficient of `LaurentSeries.toPowerSeries f` is `0`. -/
@[simp, grind =]
theorem constantCoeff_toPowerSeries_eq_zero {R : Type*} [Semiring R] {f : R⸨X⸩}
    (hf : 0 < f.orderTop) : PowerSeries.constantCoeff (LaurentSeries.toPowerSeries f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toPowerSeries, Nat.cast_zero]
  exact coeff_eq_zero_of_lt_orderTop hf

theorem toPowerSeries_mul {R : Type*} [Semiring R] {f g : R⸨X⸩}
    (hf : 0 ≤ f.orderTop) (hg : 0 ≤ g.orderTop) :
    LaurentSeries.toPowerSeries (f * g) =
      LaurentSeries.toPowerSeries f * LaurentSeries.toPowerSeries g := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hfg : 0 ≤ (f * g).orderTop := (add_nonneg hf hg).trans orderTop_add_le_mul
  change (((LaurentSeries.toPowerSeries (f * g) : R⟦X⟧) : R⸨X⸩)) =
    (((LaurentSeries.toPowerSeries f * LaurentSeries.toPowerSeries g : R⟦X⟧) : R⸨X⸩))
  rw [toPowerSeries_coe hfg, PowerSeries.coe_mul, toPowerSeries_coe hf, toPowerSeries_coe hg]

theorem toPowerSeries_pow {R : Type*} [Semiring R] {f : R⸨X⸩} (hf : 0 ≤ f.orderTop) (n : ℕ) :
    LaurentSeries.toPowerSeries (f ^ n) = (LaurentSeries.toPowerSeries f) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← PowerSeries.coe_one, toPowerSeries_ofPowerSeries]
  | succ n ih =>
    have hfn : 0 ≤ (f ^ n).orderTop := (nsmul_nonneg hf n).trans orderTop_nsmul_le_orderTop_pow
    rw [pow_succ, toPowerSeries_mul hfn hf, ih, pow_succ]

end SummabilityAndConversion

/-! ### Part 2: Formal Laurent Infinite $q$-Pochhammer Symbols, Brackets, and $J$-Series -/

section QPochInf

/-- Existence of a shift cutoff `N : ℕ` with `0 < (a * q ^ N).orderTop` for `0 < q.orderTop`. -/
theorem exists_orderTop_pos_mul_pow {R : Type*} [CommRing R] (a : R⸨X⸩) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) : ∃ N : ℕ, 0 < (a * q ^ N).orderTop := by
  by_cases ha0 : a = 0; · exact ⟨0, by simp [ha0]⟩
  by_cases hq0 : q = 0; · exact ⟨1, by simp [hq0]⟩
  have hqo : 1 ≤ q.order := by have := (zero_lt_orderTop_iff hq0).mp hq; omega
  refine ⟨(-a.order + 1).toNat, ?_⟩
  have hN : -a.order + 1 ≤ ((-a.order + 1).toNat : ℤ) := by omega
  have h1 : ((1 : ℤ) : WithTop ℤ) ≤ a.orderTop + ((-a.order + 1).toNat : ℕ) • q.orderTop := by
    rw [← order_eq_orderTop_of_ne_zero ha0, ← order_eq_orderTop_of_ne_zero hq0,
      ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul]; nlinarith
  exact (WithTop.coe_pos.mpr zero_lt_one).trans_le
    (h1.trans ((add_le_add_right orderTop_nsmul_le_orderTop_pow _).trans orderTop_add_le_mul))

/-- Formal Laurent infinite $q$-Pochhammer symbol $(a; q)_\infty \in R⸨X⸩$ over a commutative
ring `R`, defined for `0 < q.orderTop` via finite prefix `(a; q)_{N₀}` times the power-series tail
`∏' n, (1 - (a * q^{N₀}) * q^n)`, and guarded to `1` when `¬ 0 < q.orderTop`. -/
noncomputable def qPochInf {R : Type*} [CommRing R] (a q : R⸨X⸩) : R⸨X⸩ := by
  classical
  exact if hq : 0 < q.orderTop then
    let : TopologicalSpace R := ⊥
    let N₀ := Classical.choose (exists_orderTop_pos_mul_pow a hq)
    TauCeti.qPochhammer a q N₀ *
      (((∏' n : ℕ, (1 - LaurentSeries.toPowerSeries (a * q ^ N₀) *
        (LaurentSeries.toPowerSeries q) ^ n) : R⟦X⟧)) : R⸨X⸩)
  else 1

/-- Defining piecewise formula for `LaurentSeries.qPochInf`. -/
theorem qPochInf_def {R : Type*} [CommRing R] (a q : R⸨X⸩) :
    qPochInf a q = by
      classical
      exact if hq : 0 < q.orderTop then
        let : TopologicalSpace R := ⊥
        let N₀ := Classical.choose (exists_orderTop_pos_mul_pow a hq)
        TauCeti.qPochhammer a q N₀ *
          (((∏' n : ℕ, (1 - LaurentSeries.toPowerSeries (a * q ^ N₀) *
            (LaurentSeries.toPowerSeries q) ^ n) : R⟦X⟧)) : R⸨X⸩)
      else 1 := rfl

private noncomputable def qPochTailPS {R : Type*} [CommRing R] (c q : R⟦X⟧) : R⟦X⟧ :=
  let : TopologicalSpace R := ⊥
  ∏' n : ℕ, (1 - c * q ^ n)

private lemma hasProd_qPochTailPS {R : Type*} [CommRing R] [TopologicalSpace R]
    (c : R⟦X⟧) {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    HasProd (fun n : ℕ ↦ 1 - c * q ^ n) (qPochTailPS c q) := by
  have h1 := PowerSeries.hasProd_one_sub_mul_pow (R := R) c hq
  have heq : qPochTailPS c q = PowerSeries.mk fun n ↦
      PowerSeries.coeff n (∏ i ∈ Finset.range (n + 1), (1 - c * q ^ i)) := by
    let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
    exact (PowerSeries.hasProd_one_sub_mul_pow (R := R) c hq).tprod_eq
  rwa [heq]

private lemma qPochTailPS_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (c : R⟦X⟧) {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    qPochTailPS c q = ∏' n : ℕ, (1 - c * q ^ n) := (hasProd_qPochTailPS c hq).tprod_eq.symm

private lemma qPochTailPS_shift {R : Type*} [CommRing R] (c : R⟦X⟧) {q : R⟦X⟧}
    (hq : PowerSeries.constantCoeff q = 0) (k : ℕ) :
    qPochTailPS c q = TauCeti.qPochhammer c q k * qPochTailPS (c * q ^ k) q := by
  have hstep : ∀ u : R⟦X⟧, qPochTailPS u q = (1 - u) * qPochTailPS (u * q) q := fun u ↦ by
    let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
    have : ContinuousMul R⟦X⟧ := inferInstance
    rw [qPochTailPS_eq_tprod u hq, qPochTailPS_eq_tprod (u * q) hq]
    have hm : Multipliable (fun n : ℕ ↦ (1 - u * q ^ (n + 1))) := by
      simpa only [pow_succ', ← mul_assoc] using PowerSeries.multipliable_one_sub_mul_pow (u * q) hq
    rw [tprod_eq_zero_mul' hm, pow_zero, mul_one]
    congr 1; exact tprod_congr fun n ↦ by rw [pow_succ', ← mul_assoc]
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ', hstep c, ih (c * q), mul_assoc, mul_assoc, pow_succ']

theorem qPochInf_of_not_orderTop_pos {R : Type*} [CommRing R] (a : R⸨X⸩) {q : R⸨X⸩}
    (hq : ¬ 0 < q.orderTop) : qPochInf a q = 1 := by classical rw [qPochInf_def, dite_eq_right hq]

private lemma qPochInf_eq_qPochhammer_mul_tail {R : Type*} [CommRing R] (a : R⸨X⸩) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) {N : ℕ} (hN : 0 ≤ (a * q ^ N).orderTop) :
    qPochInf a q = TauCeti.qPochhammer a q N *
      ((qPochTailPS (LaurentSeries.toPowerSeries (a * q ^ N))
        (LaurentSeries.toPowerSeries q) : R⟦X⟧) : R⸨X⸩) := by
  classical
  rw [qPochInf_def, dite_eq_left hq]
  set N₀ := Classical.choose (exists_orderTop_pos_mul_pow a hq)
  change TauCeti.qPochhammer a q N₀ * ((qPochTailPS (LaurentSeries.toPowerSeries (a * q ^ N₀))
    (LaurentSeries.toPowerSeries q) : R⟦X⟧) : R⸨X⸩) = _
  have hN₀ : 0 ≤ (a * q ^ N₀).orderTop :=
    (Classical.choose_spec (exists_orderTop_pos_mul_pow a hq)).le
  have hq0 := constantCoeff_toPowerSeries_eq_zero hq
  have hstep : ∀ (M K : ℕ), 0 ≤ (a * q ^ M).orderTop →
      TauCeti.qPochhammer a q M * ((qPochTailPS (LaurentSeries.toPowerSeries (a * q ^ M))
        (LaurentSeries.toPowerSeries q) : R⟦X⟧) : R⸨X⸩) =
      TauCeti.qPochhammer a q (M + K) * ((qPochTailPS
        (LaurentSeries.toPowerSeries (a * q ^ (M + K)))
        (LaurentSeries.toPowerSeries q) : R⟦X⟧) : R⸨X⸩) := fun M K hM ↦ by
    have hqK : 0 ≤ (q ^ K).orderTop := (nsmul_nonneg hq.le K).trans orderTop_nsmul_le_orderTop_pow
    have hps : LaurentSeries.toPowerSeries (a * q ^ (M + K)) =
        LaurentSeries.toPowerSeries (a * q ^ M) * (LaurentSeries.toPowerSeries q) ^ K := by
      rw [pow_add, ← mul_assoc, toPowerSeries_mul hM hqK, toPowerSeries_pow hq.le K]
    have hcp : (((TauCeti.qPochhammer (LaurentSeries.toPowerSeries (a * q ^ M))
        (LaurentSeries.toPowerSeries q) K : R⟦X⟧) : R⸨X⸩)) =
        TauCeti.qPochhammer (a * q ^ M) q K := by
      rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_pow,
        show ofPowerSeries ℤ R (LaurentSeries.toPowerSeries q) =
          ((LaurentSeries.toPowerSeries q : R⟦X⟧) : R⸨X⸩) from rfl,
        toPowerSeries_coe hM, toPowerSeries_coe hq.le]
    rw [qPochTailPS_shift _ hq0 K, ← hps, PowerSeries.coe_mul, hcp, ← mul_assoc,
      ← TauCeti.qPochhammer_add]
  exact (hstep N₀ N hN₀).trans (Nat.add_comm N N₀ ▸ (hstep N N₀ hN).symm)

/-- Bridge between `LaurentSeries.qPochInf` on coerced power series and `∏' n, (1 - a * q ^ n)`. -/
theorem qPochInf_coe_powerSeries {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : R⟦X⟧) {q : R⟦X⟧} (hq0 : PowerSeries.constantCoeff q = 0) :
    qPochInf (a : R⸨X⸩) (q : R⸨X⸩) = ((∏' n : ℕ, (1 - a * q ^ n) : R⟦X⟧) : R⸨X⸩) := by
  have hq_ord : 0 < (q : R⸨X⸩).orderTop := by
    rw [lt_iff_le_and_ne]; refine ⟨by rw [PowerSeries.orderTop_coe]; cases q.order <;> simp, ?_⟩
    intro h0; have hc0 : (q : R⸨X⸩).coeff ((0 : ℕ) : ℤ) ≠ 0 := coeff_orderTop_ne h0.symm
    rw [coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0] at hc0
    exact hc0 rfl
  have ha_ord : 0 ≤ ((a : R⸨X⸩) * (q : R⸨X⸩) ^ 0).orderTop := by
    rw [pow_zero, mul_one, PowerSeries.orderTop_coe]; cases a.order <;> simp
  rw [qPochInf_eq_qPochhammer_mul_tail (a : R⸨X⸩) hq_ord ha_ord, pow_zero, mul_one,
    TauCeti.qPochhammer_zero, one_mul, toPowerSeries_ofPowerSeries, toPowerSeries_ofPowerSeries,
    qPochTailPS_eq_tprod a hq0]

theorem qPochInf_eq_coe_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {a q : R⸨X⸩} (ha : 0 ≤ a.orderTop) (hq : 0 < q.orderTop) :
    qPochInf a q = (((∏' n : ℕ, (1 - LaurentSeries.toPowerSeries a *
      (LaurentSeries.toPowerSeries q) ^ n) : R⟦X⟧)) : R⸨X⸩) := by
  have ha0 : 0 ≤ (a * q ^ 0).orderTop := by simpa using ha
  rw [qPochInf_eq_qPochhammer_mul_tail a hq ha0, pow_zero, mul_one, TauCeti.qPochhammer_zero,
    one_mul, qPochTailPS_eq_tprod _ (constantCoeff_toPowerSeries_eq_zero hq)]

@[simp, grind =]
theorem qPochInf_zero_left {R : Type*} [CommRing R] (q : R⸨X⸩) : qPochInf 0 q = 1 := by
  by_cases hq : 0 < q.orderTop
  · let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
    rw [qPochInf_eq_coe_tprod (by simp) hq]
    have hps : LaurentSeries.toPowerSeries (0 : R⸨X⸩) = 0 := by ext n; simp
    simp [hps]
  · exact qPochInf_of_not_orderTop_pos 0 hq

/-- At `a = 1` and `0 < q.orderTop`, `(1; q)_\infty = 0`. -/
@[simp, grind =]
theorem qPochInf_one_left {R : Type*} [CommRing R] {q : R⸨X⸩} (hq : 0 < q.orderTop) :
    qPochInf 1 q = 0 := by
  have h1 : 0 ≤ ((1 : R⸨X⸩) * q ^ 1).orderTop := by simp [hq.le]
  rw [qPochInf_eq_qPochhammer_mul_tail 1 hq h1, TauCeti.qPochhammer_one, sub_self, zero_mul]

@[simp, grind =]
theorem qPochInf_zero_right {R : Type*} [CommRing R] (a : R⸨X⸩) : qPochInf a 0 = 1 - a := by
  have hq : 0 < (0 : R⸨X⸩).orderTop := by simp
  have h1 : 0 ≤ (a * (0 : R⸨X⸩) ^ 1).orderTop := by simp
  rw [qPochInf_eq_qPochhammer_mul_tail a hq h1, TauCeti.qPochhammer_one, pow_one, mul_zero]
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hps : LaurentSeries.toPowerSeries (0 : R⸨X⸩) = 0 := by ext n; simp
  rw [hps, qPochTailPS_eq_tprod 0 (by simp)]; simp

/-- Shift identity `(a; q)_\infty = (1 - a) (a q; q)_\infty` for `0 < q.orderTop`. -/
theorem qPochInf_succ_left {R : Type*} [CommRing R] (a : R⸨X⸩) {q : R⸨X⸩} (hq : 0 < q.orderTop) :
    qPochInf a q = (1 - a) * qPochInf (a * q) q := by
  obtain ⟨N, hN⟩ := exists_orderTop_pos_mul_pow (a * q) hq
  have hN' : 0 ≤ (a * q ^ (N + 1)).orderTop := by simpa [pow_succ', ← mul_assoc] using hN.le
  rw [qPochInf_eq_qPochhammer_mul_tail a hq hN',
    qPochInf_eq_qPochhammer_mul_tail (a * q) hq hN.le,
    TauCeti.qPochhammer_succ', pow_succ', ← mul_assoc, mul_assoc]

/-- Finite-shift factorization `(a; q)_\infty = (a; q)_k (a q^k; q)_\infty` for `0 < q.orderTop`. -/
theorem qPochInf_eq_qPochhammer_mul {R : Type*} [CommRing R] (a : R⸨X⸩) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) (k : ℕ) :
    qPochInf a q = TauCeti.qPochhammer a q k * qPochInf (a * q ^ k) q := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ', qPochInf_succ_left a hq, ih (a * q),
      mul_assoc, mul_assoc, pow_succ']

/-- If `0 < a.orderTop` and `0 < q.orderTop`, then `qPochInf a q` is a unit in `R⸨X⸩`. -/
theorem isUnit_qPochInf_of_orderTop_pos {R : Type*} [CommRing R] {a q : R⸨X⸩}
    (ha : 0 < a.orderTop) (hq : 0 < q.orderTop) : IsUnit (qPochInf a q) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [qPochInf_eq_coe_tprod ha.le hq]
  exact (ofPowerSeries ℤ R).isUnit_map <| PowerSeries.isUnit_tprod_one_sub_mul_pow
    (constantCoeff_toPowerSeries_eq_zero ha) (constantCoeff_toPowerSeries_eq_zero hq)

/-- Over a field `K`, for `0 < q.orderTop`, `(a; q)_\infty ≠ 0` iff `∀ n : ℕ, a * q ^ n ≠ 1`. -/
theorem qPochInf_ne_zero_iff {K : Type*} [Field K] {a q : K⸨X⸩} (hq : 0 < q.orderTop) :
    qPochInf a q ≠ 0 ↔ ∀ n : ℕ, a * q ^ n ≠ 1 := by
  obtain ⟨N, hN⟩ := exists_orderTop_pos_mul_pow a hq
  rw [qPochInf_eq_qPochhammer_mul a hq N, mul_ne_zero_iff,
    and_iff_left (isUnit_qPochInf_of_orderTop_pos hN hq).ne_zero, TauCeti.qPochhammer_ne_zero_iff]
  refine ⟨fun h n hn ↦ ?_, fun h k _ ↦ h k⟩
  by_cases hlt : n < N
  · exact h n hlt hn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    have hqd : 0 ≤ (q ^ d).orderTop := (nsmul_nonneg hq.le d).trans orderTop_nsmul_le_orderTop_pow
    have hpos : 0 < (a * q ^ (N + d)).orderTop := by
      rw [pow_add, ← mul_assoc]
      exact (add_pos_of_pos_of_nonneg hN hqd).trans_le orderTop_add_le_mul
    rw [hn, orderTop_one] at hpos; exact lt_irrefl _ hpos

/-- Difference-of-squares product `(a; q)_\infty (-a; q)_\infty = (a^2; q^2)_\infty` for
`0 < q.orderTop`. -/
theorem qPochInf_mul_qPochInf_neg {R : Type*} [CommRing R] (a : R⸨X⸩) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) : qPochInf a q * qPochInf (-a) q = qPochInf (a ^ 2) (q ^ 2) := by
  have hq2 : 0 < (q ^ 2).orderTop :=
    (nsmul_pos hq two_ne_zero).trans_le orderTop_nsmul_le_orderTop_pow
  obtain ⟨N, hN⟩ := exists_orderTop_pos_mul_pow a hq
  have hN_neg : 0 ≤ (-a * q ^ N).orderTop := by rw [neg_mul, orderTop_neg]; exact hN.le
  have hN_sq : 0 ≤ (a ^ 2 * (q ^ 2) ^ N).orderTop := by
    rw [show a ^ 2 * (q ^ 2) ^ N = (a * q ^ N) ^ 2 by ring]
    exact (nsmul_nonneg hN.le 2).trans orderTop_nsmul_le_orderTop_pow
  rw [qPochInf_eq_qPochhammer_mul a hq N, qPochInf_eq_qPochhammer_mul (-a) hq N,
    qPochInf_eq_qPochhammer_mul (a ^ 2) hq2 N]
  have hfin : TauCeti.qPochhammer a q N * TauCeti.qPochhammer (-a) q N =
      TauCeti.qPochhammer (a ^ 2) (q ^ 2) N := by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [← pow_mul, mul_comm 2 k, pow_mul]; ring
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have htail : qPochInf (a * q ^ N) q * qPochInf (-a * q ^ N) q =
      qPochInf (a ^ 2 * (q ^ 2) ^ N) (q ^ 2) := by
    set c := LaurentSeries.toPowerSeries (a * q ^ N)
    set qps := LaurentSeries.toPowerSeries q
    have hqps0 := constantCoeff_toPowerSeries_eq_zero hq
    have hc_neg : LaurentSeries.toPowerSeries (-a * q ^ N) = -c := by ext d; simp [c, neg_mul]
    have hc_sq : LaurentSeries.toPowerSeries (a ^ 2 * (q ^ 2) ^ N) = c ^ 2 := by
      rw [show a ^ 2 * (q ^ 2) ^ N = (a * q ^ N) ^ 2 by ring, toPowerSeries_pow hN.le 2]
    rw [qPochInf_eq_coe_tprod hN.le hq, qPochInf_eq_coe_tprod hN_neg hq,
      qPochInf_eq_coe_tprod hN_sq hq2, hc_neg, hc_sq, toPowerSeries_pow hq.le 2,
      ← PowerSeries.coe_mul]
    congr 1
    have hdvd : ∀ u : R⟦X⟧, ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
        (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (1 - u * qps ^ i) - 1 := fun u d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hi).trans
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hqps0) i)) u)⟩
    rw [PowerSeries.tprod_mul_tprod (hdvd c) (hdvd (-c))]
    exact tprod_congr fun i ↦ by rw [← pow_mul, mul_comm 2 i, pow_mul]; ring
  linear_combination TauCeti.qPochhammer a q N * TauCeti.qPochhammer (-a) q N * htail +
    qPochInf (a ^ 2 * (q ^ 2) ^ N) (q ^ 2) * hfin

/-- Residue-class product splitting modulo `m > 0` for `0 < q.orderTop`:
`(a; q)_\infty = \prod_{r = 0}^{m - 1} (a q^r; q^m)_\infty`. -/
theorem qPochInf_mod_split {R : Type*} [CommRing R] (a : R⸨X⸩) {q : R⸨X⸩} (hq : 0 < q.orderTop)
    {m : ℕ} (hm : 0 < m) :
    qPochInf a q = ∏ r ∈ Finset.range m, qPochInf (a * q ^ r) (q ^ m) := by
  have hqm : 0 < (q ^ m).orderTop := (nsmul_pos hq hm.ne').trans_le orderTop_nsmul_le_orderTop_pow
  obtain ⟨N, hN⟩ := exists_orderTop_pos_mul_pow a hq
  have hmN : 0 ≤ (a * q ^ (m * N)).orderTop := by
    by_cases hN0 : N = 0; · subst hN0; simpa using hN.le
    rw [show m * N = N + (m - 1) * N by
      have := Nat.sub_add_cancel (Nat.succ_le_of_lt hm); nlinarith, pow_add, ← mul_assoc]
    exact (add_nonneg hN.le ((nsmul_nonneg hq.le _).trans orderTop_nsmul_le_orderTop_pow)).trans
      orderTop_add_le_mul
  rw [qPochInf_eq_qPochhammer_mul a hq (m * N),
    show (∏ r ∈ Finset.range m, qPochInf (a * q ^ r) (q ^ m)) =
      (∏ r ∈ Finset.range m, TauCeti.qPochhammer (a * q ^ r) (q ^ m) N) *
        (∏ r ∈ Finset.range m, qPochInf (a * q ^ r * (q ^ m) ^ N) (q ^ m)) by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ qPochInf_eq_qPochhammer_mul _ hqm N]
  congr 1
  · simp_rw [TauCeti.qPochhammer_def]; symm; rw [← Finset.prod_product']
    refine Finset.prod_nbij' (fun p ↦ m * p.2 + p.1) (fun k ↦ (k % m, k / m))
      (fun p hp ↦ by simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; nlinarith)
      (fun k hk ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at hk ⊢
        exact ⟨Nat.mod_lt k hm, (Nat.div_lt_iff_lt_mul hm).mpr (by linarith)⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        exact Prod.ext (by simp [Nat.mod_eq_of_lt hp.1])
          (by rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hp.1, add_zero]))
      (fun k _ ↦ Nat.div_add_mod k m)
      (fun p _ ↦ by rw [pow_add, pow_mul, mul_assoc, mul_comm (q ^ p.1)])
  · let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
    set c := LaurentSeries.toPowerSeries (a * q ^ (m * N))
    set qps := LaurentSeries.toPowerSeries q
    have hqps0 := constantCoeff_toPowerSeries_eq_zero hq
    have hR_each : ∀ r : ℕ, qPochInf (a * q ^ r * (q ^ m) ^ N) (q ^ m) =
        (((∏' n : ℕ, (1 - c * qps ^ (m * n + r)) : R⟦X⟧)) : R⸨X⸩) := fun r ↦ by
      have heq_arg : a * q ^ r * (q ^ m) ^ N = a * q ^ (m * N) * q ^ r := by
        rw [← pow_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add, add_comm r]
      have hqr : 0 ≤ (q ^ r).orderTop := (nsmul_nonneg hq.le r).trans orderTop_nsmul_le_orderTop_pow
      rw [heq_arg, qPochInf_eq_coe_tprod ((add_nonneg hmN hqr).trans orderTop_add_le_mul) hqm]
      congr 1; refine tprod_congr fun n ↦ ?_
      have hc_def : LaurentSeries.toPowerSeries (a * q ^ (m * N) * q ^ r) = c * qps ^ r := by
        rw [toPowerSeries_mul hmN hqr, toPowerSeries_pow hq.le r]
      have hqm_ps : LaurentSeries.toPowerSeries (q ^ m) = qps ^ m := toPowerSeries_pow hq.le m
      rw [hc_def, hqm_ps, pow_add, pow_mul, mul_assoc, mul_comm (qps ^ r)]
    simp_rw [qPochInf_eq_coe_tprod hmN hq, hR_each, ← map_prod]; congr 1
    refine PowerSeries.tprod_eq_prod_range_tprod_mul_add hm.ne' fun d ↦ ⟨d + 1, fun i hi ↦ ?_⟩
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hi).trans
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hqps0) i)) c)

/-- Even--odd product splitting `(a; q)_\infty = (a; q^2)_\infty (a q; q^2)_\infty`. -/
theorem qPochInf_even_odd_split {R : Type*} [CommRing R] (a : R⸨X⸩) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) : qPochInf a q = qPochInf a (q ^ 2) * qPochInf (a * q) (q ^ 2) := by
  rw [qPochInf_mod_split a hq two_pos, show Finset.range 2 = Finset.range (1 + 1) from rfl,
    Finset.prod_range_succ, Finset.prod_range_one]; simp

/-- Evaluation of `qPochInf (single 1 1) (single 1 1)` as `PowerSeries.pentagonalSeries R`. -/
theorem qPochInf_self_X {R : Type*} [CommRing R] :
    qPochInf (single 1 (1 : R)) (single 1 (1 : R)) =
      ((PowerSeries.pentagonalSeries R : R⟦X⟧) : R⸨X⸩) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [← ofPowerSeries_X (Γ := ℤ) (R := R)]
  change qPochInf ((PowerSeries.X : R⟦X⟧) : R⸨X⸩) ((PowerSeries.X : R⟦X⟧) : R⸨X⸩) = _
  rw [qPochInf_coe_powerSeries (PowerSeries.X : R⟦X⟧) PowerSeries.constantCoeff_X]
  congr 1; rw [← PowerSeries.WithPiTopology.tprod_one_sub_X_pow R]
  exact tprod_congr fun n ↦ by rw [pow_succ']

/-- Evaluation of `qPochInf (single m 1) (single m 1)` for `0 < m` via `pentagonalSeries`. -/
theorem qPochInf_X_pow {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) :
    qPochInf (single (m : ℤ) (1 : R)) (single (m : ℤ) (1 : R)) =
      ((PowerSeries.expand m hm.ne' (PowerSeries.pentagonalSeries R) : R⟦X⟧) : R⸨X⸩) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [← ofPowerSeries_X_pow (Γ := ℤ) (R := R) m]
  change qPochInf (((PowerSeries.X ^ m : R⟦X⟧) : R⸨X⸩)) (((PowerSeries.X ^ m : R⟦X⟧) : R⸨X⸩)) = _
  rw [qPochInf_coe_powerSeries _ (by simp [hm.ne'])]
  congr 1; rw [PowerSeries.expand_pentagonalSeries_eq_tprod hm.ne']
  exact tprod_congr fun n ↦ by rw [← pow_succ', ← pow_mul]

/-- Truncation error order bound: for `0 < q.orderTop` and every `D : ℤ`, there exists `B : ℕ`
such that `D ≤ (qPochInf a q - TauCeti.qPochhammer a q M).orderTop` for all `B ≤ M`. -/
theorem orderTop_sub_prod_range_qPochInf {R : Type*} [CommRing R] (a : R⸨X⸩) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) (D : ℤ) :
    ∃ B : ℕ, ∀ M : ℕ, B ≤ M →
      (D : WithTop ℤ) ≤ (qPochInf a q - TauCeti.qPochhammer a q M).orderTop := by
  by_cases hR : Subsingleton R; · exact ⟨0, fun _ _ ↦ by simp⟩
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  by_cases hq0 : q = 0
  · refine ⟨1, fun M hM ↦ ?_⟩; subst hq0
    rw [qPochInf_zero_right, TauCeti.qPochhammer_zero_right, ite_eq_right (by omega), sub_self,
      orderTop_zero]; exact le_top
  obtain ⟨N₀, hN₀⟩ := exists_orderTop_pos_mul_pow a hq
  set P₀ := TauCeti.qPochhammer a q N₀
  have hP_nonneg : ∀ K : ℕ, 0 ≤ (TauCeti.qPochhammer (a * q ^ N₀) q K).orderTop := fun K ↦ by
    rw [TauCeti.qPochhammer_def]
    induction K with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ]
      have hqd : 0 ≤ (q ^ d).orderTop := (nsmul_nonneg hq.le d).trans orderTop_nsmul_le_orderTop_pow
      have hm_neg : 0 ≤ (-(a * q ^ N₀ * q ^ d)).orderTop := by
        rw [orderTop_neg]; exact (add_nonneg hN₀.le hqd).trans orderTop_add_le_mul
      have hterm : 0 ≤ (1 - a * q ^ N₀ * q ^ d).orderTop := by
        rw [sub_eq_add_neg]; exact le_trans (le_min (by simp) hm_neg) min_orderTop_le_orderTop_add
      exact (add_nonneg ih hterm).trans orderTop_add_le_mul
  by_cases hP₀ : P₀ = 0
  · refine ⟨N₀, fun M hM ↦ ?_⟩
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hM
    rw [qPochInf_eq_qPochhammer_mul a hq (N₀ + K), TauCeti.qPochhammer_add a q N₀ K]
    change (D : WithTop ℤ) ≤ (P₀ * TauCeti.qPochhammer (a * q ^ N₀) q K *
      qPochInf (a * q ^ (N₀ + K)) q - P₀ * TauCeti.qPochhammer (a * q ^ N₀) q K).orderTop
    rw [hP₀, zero_mul, zero_mul, sub_self, orderTop_zero]; exact le_top
  have hqo : 1 ≤ q.order := by have := (zero_lt_orderTop_iff hq0).mp hq; omega
  refine ⟨N₀ + (D - P₀.order).toNat + 1, fun M hM ↦ ?_⟩
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (by omega : N₀ ≤ M)
  rw [qPochInf_eq_qPochhammer_mul a hq (N₀ + K), TauCeti.qPochhammer_add a q N₀ K]
  set u := a * q ^ (N₀ + K)
  have hqK : ((K : ℤ) : WithTop ℤ) ≤ (q ^ K).orderTop :=
    calc ((K : ℤ) : WithTop ℤ) = K • ((1 : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
      _ ≤ K • q.orderTop := by
          gcongr; rw [← order_eq_orderTop_of_ne_zero hq0, WithTop.coe_le_coe]; exact hqo
      _ ≤ (q ^ K).orderTop := orderTop_nsmul_le_orderTop_pow
  have hu_ord : ((K : ℤ) : WithTop ℤ) ≤ u.orderTop := by
    have h1 := add_le_add hN₀.le hqK; rw [zero_add] at h1
    exact h1.trans (by simpa [u, pow_add, ← mul_assoc] using
      (orderTop_add_le_mul (x := a * q ^ N₀) (y := q ^ K)))
  have hu_nn : 0 ≤ u.orderTop := (WithTop.coe_nonneg.mpr (Nat.cast_nonneg K)).trans hu_ord
  have htail_ord : ((K : ℤ) : WithTop ℤ) ≤ (qPochInf u q - 1).orderTop := by
    rw [le_orderTop_iff_forall]; intro j hj
    have hjK : j < (K : ℤ) := WithTop.coe_lt_coe.mp hj
    let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
    rcases lt_or_ge j 0 with hj0 | hj0
    · rw [qPochInf_eq_coe_tprod hu_nn hq, ← PowerSeries.coe_one, ← PowerSeries.coe_sub,
        PowerSeries.coeff_coe, ite_eq_left hj0]
    · set ups := LaurentSeries.toPowerSeries u
      set qps := LaurentSeries.toPowerSeries q
      have hX_ups : (PowerSeries.X : R⟦X⟧) ^ K ∣ ups := PowerSeries.X_pow_dvd_iff.mpr fun n hn ↦ by
        rw [coeff_toPowerSeries]
        exact coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr hn)).trans_le hu_ord)
      rw [qPochInf_eq_coe_tprod hu_nn hq, ← PowerSeries.coe_one, ← PowerSeries.coe_sub,
        PowerSeries.coeff_coe, ite_eq_right (not_lt.mpr hj0),
        (PowerSeries.hasProd_one_sub_mul_pow ups (constantCoeff_toPowerSeries_eq_zero hq)).tprod_eq,
        map_sub, PowerSeries.coeff_mk, sub_eq_zero]
      have hdvd_fin : ∀ m : ℕ, (PowerSeries.X : R⟦X⟧) ^ K ∣
          (∏ i ∈ Finset.range m, (1 - ups * qps ^ i)) - 1 := fun m ↦ by
        induction m with
        | zero => simp
        | succ d ih =>
          rw [Finset.prod_range_succ, show (∏ i ∈ Finset.range d, (1 - ups * qps ^ i)) *
              (1 - ups * qps ^ d) - 1 =
            ((∏ i ∈ Finset.range d, (1 - ups * qps ^ i)) - 1) * (1 - ups * qps ^ d) -
              ups * qps ^ d by ring]
          exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_left hX_ups _)
      have h0 := (PowerSeries.X_pow_dvd_iff.mp (hdvd_fin (j.natAbs + 1))) j.natAbs (by omega)
      rwa [map_sub, sub_eq_zero] at h0
  change (D : WithTop ℤ) ≤ (P₀ * TauCeti.qPochhammer (a * q ^ N₀) q K * qPochInf u q -
    P₀ * TauCeti.qPochhammer (a * q ^ N₀) q K).orderTop
  rw [show P₀ * TauCeti.qPochhammer (a * q ^ N₀) q K * qPochInf u q -
      P₀ * TauCeti.qPochhammer (a * q ^ N₀) q K =
      P₀ * TauCeti.qPochhammer (a * q ^ N₀) q K * (qPochInf u q - 1) by ring]
  calc (D : WithTop ℤ)
      ≤ ((P₀.order + K : ℤ) : WithTop ℤ) := by rw [WithTop.coe_le_coe]; omega
    _ = P₀.orderTop + 0 + ((K : ℤ) : WithTop ℤ) := by
        rw [WithTop.coe_add, ← order_eq_orderTop_of_ne_zero hP₀, add_zero]
    _ ≤ P₀.orderTop + (TauCeti.qPochhammer (a * q ^ N₀) q K).orderTop +
          (qPochInf u q - 1).orderTop := add_le_add (add_le_add le_rfl (hP_nonneg K)) htail_ord
    _ ≤ (P₀ * TauCeti.qPochhammer (a * q ^ N₀) q K * (qPochInf u q - 1)).orderTop :=
        (add_le_add orderTop_add_le_mul le_rfl).trans orderTop_add_le_mul

/-- Functoriality of `LaurentSeries.qPochInf` along coefficientwise ring homomorphisms `φ : R →+* S`
when `0 < q.orderTop` and `0 < (q.map φ).orderTop` (e.g. for injective `φ` when `q ≠ 0`). -/
theorem map_qPochInf {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R⸨X⸩) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) (hqφ : 0 < (q.map φ).orderTop) :
    (qPochInf a q).map φ = qPochInf (a.map φ) (q.map φ) := by
  obtain ⟨N, hN⟩ := exists_orderTop_pos_mul_pow a hq
  have hmul : ∀ x y : R⸨X⸩, (x * y).map φ = x.map φ * y.map φ := fun _ _ ↦
    HahnSeries.map_mul (φ : R →ₙ+* S)
  have hone : (1 : R⸨X⸩).map φ = 1 := HahnSeries.map_one (φ : R →*₀ S)
  have hsub : ∀ x y : R⸨X⸩, (x - y).map φ = x.map φ - y.map φ := fun _ _ ↦ by ext g; simp
  have hpow : ∀ (x : R⸨X⸩) (k : ℕ), (x ^ k).map φ = (x.map φ) ^ k := fun x k ↦ by
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  have hpoch : ∀ (x y : R⸨X⸩) (k : ℕ),
      (TauCeti.qPochhammer x y k).map φ = TauCeti.qPochhammer (x.map φ) (y.map φ) k := by
    intro x y k; induction k with
    | zero => simpa using hone
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, hmul, ih, hsub, hone, hmul, hpow]
  have hNφ : 0 ≤ (a.map φ * (q.map φ) ^ N).orderTop := by
    rw [← hpow, ← hmul]
    exact hN.le.trans (le_orderTop_iff_forall.mpr fun j hj ↦ by
      rw [map_coeff, coeff_eq_zero_of_lt_orderTop hj, map_zero])
  rw [qPochInf_eq_qPochhammer_mul_tail a hq hN.le,
    qPochInf_eq_qPochhammer_mul_tail (a.map φ) hqφ hNφ, hmul, hpoch]
  congr 1; rw [HahnSeries.map_ofPowerSeries]; congr 1
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  let : TopologicalSpace S := ⊥; have : DiscreteTopology S := ⟨rfl⟩
  have hps_map : ∀ x : R⸨X⸩, PowerSeries.map φ (LaurentSeries.toPowerSeries x) =
      LaurentSeries.toPowerSeries (x.map φ) := fun _ ↦ by ext d; simp
  have hq0 := constantCoeff_toPowerSeries_eq_zero hq
  have hqφ0 := constantCoeff_toPowerSeries_eq_zero hqφ
  rw [qPochTailPS_eq_tprod _ hq0, qPochTailPS_eq_tprod _ hqφ0]
  ext d; rw [PowerSeries.coeff_map, (PowerSeries.hasProd_one_sub_mul_pow _ hq0).tprod_eq,
    (PowerSeries.hasProd_one_sub_mul_pow _ hqφ0).tprod_eq,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← PowerSeries.coeff_map, map_prod]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_sub, map_one, map_mul, map_pow, hps_map, hps_map, hmul, hpow]

end QPochInf

section QBracketAndJSeries

/-- Formal Laurent $q$-bracket $[a; q]_\infty = (a; q)_\infty (q a^{-1}; q)_\infty$ for a unit
`a : (R⸨X⸩)ˣ` over a commutative ring `R`. -/
noncomputable def qBracketUnit {R : Type*} [CommRing R] (a : (R⸨X⸩)ˣ) (q : R⸨X⸩) : R⸨X⸩ :=
  qPochInf (a : R⸨X⸩) q * qPochInf (q * (↑a⁻¹ : R⸨X⸩)) q

/-- Defining product formula for `LaurentSeries.qBracketUnit`. -/
theorem qBracketUnit_def {R : Type*} [CommRing R] (a : (R⸨X⸩)ˣ) (q : R⸨X⸩) :
    qBracketUnit a q = qPochInf (a : R⸨X⸩) q * qPochInf (q * (↑a⁻¹ : R⸨X⸩)) q := rfl

/-- Formal Laurent $q$-bracket $[a; q]_\infty = (a; q)_\infty (q / a; q)_\infty$ over a field
`K`. -/
noncomputable def qBracket {K : Type*} [Field K] (a q : K⸨X⸩) : K⸨X⸩ :=
  qPochInf a q * qPochInf (q / a) q

/-- Defining product formula for `LaurentSeries.qBracket`. -/
theorem qBracket_def {K : Type*} [Field K] (a q : K⸨X⸩) :
    qBracket a q = qPochInf a q * qPochInf (q / a) q := rfl

/-- Compatibility between `qBracket` and `qBracketUnit` for any unit `a : (K⸨X⸩)ˣ`. -/
@[simp, grind =]
theorem qBracket_eq_qBracketUnit {K : Type*} [Field K] (a : (K⸨X⸩)ˣ) (q : K⸨X⸩) :
    qBracket (a : K⸨X⸩) q = qBracketUnit a q := by
  rw [qBracket_def, qBracketUnit_def, Units.val_inv_eq_inv_val, div_eq_mul_inv]

/-- Inversion symmetry `qBracketUnit a⁻¹ q = -(↑a⁻¹ : R⸨X⸩) * qBracketUnit a q` for
`0 < q.orderTop`. -/
theorem qBracketUnit_symm {R : Type*} [CommRing R] (a : (R⸨X⸩)ˣ) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) : qBracketUnit a⁻¹ q = -(↑a⁻¹ : R⸨X⸩) * qBracketUnit a q := by
  rw [qBracketUnit_def, qBracketUnit_def, inv_inv,
    qPochInf_succ_left (↑a⁻¹ : R⸨X⸩) hq, qPochInf_succ_left (a : R⸨X⸩) hq,
    mul_comm (↑a⁻¹ : R⸨X⸩) q, mul_comm (a : R⸨X⸩) q]
  have h1 : 1 - (↑a⁻¹ : R⸨X⸩) = -(↑a⁻¹ : R⸨X⸩) * (1 - (a : R⸨X⸩)) := by
    have ha_inv : (↑a⁻¹ : R⸨X⸩) * (a : R⸨X⸩) = 1 := a.inv_mul; linear_combination -ha_inv
  rw [h1]; ring

/-- Reflection symmetry `[q / a; q]_\infty = [a; q]_\infty` over a field `K` (`a ≠ 0`, `q ≠ 0`). -/
theorem qBracket_symm {K : Type*} [Field K] {a q : K⸨X⸩} (ha : a ≠ 0) (hq : q ≠ 0) :
    qBracket (q / a) q = qBracket a q := by
  have hdiv : q / (q / a) = a := by field_simp [ha, hq]
  rw [qBracket_def, qBracket_def, hdiv, mul_comm]

theorem qBracket_inv {K : Type*} [Field K] {a q : K⸨X⸩} (ha : a ≠ 0) (hq : 0 < q.orderTop) :
    qBracket a⁻¹ q = -a⁻¹ * qBracket a q := by
  let u : (K⸨X⸩)ˣ := Units.mk0 a ha
  have h := qBracketUnit_symm u hq
  rwa [← qBracket_eq_qBracketUnit, ← qBracket_eq_qBracketUnit] at h

/-- Elliptic quasi-periodicity `qBracketUnit (a * u) q = -(↑a⁻¹ : R⸨X⸩) * qBracketUnit a q` when
`(u : R⸨X⸩) = q` and `0 < q.orderTop`. -/
theorem qBracketUnit_mul_q {R : Type*} [CommRing R] (a u : (R⸨X⸩)ˣ) {q : R⸨X⸩}
    (hu : (u : R⸨X⸩) = q) (hq : 0 < q.orderTop) :
    qBracketUnit (a * u) q = -(↑a⁻¹ : R⸨X⸩) * qBracketUnit a q := by
  rw [qBracketUnit_def, qBracketUnit_def, mul_inv_rev, Units.val_mul, Units.val_mul, hu]
  have hcancel : q * ((↑u⁻¹ : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) = (↑a⁻¹ : R⸨X⸩) := by
    rw [← mul_assoc, ← hu, u.mul_inv, one_mul]
  rw [hcancel, qPochInf_succ_left (↑a⁻¹ : R⸨X⸩) hq, qPochInf_succ_left (a : R⸨X⸩) hq,
    mul_comm (↑a⁻¹ : R⸨X⸩) q]
  have h1 : 1 - (↑a⁻¹ : R⸨X⸩) = -(↑a⁻¹ : R⸨X⸩) * (1 - (a : R⸨X⸩)) := by
    have ha_inv : (↑a⁻¹ : R⸨X⸩) * (a : R⸨X⸩) = 1 := a.inv_mul; linear_combination -ha_inv
  rw [h1]; ring

/-- Elliptic quasi-periodicity `[a q; q]_\infty = -a^{-1} [a; q]_\infty` over a field `K`. -/
theorem qBracket_mul_q {K : Type*} [Field K] {a q : K⸨X⸩} (ha : a ≠ 0) (hq0 : q ≠ 0)
    (hq : 0 < q.orderTop) : qBracket (a * q) q = -a⁻¹ * qBracket a q := by
  let ua : (K⸨X⸩)ˣ := Units.mk0 a ha; let uq : (K⸨X⸩)ˣ := Units.mk0 q hq0
  have h := qBracketUnit_mul_q ua uq rfl hq
  rwa [← qBracket_eq_qBracketUnit, ← qBracket_eq_qBracketUnit, Units.val_mul,
    Units.val_inv_eq_inv_val] at h

/-- Vanishing `[1; q]_\infty = 0` at `1` for `0 < q.orderTop`. -/
@[simp, grind =]
theorem qBracketUnit_one {R : Type*} [CommRing R] {q : R⸨X⸩} (hq : 0 < q.orderTop) :
    qBracketUnit 1 q = 0 := by rw [qBracketUnit_def, Units.val_one, qPochInf_one_left hq, zero_mul]

/-- Vanishing `[1; q]_\infty = 0` at `1` over a field `K` for `0 < q.orderTop`. -/
@[simp, grind =]
theorem qBracket_one {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    qBracket 1 q = 0 := by rw [qBracket_def, qPochInf_one_left hq, zero_mul]

/-- Nonvanishing criterion `[a; q]_\infty ≠ 0 ↔ ∀ n : ℤ, a ≠ q ^ n` over `K`. -/
theorem qBracket_ne_zero_iff {K : Type*} [Field K] {a q : K⸨X⸩} (ha : a ≠ 0) (hq0 : q ≠ 0)
    (hq : 0 < q.orderTop) : qBracket a q ≠ 0 ↔ ∀ n : ℤ, a ≠ q ^ n := by
  rw [qBracket_def, mul_ne_zero_iff, qPochInf_ne_zero_iff hq, qPochInf_ne_zero_iff hq]
  constructor
  · rintro ⟨h1, h2⟩ n rfl
    cases n with
    | ofNat k =>
      rcases k with _ | k
      · exact h1 0 (by simp)
      · exact h2 k (by rw [Int.ofNat_eq_natCast, zpow_natCast, div_mul_eq_mul_div, ← pow_succ',
          div_self (pow_ne_zero _ hq0)])
    | negSucc k => exact h1 (k + 1) (by rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ hq0)])
  · intro h; refine ⟨fun k hk ↦ h (-k : ℤ) ?_, fun k hk ↦ h ((k + 1 : ℕ) : ℤ) ?_⟩
    · rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left hk
    · rw [zpow_natCast, pow_succ']
      exact ((div_eq_one_iff_eq ha).mp (by rwa [div_mul_eq_mul_div] at hk)).symm

/-- Duplication product `[a; q]_\infty [-a; q]_\infty = [a^2; q^2]_\infty` for units. -/
theorem qBracketUnit_mul_neg {R : Type*} [CommRing R] (a : (R⸨X⸩)ˣ) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) :
    qBracketUnit a q * qBracketUnit (-a) q = qBracketUnit (a ^ 2) (q ^ 2) := by
  rw [qBracketUnit_def, qBracketUnit_def, qBracketUnit_def, Units.val_neg, Units.val_pow_eq_pow_val]
  have hinv_neg : (↑(-a)⁻¹ : R⸨X⸩) = -(↑a⁻¹ : R⸨X⸩) := by
    calc (↑(-a)⁻¹ : R⸨X⸩) = (↑(-a)⁻¹ : R⸨X⸩) * (-(a : R⸨X⸩) * -(↑a⁻¹ : R⸨X⸩)) := by
            rw [neg_mul_neg, a.mul_inv, mul_one]
      _ = ((↑(-a)⁻¹ : R⸨X⸩) * (↑(-a) : R⸨X⸩)) * -(↑a⁻¹ : R⸨X⸩) := by rw [Units.val_neg, mul_assoc]
      _ = -(↑a⁻¹ : R⸨X⸩) := by rw [(-a).inv_mul, one_mul]
  have hinv_sq : (↑(a ^ 2)⁻¹ : R⸨X⸩) = (↑a⁻¹ : R⸨X⸩) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  rw [hinv_neg, hinv_sq]
  calc (qPochInf (a : R⸨X⸩) q * qPochInf (q * (↑a⁻¹ : R⸨X⸩)) q) *
        (qPochInf (-(a : R⸨X⸩)) q * qPochInf (q * -(↑a⁻¹ : R⸨X⸩)) q)
      = (qPochInf (a : R⸨X⸩) q * qPochInf (-(a : R⸨X⸩)) q) *
          (qPochInf (q * (↑a⁻¹ : R⸨X⸩)) q * qPochInf (-(q * (↑a⁻¹ : R⸨X⸩))) q) := by
            rw [mul_neg]; ring
    _ = qPochInf ((a : R⸨X⸩) ^ 2) (q ^ 2) * qPochInf (q ^ 2 * (↑a⁻¹ : R⸨X⸩) ^ 2) (q ^ 2) := by
        rw [qPochInf_mul_qPochInf_neg _ hq, qPochInf_mul_qPochInf_neg _ hq, mul_pow]

/-- Duplication product `[a; q]_\infty [-a; q]_\infty = [a^2; q^2]_\infty` over `K`. -/
theorem qBracket_mul_neg {K : Type*} [Field K] {a q : K⸨X⸩} (ha : a ≠ 0) (hq : 0 < q.orderTop) :
    qBracket a q * qBracket (-a) q = qBracket (a ^ 2) (q ^ 2) := by
  let u : (K⸨X⸩)ˣ := Units.mk0 a ha; have h := qBracketUnit_mul_neg u hq
  rwa [← qBracket_eq_qBracketUnit, ← qBracket_eq_qBracketUnit, ← qBracket_eq_qBracketUnit] at h

/-- Residue-class splitting of `qBracketUnit` modulo `m > 0` when `(u : R⸨X⸩) = q`. -/
theorem qBracketUnit_mod_split {R : Type*} [CommRing R] (a u : (R⸨X⸩)ˣ) {q : R⸨X⸩}
    (hu : (u : R⸨X⸩) = q) (hq : 0 < q.orderTop) {m : ℕ} (hm : 0 < m) :
    qBracketUnit a q = ∏ r ∈ Finset.range m, qBracketUnit (a * u ^ r) (q ^ m) := by
  rw [qBracketUnit_def, qPochInf_mod_split (a : R⸨X⸩) hq hm,
    qPochInf_mod_split (q * (↑a⁻¹ : R⸨X⸩)) hq hm]
  have hrev : (∏ r ∈ Finset.range m, qPochInf (q * (↑a⁻¹ : R⸨X⸩) * q ^ r) (q ^ m)) =
      ∏ r ∈ Finset.range m, qPochInf (q ^ m * (↑(a * u ^ r)⁻¹ : R⸨X⸩)) (q ^ m) := by
    rw [← Finset.prod_range_reflect (fun r ↦ qPochInf (q * (↑a⁻¹ : R⸨X⸩) * q ^ r) (q ^ m)) m]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrm := Finset.mem_range.mp hr; congr 1
    rw [mul_inv_rev, Units.val_mul, ← inv_pow, Units.val_pow_eq_pow_val,
      show q ^ m = q * q ^ (m - 1 - r) * (u : R⸨X⸩) ^ r by
        rw [hu, ← pow_succ', ← pow_add, show m - 1 - r + 1 + r = m by omega]]
    calc q * (↑a⁻¹ : R⸨X⸩) * q ^ (m - 1 - r)
        = q * q ^ (m - 1 - r) * ((u : R⸨X⸩) ^ r * (↑u⁻¹ : R⸨X⸩) ^ r) * (↑a⁻¹ : R⸨X⸩) := by
          rw [← mul_pow, u.mul_inv, one_pow]; ring
      _ = q * q ^ (m - 1 - r) * (u : R⸨X⸩) ^ r * ((↑u⁻¹ : R⸨X⸩) ^ r * (↑a⁻¹ : R⸨X⸩)) := by ring
  rw [hrev, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ by
    rw [qBracketUnit_def, Units.val_mul, Units.val_pow_eq_pow_val, hu]

/-- Residue-class splitting of `qBracket` modulo `m > 0` over a field `K`. -/
theorem qBracket_mod_split {K : Type*} [Field K] {a q : K⸨X⸩} (ha : a ≠ 0) (hq0 : q ≠ 0)
    (hq : 0 < q.orderTop) {m : ℕ} (hm : 0 < m) :
    qBracket a q = ∏ r ∈ Finset.range m, qBracket (a * q ^ r) (q ^ m) := by
  let ua : (K⸨X⸩)ˣ := Units.mk0 a ha; let uq : (K⸨X⸩)ˣ := Units.mk0 q hq0
  have h := qBracketUnit_mod_split ua uq rfl hq hm
  rw [← qBracket_eq_qBracketUnit] at h
  exact h.trans (Finset.prod_congr rfl fun r _ ↦ by
    rw [← qBracket_eq_qBracketUnit, Units.val_mul, Units.val_pow_eq_pow_val]; rfl)

/-- Functoriality of `qBracketUnit` along `HahnSeries.mapRingHom φ`. -/
theorem map_qBracketUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : (R⸨X⸩)ˣ)
    {q : R⸨X⸩} (hq : 0 < q.orderTop) (hqφ : 0 < (q.map φ).orderTop) :
    (qBracketUnit a q).map φ =
      qBracketUnit (Units.map (HahnSeries.mapRingHom φ).toMonoidHom a) (q.map φ) := by
  have hmul : ∀ x y : R⸨X⸩, (x * y).map φ = x.map φ * y.map φ := fun _ _ ↦
    HahnSeries.map_mul (φ : R →ₙ+* S)
  rw [qBracketUnit_def, qBracketUnit_def, hmul, map_qPochInf φ _ hq hqφ,
    map_qPochInf φ _ hq hqφ, hmul]
  have h1 : (a : R⸨X⸩).map φ = ↑(Units.map (HahnSeries.mapRingHom φ).toMonoidHom a) :=
    (HahnSeries.mapRingHom_apply φ (a : R⸨X⸩)).symm
  have h2 : (↑a⁻¹ : R⸨X⸩).map φ = ↑(Units.map (HahnSeries.mapRingHom φ).toMonoidHom a)⁻¹ := by
    rw [← map_inv]; exact (HahnSeries.mapRingHom_apply φ (↑a⁻¹ : R⸨X⸩)).symm
  rw [h1, h2]

/-- Formal Euler-type $J$-series $J_m(q) = (q^m; q^m)_\infty \in R⸨X⸩$. -/
noncomputable def jSeries {R : Type*} [CommRing R] (m : ℕ) (q : R⸨X⸩) : R⸨X⸩ :=
  qPochInf (q ^ m) (q ^ m)

/-- Defining formula for `LaurentSeries.jSeries`. -/
theorem jSeries_def {R : Type*} [CommRing R] (m : ℕ) (q : R⸨X⸩) :
    jSeries m q = qPochInf (q ^ m) (q ^ m) := rfl

/-- When `0 < m` and `0 < q.orderTop`, `jSeries m q` is a unit in `R⸨X⸩`. -/
theorem isUnit_jSeries {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) : IsUnit (jSeries m q) := by
  have hqm : 0 < (q ^ m).orderTop := (nsmul_pos hq hm.ne').trans_le orderTop_nsmul_le_orderTop_pow
  exact isUnit_qPochInf_of_orderTop_pos hqm hqm

/-- Over a nontrivial commutative ring `R`, `jSeries m q ≠ 0` for `0 < m` and `0 < q.orderTop`. -/
theorem jSeries_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 0 < m) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) : jSeries m q ≠ 0 := (isUnit_jSeries hm hq).ne_zero

/-- Evaluation of `jSeries m (single 1 1)` for `0 < m` as `expand m pentagonalSeries`. -/
theorem jSeries_X {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) :
    jSeries m (single 1 (1 : R)) =
      ((PowerSeries.expand m hm.ne' (PowerSeries.pentagonalSeries R) : R⟦X⟧) : R⸨X⸩) := by
  rw [jSeries_def, show (single 1 (1 : R)) ^ m = single (m : ℤ) (1 : R) by simp,
    qPochInf_X_pow hm]

/-- Two-parameter Jacobi product $J_{r, m}(q) = (q^r; q^m)_\infty (q^{m - r}; q^m)_\infty
(q^m; q^m)_\infty \in R⸨X⸩$. -/
noncomputable def jPair {R : Type*} [CommRing R] (r m : ℕ) (q : R⸨X⸩) : R⸨X⸩ :=
  qPochInf (q ^ r) (q ^ m) * qPochInf (q ^ (m - r)) (q ^ m) * qPochInf (q ^ m) (q ^ m)

/-- Defining formula for `LaurentSeries.jPair`. -/
theorem jPair_def {R : Type*} [CommRing R] (r m : ℕ) (q : R⸨X⸩) :
    jPair r m q =
      qPochInf (q ^ r) (q ^ m) * qPochInf (q ^ (m - r)) (q ^ m) * qPochInf (q ^ m) (q ^ m) := rfl

/-- Reflection symmetry `jPair (m - r) m q = jPair r m q` for `r ≤ m`. -/
theorem jPair_symm {R : Type*} [CommRing R] {r m : ℕ} (hr : r ≤ m) (q : R⸨X⸩) :
    jPair (m - r) m q = jPair r m q := by
  rw [jPair_def, jPair_def, Nat.sub_sub_self hr, mul_comm (qPochInf (q ^ (m - r)) (q ^ m))]

/-- Factorization `jPair r m q = qBracket (q ^ r) (q ^ m) * jSeries m q` over `K` (`r ≤ m`). -/
theorem jPair_eq_qBracket_mul_jSeries {K : Type*} [Field K] {r m : ℕ} (hr : r ≤ m) {q : K⸨X⸩}
    (hq0 : q ≠ 0) : jPair r m q = qBracket (q ^ r) (q ^ m) * jSeries m q := by
  rw [jPair_def, qBracket_def, jSeries_def,
    show q ^ m / q ^ r = q ^ (m - r) by
      rw [div_eq_iff (pow_ne_zero r hq0), ← pow_add, Nat.sub_add_cancel hr]]

end QBracketAndJSeries

end LaurentSeries
