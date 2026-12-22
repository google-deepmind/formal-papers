module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PaperLib.NumberTheory.Analytic.CircleMethod.QuaternaryTheta
import PaperLib.NumberTheory.Analytic.GaussianTheta
import PaperLib.NumberTheory.Analytic.RomanoffSumset.SelbergSieveWeight
import PaperLib.NumberTheory.Analytic.RomanoffSumset.SingularSeriesFactor
import PaperLib.NumberTheory.Analytic.RomanoffSumset.WeightedTheta

/-!
# Four-Dimensional Selberg Sieve Bound for Prime Squares

Assembling the general Kloosterman asymptotic for Gaussian-weighted quaternary forms
(`CircleMethod.exists_weightedQuatCount_approx_balanced`), the finite-prime factorization and global
bound for the quaternary singular series (`SingularSeriesFactor`), and the four-dimensional
Selberg $\Lambda^2$-sieve (`SelbergSieve`, `SelbergSieveWeight`), we prove the uniform upper bound
$$\#\{(p_1, p_2, p_3, p_4) \in (P')^4 : p_1^2 + p_2^2 - p_3^2 - p_4^2 = m\}
  \le C \frac{Y^2}{(\log Y)^4} \prod_{p \mid |m|} \left(1 + \frac{26}{p}\right)$$
for all integers $Y \ge 4$ and $1 \le |m| \le 2 Y^2$, where
$P' = \{p \text{ prime} : \lfloor Y^{1/2000} \rfloor < p \le Y\}$.

## Main results

- `PaperLib.NumberTheory.RomanoffSumset.exists_card_prime_sq_sum_sub_eq_le`

## References

- J. Friedlander and H. Iwaniec, *Opera de Cribro*, AMS Colloquium Publications **57**,
  Amer. Math. Soc., Providence, RI, 2010. DOI: `10.1090/coll/057`.
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications **53**,
  Amer. Math. Soc., Providence, RI, 2004. DOI: `10.1090/coll/053`.
-/

public section

open Finset
open PaperLib.NumberTheory.Analytic PaperLib.NumberTheory.Analytic.RomanoffSumset

namespace PaperLib.NumberTheory.RomanoffSumset

/-! ### 1. Elementary Arithmetic, Prime, and Analytic Helpers -/

private lemma prime_ge_eleven_of_coprime_210 {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p 210) :
    11 ≤ p := by
  by_contra hlt
  have h2 := hp.two_le
  have hle : p ≤ 10 := by omega
  have hnd : ¬ p ∣ 210 := hp.coprime_iff_not_dvd.mp hcop
  interval_cases p
  · exact hnd (by norm_num)
  · exact hnd (by norm_num)
  · rcases hp.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> omega
  · exact hnd (by norm_num)
  · rcases hp.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> omega
  · exact hnd (by norm_num)
  · rcases hp.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 (by norm_num) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> omega

private lemma prime_coprime_210_mul_props {p M₀ : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (210 * M₀)) :
    11 ≤ p ∧ ¬ p ∣ M₀ := by
  have h210 : Nat.Coprime p 210 := hcop.coprime_dvd_right (dvd_mul_right 210 M₀)
  have hM : Nat.Coprime p M₀ := hcop.coprime_dvd_right (dvd_mul_left M₀ 210)
  exact ⟨prime_ge_eleven_of_coprime_210 hp h210, hp.coprime_iff_not_dvd.mp hM⟩

private lemma prime_dvd_finset_prod_nat {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {f : ι → ℕ} (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty] at h; exact absurd h hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, mem_insert_of_mem hi, hpi⟩

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma log_pow_four_le_rpow {Y : ℝ} (hY : 1 ≤ Y) :
    (Real.log Y) ^ 4 ≤ (200 : ℝ) ^ 4 * Y ^ ((31 : ℝ) / 1000) := by
  have hY_pos : 0 < Y := by linarith
  have h1 : Real.log (Y ^ ((1 : ℝ) / 200)) ≤ Y ^ ((1 : ℝ) / 200) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY_pos ((1 : ℝ) / 200))
    linarith
  rw [Real.log_rpow hY_pos] at h1
  have hlog : Real.log Y ≤ 200 * Y ^ ((1 : ℝ) / 200) := by linarith
  have h4 := pow_le_pow_left₀ (Real.log_nonneg hY) hlog 4
  rw [mul_pow, ← Real.rpow_natCast (Y ^ ((1 : ℝ) / 200)) 4, ← Real.rpow_mul hY_pos.le] at h4
  have hrpow_le : Y ^ ((1 : ℝ) / 200 * (4 : ℕ)) ≤ Y ^ ((31 : ℝ) / 1000) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  exact h4.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))

private lemma exists_cutoff_Y₀ :
    ∃ Y₀ : ℕ, 4 ≤ Y₀ ∧
      ∀ Y : ℕ, Y₀ ≤ Y →
        4 ≤ Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000)) ∧
        Real.log (Y : ℝ) / 4000 ≤
          Real.log ((Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000)) : ℕ) : ℝ) := by
  obtain ⟨Y₀, hY₀⟩ := exists_nat_ge (max (4 : ℝ) ((2 : ℝ) ^ (4000 : ℕ)))
  have hY₀_4 : 4 ≤ Y₀ := by
    have : ((4 : ℕ) : ℝ) ≤ (Y₀ : ℝ) := by
      simpa using (le_max_left (4 : ℝ) ((2 : ℝ) ^ (4000 : ℕ))).trans hY₀
    exact_mod_cast this
  have hY₀_pow : (2 : ℝ) ^ (4000 : ℕ) ≤ (Y₀ : ℝ) :=
    (le_max_right (4 : ℝ) ((2 : ℝ) ^ (4000 : ℕ))).trans hY₀
  refine ⟨Y₀, hY₀_4, fun Y hY ↦ ?_⟩
  have hY4 : 4 ≤ Y := hY₀_4.trans hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hYR : (2 : ℝ) ^ (4000 : ℕ) ≤ (Y : ℝ) := hY₀_pow.trans (by exact_mod_cast hY)
  have hfl4 : 4 ≤ Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000)) := by
    rw [Nat.le_floor_iff (by positivity)]
    have h4 : ((4 : ℕ) : ℝ) = ((2 : ℝ) ^ (4000 : ℕ)) ^ ((1 : ℝ) / 2000) := by
      rw [← Real.rpow_natCast (2 : ℝ) 4000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((4000 : ℕ) : ℝ) * ((1 : ℝ) / 2000) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h4]
    exact Real.rpow_le_rpow (by positivity) hYR (by norm_num)
  have hlog : Real.log (Y : ℝ) / 4000 ≤
      Real.log ((Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000)) : ℕ) : ℝ) := by
    have hhalf : (2 : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 4000) := by
      have h2 : (2 : ℝ) = ((2 : ℝ) ^ (4000 : ℕ)) ^ ((1 : ℝ) / 4000) := by
        rw [← Real.rpow_natCast (2 : ℝ) 4000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((4000 : ℕ) : ℝ) * ((1 : ℝ) / 4000) = 1 by norm_num, Real.rpow_one]
      rw [h2]
      exact Real.rpow_le_rpow (by positivity) hYR (by norm_num)
    have hsq : (Y : ℝ) ^ ((1 : ℝ) / 2000) = ((Y : ℝ) ^ ((1 : ℝ) / 4000)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]; congr 1; norm_num
    have hsub : (Y : ℝ) ^ ((1 : ℝ) / 4000) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2000) - 1 := by
      rw [hsq]; nlinarith
    have hfl : (Y : ℝ) ^ ((1 : ℝ) / 2000) - 1 ≤
        (Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000)) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((Y : ℝ) ^ ((1 : ℝ) / 2000))]
    have hle : (Y : ℝ) ^ ((1 : ℝ) / 4000) ≤ (Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000)) : ℝ) :=
      hsub.trans hfl
    have hlog1 := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hle
    rw [Real.log_rpow hY_pos] at hlog1
    linarith
  exact ⟨hfl4, hlog⟩

private lemma squarefree_prod_primes' {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    Squarefree (∏ p ∈ A, p) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦
      (Nat.coprime_primes (hA p (mem_insert_self p s))
        (hA r (mem_insert_of_mem hr))).mpr (ne_of_mem_of_not_mem hr hp).symm
    exact (Nat.squarefree_mul hcop).mpr
      ⟨(hA p (mem_insert_self p s)).squarefree, ih fun r hr ↦ hA r (mem_insert_of_mem hr)⟩

private lemma squarefree_lcm_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  intro p hp
  by_contra hnu
  have hp1 : p ≠ 1 := fun h1 ↦ hnu (isUnit_iff_eq_one.mpr h1)
  obtain ⟨q, hq_prime, hqp⟩ := Nat.exists_prime_and_dvd hp1
  have hq2 : q * q ∣ Nat.lcm a b := (mul_dvd_mul hqp hqp).trans hp
  have hq2_a_or_b : q ^ 2 ∣ a ∨ q ^ 2 ∣ b := by
    have hna : a ≠ 0 := ha.ne_zero
    have hnb : b ≠ 0 := hb.ne_zero
    have hnl : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero hna hnb
    have hle : 2 ≤ (Nat.lcm a b).factorization q :=
      (hq_prime.pow_dvd_iff_le_factorization hnl).mp (by simpa [sq] using hq2)
    rw [Nat.factorization_lcm hna hnb, Finsupp.sup_apply] at hle
    rcases le_max_iff.mp hle with h1 | h2
    · exact Or.inl ((hq_prime.pow_dvd_iff_le_factorization hna).mpr h1)
    · exact Or.inr ((hq_prime.pow_dvd_iff_le_factorization hnb).mpr h2)
  rcases hq2_a_or_b with h1 | h2
  · exact hq_prime.ne_one (Nat.isUnit_iff.mp (ha q (by simpa [sq] using h1)))
  · exact hq_prime.ne_one (Nat.isUnit_iff.mp (hb q (by simpa [sq] using h2)))

private lemma fifteen_pow_card_primeFactors_le_sq {d : ℕ} (hd_sf : Squarefree d)
    (hd_cop : Nat.Coprime d 210) :
    15 ^ d.primeFactors.card ≤ d ^ 2 := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sf
  have hsq : ∏ p ∈ d.primeFactors, p ^ 2 = d ^ 2 := by
    rw [Finset.prod_pow, hprod]
  rw [← hsq, ← Finset.prod_const]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h11 := prime_ge_eleven_of_coprime_210 hp'
    (hd_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  nlinarith

/-! ### 2. Gaussian Weight, Box Limit to `weightedDiagQuadCount`, and Inclusion–Exclusion -/

private noncomputable def gaussWt (Y : ℝ) (y : Fin 4 → ℤ) : ℝ :=
  Real.exp (-Real.pi * (Y ^ (-2 : ℤ)) * ∑ j : Fin 4, (y j : ℝ) ^ 2)

private lemma gaussWt_nonneg (Y : ℝ) (y : Fin 4 → ℤ) : 0 ≤ gaussWt Y y :=
  (Real.exp_pos _).le

private lemma summable_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2)) :=
  summable_exp_neg_mul_int_sq hc

private lemma summable_gaussWt {Y : ℝ} (hY : 0 < Y) :
    Summable (fun y : Fin 4 → ℤ ↦ gaussWt Y y) := by
  set c := Real.pi * Y ^ (-2 : ℤ)
  have hc : 0 < c := mul_pos Real.pi_pos (zpow_pos hY (-2))
  have h1 : Summable (fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := summable_exp_neg_sq hc
  have h2 : Summable (fun p : ℤ × ℤ ↦
      Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have h4 : Summable (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      (Real.exp (-c * (p.1.1 : ℝ) ^ 2) * Real.exp (-c * (p.1.2 : ℝ) ^ 2)) *
      (Real.exp (-c * (p.2.1 : ℝ) ^ 2) * Real.exp (-c * (p.2.2 : ℝ) ^ 2))) :=
    h2.mul_of_nonneg h2 (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  let e : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
    { toFun := fun y ↦ ((y 0, y 1), (y 2, y 3))
      invFun := fun p ↦ ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hcomp := h4.comp_injective e.injective
  refine hcomp.congr fun y ↦ ?_
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, gaussWt]
  rw [Fin.sum_univ_four, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; dsimp only [c]; ring

private def boxFin4 (B : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)

private lemma tendsto_boxFin4 :
    Filter.Tendsto boxFin4 Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup fun y ↦ Finset.univ.sup fun j : Fin 4 ↦ (y j).natAbs, fun B hB y hy ↦ ?_⟩
  rw [boxFin4, Fintype.mem_piFinset]
  intro j
  have hj1 : (y j).natAbs ≤ Finset.univ.sup fun k : Fin 4 ↦ (y k).natAbs :=
    Finset.le_sup (f := fun k : Fin 4 ↦ (y k).natAbs) (mem_univ j)
  have hj2 : (Finset.univ.sup fun k : Fin 4 ↦ (y k).natAbs) ≤
      s.sup fun z ↦ Finset.univ.sup fun k : Fin 4 ↦ (z k).natAbs :=
    Finset.le_sup (f := fun z ↦ Finset.univ.sup fun k : Fin 4 ↦ (z k).natAbs) hy
  have hle : (y j).natAbs ≤ B := (hj1.trans hj2).trans hB
  have hleZ : (-(B : ℤ) ≤ y j ∧ y j ≤ (B : ℤ)) := by
    have : |y j| ≤ (B : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hle
    exact abs_le.mp this
  exact mem_Icc.mpr hleZ

private lemma tendsto_box_sum_weightedQuatCount {D : Fin 4 → ℕ} (hD : ∀ j, 1 ≤ D j)
    (m : ℤ) {Y : ℝ} (hY : 0 < Y) :
    Filter.Tendsto
      (fun B : ℕ ↦ ∑ y ∈ ((boxFin4 B).filter fun y ↦
          (∑ j : Fin 4, quatSignInt j * (y j) ^ 2) = m).filter
          (fun y ↦ ∀ j : Fin 4, (D j : ℤ) ∣ y j), gaussWt Y y)
      Filter.atTop (nhds (weightedDiagQuadCount quatSignInt D m Y)) := by
  let F : (Fin 4 → ℤ) → ℝ := fun y ↦
    if (∑ j : Fin 4, quatSignInt j * (y j) ^ 2) = m ∧ ∀ j : Fin 4, (D j : ℤ) ∣ y j then
      gaussWt Y y
    else 0
  have hsumF : Summable F :=
    Summable.of_nonneg_of_le
      (fun y ↦ by dsimp only [F]; split_ifs <;> [exact gaussWt_nonneg Y y; exact le_rfl])
      (fun y ↦ by dsimp only [F]; split_ifs <;> [exact le_rfl; exact gaussWt_nonneg Y y])
      (summable_gaussWt hY)
  have htsum_eq : ∑' y : Fin 4 → ℤ, F y = weightedDiagQuadCount quatSignInt D m Y := by
    rw [weightedDiagQuadCount_def]
    let ι : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun x j ↦ (D j : ℤ) * x j
    have hinj : Function.Injective ι := fun x₁ x₂ h ↦ funext fun j ↦
      mul_left_cancel₀ (Int.natCast_ne_zero.mpr (by have := hD j; omega)) (congrFun h j)
    have hsupp : Function.support F ⊆ Set.range ι := fun y hy ↦ by
      have hcond : (∑ j : Fin 4, quatSignInt j * (y j) ^ 2) = m ∧
          ∀ j : Fin 4, (D j : ℤ) ∣ y j := by
        by_contra h; exact hy (by simp [F, h])
      exact ⟨fun j ↦ y j / (D j : ℤ), funext fun j ↦ Int.mul_ediv_cancel' (hcond.2 j)⟩
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun x ↦ ?_
    have hdvd : ∀ j : Fin 4, (D j : ℤ) ∣ (D j : ℤ) * x j := fun j ↦ dvd_mul_right _ _
    simp only [F, ι, hdvd, implies_true, and_true, gaussWt]
  have hhas : HasSum F (weightedDiagQuadCount quatSignInt D m Y) := htsum_eq ▸ hsumF.hasSum
  have hcomp := hhas.comp tendsto_boxFin4
  refine hcomp.congr fun B ↦ ?_
  dsimp only [Function.comp_apply, F]
  rw [Finset.filter_filter, ← Finset.sum_filter]

private def neSubsets4 : Finset (Finset (Fin 4)) :=
  (Finset.univ : Finset (Fin 4)).powerset.erase ∅

private lemma card_neSubsets4 : neSubsets4.card = 15 := by
  decide

private lemma indicator_exists_dvd_eq_sum_neSubsets4 (p : ℕ) (y : Fin 4 → ℤ) :
    (if ∃ j : Fin 4, (p : ℤ) ∣ y j then (1 : ℝ) else 0) =
      ∑ J : ↥neSubsets4,
        (-1 : ℝ) ^ (J.val.card - 1) * (if ∀ j ∈ J.val, (p : ℤ) ∣ y j then (1 : ℝ) else 0) := by
  let Z : Finset (Fin 4) := Finset.univ.filter fun j ↦ (p : ℤ) ∣ y j
  rw [Finset.sum_coe_sort neSubsets4
    (fun J ↦ (-1 : ℝ) ^ (J.card - 1) * (if ∀ j ∈ J, (p : ℤ) ∣ y j then (1 : ℝ) else 0))]
  have hrew : ∑ J ∈ neSubsets4,
        (-1 : ℝ) ^ (J.card - 1) * (if ∀ j ∈ J, (p : ℤ) ∣ y j then (1 : ℝ) else 0) =
      ∑ J ∈ Z.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hfilt : neSubsets4.filter (fun J ↦ ∀ j ∈ J, (p : ℤ) ∣ y j) = Z.powerset.erase ∅ := by
      ext J; simp [neSubsets4, Z, Finset.subset_iff]
    rw [hfilt]
  rw [hrew]
  by_cases hZ : Z = ∅
  · have hno : ¬ ∃ j : Fin 4, (p : ℤ) ∣ y j := by
      rintro ⟨j, hj⟩
      have : j ∈ Z := mem_filter.mpr ⟨mem_univ j, hj⟩
      rw [hZ] at this; exact Finset.notMem_empty j this
    simp [hZ, hno]
  · have hex : ∃ j : Fin 4, (p : ℤ) ∣ y j := by
      obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hZ
      exact ⟨j, (mem_filter.mp hj).2⟩
    simp only [hex, ↓reduceIte]
    have hzero : ∑ J ∈ Z.powerset, (-1 : ℝ) ^ J.card = 0 := by
      have h1 : ∏ _j ∈ Z, ((-1 : ℝ) + (1 : ℝ)) = 0 := by
        obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hZ
        rw [← Finset.mul_prod_erase Z _ hj]; ring
      rw [Finset.prod_add] at h1
      simpa [Finset.prod_const] using h1
    have hsplit := Finset.add_sum_erase Z.powerset (fun J ↦ (-1 : ℝ) ^ J.card)
      (Finset.empty_mem_powerset Z)
    rw [Finset.card_empty, pow_zero, hzero] at hsplit
    have hneg : ∑ J ∈ Z.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1) =
        -(∑ J ∈ Z.powerset.erase ∅, (-1 : ℝ) ^ J.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hpos : 1 ≤ J.card := Finset.card_pos.mpr
        (Finset.ne_empty_iff_nonempty.mp (mem_erase.mp hJ).1)
      conv_rhs => rw [show J.card = (J.card - 1) + 1 by omega, pow_succ]
      ring
    linarith

private lemma dvd_prod_natAbs_iff_forall_primeFactors {d : ℕ} (hd_sf : Squarefree d)
    (y : Fin 4 → ℤ) :
    d ∣ (∏ j : Fin 4, (y j).natAbs) ↔
      ∀ p ∈ d.primeFactors, ∃ j : Fin 4, (p : ℤ) ∣ y j := by
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sf
  constructor
  · intro hdvd p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp_prod : p ∣ ∏ j : Fin 4, (y j).natAbs := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
    obtain ⟨j, _, hpj⟩ := prime_dvd_finset_prod_nat hp' hp_prod
    exact ⟨j, Int.natCast_dvd.mpr hpj⟩
  · intro hall
    rw [← hd_prod]
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ ∏ j : Fin 4, (y j).natAbs) →
        (∏ p ∈ S, p) ∣ ∏ j : Fin 4, (y j).natAbs := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hp ih =>
        intro hS
        rw [Finset.prod_insert hp]
        have hcop : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦
          (Nat.coprime_primes (hS p (mem_insert_self p s)).1
            (hS r (mem_insert_of_mem hr)).1).mpr (ne_of_mem_of_not_mem hr hp).symm
        exact hcop.mul_dvd_of_dvd_of_dvd (hS p (mem_insert_self p s)).2
          (ih fun r hr ↦ hS r (mem_insert_of_mem hr))
    refine haux d.primeFactors fun p hp ↦ ?_
    obtain ⟨j, hj⟩ := hall p hp
    exact ⟨Nat.prime_of_mem_primeFactors hp,
      (Int.natCast_dvd.mp hj).trans (Finset.dvd_prod_of_mem _ (mem_univ j))⟩

private def tupleDivisor (d : ℕ) (I : d.primeFactors → ↥neSubsets4) (j : Fin 4) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p ↦ ∃ hp : p ∈ d.primeFactors, j ∈ (I ⟨p, hp⟩).val), p

private lemma tupleDivisor_eq_Iext (d : ℕ) (I : d.primeFactors → ↥neSubsets4) (j : Fin 4) :
    tupleDivisor d I j =
      ∏ p ∈ d.primeFactors.filter
        (fun p ↦ j ∈ (if hp : p ∈ d.primeFactors then (I ⟨p, hp⟩).val else ∅)), p := by
  dsimp only [tupleDivisor]
  congr 1; ext p; simp only [mem_filter]
  constructor
  · rintro ⟨hp, _, hj⟩; exact ⟨hp, by simp [hp, hj]⟩
  · rintro ⟨hp, hj⟩; exact ⟨hp, hp, by simpa [hp] using hj⟩

private lemma tupleDivisor_props {d : ℕ} (hd_sf : Squarefree d)
    (I : d.primeFactors → ↥neSubsets4) (j : Fin 4) :
    Squarefree (tupleDivisor d I j) ∧ 1 ≤ tupleDivisor d I j ∧ tupleDivisor d I j ∣ d := by
  refine ⟨squarefree_prod_primes' fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
    Finset.one_le_prod fun p hp ↦
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le, ?_⟩
  have hsub : tupleDivisor d I j ∣ ∏ p ∈ d.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  rwa [Nat.prod_primeFactors_of_squarefree hd_sf] at hsub

private lemma box_div_sum_eq_incl_excl {d : ℕ} (hd_sf : Squarefree d) (B : ℕ) (m : ℤ) (Y : ℝ) :
    let S_B := (boxFin4 B).filter fun y ↦ (∑ j : Fin 4, quatSignInt j * (y j) ^ 2) = m
    (∑ y ∈ S_B.filter (fun y ↦ d ∣ ∏ j : Fin 4, (y j).natAbs), gaussWt Y y) =
      ∑ I : d.primeFactors → ↥neSubsets4,
        (∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
          ∑ y ∈ S_B.filter (fun y ↦ ∀ j : Fin 4, (tupleDivisor d I j : ℤ) ∣ y j), gaussWt Y y := by
  intro S_B
  have hpt : ∀ y : Fin 4 → ℤ,
      (if d ∣ ∏ j : Fin 4, (y j).natAbs then (1 : ℝ) else 0) =
        ∑ I : d.primeFactors → ↥neSubsets4,
          (∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
            (if ∀ j : Fin 4, (tupleDivisor d I j : ℤ) ∣ y j then (1 : ℝ) else 0) := by
    intro y
    have hprod_ind : (if d ∣ ∏ j : Fin 4, (y j).natAbs then (1 : ℝ) else 0) =
        ∏ p : d.primeFactors, if ∃ j : Fin 4, (p.val : ℤ) ∣ y j then (1 : ℝ) else 0 := by
      have hdvd_iff := dvd_prod_natAbs_iff_forall_primeFactors hd_sf y
      split_ifs with hdvd
      · have hall := hdvd_iff.mp hdvd
        symm; exact Finset.prod_eq_one fun p _ ↦ by
          split_ifs with hpj
          · rfl
          · exact absurd (hall p.val p.property) hpj
      · have hnot : ¬ ∀ p ∈ d.primeFactors, ∃ j : Fin 4, (p : ℤ) ∣ y j := mt hdvd_iff.mpr hdvd
        push Not at hnot
        rcases hnot with ⟨p, hp, hno⟩
        symm; exact Finset.prod_eq_zero (mem_univ (⟨p, hp⟩ : d.primeFactors)) (by
          split_ifs with hpj
          · exact absurd hpj (by push Not; exact hno)
          · rfl)
    rw [hprod_ind]
    simp_rw [indicator_exists_dvd_eq_sum_neSubsets4]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    have hiff : (∀ p : d.primeFactors, ∀ j ∈ (I p).val, (p.val : ℤ) ∣ y j) ↔
        ∀ j : Fin 4, (tupleDivisor d I j : ℤ) ∣ y j := by
      constructor
      · intro h j
        have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p : ℤ) ∣ y j) →
            ((∏ p ∈ S, p : ℕ) : ℤ) ∣ y j := by
          intro S; induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert p s hp ih =>
            intro hS; rw [Finset.prod_insert hp, Nat.cast_mul]
            have hcop : Nat.Coprime p (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦
              (Nat.coprime_primes (hS p (mem_insert_self p s)).1
                (hS r (mem_insert_of_mem hr)).1).mpr (ne_of_mem_of_not_mem hr hp).symm
            exact (Int.natCast_dvd.mpr
              (hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (hS p (mem_insert_self p s)).2)
                (Int.natCast_dvd.mp (ih fun r hr ↦ hS r (mem_insert_of_mem hr)))))
        refine haux _ fun p hp ↦ ?_
        rcases mem_filter.mp hp with ⟨hpd, _, hj⟩
        exact ⟨Nat.prime_of_mem_primeFactors hpd, h ⟨p, hpd⟩ j hj⟩
      · intro h ⟨p, hp⟩ j hj
        have hpd : p ∣ tupleDivisor d I j :=
          Finset.dvd_prod_of_mem (fun q ↦ q) (mem_filter.mpr ⟨hp, hp, hj⟩)
        exact (Int.ofNat_dvd.mpr hpd).trans (h j)
    split_ifs with hcond
    · have h' := hiff.mpr hcond
      exact Finset.prod_eq_one fun p _ ↦ by
        split_ifs with hpj
        · rfl
        · exact absurd (h' p) hpj
    · have h' : ¬ ∀ p : d.primeFactors, ∀ j ∈ (I p).val, (p.val : ℤ) ∣ y j := mt hiff.mp hcond
      push Not at h'
      rcases h' with ⟨p, hno⟩
      exact Finset.prod_eq_zero (mem_univ p) (by
        split_ifs with hpj
        · rcases hno with ⟨j, hj, hnd⟩; exact absurd (hpj j hj) hnd
        · rfl)
  calc (∑ y ∈ S_B.filter (fun y ↦ d ∣ ∏ j : Fin 4, (y j).natAbs), gaussWt Y y)
      = ∑ y ∈ S_B, gaussWt Y y * (if d ∣ ∏ j : Fin 4, (y j).natAbs then (1 : ℝ) else 0) := by
          simp_rw [mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter]
    _ = ∑ y ∈ S_B, ∑ I : d.primeFactors → ↥neSubsets4,
          (∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
            (gaussWt Y y *
              (if ∀ j : Fin 4, (tupleDivisor d I j : ℤ) ∣ y j then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hpt y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ I : d.primeFactors → ↥neSubsets4,
          (∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
            ∑ y ∈ S_B, gaussWt Y y *
              (if ∀ j : Fin 4, (tupleDivisor d I j : ℤ) ∣ y j then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
    _ = _ := by
          refine Finset.sum_congr rfl fun I _ ↦ congrArg _ ?_
          simp_rw [mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter]

private lemma prime_tuple_card_le_sieve_weightedQuatCount {Y : ℕ} (hY : 4 ≤ Y)
    {m : ℤ} (_hm : 1 ≤ |m|) (hz : 1 ≤ Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000))) :
    let z := Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000))
    let M := 210 * m.natAbs
    let g := fun p ↦ quatLocalDensity p m
    let P' := (Finset.Ioc z Y).filter Nat.Prime
    Real.exp (-4 * Real.pi) *
      ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
        fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
          (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card : ℝ) ≤
      ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
        selbergLambda g z M d₁ * selbergLambda g z M d₂ *
          ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
            (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
              weightedDiagQuadCount quatSignInt (tupleDivisor (Nat.lcm d₁ d₂) I) m (Y : ℝ) := by
  intro z M g P'
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1 := fun p hp hcop ↦ by
    rcases prime_coprime_210_mul_props hp hcop with ⟨h11, hnd⟩
    have hpm : ¬ ((p : ℤ) ∣ m) := fun h ↦ hnd (Int.natCast_dvd.mp h)
    have hb := quatLocalDensity_bounds hp h11 hpm
    exact ⟨hb.1, hb.2.1⟩
  have hB_bound : ∀ B : ℕ, Y ≤ B →
      Real.exp (-4 * Real.pi) *
        ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
          fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
            (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card : ℝ) ≤
        ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
          selbergLambda g z M d₁ * selbergLambda g z M d₂ *
            ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
              (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                ∑ y ∈ ((boxFin4 B).filter fun y ↦
                    (∑ j : Fin 4, quatSignInt j * (y j) ^ 2) = m).filter
                    (fun y ↦ ∀ j : Fin 4, (tupleDivisor (Nat.lcm d₁ d₂) I j : ℤ) ∣ y j),
                  gaussWt (Y : ℝ) y := by
    intro B hYB
    let S_B := (boxFin4 B).filter fun y ↦ (∑ j : Fin 4, quatSignInt j * (y j) ^ 2) = m
    have hsieve := selberg_sifted_sum_le S_B (gaussWt (Y : ℝ))
      (fun _ _ ↦ gaussWt_nonneg (Y : ℝ) _) (fun y ↦ ∏ j : Fin 4, (y j).natAbs) g z M hz hg
    let T := ((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
      fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 - (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m
    let emb : ((ℕ × ℕ) × (ℕ × ℕ)) → (Fin 4 → ℤ) :=
      fun t ↦ ![(t.1.1 : ℤ), (t.1.2 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]
    have hemb_inj : Set.InjOn emb (↑T : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
      intro t₁ _ t₂ _ heq
      have h0 : (t₁.1.1 : ℤ) = (t₂.1.1 : ℤ) := congrFun heq 0
      have h1 : (t₁.1.2 : ℤ) = (t₂.1.2 : ℤ) := congrFun heq 1
      have h2 : (t₁.2.1 : ℤ) = (t₂.2.1 : ℤ) := congrFun heq 2
      have h3 : (t₁.2.2 : ℤ) = (t₂.2.2 : ℤ) := congrFun heq 3
      exact Prod.ext (Prod.ext (Int.ofNat.inj h0) (Int.ofNat.inj h1))
        (Prod.ext (Int.ofNat.inj h2) (Int.ofNat.inj h3))
    have hemb_mem : ∀ t ∈ T, emb t ∈ S_B.filter
        (fun y ↦ ∀ p ≤ z, p.Prime → Nat.Coprime p M → ¬ p ∣ ∏ j : Fin 4, (y j).natAbs) := by
      intro t ht
      rcases mem_filter.mp ht with ⟨htP, hteq⟩
      rcases mem_product.mp htP with ⟨h12, h34⟩
      rcases mem_product.mp h12 with ⟨hp1, hp2⟩
      rcases mem_product.mp h34 with ⟨hp3, hp4⟩
      have hmemP : ∀ j : Fin 4, (emb t j).natAbs ∈ P' := fun j ↦ by
        fin_cases j <;> simpa [emb]
      have hbox : emb t ∈ boxFin4 B := by
        rw [boxFin4, Fintype.mem_piFinset]
        intro j
        have hjY : (emb t j).natAbs ≤ Y := (mem_Ioc.mp (mem_filter.mp (hmemP j)).1).2
        have hjB : |emb t j| ≤ (B : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hjY.trans hYB
        exact mem_Icc.mpr (abs_le.mp hjB)
      have hsum_eq : (∑ j : Fin 4, quatSignInt j * (emb t j) ^ 2) = m := by
        rw [Fin.sum_univ_four]
        simp only [quatSignInt_zero, quatSignInt_one, quatSignInt_two, quatSignInt_three,
          emb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hbox, hsum_eq⟩, fun p hpz hp' _ hpd ↦ ?_⟩
      obtain ⟨j, _, hpj⟩ := prime_dvd_finset_prod_nat hp' hpd
      have hjP := hmemP j
      have hj_prime : (emb t j).natAbs.Prime := (mem_filter.mp hjP).2
      have hj_gt : z < (emb t j).natAbs := (mem_Ioc.mp (mem_filter.mp hjP).1).1
      have heq := (Nat.prime_dvd_prime_iff_eq hp' hj_prime).mp hpj
      omega
    have hwt_ge : ∀ t ∈ T, Real.exp (-4 * Real.pi) ≤ gaussWt (Y : ℝ) (emb t) := by
      intro t ht
      rcases mem_filter.mp ht with ⟨htP, _⟩
      rcases mem_product.mp htP with ⟨h12, h34⟩
      rcases mem_product.mp h12 with ⟨hp1, hp2⟩
      rcases mem_product.mp h34 with ⟨hp3, hp4⟩
      have hle_j : ∀ j : Fin 4, ((emb t j : ℝ) ^ 2) ≤ (Y : ℝ) ^ 2 := fun j ↦ by
        have hY1 : (emb t j).natAbs ≤ Y := by
          fin_cases j
          · exact (mem_Ioc.mp (mem_filter.mp hp1).1).2
          · exact (mem_Ioc.mp (mem_filter.mp hp2).1).2
          · exact (mem_Ioc.mp (mem_filter.mp hp3).1).2
          · exact (mem_Ioc.mp (mem_filter.mp hp4).1).2
        have hY_R : |(emb t j : ℝ)| ≤ (Y : ℝ) := by
          have h1 : (|emb t j| : ℤ) ≤ (Y : ℤ) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast hY1
          have h2 : ((|emb t j| : ℤ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h1
          simpa only [Int.cast_abs] using h2
        exact sq_le_sq.mpr (by rw [abs_of_pos hY_pos]; exact hY_R)
      have hsum_le : ∑ j : Fin 4, (emb t j : ℝ) ^ 2 ≤ 4 * (Y : ℝ) ^ 2 := by
        calc ∑ j : Fin 4, (emb t j : ℝ) ^ 2 ≤ ∑ _j : Fin 4, (Y : ℝ) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hle_j j
          _ = 4 * (Y : ℝ) ^ 2 := by simp
      dsimp only [gaussWt]
      refine Real.exp_le_exp.mpr ?_
      have hpiY : 0 ≤ Real.pi * (Y : ℝ) ^ (-2 : ℤ) :=
        mul_nonneg Real.pi_pos.le (zpow_nonneg hY_pos.le _)
      have hcancel : -Real.pi * (Y : ℝ) ^ (-2 : ℤ) * (4 * (Y : ℝ) ^ 2) = -4 * Real.pi := by
        rw [zpow_neg, zpow_two, ← sq]; field_simp [hY_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_left hsum_le hpiY]
    have hLHS : Real.exp (-4 * Real.pi) * (T.card : ℝ) ≤
        ∑ y ∈ S_B.filter
          (fun y ↦ ∀ p ≤ z, p.Prime → Nat.Coprime p M → ¬ p ∣ ∏ j : Fin 4, (y j).natAbs),
          gaussWt (Y : ℝ) y := by
      calc Real.exp (-4 * Real.pi) * (T.card : ℝ)
          = ∑ _t ∈ T, Real.exp (-4 * Real.pi) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ T, gaussWt (Y : ℝ) (emb t) := Finset.sum_le_sum hwt_ge
        _ = ∑ y ∈ T.image emb, gaussWt (Y : ℝ) y := (Finset.sum_image hemb_inj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hemb_mem)
              fun _ _ _ ↦ gaussWt_nonneg (Y : ℝ) _
    have hRHS_eq :
        (∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
          selbergLambda g z M d₁ * selbergLambda g z M d₂ *
            ∑ y ∈ S_B.filter (fun y ↦ Nat.lcm d₁ d₂ ∣ ∏ j : Fin 4, (y j).natAbs),
              gaussWt (Y : ℝ) y) =
        ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
          selbergLambda g z M d₁ * selbergLambda g z M d₂ *
            ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
              (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                ∑ y ∈ S_B.filter
                  (fun y ↦ ∀ j : Fin 4, (tupleDivisor (Nat.lcm d₁ d₂) I j : ℤ) ∣ y j),
                  gaussWt (Y : ℝ) y := by
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
      have hd₁_sf : Squarefree d₁ := by
        have := hd₁; rw [sieveSet_def] at this; exact (mem_filter.mp this).2.1
      have hd₂_sf : Squarefree d₂ := by
        have := hd₂; rw [sieveSet_def] at this; exact (mem_filter.mp this).2.1
      rw [box_div_sum_eq_incl_excl (squarefree_lcm_of_squarefree hd₁_sf hd₂_sf)]
    exact (hLHS.trans hsieve).trans_eq hRHS_eq
  have htendsto : Filter.Tendsto
      (fun B : ℕ ↦ ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
        selbergLambda g z M d₁ * selbergLambda g z M d₂ *
          ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
            (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
              ∑ y ∈ ((boxFin4 B).filter fun y ↦
                  (∑ j : Fin 4, quatSignInt j * (y j) ^ 2) = m).filter
                  (fun y ↦ ∀ j : Fin 4, (tupleDivisor (Nat.lcm d₁ d₂) I j : ℤ) ∣ y j),
                gaussWt (Y : ℝ) y)
      Filter.atTop
      (nhds (∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
        selbergLambda g z M d₁ * selbergLambda g z M d₂ *
          ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
            (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
              weightedDiagQuadCount quatSignInt (tupleDivisor (Nat.lcm d₁ d₂) I) m (Y : ℝ))) := by
    refine tendsto_finset_sum_real _ fun d₁ hd₁ ↦ tendsto_finset_sum_real _ fun d₂ hd₂ ↦ ?_
    refine Filter.Tendsto.const_mul _ (tendsto_finset_sum_real _ fun I _ ↦ ?_)
    have hd₁_sf : Squarefree d₁ := by
      have := hd₁; rw [sieveSet_def] at this; exact (mem_filter.mp this).2.1
    have hd₂_sf : Squarefree d₂ := by
      have := hd₂; rw [sieveSet_def] at this; exact (mem_filter.mp this).2.1
    refine Filter.Tendsto.const_mul _ ?_
    exact tendsto_box_sum_weightedQuatCount
      (fun j ↦ (tupleDivisor_props (squarefree_lcm_of_squarefree hd₁_sf hd₂_sf) I j).2.1) m hY_pos
  exact ge_of_tendsto htendsto (Filter.eventually_atTop.mpr ⟨Y, hB_bound⟩)

/-! ### 3. Main Term Evaluation and Four-Dimensional Selberg Bound -/

private noncomputable def singularSeries (D : Fin 4 → ℕ) (m : ℤ) : ℂ :=
  PaperLib.NumberTheory.Analytic.CircleMethod.singularSeries
    (fun j ↦ quatSignInt j * (D j : ℤ) ^ 2) m

private lemma singularSeries_def (D : Fin 4 → ℕ) (m : ℤ) :
    singularSeries D m =
      ∑' q : ℕ, if q = 0 then 0 else quatKloostermanSum q D 0 m 0 / (q : ℂ) ^ 4 := by
  rw [singularSeries, PaperLib.NumberTheory.Analytic.CircleMethod.singularSeries_def]
  refine tsum_congr fun q ↦ ?_
  split_ifs with hq0
  · rfl
  · congr 1
    rw [PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadKloostermanSum_def,
      quatKloostermanSum_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hs : quatSignInt j = quatSign j := by
        fin_cases j <;>
          simp [quatSignInt_zero, quatSignInt_one, quatSignInt_two, quatSignInt_three]
      rw [hs]; ring_nf
    · congr 1; ring

private lemma exists_weightedQuatCount_approx :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Fin 4 → ℕ), (∀ j, Squarefree (D j) ∧ 1 ≤ D j) →
      ∀ (Y : ℝ), 2 ≤ Y → ∀ (m : ℤ), 1 ≤ |m| → (|m| : ℝ) ≤ 2 * Y ^ 2 →
        |weightedDiagQuadCount quatSignInt D m Y -
          (Real.pi / 2) * Y ^ 2 * Real.exp (-Real.pi * (|m| : ℝ) / Y ^ 2) *
            ((singularSeries D m).re / ∏ j : Fin 4, (D j : ℝ))| ≤
          C * (∏ j : Fin 4, (D j : ℝ)) ^ 4 * Y ^ ((195 : ℝ) / 100) := by
  obtain ⟨C₀, hC₀, hgen⟩ :=
    PaperLib.NumberTheory.Analytic.CircleMethod.exists_weightedQuatCount_approx_balanced
      (ε := (7 : ℝ) / 100) (θ := (1 : ℝ) / 16) (by norm_num) (by norm_num)
  refine ⟨2 * C₀, by linarith, fun D hD Y hY m hm hmY ↦ ?_⟩
  let a : Fin 4 → ℤ := fun j ↦ quatSignInt j * (D j : ℤ) ^ 2
  have ha : ∀ j, a j ≠ 0 := fun j ↦ by
    have hDj : (D j : ℤ) ≠ 0 := by exact_mod_cast (by have := (hD j).2; omega : D j ≠ 0)
    have hqj : quatSignInt j ≠ 0 := by
      fin_cases j <;>
        simp [quatSignInt_zero, quatSignInt_one, quatSignInt_two, quatSignInt_three]
    exact mul_ne_zero hqj (pow_ne_zero 2 hDj)
  have hsign : ∀ j, PaperLib.NumberTheory.Analytic.CircleMethod.intSign (a j) = quatSignInt j :=
    fun j ↦ by
      have hsq : (0 : ℤ) < (D j : ℤ) ^ 2 :=
        sq_pos_of_pos (by exact_mod_cast (hD j).2)
      fin_cases j
      · simp only [a, Fin.zero_eta, Fin.isValue, quatSignInt_zero, one_mul]
        exact PaperLib.NumberTheory.Analytic.CircleMethod.intSign_eq_one_of_pos hsq
      · simp only [a, Fin.mk_one, Fin.isValue, quatSignInt_one, one_mul]
        exact PaperLib.NumberTheory.Analytic.CircleMethod.intSign_eq_one_of_pos hsq
      · simp only [a, Fin.reduceFinMk, Fin.isValue, quatSignInt_two, neg_one_mul]
        exact PaperLib.NumberTheory.Analytic.CircleMethod.intSign_eq_neg_one_of_neg
          (neg_lt_zero.mpr hsq)
      · simp only [a, Fin.reduceFinMk, Fin.isValue, quatSignInt_three, neg_one_mul]
        exact PaperLib.NumberTheory.Analytic.CircleMethod.intSign_eq_neg_one_of_neg
          (neg_lt_zero.mpr hsq)
  have hbal : ∑ j : Fin 4, PaperLib.NumberTheory.Analytic.CircleMethod.intSign (a j) = 0 := by
    simp_rw [hsign]; rw [Fin.sum_univ_four]
    simp [quatSignInt_zero, quatSignInt_one, quatSignInt_two, quatSignInt_three]
  let Y' : ℝ := Y / Real.sqrt Real.pi
  have hpi_gt1 : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hsqrt_gt1 : 1 < Real.sqrt Real.pi :=
    (Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) hpi_gt1)
  have hsqrt_lt2 : Real.sqrt Real.pi < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le hpi_lt4
  have hY'_ge1 : 1 ≤ Y' := by
    dsimp [Y']; rw [le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]; linarith
  have hY'_le_Y : Y' ≤ Y := div_le_self (by linarith) hsqrt_gt1.le
  have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm
  have happrox := hgen a ha hbal Y' hY'_ge1 m hm_ne
  have ha_natAbs : ∀ j, (a j).natAbs = D j ^ 2 := fun j ↦ by
    dsimp [a]
    have hq1 : (quatSignInt j).natAbs = 1 := by
      fin_cases j <;>
        simp [quatSignInt_zero, quatSignInt_one, quatSignInt_two, quatSignInt_three]
    rw [Int.natAbs_mul, hq1, one_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hY'2 : Y' ^ 2 = Y ^ 2 / Real.pi := by
    dsimp [Y']; rw [div_pow, Real.sq_sqrt Real.pi_pos.le]
  have hcount_eq : weightedDiagQuadCount quatSignInt D m Y =
      PaperLib.NumberTheory.Analytic.CircleMethod.weightedQuatCount a m Y' := by
    rw [weightedDiagQuadCount_def,
      PaperLib.NumberTheory.Analytic.CircleMethod.weightedQuatCount_def]
    refine tsum_congr fun x ↦ ?_
    have hcond : (∑ j : Fin 4, quatSignInt j * ((D j : ℤ) * x j) ^ 2) = m ↔
        (∑ j : Fin 4, a j * x j ^ 2) = m := by
      have : (∑ j : Fin 4, quatSignInt j * ((D j : ℤ) * x j) ^ 2) =
          ∑ j : Fin 4, a j * x j ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp [a]; ring
      rw [this]
    simp_rw [hcond]
    split_ifs with hcond'
    · congr 1
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hY_ne : Y ≠ 0 := by linarith
      have hsum_eq : ∑ j : Fin 4, (((a j).natAbs : ℝ) * (x j : ℝ) ^ 2) =
          ∑ j : Fin 4, (((D j : ℤ) * x j : ℤ) : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [ha_natAbs j]; push_cast; ring
      rw [hsum_eq, hY'2, zpow_neg, zpow_ofNat]; field_simp [hpi_ne, hY_ne]
    · rfl
  have hsqrt_eq : (∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)) = ∏ j : Fin 4, (D j : ℝ) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [ha_natAbs j, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hmain_eq : (Real.pi ^ 2 / 2) * Y' ^ 2 * Real.exp (-((m.natAbs : ℝ)) / Y' ^ 2) *
        ((PaperLib.NumberTheory.Analytic.CircleMethod.singularSeries a m).re /
          ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)) =
      (Real.pi / 2) * Y ^ 2 * Real.exp (-Real.pi * (|m| : ℝ) / Y ^ 2) *
        ((singularSeries D m).re / ∏ j : Fin 4, (D j : ℝ)) := by
    have hm_abs : (m.natAbs : ℝ) = (|m| : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp_eq : -((m.natAbs : ℝ)) / Y' ^ 2 = -Real.pi * (|m| : ℝ) / Y ^ 2 := by
      rw [hm_abs, hY'2]; field_simp [hpi_ne]
    rw [hsqrt_eq, hexp_eq, hY'2]
    change _ = _
    dsimp only [singularSeries, a]
    field_simp [hpi_ne]
  rw [← hcount_eq, hmain_eq] at happrox
  have ha32_le : (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) ≤
      (∏ j : Fin 4, (D j : ℝ)) ^ 4 := by
    have heq : (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) =
        (∏ j : Fin 4, (D j : ℝ)) ^ 3 := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [ha_natAbs j, Nat.cast_pow, ← Real.rpow_natCast (D j : ℝ) 2,
        ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hD_ge1 : (1 : ℝ) ≤ ∏ j : Fin 4, (D j : ℝ) := by
      simpa using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦
        (by exact_mod_cast (hD j).2 : (1 : ℝ) ≤ (D j : ℝ))
    rw [heq]; exact pow_le_pow_right₀ hD_ge1 (by norm_num)
  have hm_pow : (m.natAbs : ℝ) ^ ((1 : ℝ) / 16) ≤ 2 * Y ^ ((1 : ℝ) / 8) := by
    have hm_abs : (m.natAbs : ℝ) = (|m| : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 16) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 16 ≤ 1)).trans
        (by simp)
    calc (m.natAbs : ℝ) ^ ((1 : ℝ) / 16)
        ≤ (2 * Y ^ 2) ^ ((1 : ℝ) / 16) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (hm_abs.symm ▸ hmY) (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 16) * (Y ^ 2) ^ ((1 : ℝ) / 16) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 16) * Y ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul (by linarith)]; congr 2; norm_num
      _ ≤ 2 * Y ^ ((1 : ℝ) / 8) := by gcongr
  have hY'_pow : Y' ^ ((7 : ℝ) / 4 + 7 / 100) ≤ Y ^ ((7 : ℝ) / 4 + 7 / 100) :=
    Real.rpow_le_rpow (by linarith) hY'_le_Y (by norm_num)
  have hY_comb : Y ^ ((1 : ℝ) / 8) * Y ^ ((7 : ℝ) / 4 + 7 / 100) ≤ Y ^ ((195 : ℝ) / 100) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc |weightedDiagQuadCount quatSignInt D m Y -
          (Real.pi / 2) * Y ^ 2 * Real.exp (-Real.pi * (|m| : ℝ) / Y ^ 2) *
            ((singularSeries D m).re / ∏ j : Fin 4, (D j : ℝ))|
      ≤ C₀ * (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) *
          (m.natAbs : ℝ) ^ ((1 : ℝ) / 16) * Y' ^ ((7 : ℝ) / 4 + 7 / 100) := happrox
    _ ≤ C₀ * (∏ j : Fin 4, (D j : ℝ)) ^ 4 * (2 * Y ^ ((1 : ℝ) / 8)) *
          Y ^ ((7 : ℝ) / 4 + 7 / 100) := by gcongr
    _ = (2 * C₀) * (∏ j : Fin 4, (D j : ℝ)) ^ 4 *
          (Y ^ ((1 : ℝ) / 8) * Y ^ ((7 : ℝ) / 4 + 7 / 100)) := by ring
    _ ≤ (2 * C₀) * (∏ j : Fin 4, (D j : ℝ)) ^ 4 * Y ^ ((195 : ℝ) / 100) := by gcongr

private lemma incl_excl_singularSeries_eq {m : ℤ} (hm : m ≠ 0) {d : ℕ}
    (hd_sf : Squarefree d) (hd_cop : Nat.Coprime d (210 * m.natAbs)) :
    ∑ I : d.primeFactors → ↥neSubsets4,
        (∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
          ((singularSeries (tupleDivisor d I) m).re / ∏ j : Fin 4, (tupleDivisor d I j : ℝ)) =
      (singularSeries (fun _ ↦ 1) m).re * gMul (fun p ↦ quatLocalDensity p m) d := by
  have hterm : ∀ I : d.primeFactors → ↥neSubsets4,
      (singularSeries (tupleDivisor d I) m).re / (∏ j : Fin 4, (tupleDivisor d I j : ℝ)) =
        (singularSeries (fun _ ↦ 1) m).re *
          ∏ p : d.primeFactors,
            ((quatSubSolCountMod p.val m (I p).val : ℝ) / (quatSolCountMod p.val m : ℝ)) := by
    intro I
    let Iext : ℕ → Finset (Fin 4) := fun p ↦ if hp : p ∈ d.primeFactors then (I ⟨p, hp⟩).val else ∅
    have hD_eq : tupleDivisor d I = fun j ↦ ∏ p ∈ d.primeFactors.filter (fun p ↦ j ∈ Iext p), p :=
      funext fun j ↦ tupleDivisor_eq_Iext d I j
    have hC := singularSeries_div_prod_eq_mul_local hm hd_sf hd_cop Iext
    dsimp only at hC
    rw [← singularSeries_def, ← singularSeries_def, ← hD_eq] at hC
    have hD_cast : (∏ j : Fin 4, ((∏ p ∈ d.primeFactors.filter (fun p ↦ j ∈ Iext p), p : ℕ) : ℂ)) =
        ((∏ j : Fin 4, (tupleDivisor d I j : ℝ) : ℝ) : ℂ) := by
      have h1 : ∀ j : Fin 4,
          ((∏ p ∈ d.primeFactors.filter (fun p ↦ j ∈ Iext p), p : ℕ) : ℂ) =
          (tupleDivisor d I j : ℂ) := fun j ↦ by rw [tupleDivisor_eq_Iext]
      simp_rw [h1]; push_cast; rfl
    have hP_cast : (∏ p ∈ d.primeFactors,
          ((quatSubSolCountMod p m (Iext p) : ℂ) / (quatSolCountMod p m : ℂ))) =
        ((∏ p ∈ d.primeFactors,
          ((quatSubSolCountMod p m (Iext p) : ℝ) / (quatSolCountMod p m : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hD_cast, hP_cast] at hC
    have hre := congrArg Complex.re hC
    rw [Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hre
    rw [hre]
    congr 1
    rw [← Finset.prod_coe_sort d.primeFactors]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    dsimp only [Iext]; simp only [p.property, ↓reduceDIte]
  simp_rw [hterm]
  have hpull : ∑ I : d.primeFactors → ↥neSubsets4,
        (∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
          ((singularSeries (fun _ ↦ 1) m).re *
            ∏ p : d.primeFactors,
              ((quatSubSolCountMod p.val m (I p).val : ℝ) / (quatSolCountMod p.val m : ℝ))) =
      (singularSeries (fun _ ↦ 1) m).re *
        ∑ I : d.primeFactors → ↥neSubsets4,
          ∏ p : d.primeFactors,
            ((-1 : ℝ) ^ ((I p).val.card - 1) *
              ((quatSubSolCountMod p.val m (I p).val : ℝ) / (quatSolCountMod p.val m : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.prod_mul_distrib]; ring
  rw [hpull]
  congr 1
  rw [← Fintype.prod_sum (fun (p : d.primeFactors) (J : ↥neSubsets4) ↦
      (-1 : ℝ) ^ (J.val.card - 1) *
        ((quatSubSolCountMod p.val m J.val : ℝ) / (quatSolCountMod p.val m : ℝ))),
    gMul_def, ← Finset.prod_coe_sort d.primeFactors]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_coe_sort neSubsets4 (fun J ↦
    (-1 : ℝ) ^ (J.card - 1) * ((quatSubSolCountMod p.val m J : ℝ) / (quatSolCountMod p.val m : ℝ)))]
  have hsum_div : ∑ J ∈ neSubsets4,
        (-1 : ℝ) ^ (J.card -
            1) * ((quatSubSolCountMod p.val m J : ℝ) / (quatSolCountMod p.val m : ℝ)) =
      (∑ J ∈ neSubsets4, (-1 : ℝ) ^ (J.card - 1) * (quatSubSolCountMod p.val m J : ℝ)) /
        (quatSolCountMod p.val m : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_div, neSubsets4, ← quatDivSolCountMod_eq_sum_nonempty_powerset, quatLocalDensity_def]

private lemma selbergG_quatLocalDensity_ge {z : ℕ} {m : ℤ} :
    ∑ q ∈ sieveSet z (210 * m.natAbs), (4 : ℝ) ^ q.primeFactors.card / (q : ℝ) ≤
      selbergG (fun p ↦ quatLocalDensity p m) z (210 * m.natAbs) := by
  rw [selbergG_def]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have hq_sf : Squarefree q := by
    have := hq; rw [sieveSet_def] at this; exact (mem_filter.mp this).2.1
  have hq_cop : Nat.Coprime q (210 * m.natAbs) := by
    have := hq; rw [sieveSet_def] at this; exact (mem_filter.mp this).2.2
  have hprod_q : ((q : ℝ)) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq_sf]
  have h4q : (4 : ℝ) ^ q.primeFactors.card / (q : ℝ) =
      ∏ p ∈ q.primeFactors, (4 : ℝ) / (p : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, hprod_q]
  rw [h4q, wMul_def]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rcases prime_coprime_210_mul_props hp'
    (hq_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)) with ⟨h11, hnd⟩
  exact (quatLocalDensity_bounds hp' h11 (fun h ↦ hnd (Int.natCast_dvd.mp h))).2.2

private lemma prod_euler_three_eight_le_26 (m : ℤ) :
    (∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ))) *
        (∏ p ∈ m.natAbs.primeFactors, (1 + 8 / (p : ℝ))) ≤
      ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (1 + 3 / (p : ℝ)) * (1 + 8 / (p : ℝ)) =
      1 + 11 / (p : ℝ) + 24 / (p : ℝ) ^ 2 := by ring
  have h2 : 24 / (p : ℝ) ^ 2 ≤ 12 / (p : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  have h3 : (0 : ℝ) ≤ 3 / (p : ℝ) := by positivity
  have h4 : 11 / (p : ℝ) + 12 / (p : ℝ) + 3 / (p : ℝ) = 26 / (p : ℝ) := by ring
  linarith

/-! ### 4. Main Theorem -/

/-- Uniform upper bound for prime solutions of $p_1^2 + p_2^2 - p_3^2 - p_4^2 = m$:
there exists an absolute constant $C > 0$ such that for all integers $Y \ge 4$ and
$1 \le |m| \le 2 Y^2$,
$$\#\{(p_1, p_2, p_3, p_4) \in (P')^4 : p_1^2 + p_2^2 - p_3^2 - p_4^2 = m\}
  \le C \frac{Y^2}{(\log Y)^4} \prod_{p \mid |m|} \left(1 + \frac{26}{p}\right),$$
where $P' = \{p \text{ prime} : \lfloor Y^{1/2000} \rfloor < p \le Y\}$. -/
theorem exists_card_prime_sq_sum_sub_eq_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Y : ℕ), 4 ≤ Y →
      ∀ (m : ℤ), 1 ≤ |m| → |m| ≤ 2 * (Y : ℤ) ^ 2 →
        let P' := (Finset.Ioc (Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000))) Y).filter Nat.Prime
        ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
          fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
            (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card : ℝ) ≤
          C * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
            ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) := by
  obtain ⟨Cθ, hCθ, happrox⟩ := exists_weightedQuatCount_approx
  obtain ⟨c₀, hc₀, hsel4⟩ := exists_selbergG_four_ge
  obtain ⟨Y₀, _hY₀_ge4, hY₀_prop⟩ := exists_cutoff_Y₀
  let C_main : ℝ := Real.exp (4 * Real.pi) * (3 * Real.pi * c₀⁻¹ * (4000 : ℝ) ^ 4)
  let C_err : ℝ := Real.exp (4 * Real.pi) * (Cθ * (200 : ℝ) ^ 4)
  let C_small : ℝ := (Y₀ : ℝ) ^ 4 * (Real.log (Y₀ : ℝ)) ^ 4 / 16
  let C : ℝ := max (C_main + C_err) C_small
  have hC_pos : 0 < C := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    dsimp only [C_main, C_err]
    have := Real.pi_pos
    positivity
  refine ⟨C, hC_pos, fun Y hY m hm hmY ↦ ?_⟩
  intro P'
  have hY_R : (4 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
  have heuler26_ge1 : (1 : ℝ) ≤ ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) := by
    have h1 : (∏ _p ∈ m.natAbs.primeFactors, (1 : ℝ)) ≤
        ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun p _ ↦ by
        have hnn : (0 : ℝ) ≤ 26 / (p : ℝ) := by positivity
        linarith
    simpa using h1
  by_cases hbig : Y₀ ≤ Y
  · set z := Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000))
    set M := 210 * m.natAbs
    let g := fun p ↦ quatLocalDensity p m
    have hz4 : 4 ≤ z := (hY₀_prop Y hbig).1
    have hz1 : 1 ≤ z := le_trans (by decide : 1 ≤ 4) hz4
    have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm
    have hmAbs1 : 1 ≤ m.natAbs := Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])
    have hmY_R : (|m| : ℝ) ≤ 2 * (Y : ℝ) ^ 2 := by exact_mod_cast hmY
    have hlogz_ge : Real.log (Y : ℝ) / 4000 ≤ Real.log (z : ℝ) := (hY₀_prop Y hbig).2
    have hlogz_pos : 0 < Real.log (z : ℝ) :=
      lt_of_lt_of_le (div_pos hlogY_pos (by norm_num)) hlogz_ge
    have hg : ∀ p, p.Prime → Nat.Coprime p M → 0 < g p ∧ g p < 1 := fun p hp hcop ↦ by
      rcases prime_coprime_210_mul_props hp hcop with ⟨h11, hnd⟩
      have hb := quatLocalDensity_bounds hp h11 (fun h ↦ hnd (Int.natCast_dvd.mp h))
      exact ⟨hb.1, hb.2.1⟩
    have hsieve := prime_tuple_card_le_sieve_weightedQuatCount hY hm hz1
    dsimp only at hsieve
    let A : ℝ := (Real.pi / 2) * (Y : ℝ) ^ 2 * Real.exp (-Real.pi * (|m| : ℝ) / (Y : ℝ) ^ 2)
    have hA_nonneg : 0 ≤ A := by dsimp only [A]; have := Real.pi_pos; positivity
    have hA_le : A ≤ (Real.pi / 2) * (Y : ℝ) ^ 2 := by
      dsimp only [A]
      have hexp : Real.exp (-Real.pi * (|m| : ℝ) / (Y : ℝ) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (by positivity))
          (by positivity))
      nlinarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ (Real.pi / 2) * (Y : ℝ) ^ 2 by
        have := Real.pi_pos; positivity)]
    let mainTerm (d : ℕ) (I : d.primeFactors → ↥neSubsets4) : ℝ :=
      A * ((singularSeries (tupleDivisor d I) m).re / ∏ j : Fin 4, (tupleDivisor d I j : ℝ))
    let errTerm (d : ℕ) (I : d.primeFactors → ↥neSubsets4) : ℝ :=
      weightedDiagQuadCount quatSignInt (tupleDivisor d I) m (Y : ℝ) - mainTerm d I
    have hsplit :
        (∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
          selbergLambda g z M d₁ * selbergLambda g z M d₂ *
            ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
              (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                weightedDiagQuadCount quatSignInt
                  (tupleDivisor (Nat.lcm d₁ d₂) I) m (Y : ℝ)) =
        (∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
          selbergLambda g z M d₁ * selbergLambda g z M d₂ *
            ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
              (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                mainTerm (Nat.lcm d₁ d₂) I) +
        (∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
          selbergLambda g z M d₁ * selbergLambda g z M d₂ *
            ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
              (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                errTerm (Nat.lcm d₁ d₂) I) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
      dsimp only [errTerm]; ring
    have hMain_eq :
        (∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
          selbergLambda g z M d₁ * selbergLambda g z M d₂ *
            ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
              (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                mainTerm (Nat.lcm d₁ d₂) I) =
        A * (singularSeries (fun _ ↦ 1) m).re * (selbergG g z M)⁻¹ := by
      have hinner : ∀ d₁ ∈ sieveSet z M, ∀ d₂ ∈ sieveSet z M,
          (∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
            (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
              mainTerm (Nat.lcm d₁ d₂) I) =
          A * (singularSeries (fun _ ↦ 1) m).re * gMul g (Nat.lcm d₁ d₂) := by
        intro d₁ hd₁ d₂ hd₂
        have hd₁' : 1 ≤ d₁ ∧ d₁ ≤ z ∧ Squarefree d₁ ∧ Nat.Coprime d₁ M := by
          have := hd₁; rw [sieveSet_def] at this
          rcases mem_filter.mp this with ⟨hI, hsf, hcop⟩
          exact ⟨(mem_Icc.mp hI).1, (mem_Icc.mp hI).2, hsf, hcop⟩
        have hd₂' : 1 ≤ d₂ ∧ d₂ ≤ z ∧ Squarefree d₂ ∧ Nat.Coprime d₂ M := by
          have := hd₂; rw [sieveSet_def] at this
          rcases mem_filter.mp this with ⟨hI, hsf, hcop⟩
          exact ⟨(mem_Icc.mp hI).1, (mem_Icc.mp hI).2, hsf, hcop⟩
        have hd_sf : Squarefree (Nat.lcm d₁ d₂) :=
          squarefree_lcm_of_squarefree hd₁'.2.2.1 hd₂'.2.2.1
        have hd_cop : Nat.Coprime (Nat.lcm d₁ d₂) M :=
          (hd₁'.2.2.2.mul_left hd₂'.2.2.2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
        have hpullA : ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
              (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                mainTerm (Nat.lcm d₁ d₂) I =
            A * ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
              (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                ((singularSeries (tupleDivisor (Nat.lcm d₁ d₂) I) m).re /
                  ∏ j : Fin 4, (tupleDivisor (Nat.lcm d₁ d₂) I j : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by dsimp only [mainTerm]; ring
        rw [hpullA, incl_excl_singularSeries_eq hm_ne hd_sf hd_cop]
        dsimp only [A, g]; ring
      calc _ = ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
              (A * (singularSeries (fun _ ↦ 1) m).re) *
                (selbergLambda g z M d₁ * selbergLambda g z M d₂ * gMul g (Nat.lcm d₁ d₂)) := by
            refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
            rw [hinner d₁ hd₁ d₂ hd₂]; ring
        _ = (A * (singularSeries (fun _ ↦ 1) m).re) *
              ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
                selbergLambda g z M d₁ * selbergLambda g z M d₂ * gMul g (Nat.lcm d₁ d₂) := by
            simp_rw [← Finset.mul_sum]
        _ = A * (singularSeries (fun _ ↦ 1) m).re * (selbergG g z M)⁻¹ := by
            rw [selberg_quadratic_eq hz1 hg]
    have hMain_le :
        A * (singularSeries (fun _ ↦ 1) m).re * (selbergG g z M)⁻¹ ≤
          (3 * Real.pi * c₀⁻¹ * (4000 : ℝ) ^ 4) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
            ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) := by
      have hS1 : (singularSeries (fun _ ↦ 1) m).re ≤
          6 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ)) := by
        calc (singularSeries (fun _ ↦ 1) m).re
            ≤ ‖singularSeries (fun _ ↦ 1) m‖ := Complex.re_le_norm _
          _ ≤ 6 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ)) := by
                rw [singularSeries_def]; exact norm_singularSeries_one_le hm_ne
      have hG_pos : 0 < selbergG g z M := selbergG_pos hz1 hg
      have hE8_pos : 0 < ∏ p ∈ m.natAbs.primeFactors, (1 + 8 / (p : ℝ)) :=
        Finset.prod_pos fun _ _ ↦ by positivity
      have hG_ge : c₀ * (Real.log (z : ℝ)) ^ 4 *
            (∏ p ∈ m.natAbs.primeFactors, (1 + 8 / (p : ℝ)))⁻¹ ≤ selbergG g z M :=
        (hsel4 m.natAbs z hmAbs1 hz1).trans selbergG_quatLocalDensity_ge
      have hG_inv_le : (selbergG g z M)⁻¹ ≤
          c₀⁻¹ * (4000 : ℝ) ^ 4 / (Real.log (Y : ℝ)) ^ 4 *
            ∏ p ∈ m.natAbs.primeFactors, (1 + 8 / (p : ℝ)) := by
        have hlhs_pos : 0 < c₀ * (Real.log (z : ℝ)) ^ 4 *
            (∏ p ∈ m.natAbs.primeFactors, (1 + 8 / (p : ℝ)))⁻¹ := by positivity
        have h1 := inv_anti₀ hlhs_pos hG_ge
        rw [mul_inv, mul_inv, inv_inv] at h1
        have hlog4 : (Real.log (Y : ℝ) / 4000) ^ 4 ≤ (Real.log (z : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hlogz_ge 4
        have hlog4_inv : ((Real.log (z : ℝ)) ^ 4)⁻¹ ≤ (4000 : ℝ) ^ 4 / (Real.log (Y : ℝ)) ^ 4 := by
          have h2 := inv_anti₀ (by positivity) hlog4
          calc ((Real.log (z : ℝ)) ^ 4)⁻¹ ≤ ((Real.log (Y : ℝ) / 4000) ^ 4)⁻¹ := h2
            _ = (4000 : ℝ) ^ 4 / (Real.log (Y : ℝ)) ^ 4 := by
                rw [div_pow, inv_div]
        calc (selbergG g z M)⁻¹
            ≤ c₀⁻¹ * ((Real.log (z : ℝ)) ^ 4)⁻¹ *
                ∏ p ∈ m.natAbs.primeFactors, (1 + 8 / (p : ℝ)) := h1
          _ ≤ c₀⁻¹ * ((4000 : ℝ) ^ 4 / (Real.log (Y : ℝ)) ^ 4) *
                ∏ p ∈ m.natAbs.primeFactors, (1 + 8 / (p : ℝ)) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog4_inv (by positivity)) hE8_pos.le
          _ = c₀⁻¹ * (4000 : ℝ) ^ 4 / (Real.log (Y : ℝ)) ^ 4 *
                ∏ p ∈ m.natAbs.primeFactors, (1 + 8 / (p : ℝ)) := by ring
      have h1 : A * (singularSeries (fun _ ↦ 1) m).re ≤
          ((Real.pi / 2) * (Y : ℝ) ^ 2) * (6 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ))) := by
        have hS1_nn : 0 ≤ 6 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ)) :=
          mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ ↦ by positivity)
        calc A * (singularSeries (fun _ ↦ 1) m).re
            ≤ A * (6 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ))) :=
                mul_le_mul_of_nonneg_left hS1 hA_nonneg
          _ ≤ ((Real.pi / 2) * (Y : ℝ) ^ 2) *
                (6 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ))) :=
                mul_le_mul_of_nonneg_right hA_le hS1_nn
      calc A * (singularSeries (fun _ ↦ 1) m).re * (selbergG g z M)⁻¹
          ≤ (((Real.pi / 2) * (Y : ℝ) ^ 2) *
              (6 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ)))) *
              (c₀⁻¹ * (4000 : ℝ) ^ 4 / (Real.log (Y : ℝ)) ^ 4 *
                ∏ p ∈ m.natAbs.primeFactors, (1 + 8 / (p : ℝ))) := by
              have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hG_pos.le)
              have h3 := mul_le_mul_of_nonneg_left hG_inv_le
                (show 0 ≤ ((Real.pi / 2) * (Y : ℝ) ^ 2) *
                  (6 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ))) by
                    have := Real.pi_pos
                    exact mul_nonneg (by positivity)
                      (mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ ↦ by positivity)))
              exact h2.trans h3
        _ = (3 * Real.pi * c₀⁻¹ * (4000 : ℝ) ^ 4) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
              ((∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ))) *
                ∏ p ∈ m.natAbs.primeFactors, (1 + 8 / (p : ℝ))) := by ring
        _ ≤ (3 * Real.pi * c₀⁻¹ * (4000 : ℝ) ^ 4) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
              ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (prod_euler_three_eight_le_26 m) ?_
              have := Real.pi_pos; positivity
    have hErr_le :
        (∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
          selbergLambda g z M d₁ * selbergLambda g z M d₂ *
            ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
              (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                errTerm (Nat.lcm d₁ d₂) I) ≤
          (Cθ * (200 : ℝ) ^ 4) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
            ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) := by
      have hz_le_rpow : (z : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2000) :=
        Nat.floor_le (by positivity)
      have hsieve_card : ((sieveSet z M).card : ℝ) ≤ (z : ℝ) := by
        have hsub : sieveSet z M ⊆ Finset.Icc 1 z := by
          rw [sieveSet_def]; exact Finset.filter_subset _ _
        have h1 : (sieveSet z M).card ≤ z := (Finset.card_le_card hsub).trans (by simp)
        exact_mod_cast h1
      have hpair_le : ∀ d₁ ∈ sieveSet z M, ∀ d₂ ∈ sieveSet z M,
          selbergLambda g z M d₁ * selbergLambda g z M d₂ *
            ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
              (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                errTerm (Nat.lcm d₁ d₂) I ≤
            Cθ * (z : ℝ) ^ 36 * (Y : ℝ) ^ ((195 : ℝ) / 100) := by
        intro d₁ hd₁ d₂ hd₂
        have hd₁' : 1 ≤ d₁ ∧ d₁ ≤ z ∧ Squarefree d₁ ∧ Nat.Coprime d₁ M := by
          have := hd₁; rw [sieveSet_def] at this
          rcases mem_filter.mp this with ⟨hI, hsf, hcop⟩
          exact ⟨(mem_Icc.mp hI).1, (mem_Icc.mp hI).2, hsf, hcop⟩
        have hd₂' : 1 ≤ d₂ ∧ d₂ ≤ z ∧ Squarefree d₂ ∧ Nat.Coprime d₂ M := by
          have := hd₂; rw [sieveSet_def] at this
          rcases mem_filter.mp this with ⟨hI, hsf, hcop⟩
          exact ⟨(mem_Icc.mp hI).1, (mem_Icc.mp hI).2, hsf, hcop⟩
        set d := Nat.lcm d₁ d₂
        have hd_sf : Squarefree d := squarefree_lcm_of_squarefree hd₁'.2.2.1 hd₂'.2.2.1
        have hd_cop : Nat.Coprime d M :=
          (hd₁'.2.2.2.mul_left hd₂'.2.2.2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
        have hd_le : d ≤ z ^ 2 := by
          have h1 : d ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos hd₁'.1 hd₂'.1) (Nat.lcm_dvd_mul d₁ d₂)
          have h2 : d₁ * d₂ ≤ z * z := Nat.mul_le_mul hd₁'.2.1 hd₂'.2.1
          simpa [sq] using h1.trans h2
        have hI_err : ∀ I : d.primeFactors → ↥neSubsets4,
            |errTerm d I| ≤ Cθ * (z : ℝ) ^ 32 * (Y : ℝ) ^ ((195 : ℝ) / 100) := by
          intro I
          have hD_sf : ∀ j : Fin 4, Squarefree (tupleDivisor d I j) ∧ 1 ≤ tupleDivisor d I j :=
            fun j ↦ ⟨(tupleDivisor_props hd_sf I j).1, (tupleDivisor_props hd_sf I j).2.1⟩
          have happ := happrox (tupleDivisor d I) hD_sf (Y : ℝ) (by linarith) m hm hmY_R
          have hD_le : ∏ j : Fin 4, (tupleDivisor d I j : ℝ) ≤ (z : ℝ) ^ 8 := by
            have h1 : ∀ j : Fin 4, (tupleDivisor d I j : ℝ) ≤ (z : ℝ) ^ 2 := fun j ↦ by
              have hdj : tupleDivisor d I j ≤ d :=
                Nat.le_of_dvd (Nat.pos_of_ne_zero hd_sf.ne_zero) (tupleDivisor_props hd_sf I j).2.2
              have hle : tupleDivisor d I j ≤ z ^ 2 := hdj.trans hd_le
              exact_mod_cast hle
            calc ∏ j : Fin 4, (tupleDivisor d I j : ℝ)
                ≤ ∏ _j : Fin 4, (z : ℝ) ^ 2 :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ h1 j
              _ = (z : ℝ) ^ 8 := by simp; ring
          have hD4_le : (∏ j : Fin 4, (tupleDivisor d I j : ℝ)) ^ 4 ≤ (z : ℝ) ^ 32 := by
            have h4 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ by positivity) hD_le 4
            linarith [show ((z : ℝ) ^ 8) ^ 4 = (z : ℝ) ^ 32 by ring]
          calc |errTerm d I|
              ≤ Cθ * (∏ j : Fin 4, (tupleDivisor d I j : ℝ)) ^ 4 * (Y : ℝ) ^ ((195 : ℝ) / 100) :=
                  happ
            _ ≤ Cθ * (z : ℝ) ^ 32 * (Y : ℝ) ^ ((195 : ℝ) / 100) := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hD4_le hCθ.le) (by positivity)
        have hcard_I : (Fintype.card (d.primeFactors → ↥neSubsets4) : ℝ) ≤ (z : ℝ) ^ 4 := by
          have h1 : Fintype.card (d.primeFactors → ↥neSubsets4) = 15 ^ d.primeFactors.card := by
            rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, card_neSubsets4]
          have h2 : 15 ^ d.primeFactors.card ≤ d ^ 2 :=
            fifteen_pow_card_primeFactors_le_sq hd_sf
              (hd_cop.coprime_dvd_right (dvd_mul_right 210 m.natAbs))
          have h3 : d ^ 2 ≤ (z ^ 2) ^ 2 := Nat.pow_le_pow_left hd_le 2
          have h3' : d ^ 2 ≤ z ^ 4 := by rw [← pow_mul] at h3; exact h3
          have h4 : Fintype.card (d.primeFactors → ↥neSubsets4) ≤ z ^ 4 := by
            rw [h1]; exact h2.trans h3'
          exact_mod_cast h4
        have hlam : |selbergLambda g z M d₁ * selbergLambda g z M d₂| ≤ 1 := by
          rw [abs_mul]
          have h1 := abs_selbergLambda_le_one hz1 hg hd₁
          have h2 := abs_selbergLambda_le_one hz1 hg hd₂
          nlinarith [abs_nonneg (selbergLambda g z M d₁), abs_nonneg (selbergLambda g z M d₂)]
        have hsum_abs : |∑ I : d.primeFactors → ↥neSubsets4,
              (∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) * errTerm d I| ≤
            Cθ * (z : ℝ) ^ 36 * (Y : ℝ) ^ ((195 : ℝ) / 100) := by
          calc |∑ I : d.primeFactors → ↥neSubsets4,
                (∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) * errTerm d I|
              ≤ ∑ I : d.primeFactors → ↥neSubsets4,
                  |(∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) * errTerm d I| :=
                    Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _I : d.primeFactors → ↥neSubsets4,
                  (Cθ * (z : ℝ) ^ 32 * (Y : ℝ) ^ ((195 : ℝ) / 100)) :=
                    Finset.sum_le_sum fun I _ ↦ by
                      rw [abs_mul, Finset.abs_prod]
                      have hsign : (∏ p : d.primeFactors, |(-1 : ℝ) ^ ((I p).val.card - 1)|) = 1 :=
                        Finset.prod_eq_one fun _ _ ↦ by simp
                      rw [hsign, one_mul]; exact hI_err I
            _ = (Fintype.card (d.primeFactors → ↥neSubsets4) : ℝ) *
                  (Cθ * (z : ℝ) ^ 32 * (Y : ℝ) ^ ((195 : ℝ) / 100)) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ (z : ℝ) ^ 4 * (Cθ * (z : ℝ) ^ 32 * (Y : ℝ) ^ ((195 : ℝ) / 100)) :=
                    mul_le_mul_of_nonneg_right hcard_I (by positivity)
            _ = Cθ * (z : ℝ) ^ 36 * (Y : ℝ) ^ ((195 : ℝ) / 100) := by ring
        calc selbergLambda g z M d₁ * selbergLambda g z M d₂ *
              ∑ I : d.primeFactors → ↥neSubsets4,
                (∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) * errTerm d I
            ≤ |selbergLambda g z M d₁ * selbergLambda g z M d₂ *
                ∑ I : d.primeFactors → ↥neSubsets4,
                  (∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) * errTerm d I| :=
                  le_abs_self _
          _ = |selbergLambda g z M d₁ * selbergLambda g z M d₂| *
                |∑ I : d.primeFactors → ↥neSubsets4,
                  (∏ p : d.primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) * errTerm d I| :=
                  abs_mul _ _
          _ ≤ 1 * (Cθ * (z : ℝ) ^ 36 * (Y : ℝ) ^ ((195 : ℝ) / 100)) :=
                  mul_le_mul hlam hsum_abs (abs_nonneg _) zero_le_one
          _ = Cθ * (z : ℝ) ^ 36 * (Y : ℝ) ^ ((195 : ℝ) / 100) := one_mul _
      have hz38 : (z : ℝ) ^ 38 ≤ (Y : ℝ) ^ ((19 : ℝ) / 1000) := by
        have h38 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_rpow 38
        rw [← Real.rpow_natCast ((Y : ℝ) ^ ((1 : ℝ) / 2000)) 38,
          ← Real.rpow_mul hY_pos.le] at h38
        exact h38.trans_eq (by congr 1; norm_num)
      have hY_pow : (Y : ℝ) ^ ((19 : ℝ) / 1000) * (Y : ℝ) ^ ((195 : ℝ) / 100) ≤
          (200 : ℝ) ^ 4 * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 := by
        rw [← Real.rpow_add hY_pos]
        have hlog4 := log_pow_four_le_rpow (by linarith : (1 : ℝ) ≤ (Y : ℝ))
        rw [le_div_iff₀ (pow_pos hlogY_pos 4)]
        calc (Y : ℝ) ^ ((19 : ℝ) / 1000 + 195 / 100) * (Real.log (Y : ℝ)) ^ 4
            ≤ (Y : ℝ) ^ ((19 : ℝ) / 1000 + 195 / 100) *
                ((200 : ℝ) ^ 4 * (Y : ℝ) ^ ((31 : ℝ) / 1000)) :=
                mul_le_mul_of_nonneg_left hlog4 (by positivity)
          _ = (200 : ℝ) ^ 4 *
                ((Y : ℝ) ^ ((19 : ℝ) / 1000 + 195 / 100) * (Y : ℝ) ^ ((31 : ℝ) / 1000)) := by ring
          _ = (200 : ℝ) ^ 4 * (Y : ℝ) ^ 2 := by
                rw [← Real.rpow_add hY_pos]
                congr 1; norm_num
      calc (∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
              selbergLambda g z M d₁ * selbergLambda g z M d₂ *
                ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
                  (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                    errTerm (Nat.lcm d₁ d₂) I)
          ≤ ∑ _d₁ ∈ sieveSet z M, ∑ _d₂ ∈ sieveSet z M,
              (Cθ * (z : ℝ) ^ 36 * (Y : ℝ) ^ ((195 : ℝ) / 100)) :=
              Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦
                hpair_le d₁ hd₁ d₂ hd₂
        _ = ((sieveSet z M).card : ℝ) ^ 2 * (Cθ * (z : ℝ) ^ 36 * (Y : ℝ) ^ ((195 : ℝ) / 100)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (z : ℝ) ^ 2 * (Cθ * (z : ℝ) ^ 36 * (Y : ℝ) ^ ((195 : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hsieve_card 2) (by positivity)
        _ = Cθ * ((z : ℝ) ^ 38 * (Y : ℝ) ^ ((195 : ℝ) / 100)) := by ring
        _ ≤ Cθ * ((Y : ℝ) ^ ((19 : ℝ) / 1000) * (Y : ℝ) ^ ((195 : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hz38 (by positivity)) hCθ.le
        _ ≤ Cθ * ((200 : ℝ) ^ 4 * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4) :=
              mul_le_mul_of_nonneg_left hY_pow hCθ.le
        _ = (Cθ * (200 : ℝ) ^ 4) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 := by ring
        _ ≤ (Cθ * (200 : ℝ) ^ 4) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
              ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) :=
              le_mul_of_one_le_right (by positivity) heuler26_ge1
    have hcomb : Real.exp (-4 * Real.pi) *
        ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
          fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
            (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card : ℝ) ≤
        ((3 * Real.pi * c₀⁻¹ * (4000 : ℝ) ^ 4) + (Cθ * (200 : ℝ) ^ 4)) *
          (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
          ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) := by
      have htot : Real.exp (-4 * Real.pi) *
          ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
            fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
              (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card : ℝ) ≤
          A * (singularSeries (fun _ ↦ 1) m).re * (selbergG g z M)⁻¹ +
          ∑ d₁ ∈ sieveSet z M, ∑ d₂ ∈ sieveSet z M,
            selbergLambda g z M d₁ * selbergLambda g z M d₂ *
              ∑ I : (Nat.lcm d₁ d₂).primeFactors → ↥neSubsets4,
                (∏ p : (Nat.lcm d₁ d₂).primeFactors, (-1 : ℝ) ^ ((I p).val.card - 1)) *
                  errTerm (Nat.lcm d₁ d₂) I := by
        rw [← hMain_eq, ← hsplit]; exact hsieve
      have hadd := add_le_add hMain_le hErr_le
      have hdist :
          (3 * Real.pi * c₀⁻¹ * (4000 : ℝ) ^ 4) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
              ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) +
            (Cθ * (200 : ℝ) ^ 4) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
              ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) =
          ((3 * Real.pi * c₀⁻¹ * (4000 : ℝ) ^ 4) + (Cθ * (200 : ℝ) ^ 4)) *
            (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
            ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) := by ring
      exact htot.trans (hadd.trans_eq hdist)
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (4 * Real.pi)).le
    have hcancel : Real.exp (4 * Real.pi) * (Real.exp (-4 * Real.pi) *
        ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
          fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
            (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card : ℝ)) =
        ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
          fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
            (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hcancel] at hmul
    have hC_ge : C_main + C_err ≤ C := le_max_left _ _
    have hrhs : Real.exp (4 * Real.pi) *
        (((3 * Real.pi * c₀⁻¹ * (4000 : ℝ) ^ 4) + (Cθ * (200 : ℝ) ^ 4)) *
          (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
          ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ))) =
        (C_main + C_err) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
          ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) := by
      dsimp only [C_main, C_err]; ring
    rw [hrhs] at hmul
    refine hmul.trans ?_
    have hfac_nn : 0 ≤ (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
        ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    calc (C_main + C_err) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
          ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ))
        = (C_main + C_err) * ((Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
            ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ))) := by ring
      _ ≤ C * ((Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
            ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_right hC_ge hfac_nn
      _ = C * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
            ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) := by ring
  · have hY_le_Y₀_nat : Y ≤ Y₀ := Nat.le_of_not_ge hbig
    have hY_le_Y₀ : (Y : ℝ) ≤ (Y₀ : ℝ) := by exact_mod_cast hY_le_Y₀_nat
    have hcard_le : ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
          fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
            (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card : ℝ) ≤ (Y₀ : ℝ) ^ 4 := by
      have hP' : P'.card ≤ Y := by
        have h1 : P'.card ≤ (Finset.Ioc (Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000))) Y).card :=
          Finset.card_filter_le _ _
        have h2 : (Finset.Ioc (Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000))) Y).card ≤ Y := by
          rw [Nat.card_Ioc]; exact Nat.sub_le Y _
        exact h1.trans h2
      have hfilt : (((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
          fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
            (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card ≤ Y ^ 4 := by
        calc _ ≤ ((P' ×ˢ P') ×ˢ (P' ×ˢ P')).card := Finset.card_filter_le _ _
          _ = P'.card ^ 4 := by simp only [Finset.card_product]; ring
          _ ≤ Y ^ 4 := Nat.pow_le_pow_left hP' 4
      have hnat : (((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
          fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
            (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card ≤ Y₀ ^ 4 :=
        hfilt.trans (Nat.pow_le_pow_left hY_le_Y₀_nat 4)
      exact_mod_cast hnat
    have hlog_le : Real.log (Y : ℝ) ≤ Real.log (Y₀ : ℝ) :=
      Real.log_le_log hY_pos hY_le_Y₀
    have hlog4_le : (Real.log (Y : ℝ)) ^ 4 ≤ (Real.log (Y₀ : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hlogY_pos.le hlog_le 4
    have h16 : (16 : ℝ) ≤ (Y : ℝ) ^ 2 := by nlinarith
    have hC_ge : C_small ≤ C := le_max_right _ _
    have hsmall : (Y₀ : ℝ) ^ 4 ≤ C_small * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 := by
      rw [le_div_iff₀ (pow_pos hlogY_pos 4)]
      dsimp only [C_small]
      have h1 : (Y₀ : ℝ) ^ 4 * (Real.log (Y : ℝ)) ^ 4 ≤ (Y₀ : ℝ) ^ 4 * (Real.log (Y₀ : ℝ)) ^ 4 :=
        mul_le_mul_of_nonneg_left hlog4_le (by positivity)
      have h2 : (Y₀ : ℝ) ^ 4 * (Real.log (Y₀ : ℝ)) ^ 4 =
          ((Y₀ : ℝ) ^ 4 * (Real.log (Y₀ : ℝ)) ^ 4 / 16) * 16 := by ring
      have h3 : ((Y₀ : ℝ) ^ 4 * (Real.log (Y₀ : ℝ)) ^ 4 / 16) * 16 ≤
          ((Y₀ : ℝ) ^ 4 * (Real.log (Y₀ : ℝ)) ^ 4 / 16) * (Y : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left h16 (by
          have : 0 ≤ Real.log (Y₀ : ℝ) := Real.log_nonneg (by linarith)
          positivity)
      linarith
    calc _ ≤ (Y₀ : ℝ) ^ 4 := hcard_le
      _ ≤ C_small * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 := hsmall
      _ ≤ C * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge (by positivity)) (by positivity)
      _ ≤ C * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4 *
            ∏ p ∈ m.natAbs.primeFactors, (1 + 26 / (p : ℝ)) :=
            le_mul_of_one_le_right (by positivity) heuler26_ge1

end PaperLib.NumberTheory.RomanoffSumset
