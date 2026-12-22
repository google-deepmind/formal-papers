module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.NumberTheory.Height.Evaluation
public import TauCeti.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Local $\mathfrak{p}$-Adic Analysis for Kunrui Yu's Theorem

This module provides the (under standard Lean axioms) local $\mathfrak{p}$-adic machinery needed in
the proof of
Kunrui Yu's bound `NumberField.yu_padicLogarithms_bound`:

1. Exact ramification/inertia valuation bridge for height-one primes `v` of `𝓞 K` lying over a
   rational prime `p`, together with the `v`-adic Liouville evaluation bound from `TauCeti`.
2. The `ρ`-free prime-power step choice `(q, r_k, ρ)` satisfying `1/2 ≤ ρ`, `q / ρ ≤ 2`,
   `(e / (p - 1)) / ρ ≤ 1`, `ρ ≤ 2 e`, `1 / (ρ f log p) ≤ 2 / log 3`, and
   `q / (ρ f log p) ≤ 2 / log 2`, together with exact Lifting-the-Exponent and root-of-unity
   exclusion on `v.adicCompletion K`.
-/

public section

open IsDedekindDomain Filter Topology BigOperators
open scoped NumberField WithZero

namespace NumberField.YuPadic

section ValuationBridge

variable {K : Type*} [Field K] [NumberField K]

/-- Additive `v`-adic order on `K`, definitionally equal to `NumberField.padicOrder v`. -/
noncomputable def localOrder (v : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  -WithZero.log (v.valuation K x)

/-- Additive `v`-adic order on the completion `v.adicCompletion K`. -/
noncomputable def compOrder (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) : ℤ :=
  -WithZero.log (Valued.v x)

@[simp]
theorem localOrder_zero (v : HeightOneSpectrum (𝓞 K)) : localOrder v 0 = 0 := by
  simp [localOrder]

@[simp]
theorem localOrder_one (v : HeightOneSpectrum (𝓞 K)) : localOrder v 1 = 0 := by
  simp [localOrder]

@[simp]
theorem compOrder_zero (v : HeightOneSpectrum (𝓞 K)) : compOrder v 0 = 0 := by
  simp [compOrder]

@[simp]
theorem compOrder_one (v : HeightOneSpectrum (𝓞 K)) : compOrder v 1 = 0 := by
  simp [compOrder]

@[simp]
theorem compOrder_neg (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    compOrder v (-x) = compOrder v x := by
  simp [compOrder]

@[simp]
theorem compOrder_inv (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    compOrder v x⁻¹ = -compOrder v x := by
  simp [compOrder]

@[simp]
theorem compOrder_algebraMap (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    compOrder v (algebraMap K (v.adicCompletion K) x) = localOrder v x := by
  rw [compOrder, localOrder]
  exact congrArg (fun z ↦ -WithZero.log z)
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x)

theorem compOrder_mul (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    compOrder v (x * y) = compOrder v x + compOrder v y := by
  rw [compOrder, compOrder, compOrder, map_mul,
    WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem compOrder_div (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    compOrder v (x / y) = compOrder v x - compOrder v y := by
  rw [compOrder, compOrder, compOrder, map_div₀,
    WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem compOrder_pow (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (n : ℕ) :
    compOrder v (x ^ n) = (n : ℤ) * compOrder v x := by
  simp [compOrder, map_pow]

theorem compOrder_zpow (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (n : ℤ) :
    compOrder v (x ^ n) = n * compOrder v x := by
  simp [compOrder, map_zpow₀]

theorem valued_eq_exp_neg_compOrder (v : HeightOneSpectrum (𝓞 K)) {x : v.adicCompletion K}
    (hx : x ≠ 0) :
    Valued.v x = WithZero.exp (-compOrder v x) := by
  rw [compOrder, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

theorem valued_le_exp_neg_iff (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (m : ℤ) :
    Valued.v x ≤ WithZero.exp (-m) ↔ x = 0 ∨ m ≤ compOrder v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [valued_eq_exp_neg_compOrder v hx, WithZero.exp_le_exp]
    simp [hx]

theorem valued_lt_exp_neg_iff (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (m : ℤ) :
    Valued.v x < WithZero.exp (-m) ↔ x = 0 ∨ m < compOrder v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [valued_eq_exp_neg_compOrder v hx, WithZero.exp_lt_exp]
    simp [hx]

theorem valued_le_exp_neg_of_real_le (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K)
    {r : ℝ} (h : x ≠ 0 → r ≤ (compOrder v x : ℝ)) :
    Valued.v x ≤ WithZero.exp (-⌈r⌉) := by
  rw [valued_le_exp_neg_iff]
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr (Int.ceil_le.mpr (h hx))

theorem real_le_compOrder_of_valued_le (v : HeightOneSpectrum (𝓞 K)) {x : v.adicCompletion K}
    (hx : x ≠ 0) {m : ℤ} (h : Valued.v x ≤ WithZero.exp (-m)) :
    (m : ℝ) ≤ (compOrder v x : ℝ) := by
  have hm : m ≤ compOrder v x := ((valued_le_exp_neg_iff v x m).mp h).resolve_left hx
  exact_mod_cast hm

theorem valued_add_le_exp_neg (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K} {m : ℤ}
    (hx : Valued.v x ≤ WithZero.exp (-m)) (hy : Valued.v y ≤ WithZero.exp (-m)) :
    Valued.v (x + y) ≤ WithZero.exp (-m) :=
  (Valuation.map_add_le_max' _ x y).trans (max_le hx hy)

theorem valued_sub_le_exp_neg (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K} {m : ℤ}
    (hx : Valued.v x ≤ WithZero.exp (-m)) (hy : Valued.v y ≤ WithZero.exp (-m)) :
    Valued.v (x - y) ≤ WithZero.exp (-m) := by
  rw [sub_eq_add_neg]
  exact valued_add_le_exp_neg v hx (by simpa using hy)

theorem valued_mul_le_exp_neg (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K} {m₁ m₂ : ℤ}
    (hx : Valued.v x ≤ WithZero.exp (-m₁)) (hy : Valued.v y ≤ WithZero.exp (-m₂)) :
    Valued.v (x * y) ≤ WithZero.exp (-(m₁ + m₂)) := by
  rw [map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' hx hy

theorem valued_sum_le_exp_neg {ι : Type*} (v : HeightOneSpectrum (𝓞 K)) (s : Finset ι)
    (f : ι → v.adicCompletion K) (m : ℤ)
    (hf : ∀ i ∈ s, Valued.v (f i) ≤ WithZero.exp (-m)) :
    Valued.v (∑ i ∈ s, f i) ≤ WithZero.exp (-m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valued_add_le_exp_neg v (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem valued_intCast_le_one (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    Valued.v (n : v.adicCompletion K) ≤ 1 := by
  have h1 : (n : v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) (n : 𝓞 K) := by
    simp
  rw [h1]
  exact HeightOneSpectrum.coe_mem_adicCompletionIntegers v (n : 𝓞 K)

private theorem valued_natCast_le_one (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    Valued.v (n : v.adicCompletion K) ≤ 1 := by
  simpa using valued_intCast_le_one v (n : ℤ)

theorem compOrder_add_eq_left_of_lt (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K}
    (hx : x ≠ 0) (hlt : Valued.v y < Valued.v x) :
    x + y ≠ 0 ∧ compOrder v (x + y) = compOrder v x := by
  have hval : Valued.v (x + y) = Valued.v x := Valuation.map_add_eq_of_lt_left _ hlt
  have hne : x + y ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hval
    exact (Valuation.ne_zero_iff _).2 hx hval.symm
  exact ⟨hne, by simp [compOrder, hval]⟩

theorem valued_add_eq_of_lt_compOrder (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K}
    (hx : x ≠ 0) (hy : y = 0 ∨ compOrder v x < compOrder v y) :
    Valued.v (x + y) = Valued.v x := by
  rcases hy with rfl | hlt
  · simp
  · refine Valuation.map_add_eq_of_lt_left _ ?_
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [map_zero, valued_eq_exp_neg_compOrder v hx]
      exact WithZero.zero_lt_coe _
    · rw [valued_eq_exp_neg_compOrder v hx, valued_eq_exp_neg_compOrder v hy0, WithZero.exp_lt_exp]
      omega

/-- Exact `v`-adic valuation of a rational prime `p` when `v.asIdeal` lies above `(p)`. -/
theorem valuation_natCast_prime (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) :
    v.valuation K (p : K) = WithZero.exp (-(v.asIdeal.ramificationIdx ℤ : ℤ)) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let vp : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)}, Ideal.span_singleton_prime hpZ.ne_zero |>.mpr hpZ,
      by simp [hp.ne_zero]⟩
  let _ : v.asIdeal.LiesOver vp.asIdeal := ⟨hv.symm⟩
  have h1 := HeightOneSpectrum.valuation_liesOver (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K) vp v (p : ℚ)
  have hpval : vp.valuation ℚ (p : ℚ) = WithZero.exp (-1 : ℤ) := by
    change vp.valuation ℚ (algebraMap ℤ ℚ (p : ℤ)) = WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_if_neg vp hpZ.ne_zero]
    have hspan : (Ideal.span {(p : ℤ)} : Ideal ℤ) = vp.asIdeal := rfl
    rw [hspan, Associates.count_self vp.associates_irreducible]
    simp
  rw [hpval, ← WithZero.exp_nsmul, map_natCast] at h1
  simpa using h1.symm

theorem localOrder_natCast_prime (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) :
    localOrder v (p : K) = (v.asIdeal.ramificationIdx ℤ : ℤ) := by
  rw [localOrder, valuation_natCast_prime v hp hv, WithZero.log_exp, neg_neg]

theorem compOrder_natCast_prime (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) :
    compOrder v (p : v.adicCompletion K) = (v.asIdeal.ramificationIdx ℤ : ℤ) := by
  have hcast : (p : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (p : K) := by simp
  rw [hcast, compOrder_algebraMap, localOrder_natCast_prime v hp hv]

theorem valuation_intCast_eq_one_of_not_dvd (v : HeightOneSpectrum (𝓞 K)) {p : ℕ}
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) :
    v.valuation K (m : K) = 1 := by
  have hm_not_mem : (m : 𝓞 K) ∉ v.asIdeal := by
    intro hmem
    have h1 : m ∈ Ideal.under ℤ v.asIdeal := by
      change algebraMap ℤ (𝓞 K) m ∈ v.asIdeal
      simpa using hmem
    rw [hv, Ideal.mem_span_singleton] at h1
    exact hm h1
  have hcast : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by simp
  rw [hcast, HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hm_not_mem

theorem compOrder_intCast_eq (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {m : ℤ} (hm : m ≠ 0) :
    compOrder v (m : v.adicCompletion K) =
      (v.asIdeal.ramificationIdx ℤ : ℤ) * (padicValInt p m : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hcast : (m : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (m : K) := by simp
  rw [hcast, compOrder_algebraMap]
  set k : ℕ := multiplicity p m.natAbs
  have hk_eq : padicValInt p m = k := rfl
  have hdvd : (p : ℤ) ^ k ∣ m := by
    rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (multiplicity_dvd_iff_le (p := p) (Int.natAbs_ne_zero.mpr hm)).mpr le_rfl
  obtain ⟨u, hu⟩ := hdvd
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hu; exact hm hu
  have hndvd : ¬ ((p : ℤ) ∣ u) := by
    intro ⟨w, hw⟩
    have hpow : (p : ℤ) ^ (k + 1) ∣ m := ⟨w, by rw [hu, hw, pow_succ]; ring⟩
    have hle : k + 1 ≤ multiplicity p m.natAbs := by
      rw [← multiplicity_dvd_iff_le (p := p) (Int.natAbs_ne_zero.mpr hm)]
      rw [← Nat.cast_pow, Int.natCast_dvd] at hpow
      exact hpow
    omega
  have hvu : v.valuation K (u : K) = 1 := valuation_intCast_eq_one_of_not_dvd v hv hndvd
  have hmK : (m : K) = (p : K) ^ k * (u : K) := by exact_mod_cast hu
  rw [localOrder, hmK, map_mul, map_pow, hvu, mul_one, valuation_natCast_prime v hp hv,
    ← WithZero.exp_nsmul, WithZero.log_exp, hk_eq]
  simp [mul_comm]

theorem compOrder_natCast_eq (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {m : ℕ} (hm : m ≠ 0) :
    compOrder v (m : v.adicCompletion K) =
      (v.asIdeal.ramificationIdx ℤ : ℤ) * (multiplicity p m : ℤ) := by
  have hmZ : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simpa [padicValInt.of_nat] using compOrder_intCast_eq v hp hv hmZ

/-- Exact formula `Ideal.absNorm v.asIdeal = p ^ f` for `v` lying over `(p)`. -/
theorem absNorm_asIdeal_eq_pow_inertiaDeg (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) :
    Ideal.absNorm v.asIdeal = p ^ v.asIdeal.inertiaDeg ℤ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hv.symm⟩
  exact (Ideal.pow_inertiaDeg p v.asIdeal).symm

/-- `v`-adic Liouville evaluation inequality in terms of `localOrder` and `absLogHeight₁`. -/
theorem localOrder_aeval_mul_le {ι : Type*} [Fintype ι]
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {P : MvPolynomial ι ℤ} {L : ι → ℕ} (hL : ∀ i, P.degreeOf i ≤ L i) (x : ι → K) :
    (localOrder v (MvPolynomial.aeval x P) : ℝ) *
        ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) *
        (Real.log (∑ s ∈ P.support, |(P.coeff s : ℝ)|) +
          ∑ i, (L i : ℝ) * NumberField.absLogHeight₁ (x i)) := by
  have h0 := HeightOneSpectrum.neg_log_valuation_aeval_mul_log_absNorm_le v hL x
  rw [absNorm_asIdeal_eq_pow_inertiaDeg v hp hv, Nat.cast_pow, Real.log_pow] at h0
  have hsum : ∑ i, (L i : ℝ) * Height.logHeight₁ (x i) =
      (Module.finrank ℚ K : ℝ) * ∑ i, (L i : ℝ) * NumberField.absLogHeight₁ (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hH : Height.logHeight₁ (x i) =
        (Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (x i) := by
      rw [Height.logHeight₁_eq_log_mulHeight₁, NumberField.absLogHeight₁,
        NumberField.absMulHeight₁_eq_rpow (x i), Real.log_rpow (Height.mulHeight₁_pos _)]
      have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      field_simp [hd]
    rw [hH]; ring
  rw [hsum, ← mul_add] at h0
  simpa [localOrder] using h0

/-- Valuation bound by absolute logarithmic height: `|ord_v(x)| * (f * log p) ≤ d * h(x)`. -/
theorem abs_localOrder_mul_le_absLogHeight₁ (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) (x : K) :
    |(localOrder v x : ℝ)| * ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ x := by
  have h0 := v.abs_log_valuation_mul_log_absNorm_le_logHeight₁ x
  rw [absNorm_asIdeal_eq_pow_inertiaDeg v hp hv, Nat.cast_pow, Real.log_pow] at h0
  have hH : Height.logHeight₁ x = (Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ x := by
    rw [Height.logHeight₁_eq_log_mulHeight₁, NumberField.absLogHeight₁,
      NumberField.absMulHeight₁_eq_rpow x, Real.log_rpow (Height.mulHeight₁_pos _)]
    have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    field_simp [hd]
  rw [hH] at h0
  simpa [localOrder, abs_neg] using h0

end ValuationBridge

section PrimePowerStep

/-- Recurrence `r_0 = 1`, `r_{j+1} = min(p * r_j, r_j + e)` tracking `ord_v(u^{p^j} - 1)`. -/
def yuStepSeq (p e : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => min (p * yuStepSeq p e j) (yuStepSeq p e j + e)

theorem yuStepSeq_pos (p e : ℕ) (hp : 1 ≤ p) (j : ℕ) : 1 ≤ yuStepSeq p e j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [yuStepSeq, le_min_iff]
    exact ⟨le_trans ih (Nat.le_mul_of_pos_left _ hp), le_trans ih (Nat.le_add_right _ _)⟩

theorem yuStepSeq_strictMono_add (p e : ℕ) (hp : 2 ≤ p) (he : 1 ≤ e) (j : ℕ) :
    yuStepSeq p e j + 1 ≤ yuStepSeq p e (j + 1) := by
  have hpos := yuStepSeq_pos p e (by omega) j
  simp only [yuStepSeq, le_min_iff]
  exact ⟨by nlinarith, by omega⟩

theorem yuStepSeq_ge_succ (p e : ℕ) (hp : 2 ≤ p) (he : 1 ≤ e) (j : ℕ) :
    j + 1 ≤ yuStepSeq p e j := by
  induction j with
  | zero => simp [yuStepSeq]
  | succ j ih =>
    have hstep := yuStepSeq_strictMono_add p e hp he j
    omega

theorem exists_yuStepSeq_gt (p e : ℕ) (hp : 2 ≤ p) (he : 1 ≤ e) :
    ∃ j : ℕ, e < (p - 1) * yuStepSeq p e j := by
  refine ⟨e, ?_⟩
  have hge := yuStepSeq_ge_succ p e hp he e
  have hp1 : 1 ≤ p - 1 := by omega
  nlinarith

/-- Minimal index `k_1` such that `(p - 1) * r_{k_1} > e`. -/
noncomputable def yuStepIdx₀ (p e : ℕ) : ℕ :=
  if h : 2 ≤ p ∧ 1 ≤ e then Nat.find (exists_yuStepSeq_gt p e h.1 h.2) else 0

/-- Optimal step index `k`: either `k_1` or `k_1 + 1`, chosen so that `(p - 1) * r_k ≥ 2 * e`. -/
noncomputable def yuStepIdx (p e : ℕ) : ℕ :=
  let k₁ := yuStepIdx₀ p e
  if 2 * e ≤ (p - 1) * yuStepSeq p e k₁ then k₁ else k₁ + 1

/-- Prime power `q = p ^ k`. -/
noncomputable def yuQ (p e : ℕ) : ℕ := p ^ yuStepIdx p e

/-- Guaranteed valuation threshold `r_k = yuStepSeq p e k`. -/
noncomputable def yuR (p e : ℕ) : ℕ := yuStepSeq p e (yuStepIdx p e)

/-- Net convergence radius `ρ = r_k - e / (p - 1)`. -/
noncomputable def yuRho (p e : ℕ) : ℝ :=
  (yuR p e : ℝ) - (e : ℝ) / ((p : ℝ) - 1)

theorem yuQ_eq_pow (p e : ℕ) : yuQ p e = p ^ yuStepIdx p e := by rfl

theorem yuR_eq_stepSeq (p e : ℕ) : yuR p e = yuStepSeq p e (yuStepIdx p e) := by rfl

theorem yuRho_eq_sub (p e : ℕ) : yuRho p e = (yuR p e : ℝ) - (e : ℝ) / ((p : ℝ) - 1) := by rfl

private theorem yuStepSeq_eq_pow_le {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) {j : ℕ}
    (hj : j ≤ yuStepIdx₀ p e) : yuStepSeq p e j = p ^ j := by
  have hk0 : yuStepIdx₀ p e = Nat.find (exists_yuStepSeq_gt p e hp he) := by
    simp [yuStepIdx₀, hp, he]
  induction j with
  | zero => simp [yuStepSeq]
  | succ j ih =>
    have hjlt : j < Nat.find (exists_yuStepSeq_gt p e hp he) := by omega
    have hle : (p - 1) * yuStepSeq p e j ≤ e :=
      not_lt.mp (Nat.find_min (exists_yuStepSeq_gt p e hp he) hjlt)
    have hmul : p * yuStepSeq p e j ≤ yuStepSeq p e j + e := by
      have h1 : (p - 1) * yuStepSeq p e j + yuStepSeq p e j = p * yuStepSeq p e j := by
        cases p with
        | zero => omega
        | succ p' => simp [Nat.succ_mul]
      omega
    rw [yuStepSeq, min_eq_left hmul, ih (by omega), pow_succ']

private theorem yuStepIdx₀_spec {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) :
    e < (p - 1) * p ^ yuStepIdx₀ p e := by
  have hk0 : yuStepIdx₀ p e = Nat.find (exists_yuStepSeq_gt p e hp he) := by
    simp [yuStepIdx₀, hp, he]
  have h := Nat.find_spec (exists_yuStepSeq_gt p e hp he)
  rw [← hk0, yuStepSeq_eq_pow_le hp he le_rfl] at h
  exact h

private theorem yuStepIdx₀_pred_le {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e)
    (hpos : 0 < yuStepIdx₀ p e) :
    (p - 1) * p ^ (yuStepIdx₀ p e - 1) ≤ e := by
  have hk0 : yuStepIdx₀ p e = Nat.find (exists_yuStepSeq_gt p e hp he) := by
    simp [yuStepIdx₀, hp, he]
  have hlt : yuStepIdx₀ p e - 1 < Nat.find (exists_yuStepSeq_gt p e hp he) := by omega
  have h := not_lt.mp (Nat.find_min (exists_yuStepSeq_gt p e hp he) hlt)
  rw [yuStepSeq_eq_pow_le hp he (Nat.sub_le _ _)] at h
  exact h

theorem yuQ_pos {p e : ℕ} (hp : p.Prime) : 0 < yuQ p e :=
  pow_pos hp.pos _

theorem yuR_pos {p e : ℕ} (hp : p.Prime) : 1 ≤ yuR p e :=
  yuStepSeq_pos p e hp.one_lt.le _

theorem two_mul_e_le_pred_mul_yuR {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    2 * e ≤ (p - 1) * yuR p e := by
  have hp2 : 2 ≤ p := hp.two_le
  set k₁ := yuStepIdx₀ p e
  have hr1 : yuStepSeq p e k₁ = p ^ k₁ := yuStepSeq_eq_pow_le hp2 he le_rfl
  have hgt : e < (p - 1) * p ^ k₁ := yuStepIdx₀_spec hp2 he
  by_cases h2e : 2 * e ≤ (p - 1) * yuStepSeq p e k₁
  · simp [yuR, yuStepIdx, k₁, h2e]
  · have hidx : yuStepIdx p e = k₁ + 1 := by simp [yuStepIdx, k₁, h2e]
    have hgt' : yuStepSeq p e k₁ + e ≤ p * yuStepSeq p e k₁ := by
      rw [hr1]
      have h1 : (p - 1) * p ^ k₁ + p ^ k₁ = p * p ^ k₁ := by
        cases p with
        | zero => omega
        | succ p' => simp [Nat.succ_mul]
      omega
    have hr2 : yuR p e = p ^ k₁ + e := by
      rw [yuR, hidx, yuStepSeq, min_eq_right hgt', hr1]
    rw [hr2, mul_add]
    have hp1 : 1 ≤ p - 1 := by omega
    nlinarith

theorem e_div_pred_le_yuRho {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (e : ℝ) / ((p : ℝ) - 1) ≤ yuRho p e := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have h := two_mul_e_le_pred_mul_yuR hp he
  have hR : 2 * (e : ℝ) ≤ ((p : ℝ) - 1) * (yuR p e : ℝ) := by
    have hp1N : (p - 1 : ℕ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    have h' : ((2 * e : ℕ) : ℝ) ≤ (((p - 1) * yuR p e : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [hp1N] at h'
    exact h'
  rw [yuRho, le_sub_iff_add_le, ← two_mul, mul_div_assoc', div_le_iff₀ hp1]
  linarith

theorem yuRho_pos {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : 0 < yuRho p e := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have he0 : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  exact lt_of_lt_of_le (div_pos he0 hp1) (e_div_pred_le_yuRho hp he)

theorem half_le_yuRho {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : (1 / 2 : ℝ) ≤ yuRho p e := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hr := yuR_pos (p := p) (e := e) hp
  by_cases hp3 : p = 2
  · subst hp3
    have h := e_div_pred_le_yuRho hp he
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    norm_num at h
    linarith
  · have hp3' : 3 ≤ p := by omega
    have h1 := two_mul_e_le_pred_mul_yuR hp he
    have h2 : (yuR p e : ℝ) ≥ 1 := by exact_mod_cast hr
    have h3 : (e : ℝ) / ((p : ℝ) - 1) ≤ (yuR p e : ℝ) / 2 := by
      rw [div_le_div_iff₀ hp1 zero_lt_two]
      have h' : 2 * (e : ℝ) ≤ ((p : ℝ) - 1) * (yuR p e : ℝ) := by
        have hp1N : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        have hm : ((2 * e : ℕ) : ℝ) ≤ (((p - 1) * yuR p e : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at hm; rw [hp1N] at hm; exact hm
      linarith
    rw [yuRho]
    linarith

theorem yuQ_le_two_mul_yuRho {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (yuQ p e : ℝ) ≤ 2 * yuRho p e := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  set k₁ := yuStepIdx₀ p e
  have hr1 : yuStepSeq p e k₁ = p ^ k₁ := yuStepSeq_eq_pow_le hp2 he le_rfl
  have hgt : e < (p - 1) * p ^ k₁ := yuStepIdx₀_spec hp2 he
  by_cases h2e : 2 * e ≤ (p - 1) * yuStepSeq p e k₁
  · have hidx : yuStepIdx p e = k₁ := by simp [yuStepIdx, k₁, h2e]
    have hQ : yuQ p e = p ^ k₁ := by rw [yuQ, hidx]
    have hR : yuR p e = p ^ k₁ := by rw [yuR, hidx, hr1]
    have h2e' : 2 * (e : ℝ) ≤ ((p : ℝ) - 1) * (p ^ k₁ : ℝ) := by
      rw [hr1] at h2e
      have hp1N : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have hm : ((2 * e : ℕ) : ℝ) ≤ (((p - 1) * p ^ k₁ : ℕ) : ℝ) := by exact_mod_cast h2e
      push_cast at hm; rw [hp1N] at hm; exact hm
    rw [yuRho, hQ, hR, mul_sub]
    have hdiv : 2 * ((e : ℝ) / ((p : ℝ) - 1)) ≤ (p ^ k₁ : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hp1]
      linarith
    push_cast
    linarith
  · have hidx : yuStepIdx p e = k₁ + 1 := by simp [yuStepIdx, k₁, h2e]
    have hlt2e : (p - 1) * p ^ k₁ < 2 * e := by rw [← hr1]; omega
    have hgt' : yuStepSeq p e k₁ + e ≤ p * yuStepSeq p e k₁ := by
      rw [hr1]
      have h1 : (p - 1) * p ^ k₁ + p ^ k₁ = p * p ^ k₁ := by
        cases p with
        | zero => omega
        | succ p' => simp [Nat.succ_mul]
      omega
    have hR : yuR p e = p ^ k₁ + e := by
      rw [yuR, hidx, yuStepSeq, min_eq_right hgt', hr1]
    have hQ : yuQ p e = p ^ (k₁ + 1) := by rw [yuQ, hidx]
    have hlt2eR : ((p : ℝ) - 1) * (p ^ k₁ : ℝ) ≤ 2 * (e : ℝ) := by
      have hp1N : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have hm : (((p - 1) * p ^ k₁ : ℕ) : ℝ) ≤ ((2 * e : ℕ) : ℝ) := by exact_mod_cast hlt2e.le
      push_cast at hm; rw [hp1N] at hm; exact hm
    have hp2R : (0 : ℝ) ≤ (p : ℝ) - 2 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    have h2rho : 2 * yuRho p e =
        2 * (p ^ k₁ : ℝ) + 2 * ((p : ℝ) - 2) * (e : ℝ) / ((p : ℝ) - 1) := by
      rw [yuRho, hR]; push_cast; field_simp [hp1.ne']; ring
    rw [hQ, h2rho, Nat.cast_pow, pow_succ']
    have hkey : ((p : ℝ) - 2) * (p ^ k₁ : ℝ) ≤ 2 * ((p : ℝ) - 2) * (e : ℝ) / ((p : ℝ) - 1) := by
      rw [le_div_iff₀ hp1]
      nlinarith
    linarith

theorem yuRho_le_two_mul_e {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    yuRho p e ≤ 2 * (e : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hp1_ge : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  set k₁ := yuStepIdx₀ p e
  have hr1 : yuStepSeq p e k₁ = p ^ k₁ := yuStepSeq_eq_pow_le hp2 he le_rfl
  by_cases h2e : 2 * e ≤ (p - 1) * yuStepSeq p e k₁
  · have hidx : yuStepIdx p e = k₁ := by simp [yuStepIdx, k₁, h2e]
    have hR : yuR p e = p ^ k₁ := by rw [yuR, hidx, hr1]
    rw [yuRho, hR]
    rcases Nat.eq_zero_or_pos k₁ with hk0 | hkpos
    · rw [hk0, pow_zero, Nat.cast_one]
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      have hpos : (0 : ℝ) ≤ (e : ℝ) / ((p : ℝ) - 1) := by positivity
      linarith
    · have hpred := yuStepIdx₀_pred_le hp2 he hkpos
      have hpredR : ((p : ℝ) - 1) * (p ^ (k₁ - 1) : ℝ) ≤ (e : ℝ) := by
        have hp1N : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        have hm : (((p - 1) * p ^ (k₁ - 1) : ℕ) : ℝ) ≤ (e : ℝ) := by exact_mod_cast hpred
        push_cast at hm; rw [hp1N] at hm; exact hm
      have hpk : (p ^ k₁ : ℝ) = (p : ℝ) * (p ^ (k₁ - 1) : ℝ) := by
        have hk : k₁ = (k₁ - 1) + 1 := by omega
        conv_lhs => rw [hk, pow_succ']
      have hbound : (p ^ k₁ : ℝ) ≤ (p : ℝ) * (e : ℝ) / ((p : ℝ) - 1) := by
        rw [hpk, le_div_iff₀ hp1]
        nlinarith
      have hpe : (p : ℝ) * (e : ℝ) / ((p : ℝ) - 1) - (e : ℝ) / ((p : ℝ) - 1) = (e : ℝ) := by
        field_simp [hp1.ne']
      have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
      push_cast at hbound ⊢
      linarith
  · have hidx : yuStepIdx p e = k₁ + 1 := by simp [yuStepIdx, k₁, h2e]
    have hlt2e : (p - 1) * p ^ k₁ < 2 * e := by rw [← hr1]; omega
    have hgt : e < (p - 1) * p ^ k₁ := yuStepIdx₀_spec hp2 he
    have hgt' : yuStepSeq p e k₁ + e ≤ p * yuStepSeq p e k₁ := by
      rw [hr1]
      have h1 : (p - 1) * p ^ k₁ + p ^ k₁ = p * p ^ k₁ := by
        cases p with
        | zero => omega
        | succ p' => simp [Nat.succ_mul]
      omega
    have hR : yuR p e = p ^ k₁ + e := by
      rw [yuR, hidx, yuStepSeq, min_eq_right hgt', hr1]
    have hpk : (p ^ k₁ : ℝ) ≤ 2 * (e : ℝ) / ((p : ℝ) - 1) := by
      rw [le_div_iff₀ hp1]
      have hp1N : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have hm : (((p - 1) * p ^ k₁ : ℕ) : ℝ) ≤ ((2 * e : ℕ) : ℝ) := by exact_mod_cast hlt2e.le
      push_cast at hm; rw [hp1N] at hm; linarith
    have hediv : (e : ℝ) / ((p : ℝ) - 1) ≤ (e : ℝ) :=
      div_le_self (Nat.cast_nonneg e) hp1_ge
    have h2e_div :
        2 * (e : ℝ) / ((p : ℝ) - 1) - (e : ℝ) / ((p : ℝ) - 1) = (e : ℝ) / ((p : ℝ) - 1) := by
      ring
    rw [yuRho, hR]; push_cast
    linarith

theorem yuR_le_three_mul_e {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (yuR p e : ℝ) ≤ 3 * (e : ℝ) := by
  have h1 := yuRho_le_two_mul_e hp he
  have hp1_ge : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have h2 : (e : ℝ) / ((p : ℝ) - 1) ≤ (e : ℝ) :=
    div_le_self (Nat.cast_nonneg e) hp1_ge
  rw [yuRho] at h1
  linarith

theorem one_div_yuRho_mul_log_le {p e f : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hf : 1 ≤ f) :
    1 / (yuRho p e * (f : ℝ) * Real.log (p : ℝ)) ≤ 2 / Real.log 3 := by
  have hrho_pos := yuRho_pos hp he
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [div_le_div_iff₀ (by positivity) hlog3_pos, one_mul]
  by_cases hp2 : p = 2
  · subst hp2
    have hrho1 : (1 : ℝ) ≤ yuRho 2 e := by
      have h := e_div_pred_le_yuRho hp he
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      norm_num at h
      linarith
    have hlog32 : Real.log 3 ≤ 2 * Real.log 2 := by
      have : (3 : ℝ) ≤ 2 ^ (2 : ℕ) := by norm_num
      calc Real.log 3 ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by norm_num) this
        _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
    calc Real.log 3 ≤ 2 * (1 * 1 * Real.log 2) := by linarith
      _ ≤ 2 * (yuRho 2 e * (f : ℝ) * Real.log 2) := by gcongr
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := hp.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    have hlog3p : Real.log 3 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp3
    have hhalf := half_le_yuRho hp he
    calc Real.log 3 = 2 * ((1 / 2 : ℝ) * 1 * Real.log 3) := by ring
      _ ≤ 2 * (yuRho p e * (f : ℝ) * Real.log (p : ℝ)) := by gcongr

theorem yuQ_div_yuRho_mul_log_le {p e f : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hf : 1 ≤ f) :
    (yuQ p e : ℝ) / (yuRho p e * (f : ℝ) * Real.log (p : ℝ)) ≤ 2 / Real.log 2 := by
  have hrho_pos := yuRho_pos hp he
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2p : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hp.two_le)
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlog2_pos hlog2p
  have hQ2 := yuQ_le_two_mul_yuRho hp he
  rw [div_le_div_iff₀ (by positivity) hlog2_pos]
  calc (yuQ p e : ℝ) * Real.log 2
      ≤ (2 * yuRho p e) * Real.log 2 := by gcongr
    _ = 2 * (yuRho p e * 1 * Real.log 2) := by ring
    _ ≤ 2 * (yuRho p e * (f : ℝ) * Real.log (p : ℝ)) := by gcongr

end PrimePowerStep

section ExactLTE

variable {K : Type*} [Field K] [NumberField K]

private theorem add_one_pow_sub_one_eq_sum_Icc {R : Type*} [CommRing R] (y : R) {m : ℕ}
    (hm : 1 ≤ m) :
    (y + 1) ^ m - 1 = ∑ j ∈ Finset.Icc 1 m, (m.choose j : R) * y ^ j := by
  rw [add_pow, Finset.sum_range_eq_add_Ico _ (by omega : 0 < m + 1)]
  have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := rfl
  rw [hIco]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem add_one_pow_sub_one_eq_linear_add_sum_Icc {R : Type*} [CommRing R] (y : R) {m : ℕ}
    (hm : 1 ≤ m) :
    (y + 1) ^ m - 1 =
      (m : R) * y + ∑ j ∈ Finset.Icc 2 m, (m.choose j : R) * y ^ j := by
  rw [add_one_pow_sub_one_eq_sum_Icc y hm]
  have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp [Nat.choose_one_right]

/-- Binomial step for `p`-th powers: if `ord_v(u - 1) ≥ r`, then
`ord_v(u ^ p - 1) ≥ min(p * r, r + e)`. -/
theorem valued_pow_prime_sub_one_le (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {u : v.adicCompletion K} {r : ℕ}
    (hu : Valued.v (u - 1) ≤ WithZero.exp (-(r : ℤ))) :
    Valued.v (u ^ p - 1) ≤
      WithZero.exp (-((min (p * r) (r + v.asIdeal.ramificationIdx ℤ) : ℕ) : ℤ)) := by
  set y : v.adicCompletion K := u - 1
  have hu_eq : u = y + 1 := by simp [y]
  have hpow : u ^ p - 1 = ∑ j ∈ Finset.Icc 1 p, (p.choose j : v.adicCompletion K) * y ^ j := by
    rw [hu_eq, add_one_pow_sub_one_eq_sum_Icc y hp.one_lt.le]
  rw [hpow]
  refine valued_sum_le_exp_neg v _ _ _ fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rcases eq_or_ne j p with rfl | hjp
  · rw [Nat.choose_self, Nat.cast_one, one_mul, map_pow]
    calc Valued.v y ^ j ≤ WithZero.exp (-(r : ℤ)) ^ j := pow_le_pow_left hu j
      _ = WithZero.exp (-((j * r : ℕ) : ℤ)) := by
          rw [← WithZero.exp_nsmul]; push_cast; ring_nf
      _ ≤ WithZero.exp (-((min (j * r) (r + v.asIdeal.ramificationIdx ℤ) : ℕ) : ℤ)) := by
          rw [WithZero.exp_le_exp]
          have : min (j * r) (r + v.asIdeal.ramificationIdx ℤ) ≤ j * r := min_le_left _ _
          omega
  · have hjlt : j < p := lt_of_le_of_ne hj.2 hjp
    obtain ⟨c, hc⟩ := hp.dvd_choose_self (by omega) hjlt
    have hcoeff : Valued.v (p.choose j : v.adicCompletion K) ≤
        WithZero.exp (-(v.asIdeal.ramificationIdx ℤ : ℤ)) := by
      rw [hc, Nat.cast_mul, map_mul]
      have hvp : Valued.v (p : v.adicCompletion K) =
          WithZero.exp (-(v.asIdeal.ramificationIdx ℤ : ℤ)) := by
        rw [valued_eq_exp_neg_compOrder v (Nat.cast_ne_zero.mpr hp.ne_zero),
          compOrder_natCast_prime v hp hv]
      rw [hvp]
      exact mul_le_of_le_one_right zero_le (valued_natCast_le_one v c)
    have hyj : Valued.v (y ^ j) ≤ WithZero.exp (-(r : ℤ)) := by
      rw [map_pow]
      calc Valued.v y ^ j ≤ WithZero.exp (-(r : ℤ)) ^ j := pow_le_pow_left hu j
        _ = WithZero.exp (-((j * r : ℕ) : ℤ)) := by
            rw [← WithZero.exp_nsmul]; push_cast; ring_nf
        _ ≤ WithZero.exp (-(r : ℤ)) := by
            rw [WithZero.exp_le_exp]
            have : r ≤ j * r := Nat.le_mul_of_pos_left r hj.1
            omega
    calc Valued.v ((p.choose j : v.adicCompletion K) * y ^ j)
        ≤ WithZero.exp (-((v.asIdeal.ramificationIdx ℤ : ℤ) + (r : ℤ))) :=
          valued_mul_le_exp_neg v hcoeff hyj
      _ ≤ WithZero.exp (-((min (p * r) (r + v.asIdeal.ramificationIdx ℤ) : ℕ) : ℤ)) := by
          rw [WithZero.exp_le_exp]
          have : min (p * r) (r + v.asIdeal.ramificationIdx ℤ) ≤ r + v.asIdeal.ramificationIdx ℤ :=
            min_le_right _ _
          omega

theorem valued_pow_prime_pow_sub_one_le (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {u : v.adicCompletion K}
    (hu : Valued.v (u - 1) ≤ WithZero.exp (-1 : ℤ)) (j : ℕ) :
    Valued.v (u ^ (p ^ j) - 1) ≤
      WithZero.exp (-(yuStepSeq p (v.asIdeal.ramificationIdx ℤ) j : ℤ)) := by
  induction j with
  | zero => simpa [yuStepSeq] using hu
  | succ j ih =>
    rw [pow_succ, pow_mul, yuStepSeq]
    exact valued_pow_prime_sub_one_le v hp hv ih

theorem valued_pow_yuQ_sub_one_le (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {u : v.adicCompletion K}
    (hu : Valued.v (u - 1) ≤ WithZero.exp (-1 : ℤ)) :
    Valued.v (u ^ yuQ p (v.asIdeal.ramificationIdx ℤ) - 1) ≤
      WithZero.exp (-(yuR p (v.asIdeal.ramificationIdx ℤ) : ℤ)) := by
  exact valued_pow_prime_pow_sub_one_le v hp hv hu (yuStepIdx p (v.asIdeal.ramificationIdx ℤ))

/-- Exact Lifting-the-Exponent for `p`-th powers when `(p - 1) * ord_v(u - 1) > e`. -/
theorem compOrder_pow_prime_sub_one_eq (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {u : v.adicCompletion K}
    (hu1 : u ≠ 1) (hlt : (v.asIdeal.ramificationIdx ℤ : ℤ) < ((p : ℤ) - 1) * compOrder v (u - 1)) :
    u ^ p ≠ 1 ∧ compOrder v (u ^ p - 1) = compOrder v (u - 1) + v.asIdeal.ramificationIdx ℤ := by
  set y : v.adicCompletion K := u - 1
  set e : ℕ := v.asIdeal.ramificationIdx ℤ
  have hy0 : y ≠ 0 := sub_ne_zero.mpr hu1
  have hy_pos : 0 < compOrder v y := by
    have he_pos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast v.asIdeal.ramificationIdx_pos ℤ
    have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.two_le; omega
    nlinarith
  have hu_eq : u = y + 1 := by simp [y]
  have hsplit : u ^ p - 1 = (p : v.adicCompletion K) * y +
      ∑ j ∈ Finset.Icc 2 p, (p.choose j : v.adicCompletion K) * y ^ j := by
    rw [hu_eq, add_one_pow_sub_one_eq_linear_add_sum_Icc y hp.one_lt.le]
  have hmain_ne : (p : v.adicCompletion K) * y ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) hy0
  have hmain_ord : compOrder v ((p : v.adicCompletion K) * y) = compOrder v y + (e : ℤ) := by
    rw [compOrder_mul v (Nat.cast_ne_zero.mpr hp.ne_zero) hy0, compOrder_natCast_prime v hp hv,
      add_comm]
  have htail_lt : Valued.v (∑ j ∈ Finset.Icc 2 p, (p.choose j : v.adicCompletion K) * y ^ j) <
      Valued.v ((p : v.adicCompletion K) * y) := by
    rw [valued_eq_exp_neg_compOrder v hmain_ne, hmain_ord]
    have hbound : Valued.v (∑ j ∈ Finset.Icc 2 p, (p.choose j : v.adicCompletion K) * y ^ j) ≤
        WithZero.exp (-(compOrder v y + (e : ℤ) + 1)) := by
      refine valued_sum_le_exp_neg v _ _ _ fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rcases eq_or_ne j p with rfl | hjp
      · rw [Nat.choose_self, Nat.cast_one, one_mul, valued_le_exp_neg_iff]
        right
        rw [compOrder_pow]
        nlinarith
      · have hjlt : j < p := lt_of_le_of_ne hj.2 hjp
        obtain ⟨c, hc⟩ := hp.dvd_choose_self (by omega) hjlt
        have hcoeff : Valued.v (p.choose j : v.adicCompletion K) ≤ WithZero.exp (-(e : ℤ)) := by
          rw [hc, Nat.cast_mul, map_mul,
            valued_eq_exp_neg_compOrder v (Nat.cast_ne_zero.mpr hp.ne_zero),
            compOrder_natCast_prime v hp hv]
          exact mul_le_of_le_one_right zero_le (valued_natCast_le_one v c)
        have hyj : Valued.v (y ^ j) ≤ WithZero.exp (-(2 * compOrder v y)) := by
          rw [valued_le_exp_neg_iff]
          right
          rw [compOrder_pow]
          have hj2 : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj.1
          nlinarith
        calc Valued.v ((p.choose j : v.adicCompletion K) * y ^ j)
            ≤ WithZero.exp (-((e : ℤ) + 2 * compOrder v y)) :=
              valued_mul_le_exp_neg v hcoeff hyj
          _ ≤ WithZero.exp (-(compOrder v y + (e : ℤ) + 1)) := by
              rw [WithZero.exp_le_exp]; omega
    exact lt_of_le_of_lt hbound (WithZero.exp_lt_exp.mpr (by omega))
  have hres := compOrder_add_eq_left_of_lt v hmain_ne htail_lt
  rw [← hsplit, hmain_ord] at hres
  exact ⟨sub_ne_zero.mp hres.1, hres.2⟩

/-- Exact Lifting-the-Exponent for coprime powers `p ∤ m` when `ord_v(u - 1) ≥ 1`. -/
theorem compOrder_pow_coprime_sub_one_eq (v : HeightOneSpectrum (𝓞 K)) {p : ℕ}
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {u : v.adicCompletion K}
    (hu1 : u ≠ 1) (hpos : 1 ≤ compOrder v (u - 1)) {m : ℕ} (hm : ¬ p ∣ m) :
    u ^ m ≠ 1 ∧ compOrder v (u ^ m - 1) = compOrder v (u - 1) := by
  set y : v.adicCompletion K := u - 1
  have hy0 : y ≠ 0 := sub_ne_zero.mpr hu1
  have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ dvd_zero p)
  have hu_eq : u = y + 1 := by simp [y]
  have hsplit : u ^ m - 1 = (m : v.adicCompletion K) * y +
      ∑ j ∈ Finset.Icc 2 m, (m.choose j : v.adicCompletion K) * y ^ j := by
    rw [hu_eq, add_one_pow_sub_one_eq_linear_add_sum_Icc y (Nat.pos_of_ne_zero hm0)]
  have hvm : Valued.v (m : v.adicCompletion K) = 1 := by
    have hcast : (m : v.adicCompletion K) = algebraMap K (v.adicCompletion K) ((m : ℤ) : K) := by
      simp
    rw [hcast]
    have hval := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v ((m : ℤ) : K)
    exact hval.trans (valuation_intCast_eq_one_of_not_dvd v hv
      (by simpa [Int.natCast_dvd_natCast] using hm))
  have hmain_ne : (m : v.adicCompletion K) * y ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm0) hy0
  have hmain_ord : compOrder v ((m : v.adicCompletion K) * y) = compOrder v y := by
    rw [compOrder, map_mul, hvm, one_mul, compOrder]
  have htail_lt : Valued.v (∑ j ∈ Finset.Icc 2 m, (m.choose j : v.adicCompletion K) * y ^ j) <
      Valued.v ((m : v.adicCompletion K) * y) := by
    rw [valued_eq_exp_neg_compOrder v hmain_ne, hmain_ord]
    have hbound : Valued.v (∑ j ∈ Finset.Icc 2 m, (m.choose j : v.adicCompletion K) * y ^ j) ≤
        WithZero.exp (-(2 * compOrder v y)) := by
      refine valued_sum_le_exp_neg v _ _ _ fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [map_mul]
      refine (mul_le_of_le_one_left zero_le (valued_natCast_le_one v _)).trans ?_
      rw [valued_le_exp_neg_iff]
      right
      rw [compOrder_pow]
      have hj2 : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj.1
      nlinarith
    exact lt_of_le_of_lt hbound (WithZero.exp_lt_exp.mpr (by omega))
  have hres := compOrder_add_eq_left_of_lt v hmain_ne htail_lt
  rw [← hsplit, hmain_ord] at hres
  exact ⟨sub_ne_zero.mp hres.1, hres.2⟩

/-- General exact Lifting-the-Exponent on `v.adicCompletion K` (and root-of-unity exclusion):
whenever `u ≠ 1` and `(p - 1) * ord_v(u - 1) > e`, for every nonzero `m : ℤ`, `u ^ m ≠ 1` and
`ord_v(u ^ m - 1) = ord_v(u - 1) + e * v_p(m)`. -/
theorem compOrder_zpow_sub_one_eq (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {u : v.adicCompletion K}
    (hu1 : u ≠ 1) (hlt : (v.asIdeal.ramificationIdx ℤ : ℤ) < ((p : ℤ) - 1) * compOrder v (u - 1))
    {m : ℤ} (hm : m ≠ 0) :
    u ^ m ≠ 1 ∧
      compOrder v (u ^ m - 1) =
        compOrder v (u - 1) + (v.asIdeal.ramificationIdx ℤ : ℤ) * (padicValInt p m : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  set e : ℕ := v.asIdeal.ramificationIdx ℤ
  have he_pos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast v.asIdeal.ramificationIdx_pos ℤ
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.two_le; omega
  have hpos : 1 ≤ compOrder v (u - 1) := by nlinarith
  have hu0 : u ≠ 0 := by
    intro h0
    have : compOrder v (u - 1) = 0 := by simp [h0]
    omega
  have hvu : Valued.v u = 1 := by
    have : u = 1 + (u - 1) := by ring
    rw [this]
    have hlt1 : Valued.v (u - 1) < Valued.v (1 : v.adicCompletion K) := by
      rw [map_one, valued_eq_exp_neg_compOrder v (sub_ne_zero.mpr hu1)]
      exact WithZero.exp_lt_exp.mpr (by omega)
    simpa using Valuation.map_add_eq_of_lt_left _ hlt1
  have hnat : ∀ n : ℕ, n ≠ 0 →
      u ^ n ≠ 1 ∧
        compOrder v (u ^ n - 1) = compOrder v (u - 1) + (e : ℤ) * (multiplicity p n : ℤ) := by
    intro n hn
    set k := multiplicity p n
    obtain ⟨w, hw⟩ := (multiplicity_dvd_iff_le (p := p) hn).mpr (le_rfl : k ≤ multiplicity p n)
    have hndvd : ¬ p ∣ w := by
      intro ⟨c, hc⟩
      have hle : k + 1 ≤ multiplicity p n :=
        (multiplicity_dvd_iff_le (p := p) hn).mp ⟨c, by rw [hw, hc, pow_succ]; ring⟩
      omega
    have hpk : ∀ j : ℕ, u ^ (p ^ j) ≠ 1 ∧
        compOrder v (u ^ (p ^ j) - 1) = compOrder v (u - 1) + (e : ℤ) * (j : ℤ) := by
      intro j
      induction j with
      | zero => simp [hu1]
      | succ j ih =>
        rw [pow_succ, pow_mul]
        have hej : (0 : ℤ) ≤ (e : ℤ) * (j : ℤ) := mul_nonneg he_pos.le (Nat.cast_nonneg j)
        have hltj : (e : ℤ) < ((p : ℤ) - 1) * compOrder v (u ^ (p ^ j) - 1) := by
          rw [ih.2]; nlinarith
        have hstep := compOrder_pow_prime_sub_one_eq v hp hv ih.1 hltj
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2, ih.2]; push_cast; ring
    have hpk_k := hpk k
    have hpos_k : 1 ≤ compOrder v (u ^ (p ^ k) - 1) := by rw [hpk_k.2]; nlinarith
    have hcop := compOrder_pow_coprime_sub_one_eq v hv hpk_k.1 hpos_k hndvd
    rw [← pow_mul, ← hw] at hcop
    exact ⟨hcop.1, hcop.2.trans hpk_k.2⟩
  have hpv : padicValInt p m = multiplicity p m.natAbs := rfl
  rw [hpv]
  rcases Int.natAbs_eq m with hmpos | hmneg
  · have hn0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
    have hres := hnat m.natAbs hn0
    rw [hmpos, zpow_natCast, Int.natAbs_natCast]
    exact hres
  · have hn0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
    have hres := hnat m.natAbs hn0
    rw [hmneg, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have hun0 : u ^ m.natAbs ≠ 0 := pow_ne_zero _ hu0
    have hneq : (u ^ m.natAbs)⁻¹ ≠ 1 := fun h ↦ hres.1 (inv_eq_one.mp h)
    have hsub : (u ^ m.natAbs)⁻¹ - 1 = -(u ^ m.natAbs)⁻¹ * (u ^ m.natAbs - 1) := by
      field_simp [hun0]; ring
    have hord : compOrder v ((u ^ m.natAbs)⁻¹ - 1) = compOrder v (u ^ m.natAbs - 1) := by
      rw [hsub, compOrder_mul v (neg_ne_zero.mpr (inv_ne_zero hun0)) (sub_ne_zero.mpr hres.1),
        compOrder_neg, compOrder_inv, compOrder_pow]
      have h0 : compOrder v u = 0 := by simp [compOrder, hvu]
      simp [h0]
    exact ⟨hneq, hord.trans hres.2⟩

/-- Root-of-unity exclusion on `K`: if `ord_v(x - 1) > e / (p - 1)` and `x ≠ 1`, then `x ^ m ≠ 1`
for all nonzero `m : ℤ`. -/
theorem zpow_ne_one_of_localOrder_sub_one_gt (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {x : K} (hx1 : x ≠ 1)
    (hlt : (v.asIdeal.ramificationIdx ℤ : ℤ) < ((p : ℤ) - 1) * localOrder v (x - 1))
    {m : ℤ} (hm : m ≠ 0) :
    x ^ m ≠ 1 := by
  intro hxm
  set u : v.adicCompletion K := algebraMap K (v.adicCompletion K) x
  have hu1 : u ≠ 1 :=
    fun h ↦ hx1 ((algebraMap K (v.adicCompletion K)).injective (by simpa [u] using h))
  have hsub : u - 1 = algebraMap K (v.adicCompletion K) (x - 1) := by simp [u]
  have hlt' : (v.asIdeal.ramificationIdx ℤ : ℤ) < ((p : ℤ) - 1) * compOrder v (u - 1) := by
    rwa [hsub, compOrder_algebraMap]
  have hne := (compOrder_zpow_sub_one_eq v hp hv hu1 hlt' hm).1
  apply hne
  have hmap : u ^ m = algebraMap K (v.adicCompletion K) (x ^ m) := by simp [u]
  rw [hmap, hxm, map_one]

end ExactLTE

end NumberField.YuPadic
