module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.DuffinSchaeffer

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.Anatomy
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.Defs
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.OverlapSieve
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.ResonantMeasure
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.SingleResonantLower
import PaperLib.NumberTheory.DiophantineApproximation.Metric.UnitDuffinSchaeffer
import PaperLib.Probability.BorelCantelli.FatouSet

/-!
# Koukoulopoulos–Maynard Divergence Theorem and Duffin–Schaeffer Dichotomy

This module completes the unconditional proof under standard Lean axioms of the
Koukoulopoulos–Maynard theorem resolving the Duffin–Schaeffer conjecture:

- `volume_coprimeApproximableSet_inter_Ico_eq_one_of_not_summable`: if $\psi : \mathbb{N} \to
  \mathbb{R}$ satisfies $\psi(q) \ge 0$ for all $q \ge 1$ and
  $\sum_{q=1}^\infty \varphi(q)\,\psi(q)/q = \infty$, then
  $\mathrm{vol}(\mathcal{W}^{\mathrm{cop}}(\psi) \cap [0, 1)) = 1$.
- `duffin_schaeffer_dichotomy`: full convergence/divergence characterization for nonnegative
  approximation functions $\psi$.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore`: extends the core GCD
  graph namespace with the Duffin–Schaeffer endgame theorems.

## Main results

- `GCDGraphCore.volume_coprimeApproximableSet_inter_Ico_eq_one_of_not_summable`
- `GCDGraphCore.duffin_schaeffer_dichotomy`

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
- P. X. Gallagher, *Approximation by reduced fractions*, Journal of the Mathematical Society of
  Japan 13 (1961), 342–345, DOI: `10.2969/jmsj/01340342`.
- A. D. Pollington and R. C. Vaughan, *The $k$-dimensional Duffin and Schaeffer conjecture*,
  Mathematika 37 (1990), no. 2, 190–200, DOI: `10.1112/S0025579300013012`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

/-! ### Section 1: Totient Lower Bounds and Truncation -/

private lemma odd_le_sq_totient :
    ∀ m : ℕ, 1 ≤ m → ¬ 2 ∣ m → m ≤ m.totient ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hm_odd
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
    · simp
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp_ne2 : p ≠ 2 := fun h ↦ hm_odd (h ▸ hp_dvd)
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      let k := m.factorization p
      have hk1 : 1 ≤ k :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hp_dvd)
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      let m' := m / p ^ k
      have hm'_mul : p ^ k * m' = m := Nat.mul_div_cancel' hpk_dvd
      have hm'1 : 1 ≤ m' := by
        rcases eq_or_lt_of_le (Nat.zero_le m') with h0 | hpos
        · rw [← h0, mul_zero] at hm'_mul; omega
        · exact hpos
      have hm'_lt : m' < m := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ (by omega) (by omega)
        nlinarith
      have hm'_not_p : ¬ p ∣ m' := by
        intro hd
        have hd_pow : p ^ (k + 1) ∣ m := by
          rw [pow_succ, ← hm'_mul]
          exact mul_dvd_mul_left (p ^ k) hd
        have hk_le := (hp.pow_dvd_iff_le_factorization (by omega)).mp hd_pow
        omega
      have hm'_odd : ¬ 2 ∣ m' := fun h ↦ hm_odd (h.trans ⟨p ^ k, by linarith⟩)
      have hcop : Nat.Coprime (p ^ k) m' :=
        Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hm'_not_p)
      have hih : m' ≤ m'.totient ^ 2 := ih m' hm'_lt hm'1 hm'_odd
      have hpk_tot : (p ^ k).totient = p ^ (k - 1) * (p - 1) :=
        Nat.totient_prime_pow hp (by omega)
      have hpk_le : p ^ k ≤ (p ^ k).totient ^ 2 := by
        have hp_sq : p ≤ (p - 1) ^ 2 := by zify [show 1 ≤ p by omega]; nlinarith
        have hpk1 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
        calc p ^ k
            = p ^ (k - 1) * p := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          _ ≤ p ^ (k - 1) * (p - 1) ^ 2 := Nat.mul_le_mul_left _ hp_sq
          _ ≤ (p ^ (k - 1) * p ^ (k - 1)) * (p - 1) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
          _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
          _ = (p ^ k).totient ^ 2 := by rw [hpk_tot]
      have htot_eq : m.totient = (p ^ k).totient * m'.totient := by
        rw [← hm'_mul, Nat.totient_mul hcop]
      rw [htot_eq, mul_pow]
      calc m = p ^ k * m' := hm'_mul.symm
        _ ≤ (p ^ k).totient ^ 2 * m'.totient ^ 2 := Nat.mul_le_mul hpk_le hih

private lemma nat_le_two_mul_sq_totient (q : ℕ) (hq : 1 ≤ q) : q ≤ 2 * q.totient ^ 2 := by
  let k := q.factorization 2
  have h2k_dvd : 2 ^ k ∣ q := Nat.ordProj_dvd q 2
  let m := q / 2 ^ k
  have hm_mul : 2 ^ k * m = q := Nat.mul_div_cancel' h2k_dvd
  have hm1 : 1 ≤ m := by
    rcases eq_or_lt_of_le (Nat.zero_le m) with h0 | hpos
    · rw [← h0, mul_zero] at hm_mul; omega
    · exact hpos
  have hm_not2 : ¬ 2 ∣ m := by
    intro hd
    have hd_pow : 2 ^ (k + 1) ∣ q := by
      rw [pow_succ, ← hm_mul]
      exact mul_dvd_mul_left (2 ^ k) hd
    have hk_le := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd_pow
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    Nat.Coprime.pow_left k (Nat.prime_two.coprime_iff_not_dvd.mpr hm_not2)
  have hm_bd : m ≤ m.totient ^ 2 := odd_le_sq_totient m hm1 hm_not2
  have h2k_bd : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
    rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
    · have hk0' : k = 0 := by omega
      rw [hk0']; simp
    · rw [hk1]; norm_num
    · have htot : (2 ^ k).totient = 2 ^ (k - 1) := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
        norm_num
      have hexp : k ≤ (k - 1) * 2 := by omega
      have hle : 2 ^ k ≤ (2 ^ (k - 1)) ^ 2 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) hexp
      rw [htot]
      omega
  have htot_eq : q.totient = (2 ^ k).totient * m.totient := by
    rw [← hm_mul, Nat.totient_mul hcop]
  rw [htot_eq, mul_pow, ← hm_mul]
  exact (Nat.mul_le_mul h2k_bd hm_bd).trans_eq (by ring)

private lemma tendsto_inv_totient :
    Tendsto (fun q : ℕ ↦ (1 : ℝ) / (q.totient : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε ^ 2)
  refine ⟨max 1 N, fun q hq ↦ ?_⟩
  have hq1 : 1 ≤ q := (le_max_left 1 N).trans hq
  have hqN : N ≤ q := (le_max_right 1 N).trans hq
  have hqR : 2 / ε ^ 2 < (q : ℝ) := hN.trans_le (by exact_mod_cast hqN)
  have hsq : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
    exact_mod_cast nat_le_two_mul_sq_totient q hq1
  have hinv_sq : 1 / ε ^ 2 < (q.totient : ℝ) ^ 2 := by
    have h2 : 2 * (1 / ε ^ 2) = 2 / ε ^ 2 := by ring
    linarith only [hqR, hsq, h2]
  have hlt : 1 / ε < (q.totient : ℝ) := by
    nlinarith [show (1 / ε) ^ 2 = 1 / ε ^ 2 by ring, show (0 : ℝ) < 1 / ε by positivity]
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  calc (1 : ℝ) / (q.totient : ℝ)
      < 1 / (1 / ε) := one_div_lt_one_div_of_lt (by positivity) hlt
    _ = ε := one_div_one_div ε

private lemma integrable_finset_sum_real {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma block_first_moment_lb {ψ₁ : ℕ → ℝ} (hψ₁_nn : ∀ q, 0 ≤ ψ₁ q)
    (hψ₁_le_q4 : ∀ q, 2 ≤ q → ψ₁ q ≤ (q : ℝ) / 4) (hμ₁_le : ∀ q, duffinWeight ψ₁ q ≤ 1 / 4)
    {S : Finset ℕ} (hS_ge2 : ∀ q ∈ S, 2 ≤ q) (hS_ge : 1 ≤ ∑ q ∈ S, duffinWeight ψ₁ q) :
    (1 / 25 : ℝ) ≤
      ∫ x, ∑ q ∈ S, ((TauCeti.coprimeResonantSet ψ₁ q ∩ Set.Ico 0 1).indicator
        (fun _ ↦ (1 : ℝ)) x) ∂(volume.restrict (Set.Ico 0 1)) := by
  let μ_Ico : Measure ℝ := volume.restrict (Set.Ico 0 1)
  let A : ℕ → Set ℝ := fun q ↦ TauCeti.coprimeResonantSet ψ₁ q ∩ Set.Ico 0 1
  have hA_meas : ∀ q, MeasurableSet (A q) := fun q ↦
    (measurableSet_coprimeResonantSet ψ₁ q).inter measurableSet_Ico
  have hA_sub : ∀ q, A q ⊆ Set.Ico 0 1 := fun q ↦ Set.inter_subset_right
  have hZ_ind_int : ∀ q : ℕ, Integrable ((A q).indicator (fun _ ↦ (1 : ℝ))) μ_Ico := fun q ↦
    Integrable.of_bound (measurable_const.indicator (hA_meas q)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
        by_cases hx : x ∈ A q <;> simp [hx])
  have hZ_ind_val : ∀ q : ℕ,
      ∫ x, (A q).indicator (fun _ ↦ (1 : ℝ)) x ∂μ_Ico = (volume (A q)).toReal := fun q ↦ by
    rw [MeasureTheory.integral_indicator (hA_meas q), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Measure.restrict_apply (hA_meas q),
      Set.inter_eq_left.mpr (hA_sub q)]
  have hEZ_eq :
      ∫ x, ∑ q ∈ S, (A q).indicator (fun _ ↦ (1 : ℝ)) x ∂μ_Ico =
        ∑ q ∈ S, (volume (A q)).toReal := by
    rw [integral_finset_sum_real S fun q _ ↦ hZ_ind_int q]
    exact Finset.sum_congr rfl fun q _ ↦ hZ_ind_val q
  rw [hEZ_eq]
  have hterm : ∀ q ∈ S, (1 / 25 : ℝ) * duffinWeight ψ₁ q ≤ (volume (A q)).toReal :=
      fun q hq ↦ by
    have hq2 := hS_ge2 q hq
    have hq1 : 1 ≤ q := by omega
    have hlb := volume_coprimeResonantSet_inter_Ico_ge hq1 (hψ₁_nn q) (hψ₁_le_q4 q hq2)
    have hmin : min 1 (duffinWeight ψ₁ q) = duffinWeight ψ₁ q :=
      min_eq_right ((hμ₁_le q).trans (by norm_num))
    rw [hmin] at hlb
    have hfin : volume (A q) ≠ ⊤ := by
      have := measure_mono (hA_sub q) (μ := volume)
      rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at this
      exact ne_top_of_le_ne_top ENNReal.one_ne_top this
    have htr := ENNReal.toReal_mono hfin hlb
    rwa [ENNReal.toReal_ofReal
      (mul_nonneg (by norm_num) (duffinWeight_nonneg (hψ₁_nn q)))] at htr
  calc (1 / 25 : ℝ)
      ≤ (1 / 25 : ℝ) * ∑ q ∈ S, duffinWeight ψ₁ q :=
        le_mul_of_one_le_right (by norm_num) hS_ge
    _ = ∑ q ∈ S, (1 / 25 : ℝ) * duffinWeight ψ₁ q := Finset.mul_sum _ _ _
    _ ≤ ∑ q ∈ S, (volume (A q)).toReal := Finset.sum_le_sum hterm

private lemma block_second_moment_eq {ψ₁ : ℕ → ℝ} (S : Finset ℕ) :
    ∫ x, (∑ q ∈ S, ((TauCeti.coprimeResonantSet ψ₁ q ∩ Set.Ico 0 1).indicator
      (fun _ ↦ (1 : ℝ)) x)) ^ 2 ∂(volume.restrict (Set.Ico 0 1)) =
      ∑ p ∈ S, ∑ q ∈ S, (volume ((TauCeti.coprimeResonantSet ψ₁ p ∩ Set.Ico 0 1) ∩
        (TauCeti.coprimeResonantSet ψ₁ q ∩ Set.Ico 0 1))).toReal := by
  let μ_Ico : Measure ℝ := volume.restrict (Set.Ico 0 1)
  let A : ℕ → Set ℝ := fun q ↦ TauCeti.coprimeResonantSet ψ₁ q ∩ Set.Ico 0 1
  have hA_meas : ∀ q, MeasurableSet (A q) := fun q ↦
    (measurableSet_coprimeResonantSet ψ₁ q).inter measurableSet_Ico
  have hA_sub : ∀ q, A q ⊆ Set.Ico 0 1 := fun q ↦ Set.inter_subset_right
  have hsq_eq : (fun x ↦ (∑ q ∈ S, (A q).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2) =
      fun x ↦ ∑ p ∈ S, ∑ q ∈ S, (A p ∩ A q).indicator (fun _ ↦ (1 : ℝ)) x := by
    funext x
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hp : x ∈ A p <;> by_cases hq : x ∈ A q <;> simp [hp, hq]
  have hint2 : ∀ p q : ℕ, Integrable ((A p ∩ A q).indicator (fun _ ↦ (1 : ℝ))) μ_Ico :=
    fun p q ↦ Integrable.of_bound
      (measurable_const.indicator ((hA_meas p).inter (hA_meas q))).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
        by_cases hx : x ∈ A p ∩ A q <;> simp [hx])
  rw [hsq_eq, integral_finset_sum_real S fun p _ ↦
    integrable_finset_sum_real S fun q _ ↦ hint2 p q]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finset_sum_real S fun q _ ↦ hint2 p q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [MeasureTheory.integral_indicator ((hA_meas p).inter (hA_meas q)), setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def,
    Measure.restrict_apply ((hA_meas p).inter (hA_meas q)),
    Set.inter_eq_left.mpr (Set.inter_subset_left.trans (hA_sub p))]

private lemma block_second_moment_ub {ψ₁ : ℕ → ℝ} (hψ₁_nn : ∀ q, 0 ≤ ψ₁ q)
    {C_PV C_KM : ℝ} (hC_PV_pos : 0 < C_PV) (hC_KM_pos : 0 < C_KM)
    (hPV : ∀ (ψ : ℕ → ℝ) {v w : ℕ}, 1 ≤ v → 1 ≤ w → v ≠ w → 0 ≤ ψ v → 0 ≤ ψ w →
      volume (TauCeti.coprimeResonantSet ψ v ∩ TauCeti.coprimeResonantSet ψ w ∩ Set.Ico 0 1) ≤
        ENNReal.ofReal (C_PV * duffinWeight ψ v * duffinWeight ψ w *
          overlapFactor v w (overlapCutoff ψ v w)))
    (hKM : ∀ (T : ℝ), 1 ≤ T → ∀ (ψ : ℕ → ℝ) (S : Finset ℕ)
      [DecidablePred (fun e : ℕ × ℕ ↦ T ≤ overlapPrimeSum e.1 e.2 (overlapCutoff ψ e.1 e.2))],
      (∀ q ∈ S, 1 ≤ q) → (∀ q ∈ S, 0 ≤ ψ q) → 1 ≤ ∑ q ∈ S, duffinWeight ψ q →
      ∑ e ∈ (S ×ˢ S).filter (fun e ↦ T ≤ overlapPrimeSum e.1 e.2 (overlapCutoff ψ e.1 e.2)),
        duffinWeight ψ e.1 * duffinWeight ψ e.2 ≤
        C_KM * Real.exp (-2 * T) * (∑ q ∈ S, duffinWeight ψ q) ^ 2)
    {S : Finset ℕ} (hS_ge1 : ∀ q ∈ S, 1 ≤ q)
    (hS_ge : 1 ≤ ∑ q ∈ S, duffinWeight ψ₁ q) (hS_le : ∑ q ∈ S, duffinWeight ψ₁ q ≤ 2) :
    ∑ p ∈ S, ∑ q ∈ S, (volume ((TauCeti.coprimeResonantSet ψ₁ p ∩ Set.Ico 0 1) ∩
      (TauCeti.coprimeResonantSet ψ₁ q ∩ Set.Ico 0 1))).toReal ≤
      4 + 4 * C_PV * Real.exp 1 + 4 * C_PV * C_KM * Real.exp 1 := by
  classical
  let A : ℕ → Set ℝ := fun q ↦ TauCeti.coprimeResonantSet ψ₁ q ∩ Set.Ico 0 1
  let sumE : ℝ := ∑ e ∈ S ×ˢ S, overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2)
  let K : ℕ := Nat.ceil sumE + 1
  let E_off : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun e ↦ e.1 ≠ e.2)
  let E_lo : Finset (ℕ × ℕ) :=
    E_off.filter (fun e ↦ overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2) < 1)
  let E_k : ℕ → Finset (ℕ × ℕ) := fun k ↦
    E_off.filter (fun e ↦ (k : ℝ) ≤ overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2) ∧
      overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2) < (k : ℝ) + 1)
  have hE_off_cov : E_off ⊆ E_lo ∪ (Finset.Icc 1 K).biUnion E_k := by
    intro e he
    let v := overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2)
    have hv_nn : 0 ≤ v := overlapPrimeSum_nonneg e.1 e.2 (overlapCutoff ψ₁ e.1 e.2)
    rcases lt_or_ge v 1 with hv_lt | hv_ge
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hv_lt⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Nat.floor v, ?_, ?_⟩)
      · have hfl_ge : 1 ≤ Nat.floor v := Nat.le_floor (by exact_mod_cast hv_ge)
        have heSS : e ∈ S ×ˢ S := (Finset.mem_filter.mp he).1
        have hv_le_sum : v ≤ sumE := by
          let g : ℕ × ℕ → ℝ := fun e' ↦ overlapPrimeSum e'.1 e'.2 (overlapCutoff ψ₁ e'.1 e'.2)
          exact Finset.single_le_sum (f := g)
            (fun e' _ ↦ overlapPrimeSum_nonneg e'.1 e'.2 (overlapCutoff ψ₁ e'.1 e'.2)) heSS
        have hK_def : K = Nat.ceil sumE + 1 := rfl
        have hfl_le : Nat.floor v ≤ K := by
          have h1 : (Nat.floor v : ℝ) ≤ v := Nat.floor_le hv_nn
          have h2 : (Nat.floor v : ℝ) ≤ (Nat.ceil sumE : ℝ) :=
            h1.trans (hv_le_sum.trans (Nat.le_ceil sumE))
          exact ((Nat.cast_le.mp h2).trans (Nat.le_succ _)).trans_eq hK_def.symm
        exact Finset.mem_Icc.mpr ⟨hfl_ge, hfl_le⟩
      · dsimp only [E_k]
        rw [Finset.mem_filter]
        exact ⟨he, Nat.floor_le hv_nn, Nat.lt_floor_add_one v⟩
  have hterm_off : ∀ e ∈ E_off,
      (volume (A e.1 ∩ A e.2)).toReal ≤
        C_PV * duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2 *
          Real.exp (overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2)) := fun e he ↦ by
    have heSS := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hne := (Finset.mem_filter.mp he).2
    have hpv := hPV ψ₁ (hS_ge1 e.1 heSS.1) (hS_ge1 e.2 heSS.2) hne
      (hψ₁_nn e.1) (hψ₁_nn e.2)
    have hset : A e.1 ∩ A e.2 =
        TauCeti.coprimeResonantSet ψ₁ e.1 ∩ TauCeti.coprimeResonantSet ψ₁ e.2 ∩ Set.Ico 0 1 := by
      ext x; simp only [A, Set.mem_inter_iff]; tauto
    rw [hset]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpv
    have hrhs_nn : 0 ≤ C_PV * duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2 *
        Real.exp (overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC_PV_pos.le (duffinWeight_nonneg (hψ₁_nn e.1)))
        (duffinWeight_nonneg (hψ₁_nn e.2))) (Real.exp_pos _).le
    rw [overlapFactor_eq, ENNReal.toReal_ofReal hrhs_nn] at htr
    exact htr
  have hdiag_bd : ∑ q ∈ S, (volume (A q)).toReal ≤ 4 := by
    have hterm : ∀ q ∈ S, (volume (A q)).toReal ≤ 2 * duffinWeight ψ₁ q := fun q hq ↦ by
      have hle := volume_coprimeResonantSet_inter_Ico_le (ψ := ψ₁) (hS_ge1 q hq)
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (mul_nonneg zero_le_two (duffinWeight_nonneg (hψ₁_nn q)))] at htr
    calc ∑ q ∈ S, (volume (A q)).toReal
        ≤ ∑ q ∈ S, 2 * duffinWeight ψ₁ q := Finset.sum_le_sum hterm
      _ = 2 * ∑ q ∈ S, duffinWeight ψ₁ q := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left hS_le zero_le_two
      _ = 4 := by norm_num
  have hE_lo_bd : ∑ e ∈ E_lo, (volume (A e.1 ∩ A e.2)).toReal ≤ 4 * C_PV * Real.exp 1 := by
    calc ∑ e ∈ E_lo, (volume (A e.1 ∩ A e.2)).toReal
        ≤ ∑ e ∈ E_lo, C_PV * duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2 *
            Real.exp (overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2)) :=
          Finset.sum_le_sum fun e he ↦ hterm_off e (Finset.filter_subset _ _ he)
      _ ≤ ∑ e ∈ E_lo, (C_PV * Real.exp 1) * (duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2) :=
          Finset.sum_le_sum fun e he ↦ by
            have h1 := Real.exp_le_exp.mpr (Finset.mem_filter.mp he).2.le
            have hnn : 0 ≤ C_PV * duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2 :=
              mul_nonneg (mul_nonneg hC_PV_pos.le (duffinWeight_nonneg (hψ₁_nn e.1)))
                (duffinWeight_nonneg (hψ₁_nn e.2))
            calc _ = (C_PV * duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2) *
                    Real.exp (overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2)) := rfl
              _ ≤ (C_PV * duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2) * Real.exp 1 :=
                  mul_le_mul_of_nonneg_left h1 hnn
              _ = _ := by ring
      _ = (C_PV * Real.exp 1) * ∑ e ∈ E_lo, duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_PV * Real.exp 1) * ∑ e ∈ S ×ˢ S, duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun e _ _ ↦ mul_nonneg (duffinWeight_nonneg (hψ₁_nn e.1))
              (duffinWeight_nonneg (hψ₁_nn e.2))) (by positivity)
      _ = (C_PV * Real.exp 1) * (∑ q ∈ S, duffinWeight ψ₁ q) ^ 2 := by
          rw [Finset.sum_product, ← Finset.sum_mul_sum, sq]
      _ ≤ (C_PV * Real.exp 1) * 2 ^ 2 := by
          have hS_nn : 0 ≤ ∑ q ∈ S, duffinWeight ψ₁ q :=
            Finset.sum_nonneg fun q _ ↦ duffinWeight_nonneg (hψ₁_nn q)
          have := pow_le_pow_left₀ hS_nn hS_le 2
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = 4 * C_PV * Real.exp 1 := by ring
  have hE_k_bd : ∀ k ∈ Finset.Icc 1 K,
      ∑ e ∈ E_k k, (volume (A e.1 ∩ A e.2)).toReal ≤
        4 * C_PV * C_KM * Real.exp 1 * Real.exp (-(k : ℝ)) := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkm := hKM (k : ℝ) hk1 ψ₁ S hS_ge1 (fun q _ ↦ hψ₁_nn q) hS_ge
    have hE_k_sub : E_k k ⊆
        (S ×ˢ S).filter (fun e ↦ (k : ℝ) ≤ overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2)) :=
      fun e he ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.filter_subset _ _ he)).1, (Finset.mem_filter.mp he).2.1⟩
    calc ∑ e ∈ E_k k, (volume (A e.1 ∩ A e.2)).toReal
        ≤ ∑ e ∈ E_k k, C_PV * duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2 *
            Real.exp (overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2)) :=
          Finset.sum_le_sum fun e he ↦ hterm_off e (Finset.filter_subset _ _ he)
      _ ≤ ∑ e ∈ E_k k, (C_PV * Real.exp ((k : ℝ) + 1)) *
            (duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2) :=
          Finset.sum_le_sum fun e he ↦ by
            have h1 := Real.exp_le_exp.mpr (Finset.mem_filter.mp he).2.2.le
            have hnn : 0 ≤ C_PV * duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2 :=
              mul_nonneg (mul_nonneg hC_PV_pos.le (duffinWeight_nonneg (hψ₁_nn e.1)))
                (duffinWeight_nonneg (hψ₁_nn e.2))
            calc _ = (C_PV * duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2) *
                    Real.exp (overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2)) := rfl
              _ ≤ (C_PV * duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2) *
                    Real.exp ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 hnn
              _ = _ := by ring
      _ = (C_PV * Real.exp ((k : ℝ) + 1)) *
            ∑ e ∈ E_k k, duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_PV * Real.exp ((k : ℝ) + 1)) *
            ∑ e ∈ (S ×ˢ S).filter
              (fun e ↦ (k : ℝ) ≤ overlapPrimeSum e.1 e.2 (overlapCutoff ψ₁ e.1 e.2)),
              duffinWeight ψ₁ e.1 * duffinWeight ψ₁ e.2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hE_k_sub
            fun e _ _ ↦ mul_nonneg (duffinWeight_nonneg (hψ₁_nn e.1))
              (duffinWeight_nonneg (hψ₁_nn e.2))) (by positivity)
      _ ≤ (C_PV * Real.exp ((k : ℝ) + 1)) *
            (C_KM * Real.exp (-2 * (k : ℝ)) * (∑ q ∈ S, duffinWeight ψ₁ q) ^ 2) :=
          mul_le_mul_of_nonneg_left hkm (by positivity)
      _ ≤ (C_PV * Real.exp ((k : ℝ) + 1)) * (C_KM * Real.exp (-2 * (k : ℝ)) * 4) := by
          have hS_nn : 0 ≤ ∑ q ∈ S, duffinWeight ψ₁ q :=
            Finset.sum_nonneg fun q _ ↦ duffinWeight_nonneg (hψ₁_nn q)
          have hsq4 : (∑ q ∈ S, duffinWeight ψ₁ q) ^ 2 ≤ 4 := by
            nlinarith [pow_le_pow_left₀ hS_nn hS_le 2]
          gcongr
      _ = 4 * C_PV * C_KM * Real.exp 1 * Real.exp (-(k : ℝ)) := by
          have hexp : Real.exp ((k : ℝ) + 1) * Real.exp (-2 * (k : ℝ)) =
              Real.exp 1 * Real.exp (-(k : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc C_PV * Real.exp ((k : ℝ) + 1) * (C_KM * Real.exp (-2 * (k : ℝ)) * 4)
              = 4 * C_PV * C_KM * (Real.exp ((k : ℝ) + 1) * Real.exp (-2 * (k : ℝ))) := by ring
            _ = 4 * C_PV * C_KM * (Real.exp 1 * Real.exp (-(k : ℝ))) := by rw [hexp]
            _ = 4 * C_PV * C_KM * Real.exp 1 * Real.exp (-(k : ℝ)) := by ring
  have hexp_sum_le : ∑ k ∈ Finset.Icc 1 K, Real.exp (-(k : ℝ)) ≤ 1 := by
    let r := Real.exp (-1)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hshift : ∑ k ∈ Finset.Icc 1 K, Real.exp (-(k : ℝ)) =
        r * ∑ j ∈ Finset.range K, r ^ j := by
      rw [Finset.mul_sum]
      have hIcc_eq : Finset.Icc 1 K = (Finset.range K).image (fun j ↦ j + 1) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hk1, hkK⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hIcc_eq, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [r]
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have hgeom : ∑ j ∈ Finset.range K, r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt1.ne]
      have h1 : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        have hne : r - 1 ≠ 0 := by linarith
        have hne' : 1 - r ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le K]) (by linarith)
    have hr_div : r * (1 / (1 - r)) ≤ 1 := by
      have h1_sub_pos : 0 < 1 - r := by linarith
      rw [mul_one_div, div_le_one h1_sub_pos]
      have hinv : r = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have hr_le : r ≤ 1 / 2 := by
        rw [hinv, one_div]; exact inv_anti₀ (by norm_num) h2le
      linarith
    calc ∑ k ∈ Finset.Icc 1 K, Real.exp (-(k : ℝ))
        = r * ∑ j ∈ Finset.range K, r ^ j := hshift
      _ ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hr_pos.le
      _ ≤ 1 := hr_div
  have hbiUnion_k_le : ∀ s : Finset ℕ,
      ∑ e ∈ s.biUnion E_k, (volume (A e.1 ∩ A e.2)).toReal ≤
        ∑ k ∈ s, ∑ e ∈ E_k k, (volume (A e.1 ∩ A e.2)).toReal := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h_ui := Finset.sum_union_inter (s₁ := E_k a) (s₂ := s.biUnion E_k)
        (f := fun e ↦ (volume (A e.1 ∩ A e.2)).toReal)
      have h_inn : 0 ≤ ∑ e ∈ E_k a ∩ s.biUnion E_k, (volume (A e.1 ∩ A e.2)).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      linarith
  have hsplit_ss : ∑ p ∈ S, ∑ q ∈ S, (volume (A p ∩ A q)).toReal =
      (∑ q ∈ S, (volume (A q)).toReal) +
        ∑ e ∈ E_off, (volume (A e.1 ∩ A e.2)).toReal := by
    rw [← Finset.sum_product']
    have hdisj : Disjoint (S.image fun q ↦ (q, q)) E_off := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp he1
      exact (Finset.mem_filter.mp he2).2 rfl
    have hunion : S ×ˢ S = (S.image fun q ↦ (q, q)) ∪ E_off := by
      ext ⟨p, q⟩
      simp only [Finset.mem_product, Finset.mem_union, Finset.mem_image, E_off,
        Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hq⟩
        by_cases hpq : p = q
        · exact Or.inl ⟨p, hp, rfl, hpq⟩
        · exact Or.inr ⟨⟨hp, hq⟩, hpq⟩
      · rintro (⟨r, hr, rfl, rfl⟩ | ⟨hpq, _⟩)
        · exact ⟨hr, hr⟩
        · exact hpq
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
    refine Finset.sum_congr rfl fun q _ ↦ by rw [Set.inter_self]
  have hE_off_ub : ∑ e ∈ E_off, (volume (A e.1 ∩ A e.2)).toReal ≤
      4 * C_PV * Real.exp 1 + 4 * C_PV * C_KM * Real.exp 1 := by
    have h_ui_off := Finset.sum_union_inter (s₁ := E_lo) (s₂ := (Finset.Icc 1 K).biUnion E_k)
      (f := fun e ↦ (volume (A e.1 ∩ A e.2)).toReal)
    have h_inn_off : 0 ≤ ∑ e ∈ E_lo ∩ (Finset.Icc 1 K).biUnion E_k,
        (volume (A e.1 ∩ A e.2)).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    calc ∑ e ∈ E_off, (volume (A e.1 ∩ A e.2)).toReal
        ≤ ∑ e ∈ E_lo ∪ (Finset.Icc 1 K).biUnion E_k,
            (volume (A e.1 ∩ A e.2)).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hE_off_cov fun _ _ _ ↦ ENNReal.toReal_nonneg
      _ ≤ (∑ e ∈ E_lo, (volume (A e.1 ∩ A e.2)).toReal) +
            ∑ e ∈ (Finset.Icc 1 K).biUnion E_k, (volume (A e.1 ∩ A e.2)).toReal := by
          linarith
      _ ≤ 4 * C_PV * Real.exp 1 +
            ∑ k ∈ Finset.Icc 1 K, ∑ e ∈ E_k k, (volume (A e.1 ∩ A e.2)).toReal :=
          add_le_add hE_lo_bd (hbiUnion_k_le _)
      _ ≤ 4 * C_PV * Real.exp 1 +
            ∑ k ∈ Finset.Icc 1 K, 4 * C_PV * C_KM * Real.exp 1 * Real.exp (-(k : ℝ)) :=
          add_le_add le_rfl (Finset.sum_le_sum hE_k_bd)
      _ = 4 * C_PV * Real.exp 1 +
            (4 * C_PV * C_KM * Real.exp 1) * ∑ k ∈ Finset.Icc 1 K, Real.exp (-(k : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * C_PV * Real.exp 1 + (4 * C_PV * C_KM * Real.exp 1) * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_sum_le (by positivity))
      _ = 4 * C_PV * Real.exp 1 + 4 * C_PV * C_KM * Real.exp 1 := by ring
  linarith

private lemma block_union_lower_bound {ψ₁ : ℕ → ℝ} (hψ₁_nn : ∀ q, 0 ≤ ψ₁ q)
    (hψ₁_le_q4 : ∀ q, 2 ≤ q → ψ₁ q ≤ (q : ℝ) / 4) (hμ₁_le : ∀ q, duffinWeight ψ₁ q ≤ 1 / 4)
    {C_PV C_KM : ℝ} (hC_PV_pos : 0 < C_PV) (hC_KM_pos : 0 < C_KM)
    (hPV : ∀ (ψ : ℕ → ℝ) {v w : ℕ}, 1 ≤ v → 1 ≤ w → v ≠ w → 0 ≤ ψ v → 0 ≤ ψ w →
      volume (TauCeti.coprimeResonantSet ψ v ∩ TauCeti.coprimeResonantSet ψ w ∩ Set.Ico 0 1) ≤
        ENNReal.ofReal (C_PV * duffinWeight ψ v * duffinWeight ψ w *
          overlapFactor v w (overlapCutoff ψ v w)))
    (hKM : ∀ (T : ℝ), 1 ≤ T → ∀ (ψ : ℕ → ℝ) (S : Finset ℕ)
      [DecidablePred (fun e : ℕ × ℕ ↦ T ≤ overlapPrimeSum e.1 e.2 (overlapCutoff ψ e.1 e.2))],
      (∀ q ∈ S, 1 ≤ q) → (∀ q ∈ S, 0 ≤ ψ q) → 1 ≤ ∑ q ∈ S, duffinWeight ψ q →
      ∑ e ∈ (S ×ˢ S).filter (fun e ↦ T ≤ overlapPrimeSum e.1 e.2 (overlapCutoff ψ e.1 e.2)),
        duffinWeight ψ e.1 * duffinWeight ψ e.2 ≤
        C_KM * Real.exp (-2 * T) * (∑ q ∈ S, duffinWeight ψ q) ^ 2)
    {N : ℕ} (hN2 : 2 ≤ N) {S : Finset ℕ} (hS_sub : ∀ q ∈ S, N ≤ q)
    (hS_ge : 1 ≤ ∑ q ∈ S, duffinWeight ψ₁ q) (hS_le : ∑ q ∈ S, duffinWeight ψ₁ q ≤ 2) :
    ENNReal.ofReal ((1 / 25 : ℝ) ^ 2 / (4 + 4 * C_PV * Real.exp 1 + 4 * C_PV * C_KM * Real.exp 1)) ≤
      volume (⋃ q ∈ {q : ℕ | N ≤ q}, TauCeti.coprimeResonantSet ψ₁ q ∩ Set.Ico 0 1) := by
  let C₂ : ℝ := 4 + 4 * C_PV * Real.exp 1 + 4 * C_PV * C_KM * Real.exp 1
  let c₀ : ℝ := (1 / 25 : ℝ) ^ 2 / C₂
  let μ_Ico : Measure ℝ := volume.restrict (Set.Ico 0 1)
  have : IsProbabilityMeasure μ_Ico :=
    isProbabilityMeasure_iff.mpr (by rw [Measure.restrict_apply_univ, Real.volume_Ico]; norm_num)
  let A : ℕ → Set ℝ := fun q ↦ TauCeti.coprimeResonantSet ψ₁ q ∩ Set.Ico 0 1
  have hA_meas : ∀ q, MeasurableSet (A q) := fun q ↦
    (measurableSet_coprimeResonantSet ψ₁ q).inter measurableSet_Ico
  have hS_ge2 : ∀ q ∈ S, 2 ≤ q := fun q hq ↦ hN2.trans (hS_sub q hq)
  have hS_ge1 : ∀ q ∈ S, 1 ≤ q := fun q hq ↦ by have := hS_ge2 q hq; omega
  let Z : ℝ → ℝ := fun x ↦ ∑ q ∈ S, (A q).indicator (fun _ ↦ (1 : ℝ)) x
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum S fun q _ ↦ measurable_const.indicator (hA_meas q)
  have hZ_nn : ∀ x, 0 ≤ Z x := fun x ↦
    Finset.sum_nonneg fun q _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hZ_bd : ∀ x, ‖Z x‖ ≤ (S.card : ℝ) := fun x ↦ by
    rw [Real.norm_of_nonneg (hZ_nn x)]
    calc ∑ q ∈ S, (A q).indicator (fun _ ↦ (1 : ℝ)) x
        ≤ ∑ _q ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun q _ ↦ by by_cases hx : x ∈ A q <;> simp [hx]
      _ = (S.card : ℝ) := by simp
  have hZ_int : Integrable Z μ_Ico :=
    Integrable.of_bound hZ_meas.aestronglyMeasurable (S.card : ℝ) (Eventually.of_forall hZ_bd)
  have hZ2_int : Integrable (fun x ↦ Z x ^ 2) μ_Ico := by
    refine Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable
      ((S.card : ℝ) ^ 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ Z x := hZ_nn x
    have h2 : Z x ≤ (S.card : ℝ) := by simpa [Real.norm_of_nonneg h1] using hZ_bd x
    nlinarith
  have hEZ_lb : (1 / 25 : ℝ) ≤ ∫ x, Z x ∂μ_Ico :=
    block_first_moment_lb hψ₁_nn hψ₁_le_q4 hμ₁_le hS_ge2 hS_ge
  have hEZ2_ub : ∫ x, Z x ^ 2 ∂μ_Ico ≤ C₂ := by
    rw [block_second_moment_eq S]
    exact block_second_moment_ub hψ₁_nn hC_PV_pos hC_KM_pos hPV hKM hS_ge1 hS_ge hS_le
  have hpz := ProbabilityTheory.paley_zygmund_gt_of_integral_pos (μ := μ_Ico) hZ_meas
    (Eventually.of_forall hZ_nn) hZ_int hZ2_int le_rfl zero_le_one (by linarith)
  simp only [sub_zero, one_pow, one_mul, zero_mul] at hpz
  have hc₀_le : c₀ ≤ μ_Ico.real {x | 0 < Z x} := by
    have hsq_lb : (1 / 25 : ℝ) ^ 2 ≤ (∫ x, Z x ∂μ_Ico) ^ 2 := by nlinarith
    have h0sq : 0 < ∫ x, Z x ^ 2 ∂μ_Ico := by
      by_contra hle
      have h0' : ∫ x, Z x ^ 2 ∂μ_Ico = 0 :=
        le_antisymm (not_lt.mp hle) (integral_nonneg fun x ↦ sq_nonneg (Z x))
      have := ProbabilityTheory.sq_one_sub_mul_integral_le_measureReal_gt_mul_integral_sq
        hZ_meas (Eventually.of_forall hZ_nn) hZ_int hZ2_int le_rfl zero_le_one
      simp only [sub_zero, one_pow, one_mul, h0', mul_zero] at this
      linarith [sq_pos_of_pos (by linarith : 0 < ∫ x, Z x ∂μ_Ico)]
    calc c₀ = (1 / 25 : ℝ) ^ 2 / C₂ := rfl
      _ ≤ (∫ x, Z x ∂μ_Ico) ^ 2 / ∫ x, Z x ^ 2 ∂μ_Ico :=
          div_le_div₀ (sq_nonneg _) hsq_lb h0sq hEZ2_ub
      _ ≤ μ_Ico.real {x | 0 < Z x} := hpz
  have hZ_pos_sub : {x | 0 < Z x} ∩ Set.Ico 0 1 ⊆ ⋃ q ∈ {q : ℕ | N ≤ q}, A q := by
    rintro x ⟨hx_pos, _⟩
    have hex : ∃ q ∈ S, 0 < (A q).indicator (fun _ ↦ (1 : ℝ)) x := by
      by_contra hno
      push Not at hno
      have h0 : Z x ≤ 0 := Finset.sum_nonpos fun q hq ↦ hno q hq
      linarith [show 0 < Z x from hx_pos]
    obtain ⟨q, hqS, hq_pos⟩ := hex
    have hxA : x ∈ A q := by
      by_contra hnot
      simp [hnot] at hq_pos
    exact Set.mem_iUnion₂.mpr ⟨q, hS_sub q hqS, hxA⟩
  have hvol_pos_eq : μ_Ico.real {x | 0 < Z x} =
      (volume ({x | 0 < Z x} ∩ Set.Ico 0 1)).toReal := by
    rw [Measure.real_def, Measure.restrict_apply (measurableSet_lt measurable_const hZ_meas)]
  rw [hvol_pos_eq] at hc₀_le
  calc ENNReal.ofReal c₀
      ≤ ENNReal.ofReal (volume ({x | 0 < Z x} ∩ Set.Ico 0 1)).toReal :=
        ENNReal.ofReal_le_ofReal hc₀_le
    _ = volume ({x | 0 < Z x} ∩ Set.Ico 0 1) :=
        ENNReal.ofReal_toReal (by
          have hle : volume ({x | 0 < Z x} ∩ Set.Ico 0 1) ≤ volume (Set.Ico (0 : ℝ) 1) :=
            measure_mono Set.inter_subset_right
          rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at hle
          exact ne_top_of_le_ne_top ENNReal.one_ne_top hle)
    _ ≤ volume (⋃ q ∈ {q : ℕ | N ≤ q}, A q) := measure_mono hZ_pos_sub

/-! ### Section 2: Main Divergence Endgame and Dichotomy -/

/-- **Koukoulopoulos–Maynard Divergence Theorem (Duffin–Schaeffer Conjecture)**, proved
unconditionally under standard Lean axioms: if $\psi : \mathbb{N} \to \mathbb{R}$ is nonnegative
for $q \ge 1$ and $\sum_{q=1}^\infty \varphi(q)\,\psi(q)/q = \infty$, then
$\mathrm{vol}(\mathcal{W}^{\mathrm{cop}}(\psi) \cap [0, 1)) = 1$. -/
theorem volume_coprimeApproximableSet_inter_Ico_eq_one_of_not_summable {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ))) :
    volume (TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1) = 1 := by
  classical
  let ψ₁ : ℕ → ℝ := fun q ↦
    if q ≤ 1 then 0 else min (ψ q) ((q : ℝ) / (4 * (q.totient : ℝ)))
  have hψ₁_nn : ∀ q, 0 ≤ ψ₁ q := fun q ↦ by
    dsimp only [ψ₁]
    split_ifs with h
    · exact le_rfl
    · exact le_min (hψ q (by omega)) (by positivity)
  have hψ₁_le_ψ : ∀ q, 1 ≤ q → ψ₁ q ≤ ψ q := fun q hq ↦ by
    dsimp only [ψ₁]
    split_ifs with h
    · exact hψ q hq
    · exact min_le_left _ _
  have hψ₁_le_q4 : ∀ q, 2 ≤ q → ψ₁ q ≤ (q : ℝ) / 4 := fun q hq ↦ by
    dsimp only [ψ₁]
    simp only [show ¬ q ≤ 1 by omega, ↓reduceIte]
    refine (min_le_right _ _).trans ?_
    have htot1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by positivity) (by linarith)
  have hμ₁_le : ∀ q, duffinWeight ψ₁ q ≤ 1 / 4 := fun q ↦ by
    rw [duffinWeight_eq]
    by_cases hq1 : q ≤ 1
    · have h0 : ψ₁ q = 0 := by dsimp only [ψ₁]; simp only [hq1, ↓reduceIte]
      rw [h0, mul_zero, zero_div]; norm_num
    · have hq2 : 2 ≤ q := by omega
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hψ_bd : ψ₁ q ≤ (q : ℝ) / (4 * (q.totient : ℝ)) := by
        dsimp only [ψ₁]; simp only [hq1, ↓reduceIte]; exact min_le_right _ _
      calc (q.totient : ℝ) * ψ₁ q / (q : ℝ)
          ≤ (q.totient : ℝ) * ((q : ℝ) / (4 * (q.totient : ℝ))) / (q : ℝ) := by gcongr
        _ = 1 / 4 := by field_simp [hqR.ne', htot_pos.ne']
  have hψ₁_div_tendsto : Tendsto (fun q : ℕ ↦ ψ₁ q / (q : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using tendsto_inv_totient.const_mul (1 / 4 : ℝ))
      (Eventually.of_forall fun q ↦ div_nonneg (hψ₁_nn q) (Nat.cast_nonneg q)) ?_
    rw [eventually_atTop]
    refine ⟨2, fun q hq ↦ ?_⟩
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hψ_bd : ψ₁ q ≤ (q : ℝ) / (4 * (q.totient : ℝ)) := by
      dsimp only [ψ₁]
      simp only [show ¬ q ≤ 1 by omega, ↓reduceIte]
      exact min_le_right _ _
    calc ψ₁ q / (q : ℝ)
        ≤ ((q : ℝ) / (4 * (q.totient : ℝ))) / (q : ℝ) :=
          div_le_div_of_nonneg_right hψ_bd hqR.le
      _ = (1 / 4 : ℝ) * ((1 : ℝ) / (q.totient : ℝ)) := by
          rw [div_div, mul_comm (4 * (q.totient : ℝ)) (q : ℝ), ← div_div, div_self hqR.ne']
          ring
  have hdiv₁ : ¬ Summable (duffinWeight ψ₁) := by
    intro hsum
    have hlim : Tendsto (duffinWeight ψ₁) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim (1 / 4) (by norm_num)
    let M := max 2 N
    have hagree : ∀ k : ℕ, duffinWeight ψ (k + M) = duffinWeight ψ₁ (k + M) := fun k ↦ by
      have hkM : M ≤ k + M := Nat.le_add_left M k
      have hkN : N ≤ k + M := (le_max_right 2 N).trans hkM
      have hk2 : 2 ≤ k + M := (le_max_left 2 N).trans hkM
      have hlt : duffinWeight ψ₁ (k + M) < 1 / 4 := by
        have := hN (k + M) hkN
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (duffinWeight_nonneg (hψ₁_nn (k + M)))] at this
      have hqR : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M)
      have htot_pos : (0 : ℝ) < ((k + M).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hmin_eq : min (ψ (k + M)) (((k + M : ℕ) : ℝ) / (4 * ((k + M).totient : ℝ))) =
          ψ (k + M) := by
        by_contra hne
        have hgt : ((k + M : ℕ) : ℝ) / (4 * ((k + M).totient : ℝ)) ≤ ψ (k + M) :=
          le_of_not_ge (fun h ↦ hne (min_eq_left h))
        have hψ1_val : ψ₁ (k + M) = ((k + M : ℕ) : ℝ) / (4 * ((k + M).totient : ℝ)) := by
          dsimp only [ψ₁]
          simp only [show ¬ k + M ≤ 1 by omega, ↓reduceIte]
          exact min_eq_right hgt
        have hdw_eq : duffinWeight ψ₁ (k + M) = 1 / 4 := by
          rw [duffinWeight_eq, hψ1_val]; field_simp [hqR.ne', htot_pos.ne']
        linarith only [hlt, hdw_eq]
      rw [duffinWeight_eq, duffinWeight_eq]
      dsimp only [ψ₁]
      simp only [show ¬ k + M ≤ 1 by omega, ↓reduceIte, hmin_eq]
    have hsum_shift : Summable (fun k : ℕ ↦ duffinWeight ψ (k + M)) :=
      ((summable_nat_add_iff M).mpr hsum).congr fun k ↦ (hagree k).symm
    have hsum_orig : Summable (fun q : ℕ ↦ (q.totient : ℝ) * ψ q / (q : ℝ)) := by
      have : Summable (duffinWeight ψ) := (summable_nat_add_iff M).mp hsum_shift
      exact this.congr fun q ↦ duffinWeight_eq ψ q
    exact hdiv hsum_orig
  obtain ⟨C_PV, hC_PV_pos, hPV⟩ := exists_pollingtonVaughan_overlap_le
  obtain ⟨C_KM, hC_KM_pos, hKM⟩ := exists_gcdGraph_overlapLevel_edgeMass_le
  let C₂ : ℝ := 4 + 4 * C_PV * Real.exp 1 + 4 * C_PV * C_KM * Real.exp 1
  let c₀ : ℝ := (1 / 25 : ℝ) ^ 2 / C₂
  have hc₀_pos : 0 < c₀ := by positivity
  let A : ℕ → Set ℝ := fun q ↦ TauCeti.coprimeResonantSet ψ₁ q ∩ Set.Ico 0 1
  have hA_meas : ∀ q, MeasurableSet (A q) := fun q ↦
    (measurableSet_coprimeResonantSet ψ₁ q).inter measurableSet_Ico
  have hA_sub : ∀ q, A q ⊆ Set.Ico 0 1 := fun q ↦ Set.inter_subset_right
  have htail_lb : ∀ N : ℕ, 2 ≤ N →
      ENNReal.ofReal c₀ ≤ volume (⋃ q ∈ {q : ℕ | N ≤ q}, A q) := by
    intro N hN2
    have hblock_ex : ∃ M : ℕ, 1 ≤ ∑ q ∈ Finset.Ico N M, duffinWeight ψ₁ q := by
      by_contra hno
      push Not at hno
      have hrange : ∀ n : ℕ, ∑ k ∈ Finset.range n, duffinWeight ψ₁ (k + N) ≤ 1 := fun n ↦ by
        have hsum_eq : ∑ k ∈ Finset.range n, duffinWeight ψ₁ (k + N) =
            ∑ q ∈ Finset.Ico N (N + n), duffinWeight ψ₁ q := by
          rw [← Nat.Ico_zero_eq_range]
          have hcomm : ∑ k ∈ Finset.Ico 0 n, duffinWeight ψ₁ (k + N) =
              ∑ k ∈ Finset.Ico 0 n, duffinWeight ψ₁ (N + k) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [add_comm k N]
          rw [hcomm, Finset.sum_Ico_add (duffinWeight ψ₁) 0 n N, zero_add, add_comm n N]
        rw [hsum_eq]
        exact (hno (N + n)).le
      have hsum_shift : Summable (fun k ↦ duffinWeight ψ₁ (k + N)) :=
        summable_of_sum_range_le (fun k ↦ duffinWeight_nonneg (hψ₁_nn (k + N))) hrange
      exact hdiv₁ ((summable_nat_add_iff N).mp hsum_shift)
    let M₀ := Nat.find hblock_ex
    have hM₀_ge : 1 ≤ ∑ q ∈ Finset.Ico N M₀, duffinWeight ψ₁ q := Nat.find_spec hblock_ex
    have hN_lt_M₀ : N < M₀ := by
      by_contra hle
      have : Finset.Ico N M₀ = ∅ := Finset.Ico_eq_empty_of_le (not_lt.mp hle)
      rw [this, Finset.sum_empty] at hM₀_ge
      linarith only [hM₀_ge]
    have hM₀_lt2 : ∑ q ∈ Finset.Ico N M₀, duffinWeight ψ₁ q ≤ 2 := by
      have hprev : ∑ q ∈ Finset.Ico N (M₀ - 1), duffinWeight ψ₁ q < 1 :=
        not_le.mp (Nat.find_min hblock_ex (by omega))
      have hico : Finset.Ico N M₀ = insert (M₀ - 1) (Finset.Ico N (M₀ - 1)) := by
        have hsucc : (M₀ - 1) + 1 = M₀ := by omega
        conv_lhs => rw [← hsucc]
        rw [Nat.Ico_succ_right_eq_insert_Ico (by omega)]
      rw [hico, Finset.sum_insert Finset.right_notMem_Ico]
      linarith only [hprev, hμ₁_le (M₀ - 1)]
    exact block_union_lower_bound hψ₁_nn hψ₁_le_q4 hμ₁_le hC_PV_pos hC_KM_pos hPV hKM hN2
      (fun q hq ↦ (Finset.mem_Ico.mp hq).1) hM₀_ge hM₀_lt2
  have hlim_pos : ENNReal.ofReal c₀ ≤ volume (TauCeti.coprimeApproximableSet ψ₁ ∩ Set.Ico 0 1) := by
    have hlim_eq : TauCeti.coprimeApproximableSet ψ₁ ∩ Set.Ico 0 1 =
        ⋂ N : ℕ, ⋃ q ∈ {q : ℕ | N ≤ q}, A q := by
      ext x
      simp only [TauCeti.coprimeApproximableSet_def, mem_inter_iff, mem_limsup_iff_frequently_mem,
        frequently_atTop, mem_iInter, mem_iUnion, mem_ofPred_eq, A, exists_prop]
      constructor
      · rintro ⟨hfreq, hx⟩ N
        obtain ⟨q, hqN, hxq⟩ := hfreq N
        exact ⟨q, hqN, hxq, hx⟩
      · intro h
        refine ⟨fun N ↦ ?_, (h 0).choose_spec.2.2⟩
        obtain ⟨q, hqN, hxq, _⟩ := h N
        exact ⟨q, hqN, hxq⟩
    have hanti : Antitone (fun N : ℕ ↦ ⋃ q ∈ {q : ℕ | N ≤ q}, A q) := by
      intro m n hmn x hx
      obtain ⟨q, hqn, hxq⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨q, hmn.trans hqn, hxq⟩
    have hmeasN : ∀ N : ℕ, NullMeasurableSet (⋃ q ∈ {q : ℕ | N ≤ q}, A q) volume := fun N ↦
      (MeasurableSet.biUnion (Set.to_countable _) fun q _ ↦ hA_meas q).nullMeasurableSet
    have hfin0 : volume (⋃ q ∈ {q : ℕ | 0 ≤ q}, A q) ≠ ⊤ := by
      have hsub0 : (⋃ q ∈ {q : ℕ | 0 ≤ q}, A q) ⊆ Set.Ico 0 1 :=
        Set.iUnion₂_subset fun q _ ↦ hA_sub q
      have := measure_mono hsub0 (μ := volume)
      rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at this
      exact ne_top_of_le_ne_top ENNReal.one_ne_top this
    have htend := MeasureTheory.tendsto_measure_iInter_atTop hmeasN hanti ⟨0, hfin0⟩
    rw [hlim_eq]
    refine ge_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
    have h2N := htail_lb (max 2 N) (le_max_left 2 N)
    refine h2N.trans (measure_mono ?_)
    intro x hx
    obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨q, (le_max_right 2 N).trans hq, hxq⟩
  have hae_unit :
      (TauCeti.coprimeApproximableSet ψ₁ ∩ Set.Ico 0 1 : Set ℝ) =ᵐ[volume]
        DiophantineApproximation.coprimeUnitApproxSet (fun q ↦ ψ₁ q / (q : ℝ)) := by
    have hmul_eq : TauCeti.coprimeApproximableSet (fun q : ℕ ↦ (q : ℝ) * (ψ₁ q / (q : ℝ))) =
        TauCeti.coprimeApproximableSet ψ₁ := by
      refine Set.Subset.antisymm
        (TauCeti.coprimeApproximableSet_mono fun q hq ↦ ?_)
        (TauCeti.coprimeApproximableSet_mono fun q hq ↦ ?_)
      · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_div_cancel₀ _ hqR]
      · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_div_cancel₀ _ hqR]
    rw [DiophantineApproximation.coprimeUnitApproxSet_eq_coprimeApproximableSet_mul_inter_Icc,
      hmul_eq]
    exact MeasureTheory.ae_eq_set_inter .rfl Ico_ae_eq_Icc
  have hunit_01 :=
    DiophantineApproximation.volume_coprimeUnitApproxSet_eq_zero_or_one_of_tendsto_zero
      hψ₁_div_tendsto
  have hunit_eq1 :
      volume (DiophantineApproximation.coprimeUnitApproxSet (fun q ↦ ψ₁ q / (q : ℝ))) = 1 := by
    rcases hunit_01 with h0 | h1
    · rw [measure_congr hae_unit, h0] at hlim_pos
      exfalso
      have hpos : 0 < ENNReal.ofReal c₀ := ENNReal.ofReal_pos.mpr hc₀_pos
      exact absurd hlim_pos (not_le_of_gt hpos)
    · exact h1
  have h₁_eq1 : volume (TauCeti.coprimeApproximableSet ψ₁ ∩ Set.Ico 0 1) = 1 := by
    rwa [measure_congr hae_unit]
  have hsub : TauCeti.coprimeApproximableSet ψ₁ ∩ Set.Ico 0 1 ⊆
      TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1 :=
    Set.inter_subset_inter_left _ (TauCeti.coprimeApproximableSet_mono hψ₁_le_ψ)
  have hge1 : 1 ≤ volume (TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1) :=
    h₁_eq1 ▸ measure_mono hsub
  have hle1 : volume (TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1) ≤ 1 := by
    have hle := measure_mono (Set.inter_subset_right :
      TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1 ⊆ Set.Ico (0 : ℝ) 1) (μ := volume)
    rwa [Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at hle
  exact le_antisymm hle1 hge1

/-- **Duffin–Schaeffer Dichotomy**: for any $\psi : \mathbb{N} \to \mathbb{R}$ with
$\psi(q) \ge 0$ for all $q \ge 1$, $\mathrm{vol}(\mathcal{W}^{\mathrm{cop}}(\psi) \cap [0, 1))$
is $0$ when $\sum_q \varphi(q)\,\psi(q)/q < \infty$ and $1$ when
$\sum_q \varphi(q)\,\psi(q)/q = \infty$. -/
theorem duffin_schaeffer_dichotomy {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q) :
    (Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ)) →
      volume (TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1) = 0) ∧
    (¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ)) →
      volume (TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1) = 1) := by
  refine ⟨fun hsum ↦ ?_, fun hdiv ↦
    volume_coprimeApproximableSet_inter_Ico_eq_one_of_not_summable hψ hdiv⟩
  have hvol0 := TauCeti.volume_coprimeApproximableSet_eq_zero_of_summable hψ hsum
  exact measure_mono_null Set.inter_subset_left hvol0

/-! ### Section 3: Non-Degenerate Witness -/

section Witnesses

example : volume (TauCeti.coprimeApproximableSet (fun q ↦ (q : ℝ)⁻¹) ∩ Set.Ico 0 1) = 1 := by
  refine volume_coprimeApproximableSet_inter_Ico_eq_one_of_not_summable
    (fun q _ ↦ by positivity) ?_
  intro hsum
  have hcomp : Summable (fun p : Nat.Primes ↦
      ((p : ℕ).totient : ℝ) * ((p : ℕ) : ℝ)⁻¹ / ((p : ℕ) : ℝ)) :=
    hsum.comp_injective Subtype.val_injective
  have hbd : ∀ p : Nat.Primes, (1 / 2 : ℝ) * ((p : ℕ) : ℝ)⁻¹ ≤
      ((p : ℕ).totient : ℝ) * ((p : ℕ) : ℝ)⁻¹ / ((p : ℕ) : ℝ) := fun p ↦ by
    have hp : (p : ℕ).Prime := p.prop
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have htot : ((p : ℕ).totient : ℝ) = ((p : ℕ) : ℝ) - 1 := by
      rw [Nat.totient_prime hp, Nat.cast_sub (by have := hp.two_le; omega), Nat.cast_one]
    have h1 : (1 / 2 : ℝ) ≤ ((p : ℕ).totient : ℝ) / ((p : ℕ) : ℝ) := by
      rw [htot, le_div_iff₀ hp_pos]; linarith
    calc (1 / 2 : ℝ) * ((p : ℕ) : ℝ)⁻¹
        ≤ (((p : ℕ).totient : ℝ) / ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((p : ℕ).totient : ℝ) * ((p : ℕ) : ℝ)⁻¹ / ((p : ℕ) : ℝ) := by ring
  have hhalf : Summable (fun p : Nat.Primes ↦ (1 / 2 : ℝ) * ((p : ℕ) : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbd hcomp
  have hinv : Summable (fun p : Nat.Primes ↦ (1 : ℝ) / ((p : ℕ) : ℝ)) := by
    have h2 := hhalf.const_smul (2 : ℝ)
    simpa [smul_eq_mul, ← mul_assoc, one_div] using h2
  exact Nat.Primes.not_summable_one_div hinv

end Witnesses

end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
