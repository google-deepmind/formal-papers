module

public import PaperLib.Probability.Combinatorics.RandomPermutation.CycleCount

import PaperLib.Probability.Combinatorics.RandomPermutation.PoissonDomination
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Asymptotics of Short-Cycle Avoidance Probabilities in Random Permutations

This module establishes the quantitative convergence of the short-cycle avoidance probability
$a_k(n) = \mathbb{P}_n(\forall 1 \le j \le k,\, N_j(\sigma) = 0)$ of a uniform random permutation
of $n$ elements to $\exp(-H_k)$ as $n \to \infty$ with $k$ fixed, following the linear
recurrence and factorial decay method of Arratia and Tavaré (1992).

## Main declarations

- `Equiv.Perm.avoidCyclesProb_eq_inv_of_le_two_mul_add_one`: exact formula $a_k(m) = 1/m$ in the
  single-cycle regime $k < m \le 2k + 1$.
- `Equiv.Perm.tendsto_avoidCyclesProb`: limit $\lim_{n \to \infty} a_k(n) = \exp(-H_k)$.
- `Equiv.Perm.abs_exp_harmonic_mul_avoidCyclesProb_sub_one_le`: quantitative factorial rate
  $|e^{H_k} a_k(n) - 1| \le 6 / \lfloor (n - 1) / k \rfloor!$.

## References

* Vered Paslev, Wasim Huleihel, *Testing Dependency of Unlabeled Databases*, arXiv:2311.05874
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Topology

namespace Equiv.Perm

section AvoidCyclesConvergence

private lemma summable_measureReal_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    Summable fun x : α ↦ μ.real {x} := by
  have hmeas : μ _root_.Set.univ = ∑' x : α, μ {x} := by
    have huniv : (_root_.Set.univ : _root_.Set α) = ⋃ x : α, {x} := by ext x; simp
    conv_lhs => rw [huniv]
    exact measure_iUnion (fun _ _ hxy ↦ _root_.Set.disjoint_singleton.mpr hxy)
      fun x ↦ measurableSet_singleton x
  exact ENNReal.summable_toReal (hmeas ▸ measure_ne_top μ _root_.Set.univ)

private lemma tsum_measureReal_singleton_eq_one {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑' x : α, μ.real {x} = 1 := by
  have hmeas : μ _root_.Set.univ = ∑' x : α, μ {x} := by
    have huniv : (_root_.Set.univ : _root_.Set α) = ⋃ x : α, {x} := by ext x; simp
    conv_lhs => rw [huniv]
    exact measure_iUnion (fun _ _ hxy ↦ _root_.Set.disjoint_singleton.mpr hxy)
      fun x ↦ measurableSet_singleton x
  have hreal : (μ _root_.Set.univ).toReal = (∑' x : α, μ {x}).toReal :=
    congrArg ENNReal.toReal hmeas
  rw [measure_univ, ENNReal.toReal_one,
    ENNReal.tsum_toReal_eq (fun x ↦ measure_ne_top μ {x})] at hreal
  simpa [measureReal_def] using hreal.symm

private lemma map_cycleVec_real_singleton_eq (n k : ℕ) [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (c : Fin k → ℕ) :
    ((uniformMeasure (Fin n)).map (cycleVec k)).real {c} =
      (poissonCycleMeasure k).real {c} *
        if ∑ i : Fin k, (i.val + 1) * c i ≤ n then
          Real.exp (harmonic k : ℝ) *
            avoidCyclesProb (n - ∑ i : Fin k, (i.val + 1) * c i) k
        else 0 := by
  have hpre : cycleVec k ⁻¹' {c} = {σ : Perm (Fin n) | cycleVec k σ = c} := rfl
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton c),
    hpre, ← measureReal_def]
  split_ifs with hS
  · rw [uniformMeasure_real_cycleVec_eq_of_le (Fin n) (by rwa [Fintype.card_fin]),
      Fintype.card_fin, avoidCyclesProb, poissonCycleMeasure_real_singleton]
    have hexp : Real.exp (-(harmonic k : ℝ)) * Real.exp (harmonic k : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (∏ j : Fin k, 1 / ((j.val + 1 : ℝ) ^ c j * ((c j).factorial : ℝ))) *
      noShortCyclesProb k (n - ∑ j : Fin k, (j.val + 1) * c j) * hexp.symm
  · rw [uniformMeasure_real_cycleVec_eq_zero_of_lt (Fin n) (by rw [Fintype.card_fin]; omega),
      mul_zero]

/-- For $k < m \le 2 k + 1$, the short-cycle avoidance probability equals $1 / m$. -/
theorem avoidCyclesProb_eq_inv_of_le_two_mul_add_one {m k : ℕ} (hk : k < m)
    (hm : m ≤ 2 * k + 1) : avoidCyclesProb m k = (m : ℝ)⁻¹ := by
  have hm1 : 1 ≤ m := by omega
  have hrec := nat_mul_avoidCyclesProb (m := m) (k := k) hm1
  have hsum : ∑ r ∈ Finset.range (m - k), avoidCyclesProb r k = 1 := by
    rw [Finset.sum_eq_single 0]
    · exact avoidCyclesProb_zero k
    · intro r hr hr0
      have hr' := Finset.mem_range.mp hr
      exact avoidCyclesProb_eq_zero_of_pos_of_le (by omega) (by omega)
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
  rw [hsum] at hrec
  exact eq_inv_of_mul_eq_one_right hrec

private lemma avoidCyclesProb_diff_recurrence {m k : ℕ} (hk : k ≤ m) :
    ((m : ℝ) + 1) * (avoidCyclesProb (m + 1) k - avoidCyclesProb m k) =
      avoidCyclesProb (m - k) k - avoidCyclesProb m k := by
  have h1 := nat_mul_avoidCyclesProb (m := m + 1) (k := k) (by omega)
  rw [show m + 1 - k = (m - k) + 1 by omega, Finset.sum_range_succ] at h1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [avoidCyclesProb_zero_cutoff]
  · have h0 := nat_mul_avoidCyclesProb (m := m) (k := k) hm
    push_cast at h1
    linarith

private noncomputable def avoidDiff (k m : ℕ) : ℝ :=
  |avoidCyclesProb (m + 1) k - avoidCyclesProb m k|

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

private lemma abs_avoidCyclesProb_diff_le {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : ℕ, k + 1 ≤ m →
      avoidDiff k m ≤ 1 / ((((m - 1) / k).factorial : ℝ) * (k : ℝ) * ((k : ℝ) + 1)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases le_or_gt m (2 * k) with hm2 | hm2
    · have ha1 : avoidCyclesProb m k = (m : ℝ)⁻¹ :=
        avoidCyclesProb_eq_inv_of_le_two_mul_add_one (by omega) (by omega)
      have ha2 : avoidCyclesProb (m + 1) k = ((m + 1 : ℕ) : ℝ)⁻¹ :=
        avoidCyclesProb_eq_inv_of_le_two_mul_add_one (by omega) (by omega)
      have hdiv : (m - 1) / k = 1 :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega)))
          (Nat.div_pos (by omega) hk)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hdiff : avoidDiff k m = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
        rw [avoidDiff, ha1, ha2, Nat.cast_add, Nat.cast_one]
        have hneg : ((m : ℝ) + 1)⁻¹ - (m : ℝ)⁻¹ = -(1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
          field_simp
          ring
        rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
      rw [hdiff, hdiv, Nat.factorial_one, Nat.cast_one, one_mul]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
      nlinarith
    · rcases eq_or_lt_of_le (by omega : 2 * k + 1 ≤ m) with hm_eq | hm_gt
      · have hm_val : m = 2 * k + 1 := hm_eq.symm
        subst hm_val
        have ha1 : avoidCyclesProb (k + 1) k = ((k : ℝ) + 1)⁻¹ := by
          simpa [Nat.cast_add, Nat.cast_one] using
            avoidCyclesProb_eq_inv_of_le_two_mul_add_one (m := k + 1) (k := k) (by omega)
              (by omega)
        have ha2 : avoidCyclesProb (2 * k + 1) k = (2 * (k : ℝ) + 1)⁻¹ := by
          simpa [Nat.cast_add, Nat.cast_mul] using
            avoidCyclesProb_eq_inv_of_le_two_mul_add_one (m := 2 * k + 1) (k := k) (by omega)
              (by omega)
        have hrec := avoidCyclesProb_diff_recurrence (m := 2 * k + 1) (k := k) (by omega)
        rw [show 2 * k + 1 - k = k + 1 by omega, ha1, ha2] at hrec
        have hdiv : (2 * k + 1 - 1) / k = 2 := by
          rw [show 2 * k + 1 - 1 = 2 * k by omega, Nat.mul_div_left 2 hk]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hval : avoidCyclesProb (2 * k + 1 + 1) k - avoidCyclesProb (2 * k + 1) k =
            (k : ℝ) / (2 * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1)) := by
          have h1 : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) := by
            push_cast
            ring
          rw [h1] at hrec
          have h2 : (((k : ℝ) + 1)⁻¹ - (2 * (k : ℝ) + 1)⁻¹) =
              (k : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
            field_simp
            ring
          rw [h2] at hrec
          rw [ha2]
          field_simp at hrec ⊢
          linarith
        rw [avoidDiff, hval, abs_of_nonneg (by positivity), hdiv, Nat.factorial_two, Nat.cast_ofNat]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · have hm_ge : 2 * k + 2 ≤ m := hm_gt
        have hrec := avoidCyclesProb_diff_recurrence (m := m) (k := k) (by omega)
        have htele : avoidCyclesProb m k - avoidCyclesProb (m - k) k =
            ∑ j ∈ Finset.Ico (m - k) m,
              (avoidCyclesProb (j + 1) k - avoidCyclesProb j k) :=
          (sum_Ico_sub_eq (fun j ↦ avoidCyclesProb j k) (by omega)).symm
        have hmul_abs : ((m : ℝ) + 1) * avoidDiff k m ≤
            ∑ j ∈ Finset.Ico (m - k) m, avoidDiff k j := by
          rw [avoidDiff, ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), ← abs_mul,
            hrec, ← abs_neg, neg_sub, htele]
          exact Finset.abs_sum_le_sum_abs _ _
        set r := (m - 1) / k
        have hr_ge : 2 ≤ r := (Nat.le_div_iff_mul_le hk).mpr (by omega)
        have hstep : ∀ j ∈ Finset.Ico (m - k) m,
            avoidDiff k j ≤ 1 / (((r - 1).factorial : ℝ) * (k : ℝ) * ((k : ℝ) + 1)) := by
          intro j hj
          have hj' := Finset.mem_Ico.mp hj
          have hj_ih := ih j hj'.2 (by omega)
          have hr1_le : r - 1 ≤ (j - 1) / k := by
            rw [Nat.le_div_iff_mul_le hk, Nat.sub_one_mul]
            have hrm : r * k ≤ m - 1 := Nat.div_mul_le_self (m - 1) k
            omega
          have hfac_le : ((r - 1).factorial : ℝ) ≤ (((j - 1) / k).factorial : ℝ) :=
            Nat.cast_le.mpr (Nat.factorial_le hr1_le)
          refine hj_ih.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
          have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by positivity
          calc
            ((r - 1).factorial : ℝ) * (k : ℝ) * ((k : ℝ) + 1)
                = ((r - 1).factorial : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) := by ring
            _ ≤ (((j - 1) / k).factorial : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right hfac_le hk_nonneg
            _ = (((j - 1) / k).factorial : ℝ) * (k : ℝ) * ((k : ℝ) + 1) := by ring
        have hsum_le : ∑ j ∈ Finset.Ico (m - k) m, avoidDiff k j ≤
            (k : ℝ) * (1 / (((r - 1).factorial : ℝ) * (k : ℝ) * ((k : ℝ) + 1))) := by
          have hs := Finset.sum_le_sum hstep
          rw [Finset.sum_const, Nat.card_Ico, show m - (m - k) = k by omega, nsmul_eq_mul] at hs
          exact hs
        have hsum_simp :
            (k : ℝ) * (1 / (((r - 1).factorial : ℝ) * (k : ℝ) * ((k : ℝ) + 1))) =
              1 / (((r - 1).factorial : ℝ) * ((k : ℝ) + 1)) := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          field_simp
        have hm_ge_rk : (r : ℝ) * (k : ℝ) ≤ (m : ℝ) + 1 := by
          have hrm : r * k ≤ m - 1 := Nat.div_mul_le_self (m - 1) k
          exact_mod_cast (by omega : r * k ≤ m + 1)
        have hfac_r : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
        have hfinal : ((m : ℝ) + 1) * avoidDiff k m ≤
            1 / (((r - 1).factorial : ℝ) * ((k : ℝ) + 1)) :=
          (hmul_abs.trans hsum_le).trans_eq hsum_simp
        have hrk_pos : (0 : ℝ) < (r : ℝ) * (k : ℝ) := by positivity
        calc
          avoidDiff k m
              = (((m : ℝ) + 1) * avoidDiff k m) / ((m : ℝ) + 1) := by
                have : (m : ℝ) + 1 ≠ 0 := by positivity
                field_simp
          _ ≤ (1 / (((r - 1).factorial : ℝ) * ((k : ℝ) + 1))) / ((m : ℝ) + 1) :=
              div_le_div_of_nonneg_right hfinal (by positivity)
          _ ≤ (1 / (((r - 1).factorial : ℝ) * ((k : ℝ) + 1))) / ((r : ℝ) * (k : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hrk_pos hm_ge_rk
          _ = 1 / ((r.factorial : ℝ) * (k : ℝ) * ((k : ℝ) + 1)) := by
              rw [hfac_r]
              have hr0 : (r : ℝ) ≠ 0 := by positivity
              have hk0 : (k : ℝ) ≠ 0 := by positivity
              have hfac0 : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
              field_simp

private lemma two_pow_mul_factorial_le_factorial_add {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    2 ^ d * r.factorial ≤ (r + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← Nat.add_assoc, Nat.factorial_succ, mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

private lemma sum_range_half_pow_le_two (S : ℕ) :
    ∑ d ∈ Finset.range S, ((1 / 2 : ℝ) ^ d) ≤ 2 := by
  have heq : ∀ n : ℕ, ∑ d ∈ Finset.range n, ((1 / 2 : ℝ) ^ d) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq]
  have hnonneg : 0 ≤ 2 * (1 / 2 : ℝ) ^ S := by positivity
  linarith

private lemma abs_avoidCyclesProb_sub_le_of_le {k n N : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    (hN : n ≤ N) :
    |avoidCyclesProb N k - avoidCyclesProb n k| ≤
      2 / ((((n - 1) / k).factorial : ℝ) * ((k : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hN with rfl | hnN
  · simp only [sub_self, abs_zero]
    positivity
  · have htele : avoidCyclesProb N k - avoidCyclesProb n k =
        ∑ m ∈ Finset.Ico n N, (avoidCyclesProb (m + 1) k - avoidCyclesProb m k) :=
      (sum_Ico_sub_eq (fun m ↦ avoidCyclesProb m k) hN).symm
    have hsum1 : |avoidCyclesProb N k - avoidCyclesProb n k| ≤
        ∑ m ∈ Finset.Ico n N, avoidDiff k m := by
      rw [htele]
      exact Finset.abs_sum_le_sum_abs _ _
    set r := (n - 1) / k
    have hr_pos : 1 ≤ r := Nat.div_pos (by omega) hk
    set S := (N - 1) / k - r + 1
    let block : ℕ → Finset ℕ := fun d ↦ Finset.Ico ((r + d) * k + 1) ((r + d + 1) * k + 1)
    have hsub : Finset.Ico n N ⊆ (Finset.range S).biUnion block := by
      intro m hm
      have hm' := Finset.mem_Ico.mp hm
      have hrm : r ≤ (m - 1) / k := Nat.div_le_div_right (by omega)
      have hmN : (m - 1) / k ≤ (N - 1) / k := Nat.div_le_div_right (by omega)
      refine Finset.mem_biUnion.mpr ⟨(m - 1) / k - r, Finset.mem_range.mpr (by omega), ?_⟩
      have hdiv_add : r + ((m - 1) / k - r) = (m - 1) / k := by omega
      have hlo : ((m - 1) / k) * k ≤ m - 1 := Nat.div_mul_le_self (m - 1) k
      have hhi : m - 1 < ((m - 1) / k + 1) * k := by
        have h1 := Nat.div_add_mod (m - 1) k
        have h2 := Nat.mod_lt (m - 1) hk
        rw [Nat.add_mul, one_mul, mul_comm k ((m - 1) / k)] at *
        omega
      dsimp only [block]
      rw [hdiv_add]
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hdisj : (Finset.range S : _root_.Set ℕ).PairwiseDisjoint block := by
      intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro m hm₁ hm₂
      have hm₁' := Finset.mem_Ico.mp hm₁
      have hm₂' := Finset.mem_Ico.mp hm₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (r + d₁ + 1) * k ≤ (r + d₂) * k := Nat.mul_le_mul_right k (by omega)
        omega
      · have hle : (r + d₂ + 1) * k ≤ (r + d₁) * k := Nat.mul_le_mul_right k (by omega)
        omega
    have hsum2 : ∑ m ∈ Finset.Ico n N, avoidDiff k m ≤
        ∑ d ∈ Finset.range S, ∑ m ∈ block d, avoidDiff k m := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans_eq ?_
      exact Finset.sum_biUnion hdisj
    have hblock : ∀ d ∈ Finset.range S,
        ∑ m ∈ block d, avoidDiff k m ≤
          (1 / ((r.factorial : ℝ) * ((k : ℝ) + 1))) * (1 / 2 : ℝ) ^ d := by
      intro d _
      have hterm : ∀ m ∈ block d,
          avoidDiff k m ≤
            1 / ((r.factorial : ℝ) * (2 : ℝ) ^ d * (k : ℝ) * ((k : ℝ) + 1)) := by
        intro m hm
        have hm' := Finset.mem_Ico.mp hm
        have hm_ge : k + 1 ≤ m := by
          have : 1 * k ≤ (r + d) * k := Nat.mul_le_mul_right k (by omega)
          omega
        have hm_div : (m - 1) / k = r + d := by
          refine Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr ?_))
            ((Nat.le_div_iff_mul_le hk).mpr ?_)
          · rw [Nat.succ_eq_add_one]
            omega
          · omega
        have hdiff := abs_avoidCyclesProb_diff_le hk m hm_ge
        rw [hm_div] at hdiff
        have hfac_ge : (r.factorial : ℝ) * (2 : ℝ) ^ d ≤ ((r + d).factorial : ℝ) := by
          exact_mod_cast (mul_comm (2 ^ d) r.factorial ▸
            two_pow_mul_factorial_le_factorial_add hr_pos d)
        refine hdiff.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by positivity
        calc
          (r.factorial : ℝ) * (2 : ℝ) ^ d * (k : ℝ) * ((k : ℝ) + 1)
              = ((r.factorial : ℝ) * (2 : ℝ) ^ d) * ((k : ℝ) * ((k : ℝ) + 1)) := by ring
          _ ≤ ((r + d).factorial : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hfac_ge hk_nonneg
          _ = ((r + d).factorial : ℝ) * (k : ℝ) * ((k : ℝ) + 1) := by ring
      have hcard : #(block d) = k := by
        dsimp only [block]
        rw [Nat.card_Ico]
        have hadd : (r + d + 1) * k = (r + d) * k + k := by ring
        omega
      calc
        ∑ m ∈ block d, avoidDiff k m
            ≤ ∑ _m ∈ block d,
                1 / ((r.factorial : ℝ) * (2 : ℝ) ^ d * (k : ℝ) * ((k : ℝ) + 1)) :=
              Finset.sum_le_sum hterm
        _ = (k : ℝ) * (1 / ((r.factorial : ℝ) * (2 : ℝ) ^ d * (k : ℝ) * ((k : ℝ) + 1))) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = (1 / ((r.factorial : ℝ) * ((k : ℝ) + 1))) * (1 / 2 : ℝ) ^ d := by
              have hk0 : (k : ℝ) ≠ 0 := by positivity
              have hfac0 : (r.factorial : ℝ) ≠ 0 := by positivity
              rw [one_div_pow]
              field_simp
    have hsum3 : ∑ d ∈ Finset.range S, ∑ m ∈ block d, avoidDiff k m ≤
        2 / ((r.factorial : ℝ) * ((k : ℝ) + 1)) := by
      calc
        ∑ d ∈ Finset.range S, ∑ m ∈ block d, avoidDiff k m
            ≤ ∑ d ∈ Finset.range S,
                (1 / ((r.factorial : ℝ) * ((k : ℝ) + 1))) * (1 / 2 : ℝ) ^ d :=
              Finset.sum_le_sum hblock
        _ = (1 / ((r.factorial : ℝ) * ((k : ℝ) + 1))) * ∑ d ∈ Finset.range S, (1 / 2 : ℝ) ^ d := by
              rw [Finset.mul_sum]
        _ ≤ (1 / ((r.factorial : ℝ) * ((k : ℝ) + 1))) * 2 :=
              mul_le_mul_of_nonneg_left (sum_range_half_pow_le_two S) (by positivity)
        _ = 2 / ((r.factorial : ℝ) * ((k : ℝ) + 1)) := by ring
    exact (hsum1.trans hsum2).trans hsum3

private lemma self_le_factorial (n : ℕ) : n ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n _ =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.factorial_succ]
      exact le_trans (by omega : n + 1 ≤ (n + 1) * 1)
        (Nat.mul_le_mul_left (n + 1) (Nat.factorial_pos n))

private lemma exists_tendsto_avoidCyclesProb (k : ℕ) :
    ∃ L : ℝ, Tendsto (fun n ↦ avoidCyclesProb n k) atTop (𝓝 L) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, ?_⟩
    simp [avoidCyclesProb_zero_cutoff]
  · refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_gt (2 / (ε * ((k : ℝ) + 1)))
    have hr_pos : 1 ≤ r := by
      have : (0 : ℝ) < 2 / (ε * ((k : ℝ) + 1)) := by positivity
      exact Nat.succ_le_of_lt (by
        by_contra h0
        have hr0 : r = 0 := by omega
        subst hr0
        simp at hr
        linarith)
    have hbound : ∀ m n : ℕ, r * k + 1 ≤ m → r * k + 1 ≤ n → n ≤ m →
        dist (avoidCyclesProb m k) (avoidCyclesProb n k) < ε := by
      intro m n _ hn hnm
      have hn_ge : k + 1 ≤ n := by
        have : 1 * k ≤ r * k := Nat.mul_le_mul_right k hr_pos
        omega
      have hsub := abs_avoidCyclesProb_sub_le_of_le hk hn_ge hnm
      have hdiv_ge : r ≤ (n - 1) / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
      have hr_le_fac : (r : ℝ) ≤ (((n - 1) / k).factorial : ℝ) := by
        exact_mod_cast hdiv_ge.trans (self_le_factorial _)
      have hlt_eps : 2 / ((r : ℝ) * ((k : ℝ) + 1)) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hr
        nlinarith
      have hle_r : 2 / ((((n - 1) / k).factorial : ℝ) * ((k : ℝ) + 1)) ≤
          2 / ((r : ℝ) * ((k : ℝ) + 1)) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        exact mul_le_mul_of_nonneg_right hr_le_fac (by positivity)
      rw [Real.dist_eq]
      exact (hsub.trans hle_r).trans_lt hlt_eps
    refine ⟨r * k + 1, fun m hm n hn ↦ ?_⟩
    rcases le_total n m with hnm | hmn
    · exact hbound m n hm hn hnm
    · rw [dist_comm]
      exact hbound n m hn hm hmn

/-- As $n \to \infty$ with $k$ fixed, the short-cycle avoidance probability converges to
$\exp(-H_k)$. -/
theorem tendsto_avoidCyclesProb (k : ℕ) :
    Tendsto (fun n ↦ avoidCyclesProb n k) atTop (𝓝 (Real.exp (-(harmonic k : ℝ)))) := by
  obtain ⟨L, hL⟩ := exists_tendsto_avoidCyclesProb k
  let f : ℕ → (Fin k → ℕ) → ℝ := fun n c ↦
    let _ : MeasurableSpace (Perm (Fin n)) := ⊤
    have _ : MeasurableSingletonClass (Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
    ((uniformMeasure (Fin n)).map (cycleVec k)).real {c}
  let g : (Fin k → ℕ) → ℝ := fun c ↦
    (poissonCycleMeasure k).real {c} * (Real.exp (harmonic k : ℝ) * L)
  let bound : (Fin k → ℕ) → ℝ := fun c ↦
    Real.exp (harmonic k : ℝ) * (poissonCycleMeasure k).real {c}
  have hbound_sum : Summable bound :=
    (summable_measureReal_singleton (poissonCycleMeasure k)).mul_left _
  have hlim : ∀ c : Fin k → ℕ, Tendsto (fun n ↦ f n c) atTop (𝓝 (g c)) := by
    intro c
    set S₀ := ∑ i : Fin k, (i.val + 1) * c i
    have hshift : Tendsto (fun n ↦ n - S₀) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨M + S₀, fun n hn ↦ by omega⟩
    have h_ev : ∀ᶠ n in atTop,
        f n c = (poissonCycleMeasure k).real {c} *
          (Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - S₀) k) := by
      refine eventually_atTop.mpr ⟨S₀, fun n hn ↦ ?_⟩
      dsimp only [f]
      let _ : MeasurableSpace (Perm (Fin n)) := ⊤
      have _ : MeasurableSingletonClass (Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
      rw [map_cycleVec_real_singleton_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
    refine Tendsto.congr' (EventuallyEq.symm h_ev) ?_
    exact ((hL.comp hshift).const_mul _).const_mul _
  have hdom : ∀ c : Fin k → ℕ, ∀ n : ℕ, ‖f n c‖ ≤ bound c := by
    intro c n
    dsimp only [f, bound]
    let _ : MeasurableSpace (Perm (Fin n)) := ⊤
    have _ : MeasurableSingletonClass (Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
    rw [Real.norm_of_nonneg measureReal_nonneg, map_cycleVec_real_singleton_eq]
    split_ifs with hS
    · calc
        (poissonCycleMeasure k).real {c} *
            (Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - ∑ i : Fin k, (i.val + 1) * c i) k)
            ≤ (poissonCycleMeasure k).real {c} * (Real.exp (harmonic k : ℝ) * 1) := by
              refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
              exact mul_le_mul_of_nonneg_left (avoidCyclesProb_le_one _ _) (Real.exp_pos _).le
        _ = Real.exp (harmonic k : ℝ) * (poissonCycleMeasure k).real {c} := by ring
    · rw [mul_zero]
      exact mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  have htsum := tendsto_tsum_of_dominated_convergence hbound_sum hlim
    (Eventually.of_forall fun n c ↦ hdom c n)
  have h1 : (fun n : ℕ ↦ ∑' c : Fin k → ℕ, f n c) = fun _ ↦ 1 := by
    ext n
    dsimp only [f]
    let _ : MeasurableSpace (Perm (Fin n)) := ⊤
    have _ : MeasurableSingletonClass (Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
    have _ : IsProbabilityMeasure ((uniformMeasure (Fin n)).map (cycleVec k)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
        inferInstance
    exact tsum_measureReal_singleton_eq_one ((uniformMeasure (Fin n)).map (cycleVec k))
  rw [h1] at htsum
  have hsum_g : ∑' c : Fin k → ℕ, g c = Real.exp (harmonic k : ℝ) * L := by
    dsimp only [g]
    rw [tsum_mul_right, tsum_measureReal_singleton_eq_one (poissonCycleMeasure k), one_mul]
  rw [hsum_g] at htsum
  have hL_eq : Real.exp (harmonic k : ℝ) * L = 1 :=
    tendsto_nhds_unique htsum tendsto_const_nhds
  have hL_val : L = Real.exp (-(harmonic k : ℝ)) := by
    rw [Real.exp_neg]
    exact eq_inv_of_mul_eq_one_right hL_eq
  rwa [hL_val] at hL

private lemma exp_harmonic_le_three_mul {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (harmonic k : ℝ) ≤ 3 * (k : ℝ) := by
  have hharm : (harmonic k : ℝ) ≤ 1 + Real.log (k : ℝ) := harmonic_le_one_add_log k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  calc
    Real.exp (harmonic k : ℝ)
        ≤ Real.exp (1 + Real.log (k : ℝ)) := Real.exp_le_exp.mpr hharm
    _ = Real.exp 1 * Real.exp (Real.log (k : ℝ)) := Real.exp_add 1 _
    _ = Real.exp 1 * (k : ℝ) := by rw [Real.exp_log hk_pos]
    _ ≤ 3 * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) hk_pos.le

/-- Quantitative convergence rate for short-cycle avoidance: for every $n \ge 1$ and $k \in
\mathbb{N}$, $\bigl|e^{H_k} a_k(n) - 1\bigr| \le 6 / \lfloor (n - 1) / k \rfloor!$. -/
theorem abs_exp_harmonic_mul_avoidCyclesProb_sub_one_le {n k : ℕ} (hn : 1 ≤ n) :
    |Real.exp (harmonic k : ℝ) * avoidCyclesProb n k - 1| ≤
      6 / (((n - 1) / k).factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [avoidCyclesProb_zero_cutoff]
  · rcases le_or_gt n k with hnk | hkn
    · rw [avoidCyclesProb_eq_zero_of_pos_of_le hn hnk, mul_zero, zero_sub, abs_neg, abs_one,
        Nat.div_eq_of_lt (by omega : n - 1 < k), Nat.factorial_zero, Nat.cast_one, div_one]
      norm_num
    · have htail : |Real.exp (-(harmonic k : ℝ)) - avoidCyclesProb n k| ≤
          2 / ((((n - 1) / k).factorial : ℝ) * ((k : ℝ) + 1)) := by
        have h_ev : ∀ᶠ N in atTop,
            |avoidCyclesProb N k - avoidCyclesProb n k| ≤
              2 / ((((n - 1) / k).factorial : ℝ) * ((k : ℝ) + 1)) :=
          eventually_atTop.mpr ⟨n, fun N hN ↦ abs_avoidCyclesProb_sub_le_of_le hk hkn hN⟩
        have htend : Tendsto (fun N ↦ |avoidCyclesProb N k - avoidCyclesProb n k|) atTop
            (𝓝 |Real.exp (-(harmonic k : ℝ)) - avoidCyclesProb n k|) :=
          ((tendsto_avoidCyclesProb k).sub_const _).abs
        exact le_of_tendsto htend h_ev
      have hexp_pos : 0 < Real.exp (harmonic k : ℝ) := Real.exp_pos _
      have hmul_eq :
          |Real.exp (harmonic k : ℝ) * avoidCyclesProb n k - 1| =
            Real.exp (harmonic k : ℝ) * |Real.exp (-(harmonic k : ℝ)) - avoidCyclesProb n k| := by
        conv_rhs => rw [← abs_of_pos hexp_pos]
        rw [← abs_mul, mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← abs_neg,
          neg_sub]
      rw [hmul_eq]
      have hexp_le : Real.exp (harmonic k : ℝ) ≤ 3 * ((k : ℝ) + 1) :=
        (exp_harmonic_le_three_mul hk).trans (by linarith)
      calc
        Real.exp (harmonic k : ℝ) * |Real.exp (-(harmonic k : ℝ)) - avoidCyclesProb n k|
            ≤ Real.exp (harmonic k : ℝ) *
                (2 / ((((n - 1) / k).factorial : ℝ) * ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left htail hexp_pos.le
        _ ≤ (3 * ((k : ℝ) + 1)) *
              (2 / ((((n - 1) / k).factorial : ℝ) * ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right hexp_le (by positivity)
        _ = 6 / (((n - 1) / k).factorial : ℝ) := by
              have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
              field_simp
              ring

end AvoidCyclesConvergence

end Equiv.Perm
