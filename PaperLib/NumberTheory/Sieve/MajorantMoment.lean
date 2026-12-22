module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import PaperLib.NumberTheory.Sieve.ShiftDirichlet

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polylogarithmic Moment Bound for the Goldston–Yıldırım Sieve Majorant

This module combines lattice-box congruence counting (`Dynamics.abs_boxCongr_sub_localBeta_le`),
squarefree Euler-product factorization (`Dynamics.sum_norm_sqfree_eq_prod`), and the refined
rational Mertens second theorem
(`EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le`) to establish a
polylogarithmic upper bound $C_K (\log R)^{K + 4^K}$ on the $K$-th moment of `gyMajorantInt` over
intervals of length $H \ge R^{4 K}$.

## Main declarations

* `Dynamics.sum_pow_gyMajorantInt_le`.

## References

* Péter P. Varjú, Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is
  almost surely irreducible*, arXiv:2511.04240 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped BigOperators

private lemma prod_sum_eq_sum_piFinset {t : ℕ} {α : Type*}
    (S : Finset α) (f : Fin t → α → ℝ) :
    (∏ i : Fin t, ∑ a ∈ S, f i a) =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin t ↦ S), ∏ i : Fin t, f i (g i) := by
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun (g : ∀ i ∈ (Finset.univ : Finset (Fin t)), α) _ i ↦
      g i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
  · intro g hg
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_pi.mp hg i (Finset.mem_univ i)
  · intro g₁ _ g₂ _ h
    funext i _
    exact congrFun h i
  · intro g hg
    exact ⟨fun i _ ↦ g i, Finset.mem_pi.mpr fun i _ ↦ Fintype.mem_piFinset.mp hg i, rfl⟩
  · intro g _
    exact Finset.prod_attach Finset.univ (fun i ↦ f i (g i (Finset.mem_univ i)))

private lemma sum_Ico_eq_sum_latticeBox_one (lo H : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ Finset.Ico lo (lo + H), f y =
      ∑ v ∈ latticeBox (fun _ : Fin 1 ↦ lo) H, f (v 0) := by
  refine Finset.sum_bij (fun y _ _ ↦ y) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro y hy
    rw [mem_latticeBox]
    exact fun _ ↦ Finset.mem_Ico.mp hy
  · intro y₁ _ y₂ _ h
    exact congrFun h 0
  · intro v hv
    rw [mem_latticeBox] at hv
    exact ⟨v 0, Finset.mem_Ico.mpr (hv 0), funext fun a ↦ by rw [Subsingleton.elim a 0]⟩

private lemma zeroShiftBoxAvg_eq_sum (K m W R b₀ lo H : ℕ) :
    (H : ℝ)⁻¹ *
      (∑ y ∈ Finset.Ico lo (lo + H),
        (gyMajorantInt m W R ((W : ℤ) * (y : ℤ) + (b₀ : ℤ))) ^ K) =
    ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ K *
      ∑ dd ∈ (Fintype.piFinset fun _ : Fin K ↦ Finset.Icc 1 R) ×ˢ
          (Fintype.piFinset fun _ : Fin K ↦ Finset.Icc 1 R),
        ((((latticeBox (fun _ : Fin 1 ↦ lo) H).filter (fun v : Fin 1 → ℕ ↦
          ∀ i : Fin K,
            (dd.1 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin 1, oneCoordForm K i a * (v a : ℤ)) +
              (b₀ : ℤ) - (W : ℤ) * ((1 : ℕ) : ℤ) * (0 : Fin K → ℤ) i) ∧
            (dd.2 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin 1, oneCoordForm K i a * (v a : ℤ)) +
              (b₀ : ℤ) - (W : ℤ) * ((1 : ℕ) : ℤ) * (0 : Fin K → ℤ) i))).card : ℝ) / ((H : ℝ) ^ 1)) *
        ∏ i : Fin K,
          ((ArithmeticFunction.moebius (dd.1 i) : ℝ) *
            gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ))) *
          ((ArithmeticFunction.moebius (dd.2 i) : ℝ) *
            gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ))) := by
  let Lval : (Fin 1 → ℕ) → Fin K → ℤ := fun v i ↦
    (W : ℤ) * (∑ a : Fin 1, oneCoordForm K i a * (v a : ℤ)) + (b₀ : ℤ) -
      (W : ℤ) * ((1 : ℕ) : ℤ) * (0 : Fin K → ℤ) i
  have hpow_eq : ∀ y : ℕ,
      (gyMajorantInt m W R ((W : ℤ) * (y : ℤ) + (b₀ : ℤ))) ^ K =
        ∏ _i : Fin K, gyMajorantInt m W R ((W : ℤ) * (y : ℤ) + (b₀ : ℤ)) :=
    fun _ ↦ by simp [Finset.prod_const, Fintype.card_fin]
  have hLval_eq : ∀ (v : Fin 1 → ℕ),
      (∏ _i : Fin K, gyMajorantInt m W R ((W : ℤ) * (v 0 : ℤ) + (b₀ : ℤ))) =
        ∏ i : Fin K, gyMajorantInt m W R (Lval v i) := fun v ↦
    Finset.prod_congr rfl fun i _ ↦ by
      congr 1; simp only [Lval, oneCoordForm_def, Fin.sum_univ_one, Pi.zero_apply]; ring
  simp_rw [hpow_eq]
  rw [sum_Ico_eq_sum_latticeBox_one]
  simp_rw [hLval_eq]
  let wt : ℕ → ℝ := fun d ↦
    (ArithmeticFunction.moebius d : ℝ) * gyCutoff m (Real.log (d : ℝ) / Real.log (R : ℝ))
  have hexpand_v : ∀ v ∈ latticeBox (fun _ : Fin 1 ↦ lo) H,
      (∏ i : Fin K, (intSieveDivisorSum R (gyCutoff m) (Lval v i)) ^ 2) =
      ∑ dd ∈ (Fintype.piFinset fun _ : Fin K ↦ Finset.Icc 1 R) ×ˢ
          (Fintype.piFinset fun _ : Fin K ↦ Finset.Icc 1 R),
        (if ∀ i : Fin K, (dd.1 i : ℤ) ∣ Lval v i ∧ (dd.2 i : ℤ) ∣ Lval v i
          then (1 : ℝ) else 0) * ∏ i : Fin K, wt (dd.1 i) * wt (dd.2 i) := by
    intro v _
    have hprod_one : (∏ i : Fin K, intSieveDivisorSum R (gyCutoff m) (Lval v i)) =
        ∑ d ∈ Fintype.piFinset (fun _ : Fin K ↦ Finset.Icc 1 R),
          ∏ i : Fin K, (if (d i : ℤ) ∣ Lval v i then wt (d i) else 0) := by
      simp_rw [intSieveDivisorSum_def]
      exact prod_sum_eq_sum_piFinset (Finset.Icc 1 R)
        (fun i d ↦ if (d : ℤ) ∣ Lval v i then wt d else 0)
    rw [Finset.prod_pow, sq, hprod_one, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun dd _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    split_ifs with hall
    · rw [one_mul]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [(hall i).1, (hall i).2]
    · rw [zero_mul]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      by_cases h1 : (dd.1 i₀ : ℤ) ∣ Lval v i₀
      · simp [h1, hi₀ h1]
      · simp [h1]
  have hprod_factor : ∀ v ∈ latticeBox (fun _ : Fin 1 ↦ lo) H,
      (∏ i : Fin K, gyMajorantInt m W R (Lval v i)) =
        ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ K *
          ∏ i : Fin K, (intSieveDivisorSum R (gyCutoff m) (Lval v i)) ^ 2 := by
    intro v _
    simp only [gyMajorantInt_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_pow]
  rw [Finset.sum_congr rfl hprod_factor, ← Finset.mul_sum, mul_left_comm]
  congr 1
  rw [Finset.sum_congr rfl hexpand_v, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun dd _ ↦ ?_
  rw [pow_one, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← mul_assoc, div_eq_inv_mul]

/-- Polylogarithmic $K$-th moment upper bound for `gyMajorantInt`: for every $K \in \mathbb{N}$,
there exists $C_K > 0$ such that for all $m \ge 1$, $W \ge 1$, $R \ge 2$, $H \ge \max(1, R^{4 K})$,
coprime $b_0$, and interval origin $\mathrm{lo}$, the empirical interval average of
`gyMajorantInt m W R (W * y + b₀) ^ K` over $y \in [\mathrm{lo}, \mathrm{lo} + H)$ is at most
$C_K (\log R)^{K + 4^K}$. -/
theorem sum_pow_gyMajorantInt_le (K : ℕ) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {m W R b₀ H : ℕ}, 1 ≤ m → 1 ≤ W → 2 ≤ R → 1 ≤ H → R ^ (4 * K) ≤ H →
        Nat.Coprime b₀ W → ∀ (lo : ℕ),
          (H : ℝ)⁻¹ *
            (∑ y ∈ Finset.Ico lo (lo + H),
              (gyMajorantInt m W R ((W : ℤ) * (y : ℤ) + (b₀ : ℤ))) ^ K) ≤
            C_K * (Real.log (R : ℝ)) ^ (K + 4 ^ K) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_K : ℝ := ((Real.log 2) ^ (4 ^ K))⁻¹ +
    Real.exp ((4 : ℝ) ^ K * (|EulerProduct.meisselMertensConstant| + 15 / Real.log 2))
  refine ⟨C_K, by dsimp [C_K]; positivity, fun {m W R b₀ H} hm hW hR hH hRH hbW lo ↦ ?_⟩
  set Lr : ℝ := Real.log (R : ℝ)
  have hlog2_le : Real.log 2 ≤ Lr := Real.log_le_log two_pos (by exact_mod_cast hR)
  have hLr_pos : 0 < Lr := lt_of_lt_of_le hlog2_pos hlog2_le
  have hc_ge1 : 1 ≤ gyNormConst m := by
    rw [gyNormConst_def]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hden : 0 < 2 * (m : ℝ) - 1 := by linarith
    rw [one_le_div hden]; nlinarith
  rw [zeroShiftBoxAvg_eq_sum K m W R b₀ lo H]
  set Sfin : Finset ((Fin K → ℕ) × (Fin K → ℕ)) :=
    (Fintype.piFinset fun _ : Fin K ↦ Finset.Icc 1 R) ×ˢ
      (Fintype.piFinset fun _ : Fin K ↦ Finset.Icc 1 R)
  let w_dd : ((Fin K → ℕ) × (Fin K → ℕ)) → ℝ := fun dd ↦
    ∏ i : Fin K,
      ((ArithmeticFunction.moebius (dd.1 i) : ℝ) * gyCutoff m (Real.log (dd.1 i : ℝ) / Lr)) *
      ((ArithmeticFunction.moebius (dd.2 i) : ℝ) * gyCutoff m (Real.log (dd.2 i : ℝ) / Lr))
  let freq_dd : ((Fin K → ℕ) × (Fin K → ℕ)) → ℝ := fun dd ↦
    (((latticeBox (fun _ : Fin 1 ↦ lo) H).filter (fun v : Fin 1 → ℕ ↦
      ∀ i : Fin K,
        (dd.1 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin 1, oneCoordForm K i a * (v a : ℤ)) +
          (b₀ : ℤ) - (W : ℤ) * ((1 : ℕ) : ℤ) * (0 : Fin K → ℤ) i) ∧
        (dd.2 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin 1, oneCoordForm K i a * (v a : ℤ)) +
          (b₀ : ℤ) - (W : ℤ) * ((1 : ℕ) : ℤ) * (0 : Fin K → ℤ) i))).card : ℝ) / ((H : ℝ) ^ 1)
  set pref : ℝ := ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Lr) ^ K
  have hpref_le : pref ≤ Lr ^ K := by
    have htot1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hW)).mpr (by exact_mod_cast Nat.totient_le W)
    have h1 : (gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) ≤ 1 :=
      (mul_le_mul (inv_le_one_of_one_le₀ hc_ge1) htot1 (by positivity) zero_le_one).trans_eq
        (one_mul 1)
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right h1 hLr_pos.le).trans_eq
      (one_mul Lr)) K
  have hterm_le : ∀ dd ∈ Sfin,
      freq_dd dd * w_dd dd ≤
        localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 + (R : ℝ) ^ (2 * K) / (H : ℝ) := by
    intro dd hdd
    by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)
    · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hdd
      rw [Fintype.mem_piFinset] at h1 h2
      have hw_le1 : |w_dd dd| ≤ 1 := by
        dsimp only [w_dd]
        rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        have hfac : ∀ n : ℕ, 1 ≤ n →
            |(ArithmeticFunction.moebius n : ℝ) * gyCutoff m (Real.log (n : ℝ) / Lr)| ≤ 1 := by
          intro n hn
          rw [abs_mul]
          have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
            by_cases hnsq : Squarefree n
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hnsq]; simp [abs_pow]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
          have hχ0 : 0 ≤ gyCutoff m (Real.log (n : ℝ) / Lr) := gyCutoff_nonneg m _
          have hχ1 : gyCutoff m (Real.log (n : ℝ) / Lr) ≤ 1 :=
            gyCutoff_le_one m (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) hLr_pos.le)
          rw [abs_of_nonneg hχ0]
          exact (mul_le_mul hμ hχ1 hχ0 zero_le_one).trans_eq (one_mul 1)
        rw [abs_mul]
        exact (mul_le_mul (hfac (dd.1 i) (Finset.mem_Icc.mp (h1 i)).1)
          (hfac (dd.2 i) (Finset.mem_Icc.mp (h2 i)).1) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      have hfreq_nn : 0 ≤ freq_dd dd := by dsimp [freq_dd]; positivity
      have hprod_le : freq_dd dd * w_dd dd ≤ freq_dd dd :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          ((mul_le_mul_of_nonneg_left hw_le1 (abs_nonneg _)).trans_eq
            (by rw [mul_one, abs_of_nonneg hfreq_nn])))
      have hdisc := abs_boxCongr_sub_localBeta_le (oneCoordForm K) W b₀ 1 0 hH
        (fun _ : Fin 1 ↦ lo) hsq
        (fun i ↦ ⟨(Finset.mem_Icc.mp (h1 i)).2, (Finset.mem_Icc.mp (h2 i)).2⟩)
      have hfreq_le : freq_dd dd ≤
          localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 + (R : ℝ) ^ (2 * K) / (H : ℝ) := by
        have hd1 : freq_dd dd - localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 ≤
            ((1 : ℕ) : ℝ) * (R : ℝ) ^ (2 * K) / (H : ℝ) :=
          (abs_sub_le_iff.mp hdisc).1
        rw [Nat.cast_one, one_mul] at hd1
        linarith
      exact hprod_le.trans hfreq_le
    · have hw0 : w_dd dd = 0 := by
        push Not at hsq
        obtain ⟨i₀, hi₀⟩ := hsq
        dsimp only [w_dd]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        by_cases hs1 : Squarefree (dd.1 i₀)
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hi₀ hs1)]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs1]; simp
      rw [hw0, mul_zero]
      exact add_nonneg (localBeta_nonneg _ _ _ _ _ _ _) (by positivity)
  have hsum_step :
      ∑ dd ∈ Sfin, freq_dd dd * w_dd dd ≤
        1 + ∑ dd ∈ Sfin, localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 := by
    have hcard : (Sfin.card : ℝ) = (R : ℝ) ^ (2 * K) := by
      have hc : Sfin.card = R ^ (2 * K) := by
        simp [Sfin, Finset.card_product, Fintype.card_piFinset, ← pow_add,
          show K + K = 2 * K by omega]
      rw [hc, Nat.cast_pow]
    have hratio : (R : ℝ) ^ (2 * K) * ((R : ℝ) ^ (2 * K) / (H : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, ← pow_add, show 2 * K + 2 * K = 4 * K by omega,
        div_le_one (Nat.cast_pos.mpr hH)]
      exact_mod_cast hRH
    calc ∑ dd ∈ Sfin, freq_dd dd * w_dd dd
        ≤ ∑ dd ∈ Sfin, (localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 +
            (R : ℝ) ^ (2 * K) / (H : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (∑ dd ∈ Sfin, localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2) +
            (Sfin.card : ℝ) * ((R : ℝ) ^ (2 * K) / (H : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 + ∑ dd ∈ Sfin, localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 := by
          rw [hcard]; linarith
  have hP_prime : ∀ p ∈ Nat.primesLE R, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hbeta_sum :
      ∑ dd ∈ Sfin, localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 ≤
        Real.exp ((4 : ℝ) ^ K * (|EulerProduct.meisselMertensConstant| + 15 / Real.log 2)) *
          Lr ^ (4 ^ K) := by
    let Ssq := Sfin.filter (fun dd ↦ ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i))
    have hfilt : ∑ dd ∈ Sfin, localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 =
        ∑ dd ∈ Ssq, localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun dd _ ↦ ?_
      by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i) <;> simp [localBeta_def, hsq]
    have hsub : Ssq ⊆ sqfreePairFinset (Nat.primesLE R) K := by
      intro dd hdd
      obtain ⟨hddS, hsq⟩ := Finset.mem_filter.mp hdd
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hddS
      rw [Fintype.mem_piFinset] at h1 h2
      rw [mem_sqfreePairFinset_iff hP_prime]
      refine ⟨hsq, fun i ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
      · exact Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd (Finset.mem_Icc.mp (h1 i)).1 (Nat.dvd_of_mem_primeFactors hp)).trans
            (Finset.mem_Icc.mp (h1 i)).2, Nat.prime_of_mem_primeFactors hp⟩
      · exact Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd (Finset.mem_Icc.mp (h2 i)).1 (Nat.dvd_of_mem_primeFactors hp)).trans
            (Finset.mem_Icc.mp (h2 i)).2, Nat.prime_of_mem_primeFactors hp⟩
    have hterm0 : ∀ dd ∈ sqfreePairFinset (Nat.primesLE R) K,
        localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 =
          ‖sieveDirichletTerm (oneCoordForm K) W b₀ 1 0 0 0 dd‖ := by
      intro dd hdd
      obtain ⟨hsq, _⟩ := (mem_sqfreePairFinset_iff hP_prime).mp hdd
      rw [sieveDirichletTerm_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (localBeta_nonneg _ _ _ _ _ _ _), norm_prod]
      suffices h1 : (∏ i : Fin K,
          ‖((ArithmeticFunction.moebius (dd.1 i) : ℂ) * (dd.1 i : ℂ) ^ (-(0 : Fin K → ℂ) i)) *
            ((ArithmeticFunction.moebius (dd.2 i) : ℂ) * (dd.2 i : ℂ) ^ (-(0 : Fin K → ℂ) i))‖) =
          1 by rw [h1, mul_one]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp only [Pi.zero_apply, neg_zero, Complex.cpow_zero, mul_one, norm_mul]
      rw [ArithmeticFunction.moebius_apply_of_squarefree (hsq i).1,
        ArithmeticFunction.moebius_apply_of_squarefree (hsq i).2]
      simp
    have hprod_le :
        ∑ dd ∈ sqfreePairFinset (Nat.primesLE R) K,
          ‖sieveDirichletTerm (oneCoordForm K) W b₀ 1 0 0 0 dd‖ ≤
        Real.exp ((4 : ℝ) ^ K * EulerProduct.mertensSecondSum (R : ℝ)) := by
      rw [sum_norm_sqfree_eq_prod (oneCoordForm K) W b₀ 1 0 0 0 hP_prime]
      calc (∏ p ∈ Nat.primesLE R, ∑ e : Fin K → Fin 2, ∑ e' : Fin K → Fin 2,
              localBetaPrime (oneCoordForm K) W b₀ 1 0 p
                (Finset.univ.filter fun i : Fin K ↦ e i = 1 ∨ e' i = 1) *
                ∏ i : Fin K, (if e i = 1 then (p : ℝ) ^ (-(0 : ℂ).re) else 1) *
                  (if e' i = 1 then (p : ℝ) ^ (-(0 : ℂ).re) else 1))
          ≤ ∏ p ∈ Nat.primesLE R, Real.exp ((4 : ℝ) ^ K * (1 / (p : ℝ))) := by
            refine Finset.prod_le_prod₀ (fun p _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ mul_nonneg (localBetaPrime_nonneg _ _ _ _ _ _ _)
                (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)) fun p hp ↦ ?_
            have hp_prime : p.Prime := hP_prime p hp
            have hsimp : (∑ e : Fin K → Fin 2, ∑ e' : Fin K → Fin 2,
                localBetaPrime (oneCoordForm K) W b₀ 1 0 p
                  (Finset.univ.filter fun i : Fin K ↦ e i = 1 ∨ e' i = 1) *
                  ∏ i : Fin K, (if e i = 1 then (p : ℝ) ^ (-(0 : ℂ).re) else 1) *
                    (if e' i = 1 then (p : ℝ) ^ (-(0 : ℂ).re) else 1)) =
                ∑ ee ∈ (Finset.univ : Finset ((Fin K → Fin 2) × (Fin K → Fin 2))),
                  localBetaPrime (oneCoordForm K) W b₀ 1 0 p
                    (Finset.univ.filter fun i : Fin K ↦ ee.1 i = 1 ∨ ee.2 i = 1) := by
              rw [← Finset.sum_product']
              refine Finset.sum_congr rfl fun ee _ ↦ ?_
              have hp1 : (∏ i : Fin K, (if ee.1 i = 1 then (p : ℝ) ^ (-(0 : ℂ).re) else 1) *
                  (if ee.2 i = 1 then (p : ℝ) ^ (-(0 : ℂ).re) else 1)) = 1 :=
                Finset.prod_eq_one fun _ _ ↦ by simp
              rw [hp1, mul_one]
            rw [hsimp, ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) :
              (Fin K → Fin 2) × (Fin K → Fin 2)))]
            have h00 : localBetaPrime (oneCoordForm K) W b₀ 1 0 p
                (Finset.univ.filter fun i : Fin K ↦
                  (0 : Fin K → Fin 2) i = 1 ∨ (0 : Fin K → Fin 2) i = 1) = 1 := by
              have hemp : (Finset.univ.filter fun i : Fin K ↦
                  (0 : Fin K → Fin 2) i = 1 ∨ (0 : Fin K → Fin 2) i = 1) = ∅ := by simp
              rw [hemp, localBetaPrime_empty _ _ _ _ _ hp_prime.ne_zero]
            have herase : ∑ ee ∈ Finset.univ.erase ((0, 0) : (Fin K → Fin 2) × (Fin K → Fin 2)),
                localBetaPrime (oneCoordForm K) W b₀ 1 0 p
                  (Finset.univ.filter fun i : Fin K ↦ ee.1 i = 1 ∨ ee.2 i = 1) ≤
                (4 : ℝ) ^ K * (1 / (p : ℝ)) := by
              calc _ ≤ ∑ _ee ∈ Finset.univ.erase ((0, 0) : (Fin K → Fin 2) × (Fin K → Fin 2)),
                      (1 / (p : ℝ)) := by
                    refine Finset.sum_le_sum fun ee hee ↦ ?_
                    have hne : ee ≠ (0, 0) := (Finset.mem_erase.mp hee).1
                    have hnonempty : (Finset.univ.filter fun i : Fin K ↦
                        ee.1 i = 1 ∨ ee.2 i = 1).Nonempty := by
                      by_contra hemp
                      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
                      apply hne
                      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
                      · set u := (ee.1 i).val
                        have hu : u < 2 := (ee.1 i).isLt
                        have h1 : u ≠ 1 := fun h ↦
                          hemp (Finset.mem_univ i) (Or.inl (Fin.ext h))
                        exact Fin.ext (show u = 0 by omega)
                      · set u := (ee.2 i).val
                        have hu : u < 2 := (ee.2 i).isLt
                        have h2 : u ≠ 1 := fun h ↦
                          hemp (Finset.mem_univ i) (Or.inr (Fin.ext h))
                        exact Fin.ext (show u = 0 by omega)
                    by_cases hpW : p ∣ W
                    · rw [localBetaPrime_of_dvd_W _ 1 0 hp_prime hpW hbW hnonempty]; positivity
                    · simpa [one_div, neg_zero] using
                        localBetaPrime_shift_le_inv (b₀ := b₀) 0 hp_prime hpW hnonempty
                _ ≤ (4 : ℝ) ^ K * (1 / (p : ℝ)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    have hcard_le : (Finset.univ.erase ((0, 0) :
                        (Fin K → Fin 2) × (Fin K → Fin 2))).card ≤ 4 ^ K := by
                      calc _ ≤ (Finset.univ : Finset ((Fin K → Fin 2) × (Fin K → Fin 2))).card :=
                            Finset.card_erase_le
                        _ = 2 ^ K * 2 ^ K := by simp
                        _ = 4 ^ K := by rw [← mul_pow]; norm_num
                    exact_mod_cast hcard_le
            rw [h00]
            linarith [Real.add_one_le_exp ((4 : ℝ) ^ K * (1 / (p : ℝ)))]
        _ = Real.exp ((4 : ℝ) ^ K * EulerProduct.mertensSecondSum (R : ℝ)) := by
            rw [← Real.exp_sum, ← Finset.mul_sum, EulerProduct.mertensSecondSum_eq,
              Nat.floor_natCast]
    have hmertens : EulerProduct.mertensSecondSum (R : ℝ) ≤
        Real.log Lr + (|EulerProduct.meisselMertensConstant| + 15 / Real.log 2) := by
      have hm1 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
        (x := (R : ℝ)) (by exact_mod_cast hR)
      have hm2 := (abs_sub_le_iff.mp hm1).1
      have hdiv_le : 15 / Lr ≤ 15 / Real.log 2 :=
        div_le_div_of_nonneg_left (by norm_num) hlog2_pos hlog2_le
      linarith [le_abs_self EulerProduct.meisselMertensConstant]
    have hexp_mertens : Real.exp ((4 : ℝ) ^ K * EulerProduct.mertensSecondSum (R : ℝ)) ≤
        Real.exp ((4 : ℝ) ^ K * (|EulerProduct.meisselMertensConstant| + 15 / Real.log 2)) *
          Lr ^ (4 ^ K) := by
      calc Real.exp ((4 : ℝ) ^ K * EulerProduct.mertensSecondSum (R : ℝ))
          ≤ Real.exp ((4 : ℝ) ^ K * (Real.log Lr +
              (|EulerProduct.meisselMertensConstant| + 15 / Real.log 2))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmertens (by positivity))
        _ = Real.exp ((4 : ℝ) ^ K * (|EulerProduct.meisselMertensConstant| + 15 / Real.log 2)) *
              Real.exp ((4 : ℝ) ^ K * Real.log Lr) := by rw [mul_add, Real.exp_add, mul_comm]
        _ = Real.exp ((4 : ℝ) ^ K * (|EulerProduct.meisselMertensConstant| + 15 / Real.log 2)) *
              Lr ^ (4 ^ K) := by
            congr 1
            have hrpow := (Real.rpow_def_of_pos hLr_pos ((4 : ℝ) ^ K)).symm
            rw [mul_comm, hrpow]
            norm_cast
    calc ∑ dd ∈ Sfin, localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2
        = ∑ dd ∈ Ssq, localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 := hfilt
      _ ≤ ∑ dd ∈ sqfreePairFinset (Nat.primesLE R) K,
            localBeta (oneCoordForm K) W b₀ 1 0 dd.1 dd.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ localBeta_nonneg _ _ _ _ _ _ _
      _ = ∑ dd ∈ sqfreePairFinset (Nat.primesLE R) K,
            ‖sieveDirichletTerm (oneCoordForm K) W b₀ 1 0 0 0 dd‖ :=
          Finset.sum_congr rfl hterm0
      _ ≤ Real.exp ((4 : ℝ) ^ K * EulerProduct.mertensSecondSum (R : ℝ)) := hprod_le
      _ ≤ _ := hexp_mertens
  have hone_le : (1 : ℝ) ≤ ((Real.log 2) ^ (4 ^ K))⁻¹ * Lr ^ (4 ^ K) := by
    have hpow_pos : 0 < (Real.log 2) ^ (4 ^ K) := pow_pos hlog2_pos _
    calc (1 : ℝ) = ((Real.log 2) ^ (4 ^ K))⁻¹ * (Real.log 2) ^ (4 ^ K) :=
          (inv_mul_cancel₀ hpow_pos.ne').symm
      _ ≤ ((Real.log 2) ^ (4 ^ K))⁻¹ * Lr ^ (4 ^ K) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2_pos.le hlog2_le _) (by positivity)
  have htot_sum : ∑ dd ∈ Sfin, freq_dd dd * w_dd dd ≤ C_K * Lr ^ (4 ^ K) := by
    dsimp only [C_K]
    rw [add_mul]
    linarith [hsum_step, hbeta_sum, hone_le]
  have hsum_nn : 0 ≤ ∑ dd ∈ Sfin, freq_dd dd * w_dd dd := by
    have h0 : 0 ≤ (H : ℝ)⁻¹ * ∑ y ∈ Finset.Ico lo (lo + H),
        (gyMajorantInt m W R ((W : ℤ) * (y : ℤ) + (b₀ : ℤ))) ^ K :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        pow_nonneg (gyMajorantInt_nonneg hm hW hR _) _)
    rw [zeroShiftBoxAvg_eq_sum K m W R b₀ lo H] at h0
    have hpref_pos : 0 < pref := by dsimp [pref]; positivity
    exact nonneg_of_mul_nonneg_right h0 hpref_pos
  calc pref * (∑ dd ∈ Sfin, freq_dd dd * w_dd dd)
      ≤ Lr ^ K * (C_K * Lr ^ (4 ^ K)) := mul_le_mul hpref_le htot_sum hsum_nn (by positivity)
    _ = C_K * Lr ^ (K + 4 ^ K) := by rw [pow_add]; ring

end Dynamics
