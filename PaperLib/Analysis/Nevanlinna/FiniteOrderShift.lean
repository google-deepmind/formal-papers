module

public import PaperLib.Analysis.Nevanlinna.LogDensity

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.Nevanlinna.SubnormalShift
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Chiang–Feng Difference Lemma for Finite-Order Meromorphic Functions

This module proves the Chiang–Feng finite-order difference lemma on the logarithmic derivative in
Nevanlinna theory with exceptional sets of **finite logarithmic measure**
(`ValueDistribution.HasFiniteLogMeasure`):

1. **Finite-order dyadic-shell block lemma** (`monotone_shift_sub_hasFiniteLogMeasure`,
   `monotone_shift_sub_hasFiniteLogMeasure_of_isBigO`): partitioning dyadic shells
   `[r₀ 2^j, r₀ 2^(j+1))` into blocks of length `2^(j/2) (s₂ - s₁)` yields a finite-log-measure
   set `E` outside which `g (r + s₂) - g (r + s₁) ≤ ε * T r` eventually for every `ε > 0`.
2. **Counting and characteristic shift invariance**
   (`characteristic_shift_sub_hasFiniteLogMeasure_of_nonneg`,
   `logCounting_top_shift_sub_hasFiniteLogMeasure_of_le`,
   `logCounting_zero_shift_sub_hasFiniteLogMeasure_of_le`).
3. **Chiang–Feng difference lemma** (`proximity_shift_div_hasFiniteLogMeasure`,
   `proximity_div_shift_hasFiniteLogMeasure`, `proximity_shift_sub_hasFiniteLogMeasure`,
   `logCounting_top_shift_sub_hasFiniteLogMeasure`, `characteristic_shift_sub_hasFiniteLogMeasure`,
   `chiang_feng_shift_hasFiniteLogMeasure`):
   for transcendental finite-order meromorphic `f : ℂ → ℂ` and `c : ℂ`, the shifted proximity,
   counting, and characteristic discrepancies are `≤ ε * T(r, f)` outside `HasFiniteLogMeasure`.

## Main declarations

* `ValueDistribution.monotone_shift_sub_hasFiniteLogMeasure`
* `ValueDistribution.monotone_shift_sub_hasFiniteLogMeasure_of_isBigO`
* `ValueDistribution.characteristic_shift_sub_hasFiniteLogMeasure_of_nonneg`
* `ValueDistribution.logCounting_top_shift_sub_hasFiniteLogMeasure_of_le`
* `ValueDistribution.logCounting_zero_shift_sub_hasFiniteLogMeasure_of_le`
* `ValueDistribution.proximity_shift_div_hasFiniteLogMeasure`
* `ValueDistribution.proximity_div_shift_hasFiniteLogMeasure`
* `ValueDistribution.proximity_shift_sub_hasFiniteLogMeasure`
* `ValueDistribution.logCounting_top_shift_sub_hasFiniteLogMeasure`
* `ValueDistribution.characteristic_shift_sub_hasFiniteLogMeasure`
* `ValueDistribution.chiang_feng_shift_hasFiniteLogMeasure`

## References

* Ta Thi Hoai An, Nguyen Viet Phuong, *A note on Hayman's conjecture*, arXiv:2003.08846 (2020)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal

namespace ValueDistribution

/-! ### Section 1: Finite-Order Dyadic-Shell Block Lemma -/

section FiniteOrderBlocks

private lemma card_doubling_le_log {a : ℕ → ℝ} (ha_mono : Monotone a) (ha1 : ∀ n, 1 ≤ a n)
    (m : ℕ) (S : Finset ℕ) (hS : ∀ k ∈ S, k < m ∧ 2 * a k < a (k + 1)) :
    (S.card : ℝ) * log 2 ≤ log (a m) := by
  have haux : ∀ n : ℕ, (2 : ℝ) ^ (S.filter (· < n)).card ≤ a n := fun n ↦ by
    induction n with
    | zero => simpa using ha1 0
    | succ n ih =>
      by_cases hn : n ∈ S
      · have heq : S.filter (· < n + 1) = insert n (S.filter (· < n)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hlt⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h ↦ Or.inr ⟨hx, h⟩)
            Or.inl, by rintro (rfl | ⟨hx, hlt⟩); exacts [⟨hn, Nat.lt_succ_self _⟩,
              ⟨hx, hlt.trans (Nat.lt_succ_self n)⟩]⟩
        rw [heq, Finset.card_insert_of_notMem (by simp), pow_succ']
        exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans (hS n hn).2.le
      · have heq : S.filter (· < n + 1) = S.filter (· < n) := by
          ext x; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun h ↦ hn (h ▸ hx)⟩,
            fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.trans (Nat.lt_succ_self n)⟩⟩
        rw [heq]; exact ih.trans (ha_mono (Nat.le_succ n))
  simpa [log_pow] using log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.card)
    (by simpa [Finset.filter_true_of_mem fun k hk ↦ (hS k hk).1] using haux m)

private lemma bad_blocks_card_le {T : ℝ → ℝ} {r₀ a₀ L s₂ : ℝ} (ha₀ : r₀ ≤ a₀)
    (hL : 0 < L) (hs₂ : 0 ≤ s₂) (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r)
    (K : ℕ) (hK : s₂ ≤ (K : ℝ) * L) (N : ℕ) :
    ((((Finset.range N).filter fun k : ℕ ↦
      2 * T (a₀ + (k : ℝ) * L) < T (a₀ + ((k : ℝ) + 1) * L + s₂)).card : ℕ) : ℝ) * log 2 ≤
      ((K + 2 : ℕ) : ℝ) * log (T (a₀ + ((N + 2 * (K + 2) : ℕ) : ℝ) * L)) := by
  classical
  set P := K + 2; have hP_pos : 0 < P := by omega
  set B : Finset ℕ := (Finset.range N).filter fun k : ℕ ↦
    2 * T (a₀ + (k : ℝ) * L) < T (a₀ + ((k : ℝ) + 1) * L + s₂)
  have hdecomp : B.card = ∑ j ∈ Finset.range P, (B.filter fun k ↦ k % P = j).card := by
    rw [← Finset.card_biUnion fun j₁ _ j₂ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)]
    congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hk ↦ ⟨k % P, Nat.mod_lt k hP_pos, hk, rfl⟩, fun ⟨_, _, hk, _⟩ ↦ hk⟩
  rw [hdecomp, Nat.cast_sum, Finset.sum_mul]; have hmem : ∀ n : ℕ, a₀ + (n : ℝ) * L ∈ Ici r₀ :=
    fun n ↦ mem_Ici.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hbound_j : ∀ j ∈ Finset.range P, ((B.filter fun k ↦ k % P = j).card : ℝ) * log 2 ≤
      log (T (a₀ + ((N + 2 * P : ℕ) : ℝ) * L)) := fun j hj ↦ by
    have hjP : j < P := Finset.mem_range.mp hj
    let a : ℕ → ℝ := fun q ↦ T (a₀ + ((q * P + j : ℕ) : ℝ) * L)
    have ha_mono : Monotone a := fun q₁ q₂ hq ↦ hT_mono (hmem _) (hmem _) (by
      have : ((q₁ * P + j : ℕ) : ℝ) ≤ ((q₂ * P + j : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right P hq) j
      nlinarith)
    let S : Finset ℕ := (B.filter fun k ↦ k % P = j).image (· / P)
    have hcard : (B.filter fun k ↦ k % P = j).card = S.card :=
      (Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ hdiv ↦ by
        have h1 := Nat.div_add_mod k₁ P; have h2 := Nat.div_add_mod k₂ P
        rw [hdiv, (Finset.mem_filter.mp hk₁).2, ← (Finset.mem_filter.mp hk₂).2] at h1
        linarith).symm
    rw [hcard]; set m := N / P + 1; have hS : ∀ q ∈ S, q < m ∧ 2 * a q < a (q + 1) := fun q hq ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq; have hkB := (Finset.mem_filter.mp hk).1
      have hkN : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hkB).1
      have hk_eq : k / P * P + j = k := by
        rw [← (Finset.mem_filter.mp hk).2, mul_comm]; exact Nat.div_add_mod k P
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hkN.le), ?_⟩; dsimp only [a]; rw [hk_eq]
      have hcast : (k : ℝ) + ((K : ℝ) + 1) ≤ (((k / P + 1) * P + j : ℕ) : ℝ) := by
        exact_mod_cast (by have : (k / P + 1) * P + j = k / P * P + j + P := by ring
                           omega : k + (K + 1) ≤ (k / P + 1) * P + j)
      exact (Finset.mem_filter.mp hkB).2.trans_le (hT_mono (mem_Ici.mpr (by
        nlinarith [Nat.cast_nonneg (α := ℝ) k])) (hmem _) (by nlinarith))
    have ham_le : a m ≤ T (a₀ + ((N + 2 * P : ℕ) : ℝ) * L) := by
      have hdiv_mul : N / P * P ≤ N := Nat.div_mul_le_self N P
      have hcast : ((m * P + j : ℕ) : ℝ) ≤ ((N + 2 * P : ℕ) : ℝ) := by
        exact_mod_cast (by have : m * P + j = N / P * P + P + j := by dsimp only [m]; ring
                           omega : m * P + j ≤ N + 2 * P)
      exact hT_mono (hmem _) (hmem _) (by nlinarith)
    exact (card_doubling_le_log ha_mono (fun q ↦ hT1 _ (hmem _)) m S hS).trans
      (log_le_log (zero_lt_one.trans_le (hT1 _ (hmem _))) ham_le)
  exact (Finset.sum_le_sum hbound_j).trans_eq (by simp [P])

private lemma good_block_bad_set_measure_le {T g : ℝ → ℝ} {r₀ C s₁ s₂ a b η : ℝ}
    (ha : r₀ ≤ a) (hab : a ≤ b) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂) (hη : 0 < η)
    (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r)
    (hg_mono : MonotoneOn g (Ici r₀)) (hg_bd : ∀ r ≥ r₀, 0 ≤ g r ∧ g r ≤ C * T r)
    (hgood : T (b + s₂) ≤ 2 * T a) :
    volume ({r : ℝ | g (r + s₂) - g (r + s₁) > η * T r} ∩ Ico a b) ≤
      ENNReal.ofReal (2 * C * (s₂ - s₁) / η) := by
  have hs_pos : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
  have hTa_pos : 0 < T a := zero_lt_one.trans_le (hT1 a ha)
  set E_k := {r : ℝ | r ∈ Ico a b ∧ η * T a ≤ g (r + s₂) - g (r + s₁)}
  have hmeas_le : volume ({r : ℝ | g (r + s₂) - g (r + s₁) > η * T r} ∩ Ico a b) ≤ volume E_k :=
    measure_mono fun r ⟨hgt, hrIco⟩ ↦ ⟨hrIco, by
      nlinarith [hT_mono (mem_Ici.mpr ha) (mem_Ici.mpr (ha.trans hrIco.1)) hrIco.1,
        show η * T r < g (r + s₂) - g (r + s₁) from hgt]⟩
  have hg_shift_int : ∀ s, 0 ≤ s → IntervalIntegrable (fun r : ℝ ↦ g (r + s)) volume a b :=
    fun s _ ↦ MonotoneOn.intervalIntegrable fun x hx y hy hxy ↦ by
      rw [uIcc_of_le hab] at hx hy
      exact hg_mono (mem_Ici.mpr (by linarith [hx.1])) (mem_Ici.mpr (by linarith [hy.1]))
        (by linarith)
  have hg_int₁ := hg_shift_int s₁ hs₁; have hg_int₂ := hg_shift_int s₂ (by linarith)
  have hmarkov : η * T a * (volume E_k).toReal ≤ ∫ r in Ico a b, (g (r + s₂) - g (r + s₁)) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Ico a b))
      (f := fun r ↦ g (r + s₂) - g (r + s₁)) (ae_restrict_of_forall_mem measurableSet_Ico fun r hr ↦
        sub_nonneg.mpr (hg_mono (mem_Ici.mpr (by linarith [hr.1]))
          (mem_Ici.mpr (by linarith [hr.1])) (by linarith)))
      ((hg_int₂.sub hg_int₁).1.congr_set_ae Ico_ae_eq_Ioc) (η * T a)
    have hset : volume.restrict (Ico a b) {r | η * T a ≤ g (r + s₂) - g (r + s₁)} = volume E_k := by
      rw [Measure.restrict_apply' measurableSet_Ico]; congr 1; ext r; simp [E_k, and_comm]
    rwa [Measure.real, hset] at h1
  have hint_eq : ∫ r in Ico a b, (g (r + s₂) - g (r + s₁)) =
      ∫ r in a..b, (g (r + s₂) - g (r + s₁)) := by
    rw [intervalIntegral.integral_of_le hab]; exact setIntegral_congr_set Ico_ae_eq_Ioc
  have hint_le : ∫ r in a..b, (g (r + s₂) - g (r + s₁)) ≤ 2 * C * (s₂ - s₁) * T a := by
    rw [intervalIntegral.integral_sub hg_int₂ hg_int₁,
      intervalIntegral.integral_comp_add_right g s₂, intervalIntegral.integral_comp_add_right g s₁]
    have hg_all : IntervalIntegrable g volume (a + s₁) (b + s₂) :=
      MonotoneOn.intervalIntegrable fun x hx y hy hxy ↦ by
        rw [uIcc_of_le (by linarith)] at hx hy
        exact hg_mono (mem_Ici.mpr (by linarith [hx.1])) (mem_Ici.mpr (by linarith [hy.1])) hxy
    have hsubI : ∀ u v, a + s₁ ≤ u → u ≤ v → v ≤ b + s₂ → IntervalIntegrable g volume u v :=
      fun u v hu huv hv ↦ hg_all.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith)]; exact ⟨hu, huv.trans hv⟩)
        (by rw [uIcc_of_le (by linarith)]; exact ⟨hu.trans huv, hv⟩))
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (hsubI _ (a + s₂) le_rfl (by linarith) (by linarith))
      (hsubI _ _ (by linarith) (by linarith) le_rfl)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (hsubI _ (b + s₁) le_rfl (by linarith) (by linarith))
      (hsubI _ _ (by linarith) (by linarith) le_rfl)
    have hneg : 0 ≤ ∫ r in (a + s₁)..(a + s₂), g r :=
      intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ (hg_bd r (by linarith [hr.1])).1
    have htop : ∫ r in (b + s₁)..(b + s₂), g r ≤ (s₂ - s₁) * g (b + s₂) :=
      (intervalIntegral.integral_mono_on (by linarith : b + s₁ ≤ b + s₂)
        (hsubI _ _ (by linarith) (by linarith) le_rfl) intervalIntegrable_const
        fun r hr ↦ hg_mono (mem_Ici.mpr (by linarith [hr.1]))
          (mem_Ici.mpr (by linarith)) hr.2).trans_eq (by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show b + s₂ - (b + s₁) = s₂ - s₁ by ring, mul_comm])
    have hC0 : 0 ≤ C := by nlinarith [hg_bd a ha]
    nlinarith [mul_le_mul_of_nonneg_left
      ((hg_bd (b + s₂) (by linarith)).2.trans (mul_le_mul_of_nonneg_left hgood hC0)) hs_pos.le]
  have hEk_fin : volume E_k ≠ ⊤ := ((measure_mono fun (_ : ℝ) (h : _ ∈ E_k) ↦ h.1).trans_lt
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
  exact hmeas_le.trans ((ENNReal.ofReal_toReal hEk_fin).symm.trans_le (ENNReal.ofReal_le_ofReal
    ((le_div_iff₀ hη).mpr <| (mul_le_mul_iff_left₀ hTa_pos).mp
      (by linarith [hmarkov.trans (hint_eq.trans_le hint_le)]))))

private lemma logMeasure_subset_Ico_le {S : Set ℝ} {a b : ℝ} (ha : 0 < a) (hS : S ⊆ Ico a b) :
    logMeasure S ≤ ENNReal.ofReal a⁻¹ * volume S := by
  have hS_eq : S = Ico a b ∩ S := (inter_eq_right.mpr hS).symm
  rw [logMeasure_def]
  calc ∫⁻ t in S ∩ Ici 1, ENNReal.ofReal t⁻¹
      ≤ ∫⁻ t in S, ENNReal.ofReal t⁻¹ :=
        lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl
    _ = ∫⁻ t, (Ico a b).indicator (fun t ↦ ENNReal.ofReal t⁻¹) t ∂(volume.restrict S) := by
        conv_lhs => rw [hS_eq]; rw [← Measure.restrict_restrict measurableSet_Ico]
        rw [lintegral_indicator measurableSet_Ico]
    _ ≤ ∫⁻ _, ENNReal.ofReal a⁻¹ ∂(volume.restrict S) := lintegral_mono fun t ↦ by
        by_cases ht : t ∈ Ico a b
        · rw [Set.indicator_of_mem ht]; exact ENNReal.ofReal_le_ofReal (inv_anti₀ ha ht.1)
        · simp [Set.indicator_of_notMem ht]
    _ = ENNReal.ofReal a⁻¹ * volume S := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]

private lemma two_inv_pow_div_two_le (j : ℕ) :
    (2⁻¹ : ℝ) ^ (j / 2) ≤ (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ j := by
  have hpow := pow_le_pow_of_le_one (a := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    (by omega : j ≤ 2 * (j / 2) + 1)
  have hmid : (3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ (j / 2) ≤ (3 / 4 : ℝ) ^ (2 * (j / 2) + 1) := by
    rw [pow_succ', pow_mul]; exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) (j / 2)) (by norm_num)
  linarith

private lemma tsum_ofReal_lt_top_of_summable {u : ℕ → ℝ} (hu_nn : ∀ j, 0 ≤ u j)
    (hu_sum : Summable u) : (∑' j : ℕ, ENNReal.ofReal (u j)) < ⊤ := by
  rw [tsum_eq_iSup_sum]
  refine (iSup_le (a := ENNReal.ofReal (∑' j : ℕ, u j)) fun s ↦ ?_).trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hu_nn j]
  exact ENNReal.ofReal_le_ofReal (hu_sum.sum_le_tsum s fun j _ ↦ hu_nn j)

private lemma exists_dyadic_shell_mem {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    ∃ j : ℕ, r ∈ Ico (r₀ * (2 ^ j : ℝ)) (r₀ * (2 ^ (j + 1) : ℝ)) := by
  classical
  have hex : ∃ n : ℕ, r < r₀ * (2 ^ n : ℝ) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / r₀) one_lt_two
    exact ⟨n, by rw [mul_comm]; exact (div_lt_iff₀ hr₀).mp (by simpa using hn)⟩
  have hk_lt : r < r₀ * (2 ^ Nat.find hex : ℝ) := Nat.find_spec hex
  have hk_ne : Nat.find hex ≠ 0 := fun h0 ↦ by simp [h0] at hk_lt; linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  rw [hj] at hk_lt; exact ⟨j, le_of_not_gt (Nat.find_min hex (hj ▸ Nat.lt_succ_self j)), hk_lt⟩

private lemma shell_bad_card_le {T : ℝ → ℝ} {r₀ s₁ s₂ A σ a_j L_j : ℝ} {K N_j : ℕ}
    (hr₀ : 0 < r₀) (hs_pos : 0 < s₂ - s₁) (hs₂_nn : 0 ≤ s₂)
    (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r)
    (hσ_nn : 0 ≤ σ) (hT_le : ∀ r ≥ r₀, T r ≤ A * r ^ σ) (hKs : s₂ ≤ (K : ℝ) * (s₂ - s₁))
    (j : ℕ) (ha_def : a_j = r₀ * (2 ^ j : ℝ)) (hL_def : L_j = (2 ^ (j / 2) : ℝ) * (s₂ - s₁))
    (hN_le : (N_j : ℝ) ≤ a_j / L_j + 1) :
    let M₁ := 2 + ((2 * (K + 2) + 1 : ℕ) : ℝ) * ((s₂ - s₁) / r₀)
    let B₀ := max (A * (M₁ * r₀) ^ σ) 1; let B₁ := ((K + 2 : ℕ) : ℝ) * (log B₀ / log 2 + σ)
    ((((Finset.range N_j).filter fun k : ℕ ↦
      2 * T (a_j + (k : ℝ) * L_j) < T (a_j + ((k : ℝ) + 1) * L_j + s₂)).card : ℕ) : ℝ) ≤
      B₁ * ((j : ℝ) + 1) := by
  intro M₁ B₀ B₁; have ha_j_r₀ : r₀ ≤ a_j := by
    rw [ha_def]; exact le_mul_of_one_le_right hr₀.le (one_le_pow₀ one_le_two)
  have hL_j_pos : 0 < L_j := by rw [hL_def]; positivity
  have hKL : s₂ ≤ (K : ℝ) * L_j := hKs.trans (by
    rw [hL_def, ← mul_assoc]; exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ one_le_two)) hs_pos.le)
  have hL_le_aj : L_j ≤ ((s₂ - s₁) / r₀) * a_j := by
    rw [hL_def, ha_def]; exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.div_le_self j 2)) hs_pos.le).trans_eq
      (by field_simp [hr₀.ne'])
  have harg_le : a_j + ((N_j + 2 * (K + 2) : ℕ) : ℝ) * L_j ≤ M₁ * a_j := by
    have hNL : (N_j : ℝ) * L_j ≤ a_j + L_j :=
      (mul_le_mul_of_nonneg_right hN_le hL_j_pos.le).trans_eq (by field_simp [hL_j_pos.ne'])
    have hmult := mul_le_mul_of_nonneg_left hL_le_aj (Nat.cast_nonneg (α := ℝ) (2 * (K + 2) + 1))
    push_cast at hmult ⊢; dsimp only [M₁]; push_cast; linarith
  have hB₀_ge : 1 ≤ B₀ := le_max_right _ _; have hB₀_pos : 0 < B₀ := zero_lt_one.trans_le hB₀_ge
  have hr_arg : r₀ ≤ a_j + ((N_j + 2 * (K + 2) : ℕ) : ℝ) * L_j :=
    ha_j_r₀.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL_j_pos.le))
  have hT_arg_le : T (a_j + ((N_j + 2 * (K + 2) : ℕ) : ℝ) * L_j) ≤ B₀ * (2 ^ j : ℝ) ^ σ :=
    (hT_mono (mem_Ici.mpr hr_arg) (mem_Ici.mpr (hr_arg.trans harg_le)) harg_le).trans
      ((hT_le _ (hr_arg.trans harg_le)).trans (by
        rw [ha_def, show M₁ * (r₀ * (2 ^ j : ℝ)) = (M₁ * r₀) * (2 ^ j : ℝ) by ring,
          Real.mul_rpow (mul_nonneg (by positivity) hr₀.le) (by positivity), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hlog_le : log (T (a_j + ((N_j + 2 * (K + 2) : ℕ) : ℝ) * L_j)) ≤
      log B₀ + σ * ((j : ℝ) * log 2) := (log_le_log (zero_lt_one.trans_le (hT1 _ hr_arg))
    hT_arg_le).trans_eq (by rw [log_mul hB₀_pos.ne' (rpow_pos_of_pos (by positivity) _).ne',
      log_rpow (by positivity), log_pow])
  have hdiv := div_le_div_of_nonneg_right
    ((bad_blocks_card_le ha_j_r₀ hL_j_pos hs₂_nn hT_mono hT1 K hKL N_j).trans
      (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _))) (log_pos one_lt_two).le
  rw [mul_div_cancel_right₀ _ (log_pos one_lt_two).ne', mul_div_assoc, add_div,
    show σ * ((j : ℝ) * log 2) / log 2 = σ * (j : ℝ) by
      field_simp [(log_pos one_lt_two).ne']] at hdiv
  have hlin : log B₀ / log 2 + σ * (j : ℝ) ≤ (log B₀ / log 2 + σ) * ((j : ℝ) + 1) := by
    nlinarith [div_nonneg (log_nonneg hB₀_ge) (log_pos one_lt_two).le, Nat.cast_nonneg (α := ℝ) j]
  exact hdiv.trans ((mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg _)).trans_eq
    (by dsimp only [B₁]; ring))

private lemma shell_logMeasure_le {T g : ℝ → ℝ} {r₀ C s₁ s₂ A σ η : ℝ} {K : ℕ}
    (hr₀ : 0 < r₀) (hC : 0 < C) (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r)
    (hσ_nn : 0 ≤ σ) (hT_le : ∀ r ≥ r₀, T r ≤ A * r ^ σ)
    (hg_mono : MonotoneOn g (Ici r₀)) (hg_bd : ∀ r ≥ r₀, 0 ≤ g r ∧ g r ≤ C * T r)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂) (hη : 0 < η) (hKs : s₂ ≤ (K : ℝ) * (s₂ - s₁)) (j : ℕ) :
    let c₀ := 2 * C * (s₂ - s₁) / η; let M₁ := 2 + ((2 * (K + 2) + 1 : ℕ) : ℝ) * ((s₂ - s₁) / r₀)
    let B₀ := max (A * (M₁ * r₀) ^ σ) 1; let B₁ := ((K + 2 : ℕ) : ℝ) * (log B₀ / log 2 + σ)
    let B_tot := 4 / 3 * (B₁ * (s₂ - s₁) / r₀) + (4 / 3 * (c₀ / (s₂ - s₁)) + c₀ / r₀)
    logMeasure ({r : ℝ | r₀ ≤ r ∧ g (r + s₂) - g (r + s₁) > η * T r} ∩
      Ico (r₀ * (2 ^ j : ℝ)) (r₀ * (2 ^ (j + 1) : ℝ))) ≤
      ENNReal.ofReal (B_tot * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j) := by
  intro c₀ M₁ B₀ B₁ B_tot; have hs_pos : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
  have hc₀_nn : 0 ≤ c₀ := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hC.le) hs_pos.le) hη.le
  have hB₁_nn : 0 ≤ B₁ := mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (div_nonneg (log_nonneg (le_max_right _ _)) (log_pos one_lt_two).le) hσ_nn)
  set Eη : Set ℝ := {r : ℝ | r₀ ≤ r ∧ g (r + s₂) - g (r + s₁) > η * T r}
  set a_j : ℝ := r₀ * (2 ^ j : ℝ); set b_j : ℝ := r₀ * (2 ^ (j + 1) : ℝ)
  set L_j : ℝ := (2 ^ (j / 2) : ℝ) * (s₂ - s₁); have ha_j_r₀ : r₀ ≤ a_j := by
    simpa [a_j] using mul_le_mul_of_nonneg_left (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ j) hr₀.le
  have ha_j_pos : 0 < a_j := hr₀.trans_le ha_j_r₀
  have hL_j_pos : 0 < L_j := mul_pos (by positivity) hs_pos
  set N_j : ℕ := Nat.floor (a_j / L_j) + 1; have hN_j_le : (N_j : ℝ) ≤ a_j / L_j + 1 := by
    have hfl := Nat.floor_le (div_nonneg ha_j_pos.le hL_j_pos.le); dsimp only [N_j]; push_cast
    linarith
  have hcov : Eη ∩ Ico a_j b_j ⊆
      ⋃ k ∈ Finset.range N_j, (Eη ∩ Ico (a_j + (k : ℝ) * L_j) (a_j + ((k : ℝ) + 1) * L_j)) := by
    intro r ⟨hrE, hrIco⟩
    have hsub_lt : r - a_j < a_j := by
      have : b_j = 2 * a_j := by dsimp only [a_j, b_j]; rw [pow_succ']; ring
      linarith [hrIco.2]
    refine mem_iUnion₂.mpr ⟨Nat.floor ((r - a_j) / L_j), Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right hsub_lt.le hL_j_pos.le))), hrE,
      by linarith [(le_div_iff₀ hL_j_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hrIco.1)
        hL_j_pos.le))],
      by linarith [(div_lt_iff₀ hL_j_pos).mp (Nat.lt_floor_add_one ((r - a_j) / L_j))]⟩
  let bad : ℕ → Prop := fun k ↦ 2 * T (a_j + (k : ℝ) * L_j) < T (a_j + ((k : ℝ) + 1) * L_j + s₂)
  classical
  have hterm_le : ∀ k ∈ Finset.range N_j,
      volume (Eη ∩ Ico (a_j + (k : ℝ) * L_j) (a_j + ((k : ℝ) + 1) * L_j)) ≤
        if bad k then ENNReal.ofReal L_j else ENNReal.ofReal c₀ := fun k _ ↦ by
    by_cases hb : bad k
    · rw [ite_eq_left hb]; exact (measure_mono inter_subset_right).trans (by
        rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl))
    · rw [ite_eq_right hb]
      have hsub : Eη ∩ Ico (a_j + (k : ℝ) * L_j) (a_j + ((k : ℝ) + 1) * L_j) ⊆
          {r : ℝ | g (r + s₂) - g (r + s₁) > η * T r} ∩
            Ico (a_j + (k : ℝ) * L_j) (a_j + ((k : ℝ) + 1) * L_j) := fun _ hr ↦ ⟨hr.1.2, hr.2⟩
      exact (measure_mono hsub).trans (good_block_bad_set_measure_le
        (ha_j_r₀.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
        (by linarith) hs₁ hs₁₂ hη hT_mono hT1 hg_mono hg_bd (le_of_not_gt hb))
  have hvol_le : volume (Eη ∩ Ico a_j b_j) ≤
      ENNReal.ofReal ((((Finset.range N_j).filter bad).card : ℝ) * L_j + (N_j : ℝ) * c₀) :=
    calc volume (Eη ∩ Ico a_j b_j)
        ≤ ∑ k ∈ Finset.range N_j,
            volume (Eη ∩ Ico (a_j + (k : ℝ) * L_j) (a_j + ((k : ℝ) + 1) * L_j)) :=
          (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ k ∈ Finset.range N_j, (if bad k then ENNReal.ofReal L_j else ENNReal.ofReal c₀) :=
          Finset.sum_le_sum hterm_le
      _ ≤ (∑ _ ∈ (Finset.range N_j).filter bad, ENNReal.ofReal L_j) +
            (∑ _ ∈ Finset.range N_j, ENNReal.ofReal c₀) := by
          rw [Finset.sum_ite]; gcongr; exact Finset.filter_subset _ _
      _ = ENNReal.ofReal ((((Finset.range N_j).filter bad).card : ℝ) * L_j + (N_j : ℝ) * c₀) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hbad_card := shell_bad_card_le hr₀ hs_pos (by linarith) hT_mono hT1 hσ_nn hT_le hKs
    j rfl rfl hN_j_le
  have hpow_div : (2 ^ (j / 2) : ℝ) / (2 ^ j : ℝ) ≤ (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ j := by
    have hpow_eq : (2 : ℝ) ^ j = (2 : ℝ) ^ (j / 2) * (2 : ℝ) ^ (j - j / 2) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self j 2)]
    rw [show (2 ^ (j / 2) : ℝ) / (2 ^ j : ℝ) = (2⁻¹ : ℝ) ^ (j - j / 2) by
      rw [hpow_eq, inv_pow]; field_simp]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega : j / 2 ≤ j - j / 2)).trans (two_inv_pow_div_two_le j)
  have hbad_div : (((Finset.range N_j).filter bad).card : ℝ) * L_j / a_j ≤
      (4 / 3 * (B₁ * (s₂ - s₁) / r₀)) * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j :=
    calc (((Finset.range N_j).filter bad).card : ℝ) * L_j / a_j
        ≤ (B₁ * ((j : ℝ) + 1)) * L_j / a_j := by gcongr
      _ = (B₁ * (s₂ - s₁) / r₀) * ((j : ℝ) + 1) * ((2 ^ (j / 2) : ℝ) / (2 ^ j : ℝ)) := by
          dsimp only [a_j, L_j]; field_simp [hr₀.ne']
      _ ≤ (B₁ * (s₂ - s₁) / r₀) * ((j : ℝ) + 1) * ((4 / 3 : ℝ) * (3 / 4 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hpow_div
            (mul_nonneg (div_nonneg (mul_nonneg hB₁_nn hs_pos.le) hr₀.le) (by positivity))
      _ = (4 / 3 * (B₁ * (s₂ - s₁) / r₀)) * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j := by ring
  have hgood_div : (N_j : ℝ) * c₀ / a_j ≤
      (4 / 3 * (c₀ / (s₂ - s₁)) + c₀ / r₀) * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j := by
    have h1 : (N_j : ℝ) * c₀ / a_j ≤ c₀ / L_j + c₀ / a_j :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN_j_le hc₀_nn)
        ha_j_pos.le).trans_eq (by field_simp [ha_j_pos.ne', hL_j_pos.ne'])
    have h2 : c₀ / L_j ≤ (4 / 3 * (c₀ / (s₂ - s₁))) * (3 / 4 : ℝ) ^ j :=
      ((mul_le_mul_of_nonneg_left (two_inv_pow_div_two_le j) (div_nonneg hc₀_nn hs_pos.le)).trans_eq
        (by ring)).trans_eq' (by dsimp only [L_j]; rw [inv_pow]; field_simp [hs_pos.ne'])
    have h3 : c₀ / a_j ≤ (c₀ / r₀) * (3 / 4 : ℝ) ^ j := by
      rw [show c₀ / a_j = (c₀ / r₀) * (2⁻¹ : ℝ) ^ j by
        dsimp only [a_j]; rw [inv_pow]; field_simp [hr₀.ne']]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
        (div_nonneg hc₀_nn hr₀.le)
    exact (by linarith : (N_j : ℝ) * c₀ / a_j ≤
      (4 / 3 * (c₀ / (s₂ - s₁)) + c₀ / r₀) * (3 / 4 : ℝ) ^ j).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
        (pow_nonneg (by norm_num) j) (by linarith [Nat.cast_nonneg (α := ℝ) j])) (by positivity))
  have htot_div : ((((Finset.range N_j).filter bad).card : ℝ) * L_j + (N_j : ℝ) * c₀) / a_j ≤
      B_tot * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j := by rw [add_div]; dsimp only [B_tot]; linarith
  exact ((logMeasure_subset_Ico_le ha_j_pos inter_subset_right).trans
    (mul_le_mul_right hvol_le _)).trans (by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha_j_pos.le), inv_mul_eq_div]
      exact ENNReal.ofReal_le_ofReal htot_div)

/-- **Finite-order dyadic-shell block lemma**: if `T, g : ℝ → ℝ` are monotone on `[r₀, ∞)` with
`0 < r₀`, `1 ≤ T r`, `0 ≤ g r ≤ C * T r` (`0 < C`), and polynomial growth `T r ≤ A * r ^ σ` on
`[r₀, ∞)` (`σ ≥ 0`), then for `0 ≤ s₁ < s₂`, there exists `E ⊆ ℝ` of finite logarithmic measure
such that for every `ε > 0`, eventually `g (r + s₂) - g (r + s₁) ≤ ε * T r` for `r ∉ E`. -/
theorem monotone_shift_sub_hasFiniteLogMeasure {T g : ℝ → ℝ} {r₀ C s₁ s₂ : ℝ}
    (hr₀ : 0 < r₀) (hC : 0 < C)
    (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r)
    (hT_ord : ∃ A > 0, ∃ σ : ℝ, 0 ≤ σ ∧ ∀ r ≥ r₀, T r ≤ A * r ^ σ)
    (hg_mono : MonotoneOn g (Ici r₀)) (hg_bd : ∀ r ≥ r₀, 0 ≤ g r ∧ g r ≤ C * T r)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → g (r + s₂) - g (r + s₁) ≤ ε * T r := by
  obtain ⟨A, _, σ, hσ_nn, hT_le⟩ := hT_ord; have hs_pos : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
  have hfixed : ∀ η : ℝ, 0 < η →
      HasFiniteLogMeasure {r : ℝ | r₀ ≤ r ∧ g (r + s₂) - g (r + s₁) > η * T r} := fun η hη ↦ by
    set Eη : Set ℝ := {r : ℝ | r₀ ≤ r ∧ g (r + s₂) - g (r + s₁) > η * T r}
    obtain ⟨K, hK⟩ := exists_nat_ge (s₂ / (s₂ - s₁))
    have hKs : s₂ ≤ (K : ℝ) * (s₂ - s₁) := (div_le_iff₀ hs_pos).mp hK
    set c₀ := 2 * C * (s₂ - s₁) / η
    have hc₀_nn : 0 ≤ c₀ := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hC.le) hs_pos.le) hη.le
    set M₁ := 2 + ((2 * (K + 2) + 1 : ℕ) : ℝ) * ((s₂ - s₁) / r₀)
    set B₀ := max (A * (M₁ * r₀) ^ σ) 1; set B₁ := ((K + 2 : ℕ) : ℝ) * (log B₀ / log 2 + σ)
    have hB₁_nn : 0 ≤ B₁ := mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (div_nonneg (log_nonneg (le_max_right _ _)) (log_pos one_lt_two).le) hσ_nn)
    set B_tot := 4 / 3 * (B₁ * (s₂ - s₁) / r₀) + (4 / 3 * (c₀ / (s₂ - s₁)) + c₀ / r₀)
    have hE_cov : Eη ⊆ ⋃ j : ℕ, (Eη ∩ Ico (r₀ * (2 ^ j : ℝ)) (r₀ * (2 ^ (j + 1) : ℝ))) :=
      fun r hr ↦ let ⟨j, hj⟩ := exists_dyadic_shell_mem hr₀ hr.1; mem_iUnion.mpr ⟨j, hr, hj⟩
    have hsum1 : Summable (fun j : ℕ ↦ (j : ℝ) * (3 / 4 : ℝ) ^ j) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(3 / 4 : ℝ)‖ < 1)
    have hsum : Summable (fun j : ℕ ↦ B_tot * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j) := by
      rw [show (fun j : ℕ ↦ B_tot * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j) =
          fun j : ℕ ↦ B_tot * ((j : ℝ) * (3 / 4 : ℝ) ^ j + (3 / 4 : ℝ) ^ j) from
        funext fun _ ↦ by ring]
      exact (hsum1.add (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left B_tot
    rw [hasFiniteLogMeasure_def]
    exact (logMeasure_mono hE_cov).trans_lt ((logMeasure_iUnion_le _).trans_lt
      ((tsum_le_tsum fun j ↦ shell_logMeasure_le hr₀ hC hT_mono hT1 hσ_nn hT_le hg_mono hg_bd
        hs₁ hs₁₂ hη hKs j).trans_lt (tsum_ofReal_lt_top_of_summable (fun j ↦ by positivity) hsum)))
  obtain ⟨E', hE'_fin, hE'_diag⟩ := exists_hasFiniteLogMeasure_diagonal
    (fun n : ℕ ↦ {r : ℝ | r₀ ≤ r ∧ g (r + s₂) - g (r + s₁) > (1 / ((n : ℝ) + 1)) * T r})
    fun n ↦ hfixed (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨E', hE'_fin, fun ε hε ↦ ?_⟩; obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hinv_le : 1 / ((n : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; nlinarith [(div_lt_iff₀ hε).mp hn]
  obtain ⟨R₀, hR₀⟩ := hE'_diag n; filter_upwards [eventually_ge_atTop (max r₀ R₀)] with r hr hrE'
  have hr_r₀ : r₀ ≤ r := (le_max_left r₀ R₀).trans hr
  have hle : g (r + s₂) - g (r + s₁) ≤ (1 / ((n : ℝ) + 1)) * T r := by
    by_contra! hgt; exact hrE' (hR₀ r ((le_max_right r₀ R₀).trans hr) ⟨hr_r₀, hgt⟩)
  exact hle.trans (mul_le_mul_of_nonneg_right hinv_le (zero_le_one.trans (hT1 r hr_r₀)))

/-- Big-O growth version of `monotone_shift_sub_hasFiniteLogMeasure`: if `T =O[atTop] (· ^ σ)`
for some `σ : ℝ`, the same finite-logarithmic-measure shift bound holds. -/
theorem monotone_shift_sub_hasFiniteLogMeasure_of_isBigO {T g : ℝ → ℝ} {r₀ C s₁ s₂ σ : ℝ}
    (hr₀ : 0 < r₀) (hC : 0 < C)
    (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r)
    (hT_ord : T =O[atTop] fun r : ℝ ↦ r ^ σ)
    (hg_mono : MonotoneOn g (Ici r₀)) (hg_bd : ∀ r ≥ r₀, 0 ≤ g r ∧ g r ≤ C * T r)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → g (r + s₂) - g (r + s₁) ≤ ε * T r := by
  set σ' : ℝ := max σ 0; have hσ'_nn : 0 ≤ σ' := le_max_right σ 0
  obtain ⟨A₀, hA₀_pos, hA₀⟩ := hT_ord.exists_pos; obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hA₀.bound
  set R := max (max r₀ R₁) 1; have hRr₀ : r₀ ≤ R := (le_max_left r₀ R₁).trans (le_max_left _ 1)
  have hRR₁ : R₁ ≤ R := (le_max_right r₀ R₁).trans (le_max_left _ 1)
  have hR1 : 1 ≤ R := le_max_right _ 1; have hT_R : T R ≤ A₀ * R ^ σ' := by
    have hb := hR₁ R hRR₁
    rw [Real.norm_of_nonneg (zero_le_one.trans (hT1 R hRr₀)),
      Real.norm_of_nonneg (rpow_nonneg (zero_lt_one.trans_le hR1).le σ)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hR1 (le_max_left σ 0)) hA₀_pos.le)
  set A := max A₀ (A₀ * R ^ σ' / r₀ ^ σ'); have hA_pos : 0 < A := hA₀_pos.trans_le (le_max_left _ _)
  refine monotone_shift_sub_hasFiniteLogMeasure hr₀ hC hT_mono hT1
    ⟨A, hA_pos, σ', hσ'_nn, fun r hr ↦ ?_⟩ hg_mono hg_bd hs₁ hs₁₂
  rcases le_or_gt R r with hRr | hrR
  · have hb := hR₁ r (hRR₁.trans hRr)
    rw [Real.norm_of_nonneg (zero_le_one.trans (hT1 r hr)),
      Real.norm_of_nonneg (rpow_nonneg (hr₀.trans_le hr).le σ)] at hb
    exact hb.trans (mul_le_mul (le_max_left _ _)
      (rpow_le_rpow_of_exponent_le (hR1.trans hRr) (le_max_left σ 0))
      (rpow_nonneg (hr₀.trans_le hr).le σ) hA_pos.le)
  · have hr₀_pow : 0 < r₀ ^ σ' := rpow_pos_of_pos hr₀ σ'
    calc T r ≤ T R := hT_mono hr hRr₀ hrR.le
      _ ≤ A₀ * R ^ σ' := hT_R
      _ = (A₀ * R ^ σ' / r₀ ^ σ') * r₀ ^ σ' := by field_simp [hr₀_pow.ne']
      _ ≤ A * r ^ σ' := mul_le_mul (le_max_right _ _) (rpow_le_rpow hr₀.le hr hσ'_nn)
          (rpow_nonneg hr₀.le σ') hA_pos.le

end FiniteOrderBlocks

/-! ### Section 2: Counting and Characteristic Shift Invariance -/

section ShiftMonotoneCorollaries

private lemma shift_sub_hasFiniteLogMeasure_of_monotone_le {f : ℂ → ℂ} {g : ℝ → ℝ}
    (hf_tr : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f) {C s₁ s₂ : ℝ} (hC : 0 < C)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hg_mono : MonotoneOn g (Ioi 0))
    (hg_bd : ∀ᶠ r : ℝ in atTop, 0 ≤ g r ∧ g r ≤ C * characteristic f ⊤ r) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → |g (r + s₂) - g (r + s₁)| ≤ ε * characteristic f ⊤ r := by
  rcases hs₁₂.eq_or_lt with rfl | hs_lt
  · exact ⟨∅, hasFiniteLogMeasure_empty, fun ε hε ↦ (eventually_ge_atTop (1 : ℝ)).mono fun r hr _ ↦
      by simpa using mul_nonneg hε.le (characteristic_nonneg hr)⟩
  · obtain ⟨σ, _, hσ⟩ := (isFiniteNevanlinnaOrder_def f).mp hf_ord; obtain ⟨r₁, hr₁⟩ :=
      eventually_atTop.mp (hf_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop 1)
    obtain ⟨r₂, hr₂⟩ := eventually_atTop.mp hg_bd
    set R₀ := max (max r₁ r₂) 1; have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_right _ 1)
    have hg_mono' : MonotoneOn g (Ici R₀) := hg_mono.mono fun r hr ↦ hR₀_pos.trans_le hr
    obtain ⟨E, hE, hbound⟩ := monotone_shift_sub_hasFiniteLogMeasure_of_isBigO hR₀_pos hC
      ((characteristic_monotoneOn hf_tr.meromorphic).mono fun r hr ↦ hR₀_pos.trans_le hr)
      (fun r hr ↦ hr₁ r ((le_max_left r₁ r₂).trans ((le_max_left _ 1).trans hr)))
      (hσ (σ + 1) (by linarith)) hg_mono'
      (fun r hr ↦ hr₂ r ((le_max_right r₁ r₂).trans ((le_max_left _ 1).trans hr))) hs₁ hs_lt
    refine ⟨E, hE, fun ε hε ↦ ?_⟩
    filter_upwards [eventually_ge_atTop R₀, hbound ε hε] with r hr hle hrE
    rw [abs_of_nonneg (sub_nonneg.mpr (hg_mono' (mem_Ici.mpr (by linarith))
      (mem_Ici.mpr (by linarith)) (by linarith)))]; exact hle hrE

/-- For a transcendental meromorphic function `f` of finite Nevanlinna order and `s ≥ 0`,
`characteristic f ⊤ (r + s) - characteristic f ⊤ r` is bounded by `ε * characteristic f ⊤ r`
eventually outside a set `E` of finite logarithmic measure for every `ε > 0`. -/
theorem characteristic_shift_sub_hasFiniteLogMeasure_of_nonneg {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f) {s : ℝ} (hs : 0 ≤ s) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E →
        |characteristic f ⊤ (r + s) - characteristic f ⊤ r| ≤ ε * characteristic f ⊤ r := by
  simpa using shift_sub_hasFiniteLogMeasure_of_monotone_le hf_tr hf_ord zero_lt_one le_rfl hs
    (characteristic_monotoneOn hf_tr.meromorphic)
    ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ⟨characteristic_nonneg hr, by linarith⟩)

/-- For a transcendental meromorphic function `f` of finite Nevanlinna order and `0 ≤ s₁ ≤ s₂`,
`logCounting f ⊤ (r + s₂) - logCounting f ⊤ (r + s₁)` is bounded by `ε * characteristic f ⊤ r`
eventually outside a set `E` of finite logarithmic measure for every `ε > 0`. -/
theorem logCounting_top_shift_sub_hasFiniteLogMeasure_of_le {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E →
        |logCounting f ⊤ (r + s₂) - logCounting f ⊤ (r + s₁)| ≤ ε * characteristic f ⊤ r :=
  shift_sub_hasFiniteLogMeasure_of_monotone_le hf_tr hf_ord zero_lt_one hs₁ hs₁₂
    logCounting_monotoneOn ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦
      ⟨logCounting_nonneg hr, by
        have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
        change logCounting f ⊤ r ≤ 1 * (proximity f ⊤ r + logCounting f ⊤ r); linarith⟩)

/-- For a transcendental meromorphic function `f` of finite Nevanlinna order and `0 ≤ s₁ ≤ s₂`,
`logCounting f 0 (r + s₂) - logCounting f 0 (r + s₁)` is bounded by `ε * characteristic f ⊤ r`
eventually outside a set `E` of finite logarithmic measure for every `ε > 0`. -/
theorem logCounting_zero_shift_sub_hasFiniteLogMeasure_of_le {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E →
        |logCounting f 0 (r + s₂) - logCounting f 0 (r + s₁)| ≤ ε * characteristic f ⊤ r := by
  set K := max |log ‖f 0‖| |log ‖meromorphicTrailingCoeffAt f 0‖|
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
  refine shift_sub_hasFiniteLogMeasure_of_monotone_le hf_tr hf_ord (by linarith : 0 < 1 + K) hs₁
    hs₁₂ logCounting_monotoneOn ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hf_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop 1] with r hr1 hT1
  refine ⟨logCounting_nonneg hr1, ?_⟩
  have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hf_tr.meromorphic (R := r))).1
  have hN0 : logCounting f 0 r ≤ characteristic f⁻¹ ⊤ r := by
    have hm : 0 ≤ proximity f⁻¹ ⊤ r := proximity_nonneg (f := f⁻¹) (a := ⊤) r
    rw [← logCounting_inv]
    change logCounting f⁻¹ ⊤ r ≤ proximity f⁻¹ ⊤ r + logCounting f⁻¹ ⊤ r; linarith
  nlinarith

end ShiftMonotoneCorollaries

/-! ### Section 3: Chiang–Feng Difference Lemma and Shift Invariance -/

section ChiangFeng

private lemma eventually_const_le_mul_characteristic {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) {A δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in atTop, A ≤ δ * characteristic f ⊤ r := by
  filter_upwards [hf_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop (|A| / δ)] with r hr
  have h1 : A ≤ |A| := le_abs_self A; have h2 : |A| = δ * (|A| / δ) := by field_simp [hδ.ne']
  nlinarith

private lemma eventually_le_mul_characteristic_hasFiniteLogMeasure {f : ℂ → ℂ} {Q : ℝ → ℝ}
    (hlevels : ∀ k : ℕ, ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ᶠ r : ℝ in atTop, r ∉ E → Q r ≤ (1 / ((k : ℝ) + 1)) * characteristic f ⊤ r) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → Q r ≤ ε * characteristic f ⊤ r := by
  choose E hE_fin hE_bd using hlevels; obtain ⟨E', hE'_fin, hE'_diag⟩ :=
    exists_hasFiniteLogMeasure_diagonal E hE_fin
  refine ⟨E', hE'_fin, fun ε hε ↦ ?_⟩; obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hinv_le : 1 / ((k : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; nlinarith [(div_lt_iff₀ hε).mp hk]
  obtain ⟨R₀, hR₀⟩ := hE'_diag k
  filter_upwards [eventually_ge_atTop (max 1 R₀), hE_bd k] with r hr hr_bd hrE'
  exact (hr_bd fun hmem ↦ hrE' (hR₀ r ((le_max_right 1 R₀).trans hr) hmem)).trans
    (mul_le_mul_of_nonneg_right hinv_le (characteristic_nonneg ((le_max_left 1 R₀).trans hr)))

private lemma unintegratedCounting_le_logCounting_step {f : ℂ → ℂ} {r R L : ℝ} (hr_pos : 0 < r)
    (hrL : r + L < R) (hR_lt : R < r + L + 1) (hR_pos : 0 < R) (hL_pos : 0 < L)
    (a : WithTop ℂ) (ha : a = ⊤ ∨ a = 0) :
    unintegratedCounting (if a = ⊤ then f else f⁻¹) R ≤
      ((R + L) / L) * (logCounting f a (r + 2 * L + 1) - logCounting f a (r + L)) := by
  have h1 := unintegratedCounting_le_mul_logCounting_sub (if a = ⊤ then f else f⁻¹)
    hR_pos (by linarith : R < R + L)
  rw [add_sub_cancel_left] at h1
  rw [show logCounting (if a = ⊤ then f else f⁻¹) ⊤ = logCounting f a from by
    rcases ha with rfl | rfl <;> simp [logCounting_inv]] at h1
  have hmono1 : logCounting f a (R + L) ≤ logCounting f a (r + 2 * L + 1) :=
    logCounting_monotoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) (by linarith)
  have hmono2 : logCounting f a (r + L) ≤ logCounting f a R :=
    logCounting_monotoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hR_pos) hrL.le
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma proximity_shift_div_le_of_step {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ)
    {L r : ℝ} (hL : ‖c‖ < L) (hr : max 1 (2 * L + 1) ≤ r) :
    proximity (fun z ↦ f (z + c) / f z) ⊤ r ≤
      (2 * ‖c‖ / (L - ‖c‖)) *
        (2 * characteristic f ⊤ r +
          2 * (characteristic f ⊤ (r + L + 1) - characteristic f ⊤ r) +
          max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) +
      (2 * (L + 1 + ‖c‖) / L) *
        ((logCounting f ⊤ (r + 2 * L + 1) - logCounting f ⊤ (r + L)) +
          (logCounting f 0 (r + 2 * L + 1) - logCounting f 0 (r + L))) := by
  have hL_pos : 0 < L := (norm_nonneg c).trans_lt hL
  have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hr_2L : 2 * L + 1 ≤ r := (le_max_right _ _).trans hr
  obtain ⟨R, hR_Ioo, hR_sph⟩ := exists_radius_no_divisor_on_sphere hf
    (by linarith : 0 < r + L) (by linarith : r + L < r + L + 1)
  have hR_gt := hR_Ioo.1; have hR_lt := hR_Ioo.2; have hR_pos : 0 < R := by linarith
  have hbase := proximity_shift_div_le hf hr_pos (by linarith) hR_sph
  set K := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hprox_top : proximity f ⊤ R ≤ characteristic f ⊤ R := by
    have hN : 0 ≤ logCounting f ⊤ R := logCounting_nonneg (by linarith)
    change proximity f ⊤ R ≤ proximity f ⊤ R + logCounting f ⊤ R; linarith
  have hprox_zero : proximity f 0 R ≤ characteristic f ⊤ R + K := by
    have hN : 0 ≤ logCounting f⁻¹ ⊤ R := logCounting_nonneg (by linarith)
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := R))).1
    rw [← proximity_inv]; have h1 : proximity f⁻¹ ⊤ R ≤ characteristic f⁻¹ ⊤ R := by
      change proximity f⁻¹ ⊤ R ≤ proximity f⁻¹ ⊤ R + logCounting f⁻¹ ⊤ R; linarith
    linarith
  have hT_mono := characteristic_monotoneOn hf (mem_Ioi.mpr hR_pos)
    (mem_Ioi.mpr (by linarith : 0 < r + L + 1)) hR_lt.le
  have hterm1 : (2 * ‖c‖ / (R - r - ‖c‖)) * (proximity f ⊤ R + proximity f 0 R) ≤
      (2 * ‖c‖ / (L - ‖c‖)) * (2 * characteristic f ⊤ r +
        2 * (characteristic f ⊤ (r + L + 1) - characteristic f ⊤ r) + K) :=
    mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)) (by linarith)
      (add_nonneg (proximity_nonneg (f := f) (a := ⊤) R) (proximity_nonneg (f := f) (a := 0) R))
      (div_nonneg (by positivity) (by linarith))
  have hn_top := unintegratedCounting_le_logCounting_step (f := f) hr_pos hR_gt hR_lt hR_pos hL_pos
    ⊤ (Or.inl rfl)
  have hn_zero := unintegratedCounting_le_logCounting_step (f := f) hr_pos hR_gt hR_lt hR_pos hL_pos
    0 (Or.inr rfl)
  simp only [↓reduceIte, show (0 : WithTop ℂ) ≠ ⊤ from by simp] at hn_top hn_zero
  have hcoeff2 : ((R - r + ‖c‖) / r) * ((R + L) / L) ≤ 2 * (L + 1 + ‖c‖) / L := by
    have hfrac1 : (R + L) / r ≤ 2 := by rw [div_le_iff₀ hr_pos]; linarith
    rw [show ((R - r + ‖c‖) / r) * ((R + L) / L) = ((R + L) / r) * ((R - r + ‖c‖) / L) by
      field_simp [hr_pos.ne', hL_pos.ne']]
    exact (mul_le_mul hfrac1
      (div_le_div_of_nonneg_right (show R - r + ‖c‖ ≤ L + 1 + ‖c‖ by linarith) hL_pos.le)
      (div_nonneg (by linarith [norm_nonneg c]) hL_pos.le) zero_le_two).trans_eq (by ring)
  set D := (logCounting f ⊤ (r + 2 * L + 1) - logCounting f ⊤ (r + L)) +
    (logCounting f 0 (r + 2 * L + 1) - logCounting f 0 (r + L))
  have hdiff_nn : 0 ≤ D := add_nonneg
    (sub_nonneg.mpr (logCounting_monotoneOn (mem_Ioi.mpr (by linarith))
      (mem_Ioi.mpr (by linarith)) (by linarith)))
    (sub_nonneg.mpr (logCounting_monotoneOn (mem_Ioi.mpr (by linarith))
      (mem_Ioi.mpr (by linarith)) (by linarith)))
  have hterm2 : ((R - r + ‖c‖) / r) * (unintegratedCounting f R + unintegratedCounting f⁻¹ R) ≤
      (2 * (L + 1 + ‖c‖) / L) * D :=
    ((mul_le_mul_of_nonneg_left (show unintegratedCounting f R + unintegratedCounting f⁻¹ R ≤
          ((R + L) / L) * D by dsimp only [D]; linarith)
        (div_nonneg (by linarith [norm_nonneg c]) hr_pos.le)).trans_eq
      (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right hcoeff2 hdiff_nn)
  linarith

/-- **Chiang–Feng Difference Lemma**: for every transcendental meromorphic function `f : ℂ → ℂ` of
finite Nevanlinna order and every complex shift `c : ℂ`, there exists a set `E ⊆ ℝ` of finite
logarithmic measure such that for every `ε > 0`, eventually `m(r, f(· + c) / f) ≤ ε * T(r, f)`
for all `r ∉ E`. -/
theorem proximity_shift_div_hasFiniteLogMeasure {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f) (c : ℂ) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E →
        proximity (fun z ↦ f (z + c) / f z) ⊤ r ≤ ε * characteristic f ⊤ r := by
  refine eventually_le_mul_characteristic_hasFiniteLogMeasure fun k ↦ ?_
  set L : ℝ := ‖c‖ + 8 * ((k : ℝ) + 1) * (‖c‖ + 1); have hL_gt : ‖c‖ < L := by
    have hpos : (0 : ℝ) < 8 * ((k : ℝ) + 1) * (‖c‖ + 1) := by positivity
    dsimp [L]; linarith
  have hL_pos : 0 < L := (norm_nonneg c).trans_lt hL_gt
  set K := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  set a₁ : ℝ := 2 * ‖c‖ / (L - ‖c‖); set a₂ : ℝ := 2 * (L + 1 + ‖c‖) / L
  have ha₁_nn : 0 ≤ a₁ := by positivity
  have ha₂_pos : 0 < a₂ := by positivity
  have h2a₁_le : 2 * a₁ ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    dsimp only [a₁]; rw [show L - ‖c‖ = 8 * ((k : ℝ) + 1) * (‖c‖ + 1) by dsimp [L]; ring,
      mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg c]
  have h2a₁_le_one : 2 * a₁ ≤ 1 := h2a₁_le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  obtain ⟨E₁, hE₁_fin, hE₁⟩ := characteristic_shift_sub_hasFiniteLogMeasure_of_nonneg
    hf_tr hf_ord (s := L + 1) (by linarith)
  obtain ⟨E₂, hE₂_fin, hE₂⟩ := logCounting_top_shift_sub_hasFiniteLogMeasure_of_le
    hf_tr hf_ord (s₁ := L) (s₂ := 2 * L + 1) hL_pos.le (by linarith)
  obtain ⟨E₃, hE₃_fin, hE₃⟩ := logCounting_zero_shift_sub_hasFiniteLogMeasure_of_le
    hf_tr hf_ord (s₁ := L) (s₂ := 2 * L + 1) hL_pos.le (by linarith)
  set δ : ℝ := 1 / (8 * ((k : ℝ) + 1)); have hδ_pos : 0 < δ := by positivity
  refine ⟨E₁ ∪ (E₂ ∪ E₃),
    hasFiniteLogMeasure_union hE₁_fin (hasFiniteLogMeasure_union hE₂_fin hE₃_fin), ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2 * L + 1)), hE₁ δ hδ_pos,
    hE₂ (δ / a₂) (div_pos hδ_pos ha₂_pos), hE₃ (δ / a₂) (div_pos hδ_pos ha₂_pos),
    eventually_const_le_mul_characteristic hf_tr (A := a₁ * K) hδ_pos]
    with r hr h1 h2 h3 hK hrE
  have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hT_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg ((le_max_left _ _).trans hr)
  have hstep := proximity_shift_div_le_of_step hf_tr.meromorphic c hL_gt hr
  rw [show r + L + 1 = r + (L + 1) by ring, show r + 2 * L + 1 = r + (2 * L + 1) by ring] at hstep
  have hchar_nn : 0 ≤ characteristic f ⊤ (r + (L + 1)) - characteristic f ⊤ r :=
    sub_nonneg.mpr (characteristic_monotoneOn hf_tr.meromorphic (mem_Ioi.mpr hr_pos)
      (mem_Ioi.mpr (by linarith)) (by linarith))
  have hc₁ : 2 * a₁ * (characteristic f ⊤ (r + (L + 1)) - characteristic f ⊤ r) ≤
      δ * characteristic f ⊤ r := (mul_le_mul h2a₁_le_one
    ((le_abs_self _).trans (h1 fun h ↦ hrE (Or.inl h))) hchar_nn zero_le_one).trans_eq (one_mul _)
  have hc₂ : a₂ * (logCounting f ⊤ (r + (2 * L + 1)) - logCounting f ⊤ (r + L)) ≤
      δ * characteristic f ⊤ r := (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (h2 fun h ↦ hrE (Or.inr (Or.inl h)))) ha₂_pos.le).trans_eq
    (by field_simp [ha₂_pos.ne'])
  have hc₃ : a₂ * (logCounting f 0 (r + (2 * L + 1)) - logCounting f 0 (r + L)) ≤
      δ * characteristic f ⊤ r := (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (h3 fun h ↦ hrE (Or.inr (Or.inr h)))) ha₂_pos.le).trans_eq
    (by field_simp [ha₂_pos.ne'])
  have hlead := mul_le_mul_of_nonneg_right h2a₁_le hT_nn
  exact (hstep.trans_eq (by ring)).trans ((by linarith :
    2 * a₁ * characteristic f ⊤ r +
      2 * a₁ * (characteristic f ⊤ (r + (L + 1)) - characteristic f ⊤ r) + a₁ * K +
      a₂ * (logCounting f ⊤ (r + (2 * L + 1)) - logCounting f ⊤ (r + L)) +
      a₂ * (logCounting f 0 (r + (2 * L + 1)) - logCounting f 0 (r + L)) ≤
    (1 / (2 * ((k : ℝ) + 1)) + 4 * δ) * characteristic f ⊤ r).trans_eq (by
      rw [show 1 / (2 * ((k : ℝ) + 1)) + 4 * δ = 1 / ((k : ℝ) + 1) by
        dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1)]; ring]))

private lemma isTranscendental_inv {f : ℂ → ℂ} (hf_tr : IsTranscendental f) :
    IsTranscendental f⁻¹ := by
  set K := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hhalf : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ r / 2 ≤ characteristic f⁻¹ ⊤ r := by
    filter_upwards [hf_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * K + 2)] with
      r hr
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf_tr.meromorphic (R := r))).2]
  rw [isTranscendental_def]
  refine ⟨hf_tr.meromorphic.inv, by filter_upwards [hf_tr.2.1, hhalf] with r hT hle; linarith,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hf_tr.2.2.const_mul 2)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ), hf_tr.2.1, hhalf] with r hr1 hT hle
          exact div_nonneg (Real.log_nonneg hr1) (by linarith)) ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hf_tr.2.1, hhalf] with r hr1 hT hle
  exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by linarith) hle).trans_eq
    (by field_simp [hT.ne'])

/-- For every transcendental meromorphic function `f : ℂ → ℂ` of finite Nevanlinna order and
every complex shift `c : ℂ`, there exists `E ⊆ ℝ` of finite logarithmic measure such that for
every `ε > 0`, eventually `m(r, f / f(· + c)) ≤ ε * T(r, f)` for all `r ∉ E`. -/
theorem proximity_div_shift_hasFiniteLogMeasure {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f) (c : ℂ) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E →
        proximity (fun z ↦ f z / f (z + c)) ⊤ r ≤ ε * characteristic f ⊤ r := by
  have hf_inv_ord : IsFiniteNevanlinnaOrder f⁻¹ := nevanlinnaOrder_lt_top_iff.mp
    (by rw [nevanlinnaOrder_inv hf_tr.meromorphic]; exact nevanlinnaOrder_lt_top_iff.mpr hf_ord)
  obtain ⟨E, hE_fin, hE⟩ := proximity_shift_div_hasFiniteLogMeasure (isTranscendental_inv hf_tr)
    hf_inv_ord c
  rw [show (fun z ↦ f⁻¹ (z + c) / f⁻¹ z) = fun z ↦ f z / f (z + c) from
    funext fun z ↦ by simp [div_eq_mul_inv, mul_comm]] at hE
  set K := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  refine ⟨E, hE_fin, fun ε hε ↦ ?_⟩
  filter_upwards [hE (ε / 2) (half_pos hε),
    hf_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop (max K 1)] with r hr hT hrE
  have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hf_tr.meromorphic (R := r))).1
  have h1 := hr hrE; nlinarith [le_max_left K 1]

private lemma eventually_codiscrete_comp_add {P : ℂ → Prop} (c : ℂ)
    (h : ∀ᶠ w in codiscrete ℂ, P w) : ∀ᶠ z in codiscrete ℂ, P (z + c) := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro z
  have hmem : ∀ᶠ w in 𝓝[≠] (z + c), P w := h (z + c)
  change ∀ᶠ w in 𝓝[≠] z, P (w + c); rw [eventually_nhdsWithin_iff] at hmem ⊢
  filter_upwards [(continuousAt_id.add continuousAt_const).preimage_mem_nhds hmem] with w hw hne
  exact hw (by simpa using hne)

/-- For every transcendental meromorphic function `f : ℂ → ℂ` of finite Nevanlinna order and
every complex shift `c : ℂ`, there exists `E ⊆ ℝ` of finite logarithmic measure such that for
every `ε > 0`, eventually `|m(r, f(· + c)) - m(r, f)| ≤ ε * T(r, f)` for all `r ∉ E`. -/
theorem proximity_shift_sub_hasFiniteLogMeasure {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f) (c : ℂ) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E →
        |proximity (fun z ↦ f (z + c)) ⊤ r - proximity f ⊤ r| ≤ ε * characteristic f ⊤ r := by
  have hf := hf_tr.meromorphic; have hfc : Meromorphic (fun z ↦ f (z + c)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u hu ↦
    hf_tr.not_eventuallyEq_codiscrete_const
      ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp ⟨u, hu⟩⟩
  have hf_ne : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
    hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u
  have hfc_ne : ∀ᶠ z in codiscrete ℂ, f (z + c) ≠ 0 := eventually_codiscrete_comp_add c hf_ne
  obtain ⟨E₁, hE₁_fin, hE₁⟩ := proximity_shift_div_hasFiniteLogMeasure hf_tr hf_ord c
  obtain ⟨E₂, hE₂_fin, hE₂⟩ := proximity_div_shift_hasFiniteLogMeasure hf_tr hf_ord c
  refine ⟨E₁ ∪ E₂, hasFiniteLogMeasure_union hE₁_fin hE₂_fin, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hE₁ (ε / 2) (half_pos hε), hE₂ (ε / 2) (half_pos hε)] with r hr hr₁ hr₂ hrE
  have h1 := hr₁ fun h ↦ hrE (Or.inl h); have h2 := hr₂ fun h ↦ hrE (Or.inr h)
  have hup : proximity (fun z ↦ f (z + c)) ⊤ r ≤
      proximity (fun z ↦ f (z + c) / f z) ⊤ r + proximity f ⊤ r := by
    have hcod : (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] (fun z ↦ f (z + c) / f z) * f := by
      filter_upwards [hf_ne] with z hz; change f (z + c) = f (z + c) / f z * f z
      rw [div_mul_cancel₀ _ hz]
    rw [proximity_congr_codiscrete hcod hr.ne']; exact proximity_mul_top_le (hfc.div hf) hf r
  have hlo : proximity f ⊤ r ≤
      proximity (fun z ↦ f z / f (z + c)) ⊤ r + proximity (fun z ↦ f (z + c)) ⊤ r := by
    have hcod : f =ᶠ[codiscrete ℂ] (fun z ↦ f z / f (z + c)) * (fun z ↦ f (z + c)) := by
      filter_upwards [hfc_ne] with z hz; change f z = f z / f (z + c) * f (z + c)
      rw [div_mul_cancel₀ _ hz]
    rw [proximity_congr_codiscrete hcod hr.ne']; exact proximity_mul_top_le (hf.div hfc) hfc r
  rw [abs_le]; constructor <;> linarith

private lemma logCounting_top_shift_le_of_eps (g : ℂ → ℂ) (c : ℂ) {ε r : ℝ}
    (hε : 0 < ε) (hr : max 1 (‖c‖ / ε) ≤ r) :
    logCounting (fun w ↦ g (w + c)) ⊤ r ≤
      (1 + ε) * logCounting g ⊤ (r + ‖c‖) +
        logCounting (fun w ↦ g (w + c)) ⊤ (max 1 (‖c‖ / ε)) := by
  set s := ‖c‖; set R₀ := max 1 (s / ε)
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_left _ _)
  have h1 := integral_unintegratedCounting_div_eq_logCounting_sub (fun w ↦ g (w + c)) hR₀_pos hr
  have h2 := integral_unintegratedCounting_div_eq_logCounting_sub g
    (by linarith [norm_nonneg c] : 0 < R₀ + s) (by linarith : R₀ + s ≤ r + s)
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting (fun w ↦ g (w + c)) t / t)
      volume R₀ r := by
    simpa [div_eq_mul_inv] using ((unintegratedCounting_mono _).monotoneOn
      (uIcc R₀ r)).intervalIntegrable.mul_continuousOn fun t ht ↦ (continuousAt_inv₀ (by
        rw [uIcc_of_le hr] at ht; exact (hR₀_pos.trans_le ht.1).ne')).continuousWithinAt
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting g (t + s) / (t + s))
      volume R₀ r := by
    have hcomp : IntervalIntegrable (fun u : ℝ ↦ unintegratedCounting g u / u)
        volume (R₀ + s) (r + s) := by
      simpa [div_eq_mul_inv] using ((unintegratedCounting_mono g).monotoneOn
        (uIcc (R₀ + s) (r + s))).intervalIntegrable.mul_continuousOn fun u hu ↦ (continuousAt_inv₀
          (by rw [uIcc_of_le (by linarith)] at hu
              exact (by linarith [norm_nonneg c, hu.1] : (0 : ℝ) < u).ne')).continuousWithinAt
    simpa [add_sub_cancel_right] using hcomp.comp_add_right s
  have hmono : ∫ t in R₀..r, unintegratedCounting (fun w ↦ g (w + c)) t / t ≤
      ∫ t in R₀..r, (1 + ε) * (unintegratedCounting g (t + s) / (t + s)) := by
    refine intervalIntegral.integral_mono_on hr hint_g (hint_f.const_mul (1 + ε)) fun t ht ↦ ?_
    have ht_pos : 0 < t := hR₀_pos.trans_le ht.1
    have hts_pos : 0 < t + s := by linarith [norm_nonneg c]
    have hs_le : s / R₀ ≤ ε :=
      (div_le_iff₀ hR₀_pos).mpr (by linarith [(div_le_iff₀ hε).mp (le_max_right 1 (s / ε))])
    have hfrac : (t + s) / t ≤ 1 + ε := by
      rw [add_div, div_self ht_pos.ne']
      linarith [div_le_div_of_nonneg_left (norm_nonneg c) hR₀_pos ht.1]
    exact ((div_le_div_of_nonneg_right (unintegratedCounting_shift_le g c t) ht_pos.le).trans_eq
      (by dsimp only [s]; field_simp [ht_pos.ne', hts_pos.ne'])).trans
      (mul_le_mul_of_nonneg_right hfrac
        (div_nonneg (unintegratedCounting_nonneg g (t + s)) hts_pos.le))
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ unintegratedCounting g u / u) s, h2]
    at hmono
  have hN_nn : 0 ≤ logCounting g ⊤ (R₀ + s) :=
    logCounting_nonneg (by linarith [le_max_left 1 (s / ε), norm_nonneg c])
  nlinarith

private lemma logCounting_sub_shift_le_of_eps (f : ℂ → ℂ) (c : ℂ) {ε r : ℝ}
    (hε : 0 < ε) (hr : max (max 1 (‖c‖ / ε)) (2 * ‖c‖ + 1) ≤ r) :
    logCounting f ⊤ r ≤ (1 + ε) * logCounting (fun z ↦ f (z + c)) ⊤ r +
      (logCounting f ⊤ (max 1 (‖c‖ / ε)) +
        (2 * ((1 + ε) * ‖c‖)) *
          (logCounting f ⊤ (r + (2 * ‖c‖ + 1)) - logCounting f ⊤ (r + 2 * ‖c‖))) := by
  set s := ‖c‖; let g : ℂ → ℂ := fun z ↦ f (z + c)
  have hr_R₀ : max 1 (s / ε) ≤ r := (le_max_left _ _).trans hr
  have hr_2s : 2 * s + 1 ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr_R₀)
  have hs : 0 ≤ s := norm_nonneg c
  have hmain := logCounting_top_shift_le_of_eps g (-c) (r := r) hε (by rwa [norm_neg])
  rw [show (fun w ↦ g (w + -c)) = f from funext fun w ↦ by simp [g], norm_neg] at hmain
  have hshift_n : unintegratedCounting g (r + s) ≤ unintegratedCounting f (r + 2 * s) := by
    simpa [g, s, show r + s + s = r + 2 * s by ring] using unintegratedCounting_shift_le f c (r + s)
  have hN_inc : logCounting g ⊤ (r + s) - logCounting g ⊤ r ≤
      (s / r) * unintegratedCounting f (r + 2 * s) :=
    ((logCounting_sub_le_unintegratedCounting_mul_log_div g hr_pos
      (by linarith : r ≤ r + s)).trans (mul_le_mul hshift_n
      ((Real.log_le_sub_one_of_pos (div_pos (by linarith) hr_pos)).trans_eq
        (by field_simp [hr_pos.ne']; ring))
      (Real.log_nonneg ((one_le_div hr_pos).mpr (by linarith)))
      (unintegratedCounting_nonneg f (r + 2 * s)))).trans_eq (mul_comm _ _)
  have hn_bd : (s / r) * unintegratedCounting f (r + 2 * s) ≤
      (2 * s) * (logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + 2 * s)) := by
    have h1' := unintegratedCounting_le_mul_logCounting_sub f (by linarith : 0 < r + 2 * s)
      (by linarith : r + 2 * s < r + 2 * s + 1)
    rw [add_sub_cancel_left, div_one, show r + 2 * s + 1 = r + (2 * s + 1) by ring] at h1'
    have hdiv2 : (r + (2 * s + 1)) / r ≤ 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
    have hfrac : (s / r) * (r + (2 * s + 1)) ≤ 2 * s :=
      (show (s / r) * (r + (2 * s + 1)) = s * ((r + (2 * s + 1)) / r) by ring).trans_le
        ((mul_le_mul_of_nonneg_left hdiv2 hs).trans_eq (by ring))
    exact ((mul_le_mul_of_nonneg_left h1' (by positivity)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right hfrac (sub_nonneg.mpr (logCounting_monotoneOn
        (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) (by linarith))))
  dsimp only [g, s] at hmain hN_inc hn_bd ⊢; nlinarith

/-- For every transcendental meromorphic function `f : ℂ → ℂ` of finite Nevanlinna order and
every complex shift `c : ℂ`, there exists `E ⊆ ℝ` of finite logarithmic measure such that for
every `ε > 0`, eventually `|N(r, f(· + c)) - N(r, f)| ≤ ε * T(r, f)` for all `r ∉ E`. -/
theorem logCounting_top_shift_sub_hasFiniteLogMeasure {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f) (c : ℂ) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E →
        |logCounting (fun z ↦ f (z + c)) ⊤ r - logCounting f ⊤ r| ≤
          ε * characteristic f ⊤ r := by
  refine eventually_le_mul_characteristic_hasFiniteLogMeasure fun k ↦ ?_
  set s := ‖c‖; have hs : 0 ≤ s := norm_nonneg c; set ε : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  set R₀ := max 1 (s / ε); have hR₀_one : 1 ≤ R₀ := le_max_left _ _
  let g : ℂ → ℂ := fun z ↦ f (z + c); set C₁ := logCounting g ⊤ R₀; set C₂ := logCounting f ⊤ R₀
  set A₁ : ℝ := 1 + ε; set A₂ : ℝ := 2 * ((1 + ε) * s); have hA₁_pos : 0 < A₁ := by positivity
  have hA₂_nn : 0 ≤ A₂ := by positivity
  set δ : ℝ := 1 / (4 * ((k : ℝ) + 1)); have hδ_pos : 0 < δ := by positivity
  obtain ⟨E₁, hE₁_fin, hE₁⟩ := logCounting_top_shift_sub_hasFiniteLogMeasure_of_le
    hf_tr hf_ord (s₁ := 0) (s₂ := s) le_rfl hs
  obtain ⟨E₂, hE₂_fin, hE₂⟩ := logCounting_top_shift_sub_hasFiniteLogMeasure_of_le
    hf_tr hf_ord (s₁ := 2 * s) (s₂ := 2 * s + 1) (by linarith) (by linarith)
  refine ⟨E₁ ∪ E₂, hasFiniteLogMeasure_union hE₁_fin hE₂_fin, ?_⟩
  filter_upwards [eventually_ge_atTop (max R₀ (2 * s + 1)), hE₁ (δ / A₁) (div_pos hδ_pos hA₁_pos),
    hE₂ (δ / (A₂ + 1)) (div_pos hδ_pos (by positivity)),
    eventually_const_le_mul_characteristic hf_tr (A := C₁) hδ_pos,
    eventually_const_le_mul_characteristic hf_tr (A := C₂) hδ_pos] with r hr h1 h2 hC₁ hC₂ hrE
  have hr_R₀ : R₀ ≤ r := (le_max_left _ _).trans hr; have hr1 : 1 ≤ r := hR₀_one.trans hr_R₀
  have hN_le_T : logCounting f ⊤ r ≤ characteristic f ⊤ r := by
    have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
    change logCounting f ⊤ r ≤ proximity f ⊤ r + logCounting f ⊤ r; linarith
  have hN_nn : 0 ≤ logCounting f ⊤ r := logCounting_nonneg hr1
  have hS₁ : A₁ * (logCounting f ⊤ (r + s) - logCounting f ⊤ r) + C₁ ≤
      (2 * δ) * characteristic f ⊤ r := by
    have hb := (le_abs_self _).trans (h1 fun h ↦ hrE (Or.inl h)); rw [add_zero] at hb
    have hmul : A₁ * (logCounting f ⊤ (r + s) - logCounting f ⊤ r) ≤ δ * characteristic f ⊤ r :=
      (mul_le_mul_of_nonneg_left hb hA₁_pos.le).trans_eq (by field_simp [hA₁_pos.ne'])
    linarith
  have hup : logCounting g ⊤ r - logCounting f ⊤ r ≤ (ε + 2 * δ) * characteristic f ⊤ r := by
    have hmain := logCounting_top_shift_le_of_eps f c hε hr_R₀
    dsimp [g, A₁, C₁] at hmain hS₁ ⊢; nlinarith
  have hS₂ : C₂ + A₂ * (logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + 2 * s)) ≤
      (2 * δ) * characteristic f ⊤ r := by
    have hb := (le_abs_self _).trans (h2 fun h ↦ hrE (Or.inr h))
    have hdiff_nn : 0 ≤ logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + 2 * s) :=
      sub_nonneg.mpr (logCounting_monotoneOn (mem_Ioi.mpr (by linarith))
        (mem_Ioi.mpr (by linarith)) (by linarith))
    have hmul : A₂ * (logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + 2 * s)) ≤
        δ * characteristic f ⊤ r :=
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : A₂ ≤ A₂ + 1)
          hdiff_nn).trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq
        (by field_simp [(by positivity : (0 : ℝ) < A₂ + 1).ne'])
    linarith
  have hcomb := logCounting_sub_shift_le_of_eps f c hε hr; have hrem_nn : 0 ≤ C₂ +
      A₂ * (logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + 2 * s)) :=
    add_nonneg (logCounting_nonneg hR₀_one) (mul_nonneg hA₂_nn (sub_nonneg.mpr
      (logCounting_monotoneOn (mem_Ioi.mpr (by linarith))
        (mem_Ioi.mpr (by linarith)) (by linarith))))
  have hlo : logCounting f ⊤ r - logCounting g ⊤ r ≤ (ε + 2 * δ) * characteristic f ⊤ r := by
    dsimp only [g, A₂, C₂, s, R₀] at hcomb hS₂ hrem_nn ⊢
    rcases le_or_gt (logCounting f ⊤ r) (logCounting (fun z ↦ f (z + c)) ⊤ r) with hle | hgt <;>
      nlinarith
  have hsum : ε + 2 * δ = 1 / ((k : ℝ) + 1) := by
    dsimp only [ε, δ]; field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1)]; ring
  rw [← hsum, abs_le]; exact ⟨by linarith, by linarith⟩

/-- For every transcendental meromorphic function `f : ℂ → ℂ` of finite Nevanlinna order and
every complex shift `c : ℂ`, there exists `E ⊆ ℝ` of finite logarithmic measure such that for
every `ε > 0`, eventually `|T(r, f(· + c)) - T(r, f)| ≤ ε * T(r, f)` for all `r ∉ E`. -/
theorem characteristic_shift_sub_hasFiniteLogMeasure {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f) (c : ℂ) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E →
        |characteristic (fun z ↦ f (z + c)) ⊤ r - characteristic f ⊤ r| ≤
          ε * characteristic f ⊤ r := by
  obtain ⟨E₁, hE₁_fin, hE₁⟩ := proximity_shift_sub_hasFiniteLogMeasure hf_tr hf_ord c
  obtain ⟨E₂, hE₂_fin, hE₂⟩ := logCounting_top_shift_sub_hasFiniteLogMeasure hf_tr hf_ord c
  refine ⟨E₁ ∪ E₂, hasFiniteLogMeasure_union hE₁_fin hE₂_fin, fun ε hε ↦ ?_⟩
  filter_upwards [hE₁ (ε / 2) (half_pos hε), hE₂ (ε / 2) (half_pos hε)] with r hr₁ hr₂ hrE
  have heq : characteristic (fun z ↦ f (z + c)) ⊤ r - characteristic f ⊤ r =
      (proximity (fun z ↦ f (z + c)) ⊤ r - proximity f ⊤ r) +
        (logCounting (fun z ↦ f (z + c)) ⊤ r - logCounting f ⊤ r) := by
    change (proximity (fun z ↦ f (z + c)) ⊤ r + logCounting (fun z ↦ f (z + c)) ⊤ r) -
      (proximity f ⊤ r + logCounting f ⊤ r) = _; ring
  rw [heq]; exact (abs_add_le _ _).trans
    (by linarith [hr₁ fun h ↦ hrE (Or.inl h), hr₂ fun h ↦ hrE (Or.inr h)])

/-- **Chiang–Feng Finite-Logarithmic-Measure Shift Lemma (combined form)**: for every
transcendental meromorphic function `f : ℂ → ℂ` of finite Nevanlinna order and every complex
shift `c : ℂ`, there exists a single exceptional set `E ⊆ ℝ` of finite logarithmic measure
(`HasFiniteLogMeasure E`) such that for every `ε > 0`, eventually outside `E`:
`m(r, f(· + c)/f) ≤ ε * T(r, f)`, `m(r, f/f(· + c)) ≤ ε * T(r, f)`,
`|N(r, f(· + c)) - N(r, f)| ≤ ε * T(r, f)`, and `|T(r, f(· + c)) - T(r, f)| ≤ ε * T(r, f)`. -/
theorem chiang_feng_shift_hasFiniteLogMeasure {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f) (c : ℂ) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E →
        proximity (fun z ↦ f (z + c) / f z) ⊤ r ≤ ε * characteristic f ⊤ r ∧
          proximity (fun z ↦ f z / f (z + c)) ⊤ r ≤ ε * characteristic f ⊤ r ∧
          |logCounting (fun z ↦ f (z + c)) ⊤ r - logCounting f ⊤ r| ≤
            ε * characteristic f ⊤ r ∧
          |characteristic (fun z ↦ f (z + c)) ⊤ r - characteristic f ⊤ r| ≤
            ε * characteristic f ⊤ r := by
  obtain ⟨E₁, hE₁_fin, hE₁⟩ := proximity_shift_div_hasFiniteLogMeasure hf_tr hf_ord c
  obtain ⟨E₂, hE₂_fin, hE₂⟩ := proximity_div_shift_hasFiniteLogMeasure hf_tr hf_ord c
  obtain ⟨E₃, hE₃_fin, hE₃⟩ := logCounting_top_shift_sub_hasFiniteLogMeasure hf_tr hf_ord c
  obtain ⟨E₄, hE₄_fin, hE₄⟩ := characteristic_shift_sub_hasFiniteLogMeasure hf_tr hf_ord c
  refine ⟨E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)),
    hasFiniteLogMeasure_union hE₁_fin
      (hasFiniteLogMeasure_union hE₂_fin (hasFiniteLogMeasure_union hE₃_fin hE₄_fin)),
    fun ε hε ↦ ?_⟩
  filter_upwards [hE₁ ε hε, hE₂ ε hε, hE₃ ε hε, hE₄ ε hε] with r hr₁ hr₂ hr₃ hr₄ hrE
  exact ⟨hr₁ fun h ↦ hrE (Or.inl h),
    hr₂ fun h ↦ hrE (Or.inr (Or.inl h)),
    hr₃ fun h ↦ hrE (Or.inr (Or.inr (Or.inl h))),
    hr₄ fun h ↦ hrE (Or.inr (Or.inr (Or.inr h)))⟩

end ChiangFeng

end ValueDistribution
