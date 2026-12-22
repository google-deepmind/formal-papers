module

public import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving

/-!
# Atkinson's Recurrence Theorem for Zero-Mean Cocycles

This module proves Atkinson's recurrence theorem (1976) for real-valued integrable cocycles with
zero mean over an ergodic probability-preserving transformation: for every `ε > 0`, the Birkhoff
sums `birkhoffSum T f n x` return infinitely often to `(-ε, ε)` for almost every `x`.

## Main declarations

- `Ergodic.ae_infinite_birkhoffSum_abs_lt`: for an ergodic probability-preserving map `T` and an
  integrable observable `f : X → ℝ` with `∫ x, f x ∂μ = 0`, for every `ε > 0` and `μ`-a.e. `x`,
  the set `{n : ℕ | 1 ≤ n ∧ |birkhoffSum T f n x| < ε}` is infinite.
- `Ergodic.ae_infinite_abs_birkhoffSum_lt`: variant without the `1 ≤ n` guard.
- `Ergodic.ae_exists_strictMono_abs_birkhoffSum_lt`: extraction of a strictly increasing return-time
  subsequence `φ : ℕ → ℕ` with `1 ≤ φ k` and `|birkhoffSum T f (φ k) x| < ε`.
- `Ergodic.ae_exists_strictMono_neg_le_birkhoffSum`,
  `Ergodic.ae_exists_strictMono_neg_one_le_birkhoffSum`: lower-bounded return-time subsequences
  `-ε ≤ birkhoffSum T f (φ k) x` and `-1 ≤ birkhoffSum T f (φ k) x`.
- `MeasureTheory.boolSignObs`, `MeasureTheory.exists_nontrivial_atkinson_witnesses`: nontrivial
  positive and negative witnesses on `(Bool, uniformBoolMeasure, Bool.not)` showing recurrence for a
  zero-mean cocycle and failure when `∫ f ≠ 0`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace MeasureTheory

section AtkinsonRecurrence

private lemma separated_card_bound {K : ℕ} {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (y : Fin K → ℝ) (hsep : ∀ a b : Fin K, a ≠ b → ε ≤ |y b - y a|)
    (hbdd : ∀ a : Fin K, |y a| ≤ R) :
    ((K : ℝ) - 1) * ε ≤ 2 * R := by
  by_cases hK : K = 0
  · subst hK
    simp only [Nat.cast_zero, zero_sub, neg_mul, one_mul]
    linarith
  · have hy_inj : Injective y := by
      intro a b hab
      by_contra hne
      have h := hsep a b hne
      rw [hab, sub_self, abs_zero] at h
      linarith
    let S : Finset ℝ := Finset.univ.image y
    have hS_card : S.card = K := by
      rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
    let s : Fin K ↪o ℝ := S.orderEmbOfFin hS_card
    have hs_mem (i : Fin K) : s i ∈ S := Finset.orderEmbOfFin_mem S hS_card i
    have hs_bdd (i : Fin K) : |s i| ≤ R := by
      rcases Finset.mem_image.mp (hs_mem i) with ⟨a, _, ha⟩
      exact ha ▸ hbdd a
    have hs_step : ∀ i : ℕ, (hi : i < K) →
        s ⟨0, Nat.pos_of_ne_zero hK⟩ + (i : ℝ) * ε ≤ s ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero =>
        intro _
        simp
      | succ i ih =>
        intro hi
        have hi0 : i < K := Nat.lt_of_succ_lt hi
        have hlt_idx : (⟨i, hi0⟩ : Fin K) < ⟨i + 1, hi⟩ := Nat.lt_succ_self i
        have hlt_val : s ⟨i, hi0⟩ < s ⟨i + 1, hi⟩ := s.strictMono hlt_idx
        rcases Finset.mem_image.mp (hs_mem ⟨i, hi0⟩) with ⟨a, _, ha⟩
        rcases Finset.mem_image.mp (hs_mem ⟨i + 1, hi⟩) with ⟨b, _, hb⟩
        have hab : a ≠ b := by
          intro heq
          rw [heq, hb] at ha
          exact hlt_val.ne ha.symm
        have hgap : ε ≤ s ⟨i + 1, hi⟩ - s ⟨i, hi0⟩ := by
          have hsep_ab := hsep a b hab
          rw [ha, hb, abs_of_pos (sub_pos.mpr hlt_val)] at hsep_ab
          exact hsep_ab
        have ih_step := ih hi0
        push_cast
        linarith
    have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
    have hlast := hs_step (K - 1) (Nat.sub_lt hK_pos zero_lt_one)
    have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub hK_pos, Nat.cast_one]
    rw [hcast] at hlast
    have h0 := abs_le.mp (hs_bdd ⟨0, hK_pos⟩)
    have h1 := abs_le.mp (hs_bdd ⟨K - 1, Nat.sub_lt hK_pos zero_lt_one⟩)
    linarith

private lemma strictMono_orderEmb_sub {m : ℕ} (j : Fin m ↪o ℕ) {u v : ℕ}
    (hu : u ≤ v) (hv : v < m) :
    v - u ≤ j ⟨v, hv⟩ - j ⟨u, lt_of_le_of_lt hu hv⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [Nat.add_sub_cancel_left]
  suffices h : ∀ k : ℕ, (hk : u + k < m) → j ⟨u, lt_of_le_of_lt (Nat.le_add_right u k) hk⟩ + k ≤
      j ⟨u + k, hk⟩ by
    have := h d hv
    omega
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk0 : u + k < m := Nat.lt_of_succ_lt hk
    have hstep : j ⟨u + k, hk0⟩ < j ⟨u + (k + 1), hk⟩ :=
      j.strictMono (show (⟨u + k, hk0⟩ : Fin m) < ⟨u + (k + 1), hk⟩ by simp [Fin.lt_def])
    have ih' := ih hk0
    omega

private lemma ae_infinite_birkhoffSum_abs_lt_of_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g μ)
    (hg_mean : ∫ x, g x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, {n : ℕ | 1 ≤ n ∧ |birkhoffSum T g n x| < ε}.Infinite := by
  let E : ℕ → Set X := fun M ↦ {x : X | ∀ n : ℕ, M ≤ n → ε ≤ |birkhoffSum T g n x|}
  have hE_meas (M : ℕ) : MeasurableSet (E M) := by
    have hsum_meas (n : ℕ) : Measurable (fun x ↦ birkhoffSum T g n x) := by
      simp only [birkhoffSum]
      exact Finset.measurable_sum _ fun k _ ↦ hg_meas.comp (hT.measurable.iterate k)
    have hE_eq : E M = ⋂ n : ℕ, {x : X | ε ≤ |birkhoffSum T g (M + n) x|} := by
      ext x
      simp only [E, mem_ofPred_eq, mem_iInter]
      refine ⟨fun h n ↦ h (M + n) (Nat.le_add_right M n), fun h n hn ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact h k
    rw [hE_eq]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hsum_meas (M + n)))
  by_contra hnot
  have hsub_union : {x : X | ¬ {n : ℕ | 1 ≤ n ∧ |birkhoffSum T g n x| < ε}.Infinite} ⊆
      ⋃ M : ℕ, E (M + 1) := by
    intro x hx
    simp only [mem_ofPred_eq, Set.not_infinite] at hx
    obtain ⟨B, hB⟩ := hx.bddAbove
    refine mem_iUnion.mpr ⟨B, fun n hn ↦ ?_⟩
    by_contra hlt
    have hn_mem : n ∈ {n : ℕ | 1 ≤ n ∧ |birkhoffSum T g n x| < ε} :=
      ⟨by omega, not_le.mp hlt⟩
    have hle := hB hn_mem
    omega
  have hnot_zero : μ {x : X | ¬ {n : ℕ | 1 ≤ n ∧ |birkhoffSum T g n x| < ε}.Infinite} ≠ 0 := by
    intro h0
    exact hnot (ae_iff.mpr h0)
  have hex_M : ∃ M : ℕ, μ (E (M + 1)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot_zero (measure_mono_null hsub_union (measure_iUnion_null hall))
  obtain ⟨M₀, hM₀_ne⟩ := hex_M
  let M : ℕ := M₀ + 1
  have hM_pos : 1 ≤ M := Nat.succ_pos M₀
  have hEm : MeasurableSet (E M) := hE_meas M
  let p : ℝ := μ.real (E M)
  have hp_pos : 0 < p := by
    dsimp only [p]
    rw [measureReal_def]
    exact ENNReal.toReal_pos hM₀_ne (measure_ne_top μ (E M))
  have h_ae_g : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T g n x) atTop (𝓝 0) := by
    simpa only [hg_mean] using hT.ae_tendsto_birkhoffAverage_integral hg_int
  have h_ae_E : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T ((E M).indicator 1) n x)
      atTop (𝓝 p) :=
    hT.ae_tendsto_birkhoffAverage_indicator_prob hEm
  obtain ⟨x, hx_g, hx_E⟩ := (h_ae_g.and h_ae_E).exists
  let η : ℝ := p * ε / (8 * (M : ℝ))
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hη_pos : 0 < η := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hx_g η hη_pos
  let C : ℝ := ∑ n ∈ Finset.range N₀, |birkhoffSum T g n x|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS_bdd : ∀ n : ℕ, |birkhoffSum T g n x| ≤ η * (n : ℝ) + C := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      simpa only [birkhoffSum_zero_apply, abs_zero, Nat.cast_zero, mul_zero, zero_add]
        using hC_nonneg
    · by_cases hnN : n < N₀
      · have hleC : |birkhoffSum T g n x| ≤ C :=
          Finset.single_le_sum (f := fun k ↦ |birkhoffSum T g k x|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hnN)
        have hηn : 0 ≤ η * (n : ℝ) := by positivity
        linarith
      · have havg : |birkhoffAverage ℝ T g n x| < η := by
          simpa only [Real.dist_eq, sub_zero] using hN₀ n (not_lt.mp hnN)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hsum_eq : |birkhoffSum T g n x| = (n : ℝ) * |birkhoffAverage ℝ T g n x| := by
          rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn_pos,
            ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        rw [hsum_eq]
        have hle : (n : ℝ) * |birkhoffAverage ℝ T g n x| ≤ (n : ℝ) * η :=
          mul_le_mul_of_nonneg_left havg.le hn_pos.le
        linarith
  have h_ev_E : ∀ᶠ N in atTop, p / 2 < birkhoffAverage ℝ T ((E M).indicator 1) N x :=
    hx_E.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_ev_E
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 * C + 2 * ε) / (p * ε / (4 * (M : ℝ))))
  let N : ℕ := max (max N₁ 1) N₂
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge_one : 1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_ge_N₂ : N₂ ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge_one
  classical
  let H : Finset ℕ := (Finset.range N).filter (fun k ↦ T^[k] x ∈ E M)
  have hH_sum : birkhoffSum T ((E M).indicator 1) N x = (H.card : ℝ) := by
    rw [birkhoffSum, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : T^[k] x ∈ E M <;> simp [hk]
  have hH_avg : birkhoffAverage ℝ T ((E M).indicator 1) N x = (N : ℝ)⁻¹ * (H.card : ℝ) := by
    rw [birkhoffAverage, smul_eq_mul, hH_sum]
  have hp_card : (p / 2) * (N : ℝ) ≤ (H.card : ℝ) := by
    have hlt := hN₁ N hN_ge_N₁
    rw [hH_avg] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hN_pos
    rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at hmul
    linarith
  let K : ℕ := H.card / M
  let j : Fin H.card ↪o ℕ := H.orderEmbOfFin rfl
  have hj_mem (i : Fin H.card) : j i ∈ H := Finset.orderEmbOfFin_mem H rfl i
  have hj_lt_N (i : Fin H.card) : j i < N := Finset.mem_range.mp (Finset.mem_filter.mp (hj_mem i)).1
  have hj_in_E (i : Fin H.card) : T^[j i] x ∈ E M := (Finset.mem_filter.mp (hj_mem i)).2
  have ha_lt (a : Fin K) : a.val * M < H.card := by
    have haK : a.val + 1 ≤ K := a.isLt
    calc
      a.val * M < (a.val + 1) * M := by nlinarith [hM_pos]
      _ ≤ K * M := Nat.mul_le_mul_right M haK
      _ ≤ H.card := Nat.div_mul_le_self H.card M
  let y : Fin K → ℝ := fun a ↦ birkhoffSum T g (j ⟨a.val * M, ha_lt a⟩) x
  have hy_sep : ∀ a b : Fin K, a ≠ b → ε ≤ |y b - y a| := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
      rw [abs_sub_comm]
      exact this b a hab.symm hgt
    have hu : a.val * M ≤ b.val * M := Nat.mul_le_mul_right M hlt.le
    have hsub_idx : M ≤ b.val * M - a.val * M := by
      have : 1 ≤ b.val - a.val := Nat.sub_pos_of_lt hlt
      calc
        M = 1 * M := (one_mul M).symm
        _ ≤ (b.val - a.val) * M := Nat.mul_le_mul_right M this
        _ = b.val * M - a.val * M := Nat.sub_mul b.val a.val M
    have hsub_j : M ≤ j ⟨b.val * M, ha_lt b⟩ - j ⟨a.val * M, ha_lt a⟩ :=
      hsub_idx.trans (strictMono_orderEmb_sub j hu (ha_lt b))
    have hle_j : j ⟨a.val * M, ha_lt a⟩ ≤ j ⟨b.val * M, ha_lt b⟩ := by
      have hle_fin : (⟨a.val * M, ha_lt a⟩ : Fin H.card) ≤ ⟨b.val * M, ha_lt b⟩ :=
        Fin.mk_le_mk.mpr hu
      exact j.monotone hle_fin
    have hcocycle :
        y b - y a =
          birkhoffSum T g (j ⟨b.val * M, ha_lt b⟩ - j ⟨a.val * M, ha_lt a⟩)
            (T^[j ⟨a.val * M, ha_lt a⟩] x) := by
      have hadd := birkhoffSum_add_right_apply T g (j ⟨a.val * M, ha_lt a⟩)
        (j ⟨b.val * M, ha_lt b⟩ - j ⟨a.val * M, ha_lt a⟩) x
      rw [Nat.add_sub_cancel' hle_j] at hadd
      dsimp only [y]
      linarith
    rw [hcocycle]
    exact hj_in_E ⟨a.val * M, ha_lt a⟩ _ hsub_j
  let R : ℝ := η * (N : ℝ) + C
  have hR_nonneg : 0 ≤ R := by positivity
  have hy_bdd : ∀ a : Fin K, |y a| ≤ R := by
    intro a
    have h1 := hS_bdd (j ⟨a.val * M, ha_lt a⟩)
    have h2 : (j ⟨a.val * M, ha_lt a⟩ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (hj_lt_N ⟨a.val * M, ha_lt a⟩).le
    have h3 : η * (j ⟨a.val * M, ha_lt a⟩ : ℝ) + C ≤ η * (N : ℝ) + C := by gcongr
    exact h1.trans h3
  have hcard_bdd : ((K : ℝ) - 1) * ε ≤ 2 * R := separated_card_bound hε hR_nonneg y hy_sep hy_bdd
  have hH_lt_K1M : H.card < (K + 1) * M := by
    have hlt := Nat.lt_div_mul_add hM_pos (a := H.card)
    change H.card < K * M + M at hlt
    linarith
  have hH_le_K1M_real : (H.card : ℝ) ≤ ((K : ℝ) + 1) * (M : ℝ) := by
    exact_mod_cast hH_lt_K1M.le
  have hK_ge : (p / (2 * (M : ℝ))) * (N : ℝ) - 2 ≤ (K : ℝ) - 1 := by
    have h1 : (p / 2) * (N : ℝ) ≤ ((K : ℝ) + 1) * (M : ℝ) := hp_card.trans hH_le_K1M_real
    have h2 : (p / (2 * (M : ℝ))) * (N : ℝ) ≤ (K : ℝ) + 1 := by
      calc
        (p / (2 * (M : ℝ))) * (N : ℝ) = ((p / 2) * (N : ℝ)) / (M : ℝ) := by ring
        _ ≤ (((K : ℝ) + 1) * (M : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right h1 hM_real_pos.le
        _ = (K : ℝ) + 1 := mul_div_cancel_right₀ _ hM_real_pos.ne'
    linarith
  have hLHS_ge : ((p / (2 * (M : ℝ))) * (N : ℝ) - 2) * ε ≤ ((K : ℝ) - 1) * ε :=
    mul_le_mul_of_nonneg_right hK_ge hε.le
  have hRHS_eq : 2 * R = (p * ε / (4 * (M : ℝ))) * (N : ℝ) + 2 * C := by
    dsimp only [R, η]
    ring
  have hcomb : (p * ε / (4 * (M : ℝ))) * (N : ℝ) ≤ 2 * C + 2 * ε := by
    have h1 : ((p / (2 * (M : ℝ))) * (N : ℝ) - 2) * ε ≤
        (p * ε / (4 * (M : ℝ))) * (N : ℝ) + 2 * C := hLHS_ge.trans (hcard_bdd.trans_eq hRHS_eq)
    have h2 : ((p / (2 * (M : ℝ))) * (N : ℝ) - 2) * ε =
        (p * ε / (2 * (M : ℝ))) * (N : ℝ) - 2 * ε := by ring
    have h3 : (p * ε / (2 * (M : ℝ))) * (N : ℝ) - (p * ε / (4 * (M : ℝ))) * (N : ℝ) =
        (p * ε / (4 * (M : ℝ))) * (N : ℝ) := by ring
    linarith
  have hcoef_pos : 0 < p * ε / (4 * (M : ℝ)) := by positivity
  have hN_gt : (2 * C + 2 * ε) / (p * ε / (4 * (M : ℝ))) < (N : ℝ) :=
    hN₂.trans_le (Nat.cast_le.mpr hN_ge_N₂)
  have hN_mul := (div_lt_iff₀' hcoef_pos).mp hN_gt
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- **Atkinson's Recurrence Theorem.** For an ergodic probability-preserving transformation
`T : X → X` on `(X, μ)` and an integrable real-valued observable `f : X → ℝ` with zero mean
`∫ x, f x ∂μ = 0`, for every `ε > 0` and `μ`-almost every `x`, the Birkhoff sums
`birkhoffSum T f n x` return infinitely often to `(-ε, ε)` at positive times `n ≥ 1`. -/
theorem _root_.Ergodic.ae_infinite_birkhoffSum_abs_lt (hT : Ergodic T μ) {f : X → ℝ}
    (hf_int : Integrable f μ) (hf_mean : ∫ x, f x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, {n : ℕ | 1 ≤ n ∧ |birkhoffSum T f n x| < ε}.Infinite := by
  let g : X → ℝ := hf_int.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg_ae : f =ᵐ[μ] g := hf_int.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g μ := hf_int.congr hfg_ae
  have hg_mean : ∫ x, g x ∂μ = 0 := (integral_congr_ae hfg_ae).symm.trans hf_mean
  have hsum_ae : ∀ᵐ x ∂μ, ∀ n : ℕ, birkhoffSum T f n x = birkhoffSum T g n x :=
    ae_all_iff.mpr fun n ↦
      hT.toMeasurePreserving.quasiMeasurePreserving.birkhoffSum_ae_eq_of_ae_eq hfg_ae n
  filter_upwards [ae_infinite_birkhoffSum_abs_lt_of_measurable hT hg_meas hg_int hg_mean hε,
    hsum_ae] with x hx_inf hx_eq
  simpa only [hx_eq] using hx_inf

/-- Variant of Atkinson's recurrence theorem without the `1 ≤ n` guard: for an ergodic
probability-preserving transformation `T` and a zero-mean integrable observable `f : X → ℝ`, for
every `ε > 0` and `μ`-almost every `x`, `{n : ℕ | |birkhoffSum T f n x| < ε}` is infinite. -/
theorem _root_.Ergodic.ae_infinite_abs_birkhoffSum_lt (hT : Ergodic T μ) {f : X → ℝ}
    (hf_int : Integrable f μ) (hf_mean : ∫ x, f x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, {n : ℕ | |birkhoffSum T f n x| < ε}.Infinite := by
  filter_upwards [hT.ae_infinite_birkhoffSum_abs_lt hf_int hf_mean hε] with x hx
  exact hx.mono fun _ hn ↦ And.right (mem_ofPred_eq.mp hn)

/-- Subsequence formulation of Atkinson's recurrence theorem: for `μ`-almost every `x`, there exists
a strictly increasing sequence `φ : ℕ → ℕ` of positive times (`1 ≤ φ k`) along which
`|birkhoffSum T f (φ k) x| < ε`. -/
theorem _root_.Ergodic.ae_exists_strictMono_abs_birkhoffSum_lt (hT : Ergodic T μ) {f : X → ℝ}
    (hf_int : Integrable f μ) (hf_mean : ∫ x, f x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ φ k ∧ |birkhoffSum T f (φ k) x| < ε := by
  classical
  filter_upwards [hT.ae_infinite_birkhoffSum_abs_lt hf_int hf_mean hε] with x hx
  have hstep (m : ℕ) : ∃ n, m < n ∧ 1 ≤ n ∧ |birkhoffSum T f n x| < ε := by
    obtain ⟨n, hn, hlt⟩ := hx.exists_gt m
    exact ⟨n, hlt, hn⟩
  choose next hnext_gt hnext_mem using hstep
  refine ⟨fun k ↦ Nat.rec (next 0) (fun _ prev ↦ next prev) k,
    strictMono_nat_of_lt_succ fun k ↦ hnext_gt _, fun k ↦ ?_⟩
  cases k with
  | zero => exact hnext_mem 0
  | succ k => exact hnext_mem _

/-- Lower-bounded subsequence consequence of Atkinson's recurrence theorem: for any `ε > 0` and
`μ`-almost every `x`, there exists a strictly increasing sequence `φ : ℕ → ℕ` of positive times with
`-ε ≤ birkhoffSum T f (φ k) x`. -/
theorem _root_.Ergodic.ae_exists_strictMono_neg_le_birkhoffSum (hT : Ergodic T μ) {f : X → ℝ}
    (hf_int : Integrable f μ) (hf_mean : ∫ x, f x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ φ k ∧ -ε ≤ birkhoffSum T f (φ k) x := by
  filter_upwards [hT.ae_exists_strictMono_abs_birkhoffSum_lt hf_int hf_mean hε] with x ⟨φ, hφ, h⟩
  exact ⟨φ, hφ, fun k ↦ ⟨(h k).1, (abs_lt.mp (h k).2).1.le⟩⟩

/-- Unit-threshold lower-bounded subsequence consequence of Atkinson's recurrence theorem: for
`μ`-almost every `x`, there exists a strictly increasing sequence `φ : ℕ → ℕ` of positive times with
`-1 ≤ birkhoffSum T f (φ k) x`. -/
theorem _root_.Ergodic.ae_exists_strictMono_neg_one_le_birkhoffSum (hT : Ergodic T μ) {f : X → ℝ}
    (hf_int : Integrable f μ) (hf_mean : ∫ x, f x ∂μ = 0) :
    ∀ᵐ x ∂μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ φ k ∧ -1 ≤ birkhoffSum T f (φ k) x :=
  hT.ae_exists_strictMono_neg_le_birkhoffSum hf_int hf_mean zero_lt_one

end AtkinsonRecurrence

section AtkinsonWitnesses

/-- The signed observable `b ↦ if b then 1 else -1` on `Bool`, providing a zero-mean cocycle
witness for `Bool.not` under `uniformBoolMeasure`. -/
def boolSignObs (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional expansion of `MeasureTheory.boolSignObs`. -/
lemma boolSignObs_def : boolSignObs = fun b : Bool ↦ if b then (1 : ℝ) else -1 := rfl

/-- Evaluation of `MeasureTheory.boolSignObs` at `true`. -/
@[simp, grind =]
lemma boolSignObs_true : boolSignObs true = 1 := rfl

/-- Evaluation of `MeasureTheory.boolSignObs` at `false`. -/
@[simp, grind =]
lemma boolSignObs_false : boolSignObs false = -1 := rfl

/-- The signed observable `boolSignObs` has zero integral with respect to `uniformBoolMeasure`. -/
theorem integral_boolSignObs_uniformBoolMeasure :
    ∫ b, boolSignObs b ∂uniformBoolMeasure = 0 := by
  rw [integral_fintype .of_finite]
  simp only [Fintype.sum_bool, smul_eq_mul, measureReal_uniformBoolMeasure_singleton,
    boolSignObs_true, boolSignObs_false]
  norm_num

/-- Every even-length Birkhoff sum of `boolSignObs` under `Bool.not` vanishes identically. -/
theorem birkhoffSum_not_boolSignObs_even (m : ℕ) (b : Bool) :
    birkhoffSum Bool.not boolSignObs (2 * m) b = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [heq, birkhoffSum_add_right_apply, ih, zero_add]
    simp only [birkhoffSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Function.iterate_zero, id_eq, Function.iterate_one]
    cases (Bool.not^[2 * m] b) <;> simp

/-- Positive witness for Atkinson's recurrence theorem: for every `b : Bool` and `ε > 0`,
`birkhoffSum Bool.not boolSignObs n b` returns infinitely often to `(-ε, ε)` for `n ≥ 1`. -/
theorem infinite_birkhoffSum_not_boolSignObs (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | 1 ≤ n ∧ |birkhoffSum Bool.not boolSignObs n b| < ε}.Infinite := by
  refine infinite_of_injOn_mapsTo (f := fun m : ℕ ↦ 2 * (m + 1)) (s := univ) ?_ ?_ infinite_univ
  · intro m₁ _ m₂ _ h
    dsimp only at h
    omega
  · intro m _
    simp only [mem_ofPred_eq, birkhoffSum_not_boolSignObs_even (m + 1) b, abs_zero]
    exact ⟨by omega, hε⟩

/-- The constant observable `1` has integral `1` (hence nonzero) with respect to
`uniformBoolMeasure`. -/
theorem integral_const_one_uniformBoolMeasure :
    ∫ _ : Bool, (1 : ℝ) ∂uniformBoolMeasure = 1 := by
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Every Birkhoff sum of the constant observable `1` under `Bool.not` equals `n`. -/
theorem birkhoffSum_not_const_one (n : ℕ) (b : Bool) :
    birkhoffSum Bool.not (fun _ ↦ (1 : ℝ)) n b = n := by
  simp [birkhoffSum]

/-- For the constant observable `1` under `Bool.not`, `{n : ℕ | |birkhoffSum Bool.not 1 n b| < 1}`
reduces to the singleton `{0}`. -/
theorem setOf_abs_birkhoffSum_not_const_one_lt_one (b : Bool) :
    {n : ℕ | |birkhoffSum Bool.not (fun _ ↦ (1 : ℝ)) n b| < 1} = {0} := by
  ext n
  simp only [mem_ofPred_eq, mem_singleton_iff, birkhoffSum_not_const_one,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact ⟨fun h ↦ Nat.lt_one_iff.mp (by exact_mod_cast h), fun h ↦ by subst h; norm_num⟩

/-- Negative witness showing the zero-mean hypothesis in Atkinson's recurrence theorem is
essential: for `f b = 1` on `(Bool, uniformBoolMeasure)` under `Bool.not`,
`{n : ℕ | |birkhoffSum Bool.not (fun _ ↦ (1 : ℝ)) n b| < 1}` is finite. -/
theorem not_infinite_birkhoffSum_not_const_one (b : Bool) :
    ¬ {n : ℕ | |birkhoffSum Bool.not (fun _ ↦ (1 : ℝ)) n b| < 1}.Infinite := by
  rw [setOf_abs_birkhoffSum_not_const_one_lt_one b]
  exact Set.not_infinite.mpr (finite_singleton 0)

/-- Domain-authentic nontrivial separation witness for Atkinson's recurrence theorem: on the
nontrivial probability space `(Bool, uniformBoolMeasure)` with the ergodic map `Bool.not`, there
exist both an integrable zero-mean cocycle satisfying infinite recurrence to `(-ε, ε)` for every
`ε > 0`, and an integrable nonzero-mean cocycle failing recurrence for `ε = 1`. -/
theorem exists_nontrivial_atkinson_witnesses :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X → X) (f g : X → ℝ),
      Nontrivial X ∧ Ergodic T μ ∧ Integrable f μ ∧ Integrable g μ ∧
        (∫ x, f x ∂μ = 0) ∧ (∫ x, g x ∂μ ≠ 0) ∧
        (∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → {n : ℕ | 1 ≤ n ∧ |birkhoffSum T f n x| < ε}.Infinite) ∧
        (∀ x : X, ¬ {n : ℕ | |birkhoffSum T g n x| < 1}.Infinite) :=
  ⟨Bool, inferInstance, uniformBoolMeasure, inferInstance, Bool.not, boolSignObs, fun _ ↦ 1,
    inferInstance, ergodic_not_uniformBoolMeasure, .of_finite, .of_finite,
    integral_boolSignObs_uniformBoolMeasure,
    by rw [integral_const_one_uniformBoolMeasure]; norm_num,
    Eventually.of_forall fun b _ hε ↦ infinite_birkhoffSum_not_boolSignObs b hε,
    not_infinite_birkhoffSum_not_const_one⟩

end AtkinsonWitnesses

end MeasureTheory
