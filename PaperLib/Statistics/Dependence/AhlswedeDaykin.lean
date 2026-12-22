module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Continuous Ahlswede–Daykin Four-Functions Theorem on Product Measures

Continuous extensions of the Ahlswede–Daykin four-functions inequality (Ahlswede and Daykin 1978)
to $\sigma$-finite Borel measures on $\mathbb{R}$ and product measures
$\bigotimes_{i=0}^{d-1} \mu_i$ on $\mathbb{R}^d$:

* `ProbabilityTheory.lintegral_mul_le_of_four_functions_one`: one-dimensional continuous
  Ahlswede–Daykin inequality for measurable functions $f_1, f_2, f_3, f_4 : \mathbb{R} \to
  [0, \infty]$ with respect to any $\sigma$-finite measure $\mu$ on $\mathbb{R}$.
* `ProbabilityTheory.lintegral_pi_mul_le_of_four_functions`: multivariate continuous
  Ahlswede–Daykin inequality on `(Fin d → ℝ, Measure.pi μ)` for any family of $\sigma$-finite
  Borel measures $\mu : \mathrm{Fin}\,d \to \mathrm{Measure}\,\mathbb{R}$.

## References

* Enrique de Amo, José Juan Quesada-Molina, Manuel Úbeda-Flores, *Total positivity and
  dependence of order statistics*, arXiv:2501.08939 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal

section AhlswedeDaykinPi

private lemma fin_four_functions_sum {N : ℕ} {a₁ a₂ a₃ a₄ : Fin N → ℝ}
    (ha₁ : ∀ j, 0 ≤ a₁ j) (ha₂ : ∀ j, 0 ≤ a₂ j) (ha₃ : ∀ j, 0 ≤ a₃ j) (ha₄ : ∀ j, 0 ≤ a₄ j)
    (h : ∀ j k : Fin N, a₁ j * a₂ k ≤ a₃ (max j k) * a₄ (min j k)) :
    (∑ j, a₁ j) * (∑ k, a₂ k) ≤ (∑ j, a₃ j) * (∑ k, a₄ k) := by
  rw [mul_comm (∑ j, a₃ j)]
  exact four_functions_theorem_univ a₁ a₂ a₄ a₃ ha₁ ha₂ ha₄ ha₃
    (fun j k ↦ (h j k).trans_eq (mul_comm _ _))

private noncomputable def dyadicInterval (R : ℝ) (M : ℕ) (k : Fin (2 ^ M)) : Set ℝ :=
  Ico (-R + (k.val : ℝ) * ((2 * R) / (2 ^ M : ℕ)))
    (-R + ((k.val + 1 : ℕ) : ℝ) * ((2 * R) / (2 ^ M : ℕ)))

private lemma dyadicInterval_meas (R : ℝ) (M : ℕ) (k : Fin (2 ^ M)) :
    MeasurableSet (dyadicInterval R M k) := measurableSet_Ico

private lemma dyadicInterval_ord {R : ℝ} (hR : 0 < R) (M : ℕ) ⦃j k : Fin (2 ^ M)⦄ (hjk : j < k)
    {x y : ℝ} (hx : x ∈ dyadicInterval R M j) (hy : y ∈ dyadicInterval R M k) : x < y := by
  have hstep : 0 ≤ (2 * R) / ((2 ^ M : ℕ) : ℝ) := by positivity
  have h1 : ((j.val + 1 : ℕ) : ℝ) * ((2 * R) / (2 ^ M : ℕ)) ≤
      (k.val : ℝ) * ((2 * R) / (2 ^ M : ℕ)) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hjk)) hstep
  linarith [hx.2, hy.1]

private lemma dyadicInterval_disj {R : ℝ} (hR : 0 < R) (M : ℕ) :
    Pairwise fun j k : Fin (2 ^ M) ↦ Disjoint (dyadicInterval R M j) (dyadicInterval R M k) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro x hxj hxk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact (dyadicInterval_ord hR M hlt hxj hxk).false
  · exact (dyadicInterval_ord hR M hgt hxk hxj).false

private lemma dyadicInterval_iUnion {R : ℝ} (hR : 0 < R) (M : ℕ) :
    (⋃ k : Fin (2 ^ M), dyadicInterval R M k) = Ico (-R) R := by
  set N := 2 ^ M
  have hN_pos : 0 < N := Nat.two_pow_pos M
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set step : ℝ := (2 * R) / N
  have hstep_pos : 0 < step := div_pos (by linarith) hN_real
  have hNstep : (N : ℝ) * step = 2 * R := by dsimp [step]; field_simp [hN_real.ne']
  ext x
  simp only [dyadicInterval, mem_iUnion, mem_Ico]
  refine ⟨fun ⟨k, hx1, hx2⟩ ↦ ⟨?_, ?_⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  · have : 0 ≤ (k.val : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
    linarith
  · have : ((k.val + 1 : ℕ) : ℝ) * step ≤ (N : ℝ) * step :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt k.isLt)) hstep_pos.le
    linarith
  · have hdiv_lt : (x + R) / step < N := by
      rw [div_lt_iff₀ hstep_pos]; linarith [mul_comm step (N : ℝ)]
    set k := Nat.floor ((x + R) / step)
    have hk_lt : k < N := (Nat.floor_lt (div_nonneg (by linarith) hstep_pos.le)).mpr hdiv_lt
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have hfl : (k : ℝ) ≤ (x + R) / step := Nat.floor_le (div_nonneg (by linarith) hstep_pos.le)
      rw [le_div_iff₀ hstep_pos] at hfl
      linarith
    · have hfl : (x + R) / step < (k : ℝ) + 1 := Nat.lt_floor_add_one ((x + R) / step)
      rw [div_lt_iff₀ hstep_pos] at hfl
      have hk1 : ((k + 1 : ℕ) : ℝ) * step = ((k : ℝ) + 1) * step := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hk1]
      linarith [mul_comm step ((k : ℝ) + 1)]

private lemma dyadicInterval_refine_sub {R : ℝ} {m M : ℕ} (hmM : m ≤ M)
    (j : Fin (2 ^ m)) (k : Fin (2 ^ M)) :
    dyadicInterval R M k ⊆ dyadicInterval R m j ∨
      Disjoint (dyadicInterval R M k) (dyadicInterval R m j) := by
  set p := 2 ^ (M - m)
  have hp_pos : 0 < p := Nat.two_pow_pos (M - m)
  have hpow : 2 ^ M = 2 ^ m * p := by rw [← Nat.pow_add, Nat.add_sub_of_le hmM]
  have hstep : (2 * R) / ((2 ^ m : ℕ) : ℝ) = (p : ℝ) * ((2 * R) / ((2 ^ M : ℕ) : ℝ)) := by
    rw [hpow, Nat.cast_mul]; field_simp [(Nat.cast_pos.mpr (Nat.two_pow_pos m)).ne',
      (Nat.cast_pos.mpr hp_pos).ne']
  by_cases h_in : j.val * p ≤ k.val ∧ k.val + 1 ≤ (j.val + 1) * p
  · left
    intro x hx
    simp only [dyadicInterval, mem_Ico] at hx ⊢
    rw [hstep]
    have hnn : 0 ≤ (2 * R) / ((2 ^ M : ℕ) : ℝ) := by
      rcases le_or_gt R 0 with hR | hR
      · have hstep_le : (2 * R) / ((2 ^ M : ℕ) : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
        have hk1 : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
        rw [hk1] at hx
        have hlen : ((k.val : ℝ) + 1) * ((2 * R) / ((2 ^ M : ℕ) : ℝ)) ≤
            (k.val : ℝ) * ((2 * R) / ((2 ^ M : ℕ) : ℝ)) := by nlinarith
        linarith [hx.1, hx.2]
      · positivity
    have h1 : (j.val : ℝ) * ((p : ℝ) * ((2 * R) / ((2 ^ M : ℕ) : ℝ))) ≤
        (k.val : ℝ) * ((2 * R) / ((2 ^ M : ℕ) : ℝ)) := by
      have : (j.val : ℝ) * (p : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast h_in.1
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right this hnn
    have h2 : ((k.val + 1 : ℕ) : ℝ) * ((2 * R) / ((2 ^ M : ℕ) : ℝ)) ≤
        ((j.val + 1 : ℕ) : ℝ) * ((p : ℝ) * ((2 * R) / ((2 ^ M : ℕ) : ℝ))) := by
      have : ((k.val + 1 : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast h_in.2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right this hnn
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · right
    rw [Set.disjoint_left]
    intro x hxk hxj
    simp only [dyadicInterval, mem_Ico] at hxk hxj
    have hR : 0 < R := by
      by_contra hR0; push Not at hR0
      have hstep_le : (2 * R) / ((2 ^ M : ℕ) : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      have hk1 : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
      rw [hk1] at hxk
      have hlen : ((k.val : ℝ) + 1) * ((2 * R) / ((2 ^ M : ℕ) : ℝ)) ≤
          (k.val : ℝ) * ((2 * R) / ((2 ^ M : ℕ) : ℝ)) := by nlinarith
      linarith [hxk.1, hxk.2]
    have hstep_pos : 0 < (2 * R) / ((2 ^ M : ℕ) : ℝ) := by positivity
    rw [hstep] at hxj
    rw [not_and_or] at h_in
    rcases h_in with h1 | h2
    · push Not at h1
      have hle : ((k.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) * (p : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h1
      have hmul : ((k.val + 1 : ℕ) : ℝ) * ((2 * R) / ((2 ^ M : ℕ) : ℝ)) ≤
          (j.val : ℝ) * ((p : ℝ) * ((2 * R) / ((2 ^ M : ℕ) : ℝ))) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hle hstep_pos.le
      linarith [hxk.2, hxj.1]
    · push Not at h2
      have hle : ((j.val + 1 : ℕ) : ℝ) * (p : ℝ) ≤ (k.val : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ h2
      have hmul : ((j.val + 1 : ℕ) : ℝ) * ((p : ℝ) * ((2 * R) / ((2 ^ M : ℕ) : ℝ))) ≤
          (k.val : ℝ) * ((2 * R) / ((2 ^ M : ℕ) : ℝ)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hle hstep_pos.le
      linarith [hxk.1, hxj.2]

private lemma exists_dyadic_open_approx {ν : Measure ℝ} [IsFiniteMeasure ν]
    {R : ℝ} (hR : 0 < R) {L : ℕ} (U : Fin L → Set ℝ)
    (hU_open : ∀ l, IsOpen (U l)) (_hU_sub : ∀ l, U l ⊆ Ioo (-(R + 1)) R)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (S : Fin L → Finset (Fin (2 ^ M))),
      2 ≤ M ∧
      ∀ l : Fin L,
        (⋃ k ∈ S l, dyadicInterval R M k) ⊆ U l ∧
          ν.real ((U l ∩ Ico (-R) R) \ ⋃ k ∈ S l, dyadicInterval R M k) ≤ δ := by
  classical
  have h_one : ∀ l : Fin L, ∃ (n : ℕ) (ms : Fin n → ℕ) (js : ∀ r : Fin n, Fin (2 ^ ms r)),
      (⋃ r : Fin n, dyadicInterval R (ms r) (js r)) ⊆ U l ∧
        ν.real ((U l ∩ Ico (-R) R) \ ⋃ r : Fin n, dyadicInterval R (ms r) (js r)) ≤ δ := by
    intro l
    let Q := {p : (m : ℕ) × Fin (2 ^ m) // dyadicInterval R p.1 p.2 ⊆ U l}
    have hQ_count : Countable Q := Subtype.countable
    have hU_eq : U l ∩ Ico (-R) R = ⋃ q : Q, dyadicInterval R q.val.1 q.val.2 := by
      ext x
      simp only [mem_inter_iff, mem_iUnion]
      refine ⟨fun ⟨hx, hx_ico⟩ ↦ ?_, fun ⟨q, hxq⟩ ↦ ⟨q.property hxq, ?_⟩⟩
      · obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp (hU_open l) x hx
        set η := min ε (R - x)
        have hη_pos : 0 < η := lt_min hε_pos (by linarith [hx_ico.2])
        obtain ⟨m, hm⟩ := exists_nat_gt ((2 * R) / η)
        have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
        have h2m_pos : (0 : ℝ) < (2 ^ m : ℕ) := Nat.cast_pos.mpr (Nat.two_pow_pos m)
        have hstep_lt : (2 * R) / ((2 ^ m : ℕ) : ℝ) < η := by
          rw [div_lt_iff₀ h2m_pos]
          have h1 : 2 * R < (m : ℝ) * η := (div_lt_iff₀ hη_pos).mp hm
          have h2 : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := Nat.cast_lt.mpr hm_lt
          nlinarith
        have hx_ico' := hx_ico
        rw [← dyadicInterval_iUnion hR m, mem_iUnion] at hx_ico'
        obtain ⟨j, hxj⟩ := hx_ico'
        refine ⟨⟨⟨m, j⟩, fun y hy ↦ hball ?_⟩, hxj⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        dsimp only [dyadicInterval, mem_Ico] at hxj hy
        have hj1 : ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
        have h1 : y - x < (2 * R) / ((2 ^ m : ℕ) : ℝ) := by
          have hy2 := hy.2; rw [hj1] at hy2; linarith [hxj.1, hy2]
        have h2 : x - y < (2 * R) / ((2 ^ m : ℕ) : ℝ) := by
          have hxj2 := hxj.2; rw [hj1] at hxj2; linarith [hy.1, hxj2]
        have hstep_ε : (2 * R) / ((2 ^ m : ℕ) : ℝ) < ε := lt_of_lt_of_le hstep_lt (min_le_left _ _)
        exact ⟨by linarith, by linarith⟩
      · rw [← dyadicInterval_iUnion hR q.val.1]
        exact subset_iUnion _ q.val.2 hxq
    rcases isEmpty_or_nonempty Q with _ | hQ_ne
    · have hU_emp : U l ∩ Ico (-R) R = ∅ := by rw [hU_eq]; exact iUnion_of_empty _
      refine ⟨0, Fin.elim0, fun r ↦ Fin.elim0 r, ?_, ?_⟩
      · rw [iUnion_of_empty]; exact empty_subset _
      · rw [hU_emp, Set.empty_sdiff, measureReal_empty]; exact hδ.le
    · obtain ⟨e, he⟩ := @exists_surjective_nat Q hQ_ne hQ_count
      let W : ℕ → Set ℝ := fun n ↦ ⋃ i ≤ n, dyadicInterval R (e i).val.1 (e i).val.2
      have hW_mono : Monotone W := by
        intro a b hab x hx
        simp only [W, mem_iUnion, exists_prop] at hx ⊢
        obtain ⟨i, hi, hxi⟩ := hx
        exact ⟨i, le_trans hi hab, hxi⟩
      have hW_meas : ∀ n, MeasurableSet (W n) := fun n ↦
        MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
          dyadicInterval_meas R (e i).val.1 (e i).val.2
      have hW_union : (⋃ n : ℕ, W n) = U l ∩ Ico (-R) R := by
        rw [hU_eq]; ext x; simp only [W, mem_iUnion, exists_prop]
        refine ⟨fun ⟨_, i, _, hxi⟩ ↦ ⟨e i, hxi⟩, fun ⟨q, hxq⟩ ↦ ?_⟩
        obtain ⟨i, rfl⟩ := he q
        exact ⟨i, i, le_rfl, hxq⟩
      have hW_sub : ∀ n, W n ⊆ U l ∩ Ico (-R) R := fun n ↦ by
        rw [← hW_union]; exact subset_iUnion W n
      have h_tendsto :
          Filter.Tendsto (fun n ↦ ν.real (W n)) Filter.atTop (nhds (ν.real (U l ∩ Ico (-R) R))) :=
        (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp
          (hW_union ▸ tendsto_measure_iUnion_atTop hW_mono)
      obtain ⟨n₀, hn₀⟩ := (h_tendsto.eventually (Ioi_mem_nhds (sub_lt_self _ hδ))).exists
      have heq : (⋃ r : Fin (n₀ + 1), dyadicInterval R (e r.val).val.1 (e r.val).val.2) = W n₀ := by
        ext x; simp only [W, mem_iUnion, exists_prop]
        exact ⟨fun ⟨r, hxr⟩ ↦ ⟨r.val, Nat.le_of_lt_succ r.isLt, hxr⟩,
          fun ⟨i, hi, hxi⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, hxi⟩⟩
      refine ⟨n₀ + 1, fun r ↦ (e r.val).val.1, fun r ↦ (e r.val).val.2, ?_, ?_⟩
      · rw [heq]; exact (hW_sub n₀).trans inter_subset_left
      · rw [heq, measureReal_sdiff (μ := ν) (hW_sub n₀) (hW_meas n₀)]
        linarith
  choose n ms js hsub hdiff using h_one
  set M := max 2 ((Finset.univ : Finset (Fin L)).sup fun l ↦
    (Finset.univ : Finset (Fin (n l))).sup fun r ↦ ms l r)
  refine ⟨M, fun l ↦ Finset.univ.filter fun k : Fin (2 ^ M) ↦
      ∃ r : Fin (n l), dyadicInterval R M k ⊆ dyadicInterval R (ms l r) (js l r),
    le_max_left 2 _, fun l ↦ ?_⟩
  have hunion_eq :
      (⋃ k ∈ Finset.univ.filter (fun k : Fin (2 ^ M) ↦
          ∃ r : Fin (n l), dyadicInterval R M k ⊆ dyadicInterval R (ms l r) (js l r)),
        dyadicInterval R M k) =
      ⋃ r : Fin (n l), dyadicInterval R (ms l r) (js l r) := by
    ext x
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    refine ⟨fun ⟨_, ⟨r, hsub_r⟩, hxk⟩ ↦ ⟨r, hsub_r hxk⟩, fun ⟨r, hxr⟩ ↦ ?_⟩
    have hx_ico : x ∈ Ico (-R) R := by
      have : dyadicInterval R (ms l r) (js l r) ⊆ Ico (-R) R := by
        rw [← dyadicInterval_iUnion hR (ms l r)]; exact subset_iUnion _ (js l r)
      exact this hxr
    rw [← dyadicInterval_iUnion hR M, mem_iUnion] at hx_ico
    obtain ⟨k, hxk⟩ := hx_ico
    have hmM : ms l r ≤ M :=
      ((Finset.le_sup (Finset.mem_univ r)).trans
        (Finset.le_sup (f := fun l' ↦ (Finset.univ : Finset (Fin (n l'))).sup fun r' ↦ ms l' r')
          (Finset.mem_univ l))).trans (le_max_right 2 _)
    rcases dyadicInterval_refine_sub (R := R) hmM (js l r) k with hsub_k | hdisj_k
    · exact ⟨k, ⟨r, hsub_k⟩, hxk⟩
    · exact (Set.disjoint_left.mp hdisj_k hxk hxr).elim
  rw [hunion_eq]
  exact ⟨hsub l, hdiff l⟩

private lemma four_functions_step_roundoff {ν : Measure ℝ} [IsFiniteMeasure ν]
    {B step η δ : ℝ} (hB : 0 < B) (hstep_pos : 0 < step) (hη : 0 < η)
    (hδ_pos : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {L N : ℕ}
    {I : Fin N → Set ℝ} (hI_meas : ∀ k : Fin N, MeasurableSet (I k))
    (hI_disj : Pairwise fun j k ↦ Disjoint (I j) (I k))
    {c₁ c₂ c₃ c₄ : Fin N → ℝ}
    (hc_nonneg : ∀ k : Fin N, 0 ≤ c₁ k ∧ 0 ≤ c₂ k ∧ 0 ≤ c₃ k ∧ 0 ≤ c₄ k)
    (hc12_le_B : ∀ k : Fin N, c₁ k ≤ B ∧ c₂ k ≤ B)
    (hc34_le_B : ∀ k : Fin N, c₃ k ≤ B ∧ c₄ k ≤ B)
    (hc_step : ∀ k : Fin N, (I k).Nonempty → c₁ k * c₂ k ≤ c₃ k * c₄ k)
    (hc_cross : ∀ ⦃j k : Fin N⦄, j ≠ k → (I j).Nonempty → (I k).Nonempty →
      c₁ j * c₂ k ≤ c₃ (max j k) * c₄ (min j k))
    {g₁ g₂ g₃ g₄ : ℝ → ℝ}
    (hint₁ : Integrable g₁ ν) (hint₂ : Integrable g₂ ν)
    (hint₃ : Integrable g₃ ν) (hint₄ : Integrable g₄ ν)
    (hg₁_nonneg : ∀ x, 0 ≤ g₁ x) (hg₂_nonneg : ∀ x, 0 ≤ g₂ x)
    (hg₃_nonneg : ∀ x, 0 ≤ g₃ x) (hg₄_nonneg : ∀ x, 0 ≤ g₄ x)
    (hg₁_le : ∀ x, g₁ x ≤ B) (hg₂_le : ∀ x, g₂ x ≤ B)
    {bad : Set ℝ} (hbad_meas : MeasurableSet bad)
    (hbad_le : ν.real bad ≤ 2 * (L : ℝ) * δ)
    (hδ_le_div : δ ≤ η / (2 * (B * (L : ℝ) * (2 * (B * ν.real univ) +
      ((∫ z, g₃ z ∂ν) + step * ν.real univ) +
      ((∫ w, g₄ w ∂ν) + step * ν.real univ) + B * (L : ℝ) + 1) + 1)))
    (hgood_pt : ∀ x ∉ bad,
      g₁ x ≤ (∑ k : Fin N, (I k).indicator (fun _ ↦ c₁ k) x) + step ∧
      g₂ x ≤ (∑ k : Fin N, (I k).indicator (fun _ ↦ c₂ k) x) + step ∧
      (∑ k : Fin N, (I k).indicator (fun _ ↦ c₃ k) x) ≤ g₃ x + step ∧
      (∑ k : Fin N, (I k).indicator (fun _ ↦ c₄ k) x) ≤ g₄ x + step) :
    (∫ x, g₁ x ∂ν) * (∫ y, g₂ y ∂ν) ≤
      ((∫ z, g₃ z ∂ν) + step * ν.real univ) * ((∫ w, g₄ w ∂ν) + step * ν.real univ) +
        step * ν.real univ * (2 * (B * ν.real univ) + step * ν.real univ) + η := by
  generalize hI₁_eq : (∫ x, g₁ x ∂ν) = I₁
  generalize hI₂_eq : (∫ y, g₂ y ∂ν) = I₂
  generalize hI₃'_eq : (∫ z, g₃ z ∂ν) + step * ν.real univ = I₃'
  generalize hI₄'_eq : (∫ w, g₄ w ∂ν) + step * ν.real univ = I₄'
  have hI₁ : 0 ≤ I₁ := hI₁_eq ▸ integral_nonneg hg₁_nonneg
  have hI₂ : 0 ≤ I₂ := hI₂_eq ▸ integral_nonneg hg₂_nonneg
  have hI₃' : 0 ≤ I₃' := hI₃'_eq ▸ add_nonneg (integral_nonneg hg₃_nonneg) (by positivity)
  have hI₄' : 0 ≤ I₄' := hI₄'_eq ▸ add_nonneg (integral_nonneg hg₄_nonneg) (by positivity)
  obtain ⟨BV, hBV_eq⟩ : ∃ BV, BV = B * ν.real univ := ⟨_, rfl⟩
  have hBV : 0 ≤ BV := hBV_eq ▸ by positivity
  obtain ⟨D, hD_eq⟩ : ∃ D, D = B * (L : ℝ) * (2 * BV + I₃' + I₄' + B * (L : ℝ) + 1) + 1 :=
    ⟨_, rfl⟩
  have hD : 0 < D := hD_eq ▸ by positivity
  have hδ_le_D : δ ≤ η / (2 * D) := by
    rw [hD_eq, hBV_eq, ← hI₃'_eq, ← hI₄'_eq]; exact hδ_le_div
  let s₁ : ℝ → ℝ := fun x ↦ ∑ k : Fin N, (I k).indicator (fun _ ↦ c₁ k) x
  let s₂ : ℝ → ℝ := fun x ↦ ∑ k : Fin N, (I k).indicator (fun _ ↦ c₂ k) x
  let s₃ : ℝ → ℝ := fun x ↦ ∑ k : Fin N, (I k).indicator (fun _ ↦ c₃ k) x
  let s₄ : ℝ → ℝ := fun x ↦ ∑ k : Fin N, (I k).indicator (fun _ ↦ c₄ k) x
  have hint_fsum (s : Finset (Fin N)) (f : Fin N → ℝ → ℝ)
      (hf : ∀ k ∈ s, Integrable (f k) ν) :
      Integrable (fun x ↦ ∑ k ∈ s, f k x) ν := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
  have hint_eq_fsum (s : Finset (Fin N)) (f : Fin N → ℝ → ℝ)
      (hf : ∀ k ∈ s, Integrable (f k) ν) :
      ∫ x, (∑ k ∈ s, f k x) ∂ν = ∑ k ∈ s, ∫ x, f k x ∂ν := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
            (hint_fsum s f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
          ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]
  have hs_int (c : Fin N → ℝ) :
      Integrable (fun x ↦ ∑ k : Fin N, (I k).indicator (fun _ ↦ c k) x) ν :=
    hint_fsum _ _ fun k _ ↦
      (integrableOn_const (measure_ne_top ν _)).integrable_indicator (hI_meas k)
  have hs_nn (c : Fin N → ℝ) (hcn : ∀ k, 0 ≤ c k) (x : ℝ) :
      0 ≤ ∑ k : Fin N, (I k).indicator (fun _ ↦ c k) x :=
    Finset.sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ hcn k) x
  have hs_le_B (c : Fin N → ℝ) (hcB : ∀ k, c k ≤ B) (x : ℝ) :
      (∑ k : Fin N, (I k).indicator (fun _ ↦ c k) x) ≤ B := by
    by_cases hex : ∃ k₀ : Fin N, x ∈ I k₀
    · obtain ⟨k₀, hxk₀⟩ := hex
      have hsum : (∑ k : Fin N, (I k).indicator (fun _ ↦ c k) x) = c k₀ := by
        rw [Finset.sum_eq_single k₀]
        · exact indicator_of_mem hxk₀ _
        · intro k _ hkne
          exact indicator_of_notMem (fun hxk ↦ Set.disjoint_left.mp (hI_disj hkne) hxk hxk₀) _
        · intro hm; exact (hm (Finset.mem_univ k₀)).elim
      rw [hsum]; exact hcB k₀
    · push Not at hex
      have hsum : (∑ k : Fin N, (I k).indicator (fun _ ↦ c k) x) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (hex k) _
      rw [hsum]; exact hB.le
  have hstep_ineq : (∫ x, s₁ x ∂ν) * (∫ y, s₂ y ∂ν) ≤ (∫ z, s₃ z ∂ν) * (∫ w, s₄ w ∂ν) := by
    have hint_sum (c : Fin N → ℝ) :
        ∫ x, ∑ k : Fin N, (I k).indicator (fun _ ↦ c k) x ∂ν = ∑ k : Fin N, c k * ν.real (I k) := by
      rw [hint_eq_fsum _ _ fun k _ ↦
        (integrableOn_const (measure_ne_top ν _)).integrable_indicator (hI_meas k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_indicator_const _ (hI_meas k), smul_eq_mul, mul_comm]
    dsimp only [s₁, s₂, s₃, s₄]
    rw [hint_sum c₁, hint_sum c₂, hint_sum c₃, hint_sum c₄]
    refine fin_four_functions_sum
      (fun k ↦ mul_nonneg (hc_nonneg k).1 measureReal_nonneg)
      (fun k ↦ mul_nonneg (hc_nonneg k).2.1 measureReal_nonneg)
      (fun k ↦ mul_nonneg (hc_nonneg k).2.2.1 measureReal_nonneg)
      (fun k ↦ mul_nonneg (hc_nonneg k).2.2.2 measureReal_nonneg) ?_
    intro j k
    by_cases hj : (I j).Nonempty
    · by_cases hk : (I k).Nonempty
      · by_cases hjk : j = k
        · subst hjk; simp only [max_self, min_self]
          have h1 : (c₁ j * ν.real (I j)) * (c₂ j * ν.real (I j)) =
              (c₁ j * c₂ j) * (ν.real (I j)) ^ 2 := by ring
          have h2 : (c₃ j * ν.real (I j)) * (c₄ j * ν.real (I j)) =
              (c₃ j * c₄ j) * (ν.real (I j)) ^ 2 := by ring
          rw [h1, h2]; exact mul_le_mul_of_nonneg_right (hc_step j hj) (sq_nonneg _)
        · have h1 : (c₁ j * ν.real (I j)) * (c₂ k * ν.real (I k)) =
              (c₁ j * c₂ k) * (ν.real (I j) * ν.real (I k)) := by ring
          have h2 : (c₃ (max j k) * ν.real (I (max j k))) *
                (c₄ (min j k) * ν.real (I (min j k))) =
              (c₃ (max j k) * c₄ (min j k)) * (ν.real (I j) * ν.real (I k)) := by
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · rw [max_eq_right hlt.le, min_eq_left hlt.le]; ring
            · rw [max_eq_left hgt.le, min_eq_right hgt.le]; ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_right (hc_cross hjk hj hk)
            (mul_nonneg measureReal_nonneg measureReal_nonneg)
      · rw [not_nonempty_iff_eq_empty.mp hk, measureReal_empty, mul_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (hc_nonneg _).2.2.1 measureReal_nonneg)
          (mul_nonneg (hc_nonneg _).2.2.2 measureReal_nonneg)
    · rw [not_nonempty_iff_eq_empty.mp hj, measureReal_empty, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (hc_nonneg _).2.2.1 measureReal_nonneg)
        (mul_nonneg (hc_nonneg _).2.2.2 measureReal_nonneg)
  have hBL_nn : 0 ≤ B * (L : ℝ) := mul_nonneg hB.le (Nat.cast_nonneg L)
  obtain ⟨err, herr_eq⟩ : ∃ err, err = B * (2 * (L : ℝ) * δ) := ⟨_, rfl⟩
  have herr_nn : 0 ≤ err := herr_eq ▸ mul_nonneg hB.le (mul_nonneg (by positivity) hδ_pos.le)
  have h_upper_left (g s : ℝ → ℝ) (hg_int : Integrable g ν) (hs_i : Integrable s ν)
      (hg_le_B : ∀ x, g x ≤ B) (hs_nonneg : ∀ x, 0 ≤ s x)
      (hgood : ∀ x ∉ bad, g x ≤ s x + step) :
      ∫ x, g x ∂ν ≤ ((∫ x, s x ∂ν) + step * ν.real univ) + err := by
    have hpt : ∀ x, g x ≤ (s x + step) + bad.indicator (fun _ ↦ B) x := by
      intro x
      by_cases hxb : x ∈ bad
      · rw [indicator_of_mem hxb]; linarith [hg_le_B x, hs_nonneg x, hstep_pos]
      · rw [indicator_of_notMem hxb, add_zero]; exact hgood x hxb
    have hint_step : Integrable (fun _ : ℝ ↦ step) ν := integrable_const step
    have hint_bad : Integrable (bad.indicator (fun _ ↦ B)) ν :=
      (integrableOn_const (measure_ne_top ν _)).integrable_indicator hbad_meas
    calc ∫ x, g x ∂ν ≤ ∫ x, ((s x + step) + bad.indicator (fun _ ↦ B) x) ∂ν :=
          integral_mono hg_int ((hs_i.add hint_step).add hint_bad) hpt
      _ = ((∫ x, s x ∂ν) + step * ν.real univ) + B * ν.real bad := by
          have h1 : ∫ x, ((s x + step) + bad.indicator (fun _ ↦ B) x) ∂ν =
              (∫ x, (s x + step) ∂ν) + ∫ x, bad.indicator (fun _ ↦ B) x ∂ν :=
            integral_add (hs_i.add hint_step) hint_bad
          have h2 : ∫ x, (s x + step) ∂ν = (∫ x, s x ∂ν) + ∫ _ : ℝ, step ∂ν :=
            integral_add hs_i hint_step
          rw [h1, h2, integral_const, smul_eq_mul, mul_comm (ν.real univ) step,
            integral_indicator_const _ hbad_meas, smul_eq_mul, mul_comm (ν.real bad) B]
      _ ≤ ((∫ x, s x ∂ν) + step * ν.real univ) + err := by
          rw [herr_eq]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hbad_le hB.le) _
  have h_upper_right (s g : ℝ → ℝ) (hs_i : Integrable s ν) (hg_int : Integrable g ν)
      (hs_le_B : ∀ x, s x ≤ B) (hg_nonneg : ∀ x, 0 ≤ g x)
      (hgood : ∀ x ∉ bad, s x ≤ g x + step) :
      ∫ x, s x ∂ν ≤ ((∫ x, g x ∂ν) + step * ν.real univ) + err := by
    have hpt : ∀ x, s x ≤ (g x + step) + bad.indicator (fun _ ↦ B) x := by
      intro x
      by_cases hxb : x ∈ bad
      · rw [indicator_of_mem hxb]; linarith [hs_le_B x, hg_nonneg x, hstep_pos]
      · rw [indicator_of_notMem hxb, add_zero]; exact hgood x hxb
    have hint_step : Integrable (fun _ : ℝ ↦ step) ν := integrable_const step
    have hint_bad : Integrable (bad.indicator (fun _ ↦ B)) ν :=
      (integrableOn_const (measure_ne_top ν _)).integrable_indicator hbad_meas
    calc ∫ x, s x ∂ν ≤ ∫ x, ((g x + step) + bad.indicator (fun _ ↦ B) x) ∂ν :=
          integral_mono hs_i ((hg_int.add hint_step).add hint_bad) hpt
      _ = ((∫ x, g x ∂ν) + step * ν.real univ) + B * ν.real bad := by
          have h1 : ∫ x, ((g x + step) + bad.indicator (fun _ ↦ B) x) ∂ν =
              (∫ x, (g x + step) ∂ν) + ∫ x, bad.indicator (fun _ ↦ B) x ∂ν :=
            integral_add (hg_int.add hint_step) hint_bad
          have h2 : ∫ x, (g x + step) ∂ν = (∫ x, g x ∂ν) + ∫ _ : ℝ, step ∂ν :=
            integral_add hg_int hint_step
          rw [h1, h2, integral_const, smul_eq_mul, mul_comm (ν.real univ) step,
            integral_indicator_const _ hbad_meas, smul_eq_mul, mul_comm (ν.real bad) B]
      _ ≤ ((∫ x, g x ∂ν) + step * ν.real univ) + err := by
          rw [herr_eq]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hbad_le hB.le) _
  have hI1_le : I₁ ≤ ((∫ x, s₁ x ∂ν) + step * ν.real univ) + err :=
    hI₁_eq ▸ h_upper_left g₁ s₁ hint₁ (hs_int c₁) hg₁_le (hs_nn c₁ fun k ↦ (hc_nonneg k).1)
      fun x hx ↦ (hgood_pt x hx).1
  have hI2_le : I₂ ≤ ((∫ y, s₂ y ∂ν) + step * ν.real univ) + err :=
    hI₂_eq ▸ h_upper_left g₂ s₂ hint₂ (hs_int c₂) hg₂_le (hs_nn c₂ fun k ↦ (hc_nonneg k).2.1)
      fun x hx ↦ (hgood_pt x hx).2.1
  have hS3_le : ∫ z, s₃ z ∂ν ≤ I₃' + err :=
    hI₃'_eq ▸ h_upper_right s₃ g₃ (hs_int c₃) hint₃ (hs_le_B c₃ fun k ↦ (hc34_le_B k).1) hg₃_nonneg
      fun x hx ↦ (hgood_pt x hx).2.2.1
  have hS4_le : ∫ w, s₄ w ∂ν ≤ I₄' + err :=
    hI₄'_eq ▸ h_upper_right s₄ g₄ (hs_int c₄) hint₄ (hs_le_B c₄ fun k ↦ (hc34_le_B k).2) hg₄_nonneg
      fun x hx ↦ (hgood_pt x hx).2.2.2
  have hS1_nn : 0 ≤ ∫ x, s₁ x ∂ν := integral_nonneg (hs_nn c₁ fun k ↦ (hc_nonneg k).1)
  have hS2_nn : 0 ≤ ∫ y, s₂ y ∂ν := integral_nonneg (hs_nn c₂ fun k ↦ (hc_nonneg k).2.1)
  have hS3_nn : 0 ≤ ∫ z, s₃ z ∂ν := integral_nonneg (hs_nn c₃ fun k ↦ (hc_nonneg k).2.2.1)
  have hS4_nn : 0 ≤ ∫ w, s₄ w ∂ν := integral_nonneg (hs_nn c₄ fun k ↦ (hc_nonneg k).2.2.2)
  have hS1_le_BV : ∫ x, s₁ x ∂ν ≤ BV := by
    calc ∫ x, s₁ x ∂ν ≤ ∫ _ : ℝ, B ∂ν :=
          integral_mono (hs_int c₁) (integrable_const B) (hs_le_B c₁ fun k ↦ (hc12_le_B k).1)
      _ = BV := by rw [integral_const, smul_eq_mul, mul_comm, ← hBV_eq]
  have hS2_le_BV : ∫ y, s₂ y ∂ν ≤ BV := by
    calc ∫ y, s₂ y ∂ν ≤ ∫ _ : ℝ, B ∂ν :=
          integral_mono (hs_int c₂) (integrable_const B) (hs_le_B c₂ fun k ↦ (hc12_le_B k).2)
      _ = BV := by rw [integral_const, smul_eq_mul, mul_comm, ← hBV_eq]
  have hI1_le_BV : I₁ ≤ BV := by
    rw [← hI₁_eq]
    calc ∫ x, g₁ x ∂ν ≤ ∫ _ : ℝ, B ∂ν := integral_mono hint₁ (integrable_const B) hg₁_le
      _ = BV := by rw [integral_const, smul_eq_mul, mul_comm, ← hBV_eq]
  have hI2_le_BV : I₂ ≤ BV := by
    rw [← hI₂_eq]
    calc ∫ y, g₂ y ∂ν ≤ ∫ _ : ℝ, B ∂ν := integral_mono hint₂ (integrable_const B) hg₂_le
      _ = BV := by rw [integral_const, smul_eq_mul, mul_comm, ← hBV_eq]
  have herr_half : 2 * err ≤ B * (L : ℝ) := by
    calc 2 * err = B * (L : ℝ) * (4 * δ) := by rw [herr_eq]; ring
      _ ≤ B * (L : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) hBL_nn
      _ = B * (L : ℝ) := mul_one _
  have herr_eta : err * (2 * BV + I₃' + I₄' + 2 * err) ≤ η := by
    have h1 : err ≤ B * (L : ℝ) * (η / D) := by
      calc err = 2 * (B * (L : ℝ)) * δ := by rw [herr_eq]; ring
        _ ≤ 2 * (B * (L : ℝ)) * (η / (2 * D)) :=
              mul_le_mul_of_nonneg_left hδ_le_D (mul_nonneg zero_le_two hBL_nn)
        _ = B * (L : ℝ) * (η / D) := by field_simp [hD.ne']
    have h2 : 2 * BV + I₃' + I₄' + 2 * err ≤ 2 * BV + I₃' + I₄' + B * (L : ℝ) + 1 := by linarith
    have h3 : B * (L : ℝ) * (2 * BV + I₃' + I₄' + 2 * err) ≤ D := by
      have : B * (L : ℝ) * (2 * BV + I₃' + I₄' + 2 * err) ≤
          B * (L : ℝ) * (2 * BV + I₃' + I₄' + B * (L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left h2 hBL_nn
      linarith [hD_eq]
    have hsum_nn : 0 ≤ 2 * BV + I₃' + I₄' + 2 * err := by linarith
    calc err * (2 * BV + I₃' + I₄' + 2 * err)
        ≤ (B * (L : ℝ) * (η / D)) * (2 * BV + I₃' + I₄' + 2 * err) :=
          mul_le_mul_of_nonneg_right h1 hsum_nn
      _ = (B * (L : ℝ) * (2 * BV + I₃' + I₄' + 2 * err)) * (η / D) := by ring
      _ ≤ D * (η / D) := mul_le_mul_of_nonneg_right h3 (div_nonneg hη.le hD.le)
      _ = η := mul_div_cancel₀ η hD.ne'
  have hS_nn : 0 ≤ step * ν.real univ := by positivity
  set J₁ := max (I₁ - step * ν.real univ) 0
  set J₂ := max (I₂ - step * ν.real univ) 0
  have hJ1_nn : 0 ≤ J₁ := le_max_right _ _
  have hJ2_nn : 0 ≤ J₂ := le_max_right _ _
  have hI1_le_J1 : I₁ ≤ J₁ + step * ν.real univ := by
    linarith [le_max_left (I₁ - step * ν.real univ) 0]
  have hI2_le_J2 : I₂ ≤ J₂ + step * ν.real univ := by
    linarith [le_max_left (I₂ - step * ν.real univ) 0]
  have hJ1_le : J₁ ≤ (∫ x, s₁ x ∂ν) + err :=
    max_le (by linarith) (add_nonneg hS1_nn herr_nn)
  have hJ2_le : J₂ ≤ (∫ y, s₂ y ∂ν) + err :=
    max_le (by linarith) (add_nonneg hS2_nn herr_nn)
  have hJ1_le_BV : J₁ ≤ BV := max_le (by linarith) hBV
  have hJ2_le_BV : J₂ ≤ BV := max_le (by linarith) hBV
  have hJ12_le : J₁ * J₂ ≤ I₃' * I₄' + η := by
    calc J₁ * J₂
        ≤ ((∫ x, s₁ x ∂ν) + err) * ((∫ y, s₂ y ∂ν) + err) :=
          mul_le_mul hJ1_le hJ2_le hJ2_nn (add_nonneg hS1_nn herr_nn)
      _ = (∫ x, s₁ x ∂ν) * (∫ y, s₂ y ∂ν) +
            err * ((∫ x, s₁ x ∂ν) + (∫ y, s₂ y ∂ν) + err) := by ring
      _ ≤ (∫ z, s₃ z ∂ν) * (∫ w, s₄ w ∂ν) + err * (2 * BV + err) :=
          add_le_add hstep_ineq
            (mul_le_mul_of_nonneg_left (by linarith [hS1_le_BV, hS2_le_BV]) herr_nn)
      _ ≤ (I₃' + err) * (I₄' + err) + err * (2 * BV + err) :=
          add_le_add_left (mul_le_mul hS3_le hS4_le hS4_nn (add_nonneg hI₃' herr_nn)) _
      _ = I₃' * I₄' + err * (2 * BV + I₃' + I₄' + 2 * err) := by ring
      _ ≤ I₃' * I₄' + η := add_le_add_right herr_eta _
  calc I₁ * I₂
      ≤ (J₁ + step * ν.real univ) * (J₂ + step * ν.real univ) :=
        mul_le_mul hI1_le_J1 hI2_le_J2 hI₂ (add_nonneg hJ1_nn hS_nn)
    _ = J₁ * J₂ + step * ν.real univ * (J₁ + J₂ + step * ν.real univ) := by ring
    _ ≤ (I₃' * I₄' + η) + step * ν.real univ * (2 * BV + step * ν.real univ) :=
        add_le_add hJ12_le
          (mul_le_mul_of_nonneg_left (by linarith [hJ1_le_BV, hJ2_le_BV]) hS_nn)
    _ = I₃' * I₄' + step * ν.real univ * (2 * (B * ν.real univ) + step * ν.real univ) + η := by
        rw [hBV_eq]; ring

private lemma four_functions_grid_approx {ν : Measure ℝ} [IsFiniteMeasure ν]
    {R₀ R B step η : ℝ} (hB : 0 < B) (hR_eq : R = R₀ + 2) (hR : 0 < R)
    (hstep_pos : 0 < step) (hη : 0 < η)
    {K : ℕ} (hK : 1 ≤ K) (hKstep : (K : ℝ) * step = B)
    {g₁ g₂ g₃ g₄ : ℝ → ℝ}
    (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hg₃_meas : Measurable g₃) (hg₄_meas : Measurable g₄)
    (hint₁ : Integrable g₁ ν) (hint₂ : Integrable g₂ ν)
    (hint₃ : Integrable g₃ ν) (hint₄ : Integrable g₄ ν)
    (hg₁_nonneg : ∀ x, 0 ≤ g₁ x) (hg₂_nonneg : ∀ x, 0 ≤ g₂ x)
    (hg₃_nonneg : ∀ x, 0 ≤ g₃ x) (hg₄_nonneg : ∀ x, 0 ≤ g₄ x)
    (hg₁_le : ∀ x, g₁ x ≤ B) (hg₂_le : ∀ x, g₂ x ≤ B)
    (hg₃_le : ∀ x, g₃ x ≤ B) (hg₄_le : ∀ x, g₄ x ≤ B)
    (hg_supp : ∀ x, x ∉ Icc (-R₀) R₀ → g₁ x = 0 ∧ g₂ x = 0 ∧ g₃ x = 0 ∧ g₄ x = 0)
    (h4 : ∀ x y : ℝ, g₁ x * g₂ y ≤ g₃ (max x y) * g₄ (min x y)) :
    (∫ x, g₁ x ∂ν) * (∫ y, g₂ y ∂ν) ≤
      ((∫ z, g₃ z ∂ν) + step * ν.real univ) * ((∫ w, g₄ w ∂ν) + step * ν.real univ) +
        step * ν.real univ * (2 * (B * ν.real univ) + step * ν.real univ) + η := by
  classical
  let idx : (ℝ → ℝ) → ℝ → Fin K := fun g x ↦
    ⟨min (Nat.floor (g x / step)) (K - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
      (Nat.sub_lt hK zero_lt_one)⟩
  have hidx_meas (g : ℝ → ℝ) (hm : Measurable g) (j : Fin K) :
      MeasurableSet {x : ℝ | idx g x = j} := by
    have hfl : Measurable fun x ↦ Nat.floor (g x / step) := (hm.div_const step).nat_floor
    have heq : {x : ℝ | idx g x = j} = (fun x ↦ min (Nat.floor (g x / step)) (K - 1)) ⁻¹'
        {j.val} := by
      ext x; simp [idx, Fin.ext_iff]
    rw [heq]
    exact (hfl.min measurable_const) (measurableSet_singleton j.val)
  have hidx_bounds (g : ℝ → ℝ) (h0 : ∀ x, 0 ≤ g x) (hle : ∀ x, g x ≤ B) (x : ℝ) :
      ((idx g x).val : ℝ) * step ≤ g x ∧ g x ≤ (((idx g x).val + 1 : ℕ) : ℝ) * step := by
    dsimp [idx]
    constructor
    · have h1 : ((min (Nat.floor (g x / step)) (K - 1) : ℕ) : ℝ) ≤
          (Nat.floor (g x / step) : ℝ) :=
        Nat.cast_le.mpr (Nat.min_le_left _ _)
      have h2 : (Nat.floor (g x / step) : ℝ) ≤ g x / step :=
        Nat.floor_le (div_nonneg (h0 x) hstep_pos.le)
      rw [← le_div_iff₀ hstep_pos]; exact h1.trans h2
    · by_cases htop : K - 1 ≤ Nat.floor (g x / step)
      · rw [min_eq_right htop]
        have hK_eq : ((K - 1 + 1 : ℕ) : ℝ) = (K : ℝ) := by
          have : K - 1 + 1 = K := Nat.sub_add_cancel hK; rw [this]
        rw [hK_eq, hKstep]; exact hle x
      · push Not at htop
        rw [min_eq_left htop.le]
        have hfl : g x / step < ((Nat.floor (g x / step) : ℝ) + 1) :=
          Nat.lt_floor_add_one (g x / step)
        rw [div_lt_iff₀ hstep_pos] at hfl
        push_cast; linarith [mul_comm step ((Nat.floor (g x / step) : ℝ) + 1)]
  let tupleIdx : ℝ → Fin K × Fin K × Fin K × Fin K := fun x ↦
    (idx g₁ x, idx g₂ x, idx g₃ x, idx g₄ x)
  let eqTuple : Equiv (Fin K × Fin K × Fin K × Fin K) (Fin (K * (K * (K * K)))) :=
    ((Equiv.refl (Fin K)).prodCongr ((Equiv.refl (Fin K)).prodCongr finProdFinEquiv)).trans
      (((Equiv.refl (Fin K)).prodCongr finProdFinEquiv).trans finProdFinEquiv)
  obtain ⟨L, hL_eq⟩ : ∃ L, L = K * (K * (K * K)) := ⟨_, rfl⟩
  subst hL_eq
  let E : Fin (K * (K * (K * K))) → Set ℝ := fun l ↦ {x ∈ Ico (-R) R | tupleIdx x = eqTuple.symm l}
  have hE_meas : ∀ l, MeasurableSet (E l) := by
    intro l
    obtain ⟨⟨j₁, j₂, j₃, j₄⟩, hleq⟩ : ∃ t, eqTuple.symm l = t := ⟨eqTuple.symm l, rfl⟩
    have heq : E l = Ico (-R) R ∩ ({x | idx g₁ x = j₁} ∩ ({x | idx g₂ x = j₂} ∩
        ({x | idx g₃ x = j₃} ∩ {x | idx g₄ x = j₄}))) := by
      ext x; simp [E, tupleIdx, hleq]
    rw [heq]
    exact measurableSet_Ico.inter
      ((hidx_meas g₁ hg₁_meas j₁).inter ((hidx_meas g₂ hg₂_meas j₂).inter
        ((hidx_meas g₃ hg₃_meas j₃).inter (hidx_meas g₄ hg₄_meas j₄))))
  set D := B * ((K * (K * (K * K)) : ℕ) : ℝ) * (2 * (B * ν.real univ) +
    ((∫ z, g₃ z ∂ν) + step * ν.real univ) +
    ((∫ w, g₄ w ∂ν) + step * ν.real univ) + B * ((K * (K * (K * K)) : ℕ) : ℝ) + 1) + 1
  have hD : 0 < D := by
    have hI3nn : 0 ≤ (∫ z, g₃ z ∂ν) + step * ν.real univ :=
      add_nonneg (integral_nonneg hg₃_nonneg) (by positivity)
    have hI4nn : 0 ≤ (∫ w, g₄ w ∂ν) + step * ν.real univ :=
      add_nonneg (integral_nonneg hg₄_nonneg) (by positivity)
    dsimp only [D]; positivity
  set δ := min (1 / 4) (η / (2 * D))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hδ_le_div : δ ≤ η / (2 * D) := min_le_right _ _
  have h_open : ∀ l, ∃ U : Set ℝ,
      E l ⊆ U ∧ IsOpen U ∧ U ⊆ Ioo (-(R + 1)) R ∧ ν.real (U \ E l) ≤ δ := by
    intro l
    obtain ⟨U₀, hEU₀, hU₀_open, _, hU₀_diff⟩ :=
      (hE_meas l).exists_isOpen_sdiff_lt (measure_ne_top ν _)
        (ENNReal.ofReal_pos.mpr hδ_pos).ne'
    refine ⟨U₀ ∩ Ioo (-(R + 1)) R,
      subset_inter hEU₀ fun _ hx ↦ ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      hU₀_open.inter isOpen_Ioo, inter_subset_right, ?_⟩
    calc ν.real ((U₀ ∩ Ioo (-(R + 1)) R) \ E l) ≤ ν.real (U₀ \ E l) :=
          measureReal_mono (Set.sdiff_subset_sdiff_left inter_subset_left)
      _ ≤ δ := by rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hδ_pos.le hU₀_diff.le
  choose U hEU hU_open hU_sub hU_diff using h_open
  obtain ⟨M, S_dyad, hM2, hV⟩ := exists_dyadic_open_approx (ν := ν) hR U hU_open hU_sub hδ_pos
  let N := 2 ^ M
  let I : Fin N → Set ℝ := dyadicInterval R M
  obtain ⟨S_dyad', hS_dyad'⟩ : ∃ S_dyad' : Fin (K * (K * (K * K))) → Finset (Fin N),
      S_dyad' = fun l ↦ (S_dyad l).filter fun k ↦ (I k ∩ E l).Nonempty := ⟨_, rfl⟩
  have hmem_S' (l) (k : Fin N) : k ∈ S_dyad' l ↔ k ∈ S_dyad l ∧ (I k ∩ E l).Nonempty := by
    rw [hS_dyad']; exact Finset.mem_filter
  let V : Fin (K * (K * (K * K))) → Set ℝ := fun l ↦ ⋃ k ∈ S_dyad' l, I k
  have hV_sub : ∀ l, V l ⊆ U l := fun l ↦
    iUnion₂_subset fun k hk ↦
      show I k ⊆ U l from
        (subset_iUnion₂ (s := fun k _ ↦ dyadicInterval R M k) k ((hmem_S' l k).mp hk).1).trans
          (hV l).1
  have hE_sdiff_V : ∀ l, E l \ V l ⊆ (U l ∩ Ico (-R) R) \ ⋃ k ∈ S_dyad l, I k := by
    intro l x hx
    refine ⟨⟨hEU l hx.1, hx.1.1⟩, fun hxU ↦ hx.2 ?_⟩
    simp only [V, mem_iUnion, exists_prop] at hxU ⊢
    obtain ⟨k, hkS, hxk⟩ := hxU
    exact ⟨k, (hmem_S' l k).mpr ⟨hkS, ⟨x, hxk, hx.1⟩⟩, hxk⟩
  have hI_meas : ∀ k : Fin N, MeasurableSet (I k) := dyadicInterval_meas R M
  have hI_disj : Pairwise fun j k ↦ Disjoint (I j) (I k) := dyadicInterval_disj hR M
  have hI_ord : ∀ ⦃j k : Fin N⦄, j < k → ∀ x ∈ I j, ∀ y ∈ I k, x ≤ y :=
    fun _ _ hjk _ hx _ hy ↦ (dyadicInterval_ord hR M hjk hx hy).le
  have hI_sub_ico : ∀ k : Fin N, I k ⊆ Ico (-R) R := fun k ↦ by
    rw [← dyadicInterval_iUnion hR M]; exact subset_iUnion _ k
  have h_cell : ∀ k : Fin N, (I k).Nonempty → ∃ l, (I k ∩ E l).Nonempty := by
    intro k ⟨x, hxk⟩
    exact ⟨eqTuple (tupleIdx x), ⟨x, hxk, hI_sub_ico k hxk, by simp⟩⟩
  let l_of : Fin N → Fin (K * (K * (K * K))) := fun k ↦
    if hS : ∃ l, k ∈ S_dyad' l then hS.choose
    else if hk : (I k).Nonempty then (h_cell k hk).choose
    else eqTuple (⟨0, hK⟩, ⟨0, hK⟩, ⟨0, hK⟩, ⟨0, hK⟩)
  have hl_of_spec : ∀ k : Fin N, (I k).Nonempty → (I k ∩ E (l_of k)).Nonempty := by
    intro k hk
    dsimp [l_of]
    by_cases hS : ∃ l, k ∈ S_dyad' l
    · rw [dite_eq_left hS]
      exact ((hmem_S' _ k).mp hS.choose_spec).2
    · rw [dite_eq_right hS, dite_eq_left hk]
      exact (h_cell k hk).choose_spec
  let val₁ : Fin (K * (K * (K * K))) → ℝ := fun l ↦ (((eqTuple.symm l).1).val : ℝ) * step
  let val₂ : Fin (K * (K * (K * K))) → ℝ := fun l ↦ (((eqTuple.symm l).2.1).val : ℝ) * step
  let val₃ : Fin (K * (K * (K * K))) → ℝ :=
    fun l ↦ ((((eqTuple.symm l).2.2.1).val + 1 : ℕ) : ℝ) * step
  let val₄ : Fin (K * (K * (K * K))) → ℝ :=
    fun l ↦ ((((eqTuple.symm l).2.2.2).val + 1 : ℕ) : ℝ) * step
  let c₁ : Fin N → ℝ := fun k ↦ if (I k).Nonempty then val₁ (l_of k) else 0
  let c₂ : Fin N → ℝ := fun k ↦ if (I k).Nonempty then val₂ (l_of k) else 0
  let c₃ : Fin N → ℝ := fun k ↦ if (I k).Nonempty then val₃ (l_of k) else 0
  let c₄ : Fin N → ℝ := fun k ↦ if (I k).Nonempty then val₄ (l_of k) else 0
  have hval_le_B : ∀ l, val₃ l ≤ B ∧ val₄ l ≤ B := by
    intro l
    constructor
    · dsimp [val₃]
      have h1 : (((eqTuple.symm l).2.2.1).val + 1 : ℕ) ≤ K :=
        Nat.succ_le_of_lt ((eqTuple.symm l).2.2.1).isLt
      calc ((((eqTuple.symm l).2.2.1).val + 1 : ℕ) : ℝ) * step ≤ (K : ℝ) * step :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hstep_pos.le
        _ = B := hKstep
    · dsimp [val₄]
      have h1 : (((eqTuple.symm l).2.2.2).val + 1 : ℕ) ≤ K :=
        Nat.succ_le_of_lt ((eqTuple.symm l).2.2.2).isLt
      calc ((((eqTuple.symm l).2.2.2).val + 1 : ℕ) : ℝ) * step ≤ (K : ℝ) * step :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hstep_pos.le
        _ = B := hKstep
  have hval12_le_B : ∀ l, val₁ l ≤ B ∧ val₂ l ≤ B := by
    intro l
    constructor
    · dsimp [val₁]
      have h1 : (((eqTuple.symm l).1).val : ℕ) ≤ K := ((eqTuple.symm l).1).isLt.le
      calc (((eqTuple.symm l).1).val : ℝ) * step ≤ (K : ℝ) * step :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hstep_pos.le
        _ = B := hKstep
    · dsimp [val₂]
      have h1 : (((eqTuple.symm l).2.1).val : ℕ) ≤ K := ((eqTuple.symm l).2.1).isLt.le
      calc (((eqTuple.symm l).2.1).val : ℝ) * step ≤ (K : ℝ) * step :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hstep_pos.le
        _ = B := hKstep
  have hc_ineq : ∀ l (x : ℝ), x ∈ E l →
      val₁ l ≤ g₁ x ∧ val₂ l ≤ g₂ x ∧ g₃ x ≤ val₃ l ∧ g₄ x ≤ val₄ l := by
    intro l x hxl
    simp only [E, Set.mem_ofPred_eq] at hxl
    have h1 : (eqTuple.symm l).1 = idx g₁ x := by rw [← hxl.2]
    have h2 : (eqTuple.symm l).2.1 = idx g₂ x := by rw [← hxl.2]
    have h3 : (eqTuple.symm l).2.2.1 = idx g₃ x := by rw [← hxl.2]
    have h4' : (eqTuple.symm l).2.2.2 = idx g₄ x := by rw [← hxl.2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [val₁]; rw [h1]; exact (hidx_bounds g₁ hg₁_nonneg hg₁_le x).1
    · dsimp [val₂]; rw [h2]; exact (hidx_bounds g₂ hg₂_nonneg hg₂_le x).1
    · dsimp [val₃]; rw [h3]; exact (hidx_bounds g₃ hg₃_nonneg hg₃_le x).2
    · dsimp [val₄]; rw [h4']; exact (hidx_bounds g₄ hg₄_nonneg hg₄_le x).2
  have hc_nonneg : ∀ k : Fin N, 0 ≤ c₁ k ∧ 0 ≤ c₂ k ∧ 0 ≤ c₃ k ∧ 0 ≤ c₄ k := by
    intro k; dsimp [c₁, c₂, c₃, c₄, val₁, val₂, val₃, val₄]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> positivity
  have hc12_le_B : ∀ k : Fin N, c₁ k ≤ B ∧ c₂ k ≤ B := by
    intro k; dsimp [c₁, c₂]
    refine ⟨?_, ?_⟩ <;> split_ifs
    · exact (hval12_le_B _).1
    · exact hB.le
    · exact (hval12_le_B _).2
    · exact hB.le
  have hc34_le_B : ∀ k : Fin N, c₃ k ≤ B ∧ c₄ k ≤ B := by
    intro k; dsimp [c₃, c₄]
    refine ⟨?_, ?_⟩ <;> split_ifs
    · exact (hval_le_B _).1
    · exact hB.le
    · exact (hval_le_B _).2
    · exact hB.le
  have hc_step : ∀ k : Fin N, (hk : (I k).Nonempty) → c₁ k * c₂ k ≤ c₃ k * c₄ k := by
    intro k hk
    dsimp [c₁, c₂, c₃, c₄]; split_ifs
    obtain ⟨x, _, hxl⟩ := hl_of_spec k hk
    obtain ⟨h1, h2, h3, h4'⟩ := hc_ineq (l_of k) x hxl
    have h4x := h4 x x; rw [max_self, min_self] at h4x
    exact (mul_le_mul h1 h2 (by dsimp [val₂]; positivity) (hg₁_nonneg x)).trans
      (h4x.trans (mul_le_mul h3 h4' (hg₄_nonneg x) (by dsimp [val₃]; positivity)))
  have hc_cross : ∀ ⦃j k : Fin N⦄, j ≠ k → (I j).Nonempty → (I k).Nonempty →
      c₁ j * c₂ k ≤ c₃ (max j k) * c₄ (min j k) := by
    intro j k hjk hj hk
    obtain ⟨xj, hxjI, hxjE⟩ := hl_of_spec j hj
    obtain ⟨xk, hxkI, hxkE⟩ := hl_of_spec k hk
    obtain ⟨h1j, h2j, h3j, h4j⟩ := hc_ineq (l_of j) xj hxjE
    obtain ⟨h1k, h2k, h3k, h4k⟩ := hc_ineq (l_of k) xk hxkE
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le]
      dsimp [c₁, c₂, c₃, c₄]; split_ifs
      have hxy : xj ≤ xk := hI_ord hlt xj hxjI xk hxkI
      have h4xy := h4 xj xk; rw [max_eq_right hxy, min_eq_left hxy] at h4xy
      exact (mul_le_mul h1j h2k (by dsimp [val₂]; positivity) (hg₁_nonneg xj)).trans
        (h4xy.trans (mul_le_mul h3k h4j (hg₄_nonneg xj) (by dsimp [val₃]; positivity)))
    · rw [max_eq_left hgt.le, min_eq_right hgt.le]
      dsimp [c₁, c₂, c₃, c₄]; split_ifs
      have hxy : xk ≤ xj := hI_ord hgt xk hxkI xj hxjI
      have h4xy := h4 xj xk; rw [max_eq_left hxy, min_eq_right hxy] at h4xy
      exact (mul_le_mul h1j h2k (by dsimp [val₂]; positivity) (hg₁_nonneg xj)).trans
        (h4xy.trans (mul_le_mul h3j h4k (hg₄_nonneg xk) (by dsimp [val₃]; positivity)))
  let bad : Set ℝ := ⋃ l, ((E l \ V l) ∪ (V l \ E l))
  have hbad_meas : MeasurableSet bad :=
    MeasurableSet.iUnion fun l ↦
      ((hE_meas l).diff (MeasurableSet.biUnion (S_dyad' l).countable_toSet
        fun k _ ↦ hI_meas k)).union
      ((MeasurableSet.biUnion (S_dyad' l).countable_toSet fun k _ ↦ hI_meas k).diff (hE_meas l))
  have hbad_le : ν.real bad ≤ 2 * ((K * (K * (K * K)) : ℕ) : ℝ) * δ := by
    have h1 : ν.real bad ≤ ∑ l, ν.real ((E l \ V l) ∪ (V l \ E l)) :=
      measureReal_iUnion_fintype_le _
    have h2 : ∀ l, ν.real ((E l \ V l) ∪ (V l \ E l)) ≤ 2 * δ := by
      intro l
      have hVl2 : ν.real ((U l ∩ Ico (-R) R) \ ⋃ k ∈ S_dyad l, I k) ≤ δ := (hV l).2
      have ha : ν.real (E l \ V l) ≤ δ :=
        (measureReal_mono (hE_sdiff_V l)).trans hVl2
      have hb : ν.real (V l \ E l) ≤ δ :=
        (measureReal_mono (Set.sdiff_subset_sdiff_left (hV_sub l))).trans (hU_diff l)
      linarith [measureReal_union_le (μ := ν) (E l \ V l) (V l \ E l)]
    calc ν.real bad ≤ ∑ l, ν.real ((E l \ V l) ∪ (V l \ E l)) := h1
      _ ≤ ∑ _l : Fin (K * (K * (K * K))), (2 * δ) := Finset.sum_le_sum fun l _ ↦ h2 l
      _ = 2 * ((K * (K * (K * K)) : ℕ) : ℝ) * δ := by simp; ring
  have hgood_pt : ∀ x ∉ bad,
      g₁ x ≤ (∑ k : Fin N, (I k).indicator (fun _ ↦ c₁ k) x) + step ∧
      g₂ x ≤ (∑ k : Fin N, (I k).indicator (fun _ ↦ c₂ k) x) + step ∧
      (∑ k : Fin N, (I k).indicator (fun _ ↦ c₃ k) x) ≤ g₃ x + step ∧
      (∑ k : Fin N, (I k).indicator (fun _ ↦ c₄ k) x) ≤ g₄ x + step := by
    intro x hxbad
    have hx_not_l : ∀ l, x ∉ (E l \ V l) ∪ (V l \ E l) := by
      intro l hxl; exact hxbad (mem_iUnion.mpr ⟨l, hxl⟩)
    by_cases hxR : x ∈ Ico (-R) R
    · set l := eqTuple (tupleIdx x)
      have hxE : x ∈ E l := ⟨hxR, by simp [l]⟩
      have hxV : x ∈ V l := by
        by_contra hxV; exact hx_not_l l (Or.inl ⟨hxE, hxV⟩)
      simp only [V, mem_iUnion, exists_prop] at hxV
      obtain ⟨k₀, hk₀S, hxk₀⟩ := hxV
      have hk₀_ne : (I k₀).Nonempty := ⟨x, hxk₀⟩
      have hS₀ : ∃ l', k₀ ∈ S_dyad' l' := ⟨l, hk₀S⟩
      have hk₀_l_of : k₀ ∈ S_dyad' (l_of k₀) := by
        dsimp [l_of]; rw [dite_eq_left hS₀]; exact hS₀.choose_spec
      have hxV' : x ∈ V (l_of k₀) := subset_biUnion_of_mem hk₀_l_of hxk₀
      have hxE' : x ∈ E (l_of k₀) := by
        by_contra hxE'; exact hx_not_l (l_of k₀) (Or.inr ⟨hxV', hxE'⟩)
      have hl_eq : l_of k₀ = l := by
        have h1 : tupleIdx x = eqTuple.symm (l_of k₀) := hxE'.2
        have h2 : tupleIdx x = eqTuple.symm l := hxE.2
        exact eqTuple.symm.injective (h1.symm.trans h2)
      have hsum_k₀ (c : Fin N → ℝ) :
          (∑ k : Fin N, (I k).indicator (fun _ ↦ c k) x) = c k₀ := by
        rw [Finset.sum_eq_single k₀]
        · exact indicator_of_mem hxk₀ _
        · intro k _ hkne
          exact indicator_of_notMem (fun hxk ↦ Set.disjoint_left.mp (hI_disj hkne) hxk hxk₀) _
        · intro hmem; exact (hmem (Finset.mem_univ k₀)).elim
      rw [hsum_k₀ c₁, hsum_k₀ c₂, hsum_k₀ c₃, hsum_k₀ c₄]
      dsimp [c₁, c₂, c₃, c₄]
      split_ifs
      rw [hl_eq]
      have h1_idx : (eqTuple.symm l).1 = idx g₁ x := by simp [l, tupleIdx]
      have h2_idx : (eqTuple.symm l).2.1 = idx g₂ x := by simp [l, tupleIdx]
      have h3_idx : (eqTuple.symm l).2.2.1 = idx g₃ x := by simp [l, tupleIdx]
      have h4_idx : (eqTuple.symm l).2.2.2 = idx g₄ x := by simp [l, tupleIdx]
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [val₁]; rw [h1_idx]
        have hidx1 : g₁ x ≤ (((idx g₁ x).val + 1 : ℕ) : ℝ) * step :=
          (hidx_bounds g₁ hg₁_nonneg hg₁_le x).2
        push_cast at hidx1
        linarith
      · dsimp [val₂]; rw [h2_idx]
        have hidx2 : g₂ x ≤ (((idx g₂ x).val + 1 : ℕ) : ℝ) * step :=
          (hidx_bounds g₂ hg₂_nonneg hg₂_le x).2
        push_cast at hidx2
        linarith
      · dsimp [val₃]; rw [h3_idx]; push_cast
        have hidx3 : ((idx g₃ x).val : ℝ) * step ≤ g₃ x :=
          (hidx_bounds g₃ hg₃_nonneg hg₃_le x).1
        have hmul3 : (((idx g₃ x).val : ℝ) + 1) * step =
            ((idx g₃ x).val : ℝ) * step + step := by ring
        linarith
      · dsimp [val₄]; rw [h4_idx]; push_cast
        have hidx4 : ((idx g₄ x).val : ℝ) * step ≤ g₄ x :=
          (hidx_bounds g₄ hg₄_nonneg hg₄_le x).1
        have hmul4 : (((idx g₄ x).val : ℝ) + 1) * step =
            ((idx g₄ x).val : ℝ) * step + step := by ring
        linarith
    · have hxR₀ : x ∉ Icc (-R₀) R₀ :=
        fun h ↦ hxR ⟨by linarith [h.1, hR_eq], by linarith [h.2, hR_eq]⟩
      obtain ⟨hg1_0, hg2_0, hg3_0, hg4_0⟩ := hg_supp x hxR₀
      have hsum_0 (c : Fin N → ℝ) : (∑ k : Fin N, (I k).indicator (fun _ ↦ c k) x) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (fun hxk ↦ hxR (hI_sub_ico k hxk)) _
      rw [hsum_0 c₁, hsum_0 c₂, hsum_0 c₃, hsum_0 c₄, hg1_0, hg2_0, hg3_0, hg4_0]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact four_functions_step_roundoff hB hstep_pos hη hδ_pos (min_le_left _ _)
    hI_meas hI_disj hc_nonneg hc12_le_B hc34_le_B hc_step hc_cross
    hint₁ hint₂ hint₃ hint₄ hg₁_nonneg hg₂_nonneg hg₃_nonneg hg₄_nonneg hg₁_le hg₂_le
    hbad_meas hbad_le hδ_le_div hgood_pt

private lemma four_functions_finite_real_of_bounded {ν : Measure ℝ} [IsFiniteMeasure ν]
    {R₀ B : ℝ} (hR₀ : 0 ≤ R₀) (hB : 0 < B)
    {g₁ g₂ g₃ g₄ : ℝ → ℝ}
    (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hg₃_meas : Measurable g₃) (hg₄_meas : Measurable g₄)
    (hg₁_nonneg : ∀ x, 0 ≤ g₁ x) (hg₂_nonneg : ∀ x, 0 ≤ g₂ x)
    (hg₃_nonneg : ∀ x, 0 ≤ g₃ x) (hg₄_nonneg : ∀ x, 0 ≤ g₄ x)
    (hg₁_le : ∀ x, g₁ x ≤ B) (hg₂_le : ∀ x, g₂ x ≤ B)
    (hg₃_le : ∀ x, g₃ x ≤ B) (hg₄_le : ∀ x, g₄ x ≤ B)
    (hg_supp : ∀ x, x ∉ Icc (-R₀) R₀ → g₁ x = 0 ∧ g₂ x = 0 ∧ g₃ x = 0 ∧ g₄ x = 0)
    (h4 : ∀ x y : ℝ, g₁ x * g₂ y ≤ g₃ (max x y) * g₄ (min x y)) :
    (∫ x, g₁ x ∂ν) * (∫ y, g₂ y ∂ν) ≤ (∫ z, g₃ z ∂ν) * (∫ w, g₄ w ∂ν) := by
  have hR : 0 < R₀ + 2 := by linarith
  have hg_int (g : ℝ → ℝ) (hm : Measurable g) (h0 : ∀ x, 0 ≤ g x) (hle : ∀ x, g x ≤ B) :
      Integrable g ν :=
    Integrable.of_bound hm.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  have hint₁ := hg_int g₁ hg₁_meas hg₁_nonneg hg₁_le
  have hint₂ := hg_int g₂ hg₂_meas hg₂_nonneg hg₂_le
  have hint₃ := hg_int g₃ hg₃_meas hg₃_nonneg hg₃_le
  have hint₄ := hg_int g₄ hg₄_meas hg₄_nonneg hg₄_le
  suffices h_grid : ∀ K : ℕ, 1 ≤ K →
      (∫ x, g₁ x ∂ν) * (∫ y, g₂ y ∂ν) ≤
        ((∫ z, g₃ z ∂ν) + (B / K) * ν.real univ) * ((∫ w, g₄ w ∂ν) + (B / K) * ν.real univ) +
          (B / K) * ν.real univ * (2 * (B * ν.real univ) + (B / K) * ν.real univ) by
    have h_lim : Filter.Tendsto (fun K : ℕ ↦
        ((∫ z, g₃ z ∂ν) + (B / ((K + 1 : ℕ) : ℝ)) * ν.real univ) *
          ((∫ w, g₄ w ∂ν) + (B / ((K + 1 : ℕ) : ℝ)) * ν.real univ) +
          (B / ((K + 1 : ℕ) : ℝ)) * ν.real univ *
            (2 * (B * ν.real univ) + (B / ((K + 1 : ℕ) : ℝ)) * ν.real univ))
        Filter.atTop (nhds ((∫ z, g₃ z ∂ν) * (∫ w, g₄ w ∂ν))) := by
      have h0 : Filter.Tendsto (fun K : ℕ ↦ (B / ((K + 1 : ℕ) : ℝ)) * ν.real univ)
          Filter.atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).comp
          (Filter.tendsto_add_atTop_nat 1)).mul_const _
      simpa using ((tendsto_const_nhds.add h0).mul (tendsto_const_nhds.add h0)).add
        (h0.mul (tendsto_const_nhds.add h0))
    exact ge_of_tendsto' h_lim fun K ↦ h_grid (K + 1) (Nat.succ_pos K)
  intro K hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hstep_pos : 0 < B / (K : ℝ) := div_pos hB hK_pos
  have hKstep : (K : ℝ) * (B / (K : ℝ)) = B := by field_simp [hK_pos.ne']
  exact le_of_forall_pos_le_add fun η hη ↦
    four_functions_grid_approx hB rfl hR hstep_pos hη hK hKstep
      hg₁_meas hg₂_meas hg₃_meas hg₄_meas hint₁ hint₂ hint₃ hint₄
      hg₁_nonneg hg₂_nonneg hg₃_nonneg hg₄_nonneg hg₁_le hg₂_le hg₃_le hg₄_le hg_supp h4

/-- **One-dimensional continuous Ahlswede–Daykin four-functions inequality**: for any
$\sigma$-finite measure $\mu$ on $\mathbb{R}$ and Borel-measurable functions
$f_1, f_2, f_3, f_4 : \mathbb{R} \to [0, \infty]$ satisfying
$f_1(x) f_2(y) \le f_3(\max(x, y)) f_4(\min(x, y))$ for all $x, y \in \mathbb{R}$,
$(\int f_1 \, d\mu)(\int f_2 \, d\mu) \le (\int f_3 \, d\mu)(\int f_4 \, d\mu)$. -/
theorem lintegral_mul_le_of_four_functions_one (μ : Measure ℝ) [SigmaFinite μ]
    {f₁ f₂ f₃ f₄ : ℝ → ℝ≥0∞}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (h4 : ∀ x y : ℝ, f₁ x * f₂ y ≤ f₃ (max x y) * f₄ (min x y)) :
    (∫⁻ x, f₁ x ∂μ) * (∫⁻ y, f₂ y ∂μ) ≤ (∫⁻ z, f₃ z ∂μ) * (∫⁻ w, f₄ w ∂μ) := by
  by_cases h10 : (∫⁻ x, f₁ x ∂μ) = 0
  · simp [h10]
  by_cases h20 : (∫⁻ y, f₂ y ∂μ) = 0
  · simp [h20]
  have h1_supp : μ {x | f₁ x ≠ 0} ≠ 0 := by
    intro h0; exact h10 ((lintegral_eq_zero_iff hf₁).mpr h0)
  have h2_supp : μ {y | f₂ y ≠ 0} ≠ 0 := by
    intro h0; exact h20 ((lintegral_eq_zero_iff hf₂).mpr h0)
  have h4ne : (∫⁻ w, f₄ w ∂μ) ≠ 0 := by
    intro h40
    have h4_supp : μ {w | f₄ w ≠ 0} = 0 := (lintegral_eq_zero_iff hf₄).mp h40
    have hdiff : ({x | f₁ x ≠ 0} \ {w | f₄ w ≠ 0}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact h1_supp (measure_mono_null hemp h4_supp)
    obtain ⟨x₁, hx₁, hx₁_4⟩ := hdiff
    simp only [Set.mem_ofPred_eq, Classical.not_not] at hx₁ hx₁_4
    have hsub : {y | f₂ y ≠ 0} ⊆ {w | f₄ w ≠ 0} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy ⊢
      have hpt := h4 x₁ y
      rcases le_total x₁ y with hxy | hyx
      · rw [max_eq_right hxy, min_eq_left hxy, hx₁_4, mul_zero, nonpos_iff_eq_zero,
          mul_eq_zero] at hpt
        exact absurd (hpt.resolve_left hx₁) hy
      · rw [max_eq_left hyx, min_eq_right hyx] at hpt
        intro h4y
        rw [h4y, mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at hpt
        exact absurd (hpt.resolve_left hx₁) hy
    exact h2_supp (measure_mono_null hsub h4_supp)
  have h3ne : (∫⁻ z, f₃ z ∂μ) ≠ 0 := by
    intro h30
    have h3_supp : μ {z | f₃ z ≠ 0} = 0 := (lintegral_eq_zero_iff hf₃).mp h30
    have hdiff : ({x | f₂ x ≠ 0} \ {z | f₃ z ≠ 0}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact h2_supp (measure_mono_null hemp h3_supp)
    obtain ⟨y₁, hy₁, hy₁_3⟩ := hdiff
    simp only [Set.mem_ofPred_eq, Classical.not_not] at hy₁ hy₁_3
    have hsub : {x | f₁ x ≠ 0} ⊆ {z | f₃ z ≠ 0} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hpt := h4 x y₁
      rcases le_total y₁ x with hyx | hxy
      · rw [max_eq_left hyx, min_eq_right hyx] at hpt
        intro h3x
        rw [h3x, zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at hpt
        exact absurd (hpt.resolve_left hx) hy₁
      · rw [max_eq_right hxy, min_eq_left hxy, hy₁_3, zero_mul, nonpos_iff_eq_zero,
          mul_eq_zero] at hpt
        exact absurd (hpt.resolve_left hx) hy₁
    exact h1_supp (measure_mono_null hsub h3_supp)
  by_cases h3top : (∫⁻ z, f₃ z ∂μ) = ⊤
  · rw [h3top, ENNReal.top_mul h4ne]; exact le_top
  by_cases h4top : (∫⁻ w, f₄ w ∂μ) = ⊤
  · rw [h4top, ENNReal.mul_top h3ne]; exact le_top
  let E : ℕ → Set ℝ := fun n ↦
    spanningSets μ n ∩ Icc (-((n + 1 : ℕ) : ℝ)) (n + 1 : ℕ) ∩
      {x | f₃ x ≤ ((n + 1 : ℕ) : ℝ≥0∞) ∧ f₄ x ≤ ((n + 1 : ℕ) : ℝ≥0∞)}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    ((measurableSet_spanningSets μ n).inter measurableSet_Icc).inter
      ((hf₃ measurableSet_Iic).inter (hf₄ measurableSet_Iic))
  have hE_mono : Monotone E := by
    intro a b hab x hx
    have habR : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hab 1
    have habE : ((a + 1 : ℕ) : ℝ≥0∞) ≤ ((b + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.add_le_add_right hab 1
    exact ⟨⟨monotone_spanningSets μ hab hx.1.1,
      ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩⟩,
      ⟨hx.2.1.trans habE, hx.2.2.trans habE⟩⟩
  have hE_ae : ∀ᵐ x ∂μ, x ∈ ⋃ n, E n := by
    have h3_ae := ae_lt_top hf₃ h3top
    have h4_ae := ae_lt_top hf₄ h4top
    filter_upwards [h3_ae, h4_ae] with x hx3 hx4
    rw [mem_iUnion]
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ mem_univ x)
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge |x|
    obtain ⟨n₃, hn₃⟩ := ENNReal.exists_nat_gt hx3.ne
    obtain ⟨n₄, hn₄⟩ := ENNReal.exists_nat_gt hx4.ne
    let N := max (max n₁ n₂) (max n₃ n₄)
    have hN1 : n₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hN2 : n₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    have hN3 : n₃ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
    have hN4 : n₄ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
    have habs : |x| ≤ ((N + 1 : ℕ) : ℝ) := by
      have h1 : (n₂ : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast le_trans hN2 (Nat.le_succ N)
      linarith
    have hN3_le : (n₃ : ℝ≥0∞) ≤ ((N + 1 : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr (le_trans hN3 (Nat.le_succ N))
    have hN4_le : (n₄ : ℝ≥0∞) ≤ ((N + 1 : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr (le_trans hN4 (Nat.le_succ N))
    refine ⟨N, ⟨monotone_spanningSets μ hN1 hn₁,
      ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩⟩,
      ⟨hn₃.le.trans hN3_le, hn₄.le.trans hN4_le⟩⟩
  have h_step : ∀ n : ℕ,
      (∫⁻ x, (E n).indicator (fun x ↦ min (f₁ x) ((n + 1 : ℕ) : ℝ≥0∞)) x ∂μ) *
        (∫⁻ y, (E n).indicator (fun y ↦ min (f₂ y) ((n + 1 : ℕ) : ℝ≥0∞)) y ∂μ) ≤
        (∫⁻ z, f₃ z ∂μ) * (∫⁻ w, f₄ w ∂μ) := by
    intro n
    let B : ℝ := ((n + 1 : ℕ) : ℝ)
    have hB : 0 < B := by dsimp [B]; positivity
    let ν : Measure ℝ := μ.restrict (E n)
    have hν_fin : IsFiniteMeasure ν := by
      refine ⟨lt_of_le_of_lt ?_ (measure_spanningSets_lt_top μ n)⟩
      rw [Measure.restrict_apply_univ]
      exact measure_mono (inter_subset_left.trans inter_subset_left)
    let g (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ :=
      (E n).indicator (fun t ↦ (min (f t) ((n + 1 : ℕ) : ℝ≥0∞)).toReal) x
    have hg_meas {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (g f) :=
      ((hf.min measurable_const).ennreal_toReal).indicator (hE_meas n)
    have hg_nonneg (f : ℝ → ℝ≥0∞) (x : ℝ) : 0 ≤ g f x :=
      indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) x
    have hg_le (f : ℝ → ℝ≥0∞) (x : ℝ) : g f x ≤ B := by
      dsimp [g]; by_cases hx : x ∈ E n
      · rw [indicator_of_mem hx]
        have hle : min (f x) ((n + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal B := by
          rw [ENNReal.ofReal_natCast]; exact min_le_right _ _
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB.le)
      · rw [indicator_of_notMem hx]; exact hB.le
    have hg_supp : ∀ x ∉ Icc (-B) B, g f₁ x = 0 ∧ g f₂ x = 0 ∧ g f₃ x = 0 ∧ g f₄ x = 0 := by
      intro x hx
      have hxE : x ∉ E n := fun h ↦ hx h.1.2
      simp [g, hxE]
    have hg4 : ∀ x y : ℝ, g f₁ x * g f₂ y ≤ g f₃ (max x y) * g f₄ (min x y) := by
      intro x y
      by_cases hx : x ∈ E n
      · by_cases hy : y ∈ E n
        · have hmax : max x y ∈ E n := by
            rcases le_total x y with hxy | hyx
            · rwa [max_eq_right hxy]
            · rwa [max_eq_left hyx]
          have hmin : min x y ∈ E n := by
            rcases le_total x y with hxy | hyx
            · rwa [min_eq_left hxy]
            · rwa [min_eq_right hyx]
          dsimp [g]
          rw [indicator_of_mem hx, indicator_of_mem hy,
            indicator_of_mem hmax, indicator_of_mem hmin,
            ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
          refine ENNReal.toReal_mono
            (ENNReal.mul_ne_top
              (ne_top_of_le_ne_top (ENNReal.natCast_ne_top (n + 1)) (min_le_right _ _))
              (ne_top_of_le_ne_top (ENNReal.natCast_ne_top (n + 1)) (min_le_right _ _))) ?_
          rw [min_eq_left hmax.2.1, min_eq_left hmin.2.2]
          exact (mul_le_mul' (min_le_left _ _) (min_le_left _ _)).trans (h4 x y)
        · dsimp [g]; rw [indicator_of_notMem hy, mul_zero]
          exact mul_nonneg (hg_nonneg f₃ _) (hg_nonneg f₄ _)
      · dsimp [g]; rw [indicator_of_notMem hx, zero_mul]
        exact mul_nonneg (hg_nonneg f₃ _) (hg_nonneg f₄ _)
    have hreal := four_functions_finite_real_of_bounded (ν := ν) hB.le hB
      (hg_meas hf₁) (hg_meas hf₂) (hg_meas hf₃) (hg_meas hf₄)
      (hg_nonneg f₁) (hg_nonneg f₂) (hg_nonneg f₃) (hg_nonneg f₄)
      (hg_le f₁) (hg_le f₂) (hg_le f₃) (hg_le f₄) hg_supp hg4
    have hconv (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
        ENNReal.ofReal (∫ x, g f x ∂ν) =
          ∫⁻ x, (E n).indicator (fun t ↦ min (f t) ((n + 1 : ℕ) : ℝ≥0∞)) x ∂μ := by
      have hint : Integrable (g f) ν :=
        Integrable.of_bound (hg_meas hf).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (hg_nonneg f x)]; exact hg_le f x)
      rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hg_nonneg f)),
        lintegral_indicator (hE_meas n)]
      refine setLIntegral_congr_fun (hE_meas n) fun x hx ↦ ?_
      dsimp [g]; rw [indicator_of_mem hx,
        ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top (ENNReal.natCast_ne_top (n + 1)) (min_le_right _ _))]
    have h3_le : ∫⁻ z, (E n).indicator (fun t ↦ min (f₃ t) ((n + 1 : ℕ) : ℝ≥0∞)) z ∂μ ≤
        ∫⁻ z, f₃ z ∂μ :=
      lintegral_mono fun z ↦ indicator_le' (fun _ _ ↦ min_le_left _ _) (fun _ _ ↦ zero_le) z
    have h4_le : ∫⁻ w, (E n).indicator (fun t ↦ min (f₄ t) ((n + 1 : ℕ) : ℝ≥0∞)) w ∂μ ≤
        ∫⁻ w, f₄ w ∂μ :=
      lintegral_mono fun w ↦ indicator_le' (fun _ _ ↦ min_le_left _ _) (fun _ _ ↦ zero_le) w
    calc (∫⁻ x, (E n).indicator (fun t ↦ min (f₁ t) ((n + 1 : ℕ) : ℝ≥0∞)) x ∂μ) *
          (∫⁻ y, (E n).indicator (fun t ↦ min (f₂ t) ((n + 1 : ℕ) : ℝ≥0∞)) y ∂μ)
        = ENNReal.ofReal ((∫ x, g f₁ x ∂ν) * (∫ y, g f₂ y ∂ν)) := by
            rw [ENNReal.ofReal_mul (integral_nonneg (hg_nonneg f₁)), hconv f₁ hf₁, hconv f₂ hf₂]
      _ ≤ ENNReal.ofReal ((∫ z, g f₃ z ∂ν) * (∫ w, g f₄ w ∂ν)) :=
            ENNReal.ofReal_le_ofReal hreal
      _ = (∫⁻ z, (E n).indicator (fun t ↦ min (f₃ t) ((n + 1 : ℕ) : ℝ≥0∞)) z ∂μ) *
            (∫⁻ w, (E n).indicator (fun t ↦ min (f₄ t) ((n + 1 : ℕ) : ℝ≥0∞)) w ∂μ) := by
            rw [ENNReal.ofReal_mul (integral_nonneg (hg_nonneg f₃)), hconv f₃ hf₃, hconv f₄ hf₄]
      _ ≤ (∫⁻ z, f₃ z ∂μ) * (∫⁻ w, f₄ w ∂μ) := mul_le_mul' h3_le h4_le
  have hsup_eq (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
      (⨆ n : ℕ, ∫⁻ x, (E n).indicator (fun t ↦ min (f t) ((n + 1 : ℕ) : ℝ≥0∞)) x ∂μ) =
        ∫⁻ x, f x ∂μ := by
    have hmono : Monotone fun n : ℕ ↦
        (E n).indicator (fun t ↦ min (f t) ((n + 1 : ℕ) : ℝ≥0∞)) := by
      intro a b hab x
      dsimp only
      by_cases hx : x ∈ E a
      · rw [indicator_of_mem hx, indicator_of_mem (hE_mono hab hx)]
        exact min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hab 1)
      · rw [indicator_of_notMem hx]; exact zero_le
    rw [← lintegral_iSup (fun n ↦ (hf.min measurable_const).indicator (hE_meas n)) hmono]
    refine lintegral_congr_ae ?_
    filter_upwards [hE_ae] with x hx
    rw [mem_iUnion] at hx
    obtain ⟨n₀, hn₀⟩ := hx
    refine le_antisymm (iSup_le fun n ↦ indicator_le' (fun _ _ ↦ min_le_left _ _)
      (fun _ _ ↦ zero_le) x) ?_
    rcases eq_top_or_lt_top (f x) with htop | hlt
    · rw [htop]
      refine (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).ge
      obtain ⟨m, hm⟩ := exists_nat_ge (r : ℝ)
      let N := max n₀ m
      refine le_trans ?_ (le_iSup (fun k ↦ (E k).indicator
        (fun t ↦ min (f t) ((k + 1 : ℕ) : ℝ≥0∞)) x) N)
      rw [indicator_of_mem (hE_mono (le_max_left _ _) hn₀), htop, min_eq_right le_top]
      have hrm : (r : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hm
      exact hrm.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) (Nat.le_succ N)))
    · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hlt.ne
      let N := max n₀ m
      refine le_trans ?_ (le_iSup (fun k ↦ (E k).indicator
        (fun t ↦ min (f t) ((k + 1 : ℕ) : ℝ≥0∞)) x) N)
      rw [indicator_of_mem (hE_mono (le_max_left _ _) hn₀),
        min_eq_left (hm.le.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) (Nat.le_succ N))))]
  rw [← hsup_eq f₁ hf₁, ← hsup_eq f₂ hf₂, ENNReal.iSup_mul]
  refine iSup_le fun n₁ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun n₂ ↦ ?_
  let N := max n₁ n₂
  have hm₁ : (∫⁻ x, (E n₁).indicator (fun t ↦ min (f₁ t) ((n₁ + 1 : ℕ) : ℝ≥0∞)) x ∂μ) ≤
      (∫⁻ x, (E N).indicator (fun t ↦ min (f₁ t) ((N + 1 : ℕ) : ℝ≥0∞)) x ∂μ) := by
    refine lintegral_mono fun x ↦ ?_
    dsimp only
    by_cases hx : x ∈ E n₁
    · rw [indicator_of_mem hx, indicator_of_mem (hE_mono (le_max_left _ _) hx)]
      exact min_le_min_left _ (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_left n₁ n₂) 1))
    · rw [indicator_of_notMem hx]; exact zero_le
  have hm₂ : (∫⁻ y, (E n₂).indicator (fun t ↦ min (f₂ t) ((n₂ + 1 : ℕ) : ℝ≥0∞)) y ∂μ) ≤
      (∫⁻ y, (E N).indicator (fun t ↦ min (f₂ t) ((N + 1 : ℕ) : ℝ≥0∞)) y ∂μ) := by
    refine lintegral_mono fun y ↦ ?_
    dsimp only
    by_cases hy : y ∈ E n₂
    · rw [indicator_of_mem hy, indicator_of_mem (hE_mono (le_max_right _ _) hy)]
      exact min_le_min_left _ (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_right n₁ n₂) 1))
    · rw [indicator_of_notMem hy]; exact zero_le
  exact (mul_le_mul' hm₁ hm₂).trans (h_step N)

/-- **Multivariate continuous Ahlswede–Daykin four-functions inequality on product measures**:
for any family $\mu : \mathrm{Fin}\,d \to \mathrm{Measure}\,\mathbb{R}$ of $\sigma$-finite Borel
measures and Borel-measurable functions $f_1, f_2, f_3, f_4 : \mathbb{R}^d \to [0, \infty]$
satisfying $f_1(x) f_2(y) \le f_3(x \sqcup y) f_4(x \sqcap y)$ for all $x, y \in \mathbb{R}^d$,
$(\int f_1 \, d\bigotimes_i \mu_i)(\int f_2 \, d\bigotimes_i \mu_i) \le
(\int f_3 \, d\bigotimes_i \mu_i)(\int f_4 \, d\bigotimes_i \mu_i)$. -/
theorem lintegral_pi_mul_le_of_four_functions {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, SigmaFinite (μ i)]
    {f₁ f₂ f₃ f₄ : (Fin d → ℝ) → ℝ≥0∞}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (h4 : ∀ x y : Fin d → ℝ, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) :
    (∫⁻ x, f₁ x ∂Measure.pi μ) * (∫⁻ y, f₂ y ∂Measure.pi μ) ≤
      (∫⁻ z, f₃ z ∂Measure.pi μ) * (∫⁻ w, f₄ w ∂Measure.pi μ) := by
  induction d with
  | zero =>
    have huniv : (Measure.pi μ) univ = 1 := by simp
    rw [lintegral_unique f₁, lintegral_unique f₂, lintegral_unique f₃, lintegral_unique f₄,
      huniv, mul_one, mul_one, mul_one, mul_one]
    have hpt := h4 default default
    convert hpt
  | succ d ih =>
    have htail_sf : ∀ i : Fin d, SigmaFinite (Fin.tail μ i) :=
      fun i ↦ ‹∀ j : Fin (d + 1), SigmaFinite (μ j)› i.succ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have he_symm (t : ℝ) (z : Fin d → ℝ) : e.symm (t, z) = Fin.cons t z := by
      ext k; refine Fin.cases ?_ ?_ k <;> simp [e]
    have hmp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi (Fin.tail μ))) :=
      measurePreserving_piFinSuccAbove μ 0
    have hfactor (f : (Fin (d + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
        ∫⁻ x, f x ∂Measure.pi μ =
          ∫⁻ t, (∫⁻ x', f (e.symm (t, x')) ∂Measure.pi (Fin.tail μ)) ∂(μ 0) := by
      rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
      exact lintegral_prod (μ := μ 0) (ν := Measure.pi (Fin.tail μ))
        (f := fun p : ℝ × (Fin d → ℝ) ↦ f (e.symm p)) (hf.comp e.symm.measurable).aemeasurable
    let g (f : (Fin (d + 1) → ℝ) → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
      ∫⁻ x', f (e.symm (t, x')) ∂Measure.pi (Fin.tail μ)
    have hg_meas {f : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) : Measurable (g f) :=
      Measurable.lintegral_prod_right' (ν := Measure.pi (Fin.tail μ))
        (hf.comp e.symm.measurable)
    have hg4 : ∀ s t : ℝ, g f₁ s * g f₂ t ≤ g f₃ (max s t) * g f₄ (min s t) := by
      intro s t
      refine ih (Fin.tail μ)
        ((hf₁.comp e.symm.measurable).comp ((measurable_const (a := s)).prodMk measurable_id))
        ((hf₂.comp e.symm.measurable).comp ((measurable_const (a := t)).prodMk measurable_id))
        ((hf₃.comp e.symm.measurable).comp
          ((measurable_const (a := max s t)).prodMk measurable_id))
        ((hf₄.comp e.symm.measurable).comp
          ((measurable_const (a := min s t)).prodMk measurable_id)) ?_
      intro x' y'
      rw [he_symm, he_symm, he_symm, he_symm]
      have hsup : (Fin.cons s x' : Fin (d + 1) → ℝ) ⊔ Fin.cons t y' =
          Fin.cons (max s t) (x' ⊔ y' : Fin d → ℝ) := by
        ext k; refine Fin.cases ?_ ?_ k <;> simp
      have hinf : (Fin.cons s x' : Fin (d + 1) → ℝ) ⊓ Fin.cons t y' =
          Fin.cons (min s t) (x' ⊓ y' : Fin d → ℝ) := by
        ext k; refine Fin.cases ?_ ?_ k <;> simp
      rw [← hsup, ← hinf]
      exact h4 (Fin.cons s x') (Fin.cons t y')
    rw [hfactor f₁ hf₁, hfactor f₂ hf₂, hfactor f₃ hf₃, hfactor f₄ hf₄]
    exact lintegral_mul_le_of_four_functions_one (μ 0)
      (hg_meas hf₁) (hg_meas hf₂) (hg_meas hf₃) (hg_meas hf₄) hg4

end AhlswedeDaykinPi

end ProbabilityTheory
