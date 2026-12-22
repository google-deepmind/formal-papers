module

public import PaperLib.Analysis.BoundedVariation.VariableWiener.Norm
public import PaperLib.Analysis.BoundedVariation.VariableWiener.SchauderTent

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Closed `c₀` Subspaces in `WBV_{p(·)}[a, b]`

Uses the weighted dyadic Faber–Schauder expansion from
`PaperLib.Analysis.BoundedVariation.VariableWiener.SchauderTent` to construct a continuous,
antilipschitz linear embedding `C₀(ℕ, ℝ) →L[ℝ] WBVSpace a b p` whenever `p` is bounded away from
`1` and `∞` (`1 < p₀ ≤ p ≤ M`) and log-Hölder continuous on some nondegenerate subinterval
`[c, d] ⊆ [a, b]`, yielding a closed linear subspace of `WBVSpace a b p` linearly homeomorphic
to `C₀(ℕ, ℝ)`.

## Main declarations

- `VariableWiener.exists_closedSubmodule_cle_c0`: closed copy of `C₀(ℕ, ℝ)` in `WBVSpace a b p`
  under local uniform bounds `1 < p₀ ≤ p ≤ M` and log-Hölder continuity on `[c, d] ⊆ [a, b]`.
- `VariableWiener.exists_closedSubmodule_cle_c0_of_const`: specialization when `p = p₀ > 1` on
  `[c, d] ⊆ [a, b]`.

## References

* Ani Ozbetelashvili, Shalva Zviadadze, *On the generalized Wiener bounded variation spaces with
  p-variable*, arXiv:2201.11537 (2022) (source licensed under CC0 1.0).
-/

namespace VariableWiener

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ZeroAtInfty

private noncomputable def dyadicPartition (c' d' : ℝ) (hcd' : c' < d') (k : ℕ) :
    Partition c' d' where
  n := 2 ^ k
  hn := by positivity
  pts := fun i ↦ dyadicPt c' (d' - c') k i.val
  strictMono := fun _ _ hij ↦ dyadicPt_strictMono (sub_pos.mpr hcd') k hij
  left_eq := by simp [dyadicPt_zero]
  right_eq := by simp [dyadicPt_two_pow_sub]

private lemma sum_sub_Ico (g : ℕ → ℝ) : ∀ {m n : ℕ}, m ≤ n →
    ∑ i ∈ Finset.Ico m n, (g (i + 1) - g i) = g n - g m := by
  intro m n hmn
  induction hmn with
  | refl => simp
  | @step _ hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma exists_norm_eq_abs_apply (u : C₀(ℕ, ℝ)) : ∃ m : ℕ, ‖u‖ = |u m| := by
  rcases eq_or_ne u 0 with rfl | hu
  · exact ⟨0, by simp⟩
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hten : Tendsto (fun n : ℕ ↦ ‖u n‖) Filter.cofinite (𝓝 0) := by
      rw [← norm_zero (E := ℝ)]
      exact (Filter.cocompact_eq_cofinite ℕ ▸ u.zero_at_infty').norm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Nat.cofinite_eq_atTop ▸ (tendsto_order.mp hten).2 (‖u‖ / 2) (by positivity))
    have hlt_max : ∃ n : ℕ, ‖u‖ / 2 < ‖u n‖ := by
      by_contra hnot; push Not at hnot
      have hle : ‖u‖ ≤ ‖u‖ / 2 :=
        (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n ↦ hnot n
      linarith
    obtain ⟨n₀, hn₀⟩ := hlt_max
    have hn₀_lt : n₀ < N := by
      by_contra hge
      exact (hN n₀ (not_lt.mp hge)).not_gt hn₀
    obtain ⟨m, hm_mem, hm_max⟩ :=
      (Finset.range N).exists_max_image (fun n ↦ ‖u n‖) ⟨n₀, Finset.mem_range.mpr hn₀_lt⟩
    refine ⟨m, le_antisymm ?_ (by simpa [Real.norm_eq_abs] using u.toBCF.norm_coe_le_norm m)⟩
    rw [← Real.norm_eq_abs]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun n ↦ ?_
    by_cases hn : n < N
    · exact hm_max n (Finset.mem_range.mpr hn)
    · exact (hN n (not_lt.mp hn)).le.trans (hn₀.le.trans (hm_max n₀ (Finset.mem_range.mpr hn₀_lt)))

private lemma wbvC0_modular_le_one {a b : ℝ} {p : ℝ → ℝ} (_hab : a < b)
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    {c d p₀ M L : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hp₀ : 1 < p₀) (hp₀M : p₀ ≤ M) (hL : 0 ≤ L)
    (hp_bounds : ∀ x ∈ Icc c d, p₀ ≤ p x ∧ p x ≤ M)
    (hp_log : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      |p x - p y| * Real.log (Real.exp 1 * (d - c) / |x - y|) ≤ L)
    (u : C₀(ℕ, ℝ)) {r : ℝ} (hr_pos : 0 < r)
    (hr_ge : (3 * max
      (4 * Real.exp L / ((2 : ℝ) ^ (1 - 1 / p₀) - 1) +
        4 * Real.exp L * ∑' k : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ k)
      (2 * ∑' k : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ k)) * ‖u‖ ≤ r) :
    let c' := (c + d) / 2
    eVarWBV p (fun x ↦ (if _ : x ∈ Icc a b then seriesVal p c' d u x else 0) / r) a b ≤ 1 := by
  classical
  intro c'
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hcc' : c < c' := by dsimp only [c']; linarith
  have hcd' : c' < d := by dsimp only [c']; linarith
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hp_cd' : ∀ x ∈ Icc c' d, p₀ ≤ p x ∧ p x ≤ M :=
    fun x hx ↦ hp_bounds x ⟨hcc'.le.trans hx.1, hx.2⟩
  set K₁ := 4 * Real.exp L / ((2 : ℝ) ^ (1 - 1 / p₀) - 1) +
    4 * Real.exp L * ∑' k : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ k
  set K₂ := 2 * ∑' k : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ k
  have hK₁_ge : 3 * K₁ * ‖u‖ ≤ r := by
    calc 3 * K₁ * ‖u‖ ≤ 3 * max K₁ K₂ * ‖u‖ := by gcongr; exact le_max_left _ _
      _ ≤ r := hr_ge
  have hK₂_ge : 3 * K₂ * ‖u‖ ≤ r := by
    calc 3 * K₂ * ‖u‖ ≤ 3 * max K₁ K₂ * ‖u‖ := by gcongr; exact le_max_right _ _
      _ ≤ r := hr_ge
  have h_ext : (fun x ↦ (if _ : x ∈ Icc a b then seriesVal p c' d u x else 0) / r) =
      fun x ↦ seriesVal p c' d u x / r := by
    ext x; split_ifs with hx
    · rfl
    · rcases not_and_or.mp hx with hlt | hgt
      · rw [seriesVal_eq_zero_of_le_left u ((not_le.mp hlt).le.trans (hac.trans hcc'.le)), zero_div]
      · rw [seriesVal_eq_zero_of_right_le u (hdb.trans (not_le.mp hgt).le), zero_div]
  rw [h_ext, eVarWBV_le_iff]
  intro P
  set S_in := Finset.univ.filter fun k : Fin P.n ↦ c ≤ P.left k ∧ P.right k ≤ d
  set S_out := Finset.univ.filter fun k : Fin P.n ↦ ¬ (c ≤ P.left k ∧ P.right k ≤ d)
  have h_split : Finset.univ = S_in ∪ S_out := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S_in, S_out]
    tauto
  have h_disj : Disjoint S_in S_out := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hq_ge1 : ∀ k : Fin P.n, 1 ≤ harmonicMeanExp p (P.left k) (P.right k) := fun k ↦
    one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k) (P.mem_Icc_right k).2
      hp.out hp1.out
  have h_in_bound : ∑ k ∈ S_in, ENNReal.ofReal (|seriesVal p c' d u (P.right k) / r -
      seriesVal p c' d u (P.left k) / r| ^ harmonicMeanExp p (P.left k) (P.right k)) ≤
      ENNReal.ofReal (1 / 3) := by
    rcases S_in.eq_empty_or_nonempty with h_empty | h_ne
    · rw [h_empty, Finset.sum_empty]; exact bot_le
    · have hterm : ∀ k ∈ S_in,
          ENNReal.ofReal (|seriesVal p c' d u (P.right k) / r -
            seriesVal p c' d u (P.left k) / r| ^ harmonicMeanExp p (P.left k) (P.right k)) ≤
          ENNReal.ofReal ((1 / 3) * ((P.right k - P.left k) / (d - c))) := fun k hk ↦ by
        obtain ⟨hck, hkd⟩ := (Finset.mem_filter.mp hk).2
        set qk := harmonicMeanExp p (P.left k) (P.right k)
        have hqk_ge1 : 1 ≤ qk := hq_ge1 k
        have hqk_pos : 0 < qk := zero_lt_one.trans_le hqk_ge1
        have hinc := abs_seriesVal_sub_le_on_Icc hp.out hcd hp₀ hp₀M hL hp_bounds hp_log u
          hck (P.left_lt_right k) hkd
        change |seriesVal p c' d u (P.right k) - seriesVal p c' d u (P.left k)| ≤
          K₁ * ‖u‖ * ((P.right k - P.left k) / (d - c)) ^ (1 / qk) at hinc
        have hδ_nn : 0 ≤ (P.right k - P.left k) / (d - c) :=
          div_nonneg (sub_nonneg.mpr (P.left_lt_right k).le) hdc.le
        have hdiv_le : |seriesVal p c' d u (P.right k) / r - seriesVal p c' d u (P.left k) / r| ≤
            (1 / 3) * ((P.right k - P.left k) / (d - c)) ^ (1 / qk) := by
          rw [← sub_div, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
          have hK1_third : K₁ * ‖u‖ ≤ r / 3 := by dsimp only [K₁] at hK₁_ge ⊢; linarith
          calc |seriesVal p c' d u (P.right k) - seriesVal p c' d u (P.left k)|
              ≤ K₁ * ‖u‖ * ((P.right k - P.left k) / (d - c)) ^ (1 / qk) := hinc
            _ ≤ (r / 3) * ((P.right k - P.left k) / (d - c)) ^ (1 / qk) :=
                mul_le_mul_of_nonneg_right hK1_third (Real.rpow_nonneg hδ_nn _)
            _ = (1 / 3) * ((P.right k - P.left k) / (d - c)) ^ (1 / qk) * r := by ring
        have hrpow_le :
            |seriesVal p c' d u (P.right k) / r - seriesVal p c' d u (P.left k) / r| ^ qk ≤
            (1 / 3) * ((P.right k - P.left k) / (d - c)) := by
          calc |seriesVal p c' d u (P.right k) / r - seriesVal p c' d u (P.left k) / r| ^ qk
              ≤ ((1 / 3) * ((P.right k - P.left k) / (d - c)) ^ (1 / qk)) ^ qk :=
                Real.rpow_le_rpow (abs_nonneg _) hdiv_le hqk_pos.le
            _ = (1 / 3 : ℝ) ^ qk * (((P.right k - P.left k) / (d - c)) ^ (1 / qk)) ^ qk :=
                Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ_nn _)
            _ ≤ (1 / 3 : ℝ) * ((P.right k - P.left k) / (d - c)) := by
                have hthird : (1 / 3 : ℝ) ^ qk ≤ 1 / 3 := by
                  calc (1 / 3 : ℝ) ^ qk ≤ (1 / 3 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hqk_ge1
                    _ = 1 / 3 := Real.rpow_one _
                have hinv_pow : (((P.right k - P.left k) / (d - c)) ^ (1 / qk)) ^ qk =
                    (P.right k - P.left k) / (d - c) := by
                  rw [← Real.rpow_mul hδ_nn, one_div_mul_cancel hqk_pos.ne', Real.rpow_one]
                rw [hinv_pow]
                exact mul_le_mul_of_nonneg_right hthird hδ_nn
        exact ENNReal.ofReal_le_ofReal hrpow_le
      have h_len_sum : ∑ k ∈ S_in, (P.right k - P.left k) ≤ d - c := by
        set kmin := S_in.min' h_ne
        set kmax := S_in.max' h_ne
        have hkmin_mem := Finset.mem_filter.mp (Finset.min'_mem S_in h_ne)
        have hkmax_mem := Finset.mem_filter.mp (Finset.max'_mem S_in h_ne)
        have h_sub_Icc : S_in ⊆ Finset.Icc kmin kmax := fun k hk ↦
          Finset.mem_Icc.mpr ⟨Finset.min'_le S_in k hk, Finset.le_max' S_in k hk⟩
        have h_sum_le : ∑ k ∈ S_in, (P.right k - P.left k) ≤
            ∑ k ∈ Finset.Icc kmin kmax, (P.right k - P.left k) :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sub_Icc fun k _ _ ↦
            sub_nonneg.mpr (P.left_lt_right k).le
        have h_minmax : kmin ≤ kmax := Finset.min'_le S_in kmax (Finset.max'_mem S_in h_ne)
        let g : ℕ → ℝ := fun i ↦ if h : i < P.n + 1 then P.pts ⟨i, h⟩ else 0
        have h_tele : ∑ k ∈ Finset.Icc kmin kmax, (P.right k - P.left k) =
            g (kmax.val + 1) - g kmin.val := by
          have h_eq_Ico : Finset.Icc kmin kmax =
              (Finset.Ico kmin.val (kmax.val + 1)).attach.image fun j ↦
                ⟨j.val, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp j.property).2 kmax.isLt⟩ := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_attach, true_and,
              Subtype.exists]
            constructor
            · intro hk
              exact ⟨k.val, Finset.mem_Ico.mpr ⟨Fin.le_def.mp hk.1,
                Nat.lt_succ_of_le (Fin.le_def.mp hk.2)⟩, rfl⟩
            · rintro ⟨i, hi, hk_eq⟩
              subst hk_eq
              rw [Finset.mem_Ico] at hi
              exact ⟨Fin.le_def.mp hi.1, Fin.le_def.mpr (Nat.lt_succ_iff.mp hi.2)⟩
          rw [h_eq_Ico, Finset.sum_image (fun j₁ _ j₂ _ h ↦ Subtype.ext (congrArg Fin.val h))]
          have hterm_g : ∀ j ∈ (Finset.Ico kmin.val (kmax.val + 1)).attach,
              (P.right ⟨j.val, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp j.property).2 kmax.isLt⟩ -
                P.left ⟨j.val, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp j.property).2 kmax.isLt⟩) =
              g (j.val + 1) - g j.val := fun j _ ↦ by
            have hj_lt : j.val < P.n :=
                Nat.lt_of_lt_of_le (Finset.mem_Ico.mp j.property).2 kmax.isLt
            rw [Partition.right_def, Partition.left_def]
            dsimp only [g, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.natAdd]
            rw [dite_eq_left (Nat.add_lt_add_right hj_lt 1),
              dite_eq_left (Nat.lt_succ_of_lt hj_lt)]
            congr 1
          rw [Finset.sum_congr rfl hterm_g, Finset.sum_attach (Finset.Ico kmin.val (kmax.val + 1))
            (fun i ↦ g (i + 1) - g i)]
          exact sum_sub_Ico g (Nat.le_succ_of_le (Fin.le_def.mp h_minmax))
        have hg_eq : g (kmax.val + 1) - g kmin.val = P.right kmax - P.left kmin := by
          rw [Partition.right_def, Partition.left_def]
          dsimp only [g, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.natAdd]
          rw [dite_eq_left (Nat.add_lt_add_right kmax.isLt 1),
            dite_eq_left (Nat.lt_succ_of_lt kmin.isLt)]
          congr 1
        calc ∑ k ∈ S_in, (P.right k - P.left k)
            ≤ ∑ k ∈ Finset.Icc kmin kmax, (P.right k - P.left k) := h_sum_le
          _ = P.right kmax - P.left kmin := h_tele.trans hg_eq
          _ ≤ d - c := sub_le_sub hkmax_mem.2.2 hkmin_mem.2.1
      calc ∑ k ∈ S_in, ENNReal.ofReal (|seriesVal p c' d u (P.right k) / r -
              seriesVal p c' d u (P.left k) / r| ^ harmonicMeanExp p (P.left k) (P.right k))
          ≤ ∑ k ∈ S_in, ENNReal.ofReal ((1 / 3) * ((P.right k - P.left k) / (d - c))) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (∑ k ∈ S_in, (1 / 3) * ((P.right k - P.left k) / (d - c))) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (P.left_lt_right k).le) hdc.le)]
        _ = ENNReal.ofReal ((1 / (3 * (d - c))) * ∑ k ∈ S_in, (P.right k - P.left k)) := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [one_div, one_div, mul_inv]; ring
        _ ≤ ENNReal.ofReal ((1 / (3 * (d - c))) * (d - c)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h_len_sum (by positivity))
        _ = ENNReal.ofReal (1 / 3) := by
            congr 1; field_simp [hdc.ne']
  set S_c := S_out.filter fun k : Fin P.n ↦ c ∈ Ico (P.left k) (P.right k)
  set S_d := S_out.filter fun k : Fin P.n ↦ d ∈ Ico (P.left k) (P.right k)
  have h_out_sub : ∀ k ∈ S_out,
      seriesVal p c' d u (P.right k) - seriesVal p c' d u (P.left k) ≠ 0 →
      k ∈ S_c ∪ S_d := by
    intro k hk hne
    have hnot : ¬ (c ≤ P.left k ∧ P.right k ≤ d) := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_union]
    by_contra h_neither
    push Not at h_neither
    have hnot_c : ¬ (P.left k ≤ c ∧ c < P.right k) :=
      fun h ↦ h_neither.1 (Finset.mem_filter.mpr ⟨hk, Set.mem_Ico.mpr h⟩)
    have hnot_d : ¬ (P.left k ≤ d ∧ d < P.right k) :=
      fun h ↦ h_neither.2 (Finset.mem_filter.mpr ⟨hk, Set.mem_Ico.mpr h⟩)
    rcases not_and_or.mp hnot with hlt_c | hgt_d
    · have hrc : P.right k ≤ c := by
        by_contra hc_lt; push Not at hc_lt
        exact hnot_c ⟨(not_le.mp hlt_c).le, hc_lt⟩
      have h1 : seriesVal p c' d u (P.right k) = 0 :=
        seriesVal_eq_zero_of_le_left u (hrc.trans hcc'.le)
      have h2 : seriesVal p c' d u (P.left k) = 0 :=
        seriesVal_eq_zero_of_le_left u ((P.left_lt_right k).le.trans (hrc.trans hcc'.le))
      exact hne (by rw [h1, h2, sub_zero])
    · have hdl : d < P.left k := by
        by_contra hld; push Not at hld
        exact hnot_d ⟨hld, not_le.mp hgt_d⟩
      have h1 : seriesVal p c' d u (P.right k) = 0 :=
        seriesVal_eq_zero_of_right_le u (hdl.le.trans (P.left_lt_right k).le)
      have h2 : seriesVal p c' d u (P.left k) = 0 :=
        seriesVal_eq_zero_of_right_le u hdl.le
      exact hne (by rw [h1, h2, sub_zero])
  have h_pt_in_Ico_card : ∀ x : ℝ,
      (S_out.filter fun k : Fin P.n ↦ x ∈ Ico (P.left k) (P.right k)).card ≤ 1 := by
    intro x
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter] at hk₁ hk₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h_le : P.right k₁ ≤ P.left k₂ :=
        P.strictMono.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
      linarith [hk₁.2.2, hk₂.2.1]
    · have h_le : P.right k₂ ≤ P.left k₁ :=
        P.strictMono.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
      linarith [hk₂.2.2, hk₁.2.1]
  have h_out_term : ∀ k ∈ S_out,
      ENNReal.ofReal (|seriesVal p c' d u (P.right k) / r -
        seriesVal p c' d u (P.left k) / r| ^ harmonicMeanExp p (P.left k) (P.right k)) ≤
      ENNReal.ofReal (1 / 3) := fun k _ ↦ by
    have hinc := abs_seriesVal_sub_le hcd' hp₀_pos hp_cd' u (P.left k) (P.right k)
    have hdiv_le : |seriesVal p c' d u (P.right k) / r - seriesVal p c' d u (P.left k) / r| ≤
        1 / 3 := by
      rw [← sub_div, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
      have hK2_third : K₂ * ‖u‖ ≤ r / 3 := by dsimp only [K₂] at hK₂_ge ⊢; linarith
      calc |seriesVal p c' d u (P.right k) - seriesVal p c' d u (P.left k)|
          ≤ 2 * ‖u‖ * ∑' n : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ n := hinc
        _ = K₂ * ‖u‖ := by dsimp only [K₂]; ring
        _ ≤ 1 / 3 * r := by linarith
    have hrpow_le : |seriesVal p c' d u (P.right k) / r - seriesVal p c' d u (P.left k) / r| ^
        harmonicMeanExp p (P.left k) (P.right k) ≤ 1 / 3 := by
      calc |seriesVal p c' d u (P.right k) / r - seriesVal p c' d u (P.left k) / r| ^
            harmonicMeanExp p (P.left k) (P.right k)
          ≤ (1 / 3 : ℝ) ^ harmonicMeanExp p (P.left k) (P.right k) :=
            Real.rpow_le_rpow (abs_nonneg _) hdiv_le (zero_le_one.trans (hq_ge1 k))
        _ ≤ (1 / 3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (hq_ge1 k)
        _ = 1 / 3 := Real.rpow_one _
    exact ENNReal.ofReal_le_ofReal hrpow_le
  have h_out_bound : ∑ k ∈ S_out, ENNReal.ofReal (|seriesVal p c' d u (P.right k) / r -
      seriesVal p c' d u (P.left k) / r| ^ harmonicMeanExp p (P.left k) (P.right k)) ≤
      ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3) := by
    let term : Fin P.n → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal (|seriesVal p c' d u (P.right k) / r -
        seriesVal p c' d u (P.left k) / r| ^ harmonicMeanExp p (P.left k) (P.right k))
    have h_eq_sub : ∑ k ∈ S_out, term k = ∑ k ∈ S_c ∪ S_d, term k := by
      refine (Finset.sum_subset_zero_on_sdiff (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
      rw [Finset.mem_sdiff] at hk
      by_contra hne0
      have hdiff_ne : seriesVal p c' d u (P.right k) - seriesVal p c' d u (P.left k) ≠ 0 := by
        intro h0
        apply hne0
        have hsub0 :
            seriesVal p c' d u (P.right k) / r - seriesVal p c' d u (P.left k) / r = 0 := by
          rw [← sub_div, h0, zero_div]
        have hq0 : harmonicMeanExp p (P.left k) (P.right k) ≠ 0 :=
          (zero_lt_one.trans_le (hq_ge1 k)).ne'
        dsimp only [term]
        rw [hsub0, abs_zero, Real.zero_rpow hq0, ENNReal.ofReal_zero]
      exact hk.2 (h_out_sub k hk.1 hdiff_ne)
    have h_union_le : ∑ k ∈ S_c ∪ S_d, term k ≤ (∑ k ∈ S_c, term k) + ∑ k ∈ S_d, term k := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
      gcongr
      exact Finset.sdiff_subset
    have hSc_le : ∑ k ∈ S_c, term k ≤ ENNReal.ofReal (1 / 3) := by
      calc ∑ k ∈ S_c, term k
          ≤ ∑ _k ∈ S_c, ENNReal.ofReal (1 / 3) :=
            Finset.sum_le_sum fun k hk ↦ h_out_term k (Finset.filter_subset _ _ hk)
        _ = S_c.card • ENNReal.ofReal (1 / 3) := Finset.sum_const _
        _ ≤ 1 • ENNReal.ofReal (1 / 3) := by
            gcongr; exact h_pt_in_Ico_card c
        _ = ENNReal.ofReal (1 / 3) := one_nsmul _
    have hSd_le : ∑ k ∈ S_d, term k ≤ ENNReal.ofReal (1 / 3) := by
      calc ∑ k ∈ S_d, term k
          ≤ ∑ _k ∈ S_d, ENNReal.ofReal (1 / 3) :=
            Finset.sum_le_sum fun k hk ↦ h_out_term k (Finset.filter_subset _ _ hk)
        _ = S_d.card • ENNReal.ofReal (1 / 3) := Finset.sum_const _
        _ ≤ 1 • ENNReal.ofReal (1 / 3) := by
            gcongr; exact h_pt_in_Ico_card d
        _ = ENNReal.ofReal (1 / 3) := one_nsmul _
    exact h_eq_sub ▸ h_union_le.trans (add_le_add hSc_le hSd_le)
  calc ∑ k : Fin P.n, ENNReal.ofReal (|seriesVal p c' d u (P.right k) / r -
          seriesVal p c' d u (P.left k) / r| ^ harmonicMeanExp p (P.left k) (P.right k))
      = (∑ k ∈ S_in, _) + ∑ k ∈ S_out, _ := by
        rw [h_split, Finset.sum_union h_disj]
    _ ≤ ENNReal.ofReal (1 / 3) + (ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3)) :=
        add_le_add h_in_bound h_out_bound
    _ = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

private noncomputable def wbvC0Map {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    {c d p₀ M L : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hp₀ : 1 < p₀) (hp₀M : p₀ ≤ M) (hL : 0 ≤ L)
    (hp_bounds : ∀ x ∈ Icc c d, p₀ ≤ p x ∧ p x ≤ M)
    (hp_log : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      |p x - p y| * Real.log (Real.exp 1 * (d - c) / |x - y|) ≤ L) :
    C₀(ℕ, ℝ) →L[ℝ] WBVSpace a b p :=
  let c' := (c + d) / 2
  let K : ℝ := 3 * max
    (4 * Real.exp L / ((2 : ℝ) ^ (1 - 1 / p₀) - 1) +
      4 * Real.exp L * ∑' k : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ k)
    (2 * ∑' k : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ k)
  have hcc' : c < c' := by dsimp only [c']; linarith
  have hcd' : c' < d := by dsimp only [c']; linarith
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hp_cd' : ∀ x ∈ Icc c' d, p₀ ≤ p x ∧ p x ≤ M :=
    fun x hx ↦ hp_bounds x ⟨hcc'.le.trans hx.1, hx.2⟩
  have hK_nn : 0 ≤ K := by
    dsimp only [K]; positivity
  let toWBV : C₀(ℕ, ℝ) → WBVSpace a b p := fun u ↦
    { toFun := fun x ↦ seriesVal p c' d u x.val
      map_left' := fun _ ↦ seriesVal_eq_zero_of_le_left u (hac.trans hcc'.le)
      mem' := by
        refine ⟨K * ‖u‖ + 1, by positivity, ?_⟩
        exact wbvC0_modular_le_one hab hac hcd hdb hp₀ hp₀M hL hp_bounds hp_log u
          (by positivity) (by dsimp only [K]; linarith) }
  let Lmap : C₀(ℕ, ℝ) →ₗ[ℝ] WBVSpace a b p :=
    { toFun := toWBV
      map_add' := fun u v ↦ by
        ext x
        change seriesVal p c' d (u + v) x.val = seriesVal p c' d u x.val + seriesVal p c' d v x.val
        rw [seriesVal_def, seriesVal_def, seriesVal_def]
        rw [← (summable_seriesVal hcd' hp₀_pos hp_cd' u x.val).tsum_add
          (summable_seriesVal hcd' hp₀_pos hp_cd' v x.val)]
        refine tsum_congr fun n ↦ ?_
        have huv : (u + v) n = u n + v n := rfl
        rw [huv, add_mul]
      map_smul' := fun r u ↦ by
        ext x
        change seriesVal p c' d (r • u) x.val = r * seriesVal p c' d u x.val
        rw [seriesVal_def, seriesVal_def]
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        have hru : (r • u) n = r * u n := rfl
        rw [hru, mul_assoc] }
  Lmap.mkContinuous K fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hu
    · have h0 : Lmap 0 = 0 := by
        ext x
        change seriesVal p c' d 0 x.val = 0
        rw [seriesVal_def]; simp
      rw [h0, norm_zero, norm_zero, mul_zero]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hK_pos : 0 < K := by
        have hexp_pos : 0 < 4 * Real.exp L * ∑' k : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ k := by
          have hM : 0 < M := hp₀_pos.trans_le hp₀M
          have hr_nn : 0 ≤ (2⁻¹ : ℝ) ^ (1 / M) := Real.rpow_nonneg (by positivity) _
          have hr_lt1 : (2⁻¹ : ℝ) ^ (1 / M) < 1 :=
            Real.rpow_lt_one (by positivity) (by norm_num) (by positivity)
          rw [tsum_geometric_of_lt_one hr_nn hr_lt1]
          positivity
        dsimp only [K]
        exact mul_pos (by norm_num) (lt_max_of_lt_left (lt_add_of_le_of_pos
          (div_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_rpow one_le_two
            (sub_nonneg.mpr ((div_le_one hp₀_pos).mpr hp₀.le))))) hexp_pos))
      have hr_pos : 0 < K * ‖u‖ := mul_pos hK_pos hu_pos
      rw [WBVSpace.norm_def]
      refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr_pos, ?_⟩
      exact wbvC0_modular_le_one hab hac hcd hdb hp₀ hp₀M hL hp_bounds hp_log u hr_pos le_rfl

private lemma wbvC0Map_lower_bound {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    {c d p₀ M L : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hp₀ : 1 < p₀) (hp₀M : p₀ ≤ M) (hL : 0 ≤ L)
    (hp_bounds : ∀ x ∈ Icc c d, p₀ ≤ p x ∧ p x ≤ M)
    (hp_log : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      |p x - p y| * Real.log (Real.exp 1 * (d - c) / |x - y|) ≤ L)
    (u : C₀(ℕ, ℝ)) :
    ((2⁻¹ : ℝ) ^ (2 * L) / 4) * ‖u‖ ≤
      ‖wbvC0Map hab hac hcd hdb hp₀ hp₀M hL hp_bounds hp_log u‖ := by
  classical
  set T := wbvC0Map hab hac hcd hdb hp₀ hp₀M hL hp_bounds hp_log
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  obtain ⟨m, hm_norm⟩ := exists_norm_eq_abs_apply u
  have hum_pos : 0 < |u m| := by rw [← hm_norm]; exact norm_pos_iff.mpr hu
  set c' := (c + d) / 2
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hcc' : c < c' := by dsimp only [c']; linarith
  have hcd' : c' < d := by dsimp only [c']; linarith
  set len := d - c'
  have hlen : 0 < len := sub_pos.mpr hcd'
  have hlen2 : d - c = 2 * len := by dsimp only [c', len]; ring
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hp_cd' : ∀ x ∈ Icc c' d, p₀ ≤ p x ∧ p x ≤ M :=
    fun x hx ↦ hp_bounds x ⟨hcc'.le.trans hx.1, hx.2⟩
  set P := dyadicPartition c' d hcd' (m + 1)
  have h_pair_eq : ∀ r : Fin (2 ^ m),
      (seriesVal p c' d u (dyadicPt c' len (m + 1) (2 * r.val + 1)) -
        seriesVal p c' d u (dyadicPt c' len (m + 1) (2 * r.val))) -
      (seriesVal p c' d u (dyadicPt c' len (m + 1) (2 * r.val + 2)) -
        seriesVal p c' d u (dyadicPt c' len (m + 1) (2 * r.val + 1))) =
      2 * u m * tentWeight p c' len m r.val := fun r ↦ by
    set x₀ := dyadicPt c' len (m + 1) (2 * r.val)
    set x₁ := dyadicPt c' len (m + 1) (2 * r.val + 1)
    set x₂ := dyadicPt c' len (m + 1) (2 * r.val + 2)
    have hs0 := summable_seriesVal hcd' hp₀_pos hp_cd' u x₀
    have hs1 := summable_seriesVal hcd' hp₀_pos hp_cd' u x₁
    have hs2 := summable_seriesVal hcd' hp₀_pos hp_cd' u x₂
    have hsum_all : Summable (fun n : ℕ ↦
        u n * ((psi p c' d n x₁ - psi p c' d n x₀) - (psi p c' d n x₂ - psi p c' d n x₁))) :=
      ((hs1.sub hs0).sub (hs2.sub hs1)).congr fun n ↦ by ring
    have htsum_eq : (seriesVal p c' d u x₁ - seriesVal p c' d u x₀) -
        (seriesVal p c' d u x₂ - seriesVal p c' d u x₁) =
        ∑' n : ℕ, u n * ((psi p c' d n x₁ - psi p c' d n x₀) -
          (psi p c' d n x₂ - psi p c' d n x₁)) := by
      rw [seriesVal_def, seriesVal_def, seriesVal_def]
      rw [← hs1.tsum_sub hs0, ← hs2.tsum_sub hs1, ← (hs1.sub hs0).tsum_sub (hs2.sub hs1)]
      refine tsum_congr fun n ↦ ?_; ring
    rw [htsum_eq, tsum_eq_single m]
    · have h0 : psi p c' d m x₀ = 0 := psi_at_dyadicPt_even hcd' m r.val
      have h1 : psi p c' d m x₁ = tentWeight p c' len m r.val :=
        psi_at_dyadicPt_odd hcd' m r.val r.isLt
      have h2 : psi p c' d m x₂ = 0 := by
        dsimp only [x₂]
        rw [show 2 * r.val + 2 = 2 * (r.val + 1) by ring]
        exact psi_at_dyadicPt_even hcd' m (r.val + 1)
      rw [h0, h1, h2]; ring
    · intro n hn
      rcases lt_or_gt_of_ne hn with hnm | hmn
      · rw [psi_midpoint_of_gt hcd' hnm r.val r.isLt, sub_self, mul_zero]
      · rw [psi_at_dyadicPt_eq_zero_of_lt hcd' hmn _,
          psi_at_dyadicPt_eq_zero_of_lt hcd' hmn _,
          psi_at_dyadicPt_eq_zero_of_lt hcd' hmn _]
        ring
  have h_pick : ∀ r : Fin (2 ^ m), ∃ j : Fin P.n,
      (j.val = 2 * r.val ∨ j.val = 2 * r.val + 1) ∧
      |u m| * tentWeight p c' len m r.val ≤
        |seriesVal p c' d u (P.right j) - seriesVal p c' d u (P.left j)| := fun r ↦ by
    set x₀ := dyadicPt c' len (m + 1) (2 * r.val)
    set x₁ := dyadicPt c' len (m + 1) (2 * r.val + 1)
    set x₂ := dyadicPt c' len (m + 1) (2 * r.val + 2)
    have h2 : 2 * (|u m| * tentWeight p c' len m r.val) ≤
        |seriesVal p c' d u x₁ - seriesVal p c' d u x₀| +
        |seriesVal p c' d u x₂ - seriesVal p c' d u x₁| := by
      calc 2 * (|u m| * tentWeight p c' len m r.val)
          = |2 * u m * tentWeight p c' len m r.val| := by
            rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
              abs_of_nonneg (tentWeight_nonneg _ _ _ _ _)]
            ring
        _ = |(seriesVal p c' d u x₁ - seriesVal p c' d u x₀) -
              (seriesVal p c' d u x₂ - seriesVal p c' d u x₁)| := by rw [h_pair_eq r]
        _ ≤ |seriesVal p c' d u x₁ - seriesVal p c' d u x₀| +
              |seriesVal p c' d u x₂ - seriesVal p c' d u x₁| := abs_sub _ _
    have h_pow_eq : P.n = 2 ^ (m + 1) := rfl
    have h2r_lt : 2 * r.val < P.n := by rw [h_pow_eq, pow_succ']; omega
    have h2r1_lt : 2 * r.val + 1 < P.n := by rw [h_pow_eq, pow_succ']; omega
    by_cases hleft : |u m| * tentWeight p c' len m r.val ≤
        |seriesVal p c' d u x₁ - seriesVal p c' d u x₀|
    · refine ⟨⟨2 * r.val, h2r_lt⟩, Or.inl rfl, ?_⟩
      rw [Partition.left_def, Partition.right_def]
      simpa [P, dyadicPartition, x₀, x₁] using hleft
    · refine ⟨⟨2 * r.val + 1, h2r1_lt⟩, Or.inr rfl, ?_⟩
      have hright : |u m| * tentWeight p c' len m r.val ≤
          |seriesVal p c' d u x₂ - seriesVal p c' d u x₁| := by linarith
      rw [Partition.left_def, Partition.right_def]
      simpa [P, dyadicPartition, x₁, x₂] using hright
  choose jOf hjOf_idx hjOf_le using h_pick
  have hjOf_inj : Function.Injective jOf := fun r₁ r₂ heq ↦ by
    have hval : (jOf r₁).val = (jOf r₂).val := congrArg Fin.val heq
    rcases hjOf_idx r₁ with h1 | h1 <;> rcases hjOf_idx r₂ with h2 | h2 <;>
      exact Fin.ext (by omega)
  set lam : ℝ := ((2⁻¹ : ℝ) ^ (2 * L) / 4) * |u m|
  have hlam_pos : 0 < lam := by positivity
  have h_evar_gt : 1 < eVarWBV p (fun x ↦ (if _ : x ∈ Icc a b then seriesVal p c' d u x else 0) /
      lam) a b := by
    have h_ext : (fun x ↦ (if _ : x ∈ Icc a b then seriesVal p c' d u x else 0) / lam) =
        fun x ↦ seriesVal p c' d u x / lam := by
      ext x; split_ifs with hx
      · rfl
      · rcases not_and_or.mp hx with hlt | hgt
        · rw [seriesVal_eq_zero_of_le_left u
            ((not_le.mp hlt).le.trans (hac.trans hcc'.le)), zero_div]
        · rw [seriesVal_eq_zero_of_right_le u (hdb.trans (not_le.mp hgt).le), zero_div]
    rw [h_ext]
    refine lt_of_lt_of_le ?_ (eVarWBV_mono p _ (hac.trans hcc'.le) hdb)
    refine lt_of_lt_of_le ?_ (sum_le_eVarWBV p _ P)
    have h_cell_lb : ∀ r : Fin (2 ^ m),
        ENNReal.ofReal (4 * (2⁻¹ : ℝ) ^ m) ≤
          ENNReal.ofReal (|seriesVal p c' d u (P.right (jOf r)) / lam -
            seriesVal p c' d u (P.left (jOf r)) / lam| ^
            harmonicMeanExp p (P.left (jOf r)) (P.right (jOf r))) := by
      intro r
      refine ENNReal.ofReal_le_ofReal ?_
      set j := jOf r
      set qj := harmonicMeanExp p (P.left j) (P.right j)
      have hlj_ge : c ≤ P.left j := hcc'.le.trans (P.mem_Icc_left j).1
      have hrj_le : P.right j ≤ d := (P.mem_Icc_right j).2
      have hlj_lt_rj : P.left j < P.right j := P.left_lt_right j
      have hp₁_j : ∀ᵐ y ∂(volume.restrict (Icc (P.left j) (P.right j))), 1 ≤ p y :=
        ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
          hp₀.le.trans (hp_bounds y ⟨hlj_ge.trans hy.1, hy.2.trans hrj_le⟩).1
      have hqj_ge : p₀ ≤ qj := by
        refine le_harmonicMeanExp_of_ae_le le_rfl hlj_lt_rj le_rfl hp.out hp₁_j ?_
        exact ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
          (hp_bounds y ⟨hlj_ge.trans hy.1, hy.2.trans hrj_le⟩).1
      have hqj_ge1 : 1 ≤ qj := hp₀.le.trans hqj_ge
      have hqj_pos : 0 < qj := zero_lt_one.trans_le hqj_ge1
      set z := dyadicPt c' len m r.val
      have hz_mem : z ∈ Icc c d := by
        have hz' := dyadicPt_mem_Icc hcd' m r.val r.isLt.le
        exact ⟨hcc'.le.trans hz'.1, hz'.2⟩
      set x₀ := dyadicPt c' len (m + 1) (2 * r.val)
      set x₂ := dyadicPt c' len (m + 1) (2 * r.val + 2)
      have hz_eq_x₀ : z = x₀ := by
        dsimp only [z, x₀]; rw [dyadicPt_def, dyadicPt_def]; push_cast
        rw [pow_succ]
        calc c' + (r.val : ℝ) * (2⁻¹ : ℝ) ^ m * len
            = c' + (r.val : ℝ) * (2⁻¹ : ℝ) ^ m * (2 * 2⁻¹) * len := by
              rw [mul_inv_cancel₀ two_ne_zero, mul_one]
          _ = c' + 2 * (r.val : ℝ) * ((2⁻¹ : ℝ) ^ m * 2⁻¹) * len := by ring
      have h_sub_x02 : Icc (P.left j) (P.right j) ⊆ Icc x₀ x₂ := fun y hy ↦ by
        rcases hjOf_idx r with hj_eq | hj_eq
        · have hl_eq : P.left j = x₀ := by
            change dyadicPt c' len (m + 1) j.val = dyadicPt c' len (m + 1) (2 * r.val)
            rw [hj_eq]
          have hr_le : P.right j ≤ x₂ := by
            have hle : j.val + 1 ≤ 2 * r.val + 2 := by omega
            exact dyadicPt_mono hlen.le (m + 1) hle
          exact ⟨hl_eq ▸ hy.1, hy.2.trans hr_le⟩
        · have hl_ge : x₀ ≤ P.left j := by
            have hle : 2 * r.val ≤ j.val := by omega
            exact dyadicPt_mono hlen.le (m + 1) hle
          have hr_eq : P.right j = x₂ := by
            change dyadicPt c' len (m + 1) (j.val + 1) = dyadicPt c' len (m + 1) (2 * r.val + 2)
            rw [hj_eq]
          exact ⟨hl_ge.trans hy.1, hr_eq ▸ hy.2⟩
      set R := (2⁻¹ : ℝ) ^ (m + 1) * (d - c)
      have hR_pos : 0 < R := by positivity
      have hR_le : R ≤ d - c :=
        mul_le_of_le_one_left hdc.le (pow_le_one₀ (by positivity) (by norm_num))
      have hdist_j : ∀ y ∈ Icc (P.left j) (P.right j), |y - z| ≤ R := fun y hy ↦ by
        have hy' := h_sub_x02 hy
        have hx20 : x₂ - x₀ = R := by
          dsimp only [x₂, x₀, R]; rw [dyadicPt_def, dyadicPt_def]; push_cast; rw [hlen2]; ring
        rw [hz_eq_x₀, abs_of_nonneg (sub_nonneg.mpr hy'.1)]
        linarith [hy'.2]
      obtain ⟨hD_pos, hqj_upper, -⟩ :=
        harmonicMeanExp_logHolder_bounds hp.out hp₀ hL hp_bounds hp_log
          hlj_ge hlj_lt_rj hrj_le hz_mem hR_pos hR_le hdist_j
      have hD_ge : ((m + 1 : ℕ) : ℝ) * (1 / 2) ≤ Real.log (Real.exp 1 * (d - c) / R) := by
        have harg : Real.exp 1 * (d - c) / R = Real.exp 1 * (2 : ℝ) ^ (m + 1) := by
          dsimp only [R]; rw [inv_pow]; field_simp [hdc.ne']
        rw [harg, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          rw [Real.le_log_iff_exp_le (by positivity)]
          have hexp_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_natCast_mul]; norm_num
            exact (Real.exp_one_lt_d9).le.trans (by norm_num)
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hpz_ge : 1 ≤ p z := hp₀.le.trans (hp_bounds z hz_mem).1
      have hpz_pos : 0 < p z := zero_lt_one.trans_le hpz_ge
      have hexp_bound : ((m : ℝ) / p z) * qj ≤ (m : ℝ) + 2 * L := by
        have hm_le_D : (m : ℝ) / p z * (L / Real.log (Real.exp 1 * (d - c) / R)) ≤ 2 * L := by
          have h1 : (m : ℝ) / p z ≤ m := div_le_self (Nat.cast_nonneg m) hpz_ge
          have h2 : (m : ℝ) ≤ 2 * Real.log (Real.exp 1 * (d - c) / R) := by
            have hm_le_m1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
            linarith
          calc (m : ℝ) / p z * (L / Real.log (Real.exp 1 * (d - c) / R))
              ≤ (m : ℝ) * (L / Real.log (Real.exp 1 * (d - c) / R)) :=
                mul_le_mul_of_nonneg_right h1 (div_nonneg hL hD_pos.le)
            _ ≤ (2 * Real.log (Real.exp 1 * (d - c) / R)) *
                  (L / Real.log (Real.exp 1 * (d - c) / R)) :=
                mul_le_mul_of_nonneg_right h2 (div_nonneg hL hD_pos.le)
            _ = 2 * L := by rw [mul_assoc, mul_div_cancel₀ L hD_pos.ne']
        calc ((m : ℝ) / p z) * qj
            ≤ ((m : ℝ) / p z) * (p z + L / Real.log (Real.exp 1 * (d - c) / R)) :=
              mul_le_mul_of_nonneg_left hqj_upper (div_nonneg (Nat.cast_nonneg m) hpz_pos.le)
          _ = (m : ℝ) + (m : ℝ) / p z * (L / Real.log (Real.exp 1 * (d - c) / R)) := by
              rw [mul_add, div_mul_cancel₀ _ hpz_pos.ne']
          _ ≤ (m : ℝ) + 2 * L := add_le_add_right hm_le_D _
      have htw_rpow : (2⁻¹ : ℝ) ^ m * (2⁻¹ : ℝ) ^ (2 * L) ≤
          (tentWeight p c' len m r.val) ^ qj := by
        have h_base : (2⁻¹ : ℝ) ^ ((m : ℝ) + 2 * L) ≤
            ((2⁻¹ : ℝ) ^ ((m : ℝ) / p z)) ^ qj := by
          rw [← Real.rpow_mul (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hexp_bound
        rw [Real.rpow_add (by positivity), Real.rpow_natCast] at h_base
        exact h_base
      have hdiv_ge : 4 * (2 : ℝ) ^ (2 * L) * tentWeight p c' len m r.val ≤
          |seriesVal p c' d u (P.right j) / lam - seriesVal p c' d u (P.left j) / lam| := by
        rw [← sub_div, abs_div, abs_of_pos hlam_pos, le_div_iff₀ hlam_pos]
        calc 4 * (2 : ℝ) ^ (2 * L) * tentWeight p c' len m r.val * lam
            = |u m| * tentWeight p c' len m r.val * ((2 : ℝ) ^ (2 * L) * (2⁻¹ : ℝ) ^ (2 * L)) := by
              dsimp only [lam]; ring
          _ = |u m| * tentWeight p c' len m r.val * 1 := by
              rw [← Real.mul_rpow (by positivity) (by positivity),
                mul_inv_cancel₀ two_ne_zero, Real.one_rpow]
          _ ≤ |seriesVal p c' d u (P.right j) - seriesVal p c' d u (P.left j)| := by
              rw [mul_one]; exact hjOf_le r
      have h4_ge : (4 : ℝ) ≤ (4 : ℝ) ^ qj := by
        calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
          _ ≤ (4 : ℝ) ^ qj := Real.rpow_le_rpow_of_exponent_le (by norm_num) hqj_ge1
      have h2L_ge : (2 : ℝ) ^ (2 * L) ≤ ((2 : ℝ) ^ (2 * L)) ^ qj := by
        have h1_le : 1 ≤ (2 : ℝ) ^ (2 * L) := Real.one_le_rpow one_le_two (by positivity)
        calc (2 : ℝ) ^ (2 * L) = ((2 : ℝ) ^ (2 * L)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((2 : ℝ) ^ (2 * L)) ^ qj := Real.rpow_le_rpow_of_exponent_le h1_le hqj_ge1
      have h4_2L_nn : 0 ≤ 4 * (2 : ℝ) ^ (2 * L) := by positivity
      have h4q_nn : 0 ≤ (4 : ℝ) ^ qj := Real.rpow_nonneg (by norm_num) _
      have h2Lq_nn : 0 ≤ ((2 : ℝ) ^ (2 * L)) ^ qj :=
        Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _
      calc 4 * (2⁻¹ : ℝ) ^ m
          = (4 * (2 : ℝ) ^ (2 * L)) * ((2⁻¹ : ℝ) ^ m * (2⁻¹ : ℝ) ^ (2 * L)) := by
            have h2inv : (2 : ℝ) ^ (2 * L) * (2⁻¹ : ℝ) ^ (2 * L) = 1 := by
              rw [← Real.mul_rpow (by positivity) (by positivity),
                mul_inv_cancel₀ two_ne_zero, Real.one_rpow]
            calc 4 * (2⁻¹ : ℝ) ^ m
                = 4 * (2⁻¹ : ℝ) ^ m * ((2 : ℝ) ^ (2 * L) * (2⁻¹ : ℝ) ^ (2 * L)) := by
                  rw [h2inv, mul_one]
              _ = (4 * (2 : ℝ) ^ (2 * L)) * ((2⁻¹ : ℝ) ^ m * (2⁻¹ : ℝ) ^ (2 * L)) := by ring
        _ ≤ ((4 : ℝ) ^ qj * ((2 : ℝ) ^ (2 * L)) ^ qj) * (tentWeight p c' len m r.val) ^ qj :=
            mul_le_mul (mul_le_mul h4_ge h2L_ge (by positivity) h4q_nn)
              htw_rpow (by positivity) (mul_nonneg h4q_nn h2Lq_nn)
        _ = (4 * (2 : ℝ) ^ (2 * L) * tentWeight p c' len m r.val) ^ qj := by
            rw [← Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
              ← Real.mul_rpow h4_2L_nn (tentWeight_nonneg _ _ _ _ _)]
        _ ≤ |seriesVal p c' d u (P.right j) / lam - seriesVal p c' d u (P.left j) / lam| ^ qj :=
            Real.rpow_le_rpow (mul_nonneg h4_2L_nn (tentWeight_nonneg _ _ _ _ _)) hdiv_ge hqj_pos.le
    have h_sum_image : ∑ r : Fin (2 ^ m),
        ENNReal.ofReal (|seriesVal p c' d u (P.right (jOf r)) / lam -
          seriesVal p c' d u (P.left (jOf r)) / lam| ^
          harmonicMeanExp p (P.left (jOf r)) (P.right (jOf r))) ≤
        ∑ k : Fin P.n, ENNReal.ofReal (|seriesVal p c' d u (P.right k) / lam -
          seriesVal p c' d u (P.left k) / lam| ^
          harmonicMeanExp p (P.left k) (P.right k)) := by
      rw [← Finset.sum_image (f := fun k : Fin P.n ↦
        ENNReal.ofReal (|seriesVal p c' d u (P.right k) / lam -
          seriesVal p c' d u (P.left k) / lam| ^
          harmonicMeanExp p (P.left k) (P.right k))) (fun r₁ _ r₂ _ h ↦ hjOf_inj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
    have h_eval_sum :
        ENNReal.ofReal 4 = ∑ _r : Fin (2 ^ m), ENNReal.ofReal (4 * (2⁻¹ : ℝ) ^ m) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
      congr 1; rw [nsmul_eq_mul]
      have hpow2 : (((2 ^ m : ℕ) : ℝ)) = (2 : ℝ) ^ m := by push_cast; rfl
      rw [hpow2]
      symm
      calc (2 : ℝ) ^ m * (4 * (2⁻¹ : ℝ) ^ m)
          = 4 * ((2 : ℝ) ^ m * (2⁻¹ : ℝ) ^ m) := by ring
        _ = 4 * 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        _ = 4 := mul_one 4
    have h1_lt_4 : (1 : ℝ≥0∞) < ENNReal.ofReal 4 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact h1_lt_4.trans_le
      (h_eval_sum ▸ (Finset.sum_le_sum fun r _ ↦ h_cell_lb r).trans h_sum_image)
  change ((2⁻¹ : ℝ) ^ (2 * L) / 4) * ‖u‖ ≤ ‖T u‖
  rw [hm_norm, WBVSpace.norm_def]
  refine le_csInf (T u).mem' fun s hs ↦ ?_
  by_contra hs_lt
  push Not at hs_lt
  have h_le_evar :
      eVarWBV p (fun x ↦ (if _ : x ∈ Icc a b then seriesVal p c' d u x else 0) / lam) a b ≤
      eVarWBV p (fun x ↦ (if _ : x ∈ Icc a b then seriesVal p c' d u x else 0) / s) a b := by
    refine iSup_mono fun Q ↦ Finset.sum_le_sum fun k _ ↦ ENNReal.ofReal_le_ofReal ?_
    have hqk_pos : 0 < harmonicMeanExp p (Q.left k) (Q.right k) :=
      zero_lt_one.trans_le (one_le_harmonicMeanExp (Q.mem_Icc_left k).1 (Q.left_lt_right k)
        (Q.mem_Icc_right k).2 hp.out hp1.out)
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hqk_pos.le
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hlam_pos, abs_of_pos hs.1]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hs.1 hs_lt.le
  exact h_evar_gt.not_ge (h_le_evar.trans hs.2)

/-- **Closed `c₀` subspace in `WBV_{p(·)}[a, b]`**: if `p` is bounded away from `1` and `∞`
(`1 < p₀ ≤ p ≤ M`) and log-Hölder continuous on some nondegenerate subinterval
`[c, d] ⊆ [a, b]`, then `WBVSpace a b p` contains a closed linear subspace linearly
homeomorphic to `C₀(ℕ, ℝ)`. -/
theorem exists_closedSubmodule_cle_c0 {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    {c d p₀ M L : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hp₀ : 1 < p₀) (hp₀M : p₀ ≤ M) (hL : 0 ≤ L)
    (hp_bounds : ∀ x ∈ Icc c d, p₀ ≤ p x ∧ p x ≤ M)
    (hp_log : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      |p x - p y| * Real.log (Real.exp 1 * (d - c) / |x - y|) ≤ L) :
    ∃ S : Submodule ℝ (WBVSpace a b p),
      IsClosed (S : Set (WBVSpace a b p)) ∧ Nonempty (C₀(ℕ, ℝ) ≃L[ℝ] S) := by
  set T := wbvC0Map hab hac hcd hdb hp₀ hp₀M hL hp_bounds hp_log
  set K : ℝ := 3 * max
    (4 * Real.exp L / ((2 : ℝ) ^ (1 - 1 / p₀) - 1) +
      4 * Real.exp L * ∑' k : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ k)
    (2 * ∑' k : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ k)
  set c_lo : ℝ := (2⁻¹ : ℝ) ^ (2 * L) / 4
  have hc_lo_pos : 0 < c_lo := by positivity
  have h_lower : ∀ u : C₀(ℕ, ℝ), ‖u‖ ≤ c_lo⁻¹ * ‖T u‖ := fun u ↦ by
    have hlb := wbvC0Map_lower_bound hab hac hcd hdb hp₀ hp₀M hL hp_bounds hp_log u
    change c_lo * ‖u‖ ≤ ‖T u‖ at hlb
    rw [inv_mul_eq_div, le_div_iff₀ hc_lo_pos, mul_comm]; exact hlb
  have hT_inj : Function.Injective T := fun u v huv ↦ by
    have h0 : ‖u - v‖ ≤ c_lo⁻¹ * ‖T (u - v)‖ := h_lower (u - v)
    rw [map_sub, huv, sub_self, norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have h_anti : AntilipschitzWith ⟨c_lo⁻¹, by positivity⟩ T :=
    AddMonoidHomClass.antilipschitz_of_bound T h_lower
  have h_closed : IsClosed (LinearMap.range T.toLinearMap : Set (WBVSpace a b p)) := by
    change IsClosed (Set.range T)
    exact h_anti.isClosed_range T.uniformContinuous
  let e₀ : C₀(ℕ, ℝ) ≃ₗ[ℝ] LinearMap.range T.toLinearMap :=
    LinearEquiv.ofInjective T.toLinearMap hT_inj
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have h_upper : ∀ u : C₀(ℕ, ℝ), ‖e₀ u‖ ≤ K * ‖u‖ := fun u ↦ by
    change ‖T u‖ ≤ K * ‖u‖
    have hT_norm : ‖T‖ ≤ K := by
      refine ContinuousLinearMap.opNorm_le_bound T hK_nn fun v ↦ ?_
      change ‖T v‖ ≤ K * ‖v‖
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hK_pos : 0 < K := by
          have hexp_pos : 0 < 4 * Real.exp L * ∑' k : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ k := by
            have hM : 0 < M := (zero_lt_one.trans hp₀).trans_le hp₀M
            have hr_nn : 0 ≤ (2⁻¹ : ℝ) ^ (1 / M) := Real.rpow_nonneg (by positivity) _
            have hr_lt1 : (2⁻¹ : ℝ) ^ (1 / M) < 1 :=
              Real.rpow_lt_one (by positivity) (by norm_num) (by positivity)
            rw [tsum_geometric_of_lt_one hr_nn hr_lt1]
            positivity
          dsimp only [K]
          exact mul_pos (by norm_num) (lt_max_of_lt_left (lt_add_of_le_of_pos
            (div_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_rpow one_le_two
              (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hp₀)).mpr hp₀.le))))) hexp_pos))
        have hr_pos : 0 < K * ‖v‖ := mul_pos hK_pos hv_pos
        rw [WBVSpace.norm_def]
        refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr_pos, ?_⟩
        exact wbvC0_modular_le_one hab hac hcd hdb hp₀ hp₀M hL hp_bounds hp_log v hr_pos le_rfl
    exact (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg u))
  have h_inv_bound : ∀ y : LinearMap.range T.toLinearMap, ‖e₀.symm y‖ ≤ c_lo⁻¹ * ‖y‖ := by
    rintro ⟨y, u, rfl⟩
    change ‖e₀.symm (e₀ u)‖ ≤ c_lo⁻¹ * ‖e₀ u‖
    rw [e₀.symm_apply_apply]
    exact h_lower u
  let e : C₀(ℕ, ℝ) ≃L[ℝ] LinearMap.range T.toLinearMap :=
    e₀.toContinuousLinearEquivOfBounds K c_lo⁻¹ h_upper h_inv_bound
  exact ⟨LinearMap.range T.toLinearMap, h_closed, ⟨e⟩⟩

/-- **Closed `c₀` subspace for locally constant exponents `> 1`**: if `p = p₀ > 1` on some
nondegenerate subinterval `[c, d] ⊆ [a, b]`, then `WBVSpace a b p` contains a closed linear
subspace linearly homeomorphic to `C₀(ℕ, ℝ)`. -/
theorem exists_closedSubmodule_cle_c0_of_const {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    {c d p₀ : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hp₀ : 1 < p₀)
    (hp_const : ∀ x ∈ Icc c d, p x = p₀) :
    ∃ S : Submodule ℝ (WBVSpace a b p),
      IsClosed (S : Set (WBVSpace a b p)) ∧ Nonempty (C₀(ℕ, ℝ) ≃L[ℝ] S) :=
  exists_closedSubmodule_cle_c0 hab hac hcd hdb hp₀ le_rfl le_rfl
    (fun x hx ↦ ⟨(hp_const x hx).ge, (hp_const x hx).le⟩)
    (fun x hx y hy ↦ by rw [hp_const x hx, hp_const y hy, sub_self, abs_zero, zero_mul])

end

end VariableWiener
