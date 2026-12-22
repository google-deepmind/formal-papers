module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Oscillatory Integrals and Quantitative Stationary Phase

First- and second-derivative oscillatory integral bounds and quantitative Fresnel stationary-phase
asymptotics for exponential integrals $\int_a^b e(f(x))\, dx$, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `CircleMethod.norm_intervalIntegral_stdExp_le_of_first_deriv`
- `CircleMethod.norm_intervalIntegral_stdExp_le_of_second_deriv`
- `CircleMethod.norm_intervalIntegral_stdExp_stationaryPhase_sub_le`

## References

* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Real

namespace CircleMethod

section OscillatoryIntegrals

private lemma sum_range_mul_sub_eq' (c : ℕ → ℝ) (v : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (c j : ℂ) * (v (j + 1) - v j) =
      (c m : ℂ) * v (m + 1) - (c 0 : ℂ) * v 0 -
        ∑ j ∈ Finset.range m, ((c (j + 1) - c j : ℝ) : ℂ) * v (j + 1) := by
  induction m with
  | zero => simp [mul_sub]
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; ring

private lemma abs_add_self_mono' {u v : ℝ} (huv : u ≤ v) : |u| + u ≤ |v| + v := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (hu.trans huv)]; linarith
  · rw [abs_of_nonpos hu]; linarith [neg_le_abs v]

private lemma norm_integral_ofReal_mul_deriv_le_of_monotoneOn
    {a b K : ℝ} {h : ℝ → ℝ} {F F' : ℝ → ℂ} (hab : a ≤ b)
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_mono : MonotoneOn h (Set.Icc a b))
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc a b)) (hK : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ K) :
    ‖∫ x in a..b, (h x : ℂ) * F' x‖ ≤ (|h a| + |h b| + (h b - h a)) * K := by
  have hK_nn : 0 ≤ K := (norm_nonneg (F a)).trans (hK a ⟨le_rfl, hab⟩)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, norm_zero, sub_self, add_zero]; positivity
  set L : ℝ := b - a; have hL_pos : 0 < L := sub_pos.mpr hlt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'_cont
  have hM_nn : 0 ≤ M := (norm_nonneg (F' a)).trans (hM a ⟨le_rfl, hab⟩)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε'_pos : 0 < ε / (L * (M + 1)) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hh_cont) (ε / (L * (M + 1))) hε'_pos
  set m : ℕ := ⌈L / δ⌉₊; set n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hstep_pos : 0 < L / (n : ℝ) := div_pos hL_pos hn_pos
  have hstep_lt : L / (n : ℝ) < δ := by
    have hlt_n : L / δ < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil (L / δ)) (by dsimp [n]; norm_cast; omega)
    rw [div_lt_iff₀ hn_pos]; rwa [div_lt_iff₀ hδ_pos, mul_comm] at hlt_n
  let x : ℕ → ℝ := fun j ↦ a + (j : ℝ) * (L / n)
  have hx0 : x 0 = a := by simp [x]
  have hxn : x n = b := by dsimp [x, L]; field_simp [hn_pos.ne']; ring
  have hx_mem : ∀ j ≤ n, x j ∈ Set.Icc a b := fun j hj ↦ by
    dsimp [x, L]
    have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hj) hstep_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul; exact ⟨by nlinarith [hstep_pos], by linarith⟩
  have hx_diff : ∀ j, x (j + 1) - x j = L / (n : ℝ) := fun j ↦ by dsimp [x]; push_cast; ring
  have hx_le : ∀ j, x j ≤ x (j + 1) := fun j ↦ by linarith [hx_diff j]
  have hsub_j : ∀ j < n, Set.uIcc (x j) (x (j + 1)) ⊆ Set.Icc a b := fun j hj ↦ by
    rw [Set.uIcc_of_le (hx_le j)]
    exact Set.Icc_subset_Icc (hx_mem j hj.le).1 (hx_mem (j + 1) hj).2
  have hsub_j' : ∀ j < n, Set.Icc (x j) (x (j + 1)) ⊆ Set.Icc a b := fun j hj ↦
    Set.uIcc_of_le (hx_le j) ▸ hsub_j j hj
  have hint_sub : ∀ j < n, IntervalIntegrable (fun t ↦ (h t : ℂ) * F' t)
      MeasureTheory.volume (x j) (x (j + 1)) := fun j hj ↦
    ((Complex.continuous_ofReal.comp_continuousOn (hh_cont.mono (hsub_j j hj))).mul
      (hF'_cont.mono (hsub_j j hj))).intervalIntegrable
  have hint_F' : ∀ j < n, IntervalIntegrable F' MeasureTheory.volume (x j) (x (j + 1)) :=
    fun j hj ↦ (hF'_cont.mono (hsub_j j hj)).intervalIntegrable
  let S : ℂ := ∑ j ∈ Finset.range n, (h (x j) : ℂ) * (F (x (j + 1)) - F (x j))
  have herr_le : ‖(∫ t in a..b, (h t : ℂ) * F' t) - S‖ ≤ ε := by
    have hI : ∫ t in a..b, (h t : ℂ) * F' t =
        ∑ j ∈ Finset.range n, ∫ t in x j..x (j + 1), (h t : ℂ) * F' t := by
      rw [← hx0, ← hxn]; exact (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm
    have hS : S = ∑ j ∈ Finset.range n, ∫ t in x j..x (j + 1), (h (x j) : ℂ) * F' t :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj_lt : j < n := Finset.mem_range.mp hj
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hx_le j)
            (hF_cont.mono (hsub_j' j hj_lt)) (fun t ht ↦ hF_deriv t
              ⟨lt_of_le_of_lt (hx_mem j hj_lt.le).1 ht.1,
               lt_of_lt_of_le ht.2 (hx_mem (j + 1) hj_lt).2⟩) (hint_F' j hj_lt)]
    rw [hI, hS, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ε / (n : ℝ)) fun j hj ↦
      ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ hn_pos.ne']))
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [← intervalIntegral.integral_sub (hint_sub j hj_lt) ((hint_F' j hj_lt).const_mul _)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x j) (b := x (j + 1))
      (f := fun t ↦ (h t : ℂ) * F' t - (h (x j) : ℂ) * F' t)
      (C := ε / (L * (M + 1)) * (M + 1)) fun t ht ↦ by
        rw [Set.uIoc_of_le (hx_le j)] at ht
        have ht_mem : t ∈ Set.Icc a b :=
          ⟨(hx_mem j hj_lt.le).1.trans ht.1.le, ht.2.trans (hx_mem (j + 1) hj_lt).2⟩
        have hdist : dist t (x j) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
          exact (sub_le_sub_right ht.2 (x j)).trans_lt (by rw [hx_diff]; exact hstep_lt)
        have hh_diff : |h t - h (x j)| < ε / (L * (M + 1)) := by
          simpa [Real.dist_eq] using hδ t ht_mem (x j) (hx_mem j hj_lt.le) hdist
        rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hh_diff.le ((hM t ht_mem).trans (by linarith)) (norm_nonneg _) hε'_pos.le
    rw [abs_of_nonneg (sub_nonneg.mpr (hx_le j)), hx_diff] at hbd
    have hM1 : M + 1 ≠ 0 := by linarith
    exact hbd.trans_eq (by field_simp [hL_pos.ne', hM1, hn_pos.ne'])
  have hS_le : ‖S‖ ≤ (|h a| + |h b| + (h b - h a)) * K := by
    have habel : S = (h (x m) : ℂ) * F b - (h a : ℂ) * F a -
        ∑ j ∈ Finset.range m, ((h (x (j + 1)) - h (x j) : ℝ) : ℂ) * F (x (j + 1)) := by
      dsimp [S]
      rw [show n = m + 1 from rfl,
        sum_range_mul_sub_eq' (fun j ↦ h (x j)) (fun j ↦ F (x j)) m,
        hx0, show x (m + 1) = b from hxn]
    have hnorm_sum :
        ‖∑ j ∈ Finset.range m, ((h (x (j + 1)) - h (x j) : ℝ) : ℂ) * F (x (j + 1))‖ ≤
          (h (x m) - h a) * K := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun j ↦ (h (x (j + 1)) - h (x j)) * K) fun j hj ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, Finset.sum_range_sub (fun j ↦ h (x j)) m, hx0]))
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hh_le : h (x j) ≤ h (x (j + 1)) :=
        hh_mono (hx_mem j (by omega)) (hx_mem (j + 1) (by omega)) (hx_le j)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hh_le)]
      exact mul_le_mul_of_nonneg_left (hK (x (j + 1)) (hx_mem (j + 1) (by omega)))
        (sub_nonneg.mpr hh_le)
    have hxm_le_b : h (x m) ≤ h b :=
      hh_mono (hx_mem m (Nat.le_succ m)) ⟨hab, le_rfl⟩ (hxn ▸ hx_le m)
    have h1 : ‖(h (x m) : ℂ) * F b - (h a : ℂ) * F a‖ ≤ |h (x m)| * K + |h a| * K := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      · exact mul_le_mul_of_nonneg_left (hK b ⟨hab, le_rfl⟩) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left (hK a ⟨le_rfl, hab⟩) (abs_nonneg _)
    have htri : ‖S‖ ≤ (|h (x m)| + |h a| + (h (x m) - h a)) * K := by
      rw [habel]; have h2 := (norm_sub_le _ _).trans (add_le_add h1 hnorm_sum); linarith
    exact htri.trans (mul_le_mul_of_nonneg_right (by linarith [abs_add_self_mono' hxm_le_b]) hK_nn)
  rw [show ∫ t in a..b, (h t : ℂ) * F' t = S + ((∫ t in a..b, (h t : ℂ) * F' t) - S) by ring]
  exact (norm_add_le _ _).trans (add_le_add hS_le herr_le)

private lemma norm_integral_ofReal_mul_deriv_le_of_antitoneOn
    {a b K : ℝ} {h : ℝ → ℝ} {F F' : ℝ → ℂ} (hab : a ≤ b)
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_anti : AntitoneOn h (Set.Icc a b))
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc a b)) (hK : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ K) :
    ‖∫ x in a..b, (h x : ℂ) * F' x‖ ≤ (|h a| + |h b| + (h a - h b)) * K := by
  have hneg := norm_integral_ofReal_mul_deriv_le_of_monotoneOn (h := fun x ↦ -h x) hab hh_cont.neg
    (fun x hx y hy hxy ↦ neg_le_neg (hh_anti hx hy hxy)) hF_cont hF_deriv hF'_cont hK
  have hrew : (∫ x in a..b, ((-h x : ℝ) : ℂ) * F' x) = -(∫ x in a..b, (h x : ℂ) * F' x) := by
    simp_rw [Complex.ofReal_neg, neg_mul]; exact intervalIntegral.integral_neg
  rw [hrew, norm_neg, abs_neg, abs_neg, show -h b - -h a = h a - h b by ring] at hneg
  exact hneg

private lemma const_sign_of_continuousOn_Icc {a b L : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hg : ContinuousOn g (Set.Icc a b)) (hbd : ∀ x ∈ Set.Icc a b, L ≤ |g x|) :
    (∀ x ∈ Set.Icc a b, L ≤ g x) ∨ (∀ x ∈ Set.Icc a b, g x ≤ -L) := by
  have hne : ∀ x ∈ Set.Icc a b, g x ≠ 0 := fun x hx hz ↦ by
    have := hbd x hx; rw [hz, abs_zero] at this; linarith
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hsame : ∀ x ∈ Set.Icc a b, 0 < g x * g a := fun x hx ↦ by
    by_contra! hle
    have hlt : g x * g a < 0 := lt_of_le_of_ne hle (mul_ne_zero (hne x hx) (hne a ha_mem))
    have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
    have h0 : (0 : ℝ) ∈ Set.uIcc (g a) (g x) := by
      rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.mem_uIcc.mpr (Or.inl ⟨h2.le, h1.le⟩)
      · exact Set.mem_uIcc.mpr (Or.inr ⟨h1.le, h2.le⟩)
    obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_uIcc (hg.mono (by rw [Set.uIcc_of_le hx.1]; exact hsub)) h0
    rw [Set.uIcc_of_le hx.1] at hz; exact hne z (hsub hz) hz0
  rcases lt_or_gt_of_ne (hne a ha_mem) with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    have hgx := (mul_pos_iff.mp (hsame x hx)).resolve_left fun h ↦ by linarith [h.2]
    have hb := hbd x hx; rw [abs_of_neg hgx.1] at hb; linarith
  · refine Or.inl fun x hx ↦ ?_
    have hgx := (mul_pos_iff.mp (hsame x hx)).resolve_right fun h ↦ by linarith [h.2]
    have hb := hbd x hx; rwa [abs_of_pos hgx.1] at hb

private lemma norm_intervalIntegral_stdExp_neg_of_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) :
    ‖∫ x in a..b, stdExp (-f x)‖ = ‖∫ x in a..b, stdExp (f x)‖ := by
  have hint : IntervalIntegrable (fun x ↦ stdExp (f x)) MeasureTheory.volume a b :=
    (continuous_stdExp.comp_continuousOn hf).intervalIntegrable
  have hstar : (∫ x in a..b, stdExp (-f x)) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ x in a..b, stdExp (f x)) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ) hint]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    exact (star_stdExp (f x)).symm
  rw [hstar]; exact Complex.norm_conj _

/-- **First-derivative oscillatory integral bound** (integration by parts via monotone
multipliers): if $a \le b$, $f \in C([a, b]) \cap C^1(a, b)$ has continuous monotone (or antitone)
derivative $f'$ satisfying $|f'(x)| \ge \lambda > 0$ on $[a, b]$, then
$\left|\int_a^b e(f(x))\, dx\right| \le \frac{1}{\pi \lambda}$. -/
theorem norm_intervalIntegral_stdExp_le_of_first_deriv
    {a b lam : ℝ} {f f' : ℝ → ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hbd : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|) :
    ‖∫ x in a..b, stdExp (f x)‖ ≤ 1 / (Real.pi * lam) := by
  suffices hpos : ∀ (g g' : ℝ → ℝ), ContinuousOn g (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) → ContinuousOn g' (Set.Icc a b) →
      (MonotoneOn g' (Set.Icc a b) ∨ AntitoneOn g' (Set.Icc a b)) →
      (∀ x ∈ Set.Icc a b, lam ≤ g' x) → ‖∫ x in a..b, stdExp (g x)‖ ≤ 1 / (Real.pi * lam) by
    rcases const_sign_of_continuousOn_Icc hab hlam hf'_cont hbd with h1 | h2
    · exact hpos f f' hf_cont hf_deriv hf'_cont hf'_mono h1
    · rw [← norm_intervalIntegral_stdExp_neg_of_continuousOn (by rwa [Set.uIcc_of_le hab])]
      exact hpos (fun x ↦ -f x) (fun x ↦ -f' x) hf_cont.neg
        (fun x hx ↦ (hf_deriv x hx).neg) hf'_cont.neg
        (hf'_mono.elim (fun hm ↦ Or.inr fun x hx y hy hxy ↦ neg_le_neg (hm hx hy hxy))
          (fun ha ↦ Or.inl fun x hx y hy hxy ↦ neg_le_neg (ha hx hy hxy)))
        (fun x hx ↦ by linarith [h2 x hx])
  intro g g' hg_cont hg_deriv hg'_cont hg'_mono hg_ge
  let h : ℝ → ℝ := fun x ↦ (g' x)⁻¹
  let F : ℝ → ℂ := fun x ↦ stdExp (g x) / (2 * (Real.pi : ℂ) * Complex.I)
  let F' : ℝ → ℂ := fun x ↦ (g' x : ℂ) * stdExp (g x)
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hg'_ne : ∀ x ∈ Set.Icc a b, g' x ≠ 0 := fun x hx ↦ by linarith [hg_ge x hx]
  have hh_cont : ContinuousOn h (Set.Icc a b) := hg'_cont.inv₀ hg'_ne
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    (continuous_stdExp.comp_continuousOn hg_cont).div_const _
  have hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x := fun x hx ↦ by
    refine (((hasDerivAt_stdExp (g x)).scomp x (hg_deriv x hx)).div_const _).congr_deriv ?_
    rw [Complex.real_smul]; dsimp [F']; field_simp [h2pi_ne]
  have hF'_cont : ContinuousOn F' (Set.Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hg'_cont).mul
      (continuous_stdExp.comp_continuousOn hg_cont)
  have hF_norm : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ (2 * Real.pi)⁻¹ := fun x _ ↦ by
    dsimp [F]
    rw [norm_div, norm_stdExp, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, one_div]
  have hint_eq : ∫ x in a..b, stdExp (g x) = ∫ x in a..b, (h x : ℂ) * F' x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; dsimp [h, F']
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hg'_ne x hx), Complex.ofReal_one,
        one_mul]
  have hh_pos : ∀ x ∈ Set.Icc a b, 0 < h x := fun x hx ↦ inv_pos.mpr (by linarith [hg_ge x hx])
  have hh_le : ∀ x ∈ Set.Icc a b, h x ≤ lam⁻¹ := fun x hx ↦
    (inv_le_inv₀ (by linarith [hg_ge x hx]) hlam).mpr (hg_ge x hx)
  rw [hint_eq]
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩; have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  rcases hg'_mono with hm | ha
  · have hh_anti : AntitoneOn h (Set.Icc a b) := fun x hx y hy hxy ↦
      (inv_le_inv₀ (by linarith [hg_ge y hy]) (by linarith [hg_ge x hx])).mpr (hm hx hy hxy)
    have hbd_int := norm_integral_ofReal_mul_deriv_le_of_antitoneOn hab hh_cont hh_anti hF_cont
      hF_deriv hF'_cont hF_norm
    rw [abs_of_pos (hh_pos a ha_mem), abs_of_pos (hh_pos b hb_mem)] at hbd_int
    calc ‖∫ x in a..b, (h x : ℂ) * F' x‖ ≤ (h a + h b + (h a - h b)) * (2 * Real.pi)⁻¹ := hbd_int
      _ = (2 * h a) * (2 * Real.pi)⁻¹ := by ring
      _ ≤ (2 * lam⁻¹) * (2 * Real.pi)⁻¹ := by gcongr; exact hh_le a ha_mem
      _ = 1 / (Real.pi * lam) := by field_simp [Real.pi_ne_zero, hlam.ne']
  · have hh_mono : MonotoneOn h (Set.Icc a b) := fun x hx y hy hxy ↦
      (inv_le_inv₀ (by linarith [hg_ge x hx]) (by linarith [hg_ge y hy])).mpr (ha hx hy hxy)
    have hbd_int := norm_integral_ofReal_mul_deriv_le_of_monotoneOn hab hh_cont hh_mono hF_cont
      hF_deriv hF'_cont hF_norm
    rw [abs_of_pos (hh_pos a ha_mem), abs_of_pos (hh_pos b hb_mem)] at hbd_int
    calc ‖∫ x in a..b, (h x : ℂ) * F' x‖ ≤ (h a + h b + (h b - h a)) * (2 * Real.pi)⁻¹ := hbd_int
      _ = (2 * h b) * (2 * Real.pi)⁻¹ := by ring
      _ ≤ (2 * lam⁻¹) * (2 * Real.pi)⁻¹ := by gcongr; exact hh_le b hb_mem
      _ = 1 / (Real.pi * lam) := by field_simp [Real.pi_ne_zero, hlam.ne']

private lemma not_pos_and_neg_deriv_on_Ioo {a b lam : ℝ} {g' g'' : ℝ → ℝ}
    (hg'_cont : ContinuousOn g' (Set.Ioo a b))
    (hg'_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g' (g'' x) x)
    (hbd : ∀ x ∈ Set.Ioo a b, lam ≤ |g'' x|)
    (hlam : 0 < lam) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Ioo a b) (hx₂ : x₂ ∈ Set.Ioo a b)
    (hlt : x₁ < x₂) : ¬ (0 < g'' x₁ ∧ g'' x₂ < 0) := by
  rintro ⟨h1, h2⟩
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo a b :=
    fun z hz ↦ ⟨hx₁.1.trans_le hz.1, hz.2.trans_lt hx₂.2⟩
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x₁, le_rfl, hlt.le⟩
    (hg'_cont.mono hsub)
  have hc_ne1 : c ≠ x₁ := by
    intro hc1; subst hc1
    have hts : Filter.Tendsto (slope g' c) (nhdsWithin c (Set.Ioi c)) (nhds (g'' c)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hg'_deriv c hx₁)).mono_left (nhdsGT_le_nhdsNE c)
    obtain ⟨y, hy_pos, hy_oo⟩ :=
      ((hts.eventually (Ioi_mem_nhds h1)).and (Ioo_mem_nhdsGT hlt)).exists
    have hlt_y : g' c < g' y := by
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hy_oo.1), zero_mul] at hy_pos; linarith
    exact hlt_y.not_ge (hc_max ⟨hy_oo.1.le, hy_oo.2.le⟩)
  have hc_ne2 : c ≠ x₂ := by
    intro hc2; subst hc2
    have hts : Filter.Tendsto (slope g' c) (nhdsWithin c (Set.Iio c)) (nhds (g'' c)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hg'_deriv c hx₂)).mono_left (nhdsLT_le_nhdsNE c)
    obtain ⟨y, hy_neg, hy_oo⟩ :=
      ((hts.eventually (Iio_mem_nhds h2)).and (Ioo_mem_nhdsLT hlt)).exists
    have hlt_y : g' c < g' y := by
      rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hy_oo.2), zero_mul] at hy_neg; linarith
    exact hlt_y.not_ge (hc_max ⟨hy_oo.1.le, hy_oo.2.le⟩)
  have hc_oo : c ∈ Set.Ioo x₁ x₂ :=
    ⟨lt_of_le_of_ne hc_mem.1 hc_ne1.symm, lt_of_le_of_ne hc_mem.2 hc_ne2⟩
  have hzero : g'' c = 0 :=
    (hc_max.isLocalMax (Icc_mem_nhds hc_oo.1 hc_oo.2)).hasDerivAt_eq_zero
      (hg'_deriv c ⟨lt_trans hx₁.1 hc_oo.1, lt_trans hc_oo.2 hx₂.2⟩)
  have hlam_c := hbd c ⟨lt_trans hx₁.1 hc_oo.1, lt_trans hc_oo.2 hx₂.2⟩
  rw [hzero, abs_zero] at hlam_c; linarith

private lemma const_sign_deriv_of_pos_le_abs {a b lam : ℝ} {f' f'' : ℝ → ℝ}
    (hab : a < b) (hlam : 0 < lam) (hf'_cont : ContinuousOn f' (Set.Ioo a b))
    (hf'_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f' (f'' x) x)
    (hbd : ∀ x ∈ Set.Ioo a b, lam ≤ |f'' x|) :
    (∀ x ∈ Set.Ioo a b, lam ≤ f'' x) ∨ (∀ x ∈ Set.Ioo a b, f'' x ≤ -lam) := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hne : ∀ x ∈ Set.Ioo a b, f'' x ≠ 0 := fun x hx hz ↦ by
    have := hbd x hx; rw [hz, abs_zero] at this; linarith
  have hsame : ∀ x ∈ Set.Ioo a b, 0 < f'' x * f'' ((a + b) / 2) := fun x hx ↦ by
    by_contra! hle
    have hlt := lt_of_le_of_ne hle (mul_ne_zero (hne x hx) (hne _ hmid))
    rcases lt_trichotomy x ((a + b) / 2) with hxm | rfl | hmx
    · rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact not_pos_and_neg_deriv_on_Ioo hf'_cont hf'_deriv hbd hlam hx hmid hxm ⟨h1, h2⟩
      · exact not_pos_and_neg_deriv_on_Ioo hf'_cont.neg (fun z hz ↦ (hf'_deriv z hz).neg)
          (fun z hz ↦ by simpa using hbd z hz) hlam hx hmid hxm ⟨by linarith, by linarith⟩
    · exact not_lt.mpr (mul_self_nonneg (f'' ((a + b) / 2))) hlt
    · rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact not_pos_and_neg_deriv_on_Ioo hf'_cont.neg (fun z hz ↦ (hf'_deriv z hz).neg)
          (fun z hz ↦ by simpa using hbd z hz) hlam hmid hx hmx ⟨by linarith, by linarith⟩
      · exact not_pos_and_neg_deriv_on_Ioo hf'_cont hf'_deriv hbd hlam hmid hx hmx ⟨h2, h1⟩
  rcases lt_or_gt_of_ne (hne _ hmid) with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    have hx_neg := (mul_pos_iff.mp (hsame x hx)).resolve_left fun h ↦ by linarith [h.2]
    have := hbd x hx; rw [abs_of_neg hx_neg.1] at this; linarith
  · refine Or.inl fun x hx ↦ ?_
    have hx_pos := (mul_pos_iff.mp (hsame x hx)).resolve_right fun h ↦ by linarith [h.2]
    have := hbd x hx; rwa [abs_of_pos hx_pos.1] at this

private lemma deriv_sub_ge_of_lower_bound {a b lam : ℝ} {f' f'' : ℝ → ℝ}
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f' (f'' x) x)
    (hf''_ge : ∀ x ∈ Set.Ioo a b, lam ≤ f'' x) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    lam * (y - x) ≤ f' y - f' x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' hlt (hf'_cont.mono hsub)
    fun z hz ↦ hf'_deriv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
  have hc_ge := hf''_ge c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  nlinarith [sub_pos.mpr hlt]

private lemma norm_intervalIntegral_stdExp_le_half_of_deriv_ge_zero {a b lam : ℝ}
    {f f' f'' : ℝ → ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f' (f'' x) x)
    (hf''_ge : ∀ x ∈ Set.Ioo a b, lam ≤ f'' x) (h0 : 0 ≤ f' a ∨ f' b ≤ 0) :
    ‖∫ x in a..b, stdExp (f x)‖ ≤ 2 * lam ^ (-(1 / 2 : ℝ)) := by
  suffices hleft : ∀ {u v : ℝ} {g g' g'' : ℝ → ℝ}, u ≤ v → ContinuousOn g (Set.Icc u v) →
      (∀ x ∈ Set.Ioo u v, HasDerivAt g (g' x) x) → ContinuousOn g' (Set.Icc u v) →
      (∀ x ∈ Set.Ioo u v, HasDerivAt g' (g'' x) x) → (∀ x ∈ Set.Ioo u v, lam ≤ g'' x) →
      0 ≤ g' u → ‖∫ x in u..v, stdExp (g x)‖ ≤ 2 * lam ^ (-(1 / 2 : ℝ)) by
    rcases h0 with ha0 | hb0
    · exact hleft hab hf_cont hf_deriv hf'_cont hf'_deriv hf''_ge ha0
    · have hneg_int : ∫ x in -b..-a, stdExp (f (-x)) = ∫ x in a..b, stdExp (f x) := by
        simpa using (intervalIntegral.integral_comp_neg
          (fun x ↦ stdExp (f (-x))) (a := a) (b := b)).symm
      rw [← hneg_int]
      have hmap : ∀ x ∈ Set.Icc (-b) (-a), -x ∈ Set.Icc a b :=
        fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hmap_oo : ∀ x ∈ Set.Ioo (-b) (-a), -x ∈ Set.Ioo a b :=
        fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      refine hleft (by linarith) (hf_cont.comp continuous_neg.continuousOn hmap)
        (fun x hx ↦ ((hf_deriv (-x) (hmap_oo x hx)).comp x (hasDerivAt_neg x)).congr_deriv
          (by simp [Function.comp_def]))
        ((hf'_cont.comp continuous_neg.continuousOn hmap).neg :
          ContinuousOn (fun x ↦ -f' (-x)) _)
        (fun x hx ↦ (((hf'_deriv (-x) (hmap_oo x hx)).comp x (hasDerivAt_neg x)).neg).congr_deriv
          (by ring))
        (fun x hx ↦ by simpa using hf''_ge (-x) (hmap_oo x hx)) (by simpa using hb0)
  intro u v g g' g'' huv hg_cont hg_deriv hg'_cont hg'_deriv hg''_ge hu0
  rcases eq_or_lt_of_le huv with rfl | _
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  set r : ℝ := Real.sqrt lam
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hlam
  have hinv_eq : r⁻¹ = lam ^ (-(1 / 2 : ℝ)) := by
    dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le]
  have hmono : MonotoneOn g' (Set.Icc u v) := fun x hx y hy hxy ↦ by
    have := deriv_sub_ge_of_lower_bound hg'_cont hg'_deriv hg''_ge hx hy hxy
    nlinarith [sub_nonneg.mpr hxy]
  have hint_bd : ∀ c d : ℝ, c ≤ d → ‖∫ x in c..d, stdExp (g x)‖ ≤ d - c := fun c d hcd ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun x _ ↦ by
      rw [norm_stdExp]).trans_eq ?_
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hcd)]
  have hpi_inv : 1 / (Real.pi * r) ≤ (1 / 3) * r⁻¹ := by
    rw [one_div, mul_inv, mul_comm (Real.pi)⁻¹ r⁻¹, mul_comm (1 / 3 : ℝ) r⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_pos.le)
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le
  have hfirst_sub : ∀ {c d : ℝ}, u ≤ c → c ≤ d → d ≤ v → (∀ x ∈ Set.Icc c d, r ≤ |g' x|) →
      ‖∫ x in c..d, stdExp (g x)‖ ≤ (1 / 3) * r⁻¹ := fun huc hcd hdv hbd_r ↦ by
    have hsub := Set.Icc_subset_Icc huc hdv
    exact (norm_intervalIntegral_stdExp_le_of_first_deriv hcd hr_pos (hg_cont.mono hsub)
      (fun x hx ↦ hg_deriv x ⟨lt_of_le_of_lt huc hx.1, lt_of_lt_of_le hx.2 hdv⟩)
      (hg'_cont.mono hsub) (Or.inl (hmono.mono hsub)) hbd_r).trans hpi_inv
  have hsplit_len : ∀ (c d : ℝ), u ≤ c → c ≤ d → d ≤ v → g' d - g' c ≤ r → d - c ≤ r⁻¹ :=
    fun c d huc hcd hdv hgap_le ↦ by
      have hgap := deriv_sub_ge_of_lower_bound hg'_cont hg'_deriv hg''_ge
        ⟨huc, hcd.trans hdv⟩ ⟨huc.trans hcd, hdv⟩ hcd
      rw [mul_comm, ← le_div_iff₀ hlam] at hgap
      calc d - c ≤ (g' d - g' c) / lam := hgap
        _ ≤ r / lam := div_le_div_of_nonneg_right hgap_le hlam.le
        _ = r⁻¹ := by field_simp [hlam.ne', hr_pos.ne']; exact Real.sq_sqrt hlam.le
  by_cases hvr : g' v ≤ r
  · exact ((hint_bd u v huv).trans (hsplit_len u v le_rfl huv le_rfl (by linarith))).trans
      (by rw [hinv_eq]; linarith [Real.rpow_pos_of_pos hlam (-(1 / 2 : ℝ))])
  push Not at hvr
  by_cases hur : r ≤ g' u
  · exact (hfirst_sub le_rfl huv le_rfl fun x hx ↦ by
      have := hmono ⟨le_rfl, huv⟩ hx hx.1; rw [abs_of_nonneg (by linarith)]; linarith).trans
      (by rw [hinv_eq]; linarith [Real.rpow_pos_of_pos hlam (-(1 / 2 : ℝ))])
  push Not at hur
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc huv hg'_cont ⟨hur.le, hvr.le⟩
  have hsplit : ∫ x in u..v, stdExp (g x) =
      (∫ x in u..c, stdExp (g x)) + ∫ x in c..v, stdExp (g x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_stdExp.comp_continuousOn (hg_cont.mono
        (by rw [Set.uIcc_of_le hc.1]; exact Set.Icc_subset_Icc_right hc.2))).intervalIntegrable
      (continuous_stdExp.comp_continuousOn (hg_cont.mono
        (by rw [Set.uIcc_of_le hc.2]; exact Set.Icc_subset_Icc_left hc.1))).intervalIntegrable
      ).symm
  have h1 : ‖∫ x in u..c, stdExp (g x)‖ ≤ r⁻¹ :=
    (hint_bd u c hc.1).trans (hsplit_len u c le_rfl hc.1 hc.2 (by linarith))
  have h2 : ‖∫ x in c..v, stdExp (g x)‖ ≤ (1 / 3) * r⁻¹ :=
    hfirst_sub hc.1 hc.2 le_rfl fun x hx ↦ by
      have := hmono hc ⟨hc.1.trans hx.1, hx.2⟩ hx.1; rw [abs_of_nonneg (by linarith)]; linarith
  rw [hsplit]
  calc ‖(∫ x in u..c, stdExp (g x)) + ∫ x in c..v, stdExp (g x)‖
      ≤ ‖∫ x in u..c, stdExp (g x)‖ + ‖∫ x in c..v, stdExp (g x)‖ := norm_add_le _ _
    _ ≤ r⁻¹ + (1 / 3) * r⁻¹ := add_le_add h1 h2
    _ ≤ 2 * lam ^ (-(1 / 2 : ℝ)) := by rw [← hinv_eq]; linarith [inv_pos.mpr hr_pos]

/-- **Second-derivative oscillatory integral bound** (van der Corput's second-derivative test):
if $a \le b$, $f \in C([a, b])$, $f$ is differentiable on $(a, b)$ with continuous derivative
$f'$ on $[a, b]$, and $f'$ is differentiable on $(a, b)$ with $|f''(x)| \ge \lambda > 0$ on
$(a, b)$, then $\left|\int_a^b e(f(x))\, dx\right| \le 4 \lambda^{-1/2}$. -/
theorem norm_intervalIntegral_stdExp_le_of_second_deriv
    {a b lam : ℝ} {f f' f'' : ℝ → ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f' (f'' x) x)
    (hbd : ∀ x ∈ Set.Ioo a b, lam ≤ |f'' x|) :
    ‖∫ x in a..b, stdExp (f x)‖ ≤ 4 * lam ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  suffices hpos : ∀ (g g' g'' : ℝ → ℝ), ContinuousOn g (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) → ContinuousOn g' (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt g' (g'' x) x) →
      (∀ x ∈ Set.Ioo a b, lam ≤ g'' x) → ‖∫ x in a..b, stdExp (g x)‖ ≤ 4 * lam ^ (-(1 / 2 : ℝ)) by
    rcases const_sign_deriv_of_pos_le_abs hlt hlam (hf'_cont.mono Set.Ioo_subset_Icc_self)
        hf'_deriv hbd with h1 | h2
    · exact hpos f f' f'' hf_cont hf_deriv hf'_cont hf'_deriv h1
    · rw [← norm_intervalIntegral_stdExp_neg_of_continuousOn (by rwa [Set.uIcc_of_le hab])]
      exact hpos (fun x ↦ -f x) (fun x ↦ -f' x) (fun x ↦ -f'' x) hf_cont.neg
        (fun x hx ↦ (hf_deriv x hx).neg) hf'_cont.neg (fun x hx ↦ (hf'_deriv x hx).neg)
        fun x hx ↦ by linarith [h2 x hx]
  intro g g' g'' hg_cont hg_deriv hg'_cont hg'_deriv hg''_ge
  by_cases h0 : 0 ≤ g' a ∨ g' b ≤ 0
  · exact (norm_intervalIntegral_stdExp_le_half_of_deriv_ge_zero hab hlam hg_cont hg_deriv hg'_cont
      hg'_deriv hg''_ge h0).trans (by linarith [Real.rpow_pos_of_pos hlam (-(1 / 2 : ℝ))])
  push Not at h0
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hab hg'_cont ⟨h0.1.le, h0.2.le⟩
  have hsplit : ∫ x in a..b, stdExp (g x) =
      (∫ x in a..c, stdExp (g x)) + ∫ x in c..b, stdExp (g x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_stdExp.comp_continuousOn (hg_cont.mono
        (by rw [Set.uIcc_of_le hc.1]; exact Set.Icc_subset_Icc_right hc.2))).intervalIntegrable
      (continuous_stdExp.comp_continuousOn (hg_cont.mono
        (by rw [Set.uIcc_of_le hc.2]; exact Set.Icc_subset_Icc_left hc.1))).intervalIntegrable
      ).symm
  have h1 := norm_intervalIntegral_stdExp_le_half_of_deriv_ge_zero hc.1 hlam
    (hg_cont.mono (Set.Icc_subset_Icc_right hc.2))
    (fun x hx ↦ hg_deriv x ⟨hx.1, hx.2.trans_le hc.2⟩)
    (hg'_cont.mono (Set.Icc_subset_Icc_right hc.2))
    (fun x hx ↦ hg'_deriv x ⟨hx.1, hx.2.trans_le hc.2⟩)
    (fun x hx ↦ hg''_ge x ⟨hx.1, hx.2.trans_le hc.2⟩) (Or.inr hgc.le)
  have h2 := norm_intervalIntegral_stdExp_le_half_of_deriv_ge_zero hc.2 hlam
    (hg_cont.mono (Set.Icc_subset_Icc_left hc.1))
    (fun x hx ↦ hg_deriv x ⟨hc.1.trans_lt hx.1, hx.2⟩)
    (hg'_cont.mono (Set.Icc_subset_Icc_left hc.1))
    (fun x hx ↦ hg'_deriv x ⟨hc.1.trans_lt hx.1, hx.2⟩)
    (fun x hx ↦ hg''_ge x ⟨hc.1.trans_lt hx.1, hx.2⟩) (Or.inl hgc.ge)
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

/-! #### Quantitative Stationary Phase via Fresnel Tails -/

private lemma intervalIntegral_exp_I_sq_zero_eq {r : ℝ} :
    ∫ y in (0 : ℝ)..r, Complex.exp (Complex.I * (y : ℂ) ^ 2) =
      ((Real.fresnelCosTail 0 : ℂ) + Complex.I * Real.fresnelSinTail 0) -
        ((Real.fresnelCosTail r : ℂ) + Complex.I * Real.fresnelSinTail r) := by
  have hint_c : Continuous fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2) := by fun_prop
  have hdiff : ∀ T : ℝ,
      (∫ y in (0 : ℝ)..T, Complex.exp (Complex.I * (y : ℂ) ^ 2)) -
        (∫ y in r..T, Complex.exp (Complex.I * (y : ℂ) ^ 2)) =
      ∫ y in (0 : ℝ)..r, Complex.exp (Complex.I * (y : ℂ) ^ 2) := fun T ↦ by
    rw [sub_eq_iff_eq_add, add_comm, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_c.intervalIntegrable 0 r) (hint_c.intervalIntegrable r T), add_comm]
  exact tendsto_const_nhds_iff.mp
    (((Real.tendsto_intervalIntegral_exp_I_sq_atTop 0).sub
      (Real.tendsto_intervalIntegral_exp_I_sq_atTop r)).congr hdiff)

private lemma norm_fresnelTail_le_of_nonneg {r : ℝ} (hr : 0 < r) :
    ‖(Real.fresnelCosTail r : ℂ) + Complex.I * Real.fresnelSinTail r‖ ≤
      if 1 ≤ r then r⁻¹ else Real.sqrt Real.pi / 2 + 1 := by
  split_ifs with hr1
  · have hsub := Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le hr
    have hmain : ‖-Complex.exp (Complex.I * (r : ℂ) ^ 2) / (2 * Complex.I * (r : ℂ))‖ =
        (2 * r)⁻¹ := by
      have hexp : ‖Complex.exp (Complex.I * (r : ℂ) ^ 2)‖ = 1 := by
        rw [show Complex.I * (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_div, norm_neg, hexp, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, one_div]
    have htri := (norm_le_norm_add_norm_sub'
      ((Real.fresnelCosTail r : ℂ) + Complex.I * Real.fresnelSinTail r)
      (-Complex.exp (Complex.I * (r : ℂ) ^ 2) / (2 * Complex.I * (r : ℂ)))).trans
      (add_le_add hmain.le hsub)
    have hr3 : 1 / (2 * r ^ 3) ≤ 1 / (2 * r) := by
      have hsq : r ≤ r ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h12 : (2 * r)⁻¹ + 1 / (2 * r ^ 3) ≤ r⁻¹ := by
      have : 1 / (2 * r) + 1 / (2 * r) = r⁻¹ := by field_simp [hr.ne']; ring
      linarith [show (2 * r)⁻¹ = 1 / (2 * r) from (one_div _).symm]
    exact htri.trans h12
  · push Not at hr1
    have h0 : ‖(Real.fresnelCosTail 0 : ℂ) + Complex.I * Real.fresnelSinTail 0‖ =
        Real.sqrt Real.pi / 2 := by
      rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero,
        show ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) +
            Complex.I * ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) =
          ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * ((1 : ℂ) + Complex.I) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show (1 : ℂ) + Complex.I = ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I by simp,
        Complex.norm_add_mul_I]
      norm_num
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    have hsub_le : ‖∫ y in (0 : ℝ)..r, Complex.exp (Complex.I * (y : ℂ) ^ 2)‖ ≤ 1 := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun y _ ↦ ?_).trans
        (by rw [one_mul, sub_zero, abs_of_pos hr]; exact hr1.le)
      rw [show Complex.I * (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    calc ‖(Real.fresnelCosTail r : ℂ) + Complex.I * Real.fresnelSinTail r‖
        = ‖((Real.fresnelCosTail 0 : ℂ) + Complex.I * Real.fresnelSinTail 0) -
            ∫ y in (0 : ℝ)..r, Complex.exp (Complex.I * (y : ℂ) ^ 2)‖ := by
          rw [intervalIntegral_exp_I_sq_zero_eq]; congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

private lemma fresnelTail_div_sqrt_pi_mu_le {lam μ d s_val : ℝ}
    (hlam : 0 < lam) (hlam_mu : lam ≤ μ) (hd : 0 < d) (hs_pos : 0 < s_val)
    (hs : lam ≤ μ * s_val ^ 2) :
    ‖(Real.fresnelCosTail (Real.sqrt (Real.pi * μ) * d * s_val) : ℂ) +
        Complex.I * Real.fresnelSinTail (Real.sqrt (Real.pi * μ) * d * s_val)‖ /
        Real.sqrt (Real.pi * μ) ≤
      min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * d)) := by
  have hμ_pos : 0 < μ := hlam.trans_le hlam_mu
  set r : ℝ := Real.sqrt (Real.pi * μ) * d * s_val
  have hr_pos : 0 < r := by positivity
  have hr_ge : Real.sqrt (Real.pi * lam) * d ≤ r := by
    rw [← Real.sqrt_sq hr_pos.le, ← Real.sqrt_sq hd.le, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc Real.pi * lam * d ^ 2 ≤ Real.pi * (μ * s_val ^ 2) * d ^ 2 := by gcongr
      _ = r ^ 2 := by dsimp [r]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hsqrt_pi_gt : (3 / 2 : ℝ) < Real.sqrt Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  have hinv_sqrt_pi : (Real.sqrt Real.pi)⁻¹ < 2 / 3 := by
    rw [← one_div, one_div_lt (by positivity) (by norm_num)]; linarith
  have hsqrt_lam : Real.sqrt lam ^ (-1 : ℝ) = lam ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le]
  have hden_pos : 0 < Real.sqrt (Real.pi * μ) := by positivity
  have hden_ge : Real.sqrt (Real.pi * lam) ≤ Real.sqrt (Real.pi * μ) :=
    Real.sqrt_le_sqrt (by gcongr)
  have hbd := norm_fresnelTail_le_of_nonneg hr_pos
  by_cases hr1 : 1 ≤ r
  · simp only [hr1, ↓reduceIte] at hbd
    refine (div_le_div_of_nonneg_right hbd hden_pos.le).trans (le_min ?_ ?_)
    · calc r⁻¹ / Real.sqrt (Real.pi * μ) ≤ 1 / Real.sqrt (Real.pi * lam) := by
            rw [one_div, div_eq_mul_inv]
            simpa using mul_le_mul ((inv_le_one_iff₀).mpr (Or.inr hr1))
              ((inv_le_inv₀ hden_pos (by positivity)).mpr hden_ge) (by positivity) zero_le_one
        _ ≤ 2 * lam ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_mul Real.pi_pos.le, one_div, mul_inv,
              ← Real.rpow_neg_one (Real.sqrt lam), hsqrt_lam]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hlam_d : lam * d ≤ Real.sqrt (Real.pi * μ) * r := calc
        lam * d ≤ Real.pi * (lam * d) :=
          le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
        _ = Real.sqrt (Real.pi * lam) * (Real.sqrt (Real.pi * lam) * d) := by
            conv_rhs => rw [← mul_assoc, Real.mul_self_sqrt (by positivity), mul_assoc]
        _ ≤ Real.sqrt (Real.pi * μ) * r := mul_le_mul hden_ge hr_ge (by positivity) (by positivity)
      rw [div_eq_mul_inv, ← mul_inv, mul_comm r, one_div]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hlam_d
  · push Not at hr1
    rw [ite_eq_right (fun h ↦ (hr1.not_ge h).elim)] at hbd
    have hsqrt_mu_inv : (Real.sqrt μ)⁻¹ ≤ lam ^ (-(1 / 2 : ℝ)) := by
      rw [← hsqrt_lam, Real.rpow_neg_one]
      exact (inv_le_inv₀ (Real.sqrt_pos.mpr hμ_pos) (Real.sqrt_pos.mpr hlam)).mpr
        (Real.sqrt_le_sqrt hlam_mu)
    have hdiv_bd : ‖(Real.fresnelCosTail r : ℂ) + Complex.I * Real.fresnelSinTail r‖ /
        Real.sqrt (Real.pi * μ) ≤ (7 / 6 : ℝ) * lam ^ (-(1 / 2 : ℝ)) := by
      refine (div_le_div_of_nonneg_right hbd hden_pos.le).trans ?_
      rw [Real.sqrt_mul Real.pi_pos.le,
        show (Real.sqrt Real.pi / 2 + 1) / (Real.sqrt Real.pi * Real.sqrt μ) =
          (1 / 2 + (Real.sqrt Real.pi)⁻¹) * (Real.sqrt μ)⁻¹ by
          field_simp [Real.sqrt_pos.mpr Real.pi_pos, Real.sqrt_pos.mpr hμ_pos]]
      exact mul_le_mul (by linarith) hsqrt_mu_inv (by positivity) (by positivity)
    refine hdiv_bd.trans (le_min (by linarith [Real.rpow_pos_of_pos hlam (-(1 / 2 : ℝ))]) ?_)
    have hpi_d : lam * d < (2 / 3) * lam ^ (1 / 2 : ℝ) := by
      have h1 : Real.sqrt (Real.pi * lam) * d < 1 := hr_ge.trans_lt hr1
      rw [Real.sqrt_mul Real.pi_pos.le] at h1
      have hsp_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have h2 : Real.sqrt lam * d < 2 / 3 := by
        have hlt := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hsp_pos)
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hsp_pos.ne', one_mul, mul_one] at hlt
        exact hlt.trans hinv_sqrt_pi
      rw [show lam * d = (Real.sqrt lam * d) * Real.sqrt lam by
        rw [mul_assoc, mul_comm d, ← mul_assoc, Real.mul_self_sqrt hlam.le], ← Real.sqrt_eq_rpow]
      exact mul_lt_mul_of_pos_right h2 (Real.sqrt_pos.mpr hlam)
    rw [one_div (lam * d)]
    have hinv := (inv_le_inv₀ (by positivity : (0 : ℝ) < (2 / 3) * lam ^ (1 / 2 : ℝ))
      (by positivity : 0 < lam * d)).mpr hpi_d.le
    rw [mul_inv, show ((2 / 3 : ℝ)⁻¹) = 3 / 2 by norm_num, ← Real.rpow_neg hlam.le] at hinv
    linarith [Real.rpow_pos_of_pos hlam (-(1 / 2 : ℝ))]

private lemma mem_Ioo_convex_comb {a b x₀ x t : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) (hx : x ∈ Set.Ioo a b)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : x₀ + t * (x - x₀) ∈ Set.Ioo a b := by
  rw [show x₀ + t * (x - x₀) = (1 - t) * x₀ + t * x by ring]
  exact (convex_Ioo a b) hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring)

private lemma one_sub_pow_integral (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = 1 / ((m : ℝ) + 1) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t ↦ -(1 - t) ^ (m + 1) / ((m : ℝ) + 1)) (fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      refine (((h1.pow (m + 1)).neg).div_const ((m : ℝ) + 1)).congr_deriv ?_
      push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)])
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m).intervalIntegrable 0 1)
  rw [h, sub_self, zero_pow (Nat.succ_ne_zero m), neg_zero, zero_div, sub_zero, zero_sub,
    one_pow, neg_div, neg_neg]

private lemma one_sub_pow_mul_integral (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m * t = 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t ↦ -(1 - t) ^ (m + 1) / ((m : ℝ) + 1) + (1 - t) ^ (m + 2) / ((m : ℝ) + 2))
    (fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      refine ((((h1.pow (m + 1)).neg).div_const ((m : ℝ) + 1)).add
        ((h1.pow (m + 2)).div_const ((m : ℝ) + 2))).congr_deriv ?_
      push_cast
      field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : (m : ℝ) + 2 ≠ 0)]; ring)
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m * t).intervalIntegrable 0 1)
  simp only [sub_zero, one_pow] at h
  rw [h]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : (m : ℝ) + 2 ≠ 0)]; ring

private noncomputable def wInt (x₀ : ℝ) (m : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) ^ m * h (x₀ + t * (x - x₀))

private noncomputable def wIntDeriv (x₀ : ℝ) (m : ℕ) (h' : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) ^ m * t * h' (x₀ + t * (x - x₀))

private lemma intervalIntegrable_wInt {a b x₀ : ℝ} {w h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hw : ContinuousOn w (Set.Icc (0 : ℝ) 1)) (hh : ContinuousOn h (Set.Ioo a b))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    IntervalIntegrable (fun t ↦ w t * h (x₀ + t * (x - x₀))) MeasureTheory.volume 0 1 := by
  have hc : ContinuousOn (fun t ↦ w t * h (x₀ + t * (x - x₀))) (Set.Icc (0 : ℝ) 1) :=
    hw.mul (hh.comp (by fun_prop) fun t ht ↦ mem_Ioo_convex_comb hx₀ hx ht)
  rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hc; exact hc.intervalIntegrable

private lemma abs_wInt_le {a b x₀ M : ℝ} {m : ℕ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hh : ContinuousOn h (Set.Ioo a b))
    (hM : ∀ z ∈ Set.Ioo a b, |h z| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    |wInt x₀ m h x| ≤ M / ((m : ℝ) + 1) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (h x₀)).trans (hM x₀ hx₀)
  have hb := (intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1)
    (μ := MeasureTheory.volume) (f := fun t ↦ (1 - t) ^ m * h (x₀ + t * (x - x₀)))) zero_le_one
  have hle : ∫ t in (0 : ℝ)..1, ‖(1 - t) ^ m * h (x₀ + t * (x - x₀))‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ m * M := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_wInt hx₀ (by fun_prop) hh hx).norm
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m * M).intervalIntegrable 0 1)
      fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
    exact mul_le_mul_of_nonneg_left (hM _ (mem_Ioo_convex_comb hx₀ hx ht))
      (pow_nonneg (sub_nonneg.mpr ht.2) _)
  rw [intervalIntegral.integral_mul_const, one_sub_pow_integral] at hle
  calc |wInt x₀ m h x| = ‖wInt x₀ m h x‖ := (Real.norm_eq_abs _).symm
    _ ≤ M / ((m : ℝ) + 1) := by
        dsimp [wInt]; exact (hb.trans hle).trans_eq (by ring)

private lemma abs_wIntDeriv_le {a b x₀ M : ℝ} {m : ℕ} {h' : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hh' : ContinuousOn h' (Set.Ioo a b))
    (hM : ∀ z ∈ Set.Ioo a b, |h' z| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    |wIntDeriv x₀ m h' x| ≤ M / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  have hb := (intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1)
    (μ := MeasureTheory.volume) (f := fun t ↦ (1 - t) ^ m * t * h' (x₀ + t * (x - x₀)))) zero_le_one
  have hle : ∫ t in (0 : ℝ)..1, ‖(1 - t) ^ m * t * h' (x₀ + t * (x - x₀))‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ m * t * M := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_wInt hx₀ (by fun_prop) hh' hx).norm
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m * t * M).intervalIntegrable 0 1)
      fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) ht.1)]
    exact mul_le_mul_of_nonneg_left (hM _ (mem_Ioo_convex_comb hx₀ hx ht))
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) ht.1)
  rw [intervalIntegral.integral_mul_const, one_sub_pow_mul_integral] at hle
  calc |wIntDeriv x₀ m h' x| = ‖wIntDeriv x₀ m h' x‖ := (Real.norm_eq_abs _).symm
    _ ≤ M / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
        dsimp [wIntDeriv]; exact (hb.trans hle).trans_eq (by ring)

private lemma wInt_lo {a b x₀ lam : ℝ} {m : ℕ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hh : ContinuousOn h (Set.Ioo a b))
    (hlo : ∀ z ∈ Set.Ioo a b, lam ≤ h z) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    lam / ((m : ℝ) + 1) ≤ wInt x₀ m h x := by
  have hle := intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m * lam).intervalIntegrable 0 1)
    (intervalIntegrable_wInt hx₀ (by fun_prop) hh hx) fun t ht ↦
      mul_le_mul_of_nonneg_left (hlo _ (mem_Ioo_convex_comb hx₀ hx ht))
        (pow_nonneg (sub_nonneg.mpr ht.2) _)
  rw [intervalIntegral.integral_mul_const, one_sub_pow_integral] at hle
  change lam / ((m : ℝ) + 1) ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ m * h (x₀ + t * (x - x₀))
  linarith [show 1 / ((m : ℝ) + 1) * lam = lam / ((m : ℝ) + 1) by ring]

private lemma wInt_zero_step {a b x₀ : ℝ} {h h' : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hh_deriv : ∀ z ∈ Set.Ioo a b, HasDerivAt h (h' z) z)
    (hh' : ContinuousOn h' (Set.Ioo a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    h x - h x₀ = (x - x₀) * wInt x₀ 0 h' x := by
  have hint : IntervalIntegrable (fun t ↦ (x - x₀) * h' (x₀ + t * (x - x₀)))
      MeasureTheory.volume 0 1 := by
    simpa only [one_mul] using
      (intervalIntegrable_wInt hx₀ (continuousOn_const (c := (1 : ℝ))) hh' hx).const_mul (x - x₀)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t ↦ h (x₀ + t * (x - x₀))) (fun t ht ↦ by
      have hz := mem_Ioo_convex_comb hx₀ hx (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
      have harg : HasDerivAt (fun s : ℝ ↦ x₀ + s * (x - x₀)) (x - x₀) t := by
        simpa using (((hasDerivAt_id t).mul_const (x - x₀)).const_add x₀)
      exact ((hh_deriv _ hz).comp t harg).congr_deriv (by ring)) hint
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hftc
  rw [← hftc]; dsimp [wInt]; simp only [pow_zero, one_mul]
  exact intervalIntegral.integral_const_mul (x - x₀) fun t ↦ h' (x₀ + t * (x - x₀))

private lemma wInt_ibp {a b x₀ : ℝ} {m : ℕ} {h h' : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hh : ContinuousOn h (Set.Ioo a b))
    (hh_deriv : ∀ z ∈ Set.Ioo a b, HasDerivAt h (h' z) z)
    (hh' : ContinuousOn h' (Set.Ioo a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    wInt x₀ m h x =
      h x₀ / ((m : ℝ) + 1) + ((x - x₀) / ((m : ℝ) + 1)) * wInt x₀ (m + 1) h' x := by
  have hi1 := intervalIntegrable_wInt hx₀ (by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ m) _)
    hh hx
  have hi2 := (intervalIntegrable_wInt hx₀
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (m + 1)) _) hh' hx).const_mul
      ((x - x₀) / ((m : ℝ) + 1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t ↦ -(1 - t) ^ (m + 1) / ((m : ℝ) + 1) * h (x₀ + t * (x - x₀)))
    (f' := fun t ↦ (1 - t) ^ m * h (x₀ + t * (x - x₀)) -
      ((x - x₀) / ((m : ℝ) + 1)) * ((1 - t) ^ (m + 1) * h' (x₀ + t * (x - x₀))))
    (fun t ht ↦ by
      have hz := mem_Ioo_convex_comb hx₀ hx (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
      have h1 : HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ (m + 1) / ((m : ℝ) + 1)) ((1 - t) ^ m) t := by
        have h0 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        refine (((h0.pow (m + 1)).neg).div_const ((m : ℝ) + 1)).congr_deriv ?_
        push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
      have harg : HasDerivAt (fun s : ℝ ↦ x₀ + s * (x - x₀)) (x - x₀) t := by
        simpa using (((hasDerivAt_id t).mul_const (x - x₀)).const_add x₀)
      exact (h1.mul ((hh_deriv _ hz).comp t harg)).congr_deriv
        (by dsimp only [Function.comp_def]; ring)) (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  simp only [sub_self, zero_pow (Nat.succ_ne_zero m), neg_zero, zero_div, zero_mul, sub_zero,
    one_pow, zero_sub, add_zero] at hftc
  dsimp [wInt]
  linarith [hftc, show -(-1 / ((m : ℝ) + 1) * h x₀) = h x₀ / ((m : ℝ) + 1) by ring]

private lemma hasDerivAt_wInt {a b x₀ M : ℝ} {m : ℕ} {h h' : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hh : ContinuousOn h (Set.Ioo a b))
    (hh_deriv : ∀ z ∈ Set.Ioo a b, HasDerivAt h (h' z) z)
    (hh'_cont : ContinuousOn h' (Set.Ioo a b))
    (hM : ∀ z ∈ Set.Ioo a b, |h' z| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (wInt x₀ m h) (wIntDeriv x₀ m h' x) x := by
  have hs : Set.Ioo a b ∈ nhds x := isOpen_Ioo.mem_nhds hx
  have hw1 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ m) (Set.Icc (0 : ℝ) 1) := by fun_prop
  have hw2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ m * t) (Set.Icc (0 : ℝ) 1) := by fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun x t ↦
      (1 - t) ^ m * t * h' (x₀ + t * (x - x₀))) hs
    (by filter_upwards [hs] with y hy
        rw [Set.uIoc_of_le zero_le_one]
        exact (intervalIntegrable_wInt hx₀ hw1 hh hy).1.aestronglyMeasurable)
    (intervalIntegrable_wInt hx₀ hw1 hh hx)
    (by rw [Set.uIoc_of_le zero_le_one]
        exact (intervalIntegrable_wInt hx₀ hw2 hh'_cont hx).1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht y hy ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_cc := Set.Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht_cc.2) _), abs_of_nonneg ht_cc.1]
      calc (1 - t) ^ m * t * |h' (x₀ + t * (y - x₀))|
          ≤ (1 - t) ^ m * 1 * M := mul_le_mul (mul_le_mul_of_nonneg_left ht_cc.2
            (pow_nonneg (sub_nonneg.mpr ht_cc.2) _)) (hM _ (mem_Ioo_convex_comb hx₀ hy ht_cc))
            (abs_nonneg _) (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht_cc.2) _) zero_le_one)
        _ = (1 - t) ^ m * M := by ring)
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m * M).intervalIntegrable 0 1)
    (Filter.Eventually.of_forall fun t ht y hy ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hz := mem_Ioo_convex_comb hx₀ hy (Set.Ioc_subset_Icc_self ht)
      have harg : HasDerivAt (fun u : ℝ ↦ x₀ + t * (u - x₀)) t y := by
        simpa using (((hasDerivAt_id y).sub_const x₀).const_mul t).const_add x₀
      exact (((hh_deriv _ hz).comp y harg).const_mul ((1 - t) ^ m)).congr_deriv (by ring))).2

private lemma continuousOn_wIntDeriv {a b x₀ M : ℝ} {m : ℕ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hh : ContinuousOn h (Set.Ioo a b))
    (hM : ∀ z ∈ Set.Ioo a b, |h z| ≤ M) :
    ContinuousOn (wIntDeriv x₀ m h) (Set.Ioo a b) := fun x hx ↦ by
  refine ContinuousAt.continuousWithinAt ?_
  have hs : Set.Ioo a b ∈ nhds x := isOpen_Ioo.mem_nhds hx
  have hw2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ m * t) (Set.Icc (0 : ℝ) 1) := by fun_prop
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun t ↦ (1 - t) ^ m * t * M) ?_ ?_
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m * t * M).intervalIntegrable 0 1) ?_
  · filter_upwards [hs] with y hy
    rw [Set.uIoc_of_le zero_le_one]
    exact (intervalIntegrable_wInt hx₀ hw2 hh hy).1.aestronglyMeasurable
  · filter_upwards [hs] with y hy
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_cc := Set.Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht_cc.2) _) ht_cc.1)]
    exact mul_le_mul_of_nonneg_left (hM _ (mem_Ioo_convex_comb hx₀ hy ht_cc))
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht_cc.2) _) ht_cc.1)
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hz := mem_Ioo_convex_comb hx₀ hx (Set.Ioc_subset_Icc_self ht)
    have harg : ContinuousAt (fun y : ℝ ↦ x₀ + t * (y - x₀)) x :=
      continuousAt_const.add (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
    exact tendsto_const_nhds.mul ((hh.continuousAt (isOpen_Ioo.mem_nhds hz)).tendsto.comp harg)

private lemma stdExp_one_eighth_eq :
    stdExp (1 / 8 : ℝ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * ((1 / 8 : ℝ) : ℂ)) =
    ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

private lemma stationaryPhase_pos_Icc
    {a b x₀ lam M₃ M₄ a' b' : ℝ} {f f' f'' f''' f'''' : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (ha' : a < a') (ha'x : a' < x₀) (hxb' : x₀ < b') (hb' : b' < b)
    (hlam : 0 < lam) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f' (f'' x) x)
    (hf''_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f'' (f''' x) x)
    (hf'''_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f''' (f'''' x) x)
    (hf''''_cont : ContinuousOn f'''' (Set.Ioo a b)) (hcrit : f' x₀ = 0)
    (hbd2 : ∀ x ∈ Set.Ioo a b, lam ≤ f'' x)
    (hbd3 : ∀ x ∈ Set.Ioo a b, |f''' x| ≤ M₃) (hbd4 : ∀ x ∈ Set.Ioo a b, |f'''' x| ≤ M₄) :
    ‖(∫ x in a'..b', stdExp (f x)) - stdExp (f x₀ + 1 / 8) / (Real.sqrt (f'' x₀) : ℂ)‖ ≤
      min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (x₀ - a'))) +
        min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (b' - x₀))) +
        M₃ / lam ^ 2 + (b' - a') * (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3) := by
  have hab' : a' ≤ b' := (ha'x.trans hxb').le
  have hsub : Set.Icc a' b' ⊆ Set.Ioo a b := fun x hx ↦ ⟨ha'.trans_le hx.1, hx.2.trans_lt hb'⟩
  have hsub_u : Set.uIcc a' b' ⊆ Set.Ioo a b := by rw [Set.uIcc_of_le hab']; exact hsub
  have hf_cont : ContinuousOn f (Set.Ioo a b) := fun x hx ↦
    (hf_deriv x hx).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn f' (Set.Ioo a b) := fun x hx ↦
    (hf'_deriv x hx).continuousAt.continuousWithinAt
  have hf''_cont : ContinuousOn f'' (Set.Ioo a b) := fun x hx ↦
    (hf''_deriv x hx).continuousAt.continuousWithinAt
  have hf'''_cont : ContinuousOn f''' (Set.Ioo a b) := fun x hx ↦
    (hf'''_deriv x hx).continuousAt.continuousWithinAt
  set μ : ℝ := f'' x₀
  have hμ_ge : lam ≤ μ := hbd2 x₀ hx₀
  have hμ_pos : 0 < μ := hlam.trans_le hμ_ge
  let A : ℝ → ℝ := wInt x₀ 1 f''
  let D : ℝ → ℝ := wInt x₀ 0 f''
  let B : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * wInt x₀ 2 f''' x
  let C₁ : ℝ → ℝ := wInt x₀ 1 f'''
  let A' : ℝ → ℝ := wIntDeriv x₀ 1 f'''
  let D' : ℝ → ℝ := wIntDeriv x₀ 0 f'''
  let B' : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * wIntDeriv x₀ 2 f'''' x
  let C₁' : ℝ → ℝ := wIntDeriv x₀ 1 f''''
  have hA_d : ∀ x ∈ Set.Ioo a b, HasDerivAt A (A' x) x := fun x hx ↦
    hasDerivAt_wInt hx₀ hf''_cont hf''_deriv hf'''_cont hbd3 hx
  have hD_d : ∀ x ∈ Set.Ioo a b, HasDerivAt D (D' x) x := fun x hx ↦
    hasDerivAt_wInt hx₀ hf''_cont hf''_deriv hf'''_cont hbd3 hx
  have hB_d : ∀ x ∈ Set.Ioo a b, HasDerivAt B (B' x) x := fun x hx ↦
    (hasDerivAt_wInt hx₀ hf'''_cont hf'''_deriv hf''''_cont hbd4 hx).const_mul (1 / 2)
  have hC₁_d : ∀ x ∈ Set.Ioo a b, HasDerivAt C₁ (C₁' x) x := fun x hx ↦
    hasDerivAt_wInt hx₀ hf'''_cont hf'''_deriv hf''''_cont hbd4 hx
  have hA'_cont : ContinuousOn A' (Set.Ioo a b) := continuousOn_wIntDeriv hx₀ hf'''_cont hbd3
  have hD'_cont : ContinuousOn D' (Set.Ioo a b) := continuousOn_wIntDeriv hx₀ hf'''_cont hbd3
  have hB'_cont : ContinuousOn B' (Set.Ioo a b) :=
    continuousOn_const.mul (continuousOn_wIntDeriv hx₀ hf''''_cont hbd4)
  have hC₁'_cont : ContinuousOn C₁' (Set.Ioo a b) := continuousOn_wIntDeriv hx₀ hf''''_cont hbd4
  have hA_cont : ContinuousOn A (Set.Ioo a b) := fun x hx ↦
    (hA_d x hx).continuousAt.continuousWithinAt
  have hD_cont : ContinuousOn D (Set.Ioo a b) := fun x hx ↦
    (hD_d x hx).continuousAt.continuousWithinAt
  have hB_cont : ContinuousOn B (Set.Ioo a b) := fun x hx ↦
    (hB_d x hx).continuousAt.continuousWithinAt
  have hC₁_cont : ContinuousOn C₁ (Set.Ioo a b) := fun x hx ↦
    (hC₁_d x hx).continuousAt.continuousWithinAt
  have hAD_rel : ∀ {x : ℝ}, x ∈ Set.Ioo a b →
      f x - f x₀ = (x - x₀) ^ 2 * A x ∧ f' x = (x - x₀) * D x ∧
        A x = μ / 2 + (x - x₀) * B x ∧ D x = μ + (x - x₀) * C₁ x := fun {x} hx ↦ by
    have h1 := wInt_zero_step hx₀ hf_deriv hf'_cont hx
    have h1' := wInt_ibp (m := 0) hx₀ hf'_cont hf'_deriv hf''_cont hx
    have h2 := wInt_zero_step hx₀ hf'_deriv hf''_cont hx
    have h3 := wInt_ibp (m := 1) hx₀ hf''_cont hf''_deriv hf'''_cont hx
    have h4 := wInt_ibp (m := 0) hx₀ hf''_cont hf''_deriv hf'''_cont hx
    rw [hcrit] at h1' h2
    norm_num at h1' h3 h4
    exact ⟨by rw [h1, h1']; ring, by linarith,
      by dsimp [A, B]; linarith, by dsimp [D, C₁]; linarith⟩
  have h2AD : ∀ x ∈ Set.Ioo a b, 2 * A x + (x - x₀) * A' x = D x := fun x hx ↦ by
    have hd_sub : HasDerivAt (fun y : ℝ ↦ (y - x₀) ^ 2) (2 * (x - x₀)) x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).fun_pow 2
    have hlhs := hd_sub.fun_mul (hA_d x hx)
    have hrhs := (hf_deriv x hx).sub_const (f x₀)
    have heq : (fun y : ℝ ↦ (y - x₀) ^ 2 * A y) =ᶠ[nhds x] fun y : ℝ ↦ f y - f x₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds hx, fun y hy ↦ ((hAD_rel hy).1).symm⟩
    have hcongr := hlhs.unique (hrhs.congr_of_eventuallyEq heq)
    rcases eq_or_ne x₀ x with rfl | hne
    · have hA0 : A x₀ = μ / 2 := by simpa [B, μ] using (hAD_rel hx₀).2.2.1
      have hD0 : D x₀ = μ := by simpa [C₁, μ] using (hAD_rel hx₀).2.2.2
      rw [hA0, hD0]; ring
    · rw [(hAD_rel hx).2.1] at hcongr
      exact mul_left_cancel₀ (sub_ne_zero.mpr hne.symm) (by linear_combination hcongr)
  have hAD_lo : ∀ x ∈ Set.Ioo a b, lam / 2 ≤ A x ∧ lam ≤ D x := fun x hx ↦ by
    have h1 := wInt_lo (m := 1) hx₀ hf''_cont hbd2 hx
    have h0 := wInt_lo (m := 0) hx₀ hf''_cont hbd2 hx
    norm_num at h1 h0; exact ⟨h1, h0⟩
  let s : ℝ → ℝ := fun x ↦ Real.sqrt (2 * A x / μ)
  have hs_sq : ∀ x ∈ Set.Ioo a b, s x ^ 2 = 2 * A x / μ := fun x hx ↦
    Real.sq_sqrt (div_nonneg (by linarith [(hAD_lo x hx).1]) hμ_pos.le)
  have hs_lo : ∀ x ∈ Set.Ioo a b, lam ≤ μ * s x := fun x hx ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hs_sq x hx]; field_simp [hμ_pos.ne']; nlinarith [(hAD_lo x hx).1]
  have hs_pos : ∀ x ∈ Set.Ioo a b, 0 < s x := fun x hx ↦
    Real.sqrt_pos.mpr (div_pos (by linarith [(hAD_lo x hx).1]) hμ_pos)
  let s' : ℝ → ℝ := fun x ↦ A' x / (μ * s x)
  have hs_d : ∀ x ∈ Set.Ioo a b, HasDerivAt s (s' x) x := fun x hx ↦ by
    have hpos_arg : 2 * A x / μ ≠ 0 := (div_pos (by linarith [(hAD_lo x hx).1]) hμ_pos).ne'
    refine ((((hA_d x hx).const_mul 2).div_const μ).sqrt hpos_arg).congr_deriv ?_
    dsimp [s, s']; field_simp [hμ_pos.ne', (hs_pos x hx).ne']
  have hs_cont : ContinuousOn s (Set.Ioo a b) := fun x hx ↦
    (hs_d x hx).continuousAt.continuousWithinAt
  have hs'_cont : ContinuousOn s' (Set.Ioo a b) :=
    hA'_cont.div (continuousOn_const.mul hs_cont) fun x hx ↦
      mul_ne_zero hμ_pos.ne' (hs_pos x hx).ne'
  let u : ℝ → ℝ := fun x ↦ (x - x₀) * s x
  let u' : ℝ → ℝ := fun x ↦ D x / (μ * s x)
  have hu_d : ∀ x ∈ Set.Ioo a b, HasDerivAt u (u' x) x := fun x hx ↦ by
    refine (((hasDerivAt_id x).sub_const x₀).mul (hs_d x hx)).congr_deriv ?_
    have hsq : μ * s x * s x = 2 * A x := by
      rw [mul_assoc, ← sq, hs_sq x hx]; field_simp [hμ_pos.ne']
    dsimp [u', s']; field_simp [hμ_pos.ne', (hs_pos x hx).ne']
    linear_combination hsq + h2AD x hx
  have hu'_cont : ContinuousOn u' (Set.Ioo a b) :=
    hD_cont.div (continuousOn_const.mul hs_cont) fun x hx ↦
      mul_ne_zero hμ_pos.ne' (hs_pos x hx).ne'
  have hmain_int : ∫ x in a'..b', (u' x : ℂ) * stdExp (f x) =
      stdExp (f x₀ + 1 / 8) / (Real.sqrt μ : ℂ) -
        (stdExp (f x₀) / (Real.sqrt (Real.pi * μ) : ℂ)) *
          (((Real.fresnelCosTail (Real.sqrt (Real.pi * μ) * (-u a')) : ℂ) +
              Complex.I * Real.fresnelSinTail (Real.sqrt (Real.pi * μ) * (-u a'))) +
            ((Real.fresnelCosTail (Real.sqrt (Real.pi * μ) * u b') : ℂ) +
              Complex.I * Real.fresnelSinTail (Real.sqrt (Real.pi * μ) * u b'))) := by
    have hrewrite : ∫ x in a'..b', (u' x : ℂ) * stdExp (f x) =
        stdExp (f x₀) * ∫ x in a'..b', u' x • stdExp ((μ / 2) * u x ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hfx0 : f x = f x₀ + (μ / 2) * u x ^ 2 := by
        have h2 : (μ / 2) * u x ^ 2 = (x - x₀) ^ 2 * A x := by
          dsimp [u]; rw [mul_pow, hs_sq x (hsub_u hx)]; field_simp [hμ_pos.ne']
        linarith [(hAD_rel (hsub_u hx)).1]
      rw [hfx0, stdExp_add, Complex.real_smul]; ring
    have hcov : ∫ x in a'..b', u' x • stdExp ((μ / 2) * u x ^ 2) =
        ∫ y in u a'..u b', stdExp ((μ / 2) * y ^ 2) :=
      intervalIntegral.integral_deriv_smul_comp (g := fun y : ℝ ↦ stdExp ((μ / 2) * y ^ 2))
        (fun x hx ↦ hu_d x (hsub_u hx)) (hu'_cont.mono hsub_u)
        (continuous_stdExp.comp (by fun_prop))
    set c : ℝ := Real.sqrt (Real.pi * μ)
    have hc_pos : 0 < c := by positivity
    have hscale : ∫ y in u a'..u b', stdExp ((μ / 2) * y ^ 2) =
        (c : ℂ)⁻¹ * ∫ z in (c * u a')..(c * u b'), Complex.exp (Complex.I * (z : ℂ) ^ 2) := by
      have hcongr : ∫ y in u a'..u b', stdExp ((μ / 2) * y ^ 2) =
          ∫ y in u a'..u b', Complex.exp (Complex.I * ((c * y : ℝ) : ℂ) ^ 2) :=
        intervalIntegral.integral_congr fun y _ ↦ by
          rw [stdExp_def]; congr 1
          have hc2 : c ^ 2 = Real.pi * μ := Real.sq_sqrt (by positivity)
          push_cast
          calc 2 * (Real.pi : ℂ) * Complex.I * ((μ : ℂ) / 2 * (y : ℂ) ^ 2)
              = Complex.I * ((Real.pi * μ : ℝ) : ℂ) * (y : ℂ) ^ 2 := by push_cast; ring
            _ = Complex.I * (((c : ℂ) * (y : ℂ)) ^ 2) := by
                rw [mul_pow, ← Complex.ofReal_pow c 2, ← Complex.ofReal_pow y 2, hc2]
                push_cast; ring
      rw [hcongr, intervalIntegral.integral_comp_mul_left
        (fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) ^ 2)) hc_pos.ne', Complex.real_smul,
        Complex.ofReal_inv]
    have hint_c : Continuous fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) ^ 2) := by fun_prop
    have hsplit : ∫ z in (c * u a')..(c * u b'), Complex.exp (Complex.I * (z : ℂ) ^ 2) =
        (∫ z in (0 : ℝ)..(-c * u a'), Complex.exp (Complex.I * (z : ℂ) ^ 2)) +
          ∫ z in (0 : ℝ)..(c * u b'), Complex.exp (Complex.I * (z : ℂ) ^ 2) := by
      have hadd := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hint_c.intervalIntegrable (c * u a') 0) (hint_c.intervalIntegrable 0 (c * u b'))).symm
      rw [hadd]; congr 1
      have hneg := intervalIntegral.integral_comp_neg
        (fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) ^ 2)) (a := 0) (b := -c * u a')
      simp only [Complex.ofReal_neg, neg_sq, neg_zero, neg_mul, neg_neg] at hneg
      rw [show -(c * u a') = -c * u a' by ring] at hneg; exact hneg.symm
    have h0_eq : ((Real.fresnelCosTail 0 : ℂ) + Complex.I * Real.fresnelSinTail 0) * 2 / (c : ℂ) =
        stdExp (1 / 8 : ℝ) / (Real.sqrt μ : ℂ) := by
      rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero, stdExp_one_eighth_eq]
      have hsq2 : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi * (Real.sqrt 2 / 2) := by
        rw [show Real.pi / 2 = Real.pi * (1 / 2) by ring, Real.sqrt_mul Real.pi_pos.le,
          show (1 / 2 : ℝ) = (1 / 2) ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]; ring
      rw [hsq2, show c = Real.sqrt Real.pi * Real.sqrt μ from Real.sqrt_mul Real.pi_pos.le μ]
      push_cast
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hμ_pos).ne']
    set T0 : ℂ := (Real.fresnelCosTail 0 : ℂ) + Complex.I * Real.fresnelSinTail 0
    set T1 : ℂ := (Real.fresnelCosTail (c * (-u a')) : ℂ) +
      Complex.I * Real.fresnelSinTail (c * (-u a'))
    set T2 : ℂ := (Real.fresnelCosTail (c * u b') : ℂ) + Complex.I * Real.fresnelSinTail (c * u b')
    rw [hrewrite, hcov, hscale, hsplit, intervalIntegral_exp_I_sq_zero_eq (r := -c * u a'),
      intervalIntegral_exp_I_sq_zero_eq (r := c * u b'), show -c * u a' = c * (-u a') by ring]
    change stdExp (f x₀) * ((c : ℂ)⁻¹ * ((T0 - T1) + (T0 - T2))) = _
    rw [show stdExp (f x₀) * ((c : ℂ)⁻¹ * ((T0 - T1) + (T0 - T2))) =
        stdExp (f x₀) * (T0 * 2 / (c : ℂ)) - (stdExp (f x₀) / (c : ℂ)) * (T1 + T2) by ring,
      show T0 * 2 / (c : ℂ) = stdExp (1 / 8 : ℝ) / (Real.sqrt μ : ℂ) from h0_eq,
      ← mul_div_assoc, ← stdExp_add]
  have hfres_bd :
      ‖(stdExp (f x₀) / (Real.sqrt (Real.pi * μ) : ℂ)) *
          (((Real.fresnelCosTail (Real.sqrt (Real.pi * μ) * (-u a')) : ℂ) +
              Complex.I * Real.fresnelSinTail (Real.sqrt (Real.pi * μ) * (-u a'))) +
            ((Real.fresnelCosTail (Real.sqrt (Real.pi * μ) * u b') : ℂ) +
              Complex.I * Real.fresnelSinTail (Real.sqrt (Real.pi * μ) * u b')))‖ ≤
        min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (x₀ - a'))) +
          min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (b' - x₀))) := by
    have ha'_oo : a' ∈ Set.Ioo a b := ⟨ha', ha'x.trans hx₀.2⟩
    have hb'_oo : b' ∈ Set.Ioo a b := ⟨hx₀.1.trans hxb', hb'⟩
    have hden_pos : 0 < Real.sqrt (Real.pi * μ) := by positivity
    rw [norm_mul, norm_div, norm_stdExp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hden_pos, one_div, mul_comm (Real.sqrt (Real.pi * μ))⁻¹, ← div_eq_mul_inv]
    refine ((div_le_div_of_nonneg_right (norm_add_le _ _) hden_pos.le).trans_eq
      (add_div _ _ _)).trans (add_le_add ?_ ?_)
    · rw [show -u a' = (x₀ - a') * s a' by dsimp [u]; ring, ← mul_assoc]
      exact fresnelTail_div_sqrt_pi_mu_le hlam hμ_ge (sub_pos.mpr ha'x) (hs_pos a' ha'_oo)
        (by rw [hs_sq a' ha'_oo]; field_simp [hμ_pos.ne']; linarith [(hAD_lo a' ha'_oo).1])
    · rw [show u b' = (b' - x₀) * s b' by dsimp [u], ← mul_assoc]
      exact fresnelTail_div_sqrt_pi_mu_le hlam hμ_ge (sub_pos.mpr hxb') (hs_pos b' hb'_oo)
        (by rw [hs_sq b' hb'_oo]; field_simp [hμ_pos.ne']; linarith [(hAD_lo b' hb'_oo).1])
  let N : ℝ → ℝ := fun x ↦ 2 * B x / (s x + 1) - C₁ x
  let N' : ℝ → ℝ := fun x ↦ 2 * B' x / (s x + 1) - 2 * B x * s' x / (s x + 1) ^ 2 - C₁' x
  let G : ℝ → ℝ := fun x ↦ μ * s x * D x
  let G' : ℝ → ℝ := fun x ↦ μ * s' x * D x + μ * s x * D' x
  let Φ : ℝ → ℝ := fun x ↦ N x / G x
  let Φ' : ℝ → ℝ := fun x ↦ (N' x * G x - N x * G' x) / G x ^ 2
  have hs1_ne : ∀ x ∈ Set.Ioo a b, s x + 1 ≠ 0 := fun x hx ↦ (by linarith [hs_pos x hx])
  have hG_lo : ∀ x ∈ Set.Ioo a b, lam ^ 2 ≤ G x := fun x hx ↦ by
    dsimp [G]; nlinarith [hs_lo x hx, (hAD_lo x hx).2]
  have hG_pos : ∀ x ∈ Set.Ioo a b, 0 < G x := fun x hx ↦
    lt_of_lt_of_le (pow_pos hlam 2) (hG_lo x hx)
  have hG_ne : ∀ x ∈ Set.Ioo a b, G x ≠ 0 := fun x hx ↦ (hG_pos x hx).ne'
  have hΦ_d : ∀ x ∈ Set.Ioo a b, HasDerivAt Φ (Φ' x) x := fun x hx ↦ by
    have hN : HasDerivAt N (N' x) x := by
      have h1 := ((hB_d x hx).const_mul 2).div ((hs_d x hx).add_const 1) (hs1_ne x hx)
      exact (h1.sub (hC₁_d x hx)).congr_deriv (by dsimp [N']; field_simp [hs1_ne x hx])
    have hG : HasDerivAt G (G' x) x := ((hs_d x hx).const_mul μ).mul (hD_d x hx)
    exact hN.div hG (hG_ne x hx)
  have hΦ'_cont : ContinuousOn Φ' (Set.Ioo a b) := by
    have hN'_c : ContinuousOn N' (Set.Ioo a b) :=
      (((continuousOn_const.mul hB'_cont).div (hs_cont.add continuousOn_const) hs1_ne).sub
        (((continuousOn_const.mul hB_cont).mul hs'_cont).div
          ((hs_cont.add continuousOn_const).pow 2)
          fun x hx ↦ pow_ne_zero 2 (hs1_ne x hx))).sub hC₁'_cont
    have hN_c : ContinuousOn N (Set.Ioo a b) :=
      ((continuousOn_const.mul hB_cont).div (hs_cont.add continuousOn_const) hs1_ne).sub hC₁_cont
    have hG_c : ContinuousOn G (Set.Ioo a b) := (continuousOn_const.mul hs_cont).mul hD_cont
    have hG'_c : ContinuousOn G' (Set.Ioo a b) :=
      ((continuousOn_const.mul hs'_cont).mul hD_cont).add
        ((continuousOn_const.mul hs_cont).mul hD'_cont)
    exact ((hN'_c.mul hG_c).sub (hN_c.mul hG'_c)).div (hG_c.pow 2)
      fun x hx ↦ pow_ne_zero 2 (hG_ne x hx)
  have hΦ_fac : ∀ x ∈ Set.Ioo a b, Φ x * f' x = 1 - u' x := fun x hx ↦ by
    have hs_mul : (s x - 1) * (s x + 1) = 2 * (x - x₀) * B x / μ := by
      have h1 : s x ^ 2 = 1 + 2 * (x - x₀) * B x / μ := by
        rw [hs_sq x hx, (hAD_rel hx).2.2.1]; field_simp [hμ_pos.ne']
      linarith [show (s x - 1) * (s x + 1) = s x ^ 2 - 1 by ring]
    have hμs1 : μ * (s x - 1) = (x - x₀) * (2 * B x / (s x + 1)) := by
      have h1 : (μ * (s x - 1)) * (s x + 1) =
          ((x - x₀) * (2 * B x / (s x + 1))) * (s x + 1) := by
        calc μ * (s x - 1) * (s x + 1) = μ * ((s x - 1) * (s x + 1)) := by ring
          _ = μ * (2 * (x - x₀) * B x / μ) := by rw [hs_mul]
          _ = (x - x₀) * (2 * B x) := by field_simp [hμ_pos.ne']
          _ = (x - x₀) * (2 * B x / (s x + 1)) * (s x + 1) := by field_simp [hs1_ne x hx]
      exact mul_right_cancel₀ (hs1_ne x hx) h1
    have hDx_ne : D x ≠ 0 := by linarith [(hAD_lo x hx).2]
    rw [(hAD_rel hx).2.1]
    calc Φ x * ((x - x₀) * D x)
        = (x - x₀) * N x / (μ * s x) := by
          dsimp [Φ, G]; field_simp [hμ_pos.ne', (hs_pos x hx).ne', hDx_ne]
      _ = (μ * (s x - 1) - (x - x₀) * C₁ x) / (μ * s x) := by dsimp [N]; rw [hμs1]; ring
      _ = (μ * s x - D x) / (μ * s x) := by rw [(hAD_rel hx).2.2.2]; ring
      _ = 1 - u' x := by dsimp [u']; field_simp [hμ_pos.ne', (hs_pos x hx).ne']
  have hB_bd : ∀ x ∈ Set.Ioo a b, |B x| ≤ M₃ / 6 := fun x hx ↦ by
    have h := abs_wInt_le (m := 2) hx₀ hf'''_cont hbd3 hx
    dsimp [B]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]; norm_num at h; linarith
  have hC₁_bd : ∀ x ∈ Set.Ioo a b, |C₁ x| ≤ M₃ / 2 := fun x hx ↦ by
    have h := abs_wInt_le (m := 1) hx₀ hf'''_cont hbd3 hx; dsimp [C₁]; norm_num at h; exact h
  have hB'_bd : ∀ x ∈ Set.Ioo a b, |B' x| ≤ M₄ / 24 := fun x hx ↦ by
    have h := abs_wIntDeriv_le (m := 2) hx₀ hf''''_cont hbd4 hx
    dsimp [B']; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]; norm_num at h; linarith
  have hC₁'_bd : ∀ x ∈ Set.Ioo a b, |C₁' x| ≤ M₄ / 6 := fun x hx ↦ by
    have h := abs_wIntDeriv_le (m := 1) hx₀ hf''''_cont hbd4 hx; dsimp [C₁']; norm_num at h; exact h
  have hA'_bd : ∀ x ∈ Set.Ioo a b, |A' x| ≤ M₃ / 6 := fun x hx ↦ by
    have h := abs_wIntDeriv_le (m := 1) hx₀ hf'''_cont hbd3 hx; dsimp [A']; norm_num at h; exact h
  have hD'_bd : ∀ x ∈ Set.Ioo a b, |D' x| ≤ M₃ / 2 := fun x hx ↦ by
    have h := abs_wIntDeriv_le (m := 0) hx₀ hf'''_cont hbd3 hx; dsimp [D']; norm_num at h; exact h
  have hN_bd : ∀ x ∈ Set.Ioo a b, |N x| ≤ 5 / 6 * M₃ := fun x hx ↦ by
    have hs1 : 1 ≤ |s x + 1| := by
      rw [abs_of_pos (by linarith [hs_pos x hx])]; linarith [hs_pos x hx]
    have hdiv : |2 * B x / (s x + 1)| ≤ 2 * (M₃ / 6) := by
      rw [abs_div, abs_mul, abs_of_pos two_pos]
      exact div_le_of_le_mul₀ (by positivity) (by positivity)
        ((mul_le_mul_of_nonneg_left (hB_bd x hx) zero_le_two).trans
          (le_mul_of_one_le_right (by positivity) hs1))
    calc |N x| ≤ |2 * B x / (s x + 1)| + |C₁ x| := abs_sub _ _
      _ ≤ 2 * (M₃ / 6) + M₃ / 2 := add_le_add hdiv (hC₁_bd x hx)
      _ = 5 / 6 * M₃ := by ring
  have hΦ_bd : ∀ x ∈ Set.Ioo a b, |Φ x| ≤ 5 / 6 * M₃ / lam ^ 2 := fun x hx ↦ by
    dsimp [Φ]; rw [abs_div, abs_of_pos (hG_pos x hx)]
    exact div_le_div₀ (by positivity) (hN_bd x hx) (by positivity) (hG_lo x hx)
  have hΦ'_bd : ∀ x ∈ Set.Ioo a b, |Φ' x| ≤ M₄ / (4 * lam ^ 2) + 11 / 18 * M₃ ^ 2 / lam ^ 3 :=
    fun x hx ↦ by
      have hs'_bd : |s' x| ≤ M₃ / (6 * lam) := by
        dsimp [s']; rw [abs_div, abs_of_pos (mul_pos hμ_pos (hs_pos x hx))]
        exact (div_le_div₀ (by positivity) (hA'_bd x hx) hlam (hs_lo x hx)).trans_eq (by ring)
      have hss_bd : |s' x / s x| ≤ M₃ / (6 * lam) := by
        have h1 : s' x / s x = A' x / (2 * A x) := by
          have hsq : μ * s x * s x = 2 * A x := by
            rw [mul_assoc, ← sq, hs_sq x hx]; field_simp [hμ_pos.ne']
          dsimp [s']; rw [div_div, hsq]
        rw [h1, abs_div, (abs_of_pos (by linarith [(hAD_lo x hx).1] : 0 < 2 * A x))]
        calc |A' x| / (2 * A x) ≤ (M₃ / 6) / lam :=
              div_le_div₀ (by positivity) (hA'_bd x hx) hlam (by linarith [(hAD_lo x hx).1])
          _ = M₃ / (6 * lam) := by ring
      have hDD_bd : |D' x / D x| ≤ M₃ / (2 * lam) := by
        rw [abs_div, (abs_of_pos (by linarith [(hAD_lo x hx).2] : 0 < D x))]
        calc |D' x| / D x ≤ (M₃ / 2) / lam :=
              div_le_div₀ (by positivity) (hD'_bd x hx) hlam (hAD_lo x hx).2
          _ = M₃ / (2 * lam) := by ring
      have hGG_bd : |G' x / G x| ≤ 2 / 3 * M₃ / lam := by
        have h1 : G' x / G x = s' x / s x + D' x / D x := by
          dsimp [G', G]; field_simp [hμ_pos.ne', (hs_pos x hx).ne',
            (show D x ≠ 0 by linarith [(hAD_lo x hx).2])]
        rw [h1]
        calc |s' x / s x + D' x / D x| ≤ |s' x / s x| + |D' x / D x| := abs_add_le _ _
          _ ≤ M₃ / (6 * lam) + M₃ / (2 * lam) := add_le_add hss_bd hDD_bd
          _ = 2 / 3 * M₃ / lam := by ring
      have hN'_bd : |N' x| ≤ M₄ / 4 + M₃ ^ 2 / (18 * lam) := by
        have hs1_ge : 1 ≤ s x + 1 := by linarith [hs_pos x hx]
        have hs1_pos : 0 < s x + 1 := by linarith
        have h1 : |2 * B' x / (s x + 1)| ≤ M₄ / 12 := by
          rw [abs_div, abs_of_pos hs1_pos, abs_mul, abs_of_pos two_pos]
          refine div_le_of_le_mul₀ hs1_pos.le (by positivity) ?_
          calc 2 * |B' x| ≤ 2 * (M₄ / 24) := mul_le_mul_of_nonneg_left (hB'_bd x hx) zero_le_two
            _ = M₄ / 12 := by ring
            _ ≤ M₄ / 12 * (s x + 1) := le_mul_of_one_le_right (by positivity) hs1_ge
        have h2 : |2 * B x * s' x / (s x + 1) ^ 2| ≤ M₃ ^ 2 / (18 * lam) := by
          rw [abs_div, abs_of_pos (pow_pos hs1_pos 2), abs_mul, abs_mul, abs_of_pos two_pos]
          refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
          calc 2 * |B x| * |s' x| ≤ 2 * (M₃ / 6) * (M₃ / (6 * lam)) := by
                gcongr; exact hB_bd x hx
            _ = M₃ ^ 2 / (18 * lam) := by ring
            _ ≤ M₃ ^ 2 / (18 * lam) * (s x + 1) ^ 2 :=
                le_mul_of_one_le_right (by positivity) (by nlinarith)
        calc |N' x| ≤ |2 * B' x / (s x + 1) - 2 * B x * s' x / (s x + 1) ^ 2| + |C₁' x| :=
              abs_sub _ _
          _ ≤ (|2 * B' x / (s x + 1)| + |2 * B x * s' x / (s x + 1) ^ 2|) + |C₁' x| :=
              add_le_add (abs_sub _ _) le_rfl
          _ ≤ (M₄ / 12 + M₃ ^ 2 / (18 * lam)) + M₄ / 6 :=
              add_le_add (add_le_add h1 h2) (hC₁'_bd x hx)
          _ = M₄ / 4 + M₃ ^ 2 / (18 * lam) := by ring
      have hsplit_Φ' : Φ' x = N' x / G x - Φ x * (G' x / G x) := by
        dsimp [Φ', Φ]; field_simp [hG_ne x hx]
      rw [hsplit_Φ']
      calc |N' x / G x - Φ x * (G' x / G x)|
          ≤ |N' x / G x| + |Φ x * (G' x / G x)| := abs_sub _ _
        _ ≤ (M₄ / 4 + M₃ ^ 2 / (18 * lam)) / lam ^ 2 +
              (5 / 6 * M₃ / lam ^ 2) * (2 / 3 * M₃ / lam) := by
            refine add_le_add ?_ ?_
            · rw [abs_div, abs_of_pos (hG_pos x hx)]
              exact div_le_div₀ (by positivity) hN'_bd (by positivity) (hG_lo x hx)
            · rw [abs_mul]; exact mul_le_mul (hΦ_bd x hx) hGG_bd (abs_nonneg _) (by positivity)
        _ = M₄ / (4 * lam ^ 2) + 11 / 18 * M₃ ^ 2 / lam ^ 3 := by ring
  have hrem_bd : ‖∫ x in a'..b', ((1 - u' x : ℝ) : ℂ) * stdExp (f x)‖ ≤
      M₃ / lam ^ 2 + (b' - a') * (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3) := by
    let F : ℝ → ℂ := fun x ↦ stdExp (f x) / (2 * (Real.pi : ℂ) * Complex.I)
    let F' : ℝ → ℂ := fun x ↦ (f' x : ℂ) * stdExp (f x)
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hF_d : ∀ x ∈ Set.uIcc a' b', HasDerivAt F (F' x) x := fun x hx ↦ by
      refine (((hasDerivAt_stdExp (f x)).scomp x
        (hf_deriv x (hsub_u hx))).div_const _).congr_deriv ?_
      rw [Complex.real_smul]; dsimp [F']; field_simp [h2pi_ne]
    have hF'_c : IntervalIntegrable F' MeasureTheory.volume a' b' :=
      ((Complex.continuous_ofReal.comp_continuousOn (hf'_cont.mono hsub_u)).mul
        (continuous_stdExp.comp_continuousOn (hf_cont.mono hsub_u))).intervalIntegrable
    have hΦ_d' : ∀ x ∈ Set.uIcc a' b', HasDerivAt (fun x ↦ (Φ x : ℂ)) (Φ' x : ℂ) x :=
      fun x hx ↦ (hΦ_d x (hsub_u hx)).ofReal_comp
    have hΦ'_c : IntervalIntegrable (fun x ↦ (Φ' x : ℂ)) MeasureTheory.volume a' b' :=
      (Complex.continuous_ofReal.comp_continuousOn (hΦ'_cont.mono hsub_u)).intervalIntegrable
    have hint_eq : ∫ x in a'..b', ((1 - u' x : ℝ) : ℂ) * stdExp (f x) =
        ∫ x in a'..b', (Φ x : ℂ) * F' x := intervalIntegral.integral_congr fun x hx ↦ by
      dsimp [F']; rw [← mul_assoc, ← Complex.ofReal_mul, hΦ_fac x (hsub_u hx)]
    rw [hint_eq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hΦ_d' hF_d hΦ'_c hF'_c]
    have hF_norm : ∀ x : ℝ, ‖F x‖ = (2 * Real.pi)⁻¹ := fun x ↦ by
      dsimp [F]; rw [norm_div, norm_stdExp, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
        one_div]
    have hΦ'F : ‖∫ x in a'..b', (Φ' x : ℂ) * F x‖ ≤
        (M₄ / (4 * lam ^ 2) + 11 / 18 * M₃ ^ 2 / lam ^ 3) / (2 * Real.pi) * (b' - a') := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
          (M₄ / (4 * lam ^ 2) + 11 / 18 * M₃ ^ 2 / lam ^ 3) / (2 * Real.pi)) fun x hx ↦ ?_).trans
        (by rw [abs_of_nonneg (sub_nonneg.mpr hab')])
      rw [Set.uIoc_of_le hab'] at hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hF_norm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right
        (hΦ'_bd x (hsub (Set.Ioc_subset_Icc_self hx))) (by positivity)
    have hbdry : ‖(Φ b' : ℂ) * F b' - (Φ a' : ℂ) * F a'‖ ≤
        (5 / 6 * M₃ / lam ^ 2) / Real.pi := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, hF_norm b', hF_norm a']
      have ha'_mem : a' ∈ Set.Ioo a b := hsub ⟨le_rfl, hab'⟩
      have hb'_mem : b' ∈ Set.Ioo a b := hsub ⟨hab', le_rfl⟩
      calc |Φ b'| * (2 * Real.pi)⁻¹ + |Φ a'| * (2 * Real.pi)⁻¹
          ≤ (5 / 6 * M₃ / lam ^ 2) * (2 * Real.pi)⁻¹ +
              (5 / 6 * M₃ / lam ^ 2) * (2 * Real.pi)⁻¹ := by
            gcongr; exacts [hΦ_bd b' hb'_mem, hΦ_bd a' ha'_mem]
        _ = (5 / 6 * M₃ / lam ^ 2) / Real.pi := by field_simp [Real.pi_ne_zero]; ring
    have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have hpi_c1 : (5 / 6 * M₃ / lam ^ 2) / Real.pi ≤ M₃ / lam ^ 2 := by
      have h1 : 0 ≤ M₃ / lam ^ 2 := by positivity
      rw [show 5 / 6 * M₃ / lam ^ 2 = (5 / 6 : ℝ) * (M₃ / lam ^ 2) by ring,
        div_le_iff₀ Real.pi_pos]
      nlinarith
    have hpi_c2 : (M₄ / (4 * lam ^ 2) + 11 / 18 * M₃ ^ 2 / lam ^ 3) / (2 * Real.pi) ≤
        M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3 := by
      have h1 : 0 ≤ M₄ / lam ^ 2 := by positivity
      have h2 : 0 ≤ M₃ ^ 2 / lam ^ 3 := by positivity
      rw [show M₄ / (4 * lam ^ 2) + 11 / 18 * M₃ ^ 2 / lam ^ 3 =
          (1 / 4 : ℝ) * (M₄ / lam ^ 2) + (11 / 18 : ℝ) * (M₃ ^ 2 / lam ^ 3) by ring,
        div_le_iff₀ (by positivity)]
      nlinarith
    exact (norm_sub_le _ _).trans ((add_le_add hbdry hΦ'F).trans
      (add_le_add hpi_c1
        ((mul_le_mul_of_nonneg_right hpi_c2 (sub_nonneg.mpr hab')).trans_eq (mul_comm _ _))))
  have hint_split : (∫ x in a'..b', stdExp (f x)) =
      (∫ x in a'..b', (u' x : ℂ) * stdExp (f x)) +
        ∫ x in a'..b', ((1 - u' x : ℝ) : ℂ) * stdExp (f x) := by
    have h1 : IntervalIntegrable (fun x ↦ (u' x : ℂ) * stdExp (f x)) MeasureTheory.volume a' b' :=
      ((Complex.continuous_ofReal.comp_continuousOn (hu'_cont.mono hsub_u)).mul
        (continuous_stdExp.comp_continuousOn (hf_cont.mono hsub_u))).intervalIntegrable
    have h2 : IntervalIntegrable (fun x ↦ ((1 - u' x : ℝ) : ℂ) * stdExp (f x))
        MeasureTheory.volume a' b' :=
      ((Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.sub hu'_cont).mono hsub_u)).mul
        (continuous_stdExp.comp_continuousOn (hf_cont.mono hsub_u))).intervalIntegrable
    rw [← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun x _ ↦ by push_cast; ring
  rw [hint_split, hmain_int]
  set errF := (stdExp (f x₀) / (Real.sqrt (Real.pi * μ) : ℂ)) *
    (((Real.fresnelCosTail (Real.sqrt (Real.pi * μ) * (-u a')) : ℂ) +
        Complex.I * Real.fresnelSinTail (Real.sqrt (Real.pi * μ) * (-u a'))) +
      ((Real.fresnelCosTail (Real.sqrt (Real.pi * μ) * u b') : ℂ) +
        Complex.I * Real.fresnelSinTail (Real.sqrt (Real.pi * μ) * u b')))
  rw [show stdExp (f x₀ + 1 / 8) / (Real.sqrt μ : ℂ) - errF +
      (∫ x in a'..b', ((1 - u' x : ℝ) : ℂ) * stdExp (f x)) -
      stdExp (f x₀ + 1 / 8) / (Real.sqrt μ : ℂ) =
      (∫ x in a'..b', ((1 - u' x : ℝ) : ℂ) * stdExp (f x)) - errF by ring]
  exact (norm_sub_le _ _).trans (by linarith [hfres_bd, hrem_bd])

/-- **Quantitative stationary-phase asymptotic** (van der Corput / Fresnel expansion): if
$x_0 \in (a, b)$ is a non-degenerate critical point ($f'(x_0) = 0$) of a $C^4$ phase $f$
satisfying $|f''(x)| \ge \lambda > 0$, $|f'''(x)| \le M_3$, and $|f^{(4)}(x)| \le M_4$ on
$(a, b)$, then
$$\left|\int_a^b e(f(x))\, dx - \frac{e(f(x_0) \pm 1/8)}{\sqrt{|f''(x_0)|}}\right|
  \le \min\bigl(2\lambda^{-1/2}, (\lambda(x_0 - a))^{-1}\bigr)
    + \min\bigl(2\lambda^{-1/2}, (\lambda(b - x_0))^{-1}\bigr)
    + \frac{M_3}{\lambda^2}
    + (b - a)\Bigl(\frac{M_4}{\lambda^2} + \frac{M_3^2}{\lambda^3}\Bigr).$$ -/
theorem norm_intervalIntegral_stdExp_stationaryPhase_sub_le
    {a b x₀ lam M₃ M₄ : ℝ} {f f' f'' f''' f'''' : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hlam : 0 < lam) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f' (f'' x) x)
    (hf''_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f'' (f''' x) x)
    (hf'''_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f''' (f'''' x) x)
    (hf''''_cont : ContinuousOn f'''' (Set.Ioo a b))
    (hcrit : f' x₀ = 0)
    (hbd2 : ∀ x ∈ Set.Ioo a b, lam ≤ |f'' x|)
    (hbd3 : ∀ x ∈ Set.Ioo a b, |f''' x| ≤ M₃) (hbd4 : ∀ x ∈ Set.Ioo a b, |f'''' x| ≤ M₄) :
    ‖(∫ x in a..b, stdExp (f x)) -
        stdExp (f x₀ + if 0 ≤ f'' x₀ then (1 / 8 : ℝ) else -(1 / 8 : ℝ)) /
          (Real.sqrt |f'' x₀| : ℂ)‖ ≤
      min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (x₀ - a))) +
        min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (b - x₀))) +
        M₃ / lam ^ 2 + (b - a) * (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3) := by
  have hab : a < b := hx₀.1.trans hx₀.2
  have hf'_cont : ContinuousOn f' (Set.Ioo a b) := fun x hx ↦
    (hf'_deriv x hx).continuousAt.continuousWithinAt
  suffices hpos : ∀ (g g' g'' g''' g'''' : ℝ → ℝ), ContinuousOn g (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt g' (g'' x) x) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt g'' (g''' x) x) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt g''' (g'''' x) x) → ContinuousOn g'''' (Set.Ioo a b) →
      g' x₀ = 0 → (∀ x ∈ Set.Ioo a b, lam ≤ g'' x) → (∀ x ∈ Set.Ioo a b, |g''' x| ≤ M₃) →
      (∀ x ∈ Set.Ioo a b, |g'''' x| ≤ M₄) →
      ‖(∫ x in a..b, stdExp (g x)) - stdExp (g x₀ + 1 / 8) / (Real.sqrt (g'' x₀) : ℂ)‖ ≤
        min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (x₀ - a))) +
          min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (b - x₀))) +
          M₃ / lam ^ 2 + (b - a) * (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3) by
    rcases const_sign_deriv_of_pos_le_abs hab hlam hf'_cont hf'_deriv hbd2 with h1 | h2
    · have h0 : 0 ≤ f'' x₀ := hlam.le.trans (h1 x₀ hx₀)
      simp only [h0, ↓reduceIte, abs_of_nonneg h0]
      exact hpos f f' f'' f''' f'''' hf_cont hf_deriv hf'_deriv hf''_deriv hf'''_deriv hf''''_cont
        hcrit h1 hbd3 hbd4
    · have h0 : ¬ 0 ≤ f'' x₀ := by linarith [h2 x₀ hx₀]
      simp only [h0, ↓reduceIte, (abs_of_neg (by linarith [h2 x₀ hx₀, hlam] : f'' x₀ < 0))]
      have hp := hpos (fun x ↦ -f x) (fun x ↦ -f' x) (fun x ↦ -f'' x) (fun x ↦ -f''' x)
        (fun x ↦ -f'''' x) hf_cont.neg (fun x hx ↦ (hf_deriv x hx).neg)
        (fun x hx ↦ (hf'_deriv x hx).neg) (fun x hx ↦ (hf''_deriv x hx).neg)
        (fun x hx ↦ (hf'''_deriv x hx).neg) hf''''_cont.neg (by simp [hcrit])
        (fun x hx ↦ by linarith [h2 x hx]) (fun x hx ↦ by simpa using hbd3 x hx)
        (fun x hx ↦ by simpa using hbd4 x hx)
      have hint : IntervalIntegrable (fun x ↦ stdExp (f x)) MeasureTheory.volume a b :=
        (continuous_stdExp.comp_continuousOn
          (by rw [Set.uIcc_of_le hab.le]; exact hf_cont)).intervalIntegrable
      have hconj : star ((∫ x in a..b, stdExp (f x)) -
          stdExp (f x₀ + -(1 / 8 : ℝ)) / (Real.sqrt (-f'' x₀) : ℂ)) =
          (∫ x in a..b, stdExp (-f x)) -
            stdExp (-f x₀ + 1 / 8) / (Real.sqrt (-f'' x₀) : ℂ) := by
        have hint_c : star (∫ x in a..b, stdExp (f x)) = ∫ x in a..b, stdExp (-f x) := by
          have hcle := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint).symm
          simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def,
            star_stdExp] at hcle
          exact hcle
        rw [star_sub, star_div₀, hint_c, star_stdExp]
        change (∫ x in a..b, stdExp (-f x)) - stdExp (-(f x₀ + -(1 / 8 : ℝ))) /
          (starRingEnd ℂ) (Real.sqrt (-f'' x₀) : ℂ) = _
        rw [Complex.conj_ofReal, show -(f x₀ + -(1 / 8 : ℝ)) = -f x₀ + 1 / 8 by ring]
      rwa [← norm_star, hconj]
  intro g g' g'' g''' g'''' hg_cont hg_d hg'_d hg''_d hg'''_d hg''''_c hgcrit h2 h3 h4
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set d₁ : ℝ := x₀ - a; set d₂ : ℝ := b - x₀
  have hd₁ : 0 < d₁ := sub_pos.mpr hx₀.1; have hd₂ : 0 < d₂ := sub_pos.mpr hx₀.2
  set δ : ℝ := min (d₁ / 2) (min (d₂ / 2) (min (ε / 4)
    (min (ε * lam * d₁ ^ 2 / 8) (ε * lam * d₂ ^ 2 / 8))))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  set a' : ℝ := a + δ; set b' : ℝ := b - δ
  have hδ_d1 : δ ≤ d₁ / 2 := min_le_left _ _
  have hδ_d2 : δ ≤ d₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_ε : δ ≤ ε / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha'x : a' < x₀ := by dsimp [a', d₁] at *; linarith
  have hxb' : x₀ < b' := by dsimp [b', d₂] at *; linarith
  have hsub_sp := stationaryPhase_pos_Icc hx₀ (by dsimp [a']; linarith) ha'x hxb'
    (by dsimp [b']; linarith) hlam hM₃ hM₄ hg_d hg'_d hg''_d hg'''_d hg''''_c hgcrit h2 h3 h4
  have hint_g : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable (fun x ↦ stdExp (g x)) MeasureTheory.volume u v := fun u v hau huv hvb ↦
    (continuous_stdExp.comp_continuousOn (hg_cont.mono
      (by rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Icc hau hvb))).intervalIntegrable
  have hsplit : (∫ x in a..b, stdExp (g x)) - ∫ x in a'..b', stdExp (g x) =
      (∫ x in a..a', stdExp (g x)) + ∫ x in b'..b, stdExp (g x) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g a a' le_rfl (by linarith) (by linarith))
      (hint_g a' b (by linarith) (by linarith) le_rfl)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g a' b' (by linarith) (ha'x.trans hxb').le (by linarith))
      (hint_g b' b (by linarith) (by linarith) le_rfl)
    rw [← h1, ← h2]; ring
  have htail_bd : ‖(∫ x in a..b, stdExp (g x)) - ∫ x in a'..b', stdExp (g x)‖ ≤ ε / 2 := by
    rw [hsplit]
    have hL : ‖∫ x in a..a', stdExp (g x)‖ ≤ δ :=
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a') (C := 1)
        fun x _ ↦ (norm_stdExp (g x)).le).trans_eq
        (by rw [one_mul, abs_of_nonneg (by dsimp [a']; linarith)]; dsimp [a']; ring)
    have hR : ‖∫ x in b'..b, stdExp (g x)‖ ≤ δ :=
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := b') (b := b) (C := 1)
        fun x _ ↦ (norm_stdExp (g x)).le).trans_eq
        (by rw [one_mul, abs_of_nonneg (by dsimp [b']; linarith)]; dsimp [b']; ring)
    exact (norm_add_le _ _).trans (by linarith)
  have hd_shift : ∀ {d η : ℝ}, 0 < d → η ≤ d / 2 → η ≤ ε * lam * d ^ 2 / 8 →
      1 / (lam * (d - η)) ≤ 1 / (lam * d) + ε / 4 := fun {d η} hd hη1 hη2 ↦ by
    have hdη : d / 2 ≤ d - η := by linarith
    have hdη_pos : 0 < d - η := by linarith
    rw [show 1 / (lam * (d - η)) = 1 / (lam * d) + η / (lam * d * (d - η)) by
      field_simp [hlam.ne', hd.ne', hdη_pos.ne']; ring]
    refine add_le_add le_rfl ?_
    rw [div_le_iff₀ (by positivity)]
    calc η ≤ ε * lam * d ^ 2 / 8 := hη2
      _ = ε / 4 * (lam * d * (d / 2)) := by ring
      _ ≤ ε / 4 * (lam * d * (d - η)) := by gcongr
  have hm1 : min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (x₀ - a'))) ≤
      min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * d₁)) + ε / 4 := by
    have hle := hd_shift hd₁ hδ_d1
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
    rw [show x₀ - a' = d₁ - δ by dsimp [a', d₁]; ring]
    rcases le_total (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * d₁)) with hmin | hmin
    · rw [min_eq_left hmin]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right hmin]; exact (min_le_right _ _).trans hle
  have hm2 : min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (b' - x₀))) ≤
      min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * d₂)) + ε / 4 := by
    have hle := hd_shift hd₂ hδ_d2
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))))
    rw [show b' - x₀ = d₂ - δ by dsimp [b', d₂]; ring]
    rcases le_total (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * d₂)) with hmin | hmin
    · rw [min_eq_left hmin]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right hmin]; exact (min_le_right _ _).trans hle
  have hlen : b' - a' ≤ b - a := by dsimp [a', b']; linarith
  have htail_pos : 0 ≤ M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3 := by positivity
  rw [show (∫ x in a..b, stdExp (g x)) - stdExp (g x₀ + 1 / 8) / (Real.sqrt (g'' x₀) : ℂ) =
      ((∫ x in a..b, stdExp (g x)) - ∫ x in a'..b', stdExp (g x)) +
        ((∫ x in a'..b', stdExp (g x)) - stdExp (g x₀ + 1 / 8) / (Real.sqrt (g'' x₀) : ℂ)) by
    ring]
  have hlin := (norm_add_le _ _).trans (add_le_add htail_bd hsub_sp)
  have hmul := mul_le_mul_of_nonneg_right hlen htail_pos
  linarith

end OscillatoryIntegrals

end CircleMethod

end
