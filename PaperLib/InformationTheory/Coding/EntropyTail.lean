module

public import PaperLib.InformationTheory.Coding.CoveringRate

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Real-Base $s$-ary Entropy Monotonicity and Binomial Tail Entropy Bounds

This module extends normalized $q$-ary entropy to real bases $s > 1$, establishes monotonicity in
the base and asymptotic convergence as $s \to \infty$, and develops exact Hamming-ball identities
and exponential/prefactor entropy bounds for lower binomial tail probabilities.

## Main declarations
* `Real.qaryEntropyReal`, `Real.qaryEntropyReal_def`, `Real.qaryEntropyReal_natCast`,
  `Real.qaryEntropyReal_eq_logb`, `Real.qaryEntropyReal_zero`,
  `Real.qaryEntropyReal_one_sub_inv`, `Real.qaryEntropyReal_two_half`,
  `Real.qaryEntropyReal_nonneg`, `Real.qaryEntropyReal_continuous`,
  `Real.hasDerivAt_qaryEntropyReal`, `Real.qaryEntropyReal_strictMonoOn`,
  `Real.qaryEntropyReal_strictAntiOn`, `Real.qaryEntropyReal_lt_one`,
  `Real.qaryEntropyReal_le_one`, `Real.continuousOn_qaryEntropyReal_base`,
  `Real.qaryEntropyReal_strictAntiOn_base`, `Real.qaryEntropyReal_lt_of_lt`,
  `Real.qaryEntropyReal_le_of_le`, `Real.qaryEntropyBase_le_of_le`,
  `Real.qaryEntropyBase_lt_of_lt`, `Real.mul_one_sub_qaryEntropyReal_strictMonoOn`,
  `Real.tendsto_qaryEntropyReal_atTop`.
* `TauCeti.binomLeTailProb`, `TauCeti.binomLtTailProb`,
  `TauCeti.binomLeTailProb_def`, `TauCeti.binomLtTailProb_def`,
  `TauCeti.binomLeTailProb_nonneg`, `TauCeti.binomLtTailProb_nonneg`,
  `TauCeti.binomLtTailProb_le_binomLeTailProb`,
  `TauCeti.binomLeTailProb_le_one`, `TauCeti.binomLtTailProb_le_one`,
  `TauCeti.binomLeTailProb_mono_right`, `TauCeti.binomLtTailProb_mono_right`,
  `TauCeti.binomLeTailProb_two_half_half`, `TauCeti.binomLtTailProb_two_half_half`,
  `TauCeti.sum_binom_ge_floor_one_sub_succ_eq_binomLtTailProb`,
  `TauCeti.binomLeTailProb_eq_hammingBallVolume_div`,
  `TauCeti.binomLtTailProb_eq_hammingBallVolume_div_of_pos`,
  `TauCeti.binomLtTailProb_eq_hammingBallVolume_div`,
  `TauCeti.binomLtTailProb_eq_hammingBallVolume_sub_div`,
  `TauCeti.binomLeTailProb_le_rpow_qaryEntropyBase`,
  `TauCeti.binomLtTailProb_le_rpow_qaryEntropyBase`,
  `TauCeti.tendsto_logb_binomLeTailProb_div`,
  `TauCeti.tendsto_logb_binomLtTailProb_div`,
  `TauCeti.exists_binomLeTailProb_le_div_sqrt_mul_rpow`,
  `TauCeti.exists_binomLtTailProb_le_div_sqrt_mul_rpow`.

## References

* Mutaz Melhem, Christiana Chamon, Shahriar Ferdous, Laszlo B. Kish, *AC Loop Current Attacks
  Against The KLJN Secure Key Exchange Scheme*, arXiv:2005.11002 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Real-base normalized $s$-ary entropy -/

section QaryEntropyReal

/-- Real-base normalized $s$-ary entropy $H_s(x) = (x \log(s - 1) + h_2(x)) / \log s$, extending
`Real.qaryEntropyBase` to arbitrary real bases $s > 1$. -/
@[pp_nodot]
noncomputable def qaryEntropyReal (s x : ℝ) : ℝ := (x * log (s - 1) + binEntropy x) / log s

/-- Definitional expansion of `Real.qaryEntropyReal`. -/
theorem qaryEntropyReal_def (s x : ℝ) :
    qaryEntropyReal s x = (x * log (s - 1) + binEntropy x) / log s := rfl

/-- Base-$s$ logarithmic expansion of `Real.qaryEntropyReal`. -/
theorem qaryEntropyReal_eq_logb (s x : ℝ) :
    qaryEntropyReal s x = x * logb s (s - 1) - x * logb s x - (1 - x) * logb s (1 - x) := by
  rw [qaryEntropyReal_def, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog_def, logb]; ring

/-- At natural-number bases, `Real.qaryEntropyReal` agrees with `Real.qaryEntropyBase`. -/
@[simp, grind =]
theorem qaryEntropyReal_natCast (q : ℕ) (x : ℝ) :
    qaryEntropyReal (q : ℝ) x = qaryEntropyBase q x := by
  rw [qaryEntropyReal_eq_logb, qaryEntropyBase_eq_logb]

/-- At `x = 0`, `qaryEntropyReal s 0 = 0`. -/
@[simp, grind =]
theorem qaryEntropyReal_zero (s : ℝ) : qaryEntropyReal s 0 = 0 := by simp [qaryEntropyReal_def]

/-- At `x = 1 - 1 / s`, `qaryEntropyReal s (1 - 1 / s) = 1` for every real base `1 < s`. -/
theorem qaryEntropyReal_one_sub_inv {s : ℝ} (hs : 1 < s) :
    qaryEntropyReal s (1 - 1 / s) = 1 := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hlogs : 0 < log s := log_pos hs
  rw [qaryEntropyReal_def, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - (1 - 1 / s) = 1 / s by ring]
  simp only [negMulLog_def]
  rw [show 1 - 1 / s = (s - 1) / s by field_simp, log_div hs1.ne' hs0.ne', one_div, log_inv]
  field_simp [hlogs.ne']; ring

/-- Concrete witness: `qaryEntropyReal 2 (1 / 2) = 1`. -/
theorem qaryEntropyReal_two_half : qaryEntropyReal 2 (1 / 2) = 1 := by
  have h := qaryEntropyReal_one_sub_inv (s := 2) (by norm_num); norm_num at h ⊢; exact h

/-- For `2 ≤ s` and `x ∈ [0, 1]`, `qaryEntropyReal s x` is nonnegative. -/
theorem qaryEntropyReal_nonneg {s x : ℝ} (hs : 2 ≤ s) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ qaryEntropyReal s x := by
  rw [qaryEntropyReal_def]
  exact div_nonneg (add_nonneg (mul_nonneg hx0 (log_nonneg (by linarith)))
    (binEntropy_nonneg hx0 hx1)) (log_pos (by linarith)).le

/-- `qaryEntropyReal s` is continuous in `x` everywhere. -/
@[fun_prop]
theorem qaryEntropyReal_continuous (s : ℝ) : Continuous (qaryEntropyReal s) := by
  rw [funext (qaryEntropyReal_def s)]; fun_prop

/-- Derivative of `qaryEntropyReal s` with respect to `x` away from `0` and `1`. -/
theorem hasDerivAt_qaryEntropyReal (s : ℝ) {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (qaryEntropyReal s) ((log (s - 1) + log (1 - x) - log x) / log s) x := by
  rw [funext (qaryEntropyReal_def s)]
  have h1 : HasDerivAt (fun y ↦ y * log (s - 1)) (1 * log (s - 1)) x :=
    (hasDerivAt_id x).mul_const (log (s - 1))
  exact ((h1.add (hasDerivAt_binEntropy hx0 hx1)).div_const (log s)).congr_deriv (by ring)

/-- For `1 < s`, `qaryEntropyReal s` is strictly increasing on `[0, 1 - 1 / s]`. -/
theorem qaryEntropyReal_strictMonoOn {s : ℝ} (hs : 1 < s) :
    StrictMonoOn (qaryEntropyReal s) (Icc 0 (1 - 1 / s)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 - 1 / s))
    (qaryEntropyReal_continuous s).continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hx_lt1 : x < 1 := lt_of_lt_of_le hx.2 (by linarith [show 0 < 1 / s by positivity])
  have h1mx : 0 < 1 - x := sub_pos.mpr hx_lt1
  rw [(hasDerivAt_qaryEntropyReal s hx.1.ne' hx_lt1.ne).deriv]
  refine div_pos ?_ (log_pos hs)
  rw [sub_pos, ← log_mul hs1.ne' h1mx.ne']
  have h := mul_lt_mul_of_pos_left hx.2 hs0
  rw [show s * (1 - 1 / s) = s - 1 by field_simp [hs0.ne']] at h
  exact log_lt_log hx.1 (by linarith)

/-- For `1 < s`, `qaryEntropyReal s` is strictly decreasing on `[1 - 1 / s, 1]`. -/
theorem qaryEntropyReal_strictAntiOn {s : ℝ} (hs : 1 < s) :
    StrictAntiOn (qaryEntropyReal s) (Icc (1 - 1 / s) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 - 1 / s) 1)
    (qaryEntropyReal_continuous s).continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hinv_lt : 1 / s < 1 := (div_lt_one hs0).mpr hs
  have hx0 : 0 < x := by linarith [hx.1]
  have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
  rw [(hasDerivAt_qaryEntropyReal s hx0.ne' hx.2.ne).deriv]
  refine div_neg_of_neg_of_pos ?_ (log_pos hs)
  rw [sub_neg, ← log_mul hs1.ne' h1mx.ne']
  have h := mul_lt_mul_of_pos_left hx.1 hs0
  rw [show s * (1 - 1 / s) = s - 1 by field_simp [hs0.ne']] at h
  exact log_lt_log (mul_pos hs1 h1mx) (by linarith)

/-- For `1 < s` and `x ∈ [0, 1]` with `x ≠ 1 - 1 / s`, `qaryEntropyReal s x < 1`. -/
theorem qaryEntropyReal_lt_one {s x : ℝ} (hs : 1 < s) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hne : x ≠ 1 - 1 / s) : qaryEntropyReal s x < 1 := by
  have hs0 : 0 < s := by linarith
  have hinv_le : 1 / s ≤ 1 := (div_le_one hs0).mpr hs.le
  have hinv_pos : 0 < 1 / s := by positivity
  rw [← qaryEntropyReal_one_sub_inv hs]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact qaryEntropyReal_strictMonoOn hs ⟨hx0, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
  · exact qaryEntropyReal_strictAntiOn hs ⟨le_rfl, by linarith⟩ ⟨hgt.le, hx1⟩ hgt

/-- For `1 < s` and `x ∈ [0, 1]`, `qaryEntropyReal s x ≤ 1`. -/
theorem qaryEntropyReal_le_one {s x : ℝ} (hs : 1 < s) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    qaryEntropyReal s x ≤ 1 := by
  by_cases hne : x = 1 - 1 / s <;>
    [rw [hne, qaryEntropyReal_one_sub_inv hs]; exact (qaryEntropyReal_lt_one hs hx0 hx1 hne).le]

/-- As a function of the base `s`, `qaryEntropyReal s x` is continuous on `(1, ∞)`. -/
theorem continuousOn_qaryEntropyReal_base (x : ℝ) :
    ContinuousOn (fun s ↦ qaryEntropyReal s x) (Ioi 1) := by
  rw [funext fun s ↦ qaryEntropyReal_def s x]
  refine ContinuousOn.div ?_
    (continuousOn_log.mono fun s hs ↦ Set.mem_compl_singleton_iff.mpr
      (by linarith [Set.mem_Ioi.mp hs] : s ≠ 0))
    fun s hs ↦ (log_pos (Set.mem_Ioi.mp hs)).ne'
  exact ContinuousOn.add (continuousOn_const.mul (continuousOn_log.comp
    (continuousOn_id.sub continuousOn_const) fun s hs ↦
      Set.mem_compl_singleton_iff.mpr (by linarith [Set.mem_Ioi.mp hs] : s - 1 ≠ 0)))
    continuousOn_const

private lemma strictAntiOn_binEntropy_div :
    StrictAntiOn (fun x : ℝ ↦ binEntropy x / x) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (binEntropy_continuous.continuousOn.div continuousOn_id fun x hx ↦ hx.1.ne') fun x hx ↦ ?_
  rw [interior_Ioo, Set.mem_Ioo] at hx
  have h := (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).div (hasDerivAt_id x) hx.1.ne'
  have heq_f : (binEntropy / id) = (fun y : ℝ ↦ binEntropy y / y) := rfl
  rw [heq_f] at h
  have hderiv : HasDerivAt (fun y : ℝ ↦ binEntropy y / y) (log (1 - x) / x ^ 2) x :=
    h.congr_deriv (by
      rw [id_eq, binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [negMulLog_def]; ring)
  rw [hderiv.deriv]
  exact div_neg_of_neg_of_pos
    (log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])) (sq_pos_of_pos hx.1)

private lemma hasDerivAt_qaryEntropyReal_base {u δ : ℝ} (hu : 1 < u) :
    HasDerivAt (fun s ↦ qaryEntropyReal s δ)
      ((δ / (u - 1) * log u - (δ * log (u - 1) + binEntropy δ) * u⁻¹) / (log u) ^ 2) u := by
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  rw [funext fun s ↦ qaryEntropyReal_def s δ]
  have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 u := by simpa using (hasDerivAt_id u).sub_const 1
  have hlog_sub : HasDerivAt (fun s : ℝ ↦ log (s - 1)) (1 / (u - 1)) u := by
    simpa [one_div] using hsub.log hu1.ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ δ * log (s - 1) + binEntropy δ) (δ / (u - 1)) u :=
    ((hlog_sub.const_mul δ).add_const (binEntropy δ)).congr_deriv (by ring)
  exact hnum.div (hasDerivAt_log hu0.ne') (log_pos hu).ne'

private lemma binEntropy_one_sub_inv_div {u : ℝ} (hu : 1 < u) :
    binEntropy (1 - 1 / u) / (1 - 1 / u) = u / (u - 1) * log u - log (u - 1) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - (1 - 1 / u) = 1 / u by ring]
  simp only [negMulLog_def]
  rw [show 1 - 1 / u = (u - 1) / u by field_simp [hu0.ne'], log_div hu1.ne' hu0.ne',
    one_div, log_inv]
  field_simp [hu0.ne', hu1.ne']; ring

/-- **Strict base monotonicity of real-base $s$-ary entropy**: for fixed `1 < q` and
`0 < δ ≤ 1 - 1 / q`, the map `s ↦ qaryEntropyReal s δ` is strictly decreasing on `[q, ∞)`. -/
theorem qaryEntropyReal_strictAntiOn_base {q δ : ℝ} (hq : 1 < q) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 - 1 / q) : StrictAntiOn (fun s ↦ qaryEntropyReal s δ) (Ici q) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici q)
    ((continuousOn_qaryEntropyReal_base δ).mono fun s hs ↦ lt_of_lt_of_le hq hs) fun u hu ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hu
  have hu1 : 1 < u := hq.trans hu
  have hu0 : 0 < u := by linarith
  have hlogu : 0 < log u := log_pos hu1
  have hδ_lt_u : δ < 1 - 1 / u := by
    have hinv : 1 / u < 1 / q := one_div_lt_one_div_of_lt (by linarith) hu
    linarith
  have hu_mem : 1 - 1 / u ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, by linarith [show 0 < 1 / u by positivity]⟩
    have : 1 / u < 1 := (div_lt_one hu0).mpr hu1
    linarith
  have hδ_mem : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ0, hδ_lt_u.trans hu_mem.2⟩
  have hanti := strictAntiOn_binEntropy_div hδ_mem hu_mem hδ_lt_u
  rw [(hasDerivAt_qaryEntropyReal_base hu1).deriv]
  have hfact : (δ / (u - 1) * log u - (δ * log (u - 1) + binEntropy δ) * u⁻¹) / (log u) ^ 2 =
      δ / (u * (log u) ^ 2) * (binEntropy (1 - 1 / u) / (1 - 1 / u) - binEntropy δ / δ) := by
    rw [binEntropy_one_sub_inv_div hu1]
    have hsub : u - 1 ≠ 0 := by linarith
    field_simp [hu0.ne', hsub, hlogu.ne', hδ0.ne']
    ring
  rw [hfact]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hanti)

/-- Strict base-monotonicity inequality for `Real.qaryEntropyReal`. -/
theorem qaryEntropyReal_lt_of_lt {q s δ : ℝ} (hq : 1 < q) (hqs : q < s) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 - 1 / q) : qaryEntropyReal s δ < qaryEntropyReal q δ :=
  qaryEntropyReal_strictAntiOn_base hq hδ0 hδ1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hqs.le) hqs

/-- Weak base-monotonicity inequality for `Real.qaryEntropyReal` on `0 ≤ δ ≤ 1 - 1 / q`. -/
theorem qaryEntropyReal_le_of_le {q s δ : ℝ} (hq : 1 < q) (hqs : q ≤ s) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 - 1 / q) : qaryEntropyReal s δ ≤ qaryEntropyReal q δ := by
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simp
  · exact (qaryEntropyReal_strictAntiOn_base hq hδ_pos hδ1).antitoneOn
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hqs) hqs

/-- Weak base-monotonicity inequality for integer-base `Real.qaryEntropyBase`. -/
theorem qaryEntropyBase_le_of_le {q s : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hqs : q ≤ s) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 - 1 / (q : ℝ)) : qaryEntropyBase s δ ≤ qaryEntropyBase q δ := by
  rw [← qaryEntropyReal_natCast, ← qaryEntropyReal_natCast]
  exact qaryEntropyReal_le_of_le (by exact_mod_cast (by omega : 1 < q))
    (by exact_mod_cast hqs) hδ0 hδ1

/-- Strict base-monotonicity inequality for integer-base `Real.qaryEntropyBase`. -/
theorem qaryEntropyBase_lt_of_lt {q s : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hqs : q < s) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 - 1 / (q : ℝ)) : qaryEntropyBase s δ < qaryEntropyBase q δ := by
  rw [← qaryEntropyReal_natCast, ← qaryEntropyReal_natCast]
  exact qaryEntropyReal_lt_of_lt (by exact_mod_cast (by omega : 1 < q))
    (by exact_mod_cast hqs) hδ0 hδ1

/-- For fixed `1 < q`, `1 < b`, and `0 ≤ δ ≤ 1 - 1 / q`, the rate-scaling map
`s ↦ logb b s * (1 - qaryEntropyReal s δ)` is strictly increasing on `[q, ∞)`. -/
theorem mul_one_sub_qaryEntropyReal_strictMonoOn {q b δ : ℝ} (hq : 1 < q) (hb : 1 < b)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 - 1 / q) :
    StrictMonoOn (fun s ↦ logb b s * (1 - qaryEntropyReal s δ)) (Ici q) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  dsimp only
  have hs₁_gt1 : 1 < s₁ := lt_of_lt_of_le hq hs₁
  have hs₂_gt1 : 1 < s₂ := hs₁_gt1.trans hlt
  have hlog₂ : 0 < logb b s₂ := logb_pos hb hs₂_gt1
  have hlog_lt : logb b s₁ < logb b s₂ := logb_lt_logb hb (by linarith) hlt
  have hδ_le_s₁ : δ ≤ 1 - 1 / s₁ := by
    have : 1 / s₁ ≤ 1 / q := one_div_le_one_div_of_le (by linarith) hs₁
    linarith
  have hδ_lt_s₂ : δ < 1 - 1 / s₂ := by
    have : 1 / s₂ < 1 / s₁ := one_div_lt_one_div_of_lt (by linarith) hlt
    linarith
  have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ_lt_s₂ (by linarith [show 0 < 1 / s₂ by positivity])
  have h1m₂_pos : 0 < 1 - qaryEntropyReal s₂ δ :=
    sub_pos.mpr (qaryEntropyReal_lt_one hs₂_gt1 hδ0 hδ_lt1.le hδ_lt_s₂.ne)
  have hent_le : qaryEntropyReal s₂ δ ≤ qaryEntropyReal s₁ δ :=
    qaryEntropyReal_le_of_le hs₁_gt1 hlt.le hδ0 hδ_le_s₁
  rcases eq_or_lt_of_le hδ_le_s₁ with hEq | hLt
  · rw [hEq, qaryEntropyReal_one_sub_inv hs₁_gt1, sub_self, mul_zero]
    exact mul_pos hlog₂ (by rwa [← hEq])
  · have h1m₁_pos : 0 < 1 - qaryEntropyReal s₁ δ :=
      sub_pos.mpr (qaryEntropyReal_lt_one hs₁_gt1 hδ0 hδ_lt1.le hLt.ne)
    exact (mul_lt_mul_of_pos_right hlog_lt h1m₁_pos).trans_le
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hent_le 1) hlog₂.le)

/-- As the base `s → ∞`, `qaryEntropyReal s δ` converges to `δ`. -/
theorem tendsto_qaryEntropyReal_atTop (δ : ℝ) :
    Tendsto (fun s ↦ qaryEntropyReal s δ) atTop (nhds δ) := by
  have hinv : Tendsto (fun s : ℝ ↦ 1 - 1 / s) atTop (nhds 1) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hlog_sub : Tendsto (fun s : ℝ ↦ log (1 - 1 / s)) atTop (nhds 0) := by
    have hc := (continuousAt_log one_ne_zero).tendsto.comp hinv
    rwa [log_one] at hc
  have hterm1 : Tendsto (fun s : ℝ ↦ log (1 - 1 / s) / log s) atTop (nhds 0) :=
    hlog_sub.div_atTop tendsto_log_atTop
  have hterm2 : Tendsto (fun s : ℝ ↦ binEntropy δ / log s) atTop (nhds 0) :=
    (tendsto_const_nhds (x := binEntropy δ)).div_atTop tendsto_log_atTop
  have hlim : Tendsto (fun s : ℝ ↦ δ * (1 + log (1 - 1 / s) / log s) + binEntropy δ / log s)
      atTop (nhds δ) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hterm1
    have h2 := (tendsto_const_nhds (x := δ)).mul h1
    have h3 := h2.add hterm2
    simpa [add_zero, mul_one] using h3
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with s hs
  have hs0 : 0 < s := by linarith
  have h1ms : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one hs0]; exact hs
  have hlogs : log s ≠ 0 := (log_pos hs).ne'
  rw [qaryEntropyReal_def, show s - 1 = s * (1 - 1 / s) by field_simp [hs0.ne'],
    log_mul hs0.ne' h1ms.ne']
  field_simp [hlogs]

end QaryEntropyReal

end Real

namespace TauCeti

/-! ### Binomial tail probabilities and Hamming-ball entropy bounds -/

section BinomialTail

/-- Lower closed binomial tail probability $\Pr(Y_N \le \delta N)$ for
$Y_N \sim \mathrm{Bin}(N, p)$, evaluated as
$\sum_{k \le N,\; k \le \delta N} \binom{N}{k} p^k (1 - p)^{N - k}$. -/
noncomputable def binomLeTailProb (N : ℕ) (p : ℝ) (δ : ℝ) : ℝ := by
  classical
  exact ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ δ * N),
    (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

/-- Lower strict binomial tail probability $\Pr(Y_N < \delta N)$ for
$Y_N \sim \mathrm{Bin}(N, p)$, evaluated as
$\sum_{k \le N,\; k < \delta N} \binom{N}{k} p^k (1 - p)^{N - k}$. -/
noncomputable def binomLtTailProb (N : ℕ) (p : ℝ) (δ : ℝ) : ℝ := by
  classical
  exact ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ ↦ (k : ℝ) < δ * N),
    (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

/-- Definitional expansion of `TauCeti.binomLeTailProb`. -/
theorem binomLeTailProb_def (N : ℕ) (p : ℝ) (δ : ℝ) :
    binomLeTailProb N p δ = by
      classical
      exact ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ δ * N),
        (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) := rfl

/-- Definitional expansion of `TauCeti.binomLtTailProb`. -/
theorem binomLtTailProb_def (N : ℕ) (p : ℝ) (δ : ℝ) :
    binomLtTailProb N p δ = by
      classical
      exact ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ ↦ (k : ℝ) < δ * N),
        (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) := rfl

/-- `binomLeTailProb N p δ` is nonnegative whenever `p ∈ [0, 1]`. -/
theorem binomLeTailProb_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (δ : ℝ) :
    0 ≤ binomLeTailProb N p δ := by
  classical
  rw [binomLeTailProb_def]; have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- `binomLtTailProb N p δ` is nonnegative whenever `p ∈ [0, 1]`. -/
theorem binomLtTailProb_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (δ : ℝ) :
    0 ≤ binomLtTailProb N p δ := by
  classical
  rw [binomLtTailProb_def]; have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- Whenever `p ∈ [0, 1]`, the strict lower binomial tail is bounded by the closed lower tail. -/
theorem binomLtTailProb_le_binomLeTailProb {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (δ : ℝ) :
    binomLtTailProb N p δ ≤ binomLeTailProb N p δ := by
  classical
  rw [binomLtTailProb_def, binomLeTailProb_def]; have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
  rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.le⟩

private lemma sum_binom_weights_eq_one (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) = 1 := by
  have h := add_pow p (1 - p) N; rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans h.symm

/-- Whenever `p ∈ [0, 1]`, `binomLeTailProb N p δ ≤ 1`. -/
theorem binomLeTailProb_le_one {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (δ : ℝ) :
    binomLeTailProb N p δ ≤ 1 := by
  classical
  rw [binomLeTailProb_def]; have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ by positivity).trans_eq (sum_binom_weights_eq_one N p)

/-- Whenever `p ∈ [0, 1]`, `binomLtTailProb N p δ ≤ 1`. -/
theorem binomLtTailProb_le_one {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (δ : ℝ) :
    binomLtTailProb N p δ ≤ 1 :=
  (binomLtTailProb_le_binomLeTailProb hp0 hp1 δ).trans (binomLeTailProb_le_one hp0 hp1 δ)

/-- `binomLeTailProb N p` is monotone in the threshold `δ` whenever `p ∈ [0, 1]`. -/
theorem binomLeTailProb_mono_right {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) : binomLeTailProb N p δ₁ ≤ binomLeTailProb N p δ₂ := by
  classical
  rw [binomLeTailProb_def, binomLeTailProb_def]; have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg N))⟩

/-- `binomLtTailProb N p` is monotone in the threshold `δ` whenever `p ∈ [0, 1]`. -/
theorem binomLtTailProb_mono_right {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) : binomLtTailProb N p δ₁ ≤ binomLtTailProb N p δ₂ := by
  classical
  rw [binomLtTailProb_def, binomLtTailProb_def]; have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.trans_le (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg N))⟩

/-- Concrete witness: for `N = 2`, `p = 1 / 2`, `δ = 1 / 2`,
`binomLeTailProb 2 (1 / 2) (1 / 2) = 3 / 4`. -/
theorem binomLeTailProb_two_half_half : binomLeTailProb 2 (1 / 2) (1 / 2) = 3 / 4 := by
  classical
  rw [binomLeTailProb_def]
  have hfilt :
      (Finset.range 3).filter (fun k : ℕ ↦ (k : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℕ)) = {0, 1} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hle⟩ ↦ ?_, by rintro (rfl | rfl) <;> norm_num⟩
    have hk1 : k ≤ 1 := by norm_num at hle; exact_mod_cast hle
    omega
  rw [hfilt]; norm_num [Nat.choose]

/-- Concrete witness: for `N = 2`, `p = 1 / 2`, `δ = 1 / 2`,
`binomLtTailProb 2 (1 / 2) (1 / 2) = 1 / 4`. -/
theorem binomLtTailProb_two_half_half : binomLtTailProb 2 (1 / 2) (1 / 2) = 1 / 4 := by
  classical
  rw [binomLtTailProb_def]
  have hfilt :
      (Finset.range 3).filter (fun k : ℕ ↦ (k : ℝ) < (1 / 2 : ℝ) * (2 : ℕ)) = {0} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    refine ⟨fun ⟨_, hlt⟩ ↦ ?_, by rintro rfl; norm_num⟩
    have hlt' : (k : ℝ) < (1 : ℕ) := by norm_num at hlt ⊢; exact hlt
    have hk0 : k < 1 := Nat.cast_lt.mp hlt'; omega
  rw [hfilt]; norm_num [Nat.choose]

/-- Upper-tail symmetry: for `δ ≤ 1` and `t_N = ⌊(1 - δ) * N⌋₊ + 1`, the upper binomial tail
$\Pr(X_N \ge t_N)$ for $X_N \sim \mathrm{Bin}(N, p)$ equals `binomLtTailProb N (1 - p) δ`. -/
theorem sum_binom_ge_floor_one_sub_succ_eq_binomLtTailProb (N : ℕ) (p : ℝ) {δ : ℝ} (hδ1 : δ ≤ 1) :
    (∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ ⌊(1 - δ) * N⌋₊ + 1 ≤ j),
      (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)) =
      binomLtTailProb N (1 - p) δ := by
  classical
  rw [binomLtTailProb_def]
  have h1mδ : 0 ≤ (1 - δ) * (N : ℝ) := mul_nonneg (sub_nonneg.mpr hδ1) (Nat.cast_nonneg N)
  refine Finset.sum_nbij (fun j : ℕ ↦ N - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    have hjN : j ≤ N := Nat.lt_succ_iff.mp hj.1
    refine ⟨Nat.lt_succ_of_le (Nat.sub_le N j), ?_⟩
    rw [Nat.cast_sub hjN]; linarith [(Nat.floor_lt h1mδ).mp (Nat.lt_of_succ_le hj.2)]
  · intro j₁ hj₁ j₂ hj₂ heq; dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega
  · intro k hk; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp hk.1
    refine ⟨N - k, ?_, Nat.sub_sub_self hkN⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.sub_le N k), Nat.succ_le_of_lt ((Nat.floor_lt h1mδ).mpr ?_)⟩
    rw [Nat.cast_sub hkN]; linarith [hk.2]
  · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp hj.1
    rw [Nat.choose_symm hjN, Nat.sub_sub_self hjN, sub_sub_cancel]; ring

private lemma binom_term_one_sub_inv {s N k : ℕ} (hs : 1 ≤ s) (hk : k ≤ N) :
    (N.choose k : ℝ) * (1 - 1 / (s : ℝ)) ^ k * (1 - (1 - 1 / (s : ℝ))) ^ (N - k) =
      ((hammingSphereVolume s N k : ℕ) : ℝ) / (s : ℝ) ^ N := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  rw [hammingSphereVolume_def]; push_cast
  rw [Nat.cast_sub hs, Nat.cast_one, show 1 - (1 - 1 / (s : ℝ)) = 1 / (s : ℝ) by ring,
    show 1 - 1 / (s : ℝ) = ((s : ℝ) - 1) / s by field_simp [hs0.ne'], div_pow, one_div_pow,
    show (s : ℝ) ^ N = (s : ℝ) ^ k * (s : ℝ) ^ (N - k) by rw [← pow_add, Nat.add_sub_of_le hk]]
  field_simp [hs0.ne']

/-- **Exact Hamming-ball identity (closed lower tail)**: for `1 ≤ s` and `0 ≤ δ ≤ 1`,
`binomLeTailProb N (1 - 1 / s) δ = V_s(N, ⌊δ N⌋) / s ^ N`. -/
theorem binomLeTailProb_eq_hammingBallVolume_div {s N : ℕ} {δ : ℝ} (hs : 1 ≤ s)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    binomLeTailProb N (1 - 1 / (s : ℝ)) δ =
      (hammingBallVolume s N ⌊δ * N⌋₊ : ℝ) / (s : ℝ) ^ N := by
  classical
  rw [binomLeTailProb_def]
  have hδN_nn : 0 ≤ δ * (N : ℝ) := mul_nonneg hδ0 (Nat.cast_nonneg N)
  have hfloor_le : ⌊δ * (N : ℝ)⌋₊ ≤ N :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) hδ1)
  have hfilt : (Finset.range (N + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ δ * N) =
      Finset.range (⌊δ * N⌋₊ + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    rw [Nat.le_floor_iff hδN_nn]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Nat.le_floor_iff hδN_nn).mpr h |>.trans hfloor_le, h⟩⟩
  rw [hfilt, hammingBallVolume_eq_sum_hammingSphereVolume, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k hk ↦
    binom_term_one_sub_inv hs ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hfloor_le)

private lemma nat_sub_floor_one_sub_mul_succ_eq_ceil_sub_one {N : ℕ} {δ : ℝ}
    (hδN : 0 < δ * N) (hδ1 : δ ≤ 1) :
    N - (⌊(1 - δ) * N⌋₊ + 1) = ⌈δ * N⌉₊ - 1 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1mδ_nn : 0 ≤ (1 - δ) * (N : ℝ) := mul_nonneg (sub_nonneg.mpr hδ1) hN0
  have hceil_pos : 1 ≤ ⌈δ * (N : ℝ)⌉₊ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hδN)
  have hceil_le : ⌈δ * (N : ℝ)⌉₊ ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left hN0 hδ1)
  have h1 : N - ⌈δ * (N : ℝ)⌉₊ ≤ ⌊(1 - δ) * (N : ℝ)⌋₊ := by
    rw [Nat.le_floor_iff h1mδ_nn, Nat.cast_sub hceil_le]
    linarith [Nat.le_ceil (δ * (N : ℝ))]
  have h2 : ⌊(1 - δ) * (N : ℝ)⌋₊ < N - (⌈δ * (N : ℝ)⌉₊ - 1) := by
    rw [Nat.floor_lt h1mδ_nn, Nat.cast_sub (by omega : ⌈δ * (N : ℝ)⌉₊ - 1 ≤ N),
      Nat.cast_sub hceil_pos, Nat.cast_one]
    have hlt := Nat.lt_ceil.mp (Nat.sub_lt hceil_pos Nat.one_pos)
    rw [Nat.cast_sub hceil_pos, Nat.cast_one] at hlt; linarith
  omega

/-- **Exact Hamming-ball identity (strict lower tail, `0 < δ * N` form)**: for `1 ≤ s`,
`0 < δ * N`, and `δ ≤ 1`, `binomLtTailProb N (1 - 1 / s) δ = V_s(N, ⌈δ N⌉ - 1) / s ^ N`. -/
theorem binomLtTailProb_eq_hammingBallVolume_div_of_pos {s N : ℕ} {δ : ℝ} (hs : 1 ≤ s)
    (hδN : 0 < δ * N) (hδ1 : δ ≤ 1) :
    binomLtTailProb N (1 - 1 / (s : ℝ)) δ =
      (hammingBallVolume s N (⌈δ * N⌉₊ - 1) : ℝ) / (s : ℝ) ^ N := by
  classical
  rw [binomLtTailProb_def]
  have hceil_pos : 1 ≤ ⌈δ * (N : ℝ)⌉₊ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hδN)
  have hceil_le : ⌈δ * (N : ℝ)⌉₊ ≤ N :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg N) hδ1)
  have hfilt : (Finset.range (N + 1)).filter (fun k : ℕ ↦ (k : ℝ) < δ * N) =
      Finset.range (⌈δ * N⌉₊ - 1 + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel hceil_pos]
    rw [← Nat.lt_ceil]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h (hceil_le.trans (Nat.le_succ N)), h⟩⟩
  rw [hfilt, hammingBallVolume_eq_sum_hammingSphereVolume, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ binom_term_one_sub_inv hs ?_
  have := Finset.mem_range.mp hk; omega

/-- **Exact Hamming-ball identity (strict lower tail, ceiling form)**: for `1 ≤ s`, `1 ≤ N`, and
`0 < δ ≤ 1`, `binomLtTailProb N (1 - 1 / s) δ = V_s(N, ⌈δ N⌉ - 1) / s ^ N`. -/
theorem binomLtTailProb_eq_hammingBallVolume_div {s N : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    binomLtTailProb N (1 - 1 / (s : ℝ)) δ =
      (hammingBallVolume s N (⌈δ * N⌉₊ - 1) : ℝ) / (s : ℝ) ^ N :=
  binomLtTailProb_eq_hammingBallVolume_div_of_pos hs (mul_pos hδ0 (by positivity)) hδ1

/-- **Exact Hamming-ball identity (strict lower tail, `t_N` form)**: for `1 ≤ s` and `δ ≤ 1`,
`binomLtTailProb N (1 - 1 / s) δ = V_s(N, N - (⌊(1 - δ) N⌋ + 1)) / s ^ N` whenever `0 < δ * N`. -/
theorem binomLtTailProb_eq_hammingBallVolume_sub_div {s N : ℕ} {δ : ℝ} (hs : 1 ≤ s)
    (hδN : 0 < δ * N) (hδ1 : δ ≤ 1) :
    binomLtTailProb N (1 - 1 / (s : ℝ)) δ =
      (hammingBallVolume s N (N - (⌊(1 - δ) * N⌋₊ + 1)) : ℝ) / (s : ℝ) ^ N := by
  rw [nat_sub_floor_one_sub_mul_succ_eq_ceil_sub_one hδN hδ1,
    binomLtTailProb_eq_hammingBallVolume_div_of_pos hs hδN hδ1]

/-- **Non-asymptotic entropy upper bound (closed lower tail)**: for `2 ≤ s`, `1 ≤ N`, and
`0 ≤ δ ≤ 1 - 1 / s`, `binomLeTailProb N (1 - 1 / s) δ ≤ s ^ (-N * (1 - H_s(δ)))`. -/
theorem binomLeTailProb_le_rpow_qaryEntropyBase {s N : ℕ} {δ : ℝ} (hs : 2 ≤ s) (hN : 1 ≤ N)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 - 1 / (s : ℝ)) :
    binomLeTailProb N (1 - 1 / (s : ℝ)) δ ≤
      (s : ℝ) ^ (-(N : ℝ) * (1 - Real.qaryEntropyBase s δ)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hδ_le1 : δ ≤ 1 := hδ1.trans (by linarith [show 0 < 1 / (s : ℝ) by positivity])
  rw [binomLeTailProb_eq_hammingBallVolume_div (by omega) hδ0 hδ_le1]
  have hV := hammingBallVolume_floor_le_rpow_qaryEntropyBase hs hN ⟨hδ0, hδ1⟩
  calc
    (hammingBallVolume s N ⌊δ * N⌋₊ : ℝ) / (s : ℝ) ^ N
        ≤ (s : ℝ) ^ ((N : ℝ) * Real.qaryEntropyBase s δ) / (s : ℝ) ^ N :=
          div_le_div_of_nonneg_right hV (by positivity)
    _ = (s : ℝ) ^ ((N : ℝ) * Real.qaryEntropyBase s δ - (N : ℝ)) := by
          rw [← Real.rpow_natCast (s : ℝ) N, ← Real.rpow_sub hs0]
    _ = (s : ℝ) ^ (-(N : ℝ) * (1 - Real.qaryEntropyBase s δ)) := by ring_nf

/-- **Non-asymptotic entropy upper bound (strict lower tail)**: for `2 ≤ s`, `1 ≤ N`, and
`0 ≤ δ ≤ 1 - 1 / s`, `binomLtTailProb N (1 - 1 / s) δ ≤ s ^ (-N * (1 - H_s(δ)))`. -/
theorem binomLtTailProb_le_rpow_qaryEntropyBase {s N : ℕ} {δ : ℝ} (hs : 2 ≤ s) (hN : 1 ≤ N)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 - 1 / (s : ℝ)) :
    binomLtTailProb N (1 - 1 / (s : ℝ)) δ ≤
      (s : ℝ) ^ (-(N : ℝ) * (1 - Real.qaryEntropyBase s δ)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hp0 : 0 ≤ 1 - 1 / (s : ℝ) := sub_nonneg.mpr ((div_le_one hs0).mpr hs1)
  have hp1 : 1 - 1 / (s : ℝ) ≤ 1 := by linarith [show 0 < 1 / (s : ℝ) by positivity]
  exact (binomLtTailProb_le_binomLeTailProb hp0 hp1 δ).trans
    (binomLeTailProb_le_rpow_qaryEntropyBase hs hN hδ0 hδ1)

/-- **Exponential asymptotics (closed lower tail)**: for `2 ≤ s` and `0 ≤ δ ≤ 1 - 1 / s`,
`(1 / N) * log_s (binomLeTailProb N (1 - 1 / s) δ) → -(1 - H_s(δ))` as `N → ∞`. -/
theorem tendsto_logb_binomLeTailProb_div {s : ℕ} {δ : ℝ} (hs : 2 ≤ s)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 - 1 / (s : ℝ)) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.logb s (binomLeTailProb N (1 - 1 / (s : ℝ)) δ))
      atTop (nhds (-(1 - Real.qaryEntropyBase s δ))) := by
  have hs1 : (1 : ℝ) < s := by exact_mod_cast (by omega : 1 < s)
  have hδ_le1 : δ ≤ 1 := hδ1.trans (by linarith [show 0 < 1 / (s : ℝ) by positivity])
  have hlim : Tendsto (fun N : ℕ ↦ Real.logb s (hammingBallVolume s N ⌊δ * N⌋₊) / N - 1)
      atTop (nhds (-(1 - Real.qaryEntropyBase s δ))) := by
    have h := (tendsto_logb_hammingBallVolume_div hs ⟨hδ0, hδ1⟩).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [show Real.qaryEntropyBase s δ - 1 = -(1 - Real.qaryEntropyBase s δ) by ring] at h
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hV0 : (0 : ℝ) < hammingBallVolume s N ⌊δ * N⌋₊ :=
    Nat.cast_pos.mpr (hammingBallVolume_pos s N _)
  rw [binomLeTailProb_eq_hammingBallVolume_div (by omega) hδ0 hδ_le1,
    Real.logb_div hV0.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one hs1, mul_one]
  field_simp [hN0.ne']

private lemma tendsto_ceil_sub_one_div {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun N : ℕ ↦ ((⌈δ * (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds δ) := by
  have hlo : Tendsto (fun N : ℕ ↦ δ - 1 / (N : ℝ)) atTop (nhds δ) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := δ)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by positivity
    have hceil_pos : 1 ≤ ⌈δ * (N : ℝ)⌉₊ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hδ0 hN0))
    rw [le_div_iff₀ hN0,
      show (δ - 1 / (N : ℝ)) * (N : ℝ) = δ * (N : ℝ) - 1 by field_simp [hN0.ne'],
      Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith [Nat.le_ceil (δ * (N : ℝ))]
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by positivity
    have hceil_pos : 1 ≤ ⌈δ * (N : ℝ)⌉₊ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hδ0 hN0))
    rw [div_le_iff₀ hN0]
    exact (Nat.lt_ceil.mp (Nat.sub_lt hceil_pos Nat.one_pos)).le

private lemma tendsto_logb_succ_div (s : ℕ) :
    Tendsto (fun N : ℕ ↦ Real.logb s ((N : ℝ) + 1) / (N : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have h2 :=
    (Real.tendsto_pow_logb_div_mul_add_atTop (b := (s : ℝ)) (1 : ℝ) (-1) 1 one_ne_zero).comp h1
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N _
  simp only [Function.comp_def, pow_one, one_mul]
  ring

/-- **Exponential asymptotics (strict lower tail)**: for `2 ≤ s` and `0 < δ ≤ 1 - 1 / s`,
`(1 / N) * log_s (binomLtTailProb N (1 - 1 / s) δ) → -(1 - H_s(δ))` as `N → ∞`. -/
theorem tendsto_logb_binomLtTailProb_div {s : ℕ} {δ : ℝ} (hs : 2 ≤ s)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 - 1 / (s : ℝ)) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.logb s (binomLtTailProb N (1 - 1 / (s : ℝ)) δ))
      atTop (nhds (-(1 - Real.qaryEntropyBase s δ))) := by
  have hs1 : (1 : ℝ) < s := by exact_mod_cast (by omega : 1 < s)
  have hδ_le1 : δ ≤ 1 := hδ1.trans (by linarith [show 0 < 1 / (s : ℝ) by positivity])
  have hlo : Tendsto (fun N : ℕ ↦
      Real.qaryEntropyBase s (((⌈δ * (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) / N) - 1 -
        Real.logb s ((N : ℝ) + 1) / (N : ℝ))
      atTop (nhds (-(1 - Real.qaryEntropyBase s δ))) := by
    have h1 := ((Real.qaryEntropyBase_continuous s).continuousAt.tendsto.comp
      (tendsto_ceil_sub_one_div hδ0)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have h2 := h1.sub (tendsto_logb_succ_div s)
    rwa [sub_zero, show Real.qaryEntropyBase s δ - 1 = -(1 - Real.qaryEntropyBase s δ) by ring]
      at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by positivity
    have hceil_le : ⌈δ * (N : ℝ)⌉₊ ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left hN0.le hδ_le1)
    set qN : ℝ := Real.qaryEntropyBase s (((⌈δ * (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) / N)
    have hV : (s : ℝ) ^ ((N : ℝ) * qN) / ((N : ℝ) + 1) ≤
        (hammingBallVolume s N (⌈δ * N⌉₊ - 1) : ℝ) :=
      rpow_qaryEntropyBase_div_le_hammingBallVolume hs hN (Nat.sub_le _ 1 |>.trans hceil_le)
    have hdiv : (s : ℝ) ^ ((N : ℝ) * qN) / ((N : ℝ) + 1) / (s : ℝ) ^ N ≤
        binomLtTailProb N (1 - 1 / (s : ℝ)) δ := by
      rw [binomLtTailProb_eq_hammingBallVolume_div (by omega) hN hδ0 hδ_le1]
      exact div_le_div_of_nonneg_right hV (by positivity)
    have hlog := Real.logb_le_logb_of_le hs1 (by positivity) hdiv
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_div (by positivity) (by positivity),
      Real.logb_rpow (by positivity) hs1.ne', Real.logb_pow,
      Real.logb_self_eq_one hs1, mul_one] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / N by positivity)
    have hsimp : (1 / (N : ℝ)) * ((N : ℝ) * qN - Real.logb s ((N : ℝ) + 1) - (N : ℝ)) =
        qN - 1 - Real.logb s ((N : ℝ) + 1) / (N : ℝ) := by
      field_simp [hN0.ne']; ring
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by positivity
    have hpos : 0 < binomLtTailProb N (1 - 1 / (s : ℝ)) δ := by
      rw [binomLtTailProb_eq_hammingBallVolume_div (by omega) hN hδ0 hδ_le1]
      exact div_pos (Nat.cast_pos.mpr (hammingBallVolume_pos s N _)) (by positivity)
    have hlog := Real.logb_le_logb_of_le hs1 hpos
      (binomLtTailProb_le_rpow_qaryEntropyBase hs hN hδ0.le hδ1)
    rw [Real.logb_rpow (by positivity) hs1.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / N by positivity)
    have hsimp : (1 / (N : ℝ)) * (-(N : ℝ) * (1 - Real.qaryEntropyBase s δ)) =
        -(1 - Real.qaryEntropyBase s δ) := by
      field_simp [hN0.ne']
    linarith

private lemma hammingBallVolume_le_geom_mul_sphere {s N m : ℕ} {δ : ℝ} (hs : 2 ≤ s)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - 1 / (s : ℝ)) (hm : (m : ℝ) ≤ δ * N) :
    (hammingBallVolume s N m : ℝ) ≤
      (1 / (1 - δ / ((1 - δ) * ((s : ℝ) - 1)))) * (hammingSphereVolume s N m : ℝ) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ s by exact_mod_cast hs]
  have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ1 (by linarith [show 0 < 1 / (s : ℝ) by positivity])
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ_lt1
  set r : ℝ := δ / ((1 - δ) * ((s : ℝ) - 1))
  have hr0 : 0 < r := div_pos hδ0 (mul_pos h1mδ hs1)
  have hr1 : r < 1 := by
    rw [div_lt_one (mul_pos h1mδ hs1)]
    have hmul : (s : ℝ) * δ < (s : ℝ) - 1 := by
      have h := mul_lt_mul_of_pos_left hδ1 hs0
      rwa [show (s : ℝ) * (1 - 1 / (s : ℝ)) = (s : ℝ) - 1 by field_simp [hs0.ne']] at h
    linarith
  have hm_lt_N_of_pos : ∀ k < m, k < N := fun k hk ↦ by
    have hk1 : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk
    have hN0 : (0 : ℝ) < N := by nlinarith [show (0 : ℝ) ≤ k by positivity]
    exact_mod_cast (by nlinarith : (k : ℝ) < N)
  have hstep : ∀ k < m,
      (hammingSphereVolume s N k : ℝ) ≤ r * (hammingSphereVolume s N (k + 1) : ℝ) := fun k hk ↦ by
    have hkN : k < N := hm_lt_N_of_pos k hk
    have hch : ((k : ℝ) + 1) * (N.choose (k + 1) : ℝ) = ((N : ℝ) - k) * (N.choose k : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkN.le] using
        congrArg (Nat.cast (R := ℝ)) (show (k + 1) * N.choose (k + 1) = (N - k) * N.choose k by
          linarith [Nat.choose_succ_right_eq N k])
    have hid : ((N : ℝ) - k) * ((s : ℝ) - 1) * (hammingSphereVolume s N k : ℝ) =
        ((k : ℝ) + 1) * (hammingSphereVolume s N (k + 1) : ℝ) := by
      rw [hammingSphereVolume_def, hammingSphereVolume_def]; push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one, pow_succ]
      linear_combination (((s : ℝ) - 1) ^ k * ((s : ℝ) - 1)) * hch.symm
    have hk1_le : (k : ℝ) + 1 ≤ δ * N := (show (k : ℝ) + 1 ≤ m by exact_mod_cast hk).trans hm
    have hNmk_ge : (1 - δ) * N ≤ (N : ℝ) - k := by
      linarith [(show (k : ℝ) ≤ m by exact_mod_cast hk.le).trans hm]
    have hNmk_pos : 0 < (N : ℝ) - k := by
      have : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le k |>.trans_lt hkN)
      nlinarith
    have hratio : ((k : ℝ) + 1) / (((N : ℝ) - k) * ((s : ℝ) - 1)) ≤ r := by
      rw [div_le_iff₀ (mul_pos hNmk_pos hs1)]
      exact hk1_le.trans ((show δ * N = r * ((1 - δ) * N * ((s : ℝ) - 1)) by
        dsimp [r]; field_simp [h1mδ.ne', hs1.ne']).trans_le (by gcongr))
    rw [show (hammingSphereVolume s N k : ℝ) =
        ((k : ℝ) + 1) / (((N : ℝ) - k) * ((s : ℝ) - 1)) * (hammingSphereVolume s N (k + 1) : ℝ) by
      field_simp [hNmk_pos.ne', hs1.ne']; linarith]
    exact mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
  have hpow : ∀ d k, k + d = m →
      (hammingSphereVolume s N k : ℝ) ≤ r ^ d * (hammingSphereVolume s N m : ℝ) := fun d ↦ by
    induction d with
    | zero => intro k hk; simp [show k = m by omega]
    | succ d ih =>
      intro k hk
      exact (hstep k (by omega)).trans ((mul_le_mul_of_nonneg_left (ih (k + 1) (by omega))
        hr0.le).trans_eq (by rw [pow_succ]; ring))
  rw [hammingBallVolume_eq_sum_hammingSphereVolume, Nat.cast_sum]
  calc
    ∑ k ∈ Finset.range (m + 1), (hammingSphereVolume s N k : ℝ)
        ≤ ∑ k ∈ Finset.range (m + 1), r ^ (m - k) * (hammingSphereVolume s N m : ℝ) :=
          Finset.sum_le_sum fun k hk ↦
            hpow (m - k) k (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    _ = (∑ j ∈ Finset.range (m + 1), r ^ j) * (hammingSphereVolume s N m : ℝ) := by
          rw [← Finset.sum_mul]
          exact congrArg (· * _) (Finset.sum_range_reflect (fun j ↦ r ^ j) (m + 1))
    _ ≤ (1 / (1 - r)) * (hammingSphereVolume s N m : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have h1mr : 0 < 1 - r := sub_pos.mpr hr1
          rw [geom_sum_eq hr1.ne,
            show (r ^ (m + 1) - 1) / (r - 1) = (1 - r ^ (m + 1)) / (1 - r) by
              field_simp [h1mr.ne', sub_ne_zero.mpr hr1.ne]; ring]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le (m + 1)]) h1mr.le

private lemma factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hanti : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    simpa [Function.comp_def, Nat.sub_add_cancel hn] using
      Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hanti
  refine hanti.trans_eq ?_
  rw [Real.sqrt_mul (by norm_num) n]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [h2]

private lemma choose_le_stirling {N m : ℕ} (hm0 : 1 ≤ m) (hmn : m < N) :
    (N.choose m : ℝ) ≤
      (Real.exp 1 / (2 * Real.pi)) /
        (Real.sqrt N * Real.sqrt (((m : ℝ) / N) * (1 - (m : ℝ) / N))) /
        (((m : ℝ) / N) ^ m * (1 - (m : ℝ) / N) ^ (N - m)) := by
  have hN1 : 1 ≤ N := hm0.trans hmn.le
  have hN0 : (0 : ℝ) < N := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hNmm_nat : 1 ≤ N - m := Nat.sub_pos_of_lt hmn
  have hNmm : (0 : ℝ) < (N - m : ℕ) := by positivity
  have h1m : 1 - (m : ℝ) / N = ((N - m : ℕ) : ℝ) / N := by
    rw [Nat.cast_sub hmn.le]; field_simp [hN0.ne']
  have hch_eq :
      (N.choose m : ℝ) = (N.factorial : ℝ) / ((m.factorial : ℝ) * ((N - m).factorial : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hmn.le)
    push_cast at h; rw [eq_div_iff (by positivity)]; linarith
  have hbound : (N.choose m : ℝ) ≤
      (Real.exp 1 * Real.sqrt N * ((N : ℝ) / Real.exp 1) ^ N) /
      ((Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
        (Real.sqrt (2 * Real.pi * (N - m : ℕ)) * (((N - m : ℕ) : ℝ) / Real.exp 1) ^ (N - m))) := by
    rw [hch_eq]
    exact div_le_div₀ (by positivity) (factorial_le_stirling_upper hN1) (by positivity)
      (mul_le_mul (Stirling.le_factorial_stirling m) (Stirling.le_factorial_stirling (N - m))
        (by positivity) (by positivity))
  refine hbound.trans_eq ?_
  have hexp_pow : (Real.exp 1) ^ N = (Real.exp 1) ^ m * (Real.exp 1) ^ (N - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn.le]
  have hN_pow : (N : ℝ) ^ N = (N : ℝ) ^ m * (N : ℝ) ^ (N - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn.le]
  have hsqrt_prod :
      Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * (N - m : ℕ)) =
        (2 * Real.pi) * (Real.sqrt N * Real.sqrt N *
          Real.sqrt (((m : ℝ) / N) * (1 - (m : ℝ) / N))) := by
    have hprod_eq : (2 * Real.pi * m) * (2 * Real.pi * (N - m : ℕ)) =
        (2 * Real.pi) ^ 2 * ((N : ℝ) ^ 2 * (((m : ℝ) / N) * (((N - m : ℕ) : ℝ) / N))) := by
      field_simp [hN0.ne']
    rw [← Real.sqrt_mul (by positivity), h1m, hprod_eq,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_sq hN0.le]
    exact congrArg
      (fun x ↦ 2 * Real.pi * (x * Real.sqrt (((m : ℝ) / N) * (((N - m : ℕ) : ℝ) / N))))
      (Real.mul_self_sqrt hN0.le).symm
  rw [h1m, div_pow, div_pow, div_pow, div_pow, div_pow, hexp_pow, hN_pow]
  have hsqrt_rearr :
      Real.sqrt (2 * Real.pi * m) * ((m : ℝ) ^ m / Real.exp 1 ^ m) *
        (Real.sqrt (2 * Real.pi * (N - m : ℕ)) *
          (((N - m : ℕ) : ℝ) ^ (N - m) / Real.exp 1 ^ (N - m))) =
      (Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * (N - m : ℕ))) *
        (((m : ℝ) ^ m / Real.exp 1 ^ m) *
          (((N - m : ℕ) : ℝ) ^ (N - m) / Real.exp 1 ^ (N - m))) := by ring
  rw [hsqrt_rearr, hsqrt_prod, h1m]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp_m : Real.exp 1 ^ m ≠ 0 := by positivity
  have hexp_nm : Real.exp 1 ^ (N - m) ≠ 0 := by positivity
  have hsqrtN : Real.sqrt N ≠ 0 := by positivity
  have hsqrtp : Real.sqrt ((m : ℝ) / N * (((N - m : ℕ) : ℝ) / N)) ≠ 0 := by positivity
  have hm_pow : (m : ℝ) ^ m ≠ 0 := by positivity
  have hnm_pow : ((N - m : ℕ) : ℝ) ^ (N - m) ≠ 0 := by positivity
  have hN_pow_m : (N : ℝ) ^ m ≠ 0 := by positivity
  have hN_pow_nm : (N : ℝ) ^ (N - m) ≠ 0 := by positivity
  field_simp [hpi, hexp_m, hexp_nm, hsqrtN, hsqrtp, hm_pow, hnm_pow, hN_pow_m, hN_pow_nm]

private lemma rpow_qaryEntropyBase_mul_binom_weight' {s N m : ℕ} (hs : 2 ≤ s)
    (hm0 : 0 < m) (hmn : m < N) :
    (s : ℝ) ^ ((N : ℝ) * Real.qaryEntropyBase s ((m : ℝ) / N)) *
      (((m : ℝ) / N) ^ m * (1 - (m : ℝ) / N) ^ (N - m)) = ((s : ℝ) - 1) ^ m := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (hm0.trans hmn)
  have hs0 : (0 : ℝ) < s := by positivity
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ s by exact_mod_cast hs]
  have hp0 : (0 : ℝ) < (m : ℝ) / N := div_pos (by exact_mod_cast hm0) hN0
  have hp1 : (0 : ℝ) < 1 - (m : ℝ) / N := by rw [sub_pos, div_lt_one hN0]; exact_mod_cast hmn
  have hlogs : Real.log (s : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < s))).ne'
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hs0, Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub hmn.le,
    Real.qaryEntropyBase_eq_logb]
  simp only [Real.logb]; field_simp [hlogs, hN0.ne']; ring

/-- **Sharp $N^{-1/2}$ prefactor entropy bound (closed lower tail)**: for `2 ≤ s` and
`0 < δ < 1 - 1 / s`, there exists `C > 0` such that for all `N ≥ 1`,
`binomLeTailProb N (1 - 1 / s) δ ≤ C / √N * s ^ (-N * (1 - H_s(δ)))`. -/
theorem exists_binomLeTailProb_le_div_sqrt_mul_rpow {s : ℕ} {δ : ℝ} (hs : 2 ≤ s)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - 1 / (s : ℝ)) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      binomLeTailProb N (1 - 1 / (s : ℝ)) δ ≤
        C / Real.sqrt N * (s : ℝ) ^ (-(N : ℝ) * (1 - Real.qaryEntropyBase s δ)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ s by exact_mod_cast hs]
  have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ1 (by linarith [show 0 < 1 / (s : ℝ) by positivity])
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ_lt1
  set r : ℝ := δ / ((1 - δ) * ((s : ℝ) - 1))
  have hr1 : r < 1 := by
    rw [div_lt_one (mul_pos h1mδ hs1)]
    have h := mul_lt_mul_of_pos_left hδ1 hs0
    rw [show (s : ℝ) * (1 - 1 / (s : ℝ)) = (s : ℝ) - 1 by field_simp [hs0.ne']] at h
    linarith
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  set C₁ : ℝ := Real.sqrt (2 / δ)
  set C₂ : ℝ := (1 / (1 - r)) * ((Real.exp 1 / (2 * Real.pi)) / Real.sqrt ((δ / 2) * (1 - δ)))
  have hC₁ : 0 < C₁ := Real.sqrt_pos.mpr (by positivity)
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun N hN ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by positivity
  have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  by_cases hsmall : δ * (N : ℝ) < 2
  · have h1_le : 1 ≤ max C₁ C₂ / Real.sqrt N :=
      (one_le_div hsqrtN).mpr ((Real.sqrt_le_sqrt ((le_div_iff₀ hδ0).mpr (by linarith))).trans
        (le_max_left C₁ C₂))
    exact (binomLeTailProb_le_rpow_qaryEntropyBase hs hN hδ0.le hδ1.le).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1_le (by positivity)))
  · push Not at hsmall
    set m : ℕ := ⌊δ * N⌋₊
    have hm_le : (m : ℝ) ≤ δ * N := Nat.floor_le (by positivity)
    have hm_gt : δ * N - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (δ * (N : ℝ))]
    have hm1 : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
    have hmn : m < N := by exact_mod_cast (lt_of_le_of_lt hm_le (by nlinarith) : (m : ℝ) < N)
    have hp_lo : δ / 2 ≤ (m : ℝ) / N := (le_div_iff₀ hN0).mpr (by linarith)
    have hp_hi : (m : ℝ) / N ≤ δ := (div_le_iff₀ hN0).mpr hm_le
    have hsqrt_ge : Real.sqrt ((δ / 2) * (1 - δ)) ≤
        Real.sqrt (((m : ℝ) / N) * (1 - (m : ℝ) / N)) :=
      Real.sqrt_le_sqrt (mul_le_mul hp_lo (by linarith) h1mδ.le (by positivity))
    have hsph_bound : (hammingSphereVolume s N m : ℝ) ≤
        ((Real.exp 1 / (2 * Real.pi)) / Real.sqrt ((δ / 2) * (1 - δ))) / Real.sqrt N *
          (s : ℝ) ^ ((N : ℝ) * Real.qaryEntropyBase s ((m : ℝ) / N)) := by
      rw [hammingSphereVolume_def]; push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      have hst := choose_le_stirling hm1 hmn
      have hwt := rpow_qaryEntropyBase_mul_binom_weight' hs (by omega) hmn
      have hp_pos : 0 < (m : ℝ) / N := by positivity
      have h1mp_pos : 0 < 1 - (m : ℝ) / N := by linarith
      set wt : ℝ := ((m : ℝ) / N) ^ m * (1 - (m : ℝ) / N) ^ (N - m)
      have hwt_pos : 0 < wt := by dsimp [wt]; positivity
      have hstep1 : (N.choose m : ℝ) * ((s : ℝ) - 1) ^ m ≤
          (Real.exp 1 / (2 * Real.pi)) /
            (Real.sqrt N * Real.sqrt (((m : ℝ) / N) * (1 - (m : ℝ) / N))) *
            (s : ℝ) ^ ((N : ℝ) * Real.qaryEntropyBase s ((m : ℝ) / N)) :=
        (mul_le_mul_of_nonneg_right hst (by positivity : 0 ≤ ((s : ℝ) - 1) ^ m)).trans_eq
          (by rw [← hwt, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hwt_pos.ne'])
      refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [div_div (Real.exp 1 / (2 * Real.pi)),
        mul_comm (Real.sqrt ((δ / 2) * (1 - δ))) (Real.sqrt N)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hsqrt_ge hsqrtN.le)
    have hent_le : Real.qaryEntropyBase s ((m : ℝ) / N) ≤ Real.qaryEntropyBase s δ :=
      (Real.qaryEntropyBase_strictMonoOn hs).monotoneOn
        ⟨by positivity, hp_hi.trans hδ1.le⟩ ⟨hδ0.le, hδ1.le⟩ hp_hi
    have hrpow_le : (s : ℝ) ^ ((N : ℝ) * Real.qaryEntropyBase s ((m : ℝ) / N)) ≤
        (s : ℝ) ^ ((N : ℝ) * Real.qaryEntropyBase s δ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ s))
        (mul_le_mul_of_nonneg_left hent_le hN0.le)
    rw [binomLeTailProb_eq_hammingBallVolume_div (by omega) hδ0.le hδ_lt1.le]
    calc
      (hammingBallVolume s N m : ℝ) / (s : ℝ) ^ N
          ≤ ((1 / (1 - r)) * (hammingSphereVolume s N m : ℝ)) / (s : ℝ) ^ N :=
            div_le_div_of_nonneg_right (hammingBallVolume_le_geom_mul_sphere hs hδ0 hδ1 hm_le)
              (by positivity)
      _ ≤ ((1 / (1 - r)) *
            (((Real.exp 1 / (2 * Real.pi)) / Real.sqrt ((δ / 2) * (1 - δ))) / Real.sqrt N *
              (s : ℝ) ^ ((N : ℝ) * Real.qaryEntropyBase s ((m : ℝ) / N)))) / (s : ℝ) ^ N := by
            gcongr
      _ ≤ ((1 / (1 - r)) *
            (((Real.exp 1 / (2 * Real.pi)) / Real.sqrt ((δ / 2) * (1 - δ))) / Real.sqrt N *
              (s : ℝ) ^ ((N : ℝ) * Real.qaryEntropyBase s δ))) / (s : ℝ) ^ N := by
            gcongr
      _ = C₂ / Real.sqrt N * ((s : ℝ) ^ ((N : ℝ) * Real.qaryEntropyBase s δ) / (s : ℝ) ^ N) := by
            dsimp [C₂]; ring
      _ = C₂ / Real.sqrt N * (s : ℝ) ^ (-(N : ℝ) * (1 - Real.qaryEntropyBase s δ)) := by
            congr 1; rw [← Real.rpow_natCast (s : ℝ) N, ← Real.rpow_sub hs0]; ring_nf
      _ ≤ max C₁ C₂ / Real.sqrt N * (s : ℝ) ^ (-(N : ℝ) * (1 - Real.qaryEntropyBase s δ)) := by
            gcongr; exact le_max_right C₁ C₂

/-- **Sharp $N^{-1/2}$ prefactor entropy bound (strict lower tail)**: for `2 ≤ s` and
`0 < δ < 1 - 1 / s`, there exists `C > 0` such that for all `N ≥ 1`,
`binomLtTailProb N (1 - 1 / s) δ ≤ C / √N * s ^ (-N * (1 - H_s(δ)))`. -/
theorem exists_binomLtTailProb_le_div_sqrt_mul_rpow {s : ℕ} {δ : ℝ} (hs : 2 ≤ s)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - 1 / (s : ℝ)) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      binomLtTailProb N (1 - 1 / (s : ℝ)) δ ≤
        C / Real.sqrt N * (s : ℝ) ^ (-(N : ℝ) * (1 - Real.qaryEntropyBase s δ)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hp0 : 0 ≤ 1 - 1 / (s : ℝ) := sub_nonneg.mpr ((div_le_one hs0).mpr hs1)
  have hp1 : 1 - 1 / (s : ℝ) ≤ 1 := by linarith [show 0 < 1 / (s : ℝ) by positivity]
  obtain ⟨C, hC, hbound⟩ := exists_binomLeTailProb_le_div_sqrt_mul_rpow hs hδ0 hδ1
  exact ⟨C, hC, fun N hN ↦ (binomLtTailProb_le_binomLeTailProb hp0 hp1 δ).trans (hbound N hN)⟩

end BinomialTail

end TauCeti
