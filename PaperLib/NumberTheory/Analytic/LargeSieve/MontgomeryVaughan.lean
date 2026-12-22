module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic

import PaperLib.NumberTheory.Analytic.HilbertInequality
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Periodic Hilbert Inequalities and the Sharp Montgomery–Vaughan Large Sieve

Formalizes the periodic cotangent and cosecant Hilbert kernels, Preissmann's cotangent $L^2$
inequality with sharp constant $\eta^{-2}$, the doubled-index cosecant Hilbert inequality with sharp
constant $\delta^{-1}$, the sharp $(N + \delta^{-1})$ dual and primal Montgomery–Vaughan additive
large sieve inequalities, the $(N + Q^2)$ Farey large sieve, and the prime-modulus residue-variance
sieve.

## Main declarations

- `LargeSieve.three_mul_cot_sq_add_one_le`: elementary bound $3\cot^2 t + 1 \le 3 t^{-2}$ on
  $(0, \pi / 2]$.
- `LargeSieve.cotKernel`, `LargeSieve.cotOp`, `LargeSieve.cotComplexOp`: periodic cotangent
  Hilbert kernel and real/complex operators.
- `LargeSieve.sum_erase_three_mul_cotKernel_sq_add_one_le`, `LargeSieve.sum_cotOp_sq_le`,
  `LargeSieve.sum_norm_cotComplexOp_sq_le`: cotangent row bound and $\eta^{-2}$ operator bounds.
- `LargeSieve.cscKernel`, `LargeSieve.norm_sum_cscKernel_complex_le`,
  `LargeSieve.norm_sum_cscKernel_complex_conj_le`: periodic cosecant Hilbert kernel and sharp
  $\delta^{-1}$ periodic Hilbert inequalities.
- `LargeSieve.dual_additive_large_sieve_mv`, `LargeSieve.additive_large_sieve_mv`,
  `LargeSieve.farey_large_sieve_mv`: sharp $(N + \delta^{-1})$ dual and primal additive large sieve
  and $(N + Q^2)$ Farey rational large sieve.
- `LargeSieve.residueCountInt`, `LargeSieve.residueCountNat`,
  `LargeSieve.prime_residue_variance_large_sieve_int`,
  `LargeSieve.prime_residue_variance_large_sieve`: modular residue counts and prime-modulus
  residue-variance sieve.
- `LargeSieve.cscKernel_half_fin_two`, `LargeSieve.exists_not_dual_additive_large_sieve_mv`,
  `LargeSieve.exists_not_additive_large_sieve_mv`: concrete non-vacuity and sharpness witnesses.

## References

* Norbert Hegyvári, *Covering shrinking polynomials by quasi progressions*, arXiv:2302.00408
  (2023) (source licensed under CC0 1.0).
-/

public section

open scoped Finset

namespace LargeSieve

/-! ### Elementary Cotangent Bound -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf' : ∀ t ≥ 0, 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hderiv x).deriv]; exact hf' x (interior_subset hx)
  exact hf0 ▸ hmono (Set.mem_Ici.mpr le_rfl) ht ht

private lemma taylor7_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  have hcos_le : ∀ x ≥ 0, Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := fun x hx ↦ by
    have h0 := nonneg_of_hasDerivAt_nonneg (f := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
      (f' := fun s ↦ -s + s ^ 3 / 6 + Real.sin s) (by ring_nf; simp)
      (fun s ↦ by
        have hd := (((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
        convert hd using 1; ring)
      (fun s hs ↦ by linarith [Real.sin_ge_sub_cube hs]) hx
    linarith
  have hsin_le : ∀ x ≥ 0, Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := fun x hx ↦ by
    have h0 := nonneg_of_hasDerivAt_nonneg (f := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s)
      (f' := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) (by ring_nf; simp)
      (fun s ↦ by
        have hd := (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)
        convert hd using 1
        · ext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
        · norm_num; ring)
      (fun s hs ↦ by linarith [hcos_le s hs]) hx
    linarith
  have hle_cos : ∀ x ≥ 0, 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := fun x hx ↦ by
    have h0 := nonneg_of_hasDerivAt_nonneg
      (f := fun s ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
      (f' := fun s ↦ -Real.sin s + (s - s ^ 3 / 6 + s ^ 5 / 120)) (by ring_nf; simp)
      (fun s ↦ by
        have hd := (Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s 1).sub
          ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
          ((hasDerivAt_pow 6 s).div_const 720))
        convert hd using 1; ring)
      (fun s hs ↦ by linarith [hsin_le s hs]) hx
    linarith
  have h0 := nonneg_of_hasDerivAt_nonneg
    (f := fun s ↦ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
    (f' := fun s ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) (by ring_nf; simp)
    (fun s ↦ by
      have hd := (Real.hasDerivAt_sin s).sub ((((hasDerivAt_id s).sub
        ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5 s).div_const 120)).sub
        ((hasDerivAt_pow 7 s).div_const 5040))
      convert hd using 1
      · ext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
      · norm_num; ring)
    (fun s hs ↦ by linarith [hle_cos s hs]) ht
  linarith

/-- Elementary cotangent bound: $3\cot^2 t + 1 \le 3 t^{-2}$ for all $t \in (0, \pi / 2]$. -/
theorem three_mul_cot_sq_add_one_le {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi / 2) :
    3 * (Real.cos t / Real.sin t) ^ 2 + 1 ≤ 3 / t ^ 2 := by
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht0 (htpi.trans_lt (half_lt_self Real.pi_pos))
  set u : ℝ := t ^ 2
  have hu0 : 0 ≤ u := sq_nonneg t
  have hu_le : u ≤ 5 / 2 := by
    have ht_lt : t ≤ 1575 / 1000 := htpi.trans (by linarith [Real.pi_lt_d2])
    nlinarith
  set q : ℝ := 1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ 1 - u / 6 := by linarith
    have h2 : 0 ≤ u ^ 2 * (1 / 120 - u / 5040) := mul_nonneg (sq_nonneg u) (by linarith)
    linarith [show q = (1 - u / 6) + u ^ 2 * (1 / 120 - u / 5040) by dsimp [q]; ring]
  have hp_le : t * q ≤ Real.sin t := by
    have h := taylor7_le_sin ht0.le
    rwa [show t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 = t * q by dsimp [q, u]; ring] at h
  have hpoly : 3 ≤ (3 + 2 * u) * q ^ 2 := by
    set w : ℝ := 5 / 2 - u
    have hw0 : 0 ≤ w := by dsimp [w]; linarith
    have hid : (3 + 2 * u) * q ^ 2 - 3 =
        u * ((281 / 4032 + 1063 / 5040 * w + 65 / 1008 * w ^ 2) +
          u ^ 2 * (5 / 336 - 599 / 100800 * u) +
          u ^ 4 * (79 / 302400 - 11 / 1693440 * u) + u ^ 6 / 12700800) := by
      dsimp [q, w]; ring
    have ha : 0 ≤ 281 / 4032 + 1063 / 5040 * w + 65 / 1008 * w ^ 2 := by positivity
    have hb : 0 ≤ u ^ 2 * (5 / 336 - 599 / 100800 * u) := mul_nonneg (sq_nonneg u) (by linarith)
    have hc : 0 ≤ u ^ 4 * (79 / 302400 - 11 / 1693440 * u) :=
      mul_nonneg (pow_nonneg hu0 4) (by linarith)
    have hd : 0 ≤ u ^ 6 / 12700800 := by positivity
    linarith [mul_nonneg hu0 (show 0 ≤ (281 / 4032 + 1063 / 5040 * w + 65 / 1008 * w ^ 2) +
      u ^ 2 * (5 / 336 - 599 / 100800 * u) + u ^ 4 * (79 / 302400 - 11 / 1693440 * u) +
      u ^ 6 / 12700800 by linarith)]
  have hp_sq_le : (t * q) ^ 2 ≤ Real.sin t ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg ht0.le hq0) hp_le 2
  have hmain : 3 * t ^ 2 ≤ Real.sin t ^ 2 * (3 + 2 * t ^ 2) := by
    have h1 : 3 * t ^ 2 ≤ (t * q) ^ 2 * (3 + 2 * t ^ 2) := by
      rw [show (t * q) ^ 2 * (3 + 2 * t ^ 2) = t ^ 2 * ((3 + 2 * u) * q ^ 2) by dsimp [u]; ring]
      nlinarith [sq_nonneg t]
    exact h1.trans (mul_le_mul_of_nonneg_right hp_sq_le (by positivity))
  have hsin_sq_pos : 0 < Real.sin t ^ 2 := sq_pos_of_pos hsin_pos
  have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
  rw [div_pow, show 3 / u = 3 / t ^ 2 from rfl, ← mul_div_assoc, div_add_one hsin_sq_pos.ne',
    div_le_div_iff₀ hsin_sq_pos ht_sq_pos]
  nlinarith [Real.cos_sq_add_sin_sq t]

/-! ### Cotangent Kernel, Preissmann's Identity, and Periodic Cotangent Hilbert Bounds -/

/-- The periodic cotangent kernel $\cot(\pi(\theta_m - \theta_n))$ for $m \ne n$ (with
$\sin(\pi(\theta_m - \theta_n)) \ne 0$, guarded to $0$ otherwise). -/
noncomputable def cotKernel {ι : Type*} (θ : ι → ℝ) (m n : ι) : ℝ := by
  classical exact if m = n then 0 else
    Real.cos (Real.pi * (θ m - θ n)) / Real.sin (Real.pi * (θ m - θ n))

/-- Definitional expansion of `LargeSieve.cotKernel`. -/
theorem cotKernel_def {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) (m n : ι) :
    cotKernel θ m n = if m = n then 0 else
      Real.cos (Real.pi * (θ m - θ n)) / Real.sin (Real.pi * (θ m - θ n)) := by
  classical by_cases h : m = n <;> simp [cotKernel, h]

/-- On the diagonal $m = m$, `LargeSieve.cotKernel` vanishes. -/
@[simp, grind =]
theorem cotKernel_self {ι : Type*} (θ : ι → ℝ) (m : ι) : cotKernel θ m m = 0 := by
  classical simp [cotKernel]

/-- Off the diagonal $m \ne n$, `LargeSieve.cotKernel θ m n` equals
$\cos(\pi(\theta_m - \theta_n)) / \sin(\pi(\theta_m - \theta_n))$. -/
theorem cotKernel_of_ne {ι : Type*} (θ : ι → ℝ) {m n : ι} (h : m ≠ n) :
    cotKernel θ m n = Real.cos (Real.pi * (θ m - θ n)) / Real.sin (Real.pi * (θ m - θ n)) := by
  classical simp [cotKernel, h]

/-- Skew-symmetry $K_{\cot}(\bm{\theta}; n, m) = -K_{\cot}(\bm{\theta}; m, n)$ of
`LargeSieve.cotKernel`. -/
theorem cotKernel_swap {ι : Type*} (θ : ι → ℝ) (m n : ι) :
    cotKernel θ n m = -cotKernel θ m n := by
  by_cases h : m = n
  · subst h; simp
  · rw [cotKernel_of_ne θ (Ne.symm h), cotKernel_of_ne θ h,
      show Real.pi * (θ n - θ m) = -(Real.pi * (θ m - θ n)) by ring, Real.cos_neg, Real.sin_neg,
      div_neg]

/-- Negating the frequency family negates `LargeSieve.cotKernel`. -/
theorem cotKernel_neg {ι : Type*} (θ : ι → ℝ) (m n : ι) :
    cotKernel (-θ) m n = -cotKernel θ m n := by
  by_cases h : m = n
  · subst h; simp
  · rw [cotKernel_of_ne (-θ) h, cotKernel_of_ne θ h, Pi.neg_apply, Pi.neg_apply,
      show Real.pi * (-θ m - -θ n) = -(Real.pi * (θ m - θ n)) by ring, Real.cos_neg, Real.sin_neg,
      div_neg]

/-- Under $\eta$-well-spacing modulo $1$ with $\eta > 0$, $\sin(\pi(\theta_m - \theta_n)) \ne 0$
for all distinct $m \ne n$. -/
theorem sin_pi_sub_ne_zero_of_isWellSpacedModOne {ι : Type*} {η : ℝ} (hη : 0 < η)
    {θ : ι → ℝ} (hθ : IsWellSpacedModOne η θ) {m n : ι} (hmn : m ≠ n) :
    Real.sin (Real.pi * (θ m - θ n)) ≠ 0 := by
  have hdist_pos : 0 < Real.distInt (θ m - θ n) := hη.trans_le ((isWellSpacedModOne_iff.mp hθ) hmn)
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (θ m - θ n)
  set d : ℝ := θ m - θ n - k
  have hd_abs : |d| = Real.distInt (θ m - θ n) := hk.symm
  have hd_pos : 0 < |d| := hd_abs ▸ hdist_pos
  have hd_half : |d| ≤ 1 / 2 := hd_abs ▸ Real.distInt_le_half _
  have hsin_abs : Real.sin (Real.pi * |d|) = |Real.sin (Real.pi * d)| := by
    have hnn : 0 ≤ Real.sin (Real.pi * |d|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rcases le_or_gt 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0, abs_of_nonneg (by rwa [abs_of_nonneg hd0] at hnn)]
    · have hneg : Real.sin (Real.pi * d) = -Real.sin (Real.pi * |d|) := by
        rw [abs_of_neg hd0, ← Real.sin_neg]; ring_nf
      rw [hneg, abs_neg, abs_of_nonneg hnn]
  have hsin_pi_d : Real.sin (Real.pi * |d|) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hd_pos)
      (by nlinarith [Real.pi_pos])).ne'
  have hshift : Real.sin (Real.pi * (θ m - θ n)) = (-1 : ℝ) ^ k * Real.sin (Real.pi * d) := by
    rw [show Real.pi * (θ m - θ n) = Real.pi * d + k * Real.pi by dsimp [d]; ring,
      Real.sin_add_int_mul_pi]
  have hsin_d : Real.sin (Real.pi * d) ≠ 0 := fun h0 ↦
    hsin_pi_d (by rw [hsin_abs, h0, abs_zero])
  rw [hshift]
  exact mul_ne_zero (zpow_ne_zero k (by norm_num)) hsin_d

/-- The real periodic cotangent Hilbert operator
$(T_{\cot, \bm{\theta}} u)_m = \sum_n K_{\cot}(\bm{\theta}; m, n)\,u_n$. -/
noncomputable def cotOp {ι : Type*} [Fintype ι] (θ u : ι → ℝ) (m : ι) : ℝ :=
  ∑ n : ι, cotKernel θ m n * u n

/-- Definitional equality for `LargeSieve.cotOp`. -/
theorem cotOp_def {ι : Type*} [Fintype ι] (θ u : ι → ℝ) (m : ι) :
    cotOp θ u m = ∑ n : ι, cotKernel θ m n * u n := by rfl

/-- At the zero sequence, `LargeSieve.cotOp` vanishes. -/
@[simp, grind =]
theorem cotOp_zero {ι : Type*} [Fintype ι] (θ : ι → ℝ) (m : ι) : cotOp θ 0 m = 0 := by
  simp [cotOp_def]

/-- Additivity of `LargeSieve.cotOp`. -/
theorem cotOp_add {ι : Type*} [Fintype ι] (θ u v : ι → ℝ) (m : ι) :
    cotOp θ (u + v) m = cotOp θ u m + cotOp θ v m := by
  simp only [cotOp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `LargeSieve.cotOp`. -/
theorem cotOp_smul {ι : Type*} [Fintype ι] (θ : ι → ℝ) (c : ℝ) (u : ι → ℝ) (m : ι) :
    cotOp θ (c • u) m = c * cotOp θ u m := by
  simp only [cotOp_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- The complex periodic cotangent Hilbert operator
$(T_{\cot, \bm{\theta}} z)_m = \sum_n K_{\cot}(\bm{\theta}; m, n)\,z_n$. -/
noncomputable def cotComplexOp {ι : Type*} [Fintype ι] (θ : ι → ℝ) (z : ι → ℂ) (m : ι) : ℂ :=
  ∑ n : ι, (cotKernel θ m n : ℂ) * z n

/-- Definitional equality for `LargeSieve.cotComplexOp`. -/
theorem cotComplexOp_def {ι : Type*} [Fintype ι] (θ : ι → ℝ) (z : ι → ℂ) (m : ι) :
    cotComplexOp θ z m = ∑ n : ι, (cotKernel θ m n : ℂ) * z n := by rfl

/-- At the zero sequence, `LargeSieve.cotComplexOp` vanishes. -/
@[simp, grind =]
theorem cotComplexOp_zero {ι : Type*} [Fintype ι] (θ : ι → ℝ) (m : ι) :
    cotComplexOp θ 0 m = 0 := by simp [cotComplexOp_def]

/-- Additivity of `LargeSieve.cotComplexOp`. -/
theorem cotComplexOp_add {ι : Type*} [Fintype ι] (θ : ι → ℝ) (z w : ι → ℂ) (m : ι) :
    cotComplexOp θ (z + w) m = cotComplexOp θ z m + cotComplexOp θ w m := by
  simp only [cotComplexOp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `LargeSieve.cotComplexOp`. -/
theorem cotComplexOp_smul {ι : Type*} [Fintype ι] (θ : ι → ℝ) (c : ℂ) (z : ι → ℂ) (m : ι) :
    cotComplexOp θ (c • z) m = c * cotComplexOp θ z m := by
  simp only [cotComplexOp_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- Real part of `LargeSieve.cotComplexOp` in terms of `LargeSieve.cotOp`. -/
theorem re_cotComplexOp {ι : Type*} [Fintype ι] (θ : ι → ℝ) (z : ι → ℂ) (m : ι) :
    (cotComplexOp θ z m).re = cotOp θ (fun n ↦ (z n).re) m := by
  simp [cotComplexOp_def, cotOp_def]

/-- Imaginary part of `LargeSieve.cotComplexOp` in terms of `LargeSieve.cotOp`. -/
theorem im_cotComplexOp {ι : Type*} [Fintype ι] (θ : ι → ℝ) (z : ι → ℂ) (m : ι) :
    (cotComplexOp θ z m).im = cotOp θ (fun n ↦ (z n).im) m := by
  simp [cotComplexOp_def, cotOp_def]

/-- **Periodic cotangent row bound**: for any $\eta$-well-spaced family $\bm{\theta}$ modulo $1$
($\eta > 0$) and any index $n$,
$\sum_{m \ne n} (3 K_{\cot}(\bm{\theta}; m, n)^2 + 1) \le \eta^{-2}$. -/
theorem sum_erase_three_mul_cotKernel_sq_add_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {η : ℝ} (hη : 0 < η) {θ : ι → ℝ} (hθ : IsWellSpacedModOne η θ) (n : ι) :
    ∑ m ∈ Finset.univ.erase n, (3 * cotKernel θ m n ^ 2 + 1) ≤ 1 / η ^ 2 := by
  let d : ι → ℝ := fun m ↦ Int.fract (θ m - θ n + 1 / 2) - 1 / 2
  have hd_n : d n = 0 := by
    dsimp [d]; rw [sub_self, zero_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩, sub_self]
  have hd_eq : ∀ m : ι, d m = θ m - θ n - (⌊θ m - θ n + 1 / 2⌋ : ℤ) := fun m ↦ by
    dsimp [d]; rw [← Int.self_sub_floor]; ring
  have hd_spaced : AnalyticNumberTheory.IsWellSpaced d η := by
    refine ⟨hη, fun m₁ m₂ hm ↦ ?_⟩
    have hdiff : d m₁ - d m₂ =
        θ m₁ - θ m₂ - ((⌊θ m₁ - θ n + 1 / 2⌋ - ⌊θ m₂ - θ n + 1 / 2⌋ : ℤ) : ℝ) := by
      rw [hd_eq m₁, hd_eq m₂]; push_cast; ring
    dsimp only; rw [hdiff]
    exact ((isWellSpacedModOne_iff.mp hθ) hm).trans (Real.distInt_le_abs_sub_int _ _)
  have hterm_le : ∀ m ∈ Finset.univ.erase n,
      3 * cotKernel θ m n ^ 2 + 1 ≤
        (3 / Real.pi ^ 2) * AnalyticNumberTheory.hilbertKernel d m n ^ 2 := by
    intro m hm
    have hmn : m ≠ n := Finset.ne_of_mem_erase hm
    have hd_abs_ge : η ≤ |d m| := by simpa [hd_n] using hd_spaced.le_abs_sub hmn
    have hd_abs_pos : 0 < |d m| := hη.trans_le hd_abs_ge
    have hd_abs_le : |d m| ≤ 1 / 2 := by
      have h0 : 0 ≤ Int.fract (θ m - θ n + 1 / 2) := Int.fract_nonneg _
      have h1 : Int.fract (θ m - θ n + 1 / 2) < 1 := Int.fract_lt_one _
      dsimp [d]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hcot_sq : cotKernel θ m n ^ 2 =
        (Real.cos (Real.pi * |d m|) / Real.sin (Real.pi * |d m|)) ^ 2 := by
      let k : ℤ := ⌊θ m - θ n + 1 / 2⌋
      have hpi : Real.pi * (θ m - θ n) = Real.pi * d m + (k : ℤ) * Real.pi := by
        rw [hd_eq m]; ring
      rw [cotKernel_of_ne θ hmn, hpi, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi,
        mul_div_mul_left _ _ (zpow_ne_zero k (by norm_num))]
      rcases le_or_gt 0 (d m) with hd0 | hd0
      · rw [abs_of_nonneg hd0]
      · rw [abs_of_neg hd0, mul_neg, Real.cos_neg, Real.sin_neg, div_neg, neg_sq]
    have htrig := three_mul_cot_sq_add_one_le (mul_pos Real.pi_pos hd_abs_pos)
      (by nlinarith [Real.pi_pos])
    rw [hcot_sq]
    refine htrig.trans_eq ?_
    rw [AnalyticNumberTheory.hilbertKernel_of_ne d hmn, hd_n, sub_zero, inv_pow, ← sq_abs (d m)]
    field_simp [Real.pi_ne_zero, hd_abs_pos.ne']
  have hsum_le : ∑ m ∈ Finset.univ.erase n, (3 * cotKernel θ m n ^ 2 + 1) ≤
      (3 / Real.pi ^ 2) * AnalyticNumberTheory.hilbertRowSqSum d n := by
    calc ∑ m ∈ Finset.univ.erase n, (3 * cotKernel θ m n ^ 2 + 1)
        ≤ ∑ m ∈ Finset.univ.erase n,
            (3 / Real.pi ^ 2) * AnalyticNumberTheory.hilbertKernel d m n ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = (3 / Real.pi ^ 2) *
            ∑ m ∈ Finset.univ.erase n, AnalyticNumberTheory.hilbertKernel d m n ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (3 / Real.pi ^ 2) * AnalyticNumberTheory.hilbertRowSqSum d n := by
          congr 1; rw [AnalyticNumberTheory.hilbertRowSqSum_def,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
            AnalyticNumberTheory.hilbertKernel_self, zero_pow two_ne_zero, zero_add]
  have hbasel := AnalyticNumberTheory.hilbertRowSqSum_le hd_spaced n
  calc ∑ m ∈ Finset.univ.erase n, (3 * cotKernel θ m n ^ 2 + 1)
      ≤ (3 / Real.pi ^ 2) * AnalyticNumberTheory.hilbertRowSqSum d n := hsum_le
    _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * η ^ 2)) :=
        mul_le_mul_of_nonneg_left hbasel (by positivity)
    _ = 1 / η ^ 2 := by field_simp [Real.pi_ne_zero, hη.ne']

private lemma cotKernel_mul_cotKernel {ι : Type*} {θ : ι → ℝ}
    (hsin : ∀ ⦃a b : ι⦄, a ≠ b → Real.sin (Real.pi * (θ a - θ b)) ≠ 0) (m n k : ι) :
    cotKernel θ m n * cotKernel θ m k =
      (by classical exact if n = k then cotKernel θ m n ^ 2 else 0) +
        cotKernel θ n k * (cotKernel θ m n - cotKernel θ m k) +
        (by classical exact if m = n then cotKernel θ n k ^ 2 else 0) +
        (by classical exact if m = k then cotKernel θ n k ^ 2 else 0) -
        (by classical exact if m ≠ n ∧ m ≠ k ∧ n ≠ k then (1 : ℝ) else 0) := by
  classical
  by_cases hnk : n = k
  · subst hnk; simp [sq]
  · simp only [hnk, ↓reduceIte, zero_add]
    by_cases hmn : m = n
    · subst hmn; simp [hnk, sq]
    · by_cases hmk : m = k
      · subst hmk
        rw [cotKernel_self, mul_zero, sub_zero, ite_eq_right hmn, ite_eq_left rfl,
          ite_eq_right (fun h ↦ h.2.1 rfl), add_zero, sub_zero, cotKernel_swap θ m n]
        ring
      · simp only [hmn, ↓reduceIte, hmk, ne_eq, not_false_eq_true, hnk, and_self, add_zero]
        rw [cotKernel_of_ne θ hmn, cotKernel_of_ne θ hmk, cotKernel_of_ne θ hnk]
        set a : ℝ := Real.pi * (θ m - θ n)
        set b : ℝ := Real.pi * (θ m - θ k)
        have ha : Real.sin a ≠ 0 := hsin hmn
        have hb : Real.sin b ≠ 0 := hsin hmk
        have hba : Real.sin (b - a) ≠ 0 := by
          rw [show b - a = Real.pi * (θ n - θ k) by dsimp [a, b]; ring]
          exact hsin hnk
        rw [show Real.pi * (θ n - θ k) = b - a by dsimp [a, b]; ring]
        field_simp [ha, hb, hba]
        rw [Real.cos_sub, Real.sin_sub]
        ring

private lemma cotOp_preissmann_ineq {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 < η)
    {θ : ι → ℝ} (hθ : IsWellSpacedModOne η θ) (u : ι → ℝ) :
    ∑ m : ι, cotOp θ u m ^ 2 -
        2 * ∑ n : ι, (∑ m : ι, cotKernel θ m n) * u n * cotOp θ u n ≤
      (1 / η ^ 2) * ∑ n : ι, u n ^ 2 := by
  classical
  have hsin : ∀ ⦃a b : ι⦄, a ≠ b → Real.sin (Real.pi * (θ a - θ b)) ≠ 0 :=
    fun _ _ hab ↦ sin_pi_sub_ne_zero_of_isWellSpacedModOne hη hθ hab
  let R : ι → ℝ := fun n ↦ ∑ m : ι, cotKernel θ m n
  let S : ι → ℝ := fun n ↦ ∑ m : ι, cotKernel θ m n ^ 2
  have hlhs : ∑ m : ι, cotOp θ u m ^ 2 =
      ∑ m : ι, ∑ n : ι, ∑ k : ι, (cotKernel θ m n * cotKernel θ m k) * (u n * u k) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      simp only [cotOp_def, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      (if n = k then cotKernel θ m n ^ 2 else 0) * (u n * u k) =
      ∑ n : ι, S n * u n ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, S,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      (cotKernel θ n k * (cotKernel θ m n - cotKernel θ m k)) * (u n * u k) =
      2 * ∑ n : ι, R n * u n * cotOp θ u n := by
    have hsplit : ∀ m n k : ι,
        (cotKernel θ n k * (cotKernel θ m n - cotKernel θ m k)) * (u n * u k) =
          cotKernel θ m n * (cotKernel θ n k * u k * u n) -
            cotKernel θ m k * (cotKernel θ n k * u n * u k) := fun _ _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have ha : ∑ m : ι, ∑ n : ι, ∑ k : ι, cotKernel θ m n * (cotKernel θ n k * u k * u n) =
        ∑ n : ι, R n * u n * cotOp θ u n := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← cotOp_def]; dsimp [R]; ring
    have hb : ∑ m : ι, ∑ n : ι, ∑ k : ι, cotKernel θ m k * (cotKernel θ n k * u n * u k) =
        -(∑ k : ι, R k * u k * cotOp θ u k) := by
      have heq : ∀ m n k : ι, cotKernel θ m k * (cotKernel θ n k * u n * u k) =
          -(u k * (cotKernel θ m k * (cotKernel θ k n * u n))) := fun m n k ↦ by
        rw [cotKernel_swap θ n k]; ring
      simp_rw [heq, Finset.sum_neg_distrib]; congr 1
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← cotOp_def]; dsimp [R]; ring
    rw [ha, hb]; ring
  have h3 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      (if m = n then cotKernel θ n k ^ 2 else 0) * (u n * u k) =
      ∑ n : ι, ∑ k : ι, cotKernel θ n k ^ 2 * (u n * u k) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (by simp)
  have h4 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      (if m = k then cotKernel θ n k ^ 2 else 0) * (u n * u k) =
      ∑ n : ι, ∑ k : ι, cotKernel θ n k ^ 2 * (u n * u k) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (by simp)
  have hdiff : ∑ n : ι, ∑ k : ι, cotKernel θ n k ^ 2 * (u n - u k) ^ 2 =
      2 * ∑ n : ι, S n * u n ^ 2 - 2 * ∑ n : ι, ∑ k : ι, cotKernel θ n k ^ 2 * (u n * u k) := by
    have hsq_swap : ∀ n k : ι, cotKernel θ n k ^ 2 = cotKernel θ k n ^ 2 := fun n k ↦ by
      rw [cotKernel_swap θ k n, neg_sq]
    have hs : ∑ n : ι, ∑ k : ι, cotKernel θ n k ^ 2 * u n ^ 2 = ∑ n : ι, S n * u n ^ 2 :=
      Finset.sum_congr rfl fun n _ ↦ by
        simp_rw [← Finset.sum_mul]; dsimp [S]; simp_rw [hsq_swap n]
    have hexp : ∀ n k : ι, cotKernel θ n k ^ 2 * (u n - u k) ^ 2 =
        cotKernel θ n k ^ 2 * u n ^ 2 + cotKernel θ k n ^ 2 * u k ^ 2 -
          2 * (cotKernel θ n k ^ 2 * (u n * u k)) := fun n k ↦ by rw [hsq_swap n k]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hs, Finset.sum_comm, hs]; ring
  have h5_le : -(∑ m : ι, ∑ n : ι, ∑ k : ι,
      (if m ≠ n ∧ m ≠ k ∧ n ≠ k then (1 : ℝ) else 0) * (u n * u k)) ≤
      ∑ n : ι, ((Finset.univ.erase n).card : ℝ) * u n ^ 2 := by
    have hinner : ∑ m : ι, ∑ n : ι, ∑ k : ι,
        (if m ≠ n ∧ m ≠ k ∧ n ≠ k then (1 : ℝ) else 0) * (u n * u k) =
        ((Fintype.card ι : ℝ) - 2) * ((∑ n : ι, u n) ^ 2 - ∑ n : ι, u n ^ 2) := by
      rw [Finset.sum_comm]
      trans ∑ n : ι, ∑ k : ι,
          (if n = k then 0 else ((Fintype.card ι : ℝ) - 2) * (u n * u k))
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hnk : n = k
        · simp [hnk]
        · simp only [hnk, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
          rw [← Finset.sum_mul]; congr 1
          have hset : Finset.univ.filter (fun m : ι ↦ ¬m = n ∧ ¬m = k) =
              (Finset.univ.erase n).erase k := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              and_true]; tauto
          rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_one]
          have hk_mem : k ∈ Finset.univ.erase n :=
            Finset.mem_erase.mpr ⟨Ne.symm hnk, Finset.mem_univ k⟩
          have hn_mem : n ∈ (Finset.univ : Finset ι) := Finset.mem_univ n
          have hcard2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨n, k, hnk⟩
          rw [Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem hn_mem, Finset.card_univ,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          norm_num; ring
      · set C : ℝ := (Fintype.card ι : ℝ) - 2
        have hterm : ∀ n k : ι,
            (if n = k then (0 : ℝ) else C * (u n * u k)) =
              C * (u n * u k - if n = k then u n * u k else 0) :=
          fun n k ↦ by split_ifs <;> ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← sq]
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
    rw [hinner]
    by_cases hcard : Fintype.card ι ≤ 1
    · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
      have hs0 : (∑ n : ι, u n) ^ 2 - ∑ n : ι, u n ^ 2 = 0 := by
        rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
        · simp
        · simp [Fintype.sum_subsingleton _ i₀]
      rw [hs0, mul_zero, neg_zero]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    · have hc2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (by omega : 2 ≤ Fintype.card ι)
      have hsq_nn : 0 ≤ ((Fintype.card ι : ℝ) - 2) * (∑ n : ι, u n) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hle_diag : ((Fintype.card ι : ℝ) - 2) * ∑ n : ι, u n ^ 2 ≤
          ∑ n : ι, ((Finset.univ.erase n).card : ℝ) * u n ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ,
          Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨n⟩), Nat.cast_one]
        linarith
      linarith
  have hpreiss : ∑ m : ι, cotOp θ u m ^ 2 - 2 * ∑ n : ι, R n * u n * cotOp θ u n ≤
      ∑ n : ι, (∑ m ∈ Finset.univ.erase n, (3 * cotKernel θ m n ^ 2 + 1)) * u n ^ 2 := by
    have hsum_id : ∑ m : ι, cotOp θ u m ^ 2 =
        2 * ∑ n : ι, R n * u n * cotOp θ u n + 3 * ∑ n : ι, S n * u n ^ 2 -
          ∑ n : ι, ∑ k : ι, cotKernel θ n k ^ 2 * (u n - u k) ^ 2 -
            ∑ m : ι, ∑ n : ι, ∑ k : ι,
              (if m ≠ n ∧ m ≠ k ∧ n ≠ k then (1 : ℝ) else 0) * (u n * u k) := by
      simp_rw [hlhs, cotKernel_mul_cotKernel hsin, sub_mul, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, h1, h2, h3, h4]
      linarith
    have hrem : 0 ≤ ∑ n : ι, ∑ k : ι, cotKernel θ n k ^ 2 * (u n - u k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hrhs_eq : ∑ n : ι, (∑ m ∈ Finset.univ.erase n, (3 * cotKernel θ m n ^ 2 + 1)) * u n ^ 2 =
        3 * ∑ n : ι, S n * u n ^ 2 + ∑ n : ι, ((Finset.univ.erase n).card : ℝ) * u n ^ 2 := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_one, add_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_assoc]; congr 2
      dsimp [S]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), cotKernel_self,
        zero_pow two_ne_zero, zero_add]
    linarith
  refine hpreiss.trans ((Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_right (sum_erase_three_mul_cotKernel_sq_add_one_le hη hθ n)
      (sq_nonneg _)).trans_eq ?_)
  rw [← Finset.mul_sum]

private lemma skewOp_sq_sum_le {ι : Type*} [Fintype ι] (K : ι → ι → ℝ)
    (hswap : ∀ m n, K n m = -K m n) {B : ℝ} (hB : 0 ≤ B)
    (hpreiss : ∀ u : ι → ℝ,
      ∑ m : ι, (∑ n : ι, K m n * u n) ^ 2 -
          2 * ∑ n : ι, (∑ m : ι, K m n) * u n * (∑ k : ι, K n k * u k) ≤
        B * ∑ n : ι, u n ^ 2)
    (u : ι → ℝ) :
    ∑ m : ι, (∑ n : ι, K m n * u n) ^ 2 ≤ B * ∑ n : ι, u n ^ 2 := by
  classical
  let T : (ι → ℝ) → (ι → ℝ) := fun v m ↦ ∑ n : ι, K m n * v n
  let R : ι → ℝ := fun n ↦ ∑ m : ι, K m n
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  · set S : Set (ι → ℝ) := {v : ι → ℝ | ∑ n : ι, v n ^ 2 = 1}
    set Q : (ι → ℝ) → ℝ := fun v ↦ ∑ m : ι, T v m ^ 2
    set Nrm : (ι → ℝ) → ℝ := fun v ↦ ∑ n : ι, v n ^ 2
    have hS_sub : S ⊆ Metric.closedBall (0 : ι → ℝ) 1 := fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq : v i ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)).trans_eq hv
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
    have hS_compact : IsCompact S := (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset
      (isClosed_singleton.preimage (show Continuous Nrm by dsimp [Nrm]; fun_prop)) hS_sub
    obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := hS_compact.exists_isMaxOn
      ⟨fun i ↦ if i = i₀ then 1 else 0, by simp [S]⟩
      (show Continuous Q by simp only [Q, T]; fun_prop).continuousOn
    have hmax : ∀ v : ι → ℝ, Q v ≤ Q u₀ * Nrm v := fun v ↦ by
      by_cases hNv : Nrm v = 0
      · simp [Q, T, Nrm, (Finset.sum_sq_eq_zero_iff Finset.univ v).mp hNv]
      · have hNv_pos : 0 < Nrm v :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hNv)
        set c : ℝ := (Real.sqrt (Nrm v))⁻¹
        have hc2 : c ^ 2 = (Nrm v)⁻¹ := by simp [c, Real.sq_sqrt hNv_pos.le]
        have hTv_smul : ∀ m, T (c • v) m = c * T v m := fun m ↦ by
          simp only [T, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]
        have hQv' : Q (c • v) ≤ Q u₀ := hu₀_max (by
          change ∑ n : ι, (c * v n) ^ 2 = 1
          simp_rw [mul_pow, ← Finset.mul_sum]; change c ^ 2 * Nrm v = 1
          rw [hc2, inv_mul_cancel₀ hNv])
        rw [show Q (c • v) = c ^ 2 * Q v by
            simp_rw [Q, hTv_smul, mul_pow, ← Finset.mul_sum],
          hc2, inv_mul_eq_div, div_le_iff₀ hNv_pos] at hQv'
        exact hQv'
    let μSq : ℝ := Q u₀
    have hμSq_nn : 0 ≤ μSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hT_add : ∀ a b : ι → ℝ, ∀ m, T (a + b) m = T a m + T b m := fun a b m ↦ by
      simp only [T, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hT_smul : ∀ (c : ℝ) (a : ι → ℝ) (m : ι), T (c • a) m = c * T a m := fun c a m ↦ by
      simp only [T, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]
    have hquad : ∀ w : ι → ℝ, ∑ m : ι, T u₀ m * T w m - μSq * ∑ n : ι, u₀ n * w n = 0 :=
      fun w ↦ by
      set a : ℝ := ∑ m : ι, T u₀ m * T w m - μSq * ∑ n : ι, u₀ n * w n
      set b : ℝ := μSq * Nrm w - Q w
      have hineq : ∀ t : ℝ, 2 * t * a ≤ t ^ 2 * b := fun t ↦ by
        have hsq (x y : ℝ) : (x + t * y) ^ 2 = x ^ 2 + 2 * t * (x * y) + t ^ 2 * y ^ 2 := by ring
        have hpert := hmax (u₀ + t • w)
        have hQ : Q (u₀ + t • w) = Q u₀ + 2 * t * (∑ m, T u₀ m * T w m) + t ^ 2 * Q w := by
          simp_rw [Q, hT_add, hT_smul, hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hN : Nrm (u₀ + t • w) = Nrm u₀ + 2 * t * (∑ n, u₀ n * w n) + t ^ 2 * Nrm w := by
          simp_rw [Nrm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        rw [hQ, hN, show Nrm u₀ = 1 from hu₀_mem] at hpert
        dsimp [a, b, μSq]; ring_nf at hpert ⊢; linarith
      by_contra ha0
      have hb1 : 0 < b + 1 := by
        have h0 : 0 ≤ μSq * Nrm w - Q w := sub_nonneg.mpr (hmax w)
        linarith
      have hmul := mul_le_mul_of_nonneg_right (hineq (a / (b + 1))) (sq_nonneg (b + 1))
      field_simp [hb1.ne'] at hmul
      nlinarith [sq_pos_of_ne_zero ha0, sub_nonneg.mpr (hmax w)]
    have hadj : ∀ w : ι → ℝ, ∑ m : ι, T u₀ m * T w m = -(∑ n : ι, T (T u₀) n * w n) :=
      fun w ↦ calc ∑ m : ι, T u₀ m * T w m
          = ∑ m : ι, ∑ n : ι, T u₀ m * (K m n * w n) :=
            Finset.sum_congr rfl fun m _ ↦ by dsimp [T]; rw [Finset.mul_sum]
        _ = ∑ n : ι, ∑ m : ι, -(K n m * T u₀ m * w n) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
              fun _ _ ↦ by rw [hswap]; ring
        _ = -(∑ n : ι, T (T u₀) n * w n) := by
            simp_rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; rfl
    set w₀ : ι → ℝ := fun n ↦ -(T (T u₀) n + μSq * u₀ n)
    have hw₀ := hquad w₀
    have hcomb : -(∑ n, T (T u₀) n * w₀ n) - μSq * ∑ n, u₀ n * w₀ n = ∑ n, w₀ n ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp [w₀]; ring
    rw [hadj w₀, hcomb] at hw₀
    have heig : ∀ n : ι, T (T u₀) n = -(μSq * u₀ n) := fun n ↦ by
      have hn := (Finset.sum_sq_eq_zero_iff Finset.univ w₀).mp hw₀ n (Finset.mem_univ n)
      dsimp [w₀] at hn; linarith
    let v₀ : ι → ℝ := T u₀
    have hTv₀_norm : Q v₀ = μSq ^ 2 := by
      simp_rw [Q, v₀, heig, neg_sq, mul_pow, ← Finset.mul_sum, show ∑ n : ι, u₀ n ^ 2 = 1 from
        hu₀_mem, mul_one]
    let C : ℝ := ∑ n : ι, R n * u₀ n * v₀ n
    have hC_v₀ : ∑ n : ι, R n * v₀ n * T v₀ n = -μSq * C := by
      dsimp only [C, v₀]; simp_rw [heig]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hu_preiss : μSq - 2 * C ≤ B := by
      have hp := hpreiss u₀
      rw [show ∑ n : ι, u₀ n ^ 2 = 1 from hu₀_mem, mul_one] at hp
      exact hp
    have hv_preiss := hpreiss v₀
    rw [show ∑ m : ι, (∑ n : ι, K m n * v₀ n) ^ 2 = Q v₀ from rfl, hTv₀_norm, hC_v₀,
      show ∑ n : ι, v₀ n ^ 2 = μSq from rfl] at hv_preiss
    have hμSq_le : μSq ≤ B := by
      by_cases h0 : μSq = 0
      · rw [h0]; exact hB
      · have := mul_le_mul_of_nonneg_left hu_preiss hμSq_nn
        nlinarith [lt_of_le_of_ne hμSq_nn (Ne.symm h0)]
    exact (hmax u).trans (mul_le_mul_of_nonneg_right hμSq_le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Periodic cotangent Hilbert inequality (real $L^2$ operator form)**: for any
$\eta$-well-spaced family $\bm{\theta}$ modulo $1$ ($\eta > 0$) and any real vector
$u : \iota \to \mathbb{R}$, $\sum_m (T_{\cot, \bm{\theta}} u)_m^2 \le \eta^{-2} \sum_n u_n^2$. -/
theorem sum_cotOp_sq_le {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 < η)
    {θ : ι → ℝ} (hθ : IsWellSpacedModOne η θ) (u : ι → ℝ) :
    ∑ m : ι, cotOp θ u m ^ 2 ≤ (1 / η ^ 2) * ∑ n : ι, u n ^ 2 :=
  skewOp_sq_sum_le (cotKernel θ) (cotKernel_swap θ) (by positivity)
    (cotOp_preissmann_ineq hη hθ) u

/-- **Periodic cotangent Hilbert inequality (complex $L^2$ operator form)**: for any
$\eta$-well-spaced family $\bm{\theta}$ modulo $1$ ($\eta > 0$) and any complex vector
$z : \iota \to \mathbb{C}$,
$\sum_m \|(T_{\cot, \bm{\theta}} z)_m\|^2 \le \eta^{-2} \sum_n \|z_n\|^2$. -/
theorem sum_norm_cotComplexOp_sq_le {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 < η)
    {θ : ι → ℝ} (hθ : IsWellSpacedModOne η θ) (z : ι → ℂ) :
    ∑ m : ι, ‖cotComplexOp θ z m‖ ^ 2 ≤ (1 / η ^ 2) * ∑ n : ι, ‖z n‖ ^ 2 := by
  simp_rw [Complex.sq_norm, Complex.normSq_apply, ← sq, re_cotComplexOp, im_cotComplexOp,
    Finset.sum_add_distrib, mul_add]
  exact add_le_add (sum_cotOp_sq_le hη hθ _) (sum_cotOp_sq_le hη hθ _)

/-! ### Cosecant Kernel and Sharp Periodic Hilbert Inequality -/

/-- The periodic cosecant kernel $(\sin(\pi(\alpha_m - \alpha_n)))^{-1}$ for $m \ne n$ (with
$\sin(\pi(\alpha_m - \alpha_n)) \ne 0$, guarded to $0$ otherwise). -/
noncomputable def cscKernel {ι : Type*} (α : ι → ℝ) (m n : ι) : ℝ := by
  classical exact if m = n then 0 else (Real.sin (Real.pi * (α m - α n)))⁻¹

/-- Definitional expansion of `LargeSieve.cscKernel`. -/
theorem cscKernel_def {ι : Type*} [DecidableEq ι] (α : ι → ℝ) (m n : ι) :
    cscKernel α m n = if m = n then 0 else (Real.sin (Real.pi * (α m - α n)))⁻¹ := by
  classical by_cases h : m = n <;> simp [cscKernel, h]

/-- On the diagonal $m = m$, `LargeSieve.cscKernel` vanishes. -/
@[simp, grind =]
theorem cscKernel_self {ι : Type*} (α : ι → ℝ) (m : ι) : cscKernel α m m = 0 := by
  classical simp [cscKernel]

/-- Off the diagonal $m \ne n$, `LargeSieve.cscKernel α m n` equals
$(\sin(\pi(\alpha_m - \alpha_n)))^{-1}$. -/
theorem cscKernel_of_ne {ι : Type*} (α : ι → ℝ) {m n : ι} (h : m ≠ n) :
    cscKernel α m n = (Real.sin (Real.pi * (α m - α n)))⁻¹ := by
  classical simp [cscKernel, h]

/-- Skew-symmetry $K_{\csc}(\bm{\alpha}; n, m) = -K_{\csc}(\bm{\alpha}; m, n)$ of
`LargeSieve.cscKernel`. -/
theorem cscKernel_swap {ι : Type*} (α : ι → ℝ) (m n : ι) :
    cscKernel α n m = -cscKernel α m n := by
  by_cases h : m = n
  · subst h; simp
  · rw [cscKernel_of_ne α (Ne.symm h), cscKernel_of_ne α h,
      show Real.pi * (α n - α m) = -(Real.pi * (α m - α n)) by ring, Real.sin_neg, inv_neg]

/-- Negating the frequency family negates `LargeSieve.cscKernel`. -/
theorem cscKernel_neg {ι : Type*} (α : ι → ℝ) (m n : ι) :
    cscKernel (-α) m n = -cscKernel α m n := by
  by_cases h : m = n
  · subst h; simp
  · rw [cscKernel_of_ne (-α) h, cscKernel_of_ne α h, Pi.neg_apply, Pi.neg_apply,
      show Real.pi * (-α m - -α n) = -(Real.pi * (α m - α n)) by ring, Real.sin_neg, inv_neg]

private lemma half_le_distInt_half_mv : (1 / 2 : ℝ) ≤ Real.distInt (1 / 2) := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (1 / 2)
  have h1 : (1 : ℝ) ≤ |(1 : ℝ) - 2 * (m : ℝ)| := by exact_mod_cast Int.one_le_abs (by omega)
  rw [hm, show (1 / 2 : ℝ) - (m : ℝ) = ((1 : ℝ) - 2 * (m : ℝ)) / 2 by ring, abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

private lemma cotKernel_doubled_sub {ι : Type*} (α : ι → ℝ)
    (hsin : ∀ ⦃r s : ι⦄, r ≠ s → Real.sin (Real.pi * (α r - α s)) ≠ 0) (r s : ι) :
    let θ : ι × Bool → ℝ := fun p ↦ if p.2 then (α p.1 + 1) / 2 else α p.1 / 2
    cotKernel θ (r, false) (s, false) - cotKernel θ (r, false) (s, true) =
        2 * cscKernel α r s ∧
      cotKernel θ (r, true) (s, false) - cotKernel θ (r, true) (s, true) =
        -(2 * cscKernel α r s) := by
  intro θ
  by_cases hrs : r = s
  · subst hrs
    have h01 : (r, false) ≠ (r, true) := by simp
    have h10 : (r, true) ≠ (r, false) := by simp
    rw [cotKernel_self, cotKernel_self, cscKernel_self, mul_zero,
      cotKernel_of_ne θ h01, cotKernel_of_ne θ h10]
    dsimp [θ]
    rw [show Real.pi * (α r / 2 - (α r + 1) / 2) = -(Real.pi / 2) by ring,
      show Real.pi * ((α r + 1) / 2 - α r / 2) = Real.pi / 2 by ring,
      Real.cos_neg, Real.cos_pi_div_two]
    simp
  · have hff : (r, false) ≠ (s, false) := fun h ↦ hrs (Prod.ext_iff.mp h).1
    have hft : (r, false) ≠ (s, true) := fun h ↦ hrs (Prod.ext_iff.mp h).1
    have htf : (r, true) ≠ (s, false) := fun h ↦ hrs (Prod.ext_iff.mp h).1
    have htt : (r, true) ≠ (s, true) := fun h ↦ hrs (Prod.ext_iff.mp h).1
    rw [cotKernel_of_ne θ hff, cotKernel_of_ne θ hft, cotKernel_of_ne θ htf,
      cotKernel_of_ne θ htt, cscKernel_of_ne α hrs]
    dsimp [θ]
    set x : ℝ := Real.pi * (α r - α s) / 2
    have h2x : 2 * x = Real.pi * (α r - α s) := by dsimp [x]; ring
    have hsin2 : Real.sin (2 * x) ≠ 0 := h2x ▸ hsin hrs
    have hsx : Real.sin x ≠ 0 := fun h0 ↦ hsin2 (by rw [Real.sin_two_mul, h0, mul_zero, zero_mul])
    have hcx : Real.cos x ≠ 0 := fun h0 ↦ hsin2 (by rw [Real.sin_two_mul, h0, mul_zero])
    rw [show Real.pi * (α r / 2 - α s / 2) = x by dsimp [x]; ring,
      show Real.pi * (α r / 2 - (α s + 1) / 2) = x - Real.pi / 2 by dsimp [x]; ring,
      show Real.pi * ((α r + 1) / 2 - (α s + 1) / 2) = x by dsimp [x]; ring]
    have htf_arg : Real.pi * ((α r + 1) / 2 - α s / 2) = x + Real.pi / 2 := by dsimp [x]; ring
    rw [htf_arg, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, ← h2x, Real.sin_two_mul]
    constructor
    · field_simp [hsx, hcx]; linarith [Real.cos_sq_add_sin_sq x]
    · field_simp [hsx, hcx]; linarith [Real.cos_sq_add_sin_sq x]

private lemma sum_norm_cscKernel_mul_sq_le {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    {α : ι → ℝ} (hα : IsWellSpacedModOne δ α) (w : ι → ℂ) :
    ∑ r : ι, ‖∑ s : ι, (cscKernel α r s : ℂ) * w s‖ ^ 2 ≤ δ⁻¹ ^ 2 * ∑ s : ι, ‖w s‖ ^ 2 := by
  rcases subsingleton_or_nontrivial ι with _ | _
  · have hcsc0 : ∀ r s : ι, cscKernel α r s = 0 := fun r s ↦ by
      rw [Subsingleton.elim r s, cscKernel_self]
    simp only [hcsc0, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · obtain ⟨r₀, s₀, hrs₀⟩ := exists_pair_ne ι
    have hδ_half : δ ≤ 1 / 2 := ((isWellSpacedModOne_iff.mp hα) hrs₀).trans (Real.distInt_le_half _)
    let θ : ι × Bool → ℝ := fun p ↦ if p.2 then (α p.1 + 1) / 2 else α p.1 / 2
    have hθ : IsWellSpacedModOne (δ / 2) θ := isWellSpacedModOne_iff.mpr fun p q hpq ↦ by
      rcases p with ⟨r, br⟩; rcases q with ⟨s, bs⟩
      by_cases hrs : r = s
      · subst hrs
        have hbr : br ≠ bs := fun h ↦ hpq (by subst h; rfl)
        have hdist : Real.distInt (θ (r, br) - θ (r, bs)) = Real.distInt (1 / 2) := by
          cases br <;> cases bs
          · exact absurd rfl hbr
          · dsimp [θ]; rw [show α r / 2 - (α r + 1) / 2 = -(1 / 2) by ring, Real.distInt_neg]
          · dsimp [θ]; rw [show (α r + 1) / 2 - α r / 2 = 1 / 2 by ring]
          · exact absurd rfl hbr
        rw [hdist]
        linarith [half_le_distInt_half_mv]
      · let k : ℤ := (if br then 1 else 0) - (if bs then 1 else 0)
        have h2diff : 2 * (θ (r, br) - θ (s, bs)) = α r - α s + k := by
          cases br <;> cases bs <;> simp [θ, k] <;> ring
        obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (θ (r, br) - θ (s, bs))
        have hle : δ ≤ 2 * Real.distInt (θ (r, br) - θ (s, bs)) := by
          have hstep : 2 * Real.distInt (θ (r, br) - θ (s, bs)) =
              |(α r - α s) - ((2 * m - k : ℤ) : ℝ)| := by
            rw [hm, ← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul]
            congr 1; push_cast; linarith
          rw [hstep]
          exact ((isWellSpacedModOne_iff.mp hα) hrs).trans (Real.distInt_le_abs_sub_int _ _)
        linarith
    let W : ι × Bool → ℂ := fun p ↦ if p.2 then -w p.1 else w p.1
    have hsin : ∀ ⦃r s : ι⦄, r ≠ s → Real.sin (Real.pi * (α r - α s)) ≠ 0 :=
      fun _ _ hrs ↦ sin_pi_sub_ne_zero_of_isWellSpacedModOne hδ hα hrs
    have hcot_W : ∀ (r : ι) (b : Bool),
        cotComplexOp θ W (r, b) =
          (if b then (-2 : ℂ) else (2 : ℂ)) * ∑ s : ι, (cscKernel α r s : ℂ) * w s := by
      intro r b
      rw [cotComplexOp_def, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, W, Bool.false_eq_true, ↓reduceIte, mul_neg]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      obtain ⟨h0, h1⟩ := cotKernel_doubled_sub α hsin r s
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : (cotKernel θ (r, false) (s, false) : ℂ) -
            (cotKernel θ (r, false) (s, true) : ℂ) = 2 * (cscKernel α r s : ℂ) := by
          exact_mod_cast h0
        rw [show -((cotKernel θ (r, false) (s, true) : ℂ) * w s) +
            (cotKernel θ (r, false) (s, false) : ℂ) * w s =
            ((cotKernel θ (r, false) (s, false) : ℂ) -
              (cotKernel θ (r, false) (s, true) : ℂ)) * w s by ring, heq]
        ring
      · simp only [↓reduceIte]
        have heq : (cotKernel θ (r, true) (s, false) : ℂ) -
            (cotKernel θ (r, true) (s, true) : ℂ) = -(2 * (cscKernel α r s : ℂ)) := by
          exact_mod_cast h1
        rw [show -((cotKernel θ (r, true) (s, true) : ℂ) * w s) +
            (cotKernel θ (r, true) (s, false) : ℂ) * w s =
            ((cotKernel θ (r, true) (s, false) : ℂ) -
              (cotKernel θ (r, true) (s, true) : ℂ)) * w s by ring, heq]
        ring
    have hop := sum_norm_cotComplexOp_sq_le (half_pos hδ) hθ W
    have hlhs_eq : ∑ p : ι × Bool, ‖cotComplexOp θ W p‖ ^ 2 =
        8 * ∑ r : ι, ‖∑ s : ι, (cscKernel α r s : ℂ) * w s‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      have h2n : ‖(-2 : ℂ)‖ = 2 := by norm_num
      have h2p : ‖(2 : ℂ)‖ = 2 := by norm_num
      simp only [Fintype.sum_bool, hcot_W, ↓reduceIte, Bool.false_eq_true, norm_mul, h2n, h2p,
        mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
      norm_num; ring
    have hrhs_eq : (1 / (δ / 2) ^ 2) * ∑ q : ι × Bool, ‖W q‖ ^ 2 =
        8 * (δ⁻¹ ^ 2 * ∑ s : ι, ‖w s‖ ^ 2) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, W, ↓reduceIte, Bool.false_eq_true, norm_neg,
        Finset.sum_add_distrib]
      ring
    rw [hlhs_eq, hrhs_eq] at hop
    linarith

/-- **Sharp periodic cosecant Hilbert inequality (complex bilinear form)**: for any
$\delta$-well-spaced family $\bm{\alpha}$ modulo $1$ ($\delta > 0$) and any
$x, y : \iota \to \mathbb{C}$,
$\bigl\|\sum_{r, s} x_r y_s K_{\csc}(\bm{\alpha}; r, s)\bigr\| \le
\delta^{-1} (\sum_r \|x_r\|^2)^{1/2} (\sum_s \|y_s\|^2)^{1/2}$. -/
theorem norm_sum_cscKernel_complex_le {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    {α : ι → ℝ} (hα : IsWellSpacedModOne δ α) (x y : ι → ℂ) :
    ‖∑ r : ι, ∑ s : ι, x r * y s * (cscKernel α r s : ℂ)‖ ≤
      δ⁻¹ * (∑ r : ι, ‖x r‖ ^ 2) ^ (1 / 2 : ℝ) * (∑ s : ι, ‖y s‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hsum_eq : ∑ r : ι, ∑ s : ι, x r * y s * (cscKernel α r s : ℂ) =
      ∑ r : ι, x r * ∑ s : ι, (cscKernel α r s : ℂ) * y s :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htri : ‖∑ r : ι, x r * ∑ s : ι, (cscKernel α r s : ℂ) * y s‖ ≤
      ∑ r : ι, ‖x r‖ * ‖∑ s : ι, (cscKernel α r s : ℂ) * y s‖ :=
    (norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
  have hAx : 0 ≤ ∑ r : ι, ‖x r‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBy : 0 ≤ ∑ s : ι, ‖y s‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : (∑ r : ι, ‖x r‖ * ‖∑ s : ι, (cscKernel α r s : ℂ) * y s‖) ^ 2 ≤
      (δ⁻¹ * Real.sqrt (∑ r : ι, ‖x r‖ ^ 2) * Real.sqrt (∑ s : ι, ‖y s‖ ^ 2)) ^ 2 := calc
    (∑ r : ι, ‖x r‖ * ‖∑ s : ι, (cscKernel α r s : ℂ) * y s‖) ^ 2
        ≤ (∑ r : ι, ‖x r‖ ^ 2) * ∑ r : ι, ‖∑ s : ι, (cscKernel α r s : ℂ) * y s‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ (∑ r : ι, ‖x r‖ ^ 2) * (δ⁻¹ ^ 2 * ∑ s : ι, ‖y s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_norm_cscKernel_mul_sq_le hδ hα y) hAx
    _ = (δ⁻¹ * Real.sqrt (∑ r : ι, ‖x r‖ ^ 2) * Real.sqrt (∑ s : ι, ‖y s‖ ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hAx, Real.sq_sqrt hBy]; ring
  rw [hsum_eq]; simp only [← Real.sqrt_eq_rpow]
  exact htri.trans ((Real.le_sqrt_of_sq_le hprod).trans_eq (Real.sqrt_sq (by positivity)))

/-- **Sharp periodic cosecant Hilbert inequality (complex sesquilinear form)**: for any
$\delta$-well-spaced family $\bm{\alpha}$ modulo $1$ ($\delta > 0$) and any
$x, y : \iota \to \mathbb{C}$,
$\bigl\|\sum_{r, s} x_r \overline{y_s} K_{\csc}(\bm{\alpha}; r, s)\bigr\| \le
\delta^{-1} (\sum_r \|x_r\|^2)^{1/2} (\sum_s \|y_s\|^2)^{1/2}$. -/
theorem norm_sum_cscKernel_complex_conj_le {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    {α : ι → ℝ} (hα : IsWellSpacedModOne δ α) (x y : ι → ℂ) :
    ‖∑ r : ι, ∑ s : ι, x r * star (y s) * (cscKernel α r s : ℂ)‖ ≤
      δ⁻¹ * (∑ r : ι, ‖x r‖ ^ 2) ^ (1 / 2 : ℝ) * (∑ s : ι, ‖y s‖ ^ 2) ^ (1 / 2 : ℝ) := by
  simpa only [norm_star] using norm_sum_cscKernel_complex_le hδ hα x (fun s ↦ star (y s))

/-! ### Sharp Montgomery–Vaughan Large Sieve Inequalities -/

private lemma two_I_sin_mul_sum_Ioc_stdExp (M : ℤ) (N : ℕ) (β : ℝ) :
    2 * Complex.I * (Real.sin (Real.pi * β) : ℂ) *
        ∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * β) =
      CircleMethod.stdExp (((M : ℝ) + N + 1 / 2) * β) -
        CircleMethod.stdExp (((M : ℝ) + 1 / 2) * β) := by
  have hsin_exp : (2 : ℂ) * Complex.I * (Real.sin (Real.pi * β) : ℂ) =
      CircleMethod.stdExp (β / 2) - CircleMethod.stdExp (-(β / 2)) := by
    rw [CircleMethod.stdExp_def, CircleMethod.stdExp_def,
      show (2 : ℂ) * Real.pi * Complex.I * (β / 2 : ℝ) = ((Real.pi * β : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show (2 : ℂ) * Real.pi * Complex.I * (-(β / 2) : ℝ) = -((Real.pi * β : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [hsin_exp, Finset.mul_sum]
  induction N with
  | zero => simp
  | succ N ih =>
    have hins : Finset.Ioc M (M + ↑(N + 1)) = insert (M + (N : ℤ) + 1) (Finset.Ioc M (M + N)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : M + (N : ℤ) + 1 ∉ Finset.Ioc M (M + N) := by simp only [Finset.mem_Ioc]; omega
    rw [hins, Finset.sum_insert hnot, ih]
    have hstep : (CircleMethod.stdExp (β / 2) - CircleMethod.stdExp (-(β / 2))) *
        CircleMethod.stdExp (((M + (N : ℤ) + 1 : ℤ) : ℝ) * β) =
        CircleMethod.stdExp (((M : ℝ) + (N + 1 : ℕ) + 1 / 2) * β) -
          CircleMethod.stdExp (((M : ℝ) + N + 1 / 2) * β) := by
      rw [sub_mul, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
      congr 2 <;> push_cast <;> ring
    rw [hstep]
    ring

/-- **Sharp Montgomery–Vaughan dual additive large sieve inequality**: for any $\delta > 0$, any
$\delta$-well-spaced family $\bm{\alpha} : \iota \to \mathbb{R}$ modulo $1$, $M \in \mathbb{Z}$,
$N \ge 0$, and $v : \iota \to \mathbb{C}$,
$\sum_{n = M + 1}^{M + N} \bigl\|\sum_r v_r e(n\alpha_r)\bigr\|^2 \le
(N + \delta^{-1}) \sum_r \|v_r\|^2$. -/
theorem dual_additive_large_sieve_mv {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    {α : ι → ℝ} (hα : IsWellSpacedModOne δ α) (M : ℤ) (N : ℕ) (v : ι → ℂ) :
    ∑ n ∈ Finset.Ioc M (M + N), ‖∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ ^ 2 ≤
      ((N : ℝ) + δ⁻¹) * ∑ r : ι, ‖v r‖ ^ 2 := by
  classical
  let A : ℝ := (M : ℝ) + N + 1 / 2
  let B : ℝ := (M : ℝ) + 1 / 2
  let x₁ : ι → ℂ := fun r ↦ v r * CircleMethod.stdExp (A * α r)
  let x₂ : ι → ℂ := fun r ↦ v r * CircleMethod.stdExp (B * α r)
  have hdiag : ∀ r : ι, (∑ n ∈ Finset.Ioc M (M + N),
      CircleMethod.stdExp ((n : ℝ) * (α r - α r))) = (N : ℂ) := fun r ↦ by
    simp only [sub_self, mul_zero, CircleMethod.stdExp_zero, Finset.sum_const, Int.card_Ioc,
      add_sub_cancel_left, Int.toNat_natCast, nsmul_one]
  have hoff : ∀ {r s : ι}, r ≠ s →
      (∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * (α r - α s))) =
        (2 * Complex.I)⁻¹ *
          ((CircleMethod.stdExp (A * α r) * star (CircleMethod.stdExp (A * α s)) -
            CircleMethod.stdExp (B * α r) * star (CircleMethod.stdExp (B * α s))) *
              (cscKernel α r s : ℂ)) := fun {r s} hrs ↦ by
    have hsin := sin_pi_sub_ne_zero_of_isWellSpacedModOne hδ hα hrs
    have hmul := two_I_sin_mul_sum_Ioc_stdExp M N (α r - α s)
    have h2I : (2 : ℂ) * Complex.I * (Real.sin (Real.pi * (α r - α s)) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)
    have hrhs_eq : CircleMethod.stdExp (A * (α r - α s)) - CircleMethod.stdExp (B * (α r - α s)) =
        CircleMethod.stdExp (A * α r) * star (CircleMethod.stdExp (A * α s)) -
          CircleMethod.stdExp (B * α r) * star (CircleMethod.stdExp (B * α s)) := by
      simp_rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
      congr 2 <;> ring
    rw [show ((M : ℝ) + N + 1 / 2) = A from rfl, show ((M : ℝ) + 1 / 2) = B from rfl,
      hrhs_eq] at hmul
    rw [cscKernel_of_ne α hrs, Complex.ofReal_inv]
    calc ∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * (α r - α s))
        = (2 * Complex.I * (Real.sin (Real.pi * (α r - α s)) : ℂ))⁻¹ *
            (CircleMethod.stdExp (A * α r) * star (CircleMethod.stdExp (A * α s)) -
              CircleMethod.stdExp (B * α r) * star (CircleMethod.stdExp (B * α s))) := by
          rw [← hmul, inv_mul_cancel_left₀ h2I]
      _ = _ := by rw [mul_inv]; ring
  have hC : ((∑ n ∈ Finset.Ioc M (M + N),
        ‖∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ) * ((∑ r : ι, ‖v r‖ ^ 2 : ℝ) : ℂ) + (2 * Complex.I)⁻¹ *
        ((∑ r : ι, ∑ s : ι, x₁ r * star (x₁ s) * (cscKernel α r s : ℂ)) -
          ∑ r : ι, ∑ s : ι, x₂ r * star (x₂ s) * (cscKernel α r s : ℂ)) := by
    have hexp : ((∑ n ∈ Finset.Ioc M (M + N),
          ‖∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ r : ι, ∑ s : ι, v r * star (v s) *
          ∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * (α r - α s)) := by
      rw [Complex.ofReal_sum]
      trans ∑ n ∈ Finset.Ioc M (M + N), ∑ r : ι, ∑ s : ι,
          v r * star (v s) * CircleMethod.stdExp ((n : ℝ) * (α r - α s))
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [star_mul, CircleMethod.star_stdExp,
          show (v r * CircleMethod.stdExp ((n : ℝ) * α r)) *
              (CircleMethod.stdExp (-((n : ℝ) * α s)) * star (v s)) =
            v r * star (v s) * (CircleMethod.stdExp ((n : ℝ) * α r) *
              CircleMethod.stdExp (-((n : ℝ) * α s))) by ring, ← CircleMethod.stdExp_add]
        congr 2; ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
    have hsplit : ∑ r : ι, ∑ s : ι, v r * star (v s) *
          ∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * (α r - α s)) =
        (∑ r : ι, v r * star (v r) * (N : ℂ)) +
          ∑ r : ι, ∑ s ∈ Finset.univ.erase r, v r * star (v s) *
            ∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * (α r - α s)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hdiag r]
    have hdiag_eq : ∑ r : ι, v r * star (v r) * (N : ℂ) =
        (N : ℂ) * ((∑ r : ι, ‖v r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]; ring
    have hoff_eq : ∑ r : ι, ∑ s ∈ Finset.univ.erase r, v r * star (v s) *
          ∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * (α r - α s)) =
        (2 * Complex.I)⁻¹ *
          ((∑ r : ι, ∑ s : ι, x₁ r * star (x₁ s) * (cscKernel α r s : ℂ)) -
            ∑ r : ι, ∑ s : ι, x₂ r * star (x₂ s) * (cscKernel α r s : ℂ)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        cscKernel_self, Complex.ofReal_zero, mul_zero, mul_zero, sub_self, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hoff (Finset.ne_of_mem_erase hs).symm]
      dsimp [x₁, x₂]; simp only [map_mul]; ring
    rw [hexp, hsplit, hdiag_eq, hoff_eq]
  have hx₁_norm : ∑ r : ι, ‖x₁ r‖ ^ 2 = ∑ r : ι, ‖v r‖ ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by dsimp [x₁]; rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
  have hx₂_norm : ∑ r : ι, ‖x₂ r‖ ^ 2 = ∑ r : ι, ‖v r‖ ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by dsimp [x₂]; rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
  have hS_nn : 0 ≤ ∑ r : ι, ‖v r‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hhilb : ∀ x : ι → ℂ, ∑ r : ι, ‖x r‖ ^ 2 = ∑ r : ι, ‖v r‖ ^ 2 →
      ‖∑ r : ι, ∑ s : ι, x r * star (x s) * (cscKernel α r s : ℂ)‖ ≤
        δ⁻¹ * ∑ r : ι, ‖v r‖ ^ 2 := fun x hx ↦ by
    refine (norm_sum_cscKernel_complex_conj_le hδ hα x x).trans_eq ?_
    rw [hx, ← Real.sqrt_eq_rpow, mul_assoc, Real.mul_self_sqrt hS_nn]
  have hoff_norm : ‖(2 * Complex.I)⁻¹ *
      ((∑ r : ι, ∑ s : ι, x₁ r * star (x₁ s) * (cscKernel α r s : ℂ)) -
        ∑ r : ι, ∑ s : ι, x₂ r * star (x₂ s) * (cscKernel α r s : ℂ))‖ ≤
      δ⁻¹ * ∑ r : ι, ‖v r‖ ^ 2 := by
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hdiff_le := (norm_sub_le _ _).trans (add_le_add (hhilb x₁ hx₁_norm) (hhilb x₂ hx₂_norm))
    linarith [mul_le_mul_of_nonneg_left hdiff_le (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.add_re, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hre
  have hre_le := Complex.re_le_norm ((2 * Complex.I)⁻¹ *
    ((∑ r : ι, ∑ s : ι, x₁ r * star (x₁ s) * (cscKernel α r s : ℂ)) -
      ∑ r : ι, ∑ s : ι, x₂ r * star (x₂ s) * (cscKernel α r s : ℂ)))
  linarith

/-- **Sharp Montgomery–Vaughan additive large sieve inequality**: for any $\delta > 0$, any
$\delta$-well-spaced family $\bm{\alpha} : \iota \to \mathbb{R}$ modulo $1$, $M \in \mathbb{Z}$,
$N \ge 0$, and $c : \mathbb{Z} \to \mathbb{C}$,
$\sum_i |S_c(M, N; \alpha_i)|^2 \le (N + \delta^{-1}) \sum_{n = M + 1}^{M + N} |c_n|^2$. -/
theorem additive_large_sieve_mv {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    {α : ι → ℝ} (hα : IsWellSpacedModOne δ α) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ i : ι, ‖CircleMethod.trigPoly c M N (α i)‖ ^ 2 ≤
      ((N : ℝ) + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  let S : ℝ := ∑ i : ι, ‖CircleMethod.trigPoly c M N (α i)‖ ^ 2
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ S) with hS0 | hS_pos
  · rw [← hS0]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · let v : ι → ℂ := fun i ↦ star (CircleMethod.trigPoly c M N (α i))
    have hS_eq : (S : ℂ) =
        ∑ n ∈ Finset.Ioc M (M + N), c n * ∑ i : ι, v i * CircleMethod.stdExp ((n : ℝ) * α i) := by
      calc (S : ℂ) = ∑ i : ι, v i * CircleMethod.trigPoly c M N (α i) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [v]; rw [Complex.conj_mul', Complex.ofReal_pow]
        _ = ∑ i : ι, ∑ n ∈ Finset.Ioc M (M + N),
              c n * (v i * CircleMethod.stdExp ((n : ℝ) * α i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [CircleMethod.trigPoly_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.mul_sum]
    have hS_norm : S ^ 2 ≤ (∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2) *
        ∑ n ∈ Finset.Ioc M (M + N), ‖∑ i : ι, v i * CircleMethod.stdExp ((n : ℝ) * α i)‖ ^ 2 := by
      have htri : S ≤ ∑ n ∈ Finset.Ioc M (M + N),
          ‖c n‖ * ‖∑ i : ι, v i * CircleMethod.stdExp ((n : ℝ) * α i)‖ := by
        calc S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS_pos]
          _ ≤ ∑ n ∈ Finset.Ioc M (M + N),
                ‖c n * ∑ i : ι, v i * CircleMethod.stdExp ((n : ℝ) * α i)‖ := by
              rw [hS_eq]; exact norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
      exact (pow_le_pow_left₀ hS_pos.le htri 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc M (M + N)) _ _)
    have hdual : ∑ n ∈ Finset.Ioc M (M + N),
          ‖∑ i : ι, v i * CircleMethod.stdExp ((n : ℝ) * α i)‖ ^ 2 ≤
        ((N : ℝ) + δ⁻¹) * S := by
      simpa [S, v, norm_star] using dual_additive_large_sieve_mv hδ hα M N v
    have hbound : S ^ 2 ≤ ((N : ℝ) + δ⁻¹) * (∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2) * S :=
      hS_norm.trans ((mul_le_mul_of_nonneg_left hdual
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by ring))
    rw [sq] at hbound
    exact le_of_mul_le_mul_right hbound hS_pos

/-- **Sharp Farey rational large sieve inequality**: summing $|S_c(M, N; a/q)|^2$ over all
reduced fractions $a/q$ with $1 \le q \le Q$ and $1 \le a \le q$ ($Q \ge 1$, $N \ge 0$) is bounded
by $(N + Q^2) \sum_{n = M + 1}^{M + N} |c_n|^2$. -/
theorem farey_large_sieve_mv {Q : ℕ} (hQ : 1 ≤ Q) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / q)‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  let idxSet : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma fun q ↦ (Finset.Icc 1 q).filter (Nat.Coprime · q)
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hα : IsWellSpacedModOne (((Q : ℝ) ^ 2)⁻¹)
      (fun p : {p // p ∈ idxSet} ↦ (p.val.2 : ℝ) / p.val.1) :=
    isWellSpacedModOne_iff.mpr fun p p' hne ↦ by
      obtain ⟨hq, ha⟩ := Finset.mem_sigma.mp p.property
      obtain ⟨hq', ha'⟩ := Finset.mem_sigma.mp p'.property
      obtain ⟨ha_I, hcop⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha'_I, hcop'⟩ := Finset.mem_filter.mp ha'
      rw [Finset.mem_Icc] at hq hq' ha_I ha'_I
      have hne_pair : (p.val.1, p.val.2) ≠ (p'.val.1, p'.val.2) := fun heq ↦
        hne (Subtype.ext (Sigma.ext (Prod.mk.inj heq).1 (heq_of_eq (Prod.mk.inj heq).2)))
      have hqq'_le : (p.val.1 : ℝ) * p'.val.1 ≤ (Q : ℝ) ^ 2 := by
        have h1 : (p.val.1 : ℝ) ≤ Q := by exact_mod_cast hq.2
        have h2 : (p'.val.1 : ℝ) ≤ Q := by exact_mod_cast hq'.2
        nlinarith
      exact (one_div ((p.val.1 : ℝ) * p'.val.1) ▸ inv_anti₀
        (mul_pos (Nat.cast_pos.mpr hq.1) (Nat.cast_pos.mpr hq'.1)) hqq'_le).trans
        (CircleMethod.inv_mul_le_distInt_div_sub_div
          hq.1 hq'.1 ha_I.1 ha_I.2 ha'_I.1 ha'_I.2 hcop hcop' hne_pair)
  have hadd := additive_large_sieve_mv (inv_pos.mpr (sq_pos_of_pos hQ_pos)) hα c M N
  rw [Finset.univ_eq_attach,
    Finset.sum_attach idxSet (fun p ↦ ‖CircleMethod.trigPoly c M N ((p.2 : ℝ) / p.1)‖ ^ 2),
    inv_inv] at hadd
  dsimp [idxSet] at hadd; rwa [Finset.sum_sigma] at hadd

/-! ### Modular Residue Counts and Prime Residue-Variance Large Sieve -/

/-- Number of elements of a finite set $U \subseteq \mathbb{Z}$ lying in residue class
$h \in \mathbb{Z}/q\mathbb{Z}$. -/
def residueCountInt (U : Finset ℤ) (q : ℕ) (h : ZMod q) : ℕ :=
  #(U.filter fun u : ℤ ↦ (u : ZMod q) = h)

/-- Definitional equality for `LargeSieve.residueCountInt`. -/
theorem residueCountInt_def (U : Finset ℤ) (q : ℕ) (h : ZMod q) :
    residueCountInt U q h = #(U.filter fun u : ℤ ↦ (u : ZMod q) = h) := by rfl

/-- On the empty set, `LargeSieve.residueCountInt` vanishes. -/
@[simp, grind =]
theorem residueCountInt_empty (q : ℕ) (h : ZMod q) : residueCountInt ∅ q h = 0 := by
  simp [residueCountInt]

/-- Partition identity: summing `LargeSieve.residueCountInt U q h` over
$h \in \mathbb{Z}/q\mathbb{Z}$ recovers $\#U$. -/
@[simp, grind =]
theorem sum_residueCountInt (U : Finset ℤ) (q : ℕ) [NeZero q] :
    ∑ h : ZMod q, residueCountInt U q h = #U := by
  simp_rw [residueCountInt_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- Number of elements of a finite set $U \subseteq \mathbb{N}$ lying in residue class
$h \in \mathbb{Z}/q\mathbb{Z}$. -/
def residueCountNat (U : Finset ℕ) (q : ℕ) (h : ZMod q) : ℕ :=
  #(U.filter fun u : ℕ ↦ (u : ZMod q) = h)

/-- Definitional equality for `LargeSieve.residueCountNat`. -/
theorem residueCountNat_def (U : Finset ℕ) (q : ℕ) (h : ZMod q) :
    residueCountNat U q h = #(U.filter fun u : ℕ ↦ (u : ZMod q) = h) := by rfl

/-- On the empty set, `LargeSieve.residueCountNat` vanishes. -/
@[simp, grind =]
theorem residueCountNat_empty (q : ℕ) (h : ZMod q) : residueCountNat ∅ q h = 0 := by
  simp [residueCountNat]

/-- Partition identity: summing `LargeSieve.residueCountNat U q h` over
$h \in \mathbb{Z}/q\mathbb{Z}$ recovers $\#U$. -/
@[simp, grind =]
theorem sum_residueCountNat (U : Finset ℕ) (q : ℕ) [NeZero q] :
    ∑ h : ZMod q, residueCountNat U q h = #U := by
  simp_rw [residueCountNat_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- Identification of `LargeSieve.residueCountInt` along `Nat.castEmbedding` with
`LargeSieve.residueCountNat`. -/
theorem residueCountInt_map_natCast (U : Finset ℕ) (q : ℕ) (h : ZMod q) :
    residueCountInt (U.map Nat.castEmbedding) q h = residueCountNat U q h := by
  rw [residueCountInt_def, residueCountNat_def, Finset.filter_map, Finset.card_map]
  congr 1; ext u
  simp only [Finset.mem_filter, Function.comp_apply, Nat.castEmbedding_apply, Int.cast_natCast]

private lemma sum_range_eq_sum_zmod {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : ZMod q → M) :
    ∑ h ∈ Finset.range q, f (h : ZMod q) = ∑ h : ZMod q, f h :=
  Finset.sum_bij (fun h _ ↦ (h : ZMod q)) (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb heq ↦ by
      rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ← ZMod.val_natCast_of_lt (Finset.mem_range.mp hb), heq])
    (fun z _ ↦ ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩)
    (fun _ _ ↦ rfl)

/-- Discrete Fourier variance identity at a prime $p$:
$p \sum_{h \in \mathbb{Z}/p\mathbb{Z}} (U(p, h) - |U|/p)^2 =
\sum_{\gcd(a, p) = 1} |S_{\mathbf{1}_U}(M, N; a/p)|^2$. -/
theorem prime_residue_variance_eq_sum_trigPoly {p : ℕ} [NeZero p] (hp : p.Prime)
    (M : ℤ) (N : ℕ) (U : Finset ℤ) (hU : U ⊆ Finset.Ioc M (M + N)) :
    (p : ℝ) * ∑ h : ZMod p, ((residueCountInt U p h : ℝ) - (#U : ℝ) / p) ^ 2 =
      ∑ a ∈ (Finset.Icc 1 p).filter (Nat.Coprime · p),
        ‖CircleMethod.trigPoly (fun n ↦ if n ∈ U then 1 else 0) M N ((a : ℝ) / p)‖ ^ 2 := by
  let cU : ℤ → ℂ := fun n ↦ if n ∈ U then 1 else 0
  have htrig : ∀ a : ℕ, CircleMethod.trigPoly cU M N ((a : ℝ) / p) =
      ∑ h : ZMod p, (residueCountInt U p h : ℂ) * ZMod.stdAddChar (h * (a : ZMod p)) := fun a ↦ by
    rw [CircleMethod.trigPoly_def]
    simp_rw [cU, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hU]
    have hpart : U = Finset.univ.biUnion
        (fun h : ZMod p ↦ U.filter (fun u : ℤ ↦ (u : ZMod p) = h)) := by
      ext u; simp
    conv_lhs => rw [hpart, Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr
      fun _ h₁ h₂ ↦ hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hterm : ∀ u ∈ U.filter (fun u : ℤ ↦ (u : ZMod p) = h),
        CircleMethod.stdExp ((u : ℝ) * ((a : ℝ) / p)) = ZMod.stdAddChar (h * (a : ZMod p)) :=
      fun u hu ↦ by
        rw [show (u : ℝ) * ((a : ℝ) / p) = ((u * (a : ℤ) : ℤ) : ℝ) / p by push_cast; ring,
          CircleMethod.stdExp_div_eq_stdAddChar]
        push_cast; rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, residueCountInt_def]
  have hparseval : (∑ a ∈ Finset.range p, ‖CircleMethod.trigPoly cU M N ((a : ℝ) / p)‖ ^ 2 : ℝ) =
      (p : ℝ) * ∑ h : ZMod p, (residueCountInt U p h : ℝ) ^ 2 := by
    have hC : ((∑ a ∈ Finset.range p, ‖CircleMethod.trigPoly cU M N ((a : ℝ) / p)‖ ^ 2 : ℝ) : ℂ) =
        (p : ℂ) * ∑ h : ZMod p, ((residueCountInt U p h : ℝ) ^ 2 : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [htrig]
      rw [sum_range_eq_sum_zmod (fun x : ZMod p ↦
        ((‖∑ h : ZMod p, (residueCountInt U p h : ℂ) * ZMod.stdAddChar (h * x)‖ ^ 2 : ℝ) : ℂ))]
      have hexp : ∀ x : ZMod p,
          ((‖∑ h : ZMod p, (residueCountInt U p h : ℂ) * ZMod.stdAddChar (h * x)‖ ^ 2 : ℝ) : ℂ) =
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            ((residueCountInt U p h₁ : ℂ) * (residueCountInt U p h₂ : ℂ)) *
              ZMod.stdAddChar (x * (h₁ - h₂)) := fun x ↦ by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
        rw [star_mul, Complex.star_def, map_natCast, AddChar.starComp_apply
          (by rw [ZMod.ringChar_zmod_n]; exact hp.pos), AddChar.inv_apply]
        rw [show (residueCountInt U p h₁ : ℂ) * ZMod.stdAddChar (h₁ * x) *
              (ZMod.stdAddChar (-(h₂ * x)) * (residueCountInt U p h₂ : ℂ)) =
            (residueCountInt U p h₁ : ℂ) * (residueCountInt U p h₂ : ℂ) *
              (ZMod.stdAddChar (h₁ * x) * ZMod.stdAddChar (-(h₂ * x))) by ring,
          ← AddChar.map_add_eq_mul, show h₁ * x + -(h₂ * x) = x * (h₁ - h₂) by ring]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      trans ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ((residueCountInt U p h₁ : ℂ) * (residueCountInt U p h₂ : ℂ)) *
            (if h₁ = h₂ then (p : ℂ) else 0)
      · refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
        rw [← Finset.mul_sum, AddChar.sum_mulShift (h₁ - h₂) (ZMod.isPrimitive_stdAddChar p),
          ZMod.card]
        by_cases hh : h₁ = h₂
        · subst hh; simp
        · simp [hh, sub_ne_zero.mpr hh]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        rw [Finset.sum_eq_single h₁]
        · simp only [↓reduceIte]; push_cast; ring
        · intro h₂ _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ h₁) hnot
    exact_mod_cast hC
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hvar : (p : ℝ) * ∑ h : ZMod p, ((residueCountInt U p h : ℝ) - (#U : ℝ) / p) ^ 2 =
      (p : ℝ) * ∑ h : ZMod p, (residueCountInt U p h : ℝ) ^ 2 - (#U : ℝ) ^ 2 := by
    have hexp : ∀ h : ZMod p, ((residueCountInt U p h : ℝ) - (#U : ℝ) / p) ^ 2 =
        (residueCountInt U p h : ℝ) ^ 2 - 2 * ((#U : ℝ) / p) * (residueCountInt U p h : ℝ) +
          ((#U : ℝ) / p) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Nat.cast_sum, sum_residueCountInt, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    field_simp [hp_pos.ne']
    ring
  have hzero : ‖CircleMethod.trigPoly cU M N (((0 : ℕ) : ℝ) / p)‖ ^ 2 = (#U : ℝ) ^ 2 := by
    rw [htrig 0]
    simp only [Nat.cast_zero, mul_zero, AddChar.map_zero_eq_one, mul_one, ← Nat.cast_sum,
      sum_residueCountInt, Complex.norm_natCast]
  have hsplit_range : Finset.range p =
      insert 0 ((Finset.Icc 1 p).filter (Nat.Coprime · p)) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    have hp2 := hp.two_le
    constructor
    · intro ha
      rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨ha_pos, ha.le⟩,
          (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by have := Nat.le_of_dvd ha_pos hdvd; omega).symm⟩
    · rintro (rfl | ⟨⟨ha1, hap⟩, hcop⟩)
      · omega
      · exact lt_of_le_of_ne hap fun heq ↦ hp.ne_one ((Nat.coprime_self p).mp (heq ▸ hcop))
  have hnot0 : (0 : ℕ) ∉ (Finset.Icc 1 p).filter (Nat.Coprime · p) := by simp
  rw [hsplit_range, Finset.sum_insert hnot0, Nat.cast_zero, zero_div] at hparseval
  rw [Nat.cast_zero, zero_div] at hzero
  linarith

/-- **Prime residue-variance large sieve (integer subsets)**: for every $M \in \mathbb{Z}$,
$N \ge 0$, $W \in \mathbb{R}$, and finite subset $U \subseteq \mathbb{Z} \cap (M, M + N]$,
$\sum_{p \le W,\, p \text{ prime}} p \sum_{h = 0}^{p - 1} (U(p, h) - |U|/p)^2 \le (N + W^2)|U|$. -/
theorem prime_residue_variance_large_sieve_int (M : ℤ) (N : ℕ) (W : ℝ) (U : Finset ℤ)
    (hU : U ⊆ Finset.Ioc M (M + N)) :
    ∑ p ∈ (Finset.Icc 1 ⌊W⌋₊).filter Nat.Prime,
        (p : ℝ) * ∑ h ∈ Finset.range p, ((residueCountInt U p h : ℝ) - (#U : ℝ) / p) ^ 2 ≤
      ((N : ℝ) + W ^ 2) * (#U : ℝ) := by
  let P : Finset ℕ := (Finset.Icc 1 ⌊W⌋₊).filter Nat.Prime
  rcases lt_or_ge ⌊W⌋₊ 1 with hW0 | hW1
  · have hP_empty : P = ∅ := Finset.filter_eq_empty_iff.mpr fun p hp ↦ by
      rw [Finset.mem_Icc] at hp; omega
    dsimp [P] at hP_empty
    rw [hP_empty, Finset.sum_empty]
    positivity
  · let cU : ℤ → ℂ := fun n ↦ if n ∈ U then 1 else 0
    have hnorm : ∑ n ∈ Finset.Ioc M (M + N), ‖cU n‖ ^ 2 = (#U : ℝ) := by
      simp_rw [show ∀ n : ℤ, ‖cU n‖ ^ 2 = if n ∈ U then (1 : ℝ) else 0 from fun n ↦ by
        dsimp [cU]; split_ifs <;> simp]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU,
        Finset.sum_const, nsmul_one]
    have hlhs : ∑ p ∈ P,
          (p : ℝ) * ∑ h ∈ Finset.range p, ((residueCountInt U p h : ℝ) - (#U : ℝ) / p) ^ 2 =
        ∑ p ∈ P, ∑ a ∈ (Finset.Icc 1 p).filter (Nat.Coprime · p),
          ‖CircleMethod.trigPoly cU M N ((a : ℝ) / p)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      have : NeZero p := ⟨hp_pr.ne_zero⟩
      rw [sum_range_eq_sum_zmod (fun h : ZMod p ↦ ((residueCountInt U p h : ℝ) - (#U : ℝ) / p) ^ 2)]
      exact prime_residue_variance_eq_sum_trigPoly hp_pr M N U hU
    have hdrop : ∑ p ∈ P, ∑ a ∈ (Finset.Icc 1 p).filter (Nat.Coprime · p),
          ‖CircleMethod.trigPoly cU M N ((a : ℝ) / p)‖ ^ 2 ≤
        ∑ q ∈ Finset.Icc 1 ⌊W⌋₊, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖CircleMethod.trigPoly cU M N ((a : ℝ) / q)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hfarey := farey_large_sieve_mv hW1 cU M N
    rw [hnorm] at hfarey
    have hW_nonneg : 0 ≤ W := by
      by_contra! hlt
      rw [Nat.floor_of_nonpos hlt.le] at hW1
      omega
    have hfl_sq : (⌊W⌋₊ : ℝ) ^ 2 ≤ W ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hW_nonneg) 2
    exact (hlhs ▸ hdrop).trans (hfarey.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))

/-- **Prime residue-variance large sieve (natural-number subsets)**: for every $N \in \mathbb{N}$,
$W \in \mathbb{R}$, and $U \subseteq \{1, \dots, N\}$,
$\sum_{p \le W,\, p \text{ prime}} p \sum_{h = 0}^{p - 1} (U(p, h) - |U|/p)^2 \le (N + W^2)|U|$. -/
theorem prime_residue_variance_large_sieve (N : ℕ) (W : ℝ) (U : Finset ℕ)
    (hU : U ⊆ Finset.Icc 1 N) :
    ∑ p ∈ (Finset.Icc 1 ⌊W⌋₊).filter Nat.Prime,
        (p : ℝ) * ∑ h ∈ Finset.range p, ((residueCountNat U p h : ℝ) - (#U : ℝ) / p) ^ 2 ≤
      ((N : ℝ) + W ^ 2) * (#U : ℝ) := by
  let U_int : Finset ℤ := U.map Nat.castEmbedding
  have hU_int : U_int ⊆ Finset.Ioc (0 : ℤ) (0 + N) := fun z hz ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
    have hu_I := Finset.mem_Icc.mp (hU hu)
    simp only [Nat.castEmbedding_apply, Finset.mem_Ioc]
    exact ⟨by omega, by omega⟩
  have hbound := prime_residue_variance_large_sieve_int 0 N W U_int hU_int
  dsimp only [U_int] at hbound
  simp_rw [residueCountInt_map_natCast, Finset.card_map] at hbound
  exact hbound

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: on `Fin 2` at $\alpha = (0, 1/2)$, the family is $(1/2)$-well-spaced
modulo $1$ with $K_{\csc}(\bm{\alpha}; 0, 1) = -1$ and $K_{\csc}(\bm{\alpha}; 1, 0) = 1$. -/
theorem cscKernel_half_fin_two :
    let α : Fin 2 → ℝ := fun i ↦ (i.val : ℝ) / 2
    IsWellSpacedModOne (1 / 2) α ∧
      cscKernel α 0 1 = -1 ∧ cscKernel α 1 0 = 1 := by
  intro α
  refine ⟨isWellSpacedModOne_iff.mpr fun i j hij ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp [α]; simpa using half_le_distInt_half_mv
    · dsimp [α]; simpa using half_le_distInt_half_mv
    · exact absurd rfl hij
  · have harg : Real.pi * (α 0 - α 1) = -(Real.pi / 2) := by
      change Real.pi * (((0 : ℕ) : ℝ) / 2 - ((1 : ℕ) : ℝ) / 2) = -(Real.pi / 2)
      norm_num; ring
    rw [cscKernel_of_ne α (by decide), harg, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  · have harg : Real.pi * (α 1 - α 0) = Real.pi / 2 := by
      change Real.pi * (((1 : ℕ) : ℝ) / 2 - ((0 : ℕ) : ℝ) / 2) = Real.pi / 2
      norm_num; ring
    rw [cscKernel_of_ne α (by decide), harg, Real.sin_pi_div_two]
    norm_num

/-- Sharpness witness (dual form): whenever $\delta > 0$, $M \in \mathbb{Z}$, and $N \ge 1$,
omitting $\delta$-well-spacing allows coinciding frequencies $\alpha_r = 0$ to violate the
$(N + \delta^{-1})$ dual large-sieve bound. -/
theorem exists_not_dual_additive_large_sieve_mv {δ : ℝ} (hδ : 0 < δ) (M : ℤ) {N : ℕ}
    (hN : 1 ≤ N) :
    ∃ (k : ℕ) (α : Fin k → ℝ) (v : Fin k → ℂ),
      ((N : ℝ) + δ⁻¹) * ∑ r : Fin k, ‖v r‖ ^ 2 <
        ∑ n ∈ Finset.Ioc M (M + N),
          ‖∑ r : Fin k, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ ^ 2 := by
  let k : ℕ := ⌊(N : ℝ) + δ⁻¹⌋₊ + 1
  refine ⟨k, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  have hk_gt : (N : ℝ) + δ⁻¹ < k := by dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
  have hk_pos : (0 : ℝ) < k := (by positivity : (0 : ℝ) < (N : ℝ) + δ⁻¹).trans hk_gt
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_k : (N : ℝ) + δ⁻¹ < (N : ℝ) * k := hk_gt.trans_le (le_mul_of_one_le_left hk_pos.le hN_ge1)
  have hlhs : ∑ n ∈ Finset.Ioc M (M + N),
        ‖∑ r : Fin k, (1 : ℂ) * CircleMethod.stdExp ((n : ℝ) * (0 : ℝ))‖ ^ 2 =
      (N : ℝ) * (k : ℝ) ^ 2 := by
    simp [Int.card_Ioc]
  have hrhs : ((N : ℝ) + δ⁻¹) * ∑ _ : Fin k, ‖(1 : ℂ)‖ ^ 2 = ((N : ℝ) + δ⁻¹) * k := by
    simp
  rw [hlhs, hrhs]
  nlinarith

/-- Sharpness witness (primal form): whenever $\delta > 0$, $M \in \mathbb{Z}$, and $N \ge 1$,
omitting $\delta$-well-spacing allows coinciding frequencies $\alpha_r = 0$ to violate the
$(N + \delta^{-1})$ primal large-sieve bound. -/
theorem exists_not_additive_large_sieve_mv {δ : ℝ} (hδ : 0 < δ) (M : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (k : ℕ) (α : Fin k → ℝ) (c : ℤ → ℂ),
      ((N : ℝ) + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 <
        ∑ r : Fin k, ‖CircleMethod.trigPoly c M N (α r)‖ ^ 2 := by
  let k : ℕ := ⌊(N : ℝ) + δ⁻¹⌋₊ + 1
  refine ⟨k, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  have hk_gt : (N : ℝ) + δ⁻¹ < k := by dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk_pos : (0 : ℝ) < k := (by positivity : (0 : ℝ) < (N : ℝ) + δ⁻¹).trans hk_gt
  have hN_k : (N : ℝ) + δ⁻¹ < (k : ℝ) * N :=
    hk_gt.trans_le (le_mul_of_one_le_right hk_pos.le hN_ge1)
  have hlhs : ∑ _ : Fin k, ‖CircleMethod.trigPoly (fun _ ↦ 1) M N 0‖ ^ 2 =
      (k : ℝ) * (N : ℝ) ^ 2 := by
    simp [CircleMethod.trigPoly_def, Int.card_Ioc]
  have hrhs : ((N : ℝ) + δ⁻¹) * ∑ _ ∈ Finset.Ioc M (M + N), ‖(1 : ℂ)‖ ^ 2 =
      ((N : ℝ) + δ⁻¹) * N := by
    simp [Int.card_Ioc]
  rw [hlhs, hrhs]
  nlinarith

end LargeSieve
