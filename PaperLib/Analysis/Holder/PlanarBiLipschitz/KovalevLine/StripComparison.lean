/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar ODE comparison on a strip

The integrating factor for the first derivative reduces the comparison to monotonicity.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter
open scoped Topology

namespace PaperLib.EuclideanSpace.KovalevLine

private lemma exp_half_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (x / 2)) (Real.exp (t / 2) / 2) t := by
  convert ((hasDerivAt_id t).div_const 2).exp using 1 <;> simp only [id_eq]
  ring

private lemma exp_negHalf_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x / 2)) (-Real.exp (-t / 2) / 2) t := by
  convert ((hasDerivAt_id t).neg.div_const 2).exp using 1 <;> simp only [id_eq, Pi.neg_apply]
  ring

private lemma exp_mul_exp_negHalf (t : ℝ) :
    Real.exp t * Real.exp (-t / 2) = Real.exp (t / 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma strip_integratingFactor_monotone {c : ℝ} {w v d : ℝ → ℝ}
    (hw : ∀ t, c < t → HasDerivAt w (v t) t)
    (hV : ∀ t, c < t → HasDerivAt v (d t) t)
    (hdd : ∀ t, c < t → w t / 4 ≤ d t) :
    MonotoneOn (fun t ↦ Real.exp (-t / 2) * (v t + w t / 2)) (Ioi c) := by
  let p := fun t : ℝ ↦ Real.exp (-t / 2) * (v t + w t / 2)
  have hpDer (t : ℝ) (ht : t ∈ Ioi c) :
      HasDerivAt p (Real.exp (-t / 2) * (d t - w t / 4)) t := by
    convert (exp_negHalf_hasDerivAt t).mul ((hV t ht).add ((hw t ht).div_const 2)) using 1
    simp only [Pi.add_apply]
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi c)
  · exact fun t ht ↦ (hpDer t ht).continuousAt.continuousWithinAt
  · exact fun t ht ↦ (hpDer t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hpDer t (interior_subset ht)).deriv]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hdd t (interior_subset ht)))

/-- Find a late point where a positive exponential exceeds a prescribed bound. -/
private lemma exists_exp_half_large {k : ℝ} (hk : 0 < k) (x M v : ℝ) :
    ∃ t, x ≤ t ∧ 1 ≤ Real.exp (t / 2) ∧ M + |v| < k * Real.exp (t / 2) := by
  let K := 1 + (|M| + |v| + 1) / k
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [div_nonneg (by positivity : 0 ≤ |M| + |v| + 1) hk.le]
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hkK : M + |v| < k * K := by
    dsimp [K]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hk.ne']
    linarith [le_abs_self M]
  let t := max x (2 * Real.log K)
  have hxt : x ≤ t := le_max_left _ _
  have htK : K ≤ Real.exp (t / 2) := by
    rw [← Real.exp_log hKpos]
    apply Real.exp_le_exp.mpr
    have h := le_max_right x (2 * Real.log K)
    change 2 * Real.log K ≤ t at h
    linarith
  have hEt : 1 ≤ Real.exp (t / 2) := hK.trans htK
  have htotal : M + |v| < k * Real.exp (t / 2) :=
    hkK.trans_le (mul_le_mul_of_nonneg_left htK hk.le)
  exact ⟨t, hxt, hEt, htotal⟩

/-- Bounded differentiable w with p = exp(-t/2)(w'+w/2) nondecreasing satisfies
p ≤ 0. This auxiliary argument uses no differentiability of p. -/
private lemma strip_integratingFactor_nonpos {c M : ℝ} {w v : ℝ → ℝ}
    (hw : ∀ t, c < t → HasDerivAt w (v t) t)
    (hbound : ∀ t, c < t → w t ≤ M)
    (hmono : MonotoneOn (fun t ↦ Real.exp (-t / 2) * (v t + w t / 2)) (Ioi c)) :
    ∀ x, c < x → Real.exp (-x / 2) * (v x + w x / 2) ≤ 0 := by
  intro x hx
  let p := fun t : ℝ ↦ Real.exp (-t / 2) * (v t + w t / 2)
  change p x ≤ 0
  by_contra! hpos
  let k := p x
  have hk : 0 < k := hpos
  let f := fun t : ℝ ↦ Real.exp (t / 2) * w t - k * Real.exp t
  have hfd (t : ℝ) (ht : x ≤ t) :
      HasDerivAt f (Real.exp t * (p t - k)) t := by
    have h := ((exp_half_hasDerivAt t).mul (hw t (hx.trans_le ht))).sub
      ((Real.hasDerivAt_exp t).const_mul k)
    convert h using 1
    simp only [p, mul_sub, ← mul_assoc, exp_mul_exp_negHalf]
    ring
  have hmonof : MonotoneOn f (Ici x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici x)
    · exact fun t ht ↦ (hfd t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hfd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hxt : x ≤ t := interior_subset ht
      rw [(hfd t hxt).deriv]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hmono hx (hx.trans_le hxt) hxt))
  obtain ⟨t, hxt, hEt, htotal⟩ := exists_exp_half_large hk x M (f x)
  have hfm : f x ≤ f t := hmonof (le_refl x) hxt hxt
  have htb := hbound t (hx.trans_le hxt)
  have hexp : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hupper : f t ≤ Real.exp (t / 2) * M - k * Real.exp t := by
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left htb (Real.exp_pos _).le) _
  have hstrict := mul_lt_mul_of_pos_left htotal (Real.exp_pos (t / 2))
  have hmabs : |f x| ≤ Real.exp (t / 2) * |f x| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hEt (abs_nonneg (f x))
  rw [hexp] at hupper
  nlinarith [neg_abs_le (f x)]

private lemma strip_decay_compare {c M : ℝ} {w v d : ℝ → ℝ}
    (hw : ∀ t, c < t → HasDerivAt w (v t) t)
    (hV : ∀ t, c < t → HasDerivAt v (d t) t)
    (hbound : ∀ t, c < t → w t ≤ M)
    (hdd : ∀ t, c < t → w t / 4 ≤ d t)
    {a b : ℝ} (ha : c < a) (hab : a ≤ b) :
    w b ≤ Real.exp (-(b - a) / 2) * w a := by
  have hp := strip_integratingFactor_monotone hw hV hdd
  have hnonpos := strip_integratingFactor_nonpos hw hbound hp
  let p := fun t : ℝ ↦ Real.exp (-t / 2) * (v t + w t / 2)
  let g := fun t : ℝ ↦ Real.exp (t / 2) * w t
  have hgd (t : ℝ) (ht : c < t) :
      HasDerivAt g (Real.exp t * p t) t := by
    convert (exp_half_hasDerivAt t).mul (hw t ht) using 1
    simp only [p, ← mul_assoc, exp_mul_exp_negHalf]
    ring
  have hanti : AntitoneOn g (Ioi c) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi c)
    · exact fun t ht ↦ (hgd t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hgd t (interior_subset ht)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hnonpos t (interior_subset ht))
  have h := hanti ha (ha.trans_le hab) hab
  change Real.exp (b / 2) * w b ≤ Real.exp (a / 2) * w a at h
  have heq : Real.exp (b / 2) * Real.exp (-(b - a) / 2) = Real.exp (a / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hscaled : Real.exp (b / 2) * w b ≤
      Real.exp (b / 2) * (Real.exp (-(b - a) / 2) * w a) := by
    simpa only [← mul_assoc, heq] using h
  by_contra! hgt
  exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left hgt (Real.exp_pos (b / 2)))

/-- The scalar inequality behind the regularized square root
of the transverse integral.  It follows only from positivity, the
Cauchy–Schwarz estimate on J', and the sharp transverse Poincaré bound. -/
private theorem strip_sqrt_regularization
    {J A B C q r s : ℝ} (hJ : 0 ≤ J) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hr : 0 < r) (hs : 0 < s) (hsq : s ^ 2 = J + r ^ 2)
    (hq : q ^ 2 ≤ 4 * J * A) (hB : J / 4 ≤ B) :
    (A + B - C / 2) / s - q ^ 2 / (4 * s ^ 3) ≥
      (s - r) / 4 - C / (2 * r) := by
  have hrs : r ≤ s := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < r + s by positivity)]
  have hJs : J ≤ s ^ 2 := by nlinarith [sq_nonneg r]
  have hq' : q ^ 2 ≤ 4 * s ^ 2 * A := hq.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJs (by norm_num)) hA)
  have hAterm : q ^ 2 / (4 * s ^ 3) ≤ A / s := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * s ^ 3)).2
    have heq : A / s * (4 * s ^ 3) = 4 * s ^ 2 * A := by
      field_simp
    rw [heq]
    exact hq'
  have hBr : (s - r) / 4 ≤ B / s := by
    apply (le_div_iff₀ hs).2
    have hrprod : r ^ 2 ≤ r * s := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hrs hr.le
    nlinarith
  have hCterm : C / (2 * s) ≤ C / (2 * r) :=
    div_le_div_of_nonneg_left hC (by positivity) (by linarith)
  have hsplit : (A + B - C / 2) / s - q ^ 2 / (4 * s ^ 3) =
      A / s - q ^ 2 / (4 * s ^ 3) + B / s - C / (2 * s) := by ring
  rw [hsplit]
  linarith


/-- The regularized scalar second derivative has the needed lower bound. -/
private lemma strip_regularized_second_deriv_lower {J j₁ j₂ A B C r s : ℝ}
    (hJ : 0 ≤ J) (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : 0 < r) (hs : 0 < s)
    (hssq : s ^ 2 = J + r ^ 2) (hCS : j₁ ^ 2 ≤ 4 * J * A)
    (hPoincare : J / 4 ≤ B) (hEnergy : 2 * (A + B) - C ≤ j₂) :
    (s - r - 2 * C / r) / 4 ≤ j₂ / (2 * s) - j₁ ^ 2 / (4 * s ^ 3) := by
  have hreg := strip_sqrt_regularization hJ hA hC hr hs hssq hCS hPoincare
  have he : (2 * (A + B) - C) / (2 * s) ≤ j₂ / (2 * s) :=
    div_le_div_of_nonneg_right hEnergy (by positivity)
  have heq : (2 * (A + B) - C) / (2 * s) = (A + B - C / 2) / s := by
    field_simp [hs.ne']
  rw [heq] at he
  have hscale : (s - r - 2 * C / r) / 4 = (s - r) / 4 - C / (2 * r) := by
    field_simp [hr.ne']
    ring
  rw [hscale]
  linarith

/-- Classical regularized strip energy decay from exact derivative and energy
identities. The only hypotheses are the scalar inequalities obtained from the
compact native slice; no PDE or harmonic-measure assumption is hidden here. -/
private theorem strip_energy_decay
    {c M C η : ℝ} {J J₁ J₂ A B : ℝ → ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hη : 0 < η)
    (hJ : ∀ t > c, 0 ≤ J t ∧ J t ≤ M)
    (hJ₁ : ∀ t > c, HasDerivAt J (J₁ t) t)
    (hJ₂ : ∀ t > c, HasDerivAt J₁ (J₂ t) t)
    (hA : ∀ t > c, 0 ≤ A t)
    (hCS : ∀ t > c, J₁ t ^ 2 ≤ 4 * J t * A t)
    (hPoincare : ∀ t > c, J t / 4 ≤ B t)
    (hEnergy : ∀ t > c, 2 * (A t + B t) - C ≤ J₂ t)
    {a b : ℝ} (ha : c < a) (hab : a ≤ b) :
    Real.sqrt (J b + η) - Real.sqrt η ≤
      Real.sqrt M * Real.exp (-(b - a) / 2) + 2 * C / Real.sqrt η := by
  let r := Real.sqrt η
  let s : ℝ → ℝ := fun t ↦ Real.sqrt (J t + η)
  let z : ℝ → ℝ := fun t ↦ s t - r - 2 * C / r
  let v : ℝ → ℝ := fun t ↦ J₁ t / (2 * s t)
  let d : ℝ → ℝ := fun t ↦ J₂ t / (2 * s t) - J₁ t ^ 2 / (4 * s t ^ 3)
  have hr : 0 < r := Real.sqrt_pos.2 hη
  have hrsq : r ^ 2 = η := Real.sq_sqrt hη.le
  have hspos (t : ℝ) (ht : c < t) : 0 < s t :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (hJ t ht).1 hη)
  have hssq (t : ℝ) (ht : c < t) : s t ^ 2 = J t + r ^ 2 := by
    rw [hrsq]
    exact Real.sq_sqrt (add_nonneg (hJ t ht).1 hη.le)
  have hsd (t : ℝ) (ht : c < t) : HasDerivAt s (v t) t := by
    exact ((hJ₁ t ht).add_const η).sqrt
      (add_pos_of_nonneg_of_pos (hJ t ht).1 hη).ne'
  have hzd (t : ℝ) (ht : c < t) : HasDerivAt z (v t) t := by
    exact ((hsd t ht).sub_const r).sub_const (2 * C / r)
  have hvd (t : ℝ) (ht : c < t) : HasDerivAt v (d t) t := by
    have hn : 2 * s t ≠ 0 := mul_ne_zero (by norm_num) (hspos t ht).ne'
    refine ((hJ₂ t ht).div ((hsd t ht).const_mul 2) hn).congr_deriv ?_
    dsimp [v, d]
    field_simp [(hspos t ht).ne']
    ring
  have hzbound (t : ℝ) (ht : c < t) : z t ≤ Real.sqrt M := by
    have hMroot : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
    have hMrootSq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
    have hs_le : s t ≤ Real.sqrt M + r := by
      by_contra! h
      have hprod := mul_pos (sub_pos.mpr h)
        (show 0 < s t + (Real.sqrt M + r) by positivity)
      nlinarith [hssq t ht, (hJ t ht).2, mul_nonneg hMroot hr.le]
    dsimp [z]
    linarith [div_nonneg (show 0 ≤ 2 * C by positivity) hr.le]
  have hdd (t : ℝ) (ht : c < t) : z t / 4 ≤ d t :=
    strip_regularized_second_deriv_lower (hJ t ht).1 (hA t ht) hC hr
      (hspos t ht) (hssq t ht) (hCS t ht) (hPoincare t ht) (hEnergy t ht)
  have hDecay := strip_decay_compare hzd hvd hzbound hdd ha hab
  have hFinal := hDecay.trans (mul_le_mul_of_nonneg_left (hzbound a ha)
    (Real.exp_pos (-(b - a) / 2)).le)
  dsimp [z, s, r] at hFinal ⊢
  linarith

/-- Let a positive regularization parameter tend to zero. -/
private lemma sqrt_le_of_regularized_sqrt_sub_le {q R : ℝ}
    (h : ∀ η > 0, Real.sqrt (q + η) - Real.sqrt η ≤ R) :
    Real.sqrt q ≤ R := by
  obtain ⟨e, -, he, helim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hlim : Tendsto (fun n ↦ Real.sqrt (q + e n) - Real.sqrt (e n))
      atTop (𝓝 (Real.sqrt q)) := by
    simpa only [Function.comp_apply, add_zero, Real.sqrt_zero, sub_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add helim)).sub
        (Real.continuous_sqrt.continuousAt.tendsto.comp helim)
  exact le_of_tendsto' hlim (fun n ↦ h (e n) (he n))

/-- Close the ordered cutoff/regularization/left-endpoint limits on a single
fixed compact slice. This is stated with eventual domination by the regularized
family, so no prior global squared integrability is assumed. -/
theorem compact_slice_bound_of_energy_family
    {c b M q : ℝ} (hcb : c < b) (hM : 0 ≤ M) (hq : 0 ≤ q)
    {C : ℕ → ℝ} {J J₁ J₂ A B : ℕ → ℝ → ℝ}
    (hC : ∀ n, 0 ≤ C n) (hClim : Tendsto C atTop (𝓝 0))
    (hJ : ∀ n t, c < t → 0 ≤ J n t ∧ J n t ≤ M)
    (hJ₁ : ∀ n t, c < t → HasDerivAt (J n) (J₁ n t) t)
    (hJ₂ : ∀ n t, c < t → HasDerivAt (J₁ n) (J₂ n t) t)
    (hA : ∀ n t, c < t → 0 ≤ A n t)
    (hCS : ∀ n t, c < t → J₁ n t ^ 2 ≤ 4 * J n t * A n t)
    (hPoincare : ∀ n t, c < t → J n t / 4 ≤ B n t)
    (hEnergy : ∀ n t, c < t → 2 * (A n t + B n t) - C n ≤ J₂ n t)
    (hdom : ∀ᶠ n in atTop, q ≤ J n b) :
    q ≤ M * Real.exp (-(b - c)) := by
  have hl1 (a η : ℝ) (ha : c < a) (hab : a ≤ b) (hη : 0 < η) :
      Real.sqrt (q + η) - Real.sqrt η ≤ Real.sqrt M * Real.exp (-(b - a) / 2) := by
    have hlim : Tendsto (fun n ↦ Real.sqrt M * Real.exp (-(b - a) / 2) +
        2 * C n / Real.sqrt η) atTop
        (𝓝 (Real.sqrt M * Real.exp (-(b - a) / 2))) := by
      simpa only [mul_zero, zero_div, add_zero] using
        tendsto_const_nhds.add ((hClim.const_mul 2).div_const (Real.sqrt η))
    apply ge_of_tendsto hlim
    filter_upwards [hdom] with n hn
    exact (sub_le_sub_right (Real.sqrt_le_sqrt (show q + η ≤ J n b + η by linarith [hn])) _).trans
      (strip_energy_decay hM (hC n) hη (hJ n) (hJ₁ n) (hJ₂ n) (hA n)
        (hCS n) (hPoincare n) (hEnergy n) ha hab)
  have hl2 (a : ℝ) (ha : c < a) (hab : a ≤ b) :
      Real.sqrt q ≤ Real.sqrt M * Real.exp (-(b - a) / 2) :=
    sqrt_le_of_regularized_sqrt_sub_le (fun η hη ↦ hl1 a η ha hab hη)
  let a : ℕ → ℝ := fun n ↦ c + (b - c) * (1 / ((n : ℝ) + 1))
  have ha (n : ℕ) : c < a n := by
    dsimp [a]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hcb) (by positivity))
  have hab (n : ℕ) : a n ≤ b := by
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hh := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hcb.le)
    dsimp [a]
    linarith
  have halim : Tendsto a atTop (𝓝 c) := by
    simpa [a] using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - c))
  have hlim : Tendsto (fun n ↦ Real.sqrt M * Real.exp (-(b - a n) / 2))
      atTop (𝓝 (Real.sqrt M * Real.exp (-(b - c) / 2))) :=
    ((Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds.sub halim).neg.div_const 2))).const_mul (Real.sqrt M)
  have hsqrt := ge_of_tendsto' hlim (fun n ↦ hl2 (a n) (ha n) (hab n))
  have hsq : Real.sqrt q ^ 2 ≤
      (Real.sqrt M * Real.exp (-(b - c) / 2)) ^ 2 := by
    have hnonneg := Real.sqrt_nonneg q
    have huppernonneg : 0 ≤ Real.sqrt M * Real.exp (-(b - c) / 2) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (add_nonneg huppernonneg hnonneg)]
  have he : Real.exp (-(b - c) / 2) ^ 2 = Real.exp (-(b - c)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [Real.sq_sqrt hq, mul_pow, Real.sq_sqrt hM, he] at hsq
  exact hsq

end PaperLib.EuclideanSpace.KovalevLine
