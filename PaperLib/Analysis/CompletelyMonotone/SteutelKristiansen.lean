/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompletelyMonotone.LogCompletelyMonotone

import PaperLib.Analysis.CompletelyMonotone.LogMonotoneLimit
import PaperLib.Analysis.Matrix.QuadraticPencilMajorization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

/-!
# Steutel–Kristiansen Inclusion $\mathcal{S}_2 \setminus \{0\} \subseteq \mathcal{LCM}$

This module proves unconditionally under standard Lean axioms the classical theorem of F. W.
Steutel and G. K. Kristiansen (Kristiansen 1994, *Ann. Probab.* **22**, 442–452; Berg, Koumandos,
and Pedersen 2021, *Math. Nachr.* **294**, 426–449, Theorem 2.1): every generalized Stieltjes
function of order $2$ that does not vanish identically on $(0, \infty)$ is logarithmically
completely monotone ($\mathcal{S}_2 \setminus \{0\} \subseteq \mathcal{LCM}$). Consequently, every
complete Bernstein function is a Horn–Bernstein function ($\mathcal{CBF} \subseteq \mathcal{HBF}$).

The proof proceeds in two steps:
1. For any nonempty finite positive mixture $f(t) = \sum_{k=0}^m p_k (t + a_k)^{-2}$ with distinct
   shifts $a_k > 0$, the numerator polynomial $P(z) = \sum_k p_k \prod_{j \neq k} (z + a_j)^2$
   splits into conjugate pairs $(z_j, \bar{z}_j)$ with $\mathrm{Im}(z_j) > 0$ and
   $\mathrm{Re}(z_j) < 0$. By quadratic Hermitian pencil root majorization
   (`Matrix.two_mul_sum_exp_neg_sub_sum_exp_roots_nonneg`), the exponential kernel
   $K(u) = 2 \sum_k e^{-a_k u} - 2 \sum_j \mathrm{Re}(e^{z_j u})$ is nonnegative on $[0, \infty)$,
   and its Laplace transform equals $-f'(s)/f(s)$ for all $s > 0$. Hence $-f'/f$ is completely
   monotone on $(0, \infty)$ and $f \in \mathcal{LCM}$.
2. Every $f \in \mathcal{S}_2 \setminus \{0\}$ is strictly positive and smooth on $(0, \infty)$ and
   is a pointwise limit on $(0, \infty)$ of such finite positive mixtures
   (`CompletelyMonotone.exists_tendsto_fin_sum_inv_add_sq_of_isGenStieltjesFunction_two`), so
   pointwise limit closure (`CompletelyMonotone.isLogCompletelyMonotone_of_tendsto_of_contDiffOn`)
   yields $f \in \mathcal{LCM}$.

## Main declarations

* `CompletelyMonotone.isLogCompletelyMonotone_fin_sum_inv_add_sq`: every nonempty finite positive
  combination of shifted inverse squares with pairwise distinct positive shifts belongs to
  $\mathcal{LCM}$.
* `CompletelyMonotone.steutel_kristiansen_isLogCompletelyMonotone`: unconditional proof of
  $\mathcal{S}_2 \setminus \{0\} \subseteq \mathcal{LCM}$.
* `CompletelyMonotone.IsGenStieltjesFunction.isLogCompletelyMonotone`: dot-notation corollary
  on `IsGenStieltjesFunction 2 f`.
* `TauCeti.IsCompleteBernsteinFunction.isHornBernsteinFunction`: every complete Bernstein function
  belongs to $\mathcal{HBF}$.
* `CompletelyMonotone.isLogCompletelyMonotone_inv_add_sq`: base case showing
  $t \mapsto ((t + x)^2)^{-1} \in \mathcal{S}_2 \cap \mathcal{LCM}$ for every $x \ge 0$.
* `CompletelyMonotone.zero_isGenStieltjesFunction_two_and_not_isLogCompletelyMonotone`: sharpness
  witness showing that the non-vanishing hypothesis on $(0, \infty)$ is essential, since
  $0 \in \mathcal{S}_2 \setminus \mathcal{LCM}$.

## References

* Christian Berg, *A complete Bernstein function related to the fractal dimension of Pascal's
  pyramid modulo a prime*, arXiv:2402.08378 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal
open TauCeti

namespace CompletelyMonotone

/-! ### Auxiliary lemmas for finite order-2 Stieltjes mixtures -/

private lemma re_lt_zero_of_root_rationalStieltjesTwoPoly {m : ℕ}
    {a p : Fin (m + 1) → ℝ} (ha_pos : ∀ k, 0 < a k) (hp_pos : ∀ k, 0 < p k)
    {z : ℂ} (hz_im : 0 < z.im) (hroot : (Matrix.rationalStieltjesTwoPoly (-a) p).eval z = 0) :
    z.re < 0 := by
  by_contra hre
  push Not at hre
  have hadd_ne : ∀ k : Fin (m + 1), z + (a k : ℂ) ≠ 0 := fun k h0 ↦ by
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at this
    linarith
  have hprod_ne : ∏ l : Fin (m + 1), (z + (a l : ℂ)) ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ pow_ne_zero 2 (hadd_ne l)
  have hterm_im : ∀ k : Fin (m + 1),
      ((p k : ℂ) * ((z + (a k : ℂ)) ^ 2)⁻¹).im < 0 := fun k ↦ by
    have hsq_im : 0 < ((z + (a k : ℂ)) ^ 2).im := by
      rw [sq, Complex.mul_im]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      nlinarith [ha_pos k]
    have hnsq_pos : 0 < Complex.normSq ((z + (a k : ℂ)) ^ 2) :=
      Complex.normSq_pos.mpr (pow_ne_zero 2 (hadd_ne k))
    rw [Complex.im_ofReal_mul, Complex.inv_im]
    exact mul_neg_of_pos_of_neg (hp_pos k) (div_neg_of_neg_of_pos (neg_neg_of_pos hsq_im) hnsq_pos)
  have hsum_im : (∑ k : Fin (m + 1), (p k : ℂ) * ((z + (a k : ℂ)) ^ 2)⁻¹).im < 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_neg (fun k _ ↦ hterm_im k) Finset.univ_nonempty
  have hsum_ne : ∑ k : Fin (m + 1), (p k : ℂ) * ((z + (a k : ℂ)) ^ 2)⁻¹ ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0
    simp only [Complex.zero_im] at this
    linarith
  have heval_eq : (Matrix.rationalStieltjesTwoPoly (-a) p).eval z =
      (∏ l : Fin (m + 1), (z + (a l : ℂ)) ^ 2) *
        ∑ k : Fin (m + 1), (p k : ℂ) * ((z + (a k : ℂ)) ^ 2)⁻¹ := by
    rw [Matrix.rationalStieltjesTwoPoly_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit : ∏ l : Fin (m + 1), (z + (a l : ℂ)) ^ 2 =
        (z + (a k : ℂ)) ^ 2 * ∏ l ∈ Finset.univ.erase k, (z + (a l : ℂ)) ^ 2 :=
      (Finset.mul_prod_erase Finset.univ (fun l ↦ (z + (a l : ℂ)) ^ 2) (Finset.mem_univ k)).symm
    have hneg : ∀ l : Fin (m + 1), z - ((-a l : ℝ) : ℂ) = z + (a l : ℂ) := fun l ↦ by
      simp [sub_neg_eq_add]
    simp only [Pi.neg_apply, hneg]
    rw [hsplit]
    have hne : (z + (a k : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (hadd_ne k)
    field_simp [hadd_ne k, hne]
  rw [heval_eq] at hroot
  exact mul_ne_zero hprod_ne hsum_ne hroot

private lemma integral_Ioi_cexp_mul {w : ℂ} (hw : w.re < 0) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (w * (u : ℂ)) = -w⁻¹ := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ w⁻¹ * Complex.exp (w * (x : ℂ)))
        (Complex.exp (w * (u : ℂ))) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ w * (x : ℂ)) w u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul w
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (w * (x : ℂ)))
        (Complex.exp (w * (u : ℂ)) * w) u := hlin.cexp
    refine (hexp.const_mul w⁻¹).congr_deriv ?_
    field_simp [hw_ne]
  have hint : IntegrableOn (fun x : ℝ ↦ Complex.exp (w * (x : ℂ))) (Ioi 0) := by
    have hreal : IntegrableOn (fun x : ℝ ↦ Real.exp (w.re * x)) (Ioi 0) := by
      simpa using exp_neg_integrableOn_Ioi 0 (neg_pos.mpr hw)
    refine hreal.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have htend : Tendsto (fun x : ℝ ↦ w⁻¹ * Complex.exp (w * (x : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre_tend : Tendsto (fun x : ℝ ↦ ‖w⁻¹‖ * Real.exp (w.re * x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ w.re * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg hw tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ‖w⁻¹‖
    refine hre_tend.congr fun x ↦ ?_
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hval

private lemma integrableOn_exp_neg_mul_cexp_re {s : ℝ} {z : ℂ} (hs : 0 < s) (hz : z.re < 0) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * (Complex.exp (z * (u : ℂ))).re) (Ioi 0) := by
  have hreal : IntegrableOn (fun u : ℝ ↦ Real.exp (-(s - z.re) * u)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 (by linarith)
  refine hreal.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hre_le : |(Complex.exp (z * (u : ℂ))).re| ≤ Real.exp (z.re * u) := by
    calc |(Complex.exp (z * (u : ℂ))).re|
        ≤ ‖Complex.exp (z * (u : ℂ))‖ := Complex.abs_re_le_norm _
      _ = Real.exp (z.re * u) := by
          rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            sub_zero]
  calc Real.exp (-s * u) * |(Complex.exp (z * (u : ℂ))).re|
      ≤ Real.exp (-s * u) * Real.exp (z.re * u) :=
        mul_le_mul_of_nonneg_left hre_le (Real.exp_pos _).le
    _ = Real.exp (-(s - z.re) * u) := by rw [← Real.exp_add]; congr 1; ring

private lemma integral_Ioi_exp_neg_mul_cexp_re {s : ℝ} {z : ℂ} (hs : 0 < s) (hz : z.re < 0) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * (Complex.exp (z * (u : ℂ))).re =
      (((s : ℂ) - z)⁻¹).re := by
  let w : ℂ := z - (s : ℂ)
  have hw : w.re < 0 := by simp [w]; linarith
  have hint_c : IntegrableOn (fun u : ℝ ↦ Complex.exp (w * (u : ℂ))) (Ioi 0) := by
    have hreal : IntegrableOn (fun u : ℝ ↦ Real.exp (w.re * u)) (Ioi 0) := by
      simpa using exp_neg_integrableOn_Ioi 0 (neg_pos.mpr hw)
    refine hreal.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hre_comm : (∫ u in Ioi (0 : ℝ), Complex.exp (w * (u : ℂ))).re =
      ∫ u in Ioi (0 : ℝ), (Complex.exp (w * (u : ℂ))).re := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint_c).symm
  have hpt : ∀ u : ℝ,
      Real.exp (-s * u) * (Complex.exp (z * (u : ℂ))).re = (Complex.exp (w * (u : ℂ))).re :=
    fun u ↦ by
      have hexp : Complex.exp (w * (u : ℂ)) =
          ((Real.exp (-s * u) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        dsimp [w]
        push_cast
        ring
      rw [hexp, Complex.re_ofReal_mul]
  simp_rw [hpt]
  rw [← hre_comm, integral_Ioi_cexp_mul hw]
  have hneg_w : -w⁻¹ = ((s : ℂ) - z)⁻¹ := by
    dsimp [w]
    rw [← inv_neg, neg_sub]
  rw [hneg_w]

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {g g' : ι → ℝ → ℂ} {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (g i) (g' i x) x) :
    HasDerivAt (fun u : ℝ ↦ ∏ i ∈ s, g i u)
      (∑ i ∈ s, (∏ j ∈ s.erase i, g j x) * g' i x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℂ)
  | insert a t ha ih =>
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hmul : HasDerivAt (fun u : ℝ ↦ g a u * ∏ i ∈ t, g i u)
        (g' a x * (∏ i ∈ t, g i x) + g a x * ∑ i ∈ t, (∏ j ∈ t.erase i, g j x) * g' i x) x :=
      h1.mul h2
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · rw [Finset.prod_insert ha]
    · rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, mul_comm (g' a x)]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : a ≠ i := fun h0 ↦ ha (h0 ▸ hi)
      rw [Finset.erase_insert_of_ne hia, Finset.prod_insert (by simp [ha]), mul_assoc]

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {A : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun u : ℝ ↦ ∑ i ∈ s, f i u) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : IntegrableOn (fun u : ℝ ↦ f a u + ∑ i ∈ t, f i u) A := h1.add h2
    exact hadd.congr (ae_of_all _ fun u ↦ (Finset.sum_insert (f := fun i ↦ f i u) ha).symm)

private lemma setIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {A : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    ∫ u in A, (∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in A, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 (integrableOn_finset_sum' t h2), ih h2]

private lemma neg_deriv_div_fin_sum_inv_add_sq {m : ℕ} {a p : Fin (m + 1) → ℝ}
    (ha_pos : ∀ k, 0 < a k) (hp_pos : ∀ k, 0 < p k)
    {z : Fin m → ℂ} (hz_re : ∀ j, (z j).re < 0)
    (hfac : Matrix.rationalStieltjesTwoPoly (-a) p =
      ∏ j : Fin m, ((Polynomial.X - Polynomial.C (z j)) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ (z j)))))
    {s : ℝ} (hs : 0 < s) :
    -(deriv (fun t ↦ ∑ k : Fin (m + 1), p k * ((t + a k) ^ 2)⁻¹) s) /
        (∑ k : Fin (m + 1), p k * ((s + a k) ^ 2)⁻¹) =
      2 * ∑ k : Fin (m + 1), (s + a k)⁻¹ - 2 * ∑ j : Fin m, (((s : ℂ) - z j)⁻¹).re := by
  let f : ℝ → ℝ := fun t ↦ ∑ k : Fin (m + 1), p k * ((t + a k) ^ 2)⁻¹
  change -(deriv f s) / f s = _
  have hfs_pos : 0 < f s :=
    Finset.sum_pos
      (fun k _ ↦ mul_pos (hp_pos k) (inv_pos.mpr (sq_pos_of_pos (by linarith [ha_pos k]))))
      Finset.univ_nonempty
  have hfs_ne : (f s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfs_pos.ne'
  have hsa_ne : ∀ k : Fin (m + 1), (s : ℂ) + (a k : ℂ) ≠ 0 := fun k ↦ by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [ha_pos k])
  have hsz_ne : ∀ j : Fin m, (s : ℂ) - z j ≠ 0 := fun j h0 ↦ by
    have := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith [hz_re j]
  have hszc_ne : ∀ j : Fin m, (s : ℂ) - starRingEnd ℂ (z j) ≠ 0 := fun j h0 ↦ by
    have := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.conj_re, Complex.zero_re] at this
    linarith [hz_re j]
  -- Derivative of `f` at `s`.
  have hdf : HasDerivAt f (deriv f s) s := by
    have hd_sum : HasDerivAt f
        (∑ k : Fin (m + 1), p k * (-(2 * (s + a k)) / ((s + a k) ^ 2) ^ 2)) s := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hlin : HasDerivAt (fun u : ℝ ↦ u + a k) 1 s := by
        simpa using (hasDerivAt_id s).add_const (a k)
      have hsq : HasDerivAt (fun u : ℝ ↦ (u + a k) ^ 2) (2 * (s + a k)) s := by
        simpa [sq, two_mul] using hlin.fun_mul hlin
      have hinv : HasDerivAt (fun u : ℝ ↦ ((u + a k) ^ 2)⁻¹)
          (-(2 * (s + a k)) / ((s + a k) ^ 2) ^ 2) s :=
        hsq.inv (pow_ne_zero 2 (by linarith [ha_pos k]))
      exact hinv.const_mul (p k)
    exact hd_sum.deriv ▸ hd_sum
  let Q : ℝ → ℂ := fun u ↦ ∏ k : Fin (m + 1), ((u : ℂ) + (a k : ℂ)) ^ 2
  have hQ_ne : Q s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 (hsa_ne k)
  -- Derivative of `Q` at `s`.
  have hdQ : HasDerivAt Q (Q s * (2 * ∑ k : Fin (m + 1), ((s : ℂ) + (a k : ℂ))⁻¹)) s := by
    have hd_prod : HasDerivAt Q
        (∑ k : Fin (m + 1),
          (∏ l ∈ Finset.univ.erase k, ((s : ℂ) + (a l : ℂ)) ^ 2) *
            (2 * ((s : ℂ) + (a k : ℂ)))) s := by
      refine hasDerivAt_finset_prod Finset.univ
        (g := fun k u ↦ ((u : ℂ) + (a k : ℂ)) ^ 2)
        (g' := fun k u ↦ 2 * ((u : ℂ) + (a k : ℂ))) fun k _ ↦ ?_
      have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + (a k : ℂ)) 1 s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const (a k : ℂ)
      simpa [sq, two_mul] using hlin.fun_mul hlin
    refine hd_prod.congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit : Q s = ((s : ℂ) + (a k : ℂ)) ^ 2 *
        ∏ l ∈ Finset.univ.erase k, ((s : ℂ) + (a l : ℂ)) ^ 2 :=
      (Finset.mul_prod_erase Finset.univ (fun l ↦ ((s : ℂ) + (a l : ℂ)) ^ 2)
        (Finset.mem_univ k)).symm
    rw [hsplit]
    have hne : (s : ℂ) + (a k : ℂ) ≠ 0 := hsa_ne k
    field_simp [hne]
  -- `P(u) = Q(u) * (f u : ℂ)` for `u > 0`, hence in a neighborhood of `s`.
  let P_eval : ℝ → ℂ := fun u ↦ (Matrix.rationalStieltjesTwoPoly (-a) p).eval (u : ℂ)
  have hPQf_ev : P_eval =ᶠ[𝓝 s] fun u : ℝ ↦ Q u * (f u : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with u (hu : 0 < u)
    dsimp [P_eval, Q, f]
    rw [Matrix.rationalStieltjesTwoPoly_eval, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit : ∏ l : Fin (m + 1), ((u : ℂ) + (a l : ℂ)) ^ 2 =
        ((u : ℂ) + (a k : ℂ)) ^ 2 * ∏ l ∈ Finset.univ.erase k, ((u : ℂ) + (a l : ℂ)) ^ 2 :=
      (Finset.mul_prod_erase Finset.univ (fun l ↦ ((u : ℂ) + (a l : ℂ)) ^ 2)
        (Finset.mem_univ k)).symm
    have hneg : ∀ l : Fin (m + 1), (u : ℂ) - ((-a l : ℝ) : ℂ) = (u : ℂ) + (a l : ℂ) := fun l ↦ by
      simp [sub_neg_eq_add]
    simp only [Pi.neg_apply, hneg]
    rw [hsplit]
    have hua_ne : (u : ℂ) + (a k : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith [ha_pos k])
    push_cast
    field_simp [hua_ne]
  have hPQf_s : P_eval s = Q s * (f s : ℂ) := hPQf_ev.eq_of_nhds
  -- First derivative expression for `P_eval` at `s`.
  have hdP1 : HasDerivAt P_eval
      (Q s * (2 * ∑ k : Fin (m + 1), ((s : ℂ) + (a k : ℂ))⁻¹) * (f s : ℂ) +
        Q s * ((deriv f s : ℝ) : ℂ)) s :=
    (hdQ.mul hdf.ofReal_comp).congr_of_eventuallyEq hPQf_ev
  -- Second derivative expression for `P_eval` from the root factorization `hfac`.
  have hP_fac_fn : P_eval = fun u : ℝ ↦
      ∏ j : Fin m, (((u : ℂ) - z j) * ((u : ℂ) - starRingEnd ℂ (z j))) := by
    ext u
    dsimp [P_eval]
    rw [hfac, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  have hdP2 : HasDerivAt P_eval
      (P_eval s * ∑ j : Fin m, (((s : ℂ) - z j)⁻¹ + ((s : ℂ) - starRingEnd ℂ (z j))⁻¹)) s := by
    rw [hP_fac_fn]
    have hd_prod : HasDerivAt
        (fun u : ℝ ↦ ∏ j : Fin m, (((u : ℂ) - z j) * ((u : ℂ) - starRingEnd ℂ (z j))))
        (∑ j : Fin m,
          (∏ l ∈ Finset.univ.erase j, (((s : ℂ) - z l) * ((s : ℂ) - starRingEnd ℂ (z l)))) *
            (((s : ℂ) - starRingEnd ℂ (z j)) + ((s : ℂ) - z j))) s := by
      refine hasDerivAt_finset_prod Finset.univ
        (g := fun j u ↦ ((u : ℂ) - z j) * ((u : ℂ) - starRingEnd ℂ (z j)))
        (g' := fun j u ↦ ((u : ℂ) - starRingEnd ℂ (z j)) + ((u : ℂ) - z j)) fun j _ ↦ ?_
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) - z j) 1 s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).sub_const (z j)
      have h2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) - starRingEnd ℂ (z j)) 1 s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).sub_const (starRingEnd ℂ (z j))
      simpa [one_mul, mul_one] using h1.fun_mul h2
    refine hd_prod.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    have hsplit : (∏ l : Fin m, (((s : ℂ) - z l) * ((s : ℂ) - starRingEnd ℂ (z l)))) =
        (((s : ℂ) - z j) * ((s : ℂ) - starRingEnd ℂ (z j))) *
          ∏ l ∈ Finset.univ.erase j, (((s : ℂ) - z l) * ((s : ℂ) - starRingEnd ℂ (z l))) :=
      (Finset.mul_prod_erase Finset.univ
        (fun l ↦ ((s : ℂ) - z l) * ((s : ℂ) - starRingEnd ℂ (z l))) (Finset.mem_univ j)).symm
    rw [hsplit]
    have h1 := hsz_ne j
    have h2 := hszc_ne j
    field_simp [h1, h2]
  -- Equate the two derivatives and solve for `-(deriv f s) / f s`.
  have huniq := hdP1.unique hdP2
  rw [hPQf_s] at huniq
  have hcomplex : ((-(deriv f s) / f s : ℝ) : ℂ) =
      2 * ∑ k : Fin (m + 1), ((s : ℂ) + (a k : ℂ))⁻¹ -
        ∑ j : Fin m, (((s : ℂ) - z j)⁻¹ + ((s : ℂ) - starRingEnd ℂ (z j))⁻¹) := by
    have hdiv : (Q s * (f s : ℂ)) *
        (2 * ∑ k : Fin (m + 1), ((s : ℂ) + (a k : ℂ))⁻¹ + ((deriv f s : ℝ) : ℂ) / (f s : ℂ)) =
        (Q s * (f s : ℂ)) *
          ∑ j : Fin m, (((s : ℂ) - z j)⁻¹ + ((s : ℂ) - starRingEnd ℂ (z j))⁻¹) := by
      calc (Q s * (f s : ℂ)) *
              (2 * ∑ k : Fin (m + 1), ((s : ℂ) + (a k : ℂ))⁻¹ + ((deriv f s : ℝ) : ℂ) / (f s : ℂ))
          = Q s * (2 * ∑ k : Fin (m + 1), ((s : ℂ) + (a k : ℂ))⁻¹) * (f s : ℂ) +
              Q s * ((deriv f s : ℝ) : ℂ) := by
            field_simp [hfs_ne]
        _ = (Q s * (f s : ℂ)) *
              ∑ j : Fin m, (((s : ℂ) - z j)⁻¹ + ((s : ℂ) - starRingEnd ℂ (z j))⁻¹) := huniq
    have hcancel := mul_left_cancel₀ (mul_ne_zero hQ_ne hfs_ne) hdiv
    push_cast
    linear_combination -hcancel
  have hre_eq := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re, Complex.sub_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum] at hre_eq
  rw [hre_eq]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.ofReal_add, ← Complex.ofReal_inv, Complex.ofReal_re]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : ((s : ℂ) - starRingEnd ℂ (z j))⁻¹ = starRingEnd ℂ (((s : ℂ) - z j)⁻¹) := by
      simp
    rw [hconj, Complex.add_re, Complex.conj_re]
    ring

/-! ### Finite order-2 Stieltjes mixtures are logarithmically completely monotone -/

/-- Every nonempty finite positive combination of shifted inverse squares
$f(t) = \sum_{k=0}^m p_k ((t + a_k)^2)^{-1}$ with pairwise distinct positive shifts $a_k > 0$
and positive weights $p_k > 0$ is logarithmically completely monotone. -/
theorem isLogCompletelyMonotone_fin_sum_inv_add_sq {m : ℕ} {a p : Fin (m + 1) → ℝ}
    (ha_inj : Function.Injective a) (ha_pos : ∀ k, 0 < a k) (hp_pos : ∀ k, 0 < p k) :
    IsLogCompletelyMonotone (fun t : ℝ ↦ ∑ k : Fin (m + 1), p k * ((t + a k) ^ 2)⁻¹) := by
  let S : ℝ := ∑ k : Fin (m + 1), p k
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ hp_pos k) Finset.univ_nonempty
  let q : Fin (m + 1) → ℝ := fun k ↦ p k / S
  have hq_pos : ∀ k, 0 < q k := fun k ↦ div_pos (hp_pos k) hS_pos
  have hq_sum : ∑ k : Fin (m + 1), q k = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  suffices hnorm : IsLogCompletelyMonotone
      (fun t : ℝ ↦ ∑ k : Fin (m + 1), q k * ((t + a k) ^ 2)⁻¹) by
    refine (hnorm.smul hS_pos).congr fun t _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hS_pos.ne']
  let g : ℝ → ℝ := fun t ↦ ∑ k : Fin (m + 1), q k * ((t + a k) ^ 2)⁻¹
  have hg_pos : ∀ t : ℝ, 0 < t → 0 < g t := fun t ht ↦
    Finset.sum_pos
      (fun k _ ↦ mul_pos (hq_pos k) (inv_pos.mpr (sq_pos_of_pos (by linarith [ha_pos k]))))
      Finset.univ_nonempty
  have hg_smooth : ContDiffOn ℝ ∞ g (Ioi 0) := by
    refine ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul ?_
    intro t ht
    have hta : t + a k ≠ 0 := (by linarith [mem_Ioi.mp ht, ha_pos k] : 0 < t + a k).ne'
    exact (((contDiffAt_id.add contDiffAt_const).pow 2).inv (pow_ne_zero 2 hta)).contDiffWithinAt
  -- Obtain the upper-half-plane roots of `rationalStieltjesTwoPoly (-a) q`.
  have hneg_inj : Function.Injective (-a) := neg_injective.comp ha_inj
  obtain ⟨z, hz_im, hfac⟩ :=
    Matrix.exists_upperHalfPlane_roots_rationalStieltjesTwoPoly (-a) q hneg_inj hq_pos hq_sum
  have hz_re : ∀ j : Fin m, (z j).re < 0 := fun j ↦ by
    refine re_lt_zero_of_root_rationalStieltjesTwoPoly ha_pos hq_pos (hz_im j) ?_
    rw [hfac, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  -- Define the nonnegative exponential kernel `K` and its representing measure `μ`.
  let K : ℝ → ℝ := fun u ↦
    2 * ∑ k : Fin (m + 1), Real.exp (-a k * u) -
      2 * ∑ j : Fin m, (Complex.exp (z j * (u : ℂ))).re
  have hK_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ K u := fun u hu ↦
    Matrix.two_mul_sum_exp_neg_sub_sum_exp_roots_nonneg ha_pos hq_pos hq_sum hz_im hfac hu
  have hK_meas : Measurable K := by fun_prop
  have hK_int : ∀ s : ℝ, 0 < s → IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * K u) (Ioi 0) := by
    intro s hs
    have h1 : IntegrableOn
        (fun u : ℝ ↦ ∑ k : Fin (m + 1), (2 : ℝ) * Real.exp (-(s + a k) * u)) (Ioi 0) :=
      integrableOn_finset_sum' _ fun k _ ↦
        (exp_neg_integrableOn_Ioi 0 (by linarith [ha_pos k])).const_mul 2
    have h2 : IntegrableOn
        (fun u : ℝ ↦ ∑ j : Fin m, (2 : ℝ) * (Real.exp (-s * u) * (Complex.exp (z j * (u : ℂ))).re))
        (Ioi 0) :=
      integrableOn_finset_sum' _ fun j _ ↦
        (integrableOn_exp_neg_mul_cexp_re hs (hz_re j)).const_mul 2
    refine (h1.sub h2).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp [K]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show Real.exp (-s * u) * 2 * Real.exp (-a k * u) =
          2 * (Real.exp (-s * u) * Real.exp (-a k * u)) by ring, ← Real.exp_add]
      congr 2; ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  have hK_laplace : ∀ s : ℝ, 0 < s →
      ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * K u = -(deriv g s) / g s := by
    intro s hs
    have hrewrite : ∀ u : ℝ, Real.exp (-s * u) * K u =
        (∑ k : Fin (m + 1), (2 : ℝ) * Real.exp (-(s + a k) * u)) -
          (∑ j : Fin m, (2 : ℝ) * (Real.exp (-s * u) * (Complex.exp (z j * (u : ℂ))).re)) := by
      intro u
      dsimp [K]
      rw [mul_sub, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show Real.exp (-s * u) * 2 * Real.exp (-a k * u) =
            2 * (Real.exp (-s * u) * Real.exp (-a k * u)) by ring, ← Real.exp_add]
        congr 2; ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    simp_rw [hrewrite]
    have h1_int : ∀ k : Fin (m + 1),
        IntegrableOn (fun u : ℝ ↦ (2 : ℝ) * Real.exp (-(s + a k) * u)) (Ioi 0) := fun k ↦
      (exp_neg_integrableOn_Ioi 0 (by linarith [ha_pos k])).const_mul 2
    have h2_int : ∀ j : Fin m,
        IntegrableOn (fun u : ℝ ↦ (2 : ℝ) * (Real.exp (-s * u) * (Complex.exp (z j * (u : ℂ))).re))
          (Ioi 0) := fun j ↦
      (integrableOn_exp_neg_mul_cexp_re hs (hz_re j)).const_mul 2
    rw [integral_sub (integrableOn_finset_sum' _ fun k _ ↦ h1_int k)
        (integrableOn_finset_sum' _ fun j _ ↦ h2_int j),
      setIntegral_finset_sum' _ fun k _ ↦ h1_int k,
      setIntegral_finset_sum' _ fun j _ ↦ h2_int j]
    have hsum1 : ∑ k : Fin (m + 1), ∫ u in Ioi (0 : ℝ), (2 : ℝ) * Real.exp (-(s + a k) * u) =
        2 * ∑ k : Fin (m + 1), (s + a k)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]
      have hre_k : ((-a k : ℝ) : ℂ).re < 0 := by simpa using ha_pos k
      have hk_eq := integral_Ioi_exp_neg_mul_cexp_re hs hre_k
      have hfun : (fun u : ℝ ↦ Real.exp (-(s + a k) * u)) =
          fun u : ℝ ↦ Real.exp (-s * u) * (Complex.exp (((-a k : ℝ) : ℂ) * (u : ℂ))).re := by
        ext u
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re, ← Real.exp_add]
        congr 1; ring
      rw [hfun, hk_eq, Complex.ofReal_neg, sub_neg_eq_add, ← Complex.ofReal_add,
        ← Complex.ofReal_inv, Complex.ofReal_re]
    have hsum2 : ∑ j : Fin m,
          ∫ u in Ioi (0 : ℝ), (2 : ℝ) * (Real.exp (-s * u) * (Complex.exp (z j * (u : ℂ))).re) =
        2 * ∑ j : Fin m, (((s : ℂ) - z j)⁻¹).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_Ioi_exp_neg_mul_cexp_re hs (hz_re j)]
    rw [hsum1, hsum2, neg_deriv_div_fin_sum_inv_add_sq ha_pos hq_pos hz_re hfac hs]
  -- Package `K` as a Borel measure on `ℝ≥0` representing `-g' / g` via Laplace transform.
  let ν : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun u ↦ ENNReal.ofReal (K u))
  let μ : Measure ℝ≥0 := ν.map Real.toNNReal
  have hrep : RepresentsLaplaceOnIoi μ (fun s ↦ -(deriv g s) / g s) := by
    rw [representsLaplaceOnIoi_iff]
    have hint_ν : ∀ s : ℝ, 0 < s →
        Integrable (fun u : ℝ ↦ Real.exp (-(s * (u.toNNReal : ℝ)))) ν := by
      intro s hs
      rw [integrable_withDensity_iff_integrable_smul₀' hK_meas.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (hK_int s hs).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hK_nonneg u hu.le),
        Real.coe_toNNReal u hu.le, neg_mul]
      ring
    constructor
    · intro s hs
      exact (integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable).mpr
        (hint_ν s hs)
    · intro s hs
      rw [laplaceTransform_apply,
        integral_map measurable_real_toNNReal.aemeasurable (by fun_prop)]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hK_meas.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      rw [← hK_laplace s hs]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards with u (hu : 0 < u)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hK_nonneg u hu.le),
        Real.coe_toNNReal u hu.le, neg_mul]
      ring
  exact isLogCompletelyMonotone_iff.mpr ⟨hg_pos, hg_smooth, hrep.isCompletelyMonotoneOnIoi⟩

/-! ### Steutel–Kristiansen theorem -/

/-- **Steutel–Kristiansen Theorem** (Kristiansen 1994, *Ann. Probab.* **22**, 442–452; Berg,
Koumandos, and Pedersen 2021, *Math. Nachr.* **294**, 426–449, Theorem 2.1): every generalized
Stieltjes function of order $2$ that does not vanish identically on $(0, \infty)$ is
logarithmically completely monotone ($\mathcal{S}_2 \setminus \{0\} \subseteq \mathcal{LCM}$).
In particular, the non-vanishing hypothesis `∃ t > 0, f t ≠ 0` is sharp because the zero
function belongs to $\mathcal{S}_2$ but not to $\mathcal{LCM}$. -/
theorem steutel_kristiansen_isLogCompletelyMonotone {f : ℝ → ℝ}
    (hf : IsGenStieltjesFunction 2 f) (hne : ∃ t : ℝ, 0 < t ∧ f t ≠ 0) :
    IsLogCompletelyMonotone f := by
  obtain ⟨m, a, p, ha_inj, ha_pos, hp_pos, hlim⟩ :=
    exists_tendsto_fin_sum_inv_add_sq_of_isGenStieltjesFunction_two hf hne
  exact isLogCompletelyMonotone_of_tendsto_of_contDiffOn
    (Eventually.of_forall fun n ↦
      isLogCompletelyMonotone_fin_sum_inv_add_sq (ha_inj n) (ha_pos n) (hp_pos n))
    hlim (hf.pos_of_exists_ne_zero hne) hf.isCompletelyMonotoneOnIoi.contDiffOn

/-! ### Corollaries -/

/-- Dot-notation wrapper for `CompletelyMonotone.steutel_kristiansen_isLogCompletelyMonotone`. -/
theorem IsGenStieltjesFunction.isLogCompletelyMonotone {f : ℝ → ℝ}
    (hf : IsGenStieltjesFunction 2 f) (hne : ∃ t : ℝ, 0 < t ∧ f t ≠ 0) :
    IsLogCompletelyMonotone f :=
  steutel_kristiansen_isLogCompletelyMonotone hf hne

/-- Every complete Bernstein function is a Horn–Bernstein function
($\mathcal{CBF} \subseteq \mathcal{HBF}$): a constant function on $[0, \infty)$ is in
$\mathcal{HBF}$ by definition, whereas a non-constant complete Bernstein function has nonzero
derivative $f' \in \mathcal{S}_2 \setminus \{0\} \subseteq \mathcal{LCM}$. -/
theorem _root_.TauCeti.IsCompleteBernsteinFunction.isHornBernsteinFunction {f : ℝ → ℝ}
    (hf : IsCompleteBernsteinFunction f) : IsHornBernsteinFunction f := by
  have hbf := hf.isBernsteinFunction
  rw [isHornBernsteinFunction_iff]
  refine ⟨hbf.continuousOn, hbf.contDiffOn, fun t ht ↦ hbf.nonneg ht, ?_⟩
  by_cases hconst : ∃ c : ℝ, EqOn f (fun _ ↦ c) (Ici 0)
  · exact Or.inl hconst
  · right
    refine hf.deriv_isGenStieltjesFunction_two.isLogCompletelyMonotone ?_
    by_contra! hderiv_zero
    have hdiff_on : DifferentiableOn ℝ f (Ioi 0) := hbf.contDiffOn.differentiableOn (by simp)
    have hmono : MonotoneOn f (Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0) hdiff_on.continuousOn
        (by simpa [interior_Ioi] using hdiff_on) fun t ht ↦ by
        rw [interior_Ioi] at ht
        exact (hderiv_zero t (mem_Ioi.mp ht)).ge
    have hanti : AntitoneOn f (Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0) hdiff_on.continuousOn
        (by simpa [interior_Ioi] using hdiff_on) fun t ht ↦ by
        rw [interior_Ioi] at ht
        exact (hderiv_zero t (mem_Ioi.mp ht)).le
    have hconst_Ioi : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), f x = f y := fun x hx y hy ↦ by
      rcases le_total x y with hxy | hyx
      · exact le_antisymm (hmono hx hy hxy) (hanti hx hy hxy)
      · exact le_antisymm (hanti hy hx hyx) (hmono hy hx hyx)
    have hf1_eq : ∀ t : ℝ, 0 ≤ t → f t = f 1 := fun t ht ↦ by
      rcases ht.eq_or_lt with rfl | ht_pos
      · have hcont : ContinuousWithinAt f (Ici 0) 0 :=
          hbf.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl)
        have hIoi : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
          (hcont.mono Ioi_subset_Ici_self).tendsto
        have hconst_tendsto : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 1)) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact (hconst_Ioi s hs 1 one_pos).symm)
        exact tendsto_nhds_unique' (nhdsGT_neBot (0 : ℝ)) hIoi hconst_tendsto
      · exact hconst_Ioi t ht_pos 1 one_pos
    exact hconst ⟨f 1, fun t ht ↦ hf1_eq t (mem_Ici.mp ht)⟩

/-! ### Base-case and hypothesis-sharpness witnesses -/

/-- For every $x \ge 0$, the squared shifted reciprocal $t \mapsto ((t + x)^2)^{-1}$ belongs to
$\mathcal{S}_2$ and is logarithmically completely monotone. -/
theorem isLogCompletelyMonotone_inv_add_sq {x : ℝ} (hx : 0 ≤ x) :
    IsGenStieltjesFunction 2 (fun t : ℝ ↦ ((t + x) ^ 2)⁻¹) ∧
      IsLogCompletelyMonotone (fun t : ℝ ↦ ((t + x) ^ 2)⁻¹) := by
  refine ⟨(isGenStieltjesFunction_inv_add_rpow two_pos hx).congr fun t _ ↦ ?_,
    (isLogCompletelyMonotone_inv_add_rpow zero_le_two hx).congr fun t _ ↦ ?_⟩ <;>
    simp

/-- **Hypothesis sharpness witness**: the zero function belongs to $\mathcal{S}_2$ yet fails to be
logarithmically completely monotone, showing that the nonzero condition `∃ t > 0, f t ≠ 0` in
`steutel_kristiansen_isLogCompletelyMonotone` cannot be dropped. Combined with
`exists_isGenStieltjesFunction_three_and_not_isLogCompletelyMonotone`, this shows both the nonzero
hypothesis and order $\lambda = 2$ are sharp. -/
theorem zero_isGenStieltjesFunction_two_and_not_isLogCompletelyMonotone :
    IsGenStieltjesFunction 2 (fun _ : ℝ ↦ 0) ∧ ¬ IsLogCompletelyMonotone (fun _ : ℝ ↦ 0) := by
  refine ⟨isGenStieltjesFunction_const two_pos le_rfl, fun h ↦ ?_⟩
  exact (h.pos one_pos).false

end CompletelyMonotone

end

end
