/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cosine-Product Inequalities and Minimal Convex-Hull Polygons Around Zero

This module develops two geometric and analytic ingredients underlying the Kellogg--Dmitriev--Dynkin
eigenvalue sector theorem and its Hamiltonian-cycle boundary equality characterization:

1. **Concave-cosine tangent inequality and product bound**
   (`PaperLib.Real.cos_lt_cos_sub_sin_mul_of_ne`, `PaperLib.Real.cos_le_cos_sub_sin_mul`,
   `PaperLib.Real.prod_cos_le_pow_cos_of_sum_eq`, `PaperLib.Real.eq_const_of_prod_cos_eq_pow_cos`):
   on $[-\pi/2, \pi/2]$, strict monotonicity of $\sin$ and the Mean Value Theorem yield
   $\cos x \le \cos\delta - (\sin\delta)(x - \delta)$ with strict inequality when $x \ne \delta$;
   combined with $1 + t \le e^t$, any family $x : \mathrm{Fin}\;k \to [-\pi/2, \pi/2]$ with
   $\cos x_r \ge 0$ and $\sum_r x_r = k\delta$ ($\cos\delta > 0$) satisfies
   $\prod_r \cos x_r \le (\cos\delta)^k$, with equality iff $x_r = \delta$ for all $r$.
2. **Minimal convex-hull polygon around the origin** (`PaperLib.Matrix.cyclicPred`,
   `PaperLib.Matrix.exists_cyclic_polygon_around_zero`): given $u : m \to \mathbb{C}$ not contained
   in any real line through $0$ and strictly positive weights $\pi_j > 0$ with
   $\sum_j \pi_j u_j = 0$, extracting a minimal-cardinality subset $S \subseteq \mathrm{image}(u)$
   spanning $\mathrm{conv}(\mathrm{image}(u))$ and sorting $S$ by `Complex.arg` produces
   $3 \le k \le |m|$ vertices with angular gaps $\gamma_r \in (0, \pi)$ summing to $2\pi$ and
   supporting-edge cross products $\mathrm{Im}(\overline{(w_r - w_{r-1})}(w_r - u_j)) \le 0$
   (strict off the edge).

## Main definitions

* `PaperLib.Matrix.cyclicPred`: cyclic predecessor on `Fin k` ($k \ge 1$).

## Main results

* `PaperLib.Real.cos_lt_cos_sub_sin_mul_of_ne`, `PaperLib.Real.cos_le_cos_sub_sin_mul`,
  `PaperLib.Real.prod_cos_le_pow_cos_of_sum_eq`, `PaperLib.Real.eq_const_of_prod_cos_eq_pow_cos`.
* `PaperLib.Matrix.cyclicPred_def`, `PaperLib.Matrix.cyclicPred_injective`,
  `PaperLib.Matrix.prod_norm_div_cyclicPred`, `PaperLib.Matrix.exists_cyclic_polygon_around_zero`.

## References

* R. B. Kellogg, *On complex eigenvalues of $M$ and $P$ matrices*, Numer. Math. 19 (1972),
  170--175, `doi:10.1007/bf01402527`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511840371`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics 9, SIAM, 1994, `doi:10.1137/1.9781611971262`.
-/

public section

open scoped BigOperators ComplexConjugate

/-! ### 1. Concave-cosine tangent inequality and product bound -/

namespace PaperLib.Real

/-- Strict supporting-tangent inequality for $\cos$ on $[-\pi/2, \pi/2]$: for distinct
$x, \delta \in [-\pi/2, \pi/2]$, $\cos x < \cos\delta - (\sin\delta)(x - \delta)$. -/
theorem cos_lt_cos_sub_sin_mul_of_ne {x δ : ℝ}
    (hx : x ∈ Set.Icc (-(_root_.Real.pi / 2)) (_root_.Real.pi / 2))
    (hδ : δ ∈ Set.Icc (-(_root_.Real.pi / 2)) (_root_.Real.pi / 2)) (hne : x ≠ δ) :
    _root_.Real.cos x < _root_.Real.cos δ - _root_.Real.sin δ * (x - δ) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hderiv⟩ :=
      exists_hasDerivAt_eq_slope _root_.Real.cos (fun t ↦ -_root_.Real.sin t) hlt
        _root_.Real.continuous_cos.continuousOn (fun t _ ↦ _root_.Real.hasDerivAt_cos t)
    have hc_mem : c ∈ Set.Icc (-(_root_.Real.pi / 2)) (_root_.Real.pi / 2) :=
      ⟨hx.1.trans hc.1.le, hc.2.le.trans hδ.2⟩
    have hsin_lt : _root_.Real.sin c < _root_.Real.sin δ :=
      _root_.Real.strictMonoOn_sin hc_mem hδ hc.2
    have hpos : 0 < δ - x := sub_pos.mpr hlt
    have heq : _root_.Real.cos δ - _root_.Real.cos x = -_root_.Real.sin c * (δ - x) :=
      ((eq_div_iff hpos.ne').mp hderiv).symm
    nlinarith
  · obtain ⟨c, hc, hderiv⟩ :=
      exists_hasDerivAt_eq_slope _root_.Real.cos (fun t ↦ -_root_.Real.sin t) hgt
        _root_.Real.continuous_cos.continuousOn (fun t _ ↦ _root_.Real.hasDerivAt_cos t)
    have hc_mem : c ∈ Set.Icc (-(_root_.Real.pi / 2)) (_root_.Real.pi / 2) :=
      ⟨hδ.1.trans hc.1.le, hc.2.le.trans hx.2⟩
    have hsin_lt : _root_.Real.sin δ < _root_.Real.sin c :=
      _root_.Real.strictMonoOn_sin hδ hc_mem hc.1
    have hpos : 0 < x - δ := sub_pos.mpr hgt
    have heq : _root_.Real.cos x - _root_.Real.cos δ = -_root_.Real.sin c * (x - δ) :=
      ((eq_div_iff hpos.ne').mp hderiv).symm
    nlinarith

/-- Supporting-tangent inequality for $\cos$ on $[-\pi/2, \pi/2]$:
$\cos x \le \cos\delta - (\sin\delta)(x - \delta)$. -/
theorem cos_le_cos_sub_sin_mul {x δ : ℝ}
    (hx : x ∈ Set.Icc (-(_root_.Real.pi / 2)) (_root_.Real.pi / 2))
    (hδ : δ ∈ Set.Icc (-(_root_.Real.pi / 2)) (_root_.Real.pi / 2)) :
    _root_.Real.cos x ≤ _root_.Real.cos δ - _root_.Real.sin δ * (x - δ) := by
  by_cases hne : x = δ
  · subst hne; simp
  · exact (cos_lt_cos_sub_sin_mul_of_ne hx hδ hne).le

/-- Product-of-cosines inequality: if $x : \mathrm{Fin}\;k \to [-\pi/2, \pi/2]$ satisfies
$0 \le \cos(x_r)$, $0 < \cos\delta$ for $\delta \in [-\pi/2, \pi/2]$, and $\sum_r x_r = k\delta$,
then $\prod_r \cos(x_r) \le (\cos\delta)^k$. -/
theorem prod_cos_le_pow_cos_of_sum_eq {k : ℕ} {x : Fin k → ℝ} {δ : ℝ}
    (hx : ∀ r, x r ∈ Set.Icc (-(_root_.Real.pi / 2)) (_root_.Real.pi / 2))
    (hcos_nn : ∀ r, 0 ≤ _root_.Real.cos (x r))
    (hδ : δ ∈ Set.Icc (-(_root_.Real.pi / 2)) (_root_.Real.pi / 2)) (hcosδ : 0 < _root_.Real.cos δ)
    (hsum : ∑ r : Fin k, x r = k * δ) :
    ∏ r : Fin k, _root_.Real.cos (x r) ≤ _root_.Real.cos δ ^ k := by
  have hsum_cos : ∑ r : Fin k, _root_.Real.cos (x r) ≤ k * _root_.Real.cos δ := by
    calc ∑ r : Fin k, _root_.Real.cos (x r)
        ≤ ∑ r : Fin k, (_root_.Real.cos δ - _root_.Real.sin δ * (x r - δ)) :=
          Finset.sum_le_sum fun r _ ↦ cos_le_cos_sub_sin_mul (hx r) hδ
      _ = k * _root_.Real.cos δ - _root_.Real.sin δ * ((∑ r : Fin k, x r) - k * δ) := by
          simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = k * _root_.Real.cos δ := by rw [hsum, sub_self, mul_zero, sub_zero]
  have hprod_div : ∏ r : Fin k, (_root_.Real.cos (x r) / _root_.Real.cos δ) ≤ 1 := by
    calc ∏ r : Fin k, (_root_.Real.cos (x r) / _root_.Real.cos δ)
        ≤ ∏ r : Fin k, _root_.Real.exp (_root_.Real.cos (x r) / _root_.Real.cos δ - 1) :=
          Finset.prod_le_prod₀
            (fun r _ ↦ div_nonneg (hcos_nn r) hcosδ.le) fun r _ ↦ by
            linarith [_root_.Real.add_one_le_exp (_root_.Real.cos (x r) / _root_.Real.cos δ - 1)]
      _ = _root_.Real.exp (∑ r : Fin k, (_root_.Real.cos (x r) / _root_.Real.cos δ - 1)) :=
          (_root_.Real.exp_sum Finset.univ _).symm
      _ ≤ _root_.Real.exp 0 := by
          apply _root_.Real.exp_le_exp.mpr
          have hdiv : ∑ r : Fin k, (_root_.Real.cos (x r) / _root_.Real.cos δ - 1) =
              ((∑ r : Fin k, _root_.Real.cos (x r)) - k * _root_.Real.cos δ) /
                _root_.Real.cos δ := by
            simp only [div_eq_mul_inv, Finset.sum_sub_distrib, ← Finset.sum_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            rw [sub_mul, mul_assoc, mul_inv_cancel₀ hcosδ.ne', mul_one]
          rw [hdiv]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum_cos) hcosδ.le
      _ = 1 := _root_.Real.exp_zero
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_le_iff₀ (pow_pos hcosδ k), one_mul] at hprod_div
  exact hprod_div

/-- Equality rigidity in the product-of-cosines bound: if $\prod_r \cos(x_r) = (\cos\delta)^k$ under
the hypotheses of `PaperLib.Real.prod_cos_le_pow_cos_of_sum_eq`, then $x_r = \delta$ for all
$r$. -/
theorem eq_const_of_prod_cos_eq_pow_cos {k : ℕ} {x : Fin k → ℝ} {δ : ℝ}
    (hx : ∀ r, x r ∈ Set.Icc (-(_root_.Real.pi / 2)) (_root_.Real.pi / 2))
    (hcos_nn : ∀ r, 0 ≤ _root_.Real.cos (x r))
    (hδ : δ ∈ Set.Icc (-(_root_.Real.pi / 2)) (_root_.Real.pi / 2)) (hcosδ : 0 < _root_.Real.cos δ)
    (hsum : ∑ r : Fin k, x r = k * δ)
    (heq : ∏ r : Fin k, _root_.Real.cos (x r) = _root_.Real.cos δ ^ k) :
    ∀ r : Fin k, x r = δ := by
  intro r₀
  by_contra hne
  have hsum_strict : ∑ r : Fin k, _root_.Real.cos (x r) < k * _root_.Real.cos δ := by
    have hlt := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun r ↦ _root_.Real.cos (x r))
      (g := fun r ↦ _root_.Real.cos δ - _root_.Real.sin δ * (x r - δ))
      (fun r _ ↦ cos_le_cos_sub_sin_mul (hx r) hδ)
      ⟨r₀, Finset.mem_univ r₀, cos_lt_cos_sub_sin_mul_of_ne (hx r₀) hδ hne⟩
    have hrhs : ∑ r : Fin k, (_root_.Real.cos δ - _root_.Real.sin δ * (x r - δ)) =
        k * _root_.Real.cos δ := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    exact hlt.trans_eq hrhs
  have hprod_lt : ∏ r : Fin k, (_root_.Real.cos (x r) / _root_.Real.cos δ) < 1 := by
    calc ∏ r : Fin k, (_root_.Real.cos (x r) / _root_.Real.cos δ)
        ≤ ∏ r : Fin k, _root_.Real.exp (_root_.Real.cos (x r) / _root_.Real.cos δ - 1) :=
          Finset.prod_le_prod₀
            (fun r _ ↦ div_nonneg (hcos_nn r) hcosδ.le) fun r _ ↦ by
            linarith [_root_.Real.add_one_le_exp (_root_.Real.cos (x r) / _root_.Real.cos δ - 1)]
      _ = _root_.Real.exp (∑ r : Fin k, (_root_.Real.cos (x r) / _root_.Real.cos δ - 1)) :=
          (_root_.Real.exp_sum Finset.univ _).symm
      _ < _root_.Real.exp 0 := by
          apply _root_.Real.exp_lt_exp.mpr
          have hdiv : ∑ r : Fin k, (_root_.Real.cos (x r) / _root_.Real.cos δ - 1) =
              ((∑ r : Fin k, _root_.Real.cos (x r)) - k * _root_.Real.cos δ) /
                _root_.Real.cos δ := by
            simp only [div_eq_mul_inv, Finset.sum_sub_distrib, ← Finset.sum_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            rw [sub_mul, mul_assoc, mul_inv_cancel₀ hcosδ.ne', mul_one]
          rw [hdiv]
          exact div_neg_of_neg_of_pos (sub_neg.mpr hsum_strict) hcosδ
      _ = 1 := _root_.Real.exp_zero
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    heq, div_self (pow_ne_zero k hcosδ.ne')] at hprod_lt
  exact lt_irrefl 1 hprod_lt

end PaperLib.Real

/-! ### 2. Minimal convex-hull polygon around the origin -/

namespace PaperLib.Matrix

/-- Cyclic predecessor on `Fin k` ($k \ge 1$): maps `0` to `k - 1` and `r > 0` to `r - 1`. -/
@[expose] def cyclicPred {k : ℕ} (hk : 1 ≤ k) (r : Fin k) : Fin k :=
  if r.val = 0 then ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  else ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) r.isLt⟩

/-- Definitional unfolding of `PaperLib.Matrix.cyclicPred`. -/
theorem cyclicPred_def {k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    cyclicPred hk r =
      if r.val = 0 then ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
      else ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) r.isLt⟩ := rfl

/-- `PaperLib.Matrix.cyclicPred` is injective on `Fin k`. -/
theorem cyclicPred_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (cyclicPred hk) := by
  intro a b hab
  dsimp [cyclicPred] at hab
  split_ifs at hab with ha hb hb
  · exact Fin.ext (ha.trans hb.symm)
  · have h1 := congrArg Fin.val hab; dsimp at h1; omega
  · have h1 := congrArg Fin.val hab; dsimp at h1; omega
  · have h1 := congrArg Fin.val hab; dsimp at h1; exact Fin.ext (by omega)

/-- Telescoping cyclic norm-ratio product: $\prod_r (\|w_{\mathrm{prev}(r)}\| / \|w_r\|) = 1$. -/
theorem prod_norm_div_cyclicPred {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℂ)
    (hw : ∀ r, w r ≠ 0) :
    ∏ r : Fin k, (‖w (cyclicPred hk r)‖ / ‖w r‖) = 1 := by
  let e : Fin k ≃ Fin k := Equiv.ofBijective (cyclicPred hk)
    ((Finite.injective_iff_bijective).mp (cyclicPred_injective hk))
  have heq : ∏ r : Fin k, ‖w (cyclicPred hk r)‖ = ∏ r : Fin k, ‖w r‖ :=
    Equiv.prod_comp e (fun r ↦ ‖w r‖)
  rw [Finset.prod_div_distrib, heq]
  exact div_self (Finset.prod_ne_zero_iff.mpr fun r _ ↦ norm_ne_zero_iff.mpr (hw r))

section PolygonHelpers

private lemma conj_mul_eq_norm_mul (z₁ z₂ : ℂ) :
    starRingEnd ℂ z₁ * z₂ =
      ↑(‖z₁‖ * ‖z₂‖) *
        (↑(Real.cos (z₂.arg - z₁.arg)) + ↑(Real.sin (z₂.arg - z₁.arg)) * Complex.I) := by
  rw [Real.cos_sub, Real.sin_sub]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] <;>
    rw [← Complex.norm_mul_cos_arg z₁, ← Complex.norm_mul_sin_arg z₁,
      ← Complex.norm_mul_cos_arg z₂, ← Complex.norm_mul_sin_arg z₂] <;>
    ring

private lemma im_conj_mul_eq_norm_mul_sin (z₁ z₂ : ℂ) :
    (starRingEnd ℂ z₁ * z₂).im = ‖z₁‖ * ‖z₂‖ * Real.sin (z₂.arg - z₁.arg) := by
  have h := congrArg Complex.im (conj_mul_eq_norm_mul z₁ z₂)
  simpa [-Complex.ofReal_cos, -Complex.ofReal_sin, mul_assoc] using h

private lemma false_of_eq_smul_zero_add_sum_erase {S : Finset ℂ}
    (hmin : ∀ z ∈ S, z ∉ convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ))
    {β : ℂ → ℝ} (hβ0 : ∀ y ∈ S, 0 ≤ β y) (hβ1 : ∀ y ∈ S, β y < 1)
    (hβsum : ∑ y ∈ S, β y = 1) (hβz : ∑ y ∈ S, β y • y = 0)
    {z : ℂ} (hz : z ∈ S) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {c : ℂ → ℝ} (hc0 : ∀ y ∈ S.erase z, 0 ≤ c y)
    (hcsum : a + ∑ y ∈ S.erase z, c y = 1)
    (hceq : ∑ y ∈ S.erase z, c y • y = z) : False := by
  have hden_pos : 0 < 1 - a * β z := by
    have hle : a * β z ≤ a * 1 := mul_le_mul_of_nonneg_left (hβ1 z hz).le ha0
    linarith
  have hmul : (a : ℂ) * ((β z : ℂ) * z) + ∑ y ∈ S.erase z, (a : ℂ) * ((β y : ℂ) * y) = 0 := by
    have h0 : (a : ℂ) * ∑ y ∈ S, (β y : ℂ) * y = 0 := by
      simpa [Complex.real_smul] using congrArg (fun w : ℂ ↦ (a : ℂ) * w) hβz
    rwa [Finset.mul_sum, ← Finset.add_sum_erase _ _ hz] at h0
  have hceq' : ∑ y ∈ S.erase z, (c y : ℂ) * y = z := by simpa [Complex.real_smul] using hceq
  have hz_comb : ∑ y ∈ S.erase z, ((c y + a * β y : ℝ) : ℂ) * y =
      ((1 - a * β z : ℝ) : ℂ) * z := by
    have hsplit : ∑ y ∈ S.erase z, ((c y + a * β y : ℝ) : ℂ) * y =
        (∑ y ∈ S.erase z, (c y : ℂ) * y) + ∑ y ∈ S.erase z, (a : ℂ) * ((β y : ℂ) * y) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by push_cast; ring
    rw [hsplit, hceq']
    push_cast
    linear_combination hmul
  let d : ℂ → ℝ := fun y ↦ (c y + a * β y) / (1 - a * β z)
  have hmem : z ∈ convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ) := by
    rw [Finset.mem_convexHull']
    refine ⟨d, fun y hy ↦ div_nonneg (add_nonneg (hc0 y hy)
      (mul_nonneg ha0 (hβ0 y (Finset.mem_of_mem_erase hy)))) hden_pos.le, ?_, ?_⟩
    · have hβerase : ∑ y ∈ S.erase z, β y = 1 - β z := by
        have := Finset.add_sum_erase S β hz; linarith
      have hcerase : ∑ y ∈ S.erase z, c y = 1 - a := by linarith
      simp only [d, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hcerase, hβerase]
      rw [show 1 - a + a * (1 - β z) = 1 - a * β z by ring,
        mul_inv_cancel₀ hden_pos.ne']
    · simp only [d, Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
      have hpull : ∑ y ∈ S.erase z,
          ((c y + a * β y : ℝ) : ℂ) * ((1 - a * β z : ℝ) : ℂ)⁻¹ * y =
          ((1 - a * β z : ℝ) : ℂ)⁻¹ * ∑ y ∈ S.erase z, ((c y + a * β y : ℝ) : ℂ) * y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hpull, hz_comb, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hden_pos.ne')]
  exact hmin z hz hmem

private lemma complex_cramer_im (p q z : ℂ) :
    (starRingEnd ℂ p * q).im • z =
      (starRingEnd ℂ z * q).im • p + (starRingEnd ℂ p * z).im • q := by
  apply Complex.ext <;> simp <;> ring

private lemma im_conj_sub_mul_sub_eq {p q z : ℂ} {ξ η : ℝ} (hz : z = ξ • p + η • q) :
    (starRingEnd ℂ (q - p) * (q - z)).im = (ξ + η - 1) * (starRingEnd ℂ p * q).im := by
  subst hz
  simp only [Complex.real_smul]
  ring_nf
  simp only [map_sub, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma exists_min_hull_subset_around_zero {m : Type*} [Fintype m]
    (u : m → ℂ) (hnotline : ∀ z₀ : ℂ, ¬ ∀ j : m, ∃ t : ℝ, u j = t • z₀)
    {πw : m → ℝ} (hπ_pos : ∀ j : m, 0 < πw j) (hπ_zero : ∑ j : m, πw j • u j = 0) :
    ∃ (S : Finset ℂ) (c : m → ℂ → ℝ) (β : ℂ → ℝ),
      S ⊆ Finset.univ.image u ∧
      1 ≤ S.card ∧ S.card ≤ Fintype.card m ∧
      (∀ z ∈ S, z ∉ convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ)) ∧
      (∀ j, (∀ y ∈ S, 0 ≤ c j y) ∧ ∑ y ∈ S, c j y = 1 ∧ ∑ y ∈ S, c j y • y = u j) ∧
      (∀ y ∈ S, 0 ≤ β y) ∧ (∀ y ∈ S, β y < 1) ∧ ∑ y ∈ S, β y = 1 ∧ ∑ y ∈ S, β y • y = 0 ∧
      (0 : ℂ) ∉ S ∧ Set.InjOn Complex.arg (S : Set ℂ) := by
  classical
  have hne_m : Nonempty m := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hnotline 1 fun j ↦ isEmptyElim j
  let U : Finset ℂ := Finset.univ.image u
  let P : ℕ → Prop := fun k ↦
    ∃ S : Finset ℂ, S ⊆ U ∧ S.card = k ∧ convexHull ℝ (S : Set ℂ) = convexHull ℝ (U : Set ℂ)
  have hexP : ∃ k, P k := ⟨U.card, U, Finset.Subset.refl U, rfl, rfl⟩
  set k := Nat.find hexP
  obtain ⟨S, hSU, hk_card, hS_hull⟩ := Nat.find_spec hexP
  have hk_le : S.card ≤ Fintype.card m :=
    (Finset.card_le_card hSU).trans (Finset.card_image_le.trans Finset.card_univ.le)
  have hmin : ∀ z ∈ S, z ∉ convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ) := by
    intro z hz hmem
    have hsub : (S : Set ℂ) ⊆ convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ) := fun y hy ↦ by
      by_cases hyz : y = z
      · exact hyz ▸ hmem
      · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hyz, hy⟩)
    have hhull_eq : convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ) = convexHull ℝ (U : Set ℂ) := by
      rw [← hS_hull]
      exact le_antisymm (convexHull_mono (Finset.erase_subset z S))
        (convexHull_min hsub (convex_convexHull ℝ _))
    have hk1' : 1 ≤ k := by
      change 1 ≤ Nat.find hexP; rw [← hk_card]; exact Finset.card_pos.mpr ⟨z, hz⟩
    have hlt : (S.erase z).card < k := by rw [Finset.card_erase_of_mem hz, hk_card]; omega
    exact Nat.find_min hexP hlt ⟨S.erase z, (Finset.erase_subset z S).trans hSU, rfl, hhull_eq⟩
  have hu_mem : ∀ j : m, u j ∈ convexHull ℝ (S : Set ℂ) := fun j ↦ by
    rw [hS_hull]; exact subset_convexHull ℝ _ (Finset.mem_image_of_mem u (Finset.mem_univ j))
  have hk_pos : 1 ≤ S.card := by
    rcases S.eq_empty_or_nonempty with rfl | hneS
    · obtain ⟨j₀⟩ := hne_m; have := hu_mem j₀; simp at this
    · exact hneS.card_pos
  choose c hc_nn hc_sum hc_eq using fun j ↦ Finset.mem_convexHull'.mp (hu_mem j)
  have hπ_sum_pos : 0 < ∑ j : m, πw j := Finset.sum_pos (fun j _ ↦ hπ_pos j) Finset.univ_nonempty
  let πnorm : m → ℝ := fun j ↦ πw j / ∑ i : m, πw i
  have hπn_pos : ∀ j : m, 0 < πnorm j := fun j ↦ div_pos (hπ_pos j) hπ_sum_pos
  have hπn_sum : ∑ j : m, πnorm j = 1 := by
    simp only [πnorm, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hπ_sum_pos.ne']
  let β : ℂ → ℝ := fun y ↦ ∑ j : m, πnorm j * c j y
  have hβ0 : ∀ y ∈ S, 0 ≤ β y := fun y hy ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hπn_pos j).le (hc_nn j y hy)
  have hβsum : ∑ y ∈ S, β y = 1 := by
    simp only [β]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hc_sum, mul_one, hπn_sum]
  have hβz : ∑ y ∈ S, β y • y = 0 := by
    simp only [β, Finset.sum_smul]; rw [Finset.sum_comm]
    have hstep : ∑ x : m, ∑ y ∈ S, (πnorm x * c x y) • y =
        (∑ i : m, πw i)⁻¹ • ∑ x : m, πw x • u x := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp_rw [mul_smul, ← Finset.smul_sum, hc_eq x, πnorm, div_eq_inv_mul, mul_smul]
    rw [hstep, hπ_zero, smul_zero]
  have hβ1 : ∀ y ∈ S, β y < 1 := by
    intro y₀ hy₀
    have hsingle : β y₀ ≤ ∑ y ∈ S, β y := Finset.single_le_sum hβ0 hy₀
    rw [hβsum] at hsingle
    rcases lt_or_eq_of_le hsingle with hlt | heq
    · exact hlt
    · exfalso
      have hall_c1 : ∀ j : m, c j y₀ = 1 := fun j₀ ↦ by
        by_contra hne1
        have hcj_lt : c j₀ y₀ < 1 := lt_of_le_of_ne
          (by linarith [Finset.single_le_sum (hc_nn j₀) hy₀, hc_sum j₀]) hne1
        have hlt_sum : ∑ j : m, πnorm j * c j y₀ < ∑ j : m, πnorm j * 1 :=
          Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
            (by linarith [Finset.single_le_sum (hc_nn j) hy₀, hc_sum j]) (hπn_pos j).le)
            ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left hcj_lt (hπn_pos j₀)⟩
        simp only [mul_one, hπn_sum] at hlt_sum; exact hlt_sum.ne heq
      have hu_const : ∀ j : m, u j = y₀ := fun j ↦ by
        have her0 : ∀ y ∈ S.erase y₀, c j y = 0 := by
          have h1 := Finset.add_sum_erase S (c j) hy₀
          rw [hc_sum j, hall_c1 j] at h1
          exact (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
            hc_nn j y (Finset.mem_of_mem_erase hy)).mp (by linarith)
        have h2 := (Finset.add_sum_erase S (fun y ↦ c j y • y) hy₀).symm
        rw [hc_eq j, hall_c1 j, one_smul,
          Finset.sum_eq_zero fun y hy ↦ by rw [her0 y hy, zero_smul], add_zero] at h2
        exact h2
      exact hnotline y₀ fun j ↦ ⟨1, by simp [hu_const j]⟩
  have h0_not_mem : (0 : ℂ) ∉ S := fun h0S ↦ by
    have hpos : 0 < 1 - β 0 := sub_pos.mpr (hβ1 0 h0S)
    have h1 := Finset.add_sum_erase S β h0S
    have h2 := Finset.add_sum_erase S (fun y ↦ β y • y) h0S
    rw [smul_zero, zero_add, hβz] at h2
    exact false_of_eq_smul_zero_add_sum_erase hmin hβ0 hβ1 hβsum hβz h0S le_rfl zero_lt_one
      (fun y hy ↦ div_nonneg (hβ0 y (Finset.mem_of_mem_erase hy)) hpos.le)
      (by
        simp only [zero_add, div_eq_mul_inv, ← Finset.sum_mul]
        rw [show ∑ y ∈ S.erase 0, β y = 1 - β 0 by linarith, mul_inv_cancel₀ hpos.ne'])
      (by simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, h2, smul_zero])
  have harg_inj : Set.InjOn Complex.arg (S : Set ℂ) := by
    intro z₁ hz₁ z₂ hz₂ harg
    by_contra hne
    have hz₁0 : z₁ ≠ 0 := fun h ↦ h0_not_mem (h ▸ hz₁)
    have hz₂0 : z₂ ≠ 0 := fun h ↦ h0_not_mem (h ▸ hz₂)
    rw [Complex.arg_eq_arg_iff hz₁0 hz₂0] at harg
    have hnorm_ne : ‖z₁‖ ≠ ‖z₂‖ := fun hneq ↦ hne (by
      rw [hneq, div_self (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz₂0).ne'),
        one_mul] at harg
      exact harg)
    have harg_inv : (↑‖z₁‖ / ↑‖z₂‖ : ℂ) * z₂ = z₁ := by
      have hm : (↑‖z₁‖ / ↑‖z₂‖ : ℂ) * z₂ =
          (↑‖z₁‖ / ↑‖z₂‖ : ℂ) * ((↑‖z₂‖ / ↑‖z₁‖ : ℂ) * z₁) :=
        congrArg ((↑‖z₁‖ / ↑‖z₂‖ : ℂ) * ·) harg.symm
      rw [hm]
      field_simp [Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz₁0).ne',
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz₂0).ne']
    wlog hlt_norm : ‖z₁‖ < ‖z₂‖ generalizing z₁ z₂
    · exact this hz₂ hz₁ harg_inv (Ne.symm hne) hz₂0 hz₁0 (Ne.symm hnorm_ne) harg
        (lt_of_le_of_ne (not_lt.mp hlt_norm) (Ne.symm hnorm_ne))
    set t : ℝ := ‖z₁‖ / ‖z₂‖
    have ht0 : 0 < t := div_pos (norm_pos_iff.mpr hz₁0) (norm_pos_iff.mpr hz₂0)
    have ht1 : t < 1 := (div_lt_one (norm_pos_iff.mpr hz₂0)).mpr hlt_norm
    let c' : ℂ → ℝ := fun y ↦ if y = z₂ then t else 0
    have hz₂_er : z₂ ∈ S.erase z₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hz₂⟩
    refine false_of_eq_smul_zero_add_sum_erase hmin hβ0 hβ1 hβsum hβz hz₁ (by linarith)
      (by linarith) (a := 1 - t) (c := c')
      (fun y _ ↦ by dsimp [c']; split_ifs <;> linarith)
      (by simp [c', Finset.sum_ite_eq', hz₂_er]) ?_
    simp only [c', ite_smul, zero_smul, Finset.sum_ite_eq', hz₂_er, ↓reduceIte]
    rw [Complex.real_smul, show (t : ℂ) = ↑‖z₁‖ / ↑‖z₂‖ by simp [t]]
    exact harg_inv
  exact ⟨S, c, β, hSU, hk_pos, hk_le, hmin, fun j ↦ ⟨hc_nn j, hc_sum j, hc_eq j⟩,
    hβ0, hβ1, hβsum, hβz, h0_not_mem, harg_inj⟩

private lemma gap_sum_and_lt_pi {k : ℕ} {m : Type*} [Fintype m]
    {S : Finset ℂ} {c : m → ℂ → ℝ} {u : m → ℂ} {πw : m → ℝ}
    (hk_pos : 1 ≤ k) (hnotline : ∀ z₀ : ℂ, ¬ ∀ j : m, ∃ t : ℝ, u j = t • z₀)
    (hπ_pos : ∀ j : m, 0 < πw j) (hπ_zero : ∑ j : m, πw j • u j = 0)
    (hc : ∀ j, (∀ y ∈ S, 0 ≤ c j y) ∧ ∑ y ∈ S, c j y = 1 ∧ ∑ y ∈ S, c j y • y = u j)
    {w : Fin k → ℂ} (hw_surj : ∀ z ∈ S, ∃ r : Fin k, w r = z)
    (hθ_mono : StrictMono (fun r ↦ Complex.arg (w r))) :
    let θ := fun r ↦ Complex.arg (w r)
    let γ : Fin k → ℝ := fun r ↦
      if r.val = 0 then θ r + 2 * Real.pi - θ (cyclicPred hk_pos r)
      else θ r - θ (cyclicPred hk_pos r)
    (∀ r, 0 < γ r ∧ γ r < Real.pi) ∧ ∑ r : Fin k, γ r = 2 * Real.pi ∧ 3 ≤ k := by
  dsimp only
  set θ : Fin k → ℝ := fun r ↦ Complex.arg (w r)
  set γ : Fin k → ℝ := fun r ↦
    if r.val = 0 then θ r + 2 * Real.pi - θ (cyclicPred hk_pos r)
    else θ r - θ (cyclicPred hk_pos r)
  have hθ_Ioc : ∀ r : Fin k, θ r ∈ Set.Ioc (-Real.pi) Real.pi := fun r ↦ Complex.arg_mem_Ioc (w r)
  have hγ_pos : ∀ r : Fin k, 0 < γ r := fun r ↦ by
    dsimp [γ, cyclicPred]
    split_ifs with hr
    · linarith [(hθ_Ioc r).1, (hθ_Ioc ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩).2]
    · have hlt : (⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) r.isLt⟩ : Fin k) < r := by
        change r.val - 1 < r.val; omega
      linarith [hθ_mono hlt]
  have hγ_sum : ∑ r : Fin k, γ r = 2 * Real.pi := by
    classical
    have htel : ∀ n : ℕ, (hn : n < k) →
        ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.val ≤ n), γ r =
          θ ⟨n, hn⟩ + 2 * Real.pi - θ ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn
        have hflt : Finset.univ.filter (fun r : Fin k ↦ r.val ≤ 0) = {⟨0, hn⟩} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ by rw [h]⟩
        rw [hflt, Finset.sum_singleton]
        dsimp [γ, cyclicPred]
      | succ n ih =>
        intro hn
        have hsplit : Finset.univ.filter (fun r : Fin k ↦ r.val ≤ n + 1) =
            insert ⟨n + 1, hn⟩ (Finset.univ.filter (fun r : Fin k ↦ r.val ≤ n)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · by_cases heq : r.val = n + 1
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr (by omega)
          · rcases h with rfl | hle
            · exact le_rfl
            · omega
        have hnot : (⟨n + 1, hn⟩ : Fin k) ∉ Finset.univ.filter (fun r : Fin k ↦ r.val ≤ n) := by
          simp
        rw [hsplit, Finset.sum_insert hnot, ih (Nat.lt_of_succ_lt hn)]
        have hγ_succ : γ ⟨n + 1, hn⟩ = θ ⟨n + 1, hn⟩ - θ ⟨n, Nat.lt_of_succ_lt hn⟩ := rfl
        rw [hγ_succ]; ring
    have hall : Finset.univ.filter (fun r : Fin k ↦ r.val ≤ k - 1) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hr := r.isLt; omega
    have hlast := htel (k - 1) (Nat.sub_lt hk_pos zero_lt_one)
    rw [hall] at hlast; linarith
  have hγ_lt_pi : ∀ r : Fin k, γ r < Real.pi := by
    intro r₀
    by_contra hge; push Not at hge
    let eθ : ℂ := ↑(Real.cos (θ r₀)) + ↑(Real.sin (θ r₀)) * Complex.I
    have heθ_conj : ∀ s : Fin k,
        (starRingEnd ℂ eθ * w s).im = ‖w s‖ * Real.sin (θ s - θ r₀) := fun s ↦ by
      dsimp [eθ, θ]
      rw [Real.sin_sub]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_add]
      rw [← Complex.norm_mul_cos_arg (w s), ← Complex.norm_mul_sin_arg (w s)]
      ring
    have hws_nn : ∀ s : Fin k, 0 ≤ (starRingEnd ℂ eθ * w s).im := fun s ↦ by
      rw [heθ_conj s]; refine mul_nonneg (norm_nonneg _) ?_
      by_cases hr0 : r₀.val = 0
      · have hle1 : θ r₀ ≤ θ s := by
          rcases eq_or_lt_of_le (Nat.zero_le s.val) with hs0 | hpos_s
          · have hseq : r₀ = s := Fin.ext (hr0.trans hs0)
            exact (congrArg θ hseq).le
          · exact (hθ_mono (show r₀ < s by change r₀.val < s.val; omega)).le
        have hγ0 : γ r₀ = θ r₀ + 2 * Real.pi - θ ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩ := by
          dsimp [γ, cyclicPred]; simp [hr0]
        have hs_le_max : θ s ≤ θ ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩ := by
          have hs_lt := s.isLt
          rcases eq_or_lt_of_le (show s.val ≤ k - 1 by omega) with heq | hlt
          · exact (congrArg θ (Fin.ext heq)).le
          · exact (hθ_mono hlt).le
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      · have hγr : γ r₀ = θ r₀ - θ ⟨r₀.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) r₀.isLt⟩ := by
          dsimp [γ, cyclicPred]; simp [hr0]
        rcases le_or_gt r₀ s with hrs | hsr
        · have hle1 : θ r₀ ≤ θ s := hrs.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hθ_mono h).le)
          have hprev_gt := (hθ_Ioc ⟨r₀.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) r₀.isLt⟩).1
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hθ_Ioc s).2])
        · have hs_le_prev : θ s ≤
              θ ⟨r₀.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) r₀.isLt⟩ := by
            have : s.val < r₀.val := hsr
            have hle_idx : s ≤ ⟨r₀.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) r₀.isLt⟩ := by
              change s.val ≤ r₀.val - 1; omega
            exact hle_idx.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hθ_mono h).le)
          rw [← Real.sin_add_two_pi]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(hθ_Ioc s).1, (hθ_Ioc r₀).2])
            (by linarith [hs_le_prev, hγr, hge])
    have hu_im_nn : ∀ j : m, 0 ≤ (starRingEnd ℂ eθ * u j).im := fun j ↦ by
      have hlin : (starRingEnd ℂ eθ * u j).im = ∑ y ∈ S, c j y * (starRingEnd ℂ eθ * y).im := by
        rw [← (hc j).2.2, Finset.mul_sum, Complex.im_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [Complex.real_smul, mul_left_comm]
      rw [hlin]; refine Finset.sum_nonneg fun y hy ↦ mul_nonneg ((hc j).1 y hy) ?_
      obtain ⟨s, rfl⟩ := hw_surj y hy; exact hws_nn s
    have hsum_im0 : ∑ j : m, πw j * (starRingEnd ℂ eθ * u j).im = 0 := by
      simpa [Finset.mul_sum, Complex.im_sum, Complex.real_smul, mul_left_comm] using
        congrArg (fun z : ℂ ↦ (starRingEnd ℂ eθ * z).im) hπ_zero
    have hall_im0 : ∀ j : m, (starRingEnd ℂ eθ * u j).im = 0 := fun j ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hπ_pos i).le (hu_im_nn i)).mp hsum_im0 j (Finset.mem_univ j))).resolve_left
        (hπ_pos j).ne'
    refine hnotline eθ fun j ↦ ⟨(starRingEnd ℂ eθ * u j).re, ?_⟩
    have hnorm1 : starRingEnd ℂ eθ * eθ = 1 := by
      dsimp [eθ]
      have hsc := Real.cos_sq_add_sin_sq (θ r₀)
      apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      · linear_combination hsc
      · ring
    have hprod_re : starRingEnd ℂ eθ * u j = ↑((starRingEnd ℂ eθ * u j).re) := by
      apply Complex.ext <;> simp [hall_im0 j]
    calc u j = (starRingEnd ℂ eθ * eθ) * u j := by rw [hnorm1, one_mul]
      _ = (starRingEnd ℂ eθ * u j) * eθ := by ring
      _ = (starRingEnd ℂ eθ * u j).re • eθ := by
          rw [Complex.real_smul]; exact congrArg (· * eθ) hprod_re
  have hk3 : 3 ≤ k := by
    by_contra hlt3
    have hsum_lt : ∑ r : Fin k, γ r < k * Real.pi := by
      simpa using Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩) (f := γ) (g := fun _ ↦ Real.pi)
        fun r _ ↦ hγ_lt_pi r
    have hk_cast : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
    nlinarith [Real.pi_pos]
  exact ⟨fun r ↦ ⟨hγ_pos r, hγ_lt_pi r⟩, hγ_sum, hk3⟩

private lemma exists_shifted_angle_of_sorted_arg {k : ℕ} (hk_pos : 1 ≤ k)
    {θ γ : Fin k → ℝ} (hθ_Ioc : ∀ t : Fin k, θ t ∈ Set.Ioc (-Real.pi) Real.pi)
    (hθ_mono : StrictMono θ)
    (hγ_def : ∀ r, γ r = if r.val = 0 then θ r + 2 * Real.pi - θ (cyclicPred hk_pos r)
      else θ r - θ (cyclicPred hk_pos r))
    (r s : Fin k) (hs_prev : s ≠ cyclicPred hk_pos r) (hs_r : s ≠ r) :
    ∃ α : ℝ, γ r < α ∧ α < 2 * Real.pi ∧
      Real.sin (θ s - θ (cyclicPred hk_pos r)) = Real.sin α ∧
      Real.sin (θ r - θ s) = Real.sin (γ r - α) := by
  by_cases hr0 : r.val = 0
  · refine ⟨θ s + 2 * Real.pi - θ (cyclicPred hk_pos r), ?_, ?_, ?_, ?_⟩
    · have hs_pos_val : 0 < s.val :=
        Nat.pos_of_ne_zero fun hs0 ↦ hs_r (Fin.ext (hs0.trans hr0.symm))
      have h0s : r < s := by change r.val < s.val; omega
      have hγr0 : γ r = θ r + 2 * Real.pi - θ (cyclicPred hk_pos r) := by
        rw [hγ_def r]; split_ifs; rfl
      rw [hγr0]; linarith [hθ_mono h0s]
    · have hs_lt_k := s.isLt
      have hprev0 : cyclicPred hk_pos r = ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩ := by
        rw [cyclicPred_def]; split_ifs; rfl
      have hne_v : s.val ≠ k - 1 := fun hv ↦ hs_prev ((Fin.ext hv).trans hprev0.symm)
      have hs_lt_last : s < cyclicPred hk_pos r := by
        change s.val < (cyclicPred hk_pos r).val; rw [hprev0]; dsimp; omega
      linarith [hθ_mono hs_lt_last]
    · rw [show θ s + 2 * Real.pi - θ (cyclicPred hk_pos r) =
        (θ s - θ (cyclicPred hk_pos r)) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    · have hγr0 : γ r = θ r + 2 * Real.pi - θ (cyclicPred hk_pos r) := by
        rw [hγ_def r]; split_ifs; rfl
      rw [hγr0]; congr 1; ring
  · have hγrn : γ r = θ r - θ (cyclicPred hk_pos r) := by
      rw [hγ_def r]; split_ifs; rfl
    have hprev_v : (cyclicPred hk_pos r).val = r.val - 1 := by
      rw [cyclicPred_def]; split_ifs; rfl
    rcases lt_or_gt_of_ne hs_r with hsr | hrs
    · have hs_lt_prev : s < cyclicPred hk_pos r := by
        change s.val < (cyclicPred hk_pos r).val; rw [hprev_v]
        have hne_v : s.val ≠ r.val - 1 := fun hv ↦ hs_prev (Fin.ext (hv.trans hprev_v.symm))
        have : s.val < r.val := hsr; omega
      refine ⟨θ s + 2 * Real.pi - θ (cyclicPred hk_pos r), ?_, ?_, ?_, ?_⟩
      · rw [hγrn]; linarith [(hθ_Ioc s).1, (hθ_Ioc r).2]
      · linarith [hθ_mono hs_lt_prev]
      · rw [show θ s + 2 * Real.pi - θ (cyclicPred hk_pos r) =
          (θ s - θ (cyclicPred hk_pos r)) + 2 * Real.pi by ring, Real.sin_add_two_pi]
      · rw [hγrn,
          show θ r - θ (cyclicPred hk_pos r) - (θ s + 2 * Real.pi - θ (cyclicPred hk_pos r)) =
            (θ r - θ s) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
    · refine ⟨θ s - θ (cyclicPred hk_pos r), ?_, ?_, rfl, ?_⟩
      · rw [hγrn]; linarith [hθ_mono hrs]
      · linarith [(hθ_Ioc (cyclicPred hk_pos r)).1, (hθ_Ioc s).2]
      · rw [hγrn]; congr 1; ring

private lemma edge_im_strict_of_sorted_arg {k : ℕ} (hk_pos : 1 ≤ k)
    {S : Finset ℂ} (hmin : ∀ z ∈ S, z ∉ convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ))
    {β : ℂ → ℝ} (hβ0 : ∀ y ∈ S, 0 ≤ β y) (hβ1 : ∀ y ∈ S, β y < 1)
    (hβsum : ∑ y ∈ S, β y = 1) (hβz : ∑ y ∈ S, β y • y = 0)
    {w : Fin k → ℂ} (hw_mem : ∀ r, w r ∈ S) (hw_inj : Function.Injective w)
    (hw_ne0 : ∀ r, w r ≠ 0) (hθ_mono : StrictMono (fun r ↦ Complex.arg (w r)))
    {γ : Fin k → ℝ}
    (hγ_def : ∀ r, γ r = if r.val = 0 then
        Complex.arg (w r) + 2 * Real.pi - Complex.arg (w (cyclicPred hk_pos r))
      else Complex.arg (w r) - Complex.arg (w (cyclicPred hk_pos r)))
    (hγ_bounds : ∀ r, 0 < γ r ∧ γ r < Real.pi)
    (hconj_mul : ∀ r, starRingEnd ℂ (w (cyclicPred hk_pos r)) * w r =
      ↑(‖w (cyclicPred hk_pos r)‖ * ‖w r‖) *
        (↑(Real.cos (γ r)) + ↑(Real.sin (γ r)) * Complex.I))
    (r s : Fin k) (hs_prev : s ≠ cyclicPred hk_pos r) (hs_r : s ≠ r) :
    (starRingEnd ℂ (w r - w (cyclicPred hk_pos r)) * (w r - w s)).im < 0 := by
  classical
  set θ : Fin k → ℝ := fun t ↦ Complex.arg (w t)
  have hθ_Ioc : ∀ t : Fin k, θ t ∈ Set.Ioc (-Real.pi) Real.pi := fun t ↦ Complex.arg_mem_Ioc (w t)
  set p := w (cyclicPred hk_pos r)
  set q := w r
  have hdet_pos : 0 < (starRingEnd ℂ p * q).im := by
    have h1 := congrArg Complex.im (hconj_mul r)
    have him : (starRingEnd ℂ p * q).im = ‖p‖ * ‖q‖ * Real.sin (γ r) := by
      simpa [-Complex.ofReal_cos, -Complex.ofReal_sin, p, q, mul_assoc] using h1
    rw [him]
    exact mul_pos (mul_pos (norm_pos_iff.mpr (hw_ne0 _)) (norm_pos_iff.mpr (hw_ne0 _)))
      (Real.sin_pos_of_pos_of_lt_pi (hγ_bounds r).1 (hγ_bounds r).2)
  set ξ : ℝ := (starRingEnd ℂ (w s) * q).im / (starRingEnd ℂ p * q).im
  set η : ℝ := (starRingEnd ℂ p * w s).im / (starRingEnd ℂ p * q).im
  have hws_comb : w s = ξ • p + η • q := by
    have hcr := complex_cramer_im p q (w s)
    have hinv := congrArg (fun z : ℂ ↦ ((starRingEnd ℂ p * q).im)⁻¹ • z) hcr
    rw [smul_add, smul_smul, smul_smul, smul_smul,
      inv_mul_cancel₀ hdet_pos.ne', one_smul] at hinv
    simpa [ξ, η, div_eq_inv_mul] using hinv
  obtain ⟨α, hα_gt, hα_lt, hsin1, hsin2⟩ :=
    exists_shifted_angle_of_sorted_arg hk_pos hθ_Ioc hθ_mono hγ_def r s hs_prev hs_r
  have hneg_coord : ξ < 0 ∨ η < 0 := by
    rcases le_or_gt α Real.pi with hα_pi | hpi_α
    · left
      have him_ws_q : (starRingEnd ℂ (w s) * q).im = ‖w s‖ * ‖q‖ * Real.sin (γ r - α) := by
        rw [im_conj_mul_eq_norm_mul_sin (w s) q]; dsimp [q]; rw [hsin2]
      have hsin_neg : Real.sin (γ r - α) < 0 := by
        rw [show γ r - α = -(α - γ r) by ring, Real.sin_neg]
        exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [(hγ_bounds r).1]))
      dsimp [ξ]; rw [him_ws_q]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (mul_pos (norm_pos_iff.mpr (hw_ne0 _)) (norm_pos_iff.mpr (hw_ne0 _))) hsin_neg) hdet_pos
    · right
      have him_p_ws : (starRingEnd ℂ p * w s).im = ‖p‖ * ‖w s‖ * Real.sin α := by
        rw [im_conj_mul_eq_norm_mul_sin p (w s)]; dsimp [p]; rw [hsin1]
      have hsin_neg : Real.sin α < 0 := by
        rw [show α = (α - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      dsimp [η]; rw [him_p_ws]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (mul_pos (norm_pos_iff.mpr (hw_ne0 _)) (norm_pos_iff.mpr (hw_ne0 _))) hsin_neg) hdet_pos
  have hsum_lt_one : ξ + η < 1 := by
    by_contra hge1; push Not at hge1
    have hp_ne_q : p ≠ q := fun heq ↦ by rw [heq] at hdet_pos; simp at hdet_pos; linarith
    have hws_ne_p : w s ≠ p := fun heq ↦ hs_prev (hw_inj heq)
    have hws_ne_q : w s ≠ q := fun heq ↦ hs_r (hw_inj heq)
    rcases hneg_coord with hξ_neg | hη_neg
    · have hη_pos : 0 < η := by linarith
      let c' : ℂ → ℝ := fun y ↦ if y = w s then 1 / η else if y = p then -ξ / η else 0
      have hsub : ({w s, p} : Finset ℂ) ⊆ S.erase q := fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        exact hy.elim (fun h ↦ h ▸ Finset.mem_erase.mpr ⟨hws_ne_q, hw_mem s⟩)
          (fun h ↦ h ▸ Finset.mem_erase.mpr ⟨hp_ne_q, hw_mem (cyclicPred hk_pos r)⟩)
      have hsum_c' : ∑ y ∈ S.erase q, c' y = (1 - ξ) / η := by
        rw [← Finset.sum_subset hsub (fun y _ hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          simp [c', hy.1, hy.2]), Finset.sum_pair hws_ne_p]; simp [c', hws_ne_p.symm]; ring
      have hcomb_c' : ∑ y ∈ S.erase q, c' y • y = q := by
        rw [← Finset.sum_subset hsub (fun y _ hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          simp [c', hy.1, hy.2]), Finset.sum_pair hws_ne_p]
        have hc1 : c' (w s) = 1 / η := by simp [c']
        have hc2 : c' p = -ξ / η := by simp [c', hws_ne_p.symm]
        rw [hc1, hc2, hws_comb]; simp only [Complex.real_smul]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hη_pos.ne']; ring
      exact false_of_eq_smul_zero_add_sum_erase hmin hβ0 hβ1 hβsum hβz (hw_mem r)
        (a := (η + ξ - 1) / η) (div_nonneg (by linarith) hη_pos.le)
        ((div_lt_one hη_pos).mpr (by linarith))
        (fun y _ ↦ by
          dsimp [c']
          split_ifs
          · exact div_nonneg zero_le_one hη_pos.le
          · exact div_nonneg (by linarith) hη_pos.le
          · exact le_rfl)
        (by rw [hsum_c']; field_simp [hη_pos.ne']; ring) hcomb_c'
    · have hξ_pos : 0 < ξ := by linarith
      let c' : ℂ → ℝ := fun y ↦ if y = w s then 1 / ξ else if y = q then -η / ξ else 0
      have hsub : ({w s, q} : Finset ℂ) ⊆ S.erase p := fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        exact hy.elim (fun h ↦ h ▸ Finset.mem_erase.mpr ⟨hws_ne_p, hw_mem s⟩)
          (fun h ↦ h ▸ Finset.mem_erase.mpr ⟨hp_ne_q.symm, hw_mem r⟩)
      have hsum_c' : ∑ y ∈ S.erase p, c' y = (1 - η) / ξ := by
        rw [← Finset.sum_subset hsub (fun y _ hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          simp [c', hy.1, hy.2]), Finset.sum_pair hws_ne_q]; simp [c', hws_ne_q.symm]; ring
      have hcomb_c' : ∑ y ∈ S.erase p, c' y • y = p := by
        rw [← Finset.sum_subset hsub (fun y _ hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          simp [c', hy.1, hy.2]), Finset.sum_pair hws_ne_q]
        have hc1 : c' (w s) = 1 / ξ := by simp [c']
        have hc2 : c' q = -η / ξ := by simp [c', hws_ne_q.symm]
        rw [hc1, hc2, hws_comb]; simp only [Complex.real_smul]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hξ_pos.ne']; ring
      exact false_of_eq_smul_zero_add_sum_erase hmin hβ0 hβ1 hβsum hβz
        (hw_mem (cyclicPred hk_pos r))
        (a := (ξ + η - 1) / ξ) (div_nonneg (by linarith) hξ_pos.le)
        ((div_lt_one hξ_pos).mpr (by linarith))
        (fun y _ ↦ by
          dsimp [c']
          split_ifs
          · exact div_nonneg zero_le_one hξ_pos.le
          · exact div_nonneg (by linarith) hξ_pos.le
          · exact le_rfl)
        (by rw [hsum_c']; field_simp [hξ_pos.ne']; ring) hcomb_c'
  rw [im_conj_sub_mul_sub_eq hws_comb]
  exact mul_neg_of_neg_of_pos (by linarith) hdet_pos

end PolygonHelpers

/-- **Minimal convex-hull polygon around the origin**: if $u : m \to \mathbb{C}$ does not lie in any
real line through $0$ (`∀ z₀ : ℂ, ¬ ∀ j : m, ∃ t : ℝ, u j = t • z₀`) and satisfies
$\sum_j \pi_j u_j = 0$ for strictly positive weights $\pi_j > 0$, then there exist
$3 \le k \le |m|$, an injection $\iota : \mathrm{Fin}\;k \hookrightarrow m$, and angular gaps
$\gamma : \mathrm{Fin}\;k \to \mathbb{R}$ such that for $w_r = u(\iota r)$ and cyclic predecessor
$r' = \mathrm{cyclicPred}\;hk_1\;r$:
1. $w_r \ne 0$ for all $r$,
2. $0 < \gamma_r < \pi$ for all $r$ and $\sum_r \gamma_r = 2\pi$,
3. $\overline{w_{r'}} w_r = \|w_{r'}\| \|w_r\| (\cos\gamma_r + i \sin\gamma_r)$,
4. $\mathrm{Im}(\overline{(w_r - w_{r'})}(w_r - u_j)) \le 0$ for all $r$ and $j$, and
5. $\mathrm{Im}(\overline{(w_r - w_{r'})}(w_r - w_s)) < 0$ for all $s \notin \{r', r\}$. -/
theorem exists_cyclic_polygon_around_zero {m : Type*} [Fintype m]
    (u : m → ℂ) (hnotline : ∀ z₀ : ℂ, ¬ ∀ j : m, ∃ t : ℝ, u j = t • z₀)
    {πw : m → ℝ} (hπ_pos : ∀ j : m, 0 < πw j) (hπ_zero : ∑ j : m, πw j • u j = 0) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (_ : 3 ≤ k) (_ : k ≤ Fintype.card m)
      (ι : Fin k → m) (γ : Fin k → ℝ),
      Function.Injective ι ∧
      (∀ r, u (ι r) ≠ 0) ∧
      (∀ r, 0 < γ r ∧ γ r < Real.pi) ∧
      (∑ r : Fin k, γ r = 2 * Real.pi) ∧
      (∀ r, starRingEnd ℂ (u (ι (cyclicPred hk1 r))) * u (ι r) =
        ↑(‖u (ι (cyclicPred hk1 r))‖ * ‖u (ι r)‖) *
          (↑(Real.cos (γ r)) + ↑(Real.sin (γ r)) * Complex.I)) ∧
      (∀ r j, (starRingEnd ℂ (u (ι r) - u (ι (cyclicPred hk1 r))) * (u (ι r) - u j)).im ≤ 0) ∧
      (∀ r s, s ≠ cyclicPred hk1 r → s ≠ r →
        (starRingEnd ℂ (u (ι r) - u (ι (cyclicPred hk1 r))) * (u (ι r) - u (ι s))).im < 0) := by
  classical
  obtain ⟨S, c, β, hSU, hk_pos, hk_le, hmin, hc, hβ0, hβ1, hβsum, hβz, h0_not_mem, harg_inj⟩ :=
    exists_min_hull_subset_around_zero u hnotline hπ_pos hπ_zero
  set k := S.card
  let T : Finset ℝ := S.image Complex.arg
  have hT_card : T.card = k := Finset.card_image_of_injOn harg_inj
  let θiso : Fin k ≃o T := T.orderIsoOfFin hT_card
  choose w hw_mem hw_arg using fun r : Fin k ↦ Finset.mem_image.mp (θiso r).property
  have hw_inj : Function.Injective w := fun r₁ r₂ hw12 ↦
    θiso.injective (Subtype.ext ((hw_arg r₁).symm.trans (congrArg Complex.arg hw12 |>.trans
      (hw_arg r₂))))
  have hw_surj : ∀ z ∈ S, ∃ r : Fin k, w r = z := fun z hz ↦ by
    let r := θiso.symm ⟨Complex.arg z, Finset.mem_image_of_mem _ hz⟩
    exact ⟨r, harg_inj (hw_mem r) hz (by rw [hw_arg r, θiso.apply_symm_apply])⟩
  choose ι hι_eq using fun r : Fin k ↦ Finset.mem_image.mp (hSU (hw_mem r))
  have hι_inj : Function.Injective ι := fun r₁ r₂ h12 ↦
    hw_inj ((hι_eq r₁).2.symm.trans (congrArg u h12 |>.trans (hι_eq r₂).2))
  have hw_ne0 : ∀ r : Fin k, w r ≠ 0 := fun r h0 ↦ h0_not_mem (h0 ▸ hw_mem r)
  have hθ_mono : StrictMono (fun r ↦ Complex.arg (w r)) := fun r₁ r₂ hlt ↦ by
    dsimp; rw [hw_arg r₁, hw_arg r₂]; exact θiso.strictMono hlt
  obtain ⟨hγ_bounds, hγ_sum, hk3⟩ :=
    gap_sum_and_lt_pi hk_pos hnotline hπ_pos hπ_zero hc hw_surj hθ_mono
  set γ : Fin k → ℝ := fun r ↦
    if r.val = 0 then Complex.arg (w r) + 2 * Real.pi - Complex.arg (w (cyclicPred hk_pos r))
    else Complex.arg (w r) - Complex.arg (w (cyclicPred hk_pos r))
  have hconj_mul : ∀ r : Fin k,
      starRingEnd ℂ (w (cyclicPred hk_pos r)) * w r =
        ↑(‖w (cyclicPred hk_pos r)‖ * ‖w r‖) *
          (↑(Real.cos (γ r)) + ↑(Real.sin (γ r)) * Complex.I) := fun r ↦ by
    rw [conj_mul_eq_norm_mul]
    have hcos_eq : Real.cos (Complex.arg (w r) - Complex.arg (w (cyclicPred hk_pos r))) =
        Real.cos (γ r) := by
      dsimp [γ]; split_ifs
      · rw [show Complex.arg (w r) + 2 * Real.pi - Complex.arg (w (cyclicPred hk_pos r)) =
          (Complex.arg (w r) - Complex.arg (w (cyclicPred hk_pos r))) + 2 * Real.pi by ring,
          Real.cos_add_two_pi]
      · rfl
    have hsin_eq : Real.sin (Complex.arg (w r) - Complex.arg (w (cyclicPred hk_pos r))) =
        Real.sin (γ r) := by
      dsimp [γ]; split_ifs
      · rw [show Complex.arg (w r) + 2 * Real.pi - Complex.arg (w (cyclicPred hk_pos r)) =
          (Complex.arg (w r) - Complex.arg (w (cyclicPred hk_pos r))) + 2 * Real.pi by ring,
          Real.sin_add_two_pi]
      · rfl
    rw [hcos_eq, hsin_eq]
  have hedge_strict : ∀ r s : Fin k, s ≠ cyclicPred hk_pos r → s ≠ r →
      (starRingEnd ℂ (w r - w (cyclicPred hk_pos r)) * (w r - w s)).im < 0 :=
    edge_im_strict_of_sorted_arg hk_pos hmin hβ0 hβ1 hβsum hβz hw_mem hw_inj hw_ne0 hθ_mono
      (fun _ ↦ rfl) hγ_bounds hconj_mul
  have hedge_le_u : ∀ r : Fin k, ∀ j : m,
      (starRingEnd ℂ (w r - w (cyclicPred hk_pos r)) * (w r - u j)).im ≤ 0 := fun r j ↦ by
    have hsplit : w r - u j = ∑ y ∈ S, c j y • (w r - y) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, (hc j).2.1,
        one_smul, (hc j).2.2]
    rw [hsplit, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_nonpos fun y hy ↦ ?_
    obtain ⟨s, rfl⟩ := hw_surj y hy
    simp only [Complex.real_smul]
    rw [mul_left_comm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    refine mul_nonpos_of_nonneg_of_nonpos ((hc j).1 (w s) hy) ?_
    by_cases hs1 : s = cyclicPred hk_pos r
    · subst hs1
      have : (starRingEnd ℂ (w r - w (cyclicPred hk_pos r)) *
          (w r - w (cyclicPred hk_pos r))).im = 0 := by simp [Complex.mul_im]; ring
      linarith
    · by_cases hs2 : s = r
      · subst hs2; simp
      · exact (hedge_strict r s hs1 hs2).le
  have hι_w : ∀ r, u (ι r) = w r := fun r ↦ (hι_eq r).2
  refine ⟨k, hk_pos, hk3, hk_le, ι, γ, hι_inj, fun r ↦ by rw [hι_w r]; exact hw_ne0 r,
    hγ_bounds, hγ_sum, fun r ↦ by simpa [hι_w] using hconj_mul r,
    fun r j ↦ by simpa [hι_w] using hedge_le_u r j,
    fun r s hs1 hs2 ↦ by simpa [hι_w] using hedge_strict r s hs1 hs2⟩

end PaperLib.Matrix
