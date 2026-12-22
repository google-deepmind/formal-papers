module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

import PaperLib.NumberTheory.ModularForms.EisensteinZeros.FundamentalDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Finset.Box

/-!
# Arc Profile and Rankin–Swinnerton-Dyer Tail Estimate for Eisenstein Series

For even weight $k \ge 4$ and angle $\theta \in (0, \pi)$, the normalized restriction of
`ModularForm.E hk` to the unit semicircle $e^{i\theta} \in \mathbb{H}$ is
\[
  F_k(\theta) \;:=\; e^{i k \theta / 2}\, E_k(e^{i\theta})
  \;=\; \frac{1}{2} \sum_{\substack{(c, d) \in \mathbb{Z}^2 \\ \gcd(c, d) = 1}}
    \bigl(c\,e^{i\theta/2} + d\,e^{-i\theta/2}\bigr)^{-k}.
\]
Using the involution $(c, d) \mapsto (d, c)$ on `EisensteinSeries.gammaSet 1 1 0`, we show that
$F_k(\theta)$ is real-valued and continuous on $(0, \pi)$. Separating the eight coprime pairs
with $\max(|c|, |d|) = 1$ from the tail $\max(|c|, |d|) \ge 2$ and estimating
$c^2 + d^2 + 2 c d \cos\theta \ge \frac{3}{4} \max(|c|, |d|)^2$ for
$\theta \in [\pi/3, \pi/2]$ together with the telescoping sum
$\sum_{N = 2}^\infty \frac{1}{N(N - 1)} = 1$, we establish the uniform Rankin–Swinnerton-Dyer
approximation bound
\[
  |F_k(\theta) - 2\cos(k\theta/2)| \;\le\; 1 + \frac{1}{64} + \frac{32}{729} \;<\; 2
\]
for all even $k \ge 12$ and $\theta \in [\pi/3, \pi/2]$, together with the exact signs at the
reference angles $\theta_j = 2\pi j / k$ (covering $\theta = \pi / 3$ when
$k \bmod 12 \in \{0, 6\}$).

## Main declarations

- `ModularForm.eisensteinArcVal`, `ModularForm.eisensteinArcVal_def`,
  `ModularForm.eisensteinArcReal`, `ModularForm.eisensteinArcReal_def`,
  `ModularForm.im_cexp_I_mul_pos`, `ModularForm.eisensteinArcVal_im_eq_zero`,
  `ModularForm.eisensteinArcReal_eq_zero_iff`, `ModularForm.continuousOn_eisensteinArcReal`:
  the real-valued arc profile $F_k(\theta)$ on $(0, \pi)$, its continuity, and zero equivalence
  with `ModularForm.E hk`.
- `ModularForm.abs_eisensteinArcReal_sub_two_mul_cos_le`,
  `ModularForm.abs_eisensteinArcReal_sub_two_mul_cos_lt_two`: uniform
  Rankin–Swinnerton-Dyer trigonometric approximation bound on $[\pi/3, \pi/2]$ for even $k \ge 12$.
- `ModularForm.eisensteinArcReal_pos_of_cos_eq_one`,
  `ModularForm.eisensteinArcReal_neg_of_cos_eq_neg_one`,
  `ModularForm.eisensteinArcReal_two_pi_mul_div_pos`,
  `ModularForm.eisensteinArcReal_two_pi_mul_div_neg`: positivity and negativity at the cosine
  extremal angles $\theta_j = 2\pi j / k$ (covering $\theta = \pi / 3$ when
  $k \bmod 12 \in \{0, 6\}$).

## References

* Bernhard Heim, Markus Neuhauser, *Asymptotic expansion of Fourier coefficients of reciprocals
  of Eisenstein series*, arXiv:2101.07309 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex EisensteinSeries Filter ModularForm Set UpperHalfPlane
open scoped Manifold MatrixGroups Real Topology

namespace ModularForm

/-! ### 1. Arc Profile $F_k(\theta)$, Reality, and Continuity -/

/-- Complex-valued normalized arc profile $F_k(\theta) = e^{i k \theta / 2}\,E_k(e^{i\theta})$
for $\theta \in \mathbb{R}$. -/
def eisensteinArcVal {k : ℕ} (hk : 3 ≤ k) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) *
    E hk (UpperHalfPlane.ofComplex (Complex.exp (Complex.I * (θ : ℂ))))

/-- Definitional unfolding of `ModularForm.eisensteinArcVal`. -/
theorem eisensteinArcVal_def {k : ℕ} (hk : 3 ≤ k) (θ : ℝ) :
    eisensteinArcVal hk θ =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) *
        E hk (UpperHalfPlane.ofComplex (Complex.exp (Complex.I * (θ : ℂ)))) := by
  rw [eisensteinArcVal]

/-- Real-valued normalized arc profile $F_k(\theta) = \mathrm{Re}(e^{i k \theta / 2}\,
E_k(e^{i\theta}))$ on $(0, \pi)$. -/
def eisensteinArcReal {k : ℕ} (hk : 3 ≤ k) (θ : ℝ) : ℝ :=
  (eisensteinArcVal hk θ).re

/-- Definitional unfolding of `ModularForm.eisensteinArcReal`. -/
theorem eisensteinArcReal_def {k : ℕ} (hk : 3 ≤ k) (θ : ℝ) :
    eisensteinArcReal hk θ = (eisensteinArcVal hk θ).re := by
  rw [eisensteinArcReal]

/-- On $\theta \in (0, \pi)$, $e^{i\theta}$ lies in the upper half-plane $\mathbb{H}$. -/
theorem im_cexp_I_mul_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < (Complex.exp (Complex.I * (θ : ℂ))).im := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

private def arcTerm (k : ℕ) (θ : ℝ) (x : Fin 2 → ℤ) : ℂ :=
  ((x 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
    (x 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)) ^ (-(k : ℤ))

private lemma E_apply_eq_tsum {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    E hk z = (1 / 2 : ℂ) * ∑' x : gammaSet 1 1 0, eisSummand (k : ℤ) x.val z := by
  rw [show E hk z = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k z from rfl,
    eisensteinSeriesSIF_apply, eisensteinSeries]
  rfl

private lemma cexp_mul_eisSummand {k : ℕ} (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (x : Fin 2 → ℤ) :
    Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) *
        eisSummand (k : ℤ) x ⟨Complex.exp (Complex.I * (θ : ℂ)), im_cexp_I_mul_pos hθ⟩ =
      arcTerm k θ x := by
  have hexp :
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) =
        Complex.exp (-Complex.I * (θ : ℂ) / 2) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← exp_natCast_mul, ← Complex.exp_neg]
    congr 1
    ring
  rw [eisSummand, UpperHalfPlane.coe_mk, hexp, ← mul_zpow, arcTerm]
  congr 1
  rw [mul_add, ← mul_assoc, mul_comm (Complex.exp (-Complex.I * (θ : ℂ) / 2)) (x 0 : ℂ),
    mul_assoc, ← Complex.exp_add, mul_comm _ (x 1 : ℂ),
    show -Complex.I * (θ : ℂ) / 2 + Complex.I * (θ : ℂ) = Complex.I * (θ : ℂ) / 2 by ring]

private lemma summable_arcTerm {k : ℕ} (hk : 3 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Summable fun x : gammaSet 1 1 0 ↦ arcTerm k θ x.val := by
  let z : ℍ := ⟨Complex.exp (Complex.I * (θ : ℂ)), im_cexp_I_mul_pos hθ⟩
  have hsum : Summable fun x : gammaSet 1 1 0 ↦ eisSummand (k : ℤ) x.val z :=
    (summable_norm_eisSummand (Int.toNat_le.mp hk) z).subtype _ |>.of_norm
  have heq : (fun x : gammaSet 1 1 0 ↦ arcTerm k θ x.val) =
      fun x : gammaSet 1 1 0 ↦
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) * eisSummand (k : ℤ) x.val z := by
    ext x
    exact (cexp_mul_eisSummand θ hθ x.val).symm
  rw [heq]
  exact hsum.mul_left _

private lemma summable_norm_arcTerm {k : ℕ} (hk : 3 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Summable fun x : gammaSet 1 1 0 ↦ ‖arcTerm k θ x.val‖ := by
  let z : ℍ := ⟨Complex.exp (Complex.I * (θ : ℂ)), im_cexp_I_mul_pos hθ⟩
  have hsum : Summable fun x : gammaSet 1 1 0 ↦ ‖eisSummand (k : ℤ) x.val z‖ :=
    (summable_norm_eisSummand (Int.toNat_le.mp hk) z).subtype _
  have heq : (fun x : gammaSet 1 1 0 ↦ ‖arcTerm k θ x.val‖) =
      fun x : gammaSet 1 1 0 ↦
        ‖Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2)‖ * ‖eisSummand (k : ℤ) x.val z‖ := by
    ext x
    rw [← norm_mul, cexp_mul_eisSummand θ hθ x.val]
  rw [heq]
  exact hsum.mul_left _

private lemma eisensteinArcVal_eq_tsum {k : ℕ} (hk : 3 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    eisensteinArcVal hk θ = (1 / 2 : ℂ) * ∑' x : gammaSet 1 1 0, arcTerm k θ x.val := by
  rw [eisensteinArcVal_def, UpperHalfPlane.ofComplex_apply_of_im_pos (im_cexp_I_mul_pos hθ),
    E_apply_eq_tsum hk, mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun x ↦ cexp_mul_eisSummand θ hθ x.val

private def swapGammaSet : gammaSet 1 1 0 ≃ gammaSet 1 1 0 where
  toFun x := ⟨![x.val 1, x.val 0], (gammaSet_one_mem_iff 1 ![x.val 1, x.val 0]).mpr (by
    simpa [Int.gcd_comm] using (gammaSet_one_mem_iff 1 x.val).mp x.property)⟩
  invFun x := ⟨![x.val 1, x.val 0], (gammaSet_one_mem_iff 1 ![x.val 1, x.val 0]).mpr (by
    simpa [Int.gcd_comm] using (gammaSet_one_mem_iff 1 x.val).mp x.property)⟩
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl

/-- For every $k \ge 3$ and $\theta \in (0, \pi)$, $F_k(\theta)$ is real-valued:
$\mathrm{Im}(F_k(\theta)) = 0$. -/
@[simp]
theorem eisensteinArcVal_im_eq_zero {k : ℕ} (hk : 3 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) : (eisensteinArcVal hk θ).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  rw [eisensteinArcVal_eq_tsum hk hθ, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_tsum]
  congr 1
  conv_rhs => rw [← swapGammaSet.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [arcTerm, swapGammaSet, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [map_zpow₀, map_add, map_mul, map_mul, map_intCast, map_intCast,
    ← Complex.exp_conj, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  rw [show -Complex.I * (θ : ℂ) / 2 = -(Complex.I * (θ : ℂ) / 2) by ring,
    show -(-Complex.I) * (θ : ℂ) / 2 = Complex.I * (θ : ℂ) / 2 by ring, add_comm]

/-- For $\theta \in (0, \pi)$, $F_k(\theta) = 0$ (in $\mathbb{R}$) if and only if
$E_k(e^{i\theta}) = 0$. -/
theorem eisensteinArcReal_eq_zero_iff {k : ℕ} (hk : 3 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    eisensteinArcReal hk θ = 0 ↔
      E hk ⟨Complex.exp (Complex.I * (θ : ℂ)), im_cexp_I_mul_pos hθ⟩ = 0 := by
  rw [eisensteinArcReal_def]
  have hval : (eisensteinArcVal hk θ).re = 0 ↔ eisensteinArcVal hk θ = 0 := by
    constructor
    · intro hre
      exact Complex.ext hre (eisensteinArcVal_im_eq_zero hk hθ)
    · intro h0
      rw [h0, Complex.zero_re]
  rw [hval, eisensteinArcVal_def, UpperHalfPlane.ofComplex_apply_of_im_pos (im_cexp_I_mul_pos hθ),
    mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]

/-- For every $k \ge 3$, $F_k$ is continuous on $(0, \pi)$. -/
theorem continuousOn_eisensteinArcReal {k : ℕ} (hk : 3 ≤ k) :
    ContinuousOn (eisensteinArcReal hk) (Set.Ioo 0 Real.pi) := by
  have hE_diff : DifferentiableOn ℂ (⇑(E hk) ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp (ModularForm.holo' (E hk))
  have hE_cont : ContinuousOn (⇑(E hk) ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
    hE_diff.continuousOn
  have hexp_cont : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) := by fun_prop
  have hmaps : Set.MapsTo (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))
      (Set.Ioo 0 Real.pi) {z : ℂ | 0 < z.im} :=
    fun θ hθ ↦ im_cexp_I_mul_pos hθ
  have hcomp : ContinuousOn
      (fun θ : ℝ ↦ E hk (UpperHalfPlane.ofComplex (Complex.exp (Complex.I * (θ : ℂ)))))
      (Set.Ioo 0 Real.pi) :=
    hE_cont.comp hexp_cont.continuousOn hmaps
  have hpref : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) := by
    fun_prop
  have hval : ContinuousOn (eisensteinArcVal hk) (Set.Ioo 0 Real.pi) := by
    have heq : eisensteinArcVal hk = fun θ : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) *
          E hk (UpperHalfPlane.ofComplex (Complex.exp (Complex.I * (θ : ℂ)))) := by
      ext θ
      rw [eisensteinArcVal_def]
    rw [heq]
    exact hpref.continuousOn.mul hcomp
  have hreal : eisensteinArcReal hk = fun θ : ℝ ↦ (eisensteinArcVal hk θ).re := by
    ext θ
    rw [eisensteinArcReal_def]
  rw [hreal]
  exact Complex.continuous_re.comp_continuousOn hval

/-! ### 2. Explicit Norm Estimate and Telescoping Tail Bound on $[\pi/3, \pi/2]$ -/

private lemma norm_arcTerm_base (θ : ℝ) (x : Fin 2 → ℤ) :
    ‖(x 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
        (x 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ =
      ‖(x 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (x 1 : ℂ)‖ := by
  have hnorm1 : ‖Complex.exp (Complex.I * (θ : ℂ) / 2)‖ = 1 := by
    rw [show Complex.I * (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (θ / 2)
  have hmul :
      ((x 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
          (x 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)) *
          Complex.exp (Complex.I * (θ : ℂ) / 2) =
        (x 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (x 1 : ℂ) := by
    rw [add_mul, mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    have h1 : Complex.I * (θ : ℂ) / 2 + Complex.I * (θ : ℂ) / 2 = Complex.I * (θ : ℂ) := by ring
    have h2 : -Complex.I * (θ : ℂ) / 2 + Complex.I * (θ : ℂ) / 2 = 0 := by ring
    rw [h1, h2, Complex.exp_zero, mul_one]
  rw [← mul_one ‖_‖, ← hnorm1, ← norm_mul, hmul]

private lemma norm_arcTerm_base_sq (θ : ℝ) (x : Fin 2 → ℤ) :
    ‖(x 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
        (x 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ ^ 2 =
      (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + 2 * (x 0 : ℝ) * (x 1 : ℝ) * Real.cos θ := by
  rw [norm_arcTerm_base, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  rw [hexp]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    Complex.add_im, Complex.mul_im, add_zero, zero_mul, mul_one]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith

private lemma norm_arcTerm_base_sq_ge_three_fourths {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) (x : Fin 2 → ℤ) :
    (3 / 4 : ℝ) * (max (x 0).natAbs (x 1).natAbs : ℝ) ^ 2 ≤
      ‖(x 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
        (x 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ ^ 2 := by
  rw [norm_arcTerm_base_sq]
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hcos_le : Real.cos θ ≤ 1 / 2 := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos, hθ.2]) hθ.1
    simpa only [Real.cos_pi_div_three] using h
  have hcos_abs : |Real.cos θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hcos_le⟩
  let u : ℝ := ((x 0).natAbs : ℝ)
  let v : ℝ := ((x 1).natAbs : ℝ)
  have hu : |(x 0 : ℝ)| = u := by simp [u]
  have hv : |(x 1 : ℝ)| = v := by simp [v]
  have hcross : -u * v ≤ 2 * (x 0 : ℝ) * (x 1 : ℝ) * Real.cos θ := by
    have habs : |2 * (x 0 : ℝ) * (x 1 : ℝ) * Real.cos θ| ≤ u * v := by
      calc
        |2 * (x 0 : ℝ) * (x 1 : ℝ) * Real.cos θ|
          = 2 * (|(x 0 : ℝ)| * |(x 1 : ℝ)|) * |Real.cos θ| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
            ring
        _ ≤ 2 * (u * v) * (1 / 2) := by
            rw [hu, hv]
            exact mul_le_mul_of_nonneg_left hcos_abs (by positivity)
        _ = u * v := by ring
    linarith [neg_le_of_abs_le habs]
  have hx0sq : (x 0 : ℝ) ^ 2 = u ^ 2 := by
    rw [← sq_abs, hu]
  have hx1sq : (x 1 : ℝ) ^ 2 = v ^ 2 := by
    rw [← sq_abs, hv]
  rw [hx0sq, hx1sq]
  have hmax : (max (x 0).natAbs (x 1).natAbs : ℝ) = max u v := by
    simp [u, v]
  rw [hmax]
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv]
    nlinarith [sq_nonneg (u - v / 2)]
  · rw [max_eq_left hvu]
    nlinarith [sq_nonneg (v - u / 2)]

private def boxOneVectors : Finset (Fin 2 → ℤ) :=
  {![0, 1], ![0, -1], ![1, 0], ![-1, 0], ![1, 1], ![-1, -1], ![1, -1], ![-1, 1]}

private lemma mem_boxOneVectors_iff (v : Fin 2 → ℤ) :
    v ∈ boxOneVectors ↔ v ∈ gammaSet 1 1 0 ∧ max (v 0).natAbs (v 1).natAbs = 1 := by
  constructor
  · intro hv
    simp only [boxOneVectors, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨(gammaSet_one_mem_iff 1 _).mpr (by decide), by decide⟩
  · rintro ⟨_, hmax⟩
    have hv0 : v 0 = -1 ∨ v 0 = 0 ∨ v 0 = 1 := by
      have hle : (v 0).natAbs ≤ max (v 0).natAbs (v 1).natAbs := le_max_left _ _
      rw [hmax] at hle
      omega
    have hv1 : v 1 = -1 ∨ v 1 = 0 ∨ v 1 = 1 := by
      have hle : (v 1).natAbs ≤ max (v 0).natAbs (v 1).natAbs := le_max_right _ _
      rw [hmax] at hle
      omega
    have hv_eq : v = ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hv_eq]
    rcases hv0 with h0 | h0 | h0 <;> rcases hv1 with h1 | h1 | h1 <;> rw [h0, h1]
    all_goals simp [boxOneVectors]
    norm_num [h0, h1] at hmax

private def boxOneGamma : Finset (gammaSet 1 1 0) :=
  boxOneVectors.attach.map
    ⟨fun v : {v // v ∈ boxOneVectors} ↦
        (⟨v.val, ((mem_boxOneVectors_iff v.val).mp v.property).1⟩ : gammaSet 1 1 0),
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : gammaSet 1 1 0 ↦ x.val) h)⟩

private lemma mem_boxOneGamma_iff (x : gammaSet 1 1 0) :
    x ∈ boxOneGamma ↔ max (x.val 0).natAbs (x.val 1).natAbs = 1 := by
  rw [boxOneGamma, Finset.mem_map]
  constructor
  · rintro ⟨⟨v, hv⟩, _, hvx⟩
    have hv' := (mem_boxOneVectors_iff v).mp hv
    rw [← congrArg Subtype.val hvx]
    exact hv'.2
  · intro hmax
    have hv : x.val ∈ boxOneVectors := (mem_boxOneVectors_iff x.val).mpr ⟨x.property, hmax⟩
    exact ⟨⟨x.val, hv⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma two_le_max_natAbs_of_notMem_boxOneGamma {x : gammaSet 1 1 0}
    (hx : x ∉ boxOneGamma) : 2 ≤ max (x.val 0).natAbs (x.val 1).natAbs := by
  have h1 : max (x.val 0).natAbs (x.val 1).natAbs ≠ 1 := fun h ↦ hx ((mem_boxOneGamma_iff x).mpr h)
  have h0 : max (x.val 0).natAbs (x.val 1).natAbs ≠ 0 := by
    intro h
    have h00 : x.val 0 = 0 ∧ x.val 1 = 0 := by omega
    have hg := (gammaSet_one_mem_iff 1 x.val).mp x.property
    rw [h00.1, h00.2] at hg
    norm_num at hg
  omega

private lemma sum_boxOneGamma_eq {k : ℕ} (hk2 : Even k) (θ : ℝ) :
    (1 / 2 : ℂ) * ∑ x ∈ boxOneGamma, arcTerm k θ x.val =
      2 * (Real.cos ((k : ℝ) * θ / 2) : ℂ) +
        ((2 * Real.cos (θ / 2) : ℝ) : ℂ) ^ (-(k : ℤ)) +
        (2 * Complex.I * Real.sin (θ / 2)) ^ (-(k : ℤ)) := by
  have hsub :
      ∑ x ∈ boxOneGamma, arcTerm k θ x.val = ∑ v ∈ boxOneVectors, arcTerm k θ v := by
    rw [boxOneGamma, Finset.sum_map]
    exact Finset.sum_attach boxOneVectors (fun v ↦ arcTerm k θ v)
  rw [hsub]
  have hbox :
      ∑ v ∈ boxOneVectors, arcTerm k θ v =
        arcTerm k θ ![0, 1] + arcTerm k θ ![0, -1] + arcTerm k θ ![1, 0] +
          arcTerm k θ ![-1, 0] + arcTerm k θ ![1, 1] + arcTerm k θ ![-1, -1] +
          arcTerm k θ ![1, -1] + arcTerm k θ ![-1, 1] := by
    rw [boxOneVectors]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hbox]
  have heven_zpow : ∀ w : ℂ, (-w) ^ (-(k : ℤ)) = w ^ (-(k : ℤ)) := by
    intro w
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, hk2.neg_pow]
  have hneg_term (a b : ℤ) : arcTerm k θ ![-a, -b] = arcTerm k θ ![a, b] := by
    simp only [arcTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg]
    have hsum : (-(a : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
        (-(b : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ) / 2) =
        -((a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
          (b : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)) := by ring
    rw [hsum, heven_zpow]
  have h01 : arcTerm k θ ![0, 1] = Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) := by
    simp only [arcTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul,
      Int.cast_one, one_mul, zero_add, zpow_neg]
    rw [zpow_natCast, ← exp_natCast_mul, ← Complex.exp_neg]
    congr 1
    ring
  have h10 : arcTerm k θ ![1, 0] = Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ) / 2)) := by
    simp only [arcTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul,
      Int.cast_zero, zero_mul, add_zero, zpow_neg]
    rw [zpow_natCast, ← exp_natCast_mul, ← Complex.exp_neg]
    congr 1
    ring
  have h11 : arcTerm k θ ![1, 1] = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) ^ (-(k : ℤ)) := by
    simp only [arcTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
    have hexp1 : (θ : ℂ) / 2 * Complex.I = Complex.I * (θ : ℂ) / 2 := by ring
    have hexp2 : -((θ : ℂ) / 2) * Complex.I = -Complex.I * (θ : ℂ) / 2 := by ring
    rw [hexp1, hexp2]
    ring
  have h1m1 : arcTerm k θ ![1, -1] = (2 * Complex.I * Real.sin (θ / 2)) ^ (-(k : ℤ)) := by
    simp only [arcTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul,
      Int.cast_neg, neg_mul]
    congr 1
    rw [Complex.ofReal_sin, Complex.sin]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
    have hexp1 : -((θ : ℂ) / 2) * Complex.I = -Complex.I * (θ : ℂ) / 2 := by ring
    have hexp2 : (θ : ℂ) / 2 * Complex.I = Complex.I * (θ : ℂ) / 2 := by ring
    rw [hexp1, hexp2]
    rw [show -(Complex.I * (θ : ℂ)) / 2 = -Complex.I * (θ : ℂ) / 2 by ring]
    field_simp
    rw [Complex.I_sq]
    ring
  have hm01 : arcTerm k θ ![0, -1] = arcTerm k θ ![0, 1] := by
    simpa only [neg_zero] using hneg_term 0 1
  have hm10 : arcTerm k θ ![-1, 0] = arcTerm k θ ![1, 0] := by
    simpa only [neg_zero] using hneg_term 1 0
  have hm11 : arcTerm k θ ![-1, -1] = arcTerm k θ ![1, 1] := hneg_term 1 1
  have hm1m1 : arcTerm k θ ![-1, 1] = arcTerm k θ ![1, -1] := by
    simpa only [neg_neg] using hneg_term 1 (-1)
  rw [hm01, hm10, hm11, hm1m1, h01, h10, h11, h1m1]
  have hcos :
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) +
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ) / 2)) =
        2 * (Real.cos ((k : ℝ) * θ / 2) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    have hexp1 : (k : ℂ) * (θ : ℂ) / 2 * Complex.I =
        Complex.I * (k : ℂ) * (θ : ℂ) / 2 := by ring
    have hexp2 : -((k : ℂ) * (θ : ℂ) / 2) * Complex.I =
        -(Complex.I * (k : ℂ) * (θ : ℂ) / 2) := by ring
    rw [hexp1, hexp2]
    ring
  linear_combination hcos

private lemma norm_two_cos_half_zpow_le {k : ℕ} (hk : 12 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    ‖((2 * Real.cos (θ / 2) : ℝ) : ℂ) ^ (-(k : ℤ))‖ ≤ 1 / 64 := by
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (θ / 2) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos, hθ.1])
      (by linarith [Real.pi_pos, hθ.2]) (show θ / 2 ≤ Real.pi / 4 by linarith [hθ.2])
    simpa only [Real.cos_pi_div_four] using h
  have h2cos : Real.sqrt 2 ≤ 2 * Real.cos (θ / 2) := by linarith
  have hpos : 0 < 2 * Real.cos (θ / 2) := lt_of_lt_of_le (Real.sqrt_pos.mpr two_pos) h2cos
  rw [← Complex.ofReal_zpow, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hpos.le _),
    zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hpos k)]
  have hpow : (Real.sqrt 2) ^ 12 ≤ (2 * Real.cos (θ / 2)) ^ k := by
    calc
      (Real.sqrt 2) ^ 12 ≤ (Real.sqrt 2) ^ k :=
        pow_le_pow_right₀ (by
          rw [Real.le_sqrt' (by norm_num)]
          norm_num) hk
      _ ≤ (2 * Real.cos (θ / 2)) ^ k :=
        pow_le_pow_left₀ (Real.sqrt_nonneg 2) h2cos k
  have hsqrt12 : (Real.sqrt 2) ^ 12 = 64 := by
    calc
      (Real.sqrt 2) ^ 12 = ((Real.sqrt 2) ^ 2) ^ 6 := by ring
      _ = 2 ^ 6 := by rw [Real.sq_sqrt zero_le_two]
      _ = 64 := by norm_num
  rw [hsqrt12] at hpow
  linarith

private lemma norm_two_I_sin_half_zpow_le (k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    ‖(2 * Complex.I * Real.sin (θ / 2)) ^ (-(k : ℤ))‖ ≤ 1 := by
  have hsin_ge : 1 / 2 ≤ Real.sin (θ / 2) := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2])
      (show Real.pi / 6 ≤ θ / 2 by linarith [hθ.1])
    simpa only [Real.sin_pi_div_six] using h
  have hnorm : 1 ≤ ‖2 * Complex.I * Real.sin (θ / 2)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  rw [norm_zpow, zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hnorm)

private lemma hasSum_inv_add_two_mul_add_one :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have hsum (M : ℕ) :
      ∑ n ∈ Finset.range M, (1 : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ)) = 1 - 1 / ((M : ℝ) + 1) := by
    have hterm (n : ℕ) :
        (1 : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ)) =
          1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      field_simp
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) M]
    simp
  simp_rw [hsum]
  have htend : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_zero] using tendsto_const_nhds.sub htend

private lemma norm_tail_sum_le {k : ℕ} (hk : 12 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    ‖(1 / 2 : ℂ) * ∑' x : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ, arcTerm k θ x.val.val‖ ≤
      32 / 729 := by
  have hθoo : θ ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_lt_of_le (by positivity) hθ.1, lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos])⟩
  have hsumm_c : Summable fun x : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ ↦ arcTerm k θ x.val.val :=
    (summable_arcTerm (by omega) hθoo).subtype _
  have hsumm_norm_c :
      Summable fun x : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ ↦ ‖arcTerm k θ x.val.val‖ :=
    (summable_norm_arcTerm (by omega) hθoo).subtype _
  have hle_norm :
      ‖∑' x : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ, arcTerm k θ x.val.val‖ ≤
        ∑' x : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ, ‖arcTerm k θ x.val.val‖ :=
    norm_tsum_le_tsum_norm hsumm_norm_c
  let g : (Σ n : ℕ, ↥(Finset.box (α := ℤ × ℤ) (n + 2))) → ℝ := fun s ↦
    (4 / 3 : ℝ) ^ 6 / ((s.1 + 2 : ℝ) ^ 12)
  have hg_fib (n : ℕ) :
      ∑' p : ↥(Finset.box (α := ℤ × ℤ) (n + 2)), g ⟨n, p⟩ =
        (8 * (n + 2 : ℝ)) * ((4 / 3 : ℝ) ^ 6 / ((n + 2 : ℝ) ^ 12)) := by
    rw [tsum_fintype]
    simp only [g, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Int.card_box (by omega : n + 2 ≠ 0), nsmul_eq_mul]
    push_cast
    rfl
  have hg_fib_le (n : ℕ) :
      (8 * (n + 2 : ℝ)) * ((4 / 3 : ℝ) ^ 6 / ((n + 2 : ℝ) ^ 12)) ≤
        (64 / 729 : ℝ) * (1 / ((n + 2 : ℝ) * (n + 1 : ℝ))) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn1 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
    have hn9 : (512 : ℝ) ≤ ((n : ℝ) + 2) ^ 9 := by
      calc
        (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
        _ ≤ ((n : ℝ) + 2) ^ 9 := pow_le_pow_left₀ (by positivity) hn2 9
    have hn_prod : ((n : ℝ) + 2) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) ^ 2 := by
      nlinarith
    have hpow11 : (512 : ℝ) * (((n : ℝ) + 2) * ((n : ℝ) + 1)) ≤ ((n : ℝ) + 2) ^ 11 := by
      calc
        (512 : ℝ) * (((n : ℝ) + 2) * ((n : ℝ) + 1))
          ≤ ((n : ℝ) + 2) ^ 9 * ((n : ℝ) + 2) ^ 2 :=
            mul_le_mul hn9 hn_prod (by positivity) (by positivity)
        _ = ((n : ℝ) + 2) ^ 11 := by ring
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hden : (8 * (n + 2 : ℝ)) * ((4 / 3 : ℝ) ^ 6 / ((n + 2 : ℝ) ^ 12)) =
        8 * (4 / 3 : ℝ) ^ 6 / ((n : ℝ) + 2) ^ 11 := by
      field_simp [hne]
    rw [hden]
    have hfrac : 8 * (4 / 3 : ℝ) ^ 6 / ((n : ℝ) + 2) ^ 11 ≤
        8 * (4 / 3 : ℝ) ^ 6 / (512 * (((n : ℝ) + 2) * ((n : ℝ) + 1))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow11
    refine hfrac.trans_eq ?_
    have hden' : ((n : ℝ) + 2) * ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden']
    norm_num
  have hg_outer_summ :
      Summable fun n : ℕ ↦ ∑' p : ↥(Finset.box (α := ℤ × ℤ) (n + 2)), g ⟨n, p⟩ := by
    refine (hasSum_inv_add_two_mul_add_one.summable.mul_left (64 / 729 : ℝ)).of_nonneg_of_le
      (fun n ↦ by rw [hg_fib]; positivity) (fun n ↦ ?_)
    rw [hg_fib]
    exact hg_fib_le n
  have hg_summ : Summable g :=
    (summable_sigma_of_nonneg fun _ ↦ by dsimp [g]; positivity).mpr
      ⟨fun n ↦ hasSum_fintype _ |>.summable, hg_outer_summ⟩
  let ι : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ →
      Σ n : ℕ, ↥(Finset.box (α := ℤ × ℤ) (n + 2)) :=
    fun x ↦
      ⟨max (x.val.val 0).natAbs (x.val.val 1).natAbs - 2,
        ⟨(x.val.val 0, x.val.val 1), by
          have h2 := two_le_max_natAbs_of_notMem_boxOneGamma x.property
          rw [Int.mem_box, show max (x.val.val 0).natAbs (x.val.val 1).natAbs - 2 + 2 =
            max (x.val.val 0).natAbs (x.val.val 1).natAbs by omega]⟩⟩
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    have h1 : x.val.val 0 = y.val.val 0 ∧ x.val.val 1 = y.val.val 1 := by
      have hsnd' : ((ι x).2.val : ℤ × ℤ) = (ι y).2.val :=
        congrArg (fun s : Σ n : ℕ, ↥(Finset.box (α := ℤ × ℤ) (n + 2)) ↦
          (s.2.val : ℤ × ℤ)) hxy
      exact Prod.mk.inj hsnd'
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h1.1
    · exact h1.2
  have hpt : ∀ x : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ, ‖arcTerm k θ x.val.val‖ ≤ g (ι x) := by
    intro x
    let N : ℕ := max (x.val.val 0).natAbs (x.val.val 1).natAbs
    have hN2 : 2 ≤ N := two_le_max_natAbs_of_notMem_boxOneGamma x.property
    have hNsub : (ι x).1 + 2 = N := by
      dsimp only [ι, N]
      omega
    have hbase_sq : (3 / 4 : ℝ) * (N : ℝ) ^ 2 ≤
        ‖(x.val.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
          (x.val.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ ^ 2 := by
      have h := norm_arcTerm_base_sq_ge_three_fourths hθ x.val.val
      simpa only [N, Nat.cast_max] using h
    have h34_ge : (1 : ℝ) ≤ (3 / 4 : ℝ) * (N : ℝ) ^ 2 := by
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      nlinarith
    have hbase_ge : 1 ≤
        ‖(x.val.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
          (x.val.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ := by
      nlinarith [norm_nonneg ((x.val.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
        (x.val.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2))]
    have hterm_le : ‖arcTerm k θ x.val.val‖ ≤ ((3 / 4 : ℝ) * (N : ℝ) ^ 2) ^ (-6 : ℝ) := by
      rw [arcTerm, norm_zpow, zpow_neg, zpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_neg (norm_nonneg _)]
      have hstep1 :
          ‖(x.val.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
              (x.val.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ ^ (-(k : ℝ)) ≤
            ‖(x.val.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
              (x.val.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ ^ (-12 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge (by exact_mod_cast (by omega : -(k : ℤ) ≤ -12))
      have hbase_sq_eq :
          ‖(x.val.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
              (x.val.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ ^ (-12 : ℝ) =
            (‖(x.val.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
              (x.val.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ ^ 2) ^ (-6 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      have hstep2 :
          (‖(x.val.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
              (x.val.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ ^ 2) ^ (-6 : ℝ) ≤
            ((3 / 4 : ℝ) * (N : ℝ) ^ 2) ^ (-6 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase_sq (by norm_num)
      exact hstep1.trans (hbase_sq_eq ▸ hstep2)
    refine hterm_le.trans_eq ?_
    dsimp only [g]
    rw [show ((ι x).1 + 2 : ℝ) = (N : ℝ) by exact_mod_cast hNsub,
      show (-6 : ℝ) = (-((6 : ℕ) : ℝ)) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    field_simp
  have hsum_inj :
      ∑' x : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ, ‖arcTerm k θ x.val.val‖ ≤ ∑' s, g s :=
    hsumm_norm_c.tsum_le_tsum_of_inj ι hι_inj (fun _ _ ↦ by dsimp [g]; positivity) hpt hg_summ
  have hg_eval : ∑' s, g s ≤ 64 / 729 := by
    rw [hg_summ.tsum_sigma' (fun n ↦ (hasSum_fintype _).summable)]
    calc
      ∑' n : ℕ, ∑' p : ↥(Finset.box (α := ℤ × ℤ) (n + 2)), g ⟨n, p⟩
        ≤ ∑' n : ℕ, (64 / 729 : ℝ) * (1 / ((n + 2 : ℝ) * (n + 1 : ℝ))) :=
          hg_outer_summ.tsum_le_tsum (fun n ↦ (hg_fib n).symm ▸ hg_fib_le n)
            (hasSum_inv_add_two_mul_add_one.summable.mul_left _)
      _ = 64 / 729 := by
          rw [tsum_mul_left, hasSum_inv_add_two_mul_add_one.tsum_eq, mul_one]
  calc
    ‖(1 / 2 : ℂ) * ∑' x : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ, arcTerm k θ x.val.val‖
      = (1 / 2 : ℝ) * ‖∑' x : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ, arcTerm k θ x.val.val‖ := by
        rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_two]
    _ ≤ (1 / 2 : ℝ) * ∑' x : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ, ‖arcTerm k θ x.val.val‖ :=
        mul_le_mul_of_nonneg_left hle_norm (by positivity)
    _ ≤ (1 / 2 : ℝ) * 64 / 729 := by linarith [hsum_inj.trans hg_eval]
    _ = 32 / 729 := by norm_num

/-- **Rankin–Swinnerton-Dyer uniform arc bound**: for all even $k \ge 12$ and every
$\theta \in [\pi/3, \pi/2]$,
\[
  |F_k(\theta) - 2\cos(k\theta/2)| \;\le\; 1 + \frac{1}{64} + \frac{32}{729}.
\] -/
theorem abs_eisensteinArcReal_sub_two_mul_cos_le {k : ℕ} (hk : 12 ≤ k) (hk2 : Even k)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    |eisensteinArcReal (by omega : 3 ≤ k) θ - 2 * Real.cos ((k : ℝ) * θ / 2)| ≤
      1 + 1 / 64 + 32 / 729 := by
  have hθoo : θ ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_lt_of_le (by positivity) hθ.1, lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos])⟩
  have hsumm := summable_arcTerm (by omega : 3 ≤ k) hθoo
  have hsplit := hsumm.sum_add_tsum_compl (s := boxOneGamma)
  have hval :
      eisensteinArcVal (by omega : 3 ≤ k) θ - 2 * (Real.cos ((k : ℝ) * θ / 2) : ℂ) =
        ((2 * Real.cos (θ / 2) : ℝ) : ℂ) ^ (-(k : ℤ)) +
          (2 * Complex.I * Real.sin (θ / 2)) ^ (-(k : ℤ)) +
          (1 / 2 : ℂ) * ∑' x : ↑(boxOneGamma : Set (gammaSet 1 1 0))ᶜ, arcTerm k θ x.val.val := by
    rw [eisensteinArcVal_eq_tsum (by omega) hθoo, ← hsplit, mul_add, sum_boxOneGamma_eq hk2 θ]
    ring
  have hre :
      eisensteinArcReal (by omega : 3 ≤ k) θ - 2 * Real.cos ((k : ℝ) * θ / 2) =
        (eisensteinArcVal (by omega : 3 ≤ k) θ - 2 * (Real.cos ((k : ℝ) * θ / 2) : ℂ)).re := by
    rw [eisensteinArcReal_def]
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hval]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have h1 := norm_two_cos_half_zpow_le hk hθ
  have h2 := norm_two_I_sin_half_zpow_le k hθ
  have h3 := norm_tail_sum_le hk hθ
  linarith

/-- Strict Rankin–Swinnerton-Dyer arc bound $|F_k(\theta) - 2\cos(k\theta/2)| < 2$ for all
even $k \ge 12$ and $\theta \in [\pi/3, \pi/2]$. -/
theorem abs_eisensteinArcReal_sub_two_mul_cos_lt_two {k : ℕ} (hk : 12 ≤ k) (hk2 : Even k)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    |eisensteinArcReal (by omega : 3 ≤ k) θ - 2 * Real.cos ((k : ℝ) * θ / 2)| < 2 :=
  (abs_eisensteinArcReal_sub_two_mul_cos_le hk hk2 hθ).trans_lt (by norm_num)

/-- Positivity of $F_k(\theta)$ wherever $\cos(k\theta/2) = 1$ on $[\pi/3, \pi/2]$ for
even $k \ge 12$. -/
theorem eisensteinArcReal_pos_of_cos_eq_one {k : ℕ} (hk : 12 ≤ k) (hk2 : Even k)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2))
    (hcos : Real.cos ((k : ℝ) * θ / 2) = 1) :
    0 < eisensteinArcReal (by omega : 3 ≤ k) θ := by
  have hlt := abs_eisensteinArcReal_sub_two_mul_cos_lt_two hk hk2 hθ
  rw [hcos, mul_one] at hlt
  linarith [(abs_lt.mp hlt).1]

/-- Negativity of $F_k(\theta)$ wherever $\cos(k\theta/2) = -1$ on $[\pi/3, \pi/2]$ for
even $k \ge 12$. -/
theorem eisensteinArcReal_neg_of_cos_eq_neg_one {k : ℕ} (hk : 12 ≤ k) (hk2 : Even k)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2))
    (hcos : Real.cos ((k : ℝ) * θ / 2) = -1) :
    eisensteinArcReal (by omega : 3 ≤ k) θ < 0 := by
  have hlt := abs_eisensteinArcReal_sub_two_mul_cos_lt_two hk hk2 hθ
  rw [hcos] at hlt
  linarith [(abs_lt.mp hlt).2]

private lemma cos_k_mul_two_pi_mul_div {k j : ℕ} (hk : k ≠ 0) :
    Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (k : ℝ)) / 2) = (-1 : ℝ) ^ j := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have harg : (k : ℝ) * (2 * Real.pi * (j : ℝ) / (k : ℝ)) / 2 = (j : ℝ) * Real.pi := by
    field_simp [hkR]
  rw [harg, Real.cos_nat_mul_pi]

/-- At $\theta_j = 2\pi j / k \in [\pi/3, \pi/2]$ with $j$ even ($k \ge 12$ even),
$F_k(\theta_j) > 0$. In particular, when $12 \mid k$ and $j = k/6$, $F_k(\pi/3) > 0$. -/
theorem eisensteinArcReal_two_pi_mul_div_pos {k j : ℕ} (hk : 12 ≤ k) (hk2 : Even k)
    (hj : Even j) (hθ : 2 * Real.pi * (j : ℝ) / (k : ℝ) ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    0 < eisensteinArcReal (by omega : 3 ≤ k) (2 * Real.pi * (j : ℝ) / (k : ℝ)) := by
  refine eisensteinArcReal_pos_of_cos_eq_one hk hk2 hθ ?_
  rw [cos_k_mul_two_pi_mul_div (by omega), hj.neg_one_pow]

/-- At $\theta_j = 2\pi j / k \in [\pi/3, \pi/2]$ with $j$ odd ($k \ge 12$ even),
$F_k(\theta_j) < 0$. In particular, when $k \equiv 6 \pmod{12}$ and $j = k/6$,
$F_k(\pi/3) < 0$. -/
theorem eisensteinArcReal_two_pi_mul_div_neg {k j : ℕ} (hk : 12 ≤ k) (hk2 : Even k)
    (hj : Odd j) (hθ : 2 * Real.pi * (j : ℝ) / (k : ℝ) ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    eisensteinArcReal (by omega : 3 ≤ k) (2 * Real.pi * (j : ℝ) / (k : ℝ)) < 0 := by
  refine eisensteinArcReal_neg_of_cos_eq_neg_one hk hk2 hθ ?_
  rw [cos_k_mul_two_pi_mul_div (by omega), hj.neg_one_pow]

end ModularForm

end
