module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Fourier.LogPotentialEnergy

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Harmonic-Bump Trigonometric Polynomial Lift and Dirichlet Energy Bound

Under standard Lean axioms, this module constructs the $C_c^1(\mathbb{R}^2)$ planar lift of a
real-valued trigonometric polynomial on the unit circle via a frequency-scaled radial quartic bump
`radialQuarticBump (max |k| 1 * log ‖z‖ / log 2)` multiplying `(z / ‖z‖)^k`, and proves the
planar Dirichlet energy bound in terms of the Fourier coefficient sum $\sum_{k \in S} |k| |c_k|^2$.

## Main definitions

* `PaperLib.Fourier.trigPolyHarmonicLift`: the radial bump planar extension
  $\Psi(z) = \sum_{k \in S} \chi(\max(|k|, 1) \log \|z\| / \log 2)\,
  \mathrm{Re}(c_k (z / \|z\|)^k)$ on `EuclideanSpace ℝ (Fin 2)` (vanishing outside the annulus
  $1/2 < \|z\| < 2$).

## Main results

* `PaperLib.Fourier.trigPolyHarmonicLift_eq_zero_of_outside_annulus`: `trigPolyHarmonicLift c S`
  vanishes for `‖x‖ ≤ 1 / 2` and `2 ≤ ‖x‖`.
* `PaperLib.Fourier.trigPolyHarmonicLift_hasCompactSupport`: `trigPolyHarmonicLift c S` has
  compact support contained in `Metric.closedBall 0 2`.
* `PaperLib.Fourier.trigPolyHarmonicLift_contDiff`: `trigPolyHarmonicLift c S` is $C^1$ on
  `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.Fourier.integral_trigPolyHarmonicLift_eq`: integrating `trigPolyHarmonicLift c S`
  against a measure supported on $S^1$ equals the circle integral of `trigPolyEval c S`.
* `PaperLib.Fourier.dirichletEnergy_trigPolyHarmonicLift_le`: when $0 \notin S$, the planar
  Dirichlet energy of `trigPolyHarmonicLift c S` satisfies
  $\int_{\mathbb{R}^2} \|\nabla \Psi\|^2\,dx \le 2\pi \cdot 66 \sum_{k \in S} |k| \|c_k\|^2$.
* `PaperLib.Fourier.abs_trigPolyHarmonicLift_sub_trigPolyEval_le`: radial-approximation bound
  $|\Psi(z) - P(z)| \le \frac{2 |\log \|z\||}{\log 2} \sum_{k \in S} \max(|k|, 1) \|c_k\|$.
* `PaperLib.Fourier.abs_trigPolyHarmonicLift_sub_le`: global Lipschitz bound
  $|\Psi(x) - \Psi(y)| \le \bigl(20 \sum_{k \in S} \max(|k|, 1) \|c_k\|\bigr)\, \mathrm{dist}(x,
  y)$.

## References

* C. Favre and J. Rivera-Letelier, *Équidistribution quantitative des points de petite hauteur sur
  la droite projective*, Math. Ann. **335** (2006), 311–361.
* Piyush Kumar Jha, R. Thangadurai, *On Lehmer's Problem*, arXiv:2610.33631 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal InnerProductSpace Topology

namespace PaperLib.Fourier

section TrigPolyLift

/-- Planar $C_c^1$ lift of the trigonometric polynomial `trigPolyEval c S`, multiplying each
harmonic mode $\mathrm{Re}(c_k (z / \|z\|)^k)$ by the frequency-scaled radial quartic bump
`radialQuarticBump (max k.natAbs 1 * Real.log ‖z‖ / Real.log 2)`. -/
def trigPolyHarmonicLift (c : ℤ → ℂ) (S : Finset ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let z := Complex.orthonormalBasisOneI.repr.symm x
  if z = 0 then 0
  else
    ∑ k ∈ S,
      radialQuarticBump ((max (k.natAbs : ℝ) 1) * Real.log ‖z‖ / Real.log 2) *
        if 0 ≤ k then
          (c k * (z / (‖z‖ : ℂ)) ^ k.toNat).re
        else
          (c k * (star z / (‖z‖ : ℂ)) ^ (-k).toNat).re

/-- Unfolding lemma for `trigPolyHarmonicLift`. -/
theorem trigPolyHarmonicLift_def (c : ℤ → ℂ) (S : Finset ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyHarmonicLift c S x =
      let z := Complex.orthonormalBasisOneI.repr.symm x
      if z = 0 then 0
      else
        ∑ k ∈ S,
          radialQuarticBump ((max (k.natAbs : ℝ) 1) * Real.log ‖z‖ / Real.log 2) *
            if 0 ≤ k then
              (c k * (z / (‖z‖ : ℂ)) ^ k.toNat).re
            else
              (c k * (star z / (‖z‖ : ℂ)) ^ (-k).toNat).re := by
  rw [trigPolyHarmonicLift]

private lemma trigPolyHarmonicLift_eq_sum_polar (c : ℤ → ℂ) (S : Finset ℤ)
    {r θ : ℝ} (hr : 0 < r) :
    trigPolyHarmonicLift c S
        (Complex.orthonormalBasisOneI.repr (r * (Real.cos θ + Real.sin θ * Complex.I))) =
      ∑ k ∈ S,
        radialQuarticBump ((max (k.natAbs : ℝ) 1) * Real.log r / Real.log 2) *
          (c k * Complex.exp ((k : ℂ) * θ * Complex.I)).re := by
  let z : ℂ := r * (Real.cos θ + Real.sin θ * Complex.I)
  have hu_eq : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hu_norm : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ = 1 := by
    rw [hu_eq, Complex.norm_exp_ofReal_mul_I]
  have hz_norm : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hu_norm, mul_one]
  have hz_ne : z ≠ 0 := by rw [← norm_ne_zero_iff, hz_norm]; exact hr.ne'
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hstar_u : star ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, Complex.exp_mul_I, show -(θ : ℂ) = ((-θ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [trigPolyHarmonicLift_def, LinearIsometryEquiv.symm_apply_apply]
  change (if z = 0 then 0 else _) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ (hz_ne h).elim), hz_norm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    have hdiv : z / (r : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [z]; rw [mul_div_cancel_left₀ _ hr_c, hu_eq]
    rw [hdiv, ← Complex.exp_natCast_mul]
    have hkc : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by
      exact_mod_cast (Int.toNat_of_nonneg hk)
    rw [hkc]; ring_nf
  · simp only [hk, ↓reduceIte]
    have hstar_div : star z / (r : ℂ) = Complex.exp (-(θ : ℂ) * Complex.I) := by
      dsimp only [z]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm,
        ← Complex.star_def, hstar_u, mul_div_cancel_left₀ _ hr_c]
    rw [hstar_div, ← Complex.exp_natCast_mul]
    have hkc : ((-k).toNat : ℂ) = -(k : ℂ) := by
      have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hkc]; ring_nf

/-- `trigPolyHarmonicLift c S x` vanishes when `‖x‖ ≤ 1 / 2` or `2 ≤ ‖x‖`. -/
theorem trigPolyHarmonicLift_eq_zero_of_outside_annulus (c : ℤ → ℂ) (S : Finset ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1 / 2 ∨ 2 ≤ ‖x‖) :
    trigPolyHarmonicLift c S x = 0 := by
  let z := Complex.orthonormalBasisOneI.repr.symm x
  have hz_norm : ‖z‖ = ‖x‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map x
  rw [trigPolyHarmonicLift_def]
  by_cases hz : z = 0
  · exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hge_log2 : Real.log 2 ≤ |Real.log ‖z‖| := by
      rcases hx with hle | hge
      · have hle' : ‖z‖ ≤ (2 : ℝ)⁻¹ := by rw [hz_norm]; linarith
        have hneg : Real.log ‖z‖ ≤ -Real.log 2 := by
          rw [← Real.log_inv]; exact Real.log_le_log hz_pos hle'
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hge' : 2 ≤ ‖z‖ := by rw [hz_norm]; exact hge
        have hpos : Real.log 2 ≤ Real.log ‖z‖ := Real.log_le_log (by norm_num) hge'
        rw [abs_of_nonneg (by linarith)]; exact hpos
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hge1 : 1 ≤ |max (k.natAbs : ℝ) 1 * Real.log ‖z‖ / Real.log 2| := by
      have hm : 1 ≤ max (k.natAbs : ℝ) 1 := le_max_right _ _
      rw [abs_div, abs_mul, abs_of_pos hlog2, abs_of_pos (by positivity), le_div_iff₀ hlog2,
        one_mul]
      nlinarith
    rw [radialQuarticBump_eq_zero_of_one_le hge1, zero_mul]

/-- `trigPolyHarmonicLift c S` has compact support on `EuclideanSpace ℝ (Fin 2)`. -/
theorem trigPolyHarmonicLift_hasCompactSupport (c : ℤ → ℂ) (S : Finset ℤ) :
    HasCompactSupport (trigPolyHarmonicLift c S) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hx (trigPolyHarmonicLift_eq_zero_of_outside_annulus c S (Or.inr (not_le.mp hlt).le))

/-- On the unit circle `‖x‖ = 1`, `trigPolyHarmonicLift c S x` equals `trigPolyEval c S`
evaluated at `Complex.orthonormalBasisOneI.repr.symm x`. -/
theorem trigPolyHarmonicLift_eq_trigPolyEval_on_unitCircle (c : ℤ → ℂ) (S : Finset ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    trigPolyHarmonicLift c S x = trigPolyEval c S (Complex.orthonormalBasisOneI.repr.symm x) := by
  let z := Complex.orthonormalBasisOneI.repr.symm x
  have hz_norm : ‖z‖ = 1 := by
    simpa [z] using (Complex.orthonormalBasisOneI.repr.symm.norm_map x).trans hx
  have hz_ne : z ≠ 0 := by rw [← norm_ne_zero_iff, hz_norm]; exact one_ne_zero
  rw [trigPolyHarmonicLift_def, trigPolyEval_def]
  change (if z = 0 then 0 else _) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ (hz_ne h).elim), hz_norm, Real.log_one]
  simp only [mul_zero, zero_div, radialQuarticBump_zero, one_mul, Complex.re_sum,
    Complex.ofReal_one, div_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : 0 ≤ k
  · simp [hk]
  · simp [hk]

/-- Integrating `trigPolyHarmonicLift c S` against a measure supported on `‖x‖ = 1` equals the
corresponding integral of `trigPolyEval c S`. -/
theorem integral_trigPolyHarmonicLift_eq (c : ℤ → ℂ) (S : Finset ℤ)
    (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (hsupp : ∀ᵐ x ∂μ, ‖x‖ = 1) :
    ∫ x, trigPolyHarmonicLift c S x ∂μ =
      ∫ x, trigPolyEval c S (Complex.orthonormalBasisOneI.repr.symm x) ∂μ :=
  integral_congr_ae
    (hsupp.mono fun _ hx ↦ trigPolyHarmonicLift_eq_trigPolyEval_on_unitCircle c S hx)

/-- `trigPolyHarmonicLift c S` is continuously differentiable ($C^1$) on
`EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem trigPolyHarmonicLift_contDiff (c : ℤ → ℂ) (S : Finset ℤ) :
    ContDiff ℝ 1 (trigPolyHarmonicLift c S) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1 / 2
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact trigPolyHarmonicLift_eq_zero_of_outside_annulus c S (Or.inl hy.le)
  · have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp only [norm_zero] at hx; linarith
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let Ls : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp L
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      ∑ k ∈ S,
        radialQuarticBump ((max (k.natAbs : ℝ) 1) * Real.log ‖y‖ / Real.log 2) *
          if 0 ≤ k then
            (c k * (‖y‖⁻¹ • L y) ^ k.toNat).re
          else
            (c k * (‖y‖⁻¹ • Ls y) ^ (-k).toNat).re
    have hnorm_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x :=
      contDiffAt_norm ℝ hx0
    have hinv_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹) x :=
      hnorm_cd.inv (norm_ne_zero_iff.mpr hx0)
    have hlog_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) x :=
      hnorm_cd.log (norm_ne_zero_iff.mpr hx0)
    have hg_cd : ContDiffAt ℝ 1 g x := by
      refine ContDiffAt.sum fun k _ ↦ ?_
      have hbump_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          radialQuarticBump ((max (k.natAbs : ℝ) 1) * Real.log ‖y‖ / Real.log 2)) x :=
        (contDiff_radialQuarticBump.contDiffAt).comp x
          ((contDiffAt_const.mul hlog_cd).div_const (Real.log 2))
      refine hbump_cd.mul ?_
      by_cases hk : 0 ≤ k
      · simp only [hk, ↓reduceIte]
        exact Complex.reCLM.contDiff.contDiffAt.comp x
          (contDiffAt_const.mul ((hinv_cd.smul L.contDiff.contDiffAt).pow k.toNat))
      · simp only [hk, ↓reduceIte]
        exact Complex.reCLM.contDiff.contDiffAt.comp x
          (contDiffAt_const.mul ((hinv_cd.smul Ls.contDiff.contDiffAt).pow (-k).toNat))
    refine hg_cd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.mem_nhds hx0)] with y hy0
    have hzy : Complex.orthonormalBasisOneI.repr.symm y ≠ 0 := by
      simpa using
        (LinearEquiv.map_ne_zero_iff Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv).mpr hy0
    rw [trigPolyHarmonicLift_def]
    change (if Complex.orthonormalBasisOneI.repr.symm y = 0 then 0 else _) = g y
    rw [ite_eq_right_iff.mpr (fun h ↦ (hzy h).elim)]
    simp only [g, L, Ls, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.coe_comp,
      Function.comp_def, Complex.conjCLE_apply, Complex.orthonormalBasisOneI.repr.symm.norm_map y]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]
      congr 2
      rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
    · simp only [hk, ↓reduceIte]
      congr 2
      rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
      rfl

private lemma polar_gradient_sq_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r θ : ℝ} (hr : 0 < r)
    (hf : DifferentiableAt ℝ f
      (Complex.orthonormalBasisOneI.repr (r * (Real.cos θ + Real.sin θ * Complex.I)))) :
    let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦
      Complex.orthonormalBasisOneI.repr (p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I))
    (deriv (fun s ↦ f (Φ (s, θ))) r) ^ 2 + r⁻¹ ^ 2 * (deriv (fun t ↦ f (Φ (r, t))) θ) ^ 2 =
      ∑ j : Fin 2, (fderiv ℝ f (Φ (r, θ)) (EuclideanSpace.single j 1)) ^ 2 := by
  intro Φ
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hΦ_eq (s t : ℝ) :
      Φ (s, t) = (s * Real.cos t) • e0 + (s * Real.sin t) • e1 := by
    ext j
    have hz : (s : ℂ) * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) =
        ((s * Real.cos t : ℝ) : ℂ) + ((s * Real.sin t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [Φ]
    rw [hz]
    change (Complex.orthonormalBasisOneI.repr _).ofLp j = _
    rw [Complex.orthonormalBasisOneI_repr_apply]
    fin_cases j <;> simp [e0, e1, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hr_deriv : HasDerivAt (fun s ↦ Φ (s, θ)) (Real.cos θ • e0 + Real.sin θ • e1) r := by
    have hfn : (fun s ↦ Φ (s, θ)) = fun s ↦ (s * Real.cos θ) • e0 + (s * Real.sin θ) • e1 :=
      funext fun s ↦ hΦ_eq s θ
    rw [hfn]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s * Real.cos θ) • e0) ((1 * Real.cos θ) • e0) r :=
      ((hasDerivAt_id r).mul_const (Real.cos θ)).smul_const e0
    have h2 : HasDerivAt (fun s : ℝ ↦ (s * Real.sin θ) • e1) ((1 * Real.sin θ) • e1) r :=
      ((hasDerivAt_id r).mul_const (Real.sin θ)).smul_const e1
    convert h1.add h2 using 1
    simp [one_mul]
  have hθ_deriv : HasDerivAt (fun t ↦ Φ (r, t))
      ((-r * Real.sin θ) • e0 + (r * Real.cos θ) • e1) θ := by
    have hfn : (fun t ↦ Φ (r, t)) = fun t ↦ (r * Real.cos t) • e0 + (r * Real.sin t) • e1 :=
      funext fun t ↦ hΦ_eq r t
    rw [hfn]
    have h1 : HasDerivAt (fun t : ℝ ↦ (r * Real.cos t) • e0) ((r * -Real.sin θ) • e0) θ :=
      ((Real.hasDerivAt_cos θ).const_mul r).smul_const e0
    have h2 : HasDerivAt (fun t : ℝ ↦ (r * Real.sin t) • e1) ((r * Real.cos θ) • e1) θ :=
      ((Real.hasDerivAt_sin θ).const_mul r).smul_const e1
    convert h1.add h2 using 1
    simp [mul_neg, neg_mul]
  have hfr : deriv (fun s ↦ f (Φ (s, θ))) r =
      Real.cos θ * fderiv ℝ f (Φ (r, θ)) e0 + Real.sin θ * fderiv ℝ f (Φ (r, θ)) e1 := by
    have hd := (hf.hasFDerivAt.comp_hasDerivAt r hr_deriv).deriv
    change deriv (fun s ↦ f (Φ (s, θ))) r = _ at hd
    rw [hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hfθ : deriv (fun t ↦ f (Φ (r, t))) θ =
      (-r * Real.sin θ) * fderiv ℝ f (Φ (r, θ)) e0 +
        (r * Real.cos θ) * fderiv ℝ f (Φ (r, θ)) e1 := by
    have hd := (hf.hasFDerivAt.comp_hasDerivAt θ hθ_deriv).deriv
    change deriv (fun t ↦ f (Φ (r, t))) θ = _ at hd
    rw [hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hfr, hfθ, Fin.sum_univ_two]
  dsimp only [e0, e1]
  have hcs := Real.cos_sq_add_sin_sq θ
  field_simp [hr.ne']
  nlinarith [sq_nonneg (fderiv ℝ f (Φ (r, θ)) (EuclideanSpace.single 0 1)),
    sq_nonneg (fderiv ℝ f (Φ (r, θ)) (EuclideanSpace.single 1 1))]

private lemma integral_Ioo_neg_pi_pi_exp_mul_I (m : ℤ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hm : m = 0
  · subst hm; simp; ring
  · simp only [hm, ↓reduceIte]
    have hm_ne : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
          (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have hp : HasDerivAt (fun t : ℝ ↦ ((m : ℂ) * Complex.I) * (t : ℂ))
          ((m : ℂ) * Complex.I * 1) θ := (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul _
      have hp' : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * (t : ℂ) * Complex.I)
          ((m : ℂ) * Complex.I) θ := by
        convert hp using 1
        · ext t; ring
        · ring
      have hdiv := (hp'.cexp).div_const ((m : ℂ) * Complex.I)
      convert hdiv using 1
      field_simp [hm_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Continuous.intervalIntegrable (by fun_prop) _ _))]
    have hexp_eq : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((m : ℂ) * (-Real.pi : ℂ) * Complex.I) := by
      rw [← sub_eq_zero]
      have hmul : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
          Complex.exp ((m : ℂ) * (-Real.pi : ℂ) * Complex.I) *
            Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hmul, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
    rw [show ((-Real.pi : ℝ) : ℂ) = -(Real.pi : ℂ) from Complex.ofReal_neg Real.pi,
      hexp_eq, sub_self]

private lemma integrableOn_finset_sum' {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {s : Set α} (T : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ T, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ T, f i x) s μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a T, f i x) = fun x ↦ f a x + ∑ i ∈ T, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a T)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum' {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {s : Set α} (T : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ T, IntegrableOn (f i) s μ) :
    ∫ x in s, ∑ i ∈ T, f i x ∂μ = ∑ i ∈ T, ∫ x in s, f i x ∂μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have ha_int : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a T)
    have hT_int : IntegrableOn (fun x ↦ ∑ i ∈ T, f i x) s μ :=
      integrableOn_finset_sum' T fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hT_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_Ioo_neg_pi_pi_re_sum_sq_le (S : Finset ℤ) (d : ℤ → ℂ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        (∑ k ∈ S, (d k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) ^ 2 ≤
      2 * Real.pi * ∑ k ∈ S, ‖d k‖ ^ 2 := by
  have hpoint (θ : ℝ) :
      (∑ k ∈ S, (d k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) ^ 2 ≤
        ‖∑ k ∈ S, d k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 := by
    rw [← Complex.re_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq]
    linarith [mul_self_nonneg (∑ k ∈ S, d k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).im]
  have hcont_l : Continuous (fun θ : ℝ ↦
      (∑ k ∈ S, (d k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) ^ 2) := by
    fun_prop
  have hcont_r : Continuous (fun θ : ℝ ↦
      ‖∑ k ∈ S, d k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2) := by
    fun_prop
  have hle : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (∑ k ∈ S, (d k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) ^ 2 ≤
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ‖∑ k ∈ S, d k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 :=
    setIntegral_mono_on (hcont_l.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (hcont_r.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      measurableSet_Ioo (fun θ _ ↦ hpoint θ)
  refine hle.trans_eq ?_
  have hexp_norm (θ : ℝ) :
      ‖∑ k ∈ S, d k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 =
        ∑ k ∈ S, ∑ j ∈ S,
          (d k * star (d j) * Complex.exp (((k - j : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re := by
    rw [← Complex.normSq_eq_norm_sq]
    have hns (w : ℂ) : Complex.normSq w = (w * (starRingEnd ℂ) w).re := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [hns, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconj : (starRingEnd ℂ) (d j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) =
          star (d j) * Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [map_mul, ← Complex.exp_conj]
        have hc : (starRingEnd ℂ) ((j : ℂ) * (θ : ℂ) * Complex.I) =
            -(j : ℂ) * (θ : ℂ) * Complex.I := by
          simp [Complex.conj_ofReal, Complex.conj_I]
        rw [hc, Complex.star_def]
      have he : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp (((k - j : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; push_cast; congr 1; ring
      rw [hconj]
      congr 1
      calc (d k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) *
            (star (d j) * Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I))
          = d k * star (d j) * (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I)) := by ring
        _ = d k * star (d j) * Complex.exp (((k - j : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by rw [he]
  simp_rw [hexp_norm]
  have hint_term (k j : ℤ) : IntegrableOn (fun θ : ℝ ↦
      (d k * star (d j) * Complex.exp (((k - j : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re)
      (Set.Ioo (-Real.pi) Real.pi) :=
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [setIntegral_finset_sum' S fun k _ ↦
    integrableOn_finset_sum' S fun j _ ↦ hint_term k j]
  simp_rw [setIntegral_finset_sum' S fun j _ ↦ hint_term _ j]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.add_sum_erase S _ hk]
  have hdiag : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (d k * star (d k) * Complex.exp (((k - k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re =
      2 * Real.pi * ‖d k‖ ^ 2 := by
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, Complex.star_def,
      Complex.mul_conj', ← Complex.normSq_eq_norm_sq, setIntegral_const,
      Measure.real_def, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul]
    rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re, mul_comm]
  have hoff : ∑ j ∈ S.erase k, ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (d k * star (d j) * Complex.exp (((k - j : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hkj : k - j ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm
    have hint_c : IntegrableOn (fun θ : ℝ ↦
        d k * star (d j) * Complex.exp (((k - j : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
        (Set.Ioo (-Real.pi) Real.pi) :=
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hre_int := Complex.reCLM.integral_comp_comm hint_c
    simp only [Complex.reCLM_apply] at hre_int
    rw [hre_int, integral_const_mul, integral_Ioo_neg_pi_pi_exp_mul_I (k - j),
      ite_eq_right_iff.mpr fun h ↦ (hkj h).elim, mul_zero, Complex.zero_re]
  rw [hdiag, hoff, add_zero]

private lemma one_half_lt_log_two_lt_one : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  rw [one_div, Real.log_inv] at h1
  exact ⟨by linarith, by linarith⟩

private lemma radial_mode_energy_le {m : ℕ} (hm : 1 ≤ m) :
    ∫ r in Set.Ioo (1 / 2 : ℝ) 2,
      (r * (deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)) r) ^ 2 +
        ((m : ℝ) ^ 2 / r) * (radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2)) ^ 2) ≤
      66 * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hlog2_gt, hlog2_lt⟩ := one_half_lt_log_two_lt_one
  have hlog2_pos : 0 < Real.log 2 := by linarith
  let a : ℝ := Real.exp (-Real.log 2 / m)
  let b : ℝ := Real.exp (Real.log 2 / m)
  have ha_pos : 0 < a := Real.exp_pos _
  have hb_pos : 0 < b := Real.exp_pos _
  have ha_ge : 1 / 2 ≤ a := by
    have hle : -Real.log 2 ≤ -Real.log 2 / m := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_self hlog2_pos.le (by exact_mod_cast hm)
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      _ ≤ a := Real.exp_le_exp.mpr hle
  have hb_le : b ≤ 2 := by
    have hle : Real.log 2 / m ≤ Real.log 2 :=
      div_le_self hlog2_pos.le (by exact_mod_cast hm)
    calc b ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hle
      _ = 2 := Real.exp_log (by norm_num)
  have hab : a ≤ b := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by linarith) hm_pos.le)
  let Φ : ℝ → ℝ := fun r ↦
    r * (deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)) r) ^ 2 +
      ((m : ℝ) ^ 2 / r) * (radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2)) ^ 2
  have hΦ_zero : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, r ∉ Set.Icc a b → Φ r = 0 := by
    intro r hr_icc hr_nmem
    have hr_pos : 0 < r := by linarith [hr_icc.1]
    have hlt_or_gt : r < a ∨ b < r :=
      (not_and_or.mp hr_nmem).imp not_le.mp not_le.mp
    have hgt1_all : ∀ s : ℝ, (0 < s ∧ (s < a ∨ b < s)) →
        1 < |(m : ℝ) * Real.log s / Real.log 2| := by
      intro s ⟨hs_pos, hs_out⟩
      rw [abs_div, abs_of_pos hlog2_pos, one_lt_div hlog2_pos, abs_mul, abs_of_pos hm_pos]
      rcases hs_out with hlt' | hgt'
      · have hlog : Real.log s < -Real.log 2 / m := by
          simpa [a] using Real.log_lt_log hs_pos hlt'
        have hmul : (m : ℝ) * Real.log s < -Real.log 2 := by
          calc (m : ℝ) * Real.log s < (m : ℝ) * (-Real.log 2 / m) :=
                mul_lt_mul_of_pos_left hlog hm_pos
            _ = -Real.log 2 := by field_simp [hm_pos.ne']
        have hneg : Real.log s < 0 :=
          (mul_neg_iff.mp (by linarith : (m : ℝ) * Real.log s < 0)).elim
            (fun h ↦ h.2) (fun h ↦ absurd h.1 hm_pos.not_gt)
        rw [abs_of_neg hneg]; linarith
      · have hlog : Real.log 2 / m < Real.log s := by
          simpa [b] using Real.log_lt_log hb_pos hgt'
        have hmul : Real.log 2 < (m : ℝ) * Real.log s := by
          calc Real.log 2 = (m : ℝ) * (Real.log 2 / m) := by field_simp [hm_pos.ne']
            _ < (m : ℝ) * Real.log s := mul_lt_mul_of_pos_left hlog hm_pos
        have hpos : 0 < Real.log s :=
          (mul_pos_iff.mp (by linarith : 0 < (m : ℝ) * Real.log s)).elim
            (fun h ↦ h.2) (fun h ↦ absurd h.1 hm_pos.not_gt)
        rw [abs_of_pos hpos]; exact hmul
    have hnhds : {s : ℝ | 0 < s ∧ (s < a ∨ b < s)} ∈ 𝓝 r :=
      (isOpen_Ioi.inter (isOpen_Iio.union isOpen_Ioi)).mem_nhds ⟨hr_pos, hlt_or_gt⟩
    have hderiv0 : deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)) r = 0 :=
      ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun s hs ↦
          radialQuarticBump_eq_zero_of_one_le (hgt1_all s hs).le)).deriv
    have hval0 : radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2) = 0 :=
      radialQuarticBump_eq_zero_of_one_le (hgt1_all r ⟨hr_pos, hlt_or_gt⟩).le
    dsimp only [Φ]
    rw [hderiv0, hval0]; ring
  have hΦ_bound : ∀ r ∈ Set.Icc a b,
      Φ r ≤ (16 * (m : ℝ) ^ 2 / (Real.log 2) ^ 2 + (m : ℝ) ^ 2) * r⁻¹ := by
    intro r hr_mem
    have hr_pos : 0 < r := lt_of_lt_of_le ha_pos hr_mem.1
    have hderiv_val : deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)) r =
        deriv radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2) *
          ((m : ℝ) / (r * Real.log 2)) := by
      have hlog_d : HasDerivAt (fun s ↦ (m : ℝ) * Real.log s / Real.log 2)
          ((m : ℝ) / (r * Real.log 2)) r := by
        have hd := ((Real.hasDerivAt_log hr_pos.ne').const_mul (m : ℝ)).div_const (Real.log 2)
        convert hd using 1; ring
      have hb_d : HasDerivAt radialQuarticBump
          (deriv radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2))
          ((m : ℝ) * Real.log r / Real.log 2) :=
        (contDiff_radialQuarticBump.differentiable (by decide) _).hasDerivAt
      exact (hb_d.comp r hlog_d).deriv
    have hderiv_abs : |deriv radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2)| ≤ 4 := by
      rw [deriv_radialQuarticBump]
      split_ifs with hu
      · have hsq : ((m : ℝ) * Real.log r / Real.log 2) ^ 2 ≤ 1 :=
          (sq_le_one_iff_abs_le_one _).mpr hu
        have h1 : |1 - ((m : ℝ) * Real.log r / Real.log 2) ^ 2| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((m : ℝ) * Real.log r / Real.log 2)]
        calc |-4 * ((m : ℝ) * Real.log r / Real.log 2) *
              (1 - ((m : ℝ) * Real.log r / Real.log 2) ^ 2)|
            = 4 * |(m : ℝ) * Real.log r / Real.log 2| *
                |1 - ((m : ℝ) * Real.log r / Real.log 2) ^ 2| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
          _ ≤ 4 * 1 * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) h1
                (abs_nonneg _) (by positivity)
          _ = 4 := by norm_num
      · simp
    have hderiv_sq : (deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)) r) ^ 2 ≤
        16 * (m : ℝ) ^ 2 / (r ^ 2 * (Real.log 2) ^ 2) := by
      rw [hderiv_val, mul_pow]
      have h1 : (deriv radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2)) ^ 2 ≤ 16 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (deriv radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2))]
      calc (deriv radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2)) ^ 2 *
            ((m : ℝ) / (r * Real.log 2)) ^ 2
          ≤ 16 * ((m : ℝ) / (r * Real.log 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = 16 * (m : ℝ) ^ 2 / (r ^ 2 * (Real.log 2) ^ 2) := by ring
    have hbump_sq : (radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2)) ^ 2 ≤ 1 := by
      have h0 := radialQuarticBump_nonneg ((m : ℝ) * Real.log r / Real.log 2)
      have h1 := radialQuarticBump_le_one ((m : ℝ) * Real.log r / Real.log 2)
      nlinarith
    dsimp only [Φ]
    have ht1 : r * (deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)) r) ^ 2 ≤
        (16 * (m : ℝ) ^ 2 / (Real.log 2) ^ 2) * r⁻¹ := by
      calc r * (deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)) r) ^ 2
          ≤ r * (16 * (m : ℝ) ^ 2 / (r ^ 2 * (Real.log 2) ^ 2)) :=
            mul_le_mul_of_nonneg_left hderiv_sq hr_pos.le
        _ = (16 * (m : ℝ) ^ 2 / (Real.log 2) ^ 2) * r⁻¹ := by
            field_simp [hr_pos.ne', hlog2_pos.ne']
    have ht2 : ((m : ℝ) ^ 2 / r) * (radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2)) ^ 2 ≤
        (m : ℝ) ^ 2 * r⁻¹ := by
      calc ((m : ℝ) ^ 2 / r) * (radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2)) ^ 2
          ≤ ((m : ℝ) ^ 2 / r) * 1 :=
            mul_le_mul_of_nonneg_left hbump_sq (div_nonneg (sq_nonneg _) hr_pos.le)
        _ = (m : ℝ) ^ 2 * r⁻¹ := by rw [mul_one, div_eq_mul_inv]
    linarith
  have hΦ_cont : ContinuousOn Φ (Set.Icc (1 / 2 : ℝ) 2) := by
    have hlog_on : ContinuousOn Real.log (Set.Icc (1 / 2 : ℝ) 2) :=
      Real.continuousOn_log.mono fun r hr ↦ ne_of_gt (by linarith [hr.1])
    have hd_eq : Set.EqOn (deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)))
        (fun r ↦ deriv radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2) *
          ((m : ℝ) / (r * Real.log 2))) (Set.Icc (1 / 2 : ℝ) 2) := by
      intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hlog_d : HasDerivAt (fun s ↦ (m : ℝ) * Real.log s / Real.log 2)
          ((m : ℝ) / (r * Real.log 2)) r := by
        have hd := ((Real.hasDerivAt_log hr_pos.ne').const_mul (m : ℝ)).div_const (Real.log 2)
        convert hd using 1; ring
      have hb_d : HasDerivAt radialQuarticBump
          (deriv radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2))
          ((m : ℝ) * Real.log r / Real.log 2) :=
        (contDiff_radialQuarticBump.differentiable (by decide) _).hasDerivAt
      exact (hb_d.comp r hlog_d).deriv
    have hderiv_cont : ContinuousOn
        (deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)))
        (Set.Icc (1 / 2 : ℝ) 2) := by
      refine ContinuousOn.congr ?_ hd_eq
      have hcd : Continuous (deriv radialQuarticBump) :=
        (contDiff_radialQuarticBump.continuous_deriv (by decide))
      exact (hcd.comp_continuousOn ((continuousOn_const.mul hlog_on).div_const _)).mul
        (continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun r hr ↦
          mul_ne_zero (ne_of_gt (by linarith [hr.1])) hlog2_pos.ne')
    refine (continuousOn_id.mul (hderiv_cont.pow 2)).add ?_
    refine (continuousOn_const.div (continuousOn_id (s := Set.Icc (1 / 2 : ℝ) 2)) fun r hr ↦
      ne_of_gt (lt_of_lt_of_le (by norm_num) hr.1)).mul ?_
    exact ((contDiff_radialQuarticBump.continuous.comp_continuousOn
      ((continuousOn_const.mul hlog_on).div_const _)).pow 2)
  have hΦ_int_ab : IntegrableOn Φ (Set.Icc a b) :=
    hΦ_cont.integrableOn_Icc.mono_set (Set.Icc_subset_Icc ha_ge hb_le)
  have hinv_int : IntegrableOn (fun r : ℝ ↦
      (16 * (m : ℝ) ^ 2 / (Real.log 2) ^ 2 + (m : ℝ) ^ 2) * r⁻¹) (Set.Icc a b) :=
    (continuousOn_const.mul ((continuousOn_id (s := Set.Icc a b)).inv₀ fun r hr ↦
      ne_of_gt (lt_of_lt_of_le ha_pos hr.1))).integrableOn_Icc
  have heq_ab : ∫ r in Set.Ioo (1 / 2 : ℝ) 2, Φ r = ∫ r in Set.Icc a b, Φ r := by
    rw [MeasureTheory.setIntegral_congr_set (E := ℝ) (MeasureTheory.Ioo_ae_eq_Icc (α := ℝ)),
      ← integral_indicator (E := ℝ) (f := Φ) measurableSet_Icc,
      ← integral_indicator (E := ℝ) (f := Φ) measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hr1 : r ∈ Set.Icc (1 / 2 : ℝ) 2
    · by_cases hr2 : r ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hr1, Set.indicator_of_mem hr2]
      · rw [Set.indicator_of_mem hr1, Set.indicator_of_notMem hr2, hΦ_zero r hr1 hr2]
    · have hr2 : r ∉ Set.Icc a b := fun h ↦ hr1 (Set.Icc_subset_Icc ha_ge hb_le h)
      rw [Set.indicator_of_notMem hr1, Set.indicator_of_notMem hr2]
  have hint_inv_val : ∫ r in Set.Icc a b, r⁻¹ = 2 * Real.log 2 / m := by
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha_pos hb_pos]
    dsimp only [a, b]
    rw [← Real.exp_sub, Real.log_exp]
    ring
  have hfinal_le : (16 * (m : ℝ) ^ 2 / (Real.log 2) ^ 2 + (m : ℝ) ^ 2) *
      (2 * Real.log 2 / m) ≤ 66 * (m : ℝ) := by
    have heq_alg : (16 * (m : ℝ) ^ 2 / (Real.log 2) ^ 2 + (m : ℝ) ^ 2) *
        (2 * Real.log 2 / m) = (32 / Real.log 2 + 2 * Real.log 2) * m := by
      field_simp [hm_pos.ne', hlog2_pos.ne']; ring
    rw [heq_alg]
    have h32 : 32 / Real.log 2 ≤ 64 := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    nlinarith
  calc ∫ r in Set.Ioo (1 / 2 : ℝ) 2, Φ r
      = ∫ r in Set.Icc a b, Φ r := heq_ab
    _ ≤ ∫ r in Set.Icc a b, (16 * (m : ℝ) ^ 2 / (Real.log 2) ^ 2 + (m : ℝ) ^ 2) * r⁻¹ :=
        setIntegral_mono_on hΦ_int_ab hinv_int measurableSet_Icc hΦ_bound
    _ = (16 * (m : ℝ) ^ 2 / (Real.log 2) ^ 2 + (m : ℝ) ^ 2) * (2 * Real.log 2 / m) := by
        rw [integral_const_mul, hint_inv_val]
    _ ≤ 66 * (m : ℝ) := hfinal_le

/-- **Planar Dirichlet Energy Bound for `trigPolyHarmonicLift`**: when `0 ∉ S`,
`∫ x, ∑ j, (fderiv ℝ (trigPolyHarmonicLift c S) x (EuclideanSpace.single j 1)) ^ 2 ≤
  2 * π * 66 * ∑ k ∈ S, k.natAbs * ‖c k‖ ^ 2`. -/
theorem dirichletEnergy_trigPolyHarmonicLift_le (c : ℤ → ℂ) {S : Finset ℤ} (hS : (0 : ℤ) ∉ S) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        ∑ j : Fin 2, (fderiv ℝ (trigPolyHarmonicLift c S) x (EuclideanSpace.single j 1)) ^ 2 ≤
      2 * Real.pi * 66 * ∑ k ∈ S, (k.natAbs : ℝ) * ‖c k‖ ^ 2 := by
  let Ψ := trigPolyHarmonicLift c S
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ∑ j : Fin 2, (fderiv ℝ Ψ x (EuclideanSpace.single j 1)) ^ 2
  have hΨ_c1 := trigPolyHarmonicLift_contDiff c S
  have hΨ_diff : Differentiable ℝ Ψ := hΨ_c1.differentiable (by decide)
  have hG_cont : Continuous G := by
    change Continuous fun x ↦ ∑ j : Fin 2, (fderiv ℝ Ψ x (EuclideanSpace.single j 1)) ^ 2
    rw [show (fun x ↦ ∑ j : Fin 2, (fderiv ℝ Ψ x (EuclideanSpace.single j 1)) ^ 2) =
        fun x ↦ (fderiv ℝ Ψ x (EuclideanSpace.single 0 1)) ^ 2 +
          (fderiv ℝ Ψ x (EuclideanSpace.single 1 1)) ^ 2 by
      ext x; exact Fin.sum_univ_two _]
    exact (((hΨ_c1.continuous_fderiv (by decide)).clm_apply continuous_const).pow 2).add
      (((hΨ_c1.continuous_fderiv (by decide)).clm_apply continuous_const).pow 2)
  have hG_zero_out : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ < 1 / 2 ∨ 2 < ‖x‖ → G x = 0 := by
    intro x hx
    have hnhds : {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ < 1 / 2 ∨ 2 < ‖y‖} ∈ 𝓝 x :=
      ((isOpen_lt continuous_norm continuous_const).union
        (isOpen_lt continuous_const continuous_norm)).mem_nhds hx
    have hf0 : fderiv ℝ Ψ x = 0 :=
      ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun y hy ↦
          trigPolyHarmonicLift_eq_zero_of_outside_annulus c S
            (hy.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)))).fderiv
    simp [G, hf0]
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦
    Complex.orthonormalBasisOneI.repr (p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I))
  have hΦ_cont : Continuous Φ := by
    change Continuous fun p : ℝ × ℝ ↦
      Complex.orthonormalBasisOneI.repr (p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I))
    fun_prop
  have hΦ_norm {r θ : ℝ} (hr : 0 < r) : ‖Φ (r, θ)‖ = r := by
    dsimp only [Φ]
    rw [Complex.orthonormalBasisOneI.repr.norm_map, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    have hu : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hu, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hG_int_ann : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * G (Φ p))
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    ((continuous_fst.mul (hG_cont.comp hΦ_cont)).continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hpol : ∫ x : EuclideanSpace ℝ (Fin 2), G x =
      ∫ r in Set.Ioo (1 / 2 : ℝ) 2, ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * G (Φ (r, θ)) := by
    have hpol0 : ∫ x : EuclideanSpace ℝ (Fin 2), G x =
        ∫ p in polarCoord.target, p.1 * G (Φ p) := by
      rw [← Complex.orthonormalBasisOneI.repr.measurePreserving.integral_comp
          Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding G,
        ← Complex.integral_comp_polarCoord_symm (fun z ↦ G (Complex.orthonormalBasisOneI.repr z))]
      refine setIntegral_congr_fun
        (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo)
        fun p _ ↦ ?_
      simp [Φ, smul_eq_mul, Complex.polarCoord_symm_apply]
    have hpol_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * G (Φ p)) polarCoord.target := by
      have hT_meas : MeasurableSet polarCoord.target := by
        rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
      have hsub_meas :
          MeasurableSet (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
        measurableSet_Icc.prod measurableSet_Ioo
      have hK_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * G (Φ p))
          (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
        hG_int_ann.mono_set (Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self)
      have heq_ind : polarCoord.target.indicator (fun p : ℝ × ℝ ↦ p.1 * G (Φ p)) =
          (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
            (fun p : ℝ × ℝ ↦ p.1 * G (Φ p)) := by
        ext p
        rw [polarCoord_target]
        by_cases hp1 : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
        · by_cases hp2 : p ∈ Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi
          · rw [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2]
          · have hr_out : p.1 < 1 / 2 ∨ 2 < p.1 := by
              have h12 : ¬ (1 / 2 ≤ p.1 ∧ p.1 ≤ 2) := fun h ↦ hp2 ⟨h, hp1.2⟩
              exact (not_and_or.mp h12).imp not_le.mp not_le.mp
            have h0 : p.1 * G (Φ p) = 0 := by
              rw [hG_zero_out _ (by rwa [hΦ_norm hp1.1]), mul_zero]
            rw [Set.indicator_of_mem hp1, Set.indicator_of_notMem hp2, h0]
        · have hp2 : p ∉ Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi :=
            fun h ↦ hp1 ⟨lt_of_lt_of_le (by norm_num) h.1.1, h.2⟩
          rw [Set.indicator_of_notMem hp1, Set.indicator_of_notMem hp2]
      rw [← integrable_indicator_iff hT_meas, heq_ind, integrable_indicator_iff hsub_meas]
      exact hK_int
    rw [hpol0, polarCoord_target, Measure.volume_eq_prod, setIntegral_prod _ hpol_int]
    have hr_zero : ∀ r ∈ Set.Ioi (0 : ℝ), r ∉ Set.Icc (1 / 2 : ℝ) 2 →
        (∫ θ in Set.Ioo (-Real.pi) Real.pi, r * G (Φ (r, θ))) = 0 := by
      intro r hr_pos hr_nmem
      have hzero : ∀ θ : ℝ, r * G (Φ (r, θ)) = 0 := fun θ ↦ by
        have hgt : r < 1 / 2 ∨ 2 < r :=
          (not_and_or.mp hr_nmem).imp not_le.mp not_le.mp
        rw [hG_zero_out _ (by rwa [hΦ_norm hr_pos]), mul_zero]
      simp [hzero]
    dsimp only
    rw [MeasureTheory.setIntegral_congr_set (E := ℝ) (MeasureTheory.Ioo_ae_eq_Icc (α := ℝ)),
      ← integral_indicator (E := ℝ) (f := fun r : ℝ ↦
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * G (Φ (r, θ))) measurableSet_Ioi,
      ← integral_indicator (E := ℝ) (f := fun r : ℝ ↦
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * G (Φ (r, θ))) measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hr1 : r ∈ Set.Ioi (0 : ℝ)
    · by_cases hr2 : r ∈ Set.Icc (1 / 2 : ℝ) 2
      · rw [Set.indicator_of_mem hr1, Set.indicator_of_mem hr2]
      · rw [Set.indicator_of_mem hr1, Set.indicator_of_notMem hr2, hr_zero r hr1 hr2]
    · have hr2 : r ∉ Set.Icc (1 / 2 : ℝ) 2 := fun h ↦ hr1 (lt_of_lt_of_le (by norm_num) h.1)
      rw [Set.indicator_of_notMem hr1, Set.indicator_of_notMem hr2]
  rw [hpol]
  have hθ_bound : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 2,
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * G (Φ (r, θ)) ≤
        2 * Real.pi * ∑ k ∈ S, ‖c k‖ ^ 2 *
          (r * (deriv (fun s ↦
            radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2)) r) ^ 2 +
            ((k.natAbs : ℝ) ^ 2 / r) *
              (radialQuarticBump ((k.natAbs : ℝ) * Real.log r / Real.log 2)) ^ 2) := by
    intro r hr_mem
    have hr_pos : 0 < r := by linarith [hr_mem.1]
    have hpt (θ : ℝ) : r * G (Φ (r, θ)) =
        r * (deriv (fun s ↦ Ψ (Φ (s, θ))) r) ^ 2 +
          r⁻¹ * (deriv (fun t ↦ Ψ (Φ (r, t))) θ) ^ 2 := by
      dsimp only [G]
      rw [← polar_gradient_sq_eq hr_pos (hΨ_diff (Φ (r, θ))), mul_add, ← mul_assoc,
        show r * r⁻¹ ^ 2 = r⁻¹ by field_simp [hr_pos.ne']]
    have hmk (k : ℤ) (hk : k ∈ S) : max (k.natAbs : ℝ) 1 = (k.natAbs : ℝ) := by
      have hk0 : k ≠ 0 := fun h ↦ hS (h ▸ hk)
      have h1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
      exact max_eq_left (by exact_mod_cast h1)
    have hr_deriv (θ : ℝ) : deriv (fun s ↦ Ψ (Φ (s, θ))) r =
        ∑ k ∈ S, (((deriv (fun s : ℝ ↦
          radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2)) r : ℝ) : ℂ) * c k *
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re := by
      have hfn : Set.EqOn (fun s ↦ Ψ (Φ (s, θ)))
          (fun s ↦ ∑ k ∈ S,
            radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2) *
              (c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) (Set.Ioi 0) := by
        intro s hs
        change trigPolyHarmonicLift c S (Φ (s, θ)) = _
        rw [trigPolyHarmonicLift_eq_sum_polar c S hs]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hmk k hk]
      have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 r := isOpen_Ioi.mem_nhds hr_pos
      have hd_eq : deriv (fun s ↦ Ψ (Φ (s, θ))) r =
          deriv (fun s ↦ ∑ k ∈ S,
            radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2) *
              (c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) r :=
        Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hnhds hfn)
      rw [hd_eq]
      have hdiff_k (k : ℤ) (_ : k ∈ S) :
          DifferentiableAt ℝ (fun s ↦
            radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2) *
              (c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) r := by
        have hlog_d : DifferentiableAt ℝ (fun s ↦ (k.natAbs : ℝ) * Real.log s / Real.log 2) r :=
          ((Real.differentiableAt_log hr_pos.ne').const_mul _).div_const _
        exact ((contDiff_radialQuarticBump.differentiable (by decide) _).comp r hlog_d).mul_const _
      have hdiff_bump (k : ℤ) :
          DifferentiableAt ℝ
            (fun s ↦ radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2)) r := by
        have hlog_d : DifferentiableAt ℝ (fun s ↦ (k.natAbs : ℝ) * Real.log s / Real.log 2) r :=
          ((Real.differentiableAt_log hr_pos.ne').const_mul _).div_const _
        exact (contDiff_radialQuarticBump.differentiable (by decide) _).comp r hlog_d
      have hd_sum : HasDerivAt (fun s ↦ ∑ k ∈ S,
          radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2) *
            (c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re)
          (∑ k ∈ S, deriv (fun s ↦
            radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2)) r *
              (c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) r := by
        have hs := HasDerivAt.fun_sum (u := S) fun k hk ↦ (hdiff_k k hk).hasDerivAt
        convert hs using 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (((hdiff_bump k).hasDerivAt.mul_const _).deriv).symm
      rw [hd_sum.deriv]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_rhs => rw [mul_assoc, Complex.re_ofReal_mul]
    have hθ_deriv (θ : ℝ) : deriv (fun t ↦ Ψ (Φ (r, t))) θ =
        ∑ k ∈ S, ((radialQuarticBump ((k.natAbs : ℝ) * Real.log r / Real.log 2) : ℂ) *
          ((k : ℂ) * Complex.I * c k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re := by
      have hfn : (fun t : ℝ ↦ Ψ (Φ (r, t))) = fun t : ℝ ↦ ∑ k ∈ S,
          radialQuarticBump ((k.natAbs : ℝ) * Real.log r / Real.log 2) *
            (c k * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)).re := by
        ext t
        change trigPolyHarmonicLift c S (Φ (r, t)) = _
        rw [trigPolyHarmonicLift_eq_sum_polar c S hr_pos]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hmk k hk]
      rw [hfn]
      have hd_k (k : ℤ) : HasDerivAt (fun t : ℝ ↦
          radialQuarticBump ((k.natAbs : ℝ) * Real.log r / Real.log 2) *
            (c k * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)).re)
          (((radialQuarticBump ((k.natAbs : ℝ) * Real.log r / Real.log 2) : ℂ) *
            ((k : ℂ) * Complex.I * c k) *
              Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) θ := by
        have hp : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * (t : ℂ) * Complex.I)
            ((k : ℂ) * Complex.I) θ := by
          have := (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((k : ℂ) * Complex.I)
          convert this using 1
          · ext t; simp only [Complex.ofRealCLM_apply]; ring
          · norm_num
        have hce : HasDerivAt (fun t : ℝ ↦ c k * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I))
            (c k * (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * ((k : ℂ) * Complex.I))) θ :=
          (hp.cexp).const_mul (c k)
        have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hce).const_mul
          (radialQuarticBump ((k.natAbs : ℝ) * Real.log r / Real.log 2))
        convert hre using 1
        · rfl
        · rw [Complex.reCLM_apply, ← Complex.re_ofReal_mul]
          congr 1; ring
      have hd_sum := HasDerivAt.fun_sum (u := S) fun k _ ↦ hd_k k
      exact hd_sum.deriv
    have hint_r : IntegrableOn (fun θ ↦ r * (deriv (fun s ↦ Ψ (Φ (s, θ))) r) ^ 2)
        (Set.Ioo (-Real.pi) Real.pi) := by
      simp_rw [hr_deriv]
      exact (((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self)
    have hint_θ : IntegrableOn (fun θ ↦ r⁻¹ * (deriv (fun t ↦ Ψ (Φ (r, t))) θ) ^ 2)
        (Set.Ioo (-Real.pi) Real.pi) := by
      simp_rw [hθ_deriv]
      exact (((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self)
    have heq_sum : ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * G (Φ (r, θ)) =
        r * (∫ θ in Set.Ioo (-Real.pi) Real.pi, (deriv (fun s ↦ Ψ (Φ (s, θ))) r) ^ 2) +
          r⁻¹ * (∫ θ in Set.Ioo (-Real.pi) Real.pi, (deriv (fun t ↦ Ψ (Φ (r, t))) θ) ^ 2) := by
      simp_rw [hpt]
      rw [integral_add hint_r hint_θ]
      simp only [integral_const_mul]
    rw [heq_sum]
    have hparse_r : ∫ θ in Set.Ioo (-Real.pi) Real.pi, (deriv (fun s ↦ Ψ (Φ (s, θ))) r) ^ 2 ≤
        2 * Real.pi * ∑ k ∈ S,
          ‖((deriv (fun s : ℝ ↦
              radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2)) r : ℝ) : ℂ) *
            c k‖ ^ 2 := by
      simp_rw [hr_deriv]
      exact integral_Ioo_neg_pi_pi_re_sum_sq_le S _
    have hparse_θ : ∫ θ in Set.Ioo (-Real.pi) Real.pi, (deriv (fun t ↦ Ψ (Φ (r, t))) θ) ^ 2 ≤
        2 * Real.pi * ∑ k ∈ S,
          ‖(radialQuarticBump ((k.natAbs : ℝ) * Real.log r / Real.log 2) : ℂ) *
            ((k : ℂ) * Complex.I * c k)‖ ^ 2 := by
      simp_rw [hθ_deriv]
      exact integral_Ioo_neg_pi_pi_re_sum_sq_le S _
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hparse_r hr_pos.le)
      (mul_le_mul_of_nonneg_left hparse_θ (inv_nonneg.mpr hr_pos.le))
    refine hcomb.trans_eq ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      Complex.norm_intCast, mul_pow, sq_abs]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkn : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
      rw [← Int.cast_pow, ← Int.natAbs_sq k]; norm_cast
    rw [hkn, div_eq_mul_inv]
    ring
  have houter_int_l : IntegrableOn
      (fun r : ℝ ↦ ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * G (Φ (r, θ)))
      (Set.Ioo (1 / 2 : ℝ) 2) := by
    have hprod :=
      hG_int_ann.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
    exact hprod.integral_prod_left
  have houter_int_r_term (k : ℤ) (_ : k ∈ S) : IntegrableOn (fun r : ℝ ↦
      ‖c k‖ ^ 2 *
        (r * (deriv (fun s ↦
            radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2)) r) ^ 2 +
          ((k.natAbs : ℝ) ^ 2 / r) *
            (radialQuarticBump ((k.natAbs : ℝ) * Real.log r / Real.log 2)) ^ 2))
      (Set.Ioo (1 / 2 : ℝ) 2) := by
    let m := k.natAbs
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_on : ContinuousOn Real.log (Set.Icc (1 / 2 : ℝ) 2) :=
      Real.continuousOn_log.mono fun r hr ↦ ne_of_gt (by linarith [hr.1])
    have hd_eq : Set.EqOn (deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)))
        (fun r ↦ deriv radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2) *
          ((m : ℝ) / (r * Real.log 2))) (Set.Icc (1 / 2 : ℝ) 2) := by
      intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hlog_d : HasDerivAt (fun s ↦ (m : ℝ) * Real.log s / Real.log 2)
          ((m : ℝ) / (r * Real.log 2)) r := by
        have hd := ((Real.hasDerivAt_log hr_pos.ne').const_mul (m : ℝ)).div_const (Real.log 2)
        convert hd using 1; ring
      have hb_d : HasDerivAt radialQuarticBump
          (deriv radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2))
          ((m : ℝ) * Real.log r / Real.log 2) :=
        (contDiff_radialQuarticBump.differentiable (by decide) _).hasDerivAt
      exact (hb_d.comp r hlog_d).deriv
    have hderiv_cont : ContinuousOn
        (deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)))
        (Set.Icc (1 / 2 : ℝ) 2) := by
      refine ContinuousOn.congr ?_ hd_eq
      have hcd : Continuous (deriv radialQuarticBump) :=
        contDiff_radialQuarticBump.continuous_deriv (by decide)
      exact (hcd.comp_continuousOn ((continuousOn_const.mul hlog_on).div_const _)).mul
        (continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun r hr ↦
          mul_ne_zero (ne_of_gt (by linarith [hr.1])) hlog2_pos.ne')
    have hcont : ContinuousOn (fun r : ℝ ↦
        ‖c k‖ ^ 2 *
          (r * (deriv (fun s ↦ radialQuarticBump ((m : ℝ) * Real.log s / Real.log 2)) r) ^ 2 +
            ((m : ℝ) ^ 2 / r) *
              (radialQuarticBump ((m : ℝ) * Real.log r / Real.log 2)) ^ 2))
        (Set.Icc (1 / 2 : ℝ) 2) := by
      refine continuousOn_const.mul ((continuousOn_id.mul (hderiv_cont.pow 2)).add ?_)
      refine (continuousOn_const.div (continuousOn_id (s := Set.Icc (1 / 2 : ℝ) 2))
        fun r hr ↦ ne_of_gt (lt_of_lt_of_le (by norm_num) hr.1)).mul ?_
      exact (contDiff_radialQuarticBump.continuous.comp_continuousOn
        ((continuousOn_const.mul hlog_on).div_const _)).pow 2
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have houter_int_r : IntegrableOn (fun r : ℝ ↦ 2 * Real.pi * ∑ k ∈ S, ‖c k‖ ^ 2 *
      (r * (deriv (fun s ↦
          radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2)) r) ^ 2 +
        ((k.natAbs : ℝ) ^ 2 / r) *
          (radialQuarticBump ((k.natAbs : ℝ) * Real.log r / Real.log 2)) ^ 2))
      (Set.Ioo (1 / 2 : ℝ) 2) :=
    (integrableOn_finset_sum' S houter_int_r_term).const_mul (2 * Real.pi)
  calc ∫ r in Set.Ioo (1 / 2 : ℝ) 2, ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * G (Φ (r, θ))
      ≤ ∫ r in Set.Ioo (1 / 2 : ℝ) 2, 2 * Real.pi * ∑ k ∈ S, ‖c k‖ ^ 2 *
          (r * (deriv (fun s ↦
              radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2)) r) ^ 2 +
            ((k.natAbs : ℝ) ^ 2 / r) *
              (radialQuarticBump ((k.natAbs : ℝ) * Real.log r / Real.log 2)) ^ 2) :=
        setIntegral_mono_on houter_int_l houter_int_r measurableSet_Ioo hθ_bound
    _ = 2 * Real.pi * ∑ k ∈ S, ‖c k‖ ^ 2 * ∫ r in Set.Ioo (1 / 2 : ℝ) 2,
          (r * (deriv (fun s ↦
              radialQuarticBump ((k.natAbs : ℝ) * Real.log s / Real.log 2)) r) ^ 2 +
            ((k.natAbs : ℝ) ^ 2 / r) *
              (radialQuarticBump ((k.natAbs : ℝ) * Real.log r / Real.log 2)) ^ 2) := by
        rw [integral_const_mul, setIntegral_finset_sum' S houter_int_r_term]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    _ ≤ 2 * Real.pi * ∑ k ∈ S, ‖c k‖ ^ 2 * (66 * (k.natAbs : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
        have hk0 : k ≠ 0 := fun h ↦ hS (h ▸ hk)
        exact mul_le_mul_of_nonneg_left (radial_mode_energy_le (Int.natAbs_pos.mpr hk0))
          (sq_nonneg _)
    _ = 2 * Real.pi * 66 * ∑ k ∈ S, (k.natAbs : ℝ) * ‖c k‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- **Radial Approximation Bound for `trigPolyHarmonicLift`**: for any nonzero `z : ℂ`,
`trigPolyHarmonicLift c S` approximates `trigPolyEval c S` within
`(2 * |Real.log ‖z‖| / Real.log 2) * ∑ k ∈ S, max (k.natAbs : ℝ) 1 * ‖c k‖`. -/
theorem abs_trigPolyHarmonicLift_sub_trigPolyEval_le (c : ℤ → ℂ) (S : Finset ℤ)
    {z : ℂ} (hz : z ≠ 0) :
    |trigPolyHarmonicLift c S (Complex.orthonormalBasisOneI.repr z) - trigPolyEval c S z| ≤
      (2 * |Real.log ‖z‖| / Real.log 2) * ∑ k ∈ S, max (k.natAbs : ℝ) 1 * ‖c k‖ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]
  have h2 : ‖star z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]
  rw [trigPolyHarmonicLift_def, LinearIsometryEquiv.symm_apply_apply, trigPolyEval_def,
    Complex.re_sum]
  change |((if z = 0 then (0 : ℝ) else _) - _)| ≤ _
  rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
  simp_rw [← Complex.star_def]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ S,
        |radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log ‖z‖ / Real.log 2) *
            (if 0 ≤ k then (c k * (z / (‖z‖ : ℂ)) ^ k.toNat).re
            else (c k * (star z / (‖z‖ : ℂ)) ^ (-k).toNat).re) -
          (c k * if 0 ≤ k then (z / (‖z‖ : ℂ)) ^ k.toNat
            else (star z / (‖z‖ : ℂ)) ^ (-k).toNat).re|
      ≤ ∑ k ∈ S,
          (2 * |Real.log ‖z‖| / Real.log 2) * (max (k.natAbs : ℝ) 1 * ‖c k‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        let u : ℝ := max (k.natAbs : ℝ) 1 * Real.log ‖z‖ / Real.log 2
        let w : ℂ := c k * if 0 ≤ k then (z / (‖z‖ : ℂ)) ^ k.toNat
          else (star z / (‖z‖ : ℂ)) ^ (-k).toNat
        have hw_re :
            (if 0 ≤ k then (c k * (z / (‖z‖ : ℂ)) ^ k.toNat).re
            else (c k * (star z / (‖z‖ : ℂ)) ^ (-k).toNat).re) = w.re := by
          dsimp only [w]
          split_ifs <;> rfl
        have hsub : |radialQuarticBump u * w.re - w.re| = |1 - radialQuarticBump u| * |w.re| := by
          rw [← abs_neg (radialQuarticBump u * w.re - w.re),
            show -(radialQuarticBump u * w.re - w.re) = (1 - radialQuarticBump u) * w.re by ring,
            abs_mul]
        have hbump_abs : |1 - radialQuarticBump u| ≤ 2 * |u| := by
          rw [abs_of_nonneg (sub_nonneg.mpr (radialQuarticBump_le_one u))]
          exact one_sub_radialQuarticBump_le u
        have hu_abs : |u| = max (k.natAbs : ℝ) 1 * |Real.log ‖z‖| / Real.log 2 := by
          dsimp only [u]
          rw [abs_div, abs_mul, abs_of_pos hlog2_pos,
            abs_of_nonneg (le_trans zero_le_one (le_max_right _ _))]
        have hw_norm : |w.re| ≤ ‖c k‖ := by
          refine (Complex.abs_re_le_norm w).trans ?_
          dsimp only [w]
          rw [norm_mul]
          refine mul_le_of_le_one_right (norm_nonneg _) ?_
          split_ifs
          · rw [norm_pow, h1, one_pow]
          · rw [norm_pow, h2, one_pow]
        rw [hw_re, hsub]
        calc |1 - radialQuarticBump u| * |w.re|
            ≤ (2 * |u|) * ‖c k‖ :=
              mul_le_mul hbump_abs hw_norm (abs_nonneg _) (by positivity)
          _ = (2 * |Real.log ‖z‖| / Real.log 2) * (max (k.natAbs : ℝ) 1 * ‖c k‖) := by
              rw [hu_abs]; ring
    _ = (2 * |Real.log ‖z‖| / Real.log 2) * ∑ k ∈ S, max (k.natAbs : ℝ) 1 * ‖c k‖ := by
        rw [Finset.mul_sum]

private lemma abs_deriv_radialQuarticBump_le (u : ℝ) : |deriv radialQuarticBump u| ≤ 4 := by
  rw [deriv_radialQuarticBump]
  split_ifs with hu
  · have h1 : |1 - u ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, abs_le.mp hu]
    calc |-4 * u * (1 - u ^ 2)| = 4 * |u| * |1 - u ^ 2| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ 4 * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) h1
            (abs_nonneg _) (by positivity)
      _ = 4 := by norm_num
  · simp

private lemma norm_clm_euclideanTwo_le (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ‖L‖ ≤ √(∑ j : Fin 2, (L (EuclideanSpace.single j 1)) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  have hLv : L v = v 0 * L (EuclideanSpace.single 0 1) + v 1 * L (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hcs : (L v) ^ 2 ≤ (∑ j : Fin 2, (L (EuclideanSpace.single j 1)) ^ 2) * ‖v‖ ^ 2 := by
    rw [hLv, Fin.sum_univ_two, hv_sq]
    nlinarith [sq_nonneg (v 0 * L (EuclideanSpace.single 1 1) -
      v 1 * L (EuclideanSpace.single 0 1))]
  calc ‖L v‖ = √((L v) ^ 2) := by rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    _ ≤ √((∑ j : Fin 2, (L (EuclideanSpace.single j 1)) ^ 2) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hcs
    _ = √(∑ j : Fin 2, (L (EuclideanSpace.single j 1)) ^ 2) * ‖v‖ := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun j _ ↦ sq_nonneg _), Real.sqrt_sq (norm_nonneg v)]

/-- **Global Lipschitz Bound for `trigPolyHarmonicLift`**: `trigPolyHarmonicLift c S` is
globally Lipschitz on `EuclideanSpace ℝ (Fin 2)` with constant
`20 * ∑ k ∈ S, max (k.natAbs : ℝ) 1 * ‖c k‖`. -/
theorem abs_trigPolyHarmonicLift_sub_le (c : ℤ → ℂ) (S : Finset ℤ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    |trigPolyHarmonicLift c S x - trigPolyHarmonicLift c S y| ≤
      (20 * ∑ k ∈ S, max (k.natAbs : ℝ) 1 * ‖c k‖) * dist x y := by
  let Ψ := trigPolyHarmonicLift c S
  let M : ℝ := ∑ k ∈ S, max (k.natAbs : ℝ) 1 * ‖c k‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (norm_nonneg _)
  have hΨ_diff : Differentiable ℝ Ψ :=
    (trigPolyHarmonicLift_contDiff c S).differentiable (by decide)
  obtain ⟨hlog2_gt, _⟩ := one_half_lt_log_two_lt_one
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hbound : ∀ p : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ Ψ p‖ ≤ 20 * M := by
    intro p
    by_cases hp : ‖p‖ < 1 / 2 ∨ 2 < ‖p‖
    · have hnhds : {q : EuclideanSpace ℝ (Fin 2) | ‖q‖ < 1 / 2 ∨ 2 < ‖q‖} ∈ 𝓝 p :=
        ((isOpen_lt continuous_norm continuous_const).union
          (isOpen_lt continuous_const continuous_norm)).mem_nhds hp
      have hf0 : fderiv ℝ Ψ p = 0 :=
        ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun q hq ↦
            trigPolyHarmonicLift_eq_zero_of_outside_annulus c S
              (hq.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)))).fderiv
      rw [hf0, norm_zero]
      exact mul_nonneg (by norm_num) hM_nonneg
    · have hp_ge : 1 / 2 ≤ ‖p‖ := not_lt.mp (fun h ↦ hp (Or.inl h))
      have hr : 0 < ‖p‖ := by linarith
      let z := Complex.orthonormalBasisOneI.repr.symm p
      let r : ℝ := ‖p‖
      let θ : ℝ := z.arg
      let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦
        Complex.orthonormalBasisOneI.repr (q.1 * (Real.cos q.2 + Real.sin q.2 * Complex.I))
      have hz_norm : ‖z‖ = r := Complex.orthonormalBasisOneI.repr.symm.norm_map p
      have hp_eq : Φ (r, θ) = p := by
        dsimp only [Φ]
        have hu : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I =
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [hu, ← hz_norm, Complex.norm_mul_exp_arg_mul_I z]
        exact Complex.orthonormalBasisOneI.repr.apply_symm_apply p
      have hpol : ∑ j : Fin 2, (fderiv ℝ Ψ p (EuclideanSpace.single j 1)) ^ 2 =
          (deriv (fun s ↦ Ψ (Φ (s, θ))) r) ^ 2 +
            r⁻¹ ^ 2 * (deriv (fun t ↦ Ψ (Φ (r, t))) θ) ^ 2 := by
        rw [← hp_eq]
        exact (polar_gradient_sq_eq hr (hΨ_diff _)).symm
      have hr_deriv : deriv (fun s ↦ Ψ (Φ (s, θ))) r =
          ∑ k ∈ S, deriv (fun s ↦
            radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log s / Real.log 2)) r *
              (c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re := by
        have hfn : Set.EqOn (fun s ↦ Ψ (Φ (s, θ)))
            (fun s ↦ ∑ k ∈ S,
              radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log s / Real.log 2) *
                (c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) (Set.Ioi 0) :=
          fun s hs ↦ trigPolyHarmonicLift_eq_sum_polar c S hs
        rw [Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) hfn)]
        have hdiff_b (k : ℤ) :
            DifferentiableAt ℝ
              (fun s ↦ radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log s / Real.log 2)) r :=
          (contDiff_radialQuarticBump.differentiable (by decide) _).comp r
            (((Real.differentiableAt_log hr.ne').const_mul _).div_const _)
        have hs := HasDerivAt.fun_sum (u := S) fun k _ ↦
          ((hdiff_b k).hasDerivAt).mul_const (c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re
        rw [hs.deriv]
      have hθ_deriv : deriv (fun t ↦ Ψ (Φ (r, t))) θ =
          ∑ k ∈ S, radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log r / Real.log 2) *
            (((k : ℂ) * Complex.I * c k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re := by
        have hfn : (fun t : ℝ ↦ Ψ (Φ (r, t))) = fun t : ℝ ↦ ∑ k ∈ S,
            radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log r / Real.log 2) *
              (c k * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)).re :=
          funext fun t ↦ trigPolyHarmonicLift_eq_sum_polar c S hr
        rw [hfn]
        have hd_k (k : ℤ) : HasDerivAt (fun t : ℝ ↦
            radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log r / Real.log 2) *
              (c k * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)).re)
            (radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log r / Real.log 2) *
              (((k : ℂ) * Complex.I * c k) *
                Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) θ := by
          have hp' : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * (t : ℂ) * Complex.I)
              ((k : ℂ) * Complex.I) θ := by
            have := (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((k : ℂ) * Complex.I)
            convert this using 1
            · ext t; simp only [Complex.ofRealCLM_apply]; ring
            · norm_num
          have hce : HasDerivAt (fun t : ℝ ↦ c k * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I))
              (c k * (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * ((k : ℂ) * Complex.I))) θ :=
            (hp'.cexp).const_mul (c k)
          have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hce).const_mul
            (radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log r / Real.log 2))
          convert hre using 1
          · rfl
          · rw [Complex.reCLM_apply]; congr 1; ring
        exact (HasDerivAt.fun_sum (u := S) fun k _ ↦ hd_k k).deriv
      have hr_bound : |deriv (fun s ↦ Ψ (Φ (s, θ))) r| ≤ 16 * M := by
        rw [hr_deriv]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k ∈ S, |deriv (fun s ↦
                radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log s / Real.log 2)) r *
                  (c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re|
            ≤ ∑ k ∈ S, 16 * (max (k.natAbs : ℝ) 1 * ‖c k‖) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              let m : ℝ := max (k.natAbs : ℝ) 1
              have hm_nonneg : 0 ≤ m := le_trans zero_le_one (le_max_right _ _)
              have hlog_d : HasDerivAt (fun s ↦ m * Real.log s / Real.log 2)
                  (m / (r * Real.log 2)) r := by
                have hd := ((Real.hasDerivAt_log hr.ne').const_mul m).div_const (Real.log 2)
                convert hd using 1; ring
              have hb_d : HasDerivAt radialQuarticBump
                  (deriv radialQuarticBump (m * Real.log r / Real.log 2))
                  (m * Real.log r / Real.log 2) :=
                (contDiff_radialQuarticBump.differentiable (by decide) _).hasDerivAt
              have hd_val : deriv (fun s ↦ radialQuarticBump (m * Real.log s / Real.log 2)) r =
                  deriv radialQuarticBump (m * Real.log r / Real.log 2) *
                    (m / (r * Real.log 2)) :=
                (hb_d.comp r hlog_d).deriv
              have hrlog_ge : 1 / 4 ≤ r * Real.log 2 := by nlinarith
              have hden_pos : 0 < r * Real.log 2 := mul_pos hr hlog2_pos
              have hm_div : m / (r * Real.log 2) ≤ 4 * m := by
                rw [div_le_iff₀ hden_pos]; nlinarith
              have hd_abs : |deriv (fun s ↦ radialQuarticBump (m * Real.log s / Real.log 2)) r| ≤
                  16 * m := by
                rw [hd_val, abs_mul, abs_of_nonneg (div_nonneg hm_nonneg hden_pos.le)]
                calc |deriv radialQuarticBump (m * Real.log r / Real.log 2)| *
                        (m / (r * Real.log 2))
                    ≤ 4 * (4 * m) :=
                      mul_le_mul (abs_deriv_radialQuarticBump_le _) hm_div
                        (div_nonneg hm_nonneg hden_pos.le) (by positivity)
                  _ = 16 * m := by ring
              have hre_abs : |(c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re| ≤ ‖c k‖ := by
                refine (Complex.abs_re_le_norm _).trans_eq ?_
                rw [norm_mul, show ((k : ℂ) * (θ : ℂ) * Complex.I) =
                  (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
              calc |deriv (fun s ↦ radialQuarticBump (m * Real.log s / Real.log 2)) r| *
                      |(c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re|
                  ≤ (16 * m) * ‖c k‖ :=
                    mul_le_mul hd_abs hre_abs (abs_nonneg _) (by positivity)
                _ = 16 * (m * ‖c k‖) := by ring
          _ = 16 * M := by rw [← Finset.mul_sum]
      have hθ_bound : r⁻¹ * |deriv (fun t ↦ Ψ (Φ (r, t))) θ| ≤ 2 * M := by
        have hrinv_le : r⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by positivity) (by linarith)
        have hsum_le : |deriv (fun t ↦ Ψ (Φ (r, t))) θ| ≤ M := by
          rw [hθ_deriv]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul]
          have hbump_abs : |radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log r / Real.log 2)| ≤
            1 := by
            rw [abs_of_nonneg (radialQuarticBump_nonneg _)]
            exact radialQuarticBump_le_one _
          have hre_abs :
              |(((k : ℂ) * Complex.I * c k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re| ≤
                max (k.natAbs : ℝ) 1 * ‖c k‖ := by
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
              show ((k : ℂ) * (θ : ℂ) * Complex.I) =
                (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            rw [hk_abs]
            exact le_max_left _ _
          calc |radialQuarticBump (max (k.natAbs : ℝ) 1 * Real.log r / Real.log 2)| *
                  |(((k : ℂ) * Complex.I * c k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re|
              ≤ 1 * (max (k.natAbs : ℝ) 1 * ‖c k‖) :=
                mul_le_mul hbump_abs hre_abs (abs_nonneg _) zero_le_one
            _ = max (k.natAbs : ℝ) 1 * ‖c k‖ := one_mul _
        exact mul_le_mul hrinv_le hsum_le (abs_nonneg _) (by positivity)
      have hsq_le : ∑ j : Fin 2, (fderiv ℝ Ψ p (EuclideanSpace.single j 1)) ^ 2 ≤ (20 * M) ^ 2 := by
        rw [hpol]
        have hr_sq : (deriv (fun s ↦ Ψ (Φ (s, θ))) r) ^ 2 ≤ (16 * M) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hr_bound 2
        have hθ_sq : r⁻¹ ^ 2 * (deriv (fun t ↦ Ψ (Φ (r, t))) θ) ^ 2 ≤ (2 * M) ^ 2 := by
          rw [← sq_abs (deriv (fun t ↦ Ψ (Φ (r, t))) θ), ← sq_abs r⁻¹, ← mul_pow]
          have hrinv_abs : |r⁻¹| * |deriv (fun t ↦ Ψ (Φ (r, t))) θ| ≤ 2 * M := by
            rw [abs_of_nonneg (inv_nonneg.mpr hr.le)]
            exact hθ_bound
          exact pow_le_pow_left₀ (by positivity) hrinv_abs 2
        nlinarith [sq_nonneg M]
      exact (norm_clm_euclideanTwo_le _).trans
        ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity)))
  have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ ↦ hΨ_diff p) (fun p _ ↦ hbound p) (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs, abs_sub_comm, ← dist_eq_norm y x, dist_comm] using hlip

end TrigPolyLift

end PaperLib.Fourier
