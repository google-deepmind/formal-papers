/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.SelbergZeta.Defs
public import PaperLib.NumberTheory.LSeries.SelbergZeta.ResolventTrace
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.MeasureTheory.Group.FundamentalDomain

/-!
# Selberg Resolvent Trace Formula and Euler Product Logarithmic Derivative

For a cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`, this module proves:
1. Holomorphy of `selbergEulerProduct Γ` on `{s : ℂ | 1 < s.re}` together with its exact
   logarithmic derivative series over primitive closed geodesics `P` and winding numbers `k + 1`.
2. Geometric unfolding of the resolvent trace sum
   `∑' δ : Γ, ∫ z, greenDiff s a (dist z (δ • z)) ∂(dirichletMeasure Γ)` into the identity
   (digamma) contribution `(2g - 2)(ψ(a) - ψ(s))` plus the hyperbolic conjugacy class sum
   evaluated via `integral_greenDiff_hyperbolicOrbital`.
3. Combining with `AutomorphicSpectrum.tsum_resolvent_diff_eq` to obtain the real-axis Selberg
   resolvent trace formula for all real `s > 1`.

## Main results

- `differentiableOn_selbergEulerProduct`: `selbergEulerProduct Γ` is holomorphic on `{1 < s.re}`.
- `logDeriv_selbergEulerProduct`: exact geodesic-sum formula for `logDeriv (selbergEulerProduct Γ)`
  on `{1 < s.re}`.
- `selberg_resolvent_trace_formula`: for every `spec : AutomorphicSpectrum Γ` and every real
  `s > 1`,
  `(2 * s - 1)⁻¹ * (logDeriv (selbergEulerProduct Γ) (s : ℂ)).re`
  `- 3⁻¹ * (logDeriv (selbergEulerProduct Γ) (2 : ℂ)).re`
  `= (2 * (surfaceGenus Γ : ℝ) - 2) * (Real.digamma s - Real.digamma 2)`
  `+ ∑' i, ((spec.eigenvalue i + s * (s - 1))⁻¹ - (spec.eigenvalue i + 2)⁻¹)`.

## References

- A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. (N.S.) **20** (1956), 47–87.
- D. A. Hejhal, *The Selberg Trace Formula for $\mathrm{PSL}(2, \mathbb{R})$, Vol. 1*,
  Lecture Notes in Mathematics **548**, Springer (1976), Chapter 2.
- H. Iwaniec, *Spectral Methods of Automorphic Forms*, Graduate Studies in Mathematics **53**,
  AMS (2002), Chapter 10, DOI `10.1090/gsm/053`.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UpperHalfPlane TauCeti TauCeti.Fuchsian
open scoped ENNReal MatrixGroups NNReal Pointwise Real

namespace PaperLib.NumberTheory.SelbergZeta

/-! ### 1. Holomorphy and Logarithmic Derivative of `selbergEulerProduct` -/

private def selbergLogTerm {Γ : Subgroup PSL(2, ℝ)}
    (P : PrimitiveGeodesic Γ) (k : ℕ) (s : ℂ) : ℂ :=
  -(Complex.exp (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ) * s)) /
    (((k + 1 : ℕ) : ℂ) * (1 - Complex.exp (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ))))))

private def selbergLogDerivTerm {Γ : Subgroup PSL(2, ℝ)}
    (P : PrimitiveGeodesic Γ) (k : ℕ) (s : ℂ) : ℂ :=
  ((P.length / (2 * Real.sinh (((k + 1 : ℕ) : ℝ) * P.length / 2)) : ℝ) : ℂ) *
    Complex.exp (-(s - 1 / 2) * ((((k + 1 : ℕ) : ℝ) * P.length : ℝ) : ℂ))

private theorem cpow_norm_eq_exp {Γ : Subgroup PSL(2, ℝ)}
    (P : PrimitiveGeodesic Γ) (w : ℂ) :
    (P.norm : ℂ) ^ w = Complex.exp ((P.length : ℂ) * w) := by
  have hne : (P.norm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.norm_pos.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log P.norm_pos.le,
    PrimitiveGeodesic.norm_def, Real.log_exp]

private theorem one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) :
    0 < 1 - Real.exp (-x) :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))

private theorem two_mul_sinh_half_eq {x : ℝ} :
    2 * Real.sinh (x / 2) = Real.exp (x / 2) * (1 - Real.exp (-x)) := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination h1

private theorem exp_div_one_sub_exp_eq_sinh {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℂ) :
    Complex.exp (-((ℓ : ℂ) * s)) / (1 - Complex.exp (-(ℓ : ℂ))) =
      (((2 * Real.sinh (ℓ / 2))⁻¹ : ℝ) : ℂ) * Complex.exp (-(s - 1 / 2) * (ℓ : ℂ)) := by
  have hsinh_pos : 0 < 2 * Real.sinh (ℓ / 2) :=
    mul_pos two_pos (Real.sinh_pos_iff.2 (half_pos hℓ))
  have hden_pos : 0 < 1 - Real.exp (-ℓ) := one_sub_exp_neg_pos hℓ
  have hden_ne : (1 : ℂ) - Complex.exp (-(ℓ : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.2 hden_pos.ne'
  have hsinh_c : ((2 * Real.sinh (ℓ / 2) : ℝ) : ℂ) =
      Complex.exp ((ℓ / 2 : ℝ) : ℂ) * (1 - Complex.exp (-(ℓ : ℂ))) := by
    rw [two_mul_sinh_half_eq]
    push_cast
    rfl
  rw [div_eq_iff hden_ne, Complex.ofReal_inv]
  have hexp_mul : Complex.exp (-(s - 1 / 2) * (ℓ : ℂ)) =
      Complex.exp (-((ℓ : ℂ) * s)) * Complex.exp ((ℓ / 2 : ℝ) : ℂ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_mul, hsinh_c]
  have h1 : Complex.exp ((ℓ / 2 : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
  field_simp [h1, hden_ne]

private theorem hasDerivAt_selbergLogTerm {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] (P : PrimitiveGeodesic Γ) (k : ℕ) (s : ℂ) :
    HasDerivAt (selbergLogTerm P k) (selbergLogDerivTerm P k s) s := by
  set m : ℝ := ((k + 1 : ℕ) : ℝ)
  set ℓ : ℝ := m * P.length
  have hm_pos : 0 < m := by positivity
  have hℓ_pos : 0 < ℓ := mul_pos hm_pos P.length_pos
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm_pos.ne'
  have hden_pos : 0 < 1 - Real.exp (-ℓ) := one_sub_exp_neg_pos hℓ_pos
  have hden_ne : (1 : ℂ) - Complex.exp (-(ℓ : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.2 hden_pos.ne'
  have hlin : HasDerivAt (fun z : ℂ ↦ -((ℓ : ℂ) * z)) (-(ℓ : ℂ)) s := by
    have h1 := (hasDerivAt_id s).const_mul (-(ℓ : ℂ))
    simp only [mul_one, id_eq] at h1
    have hfun : (fun z : ℂ ↦ -(ℓ : ℂ) * z) = fun z : ℂ ↦ -((ℓ : ℂ) * z) :=
      funext fun z ↦ neg_mul _ _
    rwa [hfun] at h1
  have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-((ℓ : ℂ) * z)))
      (Complex.exp (-((ℓ : ℂ) * s)) * -(ℓ : ℂ)) s := hlin.cexp
  have hdiv : HasDerivAt (fun z : ℂ ↦ -(Complex.exp (-((ℓ : ℂ) * z)) /
      ((m : ℂ) * (1 - Complex.exp (-(ℓ : ℂ))))))
      (-(Complex.exp (-((ℓ : ℂ) * s)) * -(ℓ : ℂ) /
        ((m : ℂ) * (1 - Complex.exp (-(ℓ : ℂ)))))) s :=
    (hexp.div_const ((m : ℂ) * (1 - Complex.exp (-(ℓ : ℂ))))).neg
  have hfun_eq : (fun z : ℂ ↦ -(Complex.exp (-((ℓ : ℂ) * z)) /
      ((m : ℂ) * (1 - Complex.exp (-(ℓ : ℂ)))))) = selbergLogTerm P k := by
    funext z
    unfold selbergLogTerm
    have hℓc : (ℓ : ℂ) = ((k + 1 : ℕ) : ℂ) * (P.length : ℂ) := by
      dsimp only [ℓ, m]; push_cast; ring
    have hmc : (m : ℂ) = ((k + 1 : ℕ) : ℂ) := by dsimp only [m]; push_cast; rfl
    rw [hℓc, hmc]
  rw [hfun_eq] at hdiv
  convert hdiv using 1
  unfold selbergLogDerivTerm
  have hstep := exp_div_one_sub_exp_eq_sinh hℓ_pos s
  have hℓc : (ℓ : ℂ) = (m : ℂ) * (P.length : ℂ) := by dsimp only [ℓ]; push_cast; rfl
  have hmul : -((Complex.exp (-((ℓ : ℂ) * s)) * -(ℓ : ℂ)) /
      ((m : ℂ) * (1 - Complex.exp (-(ℓ : ℂ))))) =
      (P.length : ℂ) * (Complex.exp (-((ℓ : ℂ) * s)) / (1 - Complex.exp (-(ℓ : ℂ)))) := by
    rw [hℓc]
    field_simp [hm_ne, hden_ne]
  rw [hmul, hstep]
  dsimp only [ℓ, m]
  push_cast
  ring

private theorem summable_norm_selbergLogDerivTerm {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {σ₀ : ℝ} (hσ₀ : 1 < σ₀) :
    Summable fun pk : PrimitiveGeodesic Γ × ℕ ↦
      pk.1.length / (2 * Real.sinh (((pk.2 + 1 : ℕ) : ℝ) * pk.1.length / 2)) *
        Real.exp (-(σ₀ - 1 / 2) * (((pk.2 + 1 : ℕ) : ℝ) * pk.1.length)) := by
  obtain ⟨δ, hδ, hsyst⟩ := exists_pos_systole_primitiveGeodesic Γ
  let σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₁ : 1 < σ₁ := by dsimp only [σ₁]; linarith
  have hε_pos : 0 < (σ₀ - 1) / 2 := by linarith
  have h1sub_pos : 0 < 1 - Real.exp (-δ) := one_sub_exp_neg_pos hδ
  have h1sub_σ_pos : 0 < 1 - Real.exp (-σ₁ * δ) := by
    rw [neg_mul]
    exact one_sub_exp_neg_pos (mul_pos (by linarith) hδ)
  -- For any x > 0, x * exp (-ε * x) ≤ ε⁻¹.
  have hlin_exp : ∀ x : ℝ, 0 ≤ x → x * Real.exp (-((σ₀ - 1) / 2) * x) ≤ ((σ₀ - 1) / 2)⁻¹ := by
    intro x hx
    have h1 := Real.add_one_le_exp (((σ₀ - 1) / 2) * x)
    have h2 : ((σ₀ - 1) / 2) * x ≤ Real.exp (((σ₀ - 1) / 2) * x) := by linarith
    have h3 : x * Real.exp (-((σ₀ - 1) / 2) * x) ≤ ((σ₀ - 1) / 2)⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      have hpos := Real.exp_pos (((σ₀ - 1) / 2) * x)
      rw [mul_inv_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hε_pos]
      linarith
    exact h3
  set C : ℝ := ((σ₀ - 1) / 2)⁻¹ * (1 - Real.exp (-δ))⁻¹
  have hC_nn : 0 ≤ C := mul_nonneg (inv_nonneg.2 hε_pos.le) (inv_nonneg.2 h1sub_pos.le)
  -- Bound each term by `C * (P.norm ^ (-σ₁)) ^ (k + 1)`.
  have hdom : Summable fun pk : PrimitiveGeodesic Γ × ℕ ↦
      C * (pk.1.norm ^ (-σ₁)) ^ (pk.2 + 1) := by
    have hsumP := summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree Γ hσ₁
    refine Summable.mul_left C ?_
    have hinner : ∀ P : PrimitiveGeodesic Γ,
        Summable fun k : ℕ ↦ (P.norm ^ (-σ₁)) ^ (k + 1) := fun P ↦ by
      have hr : P.norm ^ (-σ₁) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg P.one_lt_norm (by linarith)
      have hr0 : 0 ≤ P.norm ^ (-σ₁) := Real.rpow_nonneg P.norm_pos.le _
      simpa only [pow_succ'] using (summable_geometric_of_lt_one hr0 hr).mul_left _
    have houter : Summable fun P : PrimitiveGeodesic Γ ↦
        ∑' k : ℕ, (P.norm ^ (-σ₁)) ^ (k + 1) := by
      refine (hsumP.mul_right (1 - Real.exp (-σ₁ * δ))⁻¹).of_nonneg_of_le
        (fun P ↦ tsum_nonneg fun k ↦ pow_nonneg (Real.rpow_nonneg P.norm_pos.le _) _) fun P ↦ ?_
      have hr : P.norm ^ (-σ₁) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg P.one_lt_norm (by linarith)
      have hr0 : 0 ≤ P.norm ^ (-σ₁) := Real.rpow_nonneg P.norm_pos.le _
      have hgeom : (∑' k : ℕ, (P.norm ^ (-σ₁)) ^ (k + 1)) =
          P.norm ^ (-σ₁) * (1 - P.norm ^ (-σ₁))⁻¹ := by
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr0 hr]
      rw [hgeom]
      refine mul_le_mul_of_nonneg_left ?_ hr0
      refine inv_anti₀ h1sub_σ_pos ?_
      have hPδ : P.norm ^ (-σ₁) ≤ Real.exp (-σ₁ * δ) := by
        rw [PrimitiveGeodesic.norm_def, ← Real.exp_mul]
        exact Real.exp_le_exp.2 (by nlinarith [hsyst P])
      linarith
    exact (summable_prod_of_nonneg fun pk ↦
      pow_nonneg (Real.rpow_nonneg pk.1.norm_pos.le _) _).2 ⟨hinner, houter⟩
  refine hdom.of_nonneg_of_le (fun pk ↦ ?_) fun pk ↦ ?_
  · have hℓ_pos : 0 < ((pk.2 + 1 : ℕ) : ℝ) * pk.1.length :=
      mul_pos (by positivity) pk.1.length_pos
    exact mul_nonneg (div_nonneg pk.1.length_pos.le
      (mul_nonneg two_pos.le (Real.sinh_nonneg_iff.2 (half_pos hℓ_pos).le)))
      (Real.exp_nonneg _)
  · rcases pk with ⟨P, k⟩
    set m : ℝ := ((k + 1 : ℕ) : ℝ)
    set ℓ : ℝ := m * P.length
    have hm1 : 1 ≤ m := by
      dsimp only [m]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hℓ_ge : δ ≤ ℓ := by
      calc δ ≤ P.length := hsyst P
        _ = 1 * P.length := (one_mul _).symm
        _ ≤ m * P.length := mul_le_mul_of_nonneg_right hm1 P.length_pos.le
    have hℓ_pos : 0 < ℓ := hδ.trans_le hℓ_ge
    have h1sub_ge : 1 - Real.exp (-δ) ≤ 1 - Real.exp (-ℓ) := by
      linarith [Real.exp_le_exp.2 (neg_le_neg hℓ_ge)]
    have hinv_le : (1 - Real.exp (-ℓ))⁻¹ ≤ (1 - Real.exp (-δ))⁻¹ :=
      inv_anti₀ h1sub_pos h1sub_ge
    have hrew : P.length / (2 * Real.sinh (ℓ / 2)) * Real.exp (-(σ₀ - 1 / 2) * ℓ) =
        (P.length * Real.exp (-((σ₀ - 1) / 2) * P.length)) *
          (1 - Real.exp (-ℓ))⁻¹ *
          Real.exp (-((σ₀ - 1) / 2) * (ℓ - P.length)) *
          Real.exp (-σ₁ * ℓ) := by
      rw [two_mul_sinh_half_eq]
      have h1 : Real.exp (-(σ₀ - 1 / 2) * ℓ) =
          Real.exp (ℓ / 2) * Real.exp (-((σ₀ - 1) / 2) * P.length) *
            Real.exp (-((σ₀ - 1) / 2) * (ℓ - P.length)) * Real.exp (-σ₁ * ℓ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [σ₁]
        ring
      rw [h1]
      have hexp_ne : Real.exp (ℓ / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hden_ne : 1 - Real.exp (-ℓ) ≠ 0 := (one_sub_exp_neg_pos hℓ_pos).ne'
      field_simp [hexp_ne, hden_ne]
    rw [hrew]
    have hdiff_nn : 0 ≤ ℓ - P.length := by
      have : P.length ≤ ℓ := by
        calc P.length = 1 * P.length := (one_mul _).symm
          _ ≤ m * P.length := mul_le_mul_of_nonneg_right hm1 P.length_pos.le
      linarith
    have hexp_diff_le : Real.exp (-((σ₀ - 1) / 2) * (ℓ - P.length)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    have hpow_eq : Real.exp (-σ₁ * ℓ) = (P.norm ^ (-σ₁)) ^ (k + 1) := by
      rw [PrimitiveGeodesic.norm_def, ← Real.exp_mul, ← Real.exp_natCast_mul]
      congr 1
      dsimp only [ℓ, m]
      ring
    rw [hpow_eq]
    have h1 := hlin_exp P.length P.length_pos.le
    have hpow_nn : 0 ≤ (P.norm ^ (-σ₁)) ^ (k + 1) :=
      pow_nonneg (Real.rpow_nonneg P.norm_pos.le _) _
    have hinv_nn : 0 ≤ (1 - Real.exp (-ℓ))⁻¹ := inv_nonneg.2 (one_sub_exp_neg_pos hℓ_pos).le
    have hε_inv_nn : 0 ≤ ((σ₀ - 1) / 2)⁻¹ := inv_nonneg.2 hε_pos.le
    have h1sub_inv_nn : 0 ≤ (1 - Real.exp (-δ))⁻¹ := inv_nonneg.2 h1sub_pos.le
    have hstep1 :
        (P.length * Real.exp (-((σ₀ - 1) / 2) * P.length)) * (1 - Real.exp (-ℓ))⁻¹ ≤
          ((σ₀ - 1) / 2)⁻¹ * (1 - Real.exp (-δ))⁻¹ :=
      mul_le_mul h1 hinv_le hinv_nn hε_inv_nn
    have hstep2 :
        (P.length * Real.exp (-((σ₀ - 1) / 2) * P.length)) * (1 - Real.exp (-ℓ))⁻¹ *
            Real.exp (-((σ₀ - 1) / 2) * (ℓ - P.length)) ≤
          ((σ₀ - 1) / 2)⁻¹ * (1 - Real.exp (-δ))⁻¹ * 1 :=
      mul_le_mul hstep1 hexp_diff_le (Real.exp_nonneg _) (mul_nonneg hε_inv_nn h1sub_inv_nn)
    calc (P.length * Real.exp (-((σ₀ - 1) / 2) * P.length)) * (1 - Real.exp (-ℓ))⁻¹ *
            Real.exp (-((σ₀ - 1) / 2) * (ℓ - P.length)) * (P.norm ^ (-σ₁)) ^ (k + 1)
        ≤ ((σ₀ - 1) / 2)⁻¹ * (1 - Real.exp (-δ))⁻¹ * 1 * (P.norm ^ (-σ₁)) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hstep2 hpow_nn
      _ = C * (P.norm ^ (-σ₁)) ^ (k + 1) := by dsimp only [C]; ring

private theorem norm_selbergLogDerivTerm_le {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] (P : PrimitiveGeodesic Γ) (k : ℕ) {σ₀ : ℝ} {s : ℂ}
    (hs : σ₀ ≤ s.re) :
    ‖selbergLogDerivTerm P k s‖ ≤
      P.length / (2 * Real.sinh (((k + 1 : ℕ) : ℝ) * P.length / 2)) *
        Real.exp (-(σ₀ - 1 / 2) * (((k + 1 : ℕ) : ℝ) * P.length)) := by
  unfold selbergLogDerivTerm
  set ℓ : ℝ := ((k + 1 : ℕ) : ℝ) * P.length
  have hℓ_pos : 0 < ℓ := mul_pos (by positivity) P.length_pos
  have hpre_nn : 0 ≤ P.length / (2 * Real.sinh (ℓ / 2)) :=
    div_nonneg P.length_pos.le (mul_nonneg two_pos.le (Real.sinh_nonneg_iff.2 (half_pos hℓ_pos).le))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpre_nn, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hpre_nn
  have hre : (-(s - 1 / 2) * (ℓ : ℂ)).re = -(s.re - 1 / 2) * ℓ := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre]
  nlinarith

private theorem summable_selbergLogTerm {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : 1 < s.re) :
    Summable fun pk : PrimitiveGeodesic Γ × ℕ ↦ ‖selbergLogTerm pk.1 pk.2 s‖ := by
  obtain ⟨δ, hδ, hsyst⟩ := exists_pos_systole_primitiveGeodesic Γ
  have h1sub_pos : 0 < 1 - Real.exp (-δ) := one_sub_exp_neg_pos hδ
  have h1sub_s_pos : 0 < 1 - Real.exp (-s.re * δ) := by
    rw [neg_mul]
    exact one_sub_exp_neg_pos (mul_pos (by linarith) hδ)
  have hdom : Summable fun pk : PrimitiveGeodesic Γ × ℕ ↦
      (1 - Real.exp (-δ))⁻¹ * (pk.1.norm ^ (-s.re)) ^ (pk.2 + 1) := by
    have hsumP := summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree Γ hs
    refine Summable.mul_left _ ?_
    have hinner : ∀ P : PrimitiveGeodesic Γ,
        Summable fun k : ℕ ↦ (P.norm ^ (-s.re)) ^ (k + 1) := fun P ↦ by
      have hr : P.norm ^ (-s.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg P.one_lt_norm (by linarith)
      have hr0 : 0 ≤ P.norm ^ (-s.re) := Real.rpow_nonneg P.norm_pos.le _
      simpa only [pow_succ'] using (summable_geometric_of_lt_one hr0 hr).mul_left _
    have houter : Summable fun P : PrimitiveGeodesic Γ ↦
        ∑' k : ℕ, (P.norm ^ (-s.re)) ^ (k + 1) := by
      refine (hsumP.mul_right (1 - Real.exp (-s.re * δ))⁻¹).of_nonneg_of_le
        (fun P ↦ tsum_nonneg fun k ↦ pow_nonneg (Real.rpow_nonneg P.norm_pos.le _) _) fun P ↦ ?_
      have hr : P.norm ^ (-s.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg P.one_lt_norm (by linarith)
      have hr0 : 0 ≤ P.norm ^ (-s.re) := Real.rpow_nonneg P.norm_pos.le _
      have hgeom : (∑' k : ℕ, (P.norm ^ (-s.re)) ^ (k + 1)) =
          P.norm ^ (-s.re) * (1 - P.norm ^ (-s.re))⁻¹ := by
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr0 hr]
      rw [hgeom]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ h1sub_s_pos ?_) hr0
      have hPδ : P.norm ^ (-s.re) ≤ Real.exp (-s.re * δ) := by
        rw [PrimitiveGeodesic.norm_def, ← Real.exp_mul]
        exact Real.exp_le_exp.2 (by nlinarith [hsyst P])
      linarith
    exact (summable_prod_of_nonneg fun pk ↦
      pow_nonneg (Real.rpow_nonneg pk.1.norm_pos.le _) _).2 ⟨hinner, houter⟩
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨P, k⟩ ↦ ?_
  unfold selbergLogTerm
  set m : ℝ := ((k + 1 : ℕ) : ℝ)
  set ℓ : ℝ := m * P.length
  have hm1 : 1 ≤ m := by dsimp only [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hℓ_ge : δ ≤ ℓ := by
    calc δ ≤ P.length := hsyst P
      _ = 1 * P.length := (one_mul _).symm
      _ ≤ m * P.length := mul_le_mul_of_nonneg_right hm1 P.length_pos.le
  have hℓ_pos : 0 < ℓ := hδ.trans_le hℓ_ge
  have hden_pos : 0 < 1 - Real.exp (-ℓ) := one_sub_exp_neg_pos hℓ_pos
  rw [norm_neg, norm_div, norm_mul, Complex.norm_exp]
  have hre : (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ) * s)).re = -s.re * ℓ := by
    dsimp only [ℓ, m]
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnorm_m : ‖((k + 1 : ℕ) : ℂ)‖ = m := by
    dsimp only [m]; rw [Complex.norm_natCast]
  have hnorm_den : ‖(1 : ℂ) - Complex.exp (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ)))‖ =
      1 - Real.exp (-ℓ) := by
    have h1 : (1 : ℂ) - Complex.exp (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ))) =
        ((1 - Real.exp (-ℓ) : ℝ) : ℂ) := by
      dsimp only [ℓ, m]
      push_cast
      rfl
    rw [h1, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  rw [hre, hnorm_m, hnorm_den]
  have hpow_eq : Real.exp (-s.re * ℓ) = (P.norm ^ (-s.re)) ^ (k + 1) := by
    rw [PrimitiveGeodesic.norm_def, ← Real.exp_mul, ← Real.exp_natCast_mul]
    congr 1; dsimp only [ℓ, m]; ring
  rw [hpow_eq, div_eq_mul_inv, mul_inv]
  have hinv_m : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hinv_den : (1 - Real.exp (-ℓ))⁻¹ ≤ (1 - Real.exp (-δ))⁻¹ :=
    inv_anti₀ h1sub_pos (by linarith [Real.exp_le_exp.2 (neg_le_neg hℓ_ge)])
  have hpow_nn : 0 ≤ (P.norm ^ (-s.re)) ^ (k + 1) :=
    pow_nonneg (Real.rpow_nonneg P.norm_pos.le _) _
  have hinv_prod : m⁻¹ * (1 - Real.exp (-ℓ))⁻¹ ≤ 1 * (1 - Real.exp (-δ))⁻¹ :=
    mul_le_mul hinv_m hinv_den (inv_nonneg.2 hden_pos.le) zero_le_one
  calc (P.norm ^ (-s.re)) ^ (k + 1) * (m⁻¹ * (1 - Real.exp (-ℓ))⁻¹)
      ≤ (P.norm ^ (-s.re)) ^ (k + 1) * (1 * (1 - Real.exp (-δ))⁻¹) :=
        mul_le_mul_of_nonneg_left hinv_prod hpow_nn
    _ = (1 - Real.exp (-δ))⁻¹ * (P.norm ^ (-s.re)) ^ (k + 1) := by ring

private theorem inner_eulerProduct_eq_exp_tsum {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] (P : PrimitiveGeodesic Γ) {s : ℂ} (hs : 1 < s.re) :
    (∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)))) =
      Complex.exp (∑' k : ℕ, selbergLogTerm P k s) := by
  set a : ℕ → ℕ → ℂ := fun n k ↦
    -(Complex.exp (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ) * (s + (n : ℂ)))) / ((k + 1 : ℕ) : ℂ))
  have hnorm_a : ∀ n k, ‖a n k‖ ≤ (P.norm ^ (-s.re)) ^ (k + 1) * (P.norm⁻¹) ^ n := fun n k ↦ by
    dsimp only [a]
    rw [norm_neg, norm_div, Complex.norm_exp, Complex.norm_natCast]
    have hre : (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ) * (s + (n : ℂ)))).re =
        -(((k + 1 : ℕ) : ℝ) * P.length * (s.re + (n : ℝ))) := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre]
    have h1 : Real.exp (-(((k + 1 : ℕ) : ℝ) * P.length * (s.re + (n : ℝ)))) =
        (P.norm ^ (-s.re)) ^ (k + 1) * ((P.norm⁻¹) ^ (k + 1)) ^ n := by
      rw [PrimitiveGeodesic.norm_def, ← Real.exp_mul, ← Real.exp_natCast_mul, ← Real.exp_neg,
        ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    rw [h1]
    have hinv_nn : 0 ≤ P.norm⁻¹ := inv_nonneg.2 P.norm_pos.le
    have hpow_nn : 0 ≤ (P.norm ^ (-s.re)) ^ (k + 1) :=
      pow_nonneg (Real.rpow_nonneg P.norm_pos.le _) _
    have hle1 : ((P.norm⁻¹) ^ (k + 1)) ^ n ≤ (P.norm⁻¹) ^ n := by
      have hinv_le : P.norm⁻¹ ≤ 1 := inv_le_one_of_one_le₀ P.one_lt_norm.le
      exact pow_le_pow_left₀ (pow_nonneg hinv_nn _)
        (pow_le_of_le_one hinv_nn hinv_le (Nat.succ_ne_zero k)) n
    have hm1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hnum_nn : 0 ≤ (P.norm ^ (-s.re)) ^ (k + 1) * (P.norm⁻¹) ^ n :=
      mul_nonneg hpow_nn (pow_nonneg hinv_nn _)
    calc (P.norm ^ (-s.re)) ^ (k + 1) * ((P.norm⁻¹) ^ (k + 1)) ^ n / ((k + 1 : ℕ) : ℝ)
        ≤ (P.norm ^ (-s.re)) ^ (k + 1) * (P.norm⁻¹) ^ n / 1 :=
          div_le_div₀ hnum_nn (mul_le_mul_of_nonneg_left hle1 hpow_nn) zero_lt_one hm1
      _ = (P.norm ^ (-s.re)) ^ (k + 1) * (P.norm⁻¹) ^ n := div_one _
  have hsum_prod : Summable (Function.uncurry a) := by
    refine Summable.of_norm ?_
    have h1 : Summable fun k : ℕ ↦ (P.norm ^ (-s.re)) ^ (k + 1) := by
      have hr : P.norm ^ (-s.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg P.one_lt_norm (by linarith)
      simpa only [pow_succ'] using
        (summable_geometric_of_lt_one (Real.rpow_nonneg P.norm_pos.le _) hr).mul_left _
    have h2 : Summable fun n : ℕ ↦ (P.norm⁻¹) ^ n :=
      summable_geometric_of_lt_one (inv_nonneg.2 P.norm_pos.le)
        (inv_lt_one_of_one_lt₀ P.one_lt_norm)
    exact (h2.mul_of_nonneg h1 (fun _ ↦ pow_nonneg (inv_nonneg.2 P.norm_pos.le) _)
      (fun _ ↦ pow_nonneg (Real.rpow_nonneg P.norm_pos.le _) _)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ by
        rw [mul_comm]; exact hnorm_a p.1 p.2
  have hrow : ∀ n : ℕ, HasSum (fun k : ℕ ↦ a n k)
      (Complex.log (1 - (P.norm : ℂ) ^ (-s - (n : ℂ)))) := fun n ↦ by
    set z : ℂ := (P.norm : ℂ) ^ (-s - (n : ℂ))
    have hz_lt : ‖z‖ < 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos P.norm_pos]
      have hre : (-s - (n : ℂ)).re = -(s.re + (n : ℝ)) := by simp; ring
      rw [hre]
      exact Real.rpow_lt_one_of_one_lt_of_neg P.one_lt_norm
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have ht := (Complex.hasSum_taylorSeries_neg_log' hz_lt).neg
    rw [neg_neg] at ht
    convert ht using 1
    funext k
    dsimp only [a, z]
    rw [cpow_norm_eq_exp, ← Complex.exp_natCast_mul]
    push_cast
    congr 1
    congr 1
    congr 1
    ring
  have hcol : ∀ k : ℕ, HasSum (fun n : ℕ ↦ a n k) (selbergLogTerm P k s) := fun k ↦ by
    set r : ℂ := Complex.exp (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ)))
    have hr_lt : ‖r‖ < 1 := by
      dsimp only [r]
      rw [Complex.norm_exp]
      have hre : (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ))).re =
          -(((k + 1 : ℕ) : ℝ) * P.length) := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre]
      exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos (by positivity) P.length_pos))
    have hgeom := (hasSum_geometric_of_norm_lt_one hr_lt).mul_left
      (-(Complex.exp (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ) * s)) / ((k + 1 : ℕ) : ℂ)))
    convert hgeom using 1
    · funext n
      dsimp only [a, r]
      rw [← Complex.exp_natCast_mul]
      have hexp : Complex.exp (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ) * (s + (n : ℂ)))) =
          Complex.exp (-(((k + 1 : ℕ) : ℂ) * (P.length : ℂ) * s)) *
            Complex.exp ((n : ℂ) * -(((k + 1 : ℕ) : ℂ) * (P.length : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]
      ring
    · unfold selbergLogTerm
      dsimp only [r]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
  have hcomm : (∑' n : ℕ, Complex.log (1 - (P.norm : ℂ) ^ (-s - (n : ℂ)))) =
      ∑' k : ℕ, selbergLogTerm P k s := by
    have h1 : ∀ n : ℕ, Complex.log (1 - (P.norm : ℂ) ^ (-s - (n : ℂ))) = ∑' k, a n k :=
      fun n ↦ (hrow n).tsum_eq.symm
    have h2 : ∀ k : ℕ, selbergLogTerm P k s = ∑' n, a n k := fun k ↦ (hcol k).tsum_eq.symm
    simp_rw [h1, h2]
    exact (hsum_prod.tsum_comm).symm
  have hsum_log : Summable fun n : ℕ ↦ Complex.log (1 - (P.norm : ℂ) ^ (-s - (n : ℂ))) := by
    have h1 : (fun n : ℕ ↦ Complex.log (1 - (P.norm : ℂ) ^ (-s - (n : ℂ)))) =
        fun n ↦ ∑' k, a n k := funext fun n ↦ (hrow n).tsum_eq.symm
    rw [h1]
    exact hsum_prod.prod
  have hprod := hsum_log.hasSum.cexp
  dsimp only [Function.comp_def] at hprod
  rw [hcomm] at hprod
  have hcexp_eq : (fun n : ℕ ↦ Complex.exp (Complex.log (1 - (P.norm : ℂ) ^ (-s - (n : ℂ))))) =
      fun n : ℕ ↦ (1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)) := funext fun n ↦ by
    apply Complex.exp_log
    intro h0
    have heq : (P.norm : ℂ) ^ (-s - (n : ℂ)) = 1 := by linear_combination -h0
    have hlt : ‖(P.norm : ℂ) ^ (-s - (n : ℂ))‖ < 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos P.norm_pos]
      have hre : (-s - (n : ℂ)).re = -(s.re + (n : ℝ)) := by simp; ring
      rw [hre]
      exact Real.rpow_lt_one_of_one_lt_of_neg P.one_lt_norm
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  rw [hcexp_eq] at hprod
  exact hprod.tprod_eq

private theorem selbergEulerProduct_eq_exp_tsum {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : 1 < s.re) :
    selbergEulerProduct Γ s =
      Complex.exp (∑' pk : PrimitiveGeodesic Γ × ℕ, selbergLogTerm pk.1 pk.2 s) := by
  have hsum := (summable_selbergLogTerm (Γ := Γ) hs).of_norm
  have houter_sum : Summable fun P : PrimitiveGeodesic Γ ↦ ∑' k : ℕ, selbergLogTerm P k s :=
    hsum.prod
  have htsum_eq : (∑' P : PrimitiveGeodesic Γ, ∑' k : ℕ, selbergLogTerm P k s) =
      ∑' pk : PrimitiveGeodesic Γ × ℕ, selbergLogTerm pk.1 pk.2 s :=
    hsum.tsum_prod.symm
  have hprod := houter_sum.hasSum.cexp
  rw [htsum_eq] at hprod
  rw [selbergEulerProduct_def]
  have hcongr : (fun P : PrimitiveGeodesic Γ ↦
      ∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)))) =
      fun P : PrimitiveGeodesic Γ ↦ Complex.exp (∑' k : ℕ, selbergLogTerm P k s) :=
    funext fun P ↦ inner_eulerProduct_eq_exp_tsum P hs
  rw [hcongr]
  exact hprod.tprod_eq

/-- For every cocompact torsion-free Fuchsian group `Γ` and every `s ∈ ℂ` with `Re(s) > 1`,
`selbergEulerProduct Γ` is complex-differentiable at `s` with exact derivative formula. -/
theorem hasDerivAt_selbergEulerProduct (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (selbergEulerProduct Γ)
      (selbergEulerProduct Γ s *
        ∑' pk : PrimitiveGeodesic Γ × ℕ,
          ((pk.1.length / (2 * Real.sinh (((pk.2 + 1 : ℕ) : ℝ) * pk.1.length / 2)) : ℝ) : ℂ) *
            Complex.exp (-(s - 1 / 2) * ((((pk.2 + 1 : ℕ) : ℝ) * pk.1.length : ℝ) : ℂ))) s := by
  let σ₀ : ℝ := (1 + s.re) / 2
  have hσ₀ : 1 < σ₀ := by dsimp only [σ₀]; linarith
  have hs_mem : s ∈ {z : ℂ | σ₀ < z.re} := by change σ₀ < s.re; dsimp only [σ₀]; linarith
  have hopen : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | σ₀ < z.re} :=
    (convex_halfSpace_re_gt σ₀).isPreconnected
  have hL_deriv : HasDerivAt
      (fun z : ℂ ↦ ∑' pk : PrimitiveGeodesic Γ × ℕ, selbergLogTerm pk.1 pk.2 z)
      (∑' pk : PrimitiveGeodesic Γ × ℕ, selbergLogDerivTerm pk.1 pk.2 s) s :=
    hasDerivAt_tsum_of_isPreconnected
      (summable_norm_selbergLogDerivTerm (Γ := Γ) hσ₀)
      hopen hconn
      (fun pk y _ ↦ hasDerivAt_selbergLogTerm pk.1 pk.2 y)
      (fun pk y hy ↦ norm_selbergLogDerivTerm_le pk.1 pk.2 (le_of_lt hy))
      hs_mem
      ((summable_selbergLogTerm (Γ := Γ) hs).of_norm)
      hs_mem
  have hexp_deriv : HasDerivAt
      (fun z : ℂ ↦ Complex.exp (∑' pk : PrimitiveGeodesic Γ × ℕ, selbergLogTerm pk.1 pk.2 z))
      (Complex.exp (∑' pk : PrimitiveGeodesic Γ × ℕ, selbergLogTerm pk.1 pk.2 s) *
        ∑' pk : PrimitiveGeodesic Γ × ℕ, selbergLogDerivTerm pk.1 pk.2 s) s :=
    hL_deriv.cexp
  rw [← selbergEulerProduct_eq_exp_tsum hs] at hexp_deriv
  refine hexp_deriv.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hs_mem] with z hz
  exact selbergEulerProduct_eq_exp_tsum (lt_trans hσ₀ hz)

/-- The Selberg Euler product is holomorphic on the right half-plane `{s : ℂ | 1 < s.re}`. -/
theorem differentiableOn_selbergEulerProduct (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] :
    DifferentiableOn ℂ (selbergEulerProduct Γ) {s : ℂ | 1 < s.re} := fun _ hs ↦
  (hasDerivAt_selbergEulerProduct Γ hs).differentiableAt.differentiableWithinAt

/-- Exact logarithmic derivative of `selbergEulerProduct Γ` on `{s : ℂ | 1 < s.re}` as a sum over
primitive closed geodesics `P` and winding numbers `k + 1`. -/
theorem logDeriv_selbergEulerProduct (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (selbergEulerProduct Γ) s =
      ∑' pk : PrimitiveGeodesic Γ × ℕ,
        ((pk.1.length / (2 * Real.sinh (((pk.2 + 1 : ℕ) : ℝ) * pk.1.length / 2)) : ℝ) : ℂ) *
          Complex.exp (-(s - 1 / 2) * ((((pk.2 + 1 : ℕ) : ℝ) * pk.1.length : ℝ) : ℂ)) := by
  have hne : selbergEulerProduct Γ s ≠ 0 :=
    selbergEulerProduct_ne_zero
      (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree Γ hσ) hs
  rw [logDeriv_apply, (hasDerivAt_selbergEulerProduct Γ hs).deriv,
    mul_div_cancel_left₀ _ hne]

/-- Real-axis specialization of `logDeriv_selbergEulerProduct`: for real `s > 1`, the logarithmic
derivative is purely real and equals the real geodesic sum. -/
theorem logDeriv_selbergEulerProduct_ofReal (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℝ} (hs : 1 < s) :
    logDeriv (selbergEulerProduct Γ) (s : ℂ) =
      ((∑' pk : PrimitiveGeodesic Γ × ℕ,
        pk.1.length / (2 * Real.sinh (((pk.2 + 1 : ℕ) : ℝ) * pk.1.length / 2)) *
          Real.exp (-(s - 1 / 2) * (((pk.2 + 1 : ℕ) : ℝ) * pk.1.length)) : ℝ) : ℂ) := by
  have hsC : 1 < ((s : ℂ)).re := by simpa using hs
  rw [logDeriv_selbergEulerProduct Γ hsC, Complex.ofReal_tsum]
  refine tsum_congr fun ⟨P, k⟩ ↦ ?_
  push_cast
  rfl

/-! ### 2. Geometric Unfolding of the Resolvent Trace Sum -/

private theorem dilation_zpow_psl (ℓ₀ : ℝ) (n : ℤ) :
    (((Matrix.SpecialLinearGroup.dilation ℓ₀ : SL(2, ℝ)) : PSL(2, ℝ))) ^ n =
      ((Matrix.SpecialLinearGroup.dilation ((n : ℝ) * ℓ₀) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  have hnat : ∀ k : ℕ,
      (((Matrix.SpecialLinearGroup.dilation ℓ₀ : SL(2, ℝ)) : PSL(2, ℝ))) ^ k =
        ((Matrix.SpecialLinearGroup.dilation ((k : ℝ) * ℓ₀) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    intro k
    induction k with
    | zero =>
      simp [Matrix.SpecialLinearGroup.dilation_zero]
    | succ k ih =>
      rw [pow_succ, ih, ← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2
      push_cast
      ring
  cases n with
  | ofNat k =>
    simpa using hnat k
  | negSucc k =>
    rw [zpow_negSucc, hnat (k + 1), ← QuotientGroup.mk_inv,
      Matrix.SpecialLinearGroup.dilation_inv]
    congr 2
    push_cast
    ring

private theorem im_dilation_smul (t : ℝ) (z : ℍ) :
    ((((Matrix.SpecialLinearGroup.dilation t : SL(2, ℝ)) : PSL(2, ℝ)) • z)).im =
      Real.exp t * z.im := by
  rw [UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.coe_im, TauCeti.UpperHalfPlane.coe_dilation_smul,
    Complex.im_ofReal_mul, UpperHalfPlane.coe_im]

private theorem isFundamentalDomain_conj_hyperbolicStrip {Γ : Subgroup PSL(2, ℝ)}
    {γ₀ : Γ} {σ : PSL(2, ℝ)} {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (hconj : (γ₀ : PSL(2, ℝ)) =
      σ * ((Matrix.SpecialLinearGroup.dilation ℓ₀ : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) :
    IsFundamentalDomain (Subgroup.zpowers γ₀) (σ • hyperbolicStrip ℓ₀) (volume : Measure ℍ) where
  nullMeasurableSet := by
    have hsmul : σ • hyperbolicStrip ℓ₀ = (fun z : ℍ ↦ σ • z) '' hyperbolicStrip ℓ₀ := rfl
    rw [hsmul]
    exact ((MeasurableEquiv.smul σ).measurableSet_image.2
      (measurableSet_hyperbolicStrip ℓ₀)).nullMeasurableSet
  ae_covers := Eventually.of_forall fun z ↦ by
    set u : ℍ := σ⁻¹ • z
    set n : ℤ := ⌊Real.log u.im / ℓ₀⌋
    set d₀ : PSL(2, ℝ) := ((Matrix.SpecialLinearGroup.dilation ℓ₀ : SL(2, ℝ)) : PSL(2, ℝ))
    have hmem : (d₀ ^ (-n)) • u ∈ hyperbolicStrip ℓ₀ := by
      have him : ((d₀ ^ (-n)) • u).im = Real.exp (-(n : ℝ) * ℓ₀) * u.im := by
        dsimp only [d₀]
        rw [dilation_zpow_psl, im_dilation_smul]
        simp
      have hfloor_le : (n : ℝ) ≤ Real.log u.im / ℓ₀ := Int.floor_le _
      have hlt_floor : Real.log u.im / ℓ₀ < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : 0 ≤ Real.log u.im - (n : ℝ) * ℓ₀ := by
        have := (le_div_iff₀ hℓ₀).1 hfloor_le; linarith
      have h2 : Real.log u.im - (n : ℝ) * ℓ₀ < ℓ₀ := by
        have := (div_lt_iff₀ hℓ₀).1 hlt_floor; linarith
      have him' : ((d₀ ^ (-n)) • u).im = Real.exp (Real.log u.im - (n : ℝ) * ℓ₀) := by
        calc ((d₀ ^ (-n)) • u).im
            = Real.exp (-(n : ℝ) * ℓ₀) * Real.exp (Real.log u.im) := by
              rw [him, Real.exp_log u.im_pos]
          _ = Real.exp (-(n : ℝ) * ℓ₀ + Real.log u.im) := (Real.exp_add _ _).symm
          _ = Real.exp (Real.log u.im - (n : ℝ) * ℓ₀) := by congr 1; ring
      rw [hyperbolicStrip_def]
      exact ⟨by rw [him']; exact Real.one_le_exp h1, by rw [him']; exact Real.exp_lt_exp.2 h2⟩
    refine ⟨⟨γ₀ ^ (-n), Subgroup.mem_zpowers_iff.2 ⟨-n, rfl⟩⟩, ?_⟩
    have hpow : ((γ₀ ^ (-n) : Γ) : PSL(2, ℝ)) = σ * d₀ ^ (-n) * σ⁻¹ := by
      rw [Subgroup.coe_zpow, hconj, conj_zpow]
    have heq : (⟨γ₀ ^ (-n), Subgroup.mem_zpowers_iff.2 ⟨-n, rfl⟩⟩ : Subgroup.zpowers γ₀) • z =
        σ • ((d₀ ^ (-n)) • u) := by
      change ((γ₀ ^ (-n) : Γ) : PSL(2, ℝ)) • z = σ • ((d₀ ^ (-n)) • (σ⁻¹ • z))
      rw [hpow, smul_smul, smul_smul]
    rw [heq]
    exact smul_mem_smul_set hmem
  aedisjoint := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ hne ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh₁
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh₂
    have hmn : m ≠ n := by
      rintro rfl
      exact hne rfl
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun z hz₁ hz₂ ↦ ?_)
    set d₀ : PSL(2, ℝ) := ((Matrix.SpecialLinearGroup.dilation ℓ₀ : SL(2, ℝ)) : PSL(2, ℝ))
    have hpow : ∀ k : ℤ, ((γ₀ ^ k : Γ) : PSL(2, ℝ)) = σ * d₀ ^ k * σ⁻¹ := fun k ↦ by
      rw [Subgroup.coe_zpow, hconj, conj_zpow]
    obtain ⟨w₁, ⟨u₁, hu₁, rfl⟩, hw₁⟩ := hz₁
    obtain ⟨w₂, ⟨u₂, hu₂, rfl⟩, hw₂⟩ := hz₂
    rw [hyperbolicStrip_def] at hu₁ hu₂
    have hsmul_eq : ∀ (k : ℤ) (u : ℍ),
        σ⁻¹ • ((⟨γ₀ ^ k, Subgroup.mem_zpowers_iff.2 ⟨k, rfl⟩⟩ : Subgroup.zpowers γ₀) • (σ • u)) =
          d₀ ^ k • u := fun k u ↦ by
      change σ⁻¹ • (((γ₀ ^ k : Γ) : PSL(2, ℝ)) • (σ • u)) = d₀ ^ k • u
      rw [hpow k, smul_smul, smul_smul]
      congr 1; group
    have h1 : (σ⁻¹ • z).im = Real.exp ((m : ℝ) * ℓ₀) * u₁.im := by
      rw [← hw₁, hsmul_eq m u₁]; dsimp only [d₀]; rw [dilation_zpow_psl, im_dilation_smul]
    have h2 : (σ⁻¹ • z).im = Real.exp ((n : ℝ) * ℓ₀) * u₂.im := by
      rw [← hw₂, hsmul_eq n u₂]; dsimp only [d₀]; rw [dilation_zpow_psl, im_dilation_smul]
    have hlog1_lo : (m : ℝ) * ℓ₀ ≤ Real.log (σ⁻¹ • z).im := by
      rw [h1, Real.log_mul (Real.exp_pos _).ne' u₁.im_pos.ne', Real.log_exp]
      linarith [Real.log_nonneg hu₁.1]
    have hlog1_hi : Real.log (σ⁻¹ • z).im < ((m : ℝ) + 1) * ℓ₀ := by
      rw [h1, Real.log_mul (Real.exp_pos _).ne' u₁.im_pos.ne', Real.log_exp]
      have : Real.log u₁.im < ℓ₀ := by
        rw [← Real.log_exp ℓ₀]; exact Real.log_lt_log u₁.im_pos hu₁.2
      linarith
    have hlog2_lo : (n : ℝ) * ℓ₀ ≤ Real.log (σ⁻¹ • z).im := by
      rw [h2, Real.log_mul (Real.exp_pos _).ne' u₂.im_pos.ne', Real.log_exp]
      linarith [Real.log_nonneg hu₂.1]
    have hlog2_hi : Real.log (σ⁻¹ • z).im < ((n : ℝ) + 1) * ℓ₀ := by
      rw [h2, Real.log_mul (Real.exp_pos _).ne' u₂.im_pos.ne', Real.log_exp]
      have : Real.log u₂.im < ℓ₀ := by
        rw [← Real.log_exp ℓ₀]; exact Real.log_lt_log u₂.im_pos hu₂.2
      linarith
    have hlt1 : (m : ℝ) < (n : ℝ) + 1 := by nlinarith
    have hlt2 : (n : ℝ) < (m : ℝ) + 1 := by nlinarith
    have h1' : m < n + 1 := by exact_mod_cast hlt1
    have h2' : n < m + 1 := by exact_mod_cast hlt2
    exact hmn (by omega)

private theorem greenDiff_nonneg_of_lt {s a ρ : ℝ}
    (hs : 1 < s) (ha : 1 < a) (hsa : s < a) (hρ : 0 ≤ ρ) :
    0 ≤ greenDiff s a ρ := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hpos : ∀ {r : ℝ}, 0 < r → 0 ≤ greenDiff s a r := fun {r} hr ↦ by
    rw [greenDiff_of_ne_zero hr.ne']
    have h1 := greenKernel_le_exp_mul_greenKernel hs0 hsa.le hr
    have h2 : Real.exp (-(a - s) * r) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 : greenKernel a r ≤ greenKernel s r := by
      calc greenKernel a r ≤ Real.exp (-(a - s) * r) * greenKernel s r := h1
        _ ≤ 1 * greenKernel s r :=
            mul_le_mul_of_nonneg_right h2 (greenKernel_nonneg hs0)
        _ = greenKernel s r := one_mul _
    linarith
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · have ht : Tendsto (greenDiff s a) (𝓝[>] (0 : ℝ)) (𝓝 (greenDiff s a 0)) :=
      ((continuousOn_greenDiff hs0 ha0).continuousWithinAt (Set.mem_Ici.2 le_rfl)).mono
        Set.Ioi_subset_Ici_self
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun _ hx ↦ hpos hx)
  · exact hpos hρ_pos

private theorem unfolding_conjugacy_class {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    {s a : ℝ} (hs : 1 < s) (ha : 1 < a)
    (P : PrimitiveGeodesic Γ) (k : ℕ) :
    (∑' δ : {δ : Γ // ConjClasses.mk δ =
        ((conjClassEquivPrimitiveGeodesicNat Γ).symm (P, k) : ConjClasses Γ)},
      ∫ z, greenDiff s a (dist z (δ.val • z)) ∂(dirichletMeasure Γ)) =
      P.length / (2 * Real.sinh (((k + 1 : ℕ) : ℝ) * P.length / 2)) *
        (Real.exp (-(s - 1 / 2) * (((k + 1 : ℕ) : ℝ) * P.length)) / (2 * s - 1) -
          Real.exp (-(a - 1 / 2) * (((k + 1 : ℕ) : ℝ) * P.length)) / (2 * a - 1)) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  obtain ⟨γ₀, hγ₀, rfl⟩ := P.exists_rep
  set P₀ := PrimitiveGeodesic.mkOfElement hγ₀
  set γ : Γ := γ₀ ^ (k + 1)
  have hγ₀_ne : γ₀ ≠ 1 := (isPrimitiveElement_iff Γ γ₀).1 hγ₀ |>.1
  have hmk_eq : ((conjClassEquivPrimitiveGeodesicNat Γ).symm (P₀, k) : ConjClasses Γ) =
      ConjClasses.mk γ := conjClassEquivPrimitiveGeodesicNat_symm_mkOfElement hγ₀ k
  have hγ_ne : γ ≠ 1 := by
    intro h1
    have hc := ((conjClassEquivPrimitiveGeodesicNat Γ).symm (P₀, k)).property
    rw [hmk_eq, h1] at hc
    exact hc rfl
  obtain ⟨γ₁, m₁, hγ₁_prim, hm₁, hγ_eq₁, hcent₁, huniq₁⟩ :=
    exists_unique_primitive_centralizer hγ_ne
  obtain ⟨hγ_eq_prim, _⟩ := huniq₁ γ₀ (k + 1) hγ₀ (Nat.succ_pos k) rfl
  rw [← hγ_eq_prim] at hcent₁
  set H : Subgroup Γ := Subgroup.zpowers γ₀
  have hcent : Subgroup.centralizer ({γ} : Set Γ) = H := hcent₁
  -- Bijection `Γ ⧸ H ≃ {δ : Γ // ConjClasses.mk δ = ConjClasses.mk γ}`.
  have heq_conj : ∀ g₁ g₂ : Γ, g₁ * γ * g₁⁻¹ = g₂ * γ * g₂⁻¹ ↔
      (QuotientGroup.mk g₁ : Γ ⧸ H) = QuotientGroup.mk g₂ := by
    intro g₁ g₂
    rw [QuotientGroup.eq, ← hcent, Subgroup.mem_centralizer_iff]
    constructor
    · intro h x hx
      rw [mem_singleton_iff.1 hx]
      have h1 : g₁⁻¹ * g₂ * γ = γ * (g₁⁻¹ * g₂) := by
        calc g₁⁻¹ * g₂ * γ = g₁⁻¹ * (g₂ * γ * g₂⁻¹) * g₂ := by group
          _ = g₁⁻¹ * (g₁ * γ * g₁⁻¹) * g₂ := by rw [h]
          _ = γ * (g₁⁻¹ * g₂) := by group
      exact h1.symm
    · intro h
      have hcomm : γ * (g₁⁻¹ * g₂) = g₁⁻¹ * g₂ * γ := h γ (mem_singleton γ)
      calc g₁ * γ * g₁⁻¹ = g₁ * (γ * (g₁⁻¹ * g₂)) * g₂⁻¹ := by group
        _ = g₁ * (g₁⁻¹ * g₂ * γ) * g₂⁻¹ := by rw [hcomm]
        _ = g₂ * γ * g₂⁻¹ := by group
  have hconj_bij : Function.Bijective
      (fun q : Γ ⧸ H ↦ (⟨q.out * γ * q.out⁻¹, by
        rw [hmk_eq]
        exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨q.out⁻¹, by group⟩)⟩ :
        {δ : Γ // ConjClasses.mk δ =
          ((conjClassEquivPrimitiveGeodesicNat Γ).symm (P₀, k) : ConjClasses Γ)})) := by
    constructor
    · intro q₁ q₂ h
      have hval : q₁.out * γ * q₁.out⁻¹ = q₂.out * γ * q₂.out⁻¹ := congrArg Subtype.val h
      have hmk := (heq_conj q₁.out q₂.out).1 hval
      simpa [QuotientGroup.out_eq'] using hmk
    · rintro ⟨δ, hδ⟩
      rw [hmk_eq] at hδ
      obtain ⟨g, hg⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hδ.symm)
      refine ⟨QuotientGroup.mk g, Subtype.ext ?_⟩
      have hmk : (QuotientGroup.mk (QuotientGroup.mk (s := H) g).out : Γ ⧸ H) =
          QuotientGroup.mk g := QuotientGroup.out_eq' _
      exact ((heq_conj _ _).2 hmk).trans hg
  set e := Equiv.ofBijective _ hconj_bij
  rw [← e.tsum_eq]
  -- Rewrite each term by `g⁻¹`-translation to an integral over `(q.out)⁻¹ • dirichletDomain Γ I`.
  set F : Set ℍ := dirichletDomain Γ UpperHalfPlane.I
  set f : ℍ → ℝ := fun z ↦ greenDiff s a (dist z (γ • z))
  have hterm : ∀ q : Γ ⧸ H,
      (∫ z, greenDiff s a (dist z ((e q).val • z)) ∂(dirichletMeasure Γ)) =
        ∫ w in (q.out : Γ)⁻¹ • F, f w ∂volume := fun q ↦ by
    rw [dirichletMeasure_def]
    have hdist : ∀ z : ℍ, dist z ((q.out * γ * q.out⁻¹) • z) =
        dist ((q.out : Γ)⁻¹ • z) (γ • ((q.out : Γ)⁻¹ • z)) := fun z ↦ by
      have h1 : (q.out * γ * q.out⁻¹) • z = q.out • (γ • ((q.out : Γ)⁻¹ • z)) := by
        simp [mul_smul]
      rw [h1, ← dist_smul (q.out : Γ)⁻¹ z, inv_smul_smul]
    have hcongr : (fun z : ℍ ↦ greenDiff s a (dist z ((e q).val • z))) =
        fun z : ℍ ↦ f ((q.out : Γ)⁻¹ • z) := funext fun z ↦ by
      change greenDiff s a (dist z ((q.out * γ * q.out⁻¹) • z)) =
        greenDiff s a (dist ((q.out : Γ)⁻¹ • z) (γ • ((q.out : Γ)⁻¹ • z)))
      rw [hdist z]
    rw [hcongr]
    have hsmul_img : (q.out : Γ)⁻¹ • F = (fun z : ℍ ↦ (q.out : Γ)⁻¹ • z) '' F := rfl
    rw [hsmul_img]
    exact ((measurePreserving_smul (q.out : Γ)⁻¹ (volume : Measure ℍ)).setIntegral_image_emb
      (MeasurableEquiv.smul (q.out : Γ)⁻¹).measurableEmbedding f F).symm
  simp_rw [hterm]
  -- Unfold via `H`-fundamental domain `U = ⋃ q : Γ ⧸ H, (q.out)⁻¹ • F` and compare with
  -- `σ • hyperbolicStrip ℓ₀`.
  have hfd_Γ : IsFundamentalDomain Γ F (volume : Measure ℍ) :=
    isFundamentalDomain_dirichletDomain_I Γ
  have hfd_U : IsFundamentalDomain H (⋃ q : Γ ⧸ H, (q.out : Γ)⁻¹ • F) (volume : Measure ℍ) :=
    hfd_Γ.subgroup_iUnion_out_inv_smul H
  obtain ⟨σ, hσ⟩ := exists_pos_conj_dilation_of_ne_one hγ₀_ne
  set ℓ₀ : ℝ := translationLength (γ₀ : PSL(2, ℝ))
  have hℓ₀_eq : ℓ₀ = P₀.length := (PrimitiveGeodesic.length_mkOfElement hγ₀).symm
  have hℓ₀_pos : 0 < ℓ₀ := translationLength_pos_of_ne_one hγ₀_ne
  have hfd_strip : IsFundamentalDomain H (σ • hyperbolicStrip ℓ₀) (volume : Measure ℍ) :=
    isFundamentalDomain_conj_hyperbolicStrip hℓ₀_pos hσ
  have hf_H_inv : ∀ (h : H) (z : ℍ), f (h • z) = f z := fun ⟨h, hh⟩ z ↦ by
    dsimp only [f]
    have hcomm : h * γ = γ * h := by
      have hc := (Subgroup.mem_centralizer_iff.1 (hcent.symm ▸ hh)) γ (mem_singleton γ)
      exact hc.symm
    change greenDiff s a (dist (h • z) (γ • (h • z))) = greenDiff s a (dist z (γ • z))
    rw [← mul_smul, ← hcomm, mul_smul, dist_smul]
  -- First compute `∫ w in σ • hyperbolicStrip ℓ₀, f w ∂volume`.
  set ℓ : ℝ := ((k + 1 : ℕ) : ℝ) * ℓ₀
  have hℓ_pos : 0 < ℓ := mul_pos (by positivity) hℓ₀_pos
  have hγ_conj : (γ : PSL(2, ℝ)) =
      σ * ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
    dsimp only [γ, ℓ]
    rw [Subgroup.coe_pow, hσ, conj_pow]
    have hpow := dilation_zpow_psl ℓ₀ ((k + 1 : ℕ) : ℤ)
    simp only [zpow_natCast, Int.cast_natCast] at hpow
    rw [hpow]
  have hstrip_int_eq : (∫ w in σ • hyperbolicStrip ℓ₀, f w ∂volume) =
      ∫ u in hyperbolicStrip ℓ₀,
        greenDiff s a
          (dist u (((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) • u))
        ∂volume := by
    have hsmul_img : σ • hyperbolicStrip ℓ₀ = (fun u : ℍ ↦ σ • u) '' hyperbolicStrip ℓ₀ := rfl
    rw [hsmul_img,
      (measurePreserving_smul σ (volume : Measure ℍ)).setIntegral_image_emb
        (MeasurableEquiv.smul σ).measurableEmbedding f (hyperbolicStrip ℓ₀)]
    refine setIntegral_congr_fun (measurableSet_hyperbolicStrip ℓ₀) fun u _ ↦ ?_
    dsimp only [f]
    change greenDiff s a (dist (σ • u) ((γ : PSL(2, ℝ)) • (σ • u))) = _
    rw [hγ_conj]
    have hsm : (σ * ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) •
        (σ • u) =
        σ • (((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) • u) := by
      rw [smul_smul, smul_smul]; congr 1; group
    rw [hsm, dist_smul]
  have hf_int_strip : IntegrableOn f (σ • hyperbolicStrip ℓ₀) volume := by
    have hsmul_img : σ • hyperbolicStrip ℓ₀ = (fun u : ℍ ↦ σ • u) '' hyperbolicStrip ℓ₀ := rfl
    rw [hsmul_img,
      (measurePreserving_smul σ (volume : Measure ℍ)).integrableOn_image
        (MeasurableEquiv.smul σ).measurableEmbedding]
    have hsub_int := (integrableOn_greenKernel_hyperbolicOrbital (ℓ₀ := ℓ₀) hs hℓ_pos).sub
      (integrableOn_greenKernel_hyperbolicOrbital (ℓ₀ := ℓ₀) ha hℓ_pos)
    refine hsub_int.congr_fun (fun u _ ↦ ?_) (measurableSet_hyperbolicStrip ℓ₀)
    dsimp only [f]
    have hpos :
        0 < dist u (((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) • u) := by
      rw [dist_comm, UpperHalfPlane.pslMk_smul]
      have hge := Matrix.SpecialLinearGroup.abs_le_dist_dilation_smul ℓ u
      rw [abs_of_pos hℓ_pos] at hge
      exact hℓ_pos.trans_le hge
    have hdist_eq : dist (σ • u) ((γ : PSL(2, ℝ)) • (σ • u)) =
        dist u (((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) • u) := by
      rw [hγ_conj]
      have hsm : (σ * ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) •
          (σ • u) =
          σ • (((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) • u) := by
        rw [smul_smul, smul_smul]; congr 1; group
      rw [hsm, dist_smul]
    change greenKernel s _ - greenKernel a _ =
      greenDiff s a (dist (σ • u) ((γ : PSL(2, ℝ)) • (σ • u)))
    rw [hdist_eq, greenDiff_of_ne_zero hpos.ne']
  -- Equate `∫_U f` with `∫_{σ • strip} f` and split `∫_U f` as `∑'_q ∫_{q.out⁻¹ • F} f`.
  have hf_int_U : IntegrableOn f (⋃ q : Γ ⧸ H, (q.out : Γ)⁻¹ • F) volume :=
    (hfd_U.integrableOn_iff hfd_strip hf_H_inv).2 hf_int_strip
  have hmeas_q : ∀ q : Γ ⧸ H, MeasurableSet ((q.out : Γ)⁻¹ • F) := fun q ↦ by
    have hsmul_img : (q.out : Γ)⁻¹ • F = (fun z : ℍ ↦ (q.out : Γ)⁻¹ • z) '' F := rfl
    rw [hsmul_img]
    exact (MeasurableEquiv.smul (q.out : Γ)⁻¹).measurableSet_image.2
      (isClosed_dirichletDomain Γ UpperHalfPlane.I).measurableSet
  have hdisj_q :
      Pairwise (Function.onFun (AEDisjoint (volume : Measure ℍ))
        (fun q : Γ ⧸ H ↦ (q.out : Γ)⁻¹ • F)) := by
    intro q₁ q₂ hne
    have hout_ne : (q₁.out : Γ)⁻¹ ≠ (q₂.out : Γ)⁻¹ := by
      intro h
      have h1 : q₁.out = q₂.out := inv_injective h
      exact hne (by rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, h1])
    exact hfd_Γ.aedisjoint hout_ne
  have htsum_eq_U : (∑' q : Γ ⧸ H, ∫ w in (q.out : Γ)⁻¹ • F, f w ∂volume) =
      ∫ w in ⋃ q : Γ ⧸ H, (q.out : Γ)⁻¹ • F, f w ∂volume :=
    (integral_iUnion_ae (fun q ↦ (hmeas_q q).nullMeasurableSet) hdisj_q hf_int_U).symm
  rw [htsum_eq_U, hfd_U.setIntegral_eq hfd_strip hf_H_inv, hstrip_int_eq,
    integral_greenDiff_hyperbolicOrbital hs ha hℓ₀_pos hℓ_pos]
  dsimp only [ℓ]
  rw [hℓ₀_eq]

private theorem summable_integral_greenDiff_dirichlet {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {s a : ℝ} (hs : 1 < s) (ha : 1 < a) :
    Summable fun δ : Γ ↦ ∫ z, greenDiff s a (dist z (δ • z)) ∂(dirichletMeasure Γ) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  set σ : ℝ := min s a
  have hσ : 1 < σ := lt_min hs ha
  obtain ⟨C, hC, hbound⟩ := exists_abs_greenDiff_exp_le hs0 ha0
  obtain ⟨R₀, hR₀⟩ := (isCompact_dirichletDomain_I Γ).isBounded.subset_closedBall UpperHalfPlane.I
  obtain ⟨M, _, hM⟩ := exists_tsum_exp_neg_mul_dist_le Γ hσ
  have hsum_orbit : Summable fun δ : Γ ↦
      Real.exp (-σ * dist UpperHalfPlane.I (δ • UpperHalfPlane.I)) :=
    (hM UpperHalfPlane.I UpperHalfPlane.I).1
  set K : ℝ := (dirichletMeasure Γ).real univ * C * Real.exp (2 * σ * R₀)
  refine (hsum_orbit.mul_left K).of_norm_bounded fun δ ↦ ?_
  have hle_pt : ∀ z ∈ dirichletDomain Γ UpperHalfPlane.I,
      ‖greenDiff s a (dist z (δ • z))‖ ≤
        C * Real.exp (2 * σ * R₀) *
          Real.exp (-σ * dist UpperHalfPlane.I (δ • UpperHalfPlane.I)) := by
    intro z hz
    have hzR : dist z UpperHalfPlane.I ≤ R₀ := Metric.mem_closedBall.1 (hR₀ hz)
    have hδzR : dist (δ • z) (δ • UpperHalfPlane.I) ≤ R₀ := by
      rwa [dist_smul]
    have htri : dist UpperHalfPlane.I (δ • UpperHalfPlane.I) ≤
        dist z (δ • z) + 2 * R₀ := by
      have h1 := dist_triangle UpperHalfPlane.I z (δ • UpperHalfPlane.I)
      have h2 := dist_triangle z (δ • z) (δ • UpperHalfPlane.I)
      have h3 := dist_comm UpperHalfPlane.I z
      linarith
    have hexp_le : Real.exp (-σ * dist z (δ • z)) ≤
        Real.exp (2 * σ * R₀) * Real.exp (-σ * dist UpperHalfPlane.I (δ • UpperHalfPlane.I)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc ‖greenDiff s a (dist z (δ • z))‖ = |greenDiff s a (dist z (δ • z))| := Real.norm_eq_abs _
      _ ≤ C * Real.exp (-σ * dist z (δ • z)) := hbound _ dist_nonneg
      _ ≤ C * (Real.exp (2 * σ * R₀) *
            Real.exp (-σ * dist UpperHalfPlane.I (δ • UpperHalfPlane.I))) :=
          mul_le_mul_of_nonneg_left hexp_le hC.le
      _ = C * Real.exp (2 * σ * R₀) *
            Real.exp (-σ * dist UpperHalfPlane.I (δ • UpperHalfPlane.I)) := by ring
  have hnorm_int : ‖∫ z, greenDiff s a (dist z (δ • z)) ∂(dirichletMeasure Γ)‖ ≤
      (dirichletMeasure Γ).real univ *
        (C * Real.exp (2 * σ * R₀) *
          Real.exp (-σ * dist UpperHalfPlane.I (δ • UpperHalfPlane.I))) := by
    have hae : ∀ᵐ z ∂(dirichletMeasure Γ),
        ‖greenDiff s a (dist z (δ • z))‖ ≤
          C * Real.exp (2 * σ * R₀) *
            Real.exp (-σ * dist UpperHalfPlane.I (δ • UpperHalfPlane.I)) := by
      rw [dirichletMeasure_def]
      filter_upwards [ae_restrict_mem (isClosed_dirichletDomain Γ UpperHalfPlane.I).measurableSet]
        with z hz
      exact hle_pt z hz
    have h := norm_integral_le_of_norm_le_const hae
    rw [mul_comm] at h
    simpa only [Measure.real_def] using h
  calc ‖∫ z, greenDiff s a (dist z (δ • z)) ∂(dirichletMeasure Γ)‖
      ≤ (dirichletMeasure Γ).real univ *
          (C * Real.exp (2 * σ * R₀) *
            Real.exp (-σ * dist UpperHalfPlane.I (δ • UpperHalfPlane.I))) := hnorm_int
    _ = K * Real.exp (-σ * dist UpperHalfPlane.I (δ • UpperHalfPlane.I)) := by dsimp only [K]; ring

/-! ### 3. Selberg Resolvent Trace Formula on `(1, ∞)` -/

private theorem selberg_resolvent_trace_formula_lt (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (spec : AutomorphicSpectrum Γ)
    {s a : ℝ} (hs : 1 < s) (ha : 1 < a) (hsa : s < a) :
    (2 * s - 1)⁻¹ * (logDeriv (selbergEulerProduct Γ) (s : ℂ)).re -
        (2 * a - 1)⁻¹ * (logDeriv (selbergEulerProduct Γ) (a : ℂ)).re =
      (2 * (Fuchsian.surfaceGenus Γ : ℝ) - 2) * (Real.digamma s - Real.digamma a) +
        ∑' i, ((spec.eigenvalue i + s * (s - 1))⁻¹ - (spec.eigenvalue i + a * (a - 1))⁻¹) := by
  have hparseval := spec.tsum_resolvent_diff_eq hs ha hsa
  set F : Γ → ℝ := fun δ ↦ ∫ z, greenDiff s a (dist z (δ • z)) ∂(dirichletMeasure Γ)
  have hF_sum : Summable F := summable_integral_greenDiff_dirichlet hs ha
  -- Split `∑' δ : Γ, F δ = F 1 + ∑' δ : {δ : Γ // δ ≠ 1}, F δ.val`.
  have hsplit1 : (∑' δ : Γ, F δ) = F 1 + ∑' δ : {δ : Γ // δ ≠ 1}, F δ.val := by
    have hs1 : Summable (F ∘ (↑) : ({1} : Set Γ) → ℝ) := hF_sum.subtype _
    have hs2 : Summable (F ∘ (↑) : ↑({1} : Set Γ)ᶜ → ℝ) := hF_sum.subtype _
    have hadd := hs1.tsum_add_tsum_compl hs2
    rw [← hadd]
    congr 1
    exact tsum_singleton (1 : Γ) F
  -- Compute the identity term `F 1 = (2g - 2) * (Real.digamma a - Real.digamma s)`.
  have hF1 : F 1 = (2 * (Fuchsian.surfaceGenus Γ : ℝ) - 2) * (Real.digamma a - Real.digamma s) := by
    dsimp only [F]
    have hcongr : (fun z : ℍ ↦ greenDiff s a (dist z ((1 : Γ) • z))) =
        fun _ ↦ (Real.digamma a - Real.digamma s) / (2 * Real.pi) := funext fun z ↦ by
      simp [one_smul, dist_self, greenDiff_zero]
    rw [hcongr, integral_const, smul_eq_mul]
    have hvol : (dirichletMeasure Γ).real univ =
        4 * Real.pi * ((Fuchsian.surfaceGenus Γ : ℝ) - 1) := by
      rw [Measure.real_def, dirichletMeasure_def, Measure.restrict_apply_univ,
        volume_dirichletDomain_eq_covolume, covolume_eq_four_pi_mul_surfaceGenus_sub_one,
        ENNReal.toReal_ofReal]
      have hg2 : (2 : ℝ) ≤ (Fuchsian.surfaceGenus Γ : ℝ) := by
        exact_mod_cast two_le_surfaceGenus_of_isCocompactTorsionFree Γ
      nlinarith [Real.pi_pos]
    rw [hvol]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  -- Partition `{δ : Γ // δ ≠ 1}` by conjugacy class and reindex by `PrimitiveGeodesic Γ × ℕ`.
  have hF_ne_sum : Summable fun δ : {δ : Γ // δ ≠ 1} ↦ F δ.val :=
    hF_sum.subtype _
  let e_sig : (Σ c : {c : ConjClasses Γ // c ≠ 1},
      {δ : Γ // ConjClasses.mk δ = c.val}) ≃ {δ : Γ // δ ≠ 1} :=
    { toFun := fun ⟨c, ⟨δ, hδ⟩⟩ ↦ ⟨δ, fun h1 ↦ c.property (by rw [← hδ, h1]; rfl)⟩
      invFun := fun ⟨δ, hδ⟩ ↦ ⟨⟨ConjClasses.mk δ, fun h1 ↦ hδ (by
        have h1' : ConjClasses.mk δ = ConjClasses.mk (1 : Γ) := h1
        have hconj : IsConj (1 : Γ) δ := ConjClasses.mk_eq_mk_iff_isConj.1 h1'.symm
        obtain ⟨u, hu⟩ := isConj_iff.1 hconj
        simpa using hu.symm)⟩, ⟨δ, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨c, hc⟩, ⟨δ, hδ⟩⟩
        dsimp only at hδ ⊢
        subst hδ
        rfl
      right_inv := fun ⟨δ, hδ⟩ ↦ rfl }
  have hsum_sig : Summable fun x : Σ c : {c : ConjClasses Γ // c ≠ 1},
      {δ : Γ // ConjClasses.mk δ = c.val} ↦ F (e_sig x).val :=
    (e_sig.summable_iff).2 hF_ne_sum
  have hpart : (∑' δ : {δ : Γ // δ ≠ 1}, F δ.val) =
      ∑' pk : PrimitiveGeodesic Γ × ℕ,
        ∑' δ : {δ : Γ // ConjClasses.mk δ =
          ((conjClassEquivPrimitiveGeodesicNat Γ).symm pk : ConjClasses Γ)},
          F δ.val := by
    rw [← e_sig.tsum_eq,
      hsum_sig.tsum_sigma' (fun c ↦ hsum_sig.comp_injective sigma_mk_injective)]
    exact ((conjClassEquivPrimitiveGeodesicNat Γ).symm.tsum_eq _).symm
  -- Evaluate each conjugacy class sum and split the difference.
  have hclass_sum : (∑' pk : PrimitiveGeodesic Γ × ℕ,
      ∑' δ : {δ : Γ // ConjClasses.mk δ =
        ((conjClassEquivPrimitiveGeodesicNat Γ).symm pk : ConjClasses Γ)},
        F δ.val) =
      (2 * s - 1)⁻¹ * (logDeriv (selbergEulerProduct Γ) (s : ℂ)).re -
        (2 * a - 1)⁻¹ * (logDeriv (selbergEulerProduct Γ) (a : ℂ)).re := by
    have hcongr : (fun pk : PrimitiveGeodesic Γ × ℕ ↦
        ∑' δ : {δ : Γ // ConjClasses.mk δ =
          ((conjClassEquivPrimitiveGeodesicNat Γ).symm pk : ConjClasses Γ)}, F δ.val) =
        fun pk : PrimitiveGeodesic Γ × ℕ ↦
          (2 * s - 1)⁻¹ *
            (pk.1.length / (2 * Real.sinh (((pk.2 + 1 : ℕ) : ℝ) * pk.1.length / 2)) *
              Real.exp (-(s - 1 / 2) * (((pk.2 + 1 : ℕ) : ℝ) * pk.1.length))) -
          (2 * a - 1)⁻¹ *
            (pk.1.length / (2 * Real.sinh (((pk.2 + 1 : ℕ) : ℝ) * pk.1.length / 2)) *
              Real.exp (-(a - 1 / 2) * (((pk.2 + 1 : ℕ) : ℝ) * pk.1.length))) := by
      funext ⟨P, k⟩
      rw [unfolding_conjugacy_class hs ha P k]
      ring
    rw [hcongr,
      Summable.tsum_sub
        ((summable_norm_selbergLogDerivTerm (Γ := Γ) hs).mul_left _)
        ((summable_norm_selbergLogDerivTerm (Γ := Γ) ha).mul_left _),
      tsum_mul_left, tsum_mul_left]
    rw [logDeriv_selbergEulerProduct_ofReal Γ hs, logDeriv_selbergEulerProduct_ofReal Γ ha,
      Complex.ofReal_re, Complex.ofReal_re]
  rw [hparseval, hsplit1, hF1, hpart, hclass_sum]
  ring

/-- **Selberg resolvent trace formula on `(1, ∞)`.**
For every cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`, every spectral decomposition
`spec : AutomorphicSpectrum Γ`, and every real `s > 1`:
`(2s - 1)⁻¹ (Z_Γ'/Z_Γ)(s) - 3⁻¹ (Z_Γ'/Z_Γ)(2) = (2g - 2)(ψ(s) - ψ(2))`
`+ ∑_i ((λ_i + s(s-1))⁻¹ - (λ_i + 2)⁻¹)`. -/
theorem selberg_resolvent_trace_formula (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) {s : ℝ} (hs : 1 < s) :
    (2 * s - 1)⁻¹ * (logDeriv (selbergEulerProduct Γ) (s : ℂ)).re -
        (3 : ℝ)⁻¹ * (logDeriv (selbergEulerProduct Γ) (2 : ℂ)).re =
      (2 * (Fuchsian.surfaceGenus Γ : ℝ) - 2) * (Real.digamma s - Real.digamma 2) +
        ∑' i, ((spec.eigenvalue i + s * (s - 1))⁻¹ - (spec.eigenvalue i + 2)⁻¹) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rcases lt_trichotomy s 2 with hlt | rfl | hgt
  · have h := selberg_resolvent_trace_formula_lt Γ spec hs h2 hlt
    norm_num at h ⊢
    exact h
  · norm_num
  · have h := selberg_resolvent_trace_formula_lt Γ spec h2 hs hgt
    have hneg : (∑' i, ((spec.eigenvalue i + s * (s - 1))⁻¹ - (spec.eigenvalue i + 2)⁻¹)) =
        -(∑' i, ((spec.eigenvalue i + 2)⁻¹ - (spec.eigenvalue i + s * (s - 1))⁻¹)) := by
      rw [← tsum_neg]
      refine tsum_congr fun i ↦ by ring
    rw [hneg]
    norm_num at h ⊢
    linarith

end PaperLib.NumberTheory.SelbergZeta

