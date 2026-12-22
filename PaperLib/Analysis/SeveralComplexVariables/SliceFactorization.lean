module

public import PaperLib.Analysis.SeveralComplexVariables.BorelUnitSum
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.Complex.FiniteOrder

import PaperLib.Analysis.SeveralComplexVariables.LinePolynomiality
import PaperLib.Analysis.SeveralComplexVariables.PolydiscDivision
import PaperLib.Analysis.SeveralComplexVariables.SliceRootBounds
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.GrowthOrder.Exponential
import TauCeti.Data.Nat.Factorial.SuperFactorial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.Polynomial.PrescribedPowerSums

/-!
# Polynomial-Exponential Slice Factorization for Multivariate Entire Functions

This module proves that when two entire functions `u, v : (Fin n → ℂ) → ℂ` of finite growth order
along lines through the origin satisfy `u z * v z = MvPolynomial.eval z Q` for a multivariate
polynomial `Q` with `MvPolynomial.eval 0 Q ≠ 0`, the normalized polynomial factors `a_z` of the
one-dimensional slice factorizations `u (t • z) = (a_z z).eval t * exp ((p_z z).eval t)` have
coefficients `(a_z z).coeff k` that extend globally to multivariate polynomials
`C_k : MvPolynomial (Fin n) ℂ`.

## Main declarations

* `Complex.exists_slice_polynomial_factor_of_mul_eq_poly`: extracts the normalized line-slice
  polynomial factor `a_z` and a multivariate polynomial `Q₁ : MvPolynomial (Fin n) ℂ` satisfying
  `MvPolynomial.eval z Q₁ = (a_z z).eval 1` for all `z : Fin n → ℂ`.

## References

* Molla Basir Ahamed, Sanju Mandal, *Characterization of solutions of refined Fermat-type
  functional equations in $ \mathbb{C}^n $*, arXiv:2307.05549 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Asymptotics Bornology Topology Metric Set

namespace Complex

section SliceFactorization

private lemma multiset_esymm_card (s : Multiset ℂ) : s.esymm s.card = s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.esymm_cons,
      Multiset.esymm_of_card_lt (Nat.lt_succ_self _), ih, Multiset.prod_cons, zero_add]

/-- Given entire functions `u, v : (Fin n → ℂ) → ℂ` with `u * v = MvPolynomial.eval · Q`,
`MvPolynomial.eval 0 Q ≠ 0`, a uniform line order bound on `u`, and one-dimensional
polynomial-exponential factorizations along every complex line `t ↦ t • z`, constructs normalized
slice factors `a_z, b_z, p_z` (`a_z z 0 = 1`) and a multivariate polynomial `Q₁` satisfying
`MvPolynomial.eval z Q₁ = (a_z z).eval 1` for every `z : Fin n → ℂ`. -/
theorem exists_slice_polynomial_factor_of_mul_eq_poly {n : ℕ} {u v : (Fin n → ℂ) → ℂ}
    (hu : Differentiable ℂ u)
    {Au : ℝ} (hAu_line : ∀ z : Fin n → ℂ, TauCeti.OrderLE (fun t : ℂ ↦ u (t • z)) Au)
    {Q : MvPolynomial (Fin n) ℂ} (hQ0 : MvPolynomial.eval 0 Q ≠ 0)
    (huv : ∀ z, u z * v z = MvPolynomial.eval z Q)
    (hslice_univ : ∀ z : Fin n → ℂ, ∃ (a₀ b₀ p₀ : Polynomial ℂ),
      a₀ * b₀ = MvPolynomial.mvToLine 0 z Q ∧
      (∀ t : ℂ, u (t • z) = a₀.eval t * Complex.exp (p₀.eval t)) ∧
      (∀ t : ℂ, v (t • z) = b₀.eval t * Complex.exp (-p₀.eval t))) :
    ∃ (Q₁ : MvPolynomial (Fin n) ℂ) (a_z b_z p_z : (Fin n → ℂ) → Polynomial ℂ),
      (∀ z, a_z z * b_z z = MvPolynomial.mvToLine 0 z Q) ∧
      (∀ z, (a_z z).eval 0 = 1) ∧
      (∀ z, (a_z z).natDegree ≤ Q.totalDegree) ∧
      (∀ z, MvPolynomial.eval z Q₁ = (a_z z).eval 1) ∧
      (∀ z t, u (t • z) = (a_z z).eval t * Complex.exp ((p_z z).eval t)) ∧
      (∀ z t, v (t • z) = (b_z z).eval t * Complex.exp (-((p_z z).eval t))) ∧
      (∃ B_r : ℝ, 1 ≤ B_r ∧ ∀ (z : Fin n → ℂ) (α : ℂ),
        (MvPolynomial.mvToLine 0 z Q).eval α = 0 →
          ‖α⁻¹‖ ≤ B_r * (1 + ‖z‖) ^ Q.totalDegree) ∧
      Continuous (fun p : (Fin n → ℂ) × ℂ ↦ (a_z p.1).eval p.2) := by
  classical
  have hu0 : u 0 ≠ 0 := left_ne_zero_of_mul (by rw [huv 0]; exact hQ0)
  let M : ℕ := ⌊Au⌋₊ + 1
  let D : ℕ := Q.totalDegree
  -- Normalize univariate slice factors so `a_z z 0 = 1`.
  have hslice_raw : ∀ z : Fin n → ℂ, ∃ (a b p : Polynomial ℂ),
      a * b = MvPolynomial.mvToLine 0 z Q ∧ a.eval 0 = 1 ∧ a.natDegree ≤ D ∧ p.natDegree ≤ M ∧
      (∀ t : ℂ, u (t • z) = a.eval t * Complex.exp (p.eval t)) ∧
      (∀ t : ℂ, v (t • z) = b.eval t * Complex.exp (-p.eval t)) := by
    intro z
    let q_z : Polynomial ℂ := MvPolynomial.mvToLine 0 z Q
    have hqz_eval : ∀ t : ℂ, q_z.eval t = MvPolynomial.eval (t • z) Q := fun t ↦ by
      simp [q_z, MvPolynomial.eval_mvToLine]
    have hqz0 : q_z.eval 0 ≠ 0 := by simpa [hqz_eval 0] using hQ0
    obtain ⟨a₀, b₀, p₀, hab₀, hu₀, hv₀⟩ := hslice_univ z
    have ha₀0 : a₀.eval 0 ≠ 0 := by
      have h0 := congrArg (Polynomial.eval 0) hab₀; rw [Polynomial.eval_mul] at h0
      exact left_ne_zero_of_mul (h0.symm ▸ hqz0)
    let a : Polynomial ℂ := Polynomial.C (a₀.eval 0)⁻¹ * a₀
    let b : Polynomial ℂ := Polynomial.C (a₀.eval 0) * b₀
    let p₁ : Polynomial ℂ := p₀ + Polynomial.C (Complex.log (a₀.eval 0))
    have ha_ne : a ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero ha₀0))
      (fun h ↦ by simp [h] at ha₀0)
    have hb_ne : b ≠ 0 := fun h ↦ by
      have h0 := congrArg (Polynomial.eval 0) hab₀; rw [Polynomial.eval_mul] at h0
      have hb₀0 : b₀.eval 0 ≠ 0 := right_ne_zero_of_mul (h0.symm ▸ hqz0)
      have hb0 := congrArg (Polynomial.eval 0) h; simp [b, ha₀0, hb₀0] at hb0
    have hab : a * b = q_z := by
      calc a * b = Polynomial.C ((a₀.eval 0)⁻¹ * a₀.eval 0) * (a₀ * b₀) := by simp [a, b]; ring
        _ = q_z := by rw [inv_mul_cancel₀ ha₀0, map_one, one_mul, hab₀]
    have ha_deg : a.natDegree ≤ D := by
      have hdeg : q_z.natDegree = a.natDegree + b.natDegree :=
        hab ▸ Polynomial.natDegree_mul ha_ne hb_ne
      exact (Nat.le_add_right _ _).trans (hdeg ▸ natDegree_mvToLine_zero_le z Q)
    have ha_exp : ∀ t : ℂ, a.eval t * Complex.exp (p₁.eval t) = u (t • z) := fun t ↦ by
      simp only [a, p₁, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Complex.exp_add, Complex.exp_log ha₀0]
      calc (a₀.eval 0)⁻¹ * a₀.eval t * (Complex.exp (p₀.eval t) * a₀.eval 0)
          = a₀.eval t * Complex.exp (p₀.eval t) := by field_simp [ha₀0]
        _ = u (t • z) := (hu₀ t).symm
    have hord_exp : TauCeti.OrderLE (fun t : ℂ ↦ Complex.exp (p₁.eval t)) Au := by
      have h1a : (fun _ : ℂ ↦ (1 : ℂ)) =O[cobounded ℂ] a.eval := by
        simpa using Polynomial.isBigO_cobounded_of_degree_le
          (P := (1 : Polynomial ℂ)) (Q := a)
          (by simpa using Polynomial.zero_le_degree_iff.mpr ha_ne)
      rw [TauCeti.orderLE_def]
      intro A' hA'
      have hline : (fun t : ℂ ↦ a.eval t * Complex.exp (p₁.eval t)) =O[cobounded ℂ]
          fun t : ℂ ↦ Real.exp (‖t‖ ^ A') := by
        simpa [ha_exp] using hAu_line z |>.isBigO hA'
      simpa using (h1a.mul (isBigO_refl _ (cobounded ℂ))).trans hline
    obtain ⟨p, hpdeg, hp_eq⟩ :=
      hord_exp.exists_eq_polynomial_eval_of_cexp p₁.differentiable
    refine ⟨a, b, p, hab, by simp [a, inv_mul_cancel₀ ha₀0], ha_deg,
      hpdeg.trans (Nat.le_succ _),
      fun t ↦ by rw [← congrFun hp_eq t, ha_exp t], fun t ↦ ?_⟩
    rw [← congrFun hp_eq t]
    simp only [b, p₁, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      neg_add, Complex.exp_add, Complex.exp_neg, Complex.exp_log ha₀0]; symm
    calc a₀.eval 0 * b₀.eval t * ((Complex.exp (p₀.eval t))⁻¹ * (a₀.eval 0)⁻¹)
        = b₀.eval t * Complex.exp (-p₀.eval t) := by rw [Complex.exp_neg]; field_simp [ha₀0]
      _ = v (t • z) := (hv₀ t).symm
  choose a_z b_z p_z hab_z ha0_z hadeg_z hpdeg_z hu_z hv_z using hslice_raw
  -- Taylor coefficients of logarithmic derivative at `0` are polynomials.
  let logDerivCoeff : ℕ → (Fin n → ℂ) → ℂ := fun m z ↦
    (iteratedDeriv m (fun t : ℂ ↦ deriv (fun s : ℂ ↦ u (s • z)) t / u (t • z)) 0) /
      (m.factorial : ℂ)
  have hlog_poly : ∀ m : ℕ, ∃ L_m : MvPolynomial (Fin n) ℂ,
      ∀ z, logDerivCoeff m z = MvPolynomial.eval z L_m := by
    intro m
    refine exists_mvPolynomial_eval_of_homog (m := m + 1) ?_ fun s z ↦ ?_
    · intro z₀
      obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp
        (isOpen_ne.preimage (hu.continuous.comp (continuous_fst.smul continuous_snd)))
        ((0 : ℂ), z₀) (by simpa using hu0)
      let r : ℝ := ε / 2
      have hr : 0 < r := half_pos hε
      have hne_cyl : ∀ (t : ℂ) (z : Fin n → ℂ),
          t ∈ closedBall (0 : ℂ) r → z ∈ ball z₀ r → u (t • z) ≠ 0 := by
        intro t z ht hz
        refine hεball (a := (t, z)) ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
        rw [mem_closedBall, dist_zero_right] at ht
        exact ⟨ht.trans_lt (half_lt_self hε), (Metric.mem_ball.mp hz).trans (half_lt_self hε)⟩
      have hderiv_eq : ∀ (z : Fin n → ℂ) (t : ℂ),
          deriv (fun s : ℂ ↦ u (s • z)) t = fderiv ℂ u (t • z) z := fun z t ↦ by
        have hd1 : HasDerivAt (fun s : ℂ ↦ s • z) z t := by
          simpa using (hasDerivAt_id t).smul_const z
        exact ((hu (t • z)).hasFDerivAt.comp_hasDerivAt t hd1).deriv
      have hana_int := analyticAt_circleIntegral_zpow_logDeriv hu hr
        (fun ζ hζ ↦ hne_cyl ζ z₀ (sphere_subset_closedBall hζ) (mem_ball_self hr)) (m + 1)
      have hsc : AnalyticAt ℂ
          (fun z : Fin n → ℂ ↦
            (2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ ζ in C(0, r), ζ ^ (-((m + 1 : ℕ) : ℤ)) *
                (fderiv ℂ u (ζ • z) z / u (ζ • z))) z₀ := by
        have hsc0 := hana_int.const_smul (c := (2 * Real.pi * Complex.I : ℂ)⁻¹)
        simpa only [Pi.smul_def, smul_eq_mul] using hsc0
      refine (hsc.congr ?_).differentiableAt
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
      have hslice_diff : DifferentiableOn ℂ
          (fun t : ℂ ↦ deriv (fun s : ℂ ↦ u (s • z)) t / u (t • z)) (closedBall 0 r) := by
        intro t ht
        have hline_u : Differentiable ℂ (fun s : ℂ ↦ u (s • z)) :=
          hu.comp (differentiable_id.smul_const z)
        exact DifferentiableAt.div (hline_u.deriv.differentiableAt)
          (hline_u.differentiableAt) (hne_cyl t z ht hz) |>.differentiableWithinAt
      have hci := hslice_diff.circleIntegral_one_div_sub_center_pow_smul hr m
      simp only [sub_zero, one_div, smul_eq_mul, ← zpow_natCast, ← zpow_neg] at hci
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      dsimp only [logDerivCoeff]
      simp_rw [← hderiv_eq z]
      rw [hci]
      field_simp [h2piI, hfac]
    · dsimp only [logDerivCoeff]
      let g : ℂ → ℂ := fun t ↦ deriv (fun r : ℂ ↦ u (r • z)) t / u (t • z)
      have heq_f : (fun t : ℂ ↦ deriv (fun r : ℂ ↦ u (r • (s • z))) t / u (t • (s • z))) =
          fun t : ℂ ↦ s * g (s * t) := by
        ext t
        have hcomp : (fun r : ℂ ↦ u (r • (s • z))) =
            (fun r : ℂ ↦ u (r • z)) ∘ (fun r : ℂ ↦ s * r) := by
          ext r; dsimp; rw [← mul_smul, mul_comm r s, mul_smul]
        have hdiff_line : Differentiable ℂ (fun r : ℂ ↦ u (r • z)) :=
          hu.comp (differentiable_id.smul_const z)
        have hderiv : deriv (fun r : ℂ ↦ u (r • (s • z))) t =
            s * deriv (fun r : ℂ ↦ u (r • z)) (s * t) := by
          rw [hcomp]
          have hd := (hdiff_line.differentiableAt (x := s * t)).hasDerivAt.comp t
            ((hasDerivAt_id t).const_mul s)
          simpa [mul_comm] using hd.deriv
        dsimp only [g]
        rw [hderiv, ← mul_smul, mul_comm t s, mul_smul]
        ring
      have hiter_scale : ∀ (k : ℕ) (φ : ℂ → ℂ),
          (∀ j : ℕ, j ≤ k → DifferentiableAt ℂ (iteratedDeriv j φ) 0) →
          iteratedDeriv k (fun t : ℂ ↦ φ (s * t)) 0 = s ^ k * iteratedDeriv k φ 0 := by
        intro k
        induction k with
        | zero => intro φ _; simp
        | succ k ih =>
          intro φ hφ
          have hstep : ∀ (j : ℕ) (f : ℂ → ℂ),
              (∀ l : ℕ, l ≤ j + 1 → DifferentiableAt ℂ (iteratedDeriv l f) 0) →
              iteratedDeriv (j + 1) (fun t : ℂ ↦ f (s * t)) 0 =
                s ^ (j + 1) * iteratedDeriv (j + 1) f 0 := by
            intro j
            induction j with
            | zero =>
              intro f hf
              simp only [zero_add, iteratedDeriv_one, pow_one]
              have hf0 : DifferentiableAt ℂ f (s * 0) := by simpa using hf 0 (Nat.zero_le 1)
              have hd := hf0.hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul s)
              simpa [Function.comp_def, mul_comm] using hd.deriv
            | succ j ihj =>
              intro f hf
              have hf' : ∀ l : ℕ, l ≤ j + 1 → DifferentiableAt ℂ (iteratedDeriv l (deriv f)) 0 := by
                intro l hl
                have h := hf (l + 1) (Nat.succ_le_succ hl)
                rwa [iteratedDeriv_succ'] at h
              have hfun : (deriv fun t : ℂ ↦ f (s * t)) =
                  fun t : ℂ ↦ s * deriv f (s * t) := by
                ext t
                by_cases hdt : DifferentiableAt ℂ f (s * t)
                · have hd := hdt.hasDerivAt.comp t ((hasDerivAt_id t).const_mul s)
                  simpa [Function.comp_def, mul_comm] using hd.deriv
                · by_cases hs0 : s = 0
                  · subst hs0; simp [deriv_const]
                  · have hndt : ¬DifferentiableAt ℂ (fun r : ℂ ↦ f (s * r)) t := by
                      intro hd_comp
                      have hst : s⁻¹ * (s * t) = t := by field_simp [hs0]
                      have hd2 := (hst ▸ hd_comp.hasDerivAt).comp (s * t)
                        ((hasDerivAt_id (s * t)).const_mul s⁻¹)
                      have hcomp2 : ((fun r : ℂ ↦ f (s * r)) ∘ fun r : ℂ ↦ s⁻¹ * r) = f := by
                        ext r; dsimp; rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
                      rw [hcomp2] at hd2
                      exact hdt hd2.differentiableAt
                    rw [deriv_zero_of_not_differentiableAt hdt,
                      deriv_zero_of_not_differentiableAt hndt, mul_zero]
              rw [iteratedDeriv_succ', hfun, iteratedDeriv_const_mul_field, ihj (deriv f) hf',
                ← iteratedDeriv_succ', pow_succ']
              ring
          exact hstep k φ hφ
      have hnear0_g : ∃ ρ > 0, ∀ t ∈ ball (0 : ℂ) ρ, u (t • z) ≠ 0 := by
        have hcont : Continuous (fun t : ℂ ↦ u (t • z)) :=
          hu.continuous.comp (continuous_id.smul continuous_const)
        obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp
          (isOpen_ne.preimage hcont) 0 (by simpa using hu0)
        exact ⟨ρ, hρ, fun t ht ↦ hball ht⟩
      obtain ⟨ρ_g, hρ_g, hρu_g⟩ := hnear0_g
      have hg_diff_on : DifferentiableOn ℂ g (ball 0 ρ_g) := by
        intro t ht
        have hline_u : Differentiable ℂ (fun r : ℂ ↦ u (r • z)) :=
          hu.comp (differentiable_id.smul_const z)
        exact (hline_u.deriv.differentiableAt.div hline_u.differentiableAt
          (hρu_g t ht)).differentiableWithinAt
      have hg_iter_diff : ∀ j : ℕ, DifferentiableOn ℂ (iteratedDeriv j g) (ball 0 ρ_g) := by
        intro j
        induction j with
        | zero => simpa using hg_diff_on
        | succ j ih =>
          rw [iteratedDeriv_succ]
          exact ih.deriv isOpen_ball
      have hden_eq : iteratedDeriv m (fun t : ℂ ↦ deriv (fun s : ℂ ↦ u (s • z)) t / u (t • z)) 0 =
          iteratedDeriv m g 0 := rfl
      rw [heq_f, iteratedDeriv_const_mul_field,
        hiter_scale m g (fun j _ ↦
          (hg_iter_diff j 0 (mem_ball_self hρ_g)).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self hρ_g))),
        hden_eq, pow_succ']
      ring
  choose L_m hL_m using hlog_poly
  -- For `m ≥ M`, `logDerivCoeff m z` equals negative `(m + 1)`-th reciprocal root power sum.
  have hlog_eq_psum : ∀ (z : Fin n → ℂ) (m : ℕ), M ≤ m →
      logDerivCoeff m z = -(((a_z z).roots.map (fun α ↦ α⁻¹)).map (· ^ (m + 1))).sum := by
    intro z m hmM
    have hnear0 : ∃ ρ > 0, (∀ t ∈ closedBall (0 : ℂ) ρ, u (t • z) ≠ 0) ∧
        (∀ α ∈ (a_z z).roots, α ∉ closedBall (0 : ℂ) ρ) := by
      have hu_z_cont : Continuous (fun t : ℂ ↦ u (t • z)) :=
        hu.continuous.comp (continuous_id.smul continuous_const)
      obtain ⟨ρ₁, hρ₁, hball₁⟩ :=
        Metric.isOpen_iff.mp (isOpen_ne.preimage hu_z_cont) 0 (by simpa using hu0)
      refine ⟨ρ₁ / 2, half_pos hρ₁, fun t ht ↦ hball₁ ?_, fun α hα hmem ↦ ?_⟩
      · rw [mem_closedBall, dist_zero_right] at ht; rw [Metric.mem_ball, dist_zero_right]
        exact ht.trans_lt (half_lt_self hρ₁)
      · have haz : (a_z z).eval α = 0 := by
          have ha_ne : a_z z ≠ 0 := fun h ↦ by have := ha0_z z; simp [h] at this
          exact (Polynomial.mem_roots ha_ne).mp hα
        have huz : u (α • z) = 0 := by rw [hu_z z α, haz, zero_mul]
        exact hball₁ ((closedBall_subset_ball (half_lt_self hρ₁)) hmem) huz
    obtain ⟨ρ, hρ, hρu, hρroots⟩ := hnear0
    have hslice_diff : DifferentiableOn ℂ
        (fun t : ℂ ↦ deriv (fun s : ℂ ↦ u (s • z)) t / u (t • z)) (closedBall 0 ρ) := by
      intro t ht
      have hline_u : Differentiable ℂ (fun s : ℂ ↦ u (s • z)) :=
        hu.comp (differentiable_id.smul_const z)
      exact DifferentiableAt.div (hline_u.deriv.differentiableAt)
        (hline_u.differentiableAt) (hρu t ht) |>.differentiableWithinAt
    have hlog_expr : ∀ t ∈ closedBall (0 : ℂ) ρ,
        deriv (fun s : ℂ ↦ u (s • z)) t / u (t • z) =
          ((a_z z).roots.map (fun α : ℂ ↦ (t - α)⁻¹)).sum + (p_z z).derivative.eval t := fun t ht ↦
      logDeriv_poly_mul_cexp (ha0_z z) (hu_z z)
        (fun h ↦ hρu t ht (by rw [hu_z z t, h, zero_mul]))
        (fun α hα h_eq ↦ hρroots α hα (h_eq ▸ ht))
    have hci := hslice_diff.circleIntegral_one_div_sub_center_pow_smul hρ m
    simp only [sub_zero, one_div, smul_eq_mul, ← zpow_natCast, ← zpow_neg] at hci
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hlog_ci : logDerivCoeff m z = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(0, ρ), ζ ^ (-((m + 1 : ℕ) : ℤ)) *
          (deriv (fun s : ℂ ↦ u (s • z)) ζ / u (ζ • z)) := by
      dsimp only [logDerivCoeff]
      rw [hci]
      field_simp [h2piI, hfac]
    rw [hlog_ci]
    have hcongr : EqOn (fun ζ : ℂ ↦ ζ ^ (-((m + 1 : ℕ) : ℤ)) *
          (deriv (fun s : ℂ ↦ u (s • z)) ζ / u (ζ • z)))
        (fun ζ : ℂ ↦ ((a_z z).roots.map (fun α : ℂ ↦ ζ ^ (-((m + 1 : ℕ) : ℤ)) * (ζ - α)⁻¹)).sum +
          ζ ^ (-((m + 1 : ℕ) : ℤ)) * (p_z z).derivative.eval ζ)
        (sphere 0 ρ) := fun ζ hζ ↦ by
      dsimp only
      rw [hlog_expr ζ (sphere_subset_closedBall hζ), mul_add, Multiset.sum_map_mul_left]
    rw [circleIntegral.integral_congr hρ.le hcongr]
    obtain ⟨hci_sum, hint_sum⟩ :=
      circleIntegral_zpow_multiset_sub_inv hρ (a_z z).roots hρroots (m + 1) (by omega)
    have hci_p : CircleIntegrable
        (fun ζ : ℂ ↦ ζ ^ (-((m + 1 : ℕ) : ℤ)) * (p_z z).derivative.eval ζ) 0 ρ :=
      ((ContinuousOn.zpow₀ continuousOn_id _ fun ζ hζ ↦ Or.inl (by
        rw [Metric.mem_sphere, dist_zero_right] at hζ
        exact norm_ne_zero_iff.mp (hζ ▸ hρ.ne'))).mul
        (p_z z).derivative.continuous.continuousOn).circleIntegrable hρ.le
    have hpderiv_deg : (p_z z).derivative.natDegree + 1 < m + 1 := by
      have hd1 : (p_z z).derivative.natDegree ≤ (p_z z).natDegree - 1 :=
        Polynomial.natDegree_derivative_le (p_z z)
      have hd2 : (p_z z).natDegree ≤ M := hpdeg_z z
      omega
    rw [circleIntegral.integral_add hci_sum hci_p,
      circleIntegral_zpow_poly_eq_zero hρ _ (m + 1) hpderiv_deg, add_zero, hint_sum,
      Multiset.map_map]
    rfl
  -- Construct `E_dmax` detecting maximal degree `d_max` of `a_z z`.
  let degSet : Set ℕ := Set.range fun z : Fin n → ℂ ↦ (a_z z).natDegree
  have hdeg_bdd : BddAbove degSet := ⟨D, by rintro _ ⟨z, rfl⟩; exact hadeg_z z⟩
  have hdeg_ne : degSet.Nonempty := ⟨(a_z 0).natDegree, 0, rfl⟩
  let d_max : ℕ := sSup degSet
  have hd_max_mem : d_max ∈ degSet := Nat.sSup_mem hdeg_ne hdeg_bdd
  have hd_max_le : ∀ z : Fin n → ℂ, (a_z z).natDegree ≤ d_max := fun z ↦
    le_csSup hdeg_bdd ⟨z, rfl⟩
  let N : ℕ := M + 1
  let M_poly : ℕ → MvPolynomial (Fin n) ℂ := fun j ↦ -L_m (N * j - 1)
  have hE_eval : ∀ (k : ℕ) (z : Fin n → ℂ),
      TauCeti.newtonCoeff (fun j ↦ MvPolynomial.eval z (M_poly j)) k =
        (((a_z z).roots.map fun α ↦ α⁻¹ ^ N).esymm k) := by
    intro k z
    have hM_eq : ∀ j ≥ 1, MvPolynomial.eval z (M_poly j) =
        ((((a_z z).roots.map fun α ↦ α⁻¹ ^ N).map (· ^ j)).sum) := by
      intro j hj
      have hidx : M ≤ N * j - 1 := by have : N * 1 ≤ N * j := Nat.mul_le_mul_left N hj; omega
      simp only [M_poly, map_neg, ← hL_m, hlog_eq_psum z _ hidx, neg_neg, Multiset.map_map,
        Function.comp_def, ← pow_mul]
      have hpow_eq : N * j - 1 + 1 = N * j := Nat.sub_add_cancel (by omega)
      simp only [hpow_eq]
    have hnc_congr : TauCeti.newtonCoeff (fun j ↦ MvPolynomial.eval z (M_poly j)) k =
        TauCeti.newtonCoeff (fun j ↦ (((a_z z).roots.map fun α ↦ α⁻¹ ^ N).map (· ^ j)).sum) k := by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rcases eq_or_ne k 0 with rfl | hk; · simp
        simp only [TauCeti.newtonCoeff_of_ne_zero _ hk]
        congr 2
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        obtain ⟨hak, hlt⟩ := Finset.mem_filter.mp ha
        rw [Finset.mem_antidiagonal] at hak
        have ha2 : 1 ≤ a.2 := by omega
        rw [ih a.1 hlt, hM_eq a.2 ha2]
    rw [hnc_congr, TauCeti.newtonCoeff_sum_map_pow]
  have hexists_E : ∀ k : ℕ, ∃ E_k : MvPolynomial (Fin n) ℂ,
      ∀ z : Fin n → ℂ, MvPolynomial.eval z E_k =
        TauCeti.newtonCoeff (fun j ↦ MvPolynomial.eval z (M_poly j)) k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases eq_or_ne k 0 with rfl | hk; · exact ⟨1, fun z ↦ by simp⟩
      choose E_prev hE_prev using fun i (hi : i < k) ↦ ih i hi
      refine ⟨MvPolynomial.C ((k : ℂ)⁻¹ * (-1) ^ (k + 1)) *
        ∑ a ∈ ((Finset.antidiagonal k).filter fun p ↦ p.1 < k).attach,
          MvPolynomial.C ((-1) ^ a.val.1) * E_prev a.val.1 (Finset.mem_filter.mp a.property).2 *
            M_poly a.val.2,
        fun z ↦ ?_⟩
      rw [TauCeti.newtonCoeff_of_ne_zero _ hk, map_mul, MvPolynomial.eval_C, map_sum, mul_assoc]
      congr 2
      rw [← Finset.sum_attach ((Finset.antidiagonal k).filter fun p ↦ p.1 < k)]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [map_mul, MvPolynomial.eval_C, hE_prev a.val.1 (Finset.mem_filter.mp a.property).2]
  obtain ⟨E_dmax, hE_dmax⟩ := hexists_E d_max
  have hE_dmax_formula : ∀ z : Fin n → ℂ,
      MvPolynomial.eval z E_dmax =
        if (a_z z).natDegree = d_max then ((-1 : ℂ) ^ d_max * (a_z z).coeff d_max) ^ N else 0 := by
    intro z
    rw [hE_dmax z, hE_eval d_max z]
    have ha_ne : a_z z ≠ 0 := fun h ↦ by have := ha0_z z; simp [h] at this
    have hsplits : (a_z z).Splits := by
      simpa using IsAlgClosed.splits_domain (f := RingHom.id ℂ) (a_z z)
    have hcard_nat : Multiset.card ((a_z z).roots.map fun α ↦ α⁻¹ ^ N) = (a_z z).natDegree := by
      rw [Multiset.card_map, ← hsplits.natDegree_eq_card_roots]
    by_cases hdeg : (a_z z).natDegree = d_max
    · simp only [hdeg, ↓reduceIte]
      have hcard : Multiset.card ((a_z z).roots.map fun α ↦ α⁻¹ ^ N) = d_max :=
        hcard_nat.trans hdeg
      have hpow_prod : ((a_z z).roots.map fun α : ℂ ↦ α⁻¹ ^ N).prod =
          ((a_z z).roots.map fun α : ℂ ↦ α⁻¹).prod ^ N := by
        rw [← Multiset.prod_map_pow]
      have hcoeff : (a_z z).coeff (a_z z).natDegree =
          (-1 : ℂ) ^ (a_z z).natDegree * ((a_z z).roots.map fun α ↦ α⁻¹).prod := by
        rw [coeff_eq_neg_one_pow_newtonCoeff (ha0_z z), TauCeti.newtonCoeff_sum_map_pow]
        congr 1
        have hc : Multiset.card ((a_z z).roots.map fun α : ℂ ↦ α⁻¹) = (a_z z).natDegree := by
          rw [Multiset.card_map, ← hsplits.natDegree_eq_card_roots]
        rw [← hc, multiset_esymm_card]
      conv_lhs => rw [← hcard, multiset_esymm_card, hpow_prod]
      conv_rhs => rw [← hdeg]
      rw [hcoeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · simp only [hdeg, ↓reduceIte]
      have hlt : Multiset.card ((a_z z).roots.map fun α ↦ α⁻¹ ^ N) < d_max :=
        lt_of_le_of_ne (hcard_nat ▸ hd_max_le z) (hcard_nat ▸ hdeg)
      exact Multiset.esymm_of_card_lt hlt
  have hE_dmax_ne : E_dmax ≠ 0 := by
    obtain ⟨z_star, hz_star⟩ := hd_max_mem
    intro h0
    have hev := congrArg (MvPolynomial.eval z_star) h0
    rw [hE_dmax_formula z_star, map_zero] at hev
    simp only [hz_star, ↓reduceIte] at hev
    have ha_ne : a_z z_star ≠ 0 := fun h ↦ by
      have h0 := ha0_z z_star; rw [h, Polynomial.eval_zero] at h0; exact zero_ne_one h0
    have hlc : (a_z z_star).coeff d_max ≠ 0 := by
      rw [← hz_star]; exact Polynomial.leadingCoeff_ne_zero.mpr ha_ne
    exact pow_ne_zero N (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hlc) hev
  -- Global polynomial bound and continuity of `z ↦ (a_z z).coeff k`.
  obtain ⟨Cq, hCq0, hCq⟩ := norm_mvPolynomial_eval_le Q
  let V_Dinv : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ :=
    (Matrix.vandermonde fun i : Fin (D + 1) ↦ (i : ℂ))⁻¹
  have hroot_bound : ∃ B_r : ℝ, 1 ≤ B_r ∧
      ∀ (z : Fin n → ℂ) (α : ℂ),
        (MvPolynomial.mvToLine 0 z Q).eval α = 0 → ‖α⁻¹‖ ≤ B_r * (1 + ‖z‖) ^ D := by
    let C_v : ℝ := 1 + ∑ k : Fin (D + 1), ∑ i : Fin (D + 1), ‖V_Dinv k i‖
    let B_q : ℝ := ‖(MvPolynomial.eval 0 Q)⁻¹‖ * Cq * (1 + (D : ℝ)) ^ D
    refine ⟨1 + (D : ℝ) * (C_v * B_q),
      le_add_of_nonneg_right (by dsimp [C_v, B_q]; positivity), fun z α hqz ↦ ?_⟩
    let qt : Polynomial ℂ := Polynomial.C (MvPolynomial.eval 0 Q)⁻¹ * MvPolynomial.mvToLine 0 z Q
    have hqt0 : qt.eval 0 = 1 := by
      simp only [qt, Polynomial.eval_mul, Polynomial.eval_C, MvPolynomial.eval_mvToLine,
        zero_add, zero_smul]
      exact inv_mul_cancel₀ hQ0
    have hqtα : qt.eval α = 0 := by simp [qt, hqz]
    have hqt_deg : qt.natDegree ≤ D :=
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_mvToLine_zero_le z Q)
    have hcoeff_qt : ∀ j ∈ Finset.range qt.natDegree,
        ‖qt.coeff (j + 1)‖ ≤ C_v * B_q * (1 + ‖z‖) ^ D := by
      intro j hj
      let kIdx : Fin (D + 1) :=
        ⟨j + 1, Nat.succ_lt_succ ((Finset.mem_range.mp hj).trans_le hqt_deg)⟩
      have hrecover : qt.coeff (j + 1) = ∑ i : Fin (D + 1), V_Dinv kIdx i * qt.eval (i : ℂ) :=
        poly_coeff_eq_vandermonde_inv_sum
          (fun i j hij ↦ Fin.ext (Nat.cast_injective hij)) hqt_deg kIdx
      have heval_le : ∀ i : Fin (D + 1), ‖qt.eval (i : ℂ)‖ ≤ B_q * (1 + ‖z‖) ^ D := fun i ↦ by
        simp only [qt, Polynomial.eval_mul, Polynomial.eval_C, MvPolynomial.eval_mvToLine,
          zero_add, norm_mul]
        calc ‖(MvPolynomial.eval 0 Q)⁻¹‖ * ‖MvPolynomial.eval ((i : ℂ) • z) Q‖
            ≤ ‖(MvPolynomial.eval 0 Q)⁻¹‖ * (Cq * (1 + ‖(i : ℂ) • z‖) ^ D) :=
              mul_le_mul_of_nonneg_left (hCq _) (norm_nonneg _)
          _ ≤ ‖(MvPolynomial.eval 0 Q)⁻¹‖ * (Cq * ((1 + (D : ℝ)) * (1 + ‖z‖)) ^ D) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) ?_ D) hCq0.le) (norm_nonneg _)
              rw [norm_smul, Complex.norm_natCast]
              have hi_le : (i : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
              nlinarith [norm_nonneg z]
          _ = B_q * (1 + ‖z‖) ^ D := by dsimp [B_q]; rw [mul_pow]; ring
      rw [hrecover]
      calc ‖∑ i : Fin (D + 1), V_Dinv kIdx i * qt.eval (i : ℂ)‖
          ≤ ∑ i : Fin (D + 1), ‖V_Dinv kIdx i‖ * ‖qt.eval (i : ℂ)‖ := by
            simpa only [norm_mul] using
              norm_sum_le Finset.univ (fun i ↦ V_Dinv kIdx i * qt.eval (i : ℂ))
        _ ≤ ∑ i : Fin (D + 1), ‖V_Dinv kIdx i‖ * (B_q * (1 + ‖z‖) ^ D) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (heval_le i) (norm_nonneg _)
        _ ≤ C_v * (B_q * (1 + ‖z‖) ^ D) := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [C_v]
            exact (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
              (Finset.mem_univ kIdx)).trans (le_add_of_nonneg_left zero_le_one)
        _ = C_v * B_q * (1 + ‖z‖) ^ D := by ring
    calc ‖α⁻¹‖ ≤ 1 + ∑ j ∈ Finset.range qt.natDegree, ‖qt.coeff (j + 1)‖ :=
          cauchy_bound_reciprocal_root hqt0 hqtα
      _ ≤ 1 + ∑ _j ∈ Finset.range qt.natDegree, C_v * B_q * (1 + ‖z‖) ^ D :=
          add_le_add_right (Finset.sum_le_sum hcoeff_qt) 1
      _ = 1 + (qt.natDegree : ℝ) * (C_v * B_q * (1 + ‖z‖) ^ D) := by simp
      _ ≤ 1 * (1 + ‖z‖) ^ D + (D : ℝ) * (C_v * B_q * (1 + ‖z‖) ^ D) :=
          add_le_add (le_mul_of_one_le_right zero_le_one
            (one_le_pow₀ (by linarith [norm_nonneg z])))
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqt_deg) (by positivity))
      _ = (1 + (D : ℝ) * (C_v * B_q)) * (1 + ‖z‖) ^ D := by ring
  obtain ⟨B_r, hBr1, hBr⟩ := hroot_bound
  have hcoeff_bound : ∀ k : ℕ, ∃ Ck > 0,
      ∀ z : Fin n → ℂ, ‖(a_z z).coeff k‖ ≤ Ck * (1 + ‖z‖) ^ (D * D) := by
    intro k
    by_cases hk : k ≤ D
    · refine ⟨(2 * B_r) ^ D, by positivity, fun z ↦ ?_⟩
      let s : Multiset ℂ := (a_z z).roots.map fun α ↦ α⁻¹
      have hcard : Multiset.card s ≤ D := by
        rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree]; exact hadeg_z z
      have hmem_s : ∀ lam ∈ s, ‖lam‖ ≤ B_r * (1 + ‖z‖) ^ D := by
        intro lam hlam
        obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hlam
        have ha_ne : a_z z ≠ 0 := fun h ↦ by
          have h0 := ha0_z z; rw [h, Polynomial.eval_zero] at h0; exact zero_ne_one h0
        have haz : (a_z z).eval α = 0 := (Polynomial.mem_roots ha_ne).mp hα
        exact hBr z α (by rw [← hab_z z, Polynomial.eval_mul, haz, zero_mul])
      have hge1 : 1 ≤ B_r * (1 + ‖z‖) ^ D :=
        one_le_mul_of_one_le_of_one_le hBr1 (one_le_pow₀ (by linarith [norm_nonneg z]))
      have hesymm : ‖s.esymm k‖ ≤ (2 * B_r) ^ D * (1 + ‖z‖) ^ (D * D) := by
        have hsum_le : ∑ j ∈ Finset.range (Multiset.card s + 1), ‖s.esymm j‖ ≤
            (s.map fun lam ↦ 1 + ‖lam‖).prod := by
          clear hcard hmem_s hk k
          induction s using Multiset.induction_on with
          | empty => simp
          | cons lam t ih =>
            rw [Multiset.card_cons, Finset.sum_range_succ', Multiset.map_cons, Multiset.prod_cons,
              Multiset.esymm_zero, norm_one, add_comm]
            calc 1 + ∑ i ∈ Finset.range (Multiset.card t + 1), ‖(lam ::ₘ t).esymm (i + 1)‖
                ≤ 1 + ∑ i ∈ Finset.range (Multiset.card t + 1),
                    (‖lam‖ * ‖t.esymm i‖ + ‖t.esymm (i + 1)‖) := by
                  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) 1
                  rw [Multiset.esymm_cons]
                  linarith [norm_add_le (t.esymm (i + 1)) (lam * t.esymm i),
                    norm_mul lam (t.esymm i)]
              _ = ‖lam‖ * (∑ i ∈ Finset.range (Multiset.card t + 1), ‖t.esymm i‖) +
                    (1 + ∑ i ∈ Finset.range (Multiset.card t + 1), ‖t.esymm (i + 1)‖) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
              _ ≤ ‖lam‖ * (∑ i ∈ Finset.range (Multiset.card t + 1), ‖t.esymm i‖) +
                    (∑ i ∈ Finset.range (Multiset.card t + 1), ‖t.esymm i‖) := by
                  refine add_le_add_right ?_ _
                  rw [Finset.sum_range_succ, Multiset.esymm_of_card_lt (lt_add_one _), norm_zero,
                    add_zero, Finset.sum_range_succ', Multiset.esymm_zero, norm_one, add_comm]
              _ = (1 + ‖lam‖) * ∑ i ∈ Finset.range (Multiset.card t + 1), ‖t.esymm i‖ := by ring
              _ ≤ (1 + ‖lam‖) * (t.map fun x ↦ 1 + ‖x‖).prod :=
                  mul_le_mul_of_nonneg_left ih (by positivity)
        have h1 : ‖s.esymm k‖ ≤ ∑ j ∈ Finset.range (Multiset.card s + 1), ‖s.esymm j‖ := by
          by_cases hks : k ≤ Multiset.card s
          · exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hks))
          · rw [Multiset.esymm_of_card_lt (not_le.mp hks), norm_zero]
            exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hprod_gen : ∀ (m : Multiset ℂ), (∀ lam ∈ m, ‖lam‖ ≤ B_r * (1 + ‖z‖) ^ D) →
            (m.map fun lam ↦ 1 + ‖lam‖).prod ≤
              (2 * B_r * (1 + ‖z‖) ^ D) ^ Multiset.card m := by
          intro m
          induction m using Multiset.induction_on with
          | empty => intro _; simp
          | cons lam t ih =>
            intro hm
            rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
            have hlam_le := hm lam (Multiset.mem_cons_self _ _)
            have hBr0 : 0 ≤ B_r := by linarith
            exact mul_le_mul (by linarith)
              (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx))
              (Multiset.prod_nonneg fun x hx ↦ by
                obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; positivity)
              (by positivity)
        calc ‖s.esymm k‖ ≤ (2 * B_r * (1 + ‖z‖) ^ D) ^ Multiset.card s :=
              h1.trans (hsum_le.trans (hprod_gen s hmem_s))
          _ ≤ (2 * B_r * (1 + ‖z‖) ^ D) ^ D := pow_le_pow_right₀ (by linarith) hcard
          _ = (2 * B_r) ^ D * (1 + ‖z‖) ^ (D * D) := by rw [mul_pow, ← pow_mul]
      rw [coeff_eq_neg_one_pow_newtonCoeff (ha0_z z) k, TauCeti.newtonCoeff_sum_map_pow, norm_mul,
        norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hesymm
    · refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hadeg_z z) (not_le.mp hk))]
      simp only [norm_zero, one_mul]; positivity
  -- Continuity of `z ↦ (a_z z).coeff k` by compactness + Borel uniqueness.
  have hcoeff_cont : ∀ k : ℕ, Continuous (fun z : Fin n → ℂ ↦ (a_z z).coeff k) := by
    intro k
    rw [continuous_iff_continuousAt]
    intro w₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    by_contra hnot
    push Not at hnot
    choose x_seq hx_dist hx_far using fun m : ℕ ↦ hnot (1 / ((m : ℝ) + 1)) (by positivity)
    have hx_sub : Tendsto x_seq atTop (𝓝 w₀) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
      refine ⟨N₀, fun m hm ↦ (hx_dist m).trans ?_⟩
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hm1]
      have hN₀_le : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      calc (1 : ℝ) = δ * (1 / δ) := (mul_one_div_cancel hδ.ne').symm
        _ < δ * (N₀ : ℝ) := mul_lt_mul_of_pos_left hN₀ hδ
        _ ≤ δ * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    let idx : ℕ → ℕ := id
    have hfar_sub : ∀ m : ℕ, ε ≤ dist ((a_z (x_seq (idx m))).coeff k) ((a_z w₀).coeff k) := hx_far
    obtain ⟨R_x, hRx⟩ := isBounded_iff_forall_norm_le.mp (hx_sub.cauchySeq.isBounded_range)
    have hcoeff_seq_bdd : ∀ j : ℕ, ∃ B_j : ℝ, ∀ m : ℕ, ‖(a_z (x_seq (idx m))).coeff j‖ ≤ B_j := by
      intro j
      obtain ⟨Cj, hCj, hCj_b⟩ := hcoeff_bound j
      refine ⟨Cj * (1 + max R_x 0) ^ (D * D), fun m ↦ (hCj_b _).trans ?_⟩
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hCj.le
      have hm_le : ‖x_seq (idx m)‖ ≤ max R_x 0 :=
        (hRx _ ⟨m, rfl⟩).trans (le_max_left _ _)
      linarith
    choose B_j hBj using hcoeff_seq_bdd
    let B_all : ℝ := ∑ j : Fin (D + 1), max 0 (B_j j)
    have hvec_mem : ∀ m : ℕ, (fun j : Fin (D + 1) ↦ (a_z (x_seq (idx m))).coeff j) ∈
        closedBall (0 : Fin (D + 1) → ℂ) B_all := by
      intro m
      rw [mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)]
      intro j
      exact (hBj j m).trans ((le_max_right (0 : ℝ) _).trans
        (Finset.single_le_sum (f := fun i : Fin (D + 1) ↦ max (0 : ℝ) (B_j i))
          (fun _ _ ↦ le_max_left (0 : ℝ) _) (Finset.mem_univ j)))
    obtain ⟨c_lim, _, ψ, hψ_mono, hc_lim⟩ :=
      (isCompact_closedBall (0 : Fin (D + 1) → ℂ) B_all).tendsto_subseq hvec_mem
    let a_lim : Polynomial ℂ := ∑ j : Fin (D + 1), Polynomial.monomial j (c_lim j)
    have ha_lim_coeff_eq : ∀ j : ℕ,
        a_lim.coeff j = if hj : j < D + 1 then c_lim ⟨j, hj⟩ else 0 := by
      intro j
      suffices h : ∀ s : Finset (Fin (D + 1)),
          (∑ i ∈ s, Polynomial.monomial (i : ℕ) (c_lim i)).coeff j =
            if hj : j < D + 1 then (if ⟨j, hj⟩ ∈ s then c_lim ⟨j, hj⟩ else 0) else 0 by
        simpa [a_lim] using h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Polynomial.coeff_add, Polynomial.coeff_monomial, ih]
        by_cases hj : j < D + 1
        · simp only [hj, ↓reduceDIte, Finset.mem_insert]
          by_cases hij : (i : ℕ) = j
          · have hfin : i = ⟨j, hj⟩ := Fin.ext hij
            subst hfin; simp [hi]
          · have hfin : (⟨j, hj⟩ : Fin (D + 1)) ≠ i := fun h ↦ hij (congrArg Fin.val h).symm
            simp [hij, hfin]
        · have hij : (i : ℕ) ≠ j := fun h ↦ hj (h ▸ i.isLt)
          simp [hj, hij]
    have ha_lim_coeff : ∀ j : ℕ, Tendsto (fun m : ℕ ↦ (a_z (x_seq (idx (ψ m)))).coeff j) atTop
        (𝓝 (a_lim.coeff j)) := by
      intro j
      rw [ha_lim_coeff_eq j]
      by_cases hj : j < D + 1
      · simp only [hj, ↓reduceDIte]
        exact (continuous_apply ⟨j, hj⟩).continuousAt.tendsto.comp hc_lim
      · simp only [hj, ↓reduceDIte]
        have h0_seq : ∀ m : ℕ, (a_z (x_seq (idx (ψ m)))).coeff j = 0 := fun m ↦
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hadeg_z _) (by omega))
        simp [h0_seq]
    have ha_lim_deg : a_lim.natDegree ≤ D := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le D, fun j _ ↦
        (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.isLt)⟩
    have ha_lim_eval : ∀ t : ℂ, Tendsto (fun m : ℕ ↦ (a_z (x_seq (idx (ψ m)))).eval t) atTop
        (𝓝 (a_lim.eval t)) := by
      intro t
      have heq_m : ∀ m : ℕ, (a_z (x_seq (idx (ψ m)))).eval t =
          ∑ j ∈ Finset.range (D + 1), (a_z (x_seq (idx (ψ m)))).coeff j * t ^ j := fun m ↦
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hadeg_z _)) t
      have heq_l : a_lim.eval t = ∑ j ∈ Finset.range (D + 1), a_lim.coeff j * t ^ j :=
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ha_lim_deg) t
      simp_rw [heq_m, heq_l]
      induction Finset.range (D + 1) using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact ((ha_lim_coeff j).mul_const _).add ih
    have ha_lim0 : a_lim.eval 0 = 1 :=
      tendsto_nhds_unique (ha_lim_eval 0) (by simp [ha0_z])
    have ha_lim_ne : a_lim ≠ 0 := fun h ↦ by simp [h] at ha_lim0
    let R : ℝ := 2 + ∑ α ∈ a_lim.roots.toFinset, ‖α‖
    have hR1 : 1 < R := by
      dsimp [R]; linarith [Finset.sum_nonneg fun α (_ : α ∈ a_lim.roots.toFinset) ↦ norm_nonneg α]
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have ha_lim_sphere : ∀ t ∈ sphere (0 : ℂ) R, a_lim.eval t ≠ 0 := by
      intro t ht h0
      rw [Metric.mem_sphere, dist_zero_right] at ht
      have hmem : t ∈ a_lim.roots.toFinset := by
        simp [Multiset.mem_toFinset, Polynomial.mem_roots ha_lim_ne, h0]
      have hle := Finset.single_le_sum (fun α (_ : α ∈ a_lim.roots.toFinset) ↦ norm_nonneg α) hmem
      dsimp [R] at ht; linarith
    obtain ⟨c_low, hc_low, hc_low_b⟩ :
        ∃ c_low > 0, ∀ t ∈ sphere (0 : ℂ) R, c_low ≤ ‖a_lim.eval t‖ := by
      obtain ⟨t_min, ht_min, hmin⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMinOn
        (NormedSpace.sphere_nonempty.mpr hR0.le) a_lim.continuous.norm.continuousOn
      exact ⟨‖a_lim.eval t_min‖, norm_pos_iff.mpr (ha_lim_sphere t_min ht_min), fun t ht ↦ hmin ht⟩
    have hcoeff_unif : ∀ᶠ m in atTop, ∀ t ∈ sphere (0 : ℂ) R,
        c_low / 2 ≤ ‖(a_z (x_seq (idx (ψ m)))).eval t‖ := by
      have hev_j : ∀ j : ℕ, ∀ᶠ m in atTop,
          ‖(a_z (x_seq (idx (ψ m)))).coeff j - a_lim.coeff j‖ * R ^ j ≤
            c_low / (2 * ((D : ℝ) + 1)) := by
        intro j
        have hc_pos : 0 * R ^ j < c_low / (2 * ((D : ℝ) + 1)) := by
          have : 0 < c_low / (2 * ((D : ℝ) + 1)) := div_pos hc_low (by positivity)
          linarith
        exact ((tendsto_iff_norm_sub_tendsto_zero.mp (ha_lim_coeff j)).mul_const
          (R ^ j)).eventually (ge_mem_nhds hc_pos)
      have hev_all : ∀ᶠ m in atTop, ∀ j ∈ Finset.range (D + 1),
          ‖(a_z (x_seq (idx (ψ m)))).coeff j - a_lim.coeff j‖ * R ^ j ≤
            c_low / (2 * ((D : ℝ) + 1)) := by
        induction Finset.range (D + 1) using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          filter_upwards [hev_j j, ih] with m hm1 hm2 i hi
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact hm1
          · exact hm2 i his
      filter_upwards [hev_all] with m hm t ht
      have hR_t : ‖t‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using ht
      have hdiff_le : ‖(a_z (x_seq (idx (ψ m)))).eval t - a_lim.eval t‖ ≤ c_low / 2 := by
        have heq_m : (a_z (x_seq (idx (ψ m)))).eval t =
            ∑ j ∈ Finset.range (D + 1), (a_z (x_seq (idx (ψ m)))).coeff j * t ^ j :=
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hadeg_z _)) t
        have heq_l : a_lim.eval t = ∑ j ∈ Finset.range (D + 1), a_lim.coeff j * t ^ j :=
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ha_lim_deg) t
        rw [heq_m, heq_l, ← Finset.sum_sub_distrib]
        simp_rw [← sub_mul]
        calc ‖∑ j ∈ Finset.range (D + 1),
                ((a_z (x_seq (idx (ψ m)))).coeff j - a_lim.coeff j) * t ^ j‖
            ≤ ∑ j ∈ Finset.range (D + 1),
                ‖(a_z (x_seq (idx (ψ m)))).coeff j - a_lim.coeff j‖ * R ^ j := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [norm_mul, norm_pow, hR_t]
          _ ≤ ∑ _j ∈ Finset.range (D + 1), c_low / (2 * ((D : ℝ) + 1)) :=
              Finset.sum_le_sum fun j hj ↦ hm j hj
          _ = ((D : ℝ) + 1) * (c_low / (2 * ((D : ℝ) + 1))) := by simp
          _ = c_low / 2 := by field_simp
      have hrev := norm_sub_norm_le (a_lim.eval t) ((a_z (x_seq (idx (ψ m)))).eval t)
      rw [norm_sub_rev] at hrev
      linarith [hc_low_b t ht]
    have h_a_eq : a_lim = a_z w₀ := by
      obtain ⟨M_u, hMu⟩ := isBounded_iff_forall_norm_le.mp
        (((isCompact_closedBall (0 : Fin n → ℂ) (R * (max R_x 0 + 1))).image
          hu.continuous).isBounded)
      have hexp_bdd : ∀ᶠ m in atTop, ∀ t ∈ closedBall (0 : ℂ) R,
          ‖Complex.exp ((p_z (x_seq (idx (ψ m)))).eval t)‖ ≤
            max 1 (max M_u 0 / (c_low / 2)) := by
        filter_upwards [hcoeff_unif] with m hm t₀ ht₀
        rw [← closure_ball (0 : ℂ) hR0.ne'] at ht₀
        refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
          ((p_z (x_seq (idx (ψ m)))).differentiable.cexp.differentiableOn.diffContOnCl)
          (fun t ht ↦ ?_) ht₀
        have ht_sp : t ∈ sphere (0 : ℂ) R := Metric.frontier_ball_subset_sphere ht
        have hmem_u : t • x_seq (idx (ψ m)) ∈
            closedBall (0 : Fin n → ℂ) (R * (max R_x 0 + 1)) := by
          rw [mem_closedBall, dist_zero_right, norm_smul]
          have hRt : ‖t‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using ht_sp
          have hxm : ‖x_seq (idx (ψ m))‖ ≤ max R_x 0 + 1 :=
            ((hRx _ ⟨ψ m, rfl⟩).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
          rw [hRt]; exact mul_le_mul_of_nonneg_left hxm hR0.le
        have hu_le : ‖u (t • x_seq (idx (ψ m)))‖ ≤ max M_u 0 :=
          (hMu _ ⟨_, hmem_u, rfl⟩).trans (le_max_left _ _)
        have ha_ge : c_low / 2 ≤ ‖(a_z (x_seq (idx (ψ m)))).eval t‖ := hm t ht_sp
        have hprod := congrArg norm (hu_z (x_seq (idx (ψ m))) t)
        rw [norm_mul] at hprod
        refine le_max_of_le_right ((le_div_iff₀ (half_pos hc_low)).mpr ?_)
        calc ‖Complex.exp ((p_z (x_seq (idx (ψ m)))).eval t)‖ * (c_low / 2)
            ≤ ‖(a_z (x_seq (idx (ψ m)))).eval t‖ *
                ‖Complex.exp ((p_z (x_seq (idx (ψ m)))).eval t)‖ := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right ha_ge (norm_nonneg _)
          _ = ‖u (t • x_seq (idx (ψ m)))‖ := hprod.symm
          _ ≤ max M_u 0 := hu_le
      let B_exp : ℝ := max 1 (max M_u 0 / (c_low / 2))
      have hB_exp : 1 ≤ B_exp := le_max_left _ _
      let p_norm : ℕ → Polynomial ℂ := fun m ↦
        p_z (x_seq (idx (ψ m))) -
          Polynomial.C ((2 * Real.pi * Complex.I : ℂ) *
            ((round (((p_z (x_seq (idx (ψ m)))).eval 0).im / (2 * Real.pi)) : ℝ) : ℂ))
      have hp_norm_exp : ∀ (m : ℕ) (t : ℂ),
          Complex.exp ((p_norm m).eval t) = Complex.exp ((p_z (x_seq (idx (ψ m)))).eval t) := by
        intro m t; simp only [p_norm, Polynomial.eval_sub, Polynomial.eval_C, Complex.exp_sub]
        have hper : Complex.exp ((2 * Real.pi * Complex.I : ℂ) *
            ((round (((p_z (x_seq (idx (ψ m)))).eval 0).im / (2 * Real.pi)) : ℝ) : ℂ)) = 1 := by
          rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I _
        rw [hper, div_one]
      have hp_norm0_bdd : ∀ m : ℕ, ‖(p_norm m).eval 0‖ ≤ |Real.log ‖u 0‖| + Real.pi := by
        intro m
        have hexp0 : Complex.exp ((p_norm m).eval 0) = u 0 := by
          rw [hp_norm_exp m 0]
          have h0 := hu_z (x_seq (idx (ψ m))) 0
          simpa [ha0_z] using h0.symm
        have hre0 : ((p_norm m).eval 0).re = Real.log ‖u 0‖ := by
          rw [← Real.log_exp ((p_norm m).eval 0).re, ← Complex.norm_exp, hexp0]
        have him0 : |((p_norm m).eval 0).im| ≤ Real.pi := by
          simp only [p_norm, Polynomial.eval_sub, Polynomial.eval_C, Complex.sub_im,
            Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, zero_mul, sub_zero, zero_add, add_zero]
          set y : ℝ := ((p_z (x_seq (idx (ψ m)))).eval 0).im
          have hrnd := abs_sub_round (y / (2 * Real.pi))
          have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
          have heq : y - 2 * Real.pi * (round (y / (2 * Real.pi)) : ℝ) =
              (2 * Real.pi) * (y / (2 * Real.pi) - round (y / (2 * Real.pi))) := by
            field_simp [h2pi.ne']
          rw [heq, abs_mul, abs_of_pos h2pi]
          nlinarith
        calc ‖(p_norm m).eval 0‖ ≤ |((p_norm m).eval 0).re| + |((p_norm m).eval 0).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ ≤ |Real.log ‖u 0‖| + Real.pi := by rw [hre0]; exact add_le_add_right him0 _
      let M_bc : ℝ := Real.log B_exp + 1
      have hM_bc : 0 < M_bc := by dsimp [M_bc]; linarith [Real.log_nonneg hB_exp]
      let B_p : ℝ := 2 * M_bc + 3 * (|Real.log ‖u 0‖| + Real.pi) * (R + 1) / (R - 1)
      have hp_norm_ball1 : ∀ᶠ m in atTop, ∀ t ∈ closedBall (0 : ℂ) 1,
          ‖(p_norm m).eval t‖ ≤ B_p := by
        filter_upwards [hexp_bdd] with m hm t ht
        have htR : t ∈ ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at ht
          linarith
        have hmaps : Set.MapsTo (p_norm m).eval (ball (0 : ℂ) R) {w : ℂ | w.re ≤ M_bc} := by
          intro w hw
          rw [Set.mem_ofPred_eq]
          have hre_le : ((p_norm m).eval w).re ≤ Real.log B_exp := by
            rw [← Real.exp_le_exp, Real.exp_log (zero_lt_one.trans_le hB_exp), ← Complex.norm_exp,
              hp_norm_exp m w]
            exact hm w (ball_subset_closedBall hw)
          dsimp [M_bc]; linarith
        have hbc := Complex.borelCaratheodory hM_bc (p_norm m).differentiable.differentiableOn
          hmaps hR0 htR
        have hnorm_t : ‖t‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using ht
        have hR2 : 2 ≤ R := by
          dsimp [R]
          linarith [Finset.sum_nonneg fun α (_ : α ∈ a_lim.roots.toFinset) ↦ norm_nonneg α]
        have hden : 0 < R - 1 := by linarith
        have hnum1 : 2 * M_bc * ‖t‖ / (R - ‖t‖) ≤ 2 * M_bc := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have hnum2 : ‖(p_norm m).eval 0‖ * (R + ‖t‖) / (R - ‖t‖) ≤
            (|Real.log ‖u 0‖| + Real.pi) * (R + 1) / (R - 1) := by
          refine div_le_div₀ (by positivity) ?_ hden (by linarith)
          exact mul_le_mul (hp_norm0_bdd m) (by linarith) (by positivity) (by positivity)
        have hnonneg2 : 0 ≤ (|Real.log ‖u 0‖| + Real.pi) * (R + 1) / (R - 1) := by positivity
        have hBp_eq : B_p = 2 * M_bc + 3 * ((|Real.log ‖u 0‖| + Real.pi) * (R + 1) / (R - 1)) := by
          dsimp [B_p]; ring
        linarith
      have hp_deg_le : ∀ m : ℕ, (p_norm m).natDegree ≤ M := fun m ↦ by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        rw [Polynomial.natDegree_C]
        exact max_le (hpdeg_z _) (Nat.zero_le M)
      have hnodes_inj : Function.Injective (fun i : Fin (M + 1) ↦ ((i : ℂ) / ((M : ℂ) + 1))) := by
        intro i j hij
        dsimp only at hij
        have hM1 : ((M : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
        have hmul : (i : ℂ) = (j : ℂ) :=
          mul_right_cancel₀ (inv_ne_zero hM1) (by simpa [div_eq_mul_inv] using hij)
        exact Fin.ext (Nat.cast_injective hmul)
      let V_Minv : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
        (Matrix.vandermonde fun i : Fin (M + 1) ↦ ((i : ℂ) / ((M : ℂ) + 1)))⁻¹
      let B_pcoeff : ℝ := ∑ j : Fin (M + 1), ∑ i : Fin (M + 1), ‖V_Minv j i‖ * B_p
      obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hp_norm_ball1
      have hpvec_mem : ∀ m : ℕ, (fun j : Fin (M + 1) ↦ (p_norm (m + m₀)).coeff j) ∈
          closedBall (0 : Fin (M + 1) → ℂ) B_pcoeff := by
        intro m
        have hBp_nn : 0 ≤ B_pcoeff := Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (by positivity)
        rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hBp_nn]
        intro j
        rw [poly_coeff_eq_vandermonde_inv_sum hnodes_inj (hp_deg_le _) j]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
          (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (norm_nonneg _) (by positivity)) (Finset.mem_univ j)))
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left (hm₀ (m + m₀) (Nat.le_add_left _ _) _ ?_) (norm_nonneg _)
        rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_natCast]
        have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hi_le : (i : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
        rw [show ‖((M : ℂ) + 1)‖ = (M : ℝ) + 1 by exact_mod_cast rfl, div_le_one hM1_pos]; linarith
      obtain ⟨cp_lim, _, χ, hψ_mono2, hcp_lim⟩ :=
        (isCompact_closedBall (0 : Fin (M + 1) → ℂ) B_pcoeff).tendsto_subseq hpvec_mem
      let p_lim : Polynomial ℂ := ∑ j : Fin (M + 1), Polynomial.monomial j (cp_lim j)
      have hp_lim_eval : ∀ t : ℂ, Tendsto (fun m : ℕ ↦ (p_norm (χ m + m₀)).eval t) atTop
          (𝓝 (p_lim.eval t)) := by
        intro t
        have heq_m : ∀ m : ℕ, (p_norm (χ m + m₀)).eval t =
            ∑ j : Fin (M + 1), (p_norm (χ m + m₀)).coeff (j : ℕ) * t ^ (j : ℕ) := fun m ↦ by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hp_deg_le _)) t,
            ← Fin.sum_univ_eq_sum_range]
        have heq_l : p_lim.eval t = ∑ j : Fin (M + 1), cp_lim j * t ^ (j : ℕ) := by
          dsimp only [p_lim]
          induction (Finset.univ : Finset (Fin (M + 1))) using Finset.induction_on with
          | empty => simp
          | insert j s hj ih => simp [Finset.sum_insert hj, ih]
        simp_rw [heq_m, heq_l]
        induction (Finset.univ : Finset (Fin (M + 1))) using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact (((continuous_apply j).continuousAt.tendsto.comp hcp_lim).mul_const _).add ih
      have hprod_eq_all : ∀ t : ℂ,
          a_lim.eval t * Complex.exp (p_lim.eval t) =
            (a_z w₀).eval t * Complex.exp ((p_z w₀).eval t) := by
        intro t
        have hlim1 :
            Tendsto (fun m : ℕ ↦ u (t • x_seq (idx (ψ (χ m + m₀))))) atTop (𝓝 (u (t • w₀))) :=
          hu.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.smul
            (hx_sub.comp (hψ_mono.comp (hψ_mono2.add_const m₀)).tendsto_atTop))
        have hlim2 : Tendsto (fun m : ℕ ↦
            (a_z (x_seq (idx (ψ (χ m + m₀))))).eval t *
              Complex.exp ((p_norm (χ m + m₀)).eval t)) atTop
            (𝓝 (a_lim.eval t * Complex.exp (p_lim.eval t))) :=
          ((ha_lim_eval t).comp (hψ_mono2.add_const m₀).tendsto_atTop).mul
            (Complex.continuous_exp.continuousAt.tendsto.comp (hp_lim_eval t))
        have heq_seq : ∀ m : ℕ,
            u (t • x_seq (idx (ψ (χ m + m₀)))) =
              (a_z (x_seq (idx (ψ (χ m + m₀))))).eval t *
                Complex.exp ((p_norm (χ m + m₀)).eval t) := fun m ↦ by
          rw [hp_norm_exp]; exact hu_z _ t
        rw [← hu_z w₀ t]
        exact tendsto_nhds_unique (hlim2.congr fun m ↦ (heq_seq m).symm) hlim1
      let toMv1 : Polynomial ℂ → MvPolynomial (Fin 1) ℂ := fun p ↦
        p.eval₂ MvPolynomial.C (MvPolynomial.X 0)
      have htoMv1_eval : ∀ (p : Polynomial ℂ) (t : ℂ),
          MvPolynomial.eval (fun _ : Fin 1 ↦ t) (toMv1 p) = p.eval t := fun p t ↦ by
        simp [toMv1, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
      have htoMv1_ne : toMv1 a_lim ≠ 0 := fun h0 ↦ by
        have := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℂ))) h0
        rw [htoMv1_eval, map_zero, ha_lim0] at this
        exact one_ne_zero this
      obtain ⟨c₀, hc₀⟩ := MvPolynomial.exists_eq_C_and_exp_smul_eq_of_eval_mul_exp_eq_eval
        (Q₁ := toMv1 a_lim) (Q₂ := toMv1 (a_z w₀)) (D := toMv1 p_lim - toMv1 (p_z w₀))
        htoMv1_ne fun z ↦ by
          have hz0 : z = fun _ : Fin 1 ↦ z 0 := by ext i; rw [Subsingleton.elim i 0]
          rw [hz0]; simp only [map_sub, htoMv1_eval, Complex.exp_sub, mul_div_assoc',
            div_eq_iff (Complex.exp_ne_zero _)]
          exact hprod_eq_all (z 0)
      have hexp_c0 : Complex.exp c₀ = 1 := by
        have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℂ))) hc₀.2
        rwa [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, htoMv1_eval, htoMv1_eval,
          ha_lim0, ha0_z w₀, mul_one] at h0
      refine Polynomial.funext fun t ↦ ?_
      have ht := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ t)) hc₀.2
      rwa [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, htoMv1_eval, htoMv1_eval,
        hexp_c0, one_mul] at ht
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (h_a_eq ▸ ha_lim_coeff k) ε hε
    exact not_lt_of_ge (hfar_sub (ψ m)) (hm m le_rfl)
  have ha_eval_cont : Continuous (fun p : (Fin n → ℂ) × ℂ ↦ (a_z p.1).eval p.2) := by
    have heq : (fun p : (Fin n → ℂ) × ℂ ↦ (a_z p.1).eval p.2) =
        fun p ↦ ∑ j ∈ Finset.range (D + 1), (a_z p.1).coeff j * p.2 ^ j := by
      ext p; exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hadeg_z p.1)) p.2
    rw [heq]
    induction Finset.range (D + 1) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (((hcoeff_cont j).comp continuous_fst).mul (continuous_snd.pow j)).add ih
  -- Holomorphy of `z ↦ (a_z z).coeff k` on `{E_dmax ≠ 0}`, extension to `ℂⁿ`, and polynomiality.
  have hcoeff_diff_on : ∀ (k : ℕ) (z₀ : Fin n → ℂ),
      MvPolynomial.eval z₀ E_dmax ≠ 0 →
        DifferentiableAt ℂ (fun z : Fin n → ℂ ↦ (a_z z).coeff k) z₀ := by
    intro k z₀ hz₀
    have ha_z₀_deg : (a_z z₀).natDegree = d_max := by
      have h0 := hE_dmax_formula z₀
      by_cases heq : (a_z z₀).natDegree = d_max
      · exact heq
      · simp only [heq, ↓reduceIte] at h0
        exact absurd h0 hz₀
    have hc_dmax0 : (a_z z₀).coeff d_max ≠ 0 := by
      rw [← ha_z₀_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by
        have h0 := ha0_z z₀; rw [h, Polynomial.eval_zero] at h0; exact zero_ne_one h0
    let c₀ : ℂ := (a_z z₀).coeff d_max
    have hc₀_pos : 0 < ‖c₀‖ / 2 := half_pos (norm_pos_iff.mpr hc_dmax0)
    -- Choose a neighborhood `ball z₀ δ` where `(a_z z).coeff d_max` stays bounded away from 0
    -- and all roots of `a_z z` stay strictly inside `ball (0 : ℂ) R_big`.
    obtain ⟨δ_lead, hδ_lead, hball_lead⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const (hcoeff_cont d_max).norm) z₀
      (show ‖c₀‖ / 2 < ‖(a_z z₀).coeff d_max‖ by dsimp [c₀]; linarith)
    have hcoeff_nbhd : ∀ j : ℕ, ∃ δj > 0, ∀ z ∈ ball z₀ δj,
        ‖(a_z z).coeff j‖ ≤ ‖(a_z z₀).coeff j‖ + 1 := by
      intro j
      obtain ⟨δj, hδj, hsub⟩ := Metric.isOpen_iff.mp
        (isOpen_lt (hcoeff_cont j).norm continuous_const) z₀ (lt_add_one ‖(a_z z₀).coeff j‖)
      exact ⟨δj, hδj, fun z hz ↦ (hsub hz).le⟩
    have hex_δ_all : ∃ δ > 0, (∀ z ∈ ball z₀ δ, ‖c₀‖ / 2 < ‖(a_z z).coeff d_max‖) ∧
        (∀ z ∈ ball z₀ δ, ∀ j ∈ Finset.range d_max,
          ‖(a_z z).coeff j‖ ≤ ‖(a_z z₀).coeff j‖ + 1) := by
      induction Finset.range d_max using Finset.induction_on with
      | empty => exact ⟨δ_lead, hδ_lead, fun z hz ↦ hball_lead hz, by simp⟩
      | insert j s hj ih =>
        obtain ⟨δs, hδs, hlead_s, hbound_s⟩ := ih
        obtain ⟨δj, hδj, hbound_j⟩ := hcoeff_nbhd j
        refine ⟨min δs δj, lt_min hδs hδj,
          fun z hz ↦ hlead_s z (ball_subset_ball (min_le_left _ _) hz),
          fun z hz i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hbound_j z (ball_subset_ball (min_le_right _ _) hz)
        · exact hbound_s z (ball_subset_ball (min_le_left _ _) hz) i his
    obtain ⟨δ, hδ, hlead_δ, hbound_δ⟩ := hex_δ_all
    let B_sum : ℝ := ∑ j ∈ Finset.range d_max, (‖(a_z z₀).coeff j‖ + 1)
    let R_big : ℝ := 2 + B_sum / (‖c₀‖ / 2)
    have hB_sum_nn : 0 ≤ B_sum := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hR_big_ge2 : 2 ≤ R_big := by dsimp [R_big]; linarith [div_nonneg hB_sum_nn hc₀_pos.le]
    have hR_big_pos : 0 < R_big := by linarith
    have ha_deg_δ : ∀ z ∈ ball z₀ δ, (a_z z).natDegree = d_max := by
      intro z hz
      have hne_c : (a_z z).coeff d_max ≠ 0 :=
        norm_pos_iff.mp (hc₀_pos.trans (hlead_δ z hz))
      exact le_antisymm (hd_max_le z) (Polynomial.le_natDegree_of_ne_zero hne_c)
    have hroots_in_big : ∀ z ∈ ball z₀ δ, ∀ α ∈ (a_z z).roots, α ∈ ball (0 : ℂ) R_big := by
      intro z hz α hα
      rw [Metric.mem_ball, dist_zero_right]
      by_contra hge
      push Not at hge
      have ha_ne : a_z z ≠ 0 := fun h ↦ by have := ha0_z z; simp [h] at this
      have heval0 : (a_z z).eval α = 0 := (Polynomial.mem_roots ha_ne).mp hα
      have hdeg_z : (a_z z).natDegree = d_max := ha_deg_δ z hz
      rcases eq_or_ne d_max 0 with hd0 | hd_pos
      · have hconst : a_z z = Polynomial.C ((a_z z).coeff 0) :=
          Polynomial.eq_C_of_natDegree_le_zero (by omega)
        rw [hconst, Polynomial.eval_C] at heval0
        have h0 := ha0_z z; rw [hconst, Polynomial.eval_C] at h0; exact one_ne_zero (h0 ▸ heval0)
      · have hsum_split : (a_z z).eval α = (a_z z).coeff d_max * α ^ d_max +
            ∑ j ∈ Finset.range d_max, (a_z z).coeff j * α ^ j := by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq hdeg_z)),
            Finset.sum_range_succ, add_comm]
        have hα_ge1 : 1 ≤ ‖α‖ := by linarith
        have hα_pos : 0 < ‖α‖ := by linarith
        have hlead_bound : (‖c₀‖ / 2) * ‖α‖ ^ d_max ≤ B_sum * ‖α‖ ^ (d_max - 1) := by
          calc (‖c₀‖ / 2) * ‖α‖ ^ d_max
              ≤ ‖(a_z z).coeff d_max‖ * ‖α‖ ^ d_max :=
                mul_le_mul_of_nonneg_right (hlead_δ z hz).le (by positivity)
            _ = ‖(a_z z).coeff d_max * α ^ d_max‖ := by rw [norm_mul, norm_pow]
            _ = ‖-(∑ j ∈ Finset.range d_max, (a_z z).coeff j * α ^ j)‖ := by
                congr 1
                rw [hsum_split] at heval0
                exact eq_neg_of_add_eq_zero_left heval0
            _ = ‖∑ j ∈ Finset.range d_max, (a_z z).coeff j * α ^ j‖ := norm_neg _
            _ ≤ ∑ j ∈ Finset.range d_max, ‖(a_z z).coeff j‖ * ‖α‖ ^ j := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                rw [norm_mul, norm_pow]
            _ ≤ ∑ j ∈ Finset.range d_max, (‖(a_z z₀).coeff j‖ + 1) * ‖α‖ ^ (d_max - 1) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj_le : j ≤ d_max - 1 := by
                  have := Finset.mem_range.mp hj; omega
                exact mul_le_mul (hbound_δ z hz j hj)
                  (pow_le_pow_right₀ hα_ge1 hj_le) (by positivity) (by positivity)
            _ = B_sum * ‖α‖ ^ (d_max - 1) := by rw [← Finset.sum_mul]
        have hpow_eq : ‖α‖ ^ d_max = ‖α‖ * ‖α‖ ^ (d_max - 1) := by
          conv_lhs => rw [show d_max = (d_max - 1) + 1 by omega, pow_succ']
        rw [hpow_eq, ← mul_assoc] at hlead_bound
        have hdiv_le : (‖c₀‖ / 2) * ‖α‖ ≤ B_sum :=
          le_of_mul_le_mul_right hlead_bound (by positivity)
        have hα_le : ‖α‖ ≤ B_sum / (‖c₀‖ / 2) := (le_div_iff₀' hc₀_pos).mpr hdiv_le
        dsimp [R_big] at hge; linarith
    have ha_sphere_ne : ∀ z ∈ ball z₀ δ, ∀ ζ ∈ sphere (0 : ℂ) R_big, (a_z z).eval ζ ≠ 0 := by
      intro z hz ζ hζ h0
      have ha_ne : a_z z ≠ 0 := fun h ↦ by have := ha0_z z; simp [h] at this
      have hmem := hroots_in_big z hz ζ ((Polynomial.mem_roots ha_ne).mpr h0)
      rw [Metric.mem_ball, dist_zero_right] at hmem
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      linarith
    -- Positive root power sums `∑ α^m` (`m ≥ 1`) are analytic at `z₀` via contour on `|ζ| = R_big`.
    have hpsum_pos_an : ∀ m : ℕ, 1 ≤ m → AnalyticAt ℂ
        (fun z : Fin n → ℂ ↦ ((a_z z).roots.map (· ^ m)).sum) z₀ := by
      intro m _
      have hu_an : AnalyticOnNhd ℂ u univ := fun w _ ↦
        hu.differentiableOn.analyticAt_of_finiteDimensional univ_mem
      have hfderiv_an : AnalyticOnNhd ℂ (fderiv ℂ u) univ := fun w _ ↦
        (hu.fderiv_of_finiteDimensional.differentiableOn).analyticAt_of_finiteDimensional univ_mem
      have hana_int : AnalyticAt ℂ
          (fun z : Fin n → ℂ ↦ ∮ ζ in C(0, R_big), ζ ^ m *
            (fderiv ℂ u (ζ • z) z / u (ζ • z))) z₀ := by
        refine TauCeti.analyticAt_circleIntegral (R := R_big) (c := 0)
          (f := fun p : (Fin n → ℂ) × ℂ ↦ p.2 ^ m *
            (fderiv ℂ u (p.2 • p.1) p.1 / u (p.2 • p.1))) fun ζ hζ ↦ ?_
        rw [abs_of_pos hR_big_pos] at hζ
        have h1 : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ p.2 ^ m) (z₀, ζ) :=
          analyticAt_snd.pow m
        have hsmul_an : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ p.2 • p.1) (z₀, ζ) :=
          analyticAt_snd.smul analyticAt_fst
        have h2 : AnalyticAt ℂ
            (fun p : (Fin n → ℂ) × ℂ ↦ fderiv ℂ u (p.2 • p.1) p.1) (z₀, ζ) := by
          have hsing : ∀ i : Fin n,
              (fun j : Fin n ↦ if i = j then (1 : ℂ) else 0) = Pi.single i 1 := fun i ↦ by
            ext j; simp [Pi.single_apply, eq_comm]
          have heq_sum : (fun p : (Fin n → ℂ) × ℂ ↦ fderiv ℂ u (p.2 • p.1) p.1) =
              fun p ↦ ∑ i : Fin n, p.1 i * fderiv ℂ u (p.2 • p.1) (Pi.single i 1) := by
            ext p
            conv_lhs => arg 2; rw [pi_eq_sum_univ p.1]
            simp [hsing, map_sum, map_smul, smul_eq_mul]
          rw [heq_sum]
          refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
          refine (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt
            _).comp analyticAt_fst).mul ?_
          exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt _).comp
            (AnalyticAt.comp (g := fderiv ℂ u) (f := fun p : (Fin n → ℂ) × ℂ ↦ p.2 • p.1)
              (hfderiv_an _ trivial) hsmul_an)
        have h3 : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ u (p.2 • p.1)) (z₀, ζ) :=
          AnalyticAt.comp (g := u) (f := fun p : (Fin n → ℂ) × ℂ ↦ p.2 • p.1)
            (hu_an _ trivial) hsmul_an
        have h3_ne : u (ζ • z₀) ≠ 0 := by
          rw [hu_z z₀ ζ]
          exact mul_ne_zero (ha_sphere_ne z₀ (mem_ball_self hδ) ζ hζ) (Complex.exp_ne_zero _)
        exact h1.mul (h2.div h3 h3_ne)
      refine (hana_int.const_smul (c := (2 * Real.pi * Complex.I : ℂ)⁻¹)).congr ?_
      filter_upwards [ball_mem_nhds z₀ hδ] with z hz
      have hderiv_eq : ∀ ζ : ℂ, deriv (fun s : ℂ ↦ u (s • z)) ζ = fderiv ℂ u (ζ • z) z := fun ζ ↦ by
        have hd1' : HasDerivAt (fun s : ℂ ↦ s • z) z ζ := by
          simpa using (hasDerivAt_id ζ).smul_const z
        exact ((hu (ζ • z)).hasFDerivAt.comp_hasDerivAt ζ hd1').deriv
      have hlog_expr : ∀ ζ ∈ sphere (0 : ℂ) R_big,
          fderiv ℂ u (ζ • z) z / u (ζ • z) =
            ((a_z z).roots.map (fun α : ℂ ↦ (ζ - α)⁻¹)).sum + (p_z z).derivative.eval ζ := by
        intro ζ hζ
        rw [← hderiv_eq ζ]
        exact logDeriv_poly_mul_cexp (ha0_z z) (hu_z z) (ha_sphere_ne z hz ζ hζ)
          (fun α hα h_eq ↦ ha_sphere_ne z hz ζ hζ (by
            have ha_ne : a_z z ≠ 0 := fun h ↦ by have := ha0_z z; simp [h] at this
            rw [h_eq]; exact (Polynomial.mem_roots ha_ne).mp hα))
      have hcongr : EqOn
          (fun ζ : ℂ ↦ ζ ^ m * (fderiv ℂ u (ζ • z) z / u (ζ • z)))
          (fun ζ : ℂ ↦ ((a_z z).roots.map (fun α : ℂ ↦ ζ ^ m * (ζ - α)⁻¹)).sum +
            ζ ^ m * (p_z z).derivative.eval ζ) (sphere 0 R_big) := fun ζ hζ ↦ by
        dsimp only; rw [hlog_expr ζ hζ, mul_add, Multiset.sum_map_mul_left]
      change (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        (∮ ζ in C(0, R_big), ζ ^ m * (fderiv ℂ u (ζ • z) z / u (ζ • z))) = _
      rw [circleIntegral.integral_congr hR_big_pos.le hcongr]
      -- Integral of polynomial part `ζ^m * (p_z z)'(ζ)` over `|ζ| = R_big` vanishes.
      have hci_p : CircleIntegrable
          (fun ζ : ℂ ↦ ζ ^ m * (p_z z).derivative.eval ζ) 0 R_big :=
        ((continuousOn_id.pow m).mul
          (p_z z).derivative.continuous.continuousOn).circleIntegrable hR_big_pos.le
      have hint_p : (∮ ζ in C(0, R_big), ζ ^ m * (p_z z).derivative.eval ζ) = 0 := by
        let q := (p_z z).derivative
        have hq_exp : ∀ ζ : ℂ, ζ ^ m * q.eval ζ =
            ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * (ζ - 0) ^ ((m + j : ℕ) : ℤ) := by
          intro ζ
          rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [sub_zero, zpow_natCast, pow_add]
          ring
        simp_rw [show (p_z z).derivative = q from rfl, hq_exp]
        have hint_sum_idx : ∀ s_idx : Finset ℕ,
            (∮ ζ in C(0, R_big), ∑ j ∈ s_idx, q.coeff j * (ζ - 0) ^ ((m + j : ℕ) : ℤ)) = 0 := by
          intro s_idx
          induction s_idx using Finset.induction_on with
          | empty => simp [circleIntegral, intervalIntegral.integral_zero]
          | insert j s hj ih =>
            have hci_j : CircleIntegrable
                (fun ζ : ℂ ↦ q.coeff j * (ζ - 0) ^ ((m + j : ℕ) : ℤ)) 0 R_big :=
              (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow
                (m + j))).circleIntegrable hR_big_pos.le
            have hci_s : CircleIntegrable
                (fun ζ : ℂ ↦ ∑ i ∈ s, q.coeff i * (ζ - 0) ^ ((m + i : ℕ) : ℤ)) 0 R_big := by
              clear hj ih
              induction s using Finset.induction_on with
              | empty => simp [circleIntegrable_const]
              | insert i s' hi' ih' =>
                simp_rw [Finset.sum_insert hi']
                exact (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow
                  (m + i))).circleIntegrable hR_big_pos.le |>.add ih'
            have hne_m1 : ((m + j : ℕ) : ℤ) ≠ -1 := by omega
            have hint_j : (∮ ζ in C(0, R_big), q.coeff j * (ζ - 0) ^ ((m + j : ℕ) : ℤ)) = 0 := by
              rw [circleIntegral.integral_const_mul,
                circleIntegral.integral_sub_zpow_of_ne hne_m1 0 0 R_big, mul_zero]
            simp_rw [Finset.sum_insert hj]
            rw [circleIntegral.integral_add hci_j hci_s, hint_j, ih, zero_add]
        exact hint_sum_idx _
      -- Integral of pole sum `(2πi)⁻¹ ∮ ζ^m ∑ (ζ - α)⁻¹ dζ` equals `∑ α^m` by Cauchy's formula.
      have hpole_ind : ∀ s : Multiset ℂ, (∀ α ∈ s, α ∈ ball (0 : ℂ) R_big) →
          CircleIntegrable (fun ζ : ℂ ↦ (s.map fun α : ℂ ↦ ζ ^ m * (ζ - α)⁻¹).sum) 0 R_big ∧
          (2 * Real.pi * Complex.I : ℂ)⁻¹ *
            (∮ ζ in C(0, R_big), (s.map fun α : ℂ ↦ ζ ^ m * (ζ - α)⁻¹).sum) =
            (s.map (· ^ m)).sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty =>
          intro _
          refine ⟨circleIntegrable_const 0 0 R_big, ?_⟩
          simp [circleIntegral, intervalIntegral.integral_zero]
        | cons α s ih =>
          intro hs
          have hα_in : α ∈ ball (0 : ℂ) R_big := hs α (Multiset.mem_cons_self _ _)
          obtain ⟨hci_s, hint_s⟩ := ih fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ)
          have hci_α : CircleIntegrable (fun ζ : ℂ ↦ ζ ^ m * (ζ - α)⁻¹) 0 R_big :=
            ((continuousOn_id.pow m).mul
              ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦
                sub_ne_zero.mpr fun h ↦ by
                  dsimp at h; subst h
                  rw [Metric.mem_sphere, dist_zero_right] at hζ
                  rw [Metric.mem_ball, dist_zero_right] at hα_in
                  linarith)).circleIntegrable hR_big_pos.le
          have hcauchy : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
              (∮ ζ in C(0, R_big), ζ ^ m * (ζ - α)⁻¹) = α ^ m := by
            have hcf := (((differentiable_id : Differentiable ℂ (fun ζ : ℂ ↦ ζ)).pow
              m).differentiableOn.diffContOnCl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hα_in
            simpa [smul_eq_mul, mul_comm] using hcf
          refine ⟨?_, ?_⟩
          · simp only [Multiset.map_cons, Multiset.sum_cons]; exact hci_α.add hci_s
          · simp only [Multiset.map_cons, Multiset.sum_cons]
            rw [circleIntegral.integral_add hci_α hci_s, mul_add, hcauchy, hint_s]
      obtain ⟨hci_poles, hint_poles⟩ := hpole_ind (a_z z).roots (hroots_in_big z hz)
      rw [circleIntegral.integral_add hci_poles hci_p, hint_p, add_zero, hint_poles]
    -- Elementary symmetric polynomials of roots are analytic at `z₀` via Newton's identities.
    have hes_an : ∀ l : ℕ, AnalyticAt ℂ
        (fun z : Fin n → ℂ ↦ (a_z z).roots.esymm l) z₀ := by
      intro l
      have hnc_eq : (fun z : Fin n → ℂ ↦ (a_z z).roots.esymm l) =
          fun z : Fin n → ℂ ↦
            TauCeti.newtonCoeff (fun j ↦ ((a_z z).roots.map (· ^ j)).sum) l :=
        funext fun z ↦ (TauCeti.newtonCoeff_sum_map_pow _ l).symm
      rw [hnc_eq]
      induction l using Nat.strong_induction_on with
      | _ l ih =>
        rcases eq_or_ne l 0 with rfl | hl; · simpa using analyticAt_const
        have heq : (fun z : Fin n → ℂ ↦
              TauCeti.newtonCoeff (fun j ↦ ((a_z z).roots.map (· ^ j)).sum) l) =
            fun z : Fin n → ℂ ↦ ((l : ℂ)⁻¹ * (-1) ^ (l + 1)) *
              ∑ a ∈ ((Finset.antidiagonal l).filter fun p ↦ p.1 < l).attach,
                ((-1) ^ a.val.1 *
                  TauCeti.newtonCoeff (fun j ↦ ((a_z z).roots.map (· ^ j)).sum) a.val.1 *
                  ((a_z z).roots.map (· ^ a.val.2)).sum) := by
          ext z; rw [TauCeti.newtonCoeff_of_ne_zero _ hl, mul_assoc]; congr 2
          exact (Finset.sum_attach (M := ℂ)
            ((Finset.antidiagonal l).filter fun p : ℕ × ℕ ↦ p.1 < l) _).symm
        rw [heq]
        refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a _ ↦ ?_)
        obtain ⟨hak, hlt⟩ := Finset.mem_filter.mp a.property; rw [Finset.mem_antidiagonal] at hak
        have ih' : AnalyticAt ℂ
            (fun z : Fin n → ℂ ↦
              TauCeti.newtonCoeff (fun j ↦ ((a_z z).roots.map (· ^ j)).sum) a.val.1) z₀ := by
          simpa [hnc_eq] using ih a.val.1 hlt
        exact (analyticAt_const.mul ih').mul (hpsum_pos_an a.val.2 (by omega))
    -- Express `(a_z z).coeff k` rationally in terms of `(a_z z).roots.esymm` on `ball z₀ δ`.
    have hvieta : ∀ (s : Multiset ℂ) (j : ℕ),
        ((s.map fun α : ℂ ↦ Polynomial.X - Polynomial.C α).prod).coeff j =
          if j ≤ Multiset.card s then
            (-1 : ℂ) ^ (Multiset.card s - j) * s.esymm (Multiset.card s - j)
          else 0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro j
        rcases eq_or_ne j 0 with rfl | hj
        · simp
        · simp [Polynomial.coeff_one, hj]
      | cons α t ih =>
        intro j
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
          sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_ne j 0 with rfl | hj
        · simp only [↓reduceIte, Nat.zero_le, tsub_zero, ih 0, Polynomial.coeff_X_mul_zero]
          rw [Multiset.esymm_cons, Multiset.esymm_of_card_lt (Nat.lt_succ_self _),
            zero_add, pow_succ']
          ring
        · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
          have hsub : Multiset.card t + 1 - (l + 1) = Multiset.card t - l := by omega
          rw [Polynomial.coeff_X_mul, hsub, ih l, ih (l + 1)]
          by_cases hlt : l < Multiset.card t
          · have hl1 : l + 1 ≤ Multiset.card t := hlt
            have hl2 : l ≤ Multiset.card t := Nat.le_of_lt hlt
            have hl3 : l + 1 ≤ Multiset.card t + 1 := Nat.succ_le_succ hl2
            simp only [hl1, hl2, hl3, ↓reduceIte]
            have hdiff2 : Multiset.card t - l = (Multiset.card t - (l + 1)) + 1 := by omega
            rw [hdiff2, Multiset.esymm_cons, pow_succ']
            ring
          · by_cases heq_c : l = Multiset.card t
            · subst heq_c
              simp
            · have hgt1 : ¬(l + 1 ≤ Multiset.card t) := by omega
              have hgt2 : ¬(l ≤ Multiset.card t) := by omega
              have hgt3 : ¬(l + 1 ≤ Multiset.card t + 1) := by omega
              simp [hgt1, hgt2, hgt3]
    let monicCoeff : ℕ → (Fin n → ℂ) → ℂ := fun j z ↦
      if j ≤ d_max then (-1 : ℂ) ^ (d_max - j) * (a_z z).roots.esymm (d_max - j) else 0
    have hmonic_an : ∀ j : ℕ, AnalyticAt ℂ (monicCoeff j) z₀ := by
      intro j
      dsimp only [monicCoeff]
      split_ifs
      · exact analyticAt_const.mul (hes_an (d_max - j))
      · exact analyticAt_const
    have ha_monic_rel : ∀ (z : Fin n → ℂ) (j : ℕ), z ∈ ball z₀ δ →
        (a_z z).coeff j = (a_z z).coeff d_max * monicCoeff j z := by
      intro z j hz
      have hdeg_z : (a_z z).natDegree = d_max := ha_deg_δ z hz
      have hsplits : (a_z z).Splits := by
        simpa using (IsAlgClosed.splits_domain (a_z z) :
          (Polynomial.map (algebraMap ℂ ℂ) (a_z z)).Splits)
      have hsplit : a_z z = Polynomial.C ((a_z z).coeff d_max) *
          ((a_z z).roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod := by
        have h := hsplits.eq_prod_roots
        rwa [Polynomial.leadingCoeff, hdeg_z] at h
      have hcard_roots : Multiset.card (a_z z).roots = d_max := by
        rw [← hdeg_z]; exact Polynomial.splits_iff_card_roots.mp hsplits
      conv_lhs => rw [hsplit, Polynomial.coeff_C_mul]
      rw [hvieta (a_z z).roots j, hcard_roots]
    have hmonic0_ne : monicCoeff 0 z₀ ≠ 0 := by
      intro h0
      have h1 := ha_monic_rel z₀ 0 (mem_ball_self hδ)
      rw [h0, mul_zero] at h1
      have ha0 : (a_z z₀).coeff 0 = 1 :=
        (Polynomial.coeff_zero_eq_eval_zero (a_z z₀)).trans (ha0_z z₀)
      exact one_ne_zero (ha0 ▸ h1)
    have hcoeff_eq_quot : (fun z : Fin n → ℂ ↦ (a_z z).coeff k) =ᶠ[𝓝 z₀]
        fun z : Fin n → ℂ ↦ (monicCoeff 0 z)⁻¹ * monicCoeff k z := by
      filter_upwards [ball_mem_nhds z₀ hδ] with z hz
      have h0 := ha_monic_rel z 0 hz
      have ha0 : (a_z z).coeff 0 = 1 :=
        (Polynomial.coeff_zero_eq_eval_zero (a_z z)).trans (ha0_z z)
      rw [ha0] at h0
      have hlead_eq : (a_z z).coeff d_max = (monicCoeff 0 z)⁻¹ :=
        eq_inv_of_mul_eq_one_left h0.symm
      rw [ha_monic_rel z k hz, hlead_eq]
    exact (((hmonic_an 0).inv hmonic0_ne).mul (hmonic_an k)).congr
      hcoeff_eq_quot.symm |>.differentiableAt
  have hcoeff_poly : ∀ k : ℕ, ∃ C_k : MvPolynomial (Fin n) ℂ,
      ∀ z : Fin n → ℂ, (a_z z).coeff k = MvPolynomial.eval z C_k := by
    intro k
    obtain ⟨ft, hft_diff, hft_eq⟩ := exists_differentiable_eqOn_of_ne_poly_zero hE_dmax_ne
      (fun z ↦ ⟨1, zero_lt_one, BddAbove.mono (Set.image_mono ball_subset_closedBall)
        ((isCompact_closedBall z 1).bddAbove_image (hcoeff_cont k).norm.continuousOn)⟩)
      (hcoeff_diff_on k)
    have hft_all : ∀ z : Fin n → ℂ, ft z = (a_z z).coeff k := by
      intro z
      refine tendsto_nhds_unique_of_frequently_eq hft_diff.continuous.continuousAt
        (hcoeff_cont k).continuousAt ?_
      rw [Filter.frequently_iff]; intro W hW
      obtain ⟨w, hwE, hwW⟩ := (dense_ne_mvPolynomial_eval hE_dmax_ne).inter_nhds_nonempty hW
      exact ⟨w, hwW, hft_eq w hwE⟩
    obtain ⟨Ck, _, hCk⟩ := hcoeff_bound k
    obtain ⟨C_k, hC_k⟩ := exists_mvPolynomial_eval_of_poly_bound hft_diff
      (fun z ↦ by rw [hft_all z]; exact hCk z)
    exact ⟨C_k, fun z ↦ by rw [← hft_all z, hC_k z]⟩
  choose C_k hC_k using hcoeff_poly
  let Q₁ : MvPolynomial (Fin n) ℂ := ∑ k ∈ Finset.range (D + 1), C_k k
  have hQ₁_eval : ∀ z : Fin n → ℂ, MvPolynomial.eval z Q₁ = (a_z z).eval 1 := fun z ↦ by
    simp only [Q₁, map_sum, ← hC_k]
    simpa using (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hadeg_z z)) 1).symm
  exact ⟨Q₁, a_z, b_z, p_z, hab_z, ha0_z, hadeg_z, hQ₁_eval, hu_z, hv_z,
    ⟨B_r, hBr1, hBr⟩, ha_eval_cont⟩

end SliceFactorization

end Complex
