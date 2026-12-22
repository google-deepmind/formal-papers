module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Shifted Legendre Polynomial Projection, Algebraic Jackson Bounds, and Sobolev Rates on `[0, 1]`

Develops the $L^2([0, 1])$-orthonormal shifted Legendre basis
`Polynomial.shiftedLegendreOrthonormal`, the finite-dimensional Legendre orthogonal projection
`Polynomial.legendreProj`, the algebraic Jackson theorem on `[0, 1]` for $C^k([0, 1])$, and exact
integration-by-parts identities and uniform/Sobolev error bounds for $W^{1,2}(0, 1)$ and
$W^{k,2}(0, 1)$.

## Main declarations

* `Polynomial.shiftedLegendreOrthonormal`, `Polynomial.integral_shiftedLegendreOrthonormal_mul`,
  `Polynomial.abs_legendre_eval_le_one`, `Polynomial.abs_shiftedLegendreOrthonormal_le`,
  `Polynomial.derivative_legendre_succ_two_sub`.
* `Polynomial.legendreIP`, `Polynomial.legendreCoeff`, `Polynomial.legendreProj`,
  `Polynomial.integral_sub_legendreProj_mul_eval`,
  `Polynomial.integral_sub_legendreProj_sq_add_sum_sq`,
  `Polynomial.integral_sub_legendreProj_sq_le_of_degree_lt`,
  `Polynomial.tendsto_integral_sub_legendreProj_sq`.
* `Polynomial.exists_poly_abs_sub_eval_le_of_contDiffOn`,
  `Polynomial.sqrt_integral_sub_legendreProj_sq_le_of_contDiffOn`.
* `Polynomial.legendreIP_intervalRepresentativeL_eq`,
  `Polynomial.eval_one_sub_legendreProj_intervalRepresentativeL_eq`,
  `Polynomial.eval_one_sub_legendreProj_eq_of_contDiffOn`,
  `Polynomial.abs_sub_legendreProj_le_of_w1p`,
  `Polynomial.abs_intervalRepresentativeL_le_of_integral_eq_zero`,
  `Polynomial.abs_legendreProj_le_two_mul_norm_of_integral_eq_zero`,
  `Polynomial.sqrt_integral_sub_legendreProj_sq_le_of_wkp`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Real Topology ENNReal

namespace Polynomial

section OrthonormalShiftedLegendre

/-- The `m`-th $L^2([0, 1])$-orthonormal shifted Legendre polynomial
$\varphi_m(x) = \sqrt{2m + 1}\, P_m(2x - 1)$. -/
def shiftedLegendreOrthonormal (m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * (m : ℝ) + 1) * (legendre m).eval (2 * x - 1)
lemma shiftedLegendreOrthonormal_def (m : ℕ) : shiftedLegendreOrthonormal m =
    fun x ↦ Real.sqrt (2 * (m : ℝ) + 1) * (legendre m).eval (2 * x - 1) := rfl
@[grind =] lemma shiftedLegendreOrthonormal_apply (m : ℕ) (x : ℝ) : shiftedLegendreOrthonormal m x =
    Real.sqrt (2 * (m : ℝ) + 1) * (legendre m).eval (2 * x - 1) := rfl
@[simp, grind =] theorem shiftedLegendreOrthonormal_zero (x : ℝ) :
    shiftedLegendreOrthonormal 0 x = 1 := by simp [shiftedLegendreOrthonormal_apply]
@[simp, grind =] theorem shiftedLegendreOrthonormal_one (m : ℕ) :
    shiftedLegendreOrthonormal m 1 = Real.sqrt (2 * (m : ℝ) + 1) := by
  have h1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
  rw [shiftedLegendreOrthonormal_apply, h1, legendre_eval_one, mul_one]
@[simp, grind =] theorem shiftedLegendreOrthonormal_eval_zero (m : ℕ) :
    shiftedLegendreOrthonormal m 0 = (-1 : ℝ) ^ m * Real.sqrt (2 * (m : ℝ) + 1) := by
  rw [shiftedLegendreOrthonormal_apply, show (2 : ℝ) * 0 - 1 = -1 by ring, legendre_eval_neg_one,
    mul_comm]
@[fun_prop] theorem continuous_shiftedLegendreOrthonormal (m : ℕ) :
    Continuous (shiftedLegendreOrthonormal m) := by rw [shiftedLegendreOrthonormal_def]; fun_prop

/-- Orthogonality and $L^2([-1, 1])$ normalization of classical real Legendre polynomials. -/
theorem integral_legendre_mul_legendre (m k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (legendre m).eval t * (legendre k).eval t =
      if m = k then 2 / (2 * (m : ℝ) + 1) else 0 := by
  rw [show (fun t : ℝ ↦ (legendre m).eval t * (legendre k).eval t) =
      fun t ↦ Real.assocLegendre m 0 t * Real.assocLegendre k 0 t by ext t; simp]
  split_ifs with hmk
  · subst hmk; simpa [Nat.factorial_ne_zero] using
      SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_self (n := m) (m := 0) (by simp)
  · exact SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne 0 hmk
private theorem integral_legendre_shift_mul (m k : ℕ) :
    ∫ x in (0 : ℝ)..1, (legendre m).eval (2 * x - 1) * (legendre k).eval (2 * x - 1) =
      if m = k then (2 * (m : ℝ) + 1)⁻¹ else 0 := by
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (fun t ↦ (legendre m).eval t * (legendre k).eval t) (by norm_num : (2 : ℝ) ≠ 0) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul] at hsub
  rw [hsub, integral_legendre_mul_legendre]; split_ifs <;> [ring; simp]

/-- $L^2([0, 1])$-orthonormality of `Polynomial.shiftedLegendreOrthonormal`. -/
theorem integral_shiftedLegendreOrthonormal_mul (m k : ℕ) :
    ∫ x in (0 : ℝ)..1, shiftedLegendreOrthonormal m x * shiftedLegendreOrthonormal k x =
      if m = k then 1 else 0 := by
  rw [show (fun x : ℝ ↦ shiftedLegendreOrthonormal m x * shiftedLegendreOrthonormal k x) =
      fun x ↦ (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) *
        ((legendre m).eval (2 * x - 1) * (legendre k).eval (2 * x - 1)) by
        ext x; rw [shiftedLegendreOrthonormal_apply, shiftedLegendreOrthonormal_apply]; ring,
    intervalIntegral.integral_const_mul, integral_legendre_shift_mul]
  split_ifs with hmk
  · subst hmk; have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  · simp

/-- Classical uniform bound $|P_m(t)| \le 1$ on $[-1, 1]$ via monotonicity of the Sturm–Liouville
energy $(1 - t^2) P_m'(t)^2 + m(m + 1) P_m(t)^2$. -/
theorem abs_legendre_eval_le_one (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(legendre m).eval t| ≤ 1 := by
  suffices hnn : ∀ s ∈ Set.Icc (0 : ℝ) 1, |(legendre m).eval s| ≤ 1 by
    rcases le_total 0 t with ht0 | ht0
    · exact hnn t ⟨ht0, ht.2⟩
    · have hneg := hnn (-t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [legendre_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hneg
  intro s hs; rcases eq_or_ne m 0 with rfl | hm0; · simp
  let P := legendre m; let P' := derivative P
  let E : ℝ → ℝ := fun x ↦ (1 - x ^ 2) * (P'.eval x) ^ 2 + (m : ℝ) * (m + 1) * (P.eval x) ^ 2
  have hderiv (x : ℝ) : HasDerivAt E (2 * x * (P'.eval x) ^ 2) x := by
    refine (((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv
      (show (0 : ℝ) - 2 * x ^ (2 - 1) = -2 * x by ring)).mul ((P'.hasDerivAt x).pow 2)).add
      (((P.hasDerivAt x).pow 2).const_mul ((m : ℝ) * (m + 1)))).congr_deriv ?_
    have hode := congr_arg (eval x) (legendre_ode m)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero,
      Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hode
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    linear_combination 2 * P'.eval x * hode
  have hEs : E s ≤ E 1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hderiv x).deriv, interior_Icc] at *; have := hx.1; positivity)
    hs ⟨zero_le_one, le_rfl⟩ hs.2
  have hE1 : E 1 = (m : ℝ) * (m + 1) := by dsimp [E, P]; rw [legendre_eval_one]; ring
  have hterm : 0 ≤ (1 - s ^ 2) * (P'.eval s) ^ 2 :=
    mul_nonneg (by nlinarith [hs.1, hs.2]) (sq_nonneg _)
  have hm_pos : (0 : ℝ) < (m : ℝ) * (m + 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) (by positivity)
  exact abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; nlinarith [hEs, hE1, hterm, hm_pos])

/-- Pointwise bound $|\varphi_m(x)| \le \sqrt{2m + 1}$ for $x \in [0, 1]$. -/
theorem abs_shiftedLegendreOrthonormal_le (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |shiftedLegendreOrthonormal m x| ≤ Real.sqrt (2 * (m : ℝ) + 1) := by
  rw [shiftedLegendreOrthonormal_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left
    (abs_legendre_eval_le_one m ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

private lemma eval_sum_C_mul {n : ℕ} (c : ℕ → ℝ) (q : ℕ → ℝ[X]) (t : ℝ) :
    (∑ k ∈ Finset.range n, C (c k) * q k).eval t = ∑ k ∈ Finset.range n, c k * (q k).eval t := by
  simpa only [coe_evalRingHom, eval_mul, eval_C] using
    map_sum (evalRingHom t) (fun k ↦ C (c k) * q k) (Finset.range n)
private lemma degree_lt_of_natDegree_lt {p : ℝ[X]} {n : ℕ} (h : p = 0 ∨ p.natDegree < n) :
    p.degree < (n : WithBot ℕ) := by
  rcases h with rfl | h <;> [simp; (by_cases hp0 : p = 0 <;> [simp [hp0];
    rwa [degree_eq_natDegree hp0, Nat.cast_lt]])]

/-- Every polynomial of degree `< n` is a linear combination of `legendre k` (`k < n`). -/
theorem exists_eq_sum_legendre {p : ℝ[X]} {n : ℕ} (hp : p.degree < (n : WithBot ℕ)) :
    ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range n, C (c k) * legendre k := by
  induction n generalizing p with
  | zero =>
    have hp0 : p = 0 := by by_contra hne; rw [degree_eq_natDegree hne, Nat.cast_lt] at hp; omega
    exact ⟨fun _ ↦ 0, by simp [hp0]⟩
  | succ n ih =>
    by_cases hlt : p.degree < (n : WithBot ℕ)
    · obtain ⟨c, hc⟩ := ih hlt; refine ⟨fun k ↦ if k < n then c k else 0, ?_⟩
      rw [Finset.sum_range_succ]; simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero]
      rw [hc]; exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    · have hp_ne : p ≠ 0 := by rintro rfl; exact hlt (by simp)
      have hdeg : p.natDegree = n := by
        rw [degree_eq_natDegree hp_ne] at hp hlt
        have := Nat.cast_lt.mp hp; have : ¬ p.natDegree < n := fun h ↦ hlt (Nat.cast_lt.mpr h)
        omega
      let α : ℝ := p.leadingCoeff / (legendre n).leadingCoeff; let q : ℝ[X] := p - C α * legendre n
      have hq_deg : q.degree < (n : WithBot ℕ) := by
        by_cases hq0 : q = 0
        · exact degree_lt_of_natDegree_lt (Or.inl hq0)
        · refine degree_lt_of_natDegree_lt (Or.inr (lt_of_le_of_ne ((natDegree_sub_le _ _).trans
            (max_le hdeg.le ((natDegree_C_mul_le _ _).trans (natDegree_legendre n).le)))
            fun hq_eq ↦ leadingCoeff_ne_zero.mpr hq0 ?_))
          rw [leadingCoeff, hq_eq]; simp only [q, coeff_sub, coeff_C_mul,
            show p.coeff n = p.leadingCoeff by rw [← hdeg, coeff_natDegree],
            show (legendre n).coeff n = (legendre n).leadingCoeff by
              rw [leadingCoeff, natDegree_legendre], α]
          field_simp [leadingCoeff_ne_zero.mpr (legendre_ne_zero n)]; ring
      obtain ⟨c, hc⟩ := ih hq_deg; refine ⟨fun k ↦ if k < n then c k else α, ?_⟩
      rw [Finset.sum_range_succ]; simp only [lt_irrefl, ↓reduceIte]
      rw [show ∑ k ∈ Finset.range n, C (if k < n then c k else α) * legendre k = q by
        rw [hc]; exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]]
      dsimp only [q]; abel

/-- Telescoping derivative identity `P_{n+2}' - P_n' = (2n + 3) P_{n+1}` for real Legendre
polynomials. -/
theorem derivative_legendre_succ_two_sub (n : ℕ) :
    derivative (legendre (n + 2)) - derivative (legendre n) =
      C (2 * (n : ℝ) + 3) * legendre (n + 1) := by
  let F : ℝ[X] := legendre (n + 2) - legendre n
  let D : ℝ[X] := derivative (legendre (n + 2)) - derivative (legendre n)
  obtain ⟨c, hc⟩ := exists_eq_sum_legendre (n := n + 2) (p := D) <| degree_lt_of_natDegree_lt <|
    Or.inr <| (natDegree_sub_le _ _).trans_lt <| max_lt
      ((natDegree_derivative_le _).trans_lt (by rw [natDegree_legendre]; omega))
      ((natDegree_derivative_le _).trans_lt (by rw [natDegree_legendre]; omega))
  have hint_sum (m : ℕ) (d : ℕ → ℝ) (k : ℕ) :
      ∫ t in (-1 : ℝ)..1, (∑ j ∈ Finset.range m, C (d j) * legendre j).eval t *
          (legendre k).eval t = if k < m then d k * (2 / (2 * (k : ℝ) + 1)) else 0 := by
    rw [show (fun t ↦ (∑ j ∈ Finset.range m, C (d j) * legendre j).eval t * (legendre k).eval t) =
        fun t ↦ ∑ j ∈ Finset.range m, d j * ((legendre j).eval t * (legendre k).eval t) by
        ext t; rw [eval_sum_C_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum fun j _ ↦ (by fun_prop : Continuous fun t ↦
        d j * ((legendre j).eval t * (legendre k).eval t)).intervalIntegrable (-1) 1]
    simp_rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
    split_ifs with hkm
    · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [hjk])
        (fun hk ↦ absurd (Finset.mem_range.mpr hkm) hk)]; simp
    · exact Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj; simp [show j ≠ k by omega]
  have hc_zero : ∀ k < n + 1, c k = 0 := fun k hk ↦ by
    obtain ⟨d, hd⟩ := exists_eq_sum_legendre (n := n) (p := derivative (legendre k)) <| by
      rcases eq_or_ne k 0 with rfl | hk0 <;> [simp; exact degree_lt_of_natDegree_lt (Or.inr
        ((natDegree_derivative_le _).trans_lt (by rw [natDegree_legendre]; omega)))]
    have h1 : IntervalIntegrable (fun t ↦ D.eval t * (legendre k).eval t) volume (-1) 1 :=
      (by fun_prop : Continuous fun t ↦ _).intervalIntegrable (-1) 1
    have h2 : IntervalIntegrable (fun t ↦ F.eval t * (derivative (legendre k)).eval t)
        volume (-1) 1 := (by fun_prop : Continuous fun t ↦ _).intervalIntegrable (-1) 1
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
      (f := fun t ↦ F.eval t * (legendre k).eval t)
      (f' := fun t ↦ D.eval t * (legendre k).eval t + F.eval t * (derivative (legendre k)).eval t)
      (fun t _ ↦ by
        simpa only [D, ← derivative_sub] using (F.hasDerivAt t).fun_mul ((legendre k).hasDerivAt t))
      (h1.add h2)
    rw [intervalIntegral.integral_add h1 h2,
      show F.eval 1 = 0 by dsimp [F]; rw [eval_sub, legendre_eval_one, legendre_eval_one, sub_self],
      show F.eval (-1) = 0 by
        dsimp [F]; rw [eval_sub, legendre_eval_neg_one, legendre_eval_neg_one, pow_add]; norm_num,
      show ∫ t in (-1 : ℝ)..1, F.eval t * (derivative (legendre k)).eval t = 0 by
        rw [hd, show (fun t ↦ F.eval t * (∑ j ∈ Finset.range n, C (d j) * legendre j).eval t) =
            fun t ↦ (∑ j ∈ Finset.range n, C (d j) * legendre j).eval t * (legendre (n + 2)).eval t
              - (∑ j ∈ Finset.range n, C (d j) * legendre j).eval t * (legendre n).eval t by
            ext t; simp only [F, eval_sub]; ring,
          intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun t ↦ _).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun t ↦ _).intervalIntegrable _ _),
          hint_sum, hint_sum]; simp [show ¬ (n + 2 < n) by omega], hc, hint_sum] at hibp
    simp only [show k < n + 2 by omega, ↓reduceIte, zero_mul, sub_self, add_zero] at hibp
    exact (mul_eq_zero.mp hibp).resolve_right (by positivity)
  have hD_eq : D = C (c (n + 1)) * legendre (n + 1) := by
    rw [hc, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
      rw [hc_zero k (Finset.mem_range.mp hk), map_zero, zero_mul], zero_add]
  have hd1 (m : ℕ) : (derivative (legendre m)).eval 1 = (m : ℝ) * (m + 1) / 2 := by
    have hode := congr_arg (eval (1 : ℝ)) (legendre_ode m)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero,
      Function.iterate_succ_apply', Function.iterate_zero, id_eq, legendre_eval_one] at hode
    linarith
  have hc_val : c (n + 1) = 2 * (n : ℝ) + 3 := by
    have h1 := congr_arg (eval (1 : ℝ)) hD_eq
    simp only [D, eval_sub, eval_mul, eval_C, legendre_eval_one, mul_one, hd1] at h1
    push_cast at h1; linarith
  simpa only [D, hc_val] using hD_eq
end OrthonormalShiftedLegendre
section LegendreProjection

private lemma intervalIntegrable_sub_sq {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1)
    (hg : Continuous g) : IntervalIntegrable (fun x ↦ (f x - g x) ^ 2) volume 0 1 := by
  rw [show (fun x ↦ (f x - g x) ^ 2) = fun x ↦ (f x) ^ 2 - 2 * (f x * g x) + (g x) ^ 2 by
    ext x; ring]
  exact (hf2.sub ((hf.mul_continuousOn hg.continuousOn).const_mul 2)).add
    ((hg.pow 2).intervalIntegrable 0 1)

private lemma integral_add_sq_of_ortho {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 1) (hu2 : IntervalIntegrable (fun x ↦ (u x) ^ 2) volume 0 1)
    (hv : Continuous v) (horth : ∫ x in (0 : ℝ)..1, u x * v x = 0) :
    ∫ x in (0 : ℝ)..1, (u x + v x) ^ 2 =
      (∫ x in (0 : ℝ)..1, (u x) ^ 2) + ∫ x in (0 : ℝ)..1, (v x) ^ 2 := by
  have hv2 : IntervalIntegrable (fun x ↦ (v x) ^ 2) volume 0 1 := (hv.pow 2).intervalIntegrable 0 1
  rw [show (fun x ↦ (u x + v x) ^ 2) = fun x ↦ ((u x) ^ 2 + (v x) ^ 2) + 2 * (u x * v x) by
      ext x; ring,
    intervalIntegral.integral_add (hu2.add hv2) ((hu.mul_continuousOn hv.continuousOn).const_mul 2),
    intervalIntegral.integral_add hu2 hv2, intervalIntegral.integral_const_mul, horth]; ring

/-- Unnormalized Legendre inner product on `[0, 1]`: $\int_0^1 f(x)\, P_m(2x - 1)\, dx$. -/
def legendreIP (f : ℝ → ℝ) (m : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, f x * (legendre m).eval (2 * x - 1)
lemma legendreIP_def (f : ℝ → ℝ) (m : ℕ) :
    legendreIP f m = ∫ x in (0 : ℝ)..1, f x * (legendre m).eval (2 * x - 1) := rfl

/-- The `m`-th orthonormal shifted Legendre Fourier coefficient of `f` on `[0, 1]`. -/
def legendreCoeff (f : ℝ → ℝ) (m : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, f x * shiftedLegendreOrthonormal m x
lemma legendreCoeff_def (f : ℝ → ℝ) (m : ℕ) :
    legendreCoeff f m = ∫ x in (0 : ℝ)..1, f x * shiftedLegendreOrthonormal m x := rfl
theorem legendreCoeff_eq_sqrt_mul_legendreIP (f : ℝ → ℝ) (m : ℕ) :
    legendreCoeff f m = Real.sqrt (2 * (m : ℝ) + 1) * legendreIP f m := by
  rw [legendreCoeff_def, legendreIP_def, ← intervalIntegral.integral_const_mul]
  congr 1; ext x; rw [shiftedLegendreOrthonormal_apply]; ring

/-- The degree-`< n` $L^2([0, 1])$ Legendre orthogonal projection of `f`. -/
def legendreProj (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range n, legendreCoeff f m * shiftedLegendreOrthonormal m x
lemma legendreProj_def (n : ℕ) (f : ℝ → ℝ) : legendreProj n f =
    fun x ↦ ∑ m ∈ Finset.range n, legendreCoeff f m * shiftedLegendreOrthonormal m x := rfl
@[grind =] lemma legendreProj_apply (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : legendreProj n f x =
    ∑ m ∈ Finset.range n, legendreCoeff f m * shiftedLegendreOrthonormal m x := rfl
@[simp, grind =] theorem legendreProj_zero (f : ℝ → ℝ) (x : ℝ) : legendreProj 0 f x = 0 := by
  simp [legendreProj_apply]
theorem legendreProj_succ (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : legendreProj (n + 1) f x =
    legendreProj n f x + legendreCoeff f n * shiftedLegendreOrthonormal n x := by
  simp [legendreProj_apply, Finset.sum_range_succ]
@[fun_prop] theorem continuous_legendreProj (n : ℕ) (f : ℝ → ℝ) : Continuous (legendreProj n f) :=
  continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_shiftedLegendreOrthonormal m)
@[simp] theorem legendreCoeff_zero (m : ℕ) : legendreCoeff (fun _ ↦ 0) m = 0 := by
  simp [legendreCoeff_def]
@[simp] theorem legendreProj_zero_fun (n : ℕ) (x : ℝ) : legendreProj n (fun _ ↦ 0) x = 0 := by
  simp [legendreProj_apply]

private theorem intervalIntegral_congr_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]; exact integral_congr_ae h
theorem legendreCoeff_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g)
    (m : ℕ) : legendreCoeff f m = legendreCoeff g m :=
  intervalIntegral_congr_ae_Ioo (by filter_upwards [h] with x hx; rw [hx])
theorem legendreIP_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g)
    (m : ℕ) : legendreIP f m = legendreIP g m :=
  intervalIntegral_congr_ae_Ioo (by filter_upwards [h] with x hx; rw [hx])
theorem legendreProj_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g)
    (n : ℕ) (x : ℝ) : legendreProj n f x = legendreProj n g x :=
  Finset.sum_congr rfl fun m _ ↦ by rw [legendreCoeff_congr_ae h m]
@[simp] theorem legendreCoeff_shiftedLegendreOrthonormal (m k : ℕ) :
    legendreCoeff (shiftedLegendreOrthonormal m) k = if m = k then 1 else 0 :=
  integral_shiftedLegendreOrthonormal_mul m k
theorem legendreProj_shiftedLegendreOrthonormal {m n : ℕ} (hmn : m < n) (x : ℝ) :
    legendreProj n (shiftedLegendreOrthonormal m) x = shiftedLegendreOrthonormal m x := by
  rw [legendreProj_apply, Finset.sum_eq_single m (fun _ _ hkm ↦ by simp [Ne.symm hkm])
    (fun hm ↦ absurd (Finset.mem_range.mpr hmn) hm)]; simp

/-- Every real polynomial of degree `< n` is a linear combination of the first `n` orthonormal
shifted Legendre functions on `ℝ`. -/
theorem exists_eq_sum_shiftedLegendreOrthonormal {p : ℝ[X]} {n : ℕ}
    (hp : p.degree < (n : WithBot ℕ)) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ, p.eval x =
      ∑ m ∈ Finset.range n, c m * shiftedLegendreOrthonormal m x := by
  let q : ℝ[X] := p.comp (C (1 / 2 : ℝ) * (X + 1))
  have hlin : (C (1 / 2 : ℝ) * (X + 1)).degree = (1 : WithBot ℕ) := by
    rw [show C (1 / 2 : ℝ) * (X + 1) = C (1 / 2 : ℝ) * X + C (1 / 2 : ℝ) by ring,
      degree_add_C (by rw [degree_C_mul_X (by norm_num)]; exact zero_lt_one),
      degree_C_mul_X (by norm_num)]
  have hq_deg : q.degree < (n : WithBot ℕ) := by
    by_cases hp0 : p = 0 <;> [simp [q, hp0];
      rwa [degree_comp (by rw [hlin]; exact WithBot.coe_pos.mpr Nat.one_pos), hlin, mul_one]]
  obtain ⟨c, hc⟩ := exists_eq_sum_legendre hq_deg
  refine ⟨fun m ↦ c m / Real.sqrt (2 * (m : ℝ) + 1), fun x ↦ ?_⟩
  rw [show p.eval x = q.eval (2 * x - 1) by
      simp only [q, eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_one]; congr 1; ring,
    hc, eval_sum_C_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by
    have hpos : (0 : ℝ) < Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [shiftedLegendreOrthonormal_apply]; field_simp [hpos.ne']

private theorem integral_sum_shiftedLegendre_mul {c : ℕ → ℝ} {m n : ℕ} (hmn : m < n) :
    ∫ x in (0 : ℝ)..1, (∑ k ∈ Finset.range n, c k * shiftedLegendreOrthonormal k x) *
        shiftedLegendreOrthonormal m x = c m := by
  rw [show (fun x ↦ (∑ k ∈ Finset.range n, c k * shiftedLegendreOrthonormal k x) *
        shiftedLegendreOrthonormal m x) = fun x ↦ ∑ k ∈ Finset.range n, c k *
        (shiftedLegendreOrthonormal k x * shiftedLegendreOrthonormal m x) by
      ext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun k _ ↦ (by fun_prop : Continuous fun x ↦
      c k * (shiftedLegendreOrthonormal k x * shiftedLegendreOrthonormal m x)).intervalIntegrable
        0 1]
  simp_rw [intervalIntegral.integral_const_mul, integral_shiftedLegendreOrthonormal_mul]
  rw [Finset.sum_eq_single m (fun _ _ hkm ↦ by simp [hkm])
    (fun hm ↦ absurd (Finset.mem_range.mpr hmn) hm)]; simp

theorem integral_sub_legendreProj_mul_shiftedLegendreOrthonormal {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {m n : ℕ} (hmn : m < n) :
    ∫ x in (0 : ℝ)..1, (f x - legendreProj n f x) * shiftedLegendreOrthonormal m x = 0 := by
  rw [show (fun x ↦ (f x - legendreProj n f x) * shiftedLegendreOrthonormal m x) = fun x ↦
      f x * shiftedLegendreOrthonormal m x - legendreProj n f x * shiftedLegendreOrthonormal m x by
      ext x; ring,
    intervalIntegral.integral_sub
      (hf.mul_continuousOn (continuous_shiftedLegendreOrthonormal m).continuousOn)
      ((by fun_prop : Continuous fun x ↦
        legendreProj n f x * shiftedLegendreOrthonormal m x).intervalIntegrable 0 1),
    show ∫ x in (0 : ℝ)..1, legendreProj n f x * shiftedLegendreOrthonormal m x =
      legendreCoeff f m from integral_sum_shiftedLegendre_mul hmn, ← legendreCoeff_def, sub_self]

private lemma integral_sub_legendreProj_mul_sum {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (n : ℕ) (c : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..1, (f x - legendreProj n f x) *
      (∑ m ∈ Finset.range n, c m * shiftedLegendreOrthonormal m x) = 0 := by
  rw [show (fun x ↦ (f x - legendreProj n f x) *
        ∑ m ∈ Finset.range n, c m * shiftedLegendreOrthonormal m x) = fun x ↦
      ∑ m ∈ Finset.range n, c m * ((f x - legendreProj n f x) * shiftedLegendreOrthonormal m x) by
      ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun m _ ↦
      ((hf.sub ((continuous_legendreProj n f).intervalIntegrable 0 1)).mul_continuousOn
        (continuous_shiftedLegendreOrthonormal m).continuousOn).const_mul (c m)]
  exact Finset.sum_eq_zero fun m hm ↦ by
    rw [intervalIntegral.integral_const_mul,
      integral_sub_legendreProj_mul_shiftedLegendreOrthonormal hf (Finset.mem_range.mp hm),
      mul_zero]

/-- The residual `f - legendreProj n f` is orthogonal to every polynomial of degree `< n`. -/
theorem integral_sub_legendreProj_mul_eval {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {n : ℕ} {p : ℝ[X]}
    (hp : p.degree < (n : WithBot ℕ)) :
    ∫ x in (0 : ℝ)..1, (f x - legendreProj n f x) * p.eval x = 0 :=
  let ⟨c, hc⟩ := exists_eq_sum_shiftedLegendreOrthonormal hp
  by simpa only [hc] using integral_sub_legendreProj_mul_sum hf n c

/-- `legendreProj n` fixes every polynomial of degree `< n`. -/
theorem legendreProj_eval_eq_of_degree_lt {p : ℝ[X]} {n : ℕ}
    (hp : p.degree < (n : WithBot ℕ)) (x : ℝ) :
    legendreProj n (fun t ↦ p.eval t) x = p.eval x := by
  obtain ⟨c, hc⟩ := exists_eq_sum_shiftedLegendreOrthonormal hp
  rw [hc x, legendreProj_apply]
  exact Finset.sum_congr rfl fun m hm ↦ congr_arg (· * _) <| by
    simpa only [legendreCoeff_def, hc] using
      integral_sum_shiftedLegendre_mul (Finset.mem_range.mp hm)

/-- **Pythagorean identity** for the degree-`< n` Legendre projection on `[0, 1]`. -/
theorem integral_sub_legendreProj_sq_add_sum_sq {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, (f x - legendreProj n f x) ^ 2) +
      ∑ m ∈ Finset.range n, (legendreCoeff f m) ^ 2 = ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
  have hint_p2 : ∫ x in (0 : ℝ)..1, (legendreProj n f x) ^ 2 =
      ∑ m ∈ Finset.range n, (legendreCoeff f m) ^ 2 := by
    rw [show (fun x ↦ (legendreProj n f x) ^ 2) = fun x ↦ ∑ m ∈ Finset.range n,
        legendreCoeff f m * (legendreProj n f x * shiftedLegendreOrthonormal m x) by
        ext x; rw [sq, legendreProj_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum fun m _ ↦ (by fun_prop : Continuous fun x ↦
        legendreCoeff f m *
          (legendreProj n f x * shiftedLegendreOrthonormal m x)).intervalIntegrable 0 1]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [intervalIntegral.integral_const_mul,
        show ∫ x in (0 : ℝ)..1, legendreProj n f x * shiftedLegendreOrthonormal m x =
          legendreCoeff f m from integral_sum_shiftedLegendre_mul (Finset.mem_range.mp hm), sq]
  have hpy := integral_add_sq_of_ortho
    (hf.sub ((continuous_legendreProj n f).intervalIntegrable 0 1))
    (intervalIntegrable_sub_sq hf hf2 (continuous_legendreProj n f))
    (continuous_legendreProj n f) (integral_sub_legendreProj_mul_sum hf n (legendreCoeff f))
  simp only [sub_add_cancel] at hpy; linarith

/-- **Bessel's inequality** for orthonormal shifted Legendre coefficients on `[0, 1]`. -/
theorem sum_legendreCoeff_sq_le_integral_sq {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, (legendreCoeff f m) ^ 2 ≤ ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
  linarith [integral_sub_legendreProj_sq_add_sum_sq hf hf2 n,
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      fun x _ ↦ sq_nonneg (f x - legendreProj n f x)]

/-- **Best $L^2([0, 1])$-approximation**: `legendreProj n f` minimizes the squared $L^2([0, 1])$
error among all polynomials of degree `< n`. -/
theorem integral_sub_legendreProj_sq_le_of_degree_lt {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1)
    {n : ℕ} {p : ℝ[X]} (hp : p.degree < (n : WithBot ℕ)) :
    ∫ x in (0 : ℝ)..1, (f x - legendreProj n f x) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, (f x - p.eval x) ^ 2 := by
  have hrem := hf.sub ((continuous_legendreProj n f).intervalIntegrable 0 1)
  have hpy := integral_add_sq_of_ortho hrem
    (intervalIntegrable_sub_sq hf hf2 (continuous_legendreProj n f))
    (by fun_prop : Continuous fun x ↦ legendreProj n f x - p.eval x) (by
      rw [show (fun x ↦ (f x - legendreProj n f x) * (legendreProj n f x - p.eval x)) =
          fun x ↦ (f x - legendreProj n f x) * legendreProj n f x -
            (f x - legendreProj n f x) * p.eval x by ext x; ring,
        intervalIntegral.integral_sub
          (hrem.mul_continuousOn (continuous_legendreProj n f).continuousOn)
          (hrem.mul_continuousOn p.continuous.continuousOn),
        show ∫ x in (0 : ℝ)..1, (f x - legendreProj n f x) * legendreProj n f x = 0 from
          integral_sub_legendreProj_mul_sum hf n (legendreCoeff f),
        integral_sub_legendreProj_mul_eval hf hp, sub_self])
  rw [show (fun x ↦ (f x - legendreProj n f x + (legendreProj n f x - p.eval x)) ^ 2) =
      fun x ↦ (f x - p.eval x) ^ 2 by ext x; ring] at hpy
  linarith [intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    fun x _ ↦ sq_nonneg (legendreProj n f x - p.eval x)]

/-- $L^2([0, 1])$ convergence of `legendreProj n f` to `f` for every `f` continuous on `[0, 1]`. -/
theorem tendsto_integral_sub_legendreProj_sq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun n ↦ ∫ x in (0 : ℝ)..1, (f x - legendreProj n f x) ^ 2) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf (Real.sqrt (ε / 2))
    (Real.sqrt_pos.mpr (half_pos hε))
  refine ⟨p.natDegree + 1, fun n hn ↦ ?_⟩
  have hbest := integral_sub_legendreProj_sq_le_of_degree_lt (n := n) (p := p)
    (hf.intervalIntegrable_of_Icc zero_le_one) ((hf.pow 2).intervalIntegrable_of_Icc zero_le_one)
    (degree_lt_of_natDegree_lt (Or.inr (by omega)))
  have hle : ∫ x in (0 : ℝ)..1, (f x - p.eval x) ^ 2 ≤ ε / 2 :=
    (intervalIntegral.integral_mono_on zero_le_one
      (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (u := fun x ↦ (f x - p.eval x) ^ 2)
        fun x hx ↦ ((hf x hx).sub p.continuous.continuousWithinAt).pow 2)
      intervalIntegrable_const fun x hx ↦ by
        rw [← sq_abs, abs_sub_comm]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hp x hx).le 2).trans_eq
          (Real.sq_sqrt (half_pos hε).le)).trans_eq (by simp)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg (μ := volume)
    zero_le_one fun x _ ↦ sq_nonneg _)]; linarith

end LegendreProjection
section AlgebraicJackson
private def cosHalf (θ : ℝ) : ℝ := (1 + Real.cos θ) / 2
private lemma cosHalf_mem_Icc (θ : ℝ) : cosHalf θ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by dsimp [cosHalf]; linarith [Real.neg_one_le_cos θ],
    by dsimp [cosHalf]; linarith [Real.cos_le_one θ]⟩
private lemma contDiff_cosHalf : ContDiff ℝ (⊤ : ℕ∞) cosHalf :=
  (contDiff_const.add Real.contDiff_cos).div_const 2
private lemma periodic_cosHalf : Function.Periodic cosHalf (2 * π) :=
  fun θ ↦ by simp [cosHalf, Real.cos_add_two_pi]
private lemma abs_iteratedDeriv_sin_cos_le_one :
    ∀ m (θ : ℝ), |iteratedDeriv m Real.sin θ| ≤ 1 ∧ |iteratedDeriv m Real.cos θ| ≤ 1
  | 0, θ => ⟨Real.abs_sin_le_one θ, Real.abs_cos_le_one θ⟩
  | m + 1, θ => by
    rw [iteratedDeriv_succ', Real.deriv_sin, iteratedDeriv_succ',
      show deriv Real.cos = -Real.sin from _root_.funext fun t ↦ (Real.hasDerivAt_cos t).deriv,
      iteratedDeriv_neg, abs_neg]
    exact ⟨(abs_iteratedDeriv_sin_cos_le_one m θ).2, (abs_iteratedDeriv_sin_cos_le_one m θ).1⟩
private def cosHalfBound : ℕ → ℝ | 0 => 1 | k + 1 => (2 : ℝ) ^ k * cosHalfBound k
private lemma cosHalfBound_pos : ∀ k, 0 < cosHalfBound k
  | 0 => zero_lt_one | k + 1 => mul_pos (by positivity) (cosHalfBound_pos k)
private lemma cosHalfBound_mono {i k : ℕ} (h : i ≤ k) : cosHalfBound i ≤ cosHalfBound k := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact ih.trans (le_mul_of_one_le_left (cosHalfBound_pos m).le (one_le_pow₀ (by norm_num)))
private lemma abs_iteratedDeriv_comp_cosHalf_le :
    ∀ (k : ℕ) {h : ℝ → ℝ} {M : ℝ}, 0 ≤ M → ContDiffOn ℝ k h (Set.Icc (0 : ℝ) 1) →
      (∀ j ≤ k, ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin j h (Set.Icc (0 : ℝ) 1) x| ≤ M) →
      ∀ θ : ℝ, |iteratedDeriv k (fun t ↦ h (cosHalf t)) θ| ≤ cosHalfBound k * M
  | 0, _, _, _, _, hM, θ => by
    simpa [cosHalfBound] using hM 0 le_rfl (cosHalf θ) (cosHalf_mem_Icc θ)
  | k + 1, h, M, hM_nn, hh, hM, θ => by
    have h'cd : ContDiffOn ℝ k (derivWithin h (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
      hh.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_cast)
    have hcomp_cd : ContDiff ℝ k (fun t ↦ derivWithin h (Set.Icc (0 : ℝ) 1) (cosHalf t)) :=
      contDiffOn_univ.mp <| h'cd.comp (contDiff_cosHalf.of_le (by simp)).contDiffOn
        fun t _ ↦ cosHalf_mem_Icc t
    have hderiv_eq : deriv (fun t ↦ h (cosHalf t)) =
        fun t ↦ derivWithin h (Set.Icc (0 : ℝ) 1) (cosHalf t) * (-(1 / 2 : ℝ) * Real.sin t) :=
      _root_.funext fun t ↦ ((hh.differentiableOn (by simp) (cosHalf t) (cosHalf_mem_Icc t))
        |>.hasDerivWithinAt.comp_hasDerivAt t ((((hasDerivAt_const t (1 : ℝ)).add
          (Real.hasDerivAt_cos t)).div_const 2).congr_deriv (by ring))
        (Eventually.of_forall cosHalf_mem_Icc)).deriv
    rw [iteratedDeriv_succ', hderiv_eq,
      iteratedDeriv_fun_mul hcomp_cd.contDiffAt (contDiff_const.mul Real.contDiff_sin).contDiffAt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun i ↦ (k.choose i : ℝ) * (cosHalfBound k * M)) fun i hi ↦ ?_)
        |>.trans_eq (by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
          Nat.cast_ofNat, cosHalfBound, mul_assoc])
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := abs_iteratedDeriv_comp_cosHalf_le i hM_nn (h'cd.of_le (by exact_mod_cast hik))
      (fun j hj x hx ↦ by simpa only [iteratedDerivWithin_succ'] using hM (j + 1) (by omega) x hx) θ
    have h2 : |iteratedDeriv (k - i) (fun t ↦ -(1 / 2 : ℝ) * Real.sin t) θ| ≤ 1 := by
      rw [iteratedDeriv_const_mul_field, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      linarith [(abs_iteratedDeriv_sin_cos_le_one (k - i) θ).1]
    rw [abs_mul, abs_mul, Nat.abs_cast]; have hB := (cosHalfBound_pos k).le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_right (cosHalfBound_mono hik) hM_nn)) (Nat.cast_nonneg _))
      (abs_nonneg _)).trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_one _))
private lemma contDiff_poly_eval (p : ℝ[X]) (n : ℕ∞) : ContDiff ℝ n (fun t ↦ p.eval t) := by
  rw [show (fun t ↦ p.eval t) = fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i
    from _root_.funext fun t ↦ p.eval_eq_sum_range t]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
private lemma natDegree_two_mul_X_sub_one : (C (2 : ℝ) * X - 1).natDegree = 1 := by
  rw [show C (2 : ℝ) * X - 1 = C (2 : ℝ) * X + C (-1 : ℝ) by simp [sub_eq_add_neg],
    natDegree_add_C, natDegree_C_mul_X _ two_ne_zero]
private lemma exists_taylor_sub_bound : ∀ {k : ℕ} {f : ℝ → ℝ} {M : ℝ}, 0 ≤ M →
    ContDiffOn ℝ k f (Set.Icc (0 : ℝ) 1) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1) x| ≤ M) →
    ∃ T : ℝ[X], T.degree < (k : WithBot ℕ) ∧
      ∀ j ≤ k, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin j (fun t ↦ f t - T.eval t) (Set.Icc (0 : ℝ) 1) x| ≤ M
  | 0, _, _, _, _, hM => ⟨0, by simp, fun j hj x hx ↦ by
      obtain rfl := Nat.eq_zero_of_le_zero hj; simpa [iteratedDerivWithin_zero] using hM x hx⟩
  | k + 1, f, M, hM_nn, hf, hM => by
    have hf' : ContDiffOn ℝ k (derivWithin f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
      hf.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_cast)
    obtain ⟨Q, hQ_deg, hQ_bd⟩ := exists_taylor_sub_bound hM_nn hf' fun x hx ↦ by
      simpa only [iteratedDerivWithin_succ'] using hM x hx
    let T : ℝ[X] := C (f 0) +
      ∑ i ∈ Finset.range k, C (Q.coeff i / ((i + 1 : ℕ) : ℝ)) * X ^ (i + 1)
    have hT_deg : T.degree < ((k + 1 : ℕ) : WithBot ℕ) := (degree_add_le _ _).trans_lt <|
      max_lt (degree_C_le.trans_lt (Nat.cast_lt.mpr (Nat.succ_pos _)))
        ((degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i hi ↦
          degree_lt_of_natDegree_lt (Or.inr ((natDegree_C_mul_le _ _).trans_lt
            (by rw [natDegree_X_pow]; exact Nat.succ_lt_succ (Finset.mem_range.mp hi)))))
    have hT_deriv (t : ℝ) : HasDerivAt (fun s ↦ T.eval s) (Q.eval t) t := by
      rw [show Q.eval t = ∑ i ∈ Finset.range k, Q.coeff i * t ^ i by
          by_cases hQ0 : Q = 0 <;> [simp [hQ0];
            exact Q.eval_eq_sum_range' (by rwa [degree_eq_natDegree hQ0, Nat.cast_lt] at hQ_deg) t],
        show (fun s ↦ T.eval s) = fun s ↦ f 0 +
          ∑ i ∈ Finset.range k, (Q.coeff i / ((i + 1 : ℕ) : ℝ)) * s ^ (i + 1) by
          ext s; simp only [T, eval_add, eval_C]
          simpa [eval_pow, eval_X] using
            congr_arg (f 0 + ·) (eval_sum_C_mul _ (fun i ↦ X ^ (i + 1)) s)]
      refine ((hasDerivAt_const t (f 0)).add (HasDerivAt.fun_sum
        (A' := fun i ↦ Q.coeff i * t ^ i) fun i _ ↦ ((hasDerivAt_pow (i + 1) t).const_mul _
          |>.congr_deriv (by
            have hne : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            simp only [Nat.add_one_sub_one]; field_simp [hne])))).congr_deriv (by simp)
    have hderiv_sub : Set.EqOn (derivWithin (fun t ↦ f t - T.eval t) (Set.Icc (0 : ℝ) 1))
        (fun t ↦ derivWithin f (Set.Icc (0 : ℝ) 1) t - Q.eval t) (Set.Icc (0 : ℝ) 1) :=
      fun t ht ↦ ((hf.differentiableOn (by simp) t ht).hasDerivWithinAt.sub
        (hT_deriv t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    refine ⟨T, hT_deg, fun j hj x hx ↦ ?_⟩
    cases j with
    | zero =>
      rw [iteratedDerivWithin_zero]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (0 : ℝ) x)
        (f := fun t ↦ f t - T.eval t)
        (f' := fun t ↦ derivWithin f (Set.Icc (0 : ℝ) 1) t - Q.eval t)
        (fun t ht ↦ (((hf.differentiableOn (by simp) t ⟨ht.1, ht.2.trans hx.2⟩).hasDerivWithinAt.sub
          (hT_deriv t).hasDerivWithinAt).mono fun s hs ↦ ⟨hs.1, hs.2.trans hx.2⟩))
        (fun t ht ↦ by
          rw [Real.norm_eq_abs]
          simpa [iteratedDerivWithin_zero] using hQ_bd 0 (Nat.zero_le k) t ⟨ht.1, ht.2.trans hx.2⟩)
        (convex_Icc 0 x) ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩
      rw [show T.eval 0 = f 0 by simp [T, eval_sum_C_mul, zero_pow (Nat.succ_ne_zero _)], sub_self,
        sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1] at hmv
      exact hmv.trans (by nlinarith [hx.2, hM_nn])
    | succ j =>
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv_sub hx]
      exact hQ_bd j (Nat.le_of_succ_le_succ hj) x hx
private theorem iteratedDeriv_ofReal_comp {g : ℝ → ℝ} :
    ∀ (m : ℕ), ContDiff ℝ m g →
      ∀ θ : ℝ, iteratedDeriv m (fun t ↦ (g t : ℂ)) θ = Complex.ofReal (iteratedDeriv m g θ)
  | 0, _, _ => by simp [iteratedDeriv_zero]
  | m + 1, hg, θ => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv m (fun t ↦ (g t : ℂ)) = fun t ↦ Complex.ofReal (iteratedDeriv m g t) from
        _root_.funext (iteratedDeriv_ofReal_comp m (hg.of_le (by exact_mod_cast Nat.le_succ m)))]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
      ((hg.differentiable_iteratedDeriv m
        (by exact_mod_cast Nat.lt_succ_self m)) θ).hasDerivAt).deriv

/-- **Algebraic Jackson Direct Theorem on `[0, 1]`**: for every $k \in \mathbb{N}$, there exists
$C_k > 0$ such that every $f \in C^k([0, 1])$ and every $n \ge 1$ with $k \le n + 1$ admit a real
polynomial $p$ of degree at most $n$ satisfying
$|f(x) - p(x)| \le C_k \|f^{(k)}\|_{C([0, 1])}\, n^{-k}$ for all $x \in [0, 1]$. -/
theorem exists_poly_abs_sub_eval_le_of_contDiffOn (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), ContDiffOn ℝ k f (Set.Icc (0 : ℝ) 1) →
      ∀ (n : ℕ), 1 ≤ n → k ≤ n + 1 →
        ∃ p : ℝ[X], p.natDegree ≤ n ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1,
            |f x - p.eval x| ≤
              C * sSup ((fun t ↦ |iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1) t|) ''
                Set.Icc (0 : ℝ) 1) * (n : ℝ) ^ (-(k : ℤ)) := by
  let K : ℝ := 2 * (2 + Real.sqrt 2) * (2 * π); have hB_pos := cosHalfBound_pos k
  refine ⟨K ^ k * cosHalfBound k, by positivity, fun f hf n hn hkn ↦ ?_⟩
  set S : Set ℝ := (fun t ↦ |iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1
  set M : ℝ := sSup S
  have hS_bdd : BddAbove S := (isCompact_Icc.image_of_continuousOn
    ((hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).abs)).bddAbove
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (le_csSup hS_bdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  obtain ⟨T, hT_deg, hT_bd⟩ := exists_taylor_sub_bound hM_nn hf fun x hx ↦
    le_csSup hS_bdd ⟨x, hx, rfl⟩
  let h : ℝ → ℝ := fun t ↦ f t - T.eval t; let H : ℝ → ℂ := fun θ ↦ (h (cosHalf θ) : ℂ)
  have hh_cd : ContDiffOn ℝ k h (Set.Icc (0 : ℝ) 1) := hf.sub (contDiff_poly_eval T k).contDiffOn
  have hcomp_cd : ContDiff ℝ k (fun θ ↦ h (cosHalf θ)) := contDiffOn_univ.mp <|
    hh_cd.comp (contDiff_cosHalf.of_le (by simp)).contDiffOn fun θ _ ↦ cosHalf_mem_Icc θ
  have hH_per : Function.Periodic H (2 * π) := fun θ ↦ by dsimp [H]; rw [periodic_cosHalf θ]
  have hH_cd : ContDiff ℝ k H := Complex.ofRealCLM.contDiff.comp hcomp_cd
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  set HL := AddCircle.liftPeriodic (T := 2 * π) H hH_per hH_cd.continuous
  obtain ⟨Q, hQ_mem, hQ_err⟩ := AddCircle.exists_mem_trigPolySubspace_norm_sub_eq (T := 2 * π) n HL
  have hH_iter_le : ‖AddCircle.liftPeriodic (T := 2 * π) (iteratedDeriv k H)
      (hH_per.iteratedDeriv k) (hH_cd.continuous_iteratedDeriv k le_rfl)‖ ≤ cosHalfBound k * M := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro z; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    change ‖AddCircle.liftPeriodic (T := 2 * π) (iteratedDeriv k H) (hH_per.iteratedDeriv k)
      (hH_cd.continuous_iteratedDeriv k le_rfl) (θ : AddCircle (2 * π))‖ ≤ cosHalfBound k * M
    rw [AddCircle.liftPeriodic_coe, iteratedDeriv_ofReal_comp k hcomp_cd θ, Complex.norm_real,
      Real.norm_eq_abs]; exact abs_iteratedDeriv_comp_cosHalf_le k hM_nn hh_cd hT_bd θ
  set E : ℝ := (K / ((n : ℝ) + 1)) ^ k * (cosHalfBound k * M)
  have hQ_pt (θ : ℝ) : ‖H θ - Q (θ : AddCircle (2 * π))‖ ≤ E :=
    (show ‖H θ - Q (θ : AddCircle (2 * π))‖ ≤ ‖HL - Q‖ by
      simpa only [sub_apply, HL, AddCircle.liftPeriodic_coe] using
        (HL - Q).norm_coe_le_norm (θ : AddCircle (2 * π))).trans <| hQ_err.le.trans <|
      (AddCircle.bestTrigError_liftPeriodic_le_norm_iteratedDeriv (T := 2 * π) k n
        hH_per hH_cd).trans (mul_le_mul_of_nonneg_left hH_iter_le (by positivity))
  set b := AddCircle.trigPolyBasis (T := 2 * π) n; set c := b.repr ⟨Q, hQ_mem⟩
  let q : ℝ[X] :=
      ∑ m : Finset.Icc (-(n : ℤ)) n, C (c m).re * (Chebyshev.T ℝ m.val).comp (C 2 * X - 1)
  have hq_natDeg : q.natDegree ≤ n :=
    (natDegree_sum_le _ _).trans <| Finset.sup_le fun m _ ↦ (natDegree_C_mul_le _ _).trans <| by
      rw [natDegree_comp, natDegree_two_mul_X_sub_one, mul_one, Chebyshev.natDegree_T]
      have hm := Finset.mem_Icc.mp m.property; omega
  have hq_eval (θ : ℝ) : q.eval (cosHalf θ) =
      ((Q (θ : AddCircle (2 * π)) + Q ((-θ : ℝ) : AddCircle (2 * π))) / 2).re := by
    have hQ_sum (t : ℝ) : Q (t : AddCircle (2 * π)) =
        ∑ m : Finset.Icc (-(n : ℤ)) n, c m * AddCircle.fourier (T :=
            2 * π) m.val (t : AddCircle (2 * π)) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
        FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b,
        AddCircle.coe_trigPolyBasis] using (congr_arg (fun f : AddCircle.trigPolySubspace (2 * π) n
          ↦ (f : C(AddCircle (2 * π), ℂ)) (t : AddCircle (2 * π))) (b.sum_repr ⟨Q, hQ_mem⟩)).symm
    have hsum_even : ((Q (θ : AddCircle (2 * π)) + Q ((-θ : ℝ) : AddCircle (2 * π))) / 2).re =
        ∑ m : Finset.Icc (-(n : ℤ)) n, (c m).re * Real.cos ((m.val : ℝ) * θ) := by
      rw [hQ_sum θ, hQ_sum (-θ), ← Finset.sum_add_distrib, Finset.sum_div, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hf (t : ℝ) : AddCircle.fourier (T := 2 * π) m.val (t : AddCircle (2 * π)) =
          Complex.exp (((m.val : ℝ) * t : ℝ) * Complex.I) := by
        rw [AddCircle.fourier_coe_apply]; congr 1; push_cast
        field_simp [show (2 * (π : ℂ)) ≠ 0 by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)]
      rw [← mul_add, mul_div_assoc, hf θ, hf (-θ),
        show (Complex.exp (((m.val : ℝ) * θ : ℝ) * Complex.I) +
            Complex.exp (((m.val : ℝ) * -θ : ℝ) * Complex.I)) / 2 =
          (Real.cos ((m.val : ℝ) * θ) : ℂ) by
          rw [Complex.ofReal_cos, Complex.cos,
            show (((m.val : ℝ) * -θ : ℝ) : ℂ) * Complex.I =
                -(((m.val : ℝ) * θ : ℝ) : ℂ) * Complex.I by
              push_cast; ring],
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hsum_even, show q.eval (cosHalf θ) = ∑ m : Finset.Icc (-(n : ℤ)) n,
        (c m).re * ((Chebyshev.T ℝ m.val).comp (C 2 * X - 1)).eval (cosHalf θ) by
      simpa only [coe_evalRingHom, eval_mul, eval_C] using
        map_sum (evalRingHom (cosHalf θ)) (fun m : Finset.Icc (-(n : ℤ)) n ↦
          C (c m).re * (Chebyshev.T ℝ m.val).comp (C 2 * X - 1)) Finset.univ]
    exact Finset.sum_congr rfl fun m _ ↦ by
      have harg : (C (2 : ℝ) * X - 1).eval (cosHalf θ) = Real.cos θ := by simp [cosHalf]; ring
      rw [eval_comp, harg, Chebyshev.T_real_cos]
  refine ⟨T + q, (natDegree_add_le T q).trans (max_le ?_ hq_natDeg), fun x hx ↦ ?_⟩
  · by_cases hT0 : T = 0
    · simp [hT0]
    · rw [degree_eq_natDegree hT0, Nat.cast_lt] at hT_deg; omega
  · let θ : ℝ := Real.arccos (2 * x - 1)
    have hcos : cosHalf θ = x := by
      dsimp [cosHalf, θ]; rw [Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])]; ring
    have herr : |h x - q.eval x| ≤ E := by
      rw [← hcos, hq_eval θ, show h (cosHalf θ) - ((Q (θ : AddCircle (2 * π)) +
          Q ((-θ : ℝ) : AddCircle (2 * π))) / 2).re =
        (((H θ - Q (θ : AddCircle (2 * π))) +
          (H (-θ) - Q ((-θ : ℝ) : AddCircle (2 * π)))) / 2).re by
          rw [show H (-θ) = H θ by simp [H, cosHalf, Real.cos_neg]]; simp [H]; ring]
      refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (H θ - Q (θ : AddCircle (2 * π)))
        (H (-θ) - Q ((-θ : ℝ) : AddCircle (2 * π))), hQ_pt θ, hQ_pt (-θ)]
    have hpow_le : (K / ((n : ℝ) + 1)) ^ k ≤ K ^ k * (n : ℝ) ^ (-(k : ℤ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [div_pow, zpow_neg, zpow_natCast, ← div_eq_mul_inv]; gcongr; linarith
    rw [show f x - (T + q).eval x = h x - q.eval x by simp [h]; ring]
    exact herr.trans ((mul_le_mul_of_nonneg_right hpow_le (by positivity)).trans_eq (by ring))
private lemma image_iteratedDerivWithin_Icc_eq {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ k f) :
    (fun t ↦ |iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1 =
      (fun t ↦ |iteratedDeriv k f t|) '' Set.Icc (0 : ℝ) 1 :=
  Set.image_congr fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hf.contDiffAt ht]

/-- Algebraic Jackson direct theorem on `[0, 1]` for globally `C^k` functions (`iteratedDeriv`). -/
theorem exists_poly_abs_sub_eval_le_of_contDiff (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), ContDiff ℝ k f → ∀ (n : ℕ), 1 ≤ n → k ≤ n + 1 →
      ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |f x - p.eval x| ≤
          C * sSup ((fun t ↦ |iteratedDeriv k f t|) '' Set.Icc (0 : ℝ) 1) * (n : ℝ) ^ (-(k : ℤ)) :=
  let ⟨C, hC_pos, hC⟩ := exists_poly_abs_sub_eval_le_of_contDiffOn k
  ⟨C, hC_pos, fun f hf n hn hkn ↦ let ⟨p, hp_deg, hp⟩ := hC f hf.contDiffOn n hn hkn
    ⟨p, hp_deg, fun x hx ↦ by simpa [image_iteratedDerivWithin_Icc_eq hf] using hp x hx⟩⟩

/-- **$C^k([0, 1])$ Legendre $L^2$-projection rate**: for every $k \in \mathbb{N}$, there exists
$C_k > 0$ such that for every $f \in C^k([0, 1])$ and $n \ge 1$ with $k \le n + 1$,
$\sqrt{\int_0^1 (f(x) - P_{n+1} f(x))^2\, dx} \le C_k \|f^{(k)}\|_{C([0,1])} n^{-k}$. -/
theorem sqrt_integral_sub_legendreProj_sq_le_of_contDiffOn (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), ContDiffOn ℝ k f (Set.Icc (0 : ℝ) 1) →
      ∀ (n : ℕ), 1 ≤ n → k ≤ n + 1 →
        Real.sqrt (∫ x in (0 : ℝ)..1, (f x - legendreProj (n + 1) f x) ^ 2) ≤
          C * sSup ((fun t ↦ |iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1) t|) ''
            Set.Icc (0 : ℝ) 1) * (n : ℝ) ^ (-(k : ℤ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_poly_abs_sub_eval_le_of_contDiffOn k
  refine ⟨C, hC_pos, fun f hf n hn hkn ↦ ?_⟩
  obtain ⟨p, hp_deg, hp⟩ := hC f hf n hn hkn
  set R : ℝ := C * sSup ((fun t ↦ |iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1) t|) ''
    Set.Icc (0 : ℝ) 1) * (n : ℝ) ^ (-(k : ℤ))
  have hbest := integral_sub_legendreProj_sq_le_of_degree_lt (n := n + 1) (p := p)
    (hf.continuousOn.intervalIntegrable_of_Icc zero_le_one)
    ((hf.continuousOn.pow 2).intervalIntegrable_of_Icc zero_le_one)
    (degree_lt_of_natDegree_lt (Or.inr (by omega)))
  have hle : ∫ x in (0 : ℝ)..1, (f x - p.eval x) ^ 2 ≤ R ^ 2 :=
    (intervalIntegral.integral_mono_on zero_le_one
      (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (u := fun x ↦ (f x - p.eval x) ^ 2)
        fun x hx ↦ ((hf.continuousOn x hx).sub p.continuous.continuousWithinAt).pow 2)
      intervalIntegrable_const fun x hx ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hp x hx) 2).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt (hbest.trans hle)).trans_eq
    (Real.sqrt_sq ((abs_nonneg _).trans (hp 0 ⟨le_rfl, zero_le_one⟩)))

/-- Globally `C^k` specialization of `sqrt_integral_sub_legendreProj_sq_le_of_contDiffOn`. -/
theorem sqrt_integral_sub_legendreProj_sq_le_of_contDiff (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), ContDiff ℝ k f → ∀ (n : ℕ), 1 ≤ n → k ≤ n + 1 →
      Real.sqrt (∫ x in (0 : ℝ)..1, (f x - legendreProj (n + 1) f x) ^ 2) ≤
        C * sSup ((fun t ↦ |iteratedDeriv k f t|) '' Set.Icc (0 : ℝ) 1) * (n : ℝ) ^ (-(k : ℤ)) :=
  let ⟨C, hC_pos, hC⟩ := sqrt_integral_sub_legendreProj_sq_le_of_contDiffOn k
  ⟨C, hC_pos, fun f hf n hn hkn ↦ by
    simpa [image_iteratedDerivWithin_Icc_eq hf] using hC f hf.contDiffOn n hn hkn⟩

end AlgebraicJackson
section SobolevLegendre
private theorem intervalIntegral_sq_eq_lp_norm_sq
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∫ x in (0 : ℝ)..1, (f x) ^ 2 = ‖f‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq f
private theorem intervalIntegrable_sq_of_lp (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (Lp.memLp f).integrable_sq
private theorem integrableOn_of_lp (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ f x) (Set.Ioo (0 : ℝ) 1) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  exact (Lp.memLp f).integrable one_le_two
private theorem intervalIntegrable_of_lp (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun x ↦ f x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (integrableOn_of_lp f)
private theorem w1p_hasWeakLineDerivOn
    (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (TauCeti.W1p.value u) (TauCeti.W1p.gradient u) 1 := by
  simpa using (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
private theorem w1p_rep_continuousOn
    (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    ContinuousOn (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
      (Set.projIcc 0 1 zero_le_one x)) (Set.Icc (0 : ℝ) 1) :=
  ((TauCeti.W1p.intervalRepresentativeL zero_lt_one u).continuous.comp
    continuous_projIcc).continuousOn
private theorem abs_intervalIntegral_mul_le_sqrt {a b : ℝ → ℝ}
    (ha2 : IntervalIntegrable (fun x ↦ (a x) ^ 2) volume 0 1)
    (hb2 : IntervalIntegrable (fun x ↦ (b x) ^ 2) volume 0 1)
    (hab : IntervalIntegrable (fun x ↦ a x * b x) volume 0 1) :
    |∫ x in (0 : ℝ)..1, a x * b x| ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, (a x) ^ 2) * Real.sqrt (∫ x in (0 : ℝ)..1, (b x) ^ 2) := by
  set A := ∫ x in (0 : ℝ)..1, (a x) ^ 2; set B := ∫ x in (0 : ℝ)..1, a x * b x
  set C := ∫ x in (0 : ℝ)..1, (b x) ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hq (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    have hnn := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      fun x _ ↦ sq_nonneg (t * a x - b x)
    rw [show (fun x ↦ (t * a x - b x) ^ 2) = fun x ↦
        (t ^ 2 * (a x) ^ 2 - (2 * t) * (a x * b x)) + (b x) ^ 2 by ext x; ring,
      intervalIntegral.integral_add ((ha2.const_mul _).sub (hab.const_mul _)) hb2,
      intervalIntegral.integral_sub (ha2.const_mul _) (hab.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn; linarith
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne; have := hq ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub,
        show 2 * ((C + 1) / (2 * B)) * B = C + 1 by field_simp [hne]] at this; linarith
    simp [hA0, hB0]
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0); have := hq (B / A)
    rw [show (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A by field_simp [hAp.ne']; ring,
      sub_nonneg, div_le_iff₀ hAp] at this; linarith
private theorem hasDerivAt_legendre_diff_div (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((legendre (k + 2)).eval (2 * s - 1) - (legendre k).eval (2 * s - 1)) /
        (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)))
      ((legendre (k + 1)).eval (2 * t - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  refine ((((legendre (k + 2)).hasDerivAt (2 * t - 1)).comp t hlin).sub
    (((legendre k).hasDerivAt (2 * t - 1)).comp t hlin)).div_const _ |>.congr_deriv ?_
  have hrel := congr_arg (eval (2 * t - 1)) (derivative_legendre_succ_two_sub k)
  simp only [eval_sub, eval_mul, eval_C] at hrel
  rw [show (derivative (legendre (k + 2))).eval (2 * t - 1) * 2 -
      (derivative (legendre k)).eval (2 * t - 1) * 2 =
      (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)) * (legendre (k + 1)).eval (2 * t - 1) by
    push_cast; linarith, mul_div_cancel_left₀ _ (by positivity)]
private lemma integral_mul_legendre_sub {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (c : ℝ) (j k : ℕ) : ∫ t in (0 : ℝ)..1,
      g t * (c * ((legendre j).eval (2 * t - 1) - (legendre k).eval (2 * t - 1))) =
      c * (legendreIP g j - legendreIP g k) := by
  rw [show (fun t ↦ g t * (c * ((legendre j).eval (2 * t - 1) - (legendre k).eval (2 * t - 1)))) =
      fun t ↦ c * (g t * (legendre j).eval (2 * t - 1) - g t * (legendre k).eval (2 * t - 1)) by
      ext t; ring, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (hg.mul_continuousOn (by fun_prop : Continuous fun t : ℝ ↦ _).continuousOn)
      (hg.mul_continuousOn (by fun_prop : Continuous fun t : ℝ ↦ _).continuousOn)]; rfl
private theorem legendreIP_eq_of_ibp {q g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      ∫ t in (0 : ℝ)..1, deriv φ t * q t = φ 1 * q 1 - φ 0 * q 0 - ∫ t in (0 : ℝ)..1, φ t * g t)
    {m : ℕ} (hm : 1 ≤ m) : legendreIP q m =
      (legendreIP g (m - 1) - legendreIP g (m + 1)) / (2 * (2 * (m : ℝ) + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  let φ : ℝ → ℝ := fun t ↦ ((legendre (k + 2)).eval (2 * t - 1) - (legendre k).eval (2 * t - 1)) /
      (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1))
  have h := hibp φ (by
    rw [show φ = fun t ↦ (legendre (k + 2) - legendre k).eval (2 * t - 1) /
        (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)) by ext t; simp [φ, eval_sub]]
    exact ((contDiff_poly_eval _ 1).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _)
  have hderiv_φ (t : ℝ) : deriv φ t = (legendre (k + 1)).eval (2 * t - 1) :=
    (hasDerivAt_legendre_diff_div k t).deriv
  simp_rw [hderiv_φ] at h
  have hφ1 : φ 1 = 0 := by
    dsimp [φ]; rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, legendre_eval_one, legendre_eval_one]; ring
  have hφ0 : φ 0 = 0 := by
    dsimp [φ]; rw [show (2 : ℝ) * 0 - 1 = -1 by norm_num, legendre_eval_neg_one,
      legendre_eval_neg_one, pow_add]; norm_num
  rw [hφ1, hφ0, zero_mul, zero_mul, sub_zero, zero_sub,
    show ∫ t in (0 : ℝ)..1, (legendre (k + 1)).eval (2 * t - 1) * q t = legendreIP q (k + 1) by
      simp only [legendreIP]; congr 1; ext t; ring] at h
  rw [h, show ∫ t in (0 : ℝ)..1, φ t * g t = ∫ t in (0 : ℝ)..1,
      g t * ((2 * (2 * ((k + 1 : ℕ) : ℝ) + 1))⁻¹ *
        ((legendre (k + 2)).eval (2 * t - 1) - (legendre k).eval (2 * t - 1))) by
      congr 1; ext t; simp only [φ]; ring, integral_mul_legendre_sub hg, Nat.add_sub_cancel]; ring

/-- **Exact Legendre IBP coefficient identity** for functions with an integrable weak derivative on
`(0, 1)`. -/
theorem legendreIP_eq_of_hasWeakLineDerivOn {f g : ℝ → ℝ}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f g 1)
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1)) {m : ℕ} (hm : 1 ≤ m) :
    legendreIP f m =
      (legendreIP g (m - 1) - legendreIP g (m + 1)) / (2 * (2 * (m : ℝ) + 1)) := by
  obtain ⟨q, hq_cont, hae⟩ := h.exists_continuousOn_ae_eq hg
  rw [legendreIP_congr_ae hae m]
  exact legendreIP_eq_of_ibp ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hg)
    (fun φ hφ ↦ by simpa [smul_eq_mul] using
      h.integral_deriv_smul_eq_sub hg hq_cont hae zero_le_one hφ) hm

/-- **Exact Legendre IBP coefficient identity** for `W1p` on `(0, 1)`. -/
theorem legendreIP_intervalRepresentativeL_eq
    (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) {m : ℕ} (hm : 1 ≤ m) :
    legendreIP (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
        (Set.projIcc 0 1 zero_le_one x)) m =
      (legendreIP (fun x ↦ TauCeti.W1p.gradient u x) (m - 1) -
        legendreIP (fun x ↦ TauCeti.W1p.gradient u x) (m + 1)) /
        (2 * (2 * (m : ℝ) + 1)) := by
  rw [← legendreIP_congr_ae (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u) m]
  exact legendreIP_eq_of_hasWeakLineDerivOn (w1p_hasWeakLineDerivOn u)
    (integrableOn_of_lp (TauCeti.W1p.gradient u)) hm

private def stepInd (x t : ℝ) : ℝ := if t ≤ x then 1 else 0
private theorem intervalIntegrable_stepInd_mul {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ stepInd x t * g t) volume 0 1 := by
  have hxu : x ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx
  refine ((hg.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc hxu)).congr_ae ?_).trans
    ((intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_)
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hx.1] at ht; simp [stepInd, ht.2]
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hx.2] at ht; simp [stepInd, not_le.mpr ht.1]
private lemma intervalIntegrable_stepInd_and_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (stepInd x) volume 0 1 ∧
      IntervalIntegrable (fun t ↦ (stepInd x t) ^ 2) volume 0 1 := by
  have hs : IntervalIntegrable (stepInd x) volume 0 1 := by
    simpa only [mul_one] using
      intervalIntegrable_stepInd_mul (intervalIntegrable_const (c := 1)) hx
  have hsq : (fun t ↦ (stepInd x t) ^ 2) = stepInd x := by
    ext t; by_cases h : t ≤ x <;> simp [stepInd, h]
  exact ⟨hs, hsq.symm ▸ hs⟩
private theorem integral_stepInd_mul {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, stepInd x t * g t = ∫ t in (0 : ℝ)..x, g t := by
  have hxu : x ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx
  have hint := intervalIntegrable_stepInd_mul hg hx
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc hxu))
    (hint.mono_set (Set.uIcc_subset_uIcc hxu right_mem_uIcc)),
    intervalIntegral.integral_congr (g := g) fun t ht ↦ by
      rw [Set.uIcc_of_le hx.1] at ht; simp [stepInd, ht.2],
    intervalIntegral.integral_of_le hx.2,
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [stepInd, not_le.mpr ht.1], add_zero]
private theorem legendreIP_stepInd_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    legendreIP (stepInd x) (m + 1) =
      ((legendre (m + 2)).eval (2 * x - 1) - (legendre m).eval (2 * x - 1)) /
        (2 * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
  have hc : Continuous fun t : ℝ ↦ (legendre (m + 1)).eval (2 * t - 1) := by fun_prop
  rw [legendreIP, integral_stepInd_mul (hc.intervalIntegrable 0 1) hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_legendre_diff_div m t)
      (hc.intervalIntegrable 0 x),
    show (2 : ℝ) * 0 - 1 = -1 by norm_num, legendre_eval_neg_one, legendre_eval_neg_one, pow_add]
  norm_num
private lemma sqrt_mul_div_two_mul_sqrt (n : ℕ) (a b : ℝ) :
    Real.sqrt (2 * (n : ℝ) + 1) * (a / (2 * (2 * (n : ℝ) + 1))) *
      (Real.sqrt (2 * (n : ℝ) + 1) * b) = (1 / 2) * a * b := by
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [show Real.sqrt (2 * (n : ℝ) + 1) * (a / (2 * (2 * (n : ℝ) + 1))) *
      (Real.sqrt (2 * (n : ℝ) + 1) * b) =
    (Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1)) *
      (a / (2 * (2 * (n : ℝ) + 1))) * b by ring, Real.mul_self_sqrt hpos.le]
  field_simp [hpos.ne']
private def projKernel (m : ℕ) (x t : ℝ) : ℝ :=
  (stepInd x t - legendreProj (m + 2) (stepInd x) t) +
    (1 / 2) * (legendre (m + 1)).eval (2 * x - 1) * (legendre m).eval (2 * t - 1) +
    (1 / 2) * (legendre (m + 2)).eval (2 * x - 1) * (legendre (m + 1)).eval (2 * t - 1)
private theorem continuous_projKernel_rem (m : ℕ) (x : ℝ) :
    Continuous fun t ↦ -legendreProj (m + 2) (stepInd x) t +
      (1 / 2) * (legendre (m + 1)).eval (2 * x - 1) * (legendre m).eval (2 * t - 1) +
      (1 / 2) * (legendre (m + 2)).eval (2 * x - 1) * (legendre (m + 1)).eval (2 * t - 1) := by
  fun_prop
private theorem projKernel_zero {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    projKernel 0 x t = stepInd x t + t - 1 := by
  have h0 : legendreCoeff (stepInd x) 0 = x := by
    simpa [legendreCoeff, shiftedLegendreOrthonormal_zero] using
      integral_stepInd_mul (intervalIntegrable_const (c := (1 : ℝ))) hx
  have hP2 (u : ℝ) : (legendre 2).eval (2 * u - 1) = 6 * u ^ 2 - 6 * u + 1 := by
    rw [legendre_two]; simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
  have hc1 : legendreCoeff (stepInd x) 1 = Real.sqrt 3 * (x ^ 2 - x) := by
    rw [legendreCoeff_eq_sqrt_mul_legendreIP, legendreIP_stepInd_eq hx 0,
      show (legendre 0).eval (2 * x - 1) = 1 by simp, hP2 x]; norm_num; ring
  simp only [projKernel, legendreProj, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, mul_one, h0, hc1, shiftedLegendreOrthonormal_apply, hP2, legendre_zero, legendre_one,
    eval_one, eval_X]
  norm_num
  rw [show Real.sqrt 3 * (x ^ 2 - x) * (Real.sqrt 3 * (2 * t - 1)) =
      (Real.sqrt 3 * Real.sqrt 3) * (x ^ 2 - x) * (2 * t - 1) by ring,
    Real.mul_self_sqrt (by norm_num)]; ring
private theorem projKernel_succ {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) (t : ℝ) :
    projKernel (m + 1) x t = projKernel m x t -
      (1 / 2) * (legendre (m + 1)).eval (2 * x - 1) *
        ((legendre m).eval (2 * t - 1) - (legendre (m + 2)).eval (2 * t - 1)) := by
  simp only [projKernel, legendreProj, Finset.sum_range_succ]
  have hcoeff : legendreCoeff (stepInd x) (m + 2) * shiftedLegendreOrthonormal (m + 2) t =
      (1 / 2) * ((legendre (m + 3)).eval (2 * x - 1) - (legendre (m + 1)).eval (2 * x - 1)) *
        (legendre (m + 2)).eval (2 * t - 1) := by
    rw [legendreCoeff_eq_sqrt_mul_legendreIP, legendreIP_stepInd_eq hx (m + 1),
      shiftedLegendreOrthonormal_apply, sqrt_mul_div_two_mul_sqrt]
  linarith [hcoeff]
private theorem intervalIntegrable_mul_projKernel {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ g t * projKernel m x t) volume 0 1 := by
  rw [show (fun t ↦ g t * projKernel m x t) = fun t ↦ stepInd x t * g t + g t *
      (-legendreProj (m + 2) (stepInd x) t +
        (1 / 2) * (legendre (m + 1)).eval (2 * x - 1) * (legendre m).eval (2 * t - 1) +
        (1 / 2) * (legendre (m + 2)).eval (2 * x - 1) * (legendre (m + 1)).eval (2 * t - 1)) by
      ext t; simp only [projKernel]; ring]
  exact (intervalIntegrable_stepInd_mul hg hx).add
    (hg.mul_continuousOn (continuous_projKernel_rem m x).continuousOn)

private theorem eval_sub_legendreProj_eq_integral_projKernel {q g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1)
    (hftc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ r in s..t, g r = q t - q s)
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      ∫ t in (0 : ℝ)..1, deriv φ t * q t = φ 1 * q 1 - φ 0 * q 0 - ∫ t in (0 : ℝ)..1, φ t * g t)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    q x - legendreProj (m + 1) q x = ∫ t in (0 : ℝ)..1, g t * projKernel m x t := by
  induction m with
  | zero =>
    rw [legendreProj_succ, legendreProj_zero, zero_add, legendreCoeff_def]
    simp only [shiftedLegendreOrthonormal_zero, mul_one]
    have hibp_id := hibp (fun t ↦ t) contDiff_id
    simp only [deriv_id'', one_mul, zero_mul, sub_zero] at hibp_id
    have htg : IntervalIntegrable (fun t ↦ t * g t) volume 0 1 :=
      hg.continuousOn_mul continuousOn_id
    rw [show (∫ t in (0 : ℝ)..1, g t * projKernel 0 x t) =
          ∫ t in (0 : ℝ)..1, (stepInd x t * g t + t * g t) - g t from
        intervalIntegral.integral_congr fun t _ ↦ by rw [projKernel_zero hx t]; ring,
      intervalIntegral.integral_sub ((intervalIntegrable_stepInd_mul hg hx).add htg) hg,
      intervalIntegral.integral_add (intervalIntegrable_stepInd_mul hg hx) htg,
      integral_stepInd_mul hg hx, hftc 0 ⟨le_rfl, zero_le_one⟩ x hx,
      hftc 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩]; linarith [hibp_id]
  | succ m ih =>
    let c : ℝ := (1 / 2) * (legendre (m + 1)).eval (2 * x - 1)
    have hmode : legendreCoeff q (m + 1) * shiftedLegendreOrthonormal (m + 1) x =
        c * (legendreIP g m - legendreIP g (m + 2)) := by
      rw [legendreCoeff_eq_sqrt_mul_legendreIP, legendreIP_eq_of_ibp hg hibp (by omega : 1 ≤ m + 1),
        shiftedLegendreOrthonormal_apply, Nat.add_sub_cancel, sqrt_mul_div_two_mul_sqrt]
      dsimp [c]; ring
    rw [legendreProj_succ, sub_add_eq_sub_sub, ih, hmode,
      ← integral_mul_legendre_sub hg c m (m + 2),
      ← intervalIntegral.integral_sub (intervalIntegrable_mul_projKernel hg m hx)
        (hg.mul_continuousOn (by fun_prop : Continuous fun t : ℝ ↦
          c * ((legendre m).eval (2 * t - 1) - (legendre (m + 2)).eval (2 * t - 1))).continuousOn)]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [projKernel_succ hx m t]; dsimp [c]; ring
private theorem eval_one_sub_legendreProj_of_ibp {q g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1)
    (hftc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ r in s..t, g r = q t - q s)
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      ∫ t in (0 : ℝ)..1, deriv φ t * q t = φ 1 * q 1 - φ 0 * q 0 - ∫ t in (0 : ℝ)..1, φ t * g t)
    (m : ℕ) :
    q 1 - legendreProj (m + 1) q 1 =
      (1 / 2) * ∫ x in (0 : ℝ)..1,
        g x * ((legendre m).eval (2 * x - 1) + (legendre (m + 1)).eval (2 * x - 1)) := by
  have hae1 : stepInd 1 =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t ↦ (C (1 : ℝ)).eval t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; simp [stepInd, hs.2.le]
  have hP1 (t : ℝ) : legendreProj (m + 2) (stepInd 1) t = 1 := by
    rw [legendreProj_congr_ae hae1 (m + 2) t,
      legendreProj_eval_eq_of_degree_lt (degree_C_le.trans_lt (Nat.cast_lt.mpr (Nat.succ_pos _))),
      eval_C]
  rw [eval_sub_legendreProj_eq_integral_projKernel hg hftc hibp ⟨zero_le_one, le_rfl⟩ m,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [projKernel, show stepInd 1 t = 1 by simp [stepInd, ht.2], hP1, sub_self, zero_add]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, legendre_eval_one, legendre_eval_one]; ring

/-- **Exact endpoint remainder identity** for functions with an integrable weak derivative on
`(0, 1)`: for any continuous representative $q$ on $[0, 1]$ and any $m \in \mathbb{N}$,
$q(1) - P_{m+1} q(1) = \frac{1}{2} \int_0^1 g(x) (P_m(2x-1) + P_{m+1}(2x-1))\, dx$. -/
theorem eval_one_sub_legendreProj_eq_of_hasWeakLineDerivOn {f g q : ℝ → ℝ}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f g 1)
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1)) (hq : ContinuousOn q (Set.Icc (0 : ℝ) 1))
    (hae : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] q) (m : ℕ) :
    q 1 - legendreProj (m + 1) q 1 =
      (1 / 2) * ∫ x in (0 : ℝ)..1,
        g x * ((legendre m).eval (2 * x - 1) + (legendre (m + 1)).eval (2 * x - 1)) :=
  eval_one_sub_legendreProj_of_ibp
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hg)
    (fun s hs t ht ↦ h.integral_eq_sub hg hq hae hs ht)
    (fun φ hφ ↦ by
      simpa [smul_eq_mul] using h.integral_deriv_smul_eq_sub hg hq hae zero_le_one hφ) m

/-- **Exact endpoint remainder identity** for `W1p` on `(0, 1)`. -/
theorem eval_one_sub_legendreProj_intervalRepresentativeL_eq
    (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (m : ℕ) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨1, ⟨zero_le_one, le_rfl⟩⟩ -
      legendreProj (m + 1) (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
        (Set.projIcc 0 1 zero_le_one x)) 1 =
      (1 / 2) * ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient u x *
          ((legendre m).eval (2 * x - 1) + (legendre (m + 1)).eval (2 * x - 1)) := by
  simpa only [Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩] using
    eval_one_sub_legendreProj_eq_of_hasWeakLineDerivOn (w1p_hasWeakLineDerivOn u)
      (integrableOn_of_lp (TauCeti.W1p.gradient u)) (w1p_rep_continuousOn u)
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u) m

/-- **Exact endpoint remainder identity** for `ContDiffOn ℝ 1 f (Set.Icc 0 1)`. -/
theorem eval_one_sub_legendreProj_eq_of_contDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1)) (m : ℕ) :
    f 1 - legendreProj (m + 1) f 1 =
      (1 / 2) * ∫ x in (0 : ℝ)..1,
        derivWithin f (Set.Icc (0 : ℝ) 1) x *
          ((legendre m).eval (2 * x - 1) + (legendre (m + 1)).eval (2 * x - 1)) := by
  have hg_cont : ContinuousOn (derivWithin f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) := by
    simpa only [iteratedDerivWithin_one] using
      hf.continuousOn_iteratedDerivWithin (m := 1) le_rfl (uniqueDiffOn_Icc zero_lt_one)
  have hderivAt : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (derivWithin f (Set.Icc (0 : ℝ) 1) r) r := fun r hr ↦
    (hf.differentiableOn one_ne_zero r ⟨hr.1.le, hr.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)
  have hftc_le : ∀ {s t : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → s ≤ t →
      ∫ r in s..t, derivWithin f (Set.Icc (0 : ℝ) 1) r = f t - f s := fun hs ht hst ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
      (hf.continuousOn.mono (Set.Icc_subset_Icc hs.1 ht.2))
      (fun r hr ↦ hderivAt r ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩)
      ((hg_cont.mono (Set.Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hst)
  refine eval_one_sub_legendreProj_of_ibp (hg_cont.intervalIntegrable_of_Icc zero_le_one)
    (fun s hs t ht ↦ by
      rcases le_total s t with hst | hts <;> [exact hftc_le hs ht hst;
        (rw [intervalIntegral.integral_symm, hftc_le ht hs hts]; ring)])
    (fun φ hφ ↦ by
      have h1 : IntervalIntegrable (fun t ↦ deriv φ t * f t) volume 0 1 :=
        ((hφ.continuous_deriv le_rfl).continuousOn.mul hf.continuousOn).intervalIntegrable_of_Icc
          zero_le_one
      have h2 : IntervalIntegrable (fun t ↦ φ t * derivWithin f (Set.Icc (0 : ℝ) 1) t)
          volume 0 1 := (hφ.continuous.continuousOn.mul hg_cont).intervalIntegrable_of_Icc
            zero_le_one
      have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (hφ.continuous.continuousOn.mul hf.continuousOn)
        (fun r hr ↦ ((hφ.differentiable one_ne_zero r).hasDerivAt).mul (hderivAt r hr)) (h1.add h2)
      rw [intervalIntegral.integral_add h1 h2] at hp; simp only [Pi.mul_apply] at hp; linarith) m

private theorem integral_projKernel_sq_le (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, (projKernel m x t) ^ 2 ≤ 1 := by
  let r : ℝ → ℝ := fun t ↦ stepInd x t - legendreProj (m + 2) (stepInd x) t
  let a : ℝ := (1 / 2) * (legendre (m + 1)).eval (2 * x - 1)
  let b : ℝ := (1 / 2) * (legendre (m + 2)).eval (2 * x - 1)
  let w : ℝ → ℝ := fun t ↦
    a * (legendre m).eval (2 * t - 1) + b * (legendre (m + 1)).eval (2 * t - 1)
  obtain ⟨hstep, hstep2⟩ := intervalIntegrable_stepInd_and_sq hx
  have hdeg_lt (j : ℕ) (hj : j < m + 2) (c : ℝ) :
      (C c * (legendre j).comp (C 2 * X - 1)).degree < ((m + 2 : ℕ) : WithBot ℕ) :=
    degree_lt_of_natDegree_lt (Or.inr ((natDegree_C_mul_le _ _).trans_lt
      (by rw [natDegree_comp, natDegree_two_mul_X_sub_one, mul_one, natDegree_legendre]; exact hj)))
  have hexp : ∫ t in (0 : ℝ)..1, (projKernel m x t) ^ 2 =
      (∫ t in (0 : ℝ)..1, (r t) ^ 2) + ∫ t in (0 : ℝ)..1, (w t) ^ 2 := by
    rw [show (fun t ↦ (projKernel m x t) ^ 2) = fun t ↦ (r t + w t) ^ 2 by
      ext t; simp only [projKernel, r, w]; ring]
    exact integral_add_sq_of_ortho
      (hstep.sub ((continuous_legendreProj (m + 2) (stepInd x)).intervalIntegrable 0 1))
      (intervalIntegrable_sub_sq hstep hstep2 (continuous_legendreProj (m + 2) (stepInd x)))
      (by dsimp [w]; fun_prop) (by
        simpa [r, w, eval_add, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one] using
          integral_sub_legendreProj_mul_eval hstep ((degree_add_le _ _).trans_lt
            (max_lt (hdeg_lt m (by omega) a) (hdeg_lt (m + 1) (by omega) b))))
  have hw2 : ∫ t in (0 : ℝ)..1, (w t) ^ 2 =
      a ^ 2 / (2 * (m : ℝ) + 1) + b ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
    have hsq (c : ℝ) (j : ℕ) :
        ∫ t in (0 : ℝ)..1, (c * (legendre j).eval (2 * t - 1)) ^ 2 = c ^ 2 / (2 * (j : ℝ) + 1) := by
      rw [show (fun t ↦ (c * (legendre j).eval (2 * t - 1)) ^ 2) = fun t ↦
            c ^ 2 * ((legendre j).eval (2 * t - 1) * (legendre j).eval (2 * t - 1)) by ext t; ring,
        intervalIntegral.integral_const_mul, integral_legendre_shift_mul]; simp [div_eq_mul_inv]
    have hcm : Continuous fun t : ℝ ↦ a * (legendre m).eval (2 * t - 1) := by fun_prop
    rw [integral_add_sq_of_ortho (hcm.intervalIntegrable _ _) ((hcm.pow 2).intervalIntegrable _ _)
      (by fun_prop) (by
        rw [show (fun t ↦ (a * (legendre m).eval (2 * t - 1)) *
              (b * (legendre (m + 1)).eval (2 * t - 1))) = fun t ↦
            (a * b) * ((legendre m).eval (2 * t - 1) * (legendre (m + 1)).eval (2 * t - 1)) by
            ext t; ring, intervalIntegral.integral_const_mul, integral_legendre_shift_mul]; simp),
      hsq a m, hsq b (m + 1)]
  have hr_le : ∫ t in (0 : ℝ)..1, (r t) ^ 2 ≤ 1 / 4 := by
    refine (integral_sub_legendreProj_sq_le_of_degree_lt (n := m + 2) (p := C x)
      hstep hstep2 (degree_C_le.trans_lt (Nat.cast_lt.mpr (Nat.succ_pos _)))).trans ?_
    rw [show (fun t ↦ (stepInd x t - (C x).eval t) ^ 2) = fun t ↦ (1 - 2 * x) * stepInd x t + x ^ 2
        by ext t; by_cases h : t ≤ x <;> simp [stepInd, h]; ring,
      intervalIntegral.integral_add (hstep.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, show ∫ t in (0 : ℝ)..1, stepInd x t = x by
        simpa using integral_stepInd_mul (intervalIntegrable_const (c := (1 : ℝ))) hx]
    simp; nlinarith [sq_nonneg (x - 1 / 2)]
  have hterm_le (j k : ℕ) :
      ((1 / 2) * (legendre j).eval (2 * x - 1)) ^ 2 / (2 * (k : ℝ) + 1) ≤ 1 / 4 := by
    have hp := abs_legendre_eval_le_one j (t := 2 * x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsq : ((legendre j).eval (2 * x - 1)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((legendre j).eval (2 * x - 1))]
    exact (div_le_self (sq_nonneg _)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans (by nlinarith)
  rw [hexp, hw2]; linarith [hr_le, hterm_le (m + 1) m, hterm_le (m + 2) (m + 1)]

/-- **Uniform $H^1(0, 1)$ sup-norm Legendre projection bound**: for every $u \in W^{1, 2}(0, 1)$
with continuous representative $q$, every $n \ge 1$, and every $x \in [0, 1]$,
$|q(x) - P_n q(x)| \le \|u'\|_{L^2(0, 1)} \le \|u\|_{W^{1, 2}(0, 1)}$. -/
theorem abs_sub_legendreProj_le_of_w1p
    (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨x, hx⟩ -
      legendreProj n (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
        (Set.projIcc 0 1 zero_le_one t)) x| ≤ ‖TauCeti.W1p.gradient u‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let q : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
    (Set.projIcc 0 1 zero_le_one t)
  have hw := w1p_hasWeakLineDerivOn u; have hq := w1p_rep_continuousOn u
  have hg := integrableOn_of_lp (TauCeti.W1p.gradient u)
  have hg_int := intervalIntegrable_of_lp (TauCeti.W1p.gradient u)
  have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u
  rw [← show q x = TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨x, hx⟩ by
        simp only [q, Set.projIcc_of_mem zero_le_one hx],
    eval_sub_legendreProj_eq_integral_projKernel hg_int
      (fun s hs t ht ↦ hw.integral_eq_sub hg hq hae hs ht)
      (fun φ hφ ↦ by
        simpa [smul_eq_mul] using hw.integral_deriv_smul_eq_sub hg hq hae zero_le_one hφ) hx m]
  obtain ⟨hstep, hstep2⟩ := intervalIntegrable_stepInd_and_sq hx
  have hcs := abs_intervalIntegral_mul_le_sqrt
    (intervalIntegrable_sq_of_lp (TauCeti.W1p.gradient u))
    ((intervalIntegrable_sub_sq hstep hstep2 (continuous_projKernel_rem m x).neg).congr
      (fun t _ ↦ by simp only [projKernel, Pi.neg_apply]; ring))
    (intervalIntegrable_mul_projKernel hg_int m hx)
  rw [intervalIntegral_sq_eq_lp_norm_sq, Real.sqrt_sq (norm_nonneg _)] at hcs
  exact hcs.trans (mul_le_of_le_one_right (norm_nonneg _)
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (integral_projKernel_sq_le m hx)))

/-- **Zero-mean $H^1(0, 1) \hookrightarrow L^\infty([0, 1])$ embedding with sharp constant $1$**:
if the continuous representative $q$ of $u \in W^{1, 2}(0, 1)$ has zero integral on $[0, 1]$, then
$|q(x)| \le \|u'\|_{L^2(0, 1)} \le \|u\|_{W^{1, 2}(0, 1)}$ for all $x \in [0, 1]$. -/
theorem abs_intervalRepresentativeL_le_of_integral_eq_zero
    (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hmean : ∫ x in (0 : ℝ)..1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u (Set.projIcc 0 1 zero_le_one x) = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨x, hx⟩| ≤
      ‖TauCeti.W1p.gradient u‖ := by
  have h1 := abs_sub_legendreProj_le_of_w1p u le_rfl hx
  rwa [legendreProj_succ, legendreProj_zero, zero_add, legendreCoeff_def,
    show (∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one u
        (Set.projIcc 0 1 zero_le_one t) * shiftedLegendreOrthonormal 0 t) = 0 by
      simpa [shiftedLegendreOrthonormal_zero] using hmean, zero_mul, sub_zero] at h1

/-- **Uniform sup-norm stability of Legendre projections on zero-mean $H^1(0, 1)$**:
$|P_n q(x)| \le 2 \|u'\|_{L^2(0, 1)} \le 2 \|u\|_{W^{1, 2}(0, 1)}$ for all $n \ge 1$ and
$x \in [0, 1]$. -/
theorem abs_legendreProj_le_two_mul_norm_of_integral_eq_zero
    (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hmean : ∫ x in (0 : ℝ)..1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u (Set.projIcc 0 1 zero_le_one x) = 0)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |legendreProj n (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
        (Set.projIcc 0 1 zero_le_one t)) x| ≤ 2 * ‖TauCeti.W1p.gradient u‖ := by
  have h1 := abs_intervalRepresentativeL_le_of_integral_eq_zero u hmean hx
  have h2 := abs_sub_legendreProj_le_of_w1p u hn hx
  set a := TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨x, hx⟩
  set b := legendreProj n (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
    (Set.projIcc 0 1 zero_le_one t)) x
  linarith [show |b| ≤ |a| + |a - b| by simpa [sub_sub_cancel] using abs_sub a (a - b)]

private def evalOnes : (j : ℕ) → TauCeti.IteratedGradient ℝ j →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | j + 1 => (evalOnes j).comp
      (ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ j) (1 : ℝ))
private theorem opNorm_evalOnes_le : ∀ j : ℕ, ‖evalOnes j‖ ≤ 1
  | 0 => by simp [evalOnes]
  | j + 1 => (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      have happ : ‖ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ j) (1 : ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by simpa using A.le_opNorm 1
      nlinarith [opNorm_evalOnes_le j, norm_nonneg (evalOnes j),
        norm_nonneg (ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ j) (1 : ℝ))]
private theorem sum_Ico_legendreCoeff_sq_step {f g : ℝ → ℝ}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f g 1)
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1)) {N M : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Ico N M, (legendreCoeff f m) ^ 2 ≤
      ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.Ico (N - 1) (M + 1), (legendreCoeff g j) ^ 2 := by
  have hterm : ∀ m ∈ Finset.Ico N M, (legendreCoeff f m) ^ 2 ≤
      (2 * (N : ℝ) ^ 2)⁻¹ * ((legendreCoeff g (m - 1)) ^ 2 + (legendreCoeff g (m + 1)) ^ 2) := by
    intro m hm
    have hmN : N ≤ m := (Finset.mem_Ico.mp hm).1; have hm1 : 1 ≤ m := hN.trans hmN
    have hip (k : ℕ) : legendreIP g k = legendreCoeff g k / Real.sqrt (2 * (k : ℝ) + 1) := by
      rw [legendreCoeff_eq_sqrt_mul_legendreIP,
        mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by positivity))]
    rw [legendreCoeff_eq_sqrt_mul_legendreIP, legendreIP_eq_of_hasWeakLineDerivOn h hg hm1,
      hip (m - 1), hip (m + 1)]
    set c1 := legendreCoeff g (m - 1); set c2 := legendreCoeff g (m + 1)
    set d0 : ℝ := 2 * (m : ℝ) + 1; set d1 : ℝ := 2 * ((m - 1 : ℕ) : ℝ) + 1
    set d2 : ℝ := 2 * ((m + 1 : ℕ) : ℝ) + 1
    have ⟨hd0, hd1, hd2⟩ : 0 < d0 ∧ 0 < d1 ∧ 0 < d2 := ⟨by positivity, by positivity, by positivity⟩
    have hN_le_m : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmN
    have hm_ge_1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
    have h2ab : (c1 / Real.sqrt d1 - c2 / Real.sqrt d2) ^ 2 ≤ 2 * (c1 ^ 2 / d1 + c2 ^ 2 / d2) := by
      nlinarith [sq_nonneg (c1 / Real.sqrt d1 + c2 / Real.sqrt d2),
        show (c1 / Real.sqrt d1) ^ 2 = c1 ^ 2 / d1 by rw [div_pow, Real.sq_sqrt hd1.le],
        show (c2 / Real.sqrt d2) ^ 2 = c2 ^ 2 / d2 by rw [div_pow, Real.sq_sqrt hd2.le]]
    calc (Real.sqrt d0 * ((c1 / Real.sqrt d1 - c2 / Real.sqrt d2) / (2 * d0))) ^ 2
        = (c1 / Real.sqrt d1 - c2 / Real.sqrt d2) ^ 2 / (4 * d0) := by
            rw [mul_pow, div_pow, Real.sq_sqrt hd0.le]; field_simp [hd0.ne']; ring
      _ ≤ (2 * (c1 ^ 2 / d1 + c2 ^ 2 / d2)) / (4 * d0) :=
            div_le_div_of_nonneg_right h2ab (by positivity)
      _ = c1 ^ 2 / (2 * d0 * d1) + c2 ^ 2 / (2 * d0 * d2) := by
            field_simp [hd0.ne', hd1.ne', hd2.ne']; ring
      _ ≤ c1 ^ 2 / (2 * (N : ℝ) ^ 2) + c2 ^ 2 / (2 * (N : ℝ) ^ 2) :=
            add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by
              dsimp [d0, d1]; rw [Nat.cast_sub hm1, Nat.cast_one]
              nlinarith [sq_nonneg ((m : ℝ) - N), sq_nonneg ((m : ℝ) - 1)]))
              (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by
                dsimp [d0, d2]; push_cast; nlinarith [sq_nonneg ((m : ℝ) - N)]))
      _ = (2 * (N : ℝ) ^ 2)⁻¹ * (c1 ^ 2 + c2 ^ 2) := by ring
  have hshift (σ : ℕ → ℕ) (hinj : Set.InjOn σ (Finset.Ico N M))
      (hsub : ∀ m ∈ Finset.Ico N M, σ m ∈ Finset.Ico (N - 1) (M + 1)) :
      ∑ m ∈ Finset.Ico N M, (legendreCoeff g (σ m)) ^ 2 ≤
        ∑ j ∈ Finset.Ico (N - 1) (M + 1), (legendreCoeff g j) ^ 2 := by
    rw [← Finset.sum_image (f := fun j ↦ (legendreCoeff g j) ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩; exact hsub m hm) fun _ _ _ ↦ sq_nonneg _
  have h1 := hshift (· - 1) (fun a ha b hb hab ↦ by
    have := hN.trans (Finset.mem_Ico.mp ha).1; have := hN.trans (Finset.mem_Ico.mp hb).1
    dsimp only at hab; omega) fun m hm ↦ by
      rcases Finset.mem_Ico.mp hm with ⟨ha, hb⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have h2 := hshift (· + 1) (fun _ _ _ _ hab ↦ by dsimp only at hab; omega) fun m hm ↦ by
    rcases Finset.mem_Ico.mp hm with ⟨ha, hb⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  exact ((Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum, Finset.sum_add_distrib])
    |>.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))).trans_eq (by ring)
private theorem sum_Ico_legendreCoeff_sq_wkp_aux :
    ∀ (r : ℕ) (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (r + 1)) (N M : ℕ),
      r + 1 ≤ N →
      ∑ m ∈ Finset.Ico N M, (legendreCoeff (fun x ↦ TauCeti.Wkp.value (r + 1) u x) m) ^ 2 ≤
        (∏ i ∈ Finset.range (r + 1), ((N - i : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ j ∈ Finset.Ico (N - (r + 1)) (M + (r + 1)),
            (legendreCoeff (fun x ↦ (evalOnes r).compLp (TauCeti.Wkp.iteratedGradient r u) x) j) ^ 2
  | 0, u, N, M, hN => by
    have hw := (show TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (TauCeti.Wkp.value 1 u) (TauCeti.Wkp.iteratedGradient 0 u) 1 by
      simpa [TauCeti.Wkp.value_one, TauCeti.Wkp.iteratedGradient_zero] using
        w1p_hasWeakLineDerivOn u).congr_ae_deriv (by
      filter_upwards [(evalOnes 0).coeFn_compLp (TauCeti.Wkp.iteratedGradient 0 u)] with x hx
      exact hx.symm)
    simpa [Finset.prod_range_one] using sum_Ico_legendreCoeff_sq_step hw
      (integrableOn_of_lp ((evalOnes 0).compLp (TauCeti.Wkp.iteratedGradient 0 u))) (M := M) hN
  | r + 1, u, N, M, hN => by
    set u₁ := TauCeti.Wkp.lowerOrder (r + 1) u
    have h1 := sum_Ico_legendreCoeff_sq_wkp_aux r u₁ N M (by omega)
    rw [congr_arg (fun w : Lp ℝ 2 _ ↦ (w : ℝ → ℝ)) (TauCeti.Wkp.value_succ (r + 1) u).symm] at h1
    have h2 := sum_Ico_legendreCoeff_sq_step
      (((((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient r u).clm_comp
        (evalOnes r)).hasWeakLineDerivOn (1 : ℝ)).congr_ae (by
          filter_upwards [(evalOnes r).coeFn_compLp (TauCeti.Wkp.iteratedGradient r u₁)] with x hx
          exact hx.symm)).congr_ae_deriv (by
          filter_upwards [(evalOnes (r + 1)).coeFn_compLp (TauCeti.Wkp.iteratedGradient (r + 1) u)]
            with x hx; rw [hx]; rfl))
      (integrableOn_of_lp ((evalOnes (r + 1)).compLp (TauCeti.Wkp.iteratedGradient (r + 1) u)))
      (N := N - (r + 1)) (M := M + (r + 1)) (by omega)
    rw [show N - (r + 1) - 1 = N - (r + 2) by omega,
      show M + (r + 1) + 1 = M + (r + 2) by omega] at h2
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by
      rw [← mul_assoc, ← mul_inv, ← Finset.prod_range_succ (n := r + 1)])
private theorem value_eq_firstOrder_value :
    ∀ (r : ℕ) (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (r + 1)),
      TauCeti.Wkp.value (r + 1) u = TauCeti.W1p.value (TauCeti.Wkp.firstOrder r u)
  | 0, u => by rw [TauCeti.Wkp.firstOrder_zero]; exact TauCeti.Wkp.value_one u
  | r + 1, u => by
    rw [TauCeti.Wkp.value_succ, TauCeti.Wkp.firstOrder_succ]
    exact value_eq_firstOrder_value r (TauCeti.Wkp.lowerOrder (r + 1) u)
private theorem wkp_value_ae_eq_rep (r : ℕ)
    (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (r + 1)) :
    (fun x ↦ TauCeti.Wkp.value (r + 1) u x) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder r u)
        (Set.projIcc 0 1 zero_le_one x) := by
  rw [value_eq_firstOrder_value]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one _

/-- **Sobolev $H^{r+1}(0, 1)$ Legendre $L^2$-projection rate**: for every $r \in \mathbb{N}$,
$u \in W^{r+1, 2}(0, 1)$ with continuous representative $q$, and $N \ge r + 1$,
$\sqrt{\int_0^1 (q(x) - P_N q(x))^2\, dx} \le (r+1)^{r+1} N^{-(r+1)} \|D^{r+1} u\|_{L^2(0, 1)}$. -/
theorem sqrt_integral_sub_legendreProj_sq_le_of_wkp (r : ℕ)
    (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (r + 1))
    {N : ℕ} (hN : r + 1 ≤ N) :
    Real.sqrt (∫ x in (0 : ℝ)..1,
        (TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder r u)
            (Set.projIcc 0 1 zero_le_one x) -
          legendreProj N (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one
            (TauCeti.Wkp.firstOrder r u) (Set.projIcc 0 1 zero_le_one t)) x) ^ 2) ≤
      (((r + 1 : ℕ) : ℝ) ^ (r + 1)) * (N : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) *
        ‖TauCeti.Wkp.iteratedGradient r u‖ := by
  let q : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one
    (TauCeti.Wkp.firstOrder r u) (Set.projIcc 0 1 zero_le_one x)
  have hq_cont := w1p_rep_continuousOn (TauCeti.Wkp.firstOrder r u)
  have hae : (fun x ↦ TauCeti.Wkp.value (r + 1) u x) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] q :=
    wkp_value_ae_eq_rep r u
  set B : ℝ := (((r + 1 : ℕ) : ℝ) ^ (r + 1) * (N : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) *
    ‖TauCeti.Wkp.iteratedGradient r u‖) ^ 2
  have htail (M : ℕ) : ∑ m ∈ Finset.Ico N M, (legendreCoeff q m) ^ 2 ≤ B := by
    simp_rw [fun m ↦ (legendreCoeff_congr_ae hae m).symm]
    set G := (evalOnes r).compLp (TauCeti.Wkp.iteratedGradient r u)
    have hbessel : ∑ j ∈ Finset.Ico (N - (r + 1)) (M + (r + 1)),
        (legendreCoeff (fun x ↦ G x) j) ^ 2 ≤ ‖TauCeti.Wkp.iteratedGradient r u‖ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hj ↦ Finset.mem_range.mpr
        (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ sq_nonneg _).trans <|
      (sum_legendreCoeff_sq_le_integral_sq (intervalIntegrable_of_lp G)
        (intervalIntegrable_sq_of_lp G) (M + (r + 1))).trans <|
      (intervalIntegral_sq_eq_lp_norm_sq G).le.trans (pow_le_pow_left₀ (norm_nonneg _)
        ((ContinuousLinearMap.norm_compLp_le _ _).trans <|
          (mul_le_mul_of_nonneg_right (opNorm_evalOnes_le r) (norm_nonneg _)).trans_eq
            (one_mul _)) 2)
    have hprod_le : (∏ i ∈ Finset.range (r + 1), ((N - i : ℕ) : ℝ) ^ 2)⁻¹ ≤
        (((r + 1 : ℕ) : ℝ) ^ (r + 1) * (N : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) ^ 2 := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hprod_ge : ((N : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (2 * (r + 1)) ≤
          ∏ i ∈ Finset.range (r + 1), ((N - i : ℕ) : ℝ) ^ 2 := by
        rw [show ((N : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (2 * (r + 1)) =
            ∏ _i ∈ Finset.range (r + 1), ((N : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i hi ↦
          pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr ?_) 2
        have hi' := Finset.mem_range.mp hi
        have h1 : i * (r + 1) ≤ N * r := (Nat.mul_le_mul_right _ (by omega)).trans <|
          (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_right _ hN)
        have h2 : (N - i) * (r + 1) + i * (r + 1) = N + N * r := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]; ring
        exact_mod_cast (by omega : N ≤ (N - i) * (r + 1))
      exact (inv_anti₀ (by positivity) hprod_ge).trans_eq (by
        rw [zpow_neg, zpow_natCast, mul_pow, inv_pow, div_pow, inv_div, pow_mul, pow_mul]; ring)
    exact ((sum_Ico_legendreCoeff_sq_wkp_aux r u N M hN).trans
      (mul_le_mul_of_nonneg_left hbessel (by positivity))).trans <| by
        dsimp only [B]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
  have hsq_le : ∫ x in (0 : ℝ)..1, (q x - legendreProj N q x) ^ 2 ≤ B := by
    refine le_of_tendsto (by
      simpa only [sub_zero] using (tendsto_const_nhds (x := ∫ x in (0 : ℝ)..1,
        (q x - legendreProj N q x) ^ 2)).sub (tendsto_integral_sub_legendreProj_sq hq_cont)) ?_
    filter_upwards [eventually_ge_atTop N] with M hNM
    have hpy (k : ℕ) := integral_sub_legendreProj_sq_add_sum_sq
      (hq_cont.intervalIntegrable_of_Icc zero_le_one)
      ((hq_cont.pow 2).intervalIntegrable_of_Icc zero_le_one) k
    linarith [hpy N, hpy M, htail M,
      Finset.sum_range_add_sum_Ico (fun m ↦ (legendreCoeff q m) ^ 2) hNM]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))

/-- **Sobolev $H^{r+1}(0, 1)$ Legendre $L^2$-projection rate** in terms of the full $W^{r+1, 2}$
norm `‖u‖` and `Wkp.value (r + 1) u`. -/
theorem sqrt_integral_sub_legendreProj_sq_le_of_wkp_value (r : ℕ)
    (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (r + 1))
    {N : ℕ} (hN : r + 1 ≤ N) :
    Real.sqrt (∫ x in (0 : ℝ)..1,
        (TauCeti.Wkp.value (r + 1) u x -
          legendreProj N (fun t ↦ TauCeti.Wkp.value (r + 1) u t) x) ^ 2) ≤
      (((r + 1 : ℕ) : ℝ) ^ (r + 1)) * (N : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) * ‖u‖ := by
  have hae := wkp_value_ae_eq_rep r u
  rw [intervalIntegral_congr_ae_Ioo (by
    filter_upwards [hae] with x hx; rw [hx, legendreProj_congr_ae hae N x])]
  exact (sqrt_integral_sub_legendreProj_sq_le_of_wkp r u hN).trans
    (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_iteratedGradient_le r u) (by positivity))

end SobolevLegendre
section Witnesses
/-- Non-vacuity witness: `shiftedLegendreOrthonormal 1` vanishes at the midpoint `1 / 2`. -/
theorem shiftedLegendreOrthonormal_one_half : shiftedLegendreOrthonormal 1 (1 / 2 : ℝ) = 0 := by
  simp [shiftedLegendreOrthonormal_apply]
/-- Exact sup-norm attainment witness: `shiftedLegendreOrthonormal 1 1 = √3`. -/
theorem shiftedLegendreOrthonormal_one_at_one :
    shiftedLegendreOrthonormal 1 (1 : ℝ) = Real.sqrt 3 := by
  rw [shiftedLegendreOrthonormal_one]; norm_num
/-- Sharpness witness for the degree hypothesis `k ≤ n + 1` in the algebraic Jackson theorem:
when `k = 2` and `n = 0`, `f(x) = x` has zero second derivative yet no constant polynomial
approximates it with error `0` on `[0, 1]`. -/
theorem not_exists_const_poly_approx_id :
    ¬ ∃ p : ℝ[X], p.natDegree ≤ 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - p.eval x| ≤ 0 := by
  rintro ⟨p, hp_deg, hp⟩
  have h0 : (0 : ℝ) - p.eval 0 = 0 := abs_nonpos_iff.mp (hp 0 ⟨le_rfl, zero_le_one⟩)
  have h1 : (1 : ℝ) - p.eval 1 = 0 := abs_nonpos_iff.mp (hp 1 ⟨zero_le_one, le_rfl⟩)
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp_deg), eval_C] at h0 h1; linarith

end Witnesses
end Polynomial
