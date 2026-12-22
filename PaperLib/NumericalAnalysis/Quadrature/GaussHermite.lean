module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Gauss–Hermite and Tensor-Product Gauss–Hermite Quadrature for Gaussian Measures

Univariate Gauss–Hermite quadrature on `ℝ` against `ProbabilityTheory.gaussianReal 0 1` and
anisotropic tensor-product Gauss–Hermite quadrature on `Fin m → ℝ` against
`MeasureTheory.Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)`, built on `TauCeti.hermiteℝ`.

## Main declarations

* Hermite orthogonality & real roots: `Quadrature.monic_hermiteℝ`,
  `Quadrature.natDegree_hermiteℝ_eq`, `Quadrature.hermiteℝ_ne_zero`,
  `Quadrature.integral_poly_mul_hermiteℝ_gaussianReal_eq_zero`,
  `Quadrature.existsUnique_strictMono_roots_hermiteℝ`, `Quadrature.gaussHermiteNodes`,
  `Quadrature.strictMono_gaussHermiteNodes`, `Quadrature.eval_hermiteℝ_gaussHermiteNodes`,
  `Quadrature.hermiteℝ_eq_prod_sub_gaussHermiteNodes`, `Quadrature.gaussHermiteNodes_rev`,
  `Quadrature.gaussHermiteNodes_one`.
* Univariate weights, exactness, positivity & sharpness: `Quadrature.gaussHermiteWeight`,
  `Quadrature.gaussHermiteEval`, `Quadrature.gaussHermiteEval_poly_eq_integral_of_degree_lt`,
  `Quadrature.gaussHermiteEval_poly_eq_integral`, `Quadrature.sum_gaussHermiteWeight_eq_one`,
  `Quadrature.gaussHermiteEval_const`, `Quadrature.gaussHermiteWeight_eq_integral_basis_sq`,
  `Quadrature.gaussHermiteWeight_pos`, `Quadrature.gaussHermiteWeight_rev`,
  `Quadrature.gaussHermiteWeight_one`, `Quadrature.gaussHermiteEval_one`,
  `Quadrature.gaussHermiteNodes_two_zero`, `Quadrature.gaussHermiteNodes_two_one`,
  `Quadrature.gaussHermiteWeight_two`, `Quadrature.gaussHermiteEval_two`,
  `Quadrature.gaussHermiteEval_hermiteℝ_sq_lt_integral`,
  `Quadrature.gaussHermiteEval_hermiteℝ_sq_ne_integral`.
* Tensor-product quadrature: `Quadrature.tensorGaussHermiteEval`,
  `Quadrature.tensorGaussHermiteEval_const`, `Quadrature.tensorGaussHermiteEval_zero`,
  `Quadrature.tensorGaussHermiteEval_succ`, `Quadrature.tensorGaussHermiteEval_insertNth`,
  `Quadrature.tensorGaussHermiteEval_coord_indep`, `Quadrature.tensorGaussHermiteEval_one_at_coord`,
  `Quadrature.tensorGaussHermiteEval_prod_eq`,
  `Quadrature.tensorGaussHermiteEval_mvPolynomial_eq_integral`.

## References

* Uta Seidler, Michael Griebel, *A Dimension-adaptive Combination Technique for Uncertainty
  Quantification*, arXiv:2204.05574 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Polynomial Topology

namespace Quadrature

/-! ### 1. Hermite polynomial orthogonality and strict real root separation -/

private theorem hermiteℝ_eq_map (n : ℕ) :
    TauCeti.hermiteℝ n = (Polynomial.hermite n).map (Int.castRingHom ℝ) :=
  Polynomial.funext fun x ↦ by
    rw [TauCeti.eval_hermiteℝ, ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]

/-- Every real probabilists' Hermite polynomial `TauCeti.hermiteℝ n` is monic. -/
theorem monic_hermiteℝ (n : ℕ) : (TauCeti.hermiteℝ n).Monic :=
  hermiteℝ_eq_map n ▸ (Polynomial.hermite_monic n).map (Int.castRingHom ℝ)

/-- Every real probabilists' Hermite polynomial `TauCeti.hermiteℝ n` has natural degree `n`. -/
@[simp, grind =]
theorem natDegree_hermiteℝ_eq (n : ℕ) : (TauCeti.hermiteℝ n).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (TauCeti.degree_hermiteℝ n)

/-- Every real probabilists' Hermite polynomial `TauCeti.hermiteℝ n` is nonzero. -/
theorem hermiteℝ_ne_zero (n : ℕ) : TauCeti.hermiteℝ n ≠ 0 := (monic_hermiteℝ n).ne_zero

private theorem eval_hermiteℝ_neg (n : ℕ) (x : ℝ) :
    (TauCeti.hermiteℝ n).eval (-x) = (-1 : ℝ) ^ n * (TauCeti.hermiteℝ n).eval x := by
  rw [TauCeti.eval_hermiteℝ, Polynomial.hermite_aeval_neg, TauCeti.eval_hermiteℝ]

private theorem integrable_poly_eval_gaussianReal (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x) (gaussianReal 0 1) :=
  TauCeti.integrable_eval_of_forall_integrable_pow
    (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) p

private theorem exists_sum_hermiteℝ_of_degree_lt :
    ∀ (m : ℕ) {p : ℝ[X]}, p.degree < (m : WithBot ℕ) →
      ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range m, Polynomial.C (c k) * TauCeti.hermiteℝ k
  | 0, p, hp => ⟨fun _ ↦ 0, by
      rw [Finset.sum_range_zero]; by_contra hne
      rw [Polynomial.degree_eq_natDegree hne] at hp
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hp)⟩
  | m + 1, p, hp => by
      let a : ℝ := p.coeff m
      let q : ℝ[X] := p - Polynomial.C a * TauCeti.hermiteℝ m
      have hq_deg : q.degree < (m : WithBot ℕ) := by
        rcases eq_or_ne q 0 with hq0 | hq0
        · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe m
        · rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; by_contra! hge
          have hp_nd : p.natDegree ≤ m := by
            rcases eq_or_ne p 0 with hp0 | hp0
            · simp [hp0]
            · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hp; omega
          have haH_nd : (Polynomial.C a * TauCeti.hermiteℝ m).natDegree ≤ m :=
            (Polynomial.natDegree_C_mul_le a _).trans (natDegree_hermiteℝ_eq m).le
          have hqm : q.natDegree = m :=
            le_antisymm ((Polynomial.natDegree_sub_le p _).trans (max_le hp_nd haH_nd)) hge
          have hm_coeff : (TauCeti.hermiteℝ m).coeff m = 1 := by
            have hlc := (monic_hermiteℝ m).leadingCoeff
            rwa [Polynomial.leadingCoeff, natDegree_hermiteℝ_eq m] at hlc
          exact Polynomial.leadingCoeff_ne_zero.mpr hq0
            (by rw [Polynomial.leadingCoeff, hqm]; simp [q, a, hm_coeff])
      obtain ⟨c, hc⟩ := exists_sum_hermiteℝ_of_degree_lt m hq_deg
      refine ⟨fun k ↦ if k = m then a else c k, ?_⟩
      have hsum : (∑ k ∈ Finset.range m,
            Polynomial.C (if k = m then a else c k) * TauCeti.hermiteℝ k) =
          ∑ k ∈ Finset.range m, Polynomial.C (c k) * TauCeti.hermiteℝ k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hk))]
      rw [Finset.sum_range_succ, hsum]; simp only [↓reduceIte, ← hc, q]; ring

/-- **Gaussian orthogonality of `TauCeti.hermiteℝ` against lower-degree polynomials**: for every
`n : ℕ` and every polynomial `p : ℝ[X]` with `p.degree < (n : WithBot ℕ)`,
`∫ x, p.eval x * (TauCeti.hermiteℝ n).eval x ∂(gaussianReal 0 1) = 0`. -/
theorem integral_poly_mul_hermiteℝ_gaussianReal_eq_zero {n : ℕ} {p : ℝ[X]}
    (hp : p.degree < (n : WithBot ℕ)) :
    ∫ x, p.eval x * (TauCeti.hermiteℝ n).eval x ∂(gaussianReal 0 1) = 0 := by
  obtain ⟨c, rfl⟩ := exists_sum_hermiteℝ_of_degree_lt n hp
  have hfun : (fun x : ℝ ↦
        (∑ k ∈ Finset.range n, Polynomial.C (c k) * TauCeti.hermiteℝ k).eval x *
          (TauCeti.hermiteℝ n).eval x) =
      fun x ↦ ∑ k ∈ Finset.range n,
        c k * ((TauCeti.hermiteℝ k).eval x * (TauCeti.hermiteℝ n).eval x) := by
    ext x; rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
  rw [hfun, integral_finsetSum _ fun k _ ↦ by
    have hint := integrable_poly_eval_gaussianReal (TauCeti.hermiteℝ k * TauCeti.hermiteℝ n)
    simpa only [Polynomial.eval_mul] using hint.const_mul (c k)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have horth := TauCeti.integral_hermite_mul_hermite_gaussianReal k n
  simp only [← TauCeti.eval_hermiteℝ, ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hk))] at horth
  rw [integral_const_mul, horth, mul_zero]

private theorem integral_poly_sq_gaussianReal_pos {q : ℝ[X]} (hq : q ≠ 0) :
    0 < ∫ x, (q.eval x) ^ 2 ∂(gaussianReal 0 1) := by
  have hex : ∃ x₀ : ℝ, q.eval x₀ ≠ 0 := by
    by_contra! hall; exact hq (Polynomial.funext fun x ↦ by simp [hall x])
  obtain ⟨x₀, hx₀⟩ := hex
  have hint : Integrable (fun x : ℝ ↦ (q.eval x) ^ 2) (gaussianReal 0 1) :=
    (integrable_poly_eval_gaussianReal (q ^ 2)).congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp only [smul_eq_mul]
  have hg_int : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (q.eval x) ^ 2) := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp hint
  have hg_cont : Continuous (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (q.eval x) ^ 2) := by
    have hpdf : Continuous (gaussianPDFReal 0 1) := by
      rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop
    exact hpdf.mul (q.continuous.pow 2)
  have hg_nonneg : 0 ≤ᶠ[ae volume] fun x : ℝ ↦ gaussianPDFReal 0 1 x * (q.eval x) ^ 2 :=
    Filter.Eventually.of_forall fun x ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (sq_nonneg _)
  exact (integral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int).mpr
    (hg_cont.isOpen_support.measure_pos volume
      ⟨x₀, Function.mem_support.mpr
        (mul_pos (gaussianPDFReal_pos 0 1 x₀ one_ne_zero) (sq_pos_of_ne_zero hx₀)).ne'⟩)

private theorem hasDerivAt_rodrigues_hermiteℝ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)) * (TauCeti.hermiteℝ n).eval t)
      (-Real.exp (-(x ^ 2 / 2)) * (TauCeti.hermiteℝ (n + 1)).eval x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
    have hdiv := ((by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x)
      |>.div_const 2).neg
    rwa [show -(2 * x / 2) = -x by ring] at hdiv
  have hpoly : TauCeti.hermiteℝ (n + 1) =
      Polynomial.X * TauCeti.hermiteℝ n - (TauCeti.hermiteℝ n).derivative := by
    rw [hermiteℝ_eq_map (n + 1), hermiteℝ_eq_map n, Polynomial.hermite_succ,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.derivative_map]
  refine (h1.exp.mul ((TauCeti.hermiteℝ n).hasDerivAt x)).congr_deriv ?_
  have hev := congrArg (Polynomial.eval x) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hev
  rw [hev]; ring

private theorem tendsto_rodrigues_hermiteℝ_atTop (n : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)) * (TauCeti.hermiteℝ n).eval t) atTop (𝓝 0) := by
  have hpow : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-(t ^ 2 / 2))) atTop (𝓝 0) :=
    fun k ↦ squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * t))
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) k),
          abs_of_pos (Real.exp_pos _), Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (pow_nonneg (by linarith) k))
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (1 / 2) (by norm_num))
  have hfun : (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)) * (TauCeti.hermiteℝ n).eval t) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (TauCeti.hermiteℝ n).coeff k * (t ^ k * Real.exp (-(t ^ 2 / 2))) := by
    ext t; rw [Polynomial.eval_eq_sum_range' (n := n + 1) (by simp), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, show (0 : ℝ) = ∑ _k ∈ Finset.range (n + 1), (0 : ℝ) by simp]
  exact tendsto_finsetSum _ fun k _ ↦ by simpa using (hpow k).const_mul _

private theorem tendsto_rodrigues_hermiteℝ_atBot (n : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)) * (TauCeti.hermiteℝ n).eval t) atBot (𝓝 0) := by
  have hfun : (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)) * (TauCeti.hermiteℝ n).eval t) =
      fun t : ℝ ↦ (-1 : ℝ) ^ n *
        (Real.exp (-((-t) ^ 2 / 2)) * (TauCeti.hermiteℝ n).eval (-t)) := by
    ext t; rw [neg_sq, eval_hermiteℝ_neg, ← mul_assoc, mul_comm ((-1 : ℝ) ^ n), mul_assoc,
      ← mul_assoc ((-1 : ℝ) ^ n), ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hfun]
  simpa using ((tendsto_rodrigues_hermiteℝ_atTop n).comp tendsto_neg_atBot_atTop).const_mul _

private theorem exists_hasDerivAt_eq_zero_Ioi_of_tendsto {f f' : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (ha0 : f a = 0) (htop : Tendsto f atTop (𝓝 0))
    (hdiff : ∀ x > a, HasDerivAt f (f' x) x) : ∃ c > a, f' c = 0 := by
  have hpos : ∀ (g g' : ℝ → ℝ) (x₀ : ℝ), Continuous g → g a = 0 → Tendsto g atTop (𝓝 0) →
      (∀ x > a, HasDerivAt g (g' x) x) → a < x₀ → 0 < g x₀ → ∃ c > a, g' c = 0 :=
    fun g g' x₀ hg hga hgtop hgdiff hx₀a hgt ↦ by
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hgtop.eventually (gt_mem_nhds hgt))
      set b := max M (x₀ + 1); have hxb : x₀ < b := by linarith [le_max_right M (x₀ + 1)]
      obtain ⟨c, hcIcc, hcmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (hx₀a.trans hxb).le) hg.continuousOn
      have hcge : g x₀ ≤ g c := hcmax ⟨hx₀a.le, hxb.le⟩
      have hcIoo : c ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hcIcc.1 (fun h ↦ by linarith [h ▸ hcge]),
         lt_of_le_of_ne hcIcc.2 (fun h ↦ by linarith [h ▸ hcge, hM b (le_max_left M (x₀ + 1))])⟩
      exact ⟨c, hcIoo.1,
        (hcmax.isLocalMax (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt_eq_zero (hgdiff c hcIoo.1)⟩
  by_cases hzero : ∀ x > a, f x = 0
  · exact ⟨a + 1, by linarith, (hdiff (a + 1) (by linarith)).unique
      ((hasDerivAt_const (a + 1) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith)) fun x hx ↦ hzero x hx))⟩
  · push Not at hzero; obtain ⟨x₀, hx₀a, hx₀ne⟩ := hzero
    rcases lt_or_gt_of_ne hx₀ne with hneg | hgt
    · obtain ⟨c, hc, hfc⟩ := hpos (fun x ↦ -f x) (fun x ↦ -f' x) x₀ hf.neg (by simp [ha0])
        (by simpa using htop.neg) (fun x hx ↦ (hdiff x hx).fun_neg) hx₀a (neg_pos.mpr hneg)
      exact ⟨c, hc, neg_eq_zero.mp hfc⟩
    · exact hpos f f' x₀ hf ha0 htop hdiff hx₀a hgt

private theorem exists_strictMono_roots_hermiteℝ :
    ∀ n : ℕ, ∃ ξ : Fin n → ℝ, StrictMono ξ ∧ ∀ i, (TauCeti.hermiteℝ n).eval (ξ i) = 0
  | 0 => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | 1 => ⟨fun _ ↦ 0, fun i j hij ↦ by omega, fun _ ↦ by simp [TauCeti.eval_hermiteℝ]⟩
  | m + 2 => by
      obtain ⟨r, hr_mono, hr_root⟩ := exists_strictMono_roots_hermiteℝ (m + 1)
      let F : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2 / 2)) * (TauCeti.hermiteℝ (m + 1)).eval t
      let F' : ℝ → ℝ := fun t ↦ -Real.exp (-(t ^ 2 / 2)) * (TauCeti.hermiteℝ (m + 2)).eval t
      have hF_diff : ∀ t, HasDerivAt F (F' t) t := hasDerivAt_rodrigues_hermiteℝ (m + 1)
      have hF_cont : Continuous F :=
        continuous_iff_continuousAt.mpr fun t ↦ (hF_diff t).continuousAt
      have hF_root : ∀ i, F (r i) = 0 := fun i ↦ by simp only [F, hr_root i, mul_zero]
      have hroot' : ∀ {c}, F' c = 0 → (TauCeti.hermiteℝ (m + 2)).eval c = 0 :=
        fun hc ↦ (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr (Real.exp_pos _).ne')
      obtain ⟨dl, hdl_gt, hdl_F⟩ := exists_hasDerivAt_eq_zero_Ioi_of_tendsto (a := -r 0)
        (hF_cont.comp continuous_neg) (by simpa using hF_root 0)
        ((tendsto_rodrigues_hermiteℝ_atBot (m + 1)).comp tendsto_neg_atTop_atBot)
        (fun t _ ↦ by simpa [Function.comp_def] using (hF_diff (-t)).comp t (hasDerivAt_id t).neg)
      have hmid : ∀ i : Fin m, ∃ c ∈ Set.Ioo (r i.castSucc) (r i.succ),
          (TauCeti.hermiteℝ (m + 2)).eval c = 0 := fun i ↦ by
        obtain ⟨c, hcIoo, hFc⟩ := exists_hasDerivAt_eq_zero (hr_mono i.castSucc_lt_succ)
          hF_cont.continuousOn ((hF_root i.castSucc).trans (hF_root i.succ).symm)
          (fun t _ ↦ hF_diff t)
        exact ⟨c, hcIoo, hroot' hFc⟩
      choose cm hcm_Ioo hcm_root using hmid
      obtain ⟨cr, hcr_gt, hcr_F⟩ := exists_hasDerivAt_eq_zero_Ioi_of_tendsto hF_cont
        (hF_root (Fin.last m)) (tendsto_rodrigues_hermiteℝ_atTop (m + 1)) (fun t _ ↦ hF_diff t)
      let s : Fin (m + 2) → ℝ := Fin.cons (-dl) (Fin.snoc cm cr)
      refine ⟨s, Fin.strictMono_iff_lt_succ.mpr fun k ↦ lt_trans (b := r k) ?_ ?_, ?_⟩
      · exact Fin.cases (by simpa [s] using neg_lt.mp hdl_gt)
          (fun i ↦ by rw [← Fin.succ_castSucc]; simpa [s] using (hcm_Ioo i).2) k
      · exact Fin.lastCases (by simpa [s] using hcr_gt) (fun i ↦ by simpa [s] using (hcm_Ioo i).1) k
      · exact Fin.cases (by simpa [s] using hroot' (neg_eq_zero.mp hdl_F))
          (Fin.lastCases (by simpa [s] using hroot' hcr_F) (fun i ↦ by simpa [s] using hcm_root i))

private theorem unique_strictMono_roots_hermiteℝ {n : ℕ} {ξ η : Fin n → ℝ}
    (hξ_mono : StrictMono ξ) (hξ_root : ∀ i, (TauCeti.hermiteℝ n).eval (ξ i) = 0)
    (hη_mono : StrictMono η) (hη_root : ∀ i, (TauCeti.hermiteℝ n).eval (η i) = 0) :
    η = ξ := by
  classical
  set S : Finset ℝ := (TauCeti.hermiteℝ n).roots.toFinset
  have hmem : ∀ (f : Fin n → ℝ), (∀ i, (TauCeti.hermiteℝ n).eval (f i) = 0) → ∀ i, f i ∈ S :=
    fun f hf i ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hermiteℝ_ne_zero n)).mpr (hf i))
  have hsub : Finset.univ.image ξ ⊆ S := fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hmem ξ hξ_root i
  have hcard_le : S.card ≤ n :=
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (natDegree_hermiteℝ_eq n).le)
  have hcard_ge : n ≤ S.card := by
    calc n = (Finset.univ.image ξ).card := by
          rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ S.card := Finset.card_le_card hsub
  have hcard : S.card = n := le_antisymm hcard_le hcard_ge
  rw [Finset.orderEmbOfFin_unique hcard (hmem η hη_root) hη_mono,
    Finset.orderEmbOfFin_unique hcard (hmem ξ hξ_root) hξ_mono]

/-- **Unique strict real root separation for `TauCeti.hermiteℝ`**: for every `n : ℕ`, there exists
a unique strictly increasing tuple `ξ : Fin n → ℝ` of roots of `TauCeti.hermiteℝ n`. -/
theorem existsUnique_strictMono_roots_hermiteℝ (n : ℕ) :
    ∃! ξ : Fin n → ℝ, StrictMono ξ ∧ ∀ i, (TauCeti.hermiteℝ n).eval (ξ i) = 0 := by
  obtain ⟨ξ, hξ_mono, hξ_root⟩ := exists_strictMono_roots_hermiteℝ n
  exact ⟨ξ, ⟨hξ_mono, hξ_root⟩, fun η ⟨hη_mono, hη_root⟩ ↦
    unique_strictMono_roots_hermiteℝ hξ_mono hξ_root hη_mono hη_root⟩

/-- Monic linear factorization of `TauCeti.hermiteℝ n` along any strictly increasing tuple of its
real roots. -/
theorem hermiteℝ_eq_prod_sub_of_strictMono_roots {n : ℕ} {ξ : Fin n → ℝ}
    (hξ_mono : StrictMono ξ) (hξ_root : ∀ i, (TauCeti.hermiteℝ n).eval (ξ i) = 0) :
    TauCeti.hermiteℝ n = ∏ i : Fin n, (Polynomial.X - Polynomial.C (ξ i)) := by
  let P : ℝ[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (ξ i))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (ξ i)
  have hP_deg : P.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (ξ i)]; simp
  exact Polynomial.eq_of_degree_le_of_eval_index_eq (s := Finset.univ) hξ_mono.injective.injOn
    (by simp [TauCeti.degree_hermiteℝ]) ((TauCeti.degree_hermiteℝ n).trans hP_deg.symm)
    ((monic_hermiteℝ n).leadingCoeff.trans hP_monic.leadingCoeff.symm) fun i _ ↦ by
      rw [hξ_root i]; symm; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The `n` strictly increasing Gauss–Hermite quadrature nodes on `ℝ`, defined as the unique
strictly increasing `n`-tuple of real roots of `TauCeti.hermiteℝ n`. -/
noncomputable def gaussHermiteNodes (n : ℕ) : Fin n → ℝ :=
  Classical.choose (existsUnique_strictMono_roots_hermiteℝ n)

theorem gaussHermiteNodes_def (n : ℕ) :
    gaussHermiteNodes n = Classical.choose (existsUnique_strictMono_roots_hermiteℝ n) := rfl

/-- The Gauss–Hermite nodes `gaussHermiteNodes n` are strictly increasing. -/
theorem strictMono_gaussHermiteNodes (n : ℕ) : StrictMono (gaussHermiteNodes n) :=
  (Classical.choose_spec (existsUnique_strictMono_roots_hermiteℝ n)).1.1

/-- The Gauss–Hermite nodes `gaussHermiteNodes n` are pairwise distinct. -/
theorem injective_gaussHermiteNodes (n : ℕ) : Function.Injective (gaussHermiteNodes n) :=
  (strictMono_gaussHermiteNodes n).injective

/-- Every Gauss–Hermite node is a root of `TauCeti.hermiteℝ n`. -/
theorem eval_hermiteℝ_gaussHermiteNodes (n : ℕ) (i : Fin n) :
    (TauCeti.hermiteℝ n).eval (gaussHermiteNodes n i) = 0 :=
  (Classical.choose_spec (existsUnique_strictMono_roots_hermiteℝ n)).1.2 i

/-- Every Gauss–Hermite node is a real root of `Polynomial.hermite n`. -/
@[simp, grind =]
theorem aeval_hermite_gaussHermiteNodes (n : ℕ) (i : Fin n) :
    Polynomial.aeval (gaussHermiteNodes n i) (Polynomial.hermite n) = 0 := by
  simpa only [TauCeti.eval_hermiteℝ] using eval_hermiteℝ_gaussHermiteNodes n i

/-- Uniqueness characterization of `gaussHermiteNodes n`: any strictly increasing `n`-tuple of
roots of `TauCeti.hermiteℝ n` equals `gaussHermiteNodes n`. -/
theorem eq_gaussHermiteNodes_of_strictMono_roots {n : ℕ} {ξ : Fin n → ℝ}
    (hmono : StrictMono ξ) (hroot : ∀ i, (TauCeti.hermiteℝ n).eval (ξ i) = 0) :
    ξ = gaussHermiteNodes n :=
  (Classical.choose_spec (existsUnique_strictMono_roots_hermiteℝ n)).2 ξ ⟨hmono, hroot⟩

/-- Monic nodal factorization of `TauCeti.hermiteℝ n` over `gaussHermiteNodes n`. -/
theorem hermiteℝ_eq_prod_sub_gaussHermiteNodes (n : ℕ) :
    TauCeti.hermiteℝ n = ∏ i : Fin n, (Polynomial.X - Polynomial.C (gaussHermiteNodes n i)) :=
  hermiteℝ_eq_prod_sub_of_strictMono_roots (strictMono_gaussHermiteNodes n)
    (eval_hermiteℝ_gaussHermiteNodes n)

/-- Reflection symmetry of Gauss–Hermite nodes:
`gaussHermiteNodes n (Fin.rev i) = -gaussHermiteNodes n i`. -/
theorem gaussHermiteNodes_rev (n : ℕ) (i : Fin n) :
    gaussHermiteNodes n (Fin.rev i) = -gaussHermiteNodes n i := by
  have hEq : (fun j : Fin n ↦ -gaussHermiteNodes n (Fin.rev j)) = gaussHermiteNodes n :=
    eq_gaussHermiteNodes_of_strictMono_roots
      (fun a b hab ↦ neg_lt_neg (strictMono_gaussHermiteNodes n (Fin.rev_lt_rev.mpr hab)))
      (fun j ↦ by rw [eval_hermiteℝ_neg, eval_hermiteℝ_gaussHermiteNodes, mul_zero])
  linarith [congrFun hEq i]

/-- The unique `1`-point Gauss–Hermite node is `0`. -/
@[simp, grind =]
theorem gaussHermiteNodes_one : gaussHermiteNodes 1 0 = 0 := by
  have h := gaussHermiteNodes_rev 1 0
  rw [Subsingleton.elim (Fin.rev (0 : Fin 1)) 0] at h; linarith

/-! ### 2. Univariate Gauss–Hermite weights and quadrature rule -/

/-- The `i`-th Gauss–Hermite quadrature weight for the `n`-point rule against `gaussianReal 0 1`,
given by `∫ x, (Lagrange.basis Finset.univ (gaussHermiteNodes n) i).eval x ∂(gaussianReal 0 1)`. -/
noncomputable def gaussHermiteWeight (n : ℕ) (i : Fin n) : ℝ :=
  ∫ x, (Lagrange.basis Finset.univ (gaussHermiteNodes n) i).eval x ∂(gaussianReal 0 1)

theorem gaussHermiteWeight_def (n : ℕ) (i : Fin n) :
    gaussHermiteWeight n i =
      ∫ x, (Lagrange.basis Finset.univ (gaussHermiteNodes n) i).eval x ∂(gaussianReal 0 1) := rfl

section UnivariateEval

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Evaluation of the `n`-point Gauss–Hermite quadrature rule on `f : ℝ → E`:
`∑ i : Fin n, gaussHermiteWeight n i • f (gaussHermiteNodes n i)`. -/
noncomputable def gaussHermiteEval (n : ℕ) (f : ℝ → E) : E :=
  ∑ i : Fin n, gaussHermiteWeight n i • f (gaussHermiteNodes n i)

theorem gaussHermiteEval_def (n : ℕ) (f : ℝ → E) :
    gaussHermiteEval n f = ∑ i : Fin n, gaussHermiteWeight n i • f (gaussHermiteNodes n i) := rfl

@[simp, grind =] theorem gaussHermiteEval_apply (n : ℕ) (f : ℝ → E) :
    gaussHermiteEval n f = ∑ i : Fin n, gaussHermiteWeight n i • f (gaussHermiteNodes n i) := rfl

/-- Pointwise nodal congruence for `gaussHermiteEval`. -/
theorem gaussHermiteEval_congr {n : ℕ} {f g : ℝ → E}
    (h : ∀ i : Fin n, f (gaussHermiteNodes n i) = g (gaussHermiteNodes n i)) :
    gaussHermiteEval n f = gaussHermiteEval n g :=
  Finset.sum_congr rfl fun i _ ↦ by rw [h i]

/-- `gaussHermiteEval` maps the zero integrand to `0`. -/
theorem gaussHermiteEval_zero (n : ℕ) : gaussHermiteEval n (fun _ ↦ (0 : E)) = 0 :=
  by simp [gaussHermiteEval_apply]

/-- Additivity of `gaussHermiteEval`. -/
theorem gaussHermiteEval_add (n : ℕ) (f g : ℝ → E) :
    gaussHermiteEval n (fun x ↦ f x + g x) = gaussHermiteEval n f + gaussHermiteEval n g := by
  simp [gaussHermiteEval_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `gaussHermiteEval`. -/
theorem gaussHermiteEval_smul (n : ℕ) (c : ℝ) (f : ℝ → E) :
    gaussHermiteEval n (fun x ↦ c • f x) = c • gaussHermiteEval n f := by
  simp only [gaussHermiteEval_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Subtractivity of `gaussHermiteEval`. -/
theorem gaussHermiteEval_sub (n : ℕ) (f g : ℝ → E) :
    gaussHermiteEval n (fun x ↦ f x - g x) = gaussHermiteEval n f - gaussHermiteEval n g := by
  simp [gaussHermiteEval_apply, smul_sub, Finset.sum_sub_distrib]

end UnivariateEval

/-- **Gauss–Hermite polynomial exactness** (`degree` version): for every `n : ℕ` and every real
polynomial `p : ℝ[X]` with `p.degree < ((2 * n : ℕ) : WithBot ℕ)`, the `n`-point Gauss–Hermite rule
integrates `p` exactly against `gaussianReal 0 1`. -/
theorem gaussHermiteEval_poly_eq_integral_of_degree_lt (n : ℕ) {p : ℝ[X]}
    (hp : p.degree < ((2 * n : ℕ) : WithBot ℕ)) :
    gaussHermiteEval n (fun x ↦ p.eval x) = ∫ x, p.eval x ∂(gaussianReal 0 1) := by
  let H : ℝ[X] := TauCeti.hermiteℝ n
  have hH_ne : H ≠ 0 := hermiteℝ_ne_zero n
  have hH_deg : H.degree = (n : WithBot ℕ) := TauCeti.degree_hermiteℝ n
  let q : ℝ[X] := p / H
  let r : ℝ[X] := p % H
  have hdiv : H * q + r = p := EuclideanDomain.div_add_mod p H
  have hr_deg : r.degree < (n : WithBot ℕ) := by
    simpa [hH_deg] using Polynomial.degree_mod_lt p hH_ne
  have hq_deg : q.degree < (n : WithBot ℕ) := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · have hr2n : r.degree < ((2 * n : ℕ) : WithBot ℕ) :=
        hr_deg.trans_le (Nat.cast_le.mpr (by omega))
      have hHq_lt : (H * q).degree < ((2 * n : ℕ) : WithBot ℕ) :=
        eq_sub_of_add_eq hdiv ▸ (Polynomial.degree_sub_le p r).trans_lt (max_lt hp hr2n)
      rw [Polynomial.degree_mul, hH_deg, Polynomial.degree_eq_natDegree hq0] at hHq_lt
      have hnat : n + q.natDegree < 2 * n := by exact_mod_cast hHq_lt
      rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; omega
  have hHq_int : ∫ x, (H * q).eval x ∂(gaussianReal 0 1) = 0 := by
    have hcomm : (fun x : ℝ ↦ (H * q).eval x) = fun x ↦ q.eval x * H.eval x := by
      ext x; rw [Polynomial.eval_mul, mul_comm]
    rw [hcomm]; exact integral_poly_mul_hermiteℝ_gaussianReal_eq_zero hq_deg
  have hinj : Set.InjOn (gaussHermiteNodes n) (Finset.univ : Finset (Fin n)) :=
    (injective_gaussHermiteNodes n).injOn
  have hr_interp : r = ∑ i : Fin n, Polynomial.C (p.eval (gaussHermiteNodes n i)) *
      Lagrange.basis Finset.univ (gaussHermiteNodes n) i := by
    have hr_card : r.degree < (Finset.univ : Finset (Fin n)).card := by simpa using hr_deg
    rw [Lagrange.eq_interpolate_of_eval_eq (fun i ↦ p.eval (gaussHermiteNodes n i)) hinj hr_card]
    · rfl
    · intro i _
      have hev := congrArg (Polynomial.eval (gaussHermiteNodes n i)) hdiv
      simpa [H, Polynomial.eval_add, Polynomial.eval_mul] using hev
  have hsplit : (fun x : ℝ ↦ p.eval x) = fun x ↦ (H * q).eval x + r.eval x := by
    ext x; rw [← hdiv, Polynomial.eval_add]
  have hr_fun : (fun x : ℝ ↦ r.eval x) = fun x ↦ ∑ i : Fin n,
      p.eval (gaussHermiteNodes n i) *
        (Lagrange.basis Finset.univ (gaussHermiteNodes n) i).eval x := by
    ext x; simp [hr_interp, Polynomial.eval_finsetSum, Polynomial.eval_mul]
  calc gaussHermiteEval n (fun x ↦ p.eval x)
      = ∑ i : Fin n, p.eval (gaussHermiteNodes n i) *
          ∫ x, (Lagrange.basis Finset.univ (gaussHermiteNodes n) i).eval x ∂(gaussianReal 0 1) := by
          simp only [gaussHermiteEval_apply, gaussHermiteWeight_def, smul_eq_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ i : Fin n, ∫ x, p.eval (gaussHermiteNodes n i) *
          (Lagrange.basis Finset.univ (gaussHermiteNodes n) i).eval x ∂(gaussianReal 0 1) :=
          Finset.sum_congr rfl fun _ _ ↦ (integral_const_mul _ _).symm
    _ = ∫ x, r.eval x ∂(gaussianReal 0 1) := by
          rw [hr_fun, integral_finsetSum _ fun i _ ↦
            (integrable_poly_eval_gaussianReal _).const_mul (p.eval (gaussHermiteNodes n i))]
    _ = ∫ x, p.eval x ∂(gaussianReal 0 1) := by
          rw [hsplit, integral_add (integrable_poly_eval_gaussianReal (H * q))
            (integrable_poly_eval_gaussianReal r), hHq_int, zero_add]

/-- **Gauss–Hermite polynomial exactness of degree `2 * n - 1`**: for `1 ≤ n` and any real
polynomial `p : ℝ[X]` with `p.natDegree ≤ 2 * n - 1`, `gaussHermiteEval n` integrates `p`
exactly against `gaussianReal 0 1`. -/
theorem gaussHermiteEval_poly_eq_integral {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * n - 1) :
    gaussHermiteEval n (fun x ↦ p.eval x) = ∫ x, p.eval x ∂(gaussianReal 0 1) :=
  gaussHermiteEval_poly_eq_integral_of_degree_lt n
    (Polynomial.degree_le_natDegree.trans_lt
      (Nat.cast_lt.mpr (lt_of_le_of_lt hp (Nat.sub_lt (by omega) zero_lt_one))))

/-- For `1 ≤ n`, the `n` Gauss–Hermite weights sum to `1`. -/
theorem sum_gaussHermiteWeight_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin n, gaussHermiteWeight n i = 1 := by
  simpa [gaussHermiteEval_apply] using
    gaussHermiteEval_poly_eq_integral hn (p := (1 : ℝ[X])) (by simp)

/-- For `1 ≤ n`, `gaussHermiteEval n` reproduces every constant vector `c : E`. -/
theorem gaussHermiteEval_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 1 ≤ n) (c : E) :
    gaussHermiteEval n (fun _ ↦ c) = c := by
  rw [gaussHermiteEval_apply, ← Finset.sum_smul, sum_gaussHermiteWeight_eq_one hn, one_smul]

/-- Squared-Lagrange-basis representation of each Gauss–Hermite weight:
`gaussHermiteWeight n i = ∫ x, ((Lagrange.basis Finset.univ (gaussHermiteNodes n) i).eval x) ^ 2`
against `gaussianReal 0 1`. -/
theorem gaussHermiteWeight_eq_integral_basis_sq (n : ℕ) (i : Fin n) :
    gaussHermiteWeight n i =
      ∫ x, ((Lagrange.basis Finset.univ (gaussHermiteNodes n) i).eval x) ^ 2
        ∂(gaussianReal 0 1) := by
  have hn : 1 ≤ n := Fin.pos i
  let L : ℝ[X] := Lagrange.basis Finset.univ (gaussHermiteNodes n) i
  have hinj : Set.InjOn (gaussHermiteNodes n) (Finset.univ : Finset (Fin n)) :=
    (injective_gaussHermiteNodes n).injOn
  have hL_deg : L.natDegree = n - 1 := by
    simpa [L] using Lagrange.natDegree_basis hinj (Finset.mem_univ i)
  have hsq_deg : (L ^ 2).natDegree ≤ 2 * n - 1 := by
    have hle : (L ^ 2).natDegree ≤ 2 * L.natDegree := Polynomial.natDegree_pow_le
    omega
  have hexact := gaussHermiteEval_poly_eq_integral hn (p := L ^ 2) hsq_deg
  simp only [Polynomial.eval_pow] at hexact
  rw [← hexact, gaussHermiteEval_apply,
    Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)]
  · simp [L, Lagrange.eval_basis_self hinj (Finset.mem_univ i)]
  · simp [L, Lagrange.eval_basis_of_ne hji.symm (Finset.mem_univ j)]

/-- **Strict positivity of Gauss–Hermite weights**: for every `n : ℕ` and `i : Fin n`,
`0 < gaussHermiteWeight n i`. -/
theorem gaussHermiteWeight_pos {n : ℕ} (i : Fin n) :
    0 < gaussHermiteWeight n i :=
  gaussHermiteWeight_eq_integral_basis_sq n i ▸ integral_poly_sq_gaussianReal_pos
    (Lagrange.basis_ne_zero (injective_gaussHermiteNodes n).injOn (Finset.mem_univ i))

/-- Reflection symmetry of Gauss–Hermite weights:
`gaussHermiteWeight n (Fin.rev i) = gaussHermiteWeight n i`. -/
theorem gaussHermiteWeight_rev (n : ℕ) (i : Fin n) :
    gaussHermiteWeight n (Fin.rev i) = gaussHermiteWeight n i := by
  have hbasis : ∀ x : ℝ,
      (Lagrange.basis Finset.univ (gaussHermiteNodes n) (Fin.rev i)).eval x =
        (Lagrange.basis Finset.univ (gaussHermiteNodes n) i).eval (-x) := fun x ↦ by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    have himg : (Finset.univ.erase i).image Fin.rev = Finset.univ.erase (Fin.rev i) := by
      ext k; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨j, hji, h⟩ ↦ h ▸ Fin.rev_injective.ne hji,
        fun hk ↦ ⟨Fin.rev k, fun h ↦ hk (by rw [← h, Fin.rev_rev]), Fin.rev_rev k⟩⟩
    rw [← himg, Finset.prod_image fun a _ b _ hab ↦ Fin.rev_injective hab]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [gaussHermiteNodes_rev n i, gaussHermiteNodes_rev n j]
    have hden : -gaussHermiteNodes n i - -gaussHermiteNodes n j =
        -(gaussHermiteNodes n i - gaussHermiteNodes n j) := by ring
    have hnum : x - -gaussHermiteNodes n j = -(-x - gaussHermiteNodes n j) := by ring
    rw [hden, hnum, inv_neg, neg_mul_neg]
  rw [gaussHermiteWeight_def, gaussHermiteWeight_def, funext hbasis,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]; simp only [smul_eq_mul]
  rw [← integral_neg_eq_self (fun x : ℝ ↦ gaussianPDFReal 0 1 x *
      (Lagrange.basis Finset.univ (gaussHermiteNodes n) i).eval (-x))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [TauCeti.Probability.gaussianPDFReal_zero_neg, neg_neg]

/-! ### Low-order explicit formulas (`n = 1`, `n = 2`) and degree-`2n` sharpness -/

/-- The unique weight of the `1`-point Gauss–Hermite rule equals `1`. -/
@[simp, grind =] theorem gaussHermiteWeight_one : gaussHermiteWeight 1 0 = 1 := by
  simpa [Fin.sum_univ_one] using sum_gaussHermiteWeight_eq_one le_rfl

/-- Explicit evaluation of the `1`-point Gauss–Hermite rule: `gaussHermiteEval 1 f = f 0`. -/
theorem gaussHermiteEval_one {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E) :
    gaussHermiteEval 1 f = f 0 := by simp [gaussHermiteEval_apply]

private theorem gaussHermiteNodes_two_eq : gaussHermiteNodes 2 = ![(-1 : ℝ), 1] := by
  have hev : ∀ x : ℝ, (TauCeti.hermiteℝ 2).eval x = x ^ 2 - 1 := fun x ↦ by
    rw [TauCeti.eval_hermiteℝ, show (2 : ℕ) = 0 + 2 from rfl, Polynomial.hermite_add_two,
      Polynomial.hermite_one, Polynomial.hermite_zero]; simp [sq]
  refine (eq_gaussHermiteNodes_of_strictMono_roots ?_ ?_).symm
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i; fin_cases i <;> simp [hev]

/-- First node of the `2`-point Gauss–Hermite rule: `gaussHermiteNodes 2 0 = -1`. -/
@[simp, grind =] theorem gaussHermiteNodes_two_zero : gaussHermiteNodes 2 0 = -1 := by
  rw [gaussHermiteNodes_two_eq]; rfl

/-- Second node of the `2`-point Gauss–Hermite rule: `gaussHermiteNodes 2 1 = 1`. -/
@[simp, grind =] theorem gaussHermiteNodes_two_one : gaussHermiteNodes 2 1 = 1 := by
  rw [gaussHermiteNodes_two_eq]; rfl

/-- Every weight of the `2`-point Gauss–Hermite rule equals `1 / 2`. -/
@[simp, grind =] theorem gaussHermiteWeight_two (i : Fin 2) : gaussHermiteWeight 2 i = 1 / 2 := by
  have hsum : gaussHermiteWeight 2 0 + gaussHermiteWeight 2 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_gaussHermiteWeight_eq_one (by decide : 1 ≤ 2)
  have hsym : gaussHermiteWeight 2 1 = gaussHermiteWeight 2 0 := by
    simpa using gaussHermiteWeight_rev 2 0
  fin_cases i
  · change gaussHermiteWeight 2 0 = 1 / 2; linarith
  · change gaussHermiteWeight 2 1 = 1 / 2; linarith

/-- Explicit evaluation of the `2`-point Gauss–Hermite rule:
`gaussHermiteEval 2 f = (1 / 2) • f (-1) + (1 / 2) • f 1`. -/
theorem gaussHermiteEval_two {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E) :
    gaussHermiteEval 2 f = (1 / 2 : ℝ) • f (-1) + (1 / 2 : ℝ) • f 1 := by
  simp [gaussHermiteEval_apply, Fin.sum_univ_two]

/-- **Degree-`2 * n` sharpness of Gauss–Hermite quadrature**: for every `n : ℕ`, the monic
degree-`2 * n` polynomial `(TauCeti.hermiteℝ n) ^ 2` vanishes at every `n`-point Gauss–Hermite
node while its standard Gaussian integral equals `n! > 0`. -/
theorem gaussHermiteEval_hermiteℝ_sq_lt_integral (n : ℕ) :
    gaussHermiteEval n (fun x ↦ ((TauCeti.hermiteℝ n).eval x) ^ 2) = 0 ∧
      (∫ x, ((TauCeti.hermiteℝ n).eval x) ^ 2 ∂(gaussianReal 0 1)) = (n.factorial : ℝ) ∧
      gaussHermiteEval n (fun x ↦ ((TauCeti.hermiteℝ n).eval x) ^ 2) <
        ∫ x, ((TauCeti.hermiteℝ n).eval x) ^ 2 ∂(gaussianReal 0 1) := by
  have heval : gaussHermiteEval n (fun x ↦ ((TauCeti.hermiteℝ n).eval x) ^ 2) = 0 := by
    simp [gaussHermiteEval_apply]
  have hint : (∫ x, ((TauCeti.hermiteℝ n).eval x) ^ 2 ∂(gaussianReal 0 1)) =
      (n.factorial : ℝ) := by
    simpa [← TauCeti.eval_hermiteℝ, sq] using TauCeti.integral_hermite_mul_hermite_gaussianReal n n
  exact ⟨heval, hint, by rw [heval, hint]; exact Nat.cast_pos.mpr n.factorial_pos⟩

/-- Explicit exactness failure at degree `2 * n`: `gaussHermiteEval n` does not integrate
`(TauCeti.hermiteℝ n) ^ 2` exactly. -/
theorem gaussHermiteEval_hermiteℝ_sq_ne_integral (n : ℕ) :
    gaussHermiteEval n (fun x ↦ ((TauCeti.hermiteℝ n).eval x) ^ 2) ≠
      ∫ x, ((TauCeti.hermiteℝ n).eval x) ^ 2 ∂(gaussianReal 0 1) :=
  (gaussHermiteEval_hermiteℝ_sq_lt_integral n).2.2.ne

/-! ### 3. Tensor-product Gauss–Hermite quadrature on `Fin m → ℝ` -/

section TensorEval

variable {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Anisotropic `m`-dimensional tensor-product Gauss–Hermite quadrature rule with coordinate
point-count vector `N : Fin m → ℕ` over the product grid of `gaussHermiteNodes (N k)`. -/
noncomputable def tensorGaussHermiteEval (N : Fin m → ℕ) (f : (Fin m → ℝ) → E) : E :=
  ∑ idx : (k : Fin m) → Fin (N k),
    (∏ k : Fin m, gaussHermiteWeight (N k) (idx k)) •
      f (fun k ↦ gaussHermiteNodes (N k) (idx k))

theorem tensorGaussHermiteEval_def (N : Fin m → ℕ) (f : (Fin m → ℝ) → E) :
    tensorGaussHermiteEval N f =
      ∑ idx : (k : Fin m) → Fin (N k),
        (∏ k : Fin m, gaussHermiteWeight (N k) (idx k)) •
          f (fun k ↦ gaussHermiteNodes (N k) (idx k)) := rfl

@[simp, grind =] theorem tensorGaussHermiteEval_apply (N : Fin m → ℕ) (f : (Fin m → ℝ) → E) :
    tensorGaussHermiteEval N f =
      ∑ idx : (k : Fin m) → Fin (N k),
        (∏ k : Fin m, gaussHermiteWeight (N k) (idx k)) •
          f (fun k ↦ gaussHermiteNodes (N k) (idx k)) := rfl

/-- Pointwise nodal congruence for `tensorGaussHermiteEval`. -/
theorem tensorGaussHermiteEval_congr {N : Fin m → ℕ} {f g : (Fin m → ℝ) → E}
    (h : ∀ idx : (k : Fin m) → Fin (N k),
      f (fun k ↦ gaussHermiteNodes (N k) (idx k)) =
        g (fun k ↦ gaussHermiteNodes (N k) (idx k))) :
    tensorGaussHermiteEval N f = tensorGaussHermiteEval N g :=
  Finset.sum_congr rfl fun idx _ ↦ by rw [h idx]

/-- `tensorGaussHermiteEval` maps the zero integrand to `0`. -/
theorem tensorGaussHermiteEval_zero_right (N : Fin m → ℕ) :
    tensorGaussHermiteEval N (fun _ ↦ (0 : E)) = 0 := by simp [tensorGaussHermiteEval_apply]

/-- Additivity of `tensorGaussHermiteEval`. -/
theorem tensorGaussHermiteEval_add (N : Fin m → ℕ) (f g : (Fin m → ℝ) → E) :
    tensorGaussHermiteEval N (fun y ↦ f y + g y) =
      tensorGaussHermiteEval N f + tensorGaussHermiteEval N g := by
  simp [tensorGaussHermiteEval_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `tensorGaussHermiteEval`. -/
theorem tensorGaussHermiteEval_smul (N : Fin m → ℕ) (c : ℝ) (f : (Fin m → ℝ) → E) :
    tensorGaussHermiteEval N (fun y ↦ c • f y) = c • tensorGaussHermiteEval N f := by
  simp only [tensorGaussHermiteEval_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Subtractivity of `tensorGaussHermiteEval`. -/
theorem tensorGaussHermiteEval_sub (N : Fin m → ℕ) (f g : (Fin m → ℝ) → E) :
    tensorGaussHermiteEval N (fun y ↦ f y - g y) =
      tensorGaussHermiteEval N f - tensorGaussHermiteEval N g := by
  simp [tensorGaussHermiteEval_apply, smul_sub, Finset.sum_sub_distrib]

/-- Dimension-`0` base case of `tensorGaussHermiteEval`: evaluates `f` at `Fin.elim0`. -/
theorem tensorGaussHermiteEval_zero (N : Fin 0 → ℕ) (f : (Fin 0 → ℝ) → E) :
    tensorGaussHermiteEval N f = f Fin.elim0 := by
  rw [tensorGaussHermiteEval_apply, Fintype.sum_unique]
  have hpt : (fun k : Fin 0 ↦ gaussHermiteNodes (N k) ((default : (k : Fin 0) → Fin (N k)) k)) =
      Fin.elim0 := Subsingleton.elim _ _
  simp [hpt]

/-- Coordinate-extraction Fubini factorization of `tensorGaussHermiteEval` along `k₀`. -/
theorem tensorGaussHermiteEval_insertNth (N : Fin (m + 1) → ℕ) (k₀ : Fin (m + 1))
    (f : (Fin (m + 1) → ℝ) → E) :
    tensorGaussHermiteEval N f =
      gaussHermiteEval (N k₀) (fun x ↦
        tensorGaussHermiteEval (fun j : Fin m ↦ N (k₀.succAbove j))
          (fun y ↦ f (k₀.insertNth x y))) := by
  rw [tensorGaussHermiteEval_apply]
  let e : Fin (N k₀) × ((j : Fin m) → Fin (N (k₀.succAbove j))) ≃
      ((k : Fin (m + 1)) → Fin (N k)) :=
    { toFun := fun p ↦ k₀.insertNth (α := fun k ↦ Fin (N k)) p.1 p.2
      invFun := fun idx ↦ (idx k₀, k₀.removeNth idx)
      left_inv := fun ⟨a, g⟩ ↦ by simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      right_inv := fun idx ↦
        (Fin.insertNth_eq_iff (p := k₀) (a := idx k₀) (f := k₀.removeNth idx) (g := idx)).mpr
          ⟨rfl, rfl⟩ }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [gaussHermiteEval_apply, tensorGaussHermiteEval_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun tailIdx _ ↦ ?_
  have hprod : (∏ k : Fin (m + 1), gaussHermiteWeight (N k) (e (i, tailIdx) k)) =
      gaussHermiteWeight (N k₀) i *
        ∏ j : Fin m, gaussHermiteWeight (N (k₀.succAbove j)) (tailIdx j) := by
    rw [Fin.prod_univ_succAbove _ k₀]; simp [e]
  have hnode : (fun k : Fin (m + 1) ↦ gaussHermiteNodes (N k) (e (i, tailIdx) k)) =
      k₀.insertNth (gaussHermiteNodes (N k₀) i)
        (fun j ↦ gaussHermiteNodes (N (k₀.succAbove j)) (tailIdx j)) := by
    ext k; refine Fin.succAboveCases k₀ ?_ (fun j ↦ ?_) k <;> simp [e]
  rw [hprod, hnode]

/-- Iterated 1D Fubini factorization of `tensorGaussHermiteEval` on `Fin (m + 1)`. -/
theorem tensorGaussHermiteEval_succ (N : Fin (m + 1) → ℕ) (f : (Fin (m + 1) → ℝ) → E) :
    tensorGaussHermiteEval N f =
      gaussHermiteEval (N 0) (fun x ↦
        tensorGaussHermiteEval (Fin.tail N) (fun y ↦ f (Fin.cons x y))) := by
  rw [tensorGaussHermiteEval_insertNth N 0 f]
  have hN_eq : (fun j : Fin m ↦ N ((0 : Fin (m + 1)).succAbove j)) = Fin.tail N := rfl
  simp only [Fin.insertNth_zero', hN_eq]

/-- Constant reproduction of `tensorGaussHermiteEval` when `1 ≤ N k` for all `k`. -/
theorem tensorGaussHermiteEval_const {N : Fin m → ℕ} (hN : ∀ k, 1 ≤ N k) (c : E) :
    tensorGaussHermiteEval N (fun _ ↦ c) = c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [tensorGaussHermiteEval_succ]
    have htail : ∀ j : Fin m, 1 ≤ Fin.tail N j := fun j ↦ hN j.succ
    simp_rw [ih htail]; exact gaussHermiteEval_const (hN 0) c

/-- **Coordinate-invariance under tensor Gauss–Hermite quadrature**: if `1 ≤ N k₀` and
`f y = g (k₀.removeNth y)` for all `y`, `tensorGaussHermiteEval N f` collapses to `g`. -/
theorem tensorGaussHermiteEval_coord_indep {N : Fin (m + 1) → ℕ} (k₀ : Fin (m + 1))
    (hk₀ : 1 ≤ N k₀) {f : (Fin (m + 1) → ℝ) → E} {g : (Fin m → ℝ) → E}
    (hf : ∀ y : Fin (m + 1) → ℝ, f y = g (k₀.removeNth y)) :
    tensorGaussHermiteEval N f =
      tensorGaussHermiteEval (fun j : Fin m ↦ N (k₀.succAbove j)) g := by
  rw [tensorGaussHermiteEval_insertNth N k₀ f]
  have hinner : ∀ x : ℝ,
      tensorGaussHermiteEval (fun j : Fin m ↦ N (k₀.succAbove j))
        (fun y ↦ f (k₀.insertNth x y)) =
        tensorGaussHermiteEval (fun j : Fin m ↦ N (k₀.succAbove j)) g := fun x ↦
    tensorGaussHermiteEval_congr fun _ ↦ by rw [hf, Fin.removeNth_insertNth]
  simp_rw [hinner]; exact gaussHermiteEval_const hk₀ _

/-- **Single-point coordinate specialization**: when `N k₀ = 1`, coordinate `k₀` is set to `0`. -/
theorem tensorGaussHermiteEval_one_at_coord {N : Fin (m + 1) → ℕ} (k₀ : Fin (m + 1))
    (hk₀ : N k₀ = 1) (f : (Fin (m + 1) → ℝ) → E) :
    tensorGaussHermiteEval N f =
      tensorGaussHermiteEval (fun j : Fin m ↦ N (k₀.succAbove j))
        (fun y ↦ f (k₀.insertNth 0 y)) := by
  rw [tensorGaussHermiteEval_insertNth N k₀ f, hk₀, gaussHermiteEval_one]

end TensorEval

/-- Separability of `tensorGaussHermiteEval` on coordinatewise scalar products. -/
theorem tensorGaussHermiteEval_prod_eq {m : ℕ} (N : Fin m → ℕ) (g : Fin m → ℝ → ℝ) :
    tensorGaussHermiteEval N (fun y ↦ ∏ k : Fin m, g k (y k)) =
      ∏ k : Fin m, gaussHermiteEval (N k) (g k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [tensorGaussHermiteEval_succ, Fin.prod_univ_succ]
    have hinner : ∀ x : ℝ,
        tensorGaussHermiteEval (Fin.tail N)
          (fun y : Fin m → ℝ ↦ ∏ k : Fin (m + 1), g k (@Fin.cons m (fun _ ↦ ℝ) x y k)) =
          g 0 x * ∏ j : Fin m, gaussHermiteEval (N j.succ) (g j.succ) := fun x ↦ by
      have hprod_cons : ∀ y : Fin m → ℝ,
          (∏ k : Fin (m + 1), g k (@Fin.cons m (fun _ ↦ ℝ) x y k)) =
            g 0 x * ∏ j : Fin m, g j.succ (y j) := fun y ↦ by rw [Fin.prod_univ_succ]; rfl
      simp_rw [hprod_cons]
      simpa only [smul_eq_mul, ih (Fin.tail N) (fun j ↦ g j.succ), Fin.tail] using
        tensorGaussHermiteEval_smul (Fin.tail N) (g 0 x)
          (fun y : Fin m → ℝ ↦ ∏ j : Fin m, g j.succ (y j))
    simp_rw [hinner]
    have hcomm : (fun x : ℝ ↦ g 0 x * ∏ j : Fin m, gaussHermiteEval (N j.succ) (g j.succ)) =
        fun x ↦ (∏ j : Fin m, gaussHermiteEval (N j.succ) (g j.succ)) • g 0 x := by
      ext x; simp [smul_eq_mul, mul_comm]
    rw [hcomm, gaussHermiteEval_smul, smul_eq_mul, mul_comm]

/-- **Multivariate polynomial exactness of tensor-product Gauss–Hermite quadrature** (`≤` form):
if `1 ≤ N k` and `p.degreeOf k ≤ 2 * N k - 1` for all `k : Fin m`, `tensorGaussHermiteEval N`
integrates `p` exactly against `Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)`. -/
theorem tensorGaussHermiteEval_mvPolynomial_eq_integral_of_le {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ k : Fin m, 1 ≤ N k) {p : MvPolynomial (Fin m) ℝ}
    (hp : ∀ k : Fin m, p.degreeOf k ≤ 2 * N k - 1) :
    tensorGaussHermiteEval N (fun y ↦ MvPolynomial.eval y p) =
      ∫ y, MvPolynomial.eval y p ∂(Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)) := by
  have heval : ∀ y : Fin m → ℝ,
      MvPolynomial.eval y p = ∑ d ∈ p.support, p.coeff d * ∏ k : Fin m, y k ^ d k := fun y ↦
    MvPolynomial.eval_eq' y p
  have hlhs : tensorGaussHermiteEval N (fun y ↦ MvPolynomial.eval y p) =
      ∑ d ∈ p.support, p.coeff d *
        tensorGaussHermiteEval N (fun y ↦ ∏ k : Fin m, y k ^ d k) := by
    simp only [tensorGaussHermiteEval_apply, heval, smul_eq_mul]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (∫ y, MvPolynomial.eval y p ∂(Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1))) =
      ∑ d ∈ p.support, p.coeff d *
        ∫ y, (∏ k : Fin m, y k ^ d k) ∂(Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)) := by
    simp_rw [heval]
    rw [integral_finsetSum _ fun d _ ↦
      (Integrable.fintype_prod (f := fun k (x : ℝ) ↦ x ^ d k)
        (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 (d k))).const_mul (p.coeff d)]
    exact Finset.sum_congr rfl fun d _ ↦ integral_const_mul _ _
  rw [hlhs, hrhs]; refine Finset.sum_congr rfl fun d hd ↦ ?_; congr 1
  rw [tensorGaussHermiteEval_prod_eq N (fun k (x : ℝ) ↦ x ^ d k),
    integral_fintype_prod_eq_prod (f := fun k (x : ℝ) ↦ x ^ d k)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hdk_le : d k ≤ p.degreeOf k := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin m →₀ ℕ ↦ s k) hd
  have hdeg : (Polynomial.X ^ d k : ℝ[X]).natDegree ≤ 2 * N k - 1 :=
    (Polynomial.natDegree_X_pow_le (d k)).trans (hdk_le.trans (hp k))
  simpa using gaussHermiteEval_poly_eq_integral (hN k) hdeg

/-- **Multivariate polynomial exactness of tensor-product Gauss–Hermite quadrature**: if
`1 ≤ N k` for all `k : Fin m` and `p : MvPolynomial (Fin m) ℝ` has coordinate degree
`p.degreeOf k < 2 * N k` in every variable `k`, then `tensorGaussHermiteEval N` integrates `p`
exactly against `Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)`. -/
theorem tensorGaussHermiteEval_mvPolynomial_eq_integral {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ k : Fin m, 1 ≤ N k) {p : MvPolynomial (Fin m) ℝ}
    (hp : ∀ k : Fin m, p.degreeOf k < 2 * N k) :
    tensorGaussHermiteEval N (fun y ↦ MvPolynomial.eval y p) =
      ∫ y, MvPolynomial.eval y p ∂(Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)) :=
  tensorGaussHermiteEval_mvPolynomial_eq_integral_of_le hN fun k ↦ Nat.le_sub_one_of_lt (hp k)

end Quadrature
