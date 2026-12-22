module

public import PaperLib.Analysis.Complex.RationalMinimax.Defs
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.NumericalAnalysis.Approximation.StengerRational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Newman's Root-Exponential Rational Convergence and Polynomial $\Theta(1/n)$ Rate for $|x|$

This module formalizes the classical separation between rational and polynomial minimax
approximation of $x \mapsto |x|$ on the real unit interval $[-1, 1] \subseteq \mathbb{C}$:

1. **Complex unit interval** (`Complex.unitIntervalComplex`): the embedding
   `((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1` together with its membership and compactness API.
2. **Newman's root-exponential rational convergence** (`Complex.ratBestError_abs_Icc_le_rootExp`,
   `Complex.ratBestError_norm_Icc_le_rootExp`): type-$(n, n)$ rational minimax errors satisfy
   $E_{n,n}(|x|, [-1, 1]) \le C_0 c^{-\sqrt{n}}$ for some $C_0 > 0$, $c > 1$, proved via
   Stenger's sinc-quadrature rational approximant to $t^{1/2}$ on $[0, 1]$ composed with $x^2$.
3. **Exact real–complex minimax bridge and algebraic $O(1/n)$ polynomial upper bound**
   (`Complex.polyBestError_unitInterval_eq_bestUniformError`,
   `Polynomial.bestUniformError_abs_Icc_le_inv`, `Complex.polyBestError_abs_Icc_le_inv`):
   real and complex polynomial minimax errors for $|x|$ on $[-1, 1]$ coincide and decay at rate
   $O(1 / (n + 1))$ via Jackson's Lipschitz theorem on `AddCircle (2 * Real.pi)` and Chebyshev
   symmetrization.
4. **Algebraic $\Omega(1/n)$ polynomial lower bound**
   (`Polynomial.bestUniformError_abs_Icc_ge_inv`, `Complex.polyBestError_abs_Icc_ge_inv`):
   every degree-$n$ polynomial approximant to $|x|$ on $[-1, 1]$ incurs uniform error at least
   $c_1 / (n + 1)$ for an explicit constant $c_1 > 0$, proved by integrating against the
   high-frequency shifted Fejér test kernel $2 \cos(2n(\theta - \pi/2)) F_n(\theta - \pi/2)$.

## Main declarations

* `Complex.unitIntervalComplex`, `Complex.unitIntervalComplex_def`,
  `Complex.mem_unitIntervalComplex`, `Complex.isCompact_unitIntervalComplex`: embedded closed
  unit interval $[-1, 1] \subseteq \mathbb{C}$.
* `Complex.ratBestError_abs_Icc_le_rootExp`, `Complex.ratBestError_norm_Icc_le_rootExp`:
  Newman's root-exponential rational convergence rate for $|x|$ and $\|z\|$ on $[-1, 1]$.
* `Complex.polyBestError_unitInterval_eq_bestUniformError`: exact equality between complex and
  real polynomial minimax errors for $|x|$ on $[-1, 1]$.
* `Polynomial.bestUniformError_abs_Icc_le_inv`, `Complex.polyBestError_abs_Icc_le_inv`:
  Jackson $O(1 / (n + 1))$ polynomial approximation upper bound for $|x|$ on $[-1, 1]$.
* `Polynomial.bestUniformError_abs_Icc_ge_inv`, `Complex.polyBestError_abs_Icc_ge_inv`:
  de la Vallée Poussin–Bernstein $\Omega(1 / (n + 1))$ polynomial approximation lower bound for
  $|x|$ on $[-1, 1]$.

## References

* Lloyd N. Trefethen, *Rational approximation*, arXiv:2501.00902 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Polynomial Set
open scoped Real NNReal

namespace Complex

/-! ### 1. Complex Unit Interval `[-1, 1]` -/

section UnitInterval

/-- The real closed unit interval `[-1, 1]` embedded into `ℂ`. -/
def unitIntervalComplex : Set ℂ :=
  ((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1

/-- Definitional formula for `Complex.unitIntervalComplex`. -/
theorem unitIntervalComplex_def :
    unitIntervalComplex = ((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1 :=
  rfl

/-- Membership characterization for `Complex.unitIntervalComplex`. -/
@[simp, grind =]
theorem mem_unitIntervalComplex {z : ℂ} :
    z ∈ unitIntervalComplex ↔ z.re ∈ Set.Icc (-1 : ℝ) 1 ∧ z.im = 0 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, ofReal_im t⟩
  · rintro ⟨hre, him⟩
    exact ⟨z.re, hre, Complex.ext rfl ((ofReal_im z.re).trans him.symm)⟩

/-- The embedded closed unit interval `Complex.unitIntervalComplex` is compact. -/
theorem isCompact_unitIntervalComplex : IsCompact unitIntervalComplex :=
  isCompact_Icc.image continuous_ofReal

end UnitInterval

/-! ### 2. Newman's Root-Exponential Rational Convergence for `|x|` on `[-1, 1]` -/

section NewmanRational

private lemma log_two_le_stenger_sqrt (m : ℕ) (hm : 1 ≤ m) :
    Real.log 2 ≤ Real.sqrt (2 * Real.pi * (Real.pi / 2) * (1 / 2) * (1 - 1 / 2 : ℝ) * (m : ℝ)) := by
  have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hlog1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr h2e
  have hpi : Real.log 2 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hsq : (Real.pi / 2) ^ 2 ≤
      2 * Real.pi * (Real.pi / 2) * (1 / 2) * (1 - 1 / 2 : ℝ) * (m : ℝ) := by
    have hbase : (Real.pi / 2) ^ 2 =
        2 * Real.pi * (Real.pi / 2) * (1 / 2) * (1 - 1 / 2 : ℝ) * 1 := by ring
    nlinarith [sq_nonneg Real.pi]
  exact hpi.trans ((Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq))

private lemma eval_map_ofReal (p : ℝ[X]) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = (↑(p.eval x) : ℂ) := by
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, Polynomial.eval_map_apply]
  rfl

private lemma ratBestError_abs_Icc_le_stenger (m : ℕ) (hm : 1 ≤ m) :
    ratBestError unitIntervalComplex (2 * m + 6) (fun z ↦ (↑|z.re| : ℂ)) ≤
      Approximation.stengerConst (1 / 2) (Real.pi / 2) *
        Real.exp (-Real.sqrt (Real.pi ^ 2 / 4 * (m : ℝ))) := by
  obtain ⟨P, Q, hP_deg, hQ_deg, hM_le, _, hQ_pos, hrat_eq, _⟩ :=
    Approximation.stengerRational_type_bound (β := 1 / 2) (d := Real.pi / 2) (n := m)
      (by norm_num) (by norm_num) (by positivity) hm
  let P₂ : ℝ[X] := P.comp (X ^ 2)
  let Q₂ : ℝ[X] := Q.comp (X ^ 2)
  let Pℂ : ℂ[X] := P₂.map (algebraMap ℝ ℂ)
  let Qℂ : ℂ[X] := Q₂.map (algebraMap ℝ ℂ)
  have hP₂_deg : P₂.natDegree ≤ 2 * m + 6 :=
    natDegree_comp_le.trans (by rw [natDegree_X_pow 2]; omega)
  have hQ₂_deg : Q₂.natDegree ≤ 2 * m + 6 :=
    natDegree_comp_le.trans (by rw [natDegree_X_pow 2]; omega)
  have hPℂ_deg : Pℂ.natDegree ≤ 2 * m + 6 := natDegree_map_le.trans hP₂_deg
  have hQℂ_deg : Qℂ.natDegree ≤ 2 * m + 6 := natDegree_map_le.trans hQ₂_deg
  have hQℂ_ne_unit : ∀ z ∈ unitIntervalComplex, Qℂ.eval z ≠ 0 := by
    intro z hz
    rw [mem_unitIntervalComplex] at hz
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (hz.2.trans (ofReal_im z.re).symm)
    rw [hz_eq, eval_map_ofReal Q₂ z.re]
    have hpos : 0 < Q₂.eval z.re := by
      simpa [Q₂, eval_comp] using hQ_pos (z.re ^ 2) (sq_nonneg z.re)
    exact ofReal_ne_zero.mpr hpos.ne'
  have hQℂ_ne : Qℂ ≠ 0 := fun h0 ↦
    hQℂ_ne_unit 0 (mem_unitIntervalComplex.mpr ⟨by norm_num, rfl⟩) (by simp [h0])
  have hC_pos : 0 < Approximation.stengerConst (1 / 2) (Real.pi / 2) :=
    Approximation.stengerConst_pos (by norm_num) (by norm_num) (by positivity)
      (by linarith [Real.pi_pos])
  refine (ratBestError_le_of_rat Pℂ Qℂ hPℂ_deg hQℂ_deg hQℂ_ne hQℂ_ne_unit).trans ?_
  refine supNormOn_le (fun z hz ↦ ?_) (mul_nonneg hC_pos.le (Real.exp_pos _).le)
  rw [mem_unitIntervalComplex] at hz
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (hz.2.trans (ofReal_im z.re).symm)
  have hP_eval : Pℂ.eval (z.re : ℂ) = (↑(P.eval (z.re ^ 2)) : ℂ) := by
    rw [eval_map_ofReal P₂ z.re]; simp [P₂, eval_comp]
  have hQ_eval : Qℂ.eval (z.re : ℂ) = (↑(Q.eval (z.re ^ 2)) : ℂ) := by
    rw [eval_map_ofReal Q₂ z.re]; simp [Q₂, eval_comp]
  have hsq_nonneg : 0 ≤ z.re ^ 2 := sq_nonneg z.re
  have hsq_le_one : z.re ^ 2 ≤ 1 := by nlinarith [hz.1.1, hz.1.2]
  have hrpow : (z.re ^ 2) ^ (1 / 2 : ℝ) = |z.re| := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  have hsten := Approximation.abs_rpow_sub_stengerRational_le (β := 1 / 2) (d := Real.pi / 2)
    (n := m) (by norm_num) (by norm_num) (by positivity) (by linarith [Real.pi_pos]) hm
    (log_two_le_stenger_sqrt m hm) hsq_nonneg hsq_le_one
  have hexp_eq : 2 * Real.pi * (Real.pi / 2) * (1 / 2) * (1 - 1 / 2 : ℝ) * (m : ℝ) =
      Real.pi ^ 2 / 4 * (m : ℝ) := by ring
  rw [hexp_eq, hrpow, hrat_eq (z.re ^ 2) hsq_nonneg] at hsten
  rw [hz_eq, hP_eval, hQ_eval, ofReal_re]
  rw [show (↑|z.re| : ℂ) - (↑(P.eval (z.re ^ 2)) : ℂ) / (↑(Q.eval (z.re ^ 2)) : ℂ) =
      ((|z.re| - P.eval (z.re ^ 2) / Q.eval (z.re ^ 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]
  exact hsten

/-- **Newman's root-exponential rational convergence for `|x|` on `[-1, 1]`**: there exist
constants `C₀ > 0` and `c > 1` such that `ratBestError (((↑) : ℝ → ℂ) '' Set.Icc (-1) 1) n
(fun z ↦ (↑|z.re| : ℂ)) ≤ C₀ * c ^ (-Real.sqrt n)` for all `1 ≤ n`. -/
theorem ratBestError_abs_Icc_le_rootExp :
    ∃ C₀ > (0 : ℝ), ∃ c > (1 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ratBestError (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) n (fun z ↦ (↑|z.re| : ℂ)) ≤
        C₀ * c ^ (-Real.sqrt n) := by
  let c : ℝ := Real.exp (Real.pi / 8)
  let C_st : ℝ := Approximation.stengerConst (1 / 2) (Real.pi / 2)
  let C₀ : ℝ := max C_st (Real.exp (Real.pi / 8 * Real.sqrt 8))
  have hc : 1 < c := Real.one_lt_exp_iff.mpr (by positivity)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨C₀, hC₀, c, hc, fun n hn ↦ ?_⟩
  rw [← unitIntervalComplex_def]
  have hc_pow : c ^ (-Real.sqrt n) = Real.exp (-(Real.pi / 8 * Real.sqrt n)) := by
    dsimp [c]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    ring_nf
  rcases lt_or_ge n 8 with hn8 | hn8
  · have hsup : supNormOn unitIntervalComplex (fun z ↦ (↑|z.re| : ℂ)) ≤ 1 := by
      refine supNormOn_le (fun z hz ↦ ?_) zero_le_one
      rw [mem_unitIntervalComplex] at hz
      rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]
      exact abs_le.mpr hz.1
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt 8 :=
      Real.sqrt_le_sqrt (by exact_mod_cast hn8.le)
    have hone_le : 1 ≤ Real.exp (Real.pi / 8 * Real.sqrt 8) * c ^ (-Real.sqrt n) := by
      rw [hc_pow, ← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith [Real.pi_pos]
    calc
      ratBestError unitIntervalComplex n (fun z ↦ (↑|z.re| : ℂ))
          ≤ supNormOn unitIntervalComplex (fun z ↦ (↑|z.re| : ℂ)) :=
        ratBestError_le_supNormOn _ _ _
      _ ≤ 1 := hsup
      _ ≤ Real.exp (Real.pi / 8 * Real.sqrt 8) * c ^ (-Real.sqrt n) := hone_le
      _ ≤ C₀ * c ^ (-Real.sqrt n) := by gcongr; exact le_max_right _ _
  · let m : ℕ := (n - 6) / 2
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hm_deg : 2 * m + 6 ≤ n := by dsimp [m]; omega
    have hm_ge : n ≤ 16 * m := by dsimp [m]; omega
    have hsqrt_ge : Real.pi / 8 * Real.sqrt n ≤ Real.sqrt (Real.pi ^ 2 / 4 * (m : ℝ)) := by
      have hm_real : (n : ℝ) / 16 ≤ (m : ℝ) := by
        have h16 : (n : ℝ) ≤ 16 * (m : ℝ) := by exact_mod_cast hm_ge
        linarith
      have hsq : (Real.pi / 8 * Real.sqrt n) ^ 2 ≤ Real.pi ^ 2 / 4 * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        nlinarith [sq_nonneg Real.pi]
      calc
        Real.pi / 8 * Real.sqrt n = Real.sqrt ((Real.pi / 8 * Real.sqrt n) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (Real.pi ^ 2 / 4 * (m : ℝ)) := Real.sqrt_le_sqrt hsq
    calc
      ratBestError unitIntervalComplex n (fun z ↦ (↑|z.re| : ℂ))
          ≤ ratBestError unitIntervalComplex (2 * m + 6) (fun z ↦ (↑|z.re| : ℂ)) :=
        ratBestError_anti hm_deg
      _ ≤ C_st * Real.exp (-Real.sqrt (Real.pi ^ 2 / 4 * (m : ℝ))) :=
        ratBestError_abs_Icc_le_stenger m hm1
      _ ≤ C_st * c ^ (-Real.sqrt n) := by
        rw [hc_pow]
        gcongr
        linarith [show 0 ≤ C_st from (Approximation.stengerConst_pos (by norm_num) (by norm_num)
          (by positivity) (by linarith [Real.pi_pos])).le]
      _ ≤ C₀ * c ^ (-Real.sqrt n) := by gcongr; exact le_max_left _ _

/-- **Newman's root-exponential rational convergence for `‖z‖` on `[-1, 1]`**: equivalent form
of `Complex.ratBestError_abs_Icc_le_rootExp` for `z ↦ (‖z‖ : ℂ)`. -/
theorem ratBestError_norm_Icc_le_rootExp :
    ∃ C₀ > (0 : ℝ), ∃ c > (1 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ratBestError (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) n (fun z ↦ (‖z‖ : ℂ)) ≤
        C₀ * c ^ (-Real.sqrt n) := by
  have heq : EqOn (fun z : ℂ ↦ (‖z‖ : ℂ)) (fun z : ℂ ↦ (↑|z.re| : ℂ))
      (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) := by
    rintro z ⟨t, _, rfl⟩
    simp [Complex.norm_real, Real.norm_eq_abs]
  simpa only [ratBestError_congr heq] using ratBestError_abs_Icc_le_rootExp

end NewmanRational

/-! ### 3. Real–Complex Bridge and Polynomial $O(1/n)$ Upper Bound -/

section PolynomialBridgeAndUpper

private noncomputable def realPartPoly (p : ℂ[X]) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (p.coeff j).re * Polynomial.X ^ j

private lemma realPartPoly_mem_degreeLE (p : ℂ[X]) (n : ℕ) :
    realPartPoly p n ∈ Polynomial.degreeLE ℝ n := by
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [Polynomial.mem_degreeLE]
  exact (Polynomial.degree_C_mul_X_pow_le _ _).trans
    (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

private lemma eval_realPartPoly {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (t : ℝ) :
    (realPartPoly p n).eval t = (p.eval (t : ℂ)).re := by
  rw [p.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp), Complex.re_sum, realPartPoly,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [show (t : ℂ) ^ j = ((t ^ j : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- **Real–complex minimax bridge**: for every `n : ℕ`, the complex degree-`n` polynomial minimax
error of `z ↦ (↑|z.re| : ℂ)` on `[-1, 1] ⊆ ℂ` equals the real degree-`n` best uniform error of
`t ↦ |t|` on `Set.Icc (-1 : ℝ) 1`. -/
theorem polyBestError_unitInterval_eq_bestUniformError (n : ℕ) :
    polyBestError (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) n (fun z ↦ (↑|z.re| : ℂ)) =
      Polynomial.bestUniformError (-1) 1 n
        ⟨fun t : Set.Icc (-1 : ℝ) 1 ↦ |t.val|, continuous_abs.comp continuous_subtypeVal⟩ := by
  let fAbs : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun t : Set.Icc (-1 : ℝ) 1 ↦ |t.val|, continuous_abs.comp continuous_subtypeVal⟩
  change polyBestError (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) n (fun z ↦ (↑|z.re| : ℂ)) =
    Polynomial.bestUniformError (-1) 1 n fAbs
  rw [← unitIntervalComplex_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hp_err⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 n fAbs
    let pℂ : ℂ[X] := p.map (algebraMap ℝ ℂ)
    have hpℂ_deg : pℂ.natDegree ≤ n :=
      natDegree_map_le.trans (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp))
    refine (polyBestError_le_of_poly pℂ hpℂ_deg).trans ?_
    rw [← hp_err]
    refine supNormOn_le (fun z hz ↦ ?_) (norm_nonneg _)
    rw [mem_unitIntervalComplex] at hz
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (hz.2.trans (ofReal_im z.re).symm)
    have hpℂ_eval : pℂ.eval (z.re : ℂ) = (↑(p.eval z.re) : ℂ) := eval_map_ofReal p z.re
    rw [hz_eq, hpℂ_eval, ofReal_re, ← Complex.ofReal_sub, Complex.norm_real]
    simpa [fAbs, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (fAbs - p.toContinuousMapOn (Set.Icc (-1) 1)) ⟨z.re, hz.1⟩
  · rw [polyBestError_def]
    refine le_csInf ⟨supNormOn unitIntervalComplex (fun z ↦ (↑|z.re| : ℂ)), 0, Nat.zero_le n,
      by simp⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    let pRe : ℝ[X] := realPartPoly p n
    have hpRe : pRe ∈ Polynomial.degreeLE ℝ n := realPartPoly_mem_degreeLE p n
    have hcont : ContinuousOn (fun z : ℂ ↦ (↑|z.re| : ℂ) - p.eval z) unitIntervalComplex :=
      ((continuous_ofReal.comp (continuous_abs.comp continuous_re)).sub p.continuous).continuousOn
    refine (Polynomial.bestUniformError_le_of_mem_degreeLE fAbs hpRe).trans ?_
    refine (ContinuousMap.norm_le _ (supNormOn_nonneg _ _)).mpr fun t ↦ ?_
    have ht_mem : (t.val : ℂ) ∈ unitIntervalComplex :=
        mem_unitIntervalComplex.mpr ⟨t.property, ofReal_im _⟩
    have heval : fAbs t - (pRe.toContinuousMapOn (Set.Icc (-1) 1)) t =
        ((↑|t.val| : ℂ) - p.eval (t.val : ℂ)).re := by
      simp only [fAbs, ContinuousMap.coe_mk, Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply, pRe, eval_realPartPoly hp, sub_re, ofReal_re]
    rw [Real.norm_eq_abs, sub_apply, heval]
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa only [ofReal_re] using norm_le_supNormOn isCompact_unitIntervalComplex hcont ht_mem

private lemma abs_cos_lipschitzWith_addCircle
    (hper : Function.Periodic (fun θ : ℝ ↦ (↑|Real.cos θ| : ℂ)) (2 * Real.pi))
    (hcont : Continuous (fun θ : ℝ ↦ (↑|Real.cos θ| : ℂ))) :
    LipschitzWith 1 (AddCircle.liftPeriodic (T := 2 * Real.pi)
      (fun θ : ℝ ↦ (↑|Real.cos θ| : ℂ)) hper hcont) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  set ybar : AddCircle (2 * Real.pi) := (y₀ : AddCircle (2 * Real.pi))
  obtain ⟨u, hu_coe, hu_abs⟩ :=
    AddCircle.exists_coe_eq_and_abs_eq_norm (p := 2 * Real.pi) (x - ybar)
  have hx_eq : x = ((y₀ + u : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_add, hu_coe]
    abel
  change dist (AddCircle.liftPeriodic (T := 2 * Real.pi) _ hper hcont x)
      (AddCircle.liftPeriodic (T := 2 * Real.pi) _ hper hcont ybar) ≤ (1 : ℝ≥0) * dist x ybar
  rw [show dist x ybar = |u| by rw [dist_eq_norm, hu_abs], NNReal.coe_one, one_mul, dist_eq_norm]
  conv_lhs =>
    rw [hx_eq]
    change ‖AddCircle.liftPeriodic (T := 2 * Real.pi) (fun θ : ℝ ↦ (↑|Real.cos θ| : ℂ))
        hper hcont ((y₀ + u : ℝ) : AddCircle (2 * Real.pi)) -
      AddCircle.liftPeriodic (T := 2 * Real.pi) (fun θ : ℝ ↦ (↑|Real.cos θ| : ℂ))
        hper hcont (y₀ : AddCircle (2 * Real.pi))‖
    rw [AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc
    abs (|Real.cos (y₀ + u)| - |Real.cos y₀|)
        ≤ |Real.cos (y₀ + u) - Real.cos y₀| := abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ |(y₀ + u) - y₀| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (y₀ + u) y₀
    _ = |u| := by ring_nf

private lemma exists_poly_norm_sub_le_trigPoly_abs {M : ℝ} (hM : 0 ≤ M) {n : ℕ}
    {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) n)
    (herr : ∀ θ : ℝ, ‖(↑|Real.cos θ| : ℂ) - Q (θ : AddCircle (2 * Real.pi))‖ ≤ M) :
    ∃ p ∈ Polynomial.degreeLE ℝ n,
      ‖(⟨fun t : Set.Icc (-1 : ℝ) 1 ↦ |t.val|,
          continuous_abs.comp continuous_subtypeVal⟩ : C(Set.Icc (-1 : ℝ) 1, ℝ)) -
        p.toContinuousMapOn (Set.Icc (-1) 1)‖ ≤ M := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let c := (AddCircle.trigPolyBasis (T := 2 * Real.pi) n).repr ⟨Q, hQ⟩
  let p : ℝ[X] := ∑ k : Finset.Icc (-(n : ℤ)) n, (c k).re • Polynomial.Chebyshev.T ℝ k.val.natAbs
  have hp_mem : p ∈ Polynomial.degreeLE ℝ n := by
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [Polynomial.mem_degreeLE, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
    have hk := Finset.mem_Icc.mp k.property
    exact_mod_cast (show k.val.natAbs ≤ n by omega)
  refine ⟨p, hp_mem, (ContinuousMap.norm_le _ hM).mpr fun x ↦ ?_⟩
  set θ : ℝ := Real.arccos x.val
  have hcosθ : Real.cos θ = x.val := Real.cos_arccos x.property.1 x.property.2
  have hQ_eval (φ : ℝ) : Q (φ : AddCircle (2 * Real.pi)) =
      ∑ k : Finset.Icc (-(n : ℤ)) n, c k * Complex.exp ((k.val : ℂ) * (φ : ℂ) * I) := by
    have hrepr := congr_arg (fun F : AddCircle.trigPolySubspace (2 * Real.pi) n ↦
        (F : C(AddCircle (2 * Real.pi), ℂ)) (φ : AddCircle (2 * Real.pi)))
      ((AddCircle.trigPolyBasis (T := 2 * Real.pi) n).sum_repr ⟨Q, hQ⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      AddCircle.coe_trigPolyBasis] at hrepr
    rw [hrepr]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddCircle.fourier_coe_apply]
    congr 2
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    push_cast; field_simp [hpi]
  have hp_cos : p.eval (Real.cos θ) =
      ((Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))) / 2).re := by
    rw [hQ_eval θ, hQ_eval (-θ), ← Finset.sum_add_distrib, Finset.sum_div, Complex.re_sum]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hT_cos : (Polynomial.Chebyshev.T ℝ k.val.natAbs).eval (Real.cos θ) =
        Real.cos ((k.val : ℝ) * θ) := by
      rw [Polynomial.Chebyshev.T_real_cos]
      rcases le_or_gt 0 k.val with hk0 | hk0
      · rw [show ((k.val.natAbs : ℤ) : ℝ) = (k.val : ℝ) by rw [Int.natAbs_of_nonneg hk0]]
      · rw [show ((k.val.natAbs : ℤ) : ℝ) = -(k.val : ℝ) by
          exact_mod_cast Int.ofNat_natAbs_of_nonpos hk0.le, neg_mul, Real.cos_neg]
    have hexp_sum : (c k * Complex.exp ((k.val : ℂ) * (θ : ℂ) * I) +
          c k * Complex.exp ((k.val : ℂ) * ((-θ : ℝ) : ℂ) * I)) / 2 =
        c k * (Real.cos ((k.val : ℝ) * θ) : ℂ) := by
      rw [← mul_add, mul_div_assoc]; congr 1
      set ψ : ℂ := (((k.val : ℝ) * θ : ℝ) : ℂ)
      rw [Complex.ofReal_neg,
        show (k.val : ℂ) * (θ : ℂ) * I = ψ * I by dsimp only [ψ]; push_cast; ring,
        show (k.val : ℂ) * -(θ : ℂ) * I = -ψ * I by dsimp only [ψ]; push_cast; ring,
        Complex.ofReal_cos, show (((k.val : ℝ) * θ : ℝ) : ℂ) = ψ from rfl, Complex.cos]
    rw [hT_cos, hexp_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hf_sub : |x.val| - p.eval x.val =
      ((((↑|Real.cos θ| : ℂ) - Q (θ : AddCircle (2 * Real.pi))) +
        ((↑|Real.cos (-θ)| : ℂ) - Q ((-θ : ℝ) : AddCircle (2 * Real.pi)))) / 2).re := by
    rw [← hcosθ, Real.cos_neg, hp_cos,
      show (((↑|Real.cos θ| : ℂ) - Q (θ : AddCircle (2 * Real.pi))) +
          ((↑|Real.cos θ| : ℂ) - Q ((-θ : ℝ) : AddCircle (2 * Real.pi)))) / 2 =
        (↑|Real.cos θ| : ℂ) -
          (Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))) / 2 by ring,
      Complex.sub_re, Complex.ofReal_re]
  simp only [sub_apply, ContinuousMap.coe_mk, Polynomial.toContinuousMapOn_apply,
    Polynomial.toContinuousMap_apply, Real.norm_eq_abs]
  rw [hf_sub]
  exact (((Complex.abs_re_le_norm _).trans_eq (by rw [norm_div, Complex.norm_ofNat])).trans
    (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (herr θ) (herr (-θ))))
      two_pos.le)).trans_eq (by ring)

/-- **Complex $O(1 / (n + 1))$ polynomial minimax upper bound for `|x|` on `[-1, 1]`**:
there exists `C₂ > 0` such that `polyBestError (((↑) : ℝ → ℂ) '' Set.Icc (-1) 1) n
(fun z ↦ (↑|z.re| : ℂ)) ≤ C₂ / ((n : ℝ) + 1)` for all `n : ℕ`. -/
theorem polyBestError_abs_Icc_le_inv :
    ∃ C₂ > (0 : ℝ), ∀ n : ℕ,
      polyBestError (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) n (fun z ↦ (↑|z.re| : ℂ)) ≤
        C₂ / ((n : ℝ) + 1) := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let G : ℝ → ℂ := fun θ ↦ (↑|Real.cos θ| : ℂ)
  let hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by simp [G]
  let hG_cont : Continuous G := continuous_ofReal.comp (continuous_abs.comp Real.continuous_cos)
  let g : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi) G hG_per hG_cont
  let C₂ : ℝ := (2 + Real.sqrt 2) * (2 * Real.pi)
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₂, hC₂_pos, fun n ↦ ?_⟩
  have htrig := AddCircle.bestTrigError_le_of_lipschitzWith (T := 2 * Real.pi) n (K := 1)
    (abs_cos_lipschitzWith_addCircle hG_per hG_cont)
  change AddCircle.bestTrigError n g ≤ (2 + Real.sqrt 2) * (2 * Real.pi) * (1 : ℝ) / ((n : ℝ) + 1)
    at htrig
  obtain ⟨Q, hQ_mem, hQ_err⟩ := AddCircle.exists_mem_trigPolySubspace_norm_sub_eq n g
  have hQ_pt : ∀ θ : ℝ, ‖(↑|Real.cos θ| : ℂ) - Q (θ : AddCircle (2 * Real.pi))‖ ≤ ‖g - Q‖ :=
    fun θ ↦ by
      change ‖G θ - Q (θ : AddCircle (2 * Real.pi))‖ ≤ ‖g - Q‖
      rw [← AddCircle.liftPeriodic_coe G hG_per hG_cont θ]
      exact ContinuousMap.norm_coe_le_norm (g - Q) (θ : AddCircle (2 * Real.pi))
  obtain ⟨p, hp_mem, hp_err⟩ := exists_poly_norm_sub_le_trigPoly_abs (norm_nonneg (g - Q))
    hQ_mem hQ_pt
  rw [polyBestError_unitInterval_eq_bestUniformError]
  refine (Polynomial.bestUniformError_le_of_mem_degreeLE _ hp_mem).trans (hp_err.trans ?_)
  rw [hQ_err]
  simpa [C₂, mul_one] using htrig

end PolynomialBridgeAndUpper

end Complex

namespace Polynomial

/-- **Real $O(1 / (n + 1))$ polynomial minimax upper bound for `|x|` on `[-1, 1]`**:
there exists `C₂ > 0` such that `Polynomial.bestUniformError (-1) 1 n |·| ≤ C₂ / (n + 1)`
for all `n : ℕ`. -/
theorem bestUniformError_abs_Icc_le_inv :
    ∃ C₂ > (0 : ℝ), ∀ n : ℕ,
      bestUniformError (-1) 1 n
        ⟨fun t : Set.Icc (-1 : ℝ) 1 ↦ |t.val|, continuous_abs.comp continuous_subtypeVal⟩ ≤
        C₂ / ((n : ℝ) + 1) := by
  obtain ⟨C₂, hC₂, hbd⟩ := Complex.polyBestError_abs_Icc_le_inv
  refine ⟨C₂, hC₂, fun n ↦ ?_⟩
  simpa only [← Complex.polyBestError_unitInterval_eq_bestUniformError] using hbd n

end Polynomial

/-! ### 4. Polynomial $\Omega(1/n)$ Lower Bound on `[-1, 1]` -/

section PolynomialLower

private noncomputable def fejerSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(j : ℝ)| / (n : ℝ)) * Real.cos ((j : ℝ) * u)

private noncomputable def absLowerKernel (n : ℕ) (θ : ℝ) : ℝ :=
  2 * Real.cos (2 * (n : ℝ) * (θ - Real.pi / 2)) * fejerSum n (θ - Real.pi / 2)

private lemma fejerSum_eq_re_circleFejerKernel (n : ℕ) (u : ℝ) :
    fejerSum n u =
      (AddCircle.circleFejerKernel (T := 2 * Real.pi) n (u : AddCircle (2 * Real.pi))).re := by
  rw [AddCircle.circleFejerKernel_def, Complex.re_sum, fejerSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [AddCircle.fourier_coe_apply]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (u : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      (((j : ℝ) * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma fejerSum_nonneg (n : ℕ) (u : ℝ) : 0 ≤ fejerSum n u := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rw [fejerSum_eq_re_circleFejerKernel]
  exact AddCircle.circleFejerKernel_re_nonneg n (u : AddCircle (2 * Real.pi))

private lemma fejerSum_periodic (n : ℕ) : Function.Periodic (fejerSum n) (2 * Real.pi) := fun u ↦ by
  simp only [fejerSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (j : ℝ) * (u + 2 * Real.pi) = (j : ℝ) * u + (j : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

private lemma absLowerKernel_periodic (n : ℕ) :
    Function.Periodic (absLowerKernel n) (2 * Real.pi) := fun θ ↦ by
  dsimp [absLowerKernel]
  have hcos : Real.cos (2 * (n : ℝ) * (θ + 2 * Real.pi - Real.pi / 2)) =
      Real.cos (2 * (n : ℝ) * (θ - Real.pi / 2)) := by
    rw [show 2 * (n : ℝ) * (θ + 2 * Real.pi - Real.pi / 2) =
        2 * (n : ℝ) * (θ - Real.pi / 2) + ((2 * n : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  rw [hcos, show θ + 2 * Real.pi - Real.pi / 2 = (θ - Real.pi / 2) + 2 * Real.pi by ring,
    fejerSum_periodic n (θ - Real.pi / 2)]

private lemma continuous_fejerSum (n : ℕ) : Continuous (fejerSum n) := by
  unfold fejerSum; fun_prop

private lemma continuous_absLowerKernel (n : ℕ) : Continuous (absLowerKernel n) := by
  unfold absLowerKernel
  exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
    (continuous_id.sub continuous_const)))).mul
    ((continuous_fejerSum n).comp (continuous_id.sub continuous_const))

private lemma two_mul_cos_mul_fejerSum (n : ℕ) (u : ℝ) :
    2 * Real.cos (2 * (n : ℝ) * u) * fejerSum n u =
      ∑ j ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(j : ℝ)| / (n : ℝ)) *
        (Real.cos (((2 * (n : ℤ) + j : ℤ) : ℝ) * u) +
          Real.cos (((2 * (n : ℤ) - j : ℤ) : ℝ) * u)) := by
  rw [fejerSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha : ((2 * (n : ℤ) + j : ℤ) : ℝ) * u = 2 * (n : ℝ) * u + (j : ℝ) * u := by push_cast; ring
  have hs : ((2 * (n : ℤ) - j : ℤ) : ℝ) * u = 2 * (n : ℝ) * u - (j : ℝ) * u := by push_cast; ring
  rw [ha, hs, Real.cos_add, Real.cos_sub]; ring

private lemma integral_cos_int_neg_pi_pi (j : ℤ) (hj : j ≠ 0) :
    ∫ u in (-Real.pi)..Real.pi, Real.cos ((j : ℝ) * u) = 0 := by
  have hj' : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
  have h := intervalIntegral.integral_comp_mul_left Real.cos hj' (a := -Real.pi) (b := Real.pi)
  have h1 : Real.sin ((j : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi j
  have h2 : Real.sin ((j : ℝ) * -Real.pi) = 0 := by rw [mul_neg, Real.sin_neg, h1, neg_zero]
  rw [integral_cos, smul_eq_mul, h1, h2, sub_self, mul_zero] at h
  exact h

private lemma intervalIntegrable_pi (f : ℝ → ℝ) (hf : Continuous f) :
    IntervalIntegrable f volume (-Real.pi) Real.pi :=
  hf.intervalIntegrable _ _

private lemma integral_abs_absLowerKernel_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (-Real.pi)..Real.pi, |absLowerKernel n θ| ≤ 4 * Real.pi := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |absLowerKernel n θ| ≤ 2 * fejerSum n (θ - Real.pi / 2) := fun θ _ ↦ by
    dsimp [absLowerKernel]
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (fejerSum_nonneg n _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right zero_le_two (Real.abs_cos_le_one _)) (fejerSum_nonneg n _)
  have hmono := intervalIntegral.integral_mono_on hpi
    (intervalIntegrable_pi (fun θ ↦ |absLowerKernel n θ|) (continuous_absLowerKernel n).abs)
    (intervalIntegrable_pi (fun θ ↦ 2 * fejerSum n (θ - Real.pi / 2))
      (continuous_const.mul ((continuous_fejerSum n).comp (continuous_id.sub continuous_const))))
    hpt
  have hshift : ∫ θ in (-Real.pi)..Real.pi, fejerSum n (θ - Real.pi / 2) =
      ∫ u in (-Real.pi)..Real.pi, fejerSum n u := by
    have hcomp := intervalIntegral.integral_comp_sub_right (fejerSum n) (Real.pi / 2)
      (a := -Real.pi) (b := Real.pi)
    rw [hcomp, show Real.pi - Real.pi / 2 = (-Real.pi - Real.pi / 2) + 2 * Real.pi by ring]
    exact ((fejerSum_periodic n).intervalIntegral_add_eq (-Real.pi - Real.pi / 2) (-Real.pi)).trans
      (by rw [show -Real.pi + 2 * Real.pi = Real.pi by ring])
  have heval : ∫ u in (-Real.pi)..Real.pi, fejerSum n u = 2 * Real.pi := by
    have hInt : ∀ j ∈ Finset.Ioo (-(n : ℤ)) n, IntervalIntegrable
        (fun u : ℝ ↦ (1 - |(j : ℝ)| / (n : ℝ)) * Real.cos ((j : ℝ) * u))
        volume (-Real.pi) Real.pi := fun j _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
    simp only [fejerSum]
    rw [intervalIntegral.integral_finsetSum hInt, Finset.sum_eq_single 0]
    · simp [intervalIntegral.integral_const, two_mul]
    · intro j _ hj0
      rw [intervalIntegral.integral_const_mul, integral_cos_int_neg_pi_pi j hj0, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) h
  rw [intervalIntegral.integral_const_mul, hshift, heval] at hmono
  linarith

private lemma integral_cos_pow_mul_cos_eq_zero :
    ∀ (d m : ℕ), d < m →
      ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ d * Real.cos ((m : ℝ) * θ) = 0
  | 0, m, hm => by
    simpa using integral_cos_int_neg_pi_pi (m : ℤ) (Int.natCast_ne_zero.mpr hm.ne')
  | d + 1, m, hm => by
    have hm1 : 1 ≤ m := by omega
    have htrig : ∀ θ : ℝ, Real.cos θ ^ (d + 1) * Real.cos ((m : ℝ) * θ) =
        (Real.cos θ ^ d * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
          Real.cos θ ^ d * Real.cos (((m - 1 : ℕ) : ℝ) * θ)) / 2 := fun θ ↦ by
      have ha : ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
      have hs : ((m - 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ - θ := by
        rw [Nat.cast_sub hm1, Nat.cast_one]; ring
      rw [ha, hs, Real.cos_add, Real.cos_sub, pow_succ]; ring
    have hInt (r : ℕ) := intervalIntegrable_pi
      (fun θ : ℝ ↦ Real.cos θ ^ d * Real.cos ((r : ℝ) * θ)) (by fun_prop)
    simp_rw [htrig, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_add (hInt (m + 1)) (hInt (m - 1)),
      integral_cos_pow_mul_cos_eq_zero d (m + 1) (by omega),
      integral_cos_pow_mul_cos_eq_zero d (m - 1) (by omega), add_zero, zero_div]

private lemma integral_cos_pow_mul_sin_eq_zero (d m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ d * Real.sin ((m : ℝ) * θ) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun θ : ℝ ↦ Real.cos θ ^ d * Real.sin ((m : ℝ) * θ))
  rw [neg_neg] at hcomp
  have hodd : ∫ θ in Real.pi..(-Real.pi), Real.cos θ ^ d * Real.sin ((m : ℝ) * θ) =
      -(∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ d * Real.sin ((m : ℝ) * θ)) :=
    intervalIntegral.integral_symm _ _
  have hneg : ∫ θ in (-Real.pi)..Real.pi, Real.cos (-θ) ^ d * Real.sin ((m : ℝ) * -θ) =
      -(∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ d * Real.sin ((m : ℝ) * θ)) := by
    simp_rw [Real.cos_neg, mul_neg, Real.sin_neg, mul_neg, intervalIntegral.integral_neg]
  linarith

private lemma integral_poly_cos_mul_absLowerKernel_eq_zero {n : ℕ} (p : ℝ[X])
    (hp : p.natDegree ≤ n) :
    ∫ θ in (-Real.pi)..Real.pi, p.eval (Real.cos θ) * absLowerKernel n θ = 0 := by
  have hker (θ : ℝ) : absLowerKernel n θ =
      ∑ j ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(j : ℝ)| / (n : ℝ)) *
        (Real.cos (((2 * (n : ℤ) + j : ℤ) : ℝ) * (θ - Real.pi / 2)) +
          Real.cos (((2 * (n : ℤ) - j : ℤ) : ℝ) * (θ - Real.pi / 2))) :=
    two_mul_cos_mul_fejerSum n (θ - Real.pi / 2)
  have hmode (k : ℕ) (hk : n < k) :
      ∫ θ in (-Real.pi)..Real.pi,
        p.eval (Real.cos θ) * Real.cos ((k : ℝ) * (θ - Real.pi / 2)) = 0 := by
    have hsplit (θ : ℝ) : p.eval (Real.cos θ) * Real.cos ((k : ℝ) * (θ - Real.pi / 2)) =
        ∑ d ∈ Finset.range (n + 1), p.coeff d *
          (Real.cos ((k : ℝ) * (Real.pi / 2)) * (Real.cos θ ^ d * Real.cos ((k : ℝ) * θ)) +
            Real.sin ((k : ℝ) * (Real.pi / 2)) * (Real.cos θ ^ d * Real.sin ((k : ℝ) * θ))) := by
      rw [p.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp), Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [mul_sub, Real.cos_sub]; ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_finsetSum fun d _ ↦ intervalIntegrable_pi _ (by fun_prop)]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hdk : d < k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)).trans_lt hk
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_pi _ (by fun_prop))
        (intervalIntegrable_pi _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_pow_mul_cos_eq_zero d k hdk, integral_cos_pow_mul_sin_eq_zero d k,
      mul_zero, mul_zero, add_zero, mul_zero]
  have hInt_j : ∀ j ∈ Finset.Ioo (-(n : ℤ)) n, IntervalIntegrable
      (fun θ : ℝ ↦ p.eval (Real.cos θ) * ((1 - |(j : ℝ)| / (n : ℝ)) *
        (Real.cos (((2 * (n : ℤ) + j : ℤ) : ℝ) * (θ - Real.pi / 2)) +
          Real.cos (((2 * (n : ℤ) - j : ℤ) : ℝ) * (θ - Real.pi / 2)))))
      volume (-Real.pi) Real.pi := fun j _ ↦
    ((p.continuous.comp Real.continuous_cos).mul
      (by fun_prop : Continuous _)).intervalIntegrable _ _
  simp_rw [hker, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum hInt_j]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Ioo] at hj
  let k₁ : ℕ := (2 * (n : ℤ) + j).toNat
  let k₂ : ℕ := (2 * (n : ℤ) - j).toNat
  have he1 : ((2 * (n : ℤ) + j : ℤ) : ℝ) = (k₁ : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ 2 * (n : ℤ) + j)).symm
  have he2 : ((2 * (n : ℤ) - j : ℤ) : ℝ) = (k₂ : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ 2 * (n : ℤ) - j)).symm
  have hterm_eq : (fun θ : ℝ ↦ p.eval (Real.cos θ) * ((1 - |(j : ℝ)| / (n : ℝ)) *
        (Real.cos (((2 * (n : ℤ) + j : ℤ) : ℝ) * (θ - Real.pi / 2)) +
          Real.cos (((2 * (n : ℤ) - j : ℤ) : ℝ) * (θ - Real.pi / 2))))) =
      fun θ : ℝ ↦ (1 - |(j : ℝ)| / (n : ℝ)) *
        (p.eval (Real.cos θ) * Real.cos ((k₁ : ℝ) * (θ - Real.pi / 2)) +
          p.eval (Real.cos θ) * Real.cos ((k₂ : ℝ) * (θ - Real.pi / 2))) := by
    ext θ; rw [he1, he2]; ring
  have hInt_k (k : ℕ) := intervalIntegrable_pi
    (fun θ : ℝ ↦ p.eval (Real.cos θ) * Real.cos ((k : ℝ) * (θ - Real.pi / 2)))
    ((p.continuous.comp Real.continuous_cos).mul (by fun_prop))
  rw [hterm_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hInt_k k₁) (hInt_k k₂),
    hmode k₁ (by dsimp [k₁]; omega), hmode k₂ (by dsimp [k₂]; omega), add_zero, mul_zero]

private lemma integral_abs_sin_mul_cos_eq (k : ℕ) (hk : 2 ≤ k) :
    ∫ u in (-Real.pi)..Real.pi, |Real.sin u| * Real.cos ((k : ℝ) * u) =
      if Even k then -4 / ((k : ℝ) ^ 2 - 1) else 0 := by
  let f : ℝ → ℝ := fun u ↦ |Real.sin u| * Real.cos ((k : ℝ) * u)
  have hsym : ∫ u in (-Real.pi)..0, f u = ∫ u in (0 : ℝ)..Real.pi, f u := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) f
    rw [neg_zero] at hcomp
    exact hcomp.symm.trans (intervalIntegral.integral_congr fun u _ ↦ by simp [f])
  have hsplit : ∫ u in (-Real.pi)..Real.pi, f u =
      2 * ∫ u in (0 : ℝ)..Real.pi, Real.sin u * Real.cos ((k : ℝ) * u) := by
    have hf_cont : Continuous f := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (-Real.pi) 0) (hf_cont.intervalIntegrable 0 Real.pi),
      hsym, ← two_mul]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    dsimp [f]; rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)]
  have htrig (u : ℝ) : 2 * (Real.sin u * Real.cos ((k : ℝ) * u)) =
      Real.sin (((k + 1 : ℕ) : ℝ) * u) - Real.sin (((k - 1 : ℕ) : ℝ) * u) := by
    have ha : ((k + 1 : ℕ) : ℝ) * u = (k : ℝ) * u + u := by push_cast; ring
    have hs : ((k - 1 : ℕ) : ℝ) * u = (k : ℝ) * u - u := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    rw [ha, hs, Real.sin_add, Real.sin_sub]; ring
  have hsin_int (m : ℕ) (hm : 1 ≤ m) :
      ∫ u in (0 : ℝ)..Real.pi, Real.sin ((m : ℝ) * u) = (1 - (-1 : ℝ) ^ m) / (m : ℝ) := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc := intervalIntegral.integral_comp_mul_left Real.sin hm' (a := (0 : ℝ)) (b := Real.pi)
    rw [mul_zero, integral_sin, Real.cos_zero, Real.cos_nat_mul_pi, smul_eq_mul] at hc
    rw [hc, mul_comm]; field_simp [hm']
  change ∫ u in (-Real.pi)..Real.pi, f u = _
  rw [hsplit, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr fun u _ ↦ htrig u, intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi),
    hsin_int (k + 1) (by omega), hsin_int (k - 1) (by omega)]
  split_ifs with hev
  · obtain ⟨m, hm⟩ := hev
    have hm_pos : 1 ≤ m := by omega
    rw [show k = 2 * m by omega]
    have hodd1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
    have hodd2 : (-1 : ℝ) ^ (2 * m - 1) = -1 := by
      rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega]; simp [pow_add, pow_mul]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have hden1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have hden2 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
    rw [hodd1, hodd2, Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast
    rw [show (2 * (m : ℝ)) ^ 2 - 1 = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) - 1) by ring]
    field_simp [hden1, hden2]; ring
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
    have hev1 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num
    have hev2 : (-1 : ℝ) ^ (2 * m + 1 - 1) = 1 := by
      rw [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul]; norm_num
    rw [hev1, hev2]; simp

private lemma neg_integral_abs_sin_mul_cos_nonneg (k : ℕ) (hk : 2 ≤ k) :
    0 ≤ -(∫ u in (-Real.pi)..Real.pi, |Real.sin u| * Real.cos ((k : ℝ) * u)) := by
  rw [integral_abs_sin_mul_cos_eq k hk]
  split_ifs
  · have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    rw [neg_div, neg_neg]
    exact div_nonneg (by norm_num) (by linarith)
  · simp

private lemma neg_integral_abs_cos_mul_absLowerKernel_eq_sum (n : ℕ) :
    -(∫ θ in (-Real.pi)..Real.pi, |Real.cos θ| * absLowerKernel n θ) =
      ∑ j ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(j : ℝ)| / (n : ℝ)) *
        (-(∫ u in (-Real.pi)..Real.pi,
            |Real.sin u| * Real.cos (((2 * (n : ℤ) + j : ℤ) : ℝ) * u)) +
         -(∫ u in (-Real.pi)..Real.pi,
            |Real.sin u| * Real.cos (((2 * (n : ℤ) - j : ℤ) : ℝ) * u))) := by
  have hshift : ∫ θ in (-Real.pi)..Real.pi, |Real.cos θ| * absLowerKernel n θ =
      ∫ u in (-Real.pi)..Real.pi,
        |Real.sin u| * (2 * Real.cos (2 * (n : ℝ) * u) * fejerSum n u) := by
    let G : ℝ → ℝ := fun θ ↦ |Real.cos θ| * absLowerKernel n θ
    have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by
      dsimp [G]; rw [Real.cos_periodic θ, absLowerKernel_periodic n θ]
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u ↦ |Real.cos (u + Real.pi / 2)| * (2 * Real.cos (2 * (n : ℝ) * u) * fejerSum n u))
      (Real.pi / 2) (a := -Real.pi) (b := Real.pi)
    have hG_eq : ∫ θ in (-Real.pi)..Real.pi, G θ =
        ∫ θ in (-Real.pi)..Real.pi,
          |Real.cos ((θ - Real.pi / 2) + Real.pi / 2)| *
            (2 * Real.cos (2 * (n : ℝ) * (θ - Real.pi / 2)) * fejerSum n (θ - Real.pi / 2)) :=
      intervalIntegral.integral_congr fun θ _ ↦ by simp [G, absLowerKernel, sub_add_cancel]
    have hper_shift : Function.Periodic (fun u : ℝ ↦
        |Real.cos (u + Real.pi / 2)| * (2 * Real.cos (2 * (n : ℝ) * u) * fejerSum n u))
        (2 * Real.pi) := fun u ↦ by
      have h1 := hG_per (u + Real.pi / 2)
      dsimp [G, absLowerKernel] at h1
      rw [show u + Real.pi / 2 + 2 * Real.pi - Real.pi / 2 = u + 2 * Real.pi by ring,
        show u + Real.pi / 2 - Real.pi / 2 = u by ring,
        show u + Real.pi / 2 + 2 * Real.pi = (u + 2 * Real.pi) + Real.pi / 2 by ring] at h1
      exact h1
    rw [hG_eq, hcomp, show Real.pi - Real.pi / 2 = (-Real.pi - Real.pi / 2) + 2 * Real.pi by ring,
      hper_shift.intervalIntegral_add_eq (-Real.pi - Real.pi / 2) (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [Real.cos_add_pi_div_two, abs_neg]
  have hInt_j : ∀ j ∈ Finset.Ioo (-(n : ℤ)) n, IntervalIntegrable
      (fun u : ℝ ↦ |Real.sin u| * ((1 - |(j : ℝ)| / (n : ℝ)) *
        (Real.cos (((2 * (n : ℤ) + j : ℤ) : ℝ) * u) +
          Real.cos (((2 * (n : ℤ) - j : ℤ) : ℝ) * u))))
      volume (-Real.pi) Real.pi := fun j _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  have hInt_k (k : ℤ) : IntervalIntegrable (fun u : ℝ ↦ |Real.sin u| * Real.cos ((k : ℝ) * u))
      volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hshift]
  simp_rw [two_mul_cos_mul_fejerSum, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum hInt_j, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit_j : (fun u : ℝ ↦ |Real.sin u| * ((1 - |(j : ℝ)| / (n : ℝ)) *
        (Real.cos (((2 * (n : ℤ) + j : ℤ) : ℝ) * u) +
          Real.cos (((2 * (n : ℤ) - j : ℤ) : ℝ) * u)))) =
      fun u : ℝ ↦ (1 - |(j : ℝ)| / (n : ℝ)) *
        (|Real.sin u| * Real.cos (((2 * (n : ℤ) + j : ℤ) : ℝ) * u) +
          |Real.sin u| * Real.cos (((2 * (n : ℤ) - j : ℤ) : ℝ) * u)) := by ext u; ring
  rw [hsplit_j, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hInt_k (2 * (n : ℤ) + j)) (hInt_k (2 * (n : ℤ) - j))]
  ring

private lemma neg_integral_abs_cos_mul_absLowerKernel_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / (32 * (n : ℝ)) ≤
      -(∫ θ in (-Real.pi)..Real.pi, |Real.cos θ| * absLowerKernel n θ) := by
  let I : ℤ → ℝ := fun k ↦ ∫ u in (-Real.pi)..Real.pi, |Real.sin u| * Real.cos ((k : ℝ) * u)
  have hterm_nonneg : ∀ j ∈ Finset.Ioo (-(n : ℤ)) n,
      0 ≤ (1 - |(j : ℝ)| / (n : ℝ)) * (-I (2 * (n : ℤ) + j) + -I (2 * (n : ℤ) - j)) := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    have hw_nn : 0 ≤ 1 - |(j : ℝ)| / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr
        (abs_le.mpr ⟨by exact_mod_cast hj.1.le, by exact_mod_cast hj.2.le⟩))
    let k₁ : ℕ := (2 * (n : ℤ) + j).toNat
    let k₂ : ℕ := (2 * (n : ℤ) - j).toNat
    have he1 : (2 * (n : ℤ) + j : ℤ) = (k₁ : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have he2 : (2 * (n : ℤ) - j : ℤ) = (k₂ : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hneg_I (k : ℕ) (hk : 2 ≤ k) (z : ℤ) (hz : z = (k : ℤ)) : 0 ≤ -I z := by
      dsimp only [I]; rw [hz, Int.cast_natCast]; exact neg_integral_abs_sin_mul_cos_nonneg k hk
    exact mul_nonneg hw_nn (add_nonneg (hneg_I _ (by dsimp [k₁]; omega) _ he1)
      (hneg_I _ (by dsimp [k₂]; omega) _ he2))
  let R : ℕ := n / 4
  have hR_bd : 4 * R ≤ n ∧ n ≤ 4 * R + 3 := by dsimp [R]; omega
  obtain ⟨hR_le, hn_le_R⟩ := hR_bd
  let idx : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let S : Finset ℤ := idx.image (fun r : ℤ ↦ 2 * r)
  have hS_sub : S ⊆ Finset.Ioo (-(n : ℤ)) n := fun j hj ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ioo]; omega
  have hS_ge : ∑ j ∈ S,
        (1 - |(j : ℝ)| / (n : ℝ)) * (-I (2 * (n : ℤ) + j) + -I (2 * (n : ℤ) - j)) ≥
      (S.card : ℝ) * (1 / (8 * (n : ℝ) ^ 2)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_Icc] at hr
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hr_abs : |((2 * r : ℤ) : ℝ)| ≤ (n : ℝ) / 2 := by
      have hr_real : |(r : ℝ)| ≤ (R : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
      have h4R : 4 * (R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hR_le
      push_cast; rw [abs_mul, abs_two]; linarith
    have hw_ge : 1 / 2 ≤ 1 - |((2 * r : ℤ) : ℝ)| / (n : ℝ) := by
      linarith [(div_le_iff₀ hn_pos).mpr (by linarith : |((2 * r : ℤ) : ℝ)| ≤ 1 / 2 * n)]
    let m₁ : ℕ := ((n : ℤ) + r).toNat
    have hm₁_pos : 1 ≤ m₁ := by dsimp [m₁]; omega
    have hm₁_le : (m₁ : ℝ) ≤ 2 * n := by exact_mod_cast (show m₁ ≤ 2 * n by dsimp [m₁]; omega)
    have hev : (2 * (n : ℤ) + 2 * r : ℤ) = ((2 * m₁ : ℕ) : ℤ) := by dsimp [m₁]; omega
    have hterm1 : 1 / (4 * (n : ℝ) ^ 2) ≤ -I (2 * (n : ℤ) + 2 * r) := by
      rw [hev]; dsimp only [I]; simp only [Int.cast_natCast]
      rw [integral_abs_sin_mul_cos_eq (2 * m₁) (by omega)]
      simp only [even_two_mul, ↓reduceIte, neg_div, neg_neg]
      have hm₁_real : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁_pos
      have hden_pos : 0 < ((2 * m₁ : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
      have hden_le : ((2 * m₁ : ℕ) : ℝ) ^ 2 - 1 ≤ 16 * (n : ℝ) ^ 2 := by push_cast; nlinarith
      exact (show (1 : ℝ) / (4 * (n : ℝ) ^ 2) = 4 / (16 * (n : ℝ) ^ 2) by ring).trans_le
        (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le)
    have hterm2 : 0 ≤ -I (2 * (n : ℤ) - 2 * r) := by
      have he2 : (2 * (n : ℤ) - 2 * r : ℤ) = (((2 * (n : ℤ) - 2 * r).toNat : ℕ) : ℤ) :=
        (Int.toNat_of_nonneg (by omega)).symm
      dsimp only [I]; rw [he2, Int.cast_natCast]
      exact neg_integral_abs_sin_mul_cos_nonneg (2 * (n : ℤ) - 2 * r).toNat (by omega)
    calc
      1 / (8 * (n : ℝ) ^ 2) = (1 / 2) * (1 / (4 * (n : ℝ) ^ 2)) := by ring
      _ ≤ (1 - |((2 * r : ℤ) : ℝ)| / (n : ℝ)) *
            (-I (2 * (n : ℤ) + 2 * r) + -I (2 * (n : ℤ) - 2 * r)) :=
        mul_le_mul hw_ge (by linarith) (by positivity) (by positivity)
  have hcard : (n : ℝ) / 4 ≤ (S.card : ℝ) := by
    have hS_card : S.card = 2 * R + 1 := by
      rw [Finset.card_image_of_injective idx (mul_right_injective₀ (by norm_num : (2 : ℤ) ≠ 0)),
        Int.card_Icc]; omega
    linarith [show (n : ℝ) ≤ 4 * (S.card : ℝ) by
      rw [hS_card]; exact_mod_cast (show n ≤ 4 * (2 * R + 1) by omega)]
  rw [neg_integral_abs_cos_mul_absLowerKernel_eq_sum n]
  calc
    1 / (32 * (n : ℝ)) = ((n : ℝ) / 4) * (1 / (8 * (n : ℝ) ^ 2)) := by
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; field_simp [hn_ne]; ring
    _ ≤ (S.card : ℝ) * (1 / (8 * (n : ℝ) ^ 2)) := by gcongr
    _ ≤ ∑ j ∈ S, (1 - |(j : ℝ)| / (n : ℝ)) * (-I (2 * (n : ℤ) + j) + -I (2 * (n : ℤ) - j)) := hS_ge
    _ ≤ ∑ j ∈ Finset.Ioo (-(n : ℤ)) n,
          (1 - |(j : ℝ)| / (n : ℝ)) * (-I (2 * (n : ℤ) + j) + -I (2 * (n : ℤ) - j)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun j hj _ ↦ hterm_nonneg j hj)

private lemma bestUniformError_abs_Icc_ge_c_div (n : ℕ) :
    (1 / (128 * Real.pi)) / ((n : ℝ) + 1) ≤
      Polynomial.bestUniformError (-1) 1 n
        ⟨fun t : Set.Icc (-1 : ℝ) 1 ↦ |t.val|, continuous_abs.comp continuous_subtypeVal⟩ := by
  let fAbs : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun t : Set.Icc (-1 : ℝ) 1 ↦ |t.val|, continuous_abs.comp continuous_subtypeVal⟩
  change _ ≤ Polynomial.bestUniformError (-1) 1 n fAbs
  obtain ⟨p, hp, hp_err⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 n fAbs
  have hp_deg : p.natDegree ≤ n :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)
  let M : ℝ := Polynomial.bestUniformError (-1) 1 n fAbs
  have hM_nn : 0 ≤ M := Polynomial.bestUniformError_nonneg (-1) 1 n fAbs
  change _ ≤ M
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let c₀ : ℝ := p.coeff 0
    have hp0 : p = Polynomial.C c₀ :=
      Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hp)
    have hpt (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : abs (|t| - c₀) ≤ M := by
      have hle := ContinuousMap.norm_coe_le_norm
        (fAbs - p.toContinuousMapOn (Set.Icc (-1) 1)) ⟨t, ht⟩
      rw [hp_err] at hle; simpa [fAbs, hp0, Real.norm_eq_abs] using hle
    have h0 : |c₀| ≤ M := by simpa using hpt 0 (by norm_num)
    have h1 : |1 - c₀| ≤ M := by simpa using hpt 1 (by norm_num)
    have hhalf : 1 / 2 ≤ M := by
      have htri : (1 : ℝ) = |(1 - c₀) + c₀| := by norm_num
      linarith [abs_add_le (1 - c₀) c₀]
    have hc_le : 1 / (128 * Real.pi) / (((0 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      rw [Nat.cast_zero, zero_add, div_one, div_le_div_iff₀ (by positivity) two_pos]
      linarith [Real.two_le_pi]
    exact hc_le.trans hhalf
  · have hint_sub : ∫ θ in (-Real.pi)..Real.pi,
          (|Real.cos θ| - p.eval (Real.cos θ)) * absLowerKernel n θ =
        ∫ θ in (-Real.pi)..Real.pi, |Real.cos θ| * absLowerKernel n θ := by
      have hsub : (fun θ : ℝ ↦ (|Real.cos θ| - p.eval (Real.cos θ)) * absLowerKernel n θ) =
          fun θ ↦ |Real.cos θ| * absLowerKernel n θ - p.eval (Real.cos θ) * absLowerKernel n θ := by
        ext θ; ring
      rw [hsub, intervalIntegral.integral_sub
          (intervalIntegrable_pi (fun θ : ℝ ↦ |Real.cos θ| * absLowerKernel n θ)
            (Real.continuous_cos.abs.mul (continuous_absLowerKernel n)))
          (intervalIntegrable_pi (fun θ : ℝ ↦ p.eval (Real.cos θ) * absLowerKernel n θ)
            ((p.continuous.comp Real.continuous_cos).mul (continuous_absLowerKernel n))),
        integral_poly_cos_mul_absLowerKernel_eq_zero p hp_deg, sub_zero]
    have hpt_err (θ : ℝ) : abs (|Real.cos θ| - p.eval (Real.cos θ)) ≤ M := by
      have hle := ContinuousMap.norm_coe_le_norm (fAbs - p.toContinuousMapOn (Set.Icc (-1) 1))
        ⟨Real.cos θ, ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩⟩
      rw [hp_err] at hle; simpa [fAbs, Real.norm_eq_abs] using hle
    have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have habs_int : |∫ θ in (-Real.pi)..Real.pi, |Real.cos θ| * absLowerKernel n θ| ≤
        4 * Real.pi * M := by
      rw [← hint_sub]
      calc
        |∫ θ in (-Real.pi)..Real.pi, (|Real.cos θ| - p.eval (Real.cos θ)) * absLowerKernel n θ|
            ≤ ∫ θ in (-Real.pi)..Real.pi,
                |(|Real.cos θ| - p.eval (Real.cos θ)) * absLowerKernel n θ| :=
          intervalIntegral.abs_integral_le_integral_abs hpi_le
        _ ≤ ∫ θ in (-Real.pi)..Real.pi, M * |absLowerKernel n θ| := by
          refine intervalIntegral.integral_mono_on hpi_le
            (intervalIntegrable_pi _ (((Real.continuous_cos.abs.sub
              (p.continuous.comp Real.continuous_cos)).mul (continuous_absLowerKernel n)).abs))
            (intervalIntegrable_pi _ (continuous_const.mul (continuous_absLowerKernel n).abs))
            fun θ _ ↦ ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hpt_err θ) (abs_nonneg _)
        _ = M * ∫ θ in (-Real.pi)..Real.pi, |absLowerKernel n θ| :=
          intervalIntegral.integral_const_mul _ _
        _ ≤ M * (4 * Real.pi) := mul_le_mul_of_nonneg_left (integral_abs_absLowerKernel_le hn) hM_nn
        _ = 4 * Real.pi * M := by ring
    have hlow : 1 / (32 * ((n : ℝ) + 1)) ≤
        |∫ θ in (-Real.pi)..Real.pi, |Real.cos θ| * absLowerKernel n θ| :=
      ((div_le_div_of_nonneg_left zero_le_one (by positivity) (by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith)).trans
        (neg_integral_abs_cos_mul_absLowerKernel_ge hn)).trans (neg_le_abs _)
    rw [show (1 / (128 * Real.pi)) / ((n : ℝ) + 1) = (1 / (32 * ((n : ℝ) + 1))) / (4 * Real.pi) by
      field_simp [Real.pi_ne_zero]; ring]
    exact (div_le_iff₀' (by positivity : 0 < 4 * Real.pi)).mpr (hlow.trans habs_int)

end PolynomialLower

namespace Complex

/-- **Complex $\Omega(1 / (n + 1))$ polynomial minimax lower bound for `|x|` on `[-1, 1]`**:
there exists `c₁ > 0` such that `c₁ / ((n : ℝ) + 1) ≤ polyBestError (((↑) : ℝ → ℂ) ''
Set.Icc (-1) 1) n (fun z ↦ (↑|z.re| : ℂ))` for all `n : ℕ`. -/
theorem polyBestError_abs_Icc_ge_inv :
    ∃ c₁ > (0 : ℝ), ∀ n : ℕ,
      c₁ / ((n : ℝ) + 1) ≤
        polyBestError (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) n (fun z ↦ (↑|z.re| : ℂ)) := by
  refine ⟨1 / (128 * Real.pi), by positivity, fun n ↦ ?_⟩
  rw [polyBestError_unitInterval_eq_bestUniformError]
  exact bestUniformError_abs_Icc_ge_c_div n

end Complex

namespace Polynomial

/-- **Real $\Omega(1 / (n + 1))$ polynomial minimax lower bound for `|x|` on `[-1, 1]`**:
there exists `c₁ > 0` such that `c₁ / (n + 1) ≤ Polynomial.bestUniformError (-1) 1 n |·|`
for all `n : ℕ`. -/
theorem bestUniformError_abs_Icc_ge_inv :
    ∃ c₁ > (0 : ℝ), ∀ n : ℕ,
      c₁ / ((n : ℝ) + 1) ≤
        bestUniformError (-1) 1 n
          ⟨fun t : Set.Icc (-1 : ℝ) 1 ↦ |t.val|, continuous_abs.comp continuous_subtypeVal⟩ := by
  obtain ⟨c₁, hc₁, hbd⟩ := Complex.polyBestError_abs_Icc_ge_inv
  refine ⟨c₁, hc₁, fun n ↦ ?_⟩
  simpa only [← Complex.polyBestError_unitInterval_eq_bestUniformError] using hbd n

end Polynomial

end
