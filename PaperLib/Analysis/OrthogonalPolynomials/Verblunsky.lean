module

public import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
public import PaperLib.Analysis.OrthogonalPolynomials.CircleOrthogonality

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Bernstein–Szegő Approximation Measures and Verblunsky's Theorem

This module builds parameter-indexed Bernstein–Szegő approximation measures and proves Verblunsky's
bijection between sequences in the open unit disk $\mathbb{D}$ and nontrivial Borel probability
measures on the unit circle $\mathbb{T}$, bridging all constructions to the canonical OPUC API
(`opucPhi`, `opucPhiStar`, `opucGamma`, `opucNormSq`, `MeasureTheory.bernsteinSzegoMeasure`) from
`UnitCircle` and `BernsteinSzego`:

* **Parameter-indexed Bernstein–Szegő approximation measures and moment stabilization**:
  `MeasureTheory.verblunskyApproxDensity` and `MeasureTheory.verblunskyApproxMeasure`, Cauchy
  integral orthogonality and downward induction along the inverse Szegő recurrence, infinite
  support via `MeasureTheory.infinite_support_circleDensityMeasure`, and moment determination and
  stabilization.
* **Verblunsky's theorem and OPUC bridges**: `MeasureTheory.verblunskyMeasure` and
  `MeasureTheory.verblunsky_existsUnique` via `TauCeti.herglotzMeasure`, full bridges to
  `Polynomial.opucPhi`, `Polynomial.opucPhiStar`, `Polynomial.opucGamma`, `Polynomial.opucNormSq`,
  `MeasureTheory.bernsteinSzegoMeasure`, and `MeasureTheory.verblunskyMeasure_opucGamma`.
* **Real conjugation symmetry, Haar benchmark, and Dirac boundary necessity**: conjugation
  invariance for real parameters `a : ℕ → ℝ` in `(-1, 1)`, converse reality from real moments,
  the Haar characterization `verblunskyMeasure 0 = circleHaar`, and Dirac necessity at `‖a₀‖ = 1`.

## Main declarations

* `MeasureTheory.circleZMoment_circleHaar`,
  `Polynomial.isCircleMonicOrthogonalSeq_X_pow_circleHaar`,
  `MeasureTheory.verblunskyApproxDensity`, `MeasureTheory.verblunskyApproxMeasure`,
  `MeasureTheory.infinite_support_verblunskyApproxMeasure`,
  `MeasureTheory.isProbabilityMeasure_verblunskyApproxMeasure`,
  `Polynomial.isCircleMonicOrthogonalUpTo_verblunskyApproxMeasure`,
  `MeasureTheory.circleZMoment_eq_verblunskyApproxMeasure`,
  `MeasureTheory.circleZMoment_verblunskyApproxMeasure_stabilize`.
* `MeasureTheory.verblunskyMeasure`, `MeasureTheory.verblunsky_existsUnique`,
  `MeasureTheory.infinite_support_verblunskyMeasure`, `Polynomial.opucPhi_verblunskyMeasure`,
  `Polynomial.opucPhiStar_verblunskyMeasure`, `Polynomial.opucGamma_verblunskyMeasure`,
  `Polynomial.opucNormSq_verblunskyMeasure`,
  `MeasureTheory.bernsteinSzegoMeasure_verblunskyMeasure`,
  `MeasureTheory.verblunskyMeasure_opucGamma`.
* `MeasureTheory.map_inv_verblunskyMeasure_ofReal`, `Polynomial.im_verblunskyCoeffOfPoly_eq_zero`,
  `MeasureTheory.verblunskyMeasure_zero`, `Polynomial.eq_circleHaar_iff_verblunskyCoeffOfPoly`,
  `Polynomial.eq_dirac_iff_circlePolyInner_X_sub_eq_zero`.

## References

* Walter Van Assche, *Unique special solution for discrete Painlev\'e II*, arXiv:2308.07011
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Metric Real Set
open MeasureTheory
open PaperLib.Polynomial
open scoped ComplexOrder Polynomial

/-! ### 1. Parameter-indexed Bernstein–Szegő measures and moment stabilization -/

section BernsteinSzego

/-- Integer moments of `circleHaar`: `1` at `k = 0` and `0` for `k ≠ 0`. -/
@[simp, grind =] theorem MeasureTheory.circleZMoment_circleHaar (k : ℤ) :
    circleZMoment circleHaar k = if k = 0 then 1 else 0 := by
  rw [circleZMoment_def, integral_circleHaar (fun z : ℂ ↦ z ^ k)]
  simpa using TauCeti.circleAverage_sub_zpow (c := 0) (R := 1) k

/-- Monomials `n ↦ X ^ n` form a monic circle-orthogonal sequence for `circleHaar`. -/
theorem Polynomial.isCircleMonicOrthogonalSeq_X_pow_circleHaar :
    Polynomial.IsCircleMonicOrthogonalSeq circleHaar (fun n ↦ Polynomial.X ^ n) := by
  rw [Polynomial.isCircleMonicOrthogonalSeq_iff]
  refine ⟨Polynomial.monic_X_pow, Polynomial.degree_X_pow, fun m n hne ↦ ?_, fun n ↦ ?_⟩
  · rw [circlePolyInner_X_pow, circleZMoment_circleHaar, ite_eq_right (by omega)]
  · have hnorm : (circlePolyNormSq circleHaar (Polynomial.X ^ n) : ℂ) = 1 := by
      rw [ofReal_circlePolyNormSq, circlePolyInner_X_pow, sub_self,
        circleZMoment_circleHaar, ite_eq_left rfl]
    linarith [Complex.ofReal_injective (by simpa using hnorm :
      (circlePolyNormSq circleHaar (Polynomial.X ^ n) : ℂ) = (1 : ℝ))]

end BernsteinSzego

namespace MeasureTheory

section VerblunskyApprox

/-- The parameter-indexed $N$-th Bernstein–Szegő weight
$\rho_N^2 / \|\Phi_N^*(z)\|^2$ on `ℂ`. -/
def verblunskyApproxDensity (a : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℝ :=
  szegoRhoSq a N / ‖(szegoReversePoly a N).eval z‖ ^ 2

theorem verblunskyApproxDensity_def (a : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    verblunskyApproxDensity a N z =
      szegoRhoSq a N / ‖(szegoReversePoly a N).eval z‖ ^ 2 := by rfl

/-- The parameter-indexed $N$-th Bernstein–Szegő approximation measure on `Circle`. -/
def verblunskyApproxMeasure (a : ℕ → ℂ) (N : ℕ) : Measure Circle :=
  TauCeti.circleDensityMeasure (verblunskyApproxDensity a N)

theorem verblunskyApproxMeasure_def (a : ℕ → ℂ) (N : ℕ) :
    verblunskyApproxMeasure a N =
      TauCeti.circleDensityMeasure (verblunskyApproxDensity a N) := by rfl

/-- At horizon `0`, `verblunskyApproxMeasure a 0` equals `circleHaar`. -/
@[simp, grind =] theorem verblunskyApproxMeasure_zero_horizon (a : ℕ → ℂ) :
    verblunskyApproxMeasure a 0 = circleHaar := by
  have hd : verblunskyApproxDensity a 0 = fun _ ↦ 1 := by ext z; simp [verblunskyApproxDensity_def]
  rw [verblunskyApproxMeasure_def, hd, circleHaar_def]

private lemma eq_sum_monomial_of_mem_degreeLE {n : ℕ} {P : ℂ[X]}
    (hP : P ∈ Polynomial.degreeLE ℂ n) :
    P = ∑ p ∈ Finset.range (n + 1), Polynomial.C (P.coeff p) * Polynomial.X ^ p := by
  ext j; rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single j]
    · simp
    · exact fun _ _ hne ↦ ite_eq_right hne.symm
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  · have h0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_degree_lt <|
      lt_of_le_of_lt (Polynomial.mem_degreeLE.mp hP) (Nat.cast_lt.mpr (by omega : n < j))
    rw [h0, eq_comm]
    exact Finset.sum_eq_zero fun p hp ↦ ite_eq_right (by rw [Finset.mem_range] at hp; omega)

private lemma continuousOn_verblunskyApproxDensity {a : ℕ → ℂ} {N : ℕ}
    (ha : ∀ k < N, ‖a k‖ < 1) :
    ContinuousOn (verblunskyApproxDensity a N) (closedBall (0 : ℂ) 1) :=
  continuousOn_const.div (((szegoReversePoly a N).continuous.norm.pow 2).continuousOn)
    fun _ hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (eval_szegoReversePoly_ne_zero_of_norm_le_one ha (by simpa using hz)))

private lemma verblunskyApproxDensity_pos_on_closedBall {a : ℕ → ℂ} {N : ℕ}
    (ha : ∀ k < N, ‖a k‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 < verblunskyApproxDensity a N z :=
  div_pos (szegoRhoSq_pos ha)
    (pow_pos (norm_pos_iff.mpr (eval_szegoReversePoly_ne_zero_of_norm_le_one ha hz)) 2)

/-- Under `∀ k < N, ‖a k‖ < 1`, `verblunskyApproxMeasure a N` is a finite Borel measure. -/
theorem isFiniteMeasure_verblunskyApproxMeasure {a : ℕ → ℂ} {N : ℕ}
    (ha : ∀ k < N, ‖a k‖ < 1) : IsFiniteMeasure (verblunskyApproxMeasure a N) := by
  rw [verblunskyApproxMeasure_def]
  exact TauCeti.isFiniteMeasure_circleDensityMeasure
    (((continuousOn_verblunskyApproxDensity ha).mono
      (sphere_subset_closedBall.trans (by simp))).circleIntegrable zero_le_one)

/-- Under `∀ k < N, ‖a k‖ < 1`, `verblunskyApproxMeasure a N` has infinite topological support. -/
theorem infinite_support_verblunskyApproxMeasure {a : ℕ → ℂ} {N : ℕ}
    (ha : ∀ k < N, ‖a k‖ < 1) : (verblunskyApproxMeasure a N).support.Infinite := by
  let ε : ℝ := (∏ k ∈ Finset.range N, (1 - ‖a k‖)) ^ 2
  have hε_pos : 0 < ε := pow_pos (prod_one_sub_norm_pos ha) 2
  let ψ : ℂ → ℝ := fun z ↦
    szegoRhoSq a N / max ε (‖(szegoReversePoly a N).eval z‖ ^ 2)
  have hψ_cont : Continuous ψ :=
    continuous_const.div
      (continuous_const.max ((szegoReversePoly a N).continuous.norm.pow 2))
      fun z ↦ (hε_pos.trans_le (le_max_left _ _)).ne'
  have hψ_pos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < ψ z :=
    fun _ _ ↦ div_pos (szegoRhoSq_pos ha) (hε_pos.trans_le (le_max_left _ _))
  have hEq : Set.EqOn (verblunskyApproxDensity a N) ψ (sphere (0 : ℂ) 1) := by
    intro z hz
    have hz_le : ‖z‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp hz).le
    have hlow := prod_one_sub_norm_le_norm_eval_szegoReversePoly ha hz_le
    have hsq : ε ≤ ‖(szegoReversePoly a N).eval z‖ ^ 2 :=
      pow_le_pow_left₀ (prod_one_sub_norm_pos ha).le hlow 2
    simp [verblunskyApproxDensity_def, ψ, max_eq_right hsq]
  have hdens₁ := circleDensityMeasure_eq_withDensity
    ((continuousOn_verblunskyApproxDensity ha).mono sphere_subset_closedBall)
    fun z hz ↦ (verblunskyApproxDensity_pos_on_closedBall ha
      (mem_sphere_zero_iff_norm.mp hz).le).le
  have hdens₂ := circleDensityMeasure_eq_withDensity hψ_cont.continuousOn
    fun z hz ↦ (hψ_pos z hz).le
  have hwith : circleHaar.withDensity
        (fun z : Circle ↦ ENNReal.ofReal (verblunskyApproxDensity a N (z : ℂ))) =
      circleHaar.withDensity (fun z : Circle ↦ ENNReal.ofReal (ψ (z : ℂ))) := by
    congr 1; funext z
    rw [hEq (mem_sphere_zero_iff_norm.mpr z.norm_coe)]
  rw [verblunskyApproxMeasure_def, hdens₁, hwith, ← hdens₂]
  exact infinite_support_circleDensityMeasure hψ_cont hψ_pos

private lemma integral_verblunskyApproxMeasure_eq_circleAverage {a : ℕ → ℂ} {N : ℕ}
    (ha : ∀ k < N, ‖a k‖ < 1) (g : ℂ → ℂ) :
    ∫ z : Circle, g (z : ℂ) ∂verblunskyApproxMeasure a N =
      circleAverage (fun ζ ↦ verblunskyApproxDensity a N ζ • g ζ) 0 1 := by
  have hcont : Continuous fun θ : ℝ ↦ verblunskyApproxDensity a N (circleMap 0 1 θ) :=
    (continuousOn_verblunskyApproxDensity ha).comp_continuous (continuous_circleMap 0 1)
      fun _ ↦ by simp
  rw [verblunskyApproxMeasure_def]
  exact TauCeti.integral_circleDensityMeasure hcont.aestronglyMeasurable
    (fun _ hz ↦ (verblunskyApproxDensity_pos_on_closedBall ha (by simpa using hz.le)).le) g

private lemma circlePolyInner_top_verblunskyApproxMeasure {a : ℕ → ℂ} {N k : ℕ}
    (ha : ∀ j < N, ‖a j‖ < 1) (hk : k ≤ N) :
    circlePolyInner (verblunskyApproxMeasure a N) (szegoPoly a N) (Polynomial.X ^ k) =
      if k = N then (szegoRhoSq a N : ℂ) else 0 := by
  rw [circlePolyInner_def, integral_verblunskyApproxMeasure_eq_circleAverage ha
    (fun ζ ↦ (szegoPoly a N).eval ζ * starRingEnd ℂ ((Polynomial.X ^ k : ℂ[X]).eval ζ))]
  let g : ℂ → ℂ := fun z ↦ z ^ (N - k) / (szegoReversePoly a N).eval z
  have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) 1) :=
    (differentiableOn_pow (N - k)).div (szegoReversePoly a N).differentiableOn
      fun _ hz ↦ eval_szegoReversePoly_ne_zero_of_norm_le_one ha (by simpa using hz)
  have hcongr : circleAverage (fun ζ ↦ verblunskyApproxDensity a N ζ •
      ((szegoPoly a N).eval ζ * starRingEnd ℂ ((Polynomial.X ^ k : ℂ[X]).eval ζ))) 0 1 =
      (szegoRhoSq a N : ℂ) * circleAverage g 0 1 := by
    rw [← Complex.real_smul, ← circleAverage_fun_smul]
    refine circleAverage_congr_sphere fun z hz ↦ ?_
    have hnorm : ‖z‖ = 1 := by simpa using hz
    let zc : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hnorm⟩
    have hzc_mul : z * starRingEnd ℂ z = 1 := by
      change (zc : ℂ) * starRingEnd ℂ (zc : ℂ) = 1
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero zc)]
    have hrev_ne := eval_szegoReversePoly_ne_zero_of_norm_le_one ha hnorm.le
    have hcrev_ne : starRingEnd ℂ ((szegoReversePoly a N).eval z) ≠ 0 :=
      fun h0 ↦ hrev_ne ((map_eq_zero (starRingEnd ℂ)).mp h0)
    have hrev_eq :
        (szegoReversePoly a N).eval z =
          z ^ N * starRingEnd ℂ ((szegoPoly a N).eval z) :=
      szegoReversePoly_def a N ▸
        eval_szegoReverse_circle (mem_degreeLE_szegoPoly a N) zc
    have hpoly_eq :
        (szegoPoly a N).eval z * starRingEnd ℂ ((Polynomial.X ^ k : ℂ[X]).eval z) =
          z ^ (N - k) * starRingEnd ℂ ((szegoReversePoly a N).eval z) := by
      have hconj_rev := congrArg (starRingEnd ℂ) hrev_eq
      simp only [map_mul, map_pow, Complex.conj_conj, Polynomial.eval_pow, Polynomial.eval_X]
        at hconj_rev ⊢
      have hzNk : z ^ (N - k) * starRingEnd ℂ z ^ (N - k) = 1 := by rw [← mul_pow, hzc_mul, one_pow]
      rw [hconj_rev]
      calc (szegoPoly a N).eval z * starRingEnd ℂ z ^ k
          = (z ^ (N - k) * starRingEnd ℂ z ^ (N - k)) *
              ((szegoPoly a N).eval z * starRingEnd ℂ z ^ k) := by rw [hzNk, one_mul]
        _ = z ^ (N - k) * ((starRingEnd ℂ z ^ (N - k) * starRingEnd ℂ z ^ k) *
              (szegoPoly a N).eval z) := by ring
        _ = z ^ (N - k) * (starRingEnd ℂ z ^ N * (szegoPoly a N).eval z) := by
          rw [← pow_add, Nat.sub_add_cancel hk]
    have hden : ((‖(szegoReversePoly a N).eval z‖ ^ 2 : ℝ) : ℂ) =
        (szegoReversePoly a N).eval z *
          starRingEnd ℂ ((szegoReversePoly a N).eval z) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    dsimp only [verblunskyApproxDensity, g]
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_div, hden, hpoly_eq]
    field_simp [hrev_ne, hcrev_ne]
  have hcauchy : circleAverage g 0 1 = g 0 := by
    rw [circleAverage_eq_circleIntegral one_ne_zero,
      hg_diff.circleIntegral_sub_inv_smul (mem_ball_self zero_lt_one), smul_smul,
      inv_mul_cancel₀
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) I_ne_zero),
      one_smul]
  rw [hcongr, hcauchy]; dsimp only [g]; rw [eval_zero_szegoReversePoly, div_one]
  by_cases hkN : k = N
  · subst hkN; simp
  · rw [ite_eq_right hkN, zero_pow (by omega : N - k ≠ 0), mul_zero]

private lemma verblunskyApproxMeasure_orth_and_normSq {a : ℕ → ℂ} {N : ℕ}
    (ha : ∀ j < N, ‖a j‖ < 1) :
    ∀ n ≤ N,
      (∀ k < n,
        circlePolyInner (verblunskyApproxMeasure a N) (szegoPoly a n)
          (Polynomial.X ^ k) = 0) ∧
        circlePolyNormSq (verblunskyApproxMeasure a N) (szegoPoly a n) =
          szegoRhoSq a n := by
  let μN := verblunskyApproxMeasure a N
  have hfin : IsFiniteMeasure μN := isFiniteMeasure_verblunskyApproxMeasure ha
  have horth_deg : ∀ {m : ℕ},
      (∀ k < m, circlePolyInner μN (szegoPoly a m) (Polynomial.X ^ k) = 0) →
      ∀ {Q : ℂ[X]}, Q.degree < (m : WithBot ℕ) →
        circlePolyInner μN (szegoPoly a m) Q = 0 := by
    intro m hm Q hQ
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp
    · rcases m with _ | r
      · exact absurd (by simpa using hQ) (not_lt_of_ge (Polynomial.zero_le_degree_iff.mpr hQ0))
      · have hQ_le : Q ∈ Polynomial.degreeLE ℂ r := by
          rw [Polynomial.mem_degreeLE]
          rw [Polynomial.degree_eq_natDegree hQ0] at hQ ⊢
          exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hQ))
        conv_lhs => rhs; rw [eq_sum_monomial_of_mem_degreeLE hQ_le]
        rw [circlePolyInner_sum_right]
        exact Finset.sum_eq_zero fun k hk ↦ by
          rw [circlePolyInner_C_mul_right, hm k (Finset.mem_range.mp hk), mul_zero]
  have hbase : (∀ k < N, circlePolyInner μN (szegoPoly a N) (Polynomial.X ^ k) = 0) ∧
      circlePolyNormSq μN (szegoPoly a N) = szegoRhoSq a N := by
    have horthN : ∀ k < N, circlePolyInner μN (szegoPoly a N) (Polynomial.X ^ k) = 0 :=
      fun k hk ↦ by
        rw [circlePolyInner_top_verblunskyApproxMeasure ha hk.le, ite_eq_right hk.ne]
    refine ⟨horthN, Complex.ofReal_injective ?_⟩
    have hlt : (szegoPoly a N - Polynomial.X ^ N).degree < (N : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]; intro k hk; rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le hk with rfl | hgt
      · have hlc : (szegoPoly a N).coeff N = 1 := by
          simpa [natDegree_szegoPoly a N] using
            (monic_szegoPoly a N).coeff_natDegree
        simp [hlc]
      · rw [Polynomial.coeff_eq_zero_of_degree_lt
            ((degree_szegoPoly a N).symm ▸ WithBot.coe_lt_coe.mpr hgt),
          Polynomial.coeff_eq_zero_of_degree_lt
            ((Polynomial.degree_X_pow (R := ℂ) N).symm ▸ WithBot.coe_lt_coe.mpr hgt), sub_zero]
    have hdiff := horth_deg horthN hlt
    rw [circlePolyInner_sub_right, sub_eq_zero] at hdiff
    rw [ofReal_circlePolyNormSq, hdiff, circlePolyInner_top_verblunskyApproxMeasure ha le_rfl,
      ite_eq_left rfl]
  suffices hdown : ∀ d ≤ N,
      (∀ k < N - d, circlePolyInner μN (szegoPoly a (N - d)) (Polynomial.X ^ k) = 0) ∧
        circlePolyNormSq μN (szegoPoly a (N - d)) = szegoRhoSq a (N - d) by
    intro n hn; simpa [Nat.sub_sub_self hn] using hdown (N - n) (Nat.sub_le N n)
  intro d hd
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    obtain ⟨horth_succ, hnorm_succ⟩ := ih (Nat.lt_of_succ_le hd).le
    let n := N - (d + 1)
    rw [show N - d = n + 1 by omega] at horth_succ hnorm_succ
    have han_lt : ‖a n‖ < 1 := ha n (by omega)
    have han_pos : 0 < 1 - ‖a n‖ ^ 2 := by nlinarith [norm_nonneg (a n)]
    have han_c_ne : ((1 - ‖a n‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast han_pos.ne'
    have horth_n : ∀ k < n, circlePolyInner μN (szegoPoly a n) (Polynomial.X ^ k) = 0 :=
      fun k hk ↦ by
        have hmul : ((1 - ‖a n‖ ^ 2 : ℝ) : ℂ) *
            circlePolyInner μN (szegoPoly a n) (Polynomial.X ^ k) = 0 := by
          rw [← circlePolyInner_X_mul μN (szegoPoly a n) (Polynomial.X ^ k),
            ← circlePolyInner_C_mul_left, one_sub_norm_sq_mul_X_mul_szegoPoly,
            ← pow_succ', circlePolyInner_add_left, circlePolyInner_C_mul_left,
            horth_succ (k + 1) (by omega), szegoReversePoly_def,
            szegoReverse_eq_circleStar,
            Polynomial.circlePolyInner_circleStar_X_pow μN
              (Polynomial.mem_degreeLE.mp (mem_degreeLE_szegoPoly a (n + 1)))
              (by omega),
            horth_succ (n + 1 - (k + 1)) (by omega), map_zero, mul_zero, add_zero]
        exact (mul_eq_zero.mp hmul).resolve_left han_c_ne
    refine ⟨horth_n, ?_⟩
    have hrec : Polynomial.X * szegoPoly a n =
        szegoPoly a (n + 1) +
          Polynomial.C (starRingEnd ℂ (a n)) *
            PaperLib.Polynomial.szegoReverse n (szegoPoly a n) := by
      rw [szegoPoly_succ, sub_add_cancel]
    have hdeg_rev :
        (PaperLib.Polynomial.szegoReverse n (szegoPoly a n)).degree <
          ((n + 1 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt
        (Polynomial.mem_degreeLE.mp
          (mem_degreeLE_szegoReverse n (szegoPoly a n)))
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
    have horth_rev :
        circlePolyInner μN (szegoPoly a (n + 1))
          (PaperLib.Polynomial.szegoReverse n (szegoPoly a n)) = 0 :=
      horth_deg horth_succ hdeg_rev
    have horth_rev2 :
        circlePolyInner μN (PaperLib.Polynomial.szegoReverse n (szegoPoly a n))
          (szegoPoly a (n + 1)) = 0 := by
      rw [← circlePolyInner_conj_symm, horth_rev, map_zero]
    have hpyth_c : (circlePolyNormSq μN (Polynomial.X * szegoPoly a n) : ℂ) =
        (circlePolyNormSq μN (szegoPoly a (n + 1)) : ℂ) +
          ((‖a n‖ ^ 2 : ℝ) : ℂ) *
            (circlePolyNormSq μN
              (PaperLib.Polynomial.szegoReverse n (szegoPoly a n)) : ℂ) := by
      rw [ofReal_circlePolyNormSq, hrec, circlePolyInner_add_left, circlePolyInner_add_right,
        circlePolyInner_add_right, circlePolyInner_C_mul_right, horth_rev, mul_zero, add_zero,
        circlePolyInner_C_mul_left, horth_rev2, mul_zero, zero_add, circlePolyInner_C_mul_left,
        circlePolyInner_C_mul_right, ← ofReal_circlePolyNormSq, ← ofReal_circlePolyNormSq,
        ← mul_assoc, Complex.conj_conj, mul_comm (starRingEnd ℂ (a n)) (a n), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add] at hpyth_c
    have hpyth := Complex.ofReal_injective hpyth_c
    rw [circlePolyNormSq_X_mul,
      circlePolyNormSq_szegoReverse μN (mem_degreeLE_szegoPoly a n),
      hnorm_succ, szegoRhoSq_succ] at hpyth
    exact mul_left_cancel₀ han_pos.ne' (by linarith :
      (1 - ‖a n‖ ^ 2) * circlePolyNormSq μN (szegoPoly a n) =
        (1 - ‖a n‖ ^ 2) * szegoRhoSq a n)

/-- Under `∀ k < N, ‖a k‖ < 1`, `verblunskyApproxMeasure a N` is a Borel probability measure. -/
theorem isProbabilityMeasure_verblunskyApproxMeasure {a : ℕ → ℂ} {N : ℕ}
    (ha : ∀ k < N, ‖a k‖ < 1) : IsProbabilityMeasure (verblunskyApproxMeasure a N) := by
  have : IsFiniteMeasure (verblunskyApproxMeasure a N) := isFiniteMeasure_verblunskyApproxMeasure ha
  have h0 := (verblunskyApproxMeasure_orth_and_normSq ha 0 (Nat.zero_le N)).2
  rw [szegoPoly_zero, circlePolyNormSq_one, szegoRhoSq_zero,
    measureReal_def] at h0
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h0⟩

end VerblunskyApprox

end MeasureTheory

namespace Polynomial

/-- Under `∀ k < N, ‖a k‖ < 1`, `szegoPoly a` is monic circle-orthogonal up to `N` for
`verblunskyApproxMeasure a N`. -/
theorem isCircleMonicOrthogonalUpTo_verblunskyApproxMeasure {a : ℕ → ℂ} {N : ℕ}
    (ha : ∀ k < N, ‖a k‖ < 1) :
    IsCircleMonicOrthogonalUpTo (MeasureTheory.verblunskyApproxMeasure a N) N (szegoPoly a) := by
  have : IsFiniteMeasure (MeasureTheory.verblunskyApproxMeasure a N) :=
    MeasureTheory.isFiniteMeasure_verblunskyApproxMeasure ha
  have hall := MeasureTheory.verblunskyApproxMeasure_orth_and_normSq ha
  have horth_lt : ∀ {m n : ℕ}, m < n → n ≤ N →
      circlePolyInner (MeasureTheory.verblunskyApproxMeasure a N)
        (szegoPoly a n) (szegoPoly a m) = 0 := by
    intro m n hmn hnN
    have hexp : szegoPoly a m =
        ∑ k ∈ Finset.range (m + 1), C ((szegoPoly a m).coeff k) * X ^ k := by
      ext j; rw [finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hj : j ≤ m
      · rw [Finset.sum_eq_single j]
        · simp
        · exact fun _ _ hne ↦ ite_eq_right hne.symm
        · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
      · have h0 : (szegoPoly a m).coeff j = 0 := by
          apply coeff_eq_zero_of_degree_lt
          rw [degree_szegoPoly]; refine Nat.cast_lt.mpr ?_; omega
        rw [h0, eq_comm]
        exact Finset.sum_eq_zero fun p hp ↦ ite_eq_right (by rw [Finset.mem_range] at hp; omega)
    conv_lhs => rhs; rw [hexp]
    rw [circlePolyInner_sum_right]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [circlePolyInner_C_mul_right,
      (hall n hnN).1 k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans_lt hmn), mul_zero]
  rw [isCircleMonicOrthogonalUpTo_iff]
  refine ⟨fun n _ ↦ monic_szegoPoly a n, fun n _ ↦ degree_szegoPoly a n,
    fun m hm n hn hne ↦ ?_, fun n hn ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hmn | hnm
    · exact horth_lt hmn hn
    · rw [← circlePolyInner_conj_symm, horth_lt hnm hm, map_zero]
  · rw [(hall n hn).2]; exact szegoRhoSq_pos fun k hk ↦ ha k (hk.trans_le hn)

end Polynomial

namespace MeasureTheory

section VerblunskyApproxMoments

/-- Explicit inner-product table
$\langle \Phi_n, \Phi_\ell \rangle_{L^2(\mu_N)} = \delta_{\ell, n} \rho_n^2$ (`ℓ, n ≤ N`). -/
theorem circlePolyInner_verblunskyApproxMeasure {a : ℕ → ℂ} {N n ℓ : ℕ}
    (ha : ∀ k < N, ‖a k‖ < 1) (hn : n ≤ N) (hℓ : ℓ ≤ N) :
    circlePolyInner (verblunskyApproxMeasure a N) (szegoPoly a n)
        (szegoPoly a ℓ) =
      if ℓ = n then (szegoRhoSq a n : ℂ) else 0 := by
  have : IsFiniteMeasure (verblunskyApproxMeasure a N) := isFiniteMeasure_verblunskyApproxMeasure ha
  by_cases h : ℓ = n
  · subst h; rw [ite_eq_left rfl, ← ofReal_circlePolyNormSq,
      (verblunskyApproxMeasure_orth_and_normSq ha ℓ hℓ).2]
  · rw [ite_eq_right h]
    exact (Polynomial.isCircleMonicOrthogonalUpTo_iff.mp
      (Polynomial.isCircleMonicOrthogonalUpTo_verblunskyApproxMeasure ha)).2.2.1 ℓ hℓ n hn h

/-- Explicit squared norms $\|\Phi_n\|_{L^2(\mu_N)}^2 = \rho_n^2$ (`n ≤ N`). -/
theorem circlePolyNormSq_verblunskyApproxMeasure {a : ℕ → ℂ} {N n : ℕ}
    (ha : ∀ k < N, ‖a k‖ < 1) (hn : n ≤ N) :
    circlePolyNormSq (verblunskyApproxMeasure a N) (szegoPoly a n) =
      szegoRhoSq a n :=
  (verblunskyApproxMeasure_orth_and_normSq ha n hn).2

/-- **Moment determination up to horizon `M`.** -/
theorem circleZMoment_eq_verblunskyApproxMeasure {a : ℕ → ℂ} {M : ℕ} {ν : Measure Circle}
    [IsProbabilityMeasure ν] (ha : ∀ k < M, ‖a k‖ < 1)
    (hν : Polynomial.IsCircleMonicOrthogonalUpTo ν M (szegoPoly a))
    {k : ℤ} (hk : k.natAbs ≤ M) :
    circleZMoment ν k = circleZMoment (verblunskyApproxMeasure a M) k := by
  have : IsProbabilityMeasure (verblunskyApproxMeasure a M) :=
    isProbabilityMeasure_verblunskyApproxMeasure ha
  have hupM := Polynomial.isCircleMonicOrthogonalUpTo_verblunskyApproxMeasure ha
  have hnonneg : ∀ r ≤ M,
      circleZMoment ν (r : ℤ) = circleZMoment (verblunskyApproxMeasure a M) (r : ℤ) := fun r hr ↦ by
    have hcoeff0 := eq_of_sum_szegoPoly_eq
      ((Polynomial.X_pow_eq_sum_of_isCircleMonicOrthogonalUpTo hν hr).symm.trans
        (Polynomial.X_pow_eq_sum_of_isCircleMonicOrthogonalUpTo hupM hr)) 0 (Nat.zero_le r)
    rwa [Polynomial.div_circlePolyInner_X_pow_zero_of_isProbabilityMeasure hν,
      Polynomial.div_circlePolyInner_X_pow_zero_of_isProbabilityMeasure hupM] at hcoeff0
  rcases le_or_gt 0 k with hk0 | hkneg
  · rw [← Int.natAbs_of_nonneg hk0]; exact hnonneg k.natAbs hk
  · rw [show k = -(k.natAbs : ℤ) by omega, circleZMoment_neg, circleZMoment_neg,
      hnonneg k.natAbs hk]

/-- **Moment stabilization of parameter-indexed Bernstein–Szegő measures** for `M ≤ N` and
`k.natAbs ≤ M`. -/
theorem circleZMoment_verblunskyApproxMeasure_stabilize {a : ℕ → ℂ} {M N : ℕ} (hMN : M ≤ N)
    (ha : ∀ j < N, ‖a j‖ < 1) {k : ℤ} (hk : k.natAbs ≤ M) :
    circleZMoment (verblunskyApproxMeasure a N) k =
      circleZMoment (verblunskyApproxMeasure a M) k := by
  have : IsProbabilityMeasure (verblunskyApproxMeasure a N) :=
    isProbabilityMeasure_verblunskyApproxMeasure ha
  exact circleZMoment_eq_verblunskyApproxMeasure (fun j hj ↦ ha j (hj.trans_le hMN))
    ((Polynomial.isCircleMonicOrthogonalUpTo_verblunskyApproxMeasure ha).mono hMN) hk

end VerblunskyApproxMoments

/-! ### 2. Verblunsky's theorem, OPUC bridges, real symmetry, Haar benchmark, and Dirac necessity -/

section VerblunskyTheorem

/-- Canonical Verblunsky measure on `Circle` built from stabilized Bernstein–Szegő moments. -/
def verblunskyMeasure (a : ℕ → ℂ) : Measure Circle :=
  TauCeti.herglotzMeasure (fun k : ℤ ↦ circleZMoment (verblunskyApproxMeasure a k.natAbs) k)

theorem verblunskyMeasure_def (a : ℕ → ℂ) :
    verblunskyMeasure a =
      TauCeti.herglotzMeasure
        (fun k : ℤ ↦ circleZMoment (verblunskyApproxMeasure a k.natAbs) k) := by rfl

/-- `verblunskyMeasure a` is a finite Borel measure on `Circle`. -/
instance isFiniteMeasure_verblunskyMeasure (a : ℕ → ℂ) : IsFiniteMeasure (verblunskyMeasure a) := by
  rw [verblunskyMeasure_def]; infer_instance

private lemma isPositiveDefiniteSub_stabilizedMoment {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ < 1) :
    TauCeti.IsPositiveDefiniteSub
      (fun k : ℤ ↦ circleZMoment (verblunskyApproxMeasure a k.natAbs) k) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_toeplitz_sum_nonneg]
  intro N v
  have : IsProbabilityMeasure (verblunskyApproxMeasure a N) :=
    isProbabilityMeasure_verblunskyApproxMeasure fun j _ ↦ ha j
  have hmom_eq : ∑ j : Fin N, ∑ k : Fin N, starRingEnd ℂ (v j) *
      circleZMoment (verblunskyApproxMeasure a ((j : ℤ) - (k : ℤ)).natAbs) ((j : ℤ) - (k : ℤ)) *
        v k =
      (circlePolyNormSq (verblunskyApproxMeasure a N)
        (∑ j : Fin N, Polynomial.C (starRingEnd ℂ (v j)) * Polynomial.X ^ (j : ℕ)) : ℂ) := by
    rw [ofReal_circlePolyNormSq, circlePolyInner_sum_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [circlePolyInner_sum_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have habs : ((j : ℤ) - (k : ℤ)).natAbs ≤ N := by omega
    rw [circlePolyInner_C_mul_left, circlePolyInner_C_mul_right, Complex.conj_conj,
      circlePolyInner_X_pow,
      circleZMoment_verblunskyApproxMeasure_stabilize habs (fun r _ ↦ ha r) le_rfl]
    ring
  rw [hmom_eq]; exact_mod_cast circlePolyNormSq_nonneg _ _

/-- Under `∀ n, ‖a n‖ < 1`, moments of `verblunskyMeasure a` equal stabilized Bernstein–Szegő
moments for `k.natAbs ≤ N`. -/
theorem circleZMoment_verblunskyMeasure_eq_verblunskyApproxMeasure {a : ℕ → ℂ}
    (ha : ∀ n, ‖a n‖ < 1) {k : ℤ} {N : ℕ} (hk : k.natAbs ≤ N) :
    circleZMoment (verblunskyMeasure a) k = circleZMoment (verblunskyApproxMeasure a N) k := by
  rw [circleZMoment_def, verblunskyMeasure_def,
    TauCeti.integral_zpow_herglotzMeasure (isPositiveDefiniteSub_stabilizedMoment ha) k,
    ← circleZMoment_verblunskyApproxMeasure_stabilize hk (fun j _ ↦ ha j) le_rfl]

/-- Under `∀ n, ‖a n‖ < 1`, `verblunskyMeasure a` is a Borel probability measure on `Circle`. -/
theorem isProbabilityMeasure_verblunskyMeasure {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ < 1) :
    IsProbabilityMeasure (verblunskyMeasure a) := by
  rw [verblunskyMeasure_def]
  exact TauCeti.isProbabilityMeasure_herglotzMeasure (isPositiveDefiniteSub_stabilizedMoment ha)
    (by simp)

private lemma circlePolyInner_eq_of_circleZMoment_eq {μ ν : Measure Circle}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {N : ℕ} {P Q : ℂ[X]}
    (hP : P ∈ Polynomial.degreeLE ℂ N) (hQ : Q ∈ Polynomial.degreeLE ℂ N)
    (hmom : ∀ k : ℤ, k.natAbs ≤ N → circleZMoment μ k = circleZMoment ν k) :
    circlePolyInner μ P Q = circlePolyInner ν P Q := by
  rw [eq_sum_monomial_of_mem_degreeLE hP, eq_sum_monomial_of_mem_degreeLE hQ,
    circlePolyInner_sum_left, circlePolyInner_sum_left]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [circlePolyInner_sum_right, circlePolyInner_sum_right]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hpN : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hqN : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [circlePolyInner_C_mul_left, circlePolyInner_C_mul_right, circlePolyInner_X_pow,
    circlePolyInner_C_mul_left, circlePolyInner_C_mul_right, circlePolyInner_X_pow,
    hmom ((p : ℤ) - (q : ℤ)) (by omega)]

/-- Inner-product evaluation
$\langle \Phi_n, \Phi_\ell \rangle_{L^2(\mu)} = \delta_{\ell, n}\rho_n^2$ for
`verblunskyMeasure a`. -/
theorem circlePolyInner_verblunskyMeasure {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ < 1) (n ℓ : ℕ) :
    circlePolyInner (verblunskyMeasure a) (szegoPoly a n) (szegoPoly a ℓ) =
      if ℓ = n then (szegoRhoSq a n : ℂ) else 0 := by
  let N := max n ℓ
  have : IsFiniteMeasure (verblunskyApproxMeasure a N) :=
    isFiniteMeasure_verblunskyApproxMeasure fun j _ ↦ ha j
  have hPn : szegoPoly a n ∈ Polynomial.degreeLE ℂ N := by
    rw [Polynomial.mem_degreeLE, degree_szegoPoly]
    exact WithBot.coe_le_coe.mpr (le_max_left n ℓ)
  have hPℓ : szegoPoly a ℓ ∈ Polynomial.degreeLE ℂ N := by
    rw [Polynomial.mem_degreeLE, degree_szegoPoly]
    exact WithBot.coe_le_coe.mpr (le_max_right n ℓ)
  rw [circlePolyInner_eq_of_circleZMoment_eq (ν := verblunskyApproxMeasure a N) hPn hPℓ
      (fun k hk ↦ circleZMoment_verblunskyMeasure_eq_verblunskyApproxMeasure ha hk),
    circlePolyInner_verblunskyApproxMeasure (fun j _ ↦ ha j) (le_max_left n ℓ) (le_max_right n ℓ)]

/-- Squared $L^2$ norm $\|\Phi_n\|_{L^2(\mu)}^2 = \rho_n^2$ for `verblunskyMeasure a`. -/
theorem circlePolyNormSq_verblunskyMeasure {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ < 1) (n : ℕ) :
    circlePolyNormSq (verblunskyMeasure a) (szegoPoly a n) = szegoRhoSq a n :=
  Complex.ofReal_injective <| by
    rw [ofReal_circlePolyNormSq, circlePolyInner_verblunskyMeasure ha n n, ite_eq_left rfl]

end VerblunskyTheorem

end MeasureTheory

namespace Polynomial

/-- Under `∀ n, ‖a n‖ < 1`, `szegoPoly a` is monic circle-orthogonal for `verblunskyMeasure a`. -/
theorem isCircleMonicOrthogonalSeq_verblunskyMeasure {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ < 1) :
    IsCircleMonicOrthogonalSeq (MeasureTheory.verblunskyMeasure a) (szegoPoly a) := by
  rw [isCircleMonicOrthogonalSeq_iff]
  refine ⟨monic_szegoPoly a, degree_szegoPoly a, fun m n hne ↦ ?_, fun n ↦ ?_⟩
  · rw [MeasureTheory.circlePolyInner_verblunskyMeasure ha n m, ite_eq_right hne]
  · rw [MeasureTheory.circlePolyNormSq_verblunskyMeasure ha n]
    exact szegoRhoSq_pos fun k _ ↦ ha k

end Polynomial

namespace MeasureTheory

/-- Under `∀ n, ‖a n‖ < 1`, `verblunskyMeasure a` has infinite topological support on `Circle`. -/
theorem infinite_support_verblunskyMeasure {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ < 1) :
    (verblunskyMeasure a).support.Infinite :=
  Polynomial.infinite_support_of_isCircleMonicOrthogonalSeq
    (Polynomial.isCircleMonicOrthogonalSeq_verblunskyMeasure ha)

end MeasureTheory

namespace Polynomial

/-- Canonical OPUC bridge: `opucPhi (verblunskyMeasure a) n = szegoPoly a n`. -/
theorem opucPhi_verblunskyMeasure {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ < 1) (n : ℕ) :
    opucPhi (MeasureTheory.verblunskyMeasure a) n = szegoPoly a n :=
  (congrFun (eq_opucPhi_of_isCircleMonicOrthogonalSeq
    (isCircleMonicOrthogonalSeq_verblunskyMeasure ha)) n).symm

/-- Canonical reversed-OPUC bridge: `opucPhiStar (verblunskyMeasure a) n = szegoReversePoly a n`. -/
theorem opucPhiStar_verblunskyMeasure {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ < 1) (n : ℕ) :
    opucPhiStar (MeasureTheory.verblunskyMeasure a) n = szegoReversePoly a n := by
  rw [opucPhiStar_def, opucPhi_verblunskyMeasure ha, szegoReversePoly_def,
    szegoReverse_eq_circleStar]

/-- Recovering the Verblunsky coefficient sequence from `szegoPoly a` returns `a`. -/
@[simp, grind =] theorem verblunskyCoeffOfPoly_szegoPoly (a : ℕ → ℂ) (n : ℕ) :
    verblunskyCoeffOfPoly (szegoPoly a) n = a n := by
  rw [verblunskyCoeffOfPoly_def, neg_conj_eval_zero_szegoPoly_succ]

/-- Canonical Verblunsky-coefficient bridge: `opucGamma (verblunskyMeasure a) n = a n`. -/
theorem opucGamma_verblunskyMeasure {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ < 1) (n : ℕ) :
    opucGamma (MeasureTheory.verblunskyMeasure a) n = a n := by
  have hfun : opucPhi (MeasureTheory.verblunskyMeasure a) = szegoPoly a :=
    _root_.funext fun k ↦ opucPhi_verblunskyMeasure ha k
  rw [← verblunskyCoeffOfPoly_opucPhi, hfun, verblunskyCoeffOfPoly_szegoPoly]

/-- Canonical squared-norm bridge: `opucNormSq (verblunskyMeasure a) n = szegoRhoSq a n`. -/
theorem opucNormSq_verblunskyMeasure {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ < 1) (n : ℕ) :
    opucNormSq (MeasureTheory.verblunskyMeasure a) n = szegoRhoSq a n := by
  rw [opucNormSq_def, opucPhi_verblunskyMeasure ha,
    ← MeasureTheory.circlePolyNormSq_eq_re_circlePolyInner,
    MeasureTheory.circlePolyNormSq_verblunskyMeasure ha n]

end Polynomial

namespace MeasureTheory

/-- Canonical Bernstein–Szegő bridge:
`MeasureTheory.bernsteinSzegoMeasure (verblunskyMeasure a) N = verblunskyApproxMeasure a N`. -/
theorem bernsteinSzegoMeasure_verblunskyMeasure {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ < 1) (N : ℕ) :
    bernsteinSzegoMeasure (verblunskyMeasure a) N = verblunskyApproxMeasure a N := by
  have hsupp := infinite_support_verblunskyMeasure ha
  have hcont₁ :
      ContinuousOn (bernsteinSzegoDensity (verblunskyMeasure a) N) (sphere (0 : ℂ) 1) := by
    have hnormCont : Continuous
        (fun z : ℂ ↦ ‖(Polynomial.opucOrthonormal (verblunskyMeasure a) N).eval z‖ ^ 2) :=
      (Polynomial.opucOrthonormal (verblunskyMeasure a) N).continuous.norm.pow 2
    refine hnormCont.continuousOn.inv₀ fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)
    exact Polynomial.opucOrthonormal_eval_ne_zero_of_one_le_norm hsupp N
      (by rw [mem_sphere_zero_iff_norm.mp hz])
  have hnn₁ : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ bernsteinSzegoDensity (verblunskyMeasure a) N z :=
    fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have hcont₂ : ContinuousOn (verblunskyApproxDensity a N) (sphere (0 : ℂ) 1) :=
    (continuousOn_verblunskyApproxDensity fun k _ ↦ ha k).mono sphere_subset_closedBall
  have hnn₂ : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ verblunskyApproxDensity a N z :=
    fun z hz ↦ (verblunskyApproxDensity_pos_on_closedBall (fun k _ ↦ ha k)
      (mem_sphere_zero_iff_norm.mp hz).le).le
  have heq : ∀ z ∈ sphere (0 : ℂ) 1,
      bernsteinSzegoDensity (verblunskyMeasure a) N z = verblunskyApproxDensity a N z := by
    intro z hz
    have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    let zc : Circle := ⟨z, hz⟩
    have hns : 0 < szegoRhoSq a N := szegoRhoSq_pos fun k _ ↦ ha k
    have hnorm_rev : ‖(szegoPoly a N).eval z‖ =
        ‖(szegoReversePoly a N).eval z‖ := by
      rw [szegoReversePoly_def]
      exact (norm_eval_szegoReverse_circle
        (mem_degreeLE_szegoPoly a N) zc).symm
    have hsq : ‖(Polynomial.opucOrthonormal (verblunskyMeasure a) N).eval z‖ ^ 2 =
        (szegoRhoSq a N)⁻¹ * ‖(szegoReversePoly a N).eval z‖ ^ 2 := by
      rw [Polynomial.opucOrthonormal_def, Polynomial.opucPhi_verblunskyMeasure ha N,
        Polynomial.opucNormSq_verblunskyMeasure ha N, Polynomial.eval_mul, Polynomial.eval_C,
        norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt hns.le, hnorm_rev]
    rw [bernsteinSzegoDensity_def, verblunskyApproxDensity_def, hsq, mul_inv, inv_inv,
      div_eq_mul_inv, mul_comm]
  rw [bernsteinSzegoMeasure_def, verblunskyApproxMeasure_def,
    circleDensityMeasure_eq_withDensity hcont₁ hnn₁,
    circleDensityMeasure_eq_withDensity hcont₂ hnn₂]
  congr 1; funext z
  rw [heq (z : ℂ) (mem_sphere_zero_iff_norm.mpr z.norm_coe)]

/-- Uniqueness of `verblunskyMeasure a` among Borel probability measures on `Circle`. -/
theorem eq_verblunskyMeasure {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ < 1) {ν : Measure Circle}
    [IsProbabilityMeasure ν]
    (hν : Polynomial.IsCircleMonicOrthogonalSeq ν (szegoPoly a)) :
    ν = verblunskyMeasure a := by
  apply Measure.ext_of_forall_integral_circle_zpow_eq; intro k
  rw [← circleZMoment_def, ← circleZMoment_def,
    circleZMoment_eq_verblunskyApproxMeasure (fun j _ ↦ ha j) (hν.upTo k.natAbs) le_rfl,
    circleZMoment_verblunskyMeasure_eq_verblunskyApproxMeasure ha le_rfl]

/-- **Verblunsky's theorem:** existence and uniqueness of the probability measure on `Circle`
orthogonalizing `szegoPoly a` for any open-disk sequence `∀ n, ‖a n‖ < 1`. -/
theorem verblunsky_existsUnique {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ < 1) :
    ∃! μ : Measure Circle,
      IsProbabilityMeasure μ ∧
        Polynomial.IsCircleMonicOrthogonalSeq μ (szegoPoly a) :=
  ⟨verblunskyMeasure a,
    ⟨isProbabilityMeasure_verblunskyMeasure ha,
      Polynomial.isCircleMonicOrthogonalSeq_verblunskyMeasure ha⟩,
    fun ν ⟨hνprob, hνseq⟩ ↦ @eq_verblunskyMeasure a ha ν hνprob hνseq⟩

/-- Inverse Verblunsky reconstruction: every probability measure `μ` on `Circle` with infinite
support equals `verblunskyMeasure (Polynomial.opucGamma μ)`. -/
theorem verblunskyMeasure_opucGamma {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) :
    verblunskyMeasure (Polynomial.opucGamma μ) = μ := by
  refine (eq_verblunskyMeasure (Polynomial.norm_opucGamma_lt_one hsupp) ?_).symm
  have hseq : Polynomial.opucPhi μ = szegoPoly (Polynomial.opucGamma μ) :=
    _root_.funext (Polynomial.opucPhi_eq_szegoPoly hsupp)
  rw [← hseq]
  exact Polynomial.isCircleMonicOrthogonalSeq_opucPhi hsupp

private lemma eq_map_inv_of_forall_im_circleZMoment_eq_zero {ν : Measure Circle} [IsFiniteMeasure ν]
    (hreal : ∀ k : ℤ, (circleZMoment ν k).im = 0) :
    ν.map (Inv.inv : Circle → Circle) = ν := by
  have : IsFiniteMeasure (ν.map (Inv.inv : Circle → Circle)) :=
    Measure.isFiniteMeasure_map ν Inv.inv
  apply Measure.ext_of_forall_integral_circle_zpow_eq; intro k
  have hcont : Continuous fun z : Circle ↦ (z : ℂ) ^ k :=
    (continuous_subtypeVal.comp (continuous_zpow (G := Circle) k)).congr
      fun z ↦ Circle.coe_zpow z k
  rw [integral_map (continuous_inv (G := Circle)).aemeasurable hcont.aestronglyMeasurable]
  have heq : (fun z : Circle ↦ ((z⁻¹ : Circle) : ℂ) ^ k) = fun z : Circle ↦ (z : ℂ) ^ (-k) := by
    ext z; rw [Circle.coe_inv, inv_zpow, zpow_neg]
  rw [heq, ← circleZMoment_def, ← circleZMoment_def, circleZMoment_neg]
  exact Complex.conj_eq_iff_im.mpr (hreal k)

/-- For real parameters `a : ℕ → ℝ` in `(-1, 1)`, every integer moment of `verblunskyMeasure` is
real. -/
theorem im_circleZMoment_verblunskyMeasure_ofReal {a : ℕ → ℝ}
    (ha : ∀ n, -1 < a n ∧ a n < 1) (k : ℤ) :
    (circleZMoment (verblunskyMeasure fun n ↦ (a n : ℂ)) k).im = 0 := by
  have hac : ∀ n, ‖(a n : ℂ)‖ < 1 := fun n ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr (ha n)
  let ac : ℕ → ℂ := fun n ↦ (a n : ℂ)
  let N := k.natAbs
  rw [circleZMoment_verblunskyMeasure_eq_verblunskyApproxMeasure hac (le_rfl : k.natAbs ≤ N)]
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← circleZMoment_neg, circleZMoment_def, circleZMoment_def,
    integral_verblunskyApproxMeasure_eq_circleAverage (fun j _ ↦ hac j) (fun ζ ↦ ζ ^ (-k)),
    integral_verblunskyApproxMeasure_eq_circleAverage (fun j _ ↦ hac j) (fun ζ ↦ ζ ^ k),
    ← circleAverage_zero_one_congr_inv]
  refine circleAverage_congr_sphere fun z hz ↦ ?_
  let zc : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr (by simpa using hz)⟩
  have hinv_conj : z⁻¹ = starRingEnd ℂ z := Circle.coe_inv_eq_conj zc
  have hrev_inv :
      ‖(szegoReversePoly ac N).eval z⁻¹‖ =
        ‖(szegoReversePoly ac N).eval z‖ := by
    rw [hinv_conj, ← map_realSzegoReversePoly]
    have heval :
        ((realSzegoReversePoly a N).map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
          starRingEnd ℂ (((realSzegoReversePoly a N).map (algebraMap ℝ ℂ)).eval z) := by
      rw [Polynomial.eval_map, Polynomial.eval_map]
      induction (realSzegoReversePoly a N) using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial m r => simp [Complex.coe_algebraMap]
    rw [heval, RCLike.norm_conj]
  dsimp only [verblunskyApproxDensity]; rw [hrev_inv, inv_zpow, zpow_neg, inv_inv]

/-- For real parameters `a : ℕ → ℝ` in `(-1, 1)`, integer moments of `verblunskyMeasure` are
even. -/
theorem circleZMoment_neg_verblunskyMeasure_ofReal {a : ℕ → ℝ}
    (ha : ∀ n, -1 < a n ∧ a n < 1) (k : ℤ) :
    circleZMoment (verblunskyMeasure fun n ↦ (a n : ℂ)) (-k) =
      circleZMoment (verblunskyMeasure fun n ↦ (a n : ℂ)) k := by
  rw [circleZMoment_neg]
  exact Complex.conj_eq_iff_im.mpr (im_circleZMoment_verblunskyMeasure_ofReal ha k)

/-- For real parameters `a : ℕ → ℝ` in `(-1, 1)`, `verblunskyMeasure` is conjugation-invariant. -/
theorem map_inv_verblunskyMeasure_ofReal {a : ℕ → ℝ} (ha : ∀ n, -1 < a n ∧ a n < 1) :
    (verblunskyMeasure fun n ↦ (a n : ℂ)).map (Inv.inv : Circle → Circle) =
      verblunskyMeasure fun n ↦ (a n : ℂ) :=
  eq_map_inv_of_forall_im_circleZMoment_eq_zero (im_circleZMoment_verblunskyMeasure_ofReal ha)

/-- **Haar measure benchmark:** `verblunskyMeasure 0 = circleHaar`. -/
@[simp, grind =] theorem verblunskyMeasure_zero : verblunskyMeasure 0 = circleHaar := by
  symm; refine eq_verblunskyMeasure (fun _ ↦ by simp) ?_
  have hseq : szegoPoly 0 = fun n ↦ Polynomial.X ^ n := by
    funext n; exact szegoPoly_zero_seq n
  rw [hseq]; exact Polynomial.isCircleMonicOrthogonalSeq_X_pow_circleHaar

end MeasureTheory

namespace Polynomial

/-- Converse real-symmetry theorem: real integer moments imply real Verblunsky coefficients. -/
theorem im_verblunskyCoeffOfPoly_eq_zero {ν : Measure Circle} [IsFiniteMeasure ν] {Φ : ℕ → ℂ[X]}
    (hΦ : IsCircleMonicOrthogonalSeq ν Φ) (hreal : ∀ k : ℤ, (circleZMoment ν k).im = 0) (n : ℕ) :
    (verblunskyCoeffOfPoly Φ n).im = 0 := by
  have hmap_eq : ν.map (Inv.inv : Circle → Circle) = ν := by
    have : IsFiniteMeasure (ν.map (Inv.inv : Circle → Circle)) :=
      Measure.isFiniteMeasure_map ν Inv.inv
    apply Measure.ext_of_forall_integral_circle_zpow_eq; intro k
    rw [integral_map (continuous_inv (G := Circle)).aemeasurable
      ((continuous_subtypeVal.comp (continuous_zpow (G := Circle) k)).congr
        fun z ↦ Circle.coe_zpow z k).aestronglyMeasurable]
    have heq : (fun z : Circle ↦ ((z⁻¹ : Circle) : ℂ) ^ k) = fun z : Circle ↦ (z : ℂ) ^ (-k) := by
      ext z; rw [Circle.coe_inv, inv_zpow, zpow_neg]
    rw [heq, ← circleZMoment_def, ← circleZMoment_def, circleZMoment_neg]
    exact Complex.conj_eq_iff_im.mpr (hreal k)
  let Ψ : ℕ → ℂ[X] := fun m ↦ (Φ m).map (starRingEnd ℂ)
  have heval_Ψ : ∀ (P : ℂ[X]) (z : Circle),
      (P.map (starRingEnd ℂ)).eval (z : ℂ) = starRingEnd ℂ (P.eval ((z⁻¹ : Circle) : ℂ)) := by
    intro P z; rw [Circle.coe_inv_eq_conj]
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial m c => simp
  have hinner_Ψ : ∀ p q,
      circlePolyInner ν (Ψ p) (Ψ q) = starRingEnd ℂ (circlePolyInner ν (Φ p) (Φ q)) := by
    intro p q
    have h1 : starRingEnd ℂ (circlePolyInner ν (Φ p) (Φ q)) =
        ∫ z : Circle, starRingEnd ℂ
          ((Φ p).eval (z : ℂ) * starRingEnd ℂ ((Φ q).eval (z : ℂ))) ∂ν := by
      rw [circlePolyInner_def, integral_conj]
    rw [h1]; conv_rhs => rw [← hmap_eq]
    have hcont : Continuous fun z : Circle ↦
        starRingEnd ℂ ((Φ p).eval (z : ℂ) * starRingEnd ℂ ((Φ q).eval (z : ℂ))) :=
      Complex.continuous_conj.comp
        (((Φ p).continuous.comp continuous_subtypeVal).mul
          (Complex.continuous_conj.comp ((Φ q).continuous.comp continuous_subtypeVal)))
    rw [integral_map (continuous_inv (G := Circle)).aemeasurable hcont.aestronglyMeasurable,
      circlePolyInner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Ψ]; rw [heval_Ψ, heval_Ψ, map_mul, Complex.conj_conj]
  have hΨ_orth : IsCircleMonicOrthogonalSeq ν Ψ := by
    have hΦ' := isCircleMonicOrthogonalSeq_iff.mp hΦ
    rw [isCircleMonicOrthogonalSeq_iff]
    refine ⟨fun m ↦ (hΦ'.1 m).map (starRingEnd ℂ),
      fun m ↦ (degree_map_eq_of_injective (RingHom.injective _) (Φ m)).trans (hΦ'.2.1 m),
      fun m k hne ↦ by rw [hinner_Ψ k m, hΦ'.2.2.1 m k hne, map_zero], fun m ↦ ?_⟩
    have hc : (circlePolyNormSq ν (Ψ m) : ℂ) = (circlePolyNormSq ν (Φ m) : ℂ) := by
      rw [ofReal_circlePolyNormSq, hinner_Ψ m m, ← ofReal_circlePolyNormSq, Complex.conj_ofReal]
    rw [Complex.ofReal_injective hc]; exact hΦ'.2.2.2 m
  have hΨ_eq : Ψ = Φ := eq_of_isCircleMonicOrthogonalSeq hΨ_orth hΦ
  have hmap0 : (Ψ (n + 1)).eval 0 = starRingEnd ℂ ((Φ (n + 1)).eval 0) := by
    dsimp only [Ψ]; rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map]
  refine Complex.conj_eq_iff_im.mp ?_
  rw [conj_verblunskyCoeffOfPoly, verblunskyCoeffOfPoly_def, ← hmap0,
    congrArg (fun F ↦ (F (n + 1)).eval 0) hΨ_eq]

/-- **Haar measure characterization** via identically zero Verblunsky coefficients. -/
theorem eq_circleHaar_iff_verblunskyCoeffOfPoly {μ : Measure Circle}
    [IsProbabilityMeasure μ] {Ψ : ℕ → ℂ[X]} (hΨ : IsCircleMonicOrthogonalSeq μ Ψ) :
    μ = circleHaar ↔ ∀ n, verblunskyCoeffOfPoly Ψ n = 0 := by
  constructor
  · rintro rfl n
    rw [eq_of_isCircleMonicOrthogonalSeq hΨ isCircleMonicOrthogonalSeq_X_pow_circleHaar,
      verblunskyCoeffOfPoly_def, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero n),
      map_zero, neg_zero]
  · intro ha0
    have hfun : verblunskyCoeffOfPoly Ψ = 0 := _root_.funext fun n ↦ ha0 n
    have hΨ_eq : Ψ = szegoPoly 0 := _root_.funext fun n ↦ by
      rw [eq_szegoPoly_of_isCircleMonicOrthogonalSeq hΨ n, hfun]
    rw [hΨ_eq] at hΨ; rw [eq_verblunskyMeasure (fun _ ↦ by simp) hΨ, verblunskyMeasure_zero]

/-- If `X - C (conj a₀)` is orthogonal to `1` under a probability measure `μ`, then
`circleZMoment μ 1 = conj a₀` and `circlePolyNormSq μ (X - C (conj a₀)) = 1 - ‖a₀‖ ^ 2`. -/
theorem circlePolyNormSq_X_sub_C_conj {μ : Measure Circle} [IsProbabilityMeasure μ] {a₀ : ℂ}
    (horth : circlePolyInner μ (X - C (starRingEnd ℂ a₀)) 1 = 0) :
    circleZMoment μ 1 = starRingEnd ℂ a₀ ∧
      circlePolyNormSq μ (X - C (starRingEnd ℂ a₀)) = 1 - ‖a₀‖ ^ 2 := by
  have hX1 : circlePolyInner μ X 1 = circleZMoment μ 1 := by simpa using circlePolyInner_X_pow μ 1 0
  have hc : C (starRingEnd ℂ a₀) = C (starRingEnd ℂ a₀) * 1 := (mul_one _).symm
  have hm1 : circleZMoment μ 1 = starRingEnd ℂ a₀ := by
    have h2 : circlePolyInner μ (C (starRingEnd ℂ a₀)) 1 = starRingEnd ℂ a₀ := by
      rw [hc, circlePolyInner_C_mul_left, ← ofReal_circlePolyNormSq, circlePolyNormSq_one,
        probReal_univ, Complex.ofReal_one, mul_one]
    rw [circlePolyInner_sub_left, hX1, h2] at horth; exact sub_eq_zero.mp horth
  refine ⟨hm1, Complex.ofReal_injective ?_⟩
  have hleft : circlePolyInner μ (X - C (starRingEnd ℂ a₀)) (C (starRingEnd ℂ a₀)) = 0 := by
    conv_lhs => arg 3; rw [hc]
    rw [circlePolyInner_C_mul_right, horth, mul_zero]
  have hXX : circlePolyInner μ X X = 1 := by simpa using circlePolyInner_X_pow μ 1 1
  have hCX : circlePolyInner μ (C (starRingEnd ℂ a₀)) X = starRingEnd ℂ a₀ * a₀ := by
    rw [hc, circlePolyInner_C_mul_left, ← circlePolyInner_conj_symm μ X 1, hX1, hm1,
      Complex.conj_conj]
  rw [ofReal_circlePolyNormSq, circlePolyInner_sub_right, hleft, sub_zero, circlePolyInner_sub_left,
    hXX, hCX, mul_comm (starRingEnd ℂ a₀) a₀, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

/-- **First-coefficient necessity:** `‖a₀‖ ≤ 1`, and positive norm iff `‖a₀‖ < 1`. -/
theorem norm_le_one_of_circlePolyInner_X_sub_C_conj_eq_zero {μ : Measure Circle}
    [IsProbabilityMeasure μ] {a₀ : ℂ}
    (horth : circlePolyInner μ (X - C (starRingEnd ℂ a₀)) 1 = 0) :
    ‖a₀‖ ≤ 1 ∧ (0 < circlePolyNormSq μ (X - C (starRingEnd ℂ a₀)) ↔ ‖a₀‖ < 1) := by
  have hnorm := (circlePolyNormSq_X_sub_C_conj horth).2
  have hnonneg := circlePolyNormSq_nonneg μ (X - C (starRingEnd ℂ a₀))
  rw [hnorm] at hnonneg ⊢
  exact ⟨by nlinarith [norm_nonneg a₀],
    ⟨fun _ ↦ by nlinarith [norm_nonneg a₀], fun _ ↦ by nlinarith [norm_nonneg a₀]⟩⟩

/-- **Dirac boundary witness at `‖a₀‖ = 1`:** unique realization by `Measure.dirac ζ`. -/
theorem eq_dirac_iff_circlePolyInner_X_sub_eq_zero {μ : Measure Circle} [IsProbabilityMeasure μ]
    (ζ : Circle) :
    (circlePolyInner μ (X - C (ζ : ℂ)) 1 = 0 ↔ μ = Measure.dirac ζ) ∧
      circlePolyNormSq (Measure.dirac ζ) (X - C (ζ : ℂ)) = 0 := by
  refine ⟨⟨fun horth ↦ ?_, fun hμ ↦ ?_⟩, ?_⟩
  · have ha₀ : (ζ : ℂ) = starRingEnd ℂ (starRingEnd ℂ (ζ : ℂ)) := (Complex.conj_conj _).symm
    have hnorm0 : circlePolyNormSq μ (X - C (ζ : ℂ)) = 0 := by
      have hn := (circlePolyNormSq_X_sub_C_conj (ha₀ ▸ horth)).2
      rwa [← ha₀, RCLike.norm_conj, Circle.norm_coe, one_pow, sub_self] at hn
    rw [circlePolyNormSq_def] at hnorm0
    have hcont : Continuous fun z : Circle ↦ ‖(X - C (ζ : ℂ)).eval (z : ℂ)‖ ^ 2 :=
      (((X - C (ζ : ℂ)).continuous.comp continuous_subtypeVal).norm).pow 2
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hnorm0
    apply Measure.ext_of_forall_integral_circle_zpow_eq; intro k; rw [integral_dirac]
    have hcongr : (fun z : Circle ↦ (z : ℂ) ^ k) =ᵐ[μ] fun _ ↦ (ζ : ℂ) ^ k := by
      filter_upwards [hae] with z hz
      have hsub : (z : ℂ) - (ζ : ℂ) = 0 := by simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
      rw [sub_eq_zero.mp hsub]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  · subst hμ; rw [circlePolyInner_def, integral_dirac]; simp
  · rw [circlePolyNormSq_def, integral_dirac]; simp

end Polynomial
