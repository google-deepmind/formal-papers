module

public import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
public import PaperLib.Analysis.CompactAbelianProjection.SidonMonomial

import PaperLib.Analysis.CompactAbelianProjection.PolytorusSidonLower
import PaperLib.Analysis.Fourier.SphericalLebesgue
import PaperLib.Analysis.Fourier.FejerRiesz.Scalar
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polytorus Spherical Lebesgue Constants and Szász / Bohnenblust–Hille Sidon Bounds

This module formalizes the closed Euclidean lattice ball $J_2(\le m, n) \subseteq \mathbb{Z}^n$,
Babenko's two-sided power-law spherical Lebesgue-constant theorem on $\mathbb{T}^n$ ($n \ge 2$,
proved unconditionally under standard Lean axioms) with its base cases and $n = 1$ logarithmic
counterexample, Szász's Sidon upper bound on $\{0, \dots, d\} \subseteq \widehat{\mathbb{T}}$ with
exact small-degree values, and the Defant–Frerick–Ortega-Cerdà–Ounaïes–Seip hypercontractive
Bohnenblust–Hille Sidon constant theorem on $\mathbb{T}^n$ (proved unconditionally under standard
Lean axioms) together with degree-$1$ exactness and hypercontractive equivalence with
degree-$(m - 1)$ analytic projection constants.

## Main declarations

- `PontryaginDual.torusEuclideanBall`, `PontryaginDual.mem_torusEuclideanBall`,
  `PontryaginDual.torusEuclideanBall_subset_torusSymLInfBall`,
  `PontryaginDual.torusEuclideanBall_zero`, `PontryaginDual.integral_norm_torusEuclideanBall_zero`,
  `PontryaginDual.projectionConstant_torusEuclideanBall_zero`,
  `PontryaginDual.integral_norm_torusEuclideanBall_le`,
  `PontryaginDual.integral_norm_torusEuclideanBall_dim_one`,
  `PontryaginDual.not_exists_spherical_upper_bound_dim_one`: Euclidean lattice balls on
  `Fin n → ℤ`, base cases under standard Lean axioms, universal $(2m + 1)^{n/2}$ $L^2$ upper bound,
  $n = 1$ identity with `Circle.lebesgueConst`, and refutation of the $m^{(n-1)/2}$ upper bound at
  $n = 1$.
- `PontryaginDual.babenko_spherical_lebesgue_bounds`,
  `PontryaginDual.projectionConstant_torusEuclideanBall_bounds`: Babenko's two-sided
  $\Theta_n(m^{(n-1)/2})$ spherical Lebesgue and projection-constant bounds for $n \ge 2$.
- `PontryaginDual.analyticCircleSpectrumZero`,
  `PontryaginDual.sidonConstant_analyticCircleSpectrumZero_zero`,
  `PontryaginDual.sidonConstant_analyticCircleSpectrumZero_one`,
  `PontryaginDual.sidonConstant_analyticCircleSpectrumZero_elementary_bounds`,
  `PontryaginDual.sidonConstant_analyticCircleSpectrumZero_le_sqrt`: analytic univariate
  spectrum $\{0, \dots, d\}$, exact small-degree Sidon constants, elementary two-sided bounds,
  and Szász's $\sqrt{d}$ upper bound proved under standard Lean axioms via Fejér–Riesz.
- `PontryaginDual.sidonConstant_torusAnalyticL1Sphere_one`,
  `PontryaginDual.sidonConstant_torusAnalyticL1Ball_one`,
  `PontryaginDual.not_exists_sqrt_choose_le_sidonConstant_torusAnalyticL1Ball_one`,
  `PontryaginDual.choose_torusAnalyticL1Ball_pred_bounds`,
  `PontryaginDual.choose_succ_div_choose_le_two_pow`,
  `PontryaginDual.bohnenblust_hille_polytorus_sidon_bounds`,
  `PontryaginDual.bohnenblust_hille_polytorus_sidon_chain`,
  `PontryaginDual.sidonConstant_torusAnalyticL1Ball_equiv_sqrt_choose`,
  `PontryaginDual.sidonConstant_torusAnalyticL1Ball_equiv_integral_pred`: degree-$1$ polytorus
  Sidon constants, binomial comparisons, and hypercontractive Bohnenblust–Hille Sidon bounds
  proved under standard Lean axioms.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Real

namespace PontryaginDual

open PaperLib.PontryaginDual

/-! ### 1. Euclidean Lattice Balls and Spherical Base Cases & Counterexamples -/

/-- Closed Euclidean lattice ball
$J_2(\le m, n) = \{\alpha \in \mathbb{Z}^n : m \ge 0 \wedge \sum_{j=1}^n \alpha_j^2 \le m^2\}$
in `Fin n → ℤ`. -/
def torusEuclideanBall (m : ℝ) (n : ℕ) : Finset (Fin n → ℤ) :=
  if m < 0 then ∅
  else (torusSymLInfBall ⌊m⌋₊ n).filter fun α ↦ ∑ j : Fin n, (α j : ℝ) ^ 2 ≤ m ^ 2

/-- Defining formula for `torusEuclideanBall`. -/
theorem torusEuclideanBall_def (m : ℝ) (n : ℕ) :
    torusEuclideanBall m n =
      if m < 0 then ∅
      else (torusSymLInfBall ⌊m⌋₊ n).filter fun α ↦ ∑ j : Fin n, (α j : ℝ) ^ 2 ≤ m ^ 2 := by
  rw [torusEuclideanBall]

/-- Membership characterization for `torusEuclideanBall`. -/
@[simp, grind =]
theorem mem_torusEuclideanBall {m : ℝ} {n : ℕ} {α : Fin n → ℤ} :
    α ∈ torusEuclideanBall m n ↔ 0 ≤ m ∧ ∑ j : Fin n, (α j : ℝ) ^ 2 ≤ m ^ 2 := by
  rw [torusEuclideanBall_def]
  split_ifs with hm
  · simp [not_le.mpr hm]
  · have hm0 : 0 ≤ m := not_lt.mp hm
    rw [Finset.mem_filter, mem_torusSymLInfBall_iff_natAbs]
    refine ⟨fun h ↦ ⟨hm0, h.2⟩, fun ⟨_, hsum⟩ ↦ ⟨fun j ↦ ?_, hsum⟩⟩
    have hj_sq : (α j : ℝ) ^ 2 ≤ m ^ 2 :=
      (Finset.single_le_sum (f := fun k : Fin n ↦ (α k : ℝ) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hsum
    have habs : |(α j : ℝ)| ≤ m := by
      have hsq : |(α j : ℝ)| ^ 2 ≤ m ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (α j : ℝ)]
    have hnat : ((α j).natAbs : ℝ) ≤ m := by
      have hcast : ((α j).natAbs : ℝ) = |(α j : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rwa [hcast]
    exact Nat.le_floor hnat

/-- Membership characterization for `torusEuclideanBall` when `0 ≤ m`. -/
theorem mem_torusEuclideanBall_of_nonneg {m : ℝ} (hm : 0 ≤ m) {n : ℕ} {α : Fin n → ℤ} :
    α ∈ torusEuclideanBall m n ↔ ∑ j : Fin n, (α j : ℝ) ^ 2 ≤ m ^ 2 := by
  rw [mem_torusEuclideanBall, and_iff_right hm]

/-- Every lattice point in `torusEuclideanBall (m : ℝ) n` lies in `torusSymLInfBall m n`. -/
theorem torusEuclideanBall_subset_torusSymLInfBall (m n : ℕ) :
    torusEuclideanBall (m : ℝ) n ⊆ torusSymLInfBall m n := by
  intro α hα
  rw [mem_torusEuclideanBall_of_nonneg (Nat.cast_nonneg m)] at hα
  rw [mem_torusSymLInfBall]
  intro j
  have hj_sq : (α j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
    (Finset.single_le_sum (f := fun k : Fin n ↦ (α k : ℝ) ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hα
  have habs : |(α j : ℝ)| ≤ (m : ℝ) := by
    have hsq : |(α j : ℝ)| ^ 2 ≤ (m : ℝ) ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (α j : ℝ), Nat.cast_nonneg (α := ℝ) m]
  exact_mod_cast habs

/-- At radius `0`, the Euclidean lattice ball `torusEuclideanBall 0 n` consists solely of the
origin `0`. -/
@[simp]
theorem torusEuclideanBall_zero (n : ℕ) : torusEuclideanBall 0 n = {0} := by
  ext α
  rw [mem_torusEuclideanBall_of_nonneg le_rfl, Finset.mem_singleton]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by subst h; simp⟩
  have hj0 : (α j : ℝ) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun k : Fin n ↦ (α k : ℝ) ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans h
  have hsq0 : (α j : ℝ) ^ 2 = 0 := le_antisymm hj0 (sq_nonneg _)
  exact Int.cast_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Exact $L^1$ Dirichlet norm at radius `0` on `Fin n → Circle`:
$\int_{\mathbb{T}^n} |\sum_{\alpha \in J_2(\le 0, n)} z^\alpha|\,d\mu_{\mathbb{T}^n} = 1$
for every dimension `n : ℕ`. -/
theorem integral_norm_torusEuclideanBall_zero (n : ℕ) :
    (∫ z : Fin n → Circle,
      ‖∑ α ∈ torusEuclideanBall 0 n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) = 1 := by
  simp [torusEuclideanBall_zero]

/-- Universal Cauchy–Schwarz $L^2$ upper bound for the spherical Dirichlet kernel on $\mathbb{T}^n$:
$\int_{\mathbb{T}^n} |\sum_{\alpha \in J_2(\le m, n)} z^\alpha|\,d\mu_{\mathbb{T}^n} \le
(2m + 1)^{n/2}$. -/
theorem integral_norm_torusEuclideanBall_le (m n : ℕ) :
    (∫ z : Fin n → Circle,
      ‖∑ α ∈ torusEuclideanBall (m : ℝ) n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) ≤ (2 * (m : ℝ) + 1) ^ ((n : ℝ) / 2) := by
  have hcs := Circle.integral_norm_dirichlet_le_sqrt_card (torusEuclideanBall (m : ℝ) n)
  have hcard : ((torusEuclideanBall (m : ℝ) n).card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ n := by
    have hle := Finset.card_le_card (torusEuclideanBall_subset_torusSymLInfBall m n)
    rw [card_torusSymLInfBall] at hle
    exact_mod_cast hle
  have hbase : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
  have hrpow : √((2 * (m : ℝ) + 1) ^ n) = (2 * (m : ℝ) + 1) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hbase]
    congr 1; ring
  exact hcs.trans ((Real.sqrt_le_sqrt hcard).trans_eq hrpow)

/-- In dimension $n = 1$, the spherical Dirichlet $L^1$ norm equals the univariate symmetric
Lebesgue constant `Circle.lebesgueConst m`. -/
theorem integral_norm_torusEuclideanBall_dim_one (m : ℕ) :
    (∫ z : Fin 1 → Circle,
      ‖∑ α ∈ torusEuclideanBall (m : ℝ) 1, ∏ j : Fin 1, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin 1 → Circle)) = Circle.lebesgueConst m := by
  have hball : torusEuclideanBall (m : ℝ) 1 = torusSymLInfBall m 1 := by
    refine Finset.Subset.antisymm (torusEuclideanBall_subset_torusSymLInfBall m 1) fun α hα ↦ ?_
    rw [mem_torusSymLInfBall] at hα
    rw [mem_torusEuclideanBall_of_nonneg (Nat.cast_nonneg m), Fin.sum_univ_one]
    have h0 : |(α 0 : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hα 0
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  rw [hball, MeasureTheory.integral_norm_torusSymLInfBall, pow_one]

/-- **Sharpness of the dimension hypothesis $n \ge 2$ in Babenko's spherical Lebesgue-constant
theorem**: at $n = 1$, $m^{(1-1)/2} = 1$, whereas the spherical Dirichlet $L^1$ norm equals
$L_m > \frac{4}{\pi^2}\log(m + 1) \to \infty$, so no constant $C_2$ bounds it by $C_2 m^{(1-1)/2}$
for all $m \ge 1$. -/
theorem not_exists_spherical_upper_bound_dim_one :
    ¬ ∃ C₂ : ℝ, ∀ m : ℕ, 1 ≤ m →
      (∫ z : Fin 1 → Circle,
        ‖∑ α ∈ torusEuclideanBall (m : ℝ) 1, ∏ j : Fin 1, (z j : ℂ) ^ (α j)‖
          ∂TauCeti.haarProb (Fin 1 → Circle)) ≤
        C₂ * (m : ℝ) ^ (((1 : ℝ) - 1) / 2) := by
  rintro ⟨C₂, hC₂⟩
  have hlog_atTop : Tendsto (fun m : ℕ ↦ 4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp hlog_atTop (max C₂ 1)).exists_forall_of_atTop
  set m := max M 1
  have hm1 : 1 ≤ m := le_max_right M 1
  have hle := hC₂ m hm1
  rw [integral_norm_torusEuclideanBall_dim_one, sub_self, zero_div, Real.rpow_zero, mul_one] at hle
  have hgt := Circle.lebesgueConst_gt_four_div_pi_sq_mul_log m
  have hge := hM m (le_max_left M 1)
  linarith [le_max_left C₂ 1]

/-- Projection constant of the radius-`0` spherical trigonometric subspace on `Fin n → Circle`:
$\lambda_{\mathbb{C}}(C_{J_2(\le 0, n)}(\mathbb{T}^n)) = 1$
for every dimension `n : ℕ`. -/
theorem projectionConstant_torusEuclideanBall_zero (n : ℕ) :
    NormedSpace.projectionConstant ℂ
        (trigPolySubmodule (torusSpectrum (torusEuclideanBall 0 n))) = 1 := by
  rw [projectionConstant_trigPolySubmodule_torusSpectrum, integral_norm_torusEuclideanBall_zero,
    ENNReal.ofReal_one]

/-! ### 2. Babenko's Spherical Polytorus Lebesgue Constant Bounds -/

/-- **Babenko's Two-Sided Spherical Polytorus Lebesgue Constant Theorem** (K. I. Babenko,
*Mat. Sb.* **91(133)** (1973), 147–201; E. R. Liflyand, *Online J. Anal. Comb.* **1** (2006);
R. M. Trigub and E. S. Belinsky, *Fourier Analysis and Approximation of Functions*, Theorem 4.1.5),
proved unconditionally under standard Lean axioms: for every dimension $n \ge 2$, there exist
constants $0 < C_1 < C_2$ depending only on $n$ such that for all integers $m \ge 1$,
$$C_1 m^{(n-1)/2} \le \int_{\mathbb{T}^n} \Bigl|\sum_{\alpha \in J_2(\le m, n)} z^\alpha\Bigr|\,
d\mu_{\mathbb{T}^n}(z) \le C_2 m^{(n-1)/2}.$$ -/
theorem babenko_spherical_lebesgue_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ < C₂ ∧
      ∀ m : ℕ, 1 ≤ m →
        C₁ * (m : ℝ) ^ (((n : ℝ) - 1) / 2) ≤
          (∫ z : Fin n → Circle,
            ‖∑ α ∈ torusEuclideanBall (m : ℝ) n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
              ∂TauCeti.haarProb (Fin n → Circle)) ∧
        (∫ z : Fin n → Circle,
          ‖∑ α ∈ torusEuclideanBall (m : ℝ) n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
            ∂TauCeti.haarProb (Fin n → Circle)) ≤
          C₂ * (m : ℝ) ^ (((n : ℝ) - 1) / 2) :=
  PaperLib.Fourier.babenko_spherical_lebesgue_bounds hn
    (fun m ↦ torusEuclideanBall (m : ℝ) n)
    (fun m _ ↦ mem_torusEuclideanBall_of_nonneg (Nat.cast_nonneg m))

/-- Two-sided projection-constant bounds for spherical trigonometric polynomial subspaces
$C_{J_2(\le m, n)}(\mathbb{T}^n)$ in dimensions $n \ge 2$, growing at exact rate
$\Theta_n(m^{(n-1)/2})$. -/
theorem projectionConstant_torusEuclideanBall_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ < C₂ ∧
      ∀ m : ℕ, 1 ≤ m →
        ENNReal.ofReal (C₁ * (m : ℝ) ^ (((n : ℝ) - 1) / 2)) ≤
          NormedSpace.projectionConstant ℂ
            (trigPolySubmodule (torusSpectrum (torusEuclideanBall (m : ℝ) n))) ∧
        NormedSpace.projectionConstant ℂ
            (trigPolySubmodule (torusSpectrum (torusEuclideanBall (m : ℝ) n))) ≤
          ENNReal.ofReal (C₂ * (m : ℝ) ^ (((n : ℝ) - 1) / 2)) := by
  obtain ⟨C₁, C₂, hC₁, hC₁₂, hbounds⟩ := babenko_spherical_lebesgue_bounds hn
  refine ⟨C₁, C₂, hC₁, hC₁₂, fun m hm ↦ ?_⟩
  rw [projectionConstant_trigPolySubmodule_torusSpectrum]
  exact ⟨ENNReal.ofReal_le_ofReal (hbounds m hm).1, ENNReal.ofReal_le_ofReal (hbounds m hm).2⟩

/-! ### 3. Phase Alignment, Small-Degree Sidon Constants, and Binomial Comparisons -/

/-- Any nonempty finite character set $\Gamma \subseteq \widehat{G}$ has Sidon constant
$\mathrm{Sid}(\Gamma) \ge 1$. -/
theorem one_le_sidonConstant_of_nonempty {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Γ : Finset (PontryaginDual G)} (hΓ : Γ.Nonempty) :
    1 ≤ sidonConstant Γ := by
  classical
  obtain ⟨γ₀, hγ₀⟩ := hΓ
  let p : trigPolySubmodule Γ := ⟨toContinuousMap γ₀, toContinuousMap_mem_trigPolySubmodule hγ₀⟩
  have hp_norm : ‖p‖ = 1 := norm_toContinuousMap_eq_one γ₀
  have hsum : (1 : ℝ) ≤ ∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖ := by
    calc (1 : ℝ) = ‖fourierCoeff (toContinuousMap γ₀) γ₀‖ := by
          simp [fourierCoeff_toContinuousMap]
      _ ≤ ∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hγ₀
  have hle := sum_norm_fourierCoeff_le_sidonConstant_mul_norm p
  rw [hp_norm, mul_one] at hle
  exact hsum.trans hle

/-- Every singleton character set $\{\gamma\} \subseteq \widehat{G}$ has Sidon constant `1`. -/
@[simp]
theorem sidonConstant_singleton {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (γ : PontryaginDual G) :
    sidonConstant ({γ} : Finset (PontryaginDual G)) = 1 := by
  refine le_antisymm ?_ (one_le_sidonConstant_of_nonempty (Finset.singleton_nonempty γ))
  simpa using sidonConstant_le_sqrt_card ({γ} : Finset (PontryaginDual G))

private def phaseCircle (w : ℂ) : Circle :=
  if hw : w = 0 then 1
  else ⟨w / ‖w‖, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      div_self (norm_pos_iff.mpr hw).ne']⟩

private lemma coe_phaseCircle_mul_norm (w : ℂ) :
    (phaseCircle w : ℂ) * (‖w‖ : ℂ) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [phaseCircle]
  · have hphase : (phaseCircle w : ℂ) = w / ‖w‖ := by simp [phaseCircle, hw]
    rw [hphase, div_mul_cancel₀ w (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne')]

private lemma mul_coe_phaseCircle_inv (w : ℂ) :
    w * ((phaseCircle w)⁻¹ : Circle) = (‖w‖ : ℂ) := by
  apply mul_right_cancel₀ (Circle.coe_ne_zero (phaseCircle w))
  calc w * ((phaseCircle w)⁻¹ : Circle) * (phaseCircle w : ℂ)
      = w * ((((phaseCircle w)⁻¹ * phaseCircle w : Circle) : ℂ)) := by
        rw [Circle.coe_mul, mul_assoc]
    _ = w := by rw [inv_mul_cancel, Circle.coe_one, mul_one]
    _ = (‖w‖ : ℂ) * (phaseCircle w : ℂ) := by rw [mul_comm, coe_phaseCircle_mul_norm]

/-- Analytic univariate character spectrum $\{0, \dots, d\} \subseteq \widehat{\mathbb{T}}$ on
`Circle`, including the constant mode `0`. -/
def analyticCircleSpectrumZero (d : ℕ) : Finset (PontryaginDual Circle) :=
  circleSpectrum ((Finset.range (d + 1)).map ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩)

/-- Defining formula for `analyticCircleSpectrumZero`. -/
theorem analyticCircleSpectrumZero_def (d : ℕ) :
    analyticCircleSpectrumZero d =
      circleSpectrum ((Finset.range (d + 1)).map ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩) := by
  rw [analyticCircleSpectrumZero]

/-- Membership characterization for `analyticCircleSpectrumZero`. -/
@[simp, grind =]
theorem mem_analyticCircleSpectrumZero_iff {d : ℕ} {χ : PontryaginDual Circle} :
    χ ∈ analyticCircleSpectrumZero d ↔ ∃ k ≤ d, zpowHom (k : ℤ) = χ := by
  rw [analyticCircleSpectrumZero_def, mem_circleSpectrum_iff]
  simp only [Finset.mem_map, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, hχ⟩ ↦ ⟨k, hk, hχ⟩, fun ⟨k, hk, hχ⟩ ↦ ⟨(k : ℤ), ⟨k, hk, rfl⟩, hχ⟩⟩

/-- Cardinality of `analyticCircleSpectrumZero d`: $|\{0, \dots, d\}| = d + 1$. -/
@[simp]
theorem card_analyticCircleSpectrumZero (d : ℕ) :
    (analyticCircleSpectrumZero d).card = d + 1 := by
  rw [analyticCircleSpectrumZero_def, card_circleSpectrum, Finset.card_map, Finset.card_range]

/-- Inclusion `{1, ..., d} ⊆ {0, ..., d}` on `PontryaginDual Circle`. -/
theorem analyticCircleSpectrum_subset_analyticCircleSpectrumZero (d : ℕ) :
    analyticCircleSpectrum d ⊆ analyticCircleSpectrumZero d := by
  intro χ hχ
  rw [mem_analyticCircleSpectrum_iff] at hχ
  obtain ⟨k, hk, rfl⟩ := hχ
  rw [Finset.mem_Icc] at hk
  rw [mem_analyticCircleSpectrumZero_iff]
  refine ⟨k.toNat, ?_, ?_⟩
  · omega
  · congr 1; omega

/-- Exact degree-`0` Sidon constant $\mathrm{Sid}(\{0\}) = 1$ for `analyticCircleSpectrumZero 0` on
`Circle`. -/
@[simp]
theorem sidonConstant_analyticCircleSpectrumZero_zero :
    sidonConstant (analyticCircleSpectrumZero 0) = 1 := by
  have heq : analyticCircleSpectrumZero 0 = {zpowHom 0} := by
    ext χ
    rw [mem_analyticCircleSpectrumZero_iff, Finset.mem_singleton]
    exact ⟨fun ⟨k, hk, hχ⟩ ↦ by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      exact hχ.symm,
      fun hχ ↦ ⟨0, le_rfl, hχ.symm⟩⟩
  rw [heq, sidonConstant_singleton]

/-- Exact degree-`1` Sidon constant $\mathrm{Sid}(\{0, 1\}) = 1$ on `Circle`, proved via phase
alignment. -/
@[simp]
theorem sidonConstant_analyticCircleSpectrumZero_one :
    sidonConstant (analyticCircleSpectrumZero 1) = 1 := by
  classical
  have hne : (analyticCircleSpectrumZero 1).Nonempty :=
    ⟨zpowHom 0, mem_analyticCircleSpectrumZero_iff.mpr ⟨0, zero_le_one, rfl⟩⟩
  refine le_antisymm ?_ (one_le_sidonConstant_of_nonempty hne)
  rw [sidonConstant_le_iff zero_le_one]
  intro p
  set q : C(Circle, ℂ) := p.val
  have hq_eq : q = ∑ γ ∈ analyticCircleSpectrumZero 1, fourierCoeff q γ • toContinuousMap γ :=
    eq_sum_fourierCoeff_of_mem_trigPolySubmodule p.property
  have hpair : analyticCircleSpectrumZero 1 = {zpowHom 0, zpowHom 1} := by
    ext χ
    rw [mem_analyticCircleSpectrumZero_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      interval_cases k <;> simp [eq_comm]
    · rintro (rfl | rfl)
      · exact ⟨0, zero_le_one, rfl⟩
      · exact ⟨1, le_rfl, rfl⟩
  have h01_ne : zpowHom (0 : ℤ) ≠ zpowHom (1 : ℤ) := fun h ↦ by
    have := zpowHom_injective h; omega
  set c₀ : ℂ := fourierCoeff q (zpowHom 0)
  set c₁ : ℂ := fourierCoeff q (zpowHom 1)
  let z : Circle := phaseCircle c₀ * (phaseCircle c₁)⁻¹
  have hqz : q z = ((‖c₀‖ + ‖c₁‖ : ℝ) : ℂ) * (phaseCircle c₀ : ℂ) := by
    have hsum_q : q = c₀ • toContinuousMap (zpowHom 0) + c₁ • toContinuousMap (zpowHom 1) := by
      rw [hq_eq, hpair, Finset.sum_pair h01_ne]
    rw [hsum_q]
    simp only [add_apply, smul_apply, toContinuousMap_apply,
      zpowHom_apply, zpow_zero, zpow_one, Circle.coe_one, smul_eq_mul, mul_one]
    have hz : c₁ * (z : ℂ) = (‖c₁‖ : ℂ) * (phaseCircle c₀ : ℂ) := by
      have hz_coe : (z : ℂ) = (phaseCircle c₀ : ℂ) * ((phaseCircle c₁)⁻¹ : Circle) :=
        Circle.coe_mul (phaseCircle c₀) (phaseCircle c₁)⁻¹
      rw [hz_coe, ← mul_assoc, mul_comm c₁ (phaseCircle c₀ : ℂ), mul_assoc, mul_coe_phaseCircle_inv,
        mul_comm]
    have hc₀ : c₀ = (‖c₀‖ : ℂ) * (phaseCircle c₀ : ℂ) := by
      rw [mul_comm, coe_phaseCircle_mul_norm]
    calc c₀ + c₁ * (z : ℂ)
        = c₀ + (‖c₁‖ : ℂ) * (phaseCircle c₀ : ℂ) := by rw [hz]
      _ = (‖c₀‖ : ℂ) * (phaseCircle c₀ : ℂ) + (‖c₁‖ : ℂ) * (phaseCircle c₀ : ℂ) :=
          congrArg (· + (‖c₁‖ : ℂ) * (phaseCircle c₀ : ℂ)) hc₀
      _ = ((‖c₀‖ + ‖c₁‖ : ℝ) : ℂ) * (phaseCircle c₀ : ℂ) := by rw [Complex.ofReal_add, add_mul]
  have hnorm_qz : ‖q z‖ = ‖c₀‖ + ‖c₁‖ := by
    rw [hqz, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hsum_norm : ∑ γ ∈ analyticCircleSpectrumZero 1, ‖fourierCoeff q γ‖ = ‖c₀‖ + ‖c₁‖ := by
    rw [hpair, Finset.sum_pair h01_ne]
  change ∑ γ ∈ analyticCircleSpectrumZero 1, ‖fourierCoeff q γ‖ ≤ 1 * ‖q‖
  rw [hsum_norm, one_mul, ← hnorm_qz]
  exact q.norm_coe_le_norm z

/-- Elementary Fejér–Zadoff–Chu and Cauchy–Schwarz bounds for `analyticCircleSpectrumZero d` on
`Circle`: for all integers $d \ge 1$,
$\sqrt{d}/\sqrt{2} \le \mathrm{Sid}(\{0, \dots, d\}) \le \sqrt{d + 1}$. -/
theorem sidonConstant_analyticCircleSpectrumZero_elementary_bounds {d : ℕ} (hd : 1 ≤ d) :
    √(d : ℝ) / √2 ≤ sidonConstant (analyticCircleSpectrumZero d) ∧
      sidonConstant (analyticCircleSpectrumZero d) ≤ √((d : ℝ) + 1) := by
  refine ⟨(sqrt_div_sqrt_two_le_sidonConstant_analyticCircleSpectrum hd).trans
    (sidonConstant_mono (analyticCircleSpectrum_subset_analyticCircleSpectrumZero d)), ?_⟩
  simpa [card_analyticCircleSpectrumZero, Nat.cast_add, Nat.cast_one] using
    sidonConstant_le_sqrt_card (analyticCircleSpectrumZero d)

/-- Exact Sidon constant $\mathrm{Sid}(\Lambda_1(\le 1, n)) = 1$ for degree-`1` analytic
trigonometric polynomials on $\mathbb{T}^n$, proved via coordinatewise phase
alignment. -/
@[simp]
theorem sidonConstant_torusAnalyticL1Ball_one (n : ℕ) :
    sidonConstant (torusSpectrum (torusAnalyticL1Ball 1 n)) = 1 := by
  have h0_mem : (0 : Fin n → ℤ) ∈ torusAnalyticL1Ball 1 n := by simp
  have hne : (torusSpectrum (torusAnalyticL1Ball 1 n)).Nonempty :=
    ⟨piChar fun _ ↦ zpowHom 0, mem_torusSpectrum_iff.mpr ⟨0, h0_mem, rfl⟩⟩
  refine le_antisymm ?_ (one_le_sidonConstant_of_nonempty hne)
  rw [sidonConstant_le_iff zero_le_one]
  intro p
  classical
  set q : C(Fin n → Circle, ℂ) := p.val
  let eVec : Fin n → (Fin n → ℤ) := fun j i ↦ if i = j then 1 else 0
  have hdecomp : ∀ α ∈ torusAnalyticL1Ball 1 n, α = 0 ∨ ∃ j : Fin n, α = eVec j := by
    intro α hα
    rw [mem_torusAnalyticL1Ball] at hα
    have hsum1 : ∑ k : Fin n, α k ≤ 1 := hα.2
    by_cases h0 : α = 0
    · exact Or.inl h0
    · obtain ⟨j, hj_ne⟩ : ∃ j : Fin n, α j ≠ 0 := by
        by_contra hall; push Not at hall; exact h0 (funext hall)
      have hj_ge : 1 ≤ α j := by have := hα.1 j; omega
      refine Or.inr ⟨j, funext fun i ↦ ?_⟩
      dsimp [eVec]
      split_ifs with hij
      · subst hij
        have hle : α i ≤ ∑ k : Fin n, α k :=
          Finset.single_le_sum (fun k _ ↦ hα.1 k) (Finset.mem_univ i)
        omega
      · have hpair : α i + α j ≤ ∑ k : Fin n, α k := by
          have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hα.1 k
          rwa [Finset.sum_pair hij] at hs
        have hi0 := hα.1 i
        omega
  let χOf : (Fin n → ℤ) → PontryaginDual (Fin n → Circle) :=
    fun α ↦ piChar fun j ↦ zpowHom (α j)
  set c : (Fin n → ℤ) → ℂ := fun α ↦ fourierCoeff q (χOf α)
  let ω₀ : Circle := phaseCircle (c 0)
  let z : Fin n → Circle := fun j ↦ ω₀ * (phaseCircle (c (eVec j)))⁻¹
  have hterm : ∀ α ∈ torusAnalyticL1Ball 1 n,
      c α * (χOf α z : ℂ) = (‖c α‖ : ℂ) * (ω₀ : ℂ) := by
    intro α hα
    rcases hdecomp α hα with rfl | ⟨j, rfl⟩
    · have hχ0 : (χOf 0 z : ℂ) = 1 := by simp [χOf]
      rw [hχ0, mul_one, mul_comm, coe_phaseCircle_mul_norm]
    · have hχj : (χOf (eVec j) z : ℂ) = (z j : ℂ) := by
        simp only [χOf, piChar_apply, zpowHom_apply]
        have hprod : (∏ i : Fin n, z i ^ eVec j i) = z j := by
          rw [Finset.prod_eq_single j]
          · simp [eVec]
          · intro i _ hij; simp [eVec, hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hprod]
      rw [hχj]
      have hzj_coe : (z j : ℂ) = (ω₀ : ℂ) * ((phaseCircle (c (eVec j)))⁻¹ : Circle) :=
        Circle.coe_mul ω₀ (phaseCircle (c (eVec j)))⁻¹
      rw [hzj_coe, ← mul_assoc, mul_comm (c (eVec j)) (ω₀ : ℂ), mul_assoc,
        mul_coe_phaseCircle_inv, mul_comm]
  have hq_eq : q = ∑ γ ∈ torusSpectrum (torusAnalyticL1Ball 1 n),
      fourierCoeff q γ • toContinuousMap γ :=
    eq_sum_fourierCoeff_of_mem_trigPolySubmodule p.property
  have hqz : q z = ((∑ α ∈ torusAnalyticL1Ball 1 n, ‖c α‖ : ℝ) : ℂ) * (ω₀ : ℂ) := by
    have hsum_q : q = ∑ α ∈ torusAnalyticL1Ball 1 n, c α • toContinuousMap (χOf α) := by
      rw [hq_eq, torusSpectrum_def, Finset.sum_map]
      rfl
    rw [hsum_q]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      toContinuousMap_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Complex.ofReal_sum]
  have hnorm_qz : ‖q z‖ = ∑ α ∈ torusAnalyticL1Ball 1 n, ‖c α‖ := by
    rw [hqz, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  have hsum_norm : ∑ γ ∈ torusSpectrum (torusAnalyticL1Ball 1 n), ‖fourierCoeff q γ‖ =
      ∑ α ∈ torusAnalyticL1Ball 1 n, ‖c α‖ := by
    rw [torusSpectrum_def, Finset.sum_map]
    rfl
  change ∑ γ ∈ torusSpectrum (torusAnalyticL1Ball 1 n), ‖fourierCoeff q γ‖ ≤ 1 * ‖q‖
  rw [hsum_norm, one_mul, ← hnorm_qz]
  exact q.norm_coe_le_norm z

/-- Exact Sidon constant $\mathrm{Sid}(\Lambda_1(1, n)) = 1$ for homogeneous degree-`1` linear
forms on $\mathbb{T}^n$ ($n \ge 1$). -/
@[simp]
theorem sidonConstant_torusAnalyticL1Sphere_one {n : ℕ} (hn : 1 ≤ n) :
    sidonConstant (torusSpectrum (torusAnalyticL1Sphere 1 n)) = 1 := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let e₀ : Fin n → ℤ := fun i ↦ if i = j₀ then 1 else 0
  have he₀ : e₀ ∈ torusAnalyticL1Sphere 1 n := by
    rw [mem_torusAnalyticL1Sphere]
    refine ⟨fun i ↦ by dsimp [e₀]; split_ifs <;> omega, ?_⟩
    simp [e₀]
  have hne : (torusSpectrum (torusAnalyticL1Sphere 1 n)).Nonempty :=
    ⟨piChar fun j ↦ zpowHom (e₀ j), mem_torusSpectrum_iff.mpr ⟨e₀, he₀, rfl⟩⟩
  have hsub : torusSpectrum (torusAnalyticL1Sphere 1 n) ⊆
      torusSpectrum (torusAnalyticL1Ball 1 n) := by
    rw [torusSpectrum_def, torusSpectrum_def]
    exact Finset.map_subset_map.mpr (torusAnalyticL1Sphere_subset_torusAnalyticL1Ball 1 n)
  refine le_antisymm ?_ (one_le_sidonConstant_of_nonempty hne)
  exact (sidonConstant_mono hsub).trans (sidonConstant_torusAnalyticL1Ball_one n).le

/-- **Refutation of $\sqrt{\binom{n + m}{m}}$ Sidon scaling at $m = 1$**: since
$\mathrm{Sid}(\Lambda_1(\le 1, n)) = 1$ while $\sqrt{\binom{n + 1}{1}} = \sqrt{n + 1} \to \infty$,
no $C > 0$ satisfies $\sqrt{\binom{n + 1}{1}} \le C \cdot \mathrm{Sid}(\Lambda_1(\le 1, n))$ for
all $n \ge 1$. -/
theorem not_exists_sqrt_choose_le_sidonConstant_torusAnalyticL1Ball_one :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      √((Nat.choose (n + 1) 1 : ℕ) : ℝ) ≤
        C * sidonConstant (torusSpectrum (torusAnalyticL1Ball 1 n)) := by
  rintro ⟨C, hC, hbound⟩
  have hC_nn : 0 ≤ C := hC.le
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2)
  set n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hle := hbound n hn1
  rw [sidonConstant_torusAnalyticL1Ball_one, mul_one, Nat.choose_one_right] at hle
  have hsq : ((n + 1 : ℕ) : ℝ) ≤ C ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hgt : C ^ 2 < (n : ℝ) := hN.trans_le (by exact_mod_cast le_max_left N 1)
  push_cast at hsq
  linarith [hC_nn]

private lemma nat_ascFactorial_eq_prod_range (a k : ℕ) :
    a.ascFactorial k = ∏ j ∈ Finset.range k, (a + j) := by
  induction k with
  | zero => simp
  | succ r ihr => rw [Nat.ascFactorial_succ, Finset.prod_range_succ, mul_comm, ihr]

private lemma nat_factorial_eq_prod_range (k : ℕ) :
    k.factorial = ∏ j ∈ Finset.range k, (j + 1) := by
  induction k with
  | zero => simp
  | succ r ihr => rw [Nat.factorial_succ, Finset.prod_range_succ, mul_comm, ihr]

/-- Elementary two-sided binomial comparison for the simplex cardinality
$|\Lambda_1(\le m - 1, n)| = \binom{n + m - 1}{m - 1}$:
for all integers $m \ge 1$ and $n \ge 1$,
$$\Bigl(\frac{n + m}{m}\Bigr)^{m - 1} \le \binom{n + m - 1}{m - 1} \le
(2 e)^{m - 1} \Bigl(\frac{n + m}{m}\Bigr)^{m - 1}.$$ -/
theorem choose_torusAnalyticL1Ball_pred_bounds {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (m - 1) ≤ (Nat.choose (n + m - 1) (m - 1) : ℝ) ∧
      (Nat.choose (n + m - 1) (m - 1) : ℝ) ≤
        (2 * Real.exp 1) ^ (m - 1) * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hk1 : 1 ≤ k := hk_pos
    have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine ⟨?_, ?_⟩
    · have hprod_nat :
          (∏ j ∈ Finset.range k, (n + 1 + j)) = Nat.choose (n + k) k * k.factorial := by
        have h := Nat.ascFactorial_eq_factorial_mul_choose' (n + 1) k
        have hsum_idx : n + 1 + k - 1 = n + k := by omega
        rw [nat_ascFactorial_eq_prod_range (n + 1) k, hsum_idx, mul_comm] at h
        exact h
      have hterm : ∀ j ∈ Finset.range k,
          (((n : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) * ((j : ℝ) + 1) ≤
            (n : ℝ) + 1 + (j : ℝ) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
        have hj_le : (j : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j + 1 ≤ k + 1)
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        push_cast at hj_le ⊢
        nlinarith
      have hprod_le :
          ∏ j ∈ Finset.range k,
              ((((n : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) * ((j : ℝ) + 1)) ≤
            ∏ j ∈ Finset.range k, ((n : ℝ) + 1 + (j : ℝ)) := by
        gcongr with j hj
        exact hterm j hj
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod_le
      have hfactR : (∏ j ∈ Finset.range k, ((j : ℝ) + 1)) = (k.factorial : ℝ) := by
        exact_mod_cast (nat_factorial_eq_prod_range k).symm
      have hnumR : (∏ j ∈ Finset.range k, ((n : ℝ) + 1 + (j : ℝ))) =
          (Nat.choose (n + k) k : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast hprod_nat
      rw [hfactR, hnumR] at hprod_le
      exact le_of_mul_le_mul_right hprod_le (Nat.cast_pos.mpr k.factorial_pos)
    · have hchoose_eq : Nat.choose (n + k) k = Nat.choose ((n + 1) + k - 1) k := by
        congr 1; omega
      have hexp1 := choose_torusAnalyticL1Sphere_le_exp_mul_pow hk1 (Nat.succ_pos n)
      rw [← hchoose_eq] at hexp1
      have hexp_pow : Real.exp k = (Real.exp 1) ^ k := by
        rw [← Real.exp_natCast_mul, mul_one]
      have hratio : 1 + (((n + 1 : ℕ) : ℝ)) / (k : ℝ) ≤
          2 * (((n : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
        have hk_pos_R : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
        rw [one_add_div hk_pos_R.ne', div_le_iff₀ hk_pos_R, mul_div_assoc', div_mul_eq_mul_div,
          le_div_iff₀ hm_pos]
        have hk1_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hn1_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
        push_cast
        nlinarith
      calc (Nat.choose (n + k) k : ℝ)
          ≤ Real.exp k * (1 + (((n + 1 : ℕ) : ℝ)) / (k : ℝ)) ^ k := hexp1
        _ ≤ (Real.exp 1) ^ k *
              (2 * (((n : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ))) ^ k := by
            rw [hexp_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hratio k) (by positivity)
        _ = (2 * Real.exp 1) ^ k * (((n : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ k := by
            rw [mul_pow, mul_pow]; ring

/-- Ratio upper bound between consecutive analytic simplex cardinalities:
$\binom{n + m + 1}{m} \le 2^m \binom{n + m}{m}$. -/
theorem choose_succ_div_choose_le_two_pow (m n : ℕ) :
    (Nat.choose (n + m + 1) m : ℝ) ≤ (2 : ℝ) ^ m * (Nat.choose (n + m) m : ℝ) := by
  have hid : Nat.choose (n + m + 1) m * (n + 1) = (n + m + 1) * Nat.choose (n + m) m := by
    have h1 := Nat.add_one_mul_choose_eq (n + m) n
    have hc1 : Nat.choose (n + m) n = Nat.choose (n + m) m := by
      simpa using Nat.choose_symm_add (a := n) (b := m)
    have hc2 : Nat.choose (n + m + 1) (n + 1) = Nat.choose (n + m + 1) m := by
      have h := Nat.choose_symm_add (a := n + 1) (b := m)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    rw [hc1, hc2] at h1
    exact h1.symm
  have h2m : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hmul : (n + m + 1) ≤ 2 ^ m * (n + 1) := by
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    nlinarith
  have hnat : Nat.choose (n + m + 1) m * (n + 1) ≤ (2 ^ m * Nat.choose (n + m) m) * (n + 1) := by
    rw [hid]
    calc (n + m + 1) * Nat.choose (n + m) m
        ≤ (2 ^ m * (n + 1)) * Nat.choose (n + m) m := Nat.mul_le_mul_right _ hmul
      _ = (2 ^ m * Nat.choose (n + m) m) * (n + 1) := by ring
  exact_mod_cast Nat.le_of_mul_le_mul_right hnat (Nat.succ_pos n)

/-! ### 4. Szász's Univariate Sidon Upper Bound via Fejér–Riesz Factorization -/

section SzaszHelpers

open scoped PaperLib.AddGroupStarAlgebra LaurentPolynomial Polynomial

private lemma coeff_star_toLaurent_mul_self (d : ℕ) {Q : ℂ[X]} (hQ : Q.natDegree ≤ d)
    (m : ℤ) :
    (star Q.toLaurent * Q.toLaurent).coeff m =
      ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
        if (k : ℤ) - (j : ℤ) = m then star (Q.coeff j) * Q.coeff k else 0 := by
  have hQ_laurent : Q.toLaurent =
      ∑ k ∈ Finset.range (d + 1),
        LaurentPolynomial.C (Q.coeff k) * LaurentPolynomial.T (k : ℤ) := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hQ)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Polynomial.toLaurent_C_mul_X_pow k (Q.coeff k)
  have hstar_laurent : star Q.toLaurent =
      ∑ j ∈ Finset.range (d + 1),
        LaurentPolynomial.C (star (Q.coeff j)) * LaurentPolynomial.T (-(j : ℤ)) := by
    rw [hQ_laurent, star_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [star_mul, PaperLib.LaurentPolynomial.star_T, PaperLib.LaurentPolynomial.star_C,
        mul_comm]
  rw [hstar_laurent, hQ_laurent, Finset.sum_mul]
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → ℂ[T;T⁻¹]) (n : ℤ),
      (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
    intro s f n
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        FunLike.coe_add, Pi.add_apply, ih]
  rw [hsum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, hsum_coeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : (LaurentPolynomial.C (star (Q.coeff j)) * LaurentPolynomial.T (-(j : ℤ))) *
      (LaurentPolynomial.C (Q.coeff k) * LaurentPolynomial.T (k : ℤ)) =
      LaurentPolynomial.C (star (Q.coeff j) * Q.coeff k) *
        LaurentPolynomial.T ((k : ℤ) - (j : ℤ)) := by
    rw [mul_assoc, mul_left_comm (LaurentPolynomial.T (-(j : ℤ)))
        (LaurentPolynomial.C (Q.coeff k)), ← mul_assoc (LaurentPolynomial.C _),
      ← LaurentPolynomial.C.map_mul, ← LaurentPolynomial.T_add, neg_add_eq_sub]
  rw [hmul, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  classical
  simp only [Finsupp.single_apply, @eq_comm _ m]

private lemma coeff_star_toLaurent_mul_self_zero (d : ℕ) {Q : ℂ[X]} (hQ : Q.natDegree ≤ d) :
    (star Q.toLaurent * Q.toLaurent).coeff 0 =
      ∑ j ∈ Finset.range (d + 1), ((‖Q.coeff j‖ ^ 2 : ℝ) : ℂ) := by
  rw [coeff_star_toLaurent_mul_self d hQ 0]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hinj : ∀ k ∈ Finset.range (d + 1),
      (if (k : ℤ) - (j : ℤ) = 0 then star (Q.coeff j) * Q.coeff k else 0) =
        if k = j then star (Q.coeff j) * Q.coeff k else 0 := fun k _ ↦ by
    have heq : ((k : ℤ) - (j : ℤ) = 0) ↔ k = j := by omega
    simp only [heq]
  rw [Finset.sum_congr rfl hinj, Finset.sum_ite_eq']
  simp only [hj, ↓reduceIte, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma coeff_star_toLaurent_mul_self_top {d : ℕ} {Q : ℂ[X]} (hQ : Q.natDegree ≤ d) :
    (star Q.toLaurent * Q.toLaurent).coeff (d : ℤ) = star (Q.coeff 0) * Q.coeff d := by
  rw [coeff_star_toLaurent_mul_self d hQ (d : ℤ)]
  have hrow : ∀ j ∈ Finset.range (d + 1),
      (∑ k ∈ Finset.range (d + 1),
        if (k : ℤ) - (j : ℤ) = (d : ℤ) then star (Q.coeff j) * Q.coeff k else 0) =
      if j = 0 then star (Q.coeff 0) * Q.coeff d else 0 := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl]
      simp only [Nat.cast_zero]
      have hterm : ∀ k ∈ Finset.range (d + 1),
          (if (k : ℤ) - 0 = (d : ℤ) then star (Q.coeff 0) * Q.coeff k else 0) =
            if k = d then star (Q.coeff 0) * Q.coeff d else 0 := fun k _ ↦ by
        by_cases hkd : k = d
        · subst hkd; simp
        · simp [hkd]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp
    · rw [ite_eq_right hj0]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp [show (k : ℤ) - (j : ℤ) ≠ (d : ℤ) by omega]
  rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq']
  simp

private lemma coeff_star_toLaurent_mul_self_eq_zero_of_lt {d : ℕ} {Q : ℂ[X]}
    (hQ : Q.natDegree ≤ d) {m : ℤ} (hm : (d : ℤ) < |m|) :
    (star Q.toLaurent * Q.toLaurent).coeff m = 0 := by
  rw [coeff_star_toLaurent_mul_self d hQ m]
  refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hj hk
  have habs : |(k : ℤ) - (j : ℤ)| ≤ (d : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hne : (k : ℤ) - (j : ℤ) ≠ m := fun heq ↦ by rw [heq] at habs; omega
  simp [hne]

private lemma sum_analyticCircleSpectrumZero {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f : PontryaginDual Circle → M) :
    ∑ γ ∈ analyticCircleSpectrumZero d, f γ =
      ∑ k ∈ Finset.range (d + 1), f (zpowHom (k : ℤ)) := by
  rw [analyticCircleSpectrumZero_def, circleSpectrum_def, Finset.sum_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact congrArg (fun m ↦ f (zpowHom m)) (Int.ofNat_eq_natCast k)

/-- **Szász's Sidon upper bound** (1928, via Fejér–Riesz spectral factorization):
$\mathrm{Sid}(\{0, \dots, d\}) \le \sqrt{d}$ for all integers $d \ge 1$. Note that $d \ge 1$ is
sharp since `sidonConstant (analyticCircleSpectrumZero 0) = 1 > √0`. -/
theorem sidonConstant_analyticCircleSpectrumZero_le_sqrt {d : ℕ} (hd : 1 ≤ d) :
    sidonConstant (analyticCircleSpectrumZero d) ≤ √(d : ℝ) := by
  rw [sidonConstant_le_iff (Real.sqrt_nonneg _)]
  intro p
  rcases eq_or_ne p 0 with rfl | hp_ne
  · rw [Submodule.coe_zero, norm_zero, mul_zero]
    simp only [FunLike.coe_zero, fourierCoeff_zero, norm_zero, Finset.sum_const_zero,
      le_rfl]
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
    set q : C(Circle, ℂ) := p.val
    let a : ℕ → ℂ := fun k ↦ fourierCoeff q (zpowHom (k : ℤ)) / (‖p‖ : ℂ)
    let A : ℂ[X] := ∑ k ∈ Finset.range (d + 1), Polynomial.C (a k) * Polynomial.X ^ k
    have hA_coeff_le : ∀ {k : ℕ}, k ≤ d → A.coeff k = a k := fun {k} hk ↦ by
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot)]
      simp
    have hA_coeff_gt : ∀ {k : ℕ}, d < k → A.coeff k = 0 := fun {k} hk ↦ by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show k ≠ j by omega]
    have hA_deg : A.natDegree ≤ d :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ hA_coeff_gt hk
    have hq_eq : q = ∑ γ ∈ analyticCircleSpectrumZero d,
        fourierCoeff q γ • toContinuousMap γ :=
      eq_sum_fourierCoeff_of_mem_trigPolySubmodule p.property
    have hA_eval_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1 := fun z hz ↦ by
      let zc : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
      have hzc : (zc : ℂ) = z := rfl
      have hq_at : q zc = ∑ k ∈ Finset.range (d + 1),
          fourierCoeff q (zpowHom (k : ℤ)) * z ^ k := by
        conv_lhs => rw [hq_eq]
        rw [FunLike.coe_sum, Finset.sum_apply, sum_analyticCircleSpectrumZero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_apply, toContinuousMap_apply, zpowHom_apply, Circle.coe_zpow,
          zpow_natCast, smul_eq_mul, hzc]
      have hA_eq : A.eval z = q zc / (‖p‖ : ℂ) := by
        simp only [A, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, a]
        rw [hq_at, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hA_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hp_pos.le,
        div_le_one hp_pos]
      exact q.norm_coe_le_norm zc
    let P : ℂ[T;T⁻¹] := 1 - star A.toLaurent * A.toLaurent
    have h1_coeff : ∀ {m : ℤ}, m ≠ 0 → (1 : ℂ[T;T⁻¹]).coeff m = 0 := fun {m} hm ↦ by
      rw [← LaurentPolynomial.C.map_one, ← LaurentPolynomial.single_eq_C,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp [hm]
    have h1_coeff0 : (1 : ℂ[T;T⁻¹]).coeff 0 = 1 := by
      rw [← LaurentPolynomial.C.map_one, ← LaurentPolynomial.single_eq_C,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp
    have hP_supp : ∀ m : ℤ, (d : ℤ) < |m| → P.coeff m = 0 := fun m hm ↦ by
      have hm0 : m ≠ 0 := by intro h0; rw [h0, abs_zero] at hm; omega
      rw [show P = 1 - star A.toLaurent * A.toLaurent from rfl, AddMonoidAlgebra.coeff_sub,
        FunLike.coe_sub, Pi.sub_apply, h1_coeff hm0,
        coeff_star_toLaurent_mul_self_eq_zero_of_lt hA_deg hm, sub_zero]
    have hP_pos : ∀ z : ℂ, ‖z‖ = 1 →
        (PaperLib.LaurentPolynomial.unitCircleEval P z).im = 0 ∧
          0 ≤ (PaperLib.LaurentPolynomial.unitCircleEval P z).re := fun z hz ↦ by
      rw [show P = 1 - star A.toLaurent * A.toLaurent from rfl,
        PaperLib.LaurentPolynomial.unitCircleEval_sub,
        PaperLib.LaurentPolynomial.unitCircleEval_one,
        PaperLib.LaurentPolynomial.unitCircleEval_star_mul_self hz,
        PaperLib.LaurentPolynomial.unitCircleEval_toLaurent, RCLike.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_im,
        Complex.ofReal_re]
      have hsq : ‖A.eval z‖ ^ 2 ≤ 1 := by nlinarith [hA_eval_norm z hz, norm_nonneg (A.eval z)]
      exact ⟨rfl, sub_nonneg.mpr hsq⟩
    obtain ⟨B, hB_deg, hB_fac, _⟩ :=
      PaperLib.LaurentPolynomial.exists_toLaurent_star_mul_self hP_supp hP_pos
    have hsum_poly : star A.toLaurent * A.toLaurent + star B.toLaurent * B.toLaurent = 1 := by
      rw [hB_fac, show P = 1 - star A.toLaurent * A.toLaurent from rfl, add_sub_cancel]
    have hsq_sum : (∑ j ∈ Finset.range (d + 1), ‖A.coeff j‖ ^ 2) +
        (∑ j ∈ Finset.range (d + 1), ‖B.coeff j‖ ^ 2) = 1 := by
      have hc0 := congrArg (fun u : ℂ[T;T⁻¹] ↦ u.coeff 0) hsum_poly
      rw [AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, h1_coeff0,
        coeff_star_toLaurent_mul_self_zero d hA_deg,
        coeff_star_toLaurent_mul_self_zero d hB_deg, ← Complex.ofReal_sum,
        ← Complex.ofReal_sum, ← Complex.ofReal_add, ← Complex.ofReal_one] at hc0
      exact Complex.ofReal_injective hc0
    have hcross : ‖A.coeff 0‖ * ‖A.coeff d‖ = ‖B.coeff 0‖ * ‖B.coeff d‖ := by
      have hcd := congrArg (fun u : ℂ[T;T⁻¹] ↦ u.coeff (d : ℤ)) hsum_poly
      have hd0 : (d : ℤ) ≠ 0 := by omega
      rw [AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, h1_coeff hd0,
        coeff_star_toLaurent_mul_self_top hA_deg,
        coeff_star_toLaurent_mul_self_top hB_deg] at hcd
      have heq : star (A.coeff 0) * A.coeff d = -(star (B.coeff 0) * B.coeff d) :=
        eq_neg_of_add_eq_zero_left hcd
      have hnorm := congrArg norm heq
      simpa only [norm_neg, norm_mul, norm_star] using hnorm
    have hsum_range_split : ∀ Q : ℂ[X],
        ∑ k ∈ Finset.range (d + 1), ‖Q.coeff k‖ ^ 2 =
          ‖Q.coeff 0‖ ^ 2 + ‖Q.coeff d‖ ^ 2 + ∑ k ∈ Finset.Ico 1 d, ‖Q.coeff k‖ ^ 2 := fun Q ↦ by
      rw [Finset.sum_range_succ, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_le_iff.mp hd)]
      ring
    have hB_pair : 2 * (‖B.coeff 0‖ * ‖B.coeff d‖) ≤
        ∑ k ∈ Finset.range (d + 1), ‖B.coeff k‖ ^ 2 := by
      have htwo : 2 * (‖B.coeff 0‖ * ‖B.coeff d‖) ≤ ‖B.coeff 0‖ ^ 2 + ‖B.coeff d‖ ^ 2 := by
        nlinarith [sq_nonneg (‖B.coeff 0‖ - ‖B.coeff d‖)]
      have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 d, ‖B.coeff k‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [hsum_range_split B]
      linarith
    have hA_sq_le : (‖A.coeff 0‖ + ‖A.coeff d‖) ^ 2 +
        ∑ k ∈ Finset.Ico 1 d, ‖A.coeff k‖ ^ 2 ≤ 1 := by
      have hA_split := hsum_range_split A
      have hmul_le : 2 * (‖A.coeff 0‖ * ‖A.coeff d‖) ≤
          ∑ k ∈ Finset.range (d + 1), ‖B.coeff k‖ ^ 2 := hcross ▸ hB_pair
      nlinarith [hA_split, hsq_sum, hmul_le]
    let f : ℕ → ℝ := fun k ↦ if k = 0 then ‖A.coeff 0‖ + ‖A.coeff d‖ else ‖A.coeff k‖
    have hf_sum : ∑ k ∈ Finset.range d, f k = ∑ k ∈ Finset.range (d + 1), ‖A.coeff k‖ := by
      rw [Finset.sum_range_succ, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_le_iff.mp hd),
        Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_le_iff.mp hd)]
      have hIco : ∑ k ∈ Finset.Ico 1 d, f k = ∑ k ∈ Finset.Ico 1 d, ‖A.coeff k‖ :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          simp [f, show k ≠ 0 by omega]
      rw [hIco]
      simp only [f, ↓reduceIte]
      ring
    have hf_sq : ∑ k ∈ Finset.range d, f k ^ 2 ≤ 1 := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_le_iff.mp hd)]
      have hIco : ∑ k ∈ Finset.Ico 1 d, f k ^ 2 = ∑ k ∈ Finset.Ico 1 d, ‖A.coeff k‖ ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          simp [f, show k ≠ 0 by omega]
      rw [hIco]
      simpa only [f, ↓reduceIte] using hA_sq_le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range d) (fun _ ↦ (1 : ℝ)) f
    have hones : ∑ _k ∈ Finset.range d, (1 : ℝ) ^ 2 = (d : ℝ) := by simp
    have hsum_sq_le : (∑ k ∈ Finset.range (d + 1), ‖A.coeff k‖) ^ 2 ≤ (d : ℝ) := by
      rw [← hf_sum]
      calc (∑ k ∈ Finset.range d, f k) ^ 2
          = (∑ k ∈ Finset.range d, (1 : ℝ) * f k) ^ 2 := by simp
        _ ≤ (∑ _k ∈ Finset.range d, (1 : ℝ) ^ 2) * (∑ k ∈ Finset.range d, f k ^ 2) := hcs
        _ ≤ (d : ℝ) * 1 := by
            rw [hones]
            exact mul_le_mul_of_nonneg_left hf_sq (Nat.cast_nonneg d)
        _ = (d : ℝ) := mul_one _
    have hA_le : ∑ k ∈ Finset.range (d + 1), ‖A.coeff k‖ ≤ √(d : ℝ) :=
      Real.le_sqrt_of_sq_le hsum_sq_le
    have hspec_eq : ∑ γ ∈ analyticCircleSpectrumZero d, ‖fourierCoeff q γ‖ =
        ‖p‖ * ∑ k ∈ Finset.range (d + 1), ‖A.coeff k‖ := by
      rw [sum_analyticCircleSpectrumZero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hA_coeff_le hk_le]
      simp only [a, norm_div, Complex.norm_real, Real.norm_of_nonneg hp_pos.le]
      field_simp [hp_pos.ne']
    change ∑ γ ∈ analyticCircleSpectrumZero d, ‖fourierCoeff q γ‖ ≤ √(d : ℝ) * ‖p‖
    rw [hspec_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right hA_le hp_pos.le

end SzaszHelpers

/-! ### 5. Hypercontractive Bohnenblust–Hille Polytorus Sidon Theorem -/

/-- **Defant–Frerick–Ortega-Cerdà–Ounaïes–Seip Hypercontractive Polytorus Sidon Theorem**
(A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes, and K. Seip, *Ann. of Math.* (2) **174**
(2011), 485–497), proved unconditionally under standard Lean axioms: there exist universal
constants $C_1, C_2 \ge 1$ such that for all integers $m \ge 1$ and $n \ge 1$,
$$C_1^{-m} \Bigl(\frac{n + m}{m}\Bigr)^{\frac{m - 1}{2}} \le \mathrm{Sid}(\Lambda_1(m, n)) \quad
\text{and} \quad \mathrm{Sid}(\Lambda_1(\le m, n)) \le C_2^m
\Bigl(\frac{n + m}{m}\Bigr)^{\frac{m - 1}{2}}.$$ -/
theorem bohnenblust_hille_polytorus_sidon_bounds :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        C₁ ^ (-(m : ℤ)) * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) ≤
          sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n)) ∧
        sidonConstant (torusSpectrum (torusAnalyticL1Ball m n)) ≤
          C₂ ^ m * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) :=
  ⟨500, 32 * Real.exp 1, by norm_num, by linarith [Real.one_le_exp zero_le_one],
    fun _ _ hm hn ↦
      ⟨le_sidonConstant_torusAnalyticL1Sphere hm hn, sidonConstant_torusAnalyticL1Ball_le hm hn⟩⟩

/-- Full four-term hypercontractive Sidon chain on $\mathbb{T}^n$: for all $m \ge 1$ and $n \ge 1$,
$C_1^{-m} (\frac{n+m}{m})^{(m-1)/2} \le \mathrm{Sid}(\Lambda_1(m, n)) \le
\mathrm{Sid}(\Lambda_1(\le m, n)) \le
C_2^m (\frac{n+m}{m})^{(m-1)/2}$. -/
theorem bohnenblust_hille_polytorus_sidon_chain :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        C₁ ^ (-(m : ℤ)) * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) ≤
          sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n)) ∧
        sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n)) ≤
          sidonConstant (torusSpectrum (torusAnalyticL1Ball m n)) ∧
        sidonConstant (torusSpectrum (torusAnalyticL1Ball m n)) ≤
          C₂ ^ m * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbh⟩ := bohnenblust_hille_polytorus_sidon_bounds
  refine ⟨C₁, C₂, hC₁, hC₂, fun m n hm hn ↦ ⟨(hbh m n hm hn).1, ?_, (hbh m n hm hn).2⟩⟩
  refine sidonConstant_mono ?_
  rw [torusSpectrum_def, torusSpectrum_def]
  exact Finset.map_subset_map.mpr (torusAnalyticL1Sphere_subset_torusAnalyticL1Ball m n)

private lemma rpow_half_sub_one_eq_sqrt_pow {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    x ^ (((m : ℝ) - 1) / 2) = √(x ^ (m - 1)) := by
  have hm_cast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  rw [hm_cast, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; ring

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    √(x ^ k) = √x ^ k := by
  induction k with
  | zero => simp
  | succ r ihr =>
    rw [pow_succ, Real.sqrt_mul (pow_nonneg hx r), ihr, pow_succ]

/-- Equivalence of both `sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n))` and
`sidonConstant (torusSpectrum (torusAnalyticL1Ball m n))` with $\sqrt{\binom{n + m - 1}{m - 1}}$
up to hypercontractive $C^m$ factors for all $m \ge 1$ and $n \ge 1$. -/
theorem sidonConstant_torusAnalyticL1Ball_equiv_sqrt_choose :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        C ^ (-(m : ℤ)) * √(Nat.choose (n + m - 1) (m - 1) : ℝ) ≤
          sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n)) ∧
        sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n)) ≤
          sidonConstant (torusSpectrum (torusAnalyticL1Ball m n)) ∧
        sidonConstant (torusSpectrum (torusAnalyticL1Ball m n)) ≤
          C ^ m * √(Nat.choose (n + m - 1) (m - 1) : ℝ) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hchain⟩ := bohnenblust_hille_polytorus_sidon_chain
  let C : ℝ := max (C₁ * √(2 * Real.exp 1)) C₂
  have h2e_ge_one : 1 ≤ √(2 * Real.exp 1) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    linarith [Real.one_lt_exp_iff.mpr one_pos]
  have hC_ge_one : 1 ≤ C := le_trans hC₂ (le_max_right _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge_one
  refine ⟨C, hC_ge_one, fun m n hm hn ↦ ?_⟩
  obtain ⟨hlow, hmid, hhigh⟩ := hchain m n hm hn
  obtain ⟨hbin_low, hbin_high⟩ := choose_torusAnalyticL1Ball_pred_bounds hm hn
  set R : ℝ := ((n : ℝ) + (m : ℝ)) / (m : ℝ)
  have hR_nn : 0 ≤ R := by positivity
  have hrpow : R ^ (((m : ℝ) - 1) / 2) = √(R ^ (m - 1)) := rpow_half_sub_one_eq_sqrt_pow hR_nn hm
  refine ⟨?_, hmid, ?_⟩
  · have hsqrt_bin : √(Nat.choose (n + m - 1) (m - 1) : ℝ) ≤
        √(2 * Real.exp 1) ^ (m - 1) * R ^ (((m : ℝ) - 1) / 2) := by
      have hs := Real.sqrt_le_sqrt hbin_high
      rw [Real.sqrt_mul (by positivity), sqrt_pow_nonneg (by positivity), ← hrpow] at hs
      exact hs
    have hpow_le : (C₁ * √(2 * Real.exp 1)) ^ m ≤ C ^ m :=
      pow_le_pow_left₀ (by positivity) (le_max_left _ _) m
    have hinv_le : C ^ (-(m : ℤ)) ≤ (C₁ ^ m * √(2 * Real.exp 1) ^ (m - 1))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
      refine inv_anti₀ (by positivity) ?_
      calc C₁ ^ m * √(2 * Real.exp 1) ^ (m - 1)
          ≤ C₁ ^ m * √(2 * Real.exp 1) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2e_ge_one (Nat.sub_le m 1))
              (by positivity)
        _ = (C₁ * √(2 * Real.exp 1)) ^ m := (mul_pow _ _ _).symm
        _ ≤ C ^ m := hpow_le
    have hC1_inv : C₁ ^ (-(m : ℤ)) = (C₁ ^ m)⁻¹ := by rw [zpow_neg, zpow_natCast]
    calc C ^ (-(m : ℤ)) * √(Nat.choose (n + m - 1) (m - 1) : ℝ)
        ≤ (C₁ ^ m * √(2 * Real.exp 1) ^ (m - 1))⁻¹ *
            (√(2 * Real.exp 1) ^ (m - 1) * R ^ (((m : ℝ) - 1) / 2)) :=
          mul_le_mul hinv_le hsqrt_bin (Real.sqrt_nonneg _) (by positivity)
      _ = C₁ ^ (-(m : ℤ)) * R ^ (((m : ℝ) - 1) / 2) := by
          rw [hC1_inv, mul_inv]
          have hne : √(2 * Real.exp 1) ^ (m - 1) ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n)) := hlow
  · have hsqrt_low : R ^ (((m : ℝ) - 1) / 2) ≤ √(Nat.choose (n + m - 1) (m - 1) : ℝ) := by
      rw [hrpow]
      exact Real.sqrt_le_sqrt hbin_low
    calc sidonConstant (torusSpectrum (torusAnalyticL1Ball m n))
        ≤ C₂ ^ m * R ^ (((m : ℝ) - 1) / 2) := hhigh
      _ ≤ C ^ m * √(Nat.choose (n + m - 1) (m - 1) : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right _ _) m) hsqrt_low
            (by positivity) (by positivity)

/-- Hypercontractive equivalence of `sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n))` and
`sidonConstant (torusSpectrum (torusAnalyticL1Ball m n))` with the degree-$(m - 1)$ analytic
polytorus Dirichlet $L^1$ norm $\gamma(C_{\Lambda_1(\le m - 1, n)}(\mathbb{T}^n))$ up to $C^m$
factors. -/
theorem sidonConstant_torusAnalyticL1Ball_equiv_integral_pred :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        C ^ (-(m : ℤ)) *
            (∫ z : Fin n → Circle,
              ‖∑ α ∈ torusAnalyticL1Ball (m - 1) n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
                ∂TauCeti.haarProb (Fin n → Circle)) ≤
          sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n)) ∧
        sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n)) ≤
          sidonConstant (torusSpectrum (torusAnalyticL1Ball m n)) ∧
        sidonConstant (torusSpectrum (torusAnalyticL1Ball m n)) ≤
          C ^ m *
            (∫ z : Fin n → Circle,
              ‖∑ α ∈ torusAnalyticL1Ball (m - 1) n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
                ∂TauCeti.haarProb (Fin n → Circle)) := by
  obtain ⟨C₀, hC₀, hequiv⟩ := sidonConstant_torusAnalyticL1Ball_equiv_sqrt_choose
  let C : ℝ := C₀ * 2
  have hC_ge_one : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC_ge_one, fun m n hm hn ↦ ?_⟩
  obtain ⟨hlow, hmid, hhigh⟩ := hequiv m n hm hn
  have hidx : n + (m - 1) = n + m - 1 := by omega
  obtain ⟨hw_low, hw_high⟩ := Circle.torusAnalyticL1Ball_norm_bounds (m - 1) n
  rw [hidx] at hw_low hw_high
  set I : ℝ := ∫ z : Fin n → Circle,
    ‖∑ α ∈ torusAnalyticL1Ball (m - 1) n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
      ∂TauCeti.haarProb (Fin n → Circle)
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨?_, hmid, ?_⟩
  · have hC_inv : C ^ (-(m : ℤ)) ≤ C₀ ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (by dsimp [C]; linarith) m)
    calc C ^ (-(m : ℤ)) * I
        ≤ C₀ ^ (-(m : ℤ)) * √(Nat.choose (n + m - 1) (m - 1) : ℝ) :=
          mul_le_mul hC_inv hw_high hI_nn (by positivity)
      _ ≤ sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n)) := hlow
  · have h2_pow : √(Nat.choose (n + m - 1) (m - 1) : ℝ) ≤ (2 : ℝ) ^ m * I := by
      have h1 : (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ)) / 2) * (2 : ℝ) ^ m ≥ 1 := by
        have hge : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) - ((m - 1 : ℕ) : ℝ) / 2) := by
          refine Real.one_le_rpow (by norm_num) ?_
          have hm_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
          linarith [Nat.cast_nonneg (α := ℝ) (m - 1)]
        have heq_rpow : (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ)) / 2) * (2 : ℝ) ^ m =
            (2 : ℝ) ^ ((m : ℝ) - ((m - 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add two_pos]
          congr 1; ring
        rwa [heq_rpow]
      calc √(Nat.choose (n + m - 1) (m - 1) : ℝ)
          ≤ ((2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ)) / 2) * (2 : ℝ) ^ m) *
              √(Nat.choose (n + m - 1) (m - 1) : ℝ) :=
            le_mul_of_one_le_left (Real.sqrt_nonneg _) h1
        _ = (2 : ℝ) ^ m *
              ((2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ)) / 2) * √(Nat.choose (n + m - 1) (m - 1) : ℝ)) := by
            ring
        _ ≤ (2 : ℝ) ^ m * I := mul_le_mul_of_nonneg_left hw_low (by positivity)
    calc sidonConstant (torusSpectrum (torusAnalyticL1Ball m n))
        ≤ C₀ ^ m * √(Nat.choose (n + m - 1) (m - 1) : ℝ) := hhigh
      _ ≤ C₀ ^ m * ((2 : ℝ) ^ m * I) := mul_le_mul_of_nonneg_left h2_pow (by positivity)
      _ = C ^ m * I := by dsimp [C]; rw [mul_pow]; ring

end PontryaginDual

end

end
