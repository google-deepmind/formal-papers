module

public import PaperLib.Probability.RandomWalk.TiltedGenFun
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Discrete Fourier Inversion and Sublinear Local Limit Theorem on `ℕ`

This module develops discrete Fourier inversion on $\mathbb{N}$ and proves the uniform Gaussian
local limit theorem in the sublinear regime $k_n \to \infty$, $k_n / n \to 0$ for sums of i.i.d.
$\mathbb{N}$-valued random variables with law $\eta$ satisfying $\eta(\{0\}) > 0$ and
$\eta(\{1\}) > 0$:

- `ProbabilityTheory.natCharFun`, `ProbabilityTheory.natCharFun_def`: discrete characteristic
  function $\varphi_\nu(t) = \sum_{j=0}^\infty \nu(\{j\}) e^{ijt}$.
- `ProbabilityTheory.nat_prob_eq_fourier_integral`: discrete Fourier inversion on $\mathbb{N}$.
- `ProbabilityTheory.tendsto_uniform_iidWalk_prob_sub_gaussian`,
  `ProbabilityTheory.tendsto_sup_iidWalk_prob_sub_gaussian`: uniform Gaussian local limit theorem
  for $\mathbb{P}(\sum_{i < n - k_n} X_i = k_n + z)$ across all $z \ge -k_n$ in terms of a
  saddlepoint sequence $b_n \in (0, 1)$ solving $m_\eta(b_n) = k_n / (n - k_n)$.

## Main declarations

- `ProbabilityTheory.natCharFun`, `ProbabilityTheory.natCharFun_def`: discrete characteristic
  function on $\mathbb{N}$.
- `ProbabilityTheory.nat_prob_eq_fourier_integral`: discrete Fourier inversion formula on
  $\mathbb{N}$.
- `ProbabilityTheory.tendsto_uniform_iidWalk_prob_sub_gaussian`,
  `ProbabilityTheory.tendsto_sup_iidWalk_prob_sub_gaussian`: uniform Gaussian local limit theorem in
  the sublinear regime.

## References

* Vanessa Dan, *On the degree distribution of large tentacular Bienaymé-Galton-Watson trees*,
  arXiv:2607.14792 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Topology

/-! ### Discrete Fourier inversion on `ℕ` and local limit theorem -/

section FourierLocalLimit

/-- The discrete characteristic function $\varphi_\nu(t) = \sum_{j=0}^\infty \nu(\{j\}) e^{ijt}$
of a measure $\nu$ on $\mathbb{N}$. -/
def natCharFun (ν : Measure ℕ) (t : ℝ) : ℂ :=
  ∑' j : ℕ, (ν.real {j} : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))

/-- Definitional unfolding of `ProbabilityTheory.natCharFun`. -/
theorem natCharFun_def (ν : Measure ℕ) (t : ℝ) :
    natCharFun ν t =
      ∑' j : ℕ, (ν.real {j} : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) := by rfl

private lemma norm_cexp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_cexp_I_mul_nat (j : ℕ) (t : ℝ) :
    ‖Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma abs_sub_cube_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  have h1 : |x - y| ≤ x + y := by
    simpa [abs_of_nonneg hx, abs_of_nonneg hy] using abs_sub x y
  have h2 : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by nlinarith [sq_nonneg (x - y)]
  exact le_trans (pow_le_pow_left₀ (abs_nonneg _) h1 3) h2

private lemma abs_re_cexp_neg_I_mul (a u : ℝ) (z : ℂ) :
    |(Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) * z).re| ≤ ‖z‖ := by
  calc |(Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) * z).re|
      ≤ ‖Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) * z‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ := by
        rw [norm_mul, show -Complex.I * (a : ℂ) * (u : ℂ) = Complex.I * (((-a * u : ℝ) : ℂ)) by
          push_cast; ring, norm_cexp_I_mul_real, one_mul]

private lemma abs_re_gauss_fourier (a u : ℝ) :
    |(Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re| ≤
      Real.exp (-u ^ 2 / 2) := by
  calc |(Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re|
      ≤ ‖Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)‖ :=
        Complex.abs_re_le_norm _
    _ = Real.exp (-u ^ 2 / 2) := by rw [Complex.norm_exp]; congr 1; simp [sq]; ring

private lemma summable_probReal_fiber {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) :
    Summable (fun j : ℕ ↦ P.real {ω | Z ω = j}) := by
  refine summable_of_sum_le (c := 1) (fun _ ↦ measureReal_nonneg) fun s ↦ ?_
  calc ∑ j ∈ s, P.real {ω | Z ω = j}
      = P.real (⋃ j ∈ s, {ω | Z ω = j}) :=
        (measureReal_biUnion_finset (fun i _ j _ hij ↦
          Set.disjoint_left.mpr fun ω (h1 : Z ω = i) (h2 : Z ω = j) ↦ hij (h1.symm.trans h2))
          (fun j _ ↦ hZ (measurableSet_singleton j))).symm
    _ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := probReal_univ

/-- Discrete Fourier inversion on $\mathbb{N}$: for any measurable $\mathbb{N}$-valued random
variable $Z$ and any $s \in \mathbb{N}$,
$\mathbb{P}(Z = s) = \frac{1}{2\pi} \int_{-\pi}^{\pi}
\mathrm{Re}\bigl(e^{-ist} \sum_{j=0}^\infty \mathbb{P}(Z = j) e^{ijt}\bigr)\,dt$. -/
theorem nat_prob_eq_fourier_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) (s : ℕ) :
    P.real {ω | Z ω = s} =
      (1 / (2 * Real.pi)) *
        ∫ t in (-Real.pi)..Real.pi,
          (Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) *
            ∑' j : ℕ, (P.real {ω | Z ω = j} : ℂ) *
              Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))).re := by
  have hp_sum := summable_probReal_fiber P hZ
  have hseries_re : ∀ t : ℝ,
      (Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) *
        ∑' j : ℕ, (P.real {ω | Z ω = j} : ℂ) *
          Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))).re =
      ∑' j : ℕ, P.real {ω | Z ω = j} * Real.cos (((j : ℝ) - (s : ℝ)) * t) := by
    intro t
    have hcsum : Summable (fun j : ℕ ↦
        (P.real {ω | Z ω = j} : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))) :=
      Summable.of_norm_bounded hp_sum fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
          norm_cexp_I_mul_nat, mul_one]
    rw [← tsum_mul_left, Complex.re_tsum (hcsum.mul_left _)]
    congr 1; funext j
    have hexp : Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) *
        ((P.real {ω | Z ω = j} : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))) =
        (P.real {ω | Z ω = j} : ℂ) *
          Complex.exp (((((j : ℝ) - (s : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
    rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hseries_re]
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle_pi]
  have hF_int : ∀ j : ℕ,
      Integrable (fun t : ℝ ↦ P.real {ω | Z ω = j} * Real.cos (((j : ℝ) - (s : ℝ)) * t))
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun j ↦
    ((continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable (-Real.pi) Real.pi).1
  have hF_norm_sum : Summable (fun j : ℕ ↦
      ∫ t in Set.Ioc (-Real.pi) Real.pi,
        ‖P.real {ω | Z ω = j} * Real.cos (((j : ℝ) - (s : ℝ)) * t)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) (hp_sum.mul_right (2 * Real.pi))
    have hle : ∫ t in Set.Ioc (-Real.pi) Real.pi,
        ‖P.real {ω | Z ω = j} * Real.cos (((j : ℝ) - (s : ℝ)) * t)‖ ≤
        ∫ _ in Set.Ioc (-Real.pi) Real.pi, P.real {ω | Z ω = j} := by
      refine setIntegral_mono_on (hF_int j).norm (integrableOn_const (hs := by simp))
        measurableSet_Ioc fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_right measureReal_nonneg (Real.abs_cos_le_one _)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hle_pi, smul_eq_mul] at hle
    linarith
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have hint_eval : ∀ j : ℕ,
      (∫ t in Set.Ioc (-Real.pi) Real.pi,
        P.real {ω | Z ω = j} * Real.cos (((j : ℝ) - (s : ℝ)) * t)) =
      if j = s then P.real {ω | Z ω = s} * (2 * Real.pi) else 0 := by
    intro j; rw [← intervalIntegral.integral_of_le hle_pi, intervalIntegral.integral_const_mul]
    split_ifs with hjs
    · subst hjs; simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
        smul_eq_mul]; ring
    · set c : ℝ := (j : ℝ) - (s : ℝ)
      have hc : c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjs)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ Real.sin (c * t) / c) (f' := fun t : ℝ ↦ Real.cos (c * t))
        (fun t _ ↦ (((Real.hasDerivAt_sin (c * t)).comp t
          ((hasDerivAt_id t).const_mul c)).div_const c).congr_deriv (by field_simp [hc]))
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have hsin1 : Real.sin (c * Real.pi) = 0 := by
        rw [show c = (((j : ℤ) - (s : ℤ) : ℤ) : ℝ) by push_cast; rfl]
        exact Real.sin_int_mul_pi ((j : ℤ) - (s : ℤ))
      rw [mul_neg, Real.sin_neg, hsin1]; simp
  simp_rw [hint_eval]; rw [tsum_ite_eq]; field_simp [Real.pi_ne_zero]

private lemma tsum_charFun_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℕ} (hUV : IndepFun U V P)
    (hU : Measurable U) (hV : Measurable V) (t : ℝ) :
    (∑' j : ℕ, (P.real {ω | U ω + V ω = j} : ℂ) *
      Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))) =
    (∑' u : ℕ, (P.real {ω | U ω = u} : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (t : ℂ))) *
      (∑' v : ℕ, (P.real {ω | V ω = v} : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (t : ℂ))) := by
  have hU_sum := summable_probReal_fiber P hU
  have hV_sum := summable_probReal_fiber P hV
  have hU_csum : Summable (fun u : ℕ ↦
      ‖(P.real {ω | U ω = u} : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (t : ℂ))‖) := by
    refine hU_sum.congr fun u ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
      norm_cexp_I_mul_nat, mul_one]
  have hV_csum : Summable (fun v : ℕ ↦
      ‖(P.real {ω | V ω = v} : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (t : ℂ))‖) := by
    refine hV_sum.congr fun v ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
      norm_cexp_I_mul_nat, mul_one]
  rw [tsum_mul_tsum_of_summable_norm hU_csum hV_csum]
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦
      ((P.real {ω | U ω = p.1} : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ))) *
        ((P.real {ω | V ω = p.2} : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ) * (t : ℂ)))) :=
    Summable.of_norm_bounded (Summable.mul_of_nonneg hU_sum hV_sum
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)) fun p ↦ by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg,
          norm_cexp_I_mul_nat, norm_cexp_I_mul_nat, mul_one, mul_one]
  have hcomp := hprod_sum.comp_injective
    (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)).injective
  have hsig := hcomp.tsum_sigma' (fun j ↦ hcomp.sigma_factor j)
  dsimp only [Function.comp_apply] at hsig
  rw [← (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)).tsum_eq, hsig]
  congr 1; funext j
  rw [indepFun_prob_add_eq hUV hU.aemeasurable hV.aemeasurable j]; push_cast; rw [Finset.sum_mul]
  let e : Finset.range (j + 1) ≃ {p : ℕ × ℕ // p.1 + p.2 = j} :=
    { toFun := fun u ↦ ⟨(u.val, j - u.val), by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp u.property); omega⟩
      invFun := fun p ↦ ⟨p.val.1, Finset.mem_range.mpr (by have hp := p.property; omega)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (by
        have hp := p.property; dsimp at hp ⊢; omega)) }
  rw [← Equiv.tsum_eq e, tsum_fintype, ← Finset.sum_coe_sort (Finset.range (j + 1))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hjp : ((j : ℂ)) = (u.val : ℂ) + ((j - u.val : ℕ) : ℂ) := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp u.property)
    exact_mod_cast (by omega : j = u.val + (j - u.val))
  dsimp [e]; simp only [Equiv.sigmaFiberEquiv_apply]
  rw [hjp, mul_add, add_mul, Complex.exp_add]; ring

private lemma tsum_iidWalk_charFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℕ} [IsProbabilityMeasure ν] {X : ℕ → Ω → ℕ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) ν P) (m : ℕ) (t : ℝ) :
    (∑' j : ℕ, (P.real {ω | ∑ i ∈ Finset.range m, X i ω = j} : ℂ) *
      Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))) = natCharFun ν t ^ m := by
  have : IsProbabilityMeasure P := (hX_law 0).isProbabilityMeasure
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
    rw [tsum_eq_single 0]
    · simp [probReal_univ]
    · intro j hj; simp [show {ω : Ω | (0 : ℕ) = j} = ∅ by ext; simp [Ne.symm hj]]
  | succ m ih =>
    have hsum_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) :=
      Finset.measurable_sum (Finset.range m) fun i _ ↦ hX_meas i
    have hind : IndepFun (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) (X m) P := by
      convert hX_indep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hX_law i).aemeasurable)
        (Finset.notMem_range_self (n := m)) using 1; ext ω; simp
    have hfn :
        (fun j : ℕ ↦ (P.real {ω | ∑ i ∈ Finset.range (m + 1), X i ω = j} : ℂ) *
          Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))) =
        (fun j : ℕ ↦ (P.real {ω | (∑ i ∈ Finset.range m, X i ω) + X m ω = j} : ℂ) *
          Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))) := by
      funext j; congr 1
      exact congrArg (fun S : Set Ω ↦ (P.real S : ℂ)) (by ext ω; simp [Finset.sum_range_succ])
    rw [hfn, tsum_charFun_add_of_indepFun hind hsum_meas (hX_meas m) t, pow_succ, ih]
    congr 1; rw [natCharFun_def]; congr 1; funext v
    have hv := (hX_law m).measureReal_eq (measurableSet_singleton v)
    rw [show {x : ℕ | x = v} = {v} by ext; simp] at hv; rw [hv]

private lemma gaussian_fourier_re_eq (a : ℝ) :
    (1 / (2 * Real.pi)) *
      ∫ u : ℝ, (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-a ^ 2 / 2) := by
  have hfg := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (hb := by norm_num) (t := -(a : ℂ))
  have hint_eq : (fun u : ℝ ↦ Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)) =
      (fun u : ℝ ↦ Complex.exp (Complex.I * (-(a : ℂ)) * (u : ℂ)) *
        Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2)) := by
    funext u; rw [← Complex.exp_add]; congr 1; ring
  have hint_int :
      Integrable (fun u : ℝ ↦ Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)) :=
    Integrable.mono' (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)) (by fun_prop)
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
        have hre : (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2).re = -u ^ 2 / 2 := by
          simp [sq]; ring
        rw [hre]; ring_nf; rfl)
  have hint_int' : Integrable (fun u : ℝ ↦
      Complex.exp (Complex.I * (-(a : ℂ)) * (u : ℂ)) *
        Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2)) := hint_eq ▸ hint_int
  have hre_int := integral_re hint_int'
  simp only [RCLike.re_to_complex, hfg] at hre_int
  have hint_re_eq :
      (fun u : ℝ ↦ (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re) =
        fun u : ℝ ↦ (Complex.exp (Complex.I * (-(a : ℂ)) * (u : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2)).re :=
    funext fun u ↦ congrArg Complex.re (congrFun hint_eq u)
  rw [hint_re_eq, hre_int]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hcpow : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h2pi_pos.le, Real.sqrt_eq_rpow]
  have hexp_a :
      Complex.exp (-(-(a : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ))) = (Real.exp (-a ^ 2 / 2) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hcpow, hexp_a, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsq := Real.mul_self_sqrt h2pi_pos.le
  field_simp [h2pi_pos.ne', (Real.sqrt_pos.mpr h2pi_pos).ne']; nlinarith

private lemma norm_cexp_I_mul_sub_taylor (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ) + (x : ℂ) ^ 2 / 2‖ ≤
      |x| ^ 3 := by
  let g₂ : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) - 1
  let g₁ : ℝ → ℂ := fun s ↦ g₂ s - Complex.I * ((s * x : ℝ) : ℂ)
  let g₀ : ℝ → ℂ := fun s ↦ g₁ s + ((s * x : ℝ) : ℂ) ^ 2 / 2
  have hg₂_deriv : ∀ s : ℝ,
      HasDerivAt g₂ (Complex.I * (x : ℂ) * Complex.exp (Complex.I * ((s * x : ℝ) : ℂ))) s := by
    intro s
    have hinner :
        HasDerivAt (fun t : ℝ ↦ Complex.I * ((t * x : ℝ) : ℂ)) (Complex.I * (x : ℂ)) s := by
      simpa [mul_comm, mul_left_comm] using
        (((hasDerivAt_id s).mul_const x).ofReal_comp.const_mul Complex.I)
    exact (((Complex.hasDerivAt_exp (Complex.I * ((s * x : ℝ) : ℂ))).comp s hinner).sub_const
      (1 : ℂ)).congr_deriv (by ring)
  have hg₂_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g₂ s‖ ≤ |x| * s := fun s hs ↦ by
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hg₂_deriv t).hasDerivWithinAt)
      (fun t _ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_cexp_I_mul_real, mul_one])
      (Set.left_mem_Icc.mpr zero_le_one) hs
    simpa [g₂, Real.norm_of_nonneg hs.1] using hmv
  have hg₁_deriv : ∀ s : ℝ, HasDerivAt g₁ (Complex.I * (x : ℂ) * g₂ s) s := by
    intro s
    have hlin :
        HasDerivAt (fun t : ℝ ↦ Complex.I * ((t * x : ℝ) : ℂ)) (Complex.I * (x : ℂ)) s := by
      simpa [mul_comm, mul_left_comm] using
        (((hasDerivAt_id s).mul_const x).ofReal_comp.const_mul Complex.I)
    exact ((hg₂_deriv s).sub hlin).congr_deriv (by dsimp [g₂]; ring)
  have hg₁_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g₁ s‖ ≤ |x| ^ 2 * s := fun s hs ↦ by
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hg₁_deriv t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |x| * ‖g₂ t‖ ≤ |x| * (|x| * t) := by gcongr; exact hg₂_bound t ht
          _ ≤ |x| * (|x| * 1) := by gcongr; exact ht.2
          _ = |x| ^ 2 := by ring)
      (Set.left_mem_Icc.mpr zero_le_one) hs
    have h0 : g₁ 0 = 0 := by simp [g₁, g₂]
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg hs.1] at hmv
    exact hmv
  have hg₀_deriv : ∀ s : ℝ, HasDerivAt g₀ (Complex.I * (x : ℂ) * g₁ s) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ ↦ ((t * x : ℝ) : ℂ)) (x : ℂ) s := by
      simpa using ((hasDerivAt_id s).mul_const x).ofReal_comp
    have hquad : HasDerivAt (fun t : ℝ ↦ ((t * x : ℝ) : ℂ) ^ 2 / 2)
        ((x : ℂ) * ((s * x : ℝ) : ℂ)) s := by
      convert (h1.pow 2).div_const (2 : ℂ) using 1; ring
    refine ((hg₁_deriv s).add hquad).congr_deriv ?_
    dsimp [g₁, g₂]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hmv0 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hg₀_deriv t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |x| * ‖g₁ t‖ ≤ |x| * (|x| ^ 2 * t) := by gcongr; exact hg₁_bound t ht
        _ ≤ |x| * (|x| ^ 2 * 1) := by gcongr; exact ht.2
        _ = |x| ^ 3 := by ring)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h0 : g₀ 0 = 0 := by simp [g₀, g₁, g₂]
  rw [h0, sub_zero, sub_zero, norm_one, mul_one] at hmv0
  simpa [g₀, g₁, g₂] using hmv0

private lemma norm_pow_sub_pow_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (m : ℕ) :
    ‖z ^ m - w ^ m‖ ≤ (m : ℝ) * ‖z - w‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show z ^ (m + 1) - w ^ (m + 1) = z * (z ^ m - w ^ m) + (z - w) * w ^ m by ring]
    calc ‖z * (z ^ m - w ^ m) + (z - w) * w ^ m‖
        ≤ ‖z‖ * ‖z ^ m - w ^ m‖ + ‖z - w‖ * ‖w‖ ^ m := by
          simpa [norm_mul, norm_pow] using norm_add_le (z * (z ^ m - w ^ m)) ((z - w) * w ^ m)
      _ ≤ 1 * ((m : ℝ) * ‖z - w‖) + ‖z - w‖ * 1 ^ m := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) * ‖z - w‖ := by push_cast; ring

private lemma norm_natCharFun_le_one (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (t : ℝ) :
    ‖natCharFun (natTiltedMeasure η b) t‖ ≤ 1 := by
  have hp_sum : Summable (fun j : ℕ ↦ (natTiltedMeasure η b).real {j}) := by
    simpa using summable_natTiltedMeasure_pow_mul η h0 hb0 hb1 0
  calc ‖natCharFun (natTiltedMeasure η b) t‖
      ≤ ∑' j : ℕ, ‖((natTiltedMeasure η b).real {j} : ℂ) *
          Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))‖ :=
        norm_tsum_le_tsum_norm (hp_sum.congr fun j ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
            norm_cexp_I_mul_nat, mul_one])
    _ = ∑' j : ℕ, (natTiltedMeasure η b).real {j} := by
        congr 1; funext j
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
          norm_cexp_I_mul_nat, mul_one]
    _ = 1 := tsum_natTiltedMeasure_real_singleton η h0 hb0 hb1

private lemma centered_charFun_outer_bound (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    {δ t : ℝ} (hδ0 : 0 < δ) (hδt : δ ≤ |t|) (htpi : |t| ≤ Real.pi) :
    ‖natCharFun (natTiltedMeasure η b) t‖ ≤
      1 - 2 * (natTiltedMeasure η b).real {0} * (natTiltedMeasure η b).real {1} *
        Real.sin (δ / 2) ^ 2 := by
  set p := fun j : ℕ ↦ (natTiltedMeasure η b).real {j}
  have hp_nn : ∀ j : ℕ, 0 ≤ p j := fun _ ↦ measureReal_nonneg
  have hp_sum : Summable p := by simpa using summable_natTiltedMeasure_pow_mul η h0 hb0 hb1 0
  have hp_tot := tsum_natTiltedMeasure_real_singleton η h0 hb0 hb1
  have hcsum : Summable (fun j : ℕ ↦ (p j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))) :=
    Summable.of_norm_bounded hp_sum fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn j),
        norm_cexp_I_mul_nat, mul_one]
  have hcsum1 : Summable (fun m : ℕ ↦
      (p (m + 1) : ℂ) * Complex.exp (Complex.I * ((m + 1 : ℕ) : ℂ) * (t : ℂ))) :=
    hcsum.comp_injective (fun _ _ h ↦ Nat.succ.inj h)
  rw [natCharFun_def, hcsum.tsum_eq_zero_add, hcsum1.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_add, Nat.cast_one]
  have h1 := hp_sum.tsum_eq_zero_add
  have h2 := (hp_sum.comp_injective (add_left_injective 1)).tsum_eq_zero_add
  dsimp only [Function.comp_apply] at h2
  have htail_norm : ‖∑' m : ℕ, (p (m + 1 + 1) : ℂ) *
      Complex.exp (Complex.I * ((m + 1 + 1 : ℕ) : ℂ) * (t : ℂ))‖ ≤ 1 - p 0 - p 1 := by
    have htail_sum : Summable (fun m : ℕ ↦ p (m + 1 + 1)) :=
      (hp_sum.comp_injective (add_left_injective 1)).comp_injective (add_left_injective 1)
    calc ‖∑' m : ℕ, (p (m + 1 + 1) : ℂ) *
          Complex.exp (Complex.I * ((m + 1 + 1 : ℕ) : ℂ) * (t : ℂ))‖
        ≤ ∑' m : ℕ, ‖(p (m + 1 + 1) : ℂ) *
            Complex.exp (Complex.I * ((m + 1 + 1 : ℕ) : ℂ) * (t : ℂ))‖ :=
          norm_tsum_le_tsum_norm (htail_sum.congr fun m ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn _),
              norm_cexp_I_mul_nat, mul_one])
      _ = ∑' m : ℕ, p (m + 1 + 1) := by
          congr 1; funext m
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn _),
            norm_cexp_I_mul_nat, mul_one]
      _ = 1 - p 0 - p 1 := by linarith
  have h01_norm : ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ≤
      (p 0 + p 1) - 2 * p 0 * p 1 * Real.sin (δ / 2) ^ 2 := by
    set A := p 0 + p 1; set B := 4 * p 0 * p 1 * Real.sin (δ / 2) ^ 2
    have hA_nonneg : 0 ≤ A := add_nonneg measureReal_nonneg measureReal_nonneg
    have hA_le1 : A ≤ 1 := by
      have htail_nn : 0 ≤ ∑' m : ℕ, p (m + 1 + 1) := tsum_nonneg fun _ ↦ measureReal_nonneg
      linarith
    have hsin_le : Real.sin (δ / 2) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
      have hsin_δ_nn : 0 ≤ Real.sin (δ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rcases le_total 0 t with ht0 | ht0
      · have htabs : t ≤ Real.pi := by rwa [abs_of_nonneg ht0] at htpi
        have hδt' : δ ≤ t := by rwa [abs_of_nonneg ht0] at hδt
        have h1 : Real.sin (δ / 2) ≤ Real.sin (t / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        have hnn : 0 ≤ Real.sin (t / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        nlinarith
      · have htabs : -t ≤ Real.pi := by rwa [abs_of_nonpos ht0] at htpi
        have hδt' : δ ≤ -t := by rwa [abs_of_nonpos ht0] at hδt
        have h1 : Real.sin (δ / 2) ≤ Real.sin (-t / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        have hneg : Real.sin (-t / 2) = -Real.sin (t / 2) := by
          rw [neg_div, Real.sin_neg]
        have hnn : 0 ≤ Real.sin (-t / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [hneg] at h1 hnn; nlinarith
    have hnormSq :
        ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 ≤ A ^ 2 - B := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
        mul_comm Complex.I, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.add_im,
        Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have hcos_half : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h2; linarith [Real.cos_sq_add_sin_sq (t / 2)]
      have hsq_id : (p 0 + p 1 * Real.cos t) * (p 0 + p 1 * Real.cos t) +
          (p 1 * Real.sin t) * (p 1 * Real.sin t) =
          A ^ 2 - 4 * p 0 * p 1 * Real.sin (t / 2) ^ 2 := by
        calc (p 0 + p 1 * Real.cos t) * (p 0 + p 1 * Real.cos t) +
              (p 1 * Real.sin t) * (p 1 * Real.sin t)
              = p 0 ^ 2 + 2 * p 0 * p 1 * Real.cos t +
                  p 1 ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
          _ = p 0 ^ 2 + 2 * p 0 * p 1 * (1 - 2 * Real.sin (t / 2) ^ 2) + p 1 ^ 2 * 1 := by
              rw [Real.cos_sq_add_sin_sq t, hcos_half]
          _ = A ^ 2 - 4 * p 0 * p 1 * Real.sin (t / 2) ^ 2 := by dsimp [A]; ring
      rw [hsq_id]; dsimp [B]
      have hp01 : 0 ≤ 4 * p 0 * p 1 := by positivity
      nlinarith
    have hB_nonneg : 0 ≤ B := by positivity
    have hB_le : B ≤ A ^ 2 := by
      have := sq_nonneg ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖; linarith
    have hBA : B ≤ 2 * A := by
      have hA2 : A ^ 2 ≤ A := by nlinarith
      linarith
    have hsq_cmp : A ^ 2 - B ≤ (A - B / 2) ^ 2 := by nlinarith [sq_nonneg B]
    have hnorm_le : ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ≤ A - B / 2 := by
      nlinarith [norm_nonneg ((p 0 : ℂ) + (p 1 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))]
    dsimp [A, B] at hnorm_le; linarith
  calc ‖(p 0 : ℂ) + ((p 1 : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
        ∑' m : ℕ, (p (m + 1 + 1) : ℂ) *
          Complex.exp (Complex.I * ((m + 1 + 1 : ℕ) : ℂ) * (t : ℂ)))‖
      = ‖((p 0 : ℂ) + (p 1 : ℂ) * Complex.exp (Complex.I * (t : ℂ))) +
          ∑' m : ℕ, (p (m + 1 + 1) : ℂ) *
            Complex.exp (Complex.I * ((m + 1 + 1 : ℕ) : ℂ) * (t : ℂ))‖ := by ring_nf
    _ ≤ ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ +
          ‖∑' m : ℕ, (p (m + 1 + 1) : ℂ) *
            Complex.exp (Complex.I * ((m + 1 + 1 : ℕ) : ℂ) * (t : ℂ))‖ := norm_add_le _ _
    _ ≤ ((p 0 + p 1) - 2 * p 0 * p 1 * Real.sin (δ / 2) ^ 2) + (1 - p 0 - p 1) :=
          add_le_add h01_norm htail_norm
    _ = 1 - 2 * p 0 * p 1 * Real.sin (δ / 2) ^ 2 := by ring

private lemma centered_charFun_middle_bound (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (t : ℝ) :
    ‖Complex.exp (-Complex.I * (natTiltLogDeriv η b : ℂ) * (t : ℂ)) *
        natCharFun (natTiltedMeasure η b) t -
      (1 - ((∑' j : ℕ, ((j : ℝ) - natTiltLogDeriv η b) ^ 2 *
        (natTiltedMeasure η b).real {j} : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤
      |t| ^ 3 *
        ∑' j : ℕ, |(j : ℝ) - natTiltLogDeriv η b| ^ 3 * (natTiltedMeasure η b).real {j} := by
  set p := fun j : ℕ ↦ (natTiltedMeasure η b).real {j}
  have hp_nn : ∀ j : ℕ, 0 ≤ p j := fun _ ↦ measureReal_nonneg
  set μ := natTiltLogDeriv η b
  set σ2 := ∑' j : ℕ, ((j : ℝ) - μ) ^ 2 * p j
  set ρ := ∑' j : ℕ, |(j : ℝ) - μ| ^ 3 * p j
  have hp_sum : Summable p := by simpa using summable_natTiltedMeasure_pow_mul η h0 hb0 hb1 0
  have h1_sum : Summable (fun j : ℕ ↦ (j : ℝ) * p j) := by
    simpa using summable_natTiltedMeasure_pow_mul η h0 hb0 hb1 1
  have h2_sum := summable_natTiltedMeasure_pow_mul η h0 hb0 hb1 2
  have h3_sum := summable_natTiltedMeasure_pow_mul η h0 hb0 hb1 3
  have hcent1_sum : Summable (fun j : ℕ ↦ ((j : ℝ) - μ) * p j) := by
    convert h1_sum.sub (hp_sum.mul_left μ) using 1; ext j; ring
  have hcent2_sum : Summable (fun j : ℕ ↦ ((j : ℝ) - μ) ^ 2 * p j) := by
    convert h2_sum.add ((h1_sum.mul_left (-2 * μ)).add (hp_sum.mul_left (μ ^ 2))) using 1
    ext j; ring
  have hcent3_sum : Summable (fun j : ℕ ↦ |(j : ℝ) - μ| ^ 3 * p j) := by
    have hm_nn := natTiltLogDeriv_nonneg η h0 hb0 hb1
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((h3_sum.add (hp_sum.mul_left (μ ^ 3))).mul_left 4)
    have := mul_le_mul_of_nonneg_right (abs_sub_cube_le (Nat.cast_nonneg j) hm_nn)
      (measureReal_nonneg (μ := natTiltedMeasure η b) (s := {j}))
    linarith
  have hsum0 : ∑' j : ℕ, p j = 1 := tsum_natTiltedMeasure_real_singleton η h0 hb0 hb1
  have hsum1 : ∑' j : ℕ, ((j : ℝ) - μ) * p j = 0 := by
    rw [show (fun j : ℕ ↦ ((j : ℝ) - μ) * p j) = (fun j : ℕ ↦ (j : ℝ) * p j - μ * p j) by
        ext j; ring,
      h1_sum.tsum_sub (hp_sum.mul_left μ), tsum_mul_left, tsum_natTiltedMeasure_mean η h0 hb0 hb1,
      hsum0]; ring
  have hcsum1 : Summable (fun j : ℕ ↦
      (p j : ℂ) * Complex.exp (Complex.I * (((j : ℝ) - μ) * t : ℝ))) :=
    Summable.of_norm_bounded hp_sum fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn j),
        norm_cexp_I_mul_real, mul_one]
  have ha : Summable (fun j : ℕ ↦ (p j : ℂ)) := Complex.ofRealCLM.summable hp_sum
  have hb_s :
      Summable (fun j : ℕ ↦ (((((j : ℝ) - μ) * p j : ℝ) : ℂ) * (Complex.I * (t : ℂ)))) :=
    (Complex.ofRealCLM.summable hcent1_sum).mul_right _
  have hc_s :
      Summable (fun j : ℕ ↦ (((((j : ℝ) - μ) ^ 2 * p j : ℝ) : ℂ) * ((t : ℂ) ^ 2 / 2))) :=
    (Complex.ofRealCLM.summable hcent2_sum).mul_right _
  have hcsum2 : Summable (fun j : ℕ ↦
      (p j : ℂ) * (1 + Complex.I * (((j : ℝ) - μ) * t : ℝ) -
        ((((j : ℝ) - μ) * t : ℝ) : ℂ) ^ 2 / 2)) := by
    convert ha.add (hb_s.sub hc_s) using 1; funext j; push_cast; ring
  have hlhs_eq :
      Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) * natCharFun (natTiltedMeasure η b) t =
        ∑' j : ℕ, (p j : ℂ) * Complex.exp (Complex.I * (((j : ℝ) - μ) * t : ℝ)) := by
    rw [natCharFun_def, ← tsum_mul_left]
    congr 1; funext j; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hrhs_eq : (1 - (σ2 : ℂ) * (t : ℂ) ^ 2 / 2) =
      ∑' j : ℕ, (p j : ℂ) * (1 + Complex.I * (((j : ℝ) - μ) * t : ℝ) -
        ((((j : ℝ) - μ) * t : ℝ) : ℂ) ^ 2 / 2) := by
    have hsplit :
        (fun j : ℕ ↦ (p j : ℂ) * (1 + Complex.I * (((j : ℝ) - μ) * t : ℝ) -
          ((((j : ℝ) - μ) * t : ℝ) : ℂ) ^ 2 / 2)) =
        (fun j : ℕ ↦ (p j : ℂ) +
          (((((j : ℝ) - μ) * p j : ℝ) : ℂ) * (Complex.I * (t : ℂ)) -
            ((((j : ℝ) - μ) ^ 2 * p j : ℝ) : ℂ) * ((t : ℂ) ^ 2 / 2))) := by
      funext j; push_cast; ring
    rw [hsplit, ha.tsum_add (hb_s.sub hc_s), hb_s.tsum_sub hc_s, tsum_mul_right, tsum_mul_right,
      ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, hsum0, hsum1]
    dsimp only [σ2]; push_cast; ring
  rw [hlhs_eq, hrhs_eq, ← hcsum1.tsum_sub hcsum2]
  have hdom := hcent3_sum.mul_left (|t| ^ 3)
  have hterm : ∀ j : ℕ,
      ‖(p j : ℂ) * Complex.exp (Complex.I * (((j : ℝ) - μ) * t : ℝ)) -
        (p j : ℂ) * (1 + Complex.I * (((j : ℝ) - μ) * t : ℝ) -
          ((((j : ℝ) - μ) * t : ℝ) : ℂ) ^ 2 / 2)‖ ≤ |t| ^ 3 * (|(j : ℝ) - μ| ^ 3 * p j) := by
    intro j
    have hfac : (p j : ℂ) * Complex.exp (Complex.I * (((j : ℝ) - μ) * t : ℝ)) -
        (p j : ℂ) * (1 + Complex.I * (((j : ℝ) - μ) * t : ℝ) -
          ((((j : ℝ) - μ) * t : ℝ) : ℂ) ^ 2 / 2) =
        (p j : ℂ) * (Complex.exp (Complex.I * (((j : ℝ) - μ) * t : ℝ)) - 1 -
          Complex.I * (((j : ℝ) - μ) * t : ℝ) + ((((j : ℝ) - μ) * t : ℝ) : ℂ) ^ 2 / 2) := by ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    calc p j * ‖Complex.exp (Complex.I * (((j : ℝ) - μ) * t : ℝ)) - 1 -
          Complex.I * (((j : ℝ) - μ) * t : ℝ) + ((((j : ℝ) - μ) * t : ℝ) : ℂ) ^ 2 / 2‖
        ≤ p j * |((j : ℝ) - μ) * t| ^ 3 := by gcongr; exact norm_cexp_I_mul_sub_taylor _
      _ = |t| ^ 3 * (|(j : ℝ) - μ| ^ 3 * p j) := by rw [abs_mul]; ring
  calc ‖∑' j : ℕ, ((p j : ℂ) * Complex.exp (Complex.I * (((j : ℝ) - μ) * t : ℝ)) -
        (p j : ℂ) * (1 + Complex.I * (((j : ℝ) - μ) * t : ℝ) -
          ((((j : ℝ) - μ) * t : ℝ) : ℂ) ^ 2 / 2))‖
      ≤ ∑' j : ℕ, ‖(p j : ℂ) * Complex.exp (Complex.I * (((j : ℝ) - μ) * t : ℝ)) -
          (p j : ℂ) * (1 + Complex.I * (((j : ℝ) - μ) * t : ℝ) -
            ((((j : ℝ) - μ) * t : ℝ) : ℂ) ^ 2 / 2)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom)
    _ ≤ ∑' j : ℕ, |t| ^ 3 * (|(j : ℝ) - μ| ^ 3 * p j) :=
        Summable.tsum_le_tsum hterm
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom) hdom
    _ = |t| ^ 3 * ρ := tsum_mul_left

private lemma tendsto_indicator_tail_zero {ι : Type*} {l : Filter ι} [IsCountablyGenerated l]
    {S : ι → Set ℝ} (hS_meas : ∀ i, MeasurableSet (S i)) {g : ℝ → ℝ} (hg : Integrable g)
    (hg0 : ∀ u, 0 ≤ g u) (hS_ev : ∀ u, ∀ᶠ i in l, u ∉ S i) :
    Tendsto (fun i ↦ ∫ u in S i, g u) l (𝓝 0) := by
  classical
  have hrew : (fun i ↦ ∫ u in S i, g u) = (fun i ↦ ∫ u : ℝ, (S i).indicator g u) := by
    funext i; rw [integral_indicator (hS_meas i)]
  rw [hrew]
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (l := l)
      (F := fun i u ↦ (S i).indicator g u) (f := fun _ ↦ (0 : ℝ)) (bound := g)
      (Filter.Eventually.of_forall fun i ↦ hg.aestronglyMeasurable.indicator (hS_meas i))
      (Filter.Eventually.of_forall fun i ↦ Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ ↦ hg0 x) _),
          Set.indicator_apply]
        split_ifs <;> simp [hg0 u])
      hg
      (Filter.Eventually.of_forall fun u ↦ by
        rw [tendsto_nhds]; intro U hU h0U
        filter_upwards [hS_ev u] with i hi
        change (S i).indicator g u ∈ U
        rw [Set.indicator_of_notMem hi]; exact h0U)

private lemma measurable_natCharFun (ν : Measure ℕ) : Measurable (natCharFun ν) := by
  rw [show natCharFun ν = fun t : ℝ ↦
      ∑' j : ℕ, (ν.real {j} : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) by
    funext t; exact natCharFun_def ν t]
  exact Measurable.tsum fun j ↦ by fun_prop

private lemma tilted_charFun_inner_pt_bound (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1}) {k m : ℕ} (hk_pos : 0 < k) (hm_pos : 0 < m)
    {b C₃ A ε₁ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hC₃ : ∑' j : ℕ, |(j : ℝ) - natTiltLogDeriv η b| ^ 3 * (natTiltedMeasure η b).real {j} ≤
      C₃ * b)
    (hmb_hi : (m : ℝ) * b ≤ 2 * (η.real {0} / η.real {1}) * (k : ℝ))
    (hm_A : A ^ 2 / 2 < (m : ℝ))
    (herr1 : |(m : ℝ) * (b * deriv (natTiltLogDeriv η) b) / (k : ℝ) - 1| * (A ^ 2 / 2) < ε₁ / 3)
    (herr2 : (1 / (m : ℝ)) * (A ^ 4 / 4) < ε₁ / 3)
    (herr3 : (1 / Real.sqrt k) * ((C₃ * (2 * (η.real {0} / η.real {1}))) * A ^ 3) < ε₁ / 3)
    {u : ℝ} (hu : |u| ≤ A) :
    ‖(Complex.exp (-Complex.I * (natTiltLogDeriv η b : ℂ) * ((u / Real.sqrt k : ℝ) : ℂ)) *
        natCharFun (natTiltedMeasure η b) (u / Real.sqrt k)) ^ m -
      Complex.exp (-(u : ℂ) ^ 2 / 2)‖ < ε₁ := by
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hk_c : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hsqrt_k_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_real_pos
  have hsqrt_k_sq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hk_real_pos.le
  set μ := natTiltLogDeriv η b
  set σ2 := ∑' j : ℕ, ((j : ℝ) - μ) ^ 2 * (natTiltedMeasure η b).real {j}
  have hσ2_eq : σ2 = b * deriv (natTiltLogDeriv η) b :=
    tsum_natTiltedMeasure_variance η h0 hb0.le hb1
  set ρ := ∑' j : ℕ, |(j : ℝ) - μ| ^ 3 * (natTiltedMeasure η b).real {j}
  have hρ_nn : 0 ≤ ρ := tsum_nonneg fun _ ↦ by positivity
  have hC₃_nn : 0 ≤ C₃ := nonneg_of_mul_nonneg_left (hρ_nn.trans hC₃) hb0
  set ψt : ℂ := Complex.exp (-Complex.I * (μ : ℂ) * ((u / Real.sqrt k : ℝ) : ℂ)) *
    natCharFun (natTiltedMeasure η b) (u / Real.sqrt k)
  have hψ_norm : ‖ψt‖ ≤ 1 := by
    dsimp [ψt]
    rw [norm_mul,
      show -Complex.I * (μ : ℂ) * ((u / Real.sqrt k : ℝ) : ℂ) =
        Complex.I * (((-μ * (u / Real.sqrt k) : ℝ) : ℂ)) by push_cast; ring,
      norm_cexp_I_mul_real, one_mul]
    exact norm_natCharFun_le_one η h0 hb0.le hb1 _
  have hu_sq : u ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  set w : ℂ := Complex.exp (-(u : ℂ) ^ 2 / (2 * (m : ℂ)))
  have hw_norm : ‖w‖ ≤ 1 := by
    have hre : (-(u : ℂ) ^ 2 / (2 * (m : ℂ))).re = -(u ^ 2 / (2 * (m : ℝ))) := by
      rw [show -(u : ℂ) ^ 2 / (2 * (m : ℂ)) = ((-(u ^ 2 / (2 * (m : ℝ))) : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    dsimp [w]; rw [Complex.norm_exp, hre]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [← show w ^ m = Complex.exp (-(u : ℂ) ^ 2 / 2) by
    dsimp [w]; rw [← Complex.exp_natCast_mul]; congr 1; field_simp [hm_c]]
  have hpow_le := norm_pow_sub_pow_le hψ_norm hw_norm m
  set q1 : ℂ := 1 - (σ2 : ℂ) * ((u / Real.sqrt k : ℝ) : ℂ) ^ 2 / 2
  set q2 : ℂ := 1 - (u : ℂ) ^ 2 / (2 * (m : ℂ))
  have hmid1 := centered_charFun_middle_bound η h0 hb0.le hb1 (u / Real.sqrt k)
  have hdiff1 : (m : ℝ) * ‖ψt - q1‖ < ε₁ / 3 := by
    have ht3 : |u / Real.sqrt k| ^ 3 ≤ A ^ 3 / (Real.sqrt k * (k : ℝ)) := by
      rw [abs_div, abs_of_pos hsqrt_k_pos, div_pow,
        show Real.sqrt k ^ 3 = Real.sqrt k * (k : ℝ) by
          calc Real.sqrt k ^ 3 = Real.sqrt k * Real.sqrt k ^ 2 := by ring
            _ = Real.sqrt k * (k : ℝ) := by rw [hsqrt_k_sq]]
      gcongr
    have hmρ : (m : ℝ) * ρ ≤ (C₃ * (2 * (η.real {0} / η.real {1}))) * (k : ℝ) := by
      calc (m : ℝ) * ρ ≤ (m : ℝ) * (C₃ * b) := by gcongr
        _ = C₃ * ((m : ℝ) * b) := by ring
        _ ≤ C₃ * (2 * (η.real {0} / η.real {1}) * (k : ℝ)) := by gcongr
        _ = (C₃ * (2 * (η.real {0} / η.real {1}))) * (k : ℝ) := by ring
    calc (m : ℝ) * ‖ψt - q1‖
        ≤ (m : ℝ) * (|u / Real.sqrt k| ^ 3 * ρ) := by gcongr
      _ = ((m : ℝ) * ρ) * |u / Real.sqrt k| ^ 3 := by ring
      _ ≤ ((C₃ * (2 * (η.real {0} / η.real {1}))) * (k : ℝ)) *
            (A ^ 3 / (Real.sqrt k * (k : ℝ))) := by gcongr
      _ = (1 / Real.sqrt k) * ((C₃ * (2 * (η.real {0} / η.real {1}))) * A ^ 3) := by
            field_simp [hsqrt_k_pos.ne', hk_real_pos.ne']
      _ < ε₁ / 3 := herr3
  have hdiff2 : (m : ℝ) * ‖q1 - q2‖ < ε₁ / 3 := by
    have hq12 : q1 - q2 =
        ((((1 - (m : ℝ) * σ2 / (k : ℝ)) * u ^ 2 / (2 * (m : ℝ))) : ℝ) : ℂ) := by
      dsimp [q1, q2]
      have hsqc : (Real.sqrt k : ℂ) ^ 2 = (k : ℂ) := by exact_mod_cast hsqrt_k_sq
      push_cast; rw [div_pow, hsqc]; field_simp [hm_c, hk_c]; ring
    rw [hq12, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (sq_nonneg u), abs_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    have hbound2 : (m : ℝ) * (|1 - (m : ℝ) * σ2 / (k : ℝ)| * u ^ 2 / (2 * (m : ℝ))) ≤
        |(m : ℝ) * σ2 / (k : ℝ) - 1| * (A ^ 2 / 2) := by
      rw [abs_sub_comm, show (m : ℝ) * (|(m : ℝ) * σ2 / (k : ℝ) - 1| * u ^ 2 / (2 * (m : ℝ))) =
        |(m : ℝ) * σ2 / (k : ℝ) - 1| * (u ^ 2 / 2) by field_simp [hm_real_pos.ne']]; gcongr
    rw [← hσ2_eq] at herr1; exact lt_of_le_of_lt hbound2 herr1
  have hdiff3 : (m : ℝ) * ‖q2 - w‖ < ε₁ / 3 := by
    set ζ : ℂ := -(u : ℂ) ^ 2 / (2 * (m : ℂ))
    have hζ_norm : ‖ζ‖ = u ^ 2 / (2 * (m : ℝ)) := by
      rw [show ζ = (((-(u ^ 2 / (2 * (m : ℝ))) : ℝ) : ℂ)) by dsimp [ζ]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    rw [show q2 - w = -(Complex.exp ζ - 1 - ζ) by dsimp [q2, w, ζ]; ring, norm_neg]
    have hexp_le := Complex.norm_exp_sub_one_sub_id_le
      (by rw [hζ_norm, div_le_one (by positivity)]; linarith only [hu_sq, hm_A])
    rw [hζ_norm] at hexp_le
    calc (m : ℝ) * ‖Complex.exp ζ - 1 - ζ‖
        ≤ (m : ℝ) * (u ^ 2 / (2 * (m : ℝ))) ^ 2 := by gcongr
      _ = (1 / (m : ℝ)) * ((u ^ 2) ^ 2 / 4) := by field_simp [hm_real_pos.ne']; ring
      _ ≤ (1 / (m : ℝ)) * ((A ^ 2) ^ 2 / 4) := by gcongr
      _ = (1 / (m : ℝ)) * (A ^ 4 / 4) := by ring
      _ < ε₁ / 3 := herr2
  have htri : ‖ψt - w‖ ≤ ‖ψt - q1‖ + ‖q1 - q2‖ + ‖q2 - w‖ :=
    le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      (by linarith only [norm_sub_le_norm_sub_add_norm_sub q1 q2 w])
  have hmul_tri := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg m)
  linarith only [hpow_le, hmul_tri, hdiff1, hdiff2, hdiff3]

private lemma tilted_charFun_mid_pt_bound (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1}) {k m : ℕ} (hk_pos : 0 < k)
    {b C₃ C₄ δ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hb12 : b ≤ 1 / 2)
    (hC₄_pos : 0 < C₄) (hC₄_eq : C₄ = 2 * C₃ / (η.real {1} / η.real {0}))
    (hδ_le_sqrt : δ ≤ Real.sqrt (η.real {0} / η.real {1})) (hδ_le_inv : δ ≤ 1 / (4 * C₄))
    (hC₃ : ∑' j : ℕ, |(j : ℝ) - natTiltLogDeriv η b| ^ 3 * (natTiltedMeasure η b).real {j} ≤
      C₃ * b)
    (hd_lo : (η.real {1} / η.real {0}) / 2 < deriv (natTiltLogDeriv η) b)
    (hd_hi : deriv (natTiltLogDeriv η) b < 2 * (η.real {1} / η.real {0}))
    (hmσ_lo : 1 / 2 ≤ (m : ℝ) * (b * deriv (natTiltLogDeriv η) b) / (k : ℝ))
    {u : ℝ} (hu : |u| ≤ δ * Real.sqrt k) :
    ‖(Complex.exp (-Complex.I * (natTiltLogDeriv η b : ℂ) * ((u / Real.sqrt k : ℝ) : ℂ)) *
        natCharFun (natTiltedMeasure η b) (u / Real.sqrt k)) ^ m‖ ≤
      Real.exp (-u ^ 2 / 8) := by
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hsqrt_k_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_real_pos
  have hsqrt_k_sq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hk_real_pos.le
  set μ := natTiltLogDeriv η b
  set σ2 := ∑' j : ℕ, ((j : ℝ) - μ) ^ 2 * (natTiltedMeasure η b).real {j}
  have hσ2_eq : σ2 = b * deriv (natTiltLogDeriv η) b :=
    tsum_natTiltedMeasure_variance η h0 hb0.le hb1
  set ρ := ∑' j : ℕ, |(j : ℝ) - μ| ^ 3 * (natTiltedMeasure η b).real {j}
  set t := u / Real.sqrt k
  have ht_le_δ : |t| ≤ δ := by
    dsimp [t]; rw [abs_div, abs_of_pos hsqrt_k_pos, div_le_iff₀ hsqrt_k_pos]; exact hu
  have hmid := centered_charFun_middle_bound η h0 hb0.le hb1 t
  have hσ2_le : σ2 ≤ 2 * (η.real {1} / η.real {0}) * b := by
    rw [hσ2_eq]; exact (mul_le_mul_of_nonneg_left hd_hi.le hb0.le).trans_eq (by ring)
  have hσ2_ge : ((η.real {1} / η.real {0}) / 2) * b ≤ σ2 := by
    rw [hσ2_eq, mul_comm b]; exact mul_le_mul_of_nonneg_right hd_lo.le hb0.le
  have hρ_ratio : |t| * ρ ≤ σ2 / 4 := by
    have h1_le : |t| ≤ 1 / (4 * C₄) := le_trans ht_le_δ hδ_le_inv
    have h2_le : ρ ≤ C₄ * σ2 := by
      calc ρ ≤ C₃ * b := hC₃
        _ = C₄ * (((η.real {1} / η.real {0}) / 2) * b) := by
            rw [hC₄_eq]; field_simp [h0.ne', h1.ne']
        _ ≤ C₄ * σ2 := by gcongr
    calc |t| * ρ ≤ (1 / (4 * C₄)) * (C₄ * σ2) := by gcongr
      _ = σ2 / 4 := by field_simp [hC₄_pos.ne']
  have hhalf_nonneg : 0 ≤ 1 - σ2 * t ^ 2 / 2 := by
    have habs_t : |t| ≤ Real.sqrt (η.real {0} / η.real {1}) := le_trans ht_le_δ hδ_le_sqrt
    have ht2 : t ^ 2 ≤ η.real {0} / η.real {1} := by
      rw [← sq_abs t]; calc |t| ^ 2 ≤ Real.sqrt (η.real {0} / η.real {1}) ^ 2 := by gcongr
        _ = η.real {0} / η.real {1} := Real.sq_sqrt (by positivity)
    have hmul_le : σ2 * t ^ 2 ≤
        (2 * (η.real {1} / η.real {0}) * (1 / 2)) * (η.real {0} / η.real {1}) := by
      have hσ_12 : σ2 ≤ 2 * (η.real {1} / η.real {0}) * (1 / 2) :=
        hσ2_le.trans (mul_le_mul_of_nonneg_left hb12 (by positivity))
      exact mul_le_mul hσ_12 ht2 (sq_nonneg t) (by positivity)
    rw [show (2 * (η.real {1} / η.real {0}) * (1 / 2)) * (η.real {0} / η.real {1}) = 1 by
      field_simp [h0.ne', h1.ne']] at hmul_le
    linarith only [hmul_le]
  have hψ_le :
      ‖Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) * natCharFun (natTiltedMeasure η b) t‖ ≤
        Real.exp (-σ2 * t ^ 2 / 4) := by
    have htri :
        ‖Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) * natCharFun (natTiltedMeasure η b) t‖ ≤
          ‖1 - (σ2 : ℂ) * (t : ℂ) ^ 2 / 2‖ +
            ‖Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) * natCharFun (natTiltedMeasure η b) t -
              (1 - (σ2 : ℂ) * (t : ℂ) ^ 2 / 2)‖ := by
      calc ‖Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) * natCharFun (natTiltedMeasure η b) t‖
          = ‖(1 - (σ2 : ℂ) * (t : ℂ) ^ 2 / 2) +
              (Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) *
                natCharFun (natTiltedMeasure η b) t -
                (1 - (σ2 : ℂ) * (t : ℂ) ^ 2 / 2))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have hq_norm : ‖(1 - (σ2 : ℂ) * (t : ℂ) ^ 2 / 2)‖ = 1 - σ2 * t ^ 2 / 2 := by
      rw [show (1 - (σ2 : ℂ) * (t : ℂ) ^ 2 / 2) = (((1 - σ2 * t ^ 2 / 2 : ℝ) : ℂ)) by
        push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hhalf_nonneg]
    have hcub_le : |t| ^ 3 * ρ ≤ σ2 * t ^ 2 / 4 := by
      rw [← sq_abs t, show |t| ^ 3 * ρ = |t| ^ 2 * (|t| * ρ) by ring]
      exact (mul_le_mul_of_nonneg_left hρ_ratio (sq_nonneg |t|)).trans_eq (by ring)
    exact le_trans (by linarith only [htri, hq_norm, hmid, hcub_le]) (Real.add_one_le_exp _)
  rw [norm_pow]
  calc ‖Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) * natCharFun (natTiltedMeasure η b) t‖ ^ m
      ≤ Real.exp (-σ2 * t ^ 2 / 4) ^ m := pow_le_pow_left₀ (norm_nonneg _) hψ_le m
    _ = Real.exp ((m : ℝ) * (-σ2 * t ^ 2 / 4)) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (-u ^ 2 / 8) := by
        rw [Real.exp_le_exp]
        have hmul := mul_le_mul_of_nonneg_right (neg_le_neg hmσ_lo) (by positivity : 0 ≤ u ^ 2 / 4)
        rw [show t ^ 2 = u ^ 2 / (k : ℝ) by dsimp [t]; rw [div_pow, hsqrt_k_sq], hσ2_eq]
        calc (m : ℝ) * (-(b * deriv (natTiltLogDeriv η) b) * (u ^ 2 / (k : ℝ)) / 4)
            = -((m : ℝ) * (b * deriv (natTiltLogDeriv η) b) / (k : ℝ)) * (u ^ 2 / 4) := by ring
          _ ≤ -(1 / 2 : ℝ) * (u ^ 2 / 4) := hmul
          _ = -u ^ 2 / 8 := by ring

private lemma tilted_charFun_outer_pt_bound (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1}) {k m : ℕ} (hk_pos : 0 < k)
    {b δ c_out : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hb12 : b ≤ 1 / 2)
    (hδ_pos : 0 < δ)
    (hc_out_eq : c_out = 2 * (η.real {0} / 2) *
      ((η.real {1} / (2 * natGenFun η (1 / 2))) * ((η.real {0} / η.real {1}) / 2)) *
      Real.sin (δ / 2) ^ 2)
    (hmb_lo : (η.real {0} / η.real {1}) / 2 ≤ (m : ℝ) * b / (k : ℝ))
    {u : ℝ} (hu_lo : δ * Real.sqrt k ≤ |u|) (hu_hi : |u| ≤ Real.pi * Real.sqrt k) :
    ‖(Complex.exp (-Complex.I * (natTiltLogDeriv η b : ℂ) * ((u / Real.sqrt k : ℝ) : ℂ)) *
        natCharFun (natTiltedMeasure η b) (u / Real.sqrt k)) ^ m‖ ≤
      Real.exp (-c_out * (k : ℝ)) := by
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hsqrt_k_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_real_pos
  set μ := natTiltLogDeriv η b
  set t := u / Real.sqrt k
  have ht_lo : δ ≤ |t| := by
    dsimp [t]; rw [abs_div, abs_of_pos hsqrt_k_pos, le_div_iff₀ hsqrt_k_pos]; exact hu_lo
  have ht_hi : |t| ≤ Real.pi := by
    dsimp [t]; rw [abs_div, abs_of_pos hsqrt_k_pos, div_le_iff₀ hsqrt_k_pos]; exact hu_hi
  have hout := centered_charFun_outer_bound η h0 hb0.le hb1 hδ_pos ht_lo ht_hi
  have hnorm_eq :
      ‖Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) * natCharFun (natTiltedMeasure η b) t‖ =
        ‖natCharFun (natTiltedMeasure η b) t‖ := by
    rw [norm_mul,
      show -Complex.I * (μ : ℂ) * (t : ℂ) = Complex.I * (((-μ * t : ℝ) : ℂ)) by
        push_cast; ring,
      norm_cexp_I_mul_real, one_mul]
  have hG_half_pos := natGenFun_pos η h0 (x := 1 / 2) (by norm_num) (by norm_num)
  have hG_le : natGenFun η b ≤ natGenFun η (1 / 2) :=
    monotoneOn_natGenFun η ⟨hb0.le, hb1.le⟩ ⟨by norm_num, by norm_num⟩ hb12
  have hp0_ge : η.real {0} / 2 ≤ (natTiltedMeasure η b).real {0} := by
    rw [natTiltedMeasure_real_singleton η h0 hb0.le hb1 0, pow_zero, mul_one]
    have hG_le1 : natGenFun η b ≤ 1 := natGenFun_le_one η hb0.le hb1.le
    calc η.real {0} / 2 ≤ η.real {0} / 1 := by gcongr; norm_num
      _ ≤ η.real {0} / natGenFun η b := by gcongr; exact natGenFun_pos η h0 hb0.le hb1
  have hp1_ge : (η.real {1} / (2 * natGenFun η (1 / 2))) * b ≤
      (natTiltedMeasure η b).real {1} := by
    rw [natTiltedMeasure_real_singleton η h0 hb0.le hb1 1, pow_one]
    have h2G : natGenFun η b ≤ 2 * natGenFun η (1 / 2) := by linarith only [hG_le, hG_half_pos]
    calc (η.real {1} / (2 * natGenFun η (1 / 2))) * b
        = η.real {1} * b / (2 * natGenFun η (1 / 2)) := by ring
      _ ≤ η.real {1} * b / natGenFun η b := by gcongr; exact natGenFun_pos η h0 hb0.le hb1
  have hmb_ge : ((η.real {0} / η.real {1}) / 2) * (k : ℝ) ≤ (m : ℝ) * b :=
    (le_div_iff₀ hk_real_pos).mp hmb_lo
  have hsin_nn : 0 ≤ Real.sin (δ / 2) ^ 2 := sq_nonneg _
  have hprod_ge : 2 * (η.real {0} / 2) * ((η.real {1} / (2 * natGenFun η (1 / 2))) * b) *
        Real.sin (δ / 2) ^ 2 ≤
      2 * (natTiltedMeasure η b).real {0} * (natTiltedMeasure η b).real {1} *
        Real.sin (δ / 2) ^ 2 := by gcongr
  set K := 2 * (η.real {0} / 2) * (η.real {1} / (2 * natGenFun η (1 / 2))) *
    Real.sin (δ / 2) ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hψ_exp :
      ‖Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) * natCharFun (natTiltedMeasure η b) t‖ ≤
        Real.exp (-(K * b)) := by
    rw [hnorm_eq]
    have hle1 : ‖natCharFun (natTiltedMeasure η b) t‖ ≤ 1 - K * b := by
      calc ‖natCharFun (natTiltedMeasure η b) t‖
          ≤ 1 - 2 * (natTiltedMeasure η b).real {0} * (natTiltedMeasure η b).real {1} *
              Real.sin (δ / 2) ^ 2 := hout
        _ ≤ 1 - 2 * (η.real {0} / 2) * ((η.real {1} / (2 * natGenFun η (1 / 2))) * b) *
              Real.sin (δ / 2) ^ 2 := by linarith only [hprod_ge]
        _ = 1 - K * b := by dsimp [K]; ring
    exact hle1.trans (by linarith only [Real.add_one_le_exp (-(K * b))])
  rw [norm_pow]
  calc ‖Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) * natCharFun (natTiltedMeasure η b) t‖ ^ m
      ≤ Real.exp (-(K * b)) ^ m := pow_le_pow_left₀ (norm_nonneg _) hψ_exp m
    _ = Real.exp ((m : ℝ) * -(K * b)) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (-c_out * (k : ℝ)) := by
        rw [Real.exp_le_exp, hc_out_eq]
        have hmul := mul_le_mul_of_nonneg_left hmb_ge hK_nn
        calc (m : ℝ) * -(K * b) = -(K * ((m : ℝ) * b)) := by ring
          _ ≤ -(K * (((η.real {0} / η.real {1}) / 2) * (k : ℝ))) := neg_le_neg hmul
          _ = -(2 * (η.real {0} / 2) *
                ((η.real {1} / (2 * natGenFun η (1 / 2))) * ((η.real {0} / η.real {1}) / 2)) *
                Real.sin (δ / 2) ^ 2) * (k : ℝ) := by dsimp [K]; ring

private lemma tilted_fourier_window_integral_bound {ψ : ℝ → ℂ} (hψ_meas : Measurable ψ)
    (hψ_norm_le1 : ∀ t : ℝ, ‖ψ t‖ ≤ 1) {k m : ℕ} (hk_pos : 0 < k)
    {A δ c_out ε ε₁ z : ℝ} (hA_pos : 0 < A) (hδ_pos : 0 < δ) (hδ_le_pi : δ ≤ Real.pi)
    (hε₁_eq : (2 * A) * ε₁ = (2 * Real.pi) * (ε / 4)) (hAD : A < δ * Real.sqrt k)
    (hA_tail : 4 * ∫ u in Set.Ioi A, Real.exp (-u ^ 2 / 8) < (2 * Real.pi) * (ε / 4))
    (htail_small :
      ∫ u in (Set.Ioc (-(Real.pi * Real.sqrt k)) (Real.pi * Real.sqrt k))ᶜ,
        Real.exp (-u ^ 2 / 2) < (2 * Real.pi) * (ε / 4))
    (houter_small :
      Real.sqrt k * Real.exp (-c_out * (k : ℝ)) +
        Real.sqrt k * Real.exp (-(δ ^ 2 / 2) * (k : ℝ)) < ε / 4)
    (hinner_pt : ∀ u : ℝ, |u| ≤ A →
      ‖ψ (u / Real.sqrt k) ^ m - Complex.exp (-(u : ℂ) ^ 2 / 2)‖ < ε₁)
    (hmid_pt : ∀ u : ℝ, |u| ≤ δ * Real.sqrt k →
      ‖ψ (u / Real.sqrt k) ^ m‖ ≤ Real.exp (-u ^ 2 / 8))
    (houter_pt : ∀ u : ℝ, δ * Real.sqrt k ≤ |u| → |u| ≤ Real.pi * Real.sqrt k →
      ‖ψ (u / Real.sqrt k) ^ m‖ ≤ Real.exp (-c_out * (k : ℝ))) :
    |Real.sqrt k * ((1 / (2 * Real.pi)) *
        ∫ t in (-Real.pi)..Real.pi,
          (Complex.exp (-Complex.I * (z : ℂ) * (t : ℂ)) * ψ t ^ m).re) -
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2 / (2 * (k : ℝ))))| < ε := by
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hsqrt_k_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_real_pos
  have hsqrt_k_sq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hk_real_pos.le
  set L := Real.pi * Real.sqrt k
  have hL_pos : 0 < L := by positivity
  set a : ℝ := z / Real.sqrt k
  have hint2 : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) := by
    simpa [div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hint8 : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 8)) := by
    simpa [div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
  have hsub_var : Real.sqrt k * ((1 / (2 * Real.pi)) *
      ∫ t in (-Real.pi)..Real.pi,
        (Complex.exp (-Complex.I * (z : ℂ) * (t : ℂ)) * ψ t ^ m).re) =
    (1 / (2 * Real.pi)) * ∫ u in (-L)..L,
      (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) * ψ (u / Real.sqrt k) ^ m).re := by
    have hcomp := intervalIntegral.integral_comp_div (a := -L) (b := L) (c := Real.sqrt k)
      (f := fun t : ℝ ↦ (Complex.exp (-Complex.I * (z : ℂ) * (t : ℂ)) * ψ t ^ m).re)
      hsqrt_k_pos.ne'
    rw [show L / Real.sqrt k = Real.pi by dsimp [L]; field_simp [hsqrt_k_pos.ne'],
      show (-L) / Real.sqrt k = -Real.pi by dsimp [L]; field_simp [hsqrt_k_pos.ne'],
      smul_eq_mul] at hcomp
    simp_rw [show ∀ u : ℝ,
        (Complex.exp (-Complex.I * (z : ℂ) * ((u / Real.sqrt k : ℝ) : ℂ)) *
          ψ (u / Real.sqrt k) ^ m).re =
        (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) * ψ (u / Real.sqrt k) ^ m).re from
      fun u ↦ by congr 3; dsimp [a]; push_cast; ring] at hcomp
    rw [mul_left_comm, ← hcomp]
  rw [hsub_var, show -(z ^ 2 / (2 * (k : ℝ))) = -a ^ 2 / 2 by
    dsimp [a]; rw [div_pow, hsqrt_k_sq]; ring, ← gaussian_fourier_re_eq a]
  have hgauss_int : Integrable
      (fun u : ℝ ↦ (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re) :=
    Integrable.mono' hint2 (by fun_prop)
      (Filter.Eventually.of_forall fun u ↦ abs_re_gauss_fourier a u)
  have hle_L : -L ≤ L := by linarith only [hL_pos]
  have hsplit_gauss : ∫ u : ℝ, (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re =
      (∫ u in (-L)..L, (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re) +
        ∫ u in (Set.Ioc (-L) L)ᶜ,
          (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re := by
    rw [intervalIntegral.integral_of_le hle_L, ← setIntegral_union disjoint_compl_right
      measurableSet_Ioc.compl hgauss_int.integrableOn hgauss_int.integrableOn,
      Set.union_compl_self, setIntegral_univ]
  rw [hsplit_gauss, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have hpsi_aesm : AEStronglyMeasurable (fun u : ℝ ↦
      (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) * ψ (u / Real.sqrt k) ^ m).re) :=
    (Complex.continuous_re.measurable.comp
      ((Complex.continuous_exp.measurable.comp (by fun_prop)).mul
        ((hψ_meas.comp (measurable_id.div_const _)).pow_const m))).aestronglyMeasurable
  have hpsi_int : IntervalIntegrable (fun u : ℝ ↦
      (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) * ψ (u / Real.sqrt k) ^ m).re)
      volume (-L) L :=
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ))) hpsi_aesm.restrict
      (Filter.Eventually.of_forall fun u ↦
        (abs_re_cexp_neg_I_mul a u _).trans
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hψ_norm_le1 _)))
  rw [← sub_sub, ← intervalIntegral.integral_sub hpsi_int hgauss_int.intervalIntegrable,
    intervalIntegral.integral_of_le hle_L]
  set diffInt : ℝ → ℝ := fun u ↦
    (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) * ψ (u / Real.sqrt k) ^ m).re -
      (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re
  have htail_bound : |∫ u in (Set.Ioc (-L) L)ᶜ,
      (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re| <
      (2 * Real.pi) * (ε / 4) := by
    calc |∫ u in (Set.Ioc (-L) L)ᶜ,
          (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re|
        ≤ ∫ u in (Set.Ioc (-L) L)ᶜ,
            ‖(Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re‖ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u in (Set.Ioc (-L) L)ᶜ, Real.exp (-u ^ 2 / 2) :=
          setIntegral_mono_on hgauss_int.norm.integrableOn hint2.integrableOn
            measurableSet_Ioc.compl fun u _ ↦ abs_re_gauss_fourier a u
      _ < (2 * Real.pi) * (ε / 4) := htail_small
  set D := δ * Real.sqrt k
  have hDL : D ≤ L := by dsimp [D, L]; gcongr
  have hdiff_int : IntegrableOn diffInt (Set.Ioc (-L) L) :=
    (hpsi_int.sub hgauss_int.intervalIntegrable).1
  have hIoc_split : ∫ u in Set.Ioc (-L) L, diffInt u =
      (∫ u in Set.Ioc (-A) A, diffInt u) + (∫ u in Set.Ioc (-D) D \ Set.Ioc (-A) A, diffInt u) +
        ∫ u in Set.Ioc (-L) L \ Set.Ioc (-D) D, diffInt u := by
    have hsub1 : Set.Ioc (-A) A ⊆ Set.Ioc (-D) D :=
      Set.Ioc_subset_Ioc (neg_le_neg hAD.le) hAD.le
    have hsub2 : Set.Ioc (-D) D ⊆ Set.Ioc (-L) L := Set.Ioc_subset_Ioc (neg_le_neg hDL) hDL
    have hs1 : ∫ u in Set.Ioc (-L) L, diffInt u =
        (∫ u in Set.Ioc (-D) D, diffInt u) + ∫ u in Set.Ioc (-L) L \ Set.Ioc (-D) D, diffInt u := by
      conv_lhs => rw [← Set.union_sdiff_cancel hsub2]
      exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioc.diff measurableSet_Ioc)
        (hdiff_int.mono_set hsub2) (hdiff_int.mono_set Set.sdiff_subset)
    have hs2 : ∫ u in Set.Ioc (-D) D, diffInt u =
        (∫ u in Set.Ioc (-A) A, diffInt u) + ∫ u in Set.Ioc (-D) D \ Set.Ioc (-A) A, diffInt u := by
      conv_lhs => rw [← Set.union_sdiff_cancel hsub1]
      exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioc.diff measurableSet_Ioc)
        (hdiff_int.mono_set (hsub1.trans hsub2))
        (hdiff_int.mono_set (Set.sdiff_subset.trans hsub2))
    rw [hs1, hs2]
  have hpiece1 : |∫ u in Set.Ioc (-A) A, diffInt u| ≤ (2 * Real.pi) * (ε / 4) := by
    have hle : |∫ u in Set.Ioc (-A) A, diffInt u| ≤ ∫ _ in Set.Ioc (-A) A, ε₁ := by
      refine le_trans abs_integral_le_integral_abs
        (setIntegral_mono_on
          (hdiff_int.mono_set
            (Set.Ioc_subset_Ioc (neg_le_neg (hAD.le.trans hDL)) (hAD.le.trans hDL))).norm
          (integrableOn_const (hs := by simp)) measurableSet_Ioc fun u hu ↦ ?_)
      have hu_abs : |u| ≤ A := abs_le.mpr ⟨by linarith only [hu.1], hu.2⟩
      have hfac : diffInt u = (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) *
          (ψ (u / Real.sqrt k) ^ m - Complex.exp (-(u : ℂ) ^ 2 / 2))).re := by
        dsimp [diffInt]; rw [mul_sub, Complex.sub_re, ← Complex.exp_add]; congr 3; ring
      rw [hfac]
      exact (abs_re_cexp_neg_I_mul a u _).trans (hinner_pt u hu_abs).le
    simp only [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith only [hA_pos] : 0 ≤ A - -A), smul_eq_mul] at hle
    have h2A : (A - -A) * ε₁ = (2 * A) * ε₁ := by ring
    linarith only [hle, h2A, hε₁_eq]
  have hpiece2 : |∫ u in Set.Ioc (-D) D \ Set.Ioc (-A) A, diffInt u| <
      (2 * Real.pi) * (ε / 4) := by
    have hsubD : Set.Ioc (-D) D ⊆ Set.Ioc (-L) L := Set.Ioc_subset_Ioc (neg_le_neg hDL) hDL
    have hdom2 : Integrable (fun u : ℝ ↦ 2 * Real.exp (-u ^ 2 / 8)) := hint8.const_mul 2
    have hle_compl : |∫ u in Set.Ioc (-D) D \ Set.Ioc (-A) A, diffInt u| ≤
        ∫ u in (Set.Ioc (-A) A)ᶜ, 2 * Real.exp (-u ^ 2 / 8) := by
      calc |∫ u in Set.Ioc (-D) D \ Set.Ioc (-A) A, diffInt u|
          ≤ ∫ u in Set.Ioc (-D) D \ Set.Ioc (-A) A, ‖diffInt u‖ := abs_integral_le_integral_abs
        _ ≤ ∫ u in Set.Ioc (-D) D \ Set.Ioc (-A) A, 2 * Real.exp (-u ^ 2 / 8) := by
            refine setIntegral_mono_on
              (hdiff_int.mono_set (Set.sdiff_subset.trans hsubD)).norm
              hdom2.integrableOn (measurableSet_Ioc.diff measurableSet_Ioc) fun u hu ↦ ?_
            have huD : |u| ≤ D := abs_le.mpr ⟨by linarith only [hu.1.1], hu.1.2⟩
            dsimp [diffInt]
            have ht1 := (abs_re_cexp_neg_I_mul a u _).trans (hmid_pt u huD)
            have ht2 : |(Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re| ≤
                Real.exp (-u ^ 2 / 8) := by
              refine (abs_re_gauss_fourier a u).trans (Real.exp_le_exp.mpr ?_)
              have hu2 : 0 ≤ u ^ 2 := sq_nonneg u; linarith only [hu2]
            exact le_trans (abs_sub _ _) (by linarith only [ht1, ht2])
        _ ≤ ∫ u in (Set.Ioc (-A) A)ᶜ, 2 * Real.exp (-u ^ 2 / 8) :=
            setIntegral_mono_set hdom2.integrableOn
              (Filter.Eventually.of_forall fun _ ↦ by positivity)
              (Filter.Eventually.of_forall fun _ hu ↦ hu.2)
    have hcompl_eq : ∫ u in (Set.Ioc (-A) A)ᶜ, 2 * Real.exp (-u ^ 2 / 8) =
        4 * ∫ u in Set.Ioi A, Real.exp (-u ^ 2 / 8) := by
      have hset : (Set.Ioc (-A) A)ᶜ = Set.Iic (-A) ∪ Set.Ioi A := by
        ext u; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
        refine ⟨fun h ↦ by_cases (fun h1 : u ≤ -A ↦ Or.inl h1)
          (fun h1 ↦ Or.inr (lt_of_not_ge fun h2 ↦ h ⟨lt_of_not_ge h1, h2⟩)), ?_⟩
        rintro (h1 | h2) ⟨h3, h4⟩
        · linarith only [h1, h3]
        · linarith only [h2, h4]
      have hae_iic : (Set.Iic (-A) : Set ℝ) =ᵐ[volume] Set.Iio (-A) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton (-A)),
          measure_mono_null (fun x hx ↦ False.elim (hx.2 (le_of_lt hx.1))) measure_empty⟩
        simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt] at hx
        exact le_antisymm hx.1 hx.2
      rw [hset, setIntegral_union (Set.Iic_disjoint_Ioi (by linarith only [hA_pos]))
        measurableSet_Ioi hdom2.integrableOn hdom2.integrableOn,
        setIntegral_congr_set hae_iic]
      have hneg_int : ∫ u in Set.Iio (-A), 2 * Real.exp (-u ^ 2 / 8) =
          ∫ u in Set.Ioi A, 2 * Real.exp (-u ^ 2 / 8) := by
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun u : ℝ ↦ 2 * Real.exp (-u ^ 2 / 8)) (Set.Ioi A)
        rw [show (Neg.neg ⁻¹' Set.Ioi A) = Set.Iio (-A) by ext u; simp] at hmp
        simpa [neg_sq] using hmp
      rw [hneg_int, integral_const_mul]; ring
    linarith only [hle_compl, hcompl_eq, hA_tail]
  have hpiece3 : |∫ u in Set.Ioc (-L) L \ Set.Ioc (-D) D, diffInt u| <
      (2 * Real.pi) * (ε / 4) := by
    set M_out := Real.exp (-c_out * (k : ℝ)) + Real.exp (-(δ ^ 2 / 2) * (k : ℝ))
    have hfin_diff : volume (Set.Ioc (-L) L \ Set.Ioc (-D) D) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_Ioc_lt_top).ne
    have hle_out : |∫ u in Set.Ioc (-L) L \ Set.Ioc (-D) D, diffInt u| ≤
        ∫ _ in Set.Ioc (-L) L \ Set.Ioc (-D) D, M_out := by
      refine le_trans abs_integral_le_integral_abs
        (setIntegral_mono_on (hdiff_int.mono_set Set.sdiff_subset).norm
          (integrableOn_const (hs := hfin_diff))
          (measurableSet_Ioc.diff measurableSet_Ioc) fun u hu ↦ ?_)
      have huL : |u| ≤ L := abs_le.mpr ⟨by linarith only [hu.1.1], hu.1.2⟩
      have huD : D ≤ |u| := by
        simp only [Set.mem_sdiff, Set.mem_Ioc, not_and, not_le] at hu
        by_cases h1 : -D < u
        · exact le_trans (le_of_lt (hu.2 h1)) (le_abs_self u)
        · exact le_trans (by linarith only [h1] : D ≤ -u) (neg_le_abs u)
      dsimp [diffInt]
      have ht1 := (abs_re_cexp_neg_I_mul a u _).trans (houter_pt u huD huL)
      have ht2 : |(Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re| ≤
          Real.exp (-(δ ^ 2 / 2) * (k : ℝ)) := by
        refine (abs_re_gauss_fourier a u).trans (Real.exp_le_exp.mpr ?_)
        have hD2 : D ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; gcongr
        have hD2_eq : D ^ 2 = δ ^ 2 * (k : ℝ) := by dsimp [D]; rw [mul_pow, hsqrt_k_sq]
        linarith only [hD2, hD2_eq]
      exact le_trans (abs_sub _ _) (by dsimp [M_out]; linarith only [ht1, ht2])
    simp only [setIntegral_const, smul_eq_mul] at hle_out
    have hvol_le : volume.real (Set.Ioc (-L) L \ Set.Ioc (-D) D) ≤
        (2 * Real.pi) * Real.sqrt k := by
      have h1 : volume.real (Set.Ioc (-L) L \ Set.Ioc (-D) D) ≤ volume.real (Set.Ioc (-L) L) :=
        measureReal_mono Set.sdiff_subset measure_Ioc_lt_top.ne
      rw [Real.volume_real_Ioc_of_le hle_L] at h1
      have h2L : L - -L = (2 * Real.pi) * Real.sqrt k := by dsimp [L]; ring
      linarith only [h1, h2L]
    have hM_nn : 0 ≤ M_out := by dsimp [M_out]; positivity
    calc |∫ u in Set.Ioc (-L) L \ Set.Ioc (-D) D, diffInt u|
        ≤ volume.real (Set.Ioc (-L) L \ Set.Ioc (-D) D) * M_out := hle_out
      _ ≤ ((2 * Real.pi) * Real.sqrt k) * M_out := by gcongr
      _ = (2 * Real.pi) * (Real.sqrt k * Real.exp (-c_out * (k : ℝ)) +
            Real.sqrt k * Real.exp (-(δ ^ 2 / 2) * (k : ℝ))) := by dsimp [M_out]; ring
      _ < (2 * Real.pi) * (ε / 4) := by gcongr
  have htot : |(∫ u in Set.Ioc (-L) L, diffInt u) -
      ∫ u in (Set.Ioc (-L) L)ᶜ,
        (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re| <
      (2 * Real.pi) * ε := by
    rw [hIoc_split]
    have h1 := abs_sub
      ((∫ u in Set.Ioc (-A) A, diffInt u) +
        (∫ u in Set.Ioc (-D) D \ Set.Ioc (-A) A, diffInt u) +
        ∫ u in Set.Ioc (-L) L \ Set.Ioc (-D) D, diffInt u)
      (∫ u in (Set.Ioc (-L) L)ᶜ,
        (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re)
    have h2 := abs_add_le
      ((∫ u in Set.Ioc (-A) A, diffInt u) + ∫ u in Set.Ioc (-D) D \ Set.Ioc (-A) A, diffInt u)
      (∫ u in Set.Ioc (-L) L \ Set.Ioc (-D) D, diffInt u)
    have h3 := abs_add_le (∫ u in Set.Ioc (-A) A, diffInt u)
      (∫ u in Set.Ioc (-D) D \ Set.Ioc (-A) A, diffInt u)
    linarith only [h1, h2, h3, hpiece1, hpiece2, hpiece3, htail_bound]
  calc 1 / (2 * Real.pi) * |(∫ u in Set.Ioc (-L) L, diffInt u) -
        ∫ u in (Set.Ioc (-L) L)ᶜ,
          (Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ) - (u : ℂ) ^ 2 / 2)).re|
      < 1 / (2 * Real.pi) * ((2 * Real.pi) * ε) := by gcongr
    _ = ε := by field_simp [Real.pi_ne_zero]

/-- Uniform Gaussian local limit theorem in the sublinear regime $k_n \to \infty$,
$k_n / n \to 0$: uniformly over all $z \in \mathbb{Z}$ with $z \ge -k_n$,
$\sqrt{k_n}\,\frac{b_n^{k_n + z}}{G_\eta(b_n)^{n - k_n}}\,\mathbb{P}(\sum_{i < n - k_n} X_i =
k_n + z) - \frac{1}{\sqrt{2\pi}} e^{-z^2 / (2 k_n)} \to 0$. -/
theorem tendsto_uniform_iidWalk_prob_sub_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Measure ℕ} [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1})
    {X : ℕ → Ω → ℕ} (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) η P)
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop,
      0 < b n ∧ b n < 1 ∧ natTiltLogDeriv η (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : ℤ, -(k n : ℤ) ≤ z →
      |Real.sqrt (k n) * (b n ^ (k n + z).toNat / natGenFun η (b n) ^ (n - k n)) *
          P.real {ω | ∑ i ∈ Finset.range (n - k n), X i ω = (k n + z).toNat} -
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((z : ℝ) ^ 2 / (2 * (k n : ℝ))))| < ε := by
  intro ε hε
  obtain ⟨C₃, _, hC₃⟩ := tsum_natTiltedMeasure_abs_sub_cube_le η h0
  have hb_zero := tendsto_saddlepoint_zero η h0 h1 hk_sub hk_top hb
  have hb_asymp := tendsto_saddlepoint_div η h0 h1 hk_sub hk_top hb
  have hc_pos : 0 < η.real {1} / η.real {0} := div_pos h1 h0
  have hderiv_lim : Tendsto (fun n ↦ deriv (natTiltLogDeriv η) (b n)) atTop
      (𝓝 (η.real {1} / η.real {0})) := by
    have hc := continuousWithinAt_deriv_natTiltLogDeriv_zero η h0
    rw [ContinuousWithinAt, (hasDerivAt_natTiltLogDeriv_zero η h0).deriv] at hc
    exact hc.comp (tendsto_nhdsWithin_iff.mpr ⟨hb_zero, hb.mono fun _ ⟨h1, h2, _⟩ ↦ ⟨h1.le, h2⟩⟩)
  have hsqrt_top : Tendsto (fun n ↦ Real.sqrt (k n)) atTop atTop := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp hk_top)
    refine h1.congr fun n ↦ ?_; dsimp [Function.comp_apply]; exact (Real.sqrt_eq_rpow _).symm
  have hL_top : Tendsto (fun n ↦ Real.pi * Real.sqrt (k n)) atTop atTop :=
    hsqrt_top.const_mul_atTop Real.pi_pos
  have hint2 : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) := by
    simpa [div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have htail_lim : Tendsto (fun n ↦
      ∫ u in (Set.Ioc (-(Real.pi * Real.sqrt (k n))) (Real.pi * Real.sqrt (k n)))ᶜ,
        Real.exp (-u ^ 2 / 2)) atTop (𝓝 0) :=
    tendsto_indicator_tail_zero (fun _ ↦ measurableSet_Ioc.compl) hint2
      (fun _ ↦ Real.exp_nonneg _) fun u ↦ by
        filter_upwards [hL_top.eventually_gt_atTop (|u| + 1)] with n hn
        simp only [Set.mem_compl_iff, not_not, Set.mem_Ioc]
        have habs := abs_lt.mp (lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) hn)
        exact ⟨habs.1, habs.2.le⟩
  have hint8 : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 8)) := by
    simpa [div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
  have hIoi_lim : Tendsto (fun A : ℝ ↦ ∫ u in Set.Ioi A, Real.exp (-u ^ 2 / 8)) atTop (𝓝 0) :=
    tendsto_indicator_tail_zero (fun _ ↦ measurableSet_Ioi) hint8
      (fun _ ↦ Real.exp_nonneg _) fun u ↦ by
        filter_upwards [eventually_gt_atTop u] with A hA; exact Set.notMem_Ioi.mpr hA.le
  have h_eps4_pi : (0 : ℝ) < (2 * Real.pi) * (ε / 4) := by positivity
  obtain ⟨A, hA_pos, hA_tail⟩ :
      ∃ A : ℝ, 0 < A ∧ 4 * ∫ u in Set.Ioi A, Real.exp (-u ^ 2 / 8) < (2 * Real.pi) * (ε / 4) := by
    obtain ⟨A₀, hA₀⟩ := Filter.eventually_atTop.mp
      ((by simpa using hIoi_lim.const_mul 4 :
        Tendsto (fun A : ℝ ↦ 4 * ∫ u in Set.Ioi A, Real.exp (-u ^ 2 / 8)) atTop (𝓝 0)).eventually
        (gt_mem_nhds h_eps4_pi))
    exact ⟨max A₀ 1, by positivity, hA₀ (max A₀ 1) (le_max_left _ _)⟩
  set ε₁ : ℝ := ((2 * Real.pi) * (ε / 4)) / (2 * A)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_eq : 2 * A * ε₁ = 2 * Real.pi * (ε / 4) := by
    dsimp [ε₁]; field_simp [(by positivity : (2 * A) ≠ 0)]
  set C₄ := 2 * C₃ / (η.real {1} / η.real {0})
  have hC₄_pos : 0 < C₄ := by positivity
  set δ := min 1 (min (Real.sqrt (η.real {0} / η.real {1})) (1 / (4 * C₄)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_pi : δ ≤ Real.pi := le_trans hδ_le1 (by linarith [Real.two_le_pi])
  have hδ_le_sqrt : δ ≤ Real.sqrt (η.real {0} / η.real {1}) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_inv : δ ≤ 1 / (4 * C₄) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsin_pos : 0 < Real.sin (δ / 2) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hm_div_n : Tendsto (fun n ↦ ((n - k n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ 1 - (k n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hk_sub
    rw [sub_zero] at h1; refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hk_top.eventually_ge_atTop 1,
      hk_sub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn _ hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hkn_lt : (k n : ℝ) < (n : ℝ) / 2 := by rw [div_lt_iff₀ hn_pos] at hlt; linarith
    have hle : k n ≤ n := Nat.le_of_lt (by exact_mod_cast (by linarith : (k n : ℝ) < (n : ℝ)))
    rw [Nat.cast_sub hle]; field_simp [hn_pos.ne']
  have hmb_div_k : Tendsto (fun n ↦ ((n - k n : ℕ) : ℝ) * b n / (k n : ℝ)) atTop
      (𝓝 (η.real {0} / η.real {1})) := by
    have hprod := (hm_div_n.mul hb_asymp).mul_const (η.real {0} / η.real {1})
    rw [one_mul, one_mul] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hk_top.eventually_ge_atTop 1] with n hn hk1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
    field_simp [hn_pos.ne', hk_pos.ne', h0.ne', h1.ne']
  have hmσ_div_k : Tendsto
      (fun n ↦ ((n - k n : ℕ) : ℝ) * (b n * deriv (natTiltLogDeriv η) (b n)) / (k n : ℝ))
      atTop (𝓝 1) := by
    have hprod := hmb_div_k.mul hderiv_lim
    rw [show (η.real {0} / η.real {1}) * (η.real {1} / η.real {0}) = 1 by
      field_simp [h0.ne', h1.ne']] at hprod
    refine hprod.congr' ?_; filter_upwards with n; ring
  have hm_top : Tendsto (fun n ↦ ((n - k n : ℕ) : ℝ)) atTop atTop := by
    have h1 := hm_div_n.pos_mul_atTop zero_lt_one tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; field_simp [hn_pos.ne']
  have hG_half_pos := natGenFun_pos η h0 (x := 1 / 2) (by norm_num) (by norm_num)
  set c_out := 2 * (η.real {0} / 2) *
    ((η.real {1} / (2 * natGenFun η (1 / 2))) * ((η.real {0} / η.real {1}) / 2)) *
    Real.sin (δ / 2) ^ 2
  have hc_out_pos : 0 < c_out := by positivity
  have h_exp_decay : ∀ c : ℝ, 0 < c →
      Tendsto (fun n ↦ Real.sqrt (k n) * Real.exp (-c * (k n : ℝ))) atTop (𝓝 0) := by
    intro c hc
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)
    have h2 : Tendsto (fun x : ℝ ↦ x * Real.exp (-c * x)) atTop (𝓝 0) := by
      convert h1.const_mul c⁻¹ using 1
      · ext x; dsimp [Function.comp_apply, id]; field_simp [hc.ne']
      · simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h2.comp (tendsto_natCast_atTop_atTop.comp hk_top))
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hk_top.eventually_ge_atTop 1] with n hk1
    have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk1
    have hsqrt_le : Real.sqrt (k n) ≤ (k n : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hk_ge1], by nlinarith only [hk_ge1]⟩
    dsimp only [Function.comp_apply]; gcongr
  have h_eps4 : (0 : ℝ) < ε / 4 := by positivity
  have h_err1_lim : Tendsto (fun n ↦
      |((n - k n : ℕ) : ℝ) * (b n * deriv (natTiltLogDeriv η) (b n)) / (k n : ℝ) - 1| *
        (A ^ 2 / 2)) atTop (𝓝 0) := by
    simpa using (hmσ_div_k.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul_const (A ^ 2 / 2)
  have h_err2_lim : Tendsto (fun n ↦ (1 / ((n - k n : ℕ) : ℝ)) * (A ^ 4 / 4)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hm_top).mul_const (A ^ 4 / 4)
  have h_err3_lim : Tendsto (fun n ↦ (1 / Real.sqrt (k n)) *
      ((C₃ * (2 * (η.real {0} / η.real {1}))) * A ^ 3)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_top).mul_const
      ((C₃ * (2 * (η.real {0} / η.real {1}))) * A ^ 3)
  have h_outer_lim : Tendsto (fun n ↦ Real.sqrt (k n) * Real.exp (-c_out * (k n : ℝ)) +
      Real.sqrt (k n) * Real.exp (-(δ ^ 2 / 2) * (k n : ℝ))) atTop (𝓝 0) := by
    simpa using (h_exp_decay c_out hc_out_pos).add (h_exp_decay (δ ^ 2 / 2) (by positivity))
  filter_upwards [hb, hb_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop 0, hk_top.eventually_ge_atTop 1,
    hk_sub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hderiv_lim.eventually (lt_mem_nhds
      (by linarith [hc_pos] : (η.real {1} / η.real {0}) / 2 < η.real {1} / η.real {0})),
    hderiv_lim.eventually (gt_mem_nhds
      (by linarith [hc_pos] : η.real {1} / η.real {0} < 2 * (η.real {1} / η.real {0}))),
    hmσ_div_k.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
    hmb_div_k.eventually (lt_mem_nhds
      (by linarith [div_pos h0 h1] : (η.real {0} / η.real {1}) / 2 < η.real {0} / η.real {1})),
    hmb_div_k.eventually (gt_mem_nhds
      (by linarith [div_pos h0 h1] :
        η.real {0} / η.real {1} < 2 * (η.real {0} / η.real {1}))),
    hsqrt_top.eventually_gt_atTop (A / δ), hm_top.eventually_gt_atTop (A ^ 2 / 2),
    htail_lim.eventually (gt_mem_nhds h_eps4_pi),
    h_err1_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₁ / 3)),
    h_err2_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₁ / 3)),
    h_err3_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₁ / 3)),
    h_outer_lim.eventually (gt_mem_nhds h_eps4)] with
    n ⟨hb0, hb1, hbeq⟩ hb12 hn hk1 hkn_sub hd_lo hd_hi hmσ_bounds hmb_lo hmb_hi
    hsqrt_A hm_A htail_small herr1 herr2 herr3 houter_small
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_real_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
  have hkn_lt : (k n : ℝ) < (n : ℝ) / 2 := by rw [div_lt_iff₀ hn_pos] at hkn_sub; linarith
  have hkn_le_n : k n ≤ n := Nat.le_of_lt (by exact_mod_cast (by linarith : (k n : ℝ) < (n : ℝ)))
  set m := n - k n
  have hm_real_pos : (0 : ℝ) < m := by rw [Nat.cast_sub hkn_le_n]; linarith
  have hm_nat_pos : 0 < m := Nat.cast_pos.mp hm_real_pos
  set μ := natTiltLogDeriv η (b n)
  have hm_mul_μ : (m : ℝ) * μ = (k n : ℝ) := by
    rw [hbeq, Nat.cast_sub hkn_le_n]; field_simp [(by linarith : (n : ℝ) - (k n : ℝ) ≠ 0)]
  have hmb_hi' : (m : ℝ) * b n ≤ 2 * (η.real {0} / η.real {1}) * (k n : ℝ) :=
    ((div_lt_iff₀ hk_real_pos).mp hmb_hi).le
  set ψ : ℝ → ℂ := fun t ↦
    Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) * natCharFun (natTiltedMeasure η (b n)) t
  have hψ_meas : Measurable ψ :=
    (by fun_prop : Measurable fun t : ℝ ↦
      Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ))).mul (measurable_natCharFun _)
  have hψ_norm_le1 : ∀ t : ℝ, ‖ψ t‖ ≤ 1 := fun t ↦ by
    dsimp [ψ]
    rw [norm_mul, show -Complex.I * (μ : ℂ) * (t : ℂ) = Complex.I * (((-μ * t : ℝ) : ℂ)) by
      push_cast; ring, norm_cexp_I_mul_real, one_mul]
    exact norm_natCharFun_le_one η h0 hb0.le hb1 t
  let P' : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ natTiltedMeasure η (b n))
  have : IsProbabilityMeasure (natTiltedMeasure η (b n)) :=
    isProbabilityMeasure_natTiltedMeasure η h0 hb0.le hb1
  have : IsProbabilityMeasure P' := inferInstance
  have hY_indep : iIndepFun (fun i (ω : ℕ → ℕ) ↦ ω i) P' :=
    iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) fun _ ↦ measurable_id
  have hY_law : ∀ i : ℕ, HasLaw (fun (ω : ℕ → ℕ) ↦ ω i) (natTiltedMeasure η (b n)) P' :=
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ natTiltedMeasure η (b n)) i).hasLaw
  have hY_sum_meas : Measurable (fun ω : ℕ → ℕ ↦ ∑ i ∈ Finset.range m, ω i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hAD : A < δ * Real.sqrt (k n) := (div_lt_iff₀' hδ_pos).mp hsqrt_A
  intro z hz; set s := (k n + z).toNat
  have hs_real : (s : ℝ) = (k n : ℝ) + (z : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (k n : ℤ) + z)
  have htilt := iidWalk_prob_eq_tilted (P := P) (P' := P') (η := η) h0 hb0 hb1
    hX_indep hX_law hY_indep hY_law m s
  have hG_pos := natGenFun_pos η h0 hb0.le hb1
  rw [show Real.sqrt (k n) * (b n ^ s / natGenFun η (b n) ^ m) *
        P.real {ω | ∑ i ∈ Finset.range m, X i ω = s} =
      Real.sqrt (k n) * P'.real {ω | ∑ i ∈ Finset.range m, ω i = s} by
        rw [htilt]; field_simp [hG_pos.ne', hb0.ne'],
    nat_prob_eq_fourier_integral hY_sum_meas s]
  have hchar_eq : ∀ t : ℝ,
      (Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) *
        ∑' j : ℕ, (P'.real {ω | ∑ i ∈ Finset.range m, ω i = j} : ℂ) *
          Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))).re =
      (Complex.exp (-Complex.I * (z : ℂ) * (t : ℂ)) * ψ t ^ m).re := by
    intro t; rw [tsum_iidWalk_charFun hY_indep (fun i ↦ measurable_pi_apply i) hY_law m t]
    congr 1; dsimp [ψ]; rw [mul_pow, ← mul_assoc, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 2
    have hsm : (s : ℂ) = (m : ℂ) * (μ : ℂ) + (z : ℂ) := by
      exact_mod_cast (by linarith [hs_real, hm_mul_μ] : (s : ℝ) = (m : ℝ) * μ + (z : ℝ))
    rw [hsm]; ring
  simp_rw [hchar_eq]
  exact tilted_fourier_window_integral_bound hψ_meas hψ_norm_le1 hk1 hA_pos hδ_pos hδ_le_pi
    hε₁_eq hAD hA_tail htail_small houter_small
    (fun _ hu ↦ tilted_charFun_inner_pt_bound η h0 h1 hk1 hm_nat_pos hb0 hb1
      (hC₃ (b n) hb0.le hb12.le) hmb_hi' hm_A herr1 herr2 herr3 hu)
    (fun _ hu ↦ tilted_charFun_mid_pt_bound η h0 h1 hk1 hb0 hb1 hb12.le hC₄_pos rfl
      hδ_le_sqrt hδ_le_inv (hC₃ (b n) hb0.le hb12.le) hd_lo hd_hi hmσ_bounds.1.le hu)
    (fun _ hu_lo hu_hi ↦ tilted_charFun_outer_pt_bound η h0 h1 hk1 hb0 hb1 hb12.le hδ_pos rfl
      hmb_lo.le hu_lo hu_hi)

/-- Supremum formulation of the uniform Gaussian local limit theorem in the sublinear regime. -/
theorem tendsto_sup_iidWalk_prob_sub_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Measure ℕ} [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1})
    {X : ℕ → Ω → ℕ} (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) η P)
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop,
      0 < b n ∧ b n < 1 ∧ natTiltLogDeriv η (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ))) :
    Tendsto (fun n ↦
      ⨆ (z : ℤ) (_ : -(k n : ℤ) ≤ z),
        |Real.sqrt (k n) * (b n ^ (k n + z).toNat / natGenFun η (b n) ^ (n - k n)) *
            P.real {ω | ∑ i ∈ Finset.range (n - k n), X i ω = (k n + z).toNat} -
          (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((z : ℝ) ^ 2 / (2 * (k n : ℝ))))|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_uniform_iidWalk_prob_sub_gaussian h0 h1 hX_indep hX_law hk_sub hk_top hb
      (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  set f : ℤ → ℝ := fun z ↦
    |Real.sqrt (k n) * (b n ^ (k n + z).toNat / natGenFun η (b n) ^ (n - k n)) *
        P.real {ω | ∑ i ∈ Finset.range (n - k n), X i ω = (k n + z).toNat} -
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((z : ℝ) ^ 2 / (2 * (k n : ℝ))))|
  have hle_half : ∀ z : ℤ, (⨆ (_ : -(k n : ℤ) ≤ z), f z) ≤ ε / 2 := fun z ↦ by
    by_cases hz : -(k n : ℤ) ≤ z
    · rw [ciSup_pos hz]; exact (hN n hn z hz).le
    · have : IsEmpty (-(k n : ℤ) ≤ z) := ⟨hz⟩; rw [Real.iSup_of_isEmpty]; positivity
  have hsup_nonneg : 0 ≤ ⨆ z : ℤ, ⨆ (_ : -(k n : ℤ) ≤ z), f z := by
    have hbdd : BddAbove (Set.range fun z : ℤ ↦ ⨆ (_ : -(k n : ℤ) ≤ z), f z) :=
      ⟨ε / 2, by rintro _ ⟨z, rfl⟩; exact hle_half z⟩
    have hf0 : (⨆ (_ : -(k n : ℤ) ≤ (0 : ℤ)), f 0) = f 0 := ciSup_pos (by omega)
    exact le_trans (abs_nonneg _) (hf0 ▸ le_ciSup hbdd 0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith [ciSup_le hle_half]

end FourierLocalLimit

end ProbabilityTheory
