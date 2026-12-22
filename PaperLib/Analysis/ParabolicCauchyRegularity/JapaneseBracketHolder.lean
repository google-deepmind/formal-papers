module

public import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
public import TauCeti.Analysis.Holder.Iterated

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Holder.Jet.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Japanese Bracket Smooth Calculus, Exponential Integrability, and Divergence Bridge

Smooth calculus and center-independent $C^{1/2}$ derivative bounds for the shifted Japanese
bracket log-weight $\ell(x) = -c \langle x - x_0 \rangle$, exponential-polynomial integrability,
the $C_c^\infty(\mathbb{R}^d) \hookrightarrow C^{2, 1/2}(\mathbb{R}^d)$ embedding, the
divergence-form to non-divergence-form algebraic bridge, and dominated $L^1$/$L^2$ convergence
helpers.

## Main declarations

- `TauCeti.PDE.japaneseBracket_add_le`, `TauCeti.PDE.japaneseBracket_le_mul_sub`,
  `TauCeti.PDE.japaneseBracket_rpow_le_mul_sub`: Peetre's inequality and its shifted and
  nonnegative-power forms for the Japanese bracket $\langle x \rangle$.
- `TauCeti.PDE.contDiff_japaneseBracket`, `TauCeti.PDE.hasFDerivAt_japaneseBracket`,
  `TauCeti.PDE.fderiv_japaneseBracket_apply`, `TauCeti.PDE.fderiv_fderiv_japaneseBracket_apply`,
  `TauCeti.PDE.norm_fderiv_japaneseBracket_le`,
  `TauCeti.PDE.norm_fderiv_fderiv_japaneseBracket_le`: smoothness, explicit first and second
  Fréchet derivatives, and global operator-norm bounds on $\mathbb{R}^d$.
- `TauCeti.PDE.exists_holderSpace_derivs_neg_mul_japaneseBracket_sub`: center-independent
  $C^{1/2}(\mathbb{R}^d)$ first and second partial derivative representatives for
  $\ell(x) = -c \langle x - x_0 \rangle$.
- `TauCeti.PDE.integrable_japaneseBracket_rpow_mul_exp_neg`,
  `TauCeti.PDE.memLp_two_exp_neg_japaneseBracket`: $L^1$ integrability of
  $\langle x \rangle^\gamma e^{-c \langle x - x_0 \rangle}$ and $L^2$ membership of
  $e^{-c \langle x - x_0 \rangle}$ for $c > 0$.
- `TauCeti.PDE.ckHolderSpaceTwoHalfOfCompactSupport`,
  `TauCeti.PDE.ckHolderSpaceTwoHalfOfCompactSupport_apply`: embedding of
  $C_c^\infty(\mathbb{R}^d)$ into `TauCeti.CkHolderSpace 2 (1 / 2)`.
- `TauCeti.PDE.gradient_apply_eq_fderiv_single`,
  `TauCeti.PDE.pointwiseDiv_toEuclideanLin_gradient_eq`: coordinate gradient identity and
  divergence-form to non-divergence-form expansion of $\mathrm{div}_x(M(x)\nabla w(x))$.
- `TauCeti.PDE.tendsto_eLpNorm_one_zero_of_dominated`,
  `TauCeti.PDE.tendsto_eLpNorm_two_zero_of_dominated`: dominated convergence to $0$ in $L^1$ and
  $L^2$ `eLpNorm` along a countably generated filter on $\mathbb{R}$.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Japanese bracket calculus and exponential integrability -/

section JapaneseBracketCalculus

variable {d : ℕ}

/-- Peetre's inequality for the Japanese bracket:
$\langle x + y \rangle \le \sqrt{2} \langle x \rangle \langle y \rangle$. -/
theorem japaneseBracket_add_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    japaneseBracket (x + y) ≤ Real.sqrt 2 * japaneseBracket x * japaneseBracket y := by
  have h1 : 0 ≤ japaneseBracket x := japaneseBracket_nonneg x
  have h2 : 0 ≤ japaneseBracket y := japaneseBracket_nonneg y
  have hrhs : 0 ≤ Real.sqrt 2 * japaneseBracket x * japaneseBracket y := by positivity
  rw [japaneseBracket_apply, Real.sqrt_le_left hrhs]
  have htri : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have hle := norm_add_le x y
    have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hprod : (Real.sqrt 2 * japaneseBracket x * japaneseBracket y) ^ 2 =
      2 * (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, japaneseBracket_sq, japaneseBracket_sq]
  rw [hprod]
  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

/-- Shifted Peetre inequality:
$\langle x \rangle \le \sqrt{2} \langle x_0 \rangle \langle x - x_0 \rangle$. -/
theorem japaneseBracket_le_mul_sub {E : Type*} [NormedAddCommGroup E] (x x₀ : E) :
    japaneseBracket x ≤ Real.sqrt 2 * japaneseBracket x₀ * japaneseBracket (x - x₀) := by
  simpa only [add_sub_cancel] using japaneseBracket_add_le x₀ (x - x₀)

/-- Power version of the shifted Peetre inequality for nonnegative exponents $\gamma \ge 0$. -/
theorem japaneseBracket_rpow_le_mul_sub {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ} (hγ : 0 ≤ γ) (x x₀ : E) :
    japaneseBracket x ^ γ ≤
      (Real.sqrt 2 * japaneseBracket x₀) ^ γ * japaneseBracket (x - x₀) ^ γ := by
  calc japaneseBracket x ^ γ
      ≤ (Real.sqrt 2 * japaneseBracket x₀ * japaneseBracket (x - x₀)) ^ γ :=
        Real.rpow_le_rpow (japaneseBracket_nonneg x) (japaneseBracket_le_mul_sub x x₀) hγ
    _ = (Real.sqrt 2 * japaneseBracket x₀) ^ γ * japaneseBracket (x - x₀) ^ γ :=
        Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) (japaneseBracket_nonneg _))
          (japaneseBracket_nonneg _)

/-- Smoothness of the Japanese bracket $\langle x \rangle = \sqrt{1 + \|x\|^2}$ on
$\mathbb{R}^d$. -/
theorem contDiff_japaneseBracket :
    ContDiff ℝ ∞ (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) := by
  have heq : (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) =
      fun x ↦ Real.sqrt (1 + inner ℝ x x) := by
    ext x; rw [japaneseBracket_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  exact (contDiff_const.add (ContDiff.inner ℝ contDiff_id contDiff_id)).sqrt fun x ↦ by
    rw [real_inner_self_eq_norm_sq]; positivity

/-- First Fréchet derivative of the Japanese bracket on $\mathbb{R}^d$. -/
theorem hasFDerivAt_japaneseBracket (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (japaneseBracket (E := EuclideanSpace ℝ (Fin d)))
      ((japaneseBracket x)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x) x := by
  have heq : (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) =
      fun y ↦ Real.sqrt (1 + inner ℝ y y) := by
    ext y; rw [japaneseBracket_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + inner ℝ y y)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x) x := by
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + inner ℝ y y)
        (0 + (fderivInnerCLM ℝ (x, x)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) x :=
      (hasFDerivAt_const (1 : ℝ) x).fun_add ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x))
    convert h2 using 1
    ext h
    simp [two_smul, real_inner_comm]
  have hne : (1 : ℝ) + inner ℝ x x ≠ 0 := by rw [real_inner_self_eq_norm_sq]; positivity
  have hsq := HasFDerivAt.sqrt hinner hne
  convert hsq using 1
  ext h
  have hsqrt : Real.sqrt (1 + inner ℝ x x) = japaneseBracket x := by
    rw [japaneseBracket_apply, real_inner_self_eq_norm_sq]
  simp only [smul_apply, smul_eq_mul, hsqrt]
  have hpos : japaneseBracket x ≠ 0 := (japaneseBracket_pos x).ne'
  field_simp [hpos]

/-- Explicit formula for the first Fréchet derivative of the Japanese bracket:
$D\langle x \rangle(h) = \langle x, h \rangle / \langle x \rangle$. -/
theorem fderiv_japaneseBracket_apply (x h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ japaneseBracket x h = inner ℝ x h / japaneseBracket x := by
  rw [(hasFDerivAt_japaneseBracket x).fderiv, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, div_eq_inv_mul]

/-- Explicit formula for the second Fréchet derivative of the Japanese bracket:
$D^2\langle x \rangle(h, k) = \langle h, k \rangle / \langle x \rangle
  - \langle x, h \rangle \langle x, k \rangle / \langle x \rangle^3$. -/
theorem fderiv_fderiv_japaneseBracket_apply (x h k : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ japaneseBracket) x h k =
      inner ℝ h k / japaneseBracket x -
        inner ℝ x h * inner ℝ x k / japaneseBracket x ^ 3 := by
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ japaneseBracket y k) =
      fun y ↦ inner ℝ y k * (japaneseBracket y)⁻¹ := by
    ext y; rw [fderiv_japaneseBracket_apply, div_eq_mul_inv]
  have hdiff1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ japaneseBracket y k)
      ((ContinuousLinearMap.apply ℝ ℝ k).comp (fderiv ℝ (fderiv ℝ japaneseBracket) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ k).hasFDerivAt.comp x
      (((contDiff_japaneseBracket.fderiv_right (m := 1) (by simp)).differentiable
        one_ne_zero x).hasFDerivAt)
  have hdiff_in : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ y k)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) k) x := by
    convert (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) k).hasFDerivAt (x := x) using 1
    ext y; exact real_inner_comm k y
  have hdiff_inv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (japaneseBracket y)⁻¹)
      ((-(japaneseBracket x ^ 2)⁻¹) •
        ((japaneseBracket x)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x)) x := by
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (japaneseBracket y)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(japaneseBracket x ^ 2)⁻¹)).comp
          ((japaneseBracket x)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x)) x :=
      (hasFDerivAt_inv (japaneseBracket_pos x).ne').comp x (hasFDerivAt_japaneseBracket x)
    convert hcomp using 1
    ext v; simp; ring
  have hdiff2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      inner ℝ y k * (japaneseBracket y)⁻¹)
      (inner ℝ x k • ((-(japaneseBracket x ^ 2)⁻¹) •
          ((japaneseBracket x)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x)) +
        (japaneseBracket x)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) k) x :=
    hdiff_in.mul hdiff_inv
  rw [hfn] at hdiff1
  have heq := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L h)
    (hdiff1.unique hdiff2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply] at heq
  rw [heq, real_inner_comm k h]
  have hpos : japaneseBracket x ≠ 0 := (japaneseBracket_pos x).ne'
  field_simp [hpos]
  ring

/-- Operator-norm bound on the first Fréchet derivative of the Japanese bracket:
$\|D\langle x \rangle\| \le 1$. -/
theorem norm_fderiv_japaneseBracket_le (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ japaneseBracket x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
  rw [Real.norm_eq_abs, fderiv_japaneseBracket_apply, abs_div,
    abs_of_pos (japaneseBracket_pos x), one_mul]
  calc |inner ℝ x h| / japaneseBracket x
      ≤ (‖x‖ * ‖h‖) / japaneseBracket x :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm x h) (japaneseBracket_nonneg x)
    _ ≤ (japaneseBracket x * ‖h‖) / japaneseBracket x :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_le_japaneseBracket x) (norm_nonneg h))
          (japaneseBracket_nonneg x)
    _ = ‖h‖ := mul_div_cancel_left₀ _ (japaneseBracket_pos x).ne'

/-- Operator-norm bound on the second Fréchet derivative of the Japanese bracket:
$\|D^2\langle x \rangle\| \le 2$. -/
theorem norm_fderiv_fderiv_japaneseBracket_le (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ japaneseBracket) x‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun h ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
  rw [Real.norm_eq_abs, fderiv_fderiv_japaneseBracket_apply]
  have h1 : |inner ℝ h k / japaneseBracket x| ≤ ‖h‖ * ‖k‖ := by
    rw [abs_div, abs_of_pos (japaneseBracket_pos x)]
    calc |inner ℝ h k| / japaneseBracket x
        ≤ (‖h‖ * ‖k‖) / 1 :=
          div_le_div₀ (by positivity) (abs_real_inner_le_norm h k)
            zero_lt_one (one_le_japaneseBracket x)
      _ = ‖h‖ * ‖k‖ := div_one _
  have h2 : |inner ℝ x h * inner ℝ x k / japaneseBracket x ^ 3| ≤ ‖h‖ * ‖k‖ := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos (japaneseBracket_pos x) 3)]
    have hjb : 1 ≤ japaneseBracket x := one_le_japaneseBracket x
    have hnx : ‖x‖ ≤ japaneseBracket x := norm_le_japaneseBracket x
    have hden : 0 < japaneseBracket x ^ 3 := pow_pos (japaneseBracket_pos x) 3
    rw [div_le_iff₀ hden]
    calc |inner ℝ x h| * |inner ℝ x k|
        ≤ (‖x‖ * ‖h‖) * (‖x‖ * ‖k‖) :=
          mul_le_mul (abs_real_inner_le_norm x h) (abs_real_inner_le_norm x k)
            (abs_nonneg _) (by positivity)
      _ = ‖x‖ ^ 2 * (‖h‖ * ‖k‖) := by ring
      _ ≤ japaneseBracket x ^ 2 * (‖h‖ * ‖k‖) := by
          gcongr
      _ ≤ japaneseBracket x ^ 3 * (‖h‖ * ‖k‖) := by
          have : japaneseBracket x ^ 2 ≤ japaneseBracket x ^ 3 := by
            calc japaneseBracket x ^ 2 = japaneseBracket x ^ 2 * 1 := (mul_one _).symm
              _ ≤ japaneseBracket x ^ 2 * japaneseBracket x := by gcongr
              _ = japaneseBracket x ^ 3 := by ring
          gcongr
      _ = ‖h‖ * ‖k‖ * japaneseBracket x ^ 3 := by ring
  calc |inner ℝ h k / japaneseBracket x - inner ℝ x h * inner ℝ x k / japaneseBracket x ^ 3|
      ≤ |inner ℝ h k / japaneseBracket x| +
          |inner ℝ x h * inner ℝ x k / japaneseBracket x ^ 3| := abs_sub _ _
    _ ≤ ‖h‖ * ‖k‖ + ‖h‖ * ‖k‖ := add_le_add h1 h2
    _ = 2 * ‖h‖ * ‖k‖ := by ring

private lemma norm_fderiv_partial_japaneseBracket_le (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ japaneseBracket y (EuclideanSpace.single i 1)) x‖ ≤ 2 := by
  have hd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ japaneseBracket y (EuclideanSpace.single i 1)) x =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (fderiv ℝ (fderiv ℝ japaneseBracket) x) := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
        (((contDiff_japaneseBracket.fderiv_right (m := 1) (by simp)).differentiable
          one_ne_zero x).hasFDerivAt)).fderiv
  rw [hd]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun k ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  calc ‖fderiv ℝ (fderiv ℝ japaneseBracket) x k (EuclideanSpace.single i 1)‖
      ≤ ‖fderiv ℝ (fderiv ℝ japaneseBracket) x k‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ japaneseBracket) x‖ * ‖k‖) * 1 := by
        rw [PiLp.norm_single, norm_one]
        exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) zero_le_one
    _ ≤ 2 * ‖k‖ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (norm_fderiv_fderiv_japaneseBracket_le x) (norm_nonneg k)

private lemma norm_fderiv_second_partial_japaneseBracket_le (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fderiv ℝ japaneseBracket) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) x‖ ≤ 6 := by
  set eᵢ := EuclideanSpace.single i (1 : ℝ)
  set eⱼ := EuclideanSpace.single j (1 : ℝ)
  have heᵢ : ‖eᵢ‖ = 1 := by simp [eᵢ, PiLp.norm_single]
  have heⱼ : ‖eⱼ‖ = 1 := by simp [eⱼ, PiLp.norm_single]
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fderiv ℝ japaneseBracket) y eᵢ eⱼ) =
      fun y ↦ inner ℝ eᵢ eⱼ * (japaneseBracket y)⁻¹ -
        (inner ℝ y eᵢ * inner ℝ y eⱼ) * ((japaneseBracket y) ^ 3)⁻¹ := by
    ext y; rw [fderiv_fderiv_japaneseBracket_apply, div_eq_mul_inv, div_eq_mul_inv]
  rw [hfn]
  have hjb_pos : 0 < japaneseBracket x := japaneseBracket_pos x
  have hjb_ne : japaneseBracket x ≠ 0 := hjb_pos.ne'
  have hjb1 : 1 ≤ japaneseBracket x := one_le_japaneseBracket x
  have hnx : ‖x‖ ≤ japaneseBracket x := norm_le_japaneseBracket x
  have hd_jb := hasFDerivAt_japaneseBracket x
  have hd_inv1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (japaneseBracket y)⁻¹)
      ((-(japaneseBracket x ^ 2)⁻¹) •
        ((japaneseBracket x)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x)) x := by
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (japaneseBracket y)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(japaneseBracket x ^ 2)⁻¹)).comp
          ((japaneseBracket x)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x)) x :=
      (hasFDerivAt_inv hjb_ne).comp x hd_jb
    convert hcomp using 1
    ext v; simp; ring
  have hd_term1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ eᵢ eⱼ * (japaneseBracket y)⁻¹)
      (inner ℝ eᵢ eⱼ • ((-(japaneseBracket x ^ 2)⁻¹) •
        ((japaneseBracket x)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x))) x :=
    hd_inv1.const_mul (inner ℝ eᵢ eⱼ)
  have hd_in_i : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ y eᵢ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) eᵢ) x := by
    convert (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) eᵢ).hasFDerivAt (x := x) using 1
    ext y; exact real_inner_comm eᵢ y
  have hd_in_j : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ y eⱼ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) eⱼ) x := by
    convert (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) eⱼ).hasFDerivAt (x := x) using 1
    ext y; exact real_inner_comm eⱼ y
  have hd_prod : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ y eᵢ * inner ℝ y eⱼ)
      (inner ℝ x eᵢ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) eⱼ +
        inner ℝ x eⱼ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) eᵢ) x :=
    hd_in_i.mul hd_in_j
  have hd_pow3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket y ^ 3)
      ((3 * japaneseBracket x ^ 2) •
        ((japaneseBracket x)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x)) x := by
    simpa [Nat.cast_ofNat] using HasFDerivAt.pow hd_jb 3
  have hd_inv3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (japaneseBracket y ^ 3)⁻¹)
      ((-(japaneseBracket x ^ 3) ^ 2)⁻¹ •
        ((3 * japaneseBracket x ^ 2) •
          ((japaneseBracket x)⁻¹ •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x))) x := by
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (japaneseBracket y ^ 3)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-((japaneseBracket x ^ 3) ^ 2)⁻¹)).comp
          ((3 * japaneseBracket x ^ 2) •
            ((japaneseBracket x)⁻¹ •
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x))) x :=
      (hasFDerivAt_inv (pow_ne_zero 3 hjb_ne)).comp x hd_pow3
    convert hcomp using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, neg_inv]
    ring
  have hd_term2 := hd_prod.fun_mul hd_inv3
  have hd_all := hd_term1.fun_sub hd_term2
  rw [hd_all.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun k ↦ ?_
  rw [Real.norm_eq_abs]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  have hA : |inner ℝ eᵢ eⱼ * (-(japaneseBracket x ^ 2)⁻¹ *
      ((japaneseBracket x)⁻¹ * inner ℝ x k))| ≤ ‖k‖ := by
    have h_eq : |inner ℝ eᵢ eⱼ * (-(japaneseBracket x ^ 2)⁻¹ *
        ((japaneseBracket x)⁻¹ * inner ℝ x k))| =
        |inner ℝ eᵢ eⱼ| * |inner ℝ x k| / japaneseBracket x ^ 3 := by
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_inv, abs_inv,
        abs_of_pos (sq_pos_of_pos hjb_pos), abs_of_pos hjb_pos]
      field_simp [hjb_ne]
    rw [h_eq, div_le_iff₀ (pow_pos hjb_pos 3)]
    have h1 : |inner ℝ eᵢ eⱼ| ≤ 1 := by
      simpa [heᵢ, heⱼ] using abs_real_inner_le_norm eᵢ eⱼ
    have h2 : |inner ℝ x k| ≤ ‖x‖ * ‖k‖ := abs_real_inner_le_norm x k
    calc |inner ℝ eᵢ eⱼ| * |inner ℝ x k|
        ≤ 1 * (‖x‖ * ‖k‖) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = ‖x‖ * ‖k‖ := one_mul _
      _ ≤ japaneseBracket x ^ 3 * ‖k‖ := by
          have : ‖x‖ ≤ japaneseBracket x ^ 3 := by
            calc ‖x‖ ≤ japaneseBracket x := hnx
              _ = japaneseBracket x * 1 * 1 := by ring
              _ ≤ japaneseBracket x * japaneseBracket x * japaneseBracket x := by gcongr
              _ = japaneseBracket x ^ 3 := by ring
          gcongr
      _ = ‖k‖ * japaneseBracket x ^ 3 := mul_comm _ _
  have hB : |(inner ℝ x eᵢ * inner ℝ x eⱼ) * ((-(japaneseBracket x ^ 3) ^ 2)⁻¹ *
      (3 * japaneseBracket x ^ 2 * ((japaneseBracket x)⁻¹ * inner ℝ x k)))| ≤ 3 * ‖k‖ := by
    have h_eq : |(inner ℝ x eᵢ * inner ℝ x eⱼ) * ((-(japaneseBracket x ^ 3) ^ 2)⁻¹ *
        (3 * japaneseBracket x ^ 2 * ((japaneseBracket x)⁻¹ * inner ℝ x k)))| =
        3 * |inner ℝ x eᵢ| * |inner ℝ x eⱼ| * |inner ℝ x k| / japaneseBracket x ^ 5 := by
      have hsq6 : ((japaneseBracket x ^ 3) ^ 2) = japaneseBracket x ^ 6 := by ring
      rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_neg, hsq6,
        abs_of_pos (pow_pos hjb_pos 6), abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3),
        abs_of_pos (sq_pos_of_pos hjb_pos), abs_mul, abs_inv, abs_of_pos hjb_pos]
      field_simp [hjb_ne]
    rw [h_eq, div_le_iff₀ (pow_pos hjb_pos 5)]
    have hxi : |inner ℝ x eᵢ| ≤ ‖x‖ := by simpa [heᵢ] using abs_real_inner_le_norm x eᵢ
    have hxj : |inner ℝ x eⱼ| ≤ ‖x‖ := by simpa [heⱼ] using abs_real_inner_le_norm x eⱼ
    have hxk : |inner ℝ x k| ≤ ‖x‖ * ‖k‖ := abs_real_inner_le_norm x k
    calc 3 * |inner ℝ x eᵢ| * |inner ℝ x eⱼ| * |inner ℝ x k|
        ≤ 3 * ‖x‖ * ‖x‖ * (‖x‖ * ‖k‖) := by gcongr
      _ = 3 * ‖x‖ ^ 3 * ‖k‖ := by ring
      _ ≤ 3 * japaneseBracket x ^ 5 * ‖k‖ := by
          have : ‖x‖ ^ 3 ≤ japaneseBracket x ^ 5 := by
            calc ‖x‖ ^ 3 ≤ japaneseBracket x ^ 3 := by gcongr
              _ = japaneseBracket x ^ 3 * 1 ^ 2 := by ring
              _ ≤ japaneseBracket x ^ 3 * japaneseBracket x ^ 2 := by gcongr
              _ = japaneseBracket x ^ 5 := by ring
          gcongr
      _ = 3 * ‖k‖ * japaneseBracket x ^ 5 := by ring
  have hC : |(japaneseBracket x ^ 3)⁻¹ *
      (inner ℝ x eᵢ * inner ℝ eⱼ k + inner ℝ x eⱼ * inner ℝ eᵢ k)| ≤ 2 * ‖k‖ := by
    rw [abs_mul, abs_inv, abs_of_pos (pow_pos hjb_pos 3), ← div_eq_inv_mul,
      div_le_iff₀ (pow_pos hjb_pos 3)]
    have hxi : |inner ℝ x eᵢ| ≤ ‖x‖ := by simpa [heᵢ] using abs_real_inner_le_norm x eᵢ
    have hxj : |inner ℝ x eⱼ| ≤ ‖x‖ := by simpa [heⱼ] using abs_real_inner_le_norm x eⱼ
    have hki : |inner ℝ eᵢ k| ≤ ‖k‖ := by simpa [heᵢ] using abs_real_inner_le_norm eᵢ k
    have hkj : |inner ℝ eⱼ k| ≤ ‖k‖ := by simpa [heⱼ] using abs_real_inner_le_norm eⱼ k
    calc |inner ℝ x eᵢ * inner ℝ eⱼ k + inner ℝ x eⱼ * inner ℝ eᵢ k|
        ≤ |inner ℝ x eᵢ| * |inner ℝ eⱼ k| + |inner ℝ x eⱼ| * |inner ℝ eᵢ k| := by
          simpa only [abs_mul] using
            abs_add_le (inner ℝ x eᵢ * inner ℝ eⱼ k) (inner ℝ x eⱼ * inner ℝ eᵢ k)
      _ ≤ ‖x‖ * ‖k‖ + ‖x‖ * ‖k‖ := add_le_add (by gcongr) (by gcongr)
      _ = 2 * ‖x‖ * ‖k‖ := by ring
      _ ≤ 2 * japaneseBracket x ^ 3 * ‖k‖ := by
          have : ‖x‖ ≤ japaneseBracket x ^ 3 := by
            calc ‖x‖ ≤ japaneseBracket x := hnx
              _ = japaneseBracket x * 1 * 1 := by ring
              _ ≤ japaneseBracket x * japaneseBracket x * japaneseBracket x := by gcongr
              _ = japaneseBracket x ^ 3 := by ring
          gcongr
      _ = 2 * ‖k‖ * japaneseBracket x ^ 3 := by ring
  have htri : ∀ a b c : ℝ, |a - (b + c)| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_sub a (b + c), abs_add_le b c]
  exact (htri _ _ _).trans (by linarith)

/-- Construct $C^{1/2}(\mathbb{R}^d)$ first and second partial derivative representatives for the
log-weight $\ell(x) = -c \langle x - x_0 \rangle$, with Hölder norms bounded by $5|c|$ and $12|c|$
**independent of the center $x_0$**. -/
theorem exists_holderSpace_derivs_neg_mul_japaneseBracket_sub (c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (dℓ : Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ)
      (d2ℓ : Fin d → Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ),
      (∀ i x, fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) x (EuclideanSpace.single i 1) =
        dℓ i x) ∧
      (∀ i j x, fderiv ℝ (fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = d2ℓ i j x) ∧
      (∀ i, ‖dℓ i‖ ≤ 5 * |c|) ∧
      (∀ i j, ‖d2ℓ i j‖ ≤ 12 * |c|) := by
  let ℓ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -c * japaneseBracket (z - x₀)
  have hℓ_d1 : ∀ x, fderiv ℝ ℓ x = (-c) • fderiv ℝ japaneseBracket (x - x₀) := fun x ↦ by
    have htr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x₀
    have hc1 := ((contDiff_japaneseBracket.differentiable (by simp)
      (x - x₀)).hasFDerivAt.comp x htr).const_mul (-c)
    simpa [ℓ] using hc1.fderiv
  have hℓ_d2 : ∀ x, fderiv ℝ (fderiv ℝ ℓ) x =
      (-c) • fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀) := fun x ↦ by
    have hfun : fderiv ℝ ℓ = fun z ↦ (-c) • fderiv ℝ japaneseBracket (z - x₀) := funext hℓ_d1
    rw [hfun]
    have htr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x₀
    have hc2 := (((contDiff_japaneseBracket.fderiv_right (m := 1) (by simp)).differentiable
      one_ne_zero (x - x₀)).hasFDerivAt.comp x htr).const_smul (-c)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, Pi.smul_def] using hc2.fderiv
  have htrans_iso : Isometry (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀) :=
    Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm]
  have hbuild : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (M L : ℝ≥0),
      ContDiff ℝ 1 f → (∀ y, |f y| ≤ M) → (∀ y, ‖fderiv ℝ f y‖ ≤ L) →
      ∃ F : TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ,
        (∀ x, F x = (-c) * f (x - x₀)) ∧ ‖F‖ ≤ ((M : ℝ) + (L + 2 * M : ℝ≥0)) * |c| := by
    intro f M L hf_cd hfM hfL
    have hlip : LipschitzWith L f :=
      lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ hf_cd.differentiable one_ne_zero y)
        (fun y ↦ by exact_mod_cast hfL y)
    have hhol_f : HolderWith (L + 2 * M) (1 / 2 : ℝ≥0) f := by
      have h := (hlip.lipschitzOnWith (s := Set.univ)).holderOnWith_of_norm_le
        (M := M) (α := (1 / 2 : ℝ≥0)) (fun y _ ↦ by simpa [Real.norm_eq_abs] using hfM y)
        (by norm_num)
      rwa [holderOnWith_univ] at h
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (-c) * f (x - x₀)
    have hg_cont : Continuous g :=
      continuous_const.mul (hf_cd.continuous.comp (continuous_id.sub continuous_const))
    have hg_bdd : ∀ x, ‖g x‖ ≤ (M : ℝ) * |c| := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfM (x - x₀)) (abs_nonneg c)
    have hg_hol : HolderWith ((L + 2 * M) * ‖-c‖₊) (1 / 2 : ℝ≥0) g := by
      intro x y
      have hstep := hhol_f (x - x₀) (y - x₀)
      rw [htrans_iso.edist_eq x y] at hstep
      change edist ((-c) * f (x - x₀)) ((-c) * f (y - x₀)) ≤ _
      calc edist ((-c) * f (x - x₀)) ((-c) * f (y - x₀))
          = ‖-c‖ₑ * edist (f (x - x₀)) (f (y - x₀)) := by
            rw [eDist_eq_eNorm_sub, ← mul_sub, eNorm_mul, ← eDist_eq_eNorm_sub]
        _ ≤ ‖-c‖ₑ * (↑(L + 2 * M) * edist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) := by gcongr
        _ = ↑((L + 2 * M) * ‖-c‖₊) * edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
            rw [eNorm_eq_nnNorm, ENNReal.coe_mul]; ring
    let F := TauCeti.HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup g hg_cont ((M : ℝ) * |c|) hg_bdd)
      (by
        simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hg_hol.memHolder)
    refine ⟨F, fun x ↦ by simp [F, g], ?_⟩
    have hF_norm := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith (f := F)
      (M := (M : ℝ) * |c|) (K := (L + 2 * M) * ‖-c‖₊) (by positivity)
      (fun x ↦ by simpa [F] using hg_bdd x)
      (by
        have hF_eq : (F : EuclideanSpace ℝ (Fin d) → ℝ) = g := by ext x; simp [F]
        simpa [hF_eq] using hg_hol)
    calc ‖F‖ ≤ (M : ℝ) * |c| + ↑((L + 2 * M) * ‖-c‖₊) := hF_norm
      _ = ((M : ℝ) + (L + 2 * M : ℝ≥0)) * |c| := by
          push_cast; rw [Real.norm_eq_abs, abs_neg]; ring
  have hd1_ex : ∀ i : Fin d,
      ∃ F : TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ,
        (∀ x, F x = (-c) * fderiv ℝ japaneseBracket (x - x₀) (EuclideanSpace.single i 1)) ∧
        ‖F‖ ≤ 5 * |c| := fun i ↦ by
    obtain ⟨F, hF_eq, hF_norm⟩ := hbuild
      (fun y ↦ fderiv ℝ japaneseBracket y (EuclideanSpace.single i 1)) 1 2
      ((contDiff_japaneseBracket.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)
      (fun y ↦ by
        have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ japaneseBracket y)
          (EuclideanSpace.single i 1)
        rw [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] at h1
        exact h1.trans (norm_fderiv_japaneseBracket_le y))
      (norm_fderiv_partial_japaneseBracket_le i)
    refine ⟨F, hF_eq, hF_norm.trans_eq ?_⟩
    norm_num
  have hd2_ex : ∀ i j : Fin d,
      ∃ F : TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ,
        (∀ x, F x = (-c) * fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ∧
        ‖F‖ ≤ 12 * |c| := fun i j ↦ by
    obtain ⟨F, hF_eq, hF_norm⟩ := hbuild
      (fun y ↦ fderiv ℝ (fderiv ℝ japaneseBracket) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) 2 6
      ((((contDiff_japaneseBracket.fderiv_right (m := 2) (by simp)).fderiv_right
        (m := 1) (by norm_num)).clm_apply contDiff_const).clm_apply contDiff_const)
      (fun y ↦ by
        have h1 : ‖fderiv ℝ (fderiv ℝ japaneseBracket) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)‖ ≤
            ‖fderiv ℝ (fderiv ℝ japaneseBracket) y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ *
              ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        rw [Real.norm_eq_abs, PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one] at h1
        exact h1.trans (norm_fderiv_fderiv_japaneseBracket_le y))
      (norm_fderiv_second_partial_japaneseBracket_le i j)
    refine ⟨F, hF_eq, hF_norm.trans_eq ?_⟩
    norm_num
  choose dℓ hdℓ_eq hdℓ_norm using hd1_ex
  choose d2ℓ hd2ℓ_eq hd2ℓ_norm using hd2_ex
  refine ⟨dℓ, d2ℓ, fun i x ↦ ?_, fun i j x ↦ ?_, hdℓ_norm, hd2ℓ_norm⟩
  · rw [hdℓ_eq i x, show (fun z ↦ -c * japaneseBracket (z - x₀)) = ℓ from rfl, hℓ_d1 x]
    simp [smul_eq_mul]
  · rw [hd2ℓ_eq i j x, show (fun z ↦ -c * japaneseBracket (z - x₀)) = ℓ from rfl, hℓ_d2 x]
    simp [smul_eq_mul]

private lemma integrable_japaneseBracket_rpow_mul_exp_neg_zero (γ c : ℝ) (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      japaneseBracket x ^ γ * Real.exp (-c * japaneseBracket x)) volume := by
  let N : ℕ := Nat.ceil (max γ 0) + d + 1
  have hN_ge : γ + (d : ℝ) + 1 ≤ (N : ℝ) := by
    have h1 : max γ 0 ≤ (Nat.ceil (max γ 0) : ℝ) := Nat.le_ceil _
    have h2 : γ ≤ max γ 0 := le_max_left _ _
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  have hr_gt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (N : ℝ) - γ := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hint_base : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((N : ℝ) - γ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq hr_gt
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      japaneseBracket x ^ γ * Real.exp (-c * japaneseBracket x)) :=
    (continuous_japaneseBracket_rpow γ).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_japaneseBracket))
  refine (hint_base.const_mul ((N.factorial : ℝ) / c ^ N)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hjb_pos : 0 < japaneseBracket x := japaneseBracket_pos x
  have hexp_le : Real.exp (-c * japaneseBracket x) ≤
      ((N.factorial : ℝ) / c ^ N) * japaneseBracket x ^ (-(N : ℝ)) := by
    have hpow := Real.pow_div_factorial_le_exp (c * japaneseBracket x) (by positivity) N
    have h1 : (c * japaneseBracket x) ^ N / (N.factorial : ℝ) ≤
        Real.exp (c * japaneseBracket x) := hpow
    have hpos_lhs : 0 < (c * japaneseBracket x) ^ N / (N.factorial : ℝ) := by positivity
    have hinv := inv_anti₀ hpos_lhs h1
    rw [← Real.exp_neg, ← neg_mul] at hinv
    refine hinv.trans_eq ?_
    rw [inv_div, mul_pow, div_mul_eq_div_div, Real.rpow_neg hjb_pos.le, Real.rpow_natCast]
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc japaneseBracket x ^ γ * Real.exp (-c * japaneseBracket x)
      ≤ japaneseBracket x ^ γ * (((N.factorial : ℝ) / c ^ N) * japaneseBracket x ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hjb_pos.le _)
    _ = ((N.factorial : ℝ) / c ^ N) * japaneseBracket x ^ (γ + -(N : ℝ)) := by
        rw [Real.rpow_add hjb_pos]; ring
    _ = ((N.factorial : ℝ) / c ^ N) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((N : ℝ) - γ) / 2) := by
        congr 1
        rw [japaneseBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 1; ring

/-- For any $\gamma \in \mathbb{R}$, decay rate $c > 0$, and center $x_0 \in \mathbb{R}^d$,
the exponentially damped polynomial weight $\langle x \rangle^\gamma e^{-c \langle x - x_0 \rangle}$
is integrable on $\mathbb{R}^d$. -/
theorem integrable_japaneseBracket_rpow_mul_exp_neg (γ c : ℝ) (hc : 0 < c)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      japaneseBracket x ^ γ * Real.exp (-c * japaneseBracket (x - x₀))) volume := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      japaneseBracket x ^ γ * Real.exp (-c * japaneseBracket (x - x₀))) :=
    (continuous_japaneseBracket_rpow γ).mul
      (Real.continuous_exp.comp
        (continuous_const.mul
          (continuous_japaneseBracket.comp (continuous_id.sub continuous_const))))
  by_cases hγ : 0 ≤ γ
  · have htr : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        japaneseBracket (x - x₀) ^ γ * Real.exp (-c * japaneseBracket (x - x₀))) volume :=
      Integrable.comp_sub_right (integrable_japaneseBracket_rpow_mul_exp_neg_zero γ c hc) x₀
    refine (htr.const_mul ((Real.sqrt 2 * japaneseBracket x₀) ^ γ)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (japaneseBracket_nonneg x) γ) (Real.exp_pos _).le), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (japaneseBracket_rpow_le_mul_sub hγ x x₀) (Real.exp_pos _).le
  · have htr : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-c * japaneseBracket (x - x₀))) volume := by
      simpa [Real.rpow_zero] using
        Integrable.comp_sub_right
          (integrable_japaneseBracket_rpow_mul_exp_neg_zero (d := d) 0 c hc) x₀
    refine htr.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (japaneseBracket_nonneg x) γ) (Real.exp_pos _).le)]
    have hle1 : japaneseBracket x ^ γ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (le_of_not_ge hγ)
    calc japaneseBracket x ^ γ * Real.exp (-c * japaneseBracket (x - x₀))
        ≤ 1 * Real.exp (-c * japaneseBracket (x - x₀)) :=
          mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
      _ = Real.exp (-c * japaneseBracket (x - x₀)) := one_mul _

/-- For any decay rate $c > 0$ and center $x_0 \in \mathbb{R}^d$, the exponential profile
$x \mapsto e^{-c \langle x - x_0 \rangle}$ belongs to $L^2(\mathbb{R}^d)$. -/
theorem memLp_two_exp_neg_japaneseBracket (c : ℝ) (hc : 0 < c)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * japaneseBracket (x - x₀)))
      2 volume := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-c * japaneseBracket (x - x₀))) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_japaneseBracket.comp (continuous_id.sub continuous_const)))
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hsq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-c * japaneseBracket (x - x₀)) ^ 2) =
      fun x ↦ japaneseBracket x ^ (0 : ℝ) * Real.exp (-(2 * c) * japaneseBracket (x - x₀)) := by
    ext x
    rw [Real.rpow_zero, one_mul, sq, ← Real.exp_add]
    congr 1; ring
  rw [hsq]
  exact integrable_japaneseBracket_rpow_mul_exp_neg 0 (2 * c) (by positivity) x₀

end JapaneseBracketCalculus

/-! ### Embedding $C_c^\infty(\mathbb{R}^d)$ into $C^{2, 1/2}(\mathbb{R}^d)$ -/

section CompactSupportHolder

variable {d : ℕ}

private lemma exists_norm_le_of_hasCompactSupport {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {f : E → F} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

/-- Embed a smooth compactly supported function $g \in C_c^\infty(\mathbb{R}^d)$ into
`TauCeti.CkHolderSpace 2 (1 / 2)`. -/
noncomputable def ckHolderSpaceTwoHalfOfCompactSupport
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    TauCeti.CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ :=
  TauCeti.CkHolderSpace.ofContDiff g (hg.of_le (by simp))
    (fun i _ ↦ by
      obtain ⟨C, _, hC⟩ := exists_norm_le_of_hasCompactSupport
        (hg.continuous_iteratedFDeriv (m := i) (by simp)) (hgc.iteratedFDeriv i)
      exact ⟨C, hC⟩)
    (by
      obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_hasCompactSupport
        (hg.continuous_iteratedFDeriv (m := 2) (by simp)) (hgc.iteratedFDeriv 2)
      obtain ⟨L, hL0, hL⟩ := exists_norm_le_of_hasCompactSupport
        (hg.continuous_iteratedFDeriv (m := 3) (by simp)) (hgc.iteratedFDeriv 3)
      have hhol :=
        (hg.of_le (by simp) : ContDiff ℝ (3 : ℕ) g).contDiffOn.holderOnWith_iteratedFDeriv_of_lt
          (M := ⟨M, hM0⟩) (L := ⟨L, hL0⟩) (α := (1 / 2 : ℝ≥0))
          isOpen_univ convex_univ (by norm_num : 2 < 3) (by norm_num)
          (fun x _ ↦ hM x) (fun x _ ↦ hL x)
      rw [holderOnWith_univ] at hhol
      exact hhol.memHolder)

/-- Pointwise evaluation of the `CkHolderSpace 2 (1 / 2)` embedding of a smooth compactly
supported function `g` recovers `g`. -/
@[simp]
theorem ckHolderSpaceTwoHalfOfCompactSupport_apply
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin d)) :
    ckHolderSpaceTwoHalfOfCompactSupport g hg hgc x = g x := by
  simp [ckHolderSpaceTwoHalfOfCompactSupport]

end CompactSupportHolder

/-! ### Divergence-form to non-divergence-form bridge -/

section DivergenceBridge

variable {d : ℕ}

/-- Coordinate evaluation of the Euclidean gradient:
$(\nabla w(z))_j = Dw(z)(e_j)$. -/
lemma gradient_apply_eq_fderiv_single {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (j : Fin d) :
    gradient w z j = fderiv ℝ w z (EuclideanSpace.single j 1) := by
  have h1 : inner ℝ (gradient w z) (EuclideanSpace.single j 1) =
      fderiv ℝ w z (EuclideanSpace.single j 1) := by
    simp [gradient]
  rw [real_inner_comm, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul] at h1
  exact h1

/-- Exact identity relating the divergence-form spatial operator
$\mathrm{div}_x (M(x) \nabla w(x))$ to its non-divergence expansion
$\sum_{i, j} M_{ij}(x) \partial_i \partial_j w(x)
+ \sum_j (\sum_i \partial_i M_{ij}(x)) \partial_j w(x)$. -/
theorem pointwiseDiv_toEuclideanLin_gradient_eq
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : ∀ i j, ContDiff ℝ 1 (fun z ↦ M z i j))
    (hw : ContDiff ℝ 2 w) (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv (fun z ↦ (M z).toEuclideanLin (gradient w z)) x =
      (∑ i : Fin d, ∑ j : Fin d,
          M x i j * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) +
        ∑ j : Fin d,
          (∑ i : Fin d, fderiv ℝ (fun z ↦ M z i j) x (EuclideanSpace.single i 1)) *
            fderiv ℝ w x (EuclideanSpace.single j 1) := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (M z).toEuclideanLin (gradient w z)
  have hcoord : ∀ i z, F z i =
      ∑ j : Fin d, M z i j * fderiv ℝ w z (EuclideanSpace.single j 1) := fun i z ↦ by
    simp only [F, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gradient_apply_eq_fderiv_single j]
  have hF_eq : F = fun z ↦ ∑ i : Fin d, (F z i) • EuclideanSpace.single i 1 := by
    ext z i
    simp [Finset.sum_apply, Pi.single_apply]
  have hterm_hasFDeriv : ∀ i j : Fin d,
      HasFDerivAt (fun z ↦ M z i j * fderiv ℝ w z (EuclideanSpace.single j 1))
        (M x i j • ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
            (fderiv ℝ (fderiv ℝ w) x)) +
          (fderiv ℝ w x (EuclideanSpace.single j 1)) • fderiv ℝ (fun z ↦ M z i j) x) x := by
    intro i j
    have hdM : HasFDerivAt (fun z ↦ M z i j) (fderiv ℝ (fun z ↦ M z i j) x) x :=
      ((hM i j).differentiable one_ne_zero x).hasFDerivAt
    have hdW : HasFDerivAt (fun z ↦ fderiv ℝ w z (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ w) x)) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x
          (((hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt)
    exact hdM.mul hdW
  have hcoord_hasFDeriv : ∀ i : Fin d,
      HasFDerivAt (fun z ↦ F z i)
        (∑ j : Fin d,
          (M x i j • ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
              (fderiv ℝ (fderiv ℝ w) x)) +
            (fderiv ℝ w x (EuclideanSpace.single j 1)) • fderiv ℝ (fun z ↦ M z i j) x)) x := by
    intro i
    have hfun : (fun z ↦ F z i) =
        fun z ↦ ∑ j : Fin d, M z i j * fderiv ℝ w z (EuclideanSpace.single j 1) :=
      funext (hcoord i)
    rw [hfun]
    exact HasFDerivAt.fun_sum fun j _ ↦ hterm_hasFDeriv i j
  have hF_diff : DifferentiableAt ℝ F x := by
    rw [hF_eq]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (hcoord_hasFDeriv i).differentiableAt.smul (differentiableAt_const _)
  rw [show (fun z ↦ (M z).toEuclideanLin (gradient w z)) = F from rfl,
    pointwiseDiv_eq_sum hF_diff]
  have hsum : ∀ i : Fin d, fderiv ℝ (fun z ↦ F z i) x (EuclideanSpace.single i 1) =
      (∑ j : Fin d, M x i j * fderiv ℝ (fderiv ℝ w) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ j : Fin d, fderiv ℝ (fun z ↦ M z i j) x (EuclideanSpace.single i 1) *
          fderiv ℝ w x (EuclideanSpace.single j 1) := fun i ↦ by
    rw [(hcoord_hasFDeriv i).fderiv]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp_rw [hsum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]

end DivergenceBridge

/-! ### Dominated convergence helpers in $L^1$ and $L^2$ -/

section DominatedLpHelpers

variable {d : ℕ}

/-- Dominated convergence in $L^1(\mathbb{R}^d)$: if `f t` is eventually a.e. strongly measurable,
eventually dominated a.e. in norm by an integrable `bound`, and converges a.e. to `0` along a
countably generated filter `l`, then `eLpNorm (f t) 1 volume` tends to `0`. -/
theorem tendsto_eLpNorm_one_zero_of_dominated {E : Type*} [NormedAddCommGroup E]
    {l : Filter ℝ} [l.IsCountablyGenerated] {f : ℝ → EuclideanSpace ℝ (Fin d) → E}
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmeas : ∀ᶠ t in l, AEStronglyMeasurable (f t) volume)
    (hint : Integrable bound volume)
    (hbound : ∀ᶠ t in l, ∀ᵐ x ∂volume, ‖f t x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun t ↦ f t x) l (𝓝 0)) :
    Tendsto (fun t ↦ eLpNorm (f t) 1 volume) l (𝓝 0) := by
  have hint_norm : Tendsto (fun t ↦ ∫ x, ‖f t x‖ ∂volume) l (𝓝 0) := by
    have h0 : (∫ x : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂volume) = 0 := integral_zero _ _
    rw [← h0]
    exact tendsto_integral_filter_of_dominated_convergence bound
      (hmeas.mono fun _ h ↦ h.norm)
      (hbound.mono fun _ h ↦ h.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
      hint (hlim.mono fun x hx ↦ by simpa using hx.norm)
  have hofReal : Tendsto (fun t ↦ ENNReal.ofReal (∫ x, ‖f t x‖ ∂volume)) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hint_norm
  refine hofReal.congr' ?_
  filter_upwards [hmeas, hbound] with t ht_m ht_b
  have hft_int : Integrable (fun x ↦ ‖f t x‖) volume :=
    hint.mono' ht_m.norm (ht_b.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  rw [eLpNorm_one_eq_lintegral_eNorm ht_m,
    ofReal_integral_eq_lintegral_ofReal hft_int (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [ofReal_norm]

/-- Dominated convergence in $L^2(\mathbb{R}^d)$: if `f t` is eventually a.e. strongly measurable,
`‖f t x‖ ^ 2` is eventually dominated a.e. by an integrable `bound`, and `f t x` tends a.e. to `0`
along a countably generated filter `l`, then `eLpNorm (f t) 2 volume` tends to `0`. -/
theorem tendsto_eLpNorm_two_zero_of_dominated {E : Type*} [NormedAddCommGroup E]
    {l : Filter ℝ} [l.IsCountablyGenerated] {f : ℝ → EuclideanSpace ℝ (Fin d) → E}
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmeas : ∀ᶠ t in l, AEStronglyMeasurable (f t) volume)
    (hint : Integrable bound volume)
    (hbound : ∀ᶠ t in l, ∀ᵐ x ∂volume, ‖f t x‖ ^ 2 ≤ bound x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun t ↦ f t x) l (𝓝 0)) :
    Tendsto (fun t ↦ eLpNorm (f t) 2 volume) l (𝓝 0) := by
  have hint_sq : Tendsto (fun t ↦ ∫ x, ‖f t x‖ ^ 2 ∂volume) l (𝓝 0) := by
    have h0 : (∫ x : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂volume) = 0 := integral_zero _ _
    rw [← h0]
    exact tendsto_integral_filter_of_dominated_convergence bound
      (hmeas.mono fun _ h ↦ h.norm.pow 2)
      (hbound.mono fun _ h ↦ h.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hx)
      hint (hlim.mono fun x hx ↦ by simpa using hx.norm.pow 2)
  have hrpow : Tendsto (fun t ↦ (ENNReal.ofReal (∫ x, ‖f t x‖ ^ 2 ∂volume)) ^ ((1 : ℝ) / 2))
      l (𝓝 0) := by
    have h1 := ((ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).comp
      ENNReal.continuous_ofReal).tendsto 0
    simpa only [Function.comp_def, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h1.comp hint_sq
  refine hrpow.congr' ?_
  filter_upwards [hmeas, hbound] with t ht_m ht_b
  have hft_int : Integrable (fun x ↦ ‖f t x‖ ^ 2) volume :=
    hint.mono' (ht_m.norm.pow 2) (ht_b.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hx)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) ht_m,
    ofReal_integral_eq_lintegral_ofReal hft_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast]
  norm_num

end DominatedLpHelpers

end TauCeti.PDE
