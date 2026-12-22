module

public import PaperLib.Analysis.PDE.KimuraDrift.Basic
public import PaperLib.Analysis.Spectral.CompactCoercive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.Distribution.DuBoisReymond
public import TauCeti.Analysis.Sobolev.RellichKondrachov
public import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Sturm–Liouville Variational Space and Spectral Basis for Kimura Selection Drift

Weighted Sturm–Liouville variational formulation, compact Sobolev embedding, complete
orthonormal eigenbasis, and weak-to-classical Volterra flux identity for the degenerate
one-dimensional Kimura diffusion with natural selection drift
$M(x) = x(1 - x)(\eta x + \beta)$ on $[0, 1]$.

## Main declarations

* `KimuraDrift.kimuraInterval`, `KimuraDrift.KimuraH10`, `KimuraDrift.KimuraW12`,
  `KimuraDrift.kimuraContRep`: energy space $H^1_0(0, 1)$, continuous boundary-clamped
  representative, and boundary Cauchy–Schwarz estimates.
* `KimuraDrift.kimuraPotential`, `KimuraDrift.kimuraWeight`, `KimuraDrift.kimuraWeightMeasure`,
  `KimuraDrift.KimuraL2`: selection drift potential $U(x) = -\frac{\eta}{2}x^2 - \beta x$,
  singular Sturm–Liouville weight $w(x) = e^{-U(x)} / (x(1 - x))$, and weighted Hilbert space
  $L^2((0, 1), w\,dx)$.
* `KimuraDrift.kimuraEmbed`, `KimuraDrift.kimuraForm`: compact dense-range embedding
  $H^1_0(0, 1) \hookrightarrow L^2((0, 1), w\,dx)$ and symmetric coercive Dirichlet form
  $B(u, v) = \int_0^1 e^{-U(x)} u'(x) v'(x)\,dx$.
* `KimuraDrift.eigenEtaLpBasis`, `KimuraDrift.kimuraEigenval`, `KimuraDrift.eigenEtaV`,
  `KimuraDrift.eigenEta`, `KimuraDrift.eigenAlphaRaw`,
  `KimuraDrift.exists_const_ae_eq_exp_neg_potential_mul_gradient_eigenEtaV`:
  complete $\mathbb{N}$-indexed spectral sequence $0 < \lambda_0 \le \lambda_1 \le \cdots$,
  primal eigenfunctions $\eta_j$, interior dual modes $\alpha_j^{\mathrm{raw}} = w \eta_j$, and
  almost-everywhere Volterra flux identity.

## References

* Chenghua Duan, Chun Liu, Xingye Yue, *The Cumulative Distribution Function Based Method for
  Random Drift Model*, arXiv:2310.17117 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KimuraDrift

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti.PDE
open scoped ENNReal NNReal ContDiff InnerProductSpace Distributions Interval

/-! ### Sobolev space $H^1_0(0, 1)$ and boundary estimates -/

/-- The open unit interval $(0, 1)$ as an open subset of $\mathbb{R}$. -/
abbrev kimuraInterval : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Homogeneous Sobolev space $H^1_0(0, 1) = W^{1,2}_0(0, 1)$ on the open unit interval. -/
abbrev KimuraH10 := TauCeti.W1p0 (volume : Measure ℝ) kimuraInterval 2

/-- Ambient Sobolev space $W^{1,2}(0, 1)$ on the open unit interval. -/
abbrev KimuraW12 := TauCeti.W1p (volume : Measure ℝ) kimuraInterval 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

/-- Continuous linear trace-representative map $H^1_0(0, 1) \to C([0, 1], \mathbb{R})$. -/
def kimuraContRepCLM : KimuraH10 →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := 2) (a := (0 : ℝ)) (b := 1) zero_lt_one).comp
    (TauCeti.w1p0Submodule (volume : Measure ℝ) kimuraInterval 2).toSubmodule.subtypeL

/-- Pointwise continuous representative $\mathbb{R} \to \mathbb{R}$ of $u \in H^1_0(0, 1)$,
clamped outside $[0, 1]$. -/
def kimuraContRep (u : KimuraH10) (x : ℝ) : ℝ :=
  kimuraContRepCLM u (projIcc (0 : ℝ) 1 zero_le_one x)

lemma kimuraContRep_def (u : KimuraH10) (x : ℝ) :
    kimuraContRep u x = kimuraContRepCLM u (projIcc (0 : ℝ) 1 zero_le_one x) := rfl

/-- Continuity of `kimuraContRep u` on $\mathbb{R}$. -/
theorem continuous_kimuraContRep (u : KimuraH10) : Continuous (kimuraContRep u) :=
  (kimuraContRepCLM u).continuous.comp continuous_projIcc

private theorem intervalRep_zero (u : KimuraH10) :
    TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one (u : KimuraW12)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.property
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.fst htr

private theorem intervalRep_one (u : KimuraH10) :
    TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one (u : KimuraW12)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.property
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.snd htr

@[simp]
lemma kimuraContRep_zero (u : KimuraH10) : kimuraContRep u 0 = 0 := by
  rw [kimuraContRep_def, projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
  exact intervalRep_zero u

@[simp]
lemma kimuraContRep_one (u : KimuraH10) : kimuraContRep u 1 = 0 := by
  rw [kimuraContRep_def, projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)]
  exact intervalRep_one u

/-- Almost-everywhere agreement of the Sobolev value of $u$ with `kimuraContRep u` on $(0, 1)$. -/
theorem value_ae_eq_kimuraContRep (u : KimuraH10) :
    TauCeti.W1p.value (u : KimuraW12) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] kimuraContRep u :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) zero_lt_one (u : KimuraW12)

/-- Fundamental theorem of calculus from $0$ for `kimuraContRep u` on $[0, 1]$. -/
theorem kimuraContRep_eq_integral_gradient (u : KimuraH10) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kimuraContRep u x = ∫ t in (0 : ℝ)..x, TauCeti.W1p.gradient (u : KimuraW12) t := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2) zero_lt_one
    (u : KimuraW12) ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨x, hx⟩
  rw [intervalRep_zero u, sub_zero] at hftc
  rw [kimuraContRep_def, projIcc_of_mem zero_le_one hx]
  exact hftc.symm

private theorem kimuraContRep_eq_neg_integral_gradient (u : KimuraH10) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    kimuraContRep u x = -(∫ t in x..(1 : ℝ), TauCeti.W1p.gradient (u : KimuraW12) t) := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2) zero_lt_one
    (u : KimuraW12) ⟨x, hx⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
  rw [intervalRep_one u, zero_sub] at hftc
  change kimuraContRepCLM u (projIcc (0 : ℝ) 1 zero_le_one x) = _
  rw [projIcc_of_mem zero_le_one hx]
  change TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one (u : KimuraW12) ⟨x, hx⟩ = _
  linarith

lemma kimuraContRep_add (u v : KimuraH10) (x : ℝ) :
    kimuraContRep (u + v) x = kimuraContRep u x + kimuraContRep v x := by
  simp only [kimuraContRep_def, map_add, add_apply]

lemma kimuraContRep_smul (c : ℝ) (u : KimuraH10) (x : ℝ) :
    kimuraContRep (c • u) x = c * kimuraContRep u x := by
  simp only [kimuraContRep_def, map_smul, smul_apply, smul_eq_mul]

private theorem integral_gradient_sq_eq (u : KimuraH10) :
    ∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient (u : KimuraW12) x) ^ 2 =
      ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 := by
  have h : ∫ x in Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient (u : KimuraW12) x‖ ^ 2 =
      ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 :=
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u : KimuraW12)
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private theorem sq_setIntegral_Ioc_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc a b)) (hgsq : IntegrableOn (fun t ↦ g t ^ 2) (Ioc a b)) :
    (∫ t in Ioc a b, g t) ^ 2 ≤ (b - a) * ∫ t in Ioc a b, g t ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Ioc a b)) := by
    rw [htwo]; exact memLp_const (1 : ℝ)
  have h2 : MemLp g (ENNReal.ofReal 2) (volume.restrict (Ioc a b)) := by
    rw [htwo]
    exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
      (hgsq.congr_fun (fun t _ ↦ by simp [Real.norm_eq_abs, sq_abs]) measurableSet_Ioc)
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun t ↦ abs_nonneg (g t)) h1 h2.abs
  have hle_abs : |∫ t in Ioc a b, g t| ≤ ∫ t in Ioc a b, 1 * |g t| := by
    simpa only [one_mul, Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm g
  have hnn : 0 ≤ (∫ _t in Ioc a b, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
      (∫ t in Ioc a b, |g t| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by positivity
  have hsq : |∫ t in Ioc a b, g t| ^ 2 ≤
      ((∫ _t in Ioc a b, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫ t in Ioc a b, |g t| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hnn]; exact hle_abs.trans hholder)
  rw [sq_abs, mul_pow] at hsq
  have h2nn : 0 ≤ ∫ t in Ioc a b, g t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hp1 : ((∫ _t in Ioc a b, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 =
      ∫ _t in Ioc a b, (1 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hp2 : ((∫ t in Ioc a b, |g t| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 =
      ∫ t in Ioc a b, g t ^ 2 := by
    have hcongr : ∫ t in Ioc a b, |g t| ^ (2 : ℝ) = ∫ t in Ioc a b, g t ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [Real.rpow_two, sq_abs]
    rw [hcongr, ← Real.rpow_natCast, ← Real.rpow_mul h2nn]
    norm_num
  have hone : ∫ _t in Ioc a b, (1 : ℝ) ^ 2 = b - a := by simp [hab]
  rwa [hp1, hp2, hone] at hsq

private theorem gradient_integrableOn (u : KimuraH10) :
    IntegrableOn (TauCeti.W1p.gradient (u : KimuraW12)) (Ioo (0 : ℝ) 1) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  exact (Lp.memLp (TauCeti.W1p.gradient (u : KimuraW12))).integrable one_le_two

private theorem gradient_sq_integrableOn (u : KimuraH10) :
    IntegrableOn (fun t ↦ (TauCeti.W1p.gradient (u : KimuraW12) t) ^ 2) (Ioo (0 : ℝ) 1) := by
  have h : IntegrableOn (fun t ↦ ‖TauCeti.W1p.gradient (u : KimuraW12) t‖ ^ 2) (Ioo (0 : ℝ) 1) :=
    (Lp.memLp (TauCeti.W1p.gradient (u : KimuraW12))).norm.integrable_sq
  exact h.congr_fun (fun t _ ↦ by simp [Real.norm_eq_abs, sq_abs]) measurableSet_Ioo

private theorem kimuraContRep_sq_le_Ioc (u : KimuraH10) {a b : ℝ} (hab : a ≤ b)
    (hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1) :
    (∫ t in a..b, TauCeti.W1p.gradient (u : KimuraW12) t) ^ 2 ≤
      (b - a) * ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 := by
  let g : ℝ → ℝ := TauCeti.W1p.gradient (u : KimuraW12)
  have hg_Ioc : IntegrableOn g (Ioc a b) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).2 ((gradient_integrableOn u).mono_set hsub)
  have hsq_Ioc : IntegrableOn (fun t ↦ g t ^ 2) (Ioc a b) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).2 ((gradient_sq_integrableOn u).mono_set hsub)
  have hmono : ∫ t in Ioc a b, g t ^ 2 ≤ ∫ t in Ioo (0 : ℝ) 1, g t ^ 2 := by
    rw [integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set (gradient_sq_integrableOn u) (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub)
  rw [intervalIntegral.integral_of_le hab]
  calc (∫ t in Ioc a b, g t) ^ 2
      ≤ (b - a) * ∫ t in Ioc a b, g t ^ 2 := sq_setIntegral_Ioc_le hab hg_Ioc hsq_Ioc
    _ ≤ (b - a) * ∫ t in Ioo (0 : ℝ) 1, g t ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 hab)
    _ = (b - a) * ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 := by rw [integral_gradient_sq_eq]

private theorem kimuraContRep_sq_le_mul_norm_gradient_sq (u : KimuraH10) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (kimuraContRep u x) ^ 2 ≤ x * ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 := by
  rw [kimuraContRep_eq_integral_gradient u hx]
  simpa using kimuraContRep_sq_le_Ioc u hx.1 (Ioo_subset_Ioo_right hx.2)

private theorem kimuraContRep_sq_le_one_sub_mul_norm_gradient_sq (u : KimuraH10) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (kimuraContRep u x) ^ 2 ≤ (1 - x) * ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 := by
  rw [kimuraContRep_eq_neg_integral_gradient u hx, neg_sq]
  exact kimuraContRep_sq_le_Ioc u hx.2 (Ioo_subset_Ioo_left hx.1)

/-- Two-endpoint boundary bound $|u(x)|^2 \le 2 x(1 - x)\|u'\|_2^2$ for $u \in H^1_0(0, 1)$. -/
theorem kimuraContRep_sq_le_two_mul_x_one_sub_mul_norm_gradient_sq (u : KimuraH10) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (kimuraContRep u x) ^ 2 ≤
      2 * (x * (1 - x)) * ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 := by
  by_cases hhalf : x ≤ 1 / 2
  · exact (kimuraContRep_sq_le_mul_norm_gradient_sq u hx).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [hx.1]) (sq_nonneg _))
  · exact (kimuraContRep_sq_le_one_sub_mul_norm_gradient_sq u hx).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [hx.2]) (sq_nonneg _))

private theorem norm_sq_le_two_mul_norm_gradient_sq (u : KimuraH10) :
    ‖u‖ ^ 2 ≤ 2 * ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 := by
  have hv : ∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.value (u : KimuraW12) x) ^ 2 =
      ‖TauCeti.W1p.value (u : KimuraW12)‖ ^ 2 :=
    TauCeti.W1p.integral_value_sq_eq_norm_value_sq (u : KimuraW12)
  have hpoinc : ‖TauCeti.W1p.value (u : KimuraW12)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 := by
    rw [← hv, integral_congr_ae ((value_ae_eq_kimuraContRep u).mono fun x hx ↦ by rw [hx])]
    have hint1 : IntegrableOn (fun x ↦ (kimuraContRep u x) ^ 2) (Ioo (0 : ℝ) 1) :=
      ((continuous_kimuraContRep u).pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun _ : ℝ ↦ ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2)
        (Ioo (0 : ℝ) 1) := continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc ∫ x in Ioo (0 : ℝ) 1, (kimuraContRep u x) ^ 2
        ≤ ∫ _x in Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 :=
          setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun x hx ↦
            (kimuraContRep_sq_le_mul_norm_gradient_sq u (Ioo_subset_Icc_self hx)).trans
              (by nlinarith [hx.2, sq_nonneg ‖TauCeti.W1p.gradient (u : KimuraW12)‖])
      _ = ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 := by simp
  change ‖(u : KimuraW12)‖ ^ 2 ≤ _
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  linarith

/-! ### Selection potential, Sturm–Liouville weight, and weighted $L^2$ space -/

/-- Selection drift potential $U_{\eta,\beta}(x) = -\frac{\eta}{2}x^2 - \beta x$ satisfying
$U_{\eta,\beta}'(x) = -(\eta x + \beta)$. -/
def kimuraPotential (η β x : ℝ) : ℝ := -(η / 2) * x ^ 2 - β * x

lemma kimuraPotential_def (η β : ℝ) :
    kimuraPotential η β = fun x ↦ -(η / 2) * x ^ 2 - β * x := rfl

@[simp]
lemma kimuraPotential_apply (η β x : ℝ) :
    kimuraPotential η β x = -(η / 2) * x ^ 2 - β * x := rfl

/-- Smoothness of `kimuraPotential η β` on $\mathbb{R}$. -/
theorem contDiff_kimuraPotential (η β : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (kimuraPotential η β) := by
  rw [kimuraPotential_def]
  exact (contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul contDiff_id)

/-- Derivative of `kimuraPotential η β` at any $x \in \mathbb{R}$. -/
theorem hasDerivAt_kimuraPotential (η β x : ℝ) :
    HasDerivAt (kimuraPotential η β) (-(η * x + β)) x := by
  rw [kimuraPotential_def]
  exact ((((hasDerivAt_id x).fun_pow 2).const_mul (-(η / 2))).fun_sub
    ((hasDerivAt_id x).const_mul β)).congr_deriv (by simp; ring)

@[simp]
lemma deriv_kimuraPotential (η β x : ℝ) :
    deriv (kimuraPotential η β) x = -(η * x + β) :=
  (hasDerivAt_kimuraPotential η β x).deriv

/-- Singular Sturm–Liouville weight $w_{\eta,\beta}(x) = e^{-U_{\eta,\beta}(x)} / (x(1 - x))$. -/
def kimuraWeight (η β x : ℝ) : ℝ :=
  Real.exp (-kimuraPotential η β x) / kimuraDiffCoeff x

lemma kimuraWeight_def (η β x : ℝ) :
    kimuraWeight η β x = Real.exp (-kimuraPotential η β x) / kimuraDiffCoeff x := rfl

/-- Weighted reference measure $\mu_w = w_{\eta,\beta}(x)\,dx|_{(0,1)}$. -/
def kimuraWeightMeasure (η β : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (kimuraWeight η β x)

lemma kimuraWeightMeasure_def (η β : ℝ) :
    kimuraWeightMeasure η β =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (kimuraWeight η β x) :=
  rfl

/-- Weighted Hilbert space $L^2((0, 1), \mu_w)$. -/
abbrev KimuraL2 (η β : ℝ) := Lp ℝ 2 (kimuraWeightMeasure η β)

/-- Uniform positive lower and upper bounds on $e^{-U_{\eta,\beta}(x)}$ over $[0, 1]$. -/
theorem exists_exp_neg_potential_bounds (η β : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        m ≤ Real.exp (-kimuraPotential η β x) ∧ Real.exp (-kimuraPotential η β x) ≤ M := by
  have hcont : ContinuousOn (fun x ↦ Real.exp (-kimuraPotential η β x)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (contDiff_kimuraPotential η β (n := 0)).continuous.neg).continuousOn
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨xmin, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨xmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  exact ⟨Real.exp (-kimuraPotential η β xmin), Real.exp (-kimuraPotential η β xmax),
    Real.exp_pos _, Real.exp_pos _, fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

/-- Two-sided singular weight bounds $m / (x(1 - x)) \le w(x) \le M / (x(1 - x))$ on $(0, 1)$. -/
theorem exists_kimuraWeight_bounds (η β : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ x ∈ Ioo (0 : ℝ) 1,
        m / (x * (1 - x)) ≤ kimuraWeight η β x ∧ kimuraWeight η β x ≤ M / (x * (1 - x)) := by
  obtain ⟨m, M, hm, hM, he⟩ := exists_exp_neg_potential_bounds η β
  refine ⟨m, M, hm, hM, fun x hx ↦ ?_⟩
  have hex := he x (Ioo_subset_Icc_self hx)
  have hpx : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
  rw [kimuraWeight_def, kimuraDiffCoeff_apply]
  exact ⟨div_le_div_of_nonneg_right hex.1 hpx.le, div_le_div_of_nonneg_right hex.2 hpx.le⟩

/-- Strict positivity of `kimuraWeight η β` on $(0, 1)$. -/
theorem kimuraWeight_pos (η β : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < kimuraWeight η β x :=
  div_pos (Real.exp_pos _) (kimuraDiffCoeff_pos hx)

/-- Continuity of `kimuraWeight η β` on $(0, 1)$. -/
theorem continuousOn_kimuraWeight (η β : ℝ) :
    ContinuousOn (kimuraWeight η β) (Ioo (0 : ℝ) 1) :=
  (Real.continuous_exp.comp
    (contDiff_kimuraPotential η β (n := 0)).continuous.neg).continuousOn.div
    (contDiff_kimuraDiffCoeff (n := 0)).continuous.continuousOn
    fun _ hx ↦ (kimuraDiffCoeff_pos hx).ne'

/-- `AEMeasurable` property of the `ENNReal` Sturm–Liouville weight on $(0, 1)$. -/
theorem aemeasurable_ofReal_kimuraWeight (η β : ℝ) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (kimuraWeight η β x))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_kimuraWeight η β)).aemeasurable
    measurableSet_Ioo

/-- Mutual absolute continuity of `kimuraWeightMeasure η β` and Lebesgue measure on $(0, 1)$. -/
theorem ae_kimuraWeightMeasure_iff (η β : ℝ) {p : ℝ → Prop} :
    (∀ᵐ x ∂kimuraWeightMeasure η β, p x) ↔ ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), p x := by
  rw [kimuraWeightMeasure_def, ae_withDensity_iff' (aemeasurable_ofReal_kimuraWeight η β)]
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.mono fun _ hx _ ↦ hx⟩
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxmem
  exact hx (ENNReal.ofReal_pos.mpr (kimuraWeight_pos η β hxmem)).ne'

/-- Integral representation of the weighted inner product on `KimuraL2 η β`. -/
theorem inner_kimuraL2_eq (η β : ℝ) (f g : KimuraL2 η β) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, kimuraWeight η β x * (f x * g x) := by
  rw [L2.inner_def]
  change ∫ x, inner ℝ (f x) (g x) ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      fun y ↦ ENNReal.ofReal (kimuraWeight η β y)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_ofReal_kimuraWeight η β)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul,
    ENNReal.toReal_ofReal (kimuraWeight_pos η β hx).le, mul_comm (g x) (f x)]

/-- Integral representation of the squared norm on `KimuraL2 η β`. -/
theorem norm_sq_kimuraL2_eq (η β : ℝ) (f : KimuraL2 η β) :
    ‖f‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, kimuraWeight η β x * (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_kimuraL2_eq η β]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

/-- Criterion for membership in $L^2((0, 1), \mu_w)$ in terms of Lebesgue integrability. -/
theorem memLp_two_kimuraWeightMeasure_iff (η β : ℝ)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp f 2 (kimuraWeightMeasure η β) ↔
      IntegrableOn (fun x ↦ kimuraWeight η β x * (f x) ^ 2) (Ioo (0 : ℝ) 1) := by
  have hmeas : AEStronglyMeasurable f (kimuraWeightMeasure η β) :=
    hf.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hmeas, kimuraWeightMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' (aemeasurable_ofReal_kimuraWeight η β)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs,
    ENNReal.toReal_ofReal (kimuraWeight_pos η β hx).le]

/-! ### Compact dense-range embedding and coercive Dirichlet form -/

/-- Integrability of $w(x) u(x)^2$ on $(0, 1)$ for every $u \in H^1_0(0, 1)$. -/
theorem integrableOn_kimuraWeight_mul_sq (η β : ℝ) (u : KimuraH10) :
    IntegrableOn (fun x ↦ kimuraWeight η β x * (kimuraContRep u x) ^ 2) (Ioo (0 : ℝ) 1) := by
  obtain ⟨_, M, _, hM, hw⟩ := exists_kimuraWeight_bounds η β
  set G := ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2
  have hconst : IntegrableOn (fun _ : ℝ ↦ 2 * M * G) (Ioo (0 : ℝ) 1) :=
    continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmeas : AEStronglyMeasurable (fun x ↦ kimuraWeight η β x * (kimuraContRep u x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((continuousOn_kimuraWeight η β).mul
      ((continuous_kimuraContRep u).pow 2).continuousOn).aestronglyMeasurable measurableSet_Ioo
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hpx : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kimuraWeight_pos η β hx).le (sq_nonneg _))]
  calc kimuraWeight η β x * (kimuraContRep u x) ^ 2
      ≤ (M / (x * (1 - x))) * (2 * (x * (1 - x)) * G) :=
        mul_le_mul (hw x hx).2
          (kimuraContRep_sq_le_two_mul_x_one_sub_mul_norm_gradient_sq u (Ioo_subset_Icc_self hx))
          (sq_nonneg _) (div_nonneg hM.le hpx.le)
    _ = 2 * M * G := by rw [div_mul_eq_mul_div, div_eq_iff hpx.ne']; ring

/-- Weighted $L^2$ membership of `kimuraContRep u` for $u \in H^1_0(0, 1)$. -/
theorem memLp_kimuraContRep (η β : ℝ) (u : KimuraH10) :
    MemLp (kimuraContRep u) 2 (kimuraWeightMeasure η β) :=
  (memLp_two_kimuraWeightMeasure_iff η β
    (continuous_kimuraContRep u).aestronglyMeasurable).2 (integrableOn_kimuraWeight_mul_sq η β u)

private theorem weighted_tail_le (η β : ℝ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ∀ u : KimuraH10,
      ∫ x in Ioo (0 : ℝ) δ ∪ Ioo (1 - δ) 1, kimuraWeight η β x * (kimuraContRep u x) ^ 2 ≤
        C * δ * ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 := by
  obtain ⟨_, M, _, hM, hw⟩ := exists_kimuraWeight_bounds η β
  refine ⟨4 * M, by positivity, fun {δ} hδ0 hδhalf u ↦ ?_⟩
  have hsubL : Ioo (0 : ℝ) δ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (by linarith)
  have hsubR : Ioo (1 - δ) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left (by linarith)
  have hdisj : Disjoint (Ioo (0 : ℝ) δ) (Ioo (1 - δ) 1) :=
    Set.disjoint_left.2 fun _ hxL hxR ↦ by linarith [hxL.2, hxR.1]
  have hint_all := integrableOn_kimuraWeight_mul_sq η β u
  rw [setIntegral_union hdisj measurableSet_Ioo (hint_all.mono_set hsubL) (hint_all.mono_set hsubR)]
  set G := ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1,
      kimuraWeight η β x * (kimuraContRep u x) ^ 2 ≤ 2 * M * G := fun x hx ↦ by
    have hpx : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
    calc kimuraWeight η β x * (kimuraContRep u x) ^ 2
        ≤ (M / (x * (1 - x))) * (2 * (x * (1 - x)) * G) :=
          mul_le_mul (hw x hx).2
            (kimuraContRep_sq_le_two_mul_x_one_sub_mul_norm_gradient_sq u (Ioo_subset_Icc_self hx))
            (sq_nonneg _) (div_nonneg hM.le hpx.le)
      _ = 2 * M * G := by rw [div_mul_eq_mul_div, div_eq_iff hpx.ne']; ring
  have hI_L : ∫ x in Ioo (0 : ℝ) δ, kimuraWeight η β x * (kimuraContRep u x) ^ 2 ≤
      δ * (2 * M * G) := by
    have hc : IntegrableOn (fun _ : ℝ ↦ 2 * M * G) (Ioo (0 : ℝ) δ) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc ∫ x in Ioo (0 : ℝ) δ, kimuraWeight η β x * (kimuraContRep u x) ^ 2
        ≤ ∫ _x in Ioo (0 : ℝ) δ, 2 * M * G :=
          setIntegral_mono_on (hint_all.mono_set hsubL) hc measurableSet_Ioo fun x hx ↦
            hbound x (hsubL hx)
      _ = δ * (2 * M * G) := by simp [hδ0]
  have hI_R : ∫ x in Ioo (1 - δ) 1, kimuraWeight η β x * (kimuraContRep u x) ^ 2 ≤
      δ * (2 * M * G) := by
    have hc : IntegrableOn (fun _ : ℝ ↦ 2 * M * G) (Ioo (1 - δ) 1) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc ∫ x in Ioo (1 - δ) 1, kimuraWeight η β x * (kimuraContRep u x) ^ 2
        ≤ ∫ _x in Ioo (1 - δ) 1, 2 * M * G :=
          setIntegral_mono_on (hint_all.mono_set hsubR) hc measurableSet_Ioo fun x hx ↦
            hbound x (hsubR hx)
      _ = δ * (2 * M * G) := by simp [hδ0]
  linarith

/-- Underlying linear map for the embedding $H^1_0(0, 1) \to L^2((0, 1), \mu_w)$. -/
def kimuraEmbedₗ (η β : ℝ) : KimuraH10 →ₗ[ℝ] KimuraL2 η β where
  toFun u := (memLp_kimuraContRep η β u).toLp (kimuraContRep u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_kimuraContRep η β (u + v)).coeFn_toLp,
      Lp.coeFn_add ((memLp_kimuraContRep η β u).toLp (kimuraContRep u))
        ((memLp_kimuraContRep η β v).toLp (kimuraContRep v)),
      (memLp_kimuraContRep η β u).coeFn_toLp, (memLp_kimuraContRep η β v).coeFn_toLp]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, kimuraContRep_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(memLp_kimuraContRep η β (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_kimuraContRep η β u).toLp (kimuraContRep u)),
      (memLp_kimuraContRep η β u).coeFn_toLp] with x h1 h2 h3
    simp only [RingHom.id_apply, Pi.smul_apply] at h2 ⊢
    rw [h1, h2, h3, smul_eq_mul, kimuraContRep_smul]

/-- Operator norm bound for `kimuraEmbedₗ η β`. -/
theorem kimuraEmbedₗ_bound (η β : ℝ) (u : KimuraH10) :
    ‖kimuraEmbedₗ η β u‖ ≤
      Real.sqrt (2 * (exists_kimuraWeight_bounds η β).choose_spec.choose) * ‖u‖ := by
  set M : ℝ := (exists_kimuraWeight_bounds η β).choose_spec.choose
  have hspec := (exists_kimuraWeight_bounds η β).choose_spec.choose_spec
  have hM : 0 < M := hspec.2.1
  have hw := hspec.2.2
  have hnorm_sq : ‖kimuraEmbedₗ η β u‖ ^ 2 ≤ (2 * M) * ‖u‖ ^ 2 := by
    rw [norm_sq_kimuraL2_eq η β]
    have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        kimuraWeight η β x * (kimuraEmbedₗ η β u x) ^ 2 =
          kimuraWeight η β x * (kimuraContRep u x) ^ 2 := by
      filter_upwards [(ae_kimuraWeightMeasure_iff η β).1 (memLp_kimuraContRep η β u).coeFn_toLp]
        with x hx
      change kimuraWeight η β x * ((memLp_kimuraContRep η β u).toLp (kimuraContRep u) x) ^ 2 = _
      rw [hx]
    rw [integral_congr_ae hae]
    set G := ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2
    have hG_le : G ≤ ‖u‖ ^ 2 := by
      have h1 := TauCeti.W1p.norm_gradient_le (u : KimuraW12)
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact h1)
    have hconst : IntegrableOn (fun _ : ℝ ↦ 2 * M * G) (Ioo (0 : ℝ) 1) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hle : ∀ x ∈ Ioo (0 : ℝ) 1,
        kimuraWeight η β x * (kimuraContRep u x) ^ 2 ≤ 2 * M * G := fun x hx ↦ by
      have hpx : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
      calc kimuraWeight η β x * (kimuraContRep u x) ^ 2
          ≤ (M / (x * (1 - x))) * (2 * (x * (1 - x)) * G) :=
            mul_le_mul (hw x hx).2
              (kimuraContRep_sq_le_two_mul_x_one_sub_mul_norm_gradient_sq u
                (Ioo_subset_Icc_self hx)) (sq_nonneg _) (div_nonneg hM.le hpx.le)
        _ = 2 * M * G := by rw [div_mul_eq_mul_div, div_eq_iff hpx.ne']; ring
    calc ∫ x in Ioo (0 : ℝ) 1, kimuraWeight η β x * (kimuraContRep u x) ^ 2
        ≤ ∫ _x in Ioo (0 : ℝ) 1, 2 * M * G :=
          setIntegral_mono_on (integrableOn_kimuraWeight_mul_sq η β u) hconst
            measurableSet_Ioo hle
      _ = 2 * M * G := by simp
      _ ≤ 2 * M * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left hG_le (by positivity)
  have hnn : 0 ≤ Real.sqrt (2 * M) * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [Real.sq_sqrt (show 0 ≤ 2 * M by positivity),
    sq_nonneg (‖kimuraEmbedₗ η β u‖ - Real.sqrt (2 * M) * ‖u‖)]

/-- Continuous linear embedding $J \colon H^1_0(0, 1) \to L^2((0, 1), \mu_w)$. -/
def kimuraEmbed (η β : ℝ) : KimuraH10 →L[ℝ] KimuraL2 η β :=
  (kimuraEmbedₗ η β).mkContinuous
    (Real.sqrt (2 * (exists_kimuraWeight_bounds η β).choose_spec.choose))
    (kimuraEmbedₗ_bound η β)

/-- Almost-everywhere agreement of `kimuraEmbed η β u` with `kimuraContRep u` on $(0, 1)$. -/
theorem kimuraEmbed_coeFn_ae (η β : ℝ) (u : KimuraH10) :
    (kimuraEmbed η β u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] kimuraContRep u :=
  (ae_kimuraWeightMeasure_iff η β).1 (memLp_kimuraContRep η β u).coeFn_toLp

/-- Inner product of embedded $H^1_0(0, 1)$ elements in $L^2((0, 1), \mu_w)$. -/
theorem inner_kimuraEmbed (η β : ℝ) (u v : KimuraH10) :
    ⟪kimuraEmbed η β u, kimuraEmbed η β v⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1, kimuraWeight η β x * (kimuraContRep u x * kimuraContRep v x) := by
  rw [inner_kimuraL2_eq η β]
  refine integral_congr_ae ?_
  filter_upwards [kimuraEmbed_coeFn_ae η β u, kimuraEmbed_coeFn_ae η β v] with _ hu hv
  rw [hu, hv]

private theorem memLp_indicator_kimuraWeight (η β : ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp ((Icc δ (1 - δ)).indicator f) 2 (kimuraWeightMeasure η β) := by
  obtain ⟨_, Mw, _, hMw, hw⟩ := exists_kimuraWeight_bounds η β
  set M := Mw / (δ * δ)
  have hM_pos : 0 < M := by positivity
  have hs_sub : Icc δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
    ⟨lt_of_lt_of_le hδ0 hx.1, by linarith [hx.2]⟩
  have hM_le : ∀ x ∈ Icc δ (1 - δ), kimuraWeight η β x ≤ M := fun x hx ↦
    (hw x (hs_sub hx)).2.trans (div_le_div_of_nonneg_left hMw.le (mul_pos hδ0 hδ0)
      (mul_le_mul hx.1 (by linarith [hx.2]) hδ0.le (hδ0.le.trans hx.1)))
  refine (memLp_two_kimuraWeightMeasure_iff η β
    ((Lp.memLp f).aestronglyMeasurable.indicator measurableSet_Icc)).2 ?_
  have hf2 : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioo (0 : ℝ) 1) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)
  have hfsq : IntegrableOn (fun x ↦ M * (f x) ^ 2) (Ioo (0 : ℝ) 1) :=
    (hf2.congr_fun (fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]) measurableSet_Ioo).const_mul M
  refine hfsq.mono'
    (((continuousOn_kimuraWeight η β).aestronglyMeasurable measurableSet_Ioo).mul
      (((Lp.memLp f).aestronglyMeasurable.indicator measurableSet_Icc).pow 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  by_cases hxs : x ∈ Icc δ (1 - δ)
  · rw [indicator_of_mem hxs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (kimuraWeight_pos η β hx).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hM_le x hxs) (sq_nonneg _)
  · rw [indicator_of_notMem hxs]
    simp only [zero_pow two_ne_zero, mul_zero, norm_zero]
    exact mul_nonneg hM_pos.le (sq_nonneg _)

private def kimuraCutoffIndCLM (η β : ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] KimuraL2 η β :=
  let Mw : ℝ := (exists_kimuraWeight_bounds η β).choose_spec.choose
  let M : ℝ := Mw / (δ * δ)
  let indMap : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →ₗ[ℝ] KimuraL2 η β :=
    { toFun := fun f ↦ (memLp_indicator_kimuraWeight η β hδ0 f).toLp ((Icc δ (1 - δ)).indicator f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_indicator_kimuraWeight η β hδ0 (f + g)).coeFn_toLp,
          (memLp_indicator_kimuraWeight η β hδ0 f).coeFn_toLp,
          (memLp_indicator_kimuraWeight η β hδ0 g).coeFn_toLp,
          Lp.coeFn_add ((memLp_indicator_kimuraWeight η β hδ0 f).toLp _)
            ((memLp_indicator_kimuraWeight η β hδ0 g).toLp _),
          (ae_kimuraWeightMeasure_iff η β).2 (Lp.coeFn_add f g)] with x hfg hf hg hadd hfg_ae
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        by_cases hxs : x ∈ Icc δ (1 - δ)
        · simp only [indicator_of_mem hxs, hfg_ae, Pi.add_apply]
        · simp [indicator_of_notMem hxs]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_indicator_kimuraWeight η β hδ0 (c • f)).coeFn_toLp,
          (memLp_indicator_kimuraWeight η β hδ0 f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_indicator_kimuraWeight η β hδ0 f).toLp _),
          (ae_kimuraWeightMeasure_iff η β).2 (Lp.coeFn_smul c f)] with x hcf hf hsmul hcf_ae
        simp only [RingHom.id_apply, Pi.smul_apply] at hsmul hcf_ae ⊢
        rw [hcf, hsmul, hf]
        by_cases hxs : x ∈ Icc δ (1 - δ)
        · rw [indicator_of_mem hxs, indicator_of_mem hxs, hcf_ae]
        · simp [indicator_of_notMem hxs] }
  indMap.mkContinuous (Real.sqrt M) fun f ↦ by
    have hspec := (exists_kimuraWeight_bounds η β).choose_spec.choose_spec
    have hMw : 0 < Mw := hspec.2.1
    have hw := hspec.2.2
    have hM_pos : 0 < M := div_pos hMw (mul_pos hδ0 hδ0)
    have hM_le : ∀ x ∈ Icc δ (1 - δ), kimuraWeight η β x ≤ M := fun x hx ↦
      (hw x ⟨lt_of_lt_of_le hδ0 hx.1, by linarith [hx.2]⟩).2.trans
        (div_le_div_of_nonneg_left hMw.le (mul_pos hδ0 hδ0)
          (mul_le_mul hx.1 (by linarith [hx.2]) hδ0.le (hδ0.le.trans hx.1)))
    have hsq : ‖indMap f‖ ^ 2 ≤ M * ‖f‖ ^ 2 := by
      rw [norm_sq_kimuraL2_eq η β]
      have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
          kimuraWeight η β x * (indMap f x) ^ 2 =
            kimuraWeight η β x * ((Icc δ (1 - δ)).indicator f x) ^ 2 := by
        filter_upwards [(ae_kimuraWeightMeasure_iff η β).1
            (memLp_indicator_kimuraWeight η β hδ0 f).coeFn_toLp] with x hx
        change kimuraWeight η β x * ((memLp_indicator_kimuraWeight η β hδ0 f).toLp _ x) ^ 2 = _
        rw [hx]
      rw [integral_congr_ae hae]
      have hf2 : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioo (0 : ℝ) 1) :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)
      have hfsq_int : IntegrableOn (fun x ↦ (f x) ^ 2) (Ioo (0 : ℝ) 1) :=
        hf2.congr_fun (fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]) measurableSet_Ioo
      have hdom_int : IntegrableOn
          (fun x ↦ kimuraWeight η β x * ((Icc δ (1 - δ)).indicator f x) ^ 2) (Ioo (0 : ℝ) 1) :=
        (memLp_two_kimuraWeightMeasure_iff η β
          ((Lp.memLp f).aestronglyMeasurable.indicator measurableSet_Icc)).1
          (memLp_indicator_kimuraWeight η β hδ0 f)
      have hle : ∀ x ∈ Ioo (0 : ℝ) 1,
          kimuraWeight η β x * ((Icc δ (1 - δ)).indicator f x) ^ 2 ≤ M * (f x) ^ 2 := fun x _ ↦ by
        by_cases hxs : x ∈ Icc δ (1 - δ)
        · rw [indicator_of_mem hxs]; exact mul_le_mul_of_nonneg_right (hM_le x hxs) (sq_nonneg _)
        · rw [indicator_of_notMem hxs]; simp only [zero_pow two_ne_zero, mul_zero]
          exact mul_nonneg hM_pos.le (sq_nonneg _)
      have hnormf : ∫ x in Ioo (0 : ℝ) 1, (f x) ^ 2 = ‖f‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [sq]
      calc ∫ x in Ioo (0 : ℝ) 1, kimuraWeight η β x * ((Icc δ (1 - δ)).indicator f x) ^ 2
          ≤ ∫ x in Ioo (0 : ℝ) 1, M * (f x) ^ 2 :=
            setIntegral_mono_on hdom_int (hfsq_int.const_mul M) measurableSet_Ioo hle
        _ = M * ∫ x in Ioo (0 : ℝ) 1, (f x) ^ 2 := integral_const_mul _ _
        _ = M * ‖f‖ ^ 2 := by rw [hnormf]
    have hnn : 0 ≤ Real.sqrt M * ‖f‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [Real.sq_sqrt hM_pos.le, sq_nonneg (‖indMap f‖ - Real.sqrt M * ‖f‖)]

private def kimuraCutoffEmbed (η β : ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    KimuraH10 →L[ℝ] KimuraL2 η β :=
  (kimuraCutoffIndCLM η β hδ0).comp
    (TauCeti.W1p0.valueL (mu := volume) (Omega := kimuraInterval) (p := 2))

private theorem kimuraCutoffEmbed_coeFn_ae (η β : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (u : KimuraH10) :
    (kimuraCutoffEmbed η β hδ0 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (Icc δ (1 - δ)).indicator (kimuraContRep u) := by
  set f := TauCeti.W1p0.valueL (mu := volume) (Omega := kimuraInterval) (p := 2) u
  have h1 : (kimuraCutoffEmbed η β hδ0 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (Icc δ (1 - δ)).indicator f :=
    (ae_kimuraWeightMeasure_iff η β).1 (memLp_indicator_kimuraWeight η β hδ0 f).coeFn_toLp
  filter_upwards [h1, value_ae_eq_kimuraContRep u] with x hx hval
  rw [hx]
  by_cases hxs : x ∈ Icc δ (1 - δ)
  · simp [indicator_of_mem hxs, f, hval]
  · simp [indicator_of_notMem hxs]

private theorem isCompactOperator_kimuraEmbed (η β : ℝ) :
    IsCompactOperator (kimuraEmbed η β) := by
  obtain ⟨C, hC, htail⟩ := weighted_tail_le η β
  let δ : ℕ → ℝ := fun n ↦ 1 / (4 * ((n : ℝ) + 1))
  have hδ0 (n : ℕ) : 0 < δ n := by positivity
  have hδhalf (n : ℕ) : δ n < 1 / 2 := by
    dsimp only [δ]
    have h1 : (2 : ℝ) < 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  let T : ℕ → (KimuraH10 →L[ℝ] KimuraL2 η β) := fun n ↦ kimuraCutoffEmbed η β (hδ0 n)
  have hT_comp : ∀ n, IsCompactOperator (T n : KimuraH10 → KimuraL2 η β) := fun n ↦ by
    have hval_comp : IsCompactOperator
        (TauCeti.W1p0.valueL (mu := volume) (Omega := kimuraInterval) (p := 2)) :=
      TauCeti.W1p0.isCompactOperator_valueL (by simp)
        (by simpa using Metric.isBounded_Ioo (0 : ℝ) 1)
    exact hval_comp.clm_comp (kimuraCutoffIndCLM η β (hδ0 n))
  have hnorm_le (n : ℕ) : ‖kimuraEmbed η β - T n‖ ≤ Real.sqrt (C * δ n) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    have hsq : ‖(kimuraEmbed η β - T n) u‖ ^ 2 ≤ (C * δ n) * ‖u‖ ^ 2 := by
      rw [FunLike.coe_sub, Pi.sub_apply, norm_sq_kimuraL2_eq η β]
      have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
          kimuraWeight η β x * ((kimuraEmbed η β u - T n u) x) ^ 2 =
            (Ioo (0 : ℝ) (δ n) ∪ Ioo (1 - δ n) 1).indicator
              (fun y ↦ kimuraWeight η β y * (kimuraContRep u y) ^ 2) x := by
        filter_upwards [(ae_kimuraWeightMeasure_iff η β).1
            (Lp.coeFn_sub (kimuraEmbed η β u) (T n u)),
          kimuraEmbed_coeFn_ae η β u, kimuraCutoffEmbed_coeFn_ae η β (hδ0 n) u,
          ae_restrict_mem measurableSet_Ioo] with x hsub he hc hx
        rw [hsub, Pi.sub_apply, he, hc]
        by_cases hxs : x ∈ Icc (δ n) (1 - δ n)
        · have hnot : x ∉ Ioo (0 : ℝ) (δ n) ∪ Ioo (1 - δ n) 1 := by
            rintro (hxL | hxR)
            · linarith [hxs.1, hxL.2]
            · linarith [hxs.2, hxR.1]
          rw [indicator_of_mem hxs, sub_self, zero_pow two_ne_zero, mul_zero,
            indicator_of_notMem hnot]
        · have hmem : x ∈ Ioo (0 : ℝ) (δ n) ∪ Ioo (1 - δ n) 1 := by
            simp only [mem_Icc, not_and_or, not_le] at hxs
            rcases hxs with hlt | hgt
            · exact Or.inl ⟨hx.1, hlt⟩
            · exact Or.inr ⟨hgt, hx.2⟩
          rw [indicator_of_notMem hxs, sub_zero, indicator_of_mem hmem]
      rw [integral_congr_ae hae, setIntegral_indicator (measurableSet_Ioo.union measurableSet_Ioo)]
      have hinter : Ioo (0 : ℝ) 1 ∩ (Ioo (0 : ℝ) (δ n) ∪ Ioo (1 - δ n) 1) =
          Ioo (0 : ℝ) (δ n) ∪ Ioo (1 - δ n) 1 :=
        inter_eq_right.2 (union_subset (Ioo_subset_Ioo_right (by linarith [hδhalf n]))
          (Ioo_subset_Ioo_left (by linarith [hδhalf n])))
      rw [hinter]
      have hG_le : ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        have h1 := TauCeti.W1p.norm_gradient_le (u : KimuraW12)
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact h1)
      exact (htail (hδ0 n).le (hδhalf n).le u).trans
        (mul_le_mul_of_nonneg_left hG_le (by positivity))
    have hnn : 0 ≤ Real.sqrt (C * δ n) * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [Real.sq_sqrt (show 0 ≤ C * δ n by positivity),
      sq_nonneg (‖(kimuraEmbed η β - T n) u‖ - Real.sqrt (C * δ n) * ‖u‖)]
  have htend : Tendsto T atTop (𝓝 (kimuraEmbed η β)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hδ_zero : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (4 : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      exact (tendsto_inv_atTop_zero.comp h1).congr fun n ↦ by simp [δ]
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (C * δ n)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero, Real.sqrt_zero] using (hδ_zero.const_mul C).sqrt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsqrt
    rw [norm_sub_rev]
    exact hnorm_le n
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall hT_comp)

private theorem denseRange_kimuraEmbed (η β : ℝ) :
    DenseRange (kimuraEmbed η β) := by
  have hcoe : (LinearMap.range (kimuraEmbed η β : KimuraH10 →ₗ[ℝ] KimuraL2 η β) :
      Set (KimuraL2 η β)) = Set.range (kimuraEmbed η β) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [DenseRange, ← hcoe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  have hac_rev : volume.restrict (Ioo (0 : ℝ) 1) ≪ kimuraWeightMeasure η β := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [kimuraWeightMeasure_def, withDensity_apply _ hs] at h0
    have h1 := (lintegral_eq_zero_iff' (aemeasurable_ofReal_kimuraWeight η β).restrict).1 h0
    have h2 := (ae_restrict_iff' hs).1 h1
    have hae : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), y ∉ s := by
      filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with y hy hyI hys
      exact (ENNReal.ofReal_pos.mpr (kimuraWeight_pos η β hyI)).ne' (hy hys)
    rw [ae_iff] at hae
    simpa [not_not] using hae
  have hloc : LocallyIntegrableOn (fun x ↦ kimuraWeight η β x * f x) (Ioo (0 : ℝ) 1) volume := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
    refine ⟨closedBall x (ε / 2), nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hε)), ?_⟩
    have hsub : closedBall x (ε / 2) ⊆ Ioo (0 : ℝ) 1 :=
      (closedBall_subset_ball (half_lt_self hε)).trans hball
    have hcomp : IsCompact (closedBall x (ε / 2)) := isCompact_closedBall x (ε / 2)
    have hwf_mem : IntegrableOn (fun y ↦ kimuraWeight η β y * (f y) ^ 2) (Ioo (0 : ℝ) 1) :=
      (memLp_two_kimuraWeightMeasure_iff η β
        ((Lp.memLp f).aestronglyMeasurable.mono_ac hac_rev)).1 (Lp.memLp f)
    obtain ⟨y₀, _, hy₀⟩ := hcomp.exists_isMaxOn ⟨x, mem_closedBall_self (half_pos hε).le⟩
      ((continuousOn_kimuraWeight η β).mono hsub)
    set W := max (kimuraWeight η β y₀) 1
    have hdom : IntegrableOn (fun y ↦ W + kimuraWeight η β y * (f y) ^ 2) (closedBall x (ε / 2)) :=
      (continuousOn_const.integrableOn_compact hcomp).add (hwf_mem.mono_set hsub)
    refine hdom.mono' ?_ ?_
    · exact (((continuousOn_kimuraWeight η β).mono hsub).aestronglyMeasurable
        isClosed_closedBall.measurableSet).mul
        (((Lp.memLp f).aestronglyMeasurable.mono_ac hac_rev).mono_measure
          (Measure.restrict_mono hsub le_rfl))
    · filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with y hy
      have hwpos : 0 ≤ kimuraWeight η β y := (kimuraWeight_pos η β (hsub hy)).le
      have hwle : kimuraWeight η β y ≤ W := (hy₀ hy).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwpos]
      have h1 : |f y| ≤ 1 + (f y) ^ 2 := by nlinarith [sq_abs (f y), sq_nonneg (|f y| - 1)]
      nlinarith
  have hzero_wf : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → kimuraWeight η β x * f x = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgs ↦ ?_
    let phi : 𝓓(kimuraInterval, ℝ) := ⟨g, hg, hgc, hgs⟩
    let u : KimuraH10 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume kimuraInterval 2 phi,
       TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
    have hu_rep : ∀ x ∈ Icc (0 : ℝ) 1, kimuraContRep u x = g x := by
      have hae : TauCeti.W1p.value (u : KimuraW12) =ᵐ[volume.restrict (Ioo 0 1)] g :=
        TauCeti.W1p.value_ofTestFunctionₗ_ae phi
      have hae2 := (value_ae_eq_kimuraContRep u).symm.trans hae
      rw [MeasureTheory.restrict_Ioo_eq_restrict_Icc] at hae2
      exact Measure.eqOn_Icc_of_ae_eq volume zero_lt_one.ne hae2
        (continuous_kimuraContRep u).continuousOn hg.continuous.continuousOn
    have hinner : ⟪kimuraEmbed η β u, f⟫_ℝ = 0 := hf _ ⟨u, rfl⟩
    rw [inner_kimuraL2_eq η β] at hinner
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, kimuraWeight η β x * (kimuraEmbed η β u x * f x) =
        ∫ x in Ioo (0 : ℝ) 1, g x * (kimuraWeight η β x * f x) := by
      refine integral_congr_ae ?_
      filter_upwards [kimuraEmbed_coeFn_ae η β u, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx, hu_rep x (Ioo_subset_Icc_self hxI)]; ring
    rw [hcongr] at hinner
    calc ∫ x, g x • (kimuraWeight η β x * f x)
        = ∫ x in Ioo (0 : ℝ) 1, g x * (kimuraWeight η β x * f x) := by
          rw [← integral_indicator measurableSet_Ioo]
          congr 1; funext x
          by_cases hx : x ∈ Ioo (0 : ℝ) 1
          · simp [indicator_of_mem hx]
          · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hgs hm)
            simp [indicator_of_notMem hx, hgx]
      _ = 0 := hinner
  have hzero_f : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), f x = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hzero_wf] with x hx hxI
    exact (mul_eq_zero.1 (hx hxI)).resolve_left (kimuraWeight_pos η β hxI).ne'
  filter_upwards [(ae_kimuraWeightMeasure_iff η β).2 hzero_f,
    Lp.coeFn_zero ℝ 2 (kimuraWeightMeasure η β)] with x h1 h2
  rw [h1, h2]; rfl

private theorem not_finiteDimensional_kimuraL2 (η β : ℝ) :
    ¬ FiniteDimensional ℝ (KimuraL2 η β) := by
  intro hfin
  let φ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hmem (k : ℕ) : MemLp (fun x : ℝ ↦ φ x * x ^ k) 2 (kimuraWeightMeasure η β) := by
    refine (memLp_two_kimuraWeightMeasure_iff η β
      (φ.continuous.mul (continuous_pow k)).aestronglyMeasurable).2 ?_
    have hK : IsCompact (closedBall (1 / 2 : ℝ) (1 / 4)) := isCompact_closedBall _ _
    have hK_sub : closedBall (1 / 2 : ℝ) (1 / 4) ⊆ Ioo (0 : ℝ) 1 := by
      rw [Real.closedBall_eq_Icc]; exact Icc_subset_Ioo (by norm_num) (by norm_num)
    have hintK : IntegrableOn (fun x : ℝ ↦ kimuraWeight η β x * (φ x * x ^ k) ^ 2)
        (closedBall (1 / 2 : ℝ) (1 / 4)) :=
      (((continuousOn_kimuraWeight η β).mono hK_sub).mul
        ((φ.continuous.mul (continuous_pow k)).pow 2).continuousOn).integrableOn_compact hK
    have hsupp : Function.support (fun x : ℝ ↦ kimuraWeight η β x * (φ x * x ^ k) ^ 2) ⊆
        closedBall (1 / 2 : ℝ) (1 / 4) := by
      intro x hx
      by_contra hnot
      have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (by rwa [φ.tsupport_eq])
      simp [Function.mem_support, hφ0] at hx
    exact (integrableOn_iff_integrable_of_support_subset hsupp).1 hintK |>.integrableOn
  let v : ℕ → KimuraL2 η β := fun k ↦ (hmem k).toLp (fun x ↦ φ x * x ^ k)
  let n := Module.finrank ℝ (KimuraL2 η β)
  have hli : LinearIndependent ℝ (fun i : Fin (n + 1) ↦ v i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let Q : Polynomial ℝ := ∑ i : Fin (n + 1), Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)
    have hsum_ae : (∑ i : Fin (n + 1), g i • v i : KimuraL2 η β) =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ φ x * Q.eval x := by
      filter_upwards [(ae_kimuraWeightMeasure_iff η β).1
          (Lp.coeFn_fun_finsetSum Finset.univ fun i : Fin (n + 1) ↦ g i • v i),
        ae_all_iff.2 fun i : Fin (n + 1) ↦
          (ae_kimuraWeightMeasure_iff η β).1 (Lp.coeFn_smul (g i) (v i)),
        ae_all_iff.2 fun i : Fin (n + 1) ↦ (ae_kimuraWeightMeasure_iff η β).1 (hmem i).coeFn_toLp]
        with x hsum hsmul hvx
      rw [hsum]
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsmul i, Pi.smul_apply, smul_eq_mul, hvx i]
      ring
    have hzero_ae : (fun x ↦ φ x * Q.eval x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ 0 := by
      filter_upwards [hsum_ae,
        (ae_kimuraWeightMeasure_iff η β).1 (Lp.coeFn_zero ℝ 2 (kimuraWeightMeasure η β))]
        with x h1 h2
      rw [← h1, hg, h2]; rfl
    have hon : EqOn (fun x ↦ φ x * Q.eval x) (fun _ ↦ 0) (Ioo (0 : ℝ) 1) :=
      Measure.eqOn_open_of_ae_eq hzero_ae isOpen_Ioo
        (φ.continuous.mul Q.continuous).continuousOn continuousOn_const
    have hQ : Q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot Q
        ((Ioo_infinite (show (1 / 2 : ℝ) - 1 / 4 < 1 / 2 + 1 / 4 by norm_num)).mono fun t ht ↦ ?_)
      have hball : t ∈ Metric.ball (1 / 2 : ℝ) (1 / 4) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (mul_eq_zero.1 (hon ⟨by linarith [ht.1], by linarith [ht.2]⟩)).resolve_left
        (φ.pos_of_mem_ball hball).ne'
    intro i
    have hi := congrArg (fun P : Polynomial ℝ ↦ P.coeff i) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using hi
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

/-- Integrability of $e^{-U(x)} u'(x) v'(x)$ on $(0, 1)$ for $u, v \in H^1_0(0, 1)$. -/
theorem integrableOn_exp_neg_potential_mul_grad (η β : ℝ) (u v : KimuraH10) :
    IntegrableOn (fun x ↦ Real.exp (-kimuraPotential η β x) *
      (TauCeti.W1p.gradient (u : KimuraW12) x * TauCeti.W1p.gradient (v : KimuraW12) x))
      (Ioo (0 : ℝ) 1) := by
  obtain ⟨_, M, _, _, he⟩ := exists_exp_neg_potential_bounds η β
  have hgu := Lp.memLp (TauCeti.W1p.gradient (u : KimuraW12))
  have hgv := Lp.memLp (TauCeti.W1p.gradient (v : KimuraW12))
  refine ((hgu.integrable_mul hgv).norm.const_mul M).mono'
    (((Real.continuous_exp.comp
      (contDiff_kimuraPotential η β (n := 0)).continuous.neg).continuousOn.aestronglyMeasurable
      measurableSet_Ioo).mul (hgu.aestronglyMeasurable.mul hgv.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (he x (Ioo_subset_Icc_self hx)).2 (norm_nonneg _)

/-- Underlying bilinear map for the Kimura Sturm–Liouville Dirichlet form. -/
def kimuraFormₗ (η β : ℝ) : KimuraH10 →ₗ[ℝ] KimuraH10 →ₗ[ℝ] ℝ :=
  let B (u v : KimuraH10) : ℝ :=
    ∫ x in Ioo (0 : ℝ) 1, Real.exp (-kimuraPotential η β x) *
      (TauCeti.W1p.gradient (u : KimuraW12) x * TauCeti.W1p.gradient (v : KimuraW12) x)
  have hB_add (u v₁ v₂ : KimuraH10) : B u (v₁ + v₂) = B u v₁ + B u v₂ := by
    have hg := map_add TauCeti.W1p.gradient (v₁ : KimuraW12) (v₂ : KimuraW12)
    have hae : (fun x ↦ Real.exp (-kimuraPotential η β x) *
          (TauCeti.W1p.gradient (u : KimuraW12) x *
            TauCeti.W1p.gradient ((v₁ + v₂ : KimuraH10) : KimuraW12) x))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦
          Real.exp (-kimuraPotential η β x) * (TauCeti.W1p.gradient (u : KimuraW12) x *
            TauCeti.W1p.gradient (v₁ : KimuraW12) x) +
          Real.exp (-kimuraPotential η β x) * (TauCeti.W1p.gradient (u : KimuraW12) x *
            TauCeti.W1p.gradient (v₂ : KimuraW12) x) := by
      filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient (v₁ : KimuraW12))
        (TauCeti.W1p.gradient (v₂ : KimuraW12))] with x hx
      change Real.exp (-kimuraPotential η β x) *
          (_ * TauCeti.W1p.gradient ((v₁ : KimuraW12) + (v₂ : KimuraW12)) x) = _
      rw [hg, hx, Pi.add_apply]; ring
    exact (integral_congr_ae hae).trans (integral_add
      (integrableOn_exp_neg_potential_mul_grad η β u v₁)
      (integrableOn_exp_neg_potential_mul_grad η β u v₂))
  have hB_smul (u : KimuraH10) (c : ℝ) (v : KimuraH10) : B u (c • v) = c * B u v := by
    have hg : TauCeti.W1p.gradient (c • (v : KimuraW12)) =
        c • TauCeti.W1p.gradient (v : KimuraW12) :=
      map_smul TauCeti.W1p.gradient c (v : KimuraW12)
    have hae : (fun x ↦ Real.exp (-kimuraPotential η β x) *
          (TauCeti.W1p.gradient (u : KimuraW12) x *
            TauCeti.W1p.gradient ((c • v : KimuraH10) : KimuraW12) x))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ c * (Real.exp (-kimuraPotential η β x) *
          (TauCeti.W1p.gradient (u : KimuraW12) x * TauCeti.W1p.gradient (v : KimuraW12) x)) := by
      filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient (v : KimuraW12))] with x hx
      change Real.exp (-kimuraPotential η β x) *
          (_ * TauCeti.W1p.gradient (c • (v : KimuraW12)) x) = _
      rw [hg, hx, Pi.smul_apply, smul_eq_mul]; ring
    exact (integral_congr_ae hae).trans (integral_const_mul _ _)
  have hB_symm (u v : KimuraH10) : B u v = B v u :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  { toFun := fun u ↦ { toFun := B u, map_add' := hB_add u, map_smul' := hB_smul u }
    map_add' := fun u₁ u₂ ↦ by
      ext v; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      rw [hB_symm, hB_add, hB_symm v u₁, hB_symm v u₂]
    map_smul' := fun c u ↦ by
      ext v; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
        smul_eq_mul]
      rw [hB_symm, hB_smul, hB_symm v u] }

/-- One-sided continuity bound for `kimuraFormₗ η β`. -/
theorem kimuraFormₗ_bound (η β : ℝ) (u v : KimuraH10) :
    kimuraFormₗ η β u v ≤
      (exists_exp_neg_potential_bounds η β).choose_spec.choose * ‖u‖ * ‖v‖ := by
  set M : ℝ := (exists_exp_neg_potential_bounds η β).choose_spec.choose
  have hspec := (exists_exp_neg_potential_bounds η β).choose_spec.choose_spec
  have hM : 0 < M := hspec.2.1
  have he := hspec.2.2
  have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hgu : MemLp (fun x ↦ TauCeti.W1p.gradient (u : KimuraW12) x)
      (ENNReal.ofReal 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by rw [htwo]; exact Lp.memLp _
  have hgv : MemLp (fun x ↦ TauCeti.W1p.gradient (v : KimuraW12) x)
      (ENNReal.ofReal 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by rw [htwo]; exact Lp.memLp _
  have habs_int := (Lp.memLp (TauCeti.W1p.gradient (u : KimuraW12))).abs.integrable_mul
    (Lp.memLp (TauCeti.W1p.gradient (v : KimuraW12))).abs
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ ↦ abs_nonneg _) (ae_of_all _ fun _ ↦ abs_nonneg _) hgu.abs hgv.abs
  have hnorm_eq : ∀ w : KimuraH10,
      (∫ x in Ioo (0 : ℝ) 1, |TauCeti.W1p.gradient (w : KimuraW12) x| ^ (2 : ℝ)) ^
          (1 / (2 : ℝ)) = ‖TauCeti.W1p.gradient (w : KimuraW12)‖ := fun w ↦ by
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, |TauCeti.W1p.gradient (w : KimuraW12) x| ^ (2 : ℝ) =
        ‖TauCeti.W1p.gradient (w : KimuraW12)‖ ^ 2 := by
      rw [← integral_gradient_sq_eq w]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [Real.rpow_two, sq_abs]
    rw [hcongr, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  rw [hnorm_eq u, hnorm_eq v] at hholder
  change ∫ x in Ioo (0 : ℝ) 1, Real.exp (-kimuraPotential η β x) *
      (TauCeti.W1p.gradient (u : KimuraW12) x * TauCeti.W1p.gradient (v : KimuraW12) x) ≤
    M * ‖u‖ * ‖v‖
  calc ∫ x in Ioo (0 : ℝ) 1, Real.exp (-kimuraPotential η β x) *
        (TauCeti.W1p.gradient (u : KimuraW12) x * TauCeti.W1p.gradient (v : KimuraW12) x)
      ≤ ∫ x in Ioo (0 : ℝ) 1, M *
          (|TauCeti.W1p.gradient (u : KimuraW12) x| * |TauCeti.W1p.gradient (v : KimuraW12) x|) :=
        setIntegral_mono_on (integrableOn_exp_neg_potential_mul_grad η β u v)
          (habs_int.const_mul M) measurableSet_Ioo fun x hx ↦ by
            have h1 := le_abs_self (TauCeti.W1p.gradient (u : KimuraW12) x *
              TauCeti.W1p.gradient (v : KimuraW12) x)
            rw [abs_mul] at h1
            exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
              (mul_le_mul_of_nonneg_right (he x (Ioo_subset_Icc_self hx)).2 (by positivity))
    _ = M * ∫ x in Ioo (0 : ℝ) 1,
          |TauCeti.W1p.gradient (u : KimuraW12) x| * |TauCeti.W1p.gradient (v : KimuraW12) x| :=
        integral_const_mul _ _
    _ ≤ M * (‖TauCeti.W1p.gradient (u : KimuraW12)‖ * ‖TauCeti.W1p.gradient (v : KimuraW12)‖) :=
        mul_le_mul_of_nonneg_left hholder hM.le
    _ ≤ M * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (TauCeti.W1p.norm_gradient_le (u : KimuraW12))
          (TauCeti.W1p.norm_gradient_le (v : KimuraW12)) (norm_nonneg _) (norm_nonneg _)) hM.le
    _ = M * ‖u‖ * ‖v‖ := by ring

/-- Continuous symmetric coercive Dirichlet form
$B(u, v) = \int_0^1 e^{-U_{\eta,\beta}(x)} u'(x) v'(x)\,dx$ on $H^1_0(0, 1)$. -/
def kimuraForm (η β : ℝ) : KimuraH10 →L[ℝ] KimuraH10 →L[ℝ] ℝ :=
  (kimuraFormₗ η β).mkContinuousOfOneSidedBound
    (exists_exp_neg_potential_bounds η β).choose_spec.choose
    (kimuraFormₗ_bound η β)

lemma kimuraForm_apply (η β : ℝ) (u v : KimuraH10) :
    kimuraForm η β u v =
      ∫ x in Ioo (0 : ℝ) 1, Real.exp (-kimuraPotential η β x) *
        (TauCeti.W1p.gradient (u : KimuraW12) x * TauCeti.W1p.gradient (v : KimuraW12) x) := by
  simp only [kimuraForm, LinearMap.mkContinuousOfOneSidedBound_apply, kimuraFormₗ,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- Symmetry of `kimuraForm η β`. -/
theorem kimuraForm_symm (η β : ℝ) (u v : KimuraH10) :
    kimuraForm η β u v = kimuraForm η β v u := by
  rw [kimuraForm_apply, kimuraForm_apply]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

private theorem isCoercive_kimuraForm (η β : ℝ) :
    IsCoercive (kimuraForm η β) := by
  obtain ⟨m, _, hm, _, he⟩ := exists_exp_neg_potential_bounds η β
  refine ⟨m / 2, half_pos hm, fun u ↦ ?_⟩
  rw [kimuraForm_apply]
  calc m / 2 * ‖u‖ * ‖u‖ = (m / 2) * ‖u‖ ^ 2 := by ring
    _ ≤ m * ‖TauCeti.W1p.gradient (u : KimuraW12)‖ ^ 2 := by
        nlinarith [norm_sq_le_two_mul_norm_gradient_sq u]
    _ = ∫ x in Ioo (0 : ℝ) 1, m * (TauCeti.W1p.gradient (u : KimuraW12) x) ^ 2 := by
        rw [integral_const_mul, integral_gradient_sq_eq]
    _ ≤ ∫ x in Ioo (0 : ℝ) 1, Real.exp (-kimuraPotential η β x) *
          (TauCeti.W1p.gradient (u : KimuraW12) x * TauCeti.W1p.gradient (u : KimuraW12) x) :=
        setIntegral_mono_on ((gradient_sq_integrableOn (u : KimuraH10)).const_mul m)
          (integrableOn_exp_neg_potential_mul_grad η β u u) measurableSet_Ioo fun x hx ↦ by
          rw [← sq]
          exact mul_le_mul_of_nonneg_right (he x (Ioo_subset_Icc_self hx)).1 (sq_nonneg _)

/-! ### Complete $\mathbb{N}$-indexed Sturm–Liouville spectral sequence -/

/-- Existence of a complete $\mathbb{N}$-indexed orthonormal Hilbert basis of $L^2((0, 1), \mu_w)$
diagonalizing `kimuraForm η β`. -/
theorem exists_kimura_spectrum (η β : ℝ) :
    ∃ (basis : HilbertBasis ℕ ℝ (KimuraL2 η β)) (eigval : ℕ → ℝ) (eigvec : ℕ → KimuraH10),
      (∀ n, 0 < eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, kimuraEmbed η β (eigvec n) = basis n) ∧
      (∀ (n : ℕ) (v : KimuraH10),
        kimuraForm η β (eigvec n) v =
          eigval n * ⟪kimuraEmbed η β (eigvec n), kimuraEmbed η β v⟫_ℝ) := by
  obtain ⟨basis, eigval, eigvec, hmono, htend, hpos, hemb, hform, -, -⟩ :=
    (isCoercive_kimuraForm η β).exists_hilbertBasis_nat_monotone
      (isCompactOperator_kimuraEmbed η β) (denseRange_kimuraEmbed η β) (kimuraForm_symm η β)
      (not_finiteDimensional_kimuraL2 η β)
  exact ⟨basis, eigval, eigvec, hpos, hmono, htend, hemb, hform⟩

/-- Orthonormal Hilbert basis of $L^2((0, 1), \mu_w)$ diagonalizing the Kimura Dirichlet form. -/
def eigenEtaLpBasis (η β : ℝ) : HilbertBasis ℕ ℝ (KimuraL2 η β) :=
  (exists_kimura_spectrum η β).choose

/-- Nondecreasing positive Sturm–Liouville eigenvalues $0 < \lambda_0 \le \lambda_1 \le \cdots$. -/
def kimuraEigenval (η β : ℝ) : ℕ → ℝ :=
  (exists_kimura_spectrum η β).choose_spec.choose

/-- Variational $H^1_0(0, 1)$ eigenfunctions corresponding to `eigenEtaLpBasis η β`. -/
def eigenEtaV (η β : ℝ) : ℕ → KimuraH10 :=
  (exists_kimura_spectrum η β).choose_spec.choose_spec.choose

/-- Strict positivity of every Sturm–Liouville eigenvalue $\lambda_j > 0$. -/
theorem kimuraEigenval_pos (η β : ℝ) (j : ℕ) :
    0 < kimuraEigenval η β j :=
  (exists_kimura_spectrum η β).choose_spec.choose_spec.choose_spec.1 j

/-- Monotonicity $\lambda_0 \le \lambda_1 \le \cdots$ of the Kimura eigenvalues. -/
theorem monotone_kimuraEigenval (η β : ℝ) :
    Monotone (kimuraEigenval η β) :=
  (exists_kimura_spectrum η β).choose_spec.choose_spec.choose_spec.2.1

/-- Divergence $\lambda_j \to +\infty$ of the Kimura eigenvalues as $j \to \infty$. -/
theorem tendsto_kimuraEigenval (η β : ℝ) :
    Tendsto (kimuraEigenval η β) atTop atTop :=
  (exists_kimura_spectrum η β).choose_spec.choose_spec.choose_spec.2.2.1

/-- Embedding identification `kimuraEmbed η β (eigenEtaV η β j) = eigenEtaLpBasis η β j`. -/
theorem kimuraEmbed_eigenEtaV (η β : ℝ) (j : ℕ) :
    kimuraEmbed η β (eigenEtaV η β j) = eigenEtaLpBasis η β j :=
  (exists_kimura_spectrum η β).choose_spec.choose_spec.choose_spec.2.2.2.1 j

/-- Variational eigenvalue equation $B(\eta_j, v) = \lambda_j \langle J\eta_j, Jv\rangle$. -/
theorem kimuraForm_eigenEtaV (η β : ℝ) (j : ℕ) (v : KimuraH10) :
    kimuraForm η β (eigenEtaV η β j) v =
      kimuraEigenval η β j * ⟪kimuraEmbed η β (eigenEtaV η β j), kimuraEmbed η β v⟫_ℝ :=
  (exists_kimura_spectrum η β).choose_spec.choose_spec.choose_spec.2.2.2.2 j v

/-- Continuous primal eigenfunction representative $\eta_j \in C([0, 1])$. -/
def eigenEta (η β : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  kimuraContRep (eigenEtaV η β j) x

lemma eigenEta_def (η β : ℝ) (j : ℕ) (x : ℝ) :
    eigenEta η β j x = kimuraContRep (eigenEtaV η β j) x := rfl

/-- Continuity of `eigenEta η β j` on $\mathbb{R}$. -/
theorem continuous_eigenEta (η β : ℝ) (j : ℕ) :
    Continuous (eigenEta η β j) := continuous_kimuraContRep (eigenEtaV η β j)

@[simp]
lemma eigenEta_zero (η β : ℝ) (j : ℕ) : eigenEta η β j 0 = 0 :=
  kimuraContRep_zero (eigenEtaV η β j)

@[simp]
lemma eigenEta_one (η β : ℝ) (j : ℕ) : eigenEta η β j 1 = 0 :=
  kimuraContRep_one (eigenEtaV η β j)

/-- Almost-everywhere agreement of `eigenEtaLpBasis η β j` with `eigenEta η β j` on $(0, 1)$. -/
theorem eigenEtaLpBasis_coeFn_ae (η β : ℝ) (j : ℕ) :
    (eigenEtaLpBasis η β j : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] eigenEta η β j := by
  rw [← kimuraEmbed_eigenEtaV η β j]; exact kimuraEmbed_coeFn_ae η β (eigenEtaV η β j)

/-- Weighted $L^2$ orthonormality of `eigenEta η β`. -/
theorem integral_kimuraWeight_mul_eigenEta (η β : ℝ) (i j : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, kimuraWeight η β x * (eigenEta η β i x * eigenEta η β j x) =
      if i = j then 1 else 0 := by
  have h1 := inner_kimuraEmbed η β (eigenEtaV η β i) (eigenEtaV η β j)
  rw [kimuraEmbed_eigenEtaV, kimuraEmbed_eigenEtaV] at h1
  change ∫ x in Ioo (0 : ℝ) 1,
      kimuraWeight η β x *
        (kimuraContRep (eigenEtaV η β i) x * kimuraContRep (eigenEtaV η β j) x) = _
  rw [← h1]
  by_cases hij : i = j
  · subst hij; simp [(eigenEtaLpBasis η β).orthonormal.1 i]
  · simp [hij, (eigenEtaLpBasis η β).orthonormal.2 hij]

/-- Gradient $L^2$ energy bound $\|\eta_j'\|_2^2 \le C \lambda_j$. -/
theorem norm_gradient_eigenEtaV_sq_le (η β : ℝ) :
    ∃ C > 0, ∀ j : ℕ,
      ‖TauCeti.W1p.gradient (eigenEtaV η β j : KimuraW12)‖ ^ 2 ≤ C * kimuraEigenval η β j := by
  obtain ⟨m, _, hm, _, he⟩ := exists_exp_neg_potential_bounds η β
  refine ⟨m⁻¹, inv_pos.2 hm, fun j ↦ ?_⟩
  have hself : kimuraForm η β (eigenEtaV η β j) (eigenEtaV η β j) = kimuraEigenval η β j := by
    rw [kimuraForm_eigenEtaV, kimuraEmbed_eigenEtaV, real_inner_self_eq_norm_sq,
      (eigenEtaLpBasis η β).orthonormal.1 j, one_pow, mul_one]
  rw [inv_mul_eq_div, le_div_iff₀' hm, ← hself, kimuraForm_apply,
    ← integral_gradient_sq_eq, ← integral_const_mul]
  refine setIntegral_mono_on ((gradient_sq_integrableOn (eigenEtaV η β j)).const_mul m)
    (integrableOn_exp_neg_potential_mul_grad η β (eigenEtaV η β j) (eigenEtaV η β j))
    measurableSet_Ioo fun x hx ↦ ?_
  rw [← sq]
  exact mul_le_mul_of_nonneg_right (he x (Ioo_subset_Icc_self hx)).1 (sq_nonneg _)

/-- Raw interior dual eigenmode $\alpha_j^{\mathrm{raw}}(x) = w_{\eta,\beta}(x)\,\eta_j(x)$. -/
def eigenAlphaRaw (η β : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  kimuraWeight η β x * eigenEta η β j x

lemma eigenAlphaRaw_def (η β : ℝ) (j : ℕ) (x : ℝ) :
    eigenAlphaRaw η β j x = kimuraWeight η β x * eigenEta η β j x := rfl

/-- Lebesgue integrability of `eigenAlphaRaw η β j` on $(0, 1)$. -/
theorem integrableOn_eigenAlphaRaw (η β : ℝ) (j : ℕ) :
    IntegrableOn (eigenAlphaRaw η β j) (Ioo (0 : ℝ) 1) := by
  obtain ⟨_, M, _, hM, hw⟩ := exists_kimuraWeight_bounds η β
  set G := ‖TauCeti.W1p.gradient (eigenEtaV η β j : KimuraW12)‖
  have hint_half : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_1half : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) := by
    have hcomp := ((integrable_indicator_iff measurableSet_Ioo).2 hint_half).comp_sub_left (1 : ℝ)
    rw [← integrable_indicator_iff measurableSet_Ioo]
    refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp [indicator_of_mem hx, indicator_of_mem (show 1 - x ∈ Ioo (0 : ℝ) 1 from
        ⟨by linarith [hx.2], by linarith [hx.1]⟩)]
    · simp [indicator_of_notMem hx, indicator_of_notMem (show 1 - x ∉ Ioo (0 : ℝ) 1 from
        fun hm ↦ hx ⟨by linarith [hm.2], by linarith [hm.1]⟩)]
  have hsqrt_le : ∀ {a b : ℝ}, 0 < a → 1 / 2 ≤ b →
      Real.sqrt (2 * (a * b)) / (a * b) ≤ 2 * a ^ (-(1 / 2 : ℝ)) := fun {a b} ha hb ↦ by
    have hab : 0 < a * b := mul_pos ha (by linarith)
    have hsq_rpow : (a ^ (-(1 / 2 : ℝ))) ^ 2 = a⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num; exact Real.rpow_neg_one a
    have hsq : (Real.sqrt (2 * (a * b)) / (a * b)) ^ 2 ≤ (2 * a ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), mul_pow (2 : ℝ), hsq_rpow,
        div_le_iff₀ (sq_pos_of_pos hab)]
      have : 2 * (a * b) ≤ 2 ^ 2 * a⁻¹ * (a * b) ^ 2 := by field_simp [ha.ne']; nlinarith
      linarith
    have h1 : 0 ≤ Real.sqrt (2 * (a * b)) / (a * b) := by positivity
    have h2 : 0 ≤ 2 * a ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith [sq_nonneg (Real.sqrt (2 * (a * b)) / (a * b) - 2 * a ^ (-(1 / 2 : ℝ)))]
  refine ((hint_half.add hint_1half).const_mul (2 * M * G)).mono'
    (((continuousOn_kimuraWeight η β).mul
      (continuous_eigenEta η β j).continuousOn).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hpx : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
  rw [eigenAlphaRaw_def, Real.norm_eq_abs, abs_mul, abs_of_pos (kimuraWeight_pos η β hx)]
  have hη_abs : |eigenEta η β j x| ≤ Real.sqrt (2 * (x * (1 - x))) * G := by
    have hsq : (eigenEta η β j x) ^ 2 ≤ 2 * (x * (1 - x)) * G ^ 2 :=
      kimuraContRep_sq_le_two_mul_x_one_sub_mul_norm_gradient_sq (eigenEtaV η β j)
        (Ioo_subset_Icc_self hx)
    have hnn : 0 ≤ Real.sqrt (2 * (x * (1 - x))) * G :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [sq_abs (eigenEta η β j x), Real.sq_sqrt (show 0 ≤ 2 * (x * (1 - x)) by positivity),
      sq_nonneg (|eigenEta η β j x| - Real.sqrt (2 * (x * (1 - x))) * G)]
  have hinv_le : Real.sqrt (2 * (x * (1 - x))) / (x * (1 - x)) ≤
      2 * (x ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ))) := by
    by_cases hhalf : x ≤ 1 / 2
    · linarith [hsqrt_le hx.1 (by linarith : (1 / 2 : ℝ) ≤ 1 - x),
        Real.rpow_nonneg (sub_pos.2 hx.2).le (-(1 / 2 : ℝ))]
    · have := hsqrt_le (sub_pos.2 hx.2) (by linarith : (1 / 2 : ℝ) ≤ x)
      rw [mul_comm (1 - x) x] at this
      linarith [Real.rpow_nonneg hx.1.le (-(1 / 2 : ℝ))]
  calc kimuraWeight η β x * |eigenEta η β j x|
      ≤ (M / (x * (1 - x))) * (Real.sqrt (2 * (x * (1 - x))) * G) :=
        mul_le_mul (hw x hx).2 hη_abs (abs_nonneg _) (div_nonneg hM.le hpx.le)
    _ = (M * G) * (Real.sqrt (2 * (x * (1 - x))) / (x * (1 - x))) := by ring
    _ ≤ (M * G) * (2 * (x ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hM.le (norm_nonneg _))
    _ = 2 * M * G * (x ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ))) := by ring

/-- Weak-to-classical Du Bois-Reymond flux identity a.e. on $(0, 1)$:
$e^{-U(x)} \eta_j'(x) = c_j - \lambda_j \int_0^x \alpha_j^{\mathrm{raw}}(y)\,dy$. -/
theorem exists_const_ae_eq_exp_neg_potential_mul_gradient_eigenEtaV (η β : ℝ) (j : ℕ) :
    ∃ c : ℝ,
      (fun x ↦ Real.exp (-kimuraPotential η β x) *
        TauCeti.W1p.gradient (eigenEtaV η β j : KimuraW12) x)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ c - kimuraEigenval η β j * ∫ y in (0 : ℝ)..x, eigenAlphaRaw η β j y := by
  set α := eigenAlphaRaw η β j
  set A : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, α y
  set g : ℝ → ℝ := fun x ↦ Real.exp (-kimuraPotential η β x) *
    TauCeti.W1p.gradient (eigenEtaV η β j : KimuraW12) x
  have hα_int : IntegrableOn α (Ioo (0 : ℝ) 1) := integrableOn_eigenAlphaRaw η β j
  have hA_cont : ContinuousOn A (Icc (0 : ℝ) 1) := by
    have hα_ii : IntervalIntegrable α volume (0 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hα_int
    simpa [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hα_ii left_mem_uIcc
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) := by
    obtain ⟨_, M, _, _, he⟩ := exists_exp_neg_potential_bounds η β
    have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      Real.isFiniteMeasure_restrict_Ioo 0 1
    have hgrad_int : IntegrableOn (TauCeti.W1p.gradient (eigenEtaV η β j : KimuraW12))
        (Ioo (0 : ℝ) 1) := (Lp.memLp _).integrable one_le_two
    refine (hgrad_int.norm.const_mul M).mono'
      (((Real.continuous_exp.comp
        (contDiff_kimuraPotential η β (n := 0)).continuous.neg).continuousOn.aestronglyMeasurable
        measurableSet_Ioo).mul (Lp.memLp _).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (he x (Ioo_subset_Icc_self hx)).2 (norm_nonneg _)
  have hA_int : IntegrableOn (fun x ↦ kimuraEigenval η β j * A x) (Ioo (0 : ℝ) 1) :=
    (hA_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul (kimuraEigenval η β j)
  have hloc : LocallyIntegrableOn (fun x ↦ g x + kimuraEigenval η β j * A x) (Ioo (0 : ℝ) 1) :=
    (hg_int.add hA_int).locallyIntegrableOn
  have hpair : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x, deriv ψ x • (g x + kimuraEigenval η β j * A x) = 0 := by
    intro ψ hψ hψs
    have hψc : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport ψ).trans (hψs.trans Ioo_subset_Icc_self))
    let phi : 𝓓(kimuraInterval, ℝ) := ⟨ψ, hψ, hψc, hψs⟩
    let v : KimuraH10 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume kimuraInterval 2 phi,
       TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
    have hv_rep : ∀ x ∈ Icc (0 : ℝ) 1, kimuraContRep v x = ψ x := by
      have hae : TauCeti.W1p.value (v : KimuraW12) =ᵐ[volume.restrict (Ioo 0 1)] ψ :=
        TauCeti.W1p.value_ofTestFunctionₗ_ae phi
      have hae2 := (value_ae_eq_kimuraContRep v).symm.trans hae
      rw [MeasureTheory.restrict_Ioo_eq_restrict_Icc] at hae2
      exact Measure.eqOn_Icc_of_ae_eq volume zero_lt_one.ne hae2
        (continuous_kimuraContRep v).continuousOn hψ.continuous.continuousOn
    have hv_grad : TauCeti.W1p.gradient (v : KimuraW12) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        deriv ψ := by
      have h1 := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := kimuraInterval)
        2 phi
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [h1] with x hx
      rw [hx, gradient_eq_deriv, starRingEnd_apply, star_trivial]; rfl
    have heig := kimuraForm_eigenEtaV η β j v
    rw [kimuraForm_apply, inner_kimuraEmbed] at heig
    have hlhs : ∫ x in Ioo (0 : ℝ) 1, Real.exp (-kimuraPotential η β x) *
          (TauCeti.W1p.gradient (eigenEtaV η β j : KimuraW12) x *
            TauCeti.W1p.gradient (v : KimuraW12) x) =
        ∫ x in Ioo (0 : ℝ) 1, deriv ψ x * g x := by
      refine integral_congr_ae ?_
      filter_upwards [hv_grad] with x hx
      rw [hx]; dsimp only [g]; ring
    have hrhs : ∫ x in Ioo (0 : ℝ) 1,
          kimuraWeight η β x * (kimuraContRep (eigenEtaV η β j) x * kimuraContRep v x) =
        ∫ x in Ioo (0 : ℝ) 1, ψ x * α x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [hv_rep x (Ioo_subset_Icc_self hx)]; dsimp only [α, eigenAlphaRaw, eigenEta]; ring
    rw [hlhs, hrhs] at heig
    have hweakA := TauCeti.hasWeakLineDerivOn_intervalIntegral_left hα_int
    have hibp := (TauCeti.hasWeakLineDerivOn_iff_testFunction.1 hweakA).2.2.2 phi
    have hibp' : ∫ x, deriv ψ x * A x = -(∫ x, ψ x * α x) := by
      have h1 : ∫ x, deriv ψ x * A x = ∫ x, lineDeriv ℝ (phi : ℝ → ℝ) x 1 • A x :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [TauCeti.lineDeriv_one]; rfl)
      rw [h1]; exact hibp
    have hψ_supp_eq : ∀ f : ℝ → ℝ,
        (∫ x, deriv ψ x * f x) = ∫ x in Ioo (0 : ℝ) 1, deriv ψ x * f x := fun f ↦ by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; funext x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · simp [indicator_of_mem hx]
      · have hd0 : deriv ψ x = 0 :=
          Function.notMem_support.1 fun hm ↦ hx (hψs (support_deriv_subset hm))
        simp [indicator_of_notMem hx, hd0]
    have hψ_supp_eq0 : ∫ x, ψ x * α x = ∫ x in Ioo (0 : ℝ) 1, ψ x * α x := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; funext x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · simp [indicator_of_mem hx]
      · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψs hm)
        simp [indicator_of_notMem hx, h0]
    have hint1 : Integrable (fun x ↦ deriv ψ x * g x) := by
      obtain ⟨B, hB⟩ := (hψ.continuous_deriv (by simp)).norm.bounded_above_of_compact_support
        hψc.deriv.norm
      set B' := max B 1
      have hsupp : Function.support (fun x ↦ deriv ψ x * g x) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
        hψs (support_deriv_subset (Function.support_mul_subset_left _ _ hx))
      rw [← integrableOn_iff_integrable_of_support_subset hsupp]
      refine (hg_int.norm.const_mul B').mono'
        (((hψ.continuous_deriv (by simp)).aestronglyMeasurable).mul hg_int.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      have hbx : |deriv ψ x| ≤ B' :=
        (show |deriv ψ x| ≤ B by simpa [Real.norm_eq_abs] using hB x).trans (le_max_left B 1)
      simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hbx (abs_nonneg (g x))
    have hint2 : Integrable (fun x ↦ deriv ψ x * (kimuraEigenval η β j * A x)) := by
      have hsupp : Function.support (fun x ↦ deriv ψ x * (kimuraEigenval η β j * A x)) ⊆
          Ioo (0 : ℝ) 1 := fun _ hx ↦
        hψs (support_deriv_subset (Function.support_mul_subset_left _ _ hx))
      rw [← integrableOn_iff_integrable_of_support_subset hsupp]
      exact (((hψ.continuous_deriv (by simp)).continuousOn.mul
        (continuousOn_const.mul hA_cont)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    calc ∫ x, deriv ψ x • (g x + kimuraEigenval η β j * A x)
        = ∫ x, (deriv ψ x * g x + deriv ψ x * (kimuraEigenval η β j * A x)) :=
          integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [smul_eq_mul]; ring)
      _ = (∫ x, deriv ψ x * g x) + ∫ x, deriv ψ x * (kimuraEigenval η β j * A x) :=
          integral_add hint1 hint2
      _ = (∫ x in Ioo (0 : ℝ) 1, deriv ψ x * g x) +
            kimuraEigenval η β j * ∫ x, deriv ψ x * A x := by
          rw [hψ_supp_eq g]
          congr 1
          have : (fun x ↦ deriv ψ x * (kimuraEigenval η β j * A x)) =
              fun x ↦ kimuraEigenval η β j * (deriv ψ x * A x) := funext fun _ ↦ by ring
          rw [this, integral_const_mul]
      _ = kimuraEigenval η β j * (∫ x in Ioo (0 : ℝ) 1, ψ x * α x) +
            kimuraEigenval η β j * (-(∫ x in Ioo (0 : ℝ) 1, ψ x * α x)) := by
          rw [heig, hibp', hψ_supp_eq0]
      _ = 0 := by ring
  obtain ⟨c, hc⟩ := hloc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hpair
  refine ⟨c, ?_⟩
  filter_upwards [hc] with _ hx
  linarith

end KimuraDrift
