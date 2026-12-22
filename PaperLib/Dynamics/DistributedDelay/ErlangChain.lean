module

public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Erlang Distributed-Delay Kernels, Dirac-Delta Asymptotics, and the Linear Chain Trick

This module develops the analytic and differential theory of Erlang (integer-shape Gamma)
distributed-delay kernels, their Dirac-delta concentration and $1/N$ Hille--Taylor asymptotics,
and the linear chain trick on general real Banach spaces in `Dynamics`.

## Main declarations

* `Dynamics.IsTimeDelayKernel`, `Dynamics.distributedMemory`, `Dynamics.erlangKernel`,
  `Dynamics.delayKernelMean`, `Dynamics.delayKernelVariance`, `Dynamics.delayKernelRelativeWidth`.
* `Dynamics.erlangKernel_eq_gammaPDFReal`, `Dynamics.isTimeDelayKernel_erlangKernel`,
  `Dynamics.delayKernelMean_erlangKernel`, `Dynamics.delayKernelVariance_erlangKernel`,
  `Dynamics.delayKernelRelativeWidth_erlangKernel`,
  `Dynamics.integral_Ioi_pow_four_sub_erlangKernel_self`, `Dynamics.integral_erlangKernel_conv`,
  `Dynamics.hasDerivWithinAt_erlangKernel_one_Ici`,
  `Dynamics.hasDerivWithinAt_erlangKernel_succ_Ici`, `Dynamics.hasDerivAt_erlangKernel_succ`.
* `Dynamics.tendsto_integral_erlangKernel_smul`,
  `Dynamics.tendsto_distributedMemory_erlangKernel_self`,
  `Dynamics.abs_distributedMemory_erlangKernel_sub_le`,
  `Dynamics.tendsto_mul_distributedMemory_erlangKernel_sub`.
* `Dynamics.IsBoundedOnPast`, `Dynamics.hasDerivAt_distributedMemory_erlangKernel_one`,
  `Dynamics.distributedMemory_erlangKernel_one_distributedMemory`,
  `Dynamics.hasDerivAt_distributedMemory_erlangKernel_succ`,
  `Dynamics.integral_erlangKernel_smul_deriv_one`, `Dynamics.integral_erlangKernel_smul_deriv_succ`,
  `Dynamics.forall_hasDerivAt_erlangChain_iff`, `Dynamics.unboundedPastChainWitness`.

## References

* Daniel Henrik Nevermann, Claudius Gros, *Mapping dynamical systems with distributed time
  delays to sets of ordinary differential equations*, arXiv:2303.14815 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Dynamics

/-! ### Time-delay kernels, distributed memory, and Erlang kernels -/

/-- A Borel-measurable function $K : \mathbb{R} \to \mathbb{R}$ is a time-delay kernel if it
vanishes on $(-\infty, 0)$, is nonnegative on $[0, \infty)$, is Lebesgue integrable on
$(0, \infty)$, and has unit Lebesgue integral on $(0, \infty)$. -/
class IsTimeDelayKernel (K : ℝ → ℝ) : Prop where
  /-- A time-delay kernel is Borel-measurable on $\mathbb{R}$. -/
  measurable : Measurable K
  /-- A time-delay kernel vanishes identically on $(-\infty, 0)$. -/
  eq_zero_of_neg : ∀ τ < 0, K τ = 0
  /-- A time-delay kernel is pointwise nonnegative on $[0, \infty)$. -/
  nonneg : ∀ τ, 0 ≤ τ → 0 ≤ K τ
  /-- A time-delay kernel is Lebesgue integrable on $(0, \infty)$. -/
  integrableOn_Ioi : IntegrableOn K (Set.Ioi (0 : ℝ)) MeasureTheory.volume
  /-- A time-delay kernel integrates to $1$ on $(0, \infty)$. -/
  integral_Ioi_eq_one : ∫ τ in Set.Ioi (0 : ℝ), K τ = 1

attribute [simp, grind =] IsTimeDelayKernel.integral_Ioi_eq_one

@[grind =]
theorem isTimeDelayKernel_iff (K : ℝ → ℝ) :
    IsTimeDelayKernel K ↔ Measurable K ∧ (∀ τ < 0, K τ = 0) ∧ (∀ τ, 0 ≤ τ → 0 ≤ K τ) ∧
      IntegrableOn K (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧ ∫ τ in Set.Ioi (0 : ℝ), K τ = 1 :=
  ⟨fun h ↦ ⟨h.measurable, h.eq_zero_of_neg, h.nonneg, h.integrableOn_Ioi, h.integral_Ioi_eq_one⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- Every time-delay kernel is globally Lebesgue integrable on $\mathbb{R}$. -/
theorem IsTimeDelayKernel.integrable {K : ℝ → ℝ} [IsTimeDelayKernel K] :
    Integrable K MeasureTheory.volume := by
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨integrableOn_zero.congr_fun
    (fun τ hτ ↦ (IsTimeDelayKernel.eq_zero_of_neg (K := K) τ hτ).symm) measurableSet_Iio,
    IsTimeDelayKernel.integrableOn_Ioi⟩

/-- Every time-delay kernel integrates to $1$ over the entire real line $\mathbb{R}$. -/
@[simp, grind =]
theorem IsTimeDelayKernel.integral_eq_one {K : ℝ → ℝ} [IsTimeDelayKernel K] :
    ∫ τ : ℝ, K τ = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0 : ℝ))
    (fun τ hτ ↦ IsTimeDelayKernel.eq_zero_of_neg (K := K) τ (not_le.mp hτ)),
    integral_Ici_eq_integral_Ioi, IsTimeDelayKernel.integral_Ioi_eq_one]

section DistributedMemory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distributed memory functional $(\mathcal{M}_K x)(t) = \int_0^\infty K(\tau)\, x(t - \tau)
\,\mathrm{d}\tau$ weighting the past of a Banach-space-valued trajectory $x : \mathbb{R} \to E$
by a scalar kernel $K : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def distributedMemory (K : ℝ → ℝ) (x : ℝ → E) (t : ℝ) : E :=
  ∫ τ in Set.Ioi (0 : ℝ), K τ • x (t - τ)

theorem distributedMemory_def (K : ℝ → ℝ) (x : ℝ → E) (t : ℝ) :
    distributedMemory K x t = ∫ τ in Set.Ioi (0 : ℝ), K τ • x (t - τ) := rfl

@[simp, grind =] theorem distributedMemory_zero_left (x : ℝ → E) (t : ℝ) :
    distributedMemory 0 x t = 0 := by simp [distributedMemory_def]

@[simp, grind =] theorem distributedMemory_zero_right (K : ℝ → ℝ) (t : ℝ) :
    distributedMemory K (0 : ℝ → E) t = 0 := by simp [distributedMemory_def]

/-- Evaluating `distributedMemory` against a constant returns that constant for any delay kernel. -/
@[simp] theorem distributedMemory_const [CompleteSpace E] {K : ℝ → ℝ} [IsTimeDelayKernel K]
    (c : E) (t : ℝ) : distributedMemory K (fun _ ↦ c) t = c := by
  rw [distributedMemory_def, integral_smul_const, IsTimeDelayKernel.integral_Ioi_eq_one, one_smul]

/-- `distributedMemory` is additive on trajectories with Bochner-integrable kernel-weighted pasts.
-/
theorem distributedMemory_add {K : ℝ → ℝ} {x y : ℝ → E} {t : ℝ}
    (hx : IntegrableOn (fun τ ↦ K τ • x (t - τ)) (Set.Ioi 0) MeasureTheory.volume)
    (hy : IntegrableOn (fun τ ↦ K τ • y (t - τ)) (Set.Ioi 0) MeasureTheory.volume) :
    distributedMemory K (x + y) t = distributedMemory K x t + distributedMemory K y t := by
  simp only [distributedMemory_def, Pi.add_apply, smul_add]; exact integral_add hx hy

/-- `distributedMemory` commutes with real scalar multiplication of trajectories. -/
@[simp, grind =] theorem distributedMemory_smul (K : ℝ → ℝ) (c : ℝ) (x : ℝ → E) (t : ℝ) :
    distributedMemory K (c • x) t = c • distributedMemory K x t := by
  simp only [distributedMemory_def, Pi.smul_apply]; simp_rw [smul_comm _ c]; exact integral_smul c _

end DistributedMemory

/-- For scalar trajectories $x : \mathbb{R} \to \mathbb{R}$, `distributedMemory K x t` equals
$\int_0^\infty x(t - \tau)\, K(\tau)\,\mathrm{d}\tau$. -/
theorem distributedMemory_real_eq (K x : ℝ → ℝ) (t : ℝ) :
    distributedMemory K x t = ∫ τ in Set.Ioi (0 : ℝ), x (t - τ) * K τ := by
  simp only [distributedMemory_def, smul_eq_mul, mul_comm]

/-- The Erlang distributed-delay kernel $K_m^{(N, T)}(\tau)$ of chain order $N$, horizon $T$, and
stage $m$, equal to $\frac{N^m}{(m - 1)!\, T^m} \tau^{m - 1} \mathrm{e}^{-N \tau / T}$ on
$[0, \infty)$ and $0$ on $(-\infty, 0)$. -/
noncomputable def erlangKernel (N : ℕ) (T : ℝ) (m : ℕ) (τ : ℝ) : ℝ :=
  if 0 ≤ τ then
    (N : ℝ) ^ m / (((m - 1).factorial : ℝ) * T ^ m) * τ ^ (m - 1) * Real.exp (-(N : ℝ) * τ / T)
  else 0

theorem erlangKernel_def (N : ℕ) (T : ℝ) (m : ℕ) (τ : ℝ) :
    erlangKernel N T m τ = if 0 ≤ τ then
      (N : ℝ) ^ m / (((m - 1).factorial : ℝ) * T ^ m) * τ ^ (m - 1) * Real.exp (-(N : ℝ) * τ / T)
    else 0 := rfl

@[simp, grind =] theorem erlangKernel_of_neg {N : ℕ} {T : ℝ} {m : ℕ} {τ : ℝ} (hτ : τ < 0) :
    erlangKernel N T m τ = 0 := by rw [erlangKernel_def, ite_eq_right (not_le.mpr hτ)]

theorem erlangKernel_of_nonneg {N : ℕ} {T : ℝ} {m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    erlangKernel N T m τ = (N : ℝ) ^ m / (((m - 1).factorial : ℝ) * T ^ m) * τ ^ (m - 1) *
      Real.exp (-(N : ℝ) * τ / T) := by rw [erlangKernel_def, ite_eq_left hτ]

/-- Closed-form expression for $K_1^{(N, T)}(\tau) = (N / T) \mathrm{e}^{-N \tau / T}$ on
$[0, \infty)$. -/
theorem erlangKernel_one_of_nonneg {N : ℕ} {T : ℝ} {τ : ℝ} (hτ : 0 ≤ τ) :
    erlangKernel N T 1 τ = (N : ℝ) / T * Real.exp (-(N : ℝ) * τ / T) := by
  rw [erlangKernel_of_nonneg hτ]; simp

@[simp, grind =] theorem erlangKernel_one_zero (N : ℕ) (T : ℝ) :
    erlangKernel N T 1 0 = (N : ℝ) / T := by rw [erlangKernel_one_of_nonneg le_rfl]; simp

@[simp, grind =] theorem erlangKernel_zero_of_two_le {N : ℕ} {T : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    erlangKernel N T m 0 = 0 := by
  rw [erlangKernel_of_nonneg le_rfl, zero_pow (by omega : m - 1 ≠ 0)]; ring

/-- $K_m^{(N, T)}(\tau) \ge 0$ for all $\tau \in \mathbb{R}$ when $T \ge 0$. -/
theorem erlangKernel_nonneg {N : ℕ} {T : ℝ} {m : ℕ} (hT : 0 ≤ T) (τ : ℝ) :
    0 ≤ erlangKernel N T m τ := by
  rw [erlangKernel_def]; split_ifs
  · positivity
  · exact le_rfl

/-- $K_m^{(N, T)}(\tau) > 0$ on $(0, \infty)$ when $N \ge 1$ and $T > 0$. -/
theorem erlangKernel_pos {N : ℕ} {T : ℝ} {m : ℕ} {τ : ℝ}
    (hN : 1 ≤ N) (hT : 0 < T) (hτ : 0 < τ) : 0 < erlangKernel N T m τ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [erlangKernel_of_nonneg hτ.le]; positivity

/-- The Erlang kernel $K_m^{(N, T)}$ is Borel-measurable on $\mathbb{R}$. -/
@[fun_prop] theorem measurable_erlangKernel (N : ℕ) (T : ℝ) (m : ℕ) :
    Measurable (erlangKernel N T m) := by
  unfold erlangKernel; exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

/-- Mean delay $\mu = \int_0^\infty \tau K(\tau)\,\mathrm{d}\tau$ of a kernel $K$. -/
noncomputable def delayKernelMean (K : ℝ → ℝ) : ℝ := ∫ τ in Set.Ioi (0 : ℝ), τ * K τ

/-- Delay variance $\sigma^2 = \int_0^\infty (\tau - \mu)^2 K(\tau)\,\mathrm{d}\tau$ around
`delayKernelMean K`. -/
noncomputable def delayKernelVariance (K : ℝ → ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), (τ - delayKernelMean K) ^ 2 * K τ

/-- Dimensionless relative width (coefficient of variation) $\sigma / \mu$ of a delay kernel $K$. -/
noncomputable def delayKernelRelativeWidth (K : ℝ → ℝ) : ℝ :=
  Real.sqrt (delayKernelVariance K) / delayKernelMean K

theorem delayKernelMean_def (K : ℝ → ℝ) :
    delayKernelMean K = ∫ τ in Set.Ioi (0 : ℝ), τ * K τ := rfl

theorem delayKernelVariance_def (K : ℝ → ℝ) :
    delayKernelVariance K = ∫ τ in Set.Ioi (0 : ℝ), (τ - delayKernelMean K) ^ 2 * K τ := rfl

theorem delayKernelRelativeWidth_def (K : ℝ → ℝ) :
    delayKernelRelativeWidth K = Real.sqrt (delayKernelVariance K) / delayKernelMean K := rfl

@[simp, grind =] theorem delayKernelMean_zero : delayKernelMean 0 = 0 := by
  simp [delayKernelMean_def]

@[simp, grind =] theorem delayKernelVariance_zero : delayKernelVariance 0 = 0 := by
  simp [delayKernelVariance_def]

@[simp, grind =] theorem delayKernelRelativeWidth_zero : delayKernelRelativeWidth 0 = 0 := by
  simp [delayKernelRelativeWidth_def]

/-! ### Gamma identification, moments, convolution semigroup, and derivative recurrence -/

/-- For $N \ge 1$, $m \ge 1$, and $T > 0$, $K_m^{(N, T)}(\tau)$ coincides pointwise on $\mathbb{R}$
with `ProbabilityTheory.gammaPDFReal` of shape $m$ and rate $N / T$. -/
theorem erlangKernel_eq_gammaPDFReal {N : ℕ} {T : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) (τ : ℝ) :
    erlangKernel N T m τ = ProbabilityTheory.gammaPDFReal (m : ℝ) ((N : ℝ) / T) τ := by
  have hr : ((N : ℝ) / T) ≠ 0 := (div_pos (Nat.cast_pos.mpr hN) hT).ne'
  rcases lt_or_ge τ 0 with hτ | hτ
  · rw [erlangKernel_of_neg hτ, ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hτ)]
  · rw [(div_eq_iff (pow_ne_zero m hr)).mp (TauCeti.Probability.gammaPDFReal_nat_div_pow hm hr hτ),
      erlangKernel_of_nonneg hτ, div_pow, show -((N : ℝ) / T * τ) = -(N : ℝ) * τ / T by ring]
    have hfac : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hT_ne : T ≠ 0 := hT.ne'; field_simp

/-- $K_m^{(N, T)}$ is globally Lebesgue integrable on $\mathbb{R}$ when $N, m \ge 1$ and $T > 0$. -/
theorem integrable_erlangKernel {N : ℕ} {T : ℝ} {m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) :
    Integrable (erlangKernel N T m) MeasureTheory.volume := by
  rw [funext (erlangKernel_eq_gammaPDFReal hN hm hT)]
  exact TauCeti.Probability.integrable_gammaPDFReal (Nat.cast_pos.mpr hm)
    (div_pos (Nat.cast_pos.mpr hN) hT)

/-- $K_m^{(N, T)}$ is Lebesgue integrable on $(0, \infty)$ when $N, m \ge 1$ and $T > 0$. -/
theorem integrableOn_erlangKernel_Ioi {N : ℕ} {T : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) :
    IntegrableOn (erlangKernel N T m) (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
  (integrable_erlangKernel hN hm hT).integrableOn

/-- $K_m^{(N, T)}$ integrates to $1$ on $(0, \infty)$ when $N, m \ge 1$ and $T > 0$. -/
@[simp, grind =]
theorem integral_Ioi_erlangKernel {N : ℕ} {T : ℝ} {m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) :
    ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T m τ = 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : 0 < (N : ℝ) / T := div_pos (Nat.cast_pos.mpr hN) hT
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) ((N : ℝ) / T)) :=
    isProbabilityMeasure_gammaMeasure hm_pos hr_pos
  have h1 : ∫ τ : ℝ, (1 : ℝ) ∂gammaMeasure (m : ℝ) ((N : ℝ) / T) = 1 := by
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [TauCeti.Probability.integral_gammaMeasure_eq hm_pos hr_pos] at h1
  simp only [smul_eq_mul, mul_one] at h1
  rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun τ hτ ↦ erlangKernel_of_neg (not_le.mp hτ)),
    funext (erlangKernel_eq_gammaPDFReal hN hm hT)]
  exact h1

/-- Every Erlang kernel $K_m^{(N, T)}$ with $N, m \ge 1$ and $T > 0$ is a time-delay kernel. -/
theorem isTimeDelayKernel_erlangKernel {N : ℕ} {T : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) : IsTimeDelayKernel (erlangKernel N T m) where
  measurable := measurable_erlangKernel N T m
  eq_zero_of_neg _ hτ := erlangKernel_of_neg hτ
  nonneg τ _ := erlangKernel_nonneg hT.le τ
  integrableOn_Ioi := integrableOn_erlangKernel_Ioi hN hm hT
  integral_Ioi_eq_one := integral_Ioi_erlangKernel hN hm hT

/-- $K_m^{(N, T)}$ integrates to $1$ over $\mathbb{R}$ when $N, m \ge 1$ and $T > 0$. -/
@[simp, grind =]
theorem integral_erlangKernel {N : ℕ} {T : ℝ} {m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) :
    ∫ τ : ℝ, erlangKernel N T m τ = 1 := by
  let _ : IsTimeDelayKernel (erlangKernel N T m) := isTimeDelayKernel_erlangKernel hN hm hT
  exact IsTimeDelayKernel.integral_eq_one

private lemma integral_Ioi_mul_erlangKernel_eq_gammaMeasure {N : ℕ} {T : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) (g : ℝ → ℝ) :
    (∫ τ in Set.Ioi (0 : ℝ), g τ * erlangKernel N T m τ) =
      ∫ τ : ℝ, g τ ∂gammaMeasure (m : ℝ) ((N : ℝ) / T) := by
  rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun τ hτ ↦ by rw [erlangKernel_of_neg (not_le.mp hτ), mul_zero]),
    TauCeti.Probability.integral_gammaMeasure_eq (Nat.cast_pos.mpr hm)
      (div_pos (Nat.cast_pos.mpr hN) hT)]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only; rw [erlangKernel_eq_gammaPDFReal hN hm hT τ, smul_eq_mul, mul_comm]

/-- The mean of the Erlang kernel $K_m^{(N, T)}$ is $m T / N$. -/
@[simp, grind =]
theorem delayKernelMean_erlangKernel {N : ℕ} {T : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) :
    delayKernelMean (erlangKernel N T m) = (m : ℝ) * T / (N : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [delayKernelMean_def, integral_Ioi_mul_erlangKernel_eq_gammaMeasure hN hm hT,
    TauCeti.Probability.integral_id_gammaMeasure hm_pos (div_pos hN_pos hT)]; field_simp

/-- The variance of the Erlang kernel $K_m^{(N, T)}$ is $m T^2 / N^2$. -/
@[simp, grind =]
theorem delayKernelVariance_erlangKernel {N : ℕ} {T : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) :
    delayKernelVariance (erlangKernel N T m) = (m : ℝ) * T ^ 2 / (N : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr_pos : 0 < (N : ℝ) / T := div_pos hN_pos hT
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) ((N : ℝ) / T)) :=
    isProbabilityMeasure_gammaMeasure hm_pos hr_pos
  have hmean := (integral_Ioi_mul_erlangKernel_eq_gammaMeasure hN hm hT (fun τ ↦ τ)).symm
  rw [delayKernelVariance_def, integral_Ioi_mul_erlangKernel_eq_gammaMeasure hN hm hT]
  have hvar : variance id (gammaMeasure (m : ℝ) ((N : ℝ) / T)) =
      ∫ τ : ℝ, (τ - delayKernelMean (erlangKernel N T m)) ^ 2
        ∂gammaMeasure (m : ℝ) ((N : ℝ) / T) := by
    rw [variance_eq_integral aemeasurable_id]; simp only [id_eq]; rw [hmean, delayKernelMean_def]
  rw [← hvar, TauCeti.Probability.variance_id_gammaMeasure hm_pos hr_pos]; field_simp

/-- The relative width $\sigma / \mu$ of the Erlang kernel $K_m^{(N, T)}$ equals $1 / \sqrt{m}$. -/
@[simp, grind =]
theorem delayKernelRelativeWidth_erlangKernel {N : ℕ} {T : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) :
    delayKernelRelativeWidth (erlangKernel N T m) = 1 / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [delayKernelRelativeWidth_def, delayKernelVariance_erlangKernel hN hm hT,
    delayKernelMean_erlangKernel hN hm hT, Real.sqrt_div (by positivity),
    Real.sqrt_mul hm_pos.le, Real.sqrt_sq hT.le, Real.sqrt_sq hN_pos.le]
  have hsq := Real.mul_self_sqrt hm_pos.le; field_simp; linarith

/-- At the terminal stage $m = N$, $K_N^{(N, T)}$ has mean delay $T$. -/
@[grind =]
theorem delayKernelMean_erlangKernel_self {N : ℕ} {T : ℝ} (hN : 1 ≤ N) (hT : 0 < T) :
    delayKernelMean (erlangKernel N T N) = T := by
  rw [delayKernelMean_erlangKernel hN hN hT, mul_div_cancel_left₀ T (Nat.cast_pos.mpr hN).ne']

/-- At the terminal stage $m = N$, $K_N^{(N, T)}$ has variance $T^2 / N$. -/
@[grind =]
theorem delayKernelVariance_erlangKernel_self {N : ℕ} {T : ℝ} (hN : 1 ≤ N) (hT : 0 < T) :
    delayKernelVariance (erlangKernel N T N) = T ^ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [delayKernelVariance_erlangKernel hN hN hT]; field_simp

/-- At the terminal stage $m = N$, $K_N^{(N, T)}$ has relative width $1 / \sqrt{N}$. -/
@[grind =]
theorem delayKernelRelativeWidth_erlangKernel_self {N : ℕ} {T : ℝ} (hN : 1 ≤ N) (hT : 0 < T) :
    delayKernelRelativeWidth (erlangKernel N T N) = 1 / Real.sqrt (N : ℝ) :=
  delayKernelRelativeWidth_erlangKernel hN hN hT

private lemma integrableOn_pow_sub_mul_erlangKernel_Ioi {N m : ℕ} {T : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) (c : ℝ) (k : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ (τ - c) ^ k * erlangKernel N T m τ)
      (Set.Ioi 0) MeasureTheory.volume := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : 0 < (N : ℝ) / T := div_pos (Nat.cast_pos.mpr hN) hT
  let μ : Measure ℝ := gammaMeasure (m : ℝ) ((N : ℝ) / T)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hm_pos hr_pos
  have hfin : ∀ n : ℕ, Integrable
      (fun τ : ℝ ↦ ∑ j ∈ Finset.range n, τ ^ j * (-c) ^ (k - j) * (k.choose j : ℝ)) μ := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (((TauCeti.Probability.integrable_pow_gammaMeasure hm_pos hr_pos n).mul_const
        ((-c) ^ (k - n))).mul_const _)
  have hsub : Integrable (fun τ : ℝ ↦ (τ - c) ^ k) μ :=
    (hfin (k + 1)).congr (ae_of_all _ fun τ ↦ by dsimp only; rw [← add_pow, ← sub_eq_add_neg])
  rw [TauCeti.Probability.integrable_gammaMeasure_iff hm_pos hr_pos] at hsub
  refine hsub.integrableOn.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [erlangKernel_eq_gammaPDFReal hN hm hT τ, smul_eq_mul, mul_comm]

/-- The fourth central moment of $K_N^{(N, T)}$ around $T$ is $3 (N + 2) T^4 / N^3$. -/
theorem integral_Ioi_pow_four_sub_erlangKernel_self {N : ℕ} {T : ℝ} (hN : 1 ≤ N) (hT : 0 < T) :
    ∫ τ in Set.Ioi (0 : ℝ), (τ - T) ^ 4 * erlangKernel N T N τ =
      3 * ((N : ℝ) + 2) * T ^ 4 / (N : ℝ) ^ 3 := by
  have ha : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set a : ℝ := (N : ℝ); set r : ℝ := a / T; have hr : 0 < r := div_pos ha hT
  let μ : Measure ℝ := gammaMeasure a r
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure ha hr
  rw [integral_Ioi_mul_erlangKernel_eq_gammaMeasure hN hN hT]
  simp_rw [show ∀ τ : ℝ, (τ - T) ^ 4 =
    τ ^ 4 - 4 * T * τ ^ 3 + 6 * T ^ 2 * τ ^ 2 - 4 * T ^ 3 * τ + T ^ 4 from fun _ ↦ by ring]
  have hint (k : ℕ) : Integrable (fun τ : ℝ ↦ τ ^ k) μ :=
    TauCeti.Probability.integrable_pow_gammaMeasure ha hr k
  have h1 : Integrable (fun τ : ℝ ↦ τ) μ := by simpa using hint 1
  have hs1 : Integrable (fun τ : ℝ ↦ τ ^ 4 - 4 * T * τ ^ 3) μ :=
    (hint 4).sub ((hint 3).const_mul (4 * T))
  have hs2 : Integrable (fun τ : ℝ ↦ τ ^ 4 - 4 * T * τ ^ 3 + 6 * T ^ 2 * τ ^ 2) μ :=
    hs1.add ((hint 2).const_mul (6 * T ^ 2))
  have hs3 : Integrable (fun τ : ℝ ↦ τ ^ 4 - 4 * T * τ ^ 3 + 6 * T ^ 2 * τ ^ 2 - 4 * T ^ 3 * τ) μ :=
    hs2.sub (h1.const_mul (4 * T ^ 3))
  rw [integral_add hs3 (integrable_const (T ^ 4)), integral_sub hs2 (h1.const_mul _),
    integral_add hs1 ((hint 2).const_mul _), integral_sub (hint 4) ((hint 3).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  have hGa := (Real.Gamma_pos_of_pos ha).ne'
  have hm3 : ∫ τ : ℝ, τ ^ 3 ∂μ = a * (a + 1) * (a + 2) / r ^ 3 := by
    have hp := TauCeti.Probability.integral_pow_gammaMeasure ha hr 3
    norm_num only [Nat.cast_ofNat] at hp
    rw [hp, show a + 3 = a + 2 + 1 by ring, Real.Gamma_add_one (by positivity),
      show a + 2 = a + 1 + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one ha.ne']; field_simp
  have hm4 : ∫ τ : ℝ, τ ^ 4 ∂μ = a * (a + 1) * (a + 2) * (a + 3) / r ^ 4 := by
    have hp := TauCeti.Probability.integral_pow_gammaMeasure ha hr 4
    norm_num only [Nat.cast_ofNat] at hp
    rw [hp, show a + 4 = a + 3 + 1 by ring, Real.Gamma_add_one (by positivity),
      show a + 3 = a + 2 + 1 by ring, Real.Gamma_add_one (by positivity),
      show a + 2 = a + 1 + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one ha.ne']; field_simp
  rw [hm4, hm3, TauCeti.Probability.integral_sq_gammaMeasure ha hr,
    TauCeti.Probability.integral_id_gammaMeasure ha hr]; dsimp only [r]; field_simp; ring

private lemma integral_pow_mul_pow_sub (a b : ℕ) (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, s ^ a * (τ - s) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) * τ ^ (a + b + 1) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ, Nat.cast_mul]
    have hfac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  | succ b ih =>
    let F : ℝ → ℝ := fun s ↦ 1 / ((a : ℝ) + 1) * s ^ (a + 1) * (τ - s) ^ (b + 1)
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt F (s ^ a * (τ - s) ^ (b + 1) -
        ((b : ℝ) + 1) / ((a : ℝ) + 1) * (s ^ (a + 1) * (τ - s) ^ b)) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 / ((a : ℝ) + 1) * x ^ (a + 1)) (s ^ a) s :=
        ((hasDerivAt_pow (a + 1) s).const_mul (1 / ((a : ℝ) + 1))).congr_deriv
          (by push_cast; field_simp)
      have hd2 : HasDerivAt (fun x : ℝ ↦ (τ - x) ^ (b + 1)) (-(((b : ℝ) + 1) * (τ - s) ^ b)) s :=
        (((hasDerivAt_id' s).const_sub τ).pow (b + 1)).congr_deriv (by push_cast; ring)
      exact (hd1.mul hd2).congr_deriv (by ring)
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ s ^ a * (τ - s) ^ (b + 1)) volume 0 τ :=
      Continuous.intervalIntegrable (by fun_prop) 0 τ
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ ((b : ℝ) + 1) / ((a : ℝ) + 1) * (s ^ (a + 1) * (τ - s) ^ b)) volume 0 τ :=
      Continuous.intervalIntegrable (by fun_prop) 0 τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint1.sub hint2)
    simp only [F, zero_pow (Nat.succ_ne_zero a), zero_pow (Nat.succ_ne_zero b), mul_zero, zero_mul,
      sub_self] at hftc
    rw [intervalIntegral.integral_sub hint1 hint2, sub_eq_zero,
      intervalIntegral.integral_const_mul, ih (a + 1)] at hftc
    rw [hftc, show a + 1 + b + 1 = a + (b + 1) + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hdenom : (((a + (b + 1) + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

/-- Finite-horizon causal convolution semigroup property of Erlang kernels: for $N \ge 1$,
$m_1, m_2 \ge 1$, $T > 0$, and $\tau \ge 0$,
$\int_0^\tau K_{m_1}^{(N, T)}(s)\, K_{m_2}^{(N, T)}(\tau - s)\,\mathrm{d}s =
K_{m_1 + m_2}^{(N, T)}(\tau)$. -/
theorem integral_erlangKernel_conv {N m₁ m₂ : ℕ} {T τ : ℝ}
    (hN : 1 ≤ N) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hT : 0 < T) (hτ : 0 ≤ τ) :
    ∫ s in (0 : ℝ)..τ, erlangKernel N T m₁ s * erlangKernel N T m₂ (τ - s) =
      erlangKernel N T (m₁ + m₂) τ := by
  have hcongr : EqOn (fun s ↦ erlangKernel N T m₁ s * erlangKernel N T m₂ (τ - s))
      (fun s ↦ ((N : ℝ) ^ m₁ / (((m₁ - 1).factorial : ℝ) * T ^ m₁) *
        ((N : ℝ) ^ m₂ / (((m₂ - 1).factorial : ℝ) * T ^ m₂)) *
        Real.exp (-(N : ℝ) * τ / T)) * (s ^ (m₁ - 1) * (τ - s) ^ (m₂ - 1))) (uIcc 0 τ) := by
    intro s hs; rw [uIcc_of_le hτ] at hs; dsimp only
    rw [erlangKernel_of_nonneg hs.1, erlangKernel_of_nonneg (sub_nonneg.mpr hs.2)]
    have hexp : Real.exp (-(N : ℝ) * s / T) * Real.exp (-(N : ℝ) * (τ - s) / T) =
        Real.exp (-(N : ℝ) * τ / T) := by rw [← Real.exp_add]; congr 1; ring
    calc
      _ = ((N : ℝ) ^ m₁ / (((m₁ - 1).factorial : ℝ) * T ^ m₁) *
            ((N : ℝ) ^ m₂ / (((m₂ - 1).factorial : ℝ) * T ^ m₂)) *
            (Real.exp (-(N : ℝ) * s / T) * Real.exp (-(N : ℝ) * (τ - s) / T))) *
            (s ^ (m₁ - 1) * (τ - s) ^ (m₂ - 1)) := by ring
      _ = _ := by rw [hexp]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_pow_mul_pow_sub (m₁ - 1) (m₂ - 1) τ, erlangKernel_of_nonneg hτ,
    show m₁ - 1 + (m₂ - 1) + 1 = m₁ + m₂ - 1 by omega, pow_add (N : ℝ) m₁ m₂, pow_add T m₁ m₂]
  have hf1 : ((m₁ - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((m₂ - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf12 : ((m₁ + m₂ - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'; have hT_ne : T ≠ 0 := hT.ne'; field_simp

/-- Right-hand derivative of $K_1^{(N, T)}$ on $[0, \infty)$: for $N \ge 1$, $T > 0$, and
$\tau \ge 0$, $\frac{\mathrm{d}}{\mathrm{d}\tau} K_1^{(N, T)}(\tau) =
-(1 / (T / N)) K_1^{(N, T)}(\tau)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_erlangKernel_one_Ici {N : ℕ} {T τ : ℝ}
    (hN : 1 ≤ N) (hT : 0 < T) (hτ : 0 ≤ τ) :
    HasDerivWithinAt (erlangKernel N T 1)
      (-(1 / (T / (N : ℝ))) * erlangKernel N T 1 τ) (Set.Ici 0) τ := by
  have hexp : HasDerivAt (fun x : ℝ ↦ -(N : ℝ) * x / T) (-(N : ℝ) / T) τ :=
    (((hasDerivAt_id' τ).const_mul (-(N : ℝ))).div_const T).congr_deriv (by ring)
  have hd : HasDerivAt (fun x : ℝ ↦ (N : ℝ) / T * Real.exp (-(N : ℝ) * x / T))
      (-(1 / (T / (N : ℝ))) * erlangKernel N T 1 τ) τ := by
    refine (hexp.exp.const_mul ((N : ℝ) / T)).congr_deriv ?_
    rw [erlangKernel_one_of_nonneg hτ]
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hT_ne : T ≠ 0 := hT.ne'
    field_simp
  exact hd.hasDerivWithinAt.congr (fun _ hx ↦ erlangKernel_one_of_nonneg hx)
    (erlangKernel_one_of_nonneg hτ)

/-- Two-sided derivative of $K_1^{(N, T)}$ on $(0, \infty)$. -/
theorem hasDerivAt_erlangKernel_one {N : ℕ} {T τ : ℝ}
    (hN : 1 ≤ N) (hT : 0 < T) (hτ : 0 < τ) :
    HasDerivAt (erlangKernel N T 1) (-(1 / (T / (N : ℝ))) * erlangKernel N T 1 τ) τ :=
  (hasDerivWithinAt_erlangKernel_one_Ici hN hT hτ.le).hasDerivAt (Ici_mem_nhds hτ)

/-- Right-hand derivative recurrence for $K_{m + 1}^{(N, T)}$ on $[0, \infty)$: for $N \ge 1$,
$m \ge 1$, $T > 0$, and $\tau \ge 0$, $\frac{\mathrm{d}}{\mathrm{d}\tau} K_{m + 1}^{(N, T)}(\tau)
= (K_m^{(N, T)}(\tau) - K_{m + 1}^{(N, T)}(\tau)) / (T / N)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_erlangKernel_succ_Ici {N m : ℕ} {T τ : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) (hτ : 0 ≤ τ) :
    HasDerivWithinAt (erlangKernel N T (m + 1))
      ((erlangKernel N T m τ - erlangKernel N T (m + 1) τ) / (T / (N : ℝ))) (Set.Ici 0) τ := by
  let c : ℝ := (N : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * T ^ (m + 1))
  have hd : HasDerivAt (fun x : ℝ ↦ c * (x ^ m * Real.exp (-(N : ℝ) * x / T)))
      ((erlangKernel N T m τ - erlangKernel N T (m + 1) τ) / (T / (N : ℝ))) τ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(N : ℝ) * x / T) (-(N : ℝ) / T) τ :=
      (((hasDerivAt_id' τ).const_mul (-(N : ℝ))).div_const T).congr_deriv (by ring)
    refine (((hasDerivAt_pow m τ).mul hlin.exp).const_mul c).congr_deriv ?_
    rw [erlangKernel_of_nonneg hτ, erlangKernel_of_nonneg hτ]
    simp only [c, Nat.add_sub_cancel]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ]
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hT_ne : T ≠ 0 := hT.ne'
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp; ring
  refine hd.hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
  · rw [erlangKernel_of_nonneg hx]; simp only [c, Nat.add_sub_cancel, mul_assoc]
  · rw [erlangKernel_of_nonneg hτ]; simp only [c, Nat.add_sub_cancel, mul_assoc]

/-- Two-sided derivative recurrence for $K_{m + 1}^{(N, T)}$ on $(0, \infty)$ for $m \ge 1$. -/
theorem hasDerivAt_erlangKernel_succ_of_pos {N m : ℕ} {T τ : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) (hτ : 0 < τ) :
    HasDerivAt (erlangKernel N T (m + 1))
      ((erlangKernel N T m τ - erlangKernel N T (m + 1) τ) / (T / (N : ℝ))) τ :=
  (hasDerivWithinAt_erlangKernel_succ_Ici hN hm hT hτ.le).hasDerivAt (Ici_mem_nhds hτ)

/-- Global two-sided derivative recurrence for $K_{m + 1}^{(N, T)}$ on $\mathbb{R}$ when
$m \ge 2$. -/
theorem hasDerivAt_erlangKernel_succ {N m : ℕ} {T : ℝ}
    (hN : 1 ≤ N) (hm : 2 ≤ m) (hT : 0 < T) (τ : ℝ) :
    HasDerivAt (erlangKernel N T (m + 1))
      ((erlangKernel N T m τ - erlangKernel N T (m + 1) τ) / (T / (N : ℝ))) τ := by
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · rw [erlangKernel_of_neg hτ, erlangKernel_of_neg hτ, sub_self, zero_div]
    exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hτ) fun _ hx ↦ erlangKernel_of_neg hx)
  · have hright := hasDerivWithinAt_erlangKernel_succ_Ici hN (by omega : 1 ≤ m) hT le_rfl
    have hleft : HasDerivWithinAt (erlangKernel N T (m + 1))
        ((erlangKernel N T m 0 - erlangKernel N T (m + 1) 0) / (T / (N : ℝ))) (Set.Iic 0) 0 := by
      rw [erlangKernel_zero_of_two_le hm, erlangKernel_zero_of_two_le (by omega : 2 ≤ m + 1),
        sub_self, zero_div]
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr (fun x hx ↦ ?_)
        (erlangKernel_zero_of_two_le (by omega : 2 ≤ m + 1))
      rcases lt_or_eq_of_le hx with hx_neg | rfl
      · exact erlangKernel_of_neg hx_neg
      · exact erlangKernel_zero_of_two_le (by omega : 2 ≤ m + 1)
    have hunion := hleft.union hright
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · exact hasDerivAt_erlangKernel_succ_of_pos hN (by omega : 1 ≤ m) hT hτ

/-! ### Dirac-delta concentration and quantitative $1/N$ Hille--Taylor asymptotics -/

section DiracConcentration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Weak Dirac-delta concentration of Erlang kernels on real Banach spaces: if $T > 0$, $r \ge 0$,
$m_N \ge 1$ eventually, and $m_N / N \to r$, then for every strongly measurable $\varphi$ on
$(0, \infty)$ bounded on $[0, \infty)$ and continuous within $[0, \infty)$ at $r T$,
$\int_0^\infty K_{m_N}^{(N, T)}(\tau)\,\varphi(\tau)\,\mathrm{d}\tau \to \varphi(r T)$. -/
theorem tendsto_integral_erlangKernel_smul {T r : ℝ} (hT : 0 < T) (hr : 0 ≤ r)
    {m : ℕ → ℕ} (hm : ∀ᶠ N in Filter.atTop, 1 ≤ m N)
    (hm_lim : Filter.Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) Filter.atTop (nhds r))
    {φ : ℝ → E} (hφ_meas : AEStronglyMeasurable φ (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hφ_bdd : ∃ C, ∀ τ ≥ 0, ‖φ τ‖ ≤ C)
    (hφ_cont : ContinuousWithinAt φ (Set.Ici 0) (r * T)) :
    Filter.Tendsto (fun N : ℕ ↦ ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T (m N) τ • φ τ)
      Filter.atTop (nhds (φ (r * T))) := by
  obtain ⟨C₀, hC₀⟩ := hφ_bdd; set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hφ_le (τ : ℝ) (hτ : 0 ≤ τ) : ‖φ τ‖ ≤ C := (hC₀ τ hτ).trans (le_max_left C₀ 1)
  have hφ_rT_le : ‖φ (r * T)‖ ≤ C := hφ_le (r * T) (mul_nonneg hr hT.le)
  let μseq : ℕ → ℝ := fun N ↦ (m N : ℝ) * T / (N : ℝ)
  let σsq : ℕ → ℝ := fun N ↦ (m N : ℝ) * T ^ 2 / (N : ℝ) ^ 2
  have hμ_lim : Tendsto μseq atTop (nhds (r * T)) :=
    (hm_lim.mul_const T).congr fun N ↦ by simp only [μseq, div_mul_eq_mul_div]
  have hσ_lim : Tendsto σsq atTop (nhds 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ T ^ 2 * ((N : ℝ))⁻¹) atTop (nhds (T ^ 2 * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (T ^ 2)
    simpa only [mul_zero] using (hm_lim.mul hinv).congr fun N ↦ by dsimp only [σsq]; ring
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hφ_cont (ε / 2) (half_pos hε)
  have hμ_ev := Metric.tendsto_nhds.mp hμ_lim (δ / 2) (half_pos hδ_pos)
  have hσ_ev : ∀ᶠ N in atTop, 8 * C / δ ^ 2 * σsq N < ε / 2 := by
    have hlim2 := hσ_lim.const_mul (8 * C / δ ^ 2); rw [mul_zero] at hlim2
    exact (tendsto_order.mp hlim2).2 (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((eventually_ge_atTop 1).and hm).and (hμ_ev.and hσ_ev))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨⟨hN1, hmN⟩, hμN, hσN⟩ := hN₀ N hN
  let K : ℝ → ℝ := erlangKernel N T (m N)
  let _ : IsTimeDelayKernel K := isTimeDelayKernel_erlangKernel hN1 hmN hT
  have hint_φ : IntegrableOn (fun τ ↦ K τ • φ τ) (Ioi 0) volume := by
    refine Integrable.mono' ((integrableOn_erlangKernel_Ioi hN1 hmN hT).const_mul C)
      ((measurable_erlangKernel N T (m N)).aestronglyMeasurable.smul hφ_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [norm_smul, Real.norm_of_nonneg (erlangKernel_nonneg hT.le τ), mul_comm]
    exact mul_le_mul_of_nonneg_right (hφ_le τ hτ.out.le) (erlangKernel_nonneg hT.le τ)
  rw [dist_eq_norm, ← distributedMemory_const (K := K) (φ (r * T)) 0, distributedMemory_def,
    ← integral_sub (f := fun τ ↦ K τ • φ τ) (g := fun τ ↦ K τ • φ (r * T)) hint_φ
      ((integrableOn_erlangKernel_Ioi hN1 hmN hT).smul_const (φ (r * T)))]
  simp_rw [← smul_sub]
  have hint_var := integrableOn_pow_sub_mul_erlangKernel_Ioi hN1 hmN hT (μseq N) 2
  have hpt : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ‖K τ • (φ τ - φ (r * T))‖ ≤
      ε / 2 * K τ + 8 * C / δ ^ 2 * ((τ - μseq N) ^ 2 * K τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 ≤ τ := hτ.out.le; have hK0 : 0 ≤ K τ := erlangKernel_nonneg hT.le τ
    rw [norm_smul, Real.norm_of_nonneg hK0]
    rcases lt_or_ge (dist τ (r * T)) δ with hclose | hfar
    · have hlt : ‖φ τ - φ (r * T)‖ ≤ ε / 2 := by rw [← dist_eq_norm]; exact (hδ hτ0 hclose).le
      exact (mul_le_mul_of_nonneg_left hlt hK0).trans
        ((mul_comm _ _).le.trans (le_add_of_nonneg_right (by positivity)))
    · rw [Real.dist_eq] at hfar hμN
      have hdiff : δ / 2 ≤ |τ - μseq N| := by
        have htri := abs_sub_abs_le_abs_sub (τ - r * T) (μseq N - r * T)
        rw [show (τ - r * T) - (μseq N - r * T) = τ - μseq N by ring] at htri; linarith
      have h1_le : 1 ≤ 4 * (τ - μseq N) ^ 2 / δ ^ 2 := by
        have hsq : (δ / 2) ^ 2 ≤ (τ - μseq N) ^ 2 := by
          rw [sq_le_sq, abs_of_pos (half_pos hδ_pos)]; exact hdiff
        rw [one_le_div (sq_pos_of_pos hδ_pos)]; nlinarith
      have hnorm2C : ‖φ τ - φ (r * T)‖ ≤ 8 * C / δ ^ 2 * (τ - μseq N) ^ 2 :=
        ((norm_sub_le _ _).trans (add_le_add (hφ_le τ hτ0) hφ_rT_le)).trans (by
          have hm := (mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ 2 * C)).trans_eq
            (by ring : 2 * C * (4 * (τ - μseq N) ^ 2 / δ ^ 2) = 8 * C / δ ^ 2 * (τ - μseq N) ^ 2)
          linarith)
      exact (mul_le_mul_of_nonneg_left hnorm2C hK0).trans ((by ring_nf :
        K τ * (8 * C / δ ^ 2 * (τ - μseq N) ^ 2) =
          8 * C / δ ^ 2 * ((τ - μseq N) ^ 2 * K τ)).le.trans
          (le_add_of_nonneg_left (by positivity)))
  refine ((norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (((integrableOn_erlangKernel_Ioi hN1 hmN hT).const_mul (ε / 2)).add
        (hint_var.const_mul (8 * C / δ ^ 2))) hpt)).trans_lt ?_
  simp only [Pi.add_apply]
  rw [integral_add ((integrableOn_erlangKernel_Ioi hN1 hmN hT).const_mul _)
    (hint_var.const_mul _), integral_const_mul, integral_const_mul,
    integral_Ioi_erlangKernel hN1 hmN hT, mul_one,
    show μseq N = delayKernelMean K from (delayKernelMean_erlangKernel hN1 hmN hT).symm,
    ← delayKernelVariance_def, delayKernelVariance_erlangKernel hN1 hmN hT]
  linarith

/-- Trajectory specialization at the terminal stage $m = N$: $(\mathcal{M}_{K_N^{(N, T)}} x)(t)
\to x(t - T)$ as $N \to \infty$. -/
theorem tendsto_distributedMemory_erlangKernel_self {T : ℝ} (hT : 0 < T) {x : ℝ → E} {t : ℝ}
    (hx_meas : AEStronglyMeasurable (fun τ ↦ x (t - τ)) (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hx_bdd : ∃ C, ∀ s ≤ t, ‖x s‖ ≤ C)
    (hx_cont : ContinuousWithinAt x (Set.Iic t) (t - T)) :
    Filter.Tendsto (fun N : ℕ ↦ distributedMemory (erlangKernel N T N) x t)
      Filter.atTop (nhds (x (t - T))) := by
  obtain ⟨C, hC⟩ := hx_bdd
  have hlim1 : Tendsto (fun N : ℕ ↦ (N : ℝ) / (N : ℝ)) atTop (nhds (1 : ℝ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (div_self (Nat.cast_pos.mpr hN).ne').symm)
  have hφ_cont : ContinuousWithinAt (fun τ ↦ x (t - τ)) (Set.Ici 0) (1 * T) := by
    rw [one_mul]
    exact hx_cont.comp (continuous_const.sub continuous_id').continuousWithinAt
      (fun _ (hτ : 0 ≤ _) ↦ sub_le_self t hτ)
  simpa only [one_mul, distributedMemory_def] using
    tendsto_integral_erlangKernel_smul hT zero_le_one (eventually_ge_atTop 1) hlim1
      hx_meas ⟨C, fun τ hτ ↦ hC (t - τ) (sub_le_self t hτ)⟩ hφ_cont

end DiracConcentration

private lemma exists_lagrange_quad_sub {x : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (s x₀ : ℝ) :
    ∃ ξ ∈ uIcc x₀ s,
      x s - x x₀ - deriv x x₀ * (s - x₀) = iteratedDeriv 2 x ξ / 2 * (s - x₀) ^ 2 := by
  rcases eq_or_ne x₀ s with rfl | hne
  · exact ⟨x₀, left_mem_uIcc, by ring⟩
  · obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne hx.contDiffOn
    refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
    have htay : taylorWithinEval x 1 (uIcc x₀ s) x₀ s = x x₀ + deriv x x₀ * (s - x₀) := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval]
      simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one,
        pow_one, one_mul, smul_eq_mul, iteratedDerivWithin_one]
      have hdiff : DifferentiableAt ℝ x x₀ :=
        (hx.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt
      rw [hdiff.derivWithin (uniqueDiffOn_uIcc hne x₀ left_mem_uIcc)]; ring
    rw [htay] at hrem
    rw [show x s - x x₀ - deriv x x₀ * (s - x₀) = x s - (x x₀ + deriv x x₀ * (s - x₀)) by ring,
      hrem]
    norm_num [Nat.factorial]; ring

private lemma abs_quad_taylor_sub_le {T M : ℝ} (hT : 0 < T) {x : ℝ → ℝ} {t : ℝ}
    (hx_diff : ContDiff ℝ 2 x) (hM : ∀ s ≤ t, |iteratedDeriv 2 x s| ≤ M)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    |x (t - τ) - x (t - T) + deriv x (t - T) * (τ - T)| ≤ M / 2 * (τ - T) ^ 2 := by
  obtain ⟨ξ, hξ, hlag⟩ := exists_lagrange_quad_sub hx_diff (t - τ) (t - T)
  have hξ_le : ξ ≤ t := hξ.2.trans (max_le (sub_le_self t hT.le) (sub_le_self t hτ))
  have hrew : x (t - τ) - x (t - T) + deriv x (t - T) * (τ - T) =
      iteratedDeriv 2 x ξ / 2 * (τ - T) ^ 2 := by
    rw [show x (t - τ) - x (t - T) + deriv x (t - T) * (τ - T) =
      x (t - τ) - x (t - T) - deriv x (t - T) * ((t - τ) - (t - T)) by ring, hlag]; ring
  rw [hrew, abs_mul, abs_div, Nat.abs_ofNat, abs_of_nonneg (sq_nonneg (τ - T))]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM ξ hξ_le) zero_le_two)
    (sq_nonneg _)

private lemma distributedMemory_erlangKernel_self_sub_eq {N : ℕ} {T : ℝ}
    (hN : 1 ≤ N) (hT : 0 < T) {x : ℝ → ℝ} {t : ℝ}
    (hx_cont : Continuous x) (hx_bdd : ∃ C, ∀ s ≤ t, |x s| ≤ C) :
    distributedMemory (erlangKernel N T N) x t - x (t - T) =
      ∫ τ in Ioi (0 : ℝ),
        (x (t - τ) - x (t - T) + deriv x (t - T) * (τ - T)) * erlangKernel N T N τ := by
  obtain ⟨C₀, hC₀⟩ := hx_bdd
  let K : ℝ → ℝ := erlangKernel N T N
  have hint_x : IntegrableOn (fun τ ↦ x (t - τ) * K τ) (Ioi 0) volume := by
    refine Integrable.mono' ((integrableOn_erlangKernel_Ioi hN hN hT).const_mul (max C₀ 0))
      (((hx_cont.comp (continuous_const.sub continuous_id')).aestronglyMeasurable).mul
        (measurable_erlangKernel N T N).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (erlangKernel_nonneg hT.le τ)]
    exact mul_le_mul_of_nonneg_right ((hC₀ (t - τ) (sub_le_self t hτ.out.le)).trans
      (le_max_left C₀ 0)) (erlangKernel_nonneg hT.le τ)
  have hint_const : IntegrableOn (fun τ ↦ x (t - T) * K τ) (Ioi 0) volume :=
    (integrableOn_erlangKernel_Ioi hN hN hT).const_mul (x (t - T))
  have hint_lin_raw : IntegrableOn (fun τ ↦ (τ - T) * K τ) (Ioi 0) volume := by
    simpa only [pow_one] using integrableOn_pow_sub_mul_erlangKernel_Ioi hN hN hT T 1
  have hlin_zero : ∫ τ in Ioi (0 : ℝ), (τ - T) * K τ = 0 := by
    have hτK : IntegrableOn (fun τ ↦ τ * K τ) (Ioi 0) volume := by
      simpa using integrableOn_pow_sub_mul_erlangKernel_Ioi hN hN hT 0 1
    rw [setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ sub_mul τ T (K τ),
      integral_sub hτK ((integrableOn_erlangKernel_Ioi hN hN hT).const_mul T),
      integral_const_mul, ← delayKernelMean_def, delayKernelMean_erlangKernel_self hN hT,
      integral_Ioi_erlangKernel hN hN hT, mul_one, sub_self]
  have hcongr2 : (∫ τ in Ioi (0 : ℝ),
      (x (t - τ) - x (t - T) + deriv x (t - T) * (τ - T)) * K τ) =
      ∫ τ in Ioi (0 : ℝ),
        ((x (t - τ) * K τ - x (t - T) * K τ) + deriv x (t - T) * ((τ - T) * K τ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring
  rw [hcongr2, integral_add (f := fun τ ↦ x (t - τ) * K τ - x (t - T) * K τ)
    (g := fun τ ↦ deriv x (t - T) * ((τ - T) * K τ)) (hint_x.sub hint_const)
    (hint_lin_raw.const_mul _),
    integral_sub (f := fun τ ↦ x (t - τ) * K τ) (g := fun τ ↦ x (t - T) * K τ) hint_x hint_const,
    integral_const_mul, integral_const_mul, hlin_zero, mul_zero, add_zero,
    integral_Ioi_erlangKernel hN hN hT, mul_one, distributedMemory_real_eq]

/-- Quantitative $O(1/N)$ Hille--Taylor remainder bound for terminal Erlang distributed memory:
if $x \in C^2(\mathbb{R}, \mathbb{R})$ is bounded on $(-\infty, t]$ and $|x''(s)| \le M$ for all
$s \le t$ with $M \ge 0$, then $|(\mathcal{M}_{K_N^{(N, T)}} x)(t) - x(t - T)| \le M T^2 / (2 N)$.
-/
theorem abs_distributedMemory_erlangKernel_sub_le {N : ℕ} {T : ℝ}
    (hN : 1 ≤ N) (hT : 0 < T) {x : ℝ → ℝ} {t M : ℝ}
    (hx_diff : ContDiff ℝ 2 x) (hx_bdd : ∃ C, ∀ s ≤ t, |x s| ≤ C)
    (hM_nonneg : 0 ≤ M) (hM : ∀ s ≤ t, |iteratedDeriv 2 x s| ≤ M) :
    |distributedMemory (erlangKernel N T N) x t - x (t - T)| ≤ M * T ^ 2 / (2 * (N : ℝ)) := by
  let K : ℝ → ℝ := erlangKernel N T N
  let R₂ : ℝ → ℝ := fun τ ↦ x (t - τ) - x (t - T) + deriv x (t - T) * (τ - T)
  have hint_quad : IntegrableOn (fun τ ↦ (M / 2) * ((τ - T) ^ 2 * K τ)) (Ioi 0) volume :=
    (integrableOn_pow_sub_mul_erlangKernel_Ioi hN hN hT T 2).const_mul (M / 2)
  have hint_R₂ : IntegrableOn (fun τ ↦ R₂ τ * K τ) (Ioi 0) volume := by
    refine Integrable.mono hint_quad ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (measurable_erlangKernel N T N).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hK0 : 0 ≤ K τ := erlangKernel_nonneg hT.le τ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg hM_nonneg zero_le_two)
        (mul_nonneg (sq_nonneg _) hK0)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_quad_taylor_sub_le hT hx_diff hM hτ.out.le) hK0
  rw [distributedMemory_erlangKernel_self_sub_eq hN hT hx_diff.continuous hx_bdd,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint_R₂.norm hint_quad
    fun τ ↦ ?_).trans_eq ?_)
  · rcases lt_or_ge τ 0 with hτ | hτ
    · simp [K, erlangKernel_of_neg hτ]
    · have hK0 : 0 ≤ K τ := erlangKernel_nonneg hT.le τ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_quad_taylor_sub_le hT hx_diff hM hτ) hK0
  · rw [integral_const_mul, ← delayKernelMean_erlangKernel_self hN hT, ← delayKernelVariance_def,
      delayKernelVariance_erlangKernel_self hN hT, delayKernelMean_erlangKernel_self hN hT]; ring

/-- Exact leading $1/N$ Hille--Taylor asymptotic for terminal Erlang distributed memory:
$N \bigl((\mathcal{M}_{K_N^{(N, T)}} x)(t) - x(t - T)\bigr) \to \frac{T^2}{2} x''(t - T)$ as
$N \to \infty$. -/
theorem tendsto_mul_distributedMemory_erlangKernel_sub {T : ℝ} (hT : 0 < T)
    {x : ℝ → ℝ} {t M : ℝ} (hx_diff : ContDiff ℝ 2 x) (hx_bdd : ∃ C, ∀ s ≤ t, |x s| ≤ C)
    (hM_nonneg : 0 ≤ M) (hM : ∀ s ≤ t, |iteratedDeriv 2 x s| ≤ M) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) * (distributedMemory (erlangKernel N T N) x t - x (t - T)))
      Filter.atTop (nhds (T ^ 2 / 2 * iteratedDeriv 2 x (t - T))) := by
  let R₂ : ℝ → ℝ := fun τ ↦ x (t - τ) - x (t - T) + deriv x (t - T) * (τ - T)
  let E_rem : ℝ → ℝ := fun τ ↦ R₂ τ - iteratedDeriv 2 x (t - T) / 2 * (τ - T) ^ 2
  have hE_rep : ∀ τ : ℝ, ∃ ξ ∈ uIcc (t - T) (t - τ),
      E_rem τ = (iteratedDeriv 2 x ξ - iteratedDeriv 2 x (t - T)) / 2 * (τ - T) ^ 2 := fun τ ↦ by
    obtain ⟨ξ, hξ, hlag⟩ := exists_lagrange_quad_sub hx_diff (t - τ) (t - T)
    refine ⟨ξ, hξ, ?_⟩; dsimp only [E_rem, R₂]
    rw [show x (t - τ) - x (t - T) + deriv x (t - T) * (τ - T) =
      x (t - τ) - x (t - T) - deriv x (t - T) * ((t - τ) - (t - T)) by ring, hlag]; ring
  have hE_global : ∀ τ : ℝ, 0 ≤ τ → |E_rem τ| ≤ M * (τ - T) ^ 2 := fun τ hτ ↦ by
    obtain ⟨ξ, hξ, hrew⟩ := hE_rep τ
    have hξ_le : ξ ≤ t := hξ.2.trans (max_le (sub_le_self t hT.le) (sub_le_self t hτ))
    rw [hrew, abs_mul, abs_div, Nat.abs_ofNat, abs_of_nonneg (sq_nonneg (τ - T))]
    have hsum := (abs_sub _ _).trans ((add_le_add (hM ξ hξ_le)
      (hM (t - T) (sub_le_self t hT.le))).trans_eq (by ring : M + M = 2 * M))
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hx2_shift : Continuous (fun s : ℝ ↦ iteratedDeriv 2 x (t - s)) :=
    (hx_diff.continuous_iteratedDeriv' 2).comp (by fun_prop)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hx2_shift.continuousAt (x := T))
    (2 * (ε / (2 * T ^ 2))) (by positivity)
  have hE_local : ∀ τ : ℝ, |τ - T| < δ → |E_rem τ| ≤ ε / (2 * T ^ 2) * (τ - T) ^ 2 :=
    fun τ hτδ ↦ by
      obtain ⟨ξ, hξ, hrew⟩ := hE_rep τ
      have hξ_dist : dist (t - ξ) T < δ := by
        rw [uIcc] at hξ; have h1 := hξ.1; have h2 := hξ.2
        rw [abs_lt] at hτδ; rw [Real.dist_eq, abs_lt]
        rcases le_total (t - T) (t - τ) with hle | hle
        · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2; constructor <;> linarith
        · rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2; constructor <;> linarith
      have hclose := hδ hξ_dist; simp only [Real.dist_eq, sub_sub_cancel] at hclose
      rw [hrew, abs_mul, abs_div, Nat.abs_ofNat, abs_of_nonneg (sq_nonneg (τ - T))]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have htail_lim : Tendsto (fun N : ℕ ↦ 3 * M * ((N : ℝ) + 2) * T ^ 4 / (δ ^ 2 * (N : ℝ) ^ 2))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 := (h1.add ((h1.pow 2).const_mul 2)).const_mul (3 * M * T ^ 4 / δ ^ 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h2
    refine h2.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'; have hδ0 : δ ≠ 0 := hδ_pos.ne'
      field_simp)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 1).and ((tendsto_order.mp htail_lim).2 (ε / 2) (half_pos hε)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN1, htailN⟩ := hN₀ N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let K : ℝ → ℝ := erlangKernel N T N
  have hq2 := integrableOn_pow_sub_mul_erlangKernel_Ioi hN1 hN1 hT T 2
  have hq4 := integrableOn_pow_sub_mul_erlangKernel_Ioi hN1 hN1 hT T 4
  have hint_R₂ : IntegrableOn (fun τ ↦ R₂ τ * K τ) (Ioi 0) volume := by
    refine Integrable.mono' (hq2.const_mul (M / 2))
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (measurable_erlangKernel N T N).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hK0 : 0 ≤ K τ := erlangKernel_nonneg hT.le τ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
    exact (mul_le_mul_of_nonneg_right (abs_quad_taylor_sub_le hT hx_diff hM hτ.out.le)
      hK0).trans_eq (by ring)
  have hvar_eq : ∫ τ in Ioi (0 : ℝ), (τ - T) ^ 2 * K τ = T ^ 2 / (N : ℝ) := by
    rw [← delayKernelVariance_erlangKernel_self hN1 hT, delayKernelVariance_def,
      delayKernelMean_erlangKernel_self hN1 hT]
  have hident : (N : ℝ) * (distributedMemory K x t - x (t - T)) -
      T ^ 2 / 2 * iteratedDeriv 2 x (t - T) = (N : ℝ) * ∫ τ in Ioi (0 : ℝ), E_rem τ * K τ := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun τ _ ↦ by
        dsimp only [E_rem]; ring : EqOn (fun τ ↦ E_rem τ * K τ)
          (fun τ ↦ R₂ τ * K τ - (iteratedDeriv 2 x (t - T) / 2) * ((τ - T) ^ 2 * K τ)) (Ioi 0)),
      integral_sub (f := fun τ ↦ R₂ τ * K τ)
        (g := fun τ ↦ (iteratedDeriv 2 x (t - T) / 2) * ((τ - T) ^ 2 * K τ)) hint_R₂
        (hq2.const_mul _),
      ← distributedMemory_erlangKernel_self_sub_eq hN1 hT hx_diff.continuous hx_bdd,
      integral_const_mul, hvar_eq]
    dsimp only [K]; have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp
  rw [Real.dist_eq, hident, abs_mul, abs_of_pos hN_pos, ← Real.norm_eq_abs]
  have hpt : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ‖E_rem τ * K τ‖ ≤
      ε / (2 * T ^ 2) * ((τ - T) ^ 2 * K τ) + M / δ ^ 2 * ((τ - T) ^ 4 * K τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hK0 : 0 ≤ K τ := erlangKernel_nonneg hT.le τ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
    rcases lt_or_ge |τ - T| δ with hlt | hge
    · exact (mul_le_mul_of_nonneg_right (hE_local τ hlt) hK0).trans ((by ring_nf :
        ε / (2 * T ^ 2) * (τ - T) ^ 2 * K τ = ε / (2 * T ^ 2) * ((τ - T) ^ 2 * K τ)).le.trans
          (le_add_of_nonneg_right (by positivity)))
    · have h1_le : 1 ≤ (τ - T) ^ 2 / δ ^ 2 :=
        (one_le_div (sq_pos_of_pos hδ_pos)).mpr (by rw [sq_le_sq, abs_of_pos hδ_pos]; exact hge)
      have hglob := (hE_global τ hτ.out.le).trans ((mul_one (M * (τ - T) ^ 2)).symm.le.trans
        ((mul_le_mul_of_nonneg_left h1_le (mul_nonneg hM_nonneg (sq_nonneg _))).trans_eq
          (by ring : (M * (τ - T) ^ 2) * ((τ - T) ^ 2 / δ ^ 2) = M / δ ^ 2 * (τ - T) ^ 4)))
      exact (mul_le_mul_of_nonneg_right hglob hK0).trans
        ((by ring_nf : M / δ ^ 2 * (τ - T) ^ 4 * K τ =
          M / δ ^ 2 * ((τ - T) ^ 4 * K τ)).le.trans (le_add_of_nonneg_left (by positivity)))
  have hint_val : ∫ τ in Ioi (0 : ℝ), ‖E_rem τ * K τ‖ ≤
      ε / (2 * (N : ℝ)) + 3 * M * ((N : ℝ) + 2) * T ^ 4 / (δ ^ 2 * (N : ℝ) ^ 3) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      ((hq2.const_mul _).add (hq4.const_mul _)) hpt).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (hq2.const_mul _) (hq4.const_mul _), integral_const_mul, integral_const_mul,
      hvar_eq, integral_Ioi_pow_four_sub_erlangKernel_self hN1 hT]
    have hT0 : T ≠ 0 := hT.ne'; have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hδ0 : δ ≠ 0 := hδ_pos.ne'; field_simp
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hint_val)
    hN_pos.le).trans_lt ((?_) : _ < ε)
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'; have hδ0 : δ ≠ 0 := hδ_pos.ne'
  rw [show (N : ℝ) * (ε / (2 * (N : ℝ)) + 3 * M * ((N : ℝ) + 2) * T ^ 4 / (δ ^ 2 * (N : ℝ) ^ 3)) =
    ε / 2 + 3 * M * ((N : ℝ) + 2) * T ^ 4 / (δ ^ 2 * (N : ℝ) ^ 2) by field_simp]
  linarith

/-! ### Past-boundedness and the linear chain trick on real Banach spaces -/

section BoundedOnPast

variable {E : Type*} [NormedAddCommGroup E]

/-- A trajectory $z : \mathbb{R} \to E$ is bounded on the past if on every left half-line
$(-\infty, b]$ its norm is uniformly bounded. -/
def IsBoundedOnPast (z : ℝ → E) : Prop := ∀ b : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ b, ‖z s‖ ≤ C

theorem isBoundedOnPast_def (z : ℝ → E) :
    IsBoundedOnPast z = ∀ b : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ b, ‖z s‖ ≤ C := rfl

@[grind =] theorem isBoundedOnPast_iff (z : ℝ → E) :
    IsBoundedOnPast z ↔ ∀ b : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ b, ‖z s‖ ≤ C := Iff.rfl

/-- Every constant trajectory is bounded on the past. -/
@[simp] theorem IsBoundedOnPast.const (c : E) : IsBoundedOnPast (fun _ : ℝ ↦ c) :=
  fun _ ↦ ⟨‖c‖, norm_nonneg c, fun _ _ ↦ le_rfl⟩

/-- The zero trajectory is bounded on the past. -/
@[simp] theorem IsBoundedOnPast.zero : IsBoundedOnPast (0 : ℝ → E) :=
  fun _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩

/-- Past-boundedness is closed under pointwise addition of trajectories. -/
theorem IsBoundedOnPast.add {z₁ z₂ : ℝ → E}
    (hz₁ : IsBoundedOnPast z₁) (hz₂ : IsBoundedOnPast z₂) : IsBoundedOnPast (z₁ + z₂) := by
  intro b; obtain ⟨C₁, hC₁0, hC₁⟩ := hz₁ b; obtain ⟨C₂, hC₂0, hC₂⟩ := hz₂ b
  exact ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun s hs ↦
    (norm_add_le (z₁ s) (z₂ s)).trans (add_le_add (hC₁ s hs) (hC₂ s hs))⟩

/-- Past-boundedness is closed under pointwise negation of trajectories. -/
theorem IsBoundedOnPast.neg {z : ℝ → E} (hz : IsBoundedOnPast z) : IsBoundedOnPast (-z) := by
  intro b; obtain ⟨C, hC0, hC⟩ := hz b; exact ⟨C, hC0, fun s hs ↦ by simpa using hC s hs⟩

/-- Past-boundedness is closed under pointwise subtraction of trajectories. -/
theorem IsBoundedOnPast.sub {z₁ z₂ : ℝ → E}
    (hz₁ : IsBoundedOnPast z₁) (hz₂ : IsBoundedOnPast z₂) : IsBoundedOnPast (z₁ - z₂) :=
  sub_eq_add_neg z₁ z₂ ▸ hz₁.add hz₂.neg

/-- Every globally norm-bounded trajectory is bounded on the past. -/
theorem IsBoundedOnPast.of_bounded {z : ℝ → E} (h : ∃ C : ℝ, ∀ s : ℝ, ‖z s‖ ≤ C) :
    IsBoundedOnPast z := by
  obtain ⟨C, hC⟩ := h
  exact fun _ ↦ ⟨max C 0, le_max_right C 0, fun s _ ↦ (hC s).trans (le_max_left C 0)⟩

end BoundedOnPast

/-- Past-boundedness is closed under real scalar multiplication. -/
theorem IsBoundedOnPast.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {z : ℝ → E} (hz : IsBoundedOnPast z) : IsBoundedOnPast (c • z) := by
  intro b; obtain ⟨C, hC0, hC⟩ := hz b
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC0, fun s hs ↦ ?_⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC s hs) (abs_nonneg c)

section LinearChainIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For continuous past-bounded $x : \mathbb{R} \to E$, $\tau \mapsto K_m^{(N, T)}(\tau)\,
x(t - \tau)$ is Bochner integrable on $(0, \infty)$. -/
theorem integrableOn_erlangKernel_smul_sub {N m : ℕ} {T : ℝ} {x : ℝ → E}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T)
    (hx_cont : Continuous x) (hx_bdd : IsBoundedOnPast x) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ erlangKernel N T m τ • x (t - τ))
      (Set.Ioi 0) MeasureTheory.volume := by
  obtain ⟨C, _, hC⟩ := hx_bdd t
  refine Integrable.mono' ((integrableOn_erlangKernel_Ioi hN hm hT).const_mul C)
    ((measurable_erlangKernel N T m).aestronglyMeasurable.smul
      (hx_cont.comp (continuous_const.sub continuous_id')).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hK0 : 0 ≤ erlangKernel N T m τ := erlangKernel_nonneg hT.le τ
  rw [norm_smul, Real.norm_of_nonneg hK0, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC (t - τ) (sub_le_self t hτ.out.le)) hK0

/-- Applying `distributedMemory` with any time-delay kernel preserves `IsBoundedOnPast`. -/
theorem IsBoundedOnPast.distributedMemory {K : ℝ → ℝ} [IsTimeDelayKernel K]
    {x : ℝ → E} (hx : IsBoundedOnPast x) : IsBoundedOnPast (distributedMemory K x) := by
  intro b; obtain ⟨C, hC0, hC⟩ := hx b
  refine ⟨C, hC0, fun t ht ↦ ?_⟩; rw [distributedMemory_def]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _)
    ((IsTimeDelayKernel.integrableOn_Ioi (K := K)).const_mul C) ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hK0 : 0 ≤ K τ := IsTimeDelayKernel.nonneg τ hτ.out.le
    rw [norm_smul, Real.norm_of_nonneg hK0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC (t - τ) ((sub_le_self t hτ.out.le).trans ht)) hK0
  · rw [integral_const_mul, IsTimeDelayKernel.integral_Ioi_eq_one, mul_one]

/-- Every Erlang memory stage $\mathcal{M}_{K_m^{(N, T)}} x$ of a past-bounded $x$ is bounded on the
past when $N, m \ge 1$ and $T > 0$. -/
theorem isBoundedOnPast_distributedMemory_erlangKernel {N m : ℕ} {T : ℝ} {x : ℝ → E}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) (hx_bdd : IsBoundedOnPast x) :
    IsBoundedOnPast (distributedMemory (erlangKernel N T m) x) := by
  let _ : IsTimeDelayKernel (erlangKernel N T m) := isTimeDelayKernel_erlangKernel hN hm hT
  exact hx_bdd.distributedMemory

private lemma setIntegral_Ioi_zero_sub_left (u : ℝ) (F : ℝ → E) :
    (∫ τ in Set.Ioi (0 : ℝ), F (u - τ)) = ∫ s in Set.Iio u, F s := by
  rw [← (by ext τ; simp : (fun τ : ℝ ↦ u - τ) ⁻¹' Set.Iio u = Set.Ioi (0 : ℝ))]
  exact (volume.measurePreserving_sub_left u).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft u).measurableEmbedding F (Set.Iio u)

private lemma setIntegral_Ioi_zero_add_left (u : ℝ) (F : ℝ → E) :
    (∫ v in Set.Ioi (0 : ℝ), F (u + v)) = ∫ τ in Set.Ioi u, F τ := by
  rw [← (by ext v; simp : (fun v : ℝ ↦ u + v) ⁻¹' Set.Ioi u = Set.Ioi (0 : ℝ))]
  exact (measurePreserving_add_left volume u).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft u).measurableEmbedding F (Set.Ioi u)

end LinearChainIntegrability

section LinearChainBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Forward differentiation of the first Erlang memory stage: for $N \ge 1$, $T > 0$, and any
continuous past-bounded $x : \mathbb{R} \to E$ in a real Banach space,
$x_1 = \mathcal{M}_{K_1^{(N, T)}} x$ satisfies $x_1'(t) = (T / N)^{-1} \cdot (x(t) - x_1(t))$. -/
theorem hasDerivAt_distributedMemory_erlangKernel_one {N : ℕ} {T : ℝ} {x : ℝ → E}
    (hN : 1 ≤ N) (hT : 0 < T) (hx_cont : Continuous x) (hx_bdd : IsBoundedOnPast x) (t : ℝ) :
    HasDerivAt (distributedMemory (erlangKernel N T 1) x)
      ((T / (N : ℝ))⁻¹ • (x t - distributedMemory (erlangKernel N T 1) x t)) t := by
  set r : ℝ := (N : ℝ) / T
  have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr hN) hT
  let F : ℝ → E := fun s ↦ Real.exp (r * s) • x s
  have hF_cont : Continuous F := (by fun_prop : Continuous fun s ↦ Real.exp (r * s)).smul hx_cont
  have hmem_eq : ∀ u : ℝ, distributedMemory (erlangKernel N T 1) x u =
      (r * Real.exp (-r * u)) • ∫ s in Set.Iio u, F s := fun u ↦ by
    rw [distributedMemory_def, ← setIntegral_Ioi_zero_sub_left u F, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    dsimp only [F]; rw [erlangKernel_one_of_nonneg hτ.out.le]
    dsimp only [r]; rw [smul_smul, mul_assoc, ← Real.exp_add]
    congr 1; congr 1; congr 1; ring
  have hint_Iic : ∀ u : ℝ, IntegrableOn F (Set.Iic u) volume := fun u ↦ by
    have h2 : IntegrableOn (fun τ ↦ (r * Real.exp (-r * u))⁻¹ •
        (erlangKernel N T 1 τ • x (u - τ))) (Ioi 0) volume :=
      (integrableOn_erlangKernel_smul_sub hN le_rfl hT hx_cont hx_bdd u).smul _
    have hcongr : EqOn (fun τ ↦ (r * Real.exp (-r * u))⁻¹ • (erlangKernel N T 1 τ • x (u - τ)))
        (fun τ ↦ F (u - τ)) (Ioi 0) := fun τ hτ ↦ by
      dsimp only [F]; rw [erlangKernel_one_of_nonneg hτ.out.le]; dsimp only [r]
      rw [smul_smul]; congr 1
      have hsc : (((N : ℝ) / T * Real.exp (-((N : ℝ) / T) * u))⁻¹ * ((N : ℝ) / T)) =
          Real.exp (((N : ℝ) / T) * u) := by
        rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hr_pos.ne', one_mul, ← Real.exp_neg]
        congr 1; ring
      rw [← mul_assoc, hsc, ← Real.exp_add]; congr 1; ring
    have h3 := h2.congr_fun hcongr measurableSet_Ioi
    have hpre : (fun τ : ℝ ↦ u - τ) ⁻¹' Set.Iio u = Set.Ioi (0 : ℝ) := by ext τ; simp
    rw [← hpre] at h3; rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact ((volume.measurePreserving_sub_left u).restrict_preimage_emb
      (MeasurableEquiv.subLeft u).measurableEmbedding (Iio u)).integrable_comp_emb
      (MeasurableEquiv.subLeft u).measurableEmbedding |>.mp h3
  set a : ℝ := t - 1
  have hat : a < t := by linarith
  let Va : E := ∫ s in Set.Iic a, F s
  let G : ℝ → E := fun u ↦ (r * Real.exp (-r * u)) • (Va + ∫ s in a..u, F s)
  have hG_eq : G =ᶠ[𝓝 t] distributedMemory (erlangKernel N T 1) x := by
    filter_upwards [Ioi_mem_nhds hat] with u hu
    have hau : a ≤ u := hu.out.le
    rw [hmem_eq u, ← integral_Iic_eq_integral_Iio]; dsimp only [G, Va]; congr 1
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a u) :=
      Set.disjoint_left.mpr fun _ (hs1 : _ ≤ a) (hs2 : a < _ ∧ _ ≤ u) ↦ hs1.not_gt hs2.1
    have hunion : Set.Iic a ∪ Set.Ioc a u = Set.Iic u := by
      ext s; simp only [mem_union, mem_Iic, mem_Ioc]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.trans hau) And.right,
        fun h ↦ (le_or_gt s a).imp id fun h2 ↦ ⟨h2, h⟩⟩
    rw [intervalIntegral.integral_of_le hau,
      ← setIntegral_union hdisj measurableSet_Ioc (hint_Iic a) hF_cont.integrableOn_Ioc, hunion]
  have hscalar_deriv : HasDerivAt (fun u : ℝ ↦ r * Real.exp (-r * u))
      (-r * (r * Real.exp (-r * t))) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -r * u) (-r) t := by
      simpa using (hasDerivAt_id' t).const_mul (-r)
    exact (hlin.exp.const_mul r).congr_deriv (by ring)
  have hint_deriv : HasDerivAt (fun u : ℝ ↦ Va + ∫ s in a..u, F s) (F t) t := by
    simpa using ((hF_cont.integral_hasStrictDerivAt a t).hasDerivAt).const_add Va
  refine (hscalar_deriv.smul hint_deriv).congr_deriv ?_ |>.congr_of_eventuallyEq hG_eq.symm
  have hGt : G t = distributedMemory (erlangKernel N T 1) x t := hG_eq.self_of_nhds
  dsimp only [G] at hGt; rw [mul_smul (-r), hGt]; dsimp only [F]
  rw [smul_smul, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one,
    inv_div, show (N : ℝ) / T = r from rfl, smul_sub, neg_smul, ← sub_eq_add_neg]

/-- Iterated convolution identity: applying $K_1^{(N, T)}$ to $\mathcal{M}_{K_m^{(N, T)}} x$ yields
$\mathcal{M}_{K_{m + 1}^{(N, T)}} x$. -/
theorem distributedMemory_erlangKernel_one_distributedMemory {N m : ℕ} {T : ℝ} {x : ℝ → E}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T)
    (hx_cont : Continuous x) (hx_bdd : IsBoundedOnPast x) (t : ℝ) :
    distributedMemory (erlangKernel N T 1) (distributedMemory (erlangKernel N T m) x) t =
      distributedMemory (erlangKernel N T (m + 1)) x t := by
  let K₁ : ℝ → ℝ := erlangKernel N T 1
  let Km : ℝ → ℝ := erlangKernel N T m
  obtain ⟨C, hC0, hC⟩ := hx_bdd t
  let μpos : Measure ℝ := volume.restrict (Set.Ioi 0)
  let H : ℝ → ℝ → E := fun u τ ↦ (K₁ u * Km (τ - u)) • x (t - τ)
  have hinner_eq : ∀ u ∈ Set.Ioi (0 : ℝ),
      K₁ u • distributedMemory Km x (t - u) = ∫ τ, H u τ ∂μpos := fun u hu ↦ by
    rw [distributedMemory_def, ← integral_smul]
    have hshift : (∫ v in Ioi (0 : ℝ), K₁ u • (Km v • x (t - u - v))) = ∫ τ in Ioi u, H u τ := by
      rw [← setIntegral_Ioi_zero_add_left u (H u)]
      exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
        dsimp only [H]; rw [smul_smul, add_sub_cancel_left, sub_sub]
    rw [hshift]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (Ioi_subset_Ioi hu.out.le) ?_
    filter_upwards [ae_iff.mpr (by simp : volume {τ : ℝ | ¬ τ ≠ u} = 0)] with τ hne hmem
    dsimp only [H, Km]
    rw [erlangKernel_of_neg (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hmem.2) hne)),
      mul_zero, zero_smul]
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) (μpos.prod μpos) :=
    (((measurable_erlangKernel N T 1).comp measurable_fst).mul
      ((measurable_erlangKernel N T m).comp (measurable_snd.sub measurable_fst))
      |>.aestronglyMeasurable).smul
      (hx_cont.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable
  have hKm_shift_int : ∀ u : ℝ, Integrable (fun τ ↦ Km (τ - u)) μpos := fun u ↦
    ((integrable_erlangKernel hN hm hT).comp_sub_right u).integrableOn
  have hKm_shift_le : ∀ u : ℝ, ∫ τ, Km (τ - u) ∂μpos ≤ 1 := fun u ↦ by
    have h1 : ∫ τ : ℝ, Km (τ - u) = 1 := by
      rw [integral_sub_right_eq_self, integral_erlangKernel hN hm hT]
    rw [← h1]
    exact setIntegral_le_integral ((integrable_erlangKernel hN hm hT).comp_sub_right u)
      (ae_of_all _ fun τ ↦ erlangKernel_nonneg hT.le (τ - u))
  have hH_int : Integrable (Function.uncurry H) (μpos.prod μpos) := by
    rw [integrable_prod_iff hH_meas]
    refine ⟨ae_of_all _ fun u ↦ ?_, ?_⟩
    · refine Integrable.mono' ((hKm_shift_int u).const_mul (|K₁ u| * C))
        (((measurable_erlangKernel N T m).comp (measurable_id'.sub_const u)).const_mul (K₁ u)
          |>.aestronglyMeasurable.smul
          (hx_cont.comp (continuous_const.sub continuous_id')).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      dsimp only [Function.uncurry, H]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (erlangKernel_nonneg hT.le (τ - u))]
      exact (mul_le_mul_of_nonneg_left (hC (t - τ) (sub_le_self t hτ.out.le))
        (mul_nonneg (abs_nonneg _) (erlangKernel_nonneg hT.le _))).trans_eq (by ring)
    · refine Integrable.mono' ((integrableOn_erlangKernel_Ioi hN le_rfl hT).const_mul C)
        (hH_meas.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hK1_0 : 0 ≤ K₁ u := erlangKernel_nonneg hT.le u
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        ((hKm_shift_int u).const_mul (C * K₁ u)) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        dsimp only [Function.uncurry, H]
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hK1_0 (erlangKernel_nonneg hT.le (τ - u)))]
        exact (mul_le_mul_of_nonneg_left (hC (t - τ) (sub_le_self t hτ.out.le))
          (mul_nonneg hK1_0 (erlangKernel_nonneg hT.le (τ - u)))).trans_eq (by ring)
      · rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hKm_shift_le u) (mul_nonneg hC0 hK1_0)).trans_eq
          (mul_one _)
  rw [distributedMemory_def, setIntegral_congr_fun measurableSet_Ioi hinner_eq]
  change (∫ u, ∫ τ, H u τ ∂μpos ∂μpos) = _
  rw [integral_integral_swap hH_int, distributedMemory_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  dsimp only [H]; rw [integral_smul_const]; congr 1
  have hsupp : (∫ u in Ioi (0 : ℝ), K₁ u * Km (τ - u)) = ∫ u in (0 : ℝ)..τ, K₁ u * Km (τ - u) := by
    rw [intervalIntegral.integral_of_le hτ.out.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun u hu ↦ ?_
    dsimp only [Km]
    rw [erlangKernel_of_neg (sub_neg.mpr (not_le.mp fun hle ↦ hu.2 ⟨hu.1, hle⟩)), mul_zero]
  rw [hsupp, integral_erlangKernel_conv hN le_rfl hm hT hτ.out.le, Nat.add_comm 1 m]

/-- Every Erlang memory stage $\mathcal{M}_{K_m^{(N, T)}} x$ of a continuous past-bounded
trajectory $x : \mathbb{R} \to E$ is continuous on $\mathbb{R}$. -/
theorem continuous_distributedMemory_erlangKernel {N m : ℕ} {T : ℝ} {x : ℝ → E}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T)
    (hx_cont : Continuous x) (hx_bdd : IsBoundedOnPast x) :
    Continuous (distributedMemory (erlangKernel N T m) x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    exact Differentiable.continuous fun t ↦
      (hasDerivAt_distributedMemory_erlangKernel_one hN hT hx_cont hx_bdd t).differentiableAt
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    rw [show distributedMemory (erlangKernel N T (k + 1 + 1)) x =
      distributedMemory (erlangKernel N T 1) (distributedMemory (erlangKernel N T (k + 1)) x) from
      funext fun t ↦
        (distributedMemory_erlangKernel_one_distributedMemory hN hk1 hT hx_cont hx_bdd t).symm]
    exact Differentiable.continuous fun t ↦
      (hasDerivAt_distributedMemory_erlangKernel_one hN hT (ih hk1)
        (isBoundedOnPast_distributedMemory_erlangKernel hN hk1 hT hx_bdd) t).differentiableAt

/-- Forward differentiation of higher Erlang memory stages: for $N \ge 1$, $m \ge 1$, $T > 0$,
and continuous past-bounded $x : \mathbb{R} \to E$,
$x_{m + 1}'(t) = (T / N)^{-1} \cdot (x_m(t) - x_{m + 1}(t))$. -/
theorem hasDerivAt_distributedMemory_erlangKernel_succ {N m : ℕ} {T : ℝ} {x : ℝ → E}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T)
    (hx_cont : Continuous x) (hx_bdd : IsBoundedOnPast x) (t : ℝ) :
    HasDerivAt (distributedMemory (erlangKernel N T (m + 1)) x)
      ((T / (N : ℝ))⁻¹ • (distributedMemory (erlangKernel N T m) x t -
        distributedMemory (erlangKernel N T (m + 1)) x t)) t := by
  rw [show distributedMemory (erlangKernel N T (m + 1)) x =
    distributedMemory (erlangKernel N T 1) (distributedMemory (erlangKernel N T m) x) from
    funext fun s ↦
      (distributedMemory_erlangKernel_one_distributedMemory hN hm hT hx_cont hx_bdd s).symm]
  exact hasDerivAt_distributedMemory_erlangKernel_one hN hT
    (continuous_distributedMemory_erlangKernel hN hm hT hx_cont hx_bdd)
    (isBoundedOnPast_distributedMemory_erlangKernel hN hm hT hx_bdd) t

private lemma integral_Ioi_erlangKernel_smul_deriv_aux {N m : ℕ} {T : ℝ} {x : ℝ → E}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) (hx : ContDiff ℝ 1 x)
    (hx_bdd : IsBoundedOnPast x) (hdx_bdd : IsBoundedOnPast (deriv x))
    {K' : ℝ → ℝ} (hK'_deriv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt (erlangKernel N T m) (K' τ) τ)
    (hK'_int : ∀ t : ℝ, IntegrableOn (fun τ ↦ K' τ • x (t - τ)) (Set.Ioi 0) volume) (t : ℝ) :
    ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T m τ • deriv x (t - τ) =
      erlangKernel N T m 0 • x t + ∫ τ in Set.Ioi (0 : ℝ), K' τ • x (t - τ) := by
  let Km : ℝ → ℝ := erlangKernel N T m
  let f : ℝ → E := fun τ ↦ -(Km τ • x (t - τ))
  let f' : ℝ → E := fun τ ↦ -(K' τ • x (t - τ)) + Km τ • deriv x (t - τ)
  have hx_cont : Continuous x := hx.continuous
  have hf_cont : ContinuousWithinAt f (Set.Ici 0) 0 := by
    let g_ker : ℝ → ℝ := fun τ ↦
      (N : ℝ) ^ m / (((m - 1).factorial : ℝ) * T ^ m) * τ ^ (m - 1) * Real.exp (-(N : ℝ) * τ / T)
    have hg : Continuous (fun τ : ℝ ↦ -(g_ker τ • x (t - τ))) := by fun_prop
    exact hg.continuousWithinAt.congr
      (fun τ hτ ↦ by dsimp only [f, Km, g_ker]; rw [erlangKernel_of_nonneg hτ])
      (by dsimp only [f, Km, g_ker]; rw [erlangKernel_of_nonneg le_rfl])
  have hf_deriv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' τ) τ := fun τ hτ ↦ by
    have hdx : HasDerivAt (fun s : ℝ ↦ x (t - s)) (-deriv x (t - τ)) τ :=
      ((hx.differentiable_one.differentiableAt.hasDerivAt).scomp τ
        ((hasDerivAt_id' τ).const_sub t)).congr_deriv (by simp)
    refine ((hK'_deriv τ hτ).smul hdx).neg.congr_deriv ?_
    dsimp only [f', Km]; rw [smul_neg, neg_add_rev, neg_neg, add_comm]
  have hint1 : IntegrableOn (fun τ ↦ -(K' τ • x (t - τ))) (Ioi 0) volume := (hK'_int t).neg
  have hint2 : IntegrableOn (fun τ ↦ Km τ • deriv x (t - τ)) (Ioi 0) volume :=
    integrableOn_erlangKernel_smul_sub hN hm hT (hx.continuous_deriv le_rfl) hdx_bdd t
  have hf'_int : IntegrableOn f' (Ioi 0) volume := hint1.add hint2
  have hf_int : IntegrableOn f (Ioi 0) volume :=
    (integrableOn_erlangKernel_smul_sub hN hm hT hx_cont hx_bdd t).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hf_cont hf_deriv hf'_int
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hf_deriv hf'_int hf_int)
  rw [integral_add hint1 hint2, integral_neg,
    show (0 : E) - f 0 = Km 0 • x t by dsimp only [f]; rw [zero_sub, neg_neg, sub_zero],
    neg_add_eq_iff_eq_add, add_comm] at hftc
  exact hftc

/-- Integration-by-parts identity for the first Erlang stage:
$\int_0^\infty K_1^{(N, T)}(\tau)\, x'(t - \tau)\,\mathrm{d}\tau =
(T / N)^{-1} \cdot (x(t) - (\mathcal{M}_{K_1^{(N, T)}} x)(t))$. -/
theorem integral_erlangKernel_smul_deriv_one {N : ℕ} {T : ℝ} {x : ℝ → E}
    (hN : 1 ≤ N) (hT : 0 < T) (hx : ContDiff ℝ 1 x)
    (hx_bdd : IsBoundedOnPast x) (hdx_bdd : IsBoundedOnPast (deriv x)) (t : ℝ) :
    ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T 1 τ • deriv x (t - τ) =
      (T / (N : ℝ))⁻¹ • (x t - distributedMemory (erlangKernel N T 1) x t) := by
  have hint : ∀ s : ℝ, IntegrableOn
      (fun τ ↦ (-(1 / (T / (N : ℝ))) * erlangKernel N T 1 τ) • x (s - τ)) (Ioi 0) volume :=
    fun s ↦ by
      have h : IntegrableOn (fun τ ↦ (-(1 / (T / (N : ℝ)))) •
          (erlangKernel N T 1 τ • x (s - τ))) (Ioi 0) volume :=
        (integrableOn_erlangKernel_smul_sub hN le_rfl hT hx.continuous hx_bdd s).smul _
      exact h.congr_fun (fun τ _ ↦ by
        change (-(1 / (T / (N : ℝ)))) • (erlangKernel N T 1 τ • x (s - τ)) =
          (-(1 / (T / (N : ℝ))) * erlangKernel N T 1 τ) • x (s - τ)
        rw [mul_smul]) measurableSet_Ioi
  rw [integral_Ioi_erlangKernel_smul_deriv_aux hN le_rfl hT hx hx_bdd hdx_bdd
    (fun τ hτ ↦ hasDerivAt_erlangKernel_one hN hT hτ) hint t, erlangKernel_one_zero]
  simp_rw [mul_smul]
  rw [integral_smul, ← distributedMemory_def, one_div, inv_div, neg_smul, smul_sub, sub_eq_add_neg]

/-- Corollary equating $\int_0^\infty K_1^{(N, T)}(\tau)\, x'(t - \tau)\,\mathrm{d}\tau$ with
$\frac{\mathrm{d}}{\mathrm{d}t} (\mathcal{M}_{K_1^{(N, T)}} x)(t)$. -/
theorem integral_erlangKernel_smul_deriv_one_eq_deriv {N : ℕ} {T : ℝ} {x : ℝ → E}
    (hN : 1 ≤ N) (hT : 0 < T) (hx : ContDiff ℝ 1 x)
    (hx_bdd : IsBoundedOnPast x) (hdx_bdd : IsBoundedOnPast (deriv x)) (t : ℝ) :
    ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T 1 τ • deriv x (t - τ) =
      deriv (distributedMemory (erlangKernel N T 1) x) t := by
  rw [integral_erlangKernel_smul_deriv_one hN hT hx hx_bdd hdx_bdd t,
    (hasDerivAt_distributedMemory_erlangKernel_one hN hT hx.continuous hx_bdd t).deriv]

/-- Integration-by-parts identity for higher Erlang stages ($m \ge 1$):
$\int_0^\infty K_{m + 1}^{(N, T)}(\tau)\, x'(t - \tau)\,\mathrm{d}\tau =
(T / N)^{-1} \cdot \bigl((\mathcal{M}_{K_m^{(N, T)}} x)(t) -
(\mathcal{M}_{K_{m + 1}^{(N, T)}} x)(t)\bigr)$. -/
theorem integral_erlangKernel_smul_deriv_succ {N m : ℕ} {T : ℝ} {x : ℝ → E}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) (hx : ContDiff ℝ 1 x)
    (hx_bdd : IsBoundedOnPast x) (hdx_bdd : IsBoundedOnPast (deriv x)) (t : ℝ) :
    ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T (m + 1) τ • deriv x (t - τ) =
      (T / (N : ℝ))⁻¹ • (distributedMemory (erlangKernel N T m) x t -
        distributedMemory (erlangKernel N T (m + 1)) x t) := by
  have hint : ∀ s : ℝ, IntegrableOn
      (fun τ ↦ ((erlangKernel N T m τ - erlangKernel N T (m + 1) τ) / (T / (N : ℝ))) • x (s - τ))
      (Ioi 0) volume := fun s ↦ by
    have h : IntegrableOn (fun τ ↦ (T / (N : ℝ))⁻¹ •
        (erlangKernel N T m τ • x (s - τ) - erlangKernel N T (m + 1) τ • x (s - τ)))
        (Ioi 0) volume := ((integrableOn_erlangKernel_smul_sub hN hm hT hx.continuous hx_bdd s).sub
          (integrableOn_erlangKernel_smul_sub hN (by omega : 1 ≤ m + 1) hT hx.continuous
            hx_bdd s)).smul _
    exact h.congr_fun (fun τ _ ↦ by
      change (T / (N : ℝ))⁻¹ • (erlangKernel N T m τ • x (s - τ) -
          erlangKernel N T (m + 1) τ • x (s - τ)) =
        ((erlangKernel N T m τ - erlangKernel N T (m + 1) τ) / (T / (N : ℝ))) • x (s - τ)
      rw [← sub_smul, smul_smul, ← div_eq_inv_mul]) measurableSet_Ioi
  rw [integral_Ioi_erlangKernel_smul_deriv_aux hN (by omega : 1 ≤ m + 1) hT hx hx_bdd hdx_bdd
    (fun τ hτ ↦ hasDerivAt_erlangKernel_succ_of_pos hN hm hT hτ) hint t,
    erlangKernel_zero_of_two_le (by omega : 2 ≤ m + 1), zero_smul, zero_add,
    setIntegral_congr_fun measurableSet_Ioi (fun τ _ ↦ by
      rw [div_eq_inv_mul, mul_smul, sub_smul] :
      EqOn _ (fun τ ↦ (T / (N : ℝ))⁻¹ • (erlangKernel N T m τ • x (t - τ) -
        erlangKernel N T (m + 1) τ • x (t - τ))) (Ioi 0)),
    integral_smul, integral_sub
      (integrableOn_erlangKernel_smul_sub hN hm hT hx.continuous hx_bdd t)
      (integrableOn_erlangKernel_smul_sub hN (by omega : 1 ≤ m + 1) hT hx.continuous hx_bdd t),
    ← distributedMemory_def, ← distributedMemory_def]

/-- Corollary equating $\int_0^\infty K_{m + 1}^{(N, T)}(\tau)\, x'(t - \tau)\,\mathrm{d}\tau$
with $\frac{\mathrm{d}}{\mathrm{d}t} (\mathcal{M}_{K_{m + 1}^{(N, T)}} x)(t)$. -/
theorem integral_erlangKernel_smul_deriv_succ_eq_deriv {N m : ℕ} {T : ℝ} {x : ℝ → E}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hT : 0 < T) (hx : ContDiff ℝ 1 x)
    (hx_bdd : IsBoundedOnPast x) (hdx_bdd : IsBoundedOnPast (deriv x)) (t : ℝ) :
    ∫ τ in Set.Ioi (0 : ℝ), erlangKernel N T (m + 1) τ • deriv x (t - τ) =
      deriv (distributedMemory (erlangKernel N T (m + 1)) x) t := by
  rw [integral_erlangKernel_smul_deriv_succ hN hm hT hx hx_bdd hdx_bdd t,
    (hasDerivAt_distributedMemory_erlangKernel_succ hN hm hT hx.continuous hx_bdd t).deriv]

private lemma eq_distributedMemory_erlangKernel_one_of_hasDerivAt {N : ℕ} {T : ℝ} {u v : ℝ → E}
    (hN : 1 ≤ N) (hT : 0 < T) (hu_cont : Continuous u) (hu_bdd : IsBoundedOnPast u)
    (hv_bdd : IsBoundedOnPast v)
    (hv_deriv : ∀ s : ℝ, HasDerivAt v ((T / (N : ℝ))⁻¹ • (u s - v s)) s) (t : ℝ) :
    v t = distributedMemory (erlangKernel N T 1) u t := by
  set r : ℝ := (N : ℝ) / T
  have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr hN) hT
  let w : ℝ → E := distributedMemory (erlangKernel N T 1) u
  have hw_bdd := isBoundedOnPast_distributedMemory_erlangKernel hN le_rfl hT hu_bdd
  have hw_deriv := hasDerivAt_distributedMemory_erlangKernel_one hN hT hu_cont hu_bdd
  let d : ℝ → E := v - w
  let g : ℝ → E := fun s ↦ Real.exp (r * s) • d s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (r * τ)) (Real.exp (r * s) * r) s :=
      (by simpa using (hasDerivAt_id' s).const_mul r : HasDerivAt (fun τ : ℝ ↦ r * τ) r s).exp
    have hd_s : HasDerivAt d (-(r • d s)) s :=
      ((hv_deriv s).sub (hw_deriv s)).congr_deriv (by
        rw [inv_div, show (N : ℝ) / T = r from rfl, smul_sub, smul_sub]
        dsimp only [d, w, Pi.sub_apply]; rw [smul_sub]; abel)
    exact (hexp.smul hd_s).congr_deriv (by rw [mul_smul, smul_neg, neg_add_cancel])
  have hg_const : ∀ s : ℝ, g s = g t := fun s ↦
    is_const_of_deriv_eq_zero (fun z ↦ (hg_deriv z).differentiableAt)
      (fun z ↦ (hg_deriv z).deriv) s t
  obtain ⟨C, _, hC⟩ := (hv_bdd.sub hw_bdd) t
  have hnorm_le : ∀ R : ℝ, 0 ≤ R → ‖d t‖ ≤ C * Real.exp (-r * R) := fun R hR ↦ by
    have heq := congr_arg (Real.exp (-r * t) • ·) (hg_const (t - R)); dsimp only [g] at heq
    rw [smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, one_smul, show -(r * t) + r * (t - R) = -r * R by ring] at heq
    rw [← heq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC (t - R) (sub_le_self t hR)) (Real.exp_pos _).le
  have hlim0 : Tendsto (fun R : ℝ ↦ C * Real.exp (-r * R)) atTop (nhds 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr_pos))).const_mul C
    rw [mul_zero] at h; exact h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto hlim0 (Filter.eventually_atTop.mpr ⟨0, hnorm_le⟩)))

/-- **The Linear Chain Trick (bidirectional equivalence)**: for $N \ge 1$, $T > 0$, and
trajectories $y_0, \dots, y_N : \mathbb{R} \to E$ in a real Banach space with $y_0$ continuous and
each $y_j$ bounded on the past, $y_m'(t) = (T / N)^{-1} \cdot (y_{m - 1}(t) - y_m(t))$ holds for
all $1 \le m \le N$ and $t \in \mathbb{R}$ iff $y_m(t) = (\mathcal{M}_{K_m^{(N, T)}} y_0)(t)$. -/
theorem forall_hasDerivAt_erlangChain_iff {N : ℕ} {T : ℝ}
    (hN : 1 ≤ N) (hT : 0 < T) {y : Fin (N + 1) → ℝ → E}
    (hy0 : Continuous (y 0)) (hy_bdd : ∀ j : Fin (N + 1), IsBoundedOnPast (y j)) :
    (∀ m : Fin N, ∀ t : ℝ,
      HasDerivAt (y m.succ) ((T / (N : ℝ))⁻¹ • (y m.castSucc t - y m.succ t)) t) ↔
    (∀ m : Fin N, ∀ t : ℝ,
      y m.succ t = distributedMemory (erlangKernel N T (m.val + 1)) (y 0) t) := by
  constructor
  · intro hode
    have hind : ∀ (k : ℕ) (hk : k < N), ∀ t : ℝ,
        y ⟨k + 1, Nat.succ_lt_succ hk⟩ t =
          distributedMemory (erlangKernel N T (k + 1)) (y 0) t := by
      intro k; induction k with
      | zero =>
        intro hk t; let m₀ : Fin N := ⟨0, hk⟩
        have hcast : m₀.castSucc = 0 := Fin.ext (by simp [m₀])
        exact eq_distributedMemory_erlangKernel_one_of_hasDerivAt hN hT hy0
          (hy_bdd 0) (hy_bdd m₀.succ) (fun s ↦ by simpa [hcast] using hode m₀ s) t
      | succ k ih =>
        intro hk t; have hk_prev : k < N := Nat.lt_of_succ_lt hk
        let mk : Fin N := ⟨k + 1, hk⟩; let mprev : Fin N := ⟨k, hk_prev⟩
        have hcast : mk.castSucc = mprev.succ := Fin.ext (by simp [mk, mprev])
        have hprev_eq : y mprev.succ = distributedMemory (erlangKernel N T (k + 1)) (y 0) :=
          funext (ih hk_prev)
        have hprev_cont : Continuous (y mprev.succ) := hprev_eq ▸
          continuous_distributedMemory_erlangKernel hN (by omega : 1 ≤ k + 1) hT hy0 (hy_bdd 0)
        have h1 := eq_distributedMemory_erlangKernel_one_of_hasDerivAt hN hT hprev_cont
          (hy_bdd mprev.succ) (hy_bdd mk.succ) (fun s ↦ by simpa [hcast] using hode mk s) t
        change y mk.succ t = _
        rw [h1, hprev_eq, distributedMemory_erlangKernel_one_distributedMemory hN
          (by omega : 1 ≤ k + 1) hT hy0 (hy_bdd 0) t]
    exact fun m t ↦ hind m.val m.isLt t
  · intro hrep m t
    rw [show y m.succ = distributedMemory (erlangKernel N T (m.val + 1)) (y 0) from funext (hrep m)]
    rcases m with ⟨k, hk⟩
    cases k with
    | zero =>
      rw [show (⟨0, hk⟩ : Fin N).castSucc = 0 from Fin.ext rfl]
      exact hasDerivAt_distributedMemory_erlangKernel_one hN hT hy0 (hy_bdd 0) t
    | succ k =>
      let mprev : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
      rw [show (⟨k + 1, hk⟩ : Fin N).castSucc = mprev.succ from Fin.ext rfl, hrep mprev t]
      exact hasDerivAt_distributedMemory_erlangKernel_succ hN (by omega : 1 ≤ k + 1) hT
        hy0 (hy_bdd 0) t

end LinearChainBanach

/-! ### Sharpness witness for past-boundedness -/

/-- Counterexample chain $y : \mathrm{Fin}\,2 \to \mathbb{R} \to \mathbb{R}$ given by $y_0(t) = 0$
and $y_1(t) = \mathrm{e}^{-t / (T / N)}$, showing that past-boundedness cannot be omitted from
`forall_hasDerivAt_erlangChain_iff`. -/
noncomputable def unboundedPastChainWitness (N : ℕ) (T : ℝ) : Fin 2 → ℝ → ℝ
  | 0 => 0
  | 1 => fun t ↦ Real.exp (-t / (T / (N : ℝ)))

theorem unboundedPastChainWitness_def (N : ℕ) (T : ℝ) (j : Fin 2) :
    unboundedPastChainWitness N T j =
      match j with | 0 => 0 | 1 => fun t ↦ Real.exp (-t / (T / (N : ℝ))) := rfl

@[simp, grind =]
theorem unboundedPastChainWitness_zero (N : ℕ) (T : ℝ) :
    unboundedPastChainWitness N T 0 = 0 := rfl

@[simp, grind =]
theorem unboundedPastChainWitness_one (N : ℕ) (T : ℝ) (t : ℝ) :
    unboundedPastChainWitness N T 1 t = Real.exp (-t / (T / (N : ℝ))) := rfl

/-- `unboundedPastChainWitness N T` satisfies $y_1'(t) = (T / N)^{-1} \cdot (y_0(t) - y_1(t))$. -/
theorem hasDerivAt_unboundedPastChainWitness {N : ℕ} {T : ℝ}
    (hN : 1 ≤ N) (hT : 0 < T) (t : ℝ) :
    HasDerivAt (unboundedPastChainWitness N T 1)
      ((T / (N : ℝ))⁻¹ • (unboundedPastChainWitness N T 0 t -
        unboundedPastChainWitness N T 1 t)) t := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hT_ne : T ≠ 0 := hT.ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / (T / (N : ℝ))) (-((N : ℝ) / T)) t :=
    (((hasDerivAt_id' t).neg.div_const (T / (N : ℝ))).congr_deriv (by field_simp))
  refine hlin.exp.congr_deriv ?_
  simp only [unboundedPastChainWitness_zero, Pi.zero_apply, unboundedPastChainWitness_one,
    zero_sub, smul_eq_mul]
  field_simp

/-- When $N \ge 1$ and $T > 0$, `unboundedPastChainWitness N T 1` is not bounded on the past. -/
theorem not_isBoundedOnPast_unboundedPastChainWitness {N : ℕ} {T : ℝ}
    (hN : 1 ≤ N) (hT : 0 < T) :
    ¬ IsBoundedOnPast (unboundedPastChainWitness N T 1) := by
  intro hbdd
  obtain ⟨C, hC0, hC⟩ := hbdd 0
  set TN : ℝ := T / (N : ℝ)
  have hTN_pos : 0 < TN := div_pos hT (Nat.cast_pos.mpr hN)
  set s : ℝ := -TN * Real.log (C + 1)
  have hlog_nonneg : 0 ≤ Real.log (C + 1) := Real.log_nonneg (by linarith)
  have hbound := hC s (by dsimp only [s]; nlinarith)
  rw [unboundedPastChainWitness_one, Real.norm_of_nonneg (Real.exp_pos _).le] at hbound
  have harg : -s / TN = Real.log (C + 1) := by
    dsimp only [s]; have hTN_ne : TN ≠ 0 := hTN_pos.ne'; field_simp
  rw [harg, Real.exp_log (by linarith : 0 < C + 1)] at hbound
  linarith

/-- At $t = 0$, `unboundedPastChainWitness N T 1 0 = 1` differs from the vanishing Erlang
distributed memory of `unboundedPastChainWitness N T 0`. -/
theorem unboundedPastChainWitness_one_zero_ne_distributedMemory (N : ℕ) (T : ℝ) :
    unboundedPastChainWitness N T 1 0 ≠
      distributedMemory (erlangKernel N T 1) (unboundedPastChainWitness N T 0) 0 := by
  simp [unboundedPastChainWitness_one, unboundedPastChainWitness_zero]

end Dynamics
