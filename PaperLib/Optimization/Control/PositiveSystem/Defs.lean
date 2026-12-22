module

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Discrete-Time Causal SISO Linear Systems, Convolution Readout, and Positivity

Foundational definitions and characterizations for discrete-time causal single-input single-output
(SISO) linear time-invariant systems, their causal $\ell^1(\mathbb{N})$-to-$\mathbb{R}$ convolution
readout operators on bounded bi-infinite inputs, external positivity, and internal positivity:

1. **Discrete-time causal SISO linear systems (`PositiveSystem.LinearStateSpace`)**: state-space
   realizations $(A, b, c, d)$ of positive state dimension $n > 0$, recursive state trajectories
   `LinearStateSpace.stateSeq`, output trajectories `LinearStateSpace.outputSeq`, impulse response
   sequences `LinearStateSpace.impulseResponse`, discrete variation-of-constants
   `LinearStateSpace.stateSeq_eq_pow_add_sum`, and zero-state causal convolution
   `LinearStateSpace.outputSeq_zero_state_eq_conv`.
2. **Bounded bi-infinite inputs & causal readout (`PositiveSystem.causalReadout`)**:
   amplitude-bounded signals `PositiveSystem.IsBoundedInput`, causal convolution series
   `PositiveSystem.causalReadoutSeq`, summability on $\ell^1(\mathbb{N})$
   (`PositiveSystem.summable_causalReadout`), continuous linear readout functionals
   `PositiveSystem.causalReadout`, and finite-sum truncation for inputs vanishing before a threshold
   (`PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before`).
3. **External positivity (`PositiveSystem.IsExternallyPositive`)**: preservation of past
   nonnegativity under causal convolution, and its characterization on $\ell^1(\mathbb{N})$ by
   coordinatewise nonnegativity (`PositiveSystem.isExternallyPositive_iff_nonneg`).
4. **Internal positivity (`PositiveSystem.IsInternallyPositive`)**: state-and-output nonnegativity
   `PositiveSystem.IsPositiveRealization`, entrywise nonnegativity
   `PositiveSystem.IsEntrywiseNonneg`, the equivalence
   `PositiveSystem.isPositiveRealization_iff_entrywiseNonneg`, entrywise-nonnegative realization
   characterization `PositiveSystem.isInternallyPositive_iff_exists_entrywiseNonneg`,
   coordinatewise nonnegativity `PositiveSystem.IsInternallyPositive.nonneg`, and inclusion into
   external positivity `PositiveSystem.IsInternallyPositive.isExternallyPositive`.
5. **Concrete `Fin 2` witnesses**: a non-diagonal two-dimensional positive realization with $\ell^1$
   impulse response, a non-positive realization sharing the same internally positive impulse
   response, and a sign-changing two-dimensional realization failing both positivity notions.

## Main declarations

- `PositiveSystem.LinearStateSpace`, `PositiveSystem.LinearStateSpace.stateSeq`,
  `PositiveSystem.LinearStateSpace.outputSeq`, `PositiveSystem.LinearStateSpace.impulseResponse`,
  `PositiveSystem.LinearStateSpace.stateSeq_eq_pow_add_sum`,
  `PositiveSystem.LinearStateSpace.outputSeq_zero_state_eq_conv`.
- `PositiveSystem.IsBoundedInput`, `PositiveSystem.IsBoundedInput.abs_le`,
  `PositiveSystem.causalReadoutSeq`, `PositiveSystem.summable_causalReadout`,
  `PositiveSystem.causalReadout`, `PositiveSystem.causalReadout_apply`,
  `PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before`,
  `PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before_of_le`,
  `PositiveSystem.causalReadoutSeq_nat_eq_sum`,
  `PositiveSystem.causalReadoutSeq_impulseResponse_eq_outputSeq`.
- `PositiveSystem.IsExternallyPositive`, `PositiveSystem.isExternallyPositive_iff_nonneg`.
- `PositiveSystem.IsPositiveRealization`, `PositiveSystem.IsEntrywiseNonneg`,
  `PositiveSystem.isPositiveRealization_iff_entrywiseNonneg`,
  `PositiveSystem.IsInternallyPositive`,
  `PositiveSystem.isInternallyPositive_iff_exists_entrywiseNonneg`,
  `PositiveSystem.IsInternallyPositive.nonneg`, `PositiveSystem.IsInternallyPositive.mem_l1`,
  `PositiveSystem.IsInternallyPositive.isExternallyPositive`.
- `PositiveSystem.posWitnessFin2`, `PositiveSystem.nonposRealizationWitnessFin2`,
  `PositiveSystem.negImpulseWitnessFin2`,
  `PositiveSystem.exists_fin2_positive_and_nonpositive_witnesses`.

## References

* Mohammad Khosravi, Roy S. Smith, *Regularized Identification with Internal Positivity
  Side-Information*, arXiv:2111.00407 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix
open scoped BigOperators ENNReal

namespace PositiveSystem

/-! ### Discrete-Time Causal SISO Linear Systems -/

/-- A discrete-time causal single-input single-output (SISO) linear time-invariant state-space
system $(A, b, c, d)$ of positive state dimension $n > 0$:
$x_{t+1} = A x_t + b u_t$ and $y_t = c \cdot x_t + d u_t$. -/
@[ext]
structure LinearStateSpace (n : ℕ) where
  /-- State transition matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input distribution vector $b \in \mathbb{R}^n$. -/
  b : Fin n → ℝ
  /-- Output readout vector $c \in \mathbb{R}^n$. -/
  c : Fin n → ℝ
  /-- Direct feedthrough scalar $d \in \mathbb{R}$. -/
  d : ℝ
  /-- Strict positivity of the state dimension $n > 0$. -/
  hn : 0 < n

namespace LinearStateSpace

/-- Nonemptiness of the state coordinate type `Fin n` for any `S : LinearStateSpace n`. -/
theorem nonempty {n : ℕ} (S : LinearStateSpace n) : Nonempty (Fin n) :=
  ⟨⟨0, S.hn⟩⟩

/-- Recursive state trajectory $t \mapsto x_t$ of `S : LinearStateSpace n` starting from
initial state `x₀ : Fin n → ℝ` under input sequence `u : ℕ → ℝ`: $x_0 = x_0$ and
$x_{t+1} = A x_t + u_t b$. -/
def stateSeq {n : ℕ} (S : LinearStateSpace n) (x₀ : Fin n → ℝ) (u : ℕ → ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => x₀
  | t + 1 => S.A *ᵥ stateSeq S x₀ u t + u t • S.b

/-- Structural recursion characterization of `LinearStateSpace.stateSeq`. -/
theorem stateSeq_def {n : ℕ} (S : LinearStateSpace n) (x₀ : Fin n → ℝ) (u : ℕ → ℝ) :
    S.stateSeq x₀ u = Nat.rec x₀ (fun t xt ↦ S.A *ᵥ xt + u t • S.b) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [stateSeq, ih]

@[simp, grind =]
lemma stateSeq_zero {n : ℕ} (S : LinearStateSpace n) (x₀ : Fin n → ℝ) (u : ℕ → ℝ) :
    S.stateSeq x₀ u 0 = x₀ := rfl

@[simp, grind =]
lemma stateSeq_succ {n : ℕ} (S : LinearStateSpace n) (x₀ : Fin n → ℝ) (u : ℕ → ℝ) (t : ℕ) :
    S.stateSeq x₀ u (t + 1) = S.A *ᵥ S.stateSeq x₀ u t + u t • S.b := rfl

/-- Compatibility of `LinearStateSpace.stateSeq` with `Matrix.controlTrajectory` when the scalar
input is viewed on `Fin 1`. -/
theorem stateSeq_eq_controlTrajectory {n : ℕ} (S : LinearStateSpace n) (x₀ : Fin n → ℝ)
    (u : ℕ → ℝ) (t : ℕ) :
    S.stateSeq x₀ u t =
      Matrix.controlTrajectory S.A (Matrix.of fun i (_ : Fin 1) ↦ S.b i) x₀ (fun k _ ↦ u k) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stateSeq_succ, Matrix.controlTrajectory_succ, ih]
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Output trajectory $y_t = c \cdot x_t + d u_t$ of `S : LinearStateSpace n` starting from initial
state `x₀ : Fin n → ℝ` under input sequence `u : ℕ → ℝ`. -/
def outputSeq {n : ℕ} (S : LinearStateSpace n) (x₀ : Fin n → ℝ) (u : ℕ → ℝ) (t : ℕ) : ℝ :=
  S.c ⬝ᵥ S.stateSeq x₀ u t + S.d * u t

/-- Function-level definitional identity for `LinearStateSpace.outputSeq`. -/
theorem outputSeq_def {n : ℕ} (S : LinearStateSpace n) (x₀ : Fin n → ℝ) (u : ℕ → ℝ) :
    S.outputSeq x₀ u = fun t ↦ S.c ⬝ᵥ S.stateSeq x₀ u t + S.d * u t := rfl

@[simp, grind =]
lemma outputSeq_apply {n : ℕ} (S : LinearStateSpace n) (x₀ : Fin n → ℝ) (u : ℕ → ℝ) (t : ℕ) :
    S.outputSeq x₀ u t = S.c ⬝ᵥ S.stateSeq x₀ u t + S.d * u t := rfl

/-- Discrete-time impulse response (Markov parameter sequence) of `S : LinearStateSpace n`:
$g_0 = d$ and $g_{t+1} = c \cdot (A^t b)$ for $t \in \mathbb{N}$. -/
def impulseResponse {n : ℕ} (S : LinearStateSpace n) : ℕ → ℝ
  | 0 => S.d
  | t + 1 => S.c ⬝ᵥ ((S.A ^ t) *ᵥ S.b)

/-- Structural characterization of `LinearStateSpace.impulseResponse`. -/
theorem impulseResponse_def {n : ℕ} (S : LinearStateSpace n) :
    S.impulseResponse = Nat.rec S.d (fun t _ ↦ S.c ⬝ᵥ ((S.A ^ t) *ᵥ S.b)) := by
  funext t
  cases t <;> rfl

@[simp, grind =]
lemma impulseResponse_zero {n : ℕ} (S : LinearStateSpace n) :
    S.impulseResponse 0 = S.d := rfl

@[simp, grind =]
lemma impulseResponse_succ {n : ℕ} (S : LinearStateSpace n) (t : ℕ) :
    S.impulseResponse (t + 1) = S.c ⬝ᵥ ((S.A ^ t) *ᵥ S.b) := rfl

/-- Discrete-time variation-of-constants formula:
$x_t = A^t x_0 + \sum_{k=0}^{t-1} u_k A^{t - 1 - k} b$. -/
theorem stateSeq_eq_pow_add_sum {n : ℕ} (S : LinearStateSpace n) (x₀ : Fin n → ℝ)
    (u : ℕ → ℝ) (t : ℕ) :
    S.stateSeq x₀ u t =
      (S.A ^ t) *ᵥ x₀ + ∑ k ∈ Finset.range t, u k • ((S.A ^ (t - 1 - k)) *ᵥ S.b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [stateSeq_succ, ih, mulVec_add, mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mulVec,
      add_assoc, show S.A *ᵥ ∑ k ∈ Finset.range t, u k • ((S.A ^ (t - 1 - k)) *ᵥ S.b) =
        ∑ k ∈ Finset.range t, S.A *ᵥ (u k • ((S.A ^ (t - 1 - k)) *ᵥ S.b)) from
        map_sum S.A.mulVecLin _ _]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    rw [mulVec_smul, mulVec_mulVec, ← pow_succ', show t - k = t - 1 - k + 1 by omega]

/-- Zero-state causal convolution representation: from initial state $x_0 = 0$, the output at
time $t \in \mathbb{N}$ equals the finite causal convolution
$y_t = \sum_{s=0}^{t} g_s u_{t - s}$ of the impulse response $g$ with the input $u$. -/
theorem outputSeq_zero_state_eq_conv {n : ℕ} (S : LinearStateSpace n) (u : ℕ → ℝ) (t : ℕ) :
    S.outputSeq 0 u t = ∑ s ∈ Finset.range (t + 1), S.impulseResponse s * u (t - s) := by
  cases t with
  | zero => simp
  | succ m =>
    rw [outputSeq_apply, stateSeq_eq_pow_add_sum, mulVec_zero, zero_add]
    have hdot : S.c ⬝ᵥ (∑ k ∈ Finset.range (m + 1), u k • ((S.A ^ (m + 1 - 1 - k)) *ᵥ S.b)) =
        ∑ k ∈ Finset.range (m + 1), S.impulseResponse (m - k + 1) * u k := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_cancel, impulseResponse_succ, dotProduct]
      simp_rw [mul_left_comm (S.c _), ← Finset.mul_sum, mul_comm (u k)]
    rw [hdot]
    have hreflect :
        (∑ k ∈ Finset.range (m + 1), S.impulseResponse (m - k + 1) * u k) =
          ∑ s ∈ Finset.range (m + 1), S.impulseResponse (s + 1) * u (m - s) := by
      refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
        (Finset.sum_range_reflect (fun s ↦ S.impulseResponse (s + 1) * u (m - s)) (m + 1))
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.add_sub_cancel, show m - (m - k) = k by omega]
    rw [hreflect, Finset.sum_range_succ'
      (fun s ↦ S.impulseResponse s * u (m + 1 - s)) (m + 1)]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, impulseResponse_zero]

end LinearStateSpace

/-! ### Bounded Bi-Infinite Input Signals & Causal Convolution Readout -/

/-- A bi-infinite input signal $u : \mathbb{Z} \to \mathbb{R}$ is bounded
($u \in \ell^\infty(\mathbb{Z})$) if $\{|u_t| : t \in \mathbb{Z}\}$ is bounded above. -/
def IsBoundedInput (u : ℤ → ℝ) : Prop :=
  BddAbove (Set.range fun t : ℤ ↦ |u t|)

/-- Definitional equality for `PositiveSystem.IsBoundedInput`. -/
theorem isBoundedInput_def (u : ℤ → ℝ) :
    IsBoundedInput u = BddAbove (Set.range fun t : ℤ ↦ |u t|) := rfl

@[simp, grind =]
lemma isBoundedInput_iff (u : ℤ → ℝ) :
    IsBoundedInput u ↔ BddAbove (Set.range fun t : ℤ ↦ |u t|) := Iff.rfl

/-- Pointwise amplitude bound $|u_t| \le \sup_{s \in \mathbb{Z}} |u_s|$ for a bounded input
`hu : IsBoundedInput u`. -/
theorem IsBoundedInput.abs_le {u : ℤ → ℝ} (hu : IsBoundedInput u) (t : ℤ) :
    |u t| ≤ ⨆ s : ℤ, |u s| :=
  le_ciSup hu t

/-- Nonnegativity of the supremum amplitude $\sup_{s \in \mathbb{Z}} |u_s|$ for a bounded input
`hu : IsBoundedInput u`. -/
theorem IsBoundedInput.iSup_abs_nonneg {u : ℤ → ℝ} (hu : IsBoundedInput u) :
    0 ≤ ⨆ s : ℤ, |u s| :=
  (abs_nonneg (u 0)).trans (hu.abs_le 0)

/-- Causal convolution readout of an impulse response $g : \mathbb{N} \to \mathbb{R}$ against a
bi-infinite input signal $u : \mathbb{Z} \to \mathbb{R}$ at time $t \in \mathbb{Z}$:
$L_t^u(g) = \sum_{s=0}^{\infty} g_s u_{t - s}$. -/
noncomputable def causalReadoutSeq (u : ℤ → ℝ) (t : ℤ) (g : ℕ → ℝ) : ℝ :=
  ∑' s : ℕ, g s * u (t - s)

/-- Definitional equality for `PositiveSystem.causalReadoutSeq`. -/
theorem causalReadoutSeq_def (u : ℤ → ℝ) (t : ℤ) (g : ℕ → ℝ) :
    causalReadoutSeq u t g = ∑' s : ℕ, g s * u (t - s) := rfl

/-- Summability of the causal convolution series $s \mapsto g_s u_{t - s}$ for any
$g \in \ell^1(\mathbb{N})$ (`Memℓp g 1`) and any bounded bi-infinite input
`hu : IsBoundedInput u`. -/
theorem summable_causalReadout {u : ℤ → ℝ} (hu : IsBoundedInput u) (t : ℤ)
    {g : ℕ → ℝ} (hg : Memℓp g 1) :
    Summable fun s : ℕ ↦ g s * u (t - s) := by
  have hg_sum : Summable fun s : ℕ ↦ |g s| := by
    simpa [Real.norm_eq_abs] using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp hg
  refine Summable.of_norm_bounded (hg_sum.mul_left (⨆ k : ℤ, |u k|)) fun s ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, mul_comm (⨆ k : ℤ, |u k|)]
  exact mul_le_mul_of_nonneg_left (hu.abs_le (t - s)) (abs_nonneg (g s))

private lemma norm_lp_one_eq_tsum_abs (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖g‖ = ∑' s : ℕ, |g s| := by
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h1 g]
  simp [Real.norm_eq_abs]

/-- For a bounded bi-infinite input `hu : IsBoundedInput u` and time $t \in \mathbb{Z}$, the
continuous linear functional $L_t^u : \ell^1(\mathbb{N}) \to \mathbb{R}$ given by
$g \mapsto \sum_{s=0}^{\infty} g_s u_{t - s}$. -/
noncomputable def causalReadout (u : ℤ → ℝ) (hu : IsBoundedInput u) (t : ℤ) :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ causalReadoutSeq u t g
      map_add' := fun g₁ g₂ ↦ by
        simp only [causalReadoutSeq_def, FunLike.coe_add, Pi.add_apply, add_mul]
        exact (summable_causalReadout hu t g₁.memℓp).tsum_add
            (summable_causalReadout hu t g₂.memℓp)
      map_smul' := fun c g ↦ by
        simp only [causalReadoutSeq_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc]
        exact (summable_causalReadout hu t g.memℓp).tsum_const_smul c }
    (⨆ k : ℤ, |u k|)
    fun g ↦ by
      have hg_sum : Summable fun s : ℕ ↦ |g s| := by
        simpa [Real.norm_eq_abs] using
          (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp g.memℓp
      have hterm : ∀ s : ℕ, ‖g s * u (t - s)‖ ≤ (⨆ k : ℤ, |u k|) * |g s| := fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (⨆ k : ℤ, |u k|)]
        exact mul_le_mul_of_nonneg_left (hu.abs_le (t - s)) (abs_nonneg (g s))
      calc
        ‖causalReadoutSeq u t g‖
          = ‖∑' s : ℕ, g s * u (t - s)‖ := rfl
        _ ≤ ∑' s : ℕ, ‖g s * u (t - s)‖ :=
            norm_tsum_le_tsum_norm (summable_causalReadout hu t g.memℓp).abs
        _ ≤ ∑' s : ℕ, (⨆ k : ℤ, |u k|) * |g s| :=
            Summable.tsum_le_tsum hterm (summable_causalReadout hu t g.memℓp).abs
              (hg_sum.mul_left _)
        _ = (⨆ k : ℤ, |u k|) * ∑' s : ℕ, |g s| := tsum_mul_left
        _ = (⨆ k : ℤ, |u k|) * ‖g‖ := by rw [norm_lp_one_eq_tsum_abs]

@[simp, grind =]
lemma causalReadout_apply (u : ℤ → ℝ) (hu : IsBoundedInput u) (t : ℤ)
    (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    causalReadout u hu t g = causalReadoutSeq u t g := rfl

/-- Operator norm bound $\|L_t^u\| \le \sup_{s \in \mathbb{Z}} |u_s|$ for
`PositiveSystem.causalReadout`. -/
theorem norm_causalReadout_le (u : ℤ → ℝ) (hu : IsBoundedInput u) (t : ℤ) :
    ‖causalReadout u hu t‖ ≤ ⨆ k : ℤ, |u k| :=
  LinearMap.mkContinuous_norm_le _ hu.iSup_abs_nonneg _

/-- Finite-sum reduction of `causalReadoutSeq` when the input vanishes strictly before `tMin : ℤ`:
if $u_k = 0$ for all $k < t_{\min}$, then
$L_t^u(g) = \sum_{s=0}^{(t + 1 - t_{\min})_+ - 1} g_s u_{t - s}$. -/
theorem causalReadoutSeq_eq_sum_of_vanishes_before {u : ℤ → ℝ} {tMin : ℤ}
    (hu : ∀ k < tMin, u k = 0) (t : ℤ) (g : ℕ → ℝ) :
    causalReadoutSeq u t g =
      ∑ s ∈ Finset.range (t + 1 - tMin).toNat, g s * u (t - s) := by
  rw [causalReadoutSeq_def]
  refine tsum_eq_sum fun s hs ↦ ?_
  rw [Finset.mem_range, not_lt, Int.toNat_le] at hs
  rw [hu (t - s) (by omega), mul_zero]

/-- Vanishing of `causalReadoutSeq` at times strictly prior to the support threshold `tMin`. -/
theorem causalReadoutSeq_eq_zero_of_lt {u : ℤ → ℝ} {tMin t : ℤ}
    (hu : ∀ k < tMin, u k = 0) (ht : t < tMin) (g : ℕ → ℝ) :
    causalReadoutSeq u t g = 0 := by
  rw [causalReadoutSeq_eq_sum_of_vanishes_before hu]
  have hzero : (t + 1 - tMin).toNat = 0 := Int.toNat_of_nonpos (by omega)
  rw [hzero, Finset.range_zero, Finset.sum_empty]

/-- Guarded finite-sum reduction of `causalReadoutSeq` when $u_k = 0$ for all $k < t_{\min}$ and
$t_{\min} \le t$: $L_t^u(g) = \sum_{s=0}^{t - t_{\min}} g_s u_{t - s}$. -/
theorem causalReadoutSeq_eq_sum_of_vanishes_before_of_le {u : ℤ → ℝ} {tMin t : ℤ}
    (hu : ∀ k < tMin, u k = 0) (ht : tMin ≤ t) (g : ℕ → ℝ) :
    causalReadoutSeq u t g =
      ∑ s ∈ Finset.range ((t - tMin).toNat + 1), g s * u (t - s) := by
  rw [causalReadoutSeq_eq_sum_of_vanishes_before hu]
  have hnat : (t + 1 - tMin).toNat = (t - tMin).toNat + 1 := by omega
  rw [hnat]

/-- Natural-time finite-sum formula for `causalReadoutSeq` when the input vanishes at all negative
times ($u_k = 0$ for all $k < 0$). -/
theorem causalReadoutSeq_nat_eq_sum {u : ℤ → ℝ}
    (hu : ∀ k < (0 : ℤ), u k = 0) (t : ℕ) (g : ℕ → ℝ) :
    causalReadoutSeq u t g = ∑ s ∈ Finset.range (t + 1), g s * u (t - s) := by
  rw [causalReadoutSeq_eq_sum_of_vanishes_before hu]
  have hnat : ((t : ℤ) + 1 - 0).toNat = t + 1 := by omega
  rw [hnat]

/-- For an input signal $u : \mathbb{Z} \to \mathbb{R}$ vanishing strictly before time $0$, the
causal convolution readout of `S.impulseResponse` at time $t \in \mathbb{N}$ agrees with the
zero-state output `S.outputSeq 0 (fun k : ℕ ↦ u k) t`. -/
theorem causalReadoutSeq_impulseResponse_eq_outputSeq {n : ℕ} (S : LinearStateSpace n)
    {u : ℤ → ℝ} (hu : ∀ k < (0 : ℤ), u k = 0) (t : ℕ) :
    causalReadoutSeq u t S.impulseResponse = S.outputSeq 0 (fun k : ℕ ↦ u k) t := by
  rw [causalReadoutSeq_nat_eq_sum hu, LinearStateSpace.outputSeq_zero_state_eq_conv]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Int.ofNat_sub hs_le]

/-! ### External Positivity -/

/-- External positivity of an impulse response $g : \mathbb{N} \to \mathbb{R}$: for every horizon
$\tau \in \mathbb{Z}$ and every bounded input $u : \mathbb{Z} \to \mathbb{R}$ with $u_t \ge 0$ for
all $t \le \tau$, the causal convolution readout satisfies $L_t^u(g) \ge 0$ for all $t \le \tau$. -/
def IsExternallyPositive (g : ℕ → ℝ) : Prop :=
  ∀ (τ : ℤ) (u : ℤ → ℝ), IsBoundedInput u → (∀ t ≤ τ, 0 ≤ u t) →
    ∀ t ≤ τ, 0 ≤ causalReadoutSeq u t g

/-- Definitional equality for `PositiveSystem.IsExternallyPositive`. -/
theorem isExternallyPositive_def (g : ℕ → ℝ) :
    IsExternallyPositive g =
      ∀ (τ : ℤ) (u : ℤ → ℝ), IsBoundedInput u → (∀ t ≤ τ, 0 ≤ u t) →
        ∀ t ≤ τ, 0 ≤ causalReadoutSeq u t g := rfl

@[simp, grind =]
lemma isExternallyPositive_iff (g : ℕ → ℝ) :
    IsExternallyPositive g ↔
      ∀ (τ : ℤ) (u : ℤ → ℝ), IsBoundedInput u → (∀ t ≤ τ, 0 ≤ u t) →
        ∀ t ≤ τ, 0 ≤ causalReadoutSeq u t g := Iff.rfl

/-- Every externally positive impulse response is coordinatewise nonnegative: $g_t \ge 0$ for all
$t \in \mathbb{N}$. -/
theorem IsExternallyPositive.nonneg {g : ℕ → ℝ} (hg : IsExternallyPositive g) (t : ℕ) :
    0 ≤ g t := by
  let δ : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hδ_bdd : IsBoundedInput δ := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only [δ]
    split_ifs <;> norm_num
  have hδ_nonneg : ∀ k ≤ (t : ℤ), 0 ≤ δ k := fun k _ ↦ by
    dsimp only [δ]
    split_ifs <;> norm_num
  have hread := hg (t : ℤ) δ hδ_bdd hδ_nonneg (t : ℤ) le_rfl
  rw [causalReadoutSeq_def] at hread
  have hsingle : (∑' s : ℕ, g s * δ ((t : ℤ) - s)) = g t := by
    rw [tsum_eq_single t]
    · simp [δ]
    · intro s hs
      have hne : (t : ℤ) - (s : ℤ) ≠ 0 := by omega
      simp [δ, hne]
  rwa [hsingle] at hread

/-- Characterization of external positivity on $\ell^1(\mathbb{N})$: an impulse response
`g : lp (fun _ : ℕ ↦ ℝ) 1` is externally positive if and only if $g_t \ge 0$ for every
$t \in \mathbb{N}$. -/
theorem isExternallyPositive_iff_nonneg (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    IsExternallyPositive g ↔ ∀ t : ℕ, 0 ≤ g t := by
  refine ⟨fun hg ↦ hg.nonneg, fun hg τ u _ hu t ht ↦ ?_⟩
  rw [causalReadoutSeq_def]
  exact tsum_nonneg fun s ↦ mul_nonneg (hg s) (hu (t - s) (by omega))

/-! ### Internal Positivity and Entrywise Nonnegative Realizations -/

/-- A discrete-time linear system `S : LinearStateSpace n` is a *positive realization* if every
coordinatewise nonnegative initial state $x_0 \in \mathbb{R}_+^n$ and every nonnegative input
sequence $u : \mathbb{N} \to \mathbb{R}_+$ produce a coordinatewise nonnegative state trajectory
$x_t \in \mathbb{R}_+^n$ and nonnegative output $y_t \ge 0$ for all $t \in \mathbb{N}$. -/
def IsPositiveRealization {n : ℕ} (S : LinearStateSpace n) : Prop :=
  ∀ (x₀ : Fin n → ℝ) (u : ℕ → ℝ),
    (∀ i, 0 ≤ x₀ i) → (∀ t, 0 ≤ u t) →
    ∀ t, (∀ i, 0 ≤ S.stateSeq x₀ u t i) ∧ 0 ≤ S.outputSeq x₀ u t

/-- Definitional equality for `PositiveSystem.IsPositiveRealization`. -/
theorem isPositiveRealization_def {n : ℕ} (S : LinearStateSpace n) :
    IsPositiveRealization S =
      ∀ (x₀ : Fin n → ℝ) (u : ℕ → ℝ),
        (∀ i, 0 ≤ x₀ i) → (∀ t, 0 ≤ u t) →
        ∀ t, (∀ i, 0 ≤ S.stateSeq x₀ u t i) ∧ 0 ≤ S.outputSeq x₀ u t := rfl

@[simp, grind =]
lemma isPositiveRealization_iff {n : ℕ} (S : LinearStateSpace n) :
    IsPositiveRealization S ↔
      ∀ (x₀ : Fin n → ℝ) (u : ℕ → ℝ),
        (∀ i, 0 ≤ x₀ i) → (∀ t, 0 ≤ u t) →
        ∀ t, (∀ i, 0 ≤ S.stateSeq x₀ u t i) ∧ 0 ≤ S.outputSeq x₀ u t := Iff.rfl

/-- Entrywise nonnegativity of a discrete-time linear system `S : LinearStateSpace n`:
$A_{i,j} \ge 0$, $b_i \ge 0$, $c_i \ge 0$, and $d \ge 0$. -/
def IsEntrywiseNonneg {n : ℕ} (S : LinearStateSpace n) : Prop :=
  (∀ i j, 0 ≤ S.A i j) ∧ (∀ i, 0 ≤ S.b i) ∧ (∀ i, 0 ≤ S.c i) ∧ 0 ≤ S.d

/-- Definitional equality for `PositiveSystem.IsEntrywiseNonneg`. -/
theorem isEntrywiseNonneg_def {n : ℕ} (S : LinearStateSpace n) :
    IsEntrywiseNonneg S =
      ((∀ i j, 0 ≤ S.A i j) ∧ (∀ i, 0 ≤ S.b i) ∧ (∀ i, 0 ≤ S.c i) ∧ 0 ≤ S.d) := rfl

@[simp, grind =]
lemma isEntrywiseNonneg_iff {n : ℕ} (S : LinearStateSpace n) :
    IsEntrywiseNonneg S ↔
      (∀ i j, 0 ≤ S.A i j) ∧ (∀ i, 0 ≤ S.b i) ∧ (∀ i, 0 ≤ S.c i) ∧ 0 ≤ S.d := Iff.rfl

/-- Characterization of positive realizations: `S : LinearStateSpace n` is a positive realization if
and only if its state-space parameters $(A, b, c, d)$ are entrywise nonnegative. -/
theorem isPositiveRealization_iff_entrywiseNonneg {n : ℕ} (S : LinearStateSpace n) :
    IsPositiveRealization S ↔ IsEntrywiseNonneg S := by
  constructor
  · intro hpos
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · let e : Fin n → ℝ := fun k ↦ if k = j then 1 else 0
      have he : ∀ k, 0 ≤ e k := fun k ↦ by dsimp only [e]; split_ifs <;> norm_num
      have h1 := (hpos e 0 he (fun _ ↦ le_rfl) 1).1 i
      rw [LinearStateSpace.stateSeq_succ, LinearStateSpace.stateSeq_zero, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul, add_zero] at h1
      simpa [Matrix.mulVec_apply, dotProduct, e] using h1
    · have h1 := (hpos 0 (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) 1).1 i
      simpa [LinearStateSpace.stateSeq_succ, LinearStateSpace.stateSeq_zero] using h1
    · let e : Fin n → ℝ := fun k ↦ if k = i then 1 else 0
      have he : ∀ k, 0 ≤ e k := fun k ↦ by dsimp only [e]; split_ifs <;> norm_num
      have h0 := (hpos e 0 he (fun _ ↦ le_rfl) 0).2
      rw [LinearStateSpace.outputSeq_apply, LinearStateSpace.stateSeq_zero, Pi.zero_apply, mul_zero,
        add_zero, dotProduct] at h0
      simpa [e] using h0
    · have h0 := (hpos 0 (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) 0).2
      simpa [LinearStateSpace.outputSeq_apply, LinearStateSpace.stateSeq_zero] using h0
  · rintro ⟨hA, hb, hc, hd⟩ x₀ u hx₀ hu
    have hstate : ∀ t i, 0 ≤ S.stateSeq x₀ u t i := by
      intro t
      induction t with
      | zero => exact hx₀
      | succ t ih =>
        intro i
        rw [LinearStateSpace.stateSeq_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_apply]
        exact add_nonneg
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (ih j))
          (mul_nonneg (hu t) (hb i))
    intro t
    refine ⟨hstate t, ?_⟩
    rw [LinearStateSpace.outputSeq_apply, dotProduct]
    exact add_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hstate t i))
      (mul_nonneg hd (hu t))

/-- Internal positivity of an impulse response $g : \mathbb{N} \to \mathbb{R}$:
$g \in \ell^1(\mathbb{N})$ and there exists a finite-dimensional positive realization
`S : LinearStateSpace n` ($n > 0$) whose impulse response equals $g$. -/
def IsInternallyPositive (g : ℕ → ℝ) : Prop :=
  Memℓp g 1 ∧ ∃ (n : ℕ) (S : LinearStateSpace n), IsPositiveRealization S ∧ S.impulseResponse = g

/-- Definitional equality for `PositiveSystem.IsInternallyPositive`. -/
theorem isInternallyPositive_def (g : ℕ → ℝ) :
    IsInternallyPositive g =
      (Memℓp g 1 ∧ ∃ (n : ℕ) (S : LinearStateSpace n),
        IsPositiveRealization S ∧ S.impulseResponse = g) := rfl

@[simp, grind =]
lemma isInternallyPositive_iff (g : ℕ → ℝ) :
    IsInternallyPositive g ↔
      Memℓp g 1 ∧ ∃ (n : ℕ) (S : LinearStateSpace n),
        IsPositiveRealization S ∧ S.impulseResponse = g := Iff.rfl

/-- Characterization of internal positivity via entrywise nonnegative realizations:
`IsInternallyPositive g` holds if and only if `Memℓp g 1` and there exists `S : LinearStateSpace n`
with `IsEntrywiseNonneg S` and `S.impulseResponse = g`. -/
theorem isInternallyPositive_iff_exists_entrywiseNonneg (g : ℕ → ℝ) :
    IsInternallyPositive g ↔
      Memℓp g 1 ∧ ∃ (n : ℕ) (S : LinearStateSpace n),
        IsEntrywiseNonneg S ∧ S.impulseResponse = g := by
  simp only [isInternallyPositive_iff, isPositiveRealization_iff_entrywiseNonneg]

/-- Every internally positive impulse response belongs to $\ell^1(\mathbb{N})$. -/
theorem IsInternallyPositive.mem_l1 {g : ℕ → ℝ} (hg : IsInternallyPositive g) :
    Memℓp g 1 :=
  hg.1

private theorem entrywiseNonneg_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) : ∀ i j, 0 ≤ (A ^ m) i j := by
  induction m with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (hA k j)

/-- Every internally positive impulse response is coordinatewise nonnegative: $g_t \ge 0$ for all
$t \in \mathbb{N}$. -/
theorem IsInternallyPositive.nonneg {g : ℕ → ℝ} (hg : IsInternallyPositive g) (t : ℕ) :
    0 ≤ g t := by
  obtain ⟨n, S, hpos, rfl⟩ := hg.2
  obtain ⟨hA, hb, hc, hd⟩ := (isPositiveRealization_iff_entrywiseNonneg S).mp hpos
  cases t with
  | zero => simpa using hd
  | succ m =>
    rw [LinearStateSpace.impulseResponse_succ, dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ?_
    rw [Matrix.mulVec_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (entrywiseNonneg_pow hA m i j) (hb j)

/-- Every internally positive impulse response is externally positive ($\mathcal{P} \subseteq
\overline{\mathcal{P}}$). -/
theorem IsInternallyPositive.isExternallyPositive {g : ℕ → ℝ} (hg : IsInternallyPositive g) :
    IsExternallyPositive g :=
  (isExternallyPositive_iff_nonneg ⟨g, hg.mem_l1⟩).mpr hg.nonneg

/-! ### Concrete Two-Dimensional Positive and Non-Positive Witnesses -/

/-- Non-diagonal two-dimensional positive realization with upper-triangular state matrix
$A = \bigl(\begin{smallmatrix} 1/2 & 1/4 \\ 0 & 1/4 \end{smallmatrix}\bigr)$, $b = (0, 1)^\top$,
$c = (1, 0)^\top$, and $d = 0$, having $\ell^1(\mathbb{N})$ impulse response
$g_0 = 0$, $g_{t+1} = 2^{-t} - 4^{-t}$. -/
noncomputable def posWitnessFin2 : LinearStateSpace 2 where
  A := Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 4]]
  b := ![0, 1]
  c := ![1, 0]
  d := 0
  hn := by omega

/-- Non-positive two-dimensional realization with diagonal state matrix
$A = \bigl(\begin{smallmatrix} 1/2 & 0 \\ 0 & 1/4 \end{smallmatrix}\bigr)$, $b = (1, 1)^\top$,
$c = (1, -1)^\top$, and $d = 0$; although $c_1 = -1 < 0$ violates internal realization positivity,
its impulse response coincides identically with `posWitnessFin2.impulseResponse`. -/
noncomputable def nonposRealizationWitnessFin2 : LinearStateSpace 2 where
  A := Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 1 / 4]]
  b := ![1, 1]
  c := ![1, -1]
  d := 0
  hn := by omega

/-- Sign-changing two-dimensional nilpotent realization
$A = \bigl(\begin{smallmatrix} 0 & -1 \\ 0 & 0 \end{smallmatrix}\bigr)$, $b = (0, 1)^\top$,
$c = (1, 0)^\top$, and $d = 0$, whose impulse response satisfies $g_2 = -1 < 0$ and therefore
fails both external and internal positivity. -/
noncomputable def negImpulseWitnessFin2 : LinearStateSpace 2 where
  A := Matrix.of ![![(0 : ℝ), -1], ![0, 0]]
  b := ![0, 1]
  c := ![1, 0]
  d := 0
  hn := by omega

/-- `posWitnessFin2` is entrywise nonnegative and hence a positive realization. -/
theorem isPositiveRealization_posWitnessFin2 : IsPositiveRealization posWitnessFin2 := by
  rw [isPositiveRealization_iff_entrywiseNonneg]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, le_rfl⟩
  · fin_cases i <;> fin_cases j <;> norm_num [posWitnessFin2]
  · fin_cases i <;> norm_num [posWitnessFin2]
  · fin_cases i <;> norm_num [posWitnessFin2]

private theorem posWitnessFin2_pow_mulVec (t : ℕ) :
    (posWitnessFin2.A ^ t) *ᵥ posWitnessFin2.b =
      ![(1 / 2 : ℝ) ^ t - (1 / 4 : ℝ) ^ t, (1 / 4 : ℝ) ^ t] := by
  induction t with
  | zero => simp [posWitnessFin2]
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i
    · simp [posWitnessFin2, Matrix.mulVec_apply]
      ring
    · simp [posWitnessFin2, Matrix.mulVec_apply]
      ring

/-- Closed-form impulse response of `posWitnessFin2`: $g_0 = 0$ and
$g_{t+1} = 2^{-t} - 4^{-t}$ for all $t \in \mathbb{N}$. -/
theorem impulseResponse_posWitnessFin2_succ (t : ℕ) :
    posWitnessFin2.impulseResponse (t + 1) = (1 / 2 : ℝ) ^ t - (1 / 4 : ℝ) ^ t := by
  rw [LinearStateSpace.impulseResponse_succ, posWitnessFin2_pow_mulVec]
  simp [posWitnessFin2, dotProduct]

/-- The impulse response of `posWitnessFin2` belongs to $\ell^1(\mathbb{N})$. -/
theorem memℓp_impulseResponse_posWitnessFin2 : Memℓp posWitnessFin2.impulseResponse 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  rw [← summable_nat_add_iff 1]
  have h1 : Summable fun t : ℕ ↦ (1 / 2 : ℝ) ^ t :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable fun t : ℕ ↦ (1 / 4 : ℝ) ^ t :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) (h1.add h2)
  rw [impulseResponse_posWitnessFin2_succ]
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])

/-- `posWitnessFin2.impulseResponse` is internally positive (and hence externally positive). -/
theorem isInternallyPositive_posWitnessFin2 :
    IsInternallyPositive posWitnessFin2.impulseResponse :=
  ⟨memℓp_impulseResponse_posWitnessFin2, 2, posWitnessFin2,
    isPositiveRealization_posWitnessFin2, rfl⟩

/-- `nonposRealizationWitnessFin2` is not a positive realization: starting from the nonnegative
initial state $x_0 = (0, 1)^\top$ and zero input produces output $y_0 = -1 < 0$. -/
theorem not_isPositiveRealization_nonposRealizationWitnessFin2 :
    ¬ IsPositiveRealization nonposRealizationWitnessFin2 := by
  rw [isPositiveRealization_iff_entrywiseNonneg]
  rintro ⟨_, _, hc, _⟩
  have hc1 := hc 1
  norm_num [nonposRealizationWitnessFin2] at hc1

private theorem nonposRealizationWitnessFin2_pow_mulVec (t : ℕ) :
    (nonposRealizationWitnessFin2.A ^ t) *ᵥ nonposRealizationWitnessFin2.b =
      ![(1 / 2 : ℝ) ^ t, (1 / 4 : ℝ) ^ t] := by
  induction t with
  | zero => simp [nonposRealizationWitnessFin2]
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i
    · simp [nonposRealizationWitnessFin2, Matrix.mulVec_apply]
      ring
    · simp [nonposRealizationWitnessFin2, Matrix.mulVec_apply]
      ring

/-- Although `nonposRealizationWitnessFin2` is not a positive realization, its impulse response
equals `posWitnessFin2.impulseResponse` and is therefore internally positive. -/
theorem impulseResponse_nonposRealizationWitnessFin2_eq :
    nonposRealizationWitnessFin2.impulseResponse = posWitnessFin2.impulseResponse := by
  funext t
  cases t with
  | zero => simp [nonposRealizationWitnessFin2, posWitnessFin2]
  | succ t =>
    rw [LinearStateSpace.impulseResponse_succ, nonposRealizationWitnessFin2_pow_mulVec,
      impulseResponse_posWitnessFin2_succ]
    simp [nonposRealizationWitnessFin2, dotProduct]
    ring

/-- `negImpulseWitnessFin2` is neither a positive realization nor externally/internally positive,
witnessed by $g_2 = -1 < 0$. -/
theorem not_isPositiveRealization_negImpulseWitnessFin2 :
    ¬ IsPositiveRealization negImpulseWitnessFin2 := by
  rw [isPositiveRealization_iff_entrywiseNonneg]
  rintro ⟨hA, _, _, _⟩
  have hA01 : negImpulseWitnessFin2.A 0 1 = -1 := rfl
  linarith [hA 0 1]

/-- At lag $t = 2$, `negImpulseWitnessFin2.impulseResponse 2 = -1 < 0`. -/
theorem impulseResponse_negImpulseWitnessFin2_two :
    negImpulseWitnessFin2.impulseResponse 2 = -1 := by
  rw [LinearStateSpace.impulseResponse_succ, pow_one]
  simp [negImpulseWitnessFin2, dotProduct]

/-- `negImpulseWitnessFin2.impulseResponse` is not externally positive. -/
theorem not_isExternallyPositive_negImpulseWitnessFin2 :
    ¬ IsExternallyPositive negImpulseWitnessFin2.impulseResponse := by
  intro hext
  have h2 := hext.nonneg 2
  rw [impulseResponse_negImpulseWitnessFin2_two] at h2
  norm_num at h2

/-- `negImpulseWitnessFin2.impulseResponse` is not internally positive. -/
theorem not_isInternallyPositive_negImpulseWitnessFin2 :
    ¬ IsInternallyPositive negImpulseWitnessFin2.impulseResponse :=
  fun hint ↦ not_isExternallyPositive_negImpulseWitnessFin2 hint.isExternallyPositive

/-- Existence of concrete `Fin 2` positive and non-positive linear system witnesses:
1. `posWitnessFin2` is a positive realization whose impulse response is internally and externally
   positive with $g_2 = 1/4 > 0$;
2. `nonposRealizationWitnessFin2` is not a positive realization (`¬ IsPositiveRealization`), yet
   realizes the same internally positive impulse response;
3. `negImpulseWitnessFin2` is not a positive realization and its impulse response fails both
   external and internal positivity. -/
theorem exists_fin2_positive_and_nonpositive_witnesses :
    (IsPositiveRealization posWitnessFin2 ∧
      IsInternallyPositive posWitnessFin2.impulseResponse ∧
      IsExternallyPositive posWitnessFin2.impulseResponse ∧
      posWitnessFin2.impulseResponse 2 = 1 / 4) ∧
    (¬ IsPositiveRealization nonposRealizationWitnessFin2 ∧
      IsInternallyPositive nonposRealizationWitnessFin2.impulseResponse) ∧
    (¬ IsPositiveRealization negImpulseWitnessFin2 ∧
      ¬ IsExternallyPositive negImpulseWitnessFin2.impulseResponse ∧
      ¬ IsInternallyPositive negImpulseWitnessFin2.impulseResponse) := by
  exact ⟨⟨isPositiveRealization_posWitnessFin2, isInternallyPositive_posWitnessFin2,
      isInternallyPositive_posWitnessFin2.isExternallyPositive, by
        rw [impulseResponse_posWitnessFin2_succ]
        norm_num⟩,
    ⟨not_isPositiveRealization_nonposRealizationWitnessFin2, by
      rw [impulseResponse_nonposRealizationWitnessFin2_eq]
      exact isInternallyPositive_posWitnessFin2⟩,
    ⟨not_isPositiveRealization_negImpulseWitnessFin2,
      not_isExternallyPositive_negImpulseWitnessFin2,
      not_isInternallyPositive_negImpulseWitnessFin2⟩⟩

end PositiveSystem
