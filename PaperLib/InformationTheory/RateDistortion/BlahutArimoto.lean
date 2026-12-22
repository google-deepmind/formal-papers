module

public import PaperLib.InformationTheory.RateDistortion.Defs

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rate-Distortion Lagrangian and the Blahut–Arimoto Algorithm

Unconstrained Lagrangian relaxation of the discrete single-letter rate-distortion problem, the
two-variable Blahut–Arimoto variational functional $\mathcal{J}_\beta(p, W, q)$, the alternating
output-marginal update $q_W = p W$ and Gibbs tilted channel update
$W_q(y \mid x) \propto q(y) \exp(-\beta\, d(x, y))$, Csiszár–Tusnády Kullback–Leibler divergence
identities for both steps, monotone descent $\mathcal{L}_\beta(p, W_{k+1}) \le
\mathcal{L}_\beta(p, W_k)$ along the Blahut–Arimoto iteration, single-step stabilization at
$\beta = 0$, and an explicit binary symmetric channel iteration benchmark on `Fin 2`.

## Main declarations

- `InformationTheory.rdLagrangian`, `InformationTheory.rdLagrangian_def`,
  `InformationTheory.rdLagrangian_nonneg`, `InformationTheory.rdLagrangian_zero_beta`,
  `InformationTheory.rdLagrangian_pure`, `InformationTheory.rdLagrangian_lower_bound`,
  `InformationTheory.rdLagrangian_channelMix_le`,
  `InformationTheory.rateDistortion_expectedDistortion_add_mul_le_rdLagrangian`,
  `InformationTheory.rateDistortion_add_mul_expectedDistortion_le_rdLagrangian`,
  `InformationTheory.rateDistortion_add_mul_le_rdLagrangian_of_eq`,
  `InformationTheory.rdLagrangian_le_add_mul_of_mem_rdFeasibleChannels`.
- `InformationTheory.baObjective`, `InformationTheory.baObjective_def`,
  `InformationTheory.baObjective_eq_sum_discreteKLDiv`,
  `InformationTheory.baObjective_channelOutputPMF_eq_rdLagrangian`,
  `InformationTheory.baObjective_sub_rdLagrangian_eq_discreteKLDiv`,
  `InformationTheory.rdLagrangian_le_baObjective`.
- `InformationTheory.baMarginalStep`, `InformationTheory.baMarginalStep_def`,
  `InformationTheory.baMarginalStep_eq_channelOutputPMF`,
  `InformationTheory.baPartitionFn`, `InformationTheory.baPartitionFn_def`,
  `InformationTheory.baPartitionFn_pos`, `InformationTheory.baPartitionFn_ne_zero`,
  `InformationTheory.baPartitionFn_zero_beta`,
  `InformationTheory.baChannelStep`, `InformationTheory.baChannelStep_def`,
  `InformationTheory.toReal_baChannelStep_apply`,
  `InformationTheory.support_baChannelStep_eq_support`,
  `InformationTheory.support_channelOutputPMF_baChannelStep`,
  `InformationTheory.baChannelStep_zero_beta`,
  `InformationTheory.rdLagrangian_baChannelStep_zero_beta`.
- `InformationTheory.baObjective_baChannelStep_eq`,
  `InformationTheory.baObjective_sub_baObjective_baChannelStep_eq_sum_discreteKLDiv`,
  `InformationTheory.baObjective_baChannelStep_le`.
- `InformationTheory.blahutArimotoIter`, `InformationTheory.blahutArimotoIter_zero`,
  `InformationTheory.blahutArimotoIter_succ`,
  `InformationTheory.rdLagrangian_sub_baChannelStep_baMarginalStep_eq`,
  `InformationTheory.rdLagrangian_baChannelStep_baMarginalStep_le`,
  `InformationTheory.rdLagrangian_blahutArimotoIter_succ_le`,
  `InformationTheory.antitone_rdLagrangian_blahutArimotoIter`,
  `InformationTheory.rdLagrangian_blahutArimotoIter_le_zero`,
  `InformationTheory.blahutArimotoIter_zero_beta_succ`,
  `InformationTheory.rdLagrangian_blahutArimotoIter_zero_beta_succ`,
  `InformationTheory.blahutArimotoIter_fin2_step_one`.

## References

* Dilip Arumugam, Benjamin Van Roy, *Deciding What to Learn: A Rate-Distortion Approach*,
  arXiv:2101.06197 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Rate-distortion Lagrangian -/

section RateDistortionLagrangian

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Rate-distortion Lagrangian
$\mathcal{L}_\beta(p, W) = I_{\mathrm{nat}}(p, W) + \beta\, D(p, W, d)$
at inverse-temperature slope `β : ℝ` for source `p : PMF X`, distortion `d : X → Y → ℝ`, and
discrete test channel `W : DiscreteChannel X Y`. -/
def rdLagrangian (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (W : DiscreteChannel X Y) : ℝ :=
  channelMutualInfoNat p W + β * expectedDistortion p W d

/-- Definitional unfolding of `rdLagrangian`. -/
lemma rdLagrangian_def (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (W : DiscreteChannel X Y) :
    rdLagrangian p d β W = channelMutualInfoNat p W + β * expectedDistortion p W d := rfl

/-- Nonnegativity of `rdLagrangian p d β W` when `0 ≤ β` and `d` is pointwise nonnegative. -/
theorem rdLagrangian_nonneg (p : PMF X) {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {β : ℝ} (hβ : 0 ≤ β) (W : DiscreteChannel X Y) :
    0 ≤ rdLagrangian p d β W :=
  add_nonneg (channelMutualInfoNat_nonneg p W) (mul_nonneg hβ (expectedDistortion_nonneg p W hd))

/-- At slope `β = 0`, `rdLagrangian p d 0 W` reduces to `channelMutualInfoNat p W`. -/
@[simp]
theorem rdLagrangian_zero_beta (p : PMF X) (d : X → Y → ℝ) (W : DiscreteChannel X Y) :
    rdLagrangian p d 0 W = channelMutualInfoNat p W := by
  rw [rdLagrangian_def, zero_mul, add_zero]

/-- Rate-distortion Lagrangian under a Dirac source `PMF.pure x₀`. -/
theorem rdLagrangian_pure (x₀ : X) (d : X → Y → ℝ) (β : ℝ) (W : DiscreteChannel X Y) :
    rdLagrangian (PMF.pure x₀) d β W = β * ∑ y : Y, (W x₀ y).toReal * d x₀ y := by
  rw [rdLagrangian_def, channelMutualInfoNat_pure, expectedDistortion_pure, zero_add]

/-- Uniform lower bound `β * M ≤ rdLagrangian p d β W` when `0 ≤ β` and `M ≤ d x y` pointwise. -/
theorem rdLagrangian_lower_bound (p : PMF X) {d : X → Y → ℝ} {M : ℝ} (hd : ∀ x y, M ≤ d x y)
    {β : ℝ} (hβ : 0 ≤ β) (W : DiscreteChannel X Y) :
    β * M ≤ rdLagrangian p d β W := by
  have hdist : M ≤ expectedDistortion p W d := by
    calc M = (∑ x : X, (p x).toReal) * M := by rw [p.sum_toReal_eq_one, one_mul]
      _ = ∑ x : X, (p x).toReal * ((∑ y : Y, (W x y).toReal) * M) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [(W x).sum_toReal_eq_one, one_mul]
      _ = ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal * M :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ ≤ expectedDistortion p W d :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hd x y)
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  rw [rdLagrangian_def]
  linarith [channelMutualInfoNat_nonneg p W, mul_le_mul_of_nonneg_left hdist hβ]

/-- **Convexity of `rdLagrangian` in the test channel `W`**: for `a, b : ℝ≥0` with `a + b = 1`,
`rdLagrangian p d β (channelMix hab W₁ W₂) ≤ a * rdLagrangian p d β W₁ + b * rdLagrangian p d β W₂`.
-/
theorem rdLagrangian_channelMix_le {a b : ℝ≥0} (hab : a + b = 1) (p : PMF X)
    (d : X → Y → ℝ) (β : ℝ) (W₁ W₂ : DiscreteChannel X Y) :
    rdLagrangian p d β (channelMix hab W₁ W₂) ≤
      (a : ℝ) * rdLagrangian p d β W₁ + (b : ℝ) * rdLagrangian p d β W₂ := by
  rw [rdLagrangian_def, rdLagrangian_def, rdLagrangian_def, expectedDistortion_channelMix]
  have hmi := channelMutualInfoNat_channelMix_le hab p W₁ W₂
  linarith [show (a : ℝ) * (channelMutualInfoNat p W₁ + β * expectedDistortion p W₁ d) +
      (b : ℝ) * (channelMutualInfoNat p W₂ + β * expectedDistortion p W₂ d) =
    ((a : ℝ) * channelMutualInfoNat p W₁ + (b : ℝ) * channelMutualInfoNat p W₂) +
      β * ((a : ℝ) * expectedDistortion p W₁ d + (b : ℝ) * expectedDistortion p W₂ d) by ring]

/-- Unconditional Legendre–Fenchel lower bound relating `rateDistortion` and `rdLagrangian`:
`rateDistortion p d (expectedDistortion p W d) + β * expectedDistortion p W d ≤
rdLagrangian p d β W`. -/
theorem rateDistortion_expectedDistortion_add_mul_le_rdLagrangian (p : PMF X) (d : X → Y → ℝ)
    (β : ℝ) (W : DiscreteChannel X Y) :
    rateDistortion p d (expectedDistortion p W d) + β * expectedDistortion p W d ≤
      rdLagrangian p d β W := by
  have hfeas : W ∈ rdFeasibleChannels p d (expectedDistortion p W d) :=
    mem_rdFeasibleChannels_iff.mpr le_rfl
  rw [rdLagrangian_def]
  exact add_le_add_left (rateDistortion_le_of_mem_rdFeasibleChannels hfeas) _

/-- For any test channel `W` feasible at distortion `D`,
`rateDistortion p d D + β * expectedDistortion p W d ≤ rdLagrangian p d β W`. -/
theorem rateDistortion_add_mul_expectedDistortion_le_rdLagrangian (p : PMF X) (d : X → Y → ℝ)
    (β : ℝ) {D : ℝ} {W : DiscreteChannel X Y} (hW : expectedDistortion p W d ≤ D) :
    rateDistortion p d D + β * expectedDistortion p W d ≤ rdLagrangian p d β W := by
  have hfeas : W ∈ rdFeasibleChannels p d D := hW
  rw [rdLagrangian_def]
  exact add_le_add_left (rateDistortion_le_of_mem_rdFeasibleChannels hfeas) _

/-- When `expectedDistortion p W d = D`,
`rateDistortion p d D + β * D ≤ rdLagrangian p d β W`. -/
theorem rateDistortion_add_mul_le_rdLagrangian_of_eq (p : PMF X) (d : X → Y → ℝ)
    (β : ℝ) {D : ℝ} {W : DiscreteChannel X Y} (hW : expectedDistortion p W d = D) :
    rateDistortion p d D + β * D ≤ rdLagrangian p d β W := by
  rw [← hW]
  exact rateDistortion_expectedDistortion_add_mul_le_rdLagrangian p d β W

/-- When `0 ≤ β` and `W ∈ rdFeasibleChannels p d D`,
`rdLagrangian p d β W ≤ channelMutualInfoNat p W + β * D`. -/
theorem rdLagrangian_le_add_mul_of_mem_rdFeasibleChannels (p : PMF X) (d : X → Y → ℝ)
    {β D : ℝ} (hβ : 0 ≤ β) {W : DiscreteChannel X Y} (hW : W ∈ rdFeasibleChannels p d D) :
    rdLagrangian p d β W ≤ channelMutualInfoNat p W + β * D := by
  rw [rdLagrangian_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hW hβ) _

end RateDistortionLagrangian

/-! ### Two-variable Blahut–Arimoto objective and marginal projection -/

private lemma channelOutputPMF_ne_zero_of_mul_ne_zero {X Y : Type*}
    (p : PMF X) (W : DiscreteChannel X Y) (x : X) {y : Y}
    (h : (p x).toReal * (W x y).toReal ≠ 0) :
    channelOutputPMF p W y ≠ 0 := by
  have hpx : p x ≠ 0 := fun hp0 ↦ h (by simp [hp0])
  have hwy : W x y ≠ 0 := fun hw0 ↦ h (by simp [hw0])
  rw [channelOutputPMF_def, PMF.bind_apply, ne_eq, tsum_eq_zero_iff]
  push Not
  exact ⟨x, mul_ne_zero hpx hwy⟩

section BlahutArimotoObjective

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Two-variable Blahut–Arimoto variational functional
$\mathcal{J}_\beta(p, W, q) = \sum_{x, y} p(x) W(y \mid x) \log(W(y \mid x) / q(y))
+ \beta\, D(p, W, d)$ on test channels `W : DiscreteChannel X Y` and auxiliary output distributions
`q : PMF Y`. -/
def baObjective (p : PMF X) (d : X → Y → ℝ) (β : ℝ)
    (W : DiscreteChannel X Y) (q : PMF Y) : ℝ :=
  (∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal * Real.log ((W x y).toReal / (q y).toReal)) +
    β * expectedDistortion p W d

/-- Definitional unfolding of `baObjective`. -/
lemma baObjective_def (p : PMF X) (d : X → Y → ℝ) (β : ℝ)
    (W : DiscreteChannel X Y) (q : PMF Y) :
    baObjective p d β W q =
      (∑ x : X, ∑ y : Y,
        (p x).toReal * (W x y).toReal * Real.log ((W x y).toReal / (q y).toReal)) +
      β * expectedDistortion p W d := rfl

/-- Conditional Kullback–Leibler representation of `baObjective`:
$\mathcal{J}_\beta(p, W, q) = \sum_{x \in X} p(x)\, D_{\mathrm{KL}}(W(\cdot \mid x) \Vert q)
+ \beta\, D(p, W, d)$. -/
theorem baObjective_eq_sum_discreteKLDiv (p : PMF X) (d : X → Y → ℝ) (β : ℝ)
    (W : DiscreteChannel X Y) (q : PMF Y) :
    baObjective p d β W q =
      (∑ x : X, (p x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (q y).toReal)) +
      β * expectedDistortion p W d := by
  rw [baObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [discreteKLDiv_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Evaluating `baObjective` at the induced output marginal `channelOutputPMF p W` recovers
`rdLagrangian p d β W`. -/
@[simp, grind =]
theorem baObjective_channelOutputPMF_eq_rdLagrangian (p : PMF X) (d : X → Y → ℝ) (β : ℝ)
    (W : DiscreteChannel X Y) :
    baObjective p d β W (channelOutputPMF p W) = rdLagrangian p d β W := rfl

/-- **Csiszár–Tusnády marginal Pythagorean identity**: whenever `q` dominates `channelOutputPMF p W`
(`∀ y, channelOutputPMF p W y ≠ 0 → q y ≠ 0`),
$\mathcal{J}_\beta(p, W, q) - \mathcal{L}_\beta(p, W) = D_{\mathrm{KL}}(p W \Vert q)$. -/
theorem baObjective_sub_rdLagrangian_eq_discreteKLDiv (p : PMF X) (d : X → Y → ℝ) (β : ℝ)
    (W : DiscreteChannel X Y) (q : PMF Y)
    (hsupp : ∀ y, channelOutputPMF p W y ≠ 0 → q y ≠ 0) :
    baObjective p d β W q - rdLagrangian p d β W =
      discreteKLDiv (fun y ↦ (channelOutputPMF p W y).toReal) (fun y ↦ (q y).toReal) := by
  rw [baObjective_def, rdLagrangian_def, channelMutualInfoNat_def, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  have hinner : ∀ x : X,
      (∑ y : Y, (p x).toReal * (W x y).toReal * Real.log ((W x y).toReal / (q y).toReal)) -
        (∑ y : Y, (p x).toReal * (W x y).toReal *
          Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal)) =
      ∑ y : Y, (p x).toReal * (W x y).toReal *
        Real.log ((channelOutputPMF p W y).toReal / (q y).toReal) := fun x ↦ by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hpw : (p x).toReal * (W x y).toReal = 0
    · simp [hpw]
    · have hw_ne : (W x y).toReal ≠ 0 := right_ne_zero_of_mul hpw
      have hm_ne0 : channelOutputPMF p W y ≠ 0 := channelOutputPMF_ne_zero_of_mul_ne_zero p W x hpw
      have hq_ne0 : q y ≠ 0 := hsupp y hm_ne0
      have hm_ne : (channelOutputPMF p W y).toReal ≠ 0 :=
        (ENNReal.toReal_pos hm_ne0 ((channelOutputPMF p W).apply_ne_top y)).ne'
      have hq_ne : (q y).toReal ≠ 0 := (ENNReal.toReal_pos hq_ne0 (q.apply_ne_top y)).ne'
      rw [← mul_sub, Real.log_div hw_ne hq_ne, Real.log_div hw_ne hm_ne, Real.log_div hm_ne hq_ne]
      ring
  simp_rw [hinner]
  rw [Finset.sum_comm, discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, ← toReal_channelOutputPMF_apply]

/-- Marginal minimization inequality: whenever `∀ y, channelOutputPMF p W y ≠ 0 → q y ≠ 0`,
`rdLagrangian p d β W ≤ baObjective p d β W q`. -/
theorem rdLagrangian_le_baObjective (p : PMF X) (d : X → Y → ℝ) (β : ℝ)
    (W : DiscreteChannel X Y) (q : PMF Y)
    (hsupp : ∀ y, channelOutputPMF p W y ≠ 0 → q y ≠ 0) :
    rdLagrangian p d β W ≤ baObjective p d β W q := by
  have hdiff := baObjective_sub_rdLagrangian_eq_discreteKLDiv p d β W q hsupp
  have hkl : 0 ≤ discreteKLDiv
      (fun y ↦ (channelOutputPMF p W y).toReal) (fun y ↦ (q y).toReal) := by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (channelOutputPMF p W).sum_toReal_eq_one q.sum_toReal_eq_one fun y hqy ↦ ?_
    have hq0 : q y = 0 :=
      ((ENNReal.toReal_eq_zero_iff (q y)).1 hqy).resolve_right (q.apply_ne_top y)
    have hm0 : channelOutputPMF p W y = 0 := by
      by_contra hne
      exact hsupp y hne hq0
    simp [hm0]
  linarith

end BlahutArimotoObjective

/-! ### Blahut–Arimoto marginal and Gibbs tilted channel updates -/

section BlahutArimotoUpdates

variable {X Y : Type*}

private lemma toReal_ne_zero_iff_of_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    a.toReal ≠ 0 ↔ a ≠ 0 := by
  rw [ne_eq, ENNReal.toReal_eq_zero_iff]
  simp [ha]

/-- Blahut–Arimoto output marginal update $q_W = p W \in \mathrm{PMF}\,Y$ for source `p : PMF X`
and test channel `W : DiscreteChannel X Y`. -/
def baMarginalStep (p : PMF X) (W : DiscreteChannel X Y) : PMF Y :=
  channelOutputPMF p W

/-- Definitional unfolding of `baMarginalStep`. -/
lemma baMarginalStep_def (p : PMF X) (W : DiscreteChannel X Y) :
    baMarginalStep p W = channelOutputPMF p W := rfl

/-- `baMarginalStep p W` is equal to `channelOutputPMF p W`. -/
@[simp, grind =]
lemma baMarginalStep_eq_channelOutputPMF (p : PMF X) (W : DiscreteChannel X Y) :
    baMarginalStep p W = channelOutputPMF p W := rfl

/-- Tilted partition function $Z_\beta(q, x) = \sum_{y \in Y} q(y)\, \exp(-\beta\, d(x, y))$
for a finite reproduction alphabet `Y`. -/
def baPartitionFn [Fintype Y] (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) (x : X) : ℝ :=
  ∑ y : Y, (q y).toReal * Real.exp (-β * d x y)

/-- Definitional unfolding of `baPartitionFn`. -/
lemma baPartitionFn_def [Fintype Y] (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) (x : X) :
    baPartitionFn d β q x = ∑ y : Y, (q y).toReal * Real.exp (-β * d x y) := rfl

/-- Strict positivity of the Gibbs tilted partition function: `0 < baPartitionFn d β q x`. -/
theorem baPartitionFn_pos [Fintype Y] (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) (x : X) :
    0 < baPartitionFn d β q x := by
  have hsum1 : ∑ y : Y, (q y).toReal = 1 := q.sum_toReal_eq_one
  have hex : ∃ y₀ ∈ (Finset.univ : Finset Y), 0 < (q y₀).toReal := by
    by_contra hall
    push Not at hall
    have hle : ∑ y : Y, (q y).toReal ≤ 0 :=
      Finset.sum_nonpos fun y hy ↦ hall y hy
    linarith
  obtain ⟨y₀, hy₀, hqy₀⟩ := hex
  rw [baPartitionFn_def]
  refine lt_of_lt_of_le (mul_pos hqy₀ (Real.exp_pos (-β * d x y₀))) ?_
  exact Finset.single_le_sum (f := fun y ↦ (q y).toReal * Real.exp (-β * d x y))
    (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hy₀

/-- The Gibbs tilted partition function is nonzero: `baPartitionFn d β q x ≠ 0`. -/
theorem baPartitionFn_ne_zero [Fintype Y] (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) (x : X) :
    baPartitionFn d β q x ≠ 0 :=
  (baPartitionFn_pos d β q x).ne'

/-- At slope `β = 0`, the partition function equals `1`: `baPartitionFn d 0 q x = 1`. -/
@[simp]
theorem baPartitionFn_zero_beta [Fintype Y] (d : X → Y → ℝ) (q : PMF Y) (x : X) :
    baPartitionFn d 0 q x = 1 := by
  simp [baPartitionFn_def]

/-- Blahut–Arimoto Gibbs tilted channel update
$W_q(y \mid x) = q(y) \exp(-\beta\, d(x, y)) / Z_\beta(q, x)$ on a finite nonempty reproduction
alphabet `Y`. -/
noncomputable def baChannelStep [Fintype Y] (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) :
    DiscreteChannel X Y := fun x ↦
  PMF.ofFintype
    (fun y ↦ ENNReal.ofReal ((q y).toReal * Real.exp (-β * d x y) / baPartitionFn d β q x))
    (by
      have hZpos := baPartitionFn_pos d β q x
      have hnn : ∀ y : Y, 0 ≤ (q y).toReal * Real.exp (-β * d x y) / baPartitionFn d β q x :=
        fun y ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hZpos.le
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y, ← Finset.sum_div,
        ← baPartitionFn_def, div_self hZpos.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `baChannelStep`. -/
lemma baChannelStep_def [Fintype Y] (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) :
    baChannelStep d β q = fun x ↦
      PMF.ofFintype
        (fun y ↦ ENNReal.ofReal ((q y).toReal * Real.exp (-β * d x y) / baPartitionFn d β q x))
        (by
          have hZpos := baPartitionFn_pos d β q x
          have hnn : ∀ y : Y, 0 ≤ (q y).toReal * Real.exp (-β * d x y) / baPartitionFn d β q x :=
            fun y ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hZpos.le
          rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y, ← Finset.sum_div,
            ← baPartitionFn_def, div_self hZpos.ne', ENNReal.ofReal_one]) := rfl

/-- Real-valued pointwise transition probability of `baChannelStep d β q`:
`(baChannelStep d β q x y).toReal = (q y).toReal * Real.exp (-β * d x y) / baPartitionFn d β q x`.
-/
@[simp, grind =]
theorem toReal_baChannelStep_apply [Fintype Y] (d : X → Y → ℝ) (β : ℝ)
    (q : PMF Y) (x : X) (y : Y) :
    (baChannelStep d β q x y).toReal =
      (q y).toReal * Real.exp (-β * d x y) / baPartitionFn d β q x := by
  rw [baChannelStep_def, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      (baPartitionFn_pos d β q x).le)]

/-- Each conditional row `baChannelStep d β q x` has the exact same support as `q`. -/
@[simp]
theorem support_baChannelStep_eq_support [Fintype Y] (d : X → Y → ℝ) (β : ℝ)
    (q : PMF Y) (x : X) :
    (baChannelStep d β q x).support = q.support := by
  ext y
  rw [PMF.mem_support_iff, PMF.mem_support_iff,
    ← toReal_ne_zero_iff_of_ne_top ((baChannelStep d β q x).apply_ne_top y),
    ← toReal_ne_zero_iff_of_ne_top (q.apply_ne_top y),
    toReal_baChannelStep_apply, div_ne_zero_iff, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, (Real.exp_pos _).ne'⟩, baPartitionFn_ne_zero d β q x⟩⟩

/-- For any source `p : PMF X`, the output marginal
`channelOutputPMF p (baChannelStep d β q)` has the exact same support as `q`. -/
@[simp]
theorem support_channelOutputPMF_baChannelStep [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) :
    (channelOutputPMF p (baChannelStep d β q)).support = q.support := by
  ext y
  rw [channelOutputPMF_def, PMF.mem_support_bind_iff]
  simp only [support_baChannelStep_eq_support]
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨x₀, hx₀, hy⟩⟩

/-- At slope `β = 0`, the Gibbs tilted channel update collapses to the input-independent channel
`fun _ ↦ q`. -/
@[simp]
theorem baChannelStep_zero_beta [Fintype Y] (d : X → Y → ℝ) (q : PMF Y) :
    baChannelStep d 0 q = fun _ ↦ q := by
  ext x y
  rw [← ENNReal.toReal_eq_toReal_iff' ((baChannelStep d 0 q x).apply_ne_top y) (q.apply_ne_top y),
    toReal_baChannelStep_apply, baPartitionFn_zero_beta]
  simp

/-- At slope `β = 0`, the rate-distortion Lagrangian of `baChannelStep d 0 q` vanishes. -/
theorem rdLagrangian_baChannelStep_zero_beta [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (q : PMF Y) :
    rdLagrangian p d 0 (baChannelStep d 0 q) = 0 := by
  rw [rdLagrangian_zero_beta, baChannelStep_zero_beta, channelMutualInfoNat_def]
  have hout : channelOutputPMF p (fun _ : X ↦ q) = q := PMF.bind_const p q
  rw [hout]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hqy : (q y).toReal = 0
  · simp [hqy]
  · simp [div_self hqy]

end BlahutArimotoUpdates

/-! ### Csiszár–Tusnády channel minimization identity -/

section CsiszarTusnadyChannelStep

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Free-energy evaluation of `baObjective` at the Gibbs tilted channel `baChannelStep d β q`:
$\mathcal{J}_\beta(p, W_q, q) = -\sum_{x \in X} p(x) \log Z_\beta(q, x)$. -/
theorem baObjective_baChannelStep_eq (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) :
    baObjective p d β (baChannelStep d β q) q =
      -∑ x : X, (p x).toReal * Real.log (baPartitionFn d β q x) := by
  rw [baObjective_def, expectedDistortion_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hrow : ∀ x : X,
      (∑ y : Y, (p x).toReal * (baChannelStep d β q x y).toReal *
          Real.log ((baChannelStep d β q x y).toReal / (q y).toReal)) +
        β * (∑ y : Y, (p x).toReal * (baChannelStep d β q x y).toReal * d x y) =
      -((p x).toReal * Real.log (baPartitionFn d β q x)) := fun x ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hZpos := baPartitionFn_pos d β q x
    have hterm : ∀ y : Y,
        (p x).toReal * (baChannelStep d β q x y).toReal *
            Real.log ((baChannelStep d β q x y).toReal / (q y).toReal) +
          β * ((p x).toReal * (baChannelStep d β q x y).toReal * d x y) =
        (p x).toReal * (baChannelStep d β q x y).toReal *
          (-Real.log (baPartitionFn d β q x)) := fun y ↦ by
      by_cases hqy : (q y).toReal = 0
      · have hw0 : (baChannelStep d β q x y).toReal = 0 := by
          rw [toReal_baChannelStep_apply, hqy]; simp
        simp [hw0]
      · have hq_pos : 0 < (q y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqy)
        have hratio : (baChannelStep d β q x y).toReal / (q y).toReal =
            Real.exp (-β * d x y) / baPartitionFn d β q x := by
          rw [toReal_baChannelStep_apply]
          field_simp [hq_pos.ne', hZpos.ne']
        rw [hratio, Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
        ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Finset.mul_sum, (baChannelStep d β q x).sum_toReal_eq_one, mul_one]
    ring
  simp_rw [hrow, Finset.sum_neg_distrib]

/-- **Csiszár–Tusnády channel minimization identity**: whenever
`∀ x y, p x ≠ 0 → W x y ≠ 0 → q y ≠ 0`,
$\mathcal{J}_\beta(p, W, q) - \mathcal{J}_\beta(p, W_q, q) =
\sum_{x \in X} p(x)\, D_{\mathrm{KL}}(W(\cdot \mid x) \Vert W_q(\cdot \mid x))$. -/
theorem baObjective_sub_baObjective_baChannelStep_eq_sum_discreteKLDiv
    (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (W : DiscreteChannel X Y) (q : PMF Y)
    (hsupp : ∀ x y, p x ≠ 0 → W x y ≠ 0 → q y ≠ 0) :
    baObjective p d β W q - baObjective p d β (baChannelStep d β q) q =
      ∑ x : X, (p x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (baChannelStep d β q x y).toReal) := by
  rw [baObjective_baChannelStep_eq, baObjective_def, expectedDistortion_def,
    sub_neg_eq_add, add_assoc]
  have houter :
      (∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal * Real.log ((W x y).toReal / (q y).toReal)) +
        (β * (∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal * d x y) +
          ∑ x : X, (p x).toReal * Real.log (baPartitionFn d β q x)) =
      ∑ x : X,
        ((∑ y : Y, (p x).toReal * (W x y).toReal * Real.log ((W x y).toReal / (q y).toReal)) +
          β * (∑ y : Y, (p x).toReal * (W x y).toReal * d x y) +
          (p x).toReal * Real.log (baPartitionFn d β q x)) := by
    simp_rw [Finset.sum_add_distrib, Finset.mul_sum (a := β)]
    ring
  rw [houter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hZ_sum : (p x).toReal * Real.log (baPartitionFn d β q x) =
      ∑ y : Y, (p x).toReal * (W x y).toReal * Real.log (baPartitionFn d β q x) := by
    calc (p x).toReal * Real.log (baPartitionFn d β q x)
        = (p x).toReal * ((∑ y : Y, (W x y).toReal) * Real.log (baPartitionFn d β q x)) := by
            rw [(W x).sum_toReal_eq_one, one_mul]
      _ = ∑ y : Y, (p x).toReal * (W x y).toReal * Real.log (baPartitionFn d β q x) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hZ_sum, Finset.mul_sum (a := β), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, discreteKLDiv_eq_sum, Finset.mul_sum (a := (p x).toReal)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hpw : (p x).toReal * (W x y).toReal = 0
  · rcases mul_eq_zero.mp hpw with hp0 | hw0
    · simp [hp0]
    · simp [hw0]
  · have hpx0 : p x ≠ 0 := fun hp0 ↦ hpw (by simp [hp0])
    have hwy0 : W x y ≠ 0 := fun hw0 ↦ hpw (by simp [hw0])
    have hqy0 : q y ≠ 0 := hsupp x y hpx0 hwy0
    have hw_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hwy0 ((W x).apply_ne_top y)
    have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hqy0 (q.apply_ne_top y)
    have hZ_pos : 0 < baPartitionFn d β q x := baPartitionFn_pos d β q x
    have hnum_pos : 0 < (q y).toReal * Real.exp (-β * d x y) := mul_pos hq_pos (Real.exp_pos _)
    have hlog_id :
        Real.log ((W x y).toReal / (q y).toReal) + β * d x y +
            Real.log (baPartitionFn d β q x) =
          Real.log ((W x y).toReal / (baChannelStep d β q x y).toReal) := by
      rw [toReal_baChannelStep_apply, Real.log_div hw_pos.ne' hq_pos.ne',
        Real.log_div hw_pos.ne' (div_pos hnum_pos hZ_pos).ne',
        Real.log_div hnum_pos.ne' hZ_pos.ne',
        Real.log_mul hq_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    calc (p x).toReal * (W x y).toReal * Real.log ((W x y).toReal / (q y).toReal) +
          β * ((p x).toReal * (W x y).toReal * d x y) +
          (p x).toReal * (W x y).toReal * Real.log (baPartitionFn d β q x)
        = (p x).toReal * (W x y).toReal *
            (Real.log ((W x y).toReal / (q y).toReal) + β * d x y +
              Real.log (baPartitionFn d β q x)) := by ring
      _ = (p x).toReal *
            ((W x y).toReal * Real.log ((W x y).toReal / (baChannelStep d β q x y).toReal)) := by
          rw [hlog_id]; ring

/-- Gibbs tilted channel minimization inequality: whenever `∀ x y, p x ≠ 0 → W x y ≠ 0 → q y ≠ 0`,
`baObjective p d β (baChannelStep d β q) q ≤ baObjective p d β W q`. -/
theorem baObjective_baChannelStep_le (p : PMF X) (d : X → Y → ℝ) (β : ℝ)
    (W : DiscreteChannel X Y) (q : PMF Y)
    (hsupp : ∀ x y, p x ≠ 0 → W x y ≠ 0 → q y ≠ 0) :
    baObjective p d β (baChannelStep d β q) q ≤ baObjective p d β W q := by
  have hdiff := baObjective_sub_baObjective_baChannelStep_eq_sum_discreteKLDiv p d β W q hsupp
  have hsum_nn : 0 ≤ ∑ x : X, (p x).toReal *
      discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (baChannelStep d β q x y).toReal) := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    by_cases hpx : (p x).toReal = 0
    · simp [hpx]
    · have hpx0 : p x ≠ 0 := (toReal_ne_zero_iff_of_ne_top (p.apply_ne_top x)).1 hpx
      refine mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_nonneg
        (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
        (W x).sum_toReal_eq_one (baChannelStep d β q x).sum_toReal_eq_one fun y hwq0 ↦ ?_)
      have hwq_eq0 : baChannelStep d β q x y = 0 :=
        ((ENNReal.toReal_eq_zero_iff (baChannelStep d β q x y)).1 hwq0).resolve_right
          ((baChannelStep d β q x).apply_ne_top y)
      have hq_eq0 : q y = 0 := by
        by_contra hqy
        have hmem : y ∈ (baChannelStep d β q x).support := by
          rw [support_baChannelStep_eq_support]
          exact (q.mem_support_iff y).2 hqy
        exact hmem hwq_eq0
      have hw_eq0 : W x y = 0 := by
        by_contra hwy
        exact (hsupp x y hpx0 hwy) hq_eq0
      simp [hw_eq0]
  linarith

end CsiszarTusnadyChannelStep

/-! ### Blahut–Arimoto alternating sequence and monotone descent -/

section BlahutArimotoDescent

variable {X Y : Type*}

/-- Alternating Blahut–Arimoto test-channel iteration starting from `W₀ : DiscreteChannel X Y`:
$W_{k+1} = W_{p W_k}$ alternates the marginal step $q_k = p W_k$ and Gibbs tilted channel step
$W_{k+1} = W_{q_k}$. -/
noncomputable def blahutArimotoIter [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (β : ℝ)
    (W₀ : DiscreteChannel X Y) : ℕ → DiscreteChannel X Y
  | 0 => W₀
  | k + 1 => baChannelStep d β (baMarginalStep p (blahutArimotoIter p d β W₀ k))

/-- Initial channel of `blahutArimotoIter` is `W₀`. -/
@[simp]
theorem blahutArimotoIter_zero [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (W₀ : DiscreteChannel X Y) :
    blahutArimotoIter p d β W₀ 0 = W₀ := rfl

/-- Recursive step of `blahutArimotoIter` at `k + 1`. -/
@[simp]
theorem blahutArimotoIter_succ [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (W₀ : DiscreteChannel X Y)
    (k : ℕ) :
    blahutArimotoIter p d β W₀ (k + 1) =
      baChannelStep d β (baMarginalStep p (blahutArimotoIter p d β W₀ k)) := rfl

/-- **Exact single-step Kullback–Leibler gap identity**: for one full Blahut–Arimoto update
$W' = W_{p W}$,
$\mathcal{L}_\beta(p, W) - \mathcal{L}_\beta(p, W') =
D_{\mathrm{KL}}(p W' \Vert p W) + \sum_{x \in X} p(x)\, D_{\mathrm{KL}}(W(\cdot \mid x) \Vert
W'(\cdot \mid x))$. -/
theorem rdLagrangian_sub_baChannelStep_baMarginalStep_eq [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (W : DiscreteChannel X Y) :
    rdLagrangian p d β W - rdLagrangian p d β (baChannelStep d β (baMarginalStep p W)) =
      discreteKLDiv
          (fun y ↦ (channelOutputPMF p (baChannelStep d β (baMarginalStep p W)) y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal) +
        ∑ x : X, (p x).toReal *
          discreteKLDiv (fun y ↦ (W x y).toReal)
            (fun y ↦ (baChannelStep d β (baMarginalStep p W) x y).toReal) := by
  let qW := baMarginalStep p W
  let W' := baChannelStep d β qW
  have hsupp₁ : ∀ y, channelOutputPMF p W' y ≠ 0 → qW y ≠ 0 := by
    intro y hy
    have hmem : y ∈ (channelOutputPMF p W').support :=
      ((channelOutputPMF p W').mem_support_iff y).2 hy
    rw [support_channelOutputPMF_baChannelStep, PMF.mem_support_iff] at hmem
    exact hmem
  have hsupp₂ : ∀ x y, p x ≠ 0 → W x y ≠ 0 → qW y ≠ 0 := by
    intro x y hpx hwy
    refine channelOutputPMF_ne_zero_of_mul_ne_zero p W x ?_
    exact mul_ne_zero ((toReal_ne_zero_iff_of_ne_top (p.apply_ne_top x)).2 hpx)
      ((toReal_ne_zero_iff_of_ne_top ((W x).apply_ne_top y)).2 hwy)
  have hm := baObjective_sub_rdLagrangian_eq_discreteKLDiv p d β W' qW hsupp₁
  have hc := baObjective_sub_baObjective_baChannelStep_eq_sum_discreteKLDiv p d β W qW hsupp₂
  have hdiag : baObjective p d β W qW = rdLagrangian p d β W :=
    baObjective_channelOutputPMF_eq_rdLagrangian p d β W
  simp only [W', qW, baMarginalStep_eq_channelOutputPMF] at hm hc hdiag ⊢
  linarith

/-- One full Blahut–Arimoto update never increases the rate-distortion Lagrangian:
`rdLagrangian p d β (baChannelStep d β (baMarginalStep p W)) ≤ rdLagrangian p d β W`. -/
theorem rdLagrangian_baChannelStep_baMarginalStep_le [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (W : DiscreteChannel X Y) :
    rdLagrangian p d β (baChannelStep d β (baMarginalStep p W)) ≤ rdLagrangian p d β W := by
  let qW := baMarginalStep p W
  let W' := baChannelStep d β qW
  have hsupp₁ : ∀ y, channelOutputPMF p W' y ≠ 0 → qW y ≠ 0 := by
    intro y hy
    have hmem : y ∈ (channelOutputPMF p W').support :=
      ((channelOutputPMF p W').mem_support_iff y).2 hy
    rw [support_channelOutputPMF_baChannelStep, PMF.mem_support_iff] at hmem
    exact hmem
  have hsupp₂ : ∀ x y, p x ≠ 0 → W x y ≠ 0 → qW y ≠ 0 := by
    intro x y hpx hwy
    refine channelOutputPMF_ne_zero_of_mul_ne_zero p W x ?_
    exact mul_ne_zero ((toReal_ne_zero_iff_of_ne_top (p.apply_ne_top x)).2 hpx)
      ((toReal_ne_zero_iff_of_ne_top ((W x).apply_ne_top y)).2 hwy)
  calc rdLagrangian p d β W'
      ≤ baObjective p d β W' qW := rdLagrangian_le_baObjective p d β W' qW hsupp₁
    _ ≤ baObjective p d β W qW := baObjective_baChannelStep_le p d β W qW hsupp₂
    _ = rdLagrangian p d β W := baObjective_channelOutputPMF_eq_rdLagrangian p d β W

/-- **Single-step monotone descent of `blahutArimotoIter`**:
`rdLagrangian p d β (blahutArimotoIter p d β W₀ (k + 1)) ≤
rdLagrangian p d β (blahutArimotoIter p d β W₀ k)`. -/
theorem rdLagrangian_blahutArimotoIter_succ_le [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (W₀ : DiscreteChannel X Y) (k : ℕ) :
    rdLagrangian p d β (blahutArimotoIter p d β W₀ (k + 1)) ≤
      rdLagrangian p d β (blahutArimotoIter p d β W₀ k) :=
  rdLagrangian_baChannelStep_baMarginalStep_le p d β (blahutArimotoIter p d β W₀ k)

/-- **Monotone descent of the rate-distortion Lagrangian along `blahutArimotoIter`**:
the sequence `k ↦ rdLagrangian p d β (blahutArimotoIter p d β W₀ k)` is antitone. -/
theorem antitone_rdLagrangian_blahutArimotoIter [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (W₀ : DiscreteChannel X Y) :
    Antitone (fun k ↦ rdLagrangian p d β (blahutArimotoIter p d β W₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ rdLagrangian_blahutArimotoIter_succ_le p d β W₀ k

/-- Every Blahut–Arimoto iterate improves on or matches the initial Lagrangian
`rdLagrangian p d β W₀`. -/
theorem rdLagrangian_blahutArimotoIter_le_zero [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (W₀ : DiscreteChannel X Y) (k : ℕ) :
    rdLagrangian p d β (blahutArimotoIter p d β W₀ k) ≤ rdLagrangian p d β W₀ := by
  induction k with
  | zero => rw [blahutArimotoIter_zero]
  | succ k ih => exact (rdLagrangian_blahutArimotoIter_succ_le p d β W₀ k).trans ih

/-- **Single-step stabilization at `β = 0`**: for every initial channel `W₀` and every `k : ℕ`,
`blahutArimotoIter p d 0 W₀ (k + 1) = fun _ ↦ channelOutputPMF p W₀`. -/
theorem blahutArimotoIter_zero_beta_succ [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (W₀ : DiscreteChannel X Y) (k : ℕ) :
    blahutArimotoIter p d 0 W₀ (k + 1) = fun _ ↦ channelOutputPMF p W₀ := by
  induction k with
  | zero =>
    rw [blahutArimotoIter_succ, blahutArimotoIter_zero, baMarginalStep_eq_channelOutputPMF,
      baChannelStep_zero_beta]
  | succ k ih =>
    rw [blahutArimotoIter_succ, ih, baMarginalStep_eq_channelOutputPMF, channelOutputPMF_def,
      PMF.bind_const p (channelOutputPMF p W₀), baChannelStep_zero_beta]

/-- At `β = 0`, every positive iterate `k + 1` achieves the global minimum Lagrangian `0`. -/
theorem rdLagrangian_blahutArimotoIter_zero_beta_succ [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (W₀ : DiscreteChannel X Y) (k : ℕ) :
    rdLagrangian p d 0 (blahutArimotoIter p d 0 W₀ (k + 1)) = 0 := by
  rw [blahutArimotoIter_zero_beta_succ, rdLagrangian_zero_beta, channelMutualInfoNat_def]
  have hout : channelOutputPMF p (fun _ : X ↦ channelOutputPMF p W₀) = channelOutputPMF p W₀ :=
    PMF.bind_const p (channelOutputPMF p W₀)
  rw [hout]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hqy : (channelOutputPMF p W₀ y).toReal = 0
  · simp [hqy]
  · simp [div_self hqy]

/-- **Binary benchmark on `Fin 2`**: starting from the uniform binary source
`p = PMF.uniformFintype (Fin 2)`, Hamming distortion `hammingDistortion (Fin 2)`, inverse
temperature `β = Real.log 2`, and the noiseless identity channel `W₀ = fun x ↦ PMF.pure x`, one
Blahut–Arimoto iteration produces the binary symmetric channel with crossover probability `1 / 3`
and strictly decreases the rate-distortion Lagrangian. -/
theorem blahutArimotoIter_fin2_step_one :
    let p : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
    let d : Fin 2 → Fin 2 → ℝ := hammingDistortion (Fin 2)
    let W₀ : DiscreteChannel (Fin 2) (Fin 2) := fun x ↦ PMF.pure x
    let W₁ := blahutArimotoIter p d (Real.log 2) W₀ 1
    (∀ x y : Fin 2, (W₁ x y).toReal = if x = y then 2 / 3 else 1 / 3) ∧
      rdLagrangian p d (Real.log 2) W₁ < rdLagrangian p d (Real.log 2) W₀ := by
  intro p d W₀ W₁
  have hq₀ : baMarginalStep p W₀ = p := by
    rw [baMarginalStep_eq_channelOutputPMF, channelOutputPMF_def]
    exact PMF.bind_pure p
  have hp_apply : ∀ y : Fin 2, (p y).toReal = 1 / 2 := fun y ↦ by
    simp [p, PMF.uniformFintype_apply]
  have hexp1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hZ : ∀ x : Fin 2, baPartitionFn d (Real.log 2) p x = 3 / 4 := fun x ↦ by
    rw [baPartitionFn_def, Fin.sum_univ_two]
    fin_cases x <;> simp [d, hp_apply, hexp1] <;> norm_num
  have hW₁_entry : ∀ x y : Fin 2, (W₁ x y).toReal = if x = y then 2 / 3 else 1 / 3 := by
    intro x y
    change (baChannelStep d (Real.log 2) (baMarginalStep p W₀) x y).toReal = _
    rw [hq₀, toReal_baChannelStep_apply, hZ]
    fin_cases x <;> fin_cases y <;> simp [d, hp_apply, hexp1] <;> norm_num
  refine ⟨hW₁_entry, ?_⟩
  have hL₀ : rdLagrangian p d (Real.log 2) W₀ = Real.log 2 := by
    rw [rdLagrangian_def, channelMutualInfoNat_idChannel, expectedDistortion_idChannel,
      pmfShannonEntropyReal_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [d, hp_apply, Real.negMulLog]
    ring
  have hout₁ : ∀ y : Fin 2, (channelOutputPMF p W₁ y).toReal = 1 / 2 := fun y ↦ by
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_two]
    fin_cases y <;> simp [hp_apply, hW₁_entry] <;> norm_num
  have hL₁ : rdLagrangian p d (Real.log 2) W₁ =
      Real.log 2 - (2 / 3) * Real.log (3 / 2) - (1 / 3) * Real.log 3 + (1 / 3) * Real.log 2 := by
    rw [rdLagrangian_def, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
      expectedDistortion_def, pmfShannonEntropyReal_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Fin.isValue, hout₁, hp_apply, pmfShannonEntropyReal_def, Fin.sum_univ_two,
      hW₁_entry, d, hammingDistortion_self,
      hammingDistortion_of_ne (by decide : (0 : Fin 2) ≠ 1),
      hammingDistortion_of_ne (by decide : (1 : Fin 2) ≠ 0),
      ↓reduceIte, zero_ne_one, one_ne_zero]
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hlog23 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by
      rw [← inv_div (3 : ℝ) 2, Real.log_inv]
    have hlog13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
      rw [one_div, Real.log_inv]
    simp only [Real.negMulLog, hlog12, hlog23, hlog13]
    ring
  rw [hL₀, hL₁]
  have hpos1 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hgt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end BlahutArimotoDescent

end InformationTheory

end
