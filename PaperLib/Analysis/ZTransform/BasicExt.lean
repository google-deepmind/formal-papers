module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
public import Mathlib.Topology.Algebra.InfiniteSum.Group

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.Bornology
import Mathlib.Tactic.Abel

/-!
# Unilateral $\mathcal{Z}$-Transform and Exponentially Bounded Sequences

This module develops the unilateral $\mathcal{Z}$-transform on $\mathbb{N}$-indexed sequences
taking values in complete normed vector spaces and algebras over a nontrivially normed field,
together with exponential boundedness and causal discrete convolution.

## Main declarations

- `Analysis.IsExpBounded`, `Analysis.isExpBounded_iff`, `Analysis.IsExpBounded.const`,
  `Analysis.IsExpBounded.of_norm_le_mul_pow`, `Analysis.IsExpBounded.of_norm_le_mul`,
  `Analysis.IsExpBounded.smul`, `Analysis.IsExpBounded.add`, `Analysis.IsExpBounded.neg`,
  `Analysis.IsExpBounded.sub`, `Analysis.IsExpBounded.shift`, `Analysis.IsExpBounded.comp_bounded`,
  `Analysis.IsExpBounded.comp_continuousLinearMap`, `Analysis.IsExpBounded.of_norm_le_nat_add_pow`,
  `Analysis.IsExpBounded.choose_sub_one`:
  exponential boundedness and its closure properties.
- `Analysis.causalConv`, `Analysis.causalConv_def`, `Analysis.causalConv_eq_sum_antidiagonal`,
  `Analysis.causalConv_mul_eq_addRingConvolution`,
  `Analysis.causalConv_linearMap_eq_addConvolution`,
  `Analysis.causalConv_zero`, `Analysis.causalConv_single_left`, `Analysis.causalConv_single_right`,
  `Analysis.causalConv_delta_left`, `Analysis.causalConv_delta_right`,
  `Analysis.causalConv_add_left`, `Analysis.causalConv_add_right`,
  `Analysis.IsExpBounded.causalConv`, `Analysis.IsExpBounded.addRingConvolution`:
  general bilinear causal convolution on $\mathbb{N}$ and bridges to
  `DiscreteConvolution.addRingConvolution` and `DiscreteConvolution.addConvolution`.
- `Analysis.zTransform`, `Analysis.zTransform_def`, `Analysis.zTransform_zero`,
  `Analysis.summable_norm_zTransform`, `Analysis.summable_zTransform`, `Analysis.hasSum_zTransform`,
  `Analysis.norm_zTransform_le`, `Analysis.IsExpBounded.eventually_summable_norm`,
  `Analysis.tendsto_zPow_smul_sub_sum_zTransform`, `Analysis.eq_of_frequently_zTransform_eq`,
  `Analysis.eq_of_zTransform_eq_on_norm_gt`, `Analysis.eq_of_zTransform_eq_on_gt`:
  convergence outside the exponential growth radius and uniqueness from large-$z$ behavior.
- `Analysis.zTransform_add`, `Analysis.zTransform_neg`, `Analysis.zTransform_smul`,
  `Analysis.zTransform_linear`, `Analysis.zTransform_continuousLinearMap`,
  `Analysis.zTransform_mul_left`, `Analysis.zTransform_mul_right`, `Analysis.zTransform_single`,
  `Analysis.zTransform_const`, `Analysis.zTransform_one`, `Analysis.zTransform_choose_sub_one`,
  `Analysis.zTransform_shift`, `Analysis.zTransform_int_sub`, `Analysis.zTransform_causalConv`,
  `Analysis.zTransform_causalConv_mul`, `Analysis.zTransform_addRingConvolution`:
  linearity, continuous linear map commutation, Kronecker delta, step, shifted binomial powers
  for $l \ge 1$, forward and delay shifts, and the causal convolution theorem.

## References

* Nazim I. Mahmudov, *Explicit solution of second-order delayed discrete equations*,
  arXiv:2502.19814 (2025) (source licensed under CC0 1.0).
-/

public section

namespace Analysis

open scoped BigOperators Topology DiscreteConvolution

open Bornology Filter Finset

section ExpBounded

variable {E F 𝕜 : Type*}

/-- A sequence `f : ℕ → E` in a seminormed additive commutative group is exponentially bounded if
there exist `b₁ > 0` and `b₂ > 0` such that `‖f t‖ ≤ b₁ * b₂ ^ t` for all `t : ℕ`. -/
@[expose]
def IsExpBounded [SeminormedAddCommGroup E] (f : ℕ → E) : Prop :=
  ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t

/-- Definitional unfolding of `Analysis.IsExpBounded`. -/
theorem isExpBounded_iff [SeminormedAddCommGroup E] {f : ℕ → E} :
    IsExpBounded f ↔ ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t :=
  Iff.rfl

/-- Constant sequences are exponentially bounded. -/
theorem IsExpBounded.const [SeminormedAddCommGroup E] (c : E) :
    IsExpBounded (fun _ : ℕ ↦ c) := by
  refine ⟨‖c‖ + 1, by positivity, 1, one_pos, fun t ↦ ?_⟩
  rw [one_pow, mul_one]
  linarith

/-- Any sequence bounded in norm by `C * r ^ t` with `C ≥ 0` and `r ≥ 0` is exponentially bounded.
-/
theorem IsExpBounded.of_norm_le_mul_pow [SeminormedAddCommGroup E] {f : ℕ → E} {C r : ℝ}
    (_hC : 0 ≤ C) (_hr : 0 ≤ r) (hf : ∀ t : ℕ, ‖f t‖ ≤ C * r ^ t) :
    IsExpBounded f := by
  refine ⟨max C 1, by positivity, max r 1, by positivity, fun t ↦ ?_⟩
  calc
    ‖f t‖ ≤ C * r ^ t := hf t
    _ ≤ max C 1 * (max r 1) ^ t := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_left _ _

/-- Exponential boundedness is preserved under scalar-bounded domination `‖f t‖ ≤ C * ‖g t‖`. -/
theorem IsExpBounded.of_norm_le_mul [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f : ℕ → E} {g : ℕ → F} (hg : IsExpBounded g) {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ t : ℕ, ‖f t‖ ≤ C * ‖g t‖) : IsExpBounded f := by
  rcases hg with ⟨b₁, hb₁, b₂, hb₂, hgb⟩
  refine ⟨C * b₁ + 1, by positivity, b₂, hb₂, fun t ↦ ?_⟩
  have hpow_nonneg : 0 ≤ b₂ ^ t := pow_nonneg hb₂.le t
  calc
    ‖f t‖ ≤ C * ‖g t‖ := hfg t
    _ ≤ C * (b₁ * b₂ ^ t) := by gcongr; exact hgb t
    _ = (C * b₁) * b₂ ^ t := by ring
    _ ≤ (C * b₁ + 1) * b₂ ^ t := by gcongr; linarith

/-- Scalar multiples of exponentially bounded sequences in a normed vector space are exponentially
bounded. -/
theorem IsExpBounded.smul [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (a : 𝕜) {f : ℕ → E} (hf : IsExpBounded f) : IsExpBounded (fun t ↦ a • f t) :=
  hf.of_norm_le_mul (norm_nonneg a) fun t ↦ by rw [norm_smul]

/-- Sums of exponentially bounded sequences are exponentially bounded. -/
theorem IsExpBounded.add [SeminormedAddCommGroup E] {f g : ℕ → E}
    (hf : IsExpBounded f) (hg : IsExpBounded g) : IsExpBounded (fun t ↦ f t + g t) := by
  rcases hf with ⟨a₁, ha₁, a₂, ha₂, hfa⟩
  rcases hg with ⟨b₁, hb₁, b₂, hb₂, hgb⟩
  refine ⟨a₁ + b₁, add_pos ha₁ hb₁, max a₂ b₂, lt_of_lt_of_le ha₂ (le_max_left _ _), fun t ↦ ?_⟩
  have ha : a₂ ^ t ≤ (max a₂ b₂) ^ t := pow_le_pow_left₀ ha₂.le (le_max_left _ _) t
  have hb : b₂ ^ t ≤ (max a₂ b₂) ^ t := pow_le_pow_left₀ hb₂.le (le_max_right _ _) t
  calc
    ‖f t + g t‖ ≤ ‖f t‖ + ‖g t‖ := norm_add_le _ _
    _ ≤ a₁ * a₂ ^ t + b₁ * b₂ ^ t := add_le_add (hfa t) (hgb t)
    _ ≤ a₁ * (max a₂ b₂) ^ t + b₁ * (max a₂ b₂) ^ t := by gcongr
    _ = (a₁ + b₁) * (max a₂ b₂) ^ t := by ring

/-- Negations of exponentially bounded sequences are exponentially bounded. -/
theorem IsExpBounded.neg [SeminormedAddCommGroup E] {f : ℕ → E} (hf : IsExpBounded f) :
    IsExpBounded (fun t ↦ -f t) :=
  hf.of_norm_le_mul zero_le_one fun t ↦ by simp

/-- Differences of exponentially bounded sequences are exponentially bounded. -/
theorem IsExpBounded.sub [SeminormedAddCommGroup E] {f g : ℕ → E}
    (hf : IsExpBounded f) (hg : IsExpBounded g) : IsExpBounded (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Forward shifts of exponentially bounded sequences are exponentially bounded. -/
theorem IsExpBounded.shift [SeminormedAddCommGroup E] {f : ℕ → E}
    (hf : IsExpBounded f) (n : ℕ) : IsExpBounded (fun t ↦ f (t + n)) := by
  rcases hf with ⟨b₁, hb₁, b₂, hb₂, hfb⟩
  refine ⟨b₁ * b₂ ^ n, mul_pos hb₁ (pow_pos hb₂ n), b₂, hb₂, fun t ↦ ?_⟩
  calc
    ‖f (t + n)‖ ≤ b₁ * b₂ ^ (t + n) := hfb (t + n)
    _ = (b₁ * b₂ ^ n) * b₂ ^ t := by rw [pow_add]; ring

/-- Images of exponentially bounded sequences under norm-bounded maps are exponentially bounded. -/
theorem IsExpBounded.comp_bounded [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {T : E → F} {C : ℝ} (hC : 0 ≤ C) (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    {f : ℕ → E} (hf : IsExpBounded f) : IsExpBounded (fun t ↦ T (f t)) :=
  hf.of_norm_le_mul hC fun t ↦ hT (f t)

/-- Images of exponentially bounded sequences under continuous linear maps are exponentially
bounded. -/
theorem IsExpBounded.comp_continuousLinearMap [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) {f : ℕ → E} (hf : IsExpBounded f) : IsExpBounded (fun t ↦ T (f t)) :=
  hf.comp_bounded (norm_nonneg T) fun x ↦ T.le_opNorm x

private lemma natCast_add_one_le_two_pow (t : ℕ) : ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    calc
      ((t + 1 + 1 : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (2 : ℝ) ^ t + 1 := add_le_add ih le_rfl
      _ ≤ (2 : ℝ) ^ t + (2 : ℝ) ^ t := add_le_add le_rfl hone
      _ = (2 : ℝ) ^ (t + 1) := by ring

/-- Any sequence whose norms are bounded by a power `((t + 1) : ℝ) ^ k` is exponentially bounded. -/
theorem IsExpBounded.of_norm_le_nat_add_pow [SeminormedAddCommGroup E] {f : ℕ → E}
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hf : ∀ t : ℕ, ‖f t‖ ≤ C * ((t + 1 : ℕ) : ℝ) ^ k) :
    IsExpBounded f := by
  refine IsExpBounded.of_norm_le_mul_pow hC (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) fun t ↦ ?_
  calc
    ‖f t‖ ≤ C * ((t + 1 : ℕ) : ℝ) ^ k := hf t
    _ ≤ C * ((2 : ℝ) ^ t) ^ k := by gcongr; exact natCast_add_one_le_two_pow t
    _ = C * ((2 : ℝ) ^ k) ^ t := by rw [← pow_mul, mul_comm t k, pow_mul]

/-- The shifted binomial sequence `t ↦ if l ≤ t then ((t - 1).choose (l - 1) : ℝ) else 0`
is exponentially bounded for all `l : ℕ`. -/
theorem IsExpBounded.choose_sub_one (l : ℕ) :
    IsExpBounded (fun t : ℕ ↦ if l ≤ t then ((Nat.choose (t - 1) (l - 1) : ℕ) : ℝ) else 0) := by
  refine ⟨1, one_pos, 2, by norm_num, fun t ↦ ?_⟩
  rw [one_mul, Real.norm_eq_abs]
  dsimp only
  split_ifs with hlt
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      ((Nat.choose (t - 1) (l - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t - 1) := by
        exact_mod_cast Nat.choose_le_two_pow (t - 1) (l - 1)
      _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) (Nat.sub_le t 1)
  · simp [pow_nonneg]

end ExpBounded

section CausalConv

/-- Causal discrete convolution of `f : ℕ → E` and `g : ℕ → F` along a bilinear or binary
pairing `m : E → F → G`:
`causalConv m f g t = ∑ j ∈ Finset.range (t + 1), m (f j) (g (t - j))`. -/
@[expose]
def causalConv {E F G : Type*} [AddCommMonoid G] (m : E → F → G) (f : ℕ → E) (g : ℕ → F)
    (t : ℕ) : G :=
  ∑ j ∈ Finset.range (t + 1), m (f j) (g (t - j))

/-- Definitional unfolding of `Analysis.causalConv`. -/
theorem causalConv_def {E F G : Type*} [AddCommMonoid G] (m : E → F → G) (f : ℕ → E) (g : ℕ → F)
    (t : ℕ) :
    causalConv m f g t = ∑ j ∈ Finset.range (t + 1), m (f j) (g (t - j)) :=
  rfl

/-- Antidiagonal representation of `Analysis.causalConv`. -/
theorem causalConv_eq_sum_antidiagonal {E F G : Type*} [AddCommMonoid G] (m : E → F → G)
    (f : ℕ → E) (g : ℕ → F) (t : ℕ) :
    causalConv m f g t = ∑ ij ∈ Finset.antidiagonal t, m (f ij.1) (g ij.2) := by
  rw [causalConv_def, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ m (f x) (g y))]

/-- Equivalence between `Analysis.causalConv (· * ·)` and Mathlib's
`DiscreteConvolution.addRingConvolution` (`f ⋆ᵣ₊ g`). -/
theorem causalConv_mul_eq_addRingConvolution {R : Type*}
    [NonUnitalNonAssocSemiring R] [TopologicalSpace R] (f g : ℕ → R) :
    causalConv (· * ·) f g = f ⋆ᵣ₊ g := by
  funext t
  rw [causalConv_eq_sum_antidiagonal,
    DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal]

/-- Equivalence between `Analysis.causalConv` along a bilinear map `L` and Mathlib's
`DiscreteConvolution.addConvolution` (`f ⋆₊[L] g`). -/
theorem causalConv_linearMap_eq_addConvolution {S E F G : Type*} [CommSemiring S]
    [AddCommMonoid E] [AddCommMonoid F] [AddCommMonoid G] [TopologicalSpace G]
    [Module S E] [Module S F] [Module S G] (L : E →ₗ[S] F →ₗ[S] G)
    (f : ℕ → E) (g : ℕ → F) :
    causalConv (fun x y ↦ L x y) f g = f ⋆₊[L] g := by
  funext t
  rw [causalConv_eq_sum_antidiagonal,
    DiscreteConvolution.addConvolution_eq_sum_antidiagonal]

/-- Evaluation of `Analysis.causalConv` at `t = 0`. -/
@[simp, grind =] theorem causalConv_zero {E F G : Type*} [AddCommMonoid G] (m : E → F → G)
    (f : ℕ → E) (g : ℕ → F) :
    causalConv m f g 0 = m (f 0) (g 0) := by
  simp [causalConv_def]

/-- Causal convolution of a delta impulse at `k` with `g` shifts `g` by `k` (returning `0` below
`k`). -/
theorem causalConv_single_left {E F G : Type*} [AddCommMonoid G] [Zero E] (m : E → F → G)
    (hm0 : ∀ y, m 0 y = 0) (c : E) (k : ℕ) (g : ℕ → F) (t : ℕ) :
    causalConv m (fun j ↦ if j = k then c else 0) g t = if k ≤ t then m c (g (t - k)) else 0 := by
  rw [causalConv_def]
  split_ifs with hkt
  · have hmem : k ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkt)
    rw [Finset.sum_eq_single_of_mem k hmem]
    · simp
    · intro j _ hjk
      simp [hjk, hm0]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : j ≠ k := by omega
    simp [hjk, hm0]

/-- Causal convolution with a delta impulse at `k` on the right shifts `f` by `k`. -/
theorem causalConv_single_right {E F G : Type*} [AddCommMonoid G] [Zero F] (m : E → F → G)
    (hm0 : ∀ x, m x 0 = 0) (f : ℕ → E) (c : F) (k : ℕ) (t : ℕ) :
    causalConv m f (fun j ↦ if j = k then c else 0) t = if k ≤ t then m (f (t - k)) c else 0 := by
  rw [causalConv_def]
  split_ifs with hkt
  · have hmem : t - k ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem (t - k) hmem]
    · have hsub : t - (t - k) = k := by omega
      simp [hsub]
    · intro j hj hne
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne' : t - j ≠ k := by omega
      simp [hne', hm0]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : t - j ≠ k := by omega
    simp [hne, hm0]

/-- Left unit impulse `t ↦ if t = 0 then (1 : R) else 0` under causal convolution in a semiring. -/
@[simp, grind =] theorem causalConv_delta_left {R : Type*} [Semiring R] (f : ℕ → R) (t : ℕ) :
    causalConv (· * ·) (fun j ↦ if j = 0 then (1 : R) else 0) f t = f t := by
  rw [causalConv_single_left (· * ·) (fun y ↦ zero_mul y)]
  simp

/-- Right unit impulse `t ↦ if t = 0 then (1 : R) else 0` under causal convolution in a semiring. -/
@[simp, grind =] theorem causalConv_delta_right {R : Type*} [Semiring R] (f : ℕ → R) (t : ℕ) :
    causalConv (· * ·) f (fun j ↦ if j = 0 then (1 : R) else 0) t = f t := by
  rw [causalConv_single_right (· * ·) (fun x ↦ mul_zero x)]
  simp

/-- Left additivity of causal convolution when `m` is left-additive. -/
theorem causalConv_add_left {E F G : Type*} [AddCommMonoid G] (m : E → F → G) [Add E]
    (hm_add : ∀ x₁ x₂ y, m (x₁ + x₂) y = m x₁ y + m x₂ y) (f₁ f₂ : ℕ → E) (g : ℕ → F) (t : ℕ) :
    causalConv m (f₁ + f₂) g t = causalConv m f₁ g t + causalConv m f₂ g t := by
  simp only [causalConv_def, Pi.add_apply, hm_add, Finset.sum_add_distrib]

/-- Right additivity of causal convolution when `m` is right-additive. -/
theorem causalConv_add_right {E F G : Type*} [AddCommMonoid G] (m : E → F → G) [Add F]
    (hm_add : ∀ x y₁ y₂, m x (y₁ + y₂) = m x y₁ + m x y₂) (f : ℕ → E) (g₁ g₂ : ℕ → F) (t : ℕ) :
    causalConv m f (g₁ + g₂) t = causalConv m f g₁ t + causalConv m f g₂ t := by
  simp only [causalConv_def, Pi.add_apply, hm_add, Finset.sum_add_distrib]

/-- Exponential boundedness of causal convolution under a norm-bounded bilinear pairing
`‖m x y‖ ≤ C * ‖x‖ * ‖y‖`. -/
theorem IsExpBounded.causalConv {E F G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] (m : E → F → G) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ x y, ‖m x y‖ ≤ C * ‖x‖ * ‖y‖) {f : ℕ → E} {g : ℕ → F}
    (hf : IsExpBounded f) (hg : IsExpBounded g) :
    IsExpBounded (causalConv m f g) := by
  rcases hf with ⟨a₁, ha₁, a₂, ha₂, hfa⟩
  rcases hg with ⟨b₁, hb₁, b₂, hb₂, hgb⟩
  let r : ℝ := max (max a₂ b₂) 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr1
  have ha2r : a₂ ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hb2r : b₂ ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hconv_le : ∀ t : ℕ,
      ‖Analysis.causalConv m f g t‖ ≤ (C * a₁ * b₁) * ((t + 1 : ℕ) : ℝ) * r ^ t := by
    intro t
    calc
      ‖Analysis.causalConv m f g t‖
          ≤ ∑ j ∈ Finset.range (t + 1), ‖m (f j) (g (t - j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (t + 1), C * ‖f j‖ * ‖g (t - j)‖ :=
        Finset.sum_le_sum fun j _ ↦ hm _ _
      _ ≤ ∑ j ∈ Finset.range (t + 1), C * (a₁ * a₂ ^ j) * (b₁ * b₂ ^ (t - j)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hfj : ‖f j‖ ≤ a₁ * a₂ ^ j := hfa j
        have hgj : ‖g (t - j)‖ ≤ b₁ * b₂ ^ (t - j) := hgb (t - j)
        have hCa : 0 ≤ C * ‖f j‖ := mul_nonneg hC (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_left hgj hCa).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfj hC) (by positivity))
      _ ≤ ∑ j ∈ Finset.range (t + 1), (C * a₁ * b₁) * r ^ t := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : a₂ ^ j ≤ r ^ j := pow_le_pow_left₀ ha₂.le ha2r j
        have h2 : b₂ ^ (t - j) ≤ r ^ (t - j) := pow_le_pow_left₀ hb₂.le hb2r (t - j)
        have hmul_pow : r ^ j * r ^ (t - j) = r ^ t := by
          rw [← pow_add, Nat.add_sub_of_le hjt]
        calc
          C * (a₁ * a₂ ^ j) * (b₁ * b₂ ^ (t - j))
              = (C * a₁ * b₁) * (a₂ ^ j * b₂ ^ (t - j)) := by ring
          _ ≤ (C * a₁ * b₁) * (r ^ j * r ^ (t - j)) := by gcongr
          _ = (C * a₁ * b₁) * r ^ t := by rw [hmul_pow]
      _ = (C * a₁ * b₁) * ((t + 1 : ℕ) : ℝ) * r ^ t := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
  refine IsExpBounded.of_norm_le_mul_pow (C := C * a₁ * b₁) (by positivity)
    (by positivity : 0 ≤ 2 * r) fun t ↦ ?_
  calc
    ‖Analysis.causalConv m f g t‖ ≤ (C * a₁ * b₁) * ((t + 1 : ℕ) : ℝ) * r ^ t := hconv_le t
    _ ≤ (C * a₁ * b₁) * (2 : ℝ) ^ t * r ^ t := by
      gcongr
      exact natCast_add_one_le_two_pow t
    _ = (C * a₁ * b₁) * (2 * r) ^ t := by rw [mul_pow]; ring

/-- Exponential boundedness of ring causal convolution `f ⋆ᵣ₊ g`. -/
theorem IsExpBounded.addRingConvolution {R : Type*} [NormedRing R]
    {f g : ℕ → R} (hf : IsExpBounded f) (hg : IsExpBounded g) :
    IsExpBounded (f ⋆ᵣ₊ g) := by
  rw [← causalConv_mul_eq_addRingConvolution]
  exact hf.causalConv (· * ·) zero_le_one
    (fun x y ↦ by simpa only [one_mul] using norm_mul_le x y) hg

end CausalConv

section ZTransformDef

variable {𝕜 E : Type*}

/-- The unilateral $\mathcal{Z}$-transform of a sequence `f : ℕ → E` at `z : 𝕜`, defined as
`∑' t : ℕ, (z ^ t)⁻¹ • f t`. -/
@[expose]
noncomputable def zTransform [DivisionMonoid 𝕜] [SMul 𝕜 E] [AddCommMonoid E] [TopologicalSpace E]
    (f : ℕ → E) (z : 𝕜) : E :=
  ∑' t : ℕ, (z ^ t)⁻¹ • f t

/-- Definitional unfolding of `Analysis.zTransform`. -/
theorem zTransform_def [DivisionMonoid 𝕜] [SMul 𝕜 E] [AddCommMonoid E] [TopologicalSpace E]
    (f : ℕ → E) (z : 𝕜) :
    zTransform f z = ∑' t : ℕ, (z ^ t)⁻¹ • f t :=
  rfl

/-- The $\mathcal{Z}$-transform of the zero sequence is identically zero. -/
@[simp, grind =] theorem zTransform_zero [DivisionRing 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (z : 𝕜) :
    zTransform (0 : ℕ → E) z = 0 := by
  simp [zTransform_def]

end ZTransformDef

section ConvergenceAndUniqueness

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_zPow_inv_smul_le {f : ℕ → E} {b₁ b₂ : ℝ} (_hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t) {z : 𝕜} (hz : b₂ < ‖z‖) (t : ℕ) :
    ‖(z ^ t)⁻¹ • f t‖ ≤ b₁ * (b₂ / ‖z‖) ^ t := by
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hb₂ hz
  rw [norm_smul, norm_inv, norm_pow, ← div_eq_inv_mul, div_pow, mul_div_assoc']
  exact div_le_div_of_nonneg_right (hf t) (pow_nonneg hzpos.le t)

/-- Under the exponential bound `‖f t‖ ≤ b₁ * b₂ ^ t`, the terms `(z ^ t)⁻¹ • f t` are norm-summable
whenever `b₂ < ‖z‖`. -/
theorem summable_norm_zTransform {f : ℕ → E} {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t) {z : 𝕜} (hz : b₂ < ‖z‖) :
    Summable fun t : ℕ ↦ ‖(z ^ t)⁻¹ • f t‖ := by
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hb₂ hz
  have hlt : b₂ / ‖z‖ < 1 := (div_lt_one hzpos).mpr hz
  have hgeom : Summable fun t : ℕ ↦ b₁ * (b₂ / ‖z‖) ^ t :=
    (summable_geometric_of_lt_one (div_nonneg hb₂ hzpos.le) hlt).mul_left b₁
  exact Summable.of_nonneg_of_le (fun t ↦ norm_nonneg _)
    (norm_zPow_inv_smul_le hb₁ hb₂ hf hz) hgeom

/-- Under the exponential bound `‖f t‖ ≤ b₁ * b₂ ^ t` in a complete normed vector space, the
$\mathcal{Z}$-transform series is summable for all `‖z‖ > b₂`. -/
theorem summable_zTransform [CompleteSpace E] {f : ℕ → E} {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t) {z : 𝕜} (hz : b₂ < ‖z‖) :
    Summable fun t : ℕ ↦ (z ^ t)⁻¹ • f t :=
  (summable_norm_zTransform hb₁ hb₂ hf hz).of_norm

/-- `HasSum` witness for `Analysis.zTransform f z` when `‖f t‖ ≤ b₁ * b₂ ^ t` and `b₂ < ‖z‖`. -/
theorem hasSum_zTransform [CompleteSpace E] {f : ℕ → E} {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t) {z : 𝕜} (hz : b₂ < ‖z‖) :
    HasSum (fun t : ℕ ↦ (z ^ t)⁻¹ • f t) (zTransform f z) :=
  (summable_zTransform hb₁ hb₂ hf hz).hasSum

/-- Norm upper bound for `Analysis.zTransform`:
`‖zTransform f z‖ ≤ b₁ * ‖z‖ / (‖z‖ - b₂)` for `‖f t‖ ≤ b₁ * b₂ ^ t` and `b₂ < ‖z‖`. -/
theorem norm_zTransform_le {f : ℕ → E} {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t) {z : 𝕜} (hz : b₂ < ‖z‖) :
    ‖zTransform f z‖ ≤ b₁ * ‖z‖ / (‖z‖ - b₂) := by
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hb₂ hz
  have hsub : 0 < ‖z‖ - b₂ := sub_pos.mpr hz
  have hlt : b₂ / ‖z‖ < 1 := (div_lt_one hzpos).mpr hz
  have hgeom : HasSum (fun t : ℕ ↦ b₁ * (b₂ / ‖z‖) ^ t) (b₁ * (1 - b₂ / ‖z‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (div_nonneg hb₂ hzpos.le) hlt).mul_left b₁
  have hnorm_sum := summable_norm_zTransform (E := E) hb₁ hb₂ hf hz
  have hle_tsum : ‖zTransform f z‖ ≤ ∑' t : ℕ, ‖(z ^ t)⁻¹ • f t‖ :=
    norm_tsum_le_tsum_norm hnorm_sum
  have htsum_le : (∑' t : ℕ, ‖(z ^ t)⁻¹ • f t‖) ≤ b₁ * (1 - b₂ / ‖z‖)⁻¹ := by
    rw [← hgeom.tsum_eq]
    exact hnorm_sum.tsum_le_tsum (norm_zPow_inv_smul_le hb₁ hb₂ hf hz) hgeom.summable
  have hsimp : b₁ * (1 - b₂ / ‖z‖)⁻¹ = b₁ * ‖z‖ / (‖z‖ - b₂) := by
    have h1 : 1 - b₂ / ‖z‖ = (‖z‖ - b₂) / ‖z‖ := by field_simp [hzpos.ne']
    rw [h1, inv_div]
    ring
  exact (hle_tsum.trans htsum_le).trans_eq hsimp

/-- If `f` is exponentially bounded, then `zTransform f` is norm-summable for all sufficiently large
`‖z‖` along `cobounded 𝕜`. -/
theorem IsExpBounded.eventually_summable_norm {f : ℕ → E} (hf : IsExpBounded f) :
    ∀ᶠ z : 𝕜 in cobounded 𝕜, Summable fun t : ℕ ↦ ‖(z ^ t)⁻¹ • f t‖ := by
  rcases hf with ⟨b₁, hb₁, b₂, hb₂, hfb⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop b₂)] with z hz
  exact summable_norm_zTransform hb₁.le hb₂.le hfb hz

/-- Asymptotic tail recovery of the `N`-th coefficient `f N`:
`z ^ N • (zTransform f z - ∑ t ∈ Finset.range N, (z ^ t)⁻¹ • f t) → f N` along `cobounded 𝕜`. -/
theorem tendsto_zPow_smul_sub_sum_zTransform [CompleteSpace E] {f : ℕ → E} (hf : IsExpBounded f)
    (N : ℕ) :
    Tendsto (fun z : 𝕜 ↦ z ^ N • (zTransform f z - ∑ t ∈ Finset.range N, (z ^ t)⁻¹ • f t))
      (cobounded 𝕜) (𝓝 (f N)) := by
  rcases hf with ⟨b₁, hb₁, b₂, hb₂, hfb⟩
  have hshift_bound : ∀ t : ℕ, ‖f (t + (N + 1))‖ ≤ (b₁ * b₂ ^ (N + 1)) * b₂ ^ t := fun t ↦ by
    calc
      ‖f (t + (N + 1))‖ ≤ b₁ * b₂ ^ (t + (N + 1)) := hfb (t + (N + 1))
      _ = (b₁ * b₂ ^ (N + 1)) * b₂ ^ t := by rw [pow_add]; ring
  let tailFun : 𝕜 → E := fun z ↦
    z⁻¹ • zTransform (fun t ↦ f (t + (N + 1))) z
  have htail_zero : Tendsto tailFun (cobounded 𝕜) (𝓝 (0 : E)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_ev : ∀ᶠ z : 𝕜 in cobounded 𝕜,
        ‖tailFun z‖ ≤ (b₁ * b₂ ^ (N + 1)) / (‖z‖ - b₂) := by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop b₂)] with z hz
      have hzpos : 0 < ‖z‖ := lt_trans hb₂ hz
      have hsub : 0 < ‖z‖ - b₂ := sub_pos.mpr hz
      have hz_bound := norm_zTransform_le (by positivity) hb₂.le hshift_bound hz
      calc
        ‖tailFun z‖ = ‖z‖⁻¹ * ‖zTransform (fun t ↦ f (t + (N + 1))) z‖ := by
          simp [tailFun, norm_smul]
        _ ≤ ‖z‖⁻¹ * ((b₁ * b₂ ^ (N + 1)) * ‖z‖ / (‖z‖ - b₂)) := by gcongr
        _ = (b₁ * b₂ ^ (N + 1)) / (‖z‖ - b₂) := by field_simp [hzpos.ne']
    have hdiv_zero : Tendsto (fun z : 𝕜 ↦ (b₁ * b₂ ^ (N + 1)) / (‖z‖ - b₂))
        (cobounded 𝕜) (𝓝 (0 : ℝ)) := by
      refine Tendsto.const_div_atTop ?_ (b₁ * b₂ ^ (N + 1))
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right (cobounded 𝕜) (-b₂) tendsto_norm_cobounded_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_ev
  have heq_ev : ∀ᶠ z : 𝕜 in cobounded 𝕜,
      z ^ N • (zTransform f z - ∑ t ∈ Finset.range N, (z ^ t)⁻¹ • f t) = f N + tailFun z := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop b₂)] with z hz
    have hzpos : 0 < ‖z‖ := lt_trans hb₂ hz
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp hzpos.ne'
    have hsum := summable_zTransform hb₁.le hb₂.le hfb hz
    have hsplit : zTransform f z =
        (∑ t ∈ Finset.range (N + 1), (z ^ t)⁻¹ • f t) +
          ∑' t : ℕ, (z ^ (t + (N + 1)))⁻¹ • f (t + (N + 1)) := by
      rw [zTransform_def, ← hsum.sum_add_tsum_nat_add (N + 1)]
    have htail_eq : (∑' t : ℕ, (z ^ (t + (N + 1)))⁻¹ • f (t + (N + 1))) =
        (z ^ (N + 1))⁻¹ • zTransform (fun t ↦ f (t + (N + 1))) z := by
      rw [zTransform_def, ← tsum_const_smul'' (z ^ (N + 1))⁻¹]
      refine tsum_congr fun t ↦ ?_
      rw [smul_smul, pow_add, mul_inv_rev, mul_comm (z ^ (N + 1))⁻¹ (z ^ t)⁻¹]
    rw [hsplit, htail_eq, Finset.sum_range_succ, add_assoc]
    have hsub_cancel : (∑ t ∈ Finset.range N, (z ^ t)⁻¹ • f t) +
        ((z ^ N)⁻¹ • f N + (z ^ (N + 1))⁻¹ • zTransform (fun t ↦ f (t + (N + 1))) z) -
          (∑ t ∈ Finset.range N, (z ^ t)⁻¹ • f t) =
        (z ^ N)⁻¹ • f N + (z ^ (N + 1))⁻¹ • zTransform (fun t ↦ f (t + (N + 1))) z := by
      abel
    rw [hsub_cancel, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero N hzne), one_smul,
      smul_smul, pow_succ', mul_inv_rev, ← mul_assoc (z ^ N),
      mul_inv_cancel₀ (pow_ne_zero N hzne), one_mul]
  have hadd : Tendsto (fun z : 𝕜 ↦ f N + tailFun z) (cobounded 𝕜) (𝓝 (f N + 0)) :=
    tendsto_const_nhds.add htail_zero
  rw [add_zero] at hadd
  exact hadd.congr' (EventuallyEq.symm heq_ev)

/-- **Uniqueness of the unilateral $\mathcal{Z}$-transform**: if two exponentially bounded sequences
`f, g : ℕ → E` have equal $\mathcal{Z}$-transforms frequently along `cobounded 𝕜`, then `f = g`. -/
theorem eq_of_frequently_zTransform_eq [CompleteSpace E] {f g : ℕ → E}
    (hf : IsExpBounded f) (hg : IsExpBounded g)
    (heq : ∃ᶠ z : 𝕜 in cobounded 𝕜, zTransform f z = zTransform g z) :
    f = g := by
  funext N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hsum_eq : ∀ᶠ z : 𝕜 in cobounded 𝕜,
        ∑ t ∈ Finset.range N, (z ^ t)⁻¹ • f t = ∑ t ∈ Finset.range N, (z ^ t)⁻¹ • g t :=
      Eventually.of_forall fun z ↦ Finset.sum_congr rfl fun t ht ↦ by
        rw [ih t (Finset.mem_range.mp ht)]
    have hfreq : ∃ᶠ z : 𝕜 in cobounded 𝕜,
        z ^ N • (zTransform f z - ∑ t ∈ Finset.range N, (z ^ t)⁻¹ • f t) =
          z ^ N • (zTransform g z - ∑ t ∈ Finset.range N, (z ^ t)⁻¹ • g t) := by
      refine (heq.and_eventually hsum_eq).mono fun z ⟨h1, h2⟩ ↦ ?_
      rw [h1, h2]
    have ht1 := tendsto_zPow_smul_sub_sum_zTransform (𝕜 := 𝕜) hf N
    have ht2 := tendsto_zPow_smul_sub_sum_zTransform (𝕜 := 𝕜) hg N
    exact tendsto_nhds_unique_of_frequently_eq ht1 ht2 hfreq

/-- Specialization of uniqueness to functions agreeing on `{z : 𝕜 | R < ‖z‖}`. -/
theorem eq_of_zTransform_eq_on_norm_gt [CompleteSpace E] {f g : ℕ → E}
    (hf : IsExpBounded f) (hg : IsExpBounded g) (R : ℝ)
    (heq : ∀ z : 𝕜, R < ‖z‖ → zTransform f z = zTransform g z) :
    f = g :=
  eq_of_frequently_zTransform_eq hf hg
    ((tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)).frequently.mono heq)

end ConvergenceAndUniqueness

/-- Real-variable uniqueness: if `f, g : ℕ → E` are exponentially bounded in a complete normed
`ℝ`-vector space and their $\mathcal{Z}$-transforms agree for all real `z > R`, then `f = g`. -/
theorem eq_of_zTransform_eq_on_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℕ → E} (hf : IsExpBounded f) (hg : IsExpBounded g) (R : ℝ)
    (heq : ∀ z : ℝ, R < z → zTransform f z = zTransform g z) :
    f = g := by
  refine eq_of_frequently_zTransform_eq (𝕜 := ℝ) hf hg ?_
  have hat : Tendsto (fun z : ℝ ↦ z) atTop (cobounded ℝ) := IsOrderBornology.atTop_le_cobounded
  exact ((eventually_gt_atTop R).frequently.filter_mono hat).mono heq

section Calculus

variable {𝕜 E F G R : Type*}

/-- Additivity of `Analysis.zTransform` for exponentially bounded sequences beyond the maximum
growth radius. -/
theorem zTransform_add [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {f₁ f₂ : ℕ → E} {b₁ c₁ b₂ c₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁) (hf₁ : ∀ t : ℕ, ‖f₁ t‖ ≤ b₁ * c₁ ^ t)
    (hb₂ : 0 ≤ b₂) (hc₂ : 0 ≤ c₂) (hf₂ : ∀ t : ℕ, ‖f₂ t‖ ≤ b₂ * c₂ ^ t)
    {z : 𝕜} (hz₁ : c₁ < ‖z‖) (hz₂ : c₂ < ‖z‖) :
    zTransform (fun t ↦ f₁ t + f₂ t) z = zTransform f₁ z + zTransform f₂ z := by
  have hs₁ := summable_zTransform hb₁ hc₁ hf₁ hz₁
  have hs₂ := summable_zTransform hb₂ hc₂ hf₂ hz₂
  simp only [zTransform_def, smul_add]
  exact hs₁.tsum_add hs₂

/-- Negation of `Analysis.zTransform`. -/
theorem zTransform_neg [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] (f : ℕ → E) (z : 𝕜) :
    zTransform (fun t ↦ -f t) z = -zTransform f z := by
  simp only [zTransform_def, smul_neg, tsum_neg]

/-- Scalar homogeneity of `Analysis.zTransform` for a commuting scalar (in a commutative
nontrivially normed field). -/
theorem zTransform_smul [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (a : 𝕜) {f : ℕ → E} {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t) {z : 𝕜} (hz : b₂ < ‖z‖) :
    zTransform (fun t ↦ a • f t) z = a • zTransform f z := by
  have hs := summable_zTransform hb₁ hb₂ hf hz
  simp only [zTransform_def, smul_comm _ a]
  exact hs.tsum_const_smul a

/-- General linear combination law for `Analysis.zTransform` (Lemma 2, item 1). -/
theorem zTransform_linear [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (a b : 𝕜) {f₁ f₂ : ℕ → E} {b₁ c₁ b₂ c₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁) (hf₁ : ∀ t : ℕ, ‖f₁ t‖ ≤ b₁ * c₁ ^ t)
    (hb₂ : 0 ≤ b₂) (hc₂ : 0 ≤ c₂) (hf₂ : ∀ t : ℕ, ‖f₂ t‖ ≤ b₂ * c₂ ^ t)
    {z : 𝕜} (hz₁ : c₁ < ‖z‖) (hz₂ : c₂ < ‖z‖) :
    zTransform (fun t ↦ a • f₁ t + b • f₂ t) z = a • zTransform f₁ z + b • zTransform f₂ z := by
  have hf₁' : ∀ t : ℕ, ‖a • f₁ t‖ ≤ (‖a‖ * b₁) * c₁ ^ t := fun t ↦ by
    rw [norm_smul]
    calc
      ‖a‖ * ‖f₁ t‖ ≤ ‖a‖ * (b₁ * c₁ ^ t) := by gcongr; exact hf₁ t
      _ = (‖a‖ * b₁) * c₁ ^ t := by ring
  have hf₂' : ∀ t : ℕ, ‖b • f₂ t‖ ≤ (‖b‖ * b₂) * c₂ ^ t := fun t ↦ by
    rw [norm_smul]
    calc
      ‖b‖ * ‖f₂ t‖ ≤ ‖b‖ * (b₂ * c₂ ^ t) := by gcongr; exact hf₂ t
      _ = (‖b‖ * b₂) * c₂ ^ t := by ring
  rw [zTransform_add (by positivity) hc₁ hf₁' (by positivity) hc₂ hf₂' hz₁ hz₂,
    zTransform_smul a hb₁ hc₁ hf₁ hz₁, zTransform_smul b hb₂ hc₂ hf₂ hz₂]

/-- Commutation of `Analysis.zTransform` with a continuous linear map `T : E →L[𝕜] F`. -/
theorem zTransform_continuousLinearMap [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) {f : ℕ → E} {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t) {z : 𝕜} (hz : b₂ < ‖z‖) :
    zTransform (fun t ↦ T (f t)) z = T (zTransform f z) := by
  have hs := summable_zTransform hb₁ hb₂ hf hz
  rw [zTransform_def, zTransform_def, T.map_tsum hs]
  refine tsum_congr fun t ↦ ?_
  rw [T.map_smul]

/-- Left multiplication by a matrix or ring element commutes with `Analysis.zTransform`. -/
theorem zTransform_mul_left [NontriviallyNormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
    [CompleteSpace R] (A : R) {f : ℕ → R} {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t) {z : 𝕜} (hz : b₂ < ‖z‖) :
    zTransform (fun t ↦ A * f t) z = A * zTransform f z :=
  zTransform_continuousLinearMap (ContinuousLinearMap.mul 𝕜 R A) hb₁ hb₂ hf hz

/-- Right multiplication by a matrix or ring element commutes with `Analysis.zTransform`. -/
theorem zTransform_mul_right [NontriviallyNormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
    [CompleteSpace R] (f : ℕ → R) (A : R) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t) {z : 𝕜} (hz : b₂ < ‖z‖) :
    zTransform (fun t ↦ f t * A) z = zTransform f z * A :=
  zTransform_continuousLinearMap ((ContinuousLinearMap.mul 𝕜 R).flip A) hb₁ hb₂ hf hz

/-- $\mathcal{Z}$-transform of a Kronecker delta impulse at `l : ℕ` (Lemma 2, item 2). -/
theorem zTransform_single [DivisionRing 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (l : ℕ) (c : E) (z : 𝕜) :
    zTransform (fun t ↦ if t = l then c else 0) z = (z ^ l)⁻¹ • c := by
  rw [zTransform_def, tsum_eq_single l]
  · simp
  · intro t ht
    simp [ht]

/-- $\mathcal{Z}$-transform of the constant unit step sequence `t ↦ c` for `1 < ‖z‖` (Lemma 2,
item 4). -/
theorem zTransform_const [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (c : E) {z : 𝕜} (hz : 1 < ‖z‖) :
    zTransform (fun _ : ℕ ↦ c) z = (z / (z - 1)) • c := by
  have hzpos : 0 < ‖z‖ := lt_trans zero_lt_one hz
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp hzpos.ne'
  have hzsub : z - 1 ≠ 0 :=
    sub_ne_zero.mpr (by intro h; rw [h, norm_one] at hz; exact lt_irrefl 1 hz)
  have hinv_norm : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hgeom : HasSum (fun t : ℕ ↦ z⁻¹ ^ t) (1 - z⁻¹)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hinv_norm
  have hsmul := hgeom.smul_const c
  have heq : (fun t : ℕ ↦ (z ^ t)⁻¹ • c) = fun t : ℕ ↦ z⁻¹ ^ t • c := by
    funext t; rw [inv_pow]
  rw [zTransform_def, heq, hsmul.tsum_eq]
  congr 1
  field_simp [hzne, hzsub]

/-- Specialization of `Analysis.zTransform_const` to the scalar step sequence `t ↦ (1 : 𝕜)`. -/
theorem zTransform_one [NontriviallyNormedField 𝕜] {z : 𝕜} (hz : 1 < ‖z‖) :
    zTransform (fun _ : ℕ ↦ (1 : 𝕜)) z = z / (z - 1) := by
  rw [zTransform_const (1 : 𝕜) hz, smul_eq_mul, mul_one]

/-- $\mathcal{Z}$-transform of the shifted binomial sequence
`t ↦ if l ≤ t then ((t - 1).choose (l - 1) : 𝕜) else 0` for `l ≥ 1` and `1 < ‖z‖`
(Lemma 2, item 5, repaired to `1 ≤ l`). -/
theorem zTransform_choose_sub_one [NontriviallyNormedField 𝕜] {l : ℕ}
    (hl : 1 ≤ l) {z : 𝕜} (hz : 1 < ‖z‖) :
    zTransform (fun t : ℕ ↦ if l ≤ t then ((Nat.choose (t - 1) (l - 1) : ℕ) : 𝕜) else 0) z =
      (z - 1)⁻¹ ^ l := by
  have hzpos : 0 < ‖z‖ := lt_trans zero_lt_one hz
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp hzpos.ne'
  have hzsub : z - 1 ≠ 0 :=
    sub_ne_zero.mpr (by intro h; rw [h, norm_one] at hz; exact lt_irrefl 1 hz)
  have hinv_norm : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hgeom := hasSum_choose_mul_geometric_of_norm_lt_one (l - 1) hinv_norm
  have hsum_shifted : HasSum (fun n : ℕ ↦ (z⁻¹ ^ l) * ((Nat.choose (n + (l - 1)) (l - 1) : ℕ) *
      z⁻¹ ^ n)) (z⁻¹ ^ l * (1 / (1 - z⁻¹) ^ (l - 1 + 1))) :=
    hgeom.mul_left (z⁻¹ ^ l)
  have hval : z⁻¹ ^ l * (1 / (1 - z⁻¹) ^ (l - 1 + 1)) = (z - 1)⁻¹ ^ l := by
    rw [Nat.sub_add_cancel hl]
    calc
      z⁻¹ ^ l * (1 / (1 - z⁻¹) ^ l) = z⁻¹ ^ l * (1 - z⁻¹)⁻¹ ^ l := by
        rw [one_div, inv_pow, inv_pow]
      _ = (z⁻¹ * (1 - z⁻¹)⁻¹) ^ l := by rw [← mul_pow]
      _ = (z - 1)⁻¹ ^ l := by
        congr 1
        field_simp [hzne, hzsub]
  rw [hval] at hsum_shifted
  have hmain : HasSum (fun t : ℕ ↦ (z ^ t)⁻¹ •
      (if l ≤ t then ((Nat.choose (t - 1) (l - 1) : ℕ) : 𝕜) else 0)) ((z - 1)⁻¹ ^ l) := by
    rw [← hasSum_nat_add_iff' l]
    · convert hsum_shifted using 1
      · funext n
        have hlt : l ≤ n + l := Nat.le_add_left l n
        have hsub1 : n + l - 1 = n + (l - 1) := by omega
        simp only [hlt, ↓reduceIte, hsub1, smul_eq_mul, pow_add, mul_inv_rev, inv_pow]
        ring
      · rw [sub_eq_self]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hlt : ¬ l ≤ i := not_le.mpr (Finset.mem_range.mp hi)
        simp [hlt]
  exact hmain.tsum_eq

/-- Forward shift rule for `Analysis.zTransform` (Lemma 2, item 6):
`zTransform (fun t ↦ f (t + n)) z = z ^ n • zTransform f z -
  ∑ j ∈ Finset.range n, z ^ (n - j) • f j`. -/
theorem zTransform_shift [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {f : ℕ → E} {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * b₂ ^ t) (n : ℕ) {z : 𝕜} (hz : b₂ < ‖z‖) :
    zTransform (fun t ↦ f (t + n)) z =
      z ^ n • zTransform f z - ∑ j ∈ Finset.range n, z ^ (n - j) • f j := by
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hb₂ hz
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp hzpos.ne'
  have hs := summable_zTransform hb₁ hb₂ hf hz
  have hsplit : zTransform f z =
      (∑ j ∈ Finset.range n, (z ^ j)⁻¹ • f j) +
        ∑' t : ℕ, (z ^ (t + n))⁻¹ • f (t + n) := by
    rw [zTransform_def, ← hs.sum_add_tsum_nat_add n]
  have hshift : (∑' t : ℕ, (z ^ (t + n))⁻¹ • f (t + n)) =
      (z ^ n)⁻¹ • zTransform (fun t ↦ f (t + n)) z := by
    have hsf : Summable fun t : ℕ ↦ (z ^ t)⁻¹ • f (t + n) := by
      refine summable_zTransform (b₁ := b₁ * b₂ ^ n) (by positivity) hb₂ (fun t ↦ ?_) hz
      calc
        ‖f (t + n)‖ ≤ b₁ * b₂ ^ (t + n) := hf (t + n)
        _ = (b₁ * b₂ ^ n) * b₂ ^ t := by rw [pow_add]; ring
    rw [zTransform_def, ← hsf.tsum_const_smul (z ^ n)⁻¹]
    refine tsum_congr fun t ↦ ?_
    rw [smul_smul, pow_add, mul_inv_rev, mul_comm (z ^ n)⁻¹ (z ^ t)⁻¹]
  have hsmul_f : z ^ n • zTransform f z =
      (∑ j ∈ Finset.range n, z ^ (n - j) • f j) + zTransform (fun t ↦ f (t + n)) z := by
    calc
      z ^ n • zTransform f z =
          z ^ n • ((∑ j ∈ Finset.range n, (z ^ j)⁻¹ • f j) +
            (z ^ n)⁻¹ • zTransform (fun t ↦ f (t + n)) z) := by rw [hsplit, hshift]
      _ = (∑ j ∈ Finset.range n, z ^ n • ((z ^ j)⁻¹ • f j)) +
            (z ^ n * (z ^ n)⁻¹) • zTransform (fun t ↦ f (t + n)) z := by
          rw [smul_add, Finset.smul_sum, smul_smul]
      _ = (∑ j ∈ Finset.range n, z ^ (n - j) • f j) + zTransform (fun t ↦ f (t + n)) z := by
          rw [mul_inv_cancel₀ (pow_ne_zero n hzne), one_smul]
          refine congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ ?_)
          have hjn : j ≤ n := (Finset.mem_range.mp hj).le
          rw [smul_smul, ← pow_sub₀ _ hzne hjn]
  rw [hsmul_f, add_sub_cancel_left]

/-- Delay shift rule for a two-sided sequence `y : ℤ → E` whose `ℕ`-restriction has exponential
growth bound:
`zTransform (fun t ↦ y ((t : ℤ) - m)) z =
  (z ^ m)⁻¹ • (zTransform y z + ∑ k ∈ Icc 1 m, z ^ k • y (-k))`. -/
theorem zTransform_int_sub [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (y : ℤ → E) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hy : ∀ t : ℕ, ‖y t‖ ≤ b₁ * b₂ ^ t) (m : ℕ) {z : 𝕜} (hz : b₂ < ‖z‖) :
    zTransform (fun t : ℕ ↦ y ((t : ℤ) - m)) z =
      (z ^ m)⁻¹ • (zTransform (fun t : ℕ ↦ y t) z +
        ∑ k ∈ Finset.Icc 1 m, z ^ k • y (-(k : ℤ))) := by
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hb₂ hz
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp hzpos.ne'
  have hsy : Summable fun t : ℕ ↦ (z ^ t)⁻¹ • y t := summable_zTransform hb₁ hb₂ hy hz
  have hsdel : Summable fun t : ℕ ↦ (z ^ t)⁻¹ • y ((t : ℤ) - m) := by
    rw [← _root_.summable_nat_add_iff m]
    have heq : (fun t : ℕ ↦ (z ^ (t + m))⁻¹ • y (((t + m : ℕ) : ℤ) - m)) =
        fun t : ℕ ↦ (z ^ m)⁻¹ • ((z ^ t)⁻¹ • y t) := by
      funext t
      have hsub : (((t + m : ℕ) : ℤ) - m) = (t : ℤ) := by omega
      rw [hsub, pow_add, mul_inv_rev, smul_smul]
    rw [heq]
    exact hsy.const_smul (z ^ m)⁻¹
  rw [zTransform_def, ← hsdel.sum_add_tsum_nat_add m]
  have htail : (∑' t : ℕ, (z ^ (t + m))⁻¹ • y (((t + m : ℕ) : ℤ) - m)) =
      (z ^ m)⁻¹ • zTransform (fun t : ℕ ↦ y t) z := by
    rw [zTransform_def, ← hsy.tsum_const_smul (z ^ m)⁻¹]
    refine tsum_congr fun t ↦ ?_
    have hsub : (((t + m : ℕ) : ℤ) - m) = (t : ℤ) := by omega
    rw [hsub, pow_add, mul_inv_rev, smul_smul]
  have hhead : (∑ t ∈ Finset.range m, (z ^ t)⁻¹ • y ((t : ℤ) - m)) =
      (z ^ m)⁻¹ • ∑ k ∈ Finset.Icc 1 m, z ^ k • y (-(k : ℤ)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_bij (fun t _ ↦ m - t) ?_ ?_ ?_ ?_
    · intro t ht
      have htm := Finset.mem_range.mp ht
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      have ham := Finset.mem_range.mp ha
      have hbm := Finset.mem_range.mp hb
      omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
      exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      have htm : t < m := Finset.mem_range.mp ht
      have hint : (t : ℤ) - m = -((m - t : ℕ) : ℤ) := by omega
      rw [hint, smul_smul]
      congr 1
      have hadd : t + (m - t) = m := by omega
      calc
        (z ^ t)⁻¹ = (z ^ t)⁻¹ * (z ^ (m - t) * (z ^ (m - t))⁻¹) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ hzne), mul_one]
        _ = (z ^ t * z ^ (m - t))⁻¹ * z ^ (m - t) := by
          rw [mul_inv_rev]; ring
        _ = (z ^ m)⁻¹ * z ^ (m - t) := by rw [← pow_add, hadd]
  rw [hhead, htail, smul_add, add_comm]

/-- **Convolution theorem for the $\mathcal{Z}$-transform** with respect to a continuous bilinear
pairing `m : E →L[𝕜] F →L[𝕜] G`:
`zTransform (causalConv (fun x y ↦ m x y) f g) z = m (zTransform f z) (zTransform g z)` whenever
`c₁ < ‖z‖` and `c₂ < ‖z‖`. -/
theorem zTransform_causalConv [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    (m : E →L[𝕜] F →L[𝕜] G)
    {f : ℕ → E} {g : ℕ → F} {b₁ c₁ b₂ c₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁) (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * c₁ ^ t)
    (hb₂ : 0 ≤ b₂) (hc₂ : 0 ≤ c₂) (hg : ∀ t : ℕ, ‖g t‖ ≤ b₂ * c₂ ^ t)
    {z : 𝕜} (hz₁ : c₁ < ‖z‖) (hz₂ : c₂ < ‖z‖) :
    zTransform (causalConv (fun x y ↦ m x y) f g) z = m (zTransform f z) (zTransform g z) := by
  have hsnf := summable_norm_zTransform (𝕜 := 𝕜) hb₁ hc₁ hf hz₁
  have hsng := summable_norm_zTransform (𝕜 := 𝕜) hb₂ hc₂ hg hz₂
  have hsf := hsnf.of_norm
  have hsg := hsng.of_norm
  have hterm : ∀ t : ℕ, (z ^ t)⁻¹ • causalConv (fun x y ↦ m x y) f g t =
      ∑ ij ∈ Finset.antidiagonal t, m ((z ^ ij.1)⁻¹ • f ij.1) ((z ^ ij.2)⁻¹ • g ij.2) := by
    intro t
    rw [causalConv_eq_sum_antidiagonal, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_eq : ij.1 + ij.2 = t := Finset.mem_antidiagonal.mp hij
    rw [← hij_eq, pow_add, mul_inv_rev]
    simp only [map_smul, smul_apply, smul_smul]
  have hsum_norm_prod : Summable (fun p : ℕ × ℕ ↦
      ‖m ((z ^ p.1)⁻¹ • f p.1) ((z ^ p.2)⁻¹ • g p.2)‖) := by
    have hmul := hsnf.mul_of_nonneg hsng (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (hmul.mul_left ‖m‖)
    exact (m.le_opNorm₂ _ _).trans_eq (mul_assoc _ _ _)
  have hs_prod : Summable (fun p : ℕ × ℕ ↦ m ((z ^ p.1)⁻¹ • f p.1) ((z ^ p.2)⁻¹ • g p.2)) :=
    hsum_norm_prod.of_norm
  have hprod : HasSum (fun p : ℕ × ℕ ↦ m ((z ^ p.1)⁻¹ • f p.1) ((z ^ p.2)⁻¹ • g p.2))
      (m (zTransform f z) (zTransform g z)) := by
    have hinner : (∑' p : ℕ × ℕ, m ((z ^ p.1)⁻¹ • f p.1) ((z ^ p.2)⁻¹ • g p.2)) =
        m (zTransform f z) (zTransform g z) := by
      rw [hs_prod.tsum_prod]
      have h1 : ∀ a : ℕ, (∑' b : ℕ, m ((z ^ a)⁻¹ • f a) ((z ^ b)⁻¹ • g b)) =
          m ((z ^ a)⁻¹ • f a) (zTransform g z) := fun a ↦ by
        rw [zTransform_def, (m ((z ^ a)⁻¹ • f a)).map_tsum hsg]
      simp_rw [h1]
      have hm_comp : (fun a : ℕ ↦ m ((z ^ a)⁻¹ • f a) (zTransform g z)) =
          fun a : ℕ ↦ (m.flip (zTransform g z)) ((z ^ a)⁻¹ • f a) := rfl
      rw [hm_comp, ← (m.flip (zTransform g z)).map_tsum hsf, zTransform_def]
      rfl
    simpa only [← hinner] using hs_prod.hasSum
  have hsigma : HasSum (fun s : (t : ℕ) × Finset.antidiagonal t ↦
      m ((z ^ s.2.val.1)⁻¹ • f s.2.val.1) ((z ^ s.2.val.2)⁻¹ • g s.2.val.2))
      (m (zTransform f z) (zTransform g z)) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff).mpr hprod
  have hanti : HasSum (fun t : ℕ ↦
      ∑ ij ∈ Finset.antidiagonal t, m ((z ^ ij.1)⁻¹ • f ij.1) ((z ^ ij.2)⁻¹ • g ij.2))
      (m (zTransform f z) (zTransform g z)) := by
    refine hsigma.sigma fun t ↦ ?_
    have hfint := hasSum_fintype fun ij : Finset.antidiagonal t ↦
      m ((z ^ ij.val.1)⁻¹ • f ij.val.1) ((z ^ ij.val.2)⁻¹ • g ij.val.2)
    rwa [Finset.univ_eq_attach, Finset.sum_attach (Finset.antidiagonal t)
      (fun ij ↦ m ((z ^ ij.1)⁻¹ • f ij.1) ((z ^ ij.2)⁻¹ • g ij.2))] at hfint
  have hzt : HasSum (fun t : ℕ ↦ (z ^ t)⁻¹ • causalConv (fun x y ↦ m x y) f g t)
      (m (zTransform f z) (zTransform g z)) := by
    convert hanti using 1
    funext t
    exact hterm t
  exact hzt.tsum_eq

/-- Ring-multiplication specialization of `Analysis.zTransform_causalConv`. -/
theorem zTransform_causalConv_mul [NontriviallyNormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
    [CompleteSpace R] {f g : ℕ → R} {b₁ c₁ b₂ c₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁) (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * c₁ ^ t)
    (hb₂ : 0 ≤ b₂) (hc₂ : 0 ≤ c₂) (hg : ∀ t : ℕ, ‖g t‖ ≤ b₂ * c₂ ^ t)
    {z : 𝕜} (hz₁ : c₁ < ‖z‖) (hz₂ : c₂ < ‖z‖) :
    zTransform (causalConv (· * ·) f g) z = zTransform f z * zTransform g z :=
  zTransform_causalConv (ContinuousLinearMap.mul 𝕜 R) hb₁ hc₁ hf hb₂ hc₂ hg hz₁ hz₂

/-- Convolution theorem for `DiscreteConvolution.addRingConvolution`:
`zTransform (f ⋆ᵣ₊ g) z = zTransform f z * zTransform g z` beyond both growth radii. -/
theorem zTransform_addRingConvolution [NontriviallyNormedField 𝕜] [NormedRing R]
    [NormedAlgebra 𝕜 R] [CompleteSpace R] {f g : ℕ → R} {b₁ c₁ b₂ c₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁) (hf : ∀ t : ℕ, ‖f t‖ ≤ b₁ * c₁ ^ t)
    (hb₂ : 0 ≤ b₂) (hc₂ : 0 ≤ c₂) (hg : ∀ t : ℕ, ‖g t‖ ≤ b₂ * c₂ ^ t)
    {z : 𝕜} (hz₁ : c₁ < ‖z‖) (hz₂ : c₂ < ‖z‖) :
    zTransform (f ⋆ᵣ₊ g) z = zTransform f z * zTransform g z := by
  rw [← causalConv_mul_eq_addRingConvolution]
  exact zTransform_causalConv_mul hb₁ hc₁ hf hb₂ hc₂ hg hz₁ hz₂

end Calculus

end Analysis
