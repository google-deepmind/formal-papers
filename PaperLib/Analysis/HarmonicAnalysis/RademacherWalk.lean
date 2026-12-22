/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Distributions.Uniform
import PaperLib.Probability.Martingale.LinearBurkholder

/-!
# Discrete Rademacher Random Walks and $L^p$ Moment Bounds

This module develops the discrete-time Rademacher random walk on the finite dyadic product space
$\Omega_{N,d} = (\{0, \dots, d - 1\} \to \mathrm{Bool})^N$ equipped with the uniform probability
measure and its natural prefix filtration.

For each step index $k \in \mathbb{N}$ and coordinate $m \in \{0, \dots, d - 1\}$, the Rademacher
sign $r_{k, m}(\omega) \in \{-1, 1\}$ (vanishing for $k \ge N$) generates step vectors in
$\mathbb{R}^d$, the scaled walk $W_k(\omega) = \text{step} \sum_{j < k} r_j(\omega)$, and general
predictably weighted vector-valued Rademacher martingale sums. Using the coordinatewise
linear-in-$p$ upper Burkholder inequality from
`PaperLib.Probability.Martingale.LinearBurkholder`, we establish explicit $L^p$ moment bounds for
$p \ge 2$ in finite-dimensional Euclidean spaces.

All results in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.HarmonicAnalysis.RademacherSpace`: the finite sample space `Fin N → (Fin d → Bool)`.
* `PaperLib.HarmonicAnalysis.rademacherMeasure`: the uniform probability measure on
  `RademacherSpace N d`.
* `PaperLib.HarmonicAnalysis.rademacherSign`: the $\pm 1$ Rademacher coordinate sign at step `k`
  and direction `m` (and `0` for `k ≥ N`).
* `PaperLib.HarmonicAnalysis.rademacherStepVec`: the Euclidean step vector in
  `EuclideanSpace ℝ (Fin d)` formed by the signs at step `k`.
* `PaperLib.HarmonicAnalysis.rademacherWalk`: the scaled partial-sum random walk at time `k`.
* `PaperLib.HarmonicAnalysis.rademacherPrefixEq`: agreement of two sample paths on all coordinates
  strictly before time `k`.
* `PaperLib.HarmonicAnalysis.rademacherFiltration`: the natural prefix $\sigma$-algebra filtration
  indexed by `ℕ`.

## Main results

* `PaperLib.HarmonicAnalysis.rademacherSign_sq`,
  `PaperLib.HarmonicAnalysis.norm_rademacherStepVec_sq`: unit-coordinate and Euclidean-norm
  identities for Rademacher steps.
* `PaperLib.HarmonicAnalysis.integral_rademacherSign_eq_zero`,
  `PaperLib.HarmonicAnalysis.integral_rademacherSign_mul_eq`,
  `PaperLib.HarmonicAnalysis.rademacher_step_integral_factor`,
  `PaperLib.HarmonicAnalysis.rademacher_sign_orthogonal_expectation`: step factorization and
  orthogonality of Rademacher expectations.
* `PaperLib.HarmonicAnalysis.martingale_rademacher_sum`,
  `PaperLib.HarmonicAnalysis.martingale_rademacherWalk`: martingale property of predictably
  weighted Rademacher sums and of the Rademacher walk.
* `PaperLib.HarmonicAnalysis.eLpNorm_rademacher_sum_le`,
  `PaperLib.HarmonicAnalysis.rpow_integral_norm_rpow_rademacher_sum_le`,
  `PaperLib.HarmonicAnalysis.eLpNorm_toReal_rademacher_sum_le`: $L^p$ moment bounds ($p \ge 2$) for
  Euclidean-valued Rademacher martingale sums.

## References

* D. L. Burkholder, *Distribution function inequalities for martingales*, Ann. Probab. **1**
  (1973), 19–42.
* G. Wang, *Differential subordination and strong differential subordination for continuous-time
  martingales and related sharp inequalities*, Ann. Probab. **23** (1995), 522–551.
* G. Pisier, *Martingales in Banach Spaces*, Cambridge Studies in Advanced Mathematics **155**,
  Cambridge University Press, 2016.
* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace PaperLib.HarmonicAnalysis

/-! ### Rademacher probability space, signs, and walks -/

/-- The finite sample space of `N` steps in `{0, ..., d - 1} → Bool`. -/
abbrev RademacherSpace (N d : ℕ) : Type :=
  Fin N → (Fin d → Bool)

private lemma card_rademacherSpace (N d : ℕ) :
    Fintype.card (RademacherSpace N d) = 2 ^ (N * d) := by
  simp [RademacherSpace, Fintype.card_bool, ← pow_mul, mul_comm]

/-- The uniform probability measure on `RademacherSpace N d`. -/
def rademacherMeasure (N d : ℕ) : Measure (RademacherSpace N d) :=
  Measure.uniformOfFinset (Finset.univ : Finset (RademacherSpace N d))

instance instIsProbabilityMeasureRademacherMeasure (N d : ℕ) :
    IsProbabilityMeasure (rademacherMeasure N d) := by
  constructor
  rw [rademacherMeasure, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, card_rademacherSpace]
  exact ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top _)

/-- The Rademacher sign at step `k` and coordinate `m`, equal to `±1` for `k < N` and `0` for
`k ≥ N`. -/
@[expose]
def rademacherSign {N d : ℕ} (k : ℕ) (m : Fin d) (ω : RademacherSpace N d) : ℝ :=
  if hk : k < N then (if ω ⟨k, hk⟩ m then 1 else -1) else 0

/-- Coordinate evaluation of `rademacherSign` for `k < N`. -/
theorem rademacherSign_of_lt {N d : ℕ} {k : ℕ} (hk : k < N) (m : Fin d)
    (ω : RademacherSpace N d) :
    rademacherSign k m ω = if ω ⟨k, hk⟩ m then 1 else -1 := by
  simp [rademacherSign, hk]

/-- The Euclidean step vector in `ℝ^d` at step `k` whose `m`-th coordinate is
`rademacherSign k m ω`. -/
def rademacherStepVec {N d : ℕ} (k : ℕ) (ω : RademacherSpace N d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun m ↦ rademacherSign k m ω

/-- The scaled `d`-dimensional Rademacher random walk after `k` steps of size `step`. -/
def rademacherWalk (N d : ℕ) (step : ℝ) (k : ℕ) (ω : RademacherSpace N d) :
    EuclideanSpace ℝ (Fin d) :=
  step • ∑ j ∈ Finset.range k, rademacherStepVec j ω

/-- Equivalence of sample paths on all step indices strictly less than `k`. -/
def rademacherPrefixEq {N d : ℕ} (k : ℕ) (ω₁ ω₂ : RademacherSpace N d) : Prop :=
  ∀ j : Fin N, (j : ℕ) < k → ω₁ j = ω₂ j

/-- The natural prefix filtration on `RademacherSpace N d`, where `rademacherFiltration N d k`
consists of events depending only on coordinates `< k`. -/
def rademacherFiltration (N d : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (RademacherSpace N d)) where
  seq k :=
    { MeasurableSet' := fun s ↦ ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → (ω₁ ∈ s ↔ ω₂ ∈ s)
      measurableSet_empty := fun _ _ _ ↦ Iff.rfl
      measurableSet_compl := fun _ hs ω₁ ω₂ h ↦ (hs ω₁ ω₂ h).not
      measurableSet_iUnion := fun _ hs ω₁ ω₂ h ↦ by
        simp only [Set.mem_iUnion]
        exact exists_congr fun i ↦ hs i ω₁ ω₂ h }
  mono' k₁ k₂ hle s hs ω₁ ω₂ hprefix :=
    hs ω₁ ω₂ fun j hj ↦ hprefix j (hj.trans_le hle)
  le' _ s _ := (Set.toFinite s).measurableSet

/-! ### Prefix equivalence and filtration API -/

/-- `rademacherPrefixEq k` is reflexive. -/
theorem rademacherPrefixEq_refl {N d : ℕ} (k : ℕ) (ω : RademacherSpace N d) :
    rademacherPrefixEq k ω ω :=
  fun _ _ ↦ rfl

/-- `rademacherPrefixEq k` is symmetric. -/
theorem rademacherPrefixEq_symm {N d : ℕ} {k : ℕ} {ω₁ ω₂ : RademacherSpace N d}
    (h : rademacherPrefixEq k ω₁ ω₂) : rademacherPrefixEq k ω₂ ω₁ :=
  fun j hj ↦ (h j hj).symm

/-- `rademacherPrefixEq k` is transitive. -/
theorem rademacherPrefixEq_trans {N d : ℕ} {k : ℕ} {ω₁ ω₂ ω₃ : RademacherSpace N d}
    (h₁₂ : rademacherPrefixEq k ω₁ ω₂) (h₂₃ : rademacherPrefixEq k ω₂ ω₃) :
    rademacherPrefixEq k ω₁ ω₃ :=
  fun j hj ↦ (h₁₂ j hj).trans (h₂₃ j hj)

/-- Prefix equivalence at a larger horizon implies prefix equivalence at any smaller horizon. -/
theorem rademacherPrefixEq_mono {N d : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {ω₁ ω₂ : RademacherSpace N d} (h : rademacherPrefixEq k₂ ω₁ ω₂) :
    rademacherPrefixEq k₁ ω₁ ω₂ :=
  fun j hj ↦ h j (hj.trans_le hk)

/-- Characterization of measurable sets in `rademacherFiltration N d k`. -/
theorem rademacherFiltration_measurableSet_iff {N d : ℕ} (k : ℕ)
    (s : Set (RademacherSpace N d)) :
    MeasurableSet[rademacherFiltration N d k] s ↔
      ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → (ω₁ ∈ s ↔ ω₂ ∈ s) :=
  Iff.rfl

/-- Any function on `RademacherSpace N d` invariant under `rademacherPrefixEq k` is strongly
measurable with respect to `rademacherFiltration N d k`. -/
theorem stronglyMeasurable_rademacherFiltration_of_prefixEq {N d : ℕ} {E : Type*}
    [TopologicalSpace E] {k : ℕ} {f : RademacherSpace N d → E}
    (hf : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → f ω₁ = f ω₂) :
    StronglyMeasurable[rademacherFiltration N d k] f := by
  let sf : @MeasureTheory.SimpleFunc (RademacherSpace N d) (rademacherFiltration N d k) E :=
    @MeasureTheory.SimpleFunc.mk (RademacherSpace N d) (rademacherFiltration N d k) E f
      (fun y ↦ by
        rw [rademacherFiltration_measurableSet_iff]
        intro ω₁ ω₂ h
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hf ω₁ ω₂ h])
      (Set.toFinite _)
  exact sf.stronglyMeasurable

/-! ### Elementary identities for signs and step vectors -/

/-- Coordinate projection of `rademacherStepVec`. -/
@[simp]
theorem rademacherStepVec_apply {N d : ℕ} (k : ℕ) (ω : RademacherSpace N d) (m : Fin d) :
    rademacherStepVec k ω m = rademacherSign k m ω := by
  rw [rademacherStepVec]

/-- At time `0`, `rademacherWalk` vanishes identically. -/
@[simp]
theorem rademacherWalk_zero (N d : ℕ) (step : ℝ) (ω : RademacherSpace N d) :
    rademacherWalk N d step 0 ω = 0 := by
  simp [rademacherWalk]

/-- One-step recurrence for `rademacherWalk`. -/
theorem rademacherWalk_succ (N d : ℕ) (step : ℝ) (k : ℕ) (ω : RademacherSpace N d) :
    rademacherWalk N d step (k + 1) ω =
      rademacherWalk N d step k ω + step • rademacherStepVec k ω := by
  simp [rademacherWalk, Finset.sum_range_succ, smul_add]

/-- Every Rademacher sign has absolute value at most `1`. -/
theorem abs_rademacherSign_le_one {N d : ℕ} (k : ℕ) (m : Fin d) (ω : RademacherSpace N d) :
    |rademacherSign k m ω| ≤ 1 := by
  dsimp only [rademacherSign]
  split_ifs <;> norm_num

/-- Every Rademacher sign has square at most `1`. -/
theorem rademacherSign_sq_le_one {N d : ℕ} (k : ℕ) (m : Fin d) (ω : RademacherSpace N d) :
    rademacherSign k m ω ^ 2 ≤ 1 := by
  dsimp only [rademacherSign]
  split_ifs <;> norm_num

/-- For `k < N`, the square of `rademacherSign k m ω` equals `1`. -/
theorem rademacherSign_sq {N d : ℕ} {k : ℕ} (hk : k < N) (m : Fin d)
    (ω : RademacherSpace N d) : rademacherSign k m ω ^ 2 = 1 := by
  simp only [rademacherSign, hk, ↓reduceDIte]
  cases ω ⟨k, hk⟩ m <;> norm_num

/-- For `k < N`, the squared Euclidean norm of `rademacherStepVec k ω` equals `d`. -/
theorem norm_rademacherStepVec_sq {N d : ℕ} {k : ℕ} (hk : k < N) (ω : RademacherSpace N d) :
    ‖rademacherStepVec k ω‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [rademacherStepVec_apply, Real.norm_eq_abs, sq_abs, rademacherSign_sq hk,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Invariance of `rademacherSign j m` under `rademacherPrefixEq k` whenever `j < k`. -/
theorem rademacherSign_eq_of_prefixEq {N d : ℕ} {j k : ℕ} (hjk : j < k) (m : Fin d)
    {ω₁ ω₂ : RademacherSpace N d} (h : rademacherPrefixEq k ω₁ ω₂) :
    rademacherSign j m ω₁ = rademacherSign j m ω₂ := by
  by_cases hj : j < N
  · simp only [rademacherSign, hj, ↓reduceDIte]
    rw [h ⟨j, hj⟩ hjk]
  · simp [rademacherSign, hj]

/-! ### Uniform measure integration and step factorization -/

private lemma rademacherMeasure_singleton (N d : ℕ) (ω : RademacherSpace N d) :
    (rademacherMeasure N d).real {ω} = ((2 ^ (N * d) : ℕ) : ℝ)⁻¹ := by
  rw [rademacherMeasure, Measure.real, Measure.uniformOfFinset_apply]
  simp only [Set.mem_singleton_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
    Finset.card_singleton, Nat.cast_one, Finset.card_univ, card_rademacherSpace, one_div,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma integral_rademacherMeasure_eq {N d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : RademacherSpace N d → E) :
    ∫ ω, f ω ∂(rademacherMeasure N d) =
      ((2 ^ (N * d) : ℕ) : ℝ)⁻¹ • ∑ ω : RademacherSpace N d, f ω := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [rademacherMeasure_singleton]
  rw [← Finset.smul_sum]

private lemma sum_rademacher_update_involution {N d : ℕ} {E : Type*} [AddCommMonoid E]
    (k₀ : Fin N) (F : RademacherSpace N d → (Fin d → Bool) → E) :
    ∑ ω : RademacherSpace N d, ∑ s : Fin d → Bool, F ω s =
      ∑ ω : RademacherSpace N d, ∑ s : Fin d → Bool, F (Function.update ω k₀ s) (ω k₀) := by
  let Φ : RademacherSpace N d × (Fin d → Bool) → RademacherSpace N d × (Fin d → Bool) :=
    fun p ↦ (Function.update p.1 k₀ p.2, p.1 k₀)
  have hΦ : Function.Involutive Φ := fun ⟨ω, s⟩ ↦ by
    ext j m
    · by_cases hj : j = k₀
      · subst hj; simp [Φ]
      · simp [Φ, Function.update_of_ne hj]
    · simp [Φ]
  have hsum : ∑ p : RademacherSpace N d × (Fin d → Bool), F p.1 p.2 =
      ∑ p : RademacherSpace N d × (Fin d → Bool), F (Φ p).1 (Φ p).2 := by
    refine (Fintype.sum_equiv hΦ.toPerm _ _ fun p ↦ rfl).symm
  simpa only [Fintype.sum_prod_type, Φ] using hsum

/-- **Step factorization for Rademacher expectations**: if `k < N`, `f` depends only on
coordinates strictly before `k`, and `g : (Fin d → Bool) → ℝ`, then the expectation of
`ω ↦ f ω * g (ω ⟨k, hk⟩)` splits as the expectation of `f` times the uniform average of `g`. -/
theorem rademacher_step_integral_factor {N d : ℕ} {k : ℕ} (hk : k < N)
    {f : RademacherSpace N d → ℝ}
    (hf : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → f ω₁ = f ω₂)
    (g : (Fin d → Bool) → ℝ) :
    ∫ ω, f ω * g (ω ⟨k, hk⟩) ∂(rademacherMeasure N d) =
      (∫ ω, f ω ∂(rademacherMeasure N d)) *
        ((2 ^ d : ℝ)⁻¹ * ∑ s : Fin d → Bool, g s) := by
  let k₀ : Fin N := ⟨k, hk⟩
  have hinv := sum_rademacher_update_involution (N := N) (d := d) k₀
    (fun ω s ↦ f ω * g s)
  have hprefix : ∀ (ω : RademacherSpace N d) (s : Fin d → Bool),
      rademacherPrefixEq (N := N) (d := d) k (Function.update ω k₀ s) ω := by
    intro ω s j hj
    have hne : j ≠ k₀ := fun h ↦ by
      have : (j : ℕ) = k := by simpa [k₀] using congrArg Fin.val h
      omega
    exact Function.update_of_ne hne s ω
  have hsum_eq : (∑ ω : RademacherSpace N d, f ω) * (∑ s : Fin d → Bool, g s) =
      (2 ^ d : ℝ) * ∑ ω : RademacherSpace N d, f ω * g (ω k₀) := by
    calc (∑ ω : RademacherSpace N d, f ω) * (∑ s : Fin d → Bool, g s)
        = ∑ ω : RademacherSpace N d, ∑ s : Fin d → Bool, f ω * g s := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω _ ↦ Finset.mul_sum _ _ _
      _ = ∑ ω : RademacherSpace N d, ∑ s : Fin d → Bool,
            f (Function.update ω k₀ s) * g (ω k₀) := hinv
      _ = ∑ ω : RademacherSpace N d, ∑ _s : Fin d → Bool, f ω * g (ω k₀) := by
            refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            rw [hf _ _ (hprefix ω s)]
      _ = (2 ^ d : ℝ) * ∑ ω : RademacherSpace N d, f ω * g (ω k₀) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [integral_rademacherMeasure_eq, integral_rademacherMeasure_eq]
  simp only [smul_eq_mul]
  have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
  calc ((2 ^ (N * d) : ℕ) : ℝ)⁻¹ * ∑ ω : RademacherSpace N d, f ω * g (ω k₀)
      = ((2 ^ (N * d) : ℕ) : ℝ)⁻¹ *
          ((2 ^ d : ℝ)⁻¹ * ((2 ^ d : ℝ) * ∑ ω : RademacherSpace N d, f ω * g (ω k₀))) := by
            rw [inv_mul_cancel_left₀ h2d]
    _ = ((2 ^ (N * d) : ℕ) : ℝ)⁻¹ *
          ((2 ^ d : ℝ)⁻¹ * ((∑ ω : RademacherSpace N d, f ω) * (∑ s : Fin d → Bool, g s))) := by
            rw [← hsum_eq]
    _ = (((2 ^ (N * d) : ℕ) : ℝ)⁻¹ * ∑ ω : RademacherSpace N d, f ω) *
          ((2 ^ d : ℝ)⁻¹ * ∑ s : Fin d → Bool, g s) := by ring

private lemma sum_bool_sign_eq_zero (d : ℕ) (m : Fin d) :
    ∑ s : Fin d → Bool, (if s m then (1 : ℝ) else -1) = 0 := by
  let flip : (Fin d → Bool) → (Fin d → Bool) := fun s ↦ Function.update s m (!(s m))
  have hflip : Function.Involutive flip := fun s ↦ by
    ext i
    by_cases hi : i = m
    · subst hi; simp [flip]
    · simp [flip, Function.update_of_ne hi]
  have hsum : ∑ s : Fin d → Bool, (if s m then (1 : ℝ) else -1) =
      ∑ s : Fin d → Bool, (if (flip s) m then (1 : ℝ) else -1) :=
    (Fintype.sum_equiv hflip.toPerm _ _ fun _ ↦ rfl).symm
  have hneg : ∑ s : Fin d → Bool, (if (flip s) m then (1 : ℝ) else -1) =
      -∑ s : Fin d → Bool, (if s m then (1 : ℝ) else -1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Function.update_self, Bool.not_eq_eq_eq_not, Bool.not_true, flip]
    cases s m <;> norm_num
  linarith

private lemma sum_bool_sign_mul_ne_eq_zero {d : ℕ} {m₁ m₂ : Fin d} (hne : m₁ ≠ m₂) :
    ∑ s : Fin d → Bool,
      (if s m₁ then (1 : ℝ) else -1) * (if s m₂ then (1 : ℝ) else -1) = 0 := by
  let flip : (Fin d → Bool) → (Fin d → Bool) := fun s ↦ Function.update s m₁ (!(s m₁))
  have hflip : Function.Involutive flip := fun s ↦ by
    ext i
    by_cases hi : i = m₁
    · subst hi; simp [flip]
    · simp [flip, Function.update_of_ne hi]
  have hsum : ∑ s : Fin d → Bool,
        (if s m₁ then (1 : ℝ) else -1) * (if s m₂ then (1 : ℝ) else -1) =
      ∑ s : Fin d → Bool,
        (if (flip s) m₁ then (1 : ℝ) else -1) * (if (flip s) m₂ then (1 : ℝ) else -1) :=
    (Fintype.sum_equiv hflip.toPerm _ _ fun _ ↦ rfl).symm
  have hneg : ∑ s : Fin d → Bool,
        (if (flip s) m₁ then (1 : ℝ) else -1) * (if (flip s) m₂ then (1 : ℝ) else -1) =
      -∑ s : Fin d → Bool,
        (if s m₁ then (1 : ℝ) else -1) * (if s m₂ then (1 : ℝ) else -1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Function.update_self, Bool.not_eq_eq_eq_not, Bool.not_true,
      Function.update_of_ne hne.symm, mul_ite, mul_one, mul_neg, flip]
    cases s m₁ <;> cases s m₂ <;> norm_num
  linarith

/-- Every Rademacher sign has zero expectation under `rademacherMeasure`. -/
theorem integral_rademacherSign_eq_zero {N d : ℕ} (k : ℕ) (m : Fin d) :
    ∫ ω, rademacherSign (N := N) k m ω ∂(rademacherMeasure N d) = 0 := by
  by_cases hk : k < N
  · have hrew : (fun ω : RademacherSpace N d ↦ rademacherSign k m ω) =
        fun ω ↦ (1 : ℝ) * (if ω ⟨k, hk⟩ m then 1 else -1) := by
      ext ω; simp [rademacherSign, hk]
    have hfac := rademacher_step_integral_factor (N := N) (d := d) hk (f := fun _ ↦ (1 : ℝ))
      (fun _ _ _ ↦ rfl) (fun s ↦ if s m then 1 else -1)
    rw [hrew, hfac, sum_bool_sign_eq_zero, mul_zero, mul_zero]
  · simp [rademacherSign, hk]

/-- Orthogonality of Rademacher signs weighted by prefix-adapted coefficients: if `a` depends only
on coordinates `< j` and `b` depends only on coordinates `< k`, then
`∫ (a * r_{j, m₁}) * (b * r_{k, m₂})` equals `∫ a * b` when `(j, m₁) = (k, m₂)` and `j < N`,
and `0` otherwise. -/
theorem rademacher_sign_orthogonal_expectation {N d : ℕ} {j k : ℕ} {m₁ m₂ : Fin d}
    {a b : RademacherSpace N d → ℝ}
    (ha : ∀ ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ → a ω₁ = a ω₂)
    (hb : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → b ω₁ = b ω₂) :
    ∫ ω, (a ω * rademacherSign j m₁ ω) * (b ω * rademacherSign k m₂ ω)
        ∂(rademacherMeasure N d) =
      if j = k ∧ m₁ = m₂ ∧ j < N then ∫ ω, a ω * b ω ∂(rademacherMeasure N d) else 0 := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have hne : ¬(j = k ∧ m₁ = m₂ ∧ j < N) := fun h ↦ hjk.ne h.1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    by_cases hk : k < N
    · let f : RademacherSpace N d → ℝ := fun ω ↦ a ω * rademacherSign j m₁ ω * b ω
      have hf : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → f ω₁ = f ω₂ := fun ω₁ ω₂ h ↦ by
        dsimp only [f]
        rw [ha ω₁ ω₂ (rademacherPrefixEq_mono hjk.le h),
          rademacherSign_eq_of_prefixEq hjk m₁ h, hb ω₁ ω₂ h]
      have hrew : (fun ω ↦ (a ω * rademacherSign j m₁ ω) * (b ω * rademacherSign k m₂ ω)) =
          fun ω ↦ f ω * (if ω ⟨k, hk⟩ m₂ then 1 else -1) := by
        ext ω; simp [f, rademacherSign, hk]
      have hfac := rademacher_step_integral_factor (N := N) (d := d) hk hf
        (fun s ↦ if s m₂ then 1 else -1)
      rw [hrew, hfac, sum_bool_sign_eq_zero, mul_zero, mul_zero]
    · simp [rademacherSign, hk]
  · by_cases hj : j < N
    · by_cases hm : m₁ = m₂
      · subst hm
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl, hj⟩ h)]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        have hsq := rademacherSign_sq hj m₁ ω
        calc (a ω * rademacherSign j m₁ ω) * (b ω * rademacherSign j m₁ ω)
            = a ω * b ω * (rademacherSign j m₁ ω ^ 2) := by ring
          _ = a ω * b ω := by rw [hsq, mul_one]
      · have hne : ¬(j = j ∧ m₁ = m₂ ∧ j < N) := fun h ↦ hm h.2.1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        let f : RademacherSpace N d → ℝ := fun ω ↦ a ω * b ω
        have hf : ∀ ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ → f ω₁ = f ω₂ := fun ω₁ ω₂ h ↦ by
          dsimp only [f]; rw [ha ω₁ ω₂ h, hb ω₁ ω₂ h]
        have hrew : (fun ω ↦ (a ω * rademacherSign j m₁ ω) * (b ω * rademacherSign j m₂ ω)) =
            fun ω ↦ f ω * ((if ω ⟨j, hj⟩ m₁ then 1 else -1) *
              (if ω ⟨j, hj⟩ m₂ then 1 else -1)) := by
          ext ω; simp only [f, rademacherSign, hj, ↓reduceDIte]; ring
        have hfac := rademacher_step_integral_factor (N := N) (d := d) hj hf
          (fun s ↦ (if s m₁ then 1 else -1) * (if s m₂ then 1 else -1))
        rw [hrew, hfac, sum_bool_sign_mul_ne_eq_zero hm, mul_zero, mul_zero]
    · have hne : ¬(j = j ∧ m₁ = m₂ ∧ j < N) := fun h ↦ hj h.2.2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      simp [rademacherSign, hj]
  · have hne : ¬(j = k ∧ m₁ = m₂ ∧ j < N) := fun h ↦ hkj.ne' h.1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    by_cases hj : j < N
    · let f : RademacherSpace N d → ℝ := fun ω ↦ a ω * (b ω * rademacherSign k m₂ ω)
      have hf : ∀ ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ → f ω₁ = f ω₂ := fun ω₁ ω₂ h ↦ by
        dsimp only [f]
        rw [ha ω₁ ω₂ h, hb ω₁ ω₂ (rademacherPrefixEq_mono hkj.le h),
          rademacherSign_eq_of_prefixEq hkj m₂ h]
      have hrew : (fun ω ↦ (a ω * rademacherSign j m₁ ω) * (b ω * rademacherSign k m₂ ω)) =
          fun ω ↦ f ω * (if ω ⟨j, hj⟩ m₁ then 1 else -1) := by
        ext ω; simp only [f, rademacherSign, hj, ↓reduceDIte]; ring
      have hfac := rademacher_step_integral_factor (N := N) (d := d) hj hf
        (fun s ↦ if s m₁ then 1 else -1)
      rw [hrew, hfac, sum_bool_sign_eq_zero, mul_zero, mul_zero]
    · simp [rademacherSign, hj]

/-- Pairwise orthogonality of Rademacher signs under `rademacherMeasure`. -/
theorem integral_rademacherSign_mul_eq {N d : ℕ} (j k : ℕ) (m₁ m₂ : Fin d) :
    ∫ ω, rademacherSign (N := N) j m₁ ω * rademacherSign (N := N) k m₂ ω
        ∂(rademacherMeasure N d) =
      if j = k ∧ m₁ = m₂ ∧ j < N then 1 else 0 := by
  have h := rademacher_sign_orthogonal_expectation (N := N) (d := d)
    (j := j) (k := k) (m₁ := m₁) (m₂ := m₂)
    (a := fun _ ↦ (1 : ℝ)) (b := fun _ ↦ (1 : ℝ))
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  simpa using h

/-! ### Martingale property of predictably weighted Rademacher sums -/

private lemma integral_rademacherSign_smul_prefixEq {N d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} (m : Fin d)
    {f : RademacherSpace N d → E}
    (hf : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → f ω₁ = f ω₂) :
    ∫ ω, rademacherSign k m ω • f ω ∂(rademacherMeasure N d) = 0 := by
  by_cases hk : k < N
  · rw [integral_rademacherMeasure_eq]
    let k₀ : Fin N := ⟨k, hk⟩
    let flip : RademacherSpace N d → RademacherSpace N d :=
      fun ω ↦ Function.update ω k₀ (fun m' ↦ if m' = m then !(ω k₀ m) else ω k₀ m')
    have hflip : Function.Involutive flip := fun ω ↦ by
      ext j m'
      by_cases hj : j = k₀
      · subst hj
        by_cases hm : m' = m
        · subst hm; simp [flip]
        · simp [flip, hm]
      · simp [flip, Function.update_of_ne hj]
    have hprefix : ∀ ω, rademacherPrefixEq k (flip ω) ω := fun ω j hj ↦ by
      have hne : j ≠ k₀ := fun h ↦ by
        have : (j : ℕ) = k := by simpa [k₀] using congrArg Fin.val h
        omega
      exact Function.update_of_ne hne _ ω
    have hsign_flip : ∀ ω, rademacherSign k m (flip ω) = -rademacherSign k m ω := fun ω ↦ by
      have hupd : (flip ω) ⟨k, hk⟩ m = !(ω k₀ m) := by
        change Function.update ω k₀ (fun m' ↦ if m' = m then !(ω k₀ m) else ω k₀ m') k₀ m =
          !(ω k₀ m)
        rw [Function.update_self]
        simp
      simp only [rademacherSign, hk, ↓reduceDIte, hupd]
      change (if !(ω k₀ m) = true then (1 : ℝ) else -1) = -(if ω k₀ m = true then 1 else -1)
      cases ω k₀ m <;> norm_num
    have hsum : ∑ ω : RademacherSpace N d, rademacherSign k m ω • f ω =
        ∑ ω : RademacherSpace N d, rademacherSign k m (flip ω) • f (flip ω) :=
      (Fintype.sum_equiv hflip.toPerm _ _ fun _ ↦ rfl).symm
    have hneg : ∑ ω : RademacherSpace N d, rademacherSign k m (flip ω) • f (flip ω) =
        -∑ ω : RademacherSpace N d, rademacherSign k m ω • f ω := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [hf _ _ (hprefix ω), hsign_flip ω, neg_smul]
    have hzero : ∑ ω : RademacherSpace N d, rademacherSign k m ω • f ω = 0 := by
      have h2 : (2 : ℝ) • ∑ ω : RademacherSpace N d, rademacherSign k m ω • f ω = 0 := by
        rw [two_smul]
        nth_rw 2 [hsum]
        rw [hneg, add_neg_cancel]
      simpa using congrArg ((2 : ℝ)⁻¹ • ·) h2
    rw [hzero, smul_zero]
  · simp [rademacherSign, hk]

private lemma condExp_rademacherSign_sum_eq_zero {N d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ}
    {a : RademacherSpace N d → Fin d → E}
    (ha : ∀ m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → a ω₁ m = a ω₂ m) :
    (rademacherMeasure N d)[fun ω ↦ ∑ m : Fin d, rademacherSign k m ω • a ω m |
        rademacherFiltration N d k] =ᵐ[rademacherMeasure N d] 0 := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (rademacherFiltration N d |>.le k)
    Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite) ?_
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  intro s hs _
  have hzero_int : ∫ x in s, (0 : RademacherSpace N d → E) x ∂(rademacherMeasure N d) = 0 := by
    simp
  rw [hzero_int, ← integral_indicator (rademacherFiltration N d |>.le k s hs)]
  symm
  have hrew : s.indicator (fun ω ↦ ∑ m : Fin d, rademacherSign k m ω • a ω m) =
      fun ω ↦ ∑ m : Fin d, rademacherSign k m ω • (s.indicator (fun ω' ↦ a ω' m) ω) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [hrew, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun m _ ↦ integral_rademacherSign_smul_prefixEq m fun ω₁ ω₂ hprefix ↦ ?_
  have hs_iff := (rademacherFiltration_measurableSet_iff k s).mp hs ω₁ ω₂ hprefix
  by_cases hω₁ : ω₁ ∈ s
  · have hω₂ : ω₂ ∈ s := hs_iff.mp hω₁
    simp [hω₁, hω₂, ha m ω₁ ω₂ hprefix]
  · have hω₂ : ω₂ ∉ s := fun h ↦ hω₁ (hs_iff.mpr h)
    simp [hω₁, hω₂]

/-- **Martingale property of predictably weighted Rademacher sums**: any finite-horizon process
$X_k(\omega) = X_0 + \sum_{j < k} \sum_{m < d} r_{j,m}(\omega) \cdot a_j(\omega, m)$ whose
coefficients $a_j(\cdot, m)$ depend only on coordinates $< j$ is a martingale with respect to
`rademacherFiltration N d` and `rademacherMeasure N d`. -/
theorem martingale_rademacher_sum {N d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X0 : E) (a : ℕ → RademacherSpace N d → Fin d → E)
    (ha : ∀ j m ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ → a j ω₁ m = a j ω₂ m) :
    Martingale
      (fun k ω ↦ X0 + ∑ j ∈ Finset.range k, ∑ m : Fin d, rademacherSign j m ω • a j ω m)
      (rademacherFiltration N d) (rademacherMeasure N d) := by
  let X : ℕ → RademacherSpace N d → E :=
    fun k ω ↦ X0 + ∑ j ∈ Finset.range k, ∑ m : Fin d, rademacherSign j m ω • a j ω m
  have hadp : StronglyAdapted (rademacherFiltration N d) X := fun k ↦ by
    refine stronglyMeasurable_rademacherFiltration_of_prefixEq fun ω₁ ω₂ hprefix ↦ ?_
    dsimp only [X]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [rademacherSign_eq_of_prefixEq hjk m hprefix,
      ha j m ω₁ ω₂ (rademacherPrefixEq_mono hjk.le hprefix)]
  refine ⟨hadp, fun {s t} hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base =>
    exact (condExp_of_stronglyMeasurable ((rademacherFiltration N d).le s)
      (hadp s) Integrable.of_finite).eventuallyEq
  | succ k hsk ih =>
    have hX_succ : X (k + 1) =
        X k + fun ω ↦ ∑ m : Fin d, rademacherSign k m ω • a k ω m := by
      ext ω
      simp [X, Finset.sum_range_succ, add_assoc]
    have hstep : (rademacherMeasure N d)[
        fun ω ↦ ∑ m : Fin d, rademacherSign k m ω • a k ω m |
          rademacherFiltration N d k] =ᵐ[rademacherMeasure N d] 0 :=
      condExp_rademacherSign_sum_eq_zero (ha k)
    have htower : (rademacherMeasure N d)[
        fun ω ↦ ∑ m : Fin d, rademacherSign k m ω • a k ω m |
          rademacherFiltration N d s] =ᵐ[rademacherMeasure N d] 0 :=
      ((rademacherFiltration N d).condExp_condExp _ hsk).symm.trans
        ((condExp_congr_ae hstep).trans condExp_zero.eventuallyEq)
    change (rademacherMeasure N d)[X (k + 1) | rademacherFiltration N d s] =ᵐ[rademacherMeasure N d]
      X s
    rw [hX_succ]
    have hI₁ : Integrable (X k) (rademacherMeasure N d) := Integrable.of_finite
    have hI₂ : Integrable (fun ω ↦ ∑ m : Fin d, rademacherSign k m ω • a k ω m)
        (rademacherMeasure N d) := Integrable.of_finite
    filter_upwards [condExp_add hI₁ hI₂ (rademacherFiltration N d s), ih, htower] with ω ha' h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at ha' h1 h2 ⊢
    rw [ha', h1, h2, add_zero]

/-- The scaled Rademacher walk `rademacherWalk N d step` is a martingale with respect to
`rademacherFiltration N d` and `rademacherMeasure N d`. -/
theorem martingale_rademacherWalk (N d : ℕ) (step : ℝ) :
    Martingale (rademacherWalk N d step) (rademacherFiltration N d) (rademacherMeasure N d) := by
  have hwalk : rademacherWalk N d step =
      fun k ω ↦ (0 : EuclideanSpace ℝ (Fin d)) +
        ∑ j ∈ Finset.range k, ∑ m : Fin d,
          rademacherSign j m ω • (step • EuclideanSpace.single m (1 : ℝ)) := by
    ext k ω i
    simp only [rademacherWalk, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      rademacherStepVec_apply, zero_add, EuclideanSpace.single, PiLp.single_apply, mul_ite,
      mul_one, mul_zero, Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hwalk]
  exact martingale_rademacher_sum 0 _ fun _ _ _ _ _ ↦ rfl

/-! ### Linear-in-$p$ upper Burkholder moment bounds ($p \ge 2$) -/

private lemma sum_rpow_ge_one_le {ι : Type*} (s : Finset ι) {q : ℝ} (hq : 1 ≤ q)
    {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, b i ^ q ≤ (∑ i ∈ s, b i) ^ q := by
  let S : ℝ := ∑ i ∈ s, b i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hb
  have hterm : ∀ i ∈ s, b i ^ q ≤ S ^ (q - 1) * b i := fun i hi ↦ by
    have hbi_nn : 0 ≤ b i := hb i hi
    have hbi_le : b i ≤ S := Finset.single_le_sum hb hi
    have hpow : b i ^ (q - 1) ≤ S ^ (q - 1) :=
      Real.rpow_le_rpow hbi_nn hbi_le (sub_nonneg.mpr hq)
    rcases eq_or_lt_of_le hbi_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith : q ≠ 0), mul_zero]
    · have hmul := mul_le_mul_of_nonneg_right hpow hbi_nn
      rwa [← Real.rpow_add_one hpos.ne', sub_add_cancel] at hmul
  calc ∑ i ∈ s, b i ^ q
      ≤ ∑ i ∈ s, S ^ (q - 1) * b i := Finset.sum_le_sum hterm
    _ = S ^ (q - 1) * S := (Finset.mul_sum _ _ _).symm
    _ = S ^ q := by
        rcases eq_or_lt_of_le hS_nn with h0 | hpos
        · rw [← h0, mul_zero, Real.zero_rpow (by linarith : q ≠ 0)]
        · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]

private lemma sum_sq_rpow_le_card_mul_sum_abs_rpow {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ} (hp : 2 ≤ p) (v : ι → ℝ) :
    (∑ i : ι, v i ^ 2) ^ (p / 2) ≤
      (Fintype.card ι : ℝ) ^ (p / 2 - 1) * ∑ i : ι, |v i| ^ p := by
  let r : ℝ := Fintype.card ι
  have hr_pos : 0 < r := Nat.cast_pos.mpr Fintype.card_pos
  have hp2 : 1 ≤ p / 2 := by linarith
  have hconv := (convexOn_rpow hp2).map_sum_le
    (t := Finset.univ) (w := fun _ : ι ↦ r⁻¹) (p := fun i : ι ↦ v i ^ 2)
    (fun _ _ ↦ inv_nonneg.mpr hr_pos.le)
    (by simp [r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    (fun _ _ ↦ Set.mem_Ici.mpr (sq_nonneg _))
  simp only [smul_eq_mul, ← Finset.mul_sum, Real.mul_rpow (inv_nonneg.mpr hr_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hconv
  have hrp_pos : 0 < r ^ (p / 2) := Real.rpow_pos_of_pos hr_pos _
  have hmul := mul_le_mul_of_nonneg_left hconv hrp_pos.le
  have hleft : r ^ (p / 2) * ((r⁻¹) ^ (p / 2) * (∑ i : ι, v i ^ 2) ^ (p / 2)) =
      (∑ i : ι, v i ^ 2) ^ (p / 2) := by
    rw [Real.inv_rpow hr_pos.le, ← mul_assoc, mul_inv_cancel₀ hrp_pos.ne', one_mul]
  have hright : r ^ (p / 2) * (r⁻¹ * ∑ i : ι, (v i ^ 2) ^ (p / 2)) =
      r ^ (p / 2 - 1) * ∑ i : ι, |v i| ^ p := by
    have hpow_r : r ^ (p / 2) * r⁻¹ = r ^ (p / 2 - 1) := by
      rw [Real.rpow_sub hr_pos, Real.rpow_one, ← div_eq_mul_inv]
    have hpow_v : ∑ i : ι, (v i ^ 2) ^ (p / 2) = ∑ i : ι, |v i| ^ p := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sq_abs (v i), ← Real.rpow_natCast |v i| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    rw [← mul_assoc, hpow_r, hpow_v]
  rw [hleft, hright] at hmul
  exact hmul

/-- **$L^p$ moment bound for Euclidean Rademacher martingale sums ($p \ge 2$)**: for any finite
index type `ι`, exponent `p ≥ 2`, initial vector `X0 : EuclideanSpace ℝ ι`, and prefix-adapted
coefficients `a j · m`,
$$\int \|X_k(\omega)\|^p \, d\mu \le |\iota|^{p/2 - 1} 2^{p - 1} \left(
  \|X_0\|^p + (4 p)^p d^{p/2} \int \left(\sum_{j < k} \sum_{m < d}
  \|a_j(\omega, m)\|^2\right)^{p/2} d\mu\right).$$ -/
theorem eLpNorm_rademacher_sum_le {N d : ℕ} {ι : Type*} [Fintype ι]
    (X0 : EuclideanSpace ℝ ι) (a : ℕ → RademacherSpace N d → Fin d → EuclideanSpace ℝ ι)
    (ha : ∀ j m ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ → a j ω₁ m = a j ω₂ m)
    {p : ℝ} (hp : 2 ≤ p) (k : ℕ) :
    ∫ ω, ‖X0 + ∑ j ∈ Finset.range k, ∑ m : Fin d, rademacherSign j m ω • a j ω m‖ ^ p
        ∂(rademacherMeasure N d) ≤
      (Fintype.card ι : ℝ) ^ (p / 2 - 1) * 2 ^ (p - 1) *
        (‖X0‖ ^ p + (4 * p) ^ p * (d : ℝ) ^ (p / 2) *
          ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
            ∂(rademacherMeasure N d)) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 1 ≤ p / 2 := by linarith
  by_cases hι : IsEmpty ι
  · have hzero : ∀ ω : RademacherSpace N d,
        ‖X0 + ∑ j ∈ Finset.range k, ∑ m : Fin d, rademacherSign j m ω • a j ω m‖ ^ p = 0 := by
      intro ω
      have hv : X0 + ∑ j ∈ Finset.range k, ∑ m : Fin d, rademacherSign j m ω • a j ω m = 0 := by
        ext i; exact hι.elim i
      rw [hv, norm_zero, Real.zero_rpow hp0.ne']
    simp_rw [hzero, integral_zero]
    have hq_nn : 0 ≤ ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
        ∂(rademacherMeasure N d) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    positivity
  have : Nonempty ι := not_isEmpty_iff.mp hι
  let μ := rademacherMeasure N d
  let ℱ := rademacherFiltration N d
  let X : ℕ → RademacherSpace N d → EuclideanSpace ℝ ι :=
    fun n ω ↦ X0 + ∑ j ∈ Finset.range n, ∑ m : Fin d, rademacherSign j m ω • a j ω m
  let M : ι → ℕ → RademacherSpace N d → ℝ := fun i n ω ↦ X n ω i
  have hM_mg : ∀ i : ι, Martingale (M i) ℱ μ := fun i ↦ by
    have hrew : M i = fun n ω ↦ X0 i +
        ∑ j ∈ Finset.range n, ∑ m : Fin d, rademacherSign j m ω • a j ω m i := by
      ext n ω
      simp [M, X, PiLp.add_apply, Finset.sum_apply, smul_eq_mul]
    rw [hrew]
    exact martingale_rademacher_sum (X0 i) (fun j ω m ↦ a j ω m i)
      fun j m ω₁ ω₂ h ↦ congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) (ha j m ω₁ ω₂ h)
  have hburk : ∀ i : ι, ∫ ω, |M i k ω| ^ p ∂μ ≤
      2 ^ (p - 1) * (|X0 i| ^ p +
        (4 * p) ^ p * ∫ ω, quadraticVariation (M i) k ω ^ (p / 2) ∂μ) := fun i ↦ by
    have hM0_eq : (fun ω ↦ |M i 0 ω| ^ p) = fun _ ↦ |X0 i| ^ p := by
      ext ω; simp [M, X]
    have h0_int : Integrable (fun ω ↦ |M i 0 ω| ^ p) μ := Integrable.of_finite
    have hbd := (hM_mg i).integral_abs_rpow_le_add_linear_mul_quadraticVariation hp k h0_int
      Integrable.of_finite
    simpa [hM0_eq, integral_const, Measure.real, measure_univ, smul_eq_mul] using hbd
  have hqv_pt : ∀ i : ι, ∀ ω : RademacherSpace N d,
      quadraticVariation (M i) k ω ≤
        (d : ℝ) * ∑ j ∈ Finset.range k, ∑ m : Fin d, (a j ω m i) ^ 2 := fun i ω ↦ by
    rw [quadraticVariation_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hinc : M i (j + 1) ω - M i j ω =
        ∑ m : Fin d, rademacherSign j m ω * a j ω m i := by
      simp [M, X, Finset.sum_range_succ, PiLp.add_apply, Finset.sum_apply, smul_eq_mul]
    rw [Real.norm_eq_abs, sq_abs, hinc]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun m ↦ rademacherSign j m ω) (fun m ↦ a j ω m i)
    have hsign_sq : ∑ m : Fin d, rademacherSign j m ω ^ 2 ≤ (d : ℝ) := by
      calc ∑ m : Fin d, rademacherSign j m ω ^ 2
          ≤ ∑ _m : Fin d, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ rademacherSign_sq_le_one j m ω
        _ = (d : ℝ) := by simp
    exact hcs.trans (mul_le_mul_of_nonneg_right hsign_sq
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hqv_sum_pt : ∀ ω : RademacherSpace N d,
      ∑ i : ι, quadraticVariation (M i) k ω ^ (p / 2) ≤
        (d : ℝ) ^ (p / 2) * (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2) := by
    intro ω
    let B : ι → ℝ := fun i ↦ ∑ j ∈ Finset.range k, ∑ m : Fin d, (a j ω m i) ^ 2
    have hB_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ B i := fun i _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : ∑ i : ι, quadraticVariation (M i) k ω ^ (p / 2) ≤
        ∑ i : ι, ((d : ℝ) * B i) ^ (p / 2) :=
      Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (quadraticVariation_nonneg _ _ _)
        (hqv_pt i ω) (by positivity)
    have h2 : ∑ i : ι, ((d : ℝ) * B i) ^ (p / 2) =
        (d : ℝ) ^ (p / 2) * ∑ i : ι, B i ^ (p / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow (Nat.cast_nonneg d) (hB_nn i (by simp))
    have h3 : ∑ i : ι, B i ^ (p / 2) ≤ (∑ i : ι, B i) ^ (p / 2) :=
      sum_rpow_ge_one_le Finset.univ hp2 hB_nn
    have hB_sum : ∑ i : ι, B i = ∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2 := by
      simp only [B]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    calc ∑ i : ι, quadraticVariation (M i) k ω ^ (p / 2)
        ≤ (d : ℝ) ^ (p / 2) * ∑ i : ι, B i ^ (p / 2) := h1.trans_eq h2
      _ ≤ (d : ℝ) ^ (p / 2) * (∑ i : ι, B i) ^ (p / 2) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      _ = (d : ℝ) ^ (p / 2) *
            (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2) := by rw [hB_sum]
  have hnorm_pt : ∀ ω : RademacherSpace N d,
      ‖X k ω‖ ^ p ≤ (Fintype.card ι : ℝ) ^ (p / 2 - 1) * ∑ i : ι, |M i k ω| ^ p := fun ω ↦ by
    have hnorm_eq : ‖X k ω‖ ^ p = (∑ i : ι, (M i k ω) ^ 2) ^ (p / 2) := by
      have hsq : ‖X k ω‖ ^ 2 = ∑ i : ι, (M i k ω) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [M, Real.norm_eq_abs, sq_abs]
      rw [← hsq, ← Real.rpow_natCast ‖X k ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    rw [hnorm_eq]
    exact sum_sq_rpow_le_card_mul_sum_abs_rpow hp (fun i ↦ M i k ω)
  have hX0_sum : ∑ i : ι, |X0 i| ^ p ≤ ‖X0‖ ^ p := by
    have h0 : ∑ i : ι, |X0 i| ^ p = ∑ i : ι, ((X0 i) ^ 2) ^ (p / 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sq_abs (X0 i), ← Real.rpow_natCast |X0 i| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    have hnorm0 : ‖X0‖ ^ p = (∑ i : ι, (X0 i) ^ 2) ^ (p / 2) := by
      have hsq : ‖X0‖ ^ 2 = ∑ i : ι, (X0 i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
      rw [← hsq, ← Real.rpow_natCast ‖X0‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    rw [h0, hnorm0]
    exact sum_rpow_ge_one_le Finset.univ hp2 fun _ _ ↦ sq_nonneg _
  have hint_norm : ∫ ω, ‖X k ω‖ ^ p ∂μ ≤
      (Fintype.card ι : ℝ) ^ (p / 2 - 1) * ∑ i : ι, ∫ ω, |M i k ω| ^ p ∂μ := by
    have hle : ∫ ω, ‖X k ω‖ ^ p ∂μ ≤
        ∫ ω, (Fintype.card ι : ℝ) ^ (p / 2 - 1) * ∑ i : ι, |M i k ω| ^ p ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite hnorm_pt
    have hsum_int : ∫ ω, ∑ i : ι, |M i k ω| ^ p ∂μ = ∑ i : ι, ∫ ω, |M i k ω| ^ p ∂μ :=
      integral_finsetSum (μ := μ) Finset.univ fun _ _ ↦ Integrable.of_finite
    rwa [integral_const_mul, hsum_int] at hle
  have hint_qv : ∑ i : ι, ∫ ω, quadraticVariation (M i) k ω ^ (p / 2) ∂μ ≤
      (d : ℝ) ^ (p / 2) * ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2) ∂μ := by
    have hsum_int : ∑ i : ι, ∫ ω, quadraticVariation (M i) k ω ^ (p / 2) ∂μ =
        ∫ ω, ∑ i : ι, quadraticVariation (M i) k ω ^ (p / 2) ∂μ :=
      (integral_finsetSum Finset.univ fun i _ ↦
        (Integrable.of_finite :
          Integrable (fun ω ↦ quadraticVariation (M i) k ω ^ (p / 2)) μ)).symm
    rw [hsum_int, ← integral_const_mul]
    exact integral_mono Integrable.of_finite Integrable.of_finite hqv_sum_pt
  have hsum_burk : ∑ i : ι, ∫ ω, |M i k ω| ^ p ∂μ ≤
      2 ^ (p - 1) * (‖X0‖ ^ p + (4 * p) ^ p * (d : ℝ) ^ (p / 2) *
        ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2) ∂μ) := by
    calc ∑ i : ι, ∫ ω, |M i k ω| ^ p ∂μ
        ≤ ∑ i : ι, 2 ^ (p - 1) * (|X0 i| ^ p +
            (4 * p) ^ p * ∫ ω, quadraticVariation (M i) k ω ^ (p / 2) ∂μ) :=
          Finset.sum_le_sum fun i _ ↦ hburk i
      _ = 2 ^ (p - 1) * (∑ i : ι, |X0 i| ^ p +
            (4 * p) ^ p * ∑ i : ι, ∫ ω, quadraticVariation (M i) k ω ^ (p / 2) ∂μ) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 ^ (p - 1) * (‖X0‖ ^ p + (4 * p) ^ p * ((d : ℝ) ^ (p / 2) *
            ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2) ∂μ)) := by
          gcongr
      _ = _ := by ring
  calc ∫ ω, ‖X0 + ∑ j ∈ Finset.range k, ∑ m : Fin d, rademacherSign j m ω • a j ω m‖ ^ p ∂μ
      ≤ (Fintype.card ι : ℝ) ^ (p / 2 - 1) * ∑ i : ι, ∫ ω, |M i k ω| ^ p ∂μ := hint_norm
    _ ≤ (Fintype.card ι : ℝ) ^ (p / 2 - 1) * (2 ^ (p - 1) * (‖X0‖ ^ p +
          (4 * p) ^ p * (d : ℝ) ^ (p / 2) *
            ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2) ∂μ)) := by
        gcongr
    _ = _ := by ring

/-- $L^p$-norm form (via `(∫ · ^ p) ^ (1 / p)`) of `eLpNorm_rademacher_sum_le` for `2 ≤ p`. -/
theorem rpow_integral_norm_rpow_rademacher_sum_le {N d : ℕ} {ι : Type*} [Fintype ι]
    (X0 : EuclideanSpace ℝ ι) (a : ℕ → RademacherSpace N d → Fin d → EuclideanSpace ℝ ι)
    (ha : ∀ j m ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ → a j ω₁ m = a j ω₂ m)
    {p : ℝ} (hp : 2 ≤ p) (k : ℕ) :
    (∫ ω, ‖X0 + ∑ j ∈ Finset.range k, ∑ m : Fin d, rademacherSign j m ω • a j ω m‖ ^ p
        ∂(rademacherMeasure N d)) ^ (1 / p) ≤
      (Fintype.card ι : ℝ) ^ ((p / 2 - 1) / p) * 2 ^ ((p - 1) / p) *
        (‖X0‖ + 4 * p * Real.sqrt d *
          (∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
            ∂(rademacherMeasure N d)) ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 ≤ 1 / p := by positivity
  have hI_nn : 0 ≤ ∫ ω,
      ‖X0 + ∑ j ∈ Finset.range k, ∑ m : Fin d, rademacherSign j m ω • a j ω m‖ ^ p
        ∂(rademacherMeasure N d) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hQ_nn : 0 ≤ ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
      ∂(rademacherMeasure N d) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hpow := Real.rpow_le_rpow hI_nn (eLpNorm_rademacher_sum_le X0 a ha hp k) h1p
  have hpref_nn : 0 ≤ (Fintype.card ι : ℝ) ^ (p / 2 - 1) * 2 ^ (p - 1) := by positivity
  have hsum_nn : 0 ≤ ‖X0‖ ^ p + (4 * p) ^ p * (d : ℝ) ^ (p / 2) *
      ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
        ∂(rademacherMeasure N d) := by positivity
  rw [Real.mul_rpow hpref_nn hsum_nn,
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg zero_le_two _),
    ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul zero_le_two] at hpow
  have hsub : (‖X0‖ ^ p + (4 * p) ^ p * (d : ℝ) ^ (p / 2) *
        ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
          ∂(rademacherMeasure N d)) ^ (1 / p) ≤
      ‖X0‖ + 4 * p * Real.sqrt d *
        (∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
          ∂(rademacherMeasure N d)) ^ (1 / p) := by
    have hle1 : (‖X0‖ ^ p + (4 * p) ^ p * (d : ℝ) ^ (p / 2) *
          ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
            ∂(rademacherMeasure N d)) ^ (1 / p) ≤
        (‖X0‖ ^ p) ^ (1 / p) +
          ((4 * p) ^ p * (d : ℝ) ^ (p / 2) *
            ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
              ∂(rademacherMeasure N d)) ^ (1 / p) :=
      Real.rpow_add_le_add_rpow (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        h1p (div_le_one_of_le₀ (by linarith) hp0.le)
    have hX0_eq : (‖X0‖ ^ p) ^ (1 / p) = ‖X0‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hterm_eq : ((4 * p) ^ p * (d : ℝ) ^ (p / 2) *
          ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
            ∂(rademacherMeasure N d)) ^ (1 / p) =
        4 * p * Real.sqrt d *
          (∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
            ∂(rademacherMeasure N d)) ^ (1 / p) := by
      rw [Real.mul_rpow (by positivity) hQ_nn,
        Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hp0.ne', Real.rpow_one,
        show (p / 2) * (1 / p) = 1 / 2 by field_simp [hp0.ne'],
        ← Real.sqrt_eq_rpow]
    rwa [hX0_eq, hterm_eq] at hle1
  refine hpow.trans ?_
  calc (Fintype.card ι : ℝ) ^ ((p / 2 - 1) * (1 / p)) * 2 ^ ((p - 1) * (1 / p)) *
        (‖X0‖ ^ p + (4 * p) ^ p * (d : ℝ) ^ (p / 2) *
          ∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
            ∂(rademacherMeasure N d)) ^ (1 / p)
      ≤ (Fintype.card ι : ℝ) ^ ((p / 2 - 1) / p) * 2 ^ ((p - 1) / p) *
          (‖X0‖ + 4 * p * Real.sqrt d *
            (∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
              ∂(rademacherMeasure N d)) ^ (1 / p)) := by
        rw [mul_one_div, mul_one_div]
        gcongr

/-- `eLpNorm` form of `eLpNorm_rademacher_sum_le` for `2 ≤ p`. -/
theorem eLpNorm_toReal_rademacher_sum_le {N d : ℕ} {ι : Type*} [Fintype ι]
    (X0 : EuclideanSpace ℝ ι) (a : ℕ → RademacherSpace N d → Fin d → EuclideanSpace ℝ ι)
    (ha : ∀ j m ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ → a j ω₁ m = a j ω₂ m)
    {p : ℝ} (hp : 2 ≤ p) (k : ℕ) :
    (eLpNorm (fun ω ↦ X0 + ∑ j ∈ Finset.range k, ∑ m : Fin d, rademacherSign j m ω • a j ω m)
        (ENNReal.ofReal p) (rademacherMeasure N d)).toReal ≤
      (Fintype.card ι : ℝ) ^ ((p / 2 - 1) / p) * 2 ^ ((p - 1) / p) *
        (‖X0‖ + 4 * p * Real.sqrt d *
          (∫ ω, (∑ j ∈ Finset.range k, ∑ m : Fin d, ‖a j ω m‖ ^ 2) ^ (p / 2)
            ∂(rademacherMeasure N d)) ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  let f : RademacherSpace N d → EuclideanSpace ℝ ι :=
    fun ω ↦ X0 + ∑ j ∈ Finset.range k, ∑ m : Fin d, rademacherSign j m ω • a j ω m
  let sf : MeasureTheory.SimpleFunc (RademacherSpace N d) (EuclideanSpace ℝ ι) :=
    ⟨f, fun _ ↦ (Set.toFinite _).measurableSet, Set.toFinite _⟩
  have hf_mem : MemLp f (ENNReal.ofReal p) (rademacherMeasure N d) :=
    (integrable_norm_rpow_iff sf.stronglyMeasurable.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mp Integrable.of_finite
  have hnorm_eq : (eLpNorm f (ENNReal.ofReal p) (rademacherMeasure N d)).toReal =
      (∫ ω, ‖f ω‖ ^ p ∂(rademacherMeasure N d)) ^ (1 / p) := by
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hf_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hlint : (∫⁻ ω, ‖f ω‖ₑ ^ p ∂(rademacherMeasure N d)) =
        ENNReal.ofReal (∫ ω, ‖f ω‖ ^ p ∂(rademacherMeasure N d)) := by
      rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun ω ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hlint, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [hnorm_eq]
  exact rpow_integral_norm_rpow_rademacher_sum_le X0 a ha hp k

/-- Non-vacuity witness for the 1D Rademacher walk at horizon `N = 2` and exponent `p = 3`. -/
example :
    Martingale (rademacherWalk 2 1 1) (rademacherFiltration 2 1) (rademacherMeasure 2 1) ∧
    0 < ∫ ω, ‖rademacherWalk 2 1 1 2 ω‖ ^ (3 : ℝ) ∂(rademacherMeasure 2 1) := by
  refine ⟨martingale_rademacherWalk 2 1 1, ?_⟩
  rw [integral_rademacherMeasure_eq]
  simp only [smul_eq_mul, Nat.mul_one]
  refine mul_pos (by norm_num) ?_
  let ω₀ : RademacherSpace 2 1 := fun _ _ ↦ true
  have hwalk0 : rademacherWalk 2 1 1 2 ω₀ = WithLp.toLp 2 (fun (_ : Fin 1) ↦ (2 : ℝ)) := by
    ext i
    fin_cases i
    simp only [rademacherWalk, rademacherStepVec, rademacherSign, Order.lt_two_iff, ↓reduceIte,
      dite_eq_ite, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, zero_le,
      Std.le_refl, smul_add, one_smul, Fin.zero_eta, Fin.isValue, PiLp.add_apply, ω₀]
    norm_num
  have hpos : 0 < ‖rademacherWalk 2 1 1 2 ω₀‖ ^ (3 : ℝ) := by
    rw [hwalk0, show (WithLp.toLp 2 (fun (_ : Fin 1) ↦ (2 : ℝ)) : EuclideanSpace ℝ (Fin 1)) =
      (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) by ext i; fin_cases i; simp [EuclideanSpace.single]]
    norm_num
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (f := fun ω : RademacherSpace 2 1 ↦ ‖rademacherWalk 2 1 1 2 ω‖ ^ (3 : ℝ))
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ ω₀))

end PaperLib.HarmonicAnalysis
