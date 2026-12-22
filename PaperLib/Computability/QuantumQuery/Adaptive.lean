module

public import PaperLib.Computability.QuantumQuery.Composition
public import Mathlib.Analysis.MeanInequalitiesPow

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete $L_p$ Spaces and Coherent Adaptive Composition of Quantum Query Algorithms

This module provides two foundational building blocks for quantum query algorithms on finite
function classes in Heinrich's information-based complexity model:

1. Normalized discrete $L_p^{\mathcal{N}}$ norms, unit balls, and arithmetic mean summation
   (`discreteLpNorm`, `discreteLpBall`, `meanSum`), with monotonicity for
   $0 < p_1 \le p_2 \le \infty$.
2. Coherent deferred-measurement adaptive composition (`composeAdaptive`) combining a stage-1
   single-measurement quantum algorithm with an outcome-indexed family of stage-2 algorithms sharing
   the same query oracle into a single-measurement quantum algorithm with additive query complexity
   and exact conditional output law.

## Main declarations

- `QuantumQuery.discreteLpNorm`, `QuantumQuery.discreteLpBall`, `QuantumQuery.meanSum`:
  normalized discrete $L_p$ norm, unit ball, and arithmetic mean functional on a finite nonempty
  set, with `discreteLpNorm_mono`, `discreteLpBall_anti`, `abs_meanSum_le_discreteLpNorm`, and
  `abs_apply_le_of_mem_discreteLpBall`.
- `QuantumQuery.controlledRight`, `QuantumQuery.extendQuery`, `QuantumQuery.extendStateEquiv`,
  `QuantumQuery.castQubitHilbert`: unitary tensor/control and query-extension primitives.
- `QuantumQuery.composeAdaptive`, `QuantumQuery.composeAdaptive_query`,
  `QuantumQuery.composeAdaptive_numQueries`, `QuantumQuery.composeAdaptive_prob`,
  `QuantumQuery.composeAdaptive_prob_fintype`: coherent single-measurement adaptive composition.

## References

* Bernd Käßemodel, Tino Ullrich, *Quantum integration in Besov spaces with mixed smoothness*,
  arXiv:2610.17204 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal

namespace QuantumQuery

/-! ### Discrete $L_p^{\mathcal{N}}$ spaces and arithmetic mean summation -/

section DiscreteLp

/-- Normalized discrete $L_p$ norm on a finite nonempty type `ι`:
$\max_{x \in \iota} |f(x)|$ for $p = \infty$, and
$(|\iota|^{-1} \sum_{x \in \iota} |f(x)|^p)^{1/p}$ for $p < \infty$. -/
noncomputable def discreteLpNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ℝ≥0∞) (f : ι → ℝ) : ℝ :=
  if p = ⊤ then Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f x|)
  else ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal) ^ (1 / p.toReal)

/-- Unit ball $\{f : \iota \to \mathbb{R} \mid \|f\|_{L_p^\iota} \le 1\}$ of the normalized
discrete $L_p$ space on `ι`. -/
def discreteLpBall {ι : Type*} [Fintype ι] [Nonempty ι] (p : ℝ≥0∞) : Set (ι → ℝ) :=
  {f | discreteLpNorm p f ≤ 1}

/-- Normalized arithmetic mean summation functional
$S_\iota(f) = |\iota|^{-1} \sum_{x \in \iota} f(x)$. -/
noncomputable def meanSum {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, f x

theorem discreteLpNorm_def {ι : Type*} [Fintype ι] [Nonempty ι] (p : ℝ≥0∞) (f : ι → ℝ) :
    discreteLpNorm p f =
      if p = ⊤ then Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f x|)
      else ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal) ^ (1 / p.toReal) := rfl

theorem discreteLpBall_def {ι : Type*} [Fintype ι] [Nonempty ι] (p : ℝ≥0∞) :
    discreteLpBall (ι := ι) p = {f | discreteLpNorm p f ≤ 1} := rfl

theorem meanSum_def {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    meanSum f = (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, f x := rfl

@[simp]
theorem mem_discreteLpBall {ι : Type*} [Fintype ι] [Nonempty ι] (p : ℝ≥0∞) (f : ι → ℝ) :
    f ∈ discreteLpBall p ↔ discreteLpNorm p f ≤ 1 := Iff.rfl

@[simp]
theorem discreteLpNorm_top {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    discreteLpNorm ⊤ f = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f x|) := by
  simp [discreteLpNorm]

theorem discreteLpNorm_of_ne_top {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (f : ι → ℝ) :
    discreteLpNorm p f =
      ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal) ^ (1 / p.toReal) := by
  simp [discreteLpNorm, hp]

@[simp]
theorem meanSum_zero {ι : Type*} [Fintype ι] : meanSum (0 : ι → ℝ) = 0 := by
  simp [meanSum]

theorem meanSum_add {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    meanSum (f + g) = meanSum f + meanSum g := by
  simp [meanSum, Finset.sum_add_distrib, mul_add]

theorem meanSum_sub {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    meanSum (f - g) = meanSum f - meanSum g := by
  simp [meanSum, Finset.sum_sub_distrib, mul_sub]

theorem meanSum_smul {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    meanSum (c • f) = c * meanSum f := by
  simp [meanSum, ← Finset.mul_sum, mul_left_comm]

theorem meanSum_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    meanSum (fun _ : ι ↦ c) = c := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanSum_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN]

theorem discreteLpNorm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (p : ℝ≥0∞) (f : ι → ℝ) :
    0 ≤ discreteLpNorm p f := by
  by_cases hp : p = ⊤
  · subst hp; rw [discreteLpNorm_top]
    exact (abs_nonneg (f (Classical.arbitrary ι))).trans
      (Finset.le_sup' (fun x ↦ |f x|) (Finset.mem_univ _))
  · rw [discreteLpNorm_of_ne_top hp]
    exact Real.rpow_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) _

@[simp]
theorem discreteLpNorm_zero {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ≥0∞} (hp : p ≠ 0) :
    discreteLpNorm p (0 : ι → ℝ) = 0 := by
  by_cases htop : p = ⊤
  · subst htop; simp [discreteLpNorm]
  · rw [discreteLpNorm_of_ne_top htop]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    simp [Real.zero_rpow (ne_of_gt hp_pos), Real.zero_rpow (ne_of_gt (inv_pos.mpr hp_pos))]

theorem discreteLpNorm_neg {ι : Type*} [Fintype ι] [Nonempty ι] (p : ℝ≥0∞) (f : ι → ℝ) :
    discreteLpNorm p (-f) = discreteLpNorm p f := by
  simp [discreteLpNorm]

theorem discreteLpNorm_abs {ι : Type*} [Fintype ι] [Nonempty ι] (p : ℝ≥0∞) (f : ι → ℝ) :
    discreteLpNorm p (fun x ↦ |f x|) = discreteLpNorm p f := by
  simp [discreteLpNorm]

theorem discreteLpNorm_le_of_forall_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ≥0∞} (hp : 0 < p) (f : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) :
    discreteLpNorm p f ≤ M := by
  by_cases htop : p = ⊤
  · subst htop; rw [discreteLpNorm_top]; exact Finset.sup'_le _ _ fun x _ ↦ hf x
  · rw [discreteLpNorm_of_ne_top htop]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt hp) htop
    have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal ≤ M ^ p.toReal := by
      calc (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal
          ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, M ^ p.toReal :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
              Real.rpow_le_rpow (abs_nonneg _) (hf x) (le_of_lt hp_pos)) (by positivity)
        _ = M ^ p.toReal := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              inv_mul_cancel_left₀ (ne_of_gt hN)]
    calc ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p.toReal) ^ (1 / p.toReal)
        ≤ (M ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
            hsum (by positivity)
      _ = M := by rw [← Real.rpow_mul hM, mul_one_div_cancel (ne_of_gt hp_pos), Real.rpow_one]

/-- Monotonicity of normalized discrete $L_p$ norms for $0 < p_1 \le p_2 \le \infty$. -/
theorem discreteLpNorm_mono {ι : Type*} [Fintype ι] [Nonempty ι]
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 0 < p₁) (hle : p₁ ≤ p₂) (f : ι → ℝ) :
    discreteLpNorm p₁ f ≤ discreteLpNorm p₂ f := by
  have hp₁_ne0 : p₁ ≠ 0 := ne_of_gt hp₁
  by_cases htop₂ : p₂ = ⊤
  · subst htop₂
    exact discreteLpNorm_le_of_forall_le hp₁ f (discreteLpNorm_nonneg ⊤ f) fun x ↦ by
      rw [discreteLpNorm_top]; exact Finset.le_sup' (fun y ↦ |f y|) (Finset.mem_univ x)
  · have htop₁ : p₁ ≠ ⊤ := ne_top_of_le_ne_top htop₂ hle
    rw [discreteLpNorm_of_ne_top htop₁, discreteLpNorm_of_ne_top htop₂]
    have hp1_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁_ne0 htop₁
    have hp12 : p₁.toReal ≤ p₂.toReal := (ENNReal.toReal_le_toReal htop₁ htop₂).mpr hle
    have hp2_pos : 0 < p₂.toReal := lt_of_lt_of_le hp1_pos hp12
    have hq : 1 ≤ p₂.toReal / p₁.toReal := (one_le_div hp1_pos).mpr hp12
    have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    let w : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
    let z : ι → ℝ := fun x ↦ |f x| ^ p₁.toReal
    have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hN)]
    have hjensen := Real.arith_mean_le_rpow_mean Finset.univ w z
      (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hq
    have hLHS : ∑ i ∈ Finset.univ, w i * z i =
        (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p₁.toReal := by simp [w, z, Finset.mul_sum]
    have hRHS : ∑ i ∈ Finset.univ, w i * z i ^ (p₂.toReal / p₁.toReal) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p₂.toReal := by
      simp only [w, z, ← Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (ne_of_gt hp1_pos)]
    rw [hLHS, hRHS] at hjensen
    calc ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p₁.toReal) ^ (1 / p₁.toReal)
        ≤ (((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p₂.toReal) ^
            (1 / (p₂.toReal / p₁.toReal))) ^ (1 / p₁.toReal) :=
          Real.rpow_le_rpow (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
            hjensen (by positivity)
      _ = ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ p₂.toReal) ^ (1 / p₂.toReal) := by
          rw [← Real.rpow_mul (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))]
          congr 1; field_simp [ne_of_gt hp1_pos, ne_of_gt hp2_pos]

/-- Antitonicity of normalized discrete $L_p$ unit balls: $L_{p_2}^\iota \subseteq L_{p_1}^\iota$
on unit balls for $0 < p_1 \le p_2$. -/
theorem discreteLpBall_anti {ι : Type*} [Fintype ι] [Nonempty ι]
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 0 < p₁) (hle : p₁ ≤ p₂) :
    discreteLpBall (ι := ι) p₂ ⊆ discreteLpBall (ι := ι) p₁ :=
  fun f hf ↦ (discreteLpNorm_mono hp₁ hle f).trans hf

theorem discreteLpNorm_one {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    discreteLpNorm 1 f = (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| := by
  rw [discreteLpNorm_of_ne_top ENNReal.one_ne_top]; simp

theorem abs_meanSum_le_discreteLpNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ι → ℝ) :
    |meanSum f| ≤ discreteLpNorm p f := by
  calc |meanSum f|
      = |(Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, f x| := rfl
    _ = (Fintype.card ι : ℝ)⁻¹ * |∑ x : ι, f x| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = discreteLpNorm 1 f := (discreteLpNorm_one f).symm
    _ ≤ discreteLpNorm p f := discreteLpNorm_mono zero_lt_one hp f

theorem abs_apply_le_of_mem_discreteLpBall {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ι → ℝ} (hf : f ∈ discreteLpBall p) (x : ι) :
    |f x| ≤ (Fintype.card ι : ℝ) ^ (1 / p.toReal) := by
  by_cases htop : p = ⊤
  · subst htop
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero]
    rw [mem_discreteLpBall, discreteLpNorm_top] at hf
    exact (Finset.le_sup' (fun y ↦ |f y|) (Finset.mem_univ x)).trans hf
  · rw [mem_discreteLpBall, discreteLpNorm_of_ne_top htop] at hf
    have hp1 : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hp
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
    have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hsingle : |f x| ^ p.toReal ≤ ∑ y : ι, |f y| ^ p.toReal :=
      Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (abs_nonneg (f y)) _) (Finset.mem_univ x)
    have hbase : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ y : ι, |f y| ^ p.toReal :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hsum_le : (Fintype.card ι : ℝ)⁻¹ * ∑ y : ι, |f y| ^ p.toReal ≤ 1 := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hf (le_of_lt hp_pos)
      rwa [Real.one_rpow, ← Real.rpow_mul hbase, one_div_mul_cancel (ne_of_gt hp_pos),
        Real.rpow_one] at hpow
    have hfx_pow : |f x| ^ p.toReal ≤ Fintype.card ι := by
      have := (mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr (le_of_lt hN))).trans hsum_le
      rwa [inv_mul_le_iff₀ hN, mul_one] at this
    calc |f x| = (|f x| ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (ne_of_gt hp_pos), Real.rpow_one]
      _ ≤ (Fintype.card ι : ℝ) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hfx_pow (by positivity)

end DiscreteLp

/-! ### Coherent deferred-measurement adaptive composition -/

section AdaptiveComposition

/-- Block-diagonal controlled unitary operator $\sum_{b \in \beta} U(b) \otimes |b\rangle\langle b|$
on `EuclideanSpace ℂ (α × β)`. -/
noncomputable def controlledRight {α β : Type*} [Fintype α] [Fintype β]
    (U : β → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)) :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) where
  toFun v := WithLp.toLp 2 (fun p ↦ (U p.2 (WithLp.toLp 2 (fun a ↦ v.ofLp (a, p.2)))).ofLp p.1)
  invFun v :=
    WithLp.toLp 2 (fun p ↦ ((U p.2).symm (WithLp.toLp 2 (fun a ↦ v.ofLp (a, p.2)))).ofLp p.1)
  map_add' v w := by
    ext ⟨a, b⟩
    change (U b (WithLp.toLp 2 (fun a' ↦ v.ofLp (a', b)) +
        WithLp.toLp 2 (fun a' ↦ w.ofLp (a', b)))).ofLp a = _
    rw [map_add]; rfl
  map_smul' c v := by
    ext ⟨a, b⟩
    change (U b (c • WithLp.toLp 2 (fun a' ↦ v.ofLp (a', b)))).ofLp a = _
    rw [map_smul]; rfl
  left_inv v := by ext ⟨a, b⟩; simp
  right_inv v := by ext ⟨a, b⟩; simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h := EuclideanSpace.norm_sq_eq (U b (WithLp.toLp 2 (fun a ↦ v.ofLp (a, b))))
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq] at h
    exact h.symm

@[simp]
theorem controlledRight_slice {α β : Type*} [Fintype α] [Fintype β]
    (U : β → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (v : EuclideanSpace ℂ (α × β)) (b : β) :
    WithLp.toLp 2 (fun a ↦ (controlledRight U v).ofLp (a, b)) =
      U b (WithLp.toLp 2 (fun a ↦ v.ofLp (a, b))) := by
  ext a; rfl

@[simp]
theorem tensorRight_slice {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (v : EuclideanSpace ℂ (α × β)) (b : β) :
    WithLp.toLp 2 (fun a ↦ (tensorRight U v).ofLp (a, b)) =
      U (WithLp.toLp 2 (fun a ↦ v.ofLp (a, b))) := by
  ext a; rfl

/-- Extend a quantum query `Q` by `d` untouched ancilla qubits. -/
def extendQuery {D R : Type*} (Q : QuantumQuery D R) (d : ℕ) : QuantumQuery D R where
  m := Q.m + d
  m' := Q.m'
  m'' := Q.m''
  hm := le_trans Q.hm (Nat.le_add_right Q.m d)
  Z := Q.Z
  hZ := Q.hZ
  τ := Q.τ
  β := Q.β

@[simp]
theorem extendQuery_m {D R : Type*} (Q : QuantumQuery D R) (d : ℕ) :
    (extendQuery Q d).m = Q.m + d := rfl

/-- Auxiliary register equivalence splitting the extended ancilla bits. -/
def extendAuxEquiv {D R : Type*} (Q : QuantumQuery D R) (d : ℕ) :
    Fin (2 ^ (Q.m - Q.m' - Q.m'')) × Fin (2 ^ d) ≃
      Fin (2 ^ ((extendQuery Q d).m - (extendQuery Q d).m' - (extendQuery Q d).m'')) :=
  finProdFinEquiv.trans (finCongr (by
    change 2 ^ (Q.m - Q.m' - Q.m'') * 2 ^ d = 2 ^ (Q.m + d - Q.m' - Q.m'')
    rw [← pow_add]; congr 1; have := Q.hm; omega))

/-- Register equivalence identifying `Fin (2 ^ (Q.m + d))` with `Fin (2 ^ Q.m) × Fin (2 ^ d)`
compatibly with `registerEquiv`. -/
def extendStateEquiv {D R : Type*} (Q : QuantumQuery D R) (d : ℕ) :
    Fin (2 ^ Q.m) × Fin (2 ^ d) ≃ Fin (2 ^ (extendQuery Q d).m) where
  toFun p :=
    (registerEquiv (extendQuery Q d).hm).symm
      ((registerEquiv Q.hm p.1).1, (registerEquiv Q.hm p.1).2.1,
        extendAuxEquiv Q d ((registerEquiv Q.hm p.1).2.2, p.2))
  invFun k :=
    ((registerEquiv Q.hm).symm
        ((registerEquiv (extendQuery Q d).hm k).1,
          (registerEquiv (extendQuery Q d).hm k).2.1,
          ((extendAuxEquiv Q d).symm (registerEquiv (extendQuery Q d).hm k).2.2).1),
      ((extendAuxEquiv Q d).symm (registerEquiv (extendQuery Q d).hm k).2.2).2)
  left_inv := fun ⟨s, anc⟩ ↦ by
    dsimp only
    rw [registerEquiv_symm_apply, (extendAuxEquiv Q d).symm_apply_apply]
    ext <;> simp
  right_inv k := by
    dsimp only
    rw [registerEquiv_symm_apply, (extendAuxEquiv Q d).apply_symm_apply]
    exact (registerEquiv (extendQuery Q d).hm).symm_apply_apply k

theorem extendQuery_queryPerm_apply {D R : Type*} (Q : QuantumQuery D R) (d : ℕ)
    (f : D → R) (s : Fin (2 ^ Q.m)) (anc : Fin (2 ^ d)) :
    (extendQuery Q d).queryPerm f (extendStateEquiv Q d (s, anc)) =
      extendStateEquiv Q d (Q.queryPerm f s, anc) := by
  obtain ⟨⟨i, x, y⟩, rfl⟩ := (registerEquiv Q.hm).symm.surjective s
  have hreg : ∀ i' x' y',
      extendStateEquiv Q d ((registerEquiv Q.hm).symm (i', x', y'), anc) =
        (registerEquiv (extendQuery Q d).hm).symm (i', x', extendAuxEquiv Q d (y', anc)) := by
    intro i' x' y'
    dsimp only [extendStateEquiv, Equiv.coe_fn_mk]
    rw [registerEquiv_symm_apply]
  by_cases hi : i ∈ Q.Z
  · rw [hreg i x y, Q.queryPerm_apply_register_mem f hi x y, hreg]
    exact (extendQuery Q d).queryPerm_apply_register_mem f hi x (extendAuxEquiv Q d (y, anc))
  · rw [hreg i x y, Q.queryPerm_apply_register_notMem f hi x y, hreg]
    exact (extendQuery Q d).queryPerm_apply_register_notMem f hi x (extendAuxEquiv Q d (y, anc))

theorem extendQuery_unitary_conj {D R : Type*} (Q : QuantumQuery D R) (d : ℕ) (f : D → R) :
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (extendStateEquiv Q d)).trans
      ((extendQuery Q d).unitary f)).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (extendStateEquiv Q d)).symm =
      tensorRight (Q.unitary f) := by
  have hsymm : ∀ s' anc',
      ((extendQuery Q d).queryPerm f).symm (extendStateEquiv Q d (s', anc')) =
        extendStateEquiv Q d ((Q.queryPerm f).symm s', anc') := by
    intro s' anc'
    apply ((extendQuery Q d).queryPerm f).injective
    rw [Equiv.apply_symm_apply, extendQuery_queryPerm_apply, Equiv.apply_symm_apply]
  rw [(extendQuery Q d).unitary_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    piLpCongrLeft_trans_eq, piLpCongrLeft_trans_eq]
  ext v ⟨s, anc⟩
  have h1 : (tensorRight (Q.unitary f) v).ofLp (s, anc) =
      (Q.unitary f (WithLp.toLp 2 (fun a ↦ v.ofLp (a, anc)))).ofLp s := by
    have := congrArg (fun w : QubitHilbert Q.m ↦ w.ofLp s) (tensorRight_slice (Q.unitary f) v anc)
    exact this
  rw [h1]
  simp only [Q.unitary_def, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
  rw [hsymm, Equiv.symm_apply_apply]

theorem evalBlockSeq_controlledRight_slice {α β : Type*} [Fintype α] [Fintype β]
    (B : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    (t : ℕ) → (U : β → Fin (t + 1) → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)) →
    (v : EuclideanSpace ℂ (α × β)) → (b : β) →
    WithLp.toLp 2 (fun a ↦
        (evalBlockSeq (tensorRight B) t (fun r ↦ controlledRight (fun b' ↦ U b' r)) v).ofLp
          (a, b)) =
      evalBlockSeq B t (U b) (WithLp.toLp 2 (fun a ↦ v.ofLp (a, b)))
  | 0, U, v, b => by simp [evalBlockSeq_zero]
  | s + 1, U, v, b => by
    rw [evalBlockSeq_succ, evalBlockSeq_succ]
    simp only [LinearIsometryEquiv.trans_apply, controlledRight_slice, tensorRight_slice]
    rw [evalBlockSeq_controlledRight_slice B s (fun b' r ↦ U b' r.castSucc) v b]

theorem evalBlockSeq_first_trans {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B S : H ≃ₗᵢ[ℂ] H) :
    (t : ℕ) → (W : Fin (t + 1) → (H ≃ₗᵢ[ℂ] H)) →
    evalBlockSeq B t (fun r ↦ if r.val = 0 then S.trans (W 0) else W r) =
      S.trans (evalBlockSeq B t W)
  | 0, W => by simp [evalBlockSeq_zero]
  | s + 1, W => by
    rw [evalBlockSeq_succ, evalBlockSeq_succ]
    have hcast : (fun j : Fin (s + 1) ↦
        if j.castSucc.val = 0 then S.trans (W 0) else W j.castSucc) =
        fun j : Fin (s + 1) ↦
          if j.val = 0 then S.trans ((fun r : Fin (s + 1) ↦ W r.castSucc) 0)
          else W j.castSucc := by
      funext j; simp
    have hlast : (if (Fin.last (s + 1)).val = 0 then S.trans (W 0) else W (Fin.last (s + 1))) =
        W (Fin.last (s + 1)) := by simp
    rw [hcast, hlast, evalBlockSeq_first_trans B S s (fun r ↦ W r.castSucc)]
    ext x; rfl

/-- Canonical unitary congruence between `QubitHilbert m₁` and `QubitHilbert m₂` induced by an
equality `m₁ = m₂`. -/
noncomputable def castQubitHilbert {m₁ m₂ : ℕ} (hm : m₁ = m₂) :
    QubitHilbert m₁ ≃ₗᵢ[ℂ] QubitHilbert m₂ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by rw [hm]))

@[simp]
theorem castQubitHilbert_refl (m : ℕ) :
    castQubitHilbert (rfl : m = m) = LinearIsometryEquiv.refl ℂ _ := by
  ext v i; simp [castQubitHilbert, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem evalOpAux_eq_evalBlockSeq {D R : Type*} (Q : QuantumQuery D R) (f : D → R) :
    (n : ℕ) → (U : Fin (n + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)) →
    evalOpAux Q f n U = evalBlockSeq (Q.unitary f) n U
  | 0, _ => rfl
  | n + 1, U => by
    rw [evalOpAux_succ, evalBlockSeq_succ, evalOpAux_eq_evalBlockSeq Q f n (fun j ↦ U j.castSucc)]

theorem evalBlockSeq_conj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : H₁ ≃ₗᵢ[ℂ] H₂) (B₁ : H₁ ≃ₗᵢ[ℂ] H₁) (B₂ : H₂ ≃ₗᵢ[ℂ] H₂)
    (hB : (Φ.trans B₂).trans Φ.symm = B₁) :
    (t : ℕ) → (V : Fin (t + 1) → (H₁ ≃ₗᵢ[ℂ] H₁)) →
    evalBlockSeq B₂ t (fun r ↦ (Φ.symm.trans (V r)).trans Φ) =
      (Φ.symm.trans (evalBlockSeq B₁ t V)).trans Φ
  | 0, _ => rfl
  | s + 1, V => by
    rw [evalBlockSeq_succ, evalBlockSeq_succ,
      evalBlockSeq_conj Φ B₁ B₂ hB s (fun j ↦ V j.castSucc)]
    ext x
    simp only [LinearIsometryEquiv.trans_apply]
    have hB_apply : ∀ y, Φ.symm (B₂ (Φ y)) = B₁ y := fun y ↦ by rw [← hB]; rfl
    rw [hB_apply]

private lemma evalBlockSeq_castAlg {D R G : Type*} {Q₀ : QuantumQuery D R} {n₂ : ℕ}
    (B : QuantumAlgorithm D R G) (hQ : B.query = Q₀) (hn : B.numQueries = n₂) (f : D → R) :
    evalBlockSeq (Q₀.unitary f) n₂
      (fun r ↦ ((castQubitHilbert (congrArg QuantumQuery.m hQ)).symm.trans
        (B.unitaries (r.cast (by rw [hn])))).trans
        (castQubitHilbert (congrArg QuantumQuery.m hQ)))
      (EuclideanSpace.single (Fin.cast (by rw [hQ]) B.initState) 1) =
      castQubitHilbert (congrArg QuantumQuery.m hQ) (B.finalState f) := by
  rcases B with ⟨QB, nB, UB, initB, outB⟩
  dsimp only at hQ hn; subst hQ; subst hn
  rw [QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def, evalOpAux_eq_evalBlockSeq]
  simp only [Fin.cast_refl, id_eq, castQubitHilbert_refl]
  have hU : (fun r : Fin (nB + 1) ↦
      ((LinearIsometryEquiv.refl ℂ (QubitHilbert QB.m)).symm.trans (UB r)).trans
        (LinearIsometryEquiv.refl ℂ (QubitHilbert QB.m))) = UB := by
    funext r; ext v i; rfl
  rw [hU]; rfl

private lemma sum_norm_sq_castAlg {D R G : Type*} {Q₀ : QuantumQuery D R}
    (B : QuantumAlgorithm D R G) (hQ : B.query = Q₀) (f : D → R) (C : Set G)
    [DecidablePred (· ∈ C)] :
    ∑ b₂ ∈ Finset.univ.filter (fun b₂ : Fin (2 ^ Q₀.m) ↦ B.output (Fin.cast (by rw [hQ]) b₂) ∈ C),
      ‖(castQubitHilbert (congrArg QuantumQuery.m hQ) (B.finalState f)).ofLp b₂‖ ^ 2 =
      B.prob f C := by
  rcases B with ⟨QB, nB, UB, initB, outB⟩
  dsimp only at hQ; subst hQ
  rw [QuantumAlgorithm.prob_def]
  simp only [Fin.cast_refl, id_eq, castQubitHilbert_refl]
  rfl

/-- Coherent deferred-measurement adaptive composition of a stage-1 quantum algorithm `A₁` (with
query `Q` and `n₁` queries) and an outcome-indexed family `A₂ : Ω → QuantumAlgorithm D R G` sharing
query `Q` and query count `n₂`. The composite single-measurement algorithm makes `n₁ + n₂` queries
to `extendQuery Q Q.m`. -/
noncomputable def composeAdaptive {D R Ω G : Type*}
    (Q : QuantumQuery D R) {n₁ n₂ : ℕ}
    (A₁ : QuantumAlgorithm D R Ω) (hQ₁ : A₁.query = Q) (hn₁ : A₁.numQueries = n₁)
    (A₂ : Ω → QuantumAlgorithm D R G)
    (hQ₂ : ∀ ω, (A₂ ω).query = Q) (hn₂ : ∀ ω, (A₂ ω).numQueries = n₂) :
    QuantumAlgorithm D R G := by
  let Q' := extendQuery Q Q.m
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (extendStateEquiv Q Q.m)
  let U₁ (r : Fin (n₁ + 1)) : QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m :=
    ((castQubitHilbert (congrArg QuantumQuery.m hQ₁)).symm.trans
      (A₁.unitaries (r.cast (by rw [hn₁])))).trans
      (castQubitHilbert (congrArg QuantumQuery.m hQ₁))
  let U₂ (ω : Ω) (r : Fin (n₂ + 1)) : QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m :=
    ((castQubitHilbert (congrArg QuantumQuery.m (hQ₂ ω))).symm.trans
      ((A₂ ω).unitaries (r.cast (by rw [hn₂ ω])))).trans
      (castQubitHilbert (congrArg QuantumQuery.m (hQ₂ ω)))
  let init₁ : Fin (2 ^ Q.m) := Fin.cast (by rw [hQ₁]) A₁.initState
  let init₂ (ω : Ω) : Fin (2 ^ Q.m) := Fin.cast (by rw [hQ₂ ω]) (A₂ ω).initState
  let out₁ (b₁ : Fin (2 ^ Q.m)) : Ω := A₁.output (Fin.cast (by rw [hQ₁]) b₁)
  let out₂ (ω : Ω) (b₂ : Fin (2 ^ Q.m)) : G := (A₂ ω).output (Fin.cast (by rw [hQ₂ ω]) b₂)
  let zeroQ : Fin (2 ^ Q.m) := 0
  let swapInitPerm : Equiv.Perm (Fin (2 ^ Q.m) × Fin (2 ^ Q.m)) :=
    { toFun := fun ⟨b₁, b₂⟩ ↦ (addMod b₂ (init₂ (out₁ b₁)), b₁)
      invFun := fun ⟨c, b₁⟩ ↦ (b₁, subMod c (init₂ (out₁ b₁)))
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
  let swapInitU := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapInitPerm
  let stage1Seq : Fin (n₁ + 1) → (QubitHilbert Q'.m ≃ₗᵢ[ℂ] QubitHilbert Q'.m) :=
    fun r ↦ (Φ.symm.trans (tensorRight (U₁ r))).trans Φ
  let stage2Seq : Fin (n₂ + 1) → (QubitHilbert Q'.m ≃ₗᵢ[ℂ] QubitHilbert Q'.m) :=
    fun r ↦
      if r.val = 0 then
        (Φ.symm.trans (swapInitU.trans (controlledRight (fun b₁ ↦ U₂ (out₁ b₁) 0)))).trans Φ
      else
        (Φ.symm.trans (controlledRight (fun b₁ ↦ U₂ (out₁ b₁) r))).trans Φ
  exact {
    query := Q'
    numQueries := n₁ + n₂
    unitaries := appendUnitaries stage1Seq stage2Seq
    initState := extendStateEquiv Q Q.m (init₁, zeroQ)
    output := fun k ↦
      let p := (extendStateEquiv Q Q.m).symm k
      out₂ (out₁ p.2) p.1
  }

@[simp]
theorem composeAdaptive_query {D R Ω G : Type*}
    (Q : QuantumQuery D R) {n₁ n₂ : ℕ}
    (A₁ : QuantumAlgorithm D R Ω) (hQ₁ : A₁.query = Q) (hn₁ : A₁.numQueries = n₁)
    (A₂ : Ω → QuantumAlgorithm D R G)
    (hQ₂ : ∀ ω, (A₂ ω).query = Q) (hn₂ : ∀ ω, (A₂ ω).numQueries = n₂) :
    (composeAdaptive Q A₁ hQ₁ hn₁ A₂ hQ₂ hn₂).query = extendQuery Q Q.m := rfl

@[simp]
theorem composeAdaptive_numQueries {D R Ω G : Type*}
    (Q : QuantumQuery D R) {n₁ n₂ : ℕ}
    (A₁ : QuantumAlgorithm D R Ω) (hQ₁ : A₁.query = Q) (hn₁ : A₁.numQueries = n₁)
    (A₂ : Ω → QuantumAlgorithm D R G)
    (hQ₂ : ∀ ω, (A₂ ω).query = Q) (hn₂ : ∀ ω, (A₂ ω).numQueries = n₂) :
    (composeAdaptive Q A₁ hQ₁ hn₁ A₂ hQ₂ hn₂).numQueries = n₁ + n₂ := rfl

/-- Output distribution of `composeAdaptive`: measuring the single-measurement composite algorithm
reproduces the exact two-stage conditional law
$\sum_{\omega \in \mathrm{im}(\varphi_1)} \Pr[A_1(f) = \omega] \cdot \Pr[A_2(\omega)(f) \in C]$. -/
theorem composeAdaptive_prob {D R Ω G : Type*} [DecidableEq Ω]
    (Q : QuantumQuery D R) {n₁ n₂ : ℕ}
    (A₁ : QuantumAlgorithm D R Ω) (hQ₁ : A₁.query = Q) (hn₁ : A₁.numQueries = n₁)
    (A₂ : Ω → QuantumAlgorithm D R G)
    (hQ₂ : ∀ ω, (A₂ ω).query = Q) (hn₂ : ∀ ω, (A₂ ω).numQueries = n₂)
    (f : D → R) (C : Set G) :
    (composeAdaptive Q A₁ hQ₁ hn₁ A₂ hQ₂ hn₂).prob f C =
      ∑ ω ∈ Finset.univ.image A₁.output, A₁.prob f {ω} * (A₂ ω).prob f C := by
  classical
  cases hQ₁; cases hn₁
  let A_comp := composeAdaptive A₁.query A₁ rfl rfl A₂ hQ₂ hn₂
  let Q₀ := A₁.query; let Q' := extendQuery Q₀ Q₀.m
  let e := extendStateEquiv Q₀ Q₀.m; let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let U₂ (ω : Ω) (r : Fin (n₂ + 1)) : QubitHilbert Q₀.m ≃ₗᵢ[ℂ] QubitHilbert Q₀.m :=
    ((castQubitHilbert (congrArg QuantumQuery.m (hQ₂ ω))).symm.trans
      ((A₂ ω).unitaries (r.cast (by rw [hn₂ ω])))).trans
      (castQubitHilbert (congrArg QuantumQuery.m (hQ₂ ω)))
  let init₂ (ω : Ω) : Fin (2 ^ Q₀.m) := Fin.cast (by rw [hQ₂ ω]) (A₂ ω).initState
  let out₂ (ω : Ω) (b₂ : Fin (2 ^ Q₀.m)) : G := (A₂ ω).output (Fin.cast (by rw [hQ₂ ω]) b₂)
  let zeroQ : Fin (2 ^ Q₀.m) := 0
  let swapInitPerm : Equiv.Perm (Fin (2 ^ Q₀.m) × Fin (2 ^ Q₀.m)) :=
    { toFun := fun ⟨b₁, b₂⟩ ↦ (addMod b₂ (init₂ (A₁.output b₁)), b₁)
      invFun := fun ⟨c, b₁⟩ ↦ (b₁, subMod c (init₂ (A₁.output b₁)))
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
  let swapInitU := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapInitPerm
  have hB : (Φ.trans (Q'.unitary f)).trans Φ.symm = tensorRight (Q₀.unitary f) :=
    extendQuery_unitary_conj Q₀ Q₀.m f
  have hfinal_slice : ∀ b₁ : Fin (2 ^ Q₀.m),
      WithLp.toLp 2 (fun b₂ ↦ (Φ.symm (A_comp.finalState f)).ofLp (b₂, b₁)) =
        (A₁.finalState f).ofLp b₁ •
          castQubitHilbert (congrArg QuantumQuery.m (hQ₂ (A₁.output b₁)))
            ((A₂ (A₁.output b₁)).finalState f) := by
    intro b₁
    have hinit : EuclideanSpace.single A_comp.initState (1 : ℂ) =
        Φ (embedAncilla zeroQ (EuclideanSpace.single A₁.initState 1)) := by
      rw [embedAncilla_single]
      exact (EuclideanSpace.piLpCongrLeft_single e (A₁.initState, zeroQ) 1).symm
    have heval : A_comp.finalState f =
        evalOpAux Q' f (A₁.numQueries + n₂) A_comp.unitaries
          (Φ (embedAncilla zeroQ (EuclideanSpace.single A₁.initState 1))) := by
      rw [QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def, hinit]; rfl
    change WithLp.toLp 2 (fun b₂ ↦ (Φ.symm (A_comp.finalState f)).ofLp (b₂, b₁)) = _
    rw [heval]
    let V₂ : Fin (n₂ + 1) →
        (EuclideanSpace ℂ (Fin (2 ^ Q₀.m) × Fin (2 ^ Q₀.m)) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (Fin (2 ^ Q₀.m) × Fin (2 ^ Q₀.m))) :=
      fun r ↦ if r.val = 0 then
        swapInitU.trans (controlledRight (fun b₁' ↦ U₂ (A₁.output b₁') 0))
      else controlledRight (fun b₁' ↦ U₂ (A₁.output b₁') r)
    have hU_eq : A_comp.unitaries = appendUnitaries
        (fun r : Fin (A₁.numQueries + 1) ↦ (Φ.symm.trans (tensorRight (A₁.unitaries r))).trans Φ)
        (fun r : Fin (n₂ + 1) ↦ (Φ.symm.trans (V₂ r)).trans Φ) := by
      dsimp only [A_comp, composeAdaptive]
      refine congrArg₂ appendUnitaries ?_ ?_
      · funext r
        have hr : ((castQubitHilbert (rfl : Q₀.m = Q₀.m)).symm.trans
            (A₁.unitaries r)).trans (castQubitHilbert rfl) = A₁.unitaries r := by
          ext x j; simp [castQubitHilbert_refl]; rfl
        exact congrArg (fun T ↦ (Φ.symm.trans (tensorRight T)).trans Φ) hr
      · funext r; dsimp only [V₂]; split_ifs <;> rfl
    rw [hU_eq, evalOpAux_appendUnitaries, evalOpAux_eq_evalBlockSeq, evalOpAux_eq_evalBlockSeq,
      evalBlockSeq_conj Φ (tensorRight (Q₀.unitary f)) (Q'.unitary f) hB,
      evalBlockSeq_conj Φ (tensorRight (Q₀.unitary f)) (Q'.unitary f) hB]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    have hstage1 : ∀ (t : ℕ) (Ut : Fin (t + 1) → _) (v : QubitHilbert Q₀.m),
        evalBlockSeq (tensorRight (Q₀.unitary f)) t (fun r ↦ tensorRight (Ut r))
          (embedAncilla zeroQ v) =
          embedAncilla zeroQ (evalBlockSeq (Q₀.unitary f) t Ut v) := by
      intro t; induction t with
      | zero => intro Ut v; simp [evalBlockSeq_zero, tensorRight_embedAncilla]
      | succ s ih =>
        intro Ut v; rw [evalBlockSeq_succ, evalBlockSeq_succ]
        simp only [LinearIsometryEquiv.trans_apply]
        rw [ih (fun j ↦ Ut j.castSucc) v, tensorRight_embedAncilla, tensorRight_embedAncilla]
    rw [hstage1 A₁.numQueries A₁.unitaries (EuclideanSpace.single A₁.initState 1),
      ← evalOpAux_eq_evalBlockSeq, ← QuantumAlgorithm.evalOp_def, ← QuantumAlgorithm.finalState_def,
      evalBlockSeq_first_trans (tensorRight (Q₀.unitary f)) swapInitU n₂
        (fun r ↦ controlledRight (fun b₁' ↦ U₂ (A₁.output b₁') r)),
      LinearIsometryEquiv.trans_apply,
      evalBlockSeq_controlledRight_slice (Q₀.unitary f) n₂ (fun b₁' ↦ U₂ (A₁.output b₁'))]
    have hswap_slice : WithLp.toLp 2 (fun c ↦
          (swapInitU (embedAncilla zeroQ (A₁.finalState f))).ofLp (c, b₁)) =
        (A₁.finalState f).ofLp b₁ • EuclideanSpace.single (init₂ (A₁.output b₁)) 1 := by
      have hemb : ∀ (v : QubitHilbert Q₀.m) (a b : Fin (2 ^ Q₀.m)),
          (embedAncilla zeroQ v).ofLp (a, b) = if b = zeroQ then v.ofLp a else 0 := fun v a b ↦ by
        change @ite ℂ (b = zeroQ) (Classical.propDecidable _) (v.ofLp a) 0 =
          if b = zeroQ then v.ofLp a else 0
        by_cases hb : b = zeroQ <;> simp [hb]
      ext c
      have hsub_val : (swapInitU (embedAncilla zeroQ (A₁.finalState f))).ofLp (c, b₁) =
          if subMod c (init₂ (A₁.output b₁)) = zeroQ then (A₁.finalState f).ofLp b₁ else 0 := by
        simp only [swapInitU, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          swapInitPerm, Equiv.coe_fn_symm_mk]
        exact hemb (A₁.finalState f) b₁ (subMod c (init₂ (A₁.output b₁)))
      rw [WithLp.ofLp_toLp, hsub_val]
      simp only [PiLp.smul_apply, EuclideanSpace.single, smul_eq_mul]
      have hiff : subMod c (init₂ (A₁.output b₁)) = zeroQ ↔ c = init₂ (A₁.output b₁) := by
        constructor
        · intro h
          have hadd := congrArg (fun z ↦ addMod z (init₂ (A₁.output b₁))) h
          rw [addMod_subMod] at hadd; exact hadd.trans (addMod_zero_left _)
        · rintro rfl; exact subMod_self _
      by_cases hc : c = init₂ (A₁.output b₁)
      · subst hc; simp [zeroQ]
      · simp [hc, hiff]
    rw [hswap_slice, map_smul, evalBlockSeq_castAlg (A₂ (A₁.output b₁)) (hQ₂ _) (hn₂ _) f]
  change A_comp.prob f C = _
  rw [A_comp.prob_def, Finset.sum_filter]
  rw [show (∑ a : Fin (2 ^ A_comp.query.m),
      if A_comp.output a ∈ C then ‖(A_comp.finalState f).ofLp a‖ ^ 2 else 0) =
      ∑ p : Fin (2 ^ Q₀.m) × Fin (2 ^ Q₀.m),
        if A_comp.output (e p) ∈ C then ‖(A_comp.finalState f).ofLp (e p)‖ ^ 2 else 0 from
      (Equiv.sum_comp e (fun a ↦
        if A_comp.output a ∈ C then ‖(A_comp.finalState f).ofLp a‖ ^ 2 else 0)).symm,
    Fintype.sum_prod_type_right]
  have hcomp_sum :
      (∑ y : Fin (2 ^ Q₀.m), ∑ x : Fin (2 ^ Q₀.m),
          if A_comp.output (e (x, y)) ∈ C then ‖(A_comp.finalState f).ofLp (e (x, y))‖ ^ 2 else 0) =
      ∑ b₁ : Fin (2 ^ Q₀.m), ‖(A₁.finalState f).ofLp b₁‖ ^ 2 * (A₂ (A₁.output b₁)).prob f C := by
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    have hout : ∀ b₂, A_comp.output (e (b₂, b₁)) = out₂ (A₁.output b₁) b₂ := fun b₂ ↦ by
      dsimp only [A_comp, composeAdaptive, e, Q₀, out₂]; rw [Equiv.symm_apply_apply]; rfl
    have hamp : ∀ b₂, (A_comp.finalState f).ofLp (e (b₂, b₁)) =
        ((A₁.finalState f).ofLp b₁ •
          castQubitHilbert (congrArg QuantumQuery.m (hQ₂ (A₁.output b₁)))
            ((A₂ (A₁.output b₁)).finalState f)).ofLp b₂ := fun b₂ ↦ by
      have h := congrArg (fun w : QubitHilbert Q₀.m ↦ w.ofLp b₂) (hfinal_slice b₁)
      have hΦ : (Φ.symm (A_comp.finalState f)).ofLp (b₂, b₁) =
          (A_comp.finalState f).ofLp (e (b₂, b₁)) := by
        let w : EuclideanSpace ℂ (Fin (2 ^ Q'.m)) := A_comp.finalState f
        change ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).symm w).ofLp (b₂, b₁) =
          w.ofLp (e (b₂, b₁))
        rw [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
          Equiv.piCongrLeft'_apply]; rfl
      rwa [WithLp.ofLp_toLp, hΦ] at h
    calc _ = ∑ b₂ ∈ Finset.univ.filter (fun b₂ ↦ out₂ (A₁.output b₁) b₂ ∈ C),
            ‖(A₁.finalState f).ofLp b₁‖ ^ 2 *
              ‖(castQubitHilbert (congrArg QuantumQuery.m (hQ₂ (A₁.output b₁)))
                ((A₂ (A₁.output b₁)).finalState f)).ofLp b₂‖ ^ 2 := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun b₂ _ ↦ by
            rw [hout b₂, hamp b₂]; simp [PiLp.smul_apply, mul_pow]
      _ = ‖(A₁.finalState f).ofLp b₁‖ ^ 2 * (A₂ (A₁.output b₁)).prob f C := by
          rw [← Finset.mul_sum, sum_norm_sq_castAlg (A₂ (A₁.output b₁)) (hQ₂ _) f C]
  rw [hcomp_sum]; symm
  calc ∑ ω ∈ Finset.univ.image A₁.output, A₁.prob f {ω} * (A₂ ω).prob f C
      = ∑ ω ∈ Finset.univ.image A₁.output,
          ∑ b₁ ∈ Finset.univ.filter (fun b₁ ↦ A₁.output b₁ = ω),
            ‖(A₁.finalState f).ofLp b₁‖ ^ 2 * (A₂ (A₁.output b₁)).prob f C := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [A₁.prob_def, Finset.sum_mul]
        exact Finset.sum_congr (by ext b₁; simp) fun b₁ hb₁ ↦ by rw [(Finset.mem_filter.mp hb₁).2]
    _ = ∑ b₁ : Fin (2 ^ Q₀.m), ‖(A₁.finalState f).ofLp b₁‖ ^ 2 * (A₂ (A₁.output b₁)).prob f C := by
        simpa using (Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ) (t := Finset.univ.image A₁.output) (g := A₁.output)
          (fun b₁ _ ↦ Finset.mem_image_of_mem A₁.output (Finset.mem_univ b₁))
          (fun b₁ ↦ ‖(A₁.finalState f).ofLp b₁‖ ^ 2 * (A₂ (A₁.output b₁)).prob f C))

/-- Fintype specialization of `composeAdaptive_prob`: when `Ω` is finite, summing over all `ω : Ω`
gives the exact conditional output probability. -/
theorem composeAdaptive_prob_fintype {D R Ω G : Type*} [Fintype Ω]
    (Q : QuantumQuery D R) {n₁ n₂ : ℕ}
    (A₁ : QuantumAlgorithm D R Ω) (hQ₁ : A₁.query = Q) (hn₁ : A₁.numQueries = n₁)
    (A₂ : Ω → QuantumAlgorithm D R G)
    (hQ₂ : ∀ ω, (A₂ ω).query = Q) (hn₂ : ∀ ω, (A₂ ω).numQueries = n₂)
    (f : D → R) (C : Set G) :
    (composeAdaptive Q A₁ hQ₁ hn₁ A₂ hQ₂ hn₂).prob f C =
      ∑ ω : Ω, A₁.prob f {ω} * (A₂ ω).prob f C := by
  classical
  rw [composeAdaptive_prob Q A₁ hQ₁ hn₁ A₂ hQ₂ hn₂ f C]
  refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hnot ↦ ?_
  have hprob0 : A₁.prob f {ω} = 0 := by
    rw [A₁.prob_def]; convert Finset.sum_empty; ext b₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
      Finset.notMem_empty, iff_false]
    exact fun heq ↦ hnot (Finset.mem_image.mpr ⟨b₁, Finset.mem_univ b₁, heq⟩)
  simp [hprob0]

end AdaptiveComposition

end QuantumQuery

end
