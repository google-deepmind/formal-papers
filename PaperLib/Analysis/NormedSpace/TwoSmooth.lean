module

public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.Moments.RioInequality
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# `(2, D)`-Smooth Normed Spaces

This module develops `(2, D)`-smooth real seminormed spaces (`NormedSpace.IsTwoSmoothWith`),
characterized by `1 ≤ D` and the quadratic parallelogram upper bound
`‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D * ‖y‖ ^ 2` for all `x, y : E`.

From this single quadratic inequality we derive:
1. **Modulus of smoothness and qualitative smoothness**:
   `modulusOfSmoothness E τ ≤ √(1 + D * τ ^ 2) - 1 ≤ D / 2 * τ ^ 2`, implying
   `NormedSpace.IsUniformlySmooth` and `NormedSpace.IsSmoothNorm`.
2. **Duality and subdifferential increment bounds**: for all `x, y : E` and
   `f ∈ TauCeti.dualitySet ℝ x`, the quadratic upper bound
   `‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * f y + D * ‖y‖ ^ 2`, together with the two-sided increment estimate
   `0 ≤ f₂ (x₂ - x₁) - f₁ (x₂ - x₁) ≤ D * ‖x₂ - x₁‖ ^ 2` for `fᵢ ∈ TauCeti.dualitySet ℝ xᵢ`.
3. **Conditional-expectation variance bounds**: for square-integrable `Y : Ω → E` on a finite
   measure space without any `[SecondCountableTopology E]` hypothesis,
   `μ[fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ D * μ[fun ω' ↦ ‖Y ω'‖ ^ 2 | m] ω`,
   complemented by the universal constant-`4` bound on arbitrary Banach spaces and the combined
   `min D 4` bound.
4. **Canonical instances and sharpness witnesses**: `(2, 1)`-smoothness of real inner product spaces
   and `ℝ`, `(2, p.toReal - 1)`-smoothness of `MeasureTheory.Lp ℝ p μ` for `2 ≤ p < ∞` via Rio's
   martingale-difference inequality, failure of `IsTwoSmoothWith` on `(Fin 2 → ℝ, ‖·‖_∞)` for
   every `D`, and sharp separation on `Lp ℝ 4 (uniformOn univ)` between `D = 3` and any `D < 3`
   (in particular `D = √3`).

## Main declarations

* `NormedSpace.IsTwoSmoothWith`, `NormedSpace.isTwoSmoothWith_def`,
  `NormedSpace.isTwoSmoothWith_iff`, `NormedSpace.IsTwoSmoothWith.one_le_const`,
  `NormedSpace.IsTwoSmoothWith.norm_sq_add_le`, `NormedSpace.IsTwoSmoothWith.mono`,
  `NormedSpace.IsTwoSmoothWith.of_linearIsometry`, `LinearIsometryEquiv.isTwoSmoothWith_iff`,
  `Submodule.isTwoSmoothWith`: definition, accessors, monotonicity, and isometric permanence.
* `NormedSpace.IsTwoSmoothWith.modulusOfSmoothness_le`,
  `NormedSpace.IsTwoSmoothWith.modulusOfSmoothness_le_half_mul_sq`,
  `NormedSpace.IsTwoSmoothWith.toIsUniformlySmooth`, `NormedSpace.IsTwoSmoothWith.toIsSmoothNorm`:
  quantitative modulus bounds and qualitative uniform smoothness / norm smoothness.
* `NormedSpace.IsTwoSmoothWith.norm_add_sq_le`,
  `NormedSpace.IsTwoSmoothWith.dualitySet_sub_apply_le`: quadratic duality bound and duality-map
  increment inequality.
* `NormedSpace.IsTwoSmoothWith.condExp_norm_sub_condExp_sq_le`,
  `NormedSpace.condExp_norm_sub_condExp_sq_le_four`,
  `NormedSpace.IsTwoSmoothWith.condExp_norm_sub_condExp_sq_le_min`: conditional-expectation
  quadratic deviation bounds.
* `InnerProductSpace.toIsTwoSmoothWith`, `NormedSpace.isTwoSmoothWith_real_one`,
  `MeasureTheory.Lp.isTwoSmoothWith_of_two_le`, `NormedSpace.not_isTwoSmoothWith_pi_fin_two`,
  `MeasureTheory.Lp.isTwoSmoothWith_four_three`,
  `MeasureTheory.Lp.not_isTwoSmoothWith_four_of_lt_three`,
  `MeasureTheory.Lp.not_isTwoSmoothWith_four_sqrt_three`: canonical instances and sharpness
  witnesses.

## References

* Mattes Mollenhauer, Christian Fiedler, *Fuk-Nagaev inequality in smooth Banach spaces: Optimum
  bounds for distributions of heavy-tailed martingales*, arXiv:2512.10012 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NormedSpace

/-! ### Definition and basic structural API -/

/-- A real seminormed additive commutative group `E` is **`(2, D)`-smooth** if `1 ≤ D` and
`‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D * ‖y‖ ^ 2` for all `x, y : E`. -/
@[mk_iff]
class IsTwoSmoothWith (E : Type*) [SeminormedAddCommGroup E] (D : ℝ) : Prop where
  /-- The smoothness constant satisfies `1 ≤ D`. -/
  one_le : 1 ≤ D
  /-- Quadratic parallelogram upper bound defining `(2, D)`-smoothness. -/
  norm_sq_add_norm_sq_le :
    ∀ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D * ‖y‖ ^ 2

/-- Defining equivalence for `NormedSpace.IsTwoSmoothWith`. -/
theorem isTwoSmoothWith_def (E : Type*) [SeminormedAddCommGroup E] (D : ℝ) :
    IsTwoSmoothWith E D ↔
      1 ≤ D ∧ ∀ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D * ‖y‖ ^ 2 :=
  isTwoSmoothWith_iff E D

namespace IsTwoSmoothWith

/-- Explicit-carrier accessor for the constant lower bound `1 ≤ D` in `IsTwoSmoothWith E D`. -/
theorem one_le_const (E : Type*) [SeminormedAddCommGroup E] (D : ℝ) [IsTwoSmoothWith E D] :
    1 ≤ D :=
  one_le E

/-- Explicit-constant accessor for the quadratic bound in `IsTwoSmoothWith E D`. -/
theorem norm_sq_add_le {E : Type*} [SeminormedAddCommGroup E] (D : ℝ) [IsTwoSmoothWith E D]
    (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D * ‖y‖ ^ 2 :=
  norm_sq_add_norm_sq_le x y

/-- Monotonicity of `(2, D)`-smoothness in the constant `D`. -/
theorem mono {E : Type*} [SeminormedAddCommGroup E] {D D' : ℝ} [IsTwoSmoothWith E D]
    (hDD' : D ≤ D') : IsTwoSmoothWith E D' where
  one_le := (one_le_const E D).trans hDD'
  norm_sq_add_norm_sq_le x y := by
    have h := norm_sq_add_le D x y
    have hmul : 2 * D * ‖y‖ ^ 2 ≤ 2 * D' * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
    linarith

/-- `(2, D)`-smoothness pulls back along any real-linear isometric embedding. -/
theorem of_linearIsometry {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {D : ℝ} (f : E →ₗᵢ[ℝ] F)
    [IsTwoSmoothWith F D] : IsTwoSmoothWith E D where
  one_le := one_le_const F D
  norm_sq_add_norm_sq_le x y := by
    simpa only [← map_add, ← map_sub, f.norm_map] using norm_sq_add_le D (f x) (f y)

end IsTwoSmoothWith

end NormedSpace

namespace LinearIsometryEquiv

/-- Real-linear isometric equivalences preserve and reflect `NormedSpace.IsTwoSmoothWith`. -/
theorem isTwoSmoothWith_iff {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (D : ℝ) :
    NormedSpace.IsTwoSmoothWith E D ↔ NormedSpace.IsTwoSmoothWith F D :=
  ⟨fun _ ↦ NormedSpace.IsTwoSmoothWith.of_linearIsometry e.symm.toLinearIsometry,
    fun _ ↦ NormedSpace.IsTwoSmoothWith.of_linearIsometry e.toLinearIsometry⟩

end LinearIsometryEquiv

namespace Submodule

/-- Every submodule of a `(2, D)`-smooth real seminormed space is `(2, D)`-smooth under the
induced seminorm. -/
theorem isTwoSmoothWith {R E : Type*} [SMul ℝ R] [Ring R] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Module R E] [IsScalarTower ℝ R E] (s : Submodule R E) (D : ℝ)
    [NormedSpace.IsTwoSmoothWith E D] : NormedSpace.IsTwoSmoothWith s D :=
  NormedSpace.IsTwoSmoothWith.of_linearIsometry (s.restrictScalars ℝ).subtypeₗᵢ

end Submodule

namespace NormedSpace

/-! ### Geometric and duality consequences -/

section GeometricAndDuality

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a `(2, D)`-smooth real seminormed space, Lindenstrauss's modulus of smoothness satisfies
`modulusOfSmoothness E τ ≤ √(1 + D * τ ^ 2) - 1` for every `τ : ℝ`. -/
theorem IsTwoSmoothWith.modulusOfSmoothness_le {D : ℝ} [IsTwoSmoothWith E D] (τ : ℝ) :
    modulusOfSmoothness E τ ≤ √(1 + D * τ ^ 2) - 1 := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const E D
  have h1_le : 1 ≤ √(1 + D * τ ^ 2) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    nlinarith [sq_nonneg τ]
  rw [modulusOfSmoothness_le_iff]
  refine ⟨sub_nonneg.mpr h1_le, fun x y hx hy ↦ ?_⟩
  have h2s := IsTwoSmoothWith.norm_sq_add_le D x (τ • y)
  have hsmul : ‖τ • y‖ ^ 2 = τ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hdy : D * (τ ^ 2 * ‖y‖ ^ 2) ≤ D * τ ^ 2 :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg τ) hy2) (by linarith)
  have h2x : 2 * ‖x‖ ^ 2 ≤ 2 := by linarith
  have h2dy : 2 * D * ‖τ • y‖ ^ 2 ≤ 2 * D * τ ^ 2 := by rw [hsmul]; linarith
  have hsum_sq : ‖x + τ • y‖ ^ 2 + ‖x - τ • y‖ ^ 2 ≤ 2 + 2 * D * τ ^ 2 := by linarith
  have hcs : ((‖x + τ • y‖ + ‖x - τ • y‖) / 2) ^ 2 ≤ 1 + D * τ ^ 2 := by
    have hdiff : 0 ≤ (‖x + τ • y‖ - ‖x - τ • y‖) ^ 2 := sq_nonneg _
    linarith
  have hle_sqrt : (‖x + τ • y‖ + ‖x - τ • y‖) / 2 ≤ √(1 + D * τ ^ 2) :=
    Real.le_sqrt_of_sq_le hcs
  linarith

/-- In a `(2, D)`-smooth real seminormed space, Lindenstrauss's modulus of smoothness satisfies the
quadratic bound `modulusOfSmoothness E τ ≤ D / 2 * τ ^ 2` for every `τ : ℝ`. -/
theorem IsTwoSmoothWith.modulusOfSmoothness_le_half_mul_sq {D : ℝ} [IsTwoSmoothWith E D]
    (τ : ℝ) :
    modulusOfSmoothness E τ ≤ D / 2 * τ ^ 2 := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const E D
  have h1_le : 1 ≤ √(1 + D * τ ^ 2) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    nlinarith [sq_nonneg τ]
  have hsq : √(1 + D * τ ^ 2) ^ 2 = 1 + D * τ ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : (√(1 + D * τ ^ 2) - 1) * (√(1 + D * τ ^ 2) + 1) = D * τ ^ 2 := by nlinarith
  have hmul :
      (√(1 + D * τ ^ 2) - 1) * 2 ≤ (√(1 + D * τ ^ 2) - 1) * (√(1 + D * τ ^ 2) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr h1_le)
  exact (IsTwoSmoothWith.modulusOfSmoothness_le (E := E) (D := D) τ).trans (by linarith)

/-- Every `(2, D)`-smooth real seminormed space is uniformly smooth. -/
theorem IsTwoSmoothWith.toIsUniformlySmooth {D : ℝ} [IsTwoSmoothWith E D] :
    IsUniformlySmooth E := by
  rw [isUniformlySmooth_iff]
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (IsTwoSmoothWith.one_le_const E D)
  intro η hη
  refine ⟨2 * η / D, by positivity, fun τ hτ_pos hτ_lt ↦ ?_⟩
  have hle := IsTwoSmoothWith.modulusOfSmoothness_le_half_mul_sq (E := E) (D := D) τ
  have hτ_mul : D * τ ≤ 2 * η := ((lt_div_iff₀' hD).mp hτ_lt).le
  have hquad : D / 2 * τ ^ 2 ≤ η * τ := by nlinarith
  exact hle.trans hquad

private lemma dualitySet_apply_le_norm_add_sq_sub {x : E} (y : E) {f : StrongDual ℝ E}
    (hf : f ∈ TauCeti.dualitySet ℝ x) (s : ℝ) :
    2 * s * f y ≤ ‖x + s • y‖ ^ 2 - ‖x‖ ^ 2 := by
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hfx
  have h1 : ‖x‖ ^ 2 + s * f y ≤ ‖x‖ * ‖x + s • y‖ := by
    calc
      ‖x‖ ^ 2 + s * f y = f (x + s • y) := by rw [map_add, map_smul, smul_eq_mul, hfx]
      _ ≤ ‖f (x + s • y)‖ := Real.le_norm_self _
      _ ≤ ‖f‖ * ‖x + s • y‖ := f.le_opNorm _
      _ = ‖x‖ * ‖x + s • y‖ := by rw [hfn]
  have h2 : 2 * (‖x‖ * ‖x + s • y‖) ≤ ‖x‖ ^ 2 + ‖x + s • y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖x + s • y‖)]
  linarith

/-- **Quadratic duality inequality in `(2, D)`-smooth spaces**: for all `x, y : E` and every
normalized duality functional `f ∈ TauCeti.dualitySet ℝ x`,
`‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * f y + D * ‖y‖ ^ 2`. -/
theorem IsTwoSmoothWith.norm_add_sq_le {D : ℝ} [IsTwoSmoothWith E D] (x y : E)
    {f : StrongDual ℝ E} (hf : f ∈ TauCeti.dualitySet ℝ x) :
    ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * f y + D * ‖y‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ ‖x + t • y‖ ^ 2 - D * ‖y‖ ^ 2 * t ^ 2
  have hconc : ∀ t h : ℝ, φ (t + h) + φ (t - h) ≤ 2 * φ t := fun t h ↦ by
    have h2s := IsTwoSmoothWith.norm_sq_add_le D (x + t • y) (h • y)
    have hadd : (x + t • y) + h • y = x + (t + h) • y := by rw [add_assoc, ← add_smul]
    have hsub : (x + t • y) - h • y = x + (t - h) • y := by rw [sub_eq_add_neg, add_assoc,
      ← neg_smul, ← add_smul, ← sub_eq_add_neg]
    have hnorm_hy : ‖h • y‖ ^ 2 = h ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hadd, hsub, hnorm_hy] at h2s
    dsimp [φ]
    nlinarith
  have hstep : ∀ (h : ℝ) (m : ℕ), φ (((m + 1 : ℕ) : ℝ) * h) - φ ((m : ℝ) * h) ≤ φ 0 - φ (-h) :=
    fun h m ↦ by
      induction m with
      | zero =>
        have h0 := hconc 0 h
        simpa using (by linarith : φ (0 + h) - φ 0 ≤ φ 0 - φ (0 - h))
      | succ m ih =>
        have hm := hconc (((m + 1 : ℕ) : ℝ) * h) h
        have ha : ((m + 1 : ℕ) : ℝ) * h + h = ((m + 2 : ℕ) : ℝ) * h := by push_cast; ring
        have hs : ((m + 1 : ℕ) : ℝ) * h - h = (m : ℝ) * h := by push_cast; ring
        rw [ha, hs] at hm
        linarith
  have hbound : ∀ k : ℕ, φ 1 - φ 0 ≤ 2 * f y + D * ‖y‖ ^ 2 * ((2 : ℝ)⁻¹ ^ k) := fun k ↦ by
    let h : ℝ := (2 : ℝ)⁻¹ ^ k
    let N : ℕ := 2 ^ k
    have hNh : (N : ℝ) * h = 1 := by
      dsimp [N, h]; push_cast; rw [inv_pow, mul_inv_cancel₀ (by positivity)]
    have hsum_eq :
        φ 1 - φ 0 = ∑ m ∈ Finset.range N, (φ (((m + 1 : ℕ) : ℝ) * h) - φ ((m : ℝ) * h)) := by
      rw [Finset.sum_range_sub (fun m : ℕ ↦ φ ((m : ℝ) * h)) N, Nat.cast_zero, zero_mul, hNh]
    have hsum_le : φ 1 - φ 0 ≤ (N : ℝ) * (φ 0 - φ (-h)) := by
      rw [hsum_eq]
      calc
        ∑ m ∈ Finset.range N, (φ (((m + 1 : ℕ) : ℝ) * h) - φ ((m : ℝ) * h))
            ≤ ∑ _m ∈ Finset.range N, (φ 0 - φ (-h)) :=
          Finset.sum_le_sum fun m _ ↦ hstep h m
        _ = (N : ℝ) * (φ 0 - φ (-h)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hneg_h : φ 0 - φ (-h) ≤ 2 * h * f y + D * ‖y‖ ^ 2 * h ^ 2 := by
      have hd := dualitySet_apply_le_norm_add_sq_sub y hf (-h)
      dsimp [φ]
      simp only [zero_smul, add_zero, zero_pow two_ne_zero, mul_zero, sub_zero, neg_sq]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hneg_h (Nat.cast_nonneg N)
    calc
      φ 1 - φ 0 ≤ (N : ℝ) * (φ 0 - φ (-h)) := hsum_le
      _ ≤ (N : ℝ) * (2 * h * f y + D * ‖y‖ ^ 2 * h ^ 2) := hmul
      _ = 2 * ((N : ℝ) * h) * f y + D * ‖y‖ ^ 2 * (((N : ℝ) * h) * h) := by ring
      _ = 2 * f y + D * ‖y‖ ^ 2 * h := by rw [hNh, mul_one, one_mul]
  have htend :
      Tendsto (fun k : ℕ ↦ 2 * f y + D * ‖y‖ ^ 2 * ((2 : ℝ)⁻¹ ^ k)) atTop (𝓝 (2 * f y)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).const_mul (D * ‖y‖ ^ 2))
  have hlim : φ 1 - φ 0 ≤ 2 * f y := ge_of_tendsto htend (Eventually.of_forall hbound)
  dsimp [φ] at hlim
  simp only [one_smul, one_pow, mul_one, zero_smul, add_zero, zero_pow two_ne_zero, mul_zero,
    sub_zero] at hlim
  linarith

/-- Every `(2, D)`-smooth real seminormed space has a smooth norm. -/
theorem IsTwoSmoothWith.toIsSmoothNorm {D : ℝ} [IsTwoSmoothWith E D] : IsSmoothNorm E := by
  rw [isSmoothNorm_iff]
  intro x f₁ hf₁ f₂ hf₂
  have hD : 0 ≤ D := le_trans zero_le_one (IsTwoSmoothWith.one_le_const E D)
  have hle : ∀ {g₁ g₂ : StrongDual ℝ E}, g₁ ∈ TauCeti.dualitySet ℝ x →
      g₂ ∈ TauCeti.dualitySet ℝ x → ∀ y : E, g₂ y ≤ g₁ y := by
    intro g₁ g₂ hg₁ hg₂ y
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let t : ℝ := ε / (D * ‖y‖ ^ 2 + 1)
    have ht_pos : 0 < t := div_pos hε (by positivity)
    have h1 := dualitySet_apply_le_norm_add_sq_sub y hg₂ t
    have h2 := IsTwoSmoothWith.norm_add_sq_le (D := D) x (t • y) hg₁
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at h2
    have hstep : 2 * t * g₂ y ≤ 2 * t * g₁ y + D * (t ^ 2 * ‖y‖ ^ 2) := by linarith
    have hdiv : g₂ y ≤ g₁ y + D / 2 * t * ‖y‖ ^ 2 := by
      have hdiv' : 2 * t * g₂ y ≤ 2 * t * (g₁ y + D / 2 * t * ‖y‖ ^ 2) := by linarith
      exact le_of_mul_le_mul_left hdiv' (by positivity)
    have ht_bd : D / 2 * t * ‖y‖ ^ 2 ≤ ε := by
      have hnum : D * ‖y‖ ^ 2 ≤ D * ‖y‖ ^ 2 + 1 := by linarith
      have hfrac : D * ‖y‖ ^ 2 * t ≤ ε := by
        dsimp [t]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hε.le]
      have hnn : 0 ≤ D * ‖y‖ ^ 2 * t := by positivity
      linarith
    linarith
  ext y
  exact le_antisymm (hle hf₂ hf₁ y) (hle hf₁ hf₂ y)

/-- **Two-sided duality increment bound**: for `f₁ ∈ TauCeti.dualitySet ℝ x₁` and
`f₂ ∈ TauCeti.dualitySet ℝ x₂`,
`0 ≤ f₂ (x₂ - x₁) - f₁ (x₂ - x₁) ∧ f₂ (x₂ - x₁) - f₁ (x₂ - x₁) ≤ D * ‖x₂ - x₁‖ ^ 2`. -/
theorem IsTwoSmoothWith.dualitySet_sub_apply_le {D : ℝ} [IsTwoSmoothWith E D] {x₁ x₂ : E}
    {f₁ f₂ : StrongDual ℝ E} (hf₁ : f₁ ∈ TauCeti.dualitySet ℝ x₁)
    (hf₂ : f₂ ∈ TauCeti.dualitySet ℝ x₂) :
    0 ≤ f₂ (x₂ - x₁) - f₁ (x₂ - x₁) ∧
      f₂ (x₂ - x₁) - f₁ (x₂ - x₁) ≤ D * ‖x₂ - x₁‖ ^ 2 := by
  obtain ⟨hf₁x, hf₁n⟩ := TauCeti.mem_dualitySet_iff.mp hf₁
  obtain ⟨hf₂x, hf₂n⟩ := TauCeti.mem_dualitySet_iff.mp hf₂
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hf₁x hf₂x
  constructor
  · have h1 : f₁ (x₂ - x₁) ≤ ‖x₁‖ * ‖x₂‖ - ‖x₁‖ ^ 2 := by
      have hle : f₁ x₂ ≤ ‖x₁‖ * ‖x₂‖ :=
        (Real.le_norm_self _).trans ((f₁.le_opNorm x₂).trans_eq (by rw [hf₁n]))
      rw [map_sub, hf₁x]; linarith
    have h2 : ‖x₂‖ ^ 2 - ‖x₁‖ * ‖x₂‖ ≤ f₂ (x₂ - x₁) := by
      have hle : f₂ x₁ ≤ ‖x₂‖ * ‖x₁‖ :=
        (Real.le_norm_self _).trans ((f₂.le_opNorm x₁).trans_eq (by rw [hf₂n]))
      rw [map_sub, hf₂x]; linarith
    nlinarith [sq_nonneg (‖x₂‖ - ‖x₁‖)]
  · have hq1 := IsTwoSmoothWith.norm_add_sq_le (D := D) x₁ (x₂ - x₁) hf₁
    have hq2 := IsTwoSmoothWith.norm_add_sq_le (D := D) x₂ (x₁ - x₂) hf₂
    rw [add_sub_cancel] at hq1 hq2
    have hneg : x₁ - x₂ = -(x₂ - x₁) := (neg_sub x₂ x₁).symm
    rw [hneg, map_neg, norm_neg] at hq2
    linarith

end GeometricAndDuality

/-! ### Conditional-expectation quadratic deviation inequalities -/

section CondExpBounds

/-- **Universal constant-`4` conditional-expectation variance bound** in an arbitrary real Banach
space: `μ[fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ 4 * μ[fun ω' ↦ ‖Y ω'‖ ^ 2 | m] ω`.
-/
theorem condExp_norm_sub_condExp_sq_le_four {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y : Ω → E} (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    μ[fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ 4 * μ[fun ω' ↦ ‖Y ω'‖ ^ 2 | m] ω := by
  by_cases hm : m ≤ mΩ
  swap; · simp_rw [condExp_of_not_le hm, Pi.zero_apply, mul_zero]; rfl
  by_cases hsig : SigmaFinite (μ.trim hm)
  swap; · simp_rw [condExp_of_not_sigmaFinite hm hsig, Pi.zero_apply, mul_zero]; rfl
  have hY_mem : MemLp Y 2 μ :=
    (integrable_norm_rpow_iff hY.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).mp
      (by simpa using hY2)
  have hb_mem : MemLp (μ[Y | m]) 2 μ := hY_mem.condExp one_le_two
  have hb2 : Integrable (fun ω ↦ ‖μ[Y | m] ω‖ ^ 2) μ := by
    simpa using hb_mem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hYb2 : Integrable (fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2) μ := by
    simpa using (hY_mem.sub hb_mem).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hrhs_int : Integrable (fun ω ↦ 2 * ‖Y ω‖ ^ 2 + 2 * ‖μ[Y | m] ω‖ ^ 2) μ :=
    (hY2.const_mul 2).add (hb2.const_mul 2)
  have hpt : ∀ ω : Ω, ‖Y ω - μ[Y | m] ω‖ ^ 2 ≤ 2 * ‖Y ω‖ ^ 2 + 2 * ‖μ[Y | m] ω‖ ^ 2 :=
    fun ω ↦ by
      have htri : ‖Y ω - μ[Y | m] ω‖ ≤ ‖Y ω‖ + ‖μ[Y | m] ω‖ := norm_sub_le _ _
      have hnn : 0 ≤ ‖Y ω - μ[Y | m] ω‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖Y ω‖ - ‖μ[Y | m] ω‖)]
  have hmono := condExp_mono (m := m) hYb2 hrhs_int (ae_of_all μ hpt)
  have hadd := condExp_add (hY2.const_mul 2) (hb2.const_mul 2) m
  change μ[fun ω ↦ 2 * ‖Y ω‖ ^ 2 + 2 * ‖μ[Y | m] ω‖ ^ 2 | m] =ᵐ[μ]
    μ[fun ω ↦ 2 * ‖Y ω‖ ^ 2 | m] + μ[fun ω ↦ 2 * ‖μ[Y | m] ω‖ ^ 2 | m] at hadd
  have hsmul1 : μ[fun ω ↦ 2 * ‖Y ω‖ ^ 2 | m] =ᵐ[μ] fun ω ↦ 2 * μ[fun ω' ↦ ‖Y ω'‖ ^ 2 | m] ω :=
    condExp_smul (2 : ℝ) (fun ω ↦ ‖Y ω‖ ^ 2) m
  have hsmul2 : μ[fun ω ↦ 2 * ‖μ[Y | m] ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ 2 * μ[fun ω' ↦ ‖μ[Y | m] ω'‖ ^ 2 | m] ω :=
    condExp_smul (2 : ℝ) (fun ω ↦ ‖μ[Y | m] ω‖ ^ 2) m
  have hb_sm : StronglyMeasurable[m] (fun ω ↦ ‖μ[Y | m] ω‖ ^ 2) :=
    (continuous_norm.pow 2).comp_stronglyMeasurable stronglyMeasurable_condExp
  have hself : μ[fun ω ↦ ‖μ[Y | m] ω‖ ^ 2 | m] =ᵐ[μ] fun ω ↦ ‖μ[Y | m] ω‖ ^ 2 :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hb_sm hb2)
  have hjensen : (fun ω ↦ ‖μ[Y | m] ω‖ ^ 2) ≤ᵐ[μ] fun ω ↦ μ[fun ω' ↦ ‖Y ω'‖ ^ 2 | m] ω := by
    simpa only [Real.rpow_two] using
      Integrable.norm_condExp_rpow_le (m := m) one_le_two (by simpa only [Real.rpow_two] using hY2)
  filter_upwards [hmono, hadd, hsmul1, hsmul2, hself, hjensen] with ω hm1 ha hs1 hs2 hsf hj
  simp only [Pi.add_apply] at ha
  rw [hs1, hs2, hsf] at ha
  linarith

private lemma stronglyMeasurable_approxOn_range {Ω E : Type*} (m : MeasurableSpace Ω)
    [NormedAddCommGroup E] {b : Ω → E} (hb : StronglyMeasurable[m] b) :
    ∃ (s : ℕ → Ω → E) (r : ℕ → Finset E),
      (∀ k ω, s k ω ∈ r k) ∧
      (∀ k v, MeasurableSet[m] (s k ⁻¹' {v})) ∧
      (∀ k, StronglyMeasurable[m] (s k)) ∧
      (∀ ω, Tendsto (fun k ↦ s k ω) atTop (𝓝 (b ω))) ∧
      (∀ k ω, ‖s k ω‖ ≤ 2 * ‖b ω‖) := by
  borelize E
  have : TopologicalSpace.SeparableSpace (Set.range b ∪ {0} : Set E) :=
    hb.separableSpace_range_union_singleton
  let s : ℕ → @SimpleFunc Ω m E :=
    SimpleFunc.approxOn b hb.measurable (Set.range b ∪ {0}) 0 (by simp)
  refine ⟨fun k ω ↦ s k ω, fun k ↦ (s k).range,
    fun k ω ↦ (s k).mem_range_self ω,
    fun k v ↦ (s k).measurableSet_fiber v,
    fun k ↦ (s k).stronglyMeasurable,
    fun ω ↦ SimpleFunc.tendsto_approxOn hb.measurable (by simp) (subset_closure (by simp)),
    fun k ω ↦ ?_⟩
  have h := SimpleFunc.norm_approxOn_zero_le hb.measurable (s := Set.range b ∪ {0}) (by simp) ω k
  dsimp only
  linarith

private lemma setIntegral_norm_sub_condExp_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D] {Y : Ω → E}
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫ ω in A, ‖Y ω - μ[Y | m] ω‖ ^ 2 ∂μ ≤
      ∫ ω in A, (D * ‖Y ω‖ ^ 2 - ‖μ[Y | m] ω‖ ^ 2) ∂μ := by
  classical
  let b : Ω → E := μ[Y | m]
  have hb_sm : StronglyMeasurable[m] b := stronglyMeasurable_condExp
  have hb_int : Integrable b μ := integrable_condExp
  have hY_mem : MemLp Y 2 μ :=
    (integrable_norm_rpow_iff hY.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).mp
      (by simpa using hY2)
  have hb_mem : MemLp b 2 μ := hY_mem.condExp one_le_two
  have hb2 : Integrable (fun ω ↦ ‖b ω‖ ^ 2) μ := by
    simpa using hb_mem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hYb2 : Integrable (fun ω ↦ ‖Y ω - b ω‖ ^ 2) μ := by
    simpa using (hY_mem.sub hb_mem).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  obtain ⟨s, r, hs_mem_r, hs_fiber, hs_sm, hs_tend, hs_bound⟩ :=
    stronglyMeasurable_approxOn_range m hb_sm
  let φ : E → StrongDual ℝ E := fun v ↦ (TauCeti.dualitySet_nonempty ℝ (-v)).choose
  have hφ_mem : ∀ v : E, φ v ∈ TauCeti.dualitySet ℝ (-v) :=
    fun v ↦ (TauCeti.dualitySet_nonempty ℝ (-v)).choose_spec
  have hφ_apply_self : ∀ v : E, φ v v = -‖v‖ ^ 2 := fun v ↦ by
    have hfx := (TauCeti.mem_dualitySet_iff.mp (hφ_mem v)).1
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hfx
    rw [map_neg, norm_neg] at hfx
    linarith
  have hφ_norm : ∀ v : E, ‖φ v‖ = ‖v‖ := fun v ↦ by
    simpa only [norm_neg] using (TauCeti.mem_dualitySet_iff.mp (hφ_mem v)).2
  have hsum_ind : ∀ (k : ℕ) (Z : Ω → E) (ω : Ω),
      φ (s k ω) (Z ω) = ∑ v ∈ r k, Set.indicator (s k ⁻¹' {v}) (fun ω' ↦ φ v (Z ω')) ω :=
    fun k Z ω ↦ by
      have hmem : s k ω ∈ r k := hs_mem_r k ω
      rw [← Finset.add_sum_erase _ _ hmem]
      have h0 : ∑ v ∈ (r k).erase (s k ω),
          Set.indicator (s k ⁻¹' {v}) (fun ω' ↦ φ v (Z ω')) ω = 0 :=
        Finset.sum_eq_zero fun v hv ↦ Set.indicator_of_notMem
          (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using
            (Finset.ne_of_mem_erase hv).symm)
          _
      simp [h0]
  have hφ_int_eq : ∀ k : ℕ,
      Integrable (fun ω ↦ φ (s k ω) (Y ω)) μ ∧
      Integrable (fun ω ↦ φ (s k ω) (b ω)) μ ∧
      ∫ ω in A, φ (s k ω) (Y ω) ∂μ = ∫ ω in A, φ (s k ω) (b ω) ∂μ := fun k ↦ by
    have hint_piece : ∀ (Z : Ω → E), Integrable Z μ →
        ∀ v : E, Integrable (Set.indicator (s k ⁻¹' {v}) (fun ω ↦ φ v (Z ω))) μ :=
      fun Z hZ v ↦ ((φ v).integrable_comp hZ).indicator (hm _ (hs_fiber k v))
    have hintY : Integrable (fun ω ↦ φ (s k ω) (Y ω)) μ := by
      have heq : (fun ω ↦ φ (s k ω) (Y ω)) =
          fun ω ↦ ∑ v ∈ r k, Set.indicator (s k ⁻¹' {v}) (fun ω' ↦ φ v (Y ω')) ω := by
        ext ω; exact hsum_ind k Y ω
      rw [heq]
      exact integrable_finsetSum _ fun v _ ↦ hint_piece Y hY v
    have hintb : Integrable (fun ω ↦ φ (s k ω) (b ω)) μ := by
      have heq : (fun ω ↦ φ (s k ω) (b ω)) =
          fun ω ↦ ∑ v ∈ r k, Set.indicator (s k ⁻¹' {v}) (fun ω' ↦ φ v (b ω')) ω := by
        ext ω; exact hsum_ind k b ω
      rw [heq]
      exact integrable_finsetSum _ fun v _ ↦ hint_piece b hb_int v
    have hset_eq (Z : Ω → E) (hZ : Integrable Z μ) :
        ∫ ω in A, φ (s k ω) (Z ω) ∂μ =
          ∑ v ∈ r k, φ v (∫ ω in A ∩ s k ⁻¹' {v}, Z ω ∂μ) := by
      have heq : (fun ω ↦ φ (s k ω) (Z ω)) =
          fun ω ↦ ∑ v ∈ r k, Set.indicator (s k ⁻¹' {v}) (fun ω' ↦ φ v (Z ω')) ω := by
        ext ω; exact hsum_ind k Z ω
      rw [heq, integral_finsetSum _ fun v _ ↦ (hint_piece Z hZ v).integrableOn]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [setIntegral_indicator (hm _ (hs_fiber k v)), (φ v).integral_comp_comm hZ.integrableOn]
    refine ⟨hintY, hintb, ?_⟩
    rw [hset_eq Y hY, hset_eq b hb_int]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1
    exact (setIntegral_condExp hm hY (hA.inter (hs_fiber k v))).symm
  have hs_mem : ∀ k : ℕ, MemLp (s k) 2 μ := fun k ↦
    (hb_mem.norm.const_mul 2).mono' ((hs_sm k).mono hm).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by
        simpa [Pi.mul_apply, Real.norm_of_nonneg (norm_nonneg (b ω))] using hs_bound k ω)
  have hs2 : ∀ k : ℕ, Integrable (fun ω ↦ ‖s k ω‖ ^ 2) μ := fun k ↦ by
    simpa using (hs_mem k).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hYs2 : ∀ k : ℕ, Integrable (fun ω ↦ ‖Y ω - s k ω‖ ^ 2) μ := fun k ↦ by
    simpa using (hY_mem.sub (hs_mem k)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hk_ineq : ∀ k : ℕ,
      ∫ ω in A, ‖Y ω - s k ω‖ ^ 2 ∂μ ≤
        ∫ ω in A, ‖s k ω‖ ^ 2 ∂μ + 2 * ∫ ω in A, φ (s k ω) (b ω) ∂μ +
          ∫ ω in A, D * ‖Y ω‖ ^ 2 ∂μ := fun k ↦ by
    have hpt : ∀ ω : Ω,
        ‖Y ω - s k ω‖ ^ 2 ≤ ‖s k ω‖ ^ 2 + 2 * φ (s k ω) (Y ω) + D * ‖Y ω‖ ^ 2 := fun ω ↦ by
      have h := IsTwoSmoothWith.norm_add_sq_le (D := D) (-s k ω) (Y ω) (hφ_mem (s k ω))
      rwa [neg_add_eq_sub, norm_neg] at h
    have h1 := (hs2 k).integrableOn (s := A)
    have h2 := ((hφ_int_eq k).1.const_mul 2).integrableOn (s := A)
    have h3 := (hY2.const_mul D).integrableOn (s := A)
    have hadd12 : IntegrableOn (fun ω ↦ ‖s k ω‖ ^ 2 + 2 * φ (s k ω) (Y ω)) A μ :=
      h1.add h2
    have hmono := setIntegral_mono_on (hYs2 k).integrableOn (hadd12.add h3) (hm A hA)
      fun ω _ ↦ hpt ω
    calc
      ∫ ω in A, ‖Y ω - s k ω‖ ^ 2 ∂μ
          ≤ ∫ ω in A, (‖s k ω‖ ^ 2 + 2 * φ (s k ω) (Y ω) + D * ‖Y ω‖ ^ 2) ∂μ := hmono
      _ = ∫ ω in A, (‖s k ω‖ ^ 2 + 2 * φ (s k ω) (Y ω)) ∂μ + ∫ ω in A, D * ‖Y ω‖ ^ 2 ∂μ :=
          integral_add hadd12 h3
      _ = (∫ ω in A, ‖s k ω‖ ^ 2 ∂μ + ∫ ω in A, 2 * φ (s k ω) (Y ω) ∂μ) +
            ∫ ω in A, D * ‖Y ω‖ ^ 2 ∂μ := by rw [integral_add h1 h2]
      _ = ∫ ω in A, ‖s k ω‖ ^ 2 ∂μ + 2 * ∫ ω in A, φ (s k ω) (b ω) ∂μ +
            ∫ ω in A, D * ‖Y ω‖ ^ 2 ∂μ := by rw [integral_const_mul, (hφ_int_eq k).2.2]
  have htend_lhs : Tendsto (fun k : ℕ ↦ ∫ ω in A, ‖Y ω - s k ω‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ ω in A, ‖Y ω - b ω‖ ^ 2 ∂μ)) := by
    have hdom_lhs : IntegrableOn (fun ω ↦ 2 * ‖Y ω‖ ^ 2 + 8 * ‖b ω‖ ^ 2) A μ :=
      ((hY2.const_mul 2).add (hb2.const_mul 8)).integrableOn
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * ‖Y ω‖ ^ 2 + 8 * ‖b ω‖ ^ 2)
      (fun k ↦ (hYs2 k).aestronglyMeasurable.restrict) hdom_lhs
      (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖Y ω - s k ω‖ ≤ ‖Y ω‖ + 2 * ‖b ω‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (hs_bound k ω))
      have hnn : 0 ≤ ‖Y ω - s k ω‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖Y ω‖ - 2 * ‖b ω‖)]
    · exact ((tendsto_const_nhds.sub (hs_tend ω)).norm.pow 2)
  have htend_s2 : Tendsto (fun k : ℕ ↦ ∫ ω in A, ‖s k ω‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ ω in A, ‖b ω‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 4 * ‖b ω‖ ^ 2)
      (fun k ↦ (hs2 k).aestronglyMeasurable.restrict) (hb2.const_mul 4).integrableOn
      (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ (hs_tend ω).norm.pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsb := hs_bound k ω
    nlinarith [norm_nonneg (s k ω), norm_nonneg (b ω)]
  have htend_φ : Tendsto (fun k : ℕ ↦ ∫ ω in A, φ (s k ω) (b ω) ∂μ) atTop
      (𝓝 (∫ ω in A, (-‖b ω‖ ^ 2) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * ‖b ω‖ ^ 2)
      (fun k ↦ (hφ_int_eq k).2.1.aestronglyMeasurable.restrict) (hb2.const_mul 2).integrableOn
      (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · calc
        ‖φ (s k ω) (b ω)‖ ≤ ‖φ (s k ω)‖ * ‖b ω‖ := (φ (s k ω)).le_opNorm (b ω)
        _ = ‖s k ω‖ * ‖b ω‖ := by rw [hφ_norm]
        _ ≤ (2 * ‖b ω‖) * ‖b ω‖ := mul_le_mul_of_nonneg_right (hs_bound k ω) (norm_nonneg _)
        _ = 2 * ‖b ω‖ ^ 2 := by ring
    · have hdecomp : ∀ k : ℕ, φ (s k ω) (b ω) = -‖s k ω‖ ^ 2 + φ (s k ω) (b ω - s k ω) :=
        fun k ↦ by rw [← hφ_apply_self (s k ω), ← map_add, add_sub_cancel]
      simp_rw [hdecomp]
      have h1 : Tendsto (fun k : ℕ ↦ -‖s k ω‖ ^ 2) atTop (𝓝 (-‖b ω‖ ^ 2)) :=
        ((hs_tend ω).norm.pow 2).neg
      have h2 : Tendsto (fun k : ℕ ↦ φ (s k ω) (b ω - s k ω)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k : ℕ ↦ 2 * ‖b ω‖ * ‖b ω - s k ω‖) (fun k ↦ ?_) ?_
        · calc
            ‖φ (s k ω) (b ω - s k ω)‖ ≤ ‖φ (s k ω)‖ * ‖b ω - s k ω‖ := (φ (s k ω)).le_opNorm _
            _ = ‖s k ω‖ * ‖b ω - s k ω‖ := by rw [hφ_norm]
            _ ≤ 2 * ‖b ω‖ * ‖b ω - s k ω‖ :=
              mul_le_mul_of_nonneg_right (hs_bound k ω) (norm_nonneg _)
        · have hsub : Tendsto (fun k : ℕ ↦ b ω - s k ω) atTop (𝓝 (b ω - b ω)) :=
            tendsto_const_nhds.sub (hs_tend ω)
          rw [sub_self] at hsub
          simpa using hsub.norm.const_mul (2 * ‖b ω‖)
      simpa using h1.add h2
  have htend_rhs : Tendsto (fun k : ℕ ↦ ∫ ω in A, ‖s k ω‖ ^ 2 ∂μ +
        2 * ∫ ω in A, φ (s k ω) (b ω) ∂μ + ∫ ω in A, D * ‖Y ω‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ ω in A, ‖b ω‖ ^ 2 ∂μ + 2 * ∫ ω in A, (-‖b ω‖ ^ 2) ∂μ +
        ∫ ω in A, D * ‖Y ω‖ ^ 2 ∂μ)) :=
    (htend_s2.add (htend_φ.const_mul 2)).add tendsto_const_nhds
  have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hk_ineq)
  rw [integral_neg] at hlim
  rw [integral_sub (hY2.const_mul D).integrableOn hb2.integrableOn]
  linarith

/-- **Conditional-expectation quadratic deviation bound** in a `(2, D)`-smooth real Banach space
(without second-countability assumptions):
`μ[fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ D * μ[fun ω' ↦ ‖Y ω'‖ ^ 2 | m] ω`. -/
theorem IsTwoSmoothWith.condExp_norm_sub_condExp_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D] {Y : Ω → E}
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    μ[fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ D * μ[fun ω' ↦ ‖Y ω'‖ ^ 2 | m] ω := by
  have hY_mem : MemLp Y 2 μ :=
    (integrable_norm_rpow_iff hY.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).mp
      (by simpa using hY2)
  have hb_mem : MemLp (μ[Y | m]) 2 μ := hY_mem.condExp one_le_two
  have hb2 : Integrable (fun ω ↦ ‖μ[Y | m] ω‖ ^ 2) μ := by
    simpa using hb_mem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hYb2 : Integrable (fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2) μ := by
    simpa using (hY_mem.sub hb_mem).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  let L : Ω → ℝ := μ[fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2 | m]
  let R : Ω → ℝ := fun ω ↦ D * μ[fun ω' ↦ ‖Y ω'‖ ^ 2 | m] ω
  have hL_sm : StronglyMeasurable[m] L := stronglyMeasurable_condExp
  have hR_sm : StronglyMeasurable[m] R := stronglyMeasurable_condExp.const_mul D
  have hL_int : Integrable L (μ.trim hm) := Integrable.trim hm integrable_condExp hL_sm
  have hR_int : Integrable R (μ.trim hm) :=
    Integrable.trim hm (integrable_condExp.const_mul D) hR_sm
  have htrim : L ≤ᵐ[μ.trim hm] R := by
    refine ae_le_of_forall_setIntegral_le hL_int hR_int fun A hA _ ↦ ?_
    rw [← setIntegral_trim hm hL_sm hA, ← setIntegral_trim hm hR_sm hA]
    dsimp [L, R]
    rw [setIntegral_condExp hm hYb2 hA, integral_const_mul, setIntegral_condExp hm hY2 hA,
      ← integral_const_mul]
    have hset := setIntegral_norm_sub_condExp_sq_le (D := D) hm hY hY2 hA
    have hle : ∫ ω in A, (D * ‖Y ω‖ ^ 2 - ‖μ[Y | m] ω‖ ^ 2) ∂μ ≤
        ∫ ω in A, D * ‖Y ω‖ ^ 2 ∂μ := by
      rw [integral_sub (hY2.const_mul D).integrableOn hb2.integrableOn]
      have hnn : 0 ≤ ∫ ω in A, ‖μ[Y | m] ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    exact hset.trans hle
  exact (StronglyMeasurable.ae_le_trim_iff hm hL_sm hR_sm).mp htrim

/-- Combined `min D 4` conditional-expectation quadratic deviation bound in a `(2, D)`-smooth
real Banach space:
`μ[fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ min D 4 * μ[fun ω' ↦ ‖Y ω'‖ ^ 2 | m] ω`.
-/
theorem IsTwoSmoothWith.condExp_norm_sub_condExp_sq_le_min {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D] {Y : Ω → E}
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    μ[fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ min D 4 * μ[fun ω' ↦ ‖Y ω'‖ ^ 2 | m] ω := by
  have hD := IsTwoSmoothWith.condExp_norm_sub_condExp_sq_le (E := E) (D := D) hm hY hY2
  have h4 := condExp_norm_sub_condExp_sq_le_four (m := m) hY hY2
  filter_upwards [hD, h4] with ω hωD hω4
  rcases le_total D 4 with hD4 | h4D
  · rwa [min_eq_left hD4]
  · rwa [min_eq_right h4D]

end CondExpBounds

end NormedSpace

/-! ### Canonical instances and separating witnesses -/

namespace InnerProductSpace

/-- Every real inner product space is `(2, 1)`-smooth by the parallelogram law. -/
instance (priority := 100) toIsTwoSmoothWith {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] : NormedSpace.IsTwoSmoothWith H 1 where
  one_le := le_rfl
  norm_sq_add_norm_sq_le x y := by
    have h := parallelogram_law_with_norm ℝ x y
    linarith

end InnerProductSpace

namespace NormedSpace

/-- `ℝ` is `(2, 1)`-smooth. -/
theorem isTwoSmoothWith_real_one : IsTwoSmoothWith ℝ 1 :=
  inferInstance

/-- `Fin 2 → ℝ` equipped with the supremum norm is not `(2, D)`-smooth for any `D : ℝ`. -/
theorem not_isTwoSmoothWith_pi_fin_two : ∀ D : ℝ, ¬ IsTwoSmoothWith (Fin 2 → ℝ) D := by
  intro D hD
  exact not_isUniformlySmooth_pi_fin_two (IsTwoSmoothWith.toIsUniformlySmooth (D := D))

end NormedSpace

namespace MeasureTheory.Lp

private noncomputable def fairBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private lemma scalar_two_smooth_rpow_le {q : ℝ} (hq : 2 ≤ q) (a b : ℝ) :
    (|a + b| ^ q + |a - b| ^ q) / 2 ≤ (a ^ 2 + (q - 1) * b ^ 2) ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  have : IsProbabilityMeasure fairBoolMeasure :=
    inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.bernoulliMeasure true false _))
  let X : Bool → ℝ := fun _ ↦ a
  let Y : Bool → ℝ := fun t ↦ if t then b else -b
  have hX_lp : MemLp X (ENNReal.ofReal q) fairBoolMeasure := memLp_const a
  have hY_lp : MemLp Y (ENNReal.ofReal q) fairBoolMeasure :=
    MemLp.of_bound (measurable_of_finite Y).aestronglyMeasurable |b|
      (ae_of_all fairBoolMeasure fun t ↦ by cases t <;> simp [Y])
  have hY_int : ∫ t, Y t ∂fairBoolMeasure = 0 := by
    rw [fairBoolMeasure, ProbabilityTheory.integral_bernoulliMeasure]
    simp [Y]
    norm_num
  have hY0 : fairBoolMeasure[Y | (⊥ : MeasurableSpace Bool)] =ᵐ[fairBoolMeasure] 0 := by
    rw [condExp_bot, hY_int]
    exact EventuallyEq.rfl
  have hrio := ProbabilityTheory.rpow_integral_abs_add_rpow_le_of_condExp_zero
    (P := fairBoolMeasure) (m := ⊥) bot_le hq hX_lp hY_lp stronglyMeasurable_const hY0
  have hint_add : ∫ t, |X t + Y t| ^ q ∂fairBoolMeasure = (|a + b| ^ q + |a - b| ^ q) / 2 := by
    rw [fairBoolMeasure, ProbabilityTheory.integral_bernoulliMeasure]
    simp only [X, Y, ↓reduceIte, Bool.false_eq_true, ← sub_eq_add_neg]
    norm_num
    ring
  have hint_X : (∫ t, |X t| ^ q ∂fairBoolMeasure) ^ (2 / q) = a ^ 2 := by
    rw [fairBoolMeasure, ProbabilityTheory.integral_bernoulliMeasure]
    simp only [X]
    norm_num
    rw [show (1 / 2 : ℝ) * |a| ^ q + (1 / 2 : ℝ) * |a| ^ q = |a| ^ q by ring,
      ← Real.rpow_mul (abs_nonneg a), mul_div_cancel₀ _ hq0.ne', Real.rpow_two, sq_abs]
  have hint_Y : (∫ t, |Y t| ^ q ∂fairBoolMeasure) ^ (2 / q) = b ^ 2 := by
    rw [fairBoolMeasure, ProbabilityTheory.integral_bernoulliMeasure]
    simp only [Y, ↓reduceIte, Bool.false_eq_true, abs_neg]
    norm_num
    rw [show (1 / 2 : ℝ) * |b| ^ q + (1 / 2 : ℝ) * |b| ^ q = |b| ^ q by ring,
      ← Real.rpow_mul (abs_nonneg b), mul_div_cancel₀ _ hq0.ne', Real.rpow_two, sq_abs]
  rw [hint_add, hint_X, hint_Y] at hrio
  have hpow :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hrio (by positivity : 0 ≤ q / 2)
  rw [← Real.rpow_mul (by positivity), show (2 / q) * (q / 2) = 1 by field_simp [hq0.ne'],
    Real.rpow_one] at hpow
  exact hpow

/-- For `2 ≤ p < ∞` and any measure `μ`, `Lp ℝ p μ` is `(2, p.toReal - 1)`-smooth. -/
theorem isTwoSmoothWith_of_two_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) :
    NormedSpace.IsTwoSmoothWith (Lp ℝ p μ) (p.toReal - 1) := by
  have hq : 2 ≤ p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono hp_top hp2
  have hq0 : 0 < p.toReal := by linarith
  have hp0 : p ≠ 0 := (zero_lt_two.trans_le hp2).ne'
  refine ⟨by linarith, fun f g ↦ ?_⟩
  let q : ℝ := p.toReal
  let r : ℝ≥0∞ := ENNReal.ofReal (q / 2)
  have hr1 : 1 ≤ r := ENNReal.one_le_ofReal.mpr (by linarith)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_top : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr_toReal : r.toReal = q / 2 := ENNReal.toReal_ofReal (by linarith)
  let A : Ω → ℝ := fun ω ↦ (f ω) ^ 2
  let B : Ω → ℝ := fun ω ↦ (q - 1) * (g ω) ^ 2
  have hA_meas : AEStronglyMeasurable A μ := (Lp.aestronglyMeasurable f).pow 2
  have hB_meas : AEStronglyMeasurable B μ := ((Lp.aestronglyMeasurable g).pow 2).const_mul (q - 1)
  have hA_int_eq : ∀ ω : Ω, ‖A ω‖ ^ r.toReal = ‖f ω‖ ^ q := fun ω ↦ by
    rw [hr_toReal, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (f ω), ← Real.norm_eq_abs,
      ← Real.rpow_natCast ‖f ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hB_int_eq : ∀ ω : Ω, ‖B ω‖ ^ r.toReal = (q - 1) ^ (q / 2) * ‖g ω‖ ^ q := fun ω ↦ by
    have hq1 : 0 ≤ q - 1 := by linarith
    rw [hr_toReal, Real.norm_of_nonneg (mul_nonneg hq1 (sq_nonneg _)),
      Real.mul_rpow hq1 (sq_nonneg _), ← sq_abs (g ω), ← Real.norm_eq_abs,
      ← Real.rpow_natCast ‖g ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 2; push_cast; ring
  have hf_int := (Lp.memLp f).integrable_norm_rpow hp0 hp_top
  have hg_int := (Lp.memLp g).integrable_norm_rpow hp0 hp_top
  have hA_mem : MemLp A r μ := (integrable_norm_rpow_iff hA_meas hr0 hr_top).mp
    (hf_int.congr (ae_of_all μ fun ω ↦ (hA_int_eq ω).symm))
  have hB_mem : MemLp B r μ := (integrable_norm_rpow_iff hB_meas hr0 hr_top).mp
    ((hg_int.const_mul ((q - 1) ^ (q / 2))).congr (ae_of_all μ fun ω ↦ (hB_int_eq ω).symm))
  have hA_norm : lpNorm A r μ = ‖f‖ ^ 2 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hr0 hr_top hA_meas, hr_toReal]
    simp_rw [show ∀ ω, ‖A ω‖ ^ (q / 2) = ‖f ω‖ ^ q from fun ω ↦ by
      simpa [hr_toReal] using hA_int_eq ω]
    rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f, ← Real.rpow_mul (norm_nonneg f),
      show q * (q / 2)⁻¹ = (2 : ℝ) by rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hq0.ne'],
      Real.rpow_two]
  have hB_norm : lpNorm B r μ = (q - 1) * ‖g‖ ^ 2 := by
    have hq1 : 0 ≤ q - 1 := by linarith
    rw [lpNorm_eq_integral_norm_rpow_toReal hr0 hr_top hB_meas, hr_toReal]
    simp_rw [show ∀ ω, ‖B ω‖ ^ (q / 2) = (q - 1) ^ (q / 2) * ‖g ω‖ ^ q from fun ω ↦ by
      simpa [hr_toReal] using hB_int_eq ω]
    rw [integral_const_mul, Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top g,
      Real.mul_rpow (Real.rpow_nonneg hq1 _) (Real.rpow_nonneg (norm_nonneg g) _),
      ← Real.rpow_mul hq1, ← Real.rpow_mul (norm_nonneg g),
      show (q / 2) * (q / 2)⁻¹ = 1 by
        rw [inv_div, div_mul_div_cancel₀ two_ne_zero, div_self hq0.ne'],
      Real.rpow_one,
      show q * (q / 2)⁻¹ = (2 : ℝ) by rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hq0.ne'],
      Real.rpow_two]
  have hAB_norm : lpNorm (A + B) r μ ≤ ‖f‖ ^ 2 + (q - 1) * ‖g‖ ^ 2 :=
    (lpNorm_add_le hA_mem hr1).trans_eq (by rw [hA_norm, hB_norm])
  have hAB_mem : MemLp (A + B) r μ := hA_mem.add hB_mem
  have hAB_int : Integrable (fun ω ↦ (A ω + B ω) ^ (q / 2)) μ := by
    have h := hAB_mem.integrable_norm_rpow hr0 hr_top
    refine h.congr (ae_of_all μ fun ω ↦ ?_)
    have hnn : 0 ≤ A ω + B ω := add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    simp [Pi.add_apply, hr_toReal, Real.norm_of_nonneg hnn]
  have hadd_int := (Lp.memLp (f + g)).integrable_norm_rpow hp0 hp_top
  have hsub_int := (Lp.memLp (f - g)).integrable_norm_rpow hp0 hp_top
  have hae_pt : ∀ᵐ ω ∂μ,
      (‖(f + g) ω‖ ^ q + ‖(f - g) ω‖ ^ q) / 2 ≤ (A ω + B ω) ^ (q / 2) := by
    filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with ω hadd hsub
    rw [hadd, hsub]
    simpa only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs, A, B] using
      scalar_two_smooth_rpow_le hq (f ω) (g ω)
  have hint_le :
      (‖f + g‖ ^ q + ‖f - g‖ ^ q) / 2 ≤ ∫ ω, (A ω + B ω) ^ (q / 2) ∂μ := by
    have h1 : (‖f + g‖ ^ q + ‖f - g‖ ^ q) / 2 =
        ∫ ω, (‖(f + g) ω‖ ^ q + ‖(f - g) ω‖ ^ q) / 2 ∂μ := by
      rw [integral_div, integral_add hadd_int hsub_int,
        Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f + g),
        Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f - g)]
    rw [h1]
    exact integral_mono_ae ((hadd_int.add hsub_int).div_const 2) hAB_int hae_pt
  have hrpow_le : ((‖f + g‖ ^ q + ‖f - g‖ ^ q) / 2) ^ (2 / q) ≤ lpNorm (A + B) r μ := by
    have hpow := Real.rpow_le_rpow (by positivity) hint_le (by positivity : 0 ≤ 2 / q)
    refine hpow.trans_eq ?_
    rw [lpNorm_eq_integral_norm_rpow_toReal hr0 hr_top hAB_mem.aestronglyMeasurable, hr_toReal]
    congr 1
    · refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      have hnn : 0 ≤ A ω + B ω := add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      simp [Pi.add_apply, Real.norm_of_nonneg hnn]
    · field_simp [hq0.ne']
  have hconc := (Real.concaveOn_rpow (by positivity : 0 ≤ 2 / q)
    (div_le_one_of_le₀ hq hq0.le)).2
    (Set.mem_Ici.mpr (Real.rpow_nonneg (norm_nonneg (f + g)) q))
    (Set.mem_Ici.mpr (Real.rpow_nonneg (norm_nonneg (f - g)) q))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hsq1 : (‖f + g‖ ^ q) ^ (2 / q) = ‖f + g‖ ^ 2 := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  have hsq2 : (‖f - g‖ ^ q) ^ (2 / q) = ‖f - g‖ ^ 2 := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  rw [hsq1, hsq2, show (1 / 2 : ℝ) * ‖f + g‖ ^ q + (1 / 2 : ℝ) * ‖f - g‖ ^ q =
    (‖f + g‖ ^ q + ‖f - g‖ ^ q) / 2 by ring] at hconc
  have havg := hconc.trans (hrpow_le.trans hAB_norm)
  linarith

section FourWitness

local instance instTwoSmoothFactOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- On the two-point uniform probability space `Fin 2`, `Lp ℝ 4 (uniformOn univ)` is
`(2, 3)`-smooth. -/
theorem isTwoSmoothWith_four_three :
    NormedSpace.IsTwoSmoothWith
      (Lp ℝ 4 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))) 3 := by
  have h := isTwoSmoothWith_of_two_le (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))
    (p := 4) (by norm_num) (by simp)
  rwa [ENNReal.toReal_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] at h

private lemma norm_rpow_four_uniformOn_fin_two (u : Fin 2 → ℝ) :
    ‖(MemLp.of_discrete (p := 4) (f := u)
      (μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))).toLp u‖ ^ (4 : ℝ) =
      (u 0 ^ 4 + u 1 ^ 4) / 2 := by
  let μ : Measure (Fin 2) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))
  let f : Lp ℝ 4 μ := (MemLp.of_discrete (p := 4) (f := u)).toLp u
  have hmem : MemLp u 4 μ := MemLp.of_discrete
  have hint : ∫ i, ‖f i‖ ^ (4 : ℝ) ∂μ = ∫ i, u i ^ 4 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with i hi
    rw [hi, Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show |u i| ^ 4 = u i ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  have hLp := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by simp) f
  rw [h4] at hLp
  rw [← hLp, hint, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  have hμi : ∀ i : Fin 2, μ.real {i} = 1 / 2 := fun i ↦ by
    rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
      Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
    norm_num
  rw [hμi 0, hμi 1]
  simp only [smul_eq_mul]
  ring

private lemma norm_sq_rademacher_add_four (t : ℝ) :
    let μ : Measure (Fin 2) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))
    let u : Fin 2 → ℝ := fun _ ↦ 1
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then t else -t
    let f : Lp ℝ 4 μ := (MemLp.of_discrete (p := 4) (f := u)).toLp u
    let g : Lp ℝ 4 μ := (MemLp.of_discrete (p := 4) (f := v)).toLp v
    ‖f + g‖ ^ 2 = √(1 + 6 * t ^ 2 + t ^ 4) := by
  intro μ u v f g
  have hfg_eq : f + g = (MemLp.of_discrete (p := 4) (f := u + v)).toLp (u + v) := by
    ext1
    filter_upwards [Lp.coeFn_add f g, MemLp.coeFn_toLp (MemLp.of_discrete (p := 4) (f := u)),
      MemLp.coeFn_toLp (MemLp.of_discrete (p := 4) (f := v)),
      MemLp.coeFn_toLp (MemLp.of_discrete (p := 4) (f := u + v))] with i hi hu hv huv
    rw [hi, Pi.add_apply, hu, hv, huv]
    rfl
  have h4 := norm_rpow_four_uniformOn_fin_two (u + v)
  change ‖(MemLp.of_discrete (p := 4) (f := u + v)).toLp (u + v)‖ ^ (4 : ℝ) = _ at h4
  rw [← hfg_eq] at h4
  have hv0 : v 0 = t := rfl
  have hv1 : v 1 = -t := by simp [v]
  have hu0 : u 0 = 1 := rfl
  have hu1 : u 1 = 1 := rfl
  have hval : ((u + v) 0 ^ 4 + (u + v) 1 ^ 4) / 2 = 1 + 6 * t ^ 2 + t ^ 4 := by
    simp only [Pi.add_apply, hu0, hu1, hv0, hv1]
    ring
  rw [hval, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4
  rw [← Real.sqrt_sq (sq_nonneg ‖f + g‖), show (‖f + g‖ ^ 2) ^ 2 = ‖f + g‖ ^ 4 by ring, h4]

/-- Sharpness of `D = 3` on `Lp ℝ 4 (uniformOn univ)`: no constant `D < 3` yields
`IsTwoSmoothWith`. -/
theorem not_isTwoSmoothWith_four_of_lt_three {D : ℝ} (hD : D < 3) :
    ¬ NormedSpace.IsTwoSmoothWith
      (Lp ℝ 4 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))) D := by
  intro hsm
  have hD1 : 1 ≤ D := hsm.one_le
  have hD_pos : 0 < D := by linarith
  let μ : Measure (Fin 2) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))
  let t : ℝ := √((3 - D) / D ^ 2)
  have ht_sq : t ^ 2 = (3 - D) / D ^ 2 := Real.sq_sqrt (div_nonneg (by linarith) (sq_nonneg D))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (by linarith) (sq_pos_of_pos hD_pos))
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then t else -t
  let f : Lp ℝ 4 μ := (MemLp.of_discrete (p := 4) (f := u)).toLp u
  let g : Lp ℝ 4 μ := (MemLp.of_discrete (p := 4) (f := v)).toLp v
  have hr4 : ∀ x : ℝ, x ^ (4 : ℝ) = (x ^ 2) ^ 2 := fun x ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hf_sq : ‖f‖ ^ 2 = 1 := by
    have h4 := norm_rpow_four_uniformOn_fin_two u
    change ‖f‖ ^ (4 : ℝ) = (u 0 ^ 4 + u 1 ^ 4) / 2 at h4
    have hu_eval : (u 0 ^ 4 + u 1 ^ 4) / 2 = 1 ^ 2 := by simp [u]
    exact (sq_eq_sq₀ (sq_nonneg _) zero_le_one).mp (by rw [← hr4 ‖f‖, h4, hu_eval])
  have hg_sq : ‖g‖ ^ 2 = t ^ 2 := by
    have h4 := norm_rpow_four_uniformOn_fin_two v
    change ‖g‖ ^ (4 : ℝ) = (v 0 ^ 4 + v 1 ^ 4) / 2 at h4
    have ht4 : (v 0 ^ 4 + v 1 ^ 4) / 2 = (t ^ 2) ^ 2 := by
      have hv0 : v 0 = t := rfl
      have hv1 : v 1 = -t := by simp [v]
      rw [hv0, hv1]; ring
    exact (sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)).mp (by rw [← hr4 ‖g‖, h4, ht4])
  have hfg_add_sq : ‖f + g‖ ^ 2 = √(1 + 6 * t ^ 2 + t ^ 4) := norm_sq_rademacher_add_four t
  have hfg_sub_sq : ‖f - g‖ ^ 2 = √(1 + 6 * t ^ 2 + t ^ 4) := by
    have hneg : -g = (MemLp.of_discrete (p := 4)
        (f := fun i : Fin 2 ↦ if i = 0 then -t else - -t)).toLp
        (fun i : Fin 2 ↦ if i = 0 then -t else - -t) := by
      ext1
      filter_upwards [Lp.coeFn_neg g, MemLp.coeFn_toLp (MemLp.of_discrete (p := 4) (f := v)),
        MemLp.coeFn_toLp (MemLp.of_discrete (p := 4)
          (f := fun i : Fin 2 ↦ if i = 0 then -t else - -t))] with i hi hv hnv
      rw [hi, Pi.neg_apply, hv, hnv]; fin_cases i <;> simp [v]
    have hsub := norm_sq_rademacher_add_four (-t)
    dsimp only at hsub; rw [← hneg, ← sub_eq_add_neg] at hsub
    simpa only [even_two.neg_pow, show (-t) ^ 4 = t ^ 4 by ring] using hsub
  have h2s := hsm.norm_sq_add_norm_sq_le f g
  rw [hfg_add_sq, hfg_sub_sq, hf_sq, hg_sq] at h2s
  have hsqrt_le : √(1 + 6 * t ^ 2 + t ^ 4) ≤ 1 + D * t ^ 2 := by linarith
  have hsq_le : 1 + 6 * t ^ 2 + t ^ 4 ≤ (1 + D * t ^ 2) ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2)
  have hdiv_t2 : (6 - 2 * D) * t ^ 2 ≤ (D ^ 2 - 1) * t ^ 4 := by linarith
  have hstep : 6 - 2 * D ≤ (D ^ 2 - 1) * t ^ 2 := by nlinarith [sq_pos_of_pos ht_pos]
  rw [ht_sq] at hstep
  have hmul_D2 : (6 - 2 * D) * D ^ 2 ≤ (D ^ 2 - 1) * (3 - D) := by
    have h1 := mul_le_mul_of_nonneg_right hstep (sq_nonneg D)
    rwa [mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos hD_pos).ne'] at h1
  have h3D : 0 < 3 - D := by linarith
  have hfinal : 2 * D ^ 2 ≤ D ^ 2 - 1 := by nlinarith
  nlinarith

/-- Negative witness on `Lp ℝ 4 (uniformOn univ)`: `(2, √3)`-smoothness fails even though
`(2, 3)`-smoothness holds (`MeasureTheory.Lp.isTwoSmoothWith_four_three`). -/
theorem not_isTwoSmoothWith_four_sqrt_three :
    ¬ NormedSpace.IsTwoSmoothWith
      (Lp ℝ 4 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))) (Real.sqrt 3) :=
  not_isTwoSmoothWith_four_of_lt_three (by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]; norm_num)

end FourWitness

end MeasureTheory.Lp
