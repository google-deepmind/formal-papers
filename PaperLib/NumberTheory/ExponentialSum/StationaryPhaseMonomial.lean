module

public import PaperLib.NumberTheory.ExponentialSum.ExponentPairOrder
public import PaperLib.NumberTheory.ExponentialSum.StationaryPhaseEval

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Monomial-Phase Stationary-Phase Asymptotics

Specializations of the general `C^5` quantitative stationary-phase theorem
(`CircleMethod.norm_integral_stdExp_sub_stationaryPhase_le`) under standard Lean axioms:
- Explicit constant `CircleMethod.stationaryPhaseMonomialConst` depending only on the monomial
  exponent `s > 0`;
- Quantitative stationary-phase evaluation for finite-order Graham--Kolesnik monomial phases
  `g(t) + y * t` satisfying `CircleMethod.HasMonomialSmoothScaleOrder 5`;
- Concrete quadratic-phase benchmark `φ(t) = (lam / 2) * (t - c) ^ 2` where all higher
  derivatives (`k ≥ 3`) vanish identically and `C₂ = 1`.

## Main declarations

- `CircleMethod.stationaryPhaseMonomialConst`
- `CircleMethod.stationaryPhaseMonomialConst_def`
- `CircleMethod.stationaryPhaseMonomialConst_apply`
- `CircleMethod.stationaryPhaseMonomialConst_pos`
- `CircleMethod.norm_integral_stdExp_sub_stationaryPhase_of_hasMonomial`
- `CircleMethod.norm_integral_stdExp_quadratic_sub_stationaryPhase_le`

## References

* Joshua Stucky, *Certain floor function sums over powers*, arXiv:2208.05589 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace CircleMethod

/-! ### 1. Explicit Monomial-Phase Constant -/

section MonomialConstant

/-- Explicit positive constant depending only on the monomial exponent `s > 0` for the
stationary-phase evaluation of finite-order Graham--Kolesnik monomial phases. -/
noncomputable def stationaryPhaseMonomialConst (s : ℝ) : ℝ :=
  3 * (3 * (2 : ℝ) ^ (s + 1)) ^ 4 *
    (1 + Real.sqrt ((2 : ℝ) ^ (s + 2) / s) +
      24 * (2 : ℝ) ^ (2 * s) * ((s + 1) * (s + 3) ^ 2 / s) +
      144 * (2 : ℝ) ^ (3 * s) * ((s + 1) ^ 2 * (s + 3) ^ 2 / s))

/-- Definitional equality for `CircleMethod.stationaryPhaseMonomialConst`. -/
theorem stationaryPhaseMonomialConst_def :
    stationaryPhaseMonomialConst = fun s : ℝ ↦
      3 * (3 * (2 : ℝ) ^ (s + 1)) ^ 4 *
        (1 + Real.sqrt ((2 : ℝ) ^ (s + 2) / s) +
          24 * (2 : ℝ) ^ (2 * s) * ((s + 1) * (s + 3) ^ 2 / s) +
          144 * (2 : ℝ) ^ (3 * s) * ((s + 1) ^ 2 * (s + 3) ^ 2 / s)) := by
  unfold stationaryPhaseMonomialConst; rfl

/-- Pointwise evaluation of `CircleMethod.stationaryPhaseMonomialConst`. -/
theorem stationaryPhaseMonomialConst_apply (s : ℝ) :
    stationaryPhaseMonomialConst s =
      3 * (3 * (2 : ℝ) ^ (s + 1)) ^ 4 *
        (1 + Real.sqrt ((2 : ℝ) ^ (s + 2) / s) +
          24 * (2 : ℝ) ^ (2 * s) * ((s + 1) * (s + 3) ^ 2 / s) +
          144 * (2 : ℝ) ^ (3 * s) * ((s + 1) ^ 2 * (s + 3) ^ 2 / s)) := by
  unfold stationaryPhaseMonomialConst; rfl

/-- Positivity of `CircleMethod.stationaryPhaseMonomialConst s` for every `s > 0`. -/
theorem stationaryPhaseMonomialConst_pos {s : ℝ} (hs : 0 < s) :
    0 < stationaryPhaseMonomialConst s := by
  rw [stationaryPhaseMonomialConst_apply]; positivity

end MonomialConstant

/-! ### 2. Monomial-Phase Stationary-Phase Theorem and Quadratic Benchmark -/

section MonomialAndBenchmarks

private lemma iteratedDeriv_add_linear_of_deriv_ne_zero {g : ℝ → ℝ} {y x : ℝ}
    (hd1 : deriv g x ≠ 0) (hd2 : iteratedDeriv 2 g x ≠ 0) :
    deriv (fun t ↦ g t + y * t) x = deriv g x + y ∧
      ∀ k : ℕ, 2 ≤ k → iteratedDeriv k (fun t ↦ g t + y * t) x = iteratedDeriv k g x := by
  have hdiff_d1 : DifferentiableAt ℝ (deriv g) x :=
    differentiableAt_of_deriv_ne_zero (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2)
  have hev_d1 : deriv (fun t ↦ g t + y * t) =ᶠ[𝓝 x] fun t ↦ deriv g t + y := by
    filter_upwards [hdiff_d1.continuousAt.eventually_ne hd1] with t ht
    exact ((differentiableAt_of_deriv_ne_zero ht).hasDerivAt.add
      (by simpa using (hasDerivAt_id t).const_mul y)).deriv
  have hev_d2 : iteratedDeriv 2 (fun t ↦ g t + y * t) =ᶠ[𝓝 x] iteratedDeriv 2 g := by
    filter_upwards [hev_d1.eventually_nhds] with t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      Filter.EventuallyEq.deriv_eq ht, deriv_add_const]
  have hev_ge : ∀ m : ℕ,
      iteratedDeriv (m + 2) (fun t ↦ g t + y * t) =ᶠ[𝓝 x] iteratedDeriv (m + 2) g := by
    intro m; induction m with
    | zero => exact hev_d2
    | succ m ih =>
      filter_upwards [ih.eventually_nhds] with t ht
      rw [show m + 1 + 2 = (m + 2) + 1 by omega,
        iteratedDeriv_succ (n := m + 2), iteratedDeriv_succ (n := m + 2)]
      exact Filter.EventuallyEq.deriv_eq ht
  refine ⟨hev_d1.eq_of_nhds, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (hev_ge m).eq_of_nhds

private lemma monomial_scale_combine {s A B L ua ub : ℝ}
    (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hL0 : 0 < L) (hLB : L ≤ B)
    (hua : 0 ≤ ua) (hub : 0 ≤ ub) :
    3 * (3 * (2 : ℝ) ^ (s + 1)) ^ 4 *
        (1 / (ua + Real.sqrt (s * (2 : ℝ) ^ (-(s + 2)) * (A / B))) +
          1 / (ub + Real.sqrt (s * (2 : ℝ) ^ (-(s + 2)) * (A / B))) +
          ((3 / 2 : ℝ) * (s * (s + 1)) * (A / B ^ 2) +
              L * ((3 / 2 : ℝ) * (s * (s + 1) * (s + 2)) * (A / B ^ 3)) +
              L ^ 2 * ((3 / 2 : ℝ) * (s * (s + 1) * (s + 2) * (s + 3)) * (A / B ^ 4))) /
            (s * (2 : ℝ) ^ (-(s + 2)) * (A / B)) ^ 2 +
          L * ((3 / 2 : ℝ) * (s * (s + 1)) * (A / B ^ 2) +
                L * ((3 / 2 : ℝ) * (s * (s + 1) * (s + 2)) * (A / B ^ 3))) ^ 2 /
            (s * (2 : ℝ) ^ (-(s + 2)) * (A / B)) ^ 3) ≤
      stationaryPhaseMonomialConst s *
        (1 / (ua + Real.sqrt (A / B)) + 1 / (ub + Real.sqrt (A / B)) + 1 / A) := by
  set α₂ : ℝ := s * (2 : ℝ) ^ (-(s + 2))
  set C₂ : ℝ := 3 * (2 : ℝ) ^ (s + 1)
  set lam₂ : ℝ := α₂ * (A / B)
  set lam₃ : ℝ := (3 / 2 : ℝ) * (s * (s + 1)) * (A / B ^ 2)
  set lam₄ : ℝ := (3 / 2 : ℝ) * (s * (s + 1) * (s + 2)) * (A / B ^ 3)
  set lam₅ : ℝ := (3 / 2 : ℝ) * (s * (s + 1) * (s + 2) * (s + 3)) * (A / B ^ 4)
  have hα₂_pos : 0 < α₂ := by positivity
  have hlam₂_pos : 0 < lam₂ := by positivity
  have hα₂_inv : α₂⁻¹ = (2 : ℝ) ^ (s + 2) / s := by
    dsimp only [α₂]; rw [mul_inv, Real.rpow_neg two_pos.le, inv_inv, div_eq_mul_inv, mul_comm]
  have hend : ∀ u : ℝ, 0 ≤ u →
      1 / (u + Real.sqrt lam₂) ≤
        (1 + Real.sqrt ((2 : ℝ) ^ (s + 2) / s)) * (1 / (u + Real.sqrt (A / B))) := fun u hu ↦ by
    rw [show lam₂ = α₂ * (A / B) from rfl, Real.sqrt_mul hα₂_pos.le (A / B), mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : Real.sqrt α₂ * Real.sqrt ((2 : ℝ) ^ (s + 2) / s) = 1 := by
      rw [← hα₂_inv, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr hα₂_pos).ne']
    nlinarith [Real.sqrt_pos.mpr hα₂_pos, Real.sqrt_pos.mpr (div_pos hA hB),
      Real.sqrt_nonneg ((2 : ℝ) ^ (s + 2) / s), h1]
  have h4le : L * lam₄ ≤ (3 / 2 : ℝ) * (s * (s + 1) * (s + 2)) * (A / B ^ 2) :=
    (mul_le_mul_of_nonneg_right hLB (by positivity)).trans_eq
      (by dsimp only [lam₄]; field_simp [hB.ne'])
  have h5le : L ^ 2 * lam₅ ≤ (3 / 2 : ℝ) * (s * (s + 1) * (s + 2) * (s + 3)) * (A / B ^ 2) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0.le hLB 2) (by positivity)).trans_eq
      (by dsimp only [lam₅]; field_simp [hB.ne'])
  have h2pow_k : ∀ k : ℕ, (α₂ ^ k)⁻¹ = (2 : ℝ) ^ ((k : ℝ) * s + 2 * (k : ℝ)) / s ^ k := fun k ↦ by
    dsimp only [α₂]
    rw [mul_pow, mul_inv, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le,
      show -(s + 2) * (k : ℝ) = -((k : ℝ) * s + 2 * (k : ℝ)) by ring,
      Real.rpow_neg two_pos.le, inv_inv, div_eq_mul_inv, mul_comm]
  have hrem1 : (lam₃ + L * lam₄ + L ^ 2 * lam₅) / lam₂ ^ 2 ≤
      (24 * (2 : ℝ) ^ (2 * s) * ((s + 1) * (s + 3) ^ 2 / s)) * (1 / A) := by
    have hnum : lam₃ + L * lam₄ + L ^ 2 * lam₅ ≤
        ((3 / 2 : ℝ) * (s * (s + 1) * (s + 3) ^ 2)) * (A / B ^ 2) := by dsimp only [lam₃]; nlinarith
    calc _ ≤ ((3 / 2 : ℝ) * (s * (s + 1) * (s + 3) ^ 2)) * (A / B ^ 2) / lam₂ ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = ((3 / 2 : ℝ) * (s * (s + 1) * (s + 3) ^ 2)) * (α₂ ^ 2)⁻¹ * (1 / A) := by
          dsimp only [lam₂]; field_simp [hα₂_pos.ne', hA.ne', hB.ne']
      _ = (24 * (2 : ℝ) ^ (2 * s) * ((s + 1) * (s + 3) ^ 2 / s)) * (1 / A) := by
          have h2 := h2pow_k 2; norm_num at h2
          rw [h2, Real.rpow_add two_pos, show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]
          field_simp [hs.ne', hA.ne']; ring
  have hrem2 : L * (lam₃ + L * lam₄) ^ 2 / lam₂ ^ 3 ≤
      (144 * (2 : ℝ) ^ (3 * s) * ((s + 1) ^ 2 * (s + 3) ^ 2 / s)) * (1 / A) := by
    have hsum : lam₃ + L * lam₄ ≤ ((3 / 2 : ℝ) * (s * (s + 1) * (s + 3))) * (A / B ^ 2) := by
      dsimp only [lam₃]; nlinarith
    have hnum : L * (lam₃ + L * lam₄) ^ 2 ≤
        B * (((3 / 2 : ℝ) * (s * (s + 1) * (s + 3))) * (A / B ^ 2)) ^ 2 :=
      mul_le_mul hLB (pow_le_pow_left₀ (by positivity) hsum 2) (sq_nonneg _) hB.le
    calc _ ≤ B * (((3 / 2 : ℝ) * (s * (s + 1) * (s + 3))) * (A / B ^ 2)) ^ 2 / lam₂ ^ 3 :=
          div_le_div_of_nonneg_right hnum (pow_nonneg hlam₂_pos.le 3)
      _ = ((3 / 2 : ℝ) * (s * (s + 1) * (s + 3))) ^ 2 * (α₂ ^ 3)⁻¹ * (1 / A) := by
          dsimp only [lam₂]; field_simp [hα₂_pos.ne', hA.ne', hB.ne']
      _ = (144 * (2 : ℝ) ^ (3 * s) * ((s + 1) ^ 2 * (s + 3) ^ 2 / s)) * (1 / A) := by
          have h3 := h2pow_k 3; norm_num at h3
          rw [h3, Real.rpow_add two_pos, show (2 : ℝ) ^ (6 : ℝ) = 64 by norm_num]
          field_simp [hs.ne', hA.ne']; ring
  set M₁ : ℝ := 1 + Real.sqrt ((2 : ℝ) ^ (s + 2) / s)
  set M₂ : ℝ := 24 * (2 : ℝ) ^ (2 * s) * ((s + 1) * (s + 3) ^ 2 / s) +
    144 * (2 : ℝ) ^ (3 * s) * ((s + 1) ^ 2 * (s + 3) ^ 2 / s)
  have h1 := hend ua hua; have h2 := hend ub hub
  have hinner : 1 / (ua + Real.sqrt lam₂) + 1 / (ub + Real.sqrt lam₂) +
      (lam₃ + L * lam₄ + L ^ 2 * lam₅) / lam₂ ^ 2 + L * (lam₃ + L * lam₄) ^ 2 / lam₂ ^ 3 ≤
      (M₁ + M₂) * (1 / (ua + Real.sqrt (A / B)) + 1 / (ub + Real.sqrt (A / B)) + 1 / A) := by
    have hpa : 0 ≤ 1 / (ua + Real.sqrt (A / B)) := by positivity
    have hpb : 0 ≤ 1 / (ub + Real.sqrt (A / B)) := by positivity
    have hpA : 0 ≤ 1 / A := by positivity
    calc _ ≤ M₁ * (1 / (ua + Real.sqrt (A / B))) + M₁ * (1 / (ub + Real.sqrt (A / B))) +
            M₂ * (1 / A) := by dsimp only [M₁, M₂]; linarith
      _ ≤ _ := by nlinarith [show 0 ≤ M₁ by positivity, show 0 ≤ M₂ by positivity]
  calc 3 * C₂ ^ 4 * (1 / (ua + Real.sqrt lam₂) + 1 / (ub + Real.sqrt lam₂) +
        (lam₃ + L * lam₄ + L ^ 2 * lam₅) / lam₂ ^ 2 +
        L * (lam₃ + L * lam₄) ^ 2 / lam₂ ^ 3)
      ≤ (3 * C₂ ^ 4) * ((M₁ + M₂) *
          (1 / (ua + Real.sqrt (A / B)) + 1 / (ub + Real.sqrt (A / B)) + 1 / A)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = stationaryPhaseMonomialConst s *
          (1 / (ua + Real.sqrt (A / B)) + 1 / (ub + Real.sqrt (A / B)) + 1 / A) := by
        rw [stationaryPhaseMonomialConst_apply]; dsimp only [C₂, M₁, M₂]; ring

/-- Stationary-phase evaluation for a finite-order Graham--Kolesnik monomial phase
`φ(t) = g(t) + y * t` satisfying `CircleMethod.HasMonomialSmoothScaleOrder 5 g B h s A ε`
with `deriv g B < 0`, `0 < B`, `h ≤ B`, `0 < A`, `ε ≤ 1 / 2`, interior stationary point
`c ∈ Set.Ioo a b ⊆ Set.Icc B (B + h)` with `deriv g c = -y`. -/
theorem norm_integral_stdExp_sub_stationaryPhase_of_hasMonomial
    {g : ℝ → ℝ} {B h s A ε a b c y : ℝ}
    (hB : 0 < B) (hhB : h ≤ B) (hA : 0 < A) (hε1 : ε ≤ 1 / 2)
    (hg : HasMonomialSmoothScaleOrder 5 g B h s A ε)
    (hgB : deriv g B < 0)
    (hBa : B ≤ a) (hac : a < c) (hcb : c < b) (hbBh : b ≤ B + h)
    (hstat : deriv g c = -y) :
    ‖(∫ t in a..b, stdExp (g t + y * t)) -
        stdExp (1 / 8) * stdExp (g c + y * c) / (Real.sqrt (iteratedDeriv 2 g c) : ℂ)‖ ≤
      stationaryPhaseMonomialConst s *
        (1 / (|deriv g a + y| + Real.sqrt (A / B)) +
          1 / (|deriv g b + y| + Real.sqrt (A / B)) + 1 / A) := by
  rcases hasMonomialSmoothScaleOrder_iff.mp hg with ⟨hs, hcd_g, σ, hσ, hbd⟩
  have hsub : Set.Icc a b ⊆ Set.Icc B (B + h) := Set.Icc_subset_Icc hBa hbBh
  have hB_mem : B ∈ Set.Icc B (B + h) := ⟨le_rfl, by linarith⟩
  have hBs : B ^ s * B ^ (-s) = 1 := by rw [← Real.rpow_add hB, add_neg_cancel, Real.rpow_zero]
  have h0B := hbd 0 (by omega) B hB_mem
  simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
    add_zero, iteratedDeriv_one] at h0B
  have hmulB : ∀ c₀ : ℝ, c₀ * (A * B ^ s) * B ^ (-s) = c₀ * A := fun c₀ ↦ by
    calc _ = c₀ * A * (B ^ s * B ^ (-s)) := by ring
      _ = c₀ * A := by rw [hBs, mul_one]
  have hε0 : 0 ≤ ε :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ((hmulB ε) ▸ h0B)) hA
  have hσ_neg : σ = -1 := by
    rcases hσ with rfl | rfl
    · exfalso; rw [hmulB 1, hmulB ε, one_mul, abs_le] at h0B; nlinarith
    · rfl
  subst hσ_neg
  have hrpow_ub : ∀ (p : ℕ) {x : ℝ}, x ∈ Set.Icc B (B + h) →
      B ^ s * x ^ (-(s + (p : ℝ))) ≤ B ^ (-(p : ℝ)) := fun p x hx ↦
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hB hx.1 (by linarith [Nat.cast_nonneg (α := ℝ) p]))
      (Real.rpow_nonneg hB.le s)).trans_eq (by rw [← Real.rpow_add hB]; ring_nf)
  have hrpow_lb : ∀ (p : ℕ) {x : ℝ}, x ∈ Set.Icc B (B + h) →
      (2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(p : ℝ)) ≤ B ^ s * x ^ (-(s + (p : ℝ))) := fun p x hx ↦ by
    calc (2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(p : ℝ))
        = B ^ s * ((2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(s + (p : ℝ)))) := by
          rw [mul_left_comm, ← Real.rpow_add hB]; ring_nf
      _ = B ^ s * (2 * B) ^ (-(s + (p : ℝ))) := by rw [Real.mul_rpow two_pos.le hB.le]
      _ ≤ B ^ s * x ^ (-(s + (p : ℝ))) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hB hx.1) (by linarith [hx.2, hhB])
            (by linarith [Nat.cast_nonneg (α := ℝ) p])) (Real.rpow_nonneg hB.le s)
  let φ : ℝ → ℝ := fun t ↦ g t + y * t
  have hφ_rel : ∀ x ∈ Set.Icc B (B + h),
      deriv φ x = deriv g x + y ∧ ∀ k : ℕ, 2 ≤ k → iteratedDeriv k φ x = iteratedDeriv k g x := by
    intro x hx; have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
    have h0 := hbd 0 (by omega) x hx
    simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
      add_zero, iteratedDeriv_one, abs_le] at h0
    have h1 := hbd 1 (by omega) x hx
    simp only [Nat.reduceAdd, pow_one, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
      add_zero, Nat.cast_one, abs_le] at h1
    have hM0 : 0 < A * B ^ s * x ^ (-s) := by positivity
    have hM1 : 0 < s * (A * B ^ s) * x ^ (-(s + 1)) := by positivity
    exact iteratedDeriv_add_linear_of_deriv_ne_zero (by nlinarith) (by nlinarith)
  let α₂ : ℝ := s * (2 : ℝ) ^ (-(s + 2))
  let C₂ : ℝ := 3 * (2 : ℝ) ^ (s + 1)
  let lam₂ : ℝ := α₂ * (A / B)
  let lam₃ : ℝ := (3 / 2 : ℝ) * (s * (s + 1)) * (A / B ^ 2)
  let lam₄ : ℝ := (3 / 2 : ℝ) * (s * (s + 1) * (s + 2)) * (A / B ^ 3)
  let lam₅ : ℝ := (3 / 2 : ℝ) * (s * (s + 1) * (s + 2) * (s + 3)) * (A / B ^ 4)
  have h2pow : (2 : ℝ) ^ (-(s + 2)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(s + 1)) := by
    rw [show -(s + 2) = (-1 : ℝ) + -(s + 1) by ring, Real.rpow_add two_pos, Real.rpow_neg_one]
    norm_num
  have h2inv : (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ (-(s + 1)) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have h2_φ : ∀ t ∈ Set.Icc a b, lam₂ ≤ iteratedDeriv 2 φ t ∧ iteratedDeriv 2 φ t ≤ C₂ * lam₂ := by
    intro t ht; have htm := hsub ht; rw [(hφ_rel t htm).2 2 le_rfl]
    have h1 := hbd 1 (by omega) t htm
    simp only [Nat.reduceAdd, pow_one, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
      add_zero, Nat.cast_one] at h1
    rw [show (-1 : ℝ) * (-1) * s * (A * B ^ s) * t ^ (-(s + 1)) =
        s * A * (B ^ s * t ^ (-(s + 1))) by ring,
      show ε * s * (A * B ^ s) * t ^ (-(s + 1)) =
        ε * (s * A * (B ^ s * t ^ (-(s + 1)))) by ring, abs_le] at h1
    have hlb := hrpow_lb 1 htm; have hub := hrpow_ub 1 htm
    simp only [Nat.cast_one, Real.rpow_neg_one] at hlb hub
    constructor
    · calc lam₂ = (1 / 2 : ℝ) * (s * A * ((2 : ℝ) ^ (-(s + 1)) * B⁻¹)) := by
              dsimp only [lam₂, α₂]; rw [h2pow, div_eq_mul_inv]; ring
        _ ≤ (1 - ε) * (s * A * (B ^ s * t ^ (-(s + 1)))) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hlb (by positivity))
                (by positivity) (by linarith)
        _ ≤ iteratedDeriv 2 g t := by linarith [h1.1]
    · calc iteratedDeriv 2 g t ≤ (1 + ε) * (s * A * (B ^ s * t ^ (-(s + 1)))) := by linarith [h1.2]
        _ ≤ (1 + ε) * (s * A * B⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hub (by positivity)) (by linarith)
        _ ≤ (3 / 2 : ℝ) * (s * A * B⁻¹) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C₂ * lam₂ := by
              dsimp only [lam₂, C₂, α₂]; rw [h2pow, div_eq_mul_inv]
              calc 3 / 2 * (s * A * B⁻¹)
                  = 3 / 2 * (s * A * B⁻¹) * ((2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ (-(s + 1))) := by
                      rw [h2inv, mul_one]
                _ = _ := by ring
  have hhigher : ∀ (p : ℕ), p < 5 → 2 ≤ p + 1 → ∀ t ∈ Set.Icc a b,
      |iteratedDeriv (p + 1) φ t| ≤
        (3 / 2 : ℝ) * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A / B ^ p) := by
    intro p hp hp2 t ht; have htm := hsub ht; rw [(hφ_rel t htm).2 (p + 1) hp2]
    set Q : ℝ := ∏ i ∈ Finset.range p, (s + (i : ℝ))
    have hQ_nn : 0 ≤ Q := Finset.prod_nonneg fun i _ ↦ by positivity
    have ht_pos : 0 < t := lt_of_lt_of_le hB htm.1
    have hmain : |(-1 : ℝ) * (-1 : ℝ) ^ p * Q * (A * B ^ s) * t ^ (-(s + (p : ℝ)))| =
        Q * (A * B ^ s) * t ^ (-(s + (p : ℝ))) := by
      rw [show (-1 : ℝ) * (-1 : ℝ) ^ p * Q * (A * B ^ s) * t ^ (-(s + (p : ℝ))) =
          ((-1 : ℝ) * (-1 : ℝ) ^ p) * (Q * (A * B ^ s) * t ^ (-(s + (p : ℝ)))) by ring,
        abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, one_mul,
        abs_of_nonneg (by positivity)]
    have hub := hrpow_ub p htm; rw [Real.rpow_neg hB.le, Real.rpow_natCast] at hub
    have htri := abs_sub_abs_le_abs_sub (iteratedDeriv (p + 1) g t)
      ((-1 : ℝ) * (-1 : ℝ) ^ p * Q * (A * B ^ s) * t ^ (-(s + (p : ℝ))))
    have hbdp := hbd p hp t htm
    calc |iteratedDeriv (p + 1) g t|
        ≤ (1 + ε) * (Q * A * (B ^ s * t ^ (-(s + (p : ℝ))))) := by
          have : |iteratedDeriv (p + 1) g t| -
              |(-1 : ℝ) * (-1 : ℝ) ^ p * Q * (A * B ^ s) * t ^ (-(s + (p : ℝ)))| ≤
              ε * Q * (A * B ^ s) * t ^ (-(s + (p : ℝ))) := htri.trans hbdp
          rw [hmain] at this; linarith
      _ ≤ (3 / 2 : ℝ) * (Q * A * (B ^ p)⁻¹) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hub (by positivity))
            (by positivity) (by positivity)
      _ = (3 / 2 : ℝ) * Q * (A / B ^ p) := by rw [div_eq_mul_inv]; ring
  have h3_φ : ∀ t ∈ Set.Icc a b, |iteratedDeriv 3 φ t| ≤ lam₃ := fun t ht ↦
    (hhigher 2 (by omega) (by omega) t ht).trans_eq (by
      dsimp only [lam₃]; simp [Finset.prod_range_succ])
  have h4_φ : ∀ t ∈ Set.Icc a b, |iteratedDeriv 4 φ t| ≤ lam₄ := fun t ht ↦
    (hhigher 3 (by omega) (by omega) t ht).trans_eq (by
      dsimp only [lam₄]; simp [Finset.prod_range_succ, mul_assoc])
  have h5_φ : ∀ t ∈ Set.Icc a b, |iteratedDeriv 5 φ t| ≤ lam₅ := fun t ht ↦
    (hhigher 4 (by omega) (by omega) t ht).trans_eq (by
      dsimp only [lam₅]; simp [Finset.prod_range_succ, mul_assoc])
  have hmain := norm_integral_stdExp_sub_stationaryPhase_le (φ := φ)
    hac hcb (by positivity : 0 < lam₂)
    (((hcd_g.mono hsub).of_le le_top).add (contDiffOn_const.mul contDiffOn_id))
    (by rw [(hφ_rel c (hsub ⟨hac.le, hcb.le⟩)).1, hstat, neg_add_cancel])
    h2_φ h3_φ h4_φ h5_φ
  rw [(hφ_rel a (hsub ⟨le_rfl, (hac.trans hcb).le⟩)).1,
    (hφ_rel b (hsub ⟨(hac.trans hcb).le, le_rfl⟩)).1,
    (hφ_rel c (hsub ⟨hac.le, hcb.le⟩)).2 2 le_rfl] at hmain
  have hL_le : b - a ≤ B := by
    have : 0 ≤ h := by linarith [hhB, hBa, hac, hcb, hbBh]
    linarith
  dsimp only [C₂, lam₂, α₂, lam₃, lam₄, lam₅] at hmain
  exact hmain.trans (monomial_scale_combine
    (ua := |deriv g a + y|) (ub := |deriv g b + y|)
    hs hA hB (sub_pos.mpr (hac.trans hcb)) hL_le (abs_nonneg _) (abs_nonneg _))

/-- Concrete positive benchmark: stationary-phase evaluation of the quadratic phase
`φ(t) = (lam / 2) * (t - c) ^ 2` on `[a, b]` with `a < c < b` and `lam > 0`, where all higher
derivatives (`k ≥ 3`) vanish identically and `C₂ = 1`. -/
theorem norm_integral_stdExp_quadratic_sub_stationaryPhase_le
    {a b c lam : ℝ} (hac : a < c) (hcb : c < b) (hlam : 0 < lam) :
    ‖(∫ t in a..b, stdExp ((lam / 2) * (t - c) ^ 2)) -
        stdExp (1 / 8) / (Real.sqrt lam : ℂ)‖ ≤
      3 * (1 / (lam * (c - a) + Real.sqrt lam) + 1 / (lam * (b - c) + Real.sqrt lam)) := by
  let φ : ℝ → ℝ := fun t ↦ (lam / 2) * (t - c) ^ 2
  have hd1 : ∀ t : ℝ, deriv φ t = lam * (t - c) := fun t ↦
    ((((hasDerivAt_id t).sub_const c).pow 2).const_mul (lam / 2) |>.congr_deriv
      (by simp only [id_eq]; ring)).deriv
  have hd2 : ∀ t : ℝ, iteratedDeriv 2 φ t = lam := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv φ = fun x ↦ lam * (x - c) from funext hd1]
    exact ((((hasDerivAt_id t).sub_const c).const_mul lam).congr_deriv (by simp)).deriv
  have hd_hi : ∀ k : ℕ, 3 ≤ k → ∀ t : ℝ, iteratedDeriv k φ t = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      intro t
      rw [iteratedDeriv_succ, show iteratedDeriv 2 φ = fun _ ↦ lam from funext hd2, deriv_const]
    | succ m ih =>
      intro t
      rw [iteratedDeriv_succ,
        show iteratedDeriv (m + 3) φ = fun _ ↦ 0 from funext (ih (by omega)), deriv_const]
  have hmain := norm_integral_stdExp_sub_stationaryPhase_le (φ := φ)
    (lam₂ := lam) (C₂ := 1) (lam₃ := 0) (lam₄ := 0) (lam₅ := 0)
    hac hcb hlam ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).contDiffOn)
    (by rw [hd1, sub_self, mul_zero])
    (fun t _ ↦ by rw [hd2, one_mul]; exact ⟨le_rfl, le_rfl⟩)
    (fun t _ ↦ by rw [hd_hi 3 le_rfl, abs_zero])
    (fun t _ ↦ by rw [hd_hi 4 (by omega), abs_zero])
    (fun t _ ↦ by rw [hd_hi 5 (by omega), abs_zero])
  have hda : |deriv φ a| = lam * (c - a) := by
    rw [hd1, show lam * (a - c) = -(lam * (c - a)) by ring, abs_neg,
      abs_of_pos (mul_pos hlam (sub_pos.mpr hac))]
  have hdb : |deriv φ b| = lam * (b - c) := by
    rw [hd1, abs_of_pos (mul_pos hlam (sub_pos.mpr hcb))]
  rw [hda, hdb, show φ c = 0 by dsimp only [φ]; ring, stdExp_zero, mul_one, hd2] at hmain
  simpa [φ] using hmain

end MonomialAndBenchmarks

end CircleMethod
