module

public import PaperLib.Probability.RandomMatrixUniversality.ResolventFactors

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single-Factor `L^{2q}` Moment Bounds for Resolvent Fluctuations

Proves unified `L^{2q}` moment bounds for base factors `Q_u(-(G^{(T)}_{uu})⁻¹)` and product
factors `BResFac.prod` of independent-entry Hermitian random matrices on
`(BUpIdx N → ℂ, Measure.pi μ)`, together with elementary convexity and Cauchy–Schwarz helpers
used by `FluctuationAveraging`.

## Main declarations

* `ProbabilityTheory.add2_pow_le`: elementary `(a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p)` bound.
* `ProbabilityTheory.setIntegral_le_sqrt_mul_sqrt`: set-integral Cauchy–Schwarz bound.
* `ProbabilityTheory.integral_norm_factor_pow_le`: unified `L^{2q}` moment bound for any valid
  `BResFac`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Elementary convexity and Cauchy–Schwarz helpers -/

section FactorHelpers

/-- Elementary convexity bound `(a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p)` for `a, b ≥ 0`. -/
lemma add2_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hconv := (convexOn_pow p).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, div_eq_inv_mul, mul_one] at hconv
  have h1 : (2 : ℝ)⁻¹ * a + (2 : ℝ)⁻¹ * b = (2 : ℝ)⁻¹ * (a + b) := by ring
  rw [h1, mul_pow, inv_pow] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  have hle : (2 : ℝ)⁻¹ * a ^ p + (2 : ℝ)⁻¹ * b ^ p ≤ a ^ p + b ^ p := by
    have ha' : 0 ≤ a ^ p := pow_nonneg ha p
    have hb' : 0 ≤ b ^ p := pow_nonneg hb p
    linarith
  exact hmul.trans (mul_le_mul_of_nonneg_left hle (by positivity))

private lemma add3_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (p : ℕ) :
    (a + b + c) ^ p ≤ (3 : ℝ) ^ p * (a ^ p + b ^ p + c ^ p) := by
  have hconv := (convexOn_pow p).map_sum_le (t := (Finset.univ : Finset (Fin 3)))
    (w := fun _ ↦ (3 : ℝ)⁻¹) (p := ![a, b, c])
    (fun _ _ ↦ by positivity) (by norm_num [Fin.sum_univ_three])
    (fun i _ ↦ by fin_cases i <;> simp [ha, hb, hc])
  simp only [Fin.sum_univ_three, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hconv
  have h1 : (3 : ℝ)⁻¹ * a + (3 : ℝ)⁻¹ * b + (3 : ℝ)⁻¹ * c = (3 : ℝ)⁻¹ * (a + b + c) := by ring
  rw [h1, mul_pow, inv_pow] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ p)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  have hle : (3 : ℝ)⁻¹ * a ^ p + (3 : ℝ)⁻¹ * b ^ p + (3 : ℝ)⁻¹ * c ^ p ≤
      a ^ p + b ^ p + c ^ p := by
    have ha' : 0 ≤ a ^ p := pow_nonneg ha p
    have hb' : 0 ≤ b ^ p := pow_nonneg hb p
    have hc' : 0 ≤ c ^ p := pow_nonneg hc p
    linarith
  exact hmul.trans (mul_le_mul_of_nonneg_left hle (by positivity))

private lemma mergeRow_mergeRow_eq {N : ℕ} (i : Fin N) (x y w : BUpIdx N → ℂ) :
    mergeRow i (mergeRow i x y) w = mergeRow i x w := by
  ext p
  simp only [mergeRow_def]
  by_cases hp : p ∈ rowSet i <;> simp [hp]

/-- Elementary Cauchy–Schwarz bound for a set integral of a nonnegative function. -/
lemma setIntegral_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {S : Set α} (hS : MeasurableSet S) {g : α → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_meas : AEStronglyMeasurable g ν)
    (hg2 : Integrable (fun x ↦ g x ^ 2) ν) :
    IntegrableOn g S ν ∧
      ∫ x in S, g x ∂ν ≤ Real.sqrt (∫ x, g x ^ 2 ∂ν) * Real.sqrt (ν S).toReal := by
  have hg1 : Integrable g ν := by
    refine Integrable.mono' (hg2.add (integrable_const (1 : ℝ))) hg_meas (ae_of_all ν fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (hg_nn x)]
    nlinarith [sq_nonneg (g x - 1)]
  refine ⟨hg1.integrableOn, ?_⟩
  set I : ℝ := ∫ x in S, g x ∂ν
  set A : ℝ := (ν S).toReal
  set B' : ℝ := ∫ x, g x ^ 2 ∂ν
  have hI_nn : 0 ≤ I := setIntegral_nonneg hS fun x _ ↦ hg_nn x
  have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
  have hB'_nn : 0 ≤ B' := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hquad (t : ℝ) (ht : 0 ≤ t) : 2 * t * I ≤ t ^ 2 * A + B' := by
    have hpt : ∀ x, 2 * t * (S.indicator g x) ≤
        t ^ 2 * (S.indicator (fun _ ↦ (1 : ℝ)) x) + g x ^ 2 := fun x ↦ by
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx, mul_one]
        nlinarith [sq_nonneg (t - g x)]
      · simp only [Set.indicator_of_notMem hx, mul_zero, zero_add]
        exact sq_nonneg (g x)
    have hind_g : Integrable (S.indicator g) ν := hg1.indicator hS
    have hind_1 : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) ν := (integrable_const _).indicator hS
    have hrhs_int : Integrable (fun x ↦ t ^ 2 * S.indicator (fun _ ↦ (1 : ℝ)) x + g x ^ 2) ν :=
      (hind_1.const_mul (t ^ 2)).add hg2
    have hint := integral_mono (hind_g.const_mul (2 * t)) hrhs_int hpt
    rw [integral_const_mul, integral_indicator hS, integral_add (hind_1.const_mul _) hg2,
      integral_const_mul, integral_indicator hS, setIntegral_const] at hint
    simpa [I, A, B', Measure.real] using hint
  by_cases hA0 : A = 0
  · have hI0 : I ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have h := hquad ((B' + 1) / I) (by positivity)
      rw [hA0, mul_zero, zero_add] at h
      have h1 : 2 * ((B' + 1) / I) * I = 2 * (B' + 1) := by field_simp [hpos.ne']
      linarith
    rw [hA0, Real.sqrt_zero, mul_zero]
    exact hI0
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    by_cases hB0 : B' = 0
    · have hI0 : I ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have h := hquad (I / A) (by positivity)
        rw [hB0, add_zero] at h
        have h1 : 2 * (I / A) * I = 2 * (I ^ 2 / A) := by ring
        have h2 : (I / A) ^ 2 * A = I ^ 2 / A := by field_simp [hA_pos.ne']
        have h3 : 0 < I ^ 2 / A := by positivity
        linarith
      rw [hB0, Real.sqrt_zero, zero_mul]
      exact hI0
    · have hB_pos : 0 < B' := lt_of_le_of_ne hB'_nn (Ne.symm hB0)
      set t := Real.sqrt B' / Real.sqrt A
      have ht_pos : 0 < t := by positivity
      have h := hquad t ht_pos.le
      have ht2A : t ^ 2 * A = B' := by
        dsimp only [t]
        rw [div_pow, Real.sq_sqrt hB'_nn, Real.sq_sqrt hA_nn,
          div_mul_cancel₀ _ hA_pos.ne']
      have h2tI : 2 * t * I ≤ 2 * B' := by linarith
      have hmul : 2 * Real.sqrt B' * I ≤ 2 * B' * Real.sqrt A := by
        have := mul_le_mul_of_nonneg_right h2tI (Real.sqrt_nonneg A)
        dsimp only [t] at this
        have hrew : 2 * (Real.sqrt B' / Real.sqrt A) * I * Real.sqrt A =
            2 * Real.sqrt B' * I := by
          field_simp [(Real.sqrt_pos.mpr hA_pos).ne']
        linarith
      have hB_sq : B' = Real.sqrt B' * Real.sqrt B' := (Real.mul_self_sqrt hB'_nn).symm
      nlinarith [Real.sqrt_pos.mpr hB_pos]

end FactorHelpers

/-! ### Single-factor `L^{2q}` moment bounds (base and product factors) -/

section SingleFactorBounds

private lemma combine_three_terms_bound {N q : ℕ} (hq : 1 ≤ q) {M S1 S2 X : ℝ}
    (hM_ge : 1 ≤ M) (hX_nn : 0 ≤ X) (hS1_nn : 0 ≤ S1) (hS2_nn : 0 ≤ S2)
    (hN_X : (1 + M) / (N : ℝ) ^ q ≤ (1 + M) * X)
    (hS1_X : S1 / (N : ℝ) ^ (2 * q) ≤ (25 : ℝ) ^ q * X)
    (hS2_X : S2 / (N : ℝ) ^ (2 * q) ≤ (25 : ℝ) ^ q * X) :
    (3 : ℝ) ^ (2 * q) * ((1 + M) / (N : ℝ) ^ q +
      (2 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M) / (N : ℝ) ^ (2 * q)) *
        ((2 * q : ℝ) ^ (2 * q)) * S1 +
      (4 * q : ℝ) * ((1 + M) / (N : ℝ) ^ (2 * q)) * ((4 * q : ℝ) ^ (4 * q)) * S2) ≤
      3 * (3 : ℝ) ^ (2 * q) * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M)) *
        ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q * X := by
  have h1M : 0 ≤ 1 + M := by linarith
  have hc1 :
      (1 : ℝ) ≤ (4 * q : ℝ) * (2 : ℝ) ^ (2 * q) * ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ 4 * q))
          (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 4 * q))))
      (one_le_pow₀ (by norm_num))
  have hc2 : (2 * q : ℝ) * ((2 * q : ℝ) ^ (2 * q)) ≤ (4 * q : ℝ) * ((4 * q : ℝ) ^ (4 * q)) := by
    have hq1 : (1 : ℝ) ≤ 2 * q := by exact_mod_cast (by omega : 1 ≤ 2 * q)
    have hq2 : (2 * q : ℝ) ≤ 4 * q := by linarith
    have hp1 : ((2 * q : ℝ) ^ (2 * q)) ≤ (4 * q : ℝ) ^ (2 * q) :=
      pow_le_pow_left₀ (by positivity) hq2 (2 * q)
    have hp2 : (4 * q : ℝ) ^ (2 * q) ≤ (4 * q : ℝ) ^ (4 * q) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    exact mul_le_mul hq2 (hp1.trans hp2) (by positivity) (by positivity)
  set A : ℝ := (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M)) *
      ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q * X
  have ht1 : (1 + M) / (N : ℝ) ^ q ≤ A := by
    have h := le_mul_of_one_le_left (mul_nonneg h1M hX_nn) hc1
    have hA : A = ((4 * q : ℝ) * (2 : ℝ) ^ (2 * q) * ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q) *
        ((1 + M) * X) := by dsimp only [A]; ring
    linarith
  have ht2 : (2 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M) / (N : ℝ) ^ (2 * q)) *
      ((2 * q : ℝ) ^ (2 * q)) * S1 ≤ A := by
    have hrew : (2 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M) / (N : ℝ) ^ (2 * q)) *
          ((2 * q : ℝ) ^ (2 * q)) * S1 =
        ((2 * q : ℝ) * ((2 * q : ℝ) ^ (2 * q))) * ((2 : ℝ) ^ (2 * q) * (1 + M)) *
          (S1 / (N : ℝ) ^ (2 * q)) := by ring
    rw [hrew]
    have hc2' : ((2 * q : ℝ) * ((2 * q : ℝ) ^ (2 * q))) * ((2 : ℝ) ^ (2 * q) * (1 + M)) ≤
        ((4 * q : ℝ) * ((4 * q : ℝ) ^ (4 * q))) * ((2 : ℝ) ^ (2 * q) * (1 + M)) :=
      mul_le_mul_of_nonneg_right hc2 (by positivity)
    have h := mul_le_mul hc2' hS1_X (by positivity) (by positivity)
    have hA : A = ((4 * q : ℝ) * ((4 * q : ℝ) ^ (4 * q))) * ((2 : ℝ) ^ (2 * q) * (1 + M)) *
        ((25 : ℝ) ^ q * X) := by dsimp only [A]; ring
    linarith
  have ht3 : (4 * q : ℝ) * ((1 + M) / (N : ℝ) ^ (2 * q)) * ((4 * q : ℝ) ^ (4 * q)) * S2 ≤ A := by
    have hrew : (4 * q : ℝ) * ((1 + M) / (N : ℝ) ^ (2 * q)) * ((4 * q : ℝ) ^ (4 * q)) * S2 =
        ((4 * q : ℝ) * (1 + M) * ((4 * q : ℝ) ^ (4 * q))) * (S2 / (N : ℝ) ^ (2 * q)) := by ring
    rw [hrew]
    have hle1 : (4 * q : ℝ) * (1 + M) * ((4 * q : ℝ) ^ (4 * q)) ≤
        (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M)) * ((4 * q : ℝ) ^ (4 * q)) := by
      have : 1 + M ≤ (2 : ℝ) ^ (2 * q) * (1 + M) :=
        le_mul_of_one_le_left h1M (one_le_pow₀ (by norm_num))
      gcongr
    have h := mul_le_mul hle1 hS2_X (by positivity) (by positivity)
    have hA : A = (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M)) * ((4 * q : ℝ) ^ (4 * q)) *
        ((25 : ℝ) ^ q * X) := by dsimp only [A]; ring
    linarith
  calc (3 : ℝ) ^ (2 * q) * _
      ≤ (3 : ℝ) ^ (2 * q) * (3 * A) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by dsimp only [A]; ring

/-- Conditional `y`-integral `L^{2q}` bound for a base factor `Q_u(-(G^{(T)}_{uu})⁻¹)`. -/
private lemma integral_norm_base_mergeRow_le {N q Q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hQ : 4 * q ≤ Q)
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im) {B : ℝ} (hB_lo : (Real.sqrt N)⁻¹ ≤ B)
    (hB_hi : 8 * ((2 * q + 1 : ℕ) : ℝ) * B ≤ 1) {M : ℝ} (hM_ge : 1 ≤ M)
    (hmean : ∀ p : BUpIdx N, ∫ w, w ∂(μ p) = 0)
    (hLp : ∀ p : BUpIdx N, MemLp (fun w : ℂ ↦ w) (Q : ℝ≥0∞) (μ p))
    (hM : ∀ p : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ Q ∂(μ p) ≤ M)
    {u : Fin N} {T : Finset (Fin N)} (hT_card : T.card ≤ 2 * q) (huT : u ∉ T) (c : Bool)
    (x : BUpIdx N → ℂ) :
    Integrable
      (fun y ↦ ‖(BResFac.base u T c).eval (Measure.pi μ) z (mergeRow u x y)‖ ^ (2 * q))
      (Measure.pi μ) ∧
    ∫ y, ‖(BResFac.base u T c).eval (Measure.pi μ) z (mergeRow u x y)‖ ^ (2 * q)
        ∂(Measure.pi μ) ≤
      (3 * (3 : ℝ) ^ (2 * q) * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M)) *
        ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q) * B ^ (2 * q) +
        ((fluctGoodEvent z B)ᶜ.indicator
          (fun _ ↦ (3 * (3 : ℝ) ^ (2 * q) * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M)) *
            ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q) * (1 + z.im⁻¹) ^ (2 * q)) x) := by
  set ν := Measure.pi μ
  have hsq_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hB_pos : 0 < B := lt_of_lt_of_le (inv_pos.mpr hsq_pos) hB_lo
  have hLp4q (p : BUpIdx N) : MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ p) :=
    (hLp p).mono_exponent (by exact_mod_cast hQ)
  -- Upper-triangular coordinate map for row `u` (off-diagonal entries `a ≠ u`).
  let idxOf (a : {a : Fin N // a ≠ u}) : BUpIdx N :=
    if h : a.val ≤ u then ⟨(a.val, u), h⟩ else ⟨(u, a.val), le_of_not_ge h⟩
  have hidx_inj : Function.Injective idxOf := by
    intro a b hab
    dsimp only [idxOf] at hab
    by_cases ha : a.val ≤ u <;> by_cases hb : b.val ≤ u
    · simp only [ha, hb, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hab
      exact Subtype.ext hab.1
    · simp only [ha, hb, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hab
      exact absurd hab.1 a.property
    · simp only [ha, hb, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hab
      exact absurd hab.2 a.property
    · simp only [ha, hb, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hab
      exact Subtype.ext hab.2
  let ξ (a : {a : Fin N // a ≠ u}) (y : BUpIdx N → ℂ) : ℂ :=
    if h : a.val ≤ u then y ⟨(a.val, u), h⟩ else star (y ⟨(u, a.val), le_of_not_ge h⟩)
  have hξ_entry (a : {a : Fin N // a ≠ u}) (x y : BUpIdx N → ℂ) :
      hermMatrixOfUpper (mergeRow u x y) a.val u = ξ a y := by
    rw [hermMatrixOfUpper_def]
    by_cases ha : a.val ≤ u
    · have hmem : (⟨(a.val, u), ha⟩ : BUpIdx N) ∈ rowSet u := by simp [rowSet_def]
      simp [ξ, ha, a.property, mergeRow_def, hmem]
    · have hmem : (⟨(u, a.val), le_of_not_ge ha⟩ : BUpIdx N) ∈ rowSet u := by simp [rowSet_def]
      simp [ξ, ha, mergeRow_def, hmem]
  have hξ_star (a : {a : Fin N // a ≠ u}) (x y : BUpIdx N → ℂ) :
      hermMatrixOfUpper (mergeRow u x y) u a.val = star (ξ a y) := by
    rw [← hξ_entry a x y]
    simpa using ((isHermitian_hermMatrixOfUpper (mergeRow u x y)).apply u a.val).symm
  have hdiag_u (x y : BUpIdx N → ℂ) :
      hermMatrixOfUpper (mergeRow u x y) u u = ((y ⟨(u, u), le_rfl⟩).re : ℂ) := by
    rw [hermMatrixOfUpper_def]
    have hmem : (⟨(u, u), le_rfl⟩ : BUpIdx N) ∈ rowSet u := by simp [rowSet_def]
    simp [mergeRow_def, hmem]
  have hindep_all : iIndepFun (fun p : BUpIdx N ↦ fun y : BUpIdx N → ℂ ↦ y p) ν :=
    iIndepFun_pi (X := fun _ ↦ (id : ℂ → ℂ)) fun _ ↦ aemeasurable_id
  have hindep_ξ : iIndepFun ξ ν := by
    have heq : ξ = fun a ↦ (fun w : ℂ ↦ if a.val ≤ u then w else star w) ∘
        fun y : BUpIdx N → ℂ ↦ y (idxOf a) := by
      funext a y
      dsimp only [ξ, idxOf, Function.comp_apply]
      split_ifs <;> rfl
    rw [heq]
    refine (hindep_all.precomp hidx_inj).comp
      (g := fun a (w : ℂ) ↦ if a.val ≤ u then w else star w) (fun a ↦ ?_)
    split_ifs
    · exact measurable_id
    · exact Complex.continuous_conj.measurable
  have hξ_law (a : {a : Fin N // a ≠ u}) :
      MemLp (ξ a) ((4 * q : ℕ) : ℝ≥0∞) ν ∧ ∫ y, ξ a y ∂ν = 0 ∧
        ∫ y, ‖ξ a y‖ ^ (4 * q) ∂ν ≤ (1 + M) / (N : ℝ) ^ (2 * q) := by
    have hmp := measurePreserving_eval μ (idxOf a)
    have hraw_Lp : MemLp (fun y : BUpIdx N → ℂ ↦ y (idxOf a)) ((4 * q : ℕ) : ℝ≥0∞) ν :=
      (hLp4q (idxOf a)).comp_measurePreserving hmp
    have hraw_mean : ∫ y : BUpIdx N → ℂ, y (idxOf a) ∂ν = 0 := by
      have h1 := (integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact (hLp4q (idxOf a)).aestronglyMeasurable)).symm
      rw [hmp.map_eq] at h1
      exact h1.trans (hmean (idxOf a))
    have ⟨hint4, hbd4⟩ := integral_norm_pow_le_of_higher hN hQ (hLp (idxOf a)) (hM (idxOf a))
    have hpow_eq : (Real.sqrt N) ^ (4 * q) = (N : ℝ) ^ (2 * q) := by
      rw [show 4 * q = 2 * (2 * q) by omega, pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]
    rw [hpow_eq] at hbd4
    have hraw_pow : ∫ y : BUpIdx N → ℂ, ‖y (idxOf a)‖ ^ (4 * q) ∂ν ≤
        (1 + M) / (N : ℝ) ^ (2 * q) := by
      have h1 := (integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hint4.aestronglyMeasurable)).symm
      rw [hmp.map_eq] at h1
      exact h1.le.trans hbd4
    by_cases ha : a.val ≤ u
    · have hξeq : ξ a = fun y ↦ y (idxOf a) := funext fun y ↦ by simp [ξ, idxOf, ha]
      rw [hξeq]; exact ⟨hraw_Lp, hraw_mean, hraw_pow⟩
    · have hξeq : ξ a = fun y ↦ star (y (idxOf a)) := funext fun y ↦ by simp [ξ, idxOf, ha]
      rw [hξeq]
      refine ⟨hraw_Lp.star, ?_, ?_⟩
      · simpa [Complex.star_def, integral_conj] using congrArg star hraw_mean
      · simpa only [norm_star] using hraw_pow
  -- Centered squared-norm variables `ζ a y = ‖ξ a y‖^2 - E[‖ξ a‖^2]`.
  let ζ (a : {a : Fin N // a ≠ u}) (y : BUpIdx N → ℂ) : ℂ :=
    (((‖ξ a y‖ ^ 2 - ∫ w, ‖ξ a w‖ ^ 2 ∂ν) : ℝ) : ℂ)
  have hindep_ζ : iIndepFun ζ ν :=
    hindep_ξ.comp (g := fun a (w : ℂ) ↦ (((‖w‖ ^ 2 - ∫ v, ‖ξ a v‖ ^ 2 ∂ν) : ℝ) : ℂ))
      (fun _ ↦ by fun_prop)
  have hζ_spec (a : {a : Fin N // a ≠ u}) :
      MemLp (ζ a) ((2 * q : ℕ) : ℝ≥0∞) ν ∧ ∫ y, ζ a y ∂ν = 0 ∧
        ∫ y, ‖ζ a y‖ ^ (2 * q) ∂ν ≤ (2 : ℝ) ^ (2 * q) * (1 + M) / (N : ℝ) ^ (2 * q) := by
    have hLp4 := (hξ_law a).1
    have hLp2 : MemLp (ξ a) ((2 : ℕ) : ℝ≥0∞) ν :=
      hLp4.mono_exponent (by exact_mod_cast (by omega : 2 ≤ 4 * q))
    have hsq_int : Integrable (fun y ↦ ‖ξ a y‖ ^ 2) ν := hLp2.integrable_norm_pow'
    have hsq_Lp : MemLp (fun y ↦ (‖ξ a y‖ ^ 2 : ℝ)) ((2 * q : ℕ) : ℝ≥0∞) ν := by
      have hξ_meas : AEStronglyMeasurable (ξ a) ν :=
        (by dsimp only [ξ]; split_ifs <;> fun_prop : Measurable (ξ a)).aestronglyMeasurable
      rw [MemLp, inhmgELpNorm_eq_eLpNorm (by exact_mod_cast (by omega : 1 ≤ 2 * q)),
        eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (by exact_mod_cast (by omega : 2 * q ≠ 0)) (ENNReal.natCast_ne_top _)
        hsq_int.aestronglyMeasurable]
      have h4 : eLpNorm (ξ a) ((4 * q : ℕ) : ℝ≥0∞) ν < ∞ := hLp4.eLpNorm_lt_top
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (by exact_mod_cast (by omega : 4 * q ≠ 0)) (ENNReal.natCast_ne_top _) hξ_meas] at h4
      convert h4 using 1
      refine lintegral_congr fun y ↦ ?_
      have hnn : 0 ≤ ‖ξ a y‖ := norm_nonneg _
      rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast, Real.eNorm_eq_ofReal (sq_nonneg _),
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
      congr 1
      rw [show (‖ξ a y‖ ^ 2) = ‖ξ a y‖ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hnn]
      push_cast; ring_nf
    have hζ_Lp : MemLp (ζ a) ((2 * q : ℕ) : ℝ≥0∞) ν :=
      Complex.ofRealCLM.comp_memLp' (hsq_Lp.sub (memLp_const _))
    have hζ_mean : ∫ y, ζ a y ∂ν = 0 := by
      dsimp only [ζ]
      rw [integral_complex_ofReal, integral_sub hsq_int (integrable_const _), integral_const]
      simp
    have hsq_pow : ∫ y, ‖ξ a y‖ ^ (4 * q) ∂ν = ∫ y, (‖ξ a y‖ ^ 2) ^ (2 * q) ∂ν := by
      congr 1; funext y; rw [← pow_mul, show 2 * (2 * q) = 4 * q by omega]
    have h4int : Integrable (fun y ↦ ‖ξ a y‖ ^ (4 * q)) ν := hLp4.integrable_norm_pow'
    have hjens : (∫ y, ‖ξ a y‖ ^ 2 ∂ν) ^ (2 * q) ≤ ∫ y, ‖ξ a y‖ ^ (4 * q) ∂ν := by
      rw [hsq_pow]
      exact (convexOn_pow (2 * q)).map_integral_le (continuous_pow _).continuousOn isClosed_Ici
        (ae_of_all ν fun _ ↦ sq_nonneg _) hsq_int
        (by simpa only [Function.comp_def, ← pow_mul, show 2 * (2 * q) = 4 * q by omega]
          using h4int)
    have hpt : ∀ y, ‖ζ a y‖ ^ (2 * q) ≤
        (2 : ℝ) ^ (2 * q - 1) * (‖ξ a y‖ ^ (4 * q) + (∫ w, ‖ξ a w‖ ^ 2 ∂ν) ^ (2 * q)) := by
      intro y
      have hnn : 0 ≤ ∫ w, ‖ξ a w‖ ^ 2 ∂ν := integral_nonneg fun w ↦ sq_nonneg ‖ξ a w‖
      have h1 : ‖ζ a y‖ ≤ ‖ξ a y‖ ^ 2 + ∫ w, ‖ξ a w‖ ^ 2 ∂ν := by
        dsimp only [ζ]
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hnn])
      have hconv := (convexOn_pow (2 * q)).2 (Set.mem_Ici.mpr (sq_nonneg ‖ξ a y‖))
        (Set.mem_Ici.mpr hnn)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, div_eq_inv_mul, mul_one] at hconv
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 (2 * q)
      have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * q))
      have hsum2 : (2 : ℝ)⁻¹ * ‖ξ a y‖ ^ 2 + (2 : ℝ)⁻¹ * ∫ w, ‖ξ a w‖ ^ 2 ∂ν =
          (2 : ℝ)⁻¹ * (‖ξ a y‖ ^ 2 + ∫ w, ‖ξ a w‖ ^ 2 ∂ν) := by ring
      rw [hsum2, mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
      have h2p : (2 : ℝ) ^ (2 * q) * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (2 * q - 1) := by
        conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by omega, pow_succ]
        field_simp
      have hrhs : (2 : ℝ) ^ (2 * q) *
          ((2 : ℝ)⁻¹ * (‖ξ a y‖ ^ 2) ^ (2 * q) +
            (2 : ℝ)⁻¹ * (∫ w, ‖ξ a w‖ ^ 2 ∂ν) ^ (2 * q)) =
          (2 : ℝ) ^ (2 * q - 1) * (‖ξ a y‖ ^ (4 * q) + (∫ w, ‖ξ a w‖ ^ 2 ∂ν) ^ (2 * q)) := by
        rw [← mul_add, ← mul_assoc, h2p, ← pow_mul, show 2 * (2 * q) = 4 * q by omega]
      linarith
    have hbd : ∫ y, ‖ζ a y‖ ^ (2 * q) ∂ν ≤ (2 : ℝ) ^ (2 * q) * ∫ y, ‖ξ a y‖ ^ (4 * q) ∂ν := by
      calc ∫ y, ‖ζ a y‖ ^ (2 * q) ∂ν
          ≤ ∫ y, (2 : ℝ) ^ (2 * q - 1) *
              (‖ξ a y‖ ^ (4 * q) + (∫ w, ‖ξ a w‖ ^ 2 ∂ν) ^ (2 * q)) ∂ν :=
            integral_mono hζ_Lp.integrable_norm_pow'
              ((h4int.add (integrable_const _)).const_mul _) hpt
        _ = (2 : ℝ) ^ (2 * q - 1) *
              ((∫ y, ‖ξ a y‖ ^ (4 * q) ∂ν) + (∫ w, ‖ξ a w‖ ^ 2 ∂ν) ^ (2 * q)) := by
            rw [integral_const_mul, integral_add h4int (integrable_const _), integral_const]
            simp
        _ ≤ (2 : ℝ) ^ (2 * q - 1) *
              ((∫ y, ‖ξ a y‖ ^ (4 * q) ∂ν) + ∫ y, ‖ξ a y‖ ^ (4 * q) ∂ν) := by gcongr
        _ = (2 : ℝ) ^ (2 * q) * ∫ y, ‖ξ a y‖ ^ (4 * q) ∂ν := by
            have h2p : (2 : ℝ) ^ (2 * q) = (2 : ℝ) ^ (2 * q - 1) * 2 := by
              conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by omega, pow_succ]
            rw [h2p]; ring
    refine ⟨hζ_Lp, hζ_mean, hbd.trans ?_⟩
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hξ_law a).2.2 (by positivity)
  -- Diagonal entry `y ↦ ((y ⟨(u, u), le_rfl⟩).re : ℂ)` moment bound.
  have hdiag_spec :
      ∫ y : BUpIdx N → ℂ, ((y ⟨(u, u), le_rfl⟩).re : ℂ) ∂ν = 0 ∧
      Integrable (fun y : BUpIdx N → ℂ ↦ ‖((y ⟨(u, u), le_rfl⟩).re : ℂ)‖ ^ (2 * q)) ν ∧
      ∫ y : BUpIdx N → ℂ, ‖((y ⟨(u, u), le_rfl⟩).re : ℂ)‖ ^ (2 * q) ∂ν ≤
        (1 + M) / (N : ℝ) ^ q := by
    let puu : BUpIdx N := ⟨(u, u), le_rfl⟩
    have hmp := measurePreserving_eval μ puu
    have hraw_Lp : MemLp (fun y : BUpIdx N → ℂ ↦ y puu) ((4 * q : ℕ) : ℝ≥0∞) ν :=
      (hLp4q puu).comp_measurePreserving hmp
    have hraw_mean : ∫ y : BUpIdx N → ℂ, y puu ∂ν = 0 := by
      have h1 := (integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact (hLp4q puu).aestronglyMeasurable)).symm
      rw [hmp.map_eq] at h1
      exact h1.trans (hmean puu)
    have hre_mean : ∫ y : BUpIdx N → ℂ, ((y puu).re : ℂ) ∂ν = 0 := by
      have hre1 : Integrable (fun y : BUpIdx N → ℂ ↦ y puu) ν :=
        hraw_Lp.integrable (by exact_mod_cast (by omega : 1 ≤ 4 * q))
      have hre2 : ∫ y : BUpIdx N → ℂ, (y puu).re ∂ν = (∫ y, y puu ∂ν).re :=
        Complex.reCLM.integral_comp_comm hre1
      rw [integral_complex_ofReal, hre2, hraw_mean]; simp
    have ⟨hint2, hbd2⟩ := integral_norm_pow_le_of_higher hN (by omega : 2 * q ≤ Q)
      (hLp puu) (hM puu)
    have hpow_eq : (Real.sqrt N) ^ (2 * q) = (N : ℝ) ^ q := by
      rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]
    rw [hpow_eq] at hbd2
    have hnorm_int : Integrable (fun y : BUpIdx N → ℂ ↦ ‖y puu‖ ^ (2 * q)) ν :=
      hmp.integrable_comp_of_integrable hint2
    have hre_int : Integrable (fun y : BUpIdx N → ℂ ↦ ‖((y puu).re : ℂ)‖ ^ (2 * q)) ν :=
      Integrable.mono' hnorm_int
        ((Complex.continuous_ofReal.comp
          (Complex.continuous_re.comp (continuous_apply puu))).norm.pow
          (2 * q)).aestronglyMeasurable
        (ae_of_all ν fun y ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [Complex.norm_real] using Complex.abs_re_le_norm (y puu)) (2 * q))
    refine ⟨hre_mean, hre_int, ?_⟩
    calc ∫ y, ‖((y puu).re : ℂ)‖ ^ (2 * q) ∂ν
        ≤ ∫ y, ‖y puu‖ ^ (2 * q) ∂ν :=
          integral_mono hre_int hnorm_int fun y ↦ pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [Complex.norm_real] using Complex.abs_re_le_norm (y puu)) (2 * q)
      _ = ∫ w, ‖w‖ ^ (2 * q) ∂(μ puu) := by
          have h1 := (integral_map hmp.measurable.aemeasurable
            (by rw [hmp.map_eq]; exact hint2.aestronglyMeasurable)).symm
          rw [hmp.map_eq] at h1; exact h1
      _ ≤ (1 + M) / (N : ℝ) ^ q := hbd2
  -- Inner `y`-integral bound for `x`.
  set Kbase : ℝ := 3 * (3 : ℝ) ^ (2 * q) * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M)) *
      ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q
  have hinner :
      Integrable (fun y ↦ ‖(BResFac.base u T c).eval ν z (mergeRow u x y)‖ ^ (2 * q)) ν ∧
      ∫ y, ‖(BResFac.base u T c).eval ν z (mergeRow u x y)‖ ^ (2 * q) ∂ν ≤
        Kbase * B ^ (2 * q) +
          ((fluctGoodEvent z B)ᶜ.indicator (fun _ ↦ Kbase * (1 + z.im⁻¹) ^ (2 * q)) x) := by
    let G (a b : Fin N) : ℂ := bMinRes (hermMatrixOfUpper x) (insert u T) z a b
    let coef (a : {a : Fin N // a ≠ u}) : ℂ := if a.val ∉ T then G a.val a.val else 0
    let Bmat : Matrix {a : Fin N // a ≠ u} {a : Fin N // a ≠ u} ℂ :=
      Matrix.of fun a b ↦ if a.val ∉ T ∧ b.val ∉ T then G a.val b.val else 0
    have hraw_eq (y : BUpIdx N → ℂ) :
        -(bMinRes (hermMatrixOfUpper (mergeRow u x y)) T z u u)⁻¹ =
          z - ((y ⟨(u, u), le_rfl⟩).re : ℂ) +
            (∑ a : {a : Fin N // a ≠ u}, coef a * ((‖ξ a y‖ ^ 2 : ℝ) : ℂ)) +
            offDiagQuadForm Bmat ξ y := by
      have hschur := inv_minorRes_self_eq (isHermitian_hermMatrixOfUpper (mergeRow u x y))
        T hz huT
      rw [hschur, hdiag_u x y]
      have hGeq (a b : Fin N) :
          bMinRes (hermMatrixOfUpper (mergeRow u x y)) (insert u T) z a b = G a b := by
        simp only [G, minorRes_hermMatrixOfUpper_mergeRow_of_mem _ _ (Finset.mem_insert_self u T)]
      have hsum_split :
          ∑ a ∈ Finset.univ.filter (fun w : Fin N ↦ w ∉ insert u T),
            ∑ b ∈ Finset.univ.filter (fun w : Fin N ↦ w ∉ insert u T),
              hermMatrixOfUpper (mergeRow u x y) u a * G a b *
                hermMatrixOfUpper (mergeRow u x y) b u =
          (∑ a : {a : Fin N // a ≠ u}, coef a * ((‖ξ a y‖ ^ 2 : ℝ) : ℂ)) +
            offDiagQuadForm Bmat ξ y := by
        rw [offDiagQuadForm_def]
        have hdiag_off (a : {a : Fin N // a ≠ u}) :
            coef a * ((‖ξ a y‖ ^ 2 : ℝ) : ℂ) +
              ∑ b ∈ Finset.univ.erase a, star (ξ a y) * Bmat a b * ξ b y =
            ∑ b : {b : Fin N // b ≠ u}, star (ξ a y) * Bmat a b * ξ b y := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          congr 1
          dsimp only [coef, Bmat, Matrix.of_apply]
          by_cases haT : a.val ∈ T
          · simp [haT]
          · simp only [haT, not_false_eq_true, and_self, ↓reduceIte]
            have hst : star (ξ a y) * ξ a y = ((‖ξ a y‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc G a.val a.val * ((‖ξ a y‖ ^ 2 : ℝ) : ℂ)
                = G a.val a.val * (star (ξ a y) * ξ a y) := by rw [hst]
              _ = star (ξ a y) * G a.val a.val * ξ a y := by ring
        rw [← Finset.sum_add_distrib]
        simp_rw [hdiag_off]
        have hfilt : ∀ f : Fin N → ℂ,
            ∑ a ∈ Finset.univ.filter (fun w : Fin N ↦ w ∉ insert u T), f a =
              ∑ a : {a : Fin N // a ≠ u}, if a.val ∉ T then f a.val else 0 := by
          intro f
          rw [← Finset.sum_filter]
          refine Finset.sum_bij
            (fun a ha ↦ ⟨a, fun h ↦
              (Finset.mem_filter.mp ha).2 (h ▸ Finset.mem_insert_self u T)⟩)
            (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h ↦ (Finset.mem_filter.mp ha).2 (Finset.mem_insert_of_mem h)⟩)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun b hb ↦ ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp [b.property, (Finset.mem_filter.mp hb).2]⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hfilt]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hfilt]
        by_cases haT : a.val ∈ T
        · simp [Bmat, haT]
        · simp only [haT, not_false_eq_true, ↓reduceIte]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hbT : b.val ∈ T
          · simp [Bmat, haT, hbT]
          · simp [Bmat, haT, hbT, hξ_star a x y, hξ_entry b x y]
      simp_rw [hGeq]
      rw [hsum_split]
      ring
    have hcond_eq :
        ∫ y', -(bMinRes (hermMatrixOfUpper (mergeRow u x y')) T z u u)⁻¹ ∂ν =
          z + ∑ a : {a : Fin N // a ≠ u},
            coef a * ((∫ w, ‖ξ a w‖ ^ 2 ∂ν : ℝ) : ℂ) := by
      simp_rw [hraw_eq]
      have hdiag_int : Integrable
          (fun y' : BUpIdx N → ℂ ↦ ((y' ⟨(u, u), le_rfl⟩).re : ℂ)) ν := by
        refine Integrable.mono' (hdiag_spec.2.1.add (integrable_const (1 : ℝ)))
          (Complex.continuous_ofReal.comp
            (Complex.continuous_re.comp (continuous_apply _))).aestronglyMeasurable
          (ae_of_all ν fun y ↦ ?_)
        dsimp only [Pi.add_apply]
        rcases le_total ‖((y ⟨(u, u), le_rfl⟩).re : ℂ)‖ 1 with h | h
        · linarith [pow_nonneg (norm_nonneg ((y ⟨(u, u), le_rfl⟩).re : ℂ)) (2 * q)]
        · linarith [le_self_pow₀ h (by omega : 2 * q ≠ 0)]
      have hlin_term (a : {a : Fin N // a ≠ u}) :
          Integrable (fun y' ↦ coef a * ((‖ξ a y'‖ ^ 2 : ℝ) : ℂ)) ν :=
        (Complex.ofRealCLM.integrable_comp
          (((hξ_law a).1.mono_exponent (p := ((2 : ℕ) : ℝ≥0∞))
            (by exact_mod_cast (by omega : 2 ≤ 4 * q))).integrable_norm_pow')).const_mul _
      have hlin_int : Integrable
          (fun y' ↦ ∑ a : {a : Fin N // a ≠ u}, coef a * ((‖ξ a y'‖ ^ 2 : ℝ) : ℂ)) ν :=
        integrable_finsetSum _ fun a _ ↦ hlin_term a
      have hξ4 (a : {a : Fin N // a ≠ u}) : MemLp (ξ a) 4 ν :=
        (hξ_law a).1.mono_exponent (by exact_mod_cast (by omega : 4 ≤ 4 * q))
      have hoff_int : Integrable (offDiagQuadForm Bmat ξ) ν :=
        integrable_offDiagQuadForm Bmat hξ4
      have hoff_zero : ∫ y', offDiagQuadForm Bmat ξ y' ∂ν = 0 :=
        integral_offDiagQuadForm Bmat hindep_ξ (fun a ↦ (hξ_law a).2.1) hξ4
      have hsub_int : Integrable
          (fun y' : BUpIdx N → ℂ ↦ z - ((y' ⟨(u, u), le_rfl⟩).re : ℂ)) ν :=
        (integrable_const z).sub hdiag_int
      have hsub_lin_int : Integrable (fun y' : BUpIdx N → ℂ ↦
          z - ((y' ⟨(u, u), le_rfl⟩).re : ℂ) +
            ∑ a : {a : Fin N // a ≠ u}, coef a * ((‖ξ a y'‖ ^ 2 : ℝ) : ℂ)) ν :=
        hsub_int.add hlin_int
      rw [integral_add hsub_lin_int hoff_int, hoff_zero, add_zero,
        integral_add hsub_int hlin_int, integral_sub (integrable_const z) hdiag_int,
        integral_const, hdiag_spec.1, integral_finsetSum _ fun a _ ↦ hlin_term a]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_const_mul, integral_complex_ofReal]
    have hfluct_norm (y : BUpIdx N → ℂ) :
        ‖(BResFac.base u T c).eval ν z (mergeRow u x y)‖ =
          ‖-((y ⟨(u, u), le_rfl⟩).re : ℂ) +
            (∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y) +
            offDiagQuadForm Bmat ξ y‖ := by
      rw [BResFac.eval_base_eq]
      have hfluct_unconj :
          fluctOp ν u (fun w ↦ -(bMinRes (hermMatrixOfUpper w) T z u u)⁻¹) (mergeRow u x y) =
            -((y ⟨(u, u), le_rfl⟩).re : ℂ) +
              (∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y) +
              offDiagQuadForm Bmat ξ y := by
        rw [fluctOp_def, condRowExp_def]
        simp_rw [mergeRow_mergeRow_eq]
        rw [hraw_eq y, hcond_eq]
        have hsub :
            (∑ a : {a : Fin N // a ≠ u}, coef a * ((‖ξ a y‖ ^ 2 : ℝ) : ℂ)) -
              (∑ a : {a : Fin N // a ≠ u},
                coef a * ((∫ w, ‖ξ a w‖ ^ 2 ∂ν : ℝ) : ℂ)) =
            ∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [ζ]; push_cast; ring
        linear_combination hsub
      rw [hfluct_unconj]
      cases c
      · simp
      · simp only [↓reduceIte, norm_star]
    have hlin_bd := integral_norm_linearForm_pow_le hq coef hindep_ζ
      (fun a ↦ (hζ_spec a).2.1) (fun a ↦ by simpa [Nat.cast_mul] using (hζ_spec a).1)
      (by positivity : 0 ≤ (2 : ℝ) ^ (2 * q) * (1 + M) / (N : ℝ) ^ (2 * q))
      (fun a ↦ (hζ_spec a).2.2)
    have hoff_bd := bulk_int_norm_offDiagQuad_pow_le hq Bmat hindep_ξ
      (fun a ↦ (hξ_law a).2.1) (fun a ↦ by simpa [Nat.cast_mul] using (hξ_law a).1)
      (by positivity : 0 ≤ (1 + M) / (N : ℝ) ^ (2 * q))
      (fun a ↦ (hξ_law a).2.2)
    have hlin_int :
        Integrable (fun y ↦ ‖∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y‖ ^ (2 * q)) ν :=
      (memLp_finsetSum _ fun a _ ↦ (hζ_spec a).1.const_mul (coef a)).integrable_norm_pow'
    have hoff_int2q : Integrable (fun y ↦ ‖offDiagQuadForm Bmat ξ y‖ ^ (2 * q)) ν := by
      have hLp_off : MemLp (offDiagQuadForm Bmat ξ) ((2 * q : ℕ) : ℝ≥0∞) ν := by
        rw [show offDiagQuadForm Bmat ξ =
            fun y ↦ ∑ a : {a : Fin N // a ≠ u}, ∑ b ∈ Finset.univ.erase a,
              Bmat a b * (star (ξ a y) * ξ b y) from funext fun y ↦ by
          rw [offDiagQuadForm_def]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring]
        refine memLp_finsetSum _ fun a _ ↦ memLp_finsetSum _ fun b _ ↦ ?_
        have hpq : ((4 * q : ℕ) : ℝ≥0∞)⁻¹ + ((4 * q : ℕ) : ℝ≥0∞)⁻¹ =
            ((2 * q : ℕ) : ℝ≥0∞)⁻¹ := by
          have h4 : ((4 * q : ℕ) : ℝ≥0∞) = 2 * ((2 * q : ℕ) : ℝ≥0∞) := by
            rw [show 4 * q = 2 * (2 * q) by omega, Nat.cast_mul]; norm_num
          rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        have hprod : MemLp (fun y ↦ star (ξ a y) * ξ b y) ((2 * q : ℕ) : ℝ≥0∞) ν :=
          MemLp.fun_mul (hpqr := ⟨hpq⟩) (hξ_law a).1.star (hξ_law b).1
        exact hprod.const_mul (Bmat a b)
      exact hLp_off.integrable_norm_pow'
    have hpt3 (y : BUpIdx N → ℂ) :
        ‖(BResFac.base u T c).eval ν z (mergeRow u x y)‖ ^ (2 * q) ≤
          (3 : ℝ) ^ (2 * q) * (‖((y ⟨(u, u), le_rfl⟩).re : ℂ)‖ ^ (2 * q) +
            ‖∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y‖ ^ (2 * q) +
            ‖offDiagQuadForm Bmat ξ y‖ ^ (2 * q)) := by
      rw [hfluct_norm y]
      have htri : ‖-((y ⟨(u, u), le_rfl⟩).re : ℂ) +
            (∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y) +
            offDiagQuadForm Bmat ξ y‖ ≤
          ‖((y ⟨(u, u), le_rfl⟩).re : ℂ)‖ +
            ‖∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y‖ +
            ‖offDiagQuadForm Bmat ξ y‖ := by
        have h1 := norm_add_le
          (-((y ⟨(u, u), le_rfl⟩).re : ℂ) + ∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y)
          (offDiagQuadForm Bmat ξ y)
        have h2 := norm_add_le (-((y ⟨(u, u), le_rfl⟩).re : ℂ))
          (∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y)
        rw [norm_neg] at h2
        linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) htri (2 * q)).trans
        (add3_pow_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (2 * q))
    have hmeas_y : AEStronglyMeasurable
        (fun y ↦ ‖(BResFac.base u T c).eval ν z (mergeRow u x y)‖ ^ (2 * q)) ν := by
      simp_rw [hfluct_norm]
      have h1 : AEStronglyMeasurable
          (fun y : BUpIdx N → ℂ ↦ -((y ⟨(u, u), le_rfl⟩).re : ℂ)) ν :=
        (Complex.continuous_ofReal.comp
          (Complex.continuous_re.comp (continuous_apply _))).neg.aestronglyMeasurable
      have h2 : AEStronglyMeasurable
          (fun y ↦ ∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y) ν :=
        (memLp_finsetSum _ fun a _ ↦ (hζ_spec a).1.const_mul (coef a)).aestronglyMeasurable
      have h3 : AEStronglyMeasurable (offDiagQuadForm Bmat ξ) ν :=
        (integrable_offDiagQuadForm Bmat fun a ↦
          (hξ_law a).1.mono_exponent
            (by exact_mod_cast (by omega : 4 ≤ 4 * q))).aestronglyMeasurable
      exact ((h1.add h2).add h3).norm.pow (2 * q)
    have h12_int : Integrable (fun y : BUpIdx N → ℂ ↦
        ‖((y ⟨(u, u), le_rfl⟩).re : ℂ)‖ ^ (2 * q) +
          ‖∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y‖ ^ (2 * q)) ν :=
      hdiag_spec.2.1.add hlin_int
    have h123_int : Integrable (fun y : BUpIdx N → ℂ ↦
        ‖((y ⟨(u, u), le_rfl⟩).re : ℂ)‖ ^ (2 * q) +
          ‖∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y‖ ^ (2 * q) +
          ‖offDiagQuadForm Bmat ξ y‖ ^ (2 * q)) ν :=
      h12_int.add hoff_int2q
    have hint_y : Integrable
        (fun y ↦ ‖(BResFac.base u T c).eval ν z (mergeRow u x y)‖ ^ (2 * q)) ν :=
      Integrable.mono' (h123_int.const_mul _) hmeas_y
        (ae_of_all ν fun y ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt3 y)
    have h3sum : ∫ y, ‖(BResFac.base u T c).eval ν z (mergeRow u x y)‖ ^ (2 * q) ∂ν ≤
        (3 : ℝ) ^ (2 * q) * ((1 + M) / (N : ℝ) ^ q +
          (2 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M) / (N : ℝ) ^ (2 * q)) *
            ((2 * q : ℝ) ^ (2 * q)) * (∑ a : {a : Fin N // a ≠ u}, ‖coef a‖ ^ 2) ^ q +
          (4 * q : ℝ) * ((1 + M) / (N : ℝ) ^ (2 * q)) * ((4 * q : ℝ) ^ (4 * q)) *
            (∑ a : {a : Fin N // a ≠ u},
              ∑ b ∈ Finset.univ.erase a, ‖Bmat a b‖ ^ 2) ^ q) := by
      calc ∫ y, ‖(BResFac.base u T c).eval ν z (mergeRow u x y)‖ ^ (2 * q) ∂ν
          ≤ ∫ y, (3 : ℝ) ^ (2 * q) * (‖((y ⟨(u, u), le_rfl⟩).re : ℂ)‖ ^ (2 * q) +
              ‖∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y‖ ^ (2 * q) +
              ‖offDiagQuadForm Bmat ξ y‖ ^ (2 * q)) ∂ν :=
            integral_mono hint_y (h123_int.const_mul _) hpt3
        _ = (3 : ℝ) ^ (2 * q) *
              ((∫ y, ‖((y ⟨(u, u), le_rfl⟩).re : ℂ)‖ ^ (2 * q) ∂ν) +
              (∫ y, ‖∑ a : {a : Fin N // a ≠ u}, coef a * ζ a y‖ ^ (2 * q) ∂ν) +
              ∫ y, ‖offDiagQuadForm Bmat ξ y‖ ^ (2 * q) ∂ν) := by
            rw [integral_const_mul, integral_add h12_int hoff_int2q,
              integral_add hdiag_spec.2.1 hlin_int]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hdiag_spec.2.2]) (by positivity)
    have hcard_le : (Fintype.card {a : Fin N // a ≠ u} : ℝ) ≤ N := by
      have hsub : Fintype.card {a : Fin N // a ≠ u} ≤ Fintype.card (Fin N) :=
        Fintype.card_subtype_le _
      rw [Fintype.card_fin] at hsub
      exact_mod_cast hsub
    have hinvN_le_B : (N : ℝ)⁻¹ ≤ B ^ 2 := by
      have := pow_le_pow_left₀ (inv_nonneg.mpr hsq_pos.le) hB_lo 2
      rwa [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at this
    refine ⟨hint_y, ?_⟩
    by_cases hxg : x ∈ fluctGoodEvent z B
    · have hgx := (fluctGoodEvent_def z B x).mp hxg
      have hmb := minorRes_bound_of_empty (isHermitian_hermMatrixOfUpper x) hz
        (r := 2 * q + 1) (by omega) hB_pos.le hB_hi hgx.1 hgx.2 (insert u T)
        ((Finset.card_insert_le u T).trans (Nat.add_le_add_right hT_card 1))
      have hR_ge1 : (1 : ℝ) ≤ ‖z‖ + 1 := by linarith [norm_nonneg z]
      have hcoef_le (a : {a : Fin N // a ≠ u}) : ‖coef a‖ ≤ 5 := by
        dsimp only [coef]
        by_cases haT : a.val ∈ T
        · simp [haT]
        · simp only [haT, not_false_eq_true, ↓reduceIte]
          have ha' : a.val ∉ insert u T := by simp [a.property, haT]
          have hd := hmb.1 a.val ha'
          have hm := norm_resolventTransform_semicircleReal_zero_one_le_four_div hz
          have hcard_r : ((insert u T).card : ℝ) / (2 * q + 1 : ℕ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast (Finset.card_insert_le u T).trans (Nat.add_le_add_right hT_card 1)
          have hd' : ‖G a.val a.val - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 := by
            refine hd.trans ?_
            rw [div_le_iff₀ (by positivity)]
            linarith
          have hm' : ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 4 :=
            hm.trans (div_le_self (by norm_num) hR_ge1)
          have htri := norm_sub_norm_le (G a.val a.val) (resolventTransform (semicircleReal 0 1) z)
          linarith
      have hBmat_le (a b : {a : Fin N // a ≠ u}) (hab : a ≠ b) : ‖Bmat a b‖ ≤ 2 * B := by
        dsimp only [Bmat, Matrix.of_apply]
        by_cases hT : a.val ∉ T ∧ b.val ∉ T
        · simp only [hT]
          have ha' : a.val ∉ insert u T := by simp [a.property, hT.1]
          have hb' : b.val ∉ insert u T := by simp [b.property, hT.2]
          have ho := hmb.2.2 a.val b.val ha' hb' (fun h ↦ hab (Subtype.ext h))
          have hcard_r : ((insert u T).card : ℝ) / (2 * q + 1 : ℕ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast (Finset.card_insert_le u T).trans (Nat.add_le_add_right hT_card 1)
          exact ho.trans ((div_le_self (by positivity) (one_le_pow₀ hR_ge1)).trans (by nlinarith))
        · simp only [hT, ↓reduceIte, norm_zero]; positivity
      have hsum_coef : (∑ a : {a : Fin N // a ≠ u}, ‖coef a‖ ^ 2) ^ q / (N : ℝ) ^ (2 * q) ≤
          (25 : ℝ) ^ q * B ^ (2 * q) := by
        have h1 : ∑ a : {a : Fin N // a ≠ u}, ‖coef a‖ ^ 2 ≤ (N : ℝ) * 25 := by
          calc ∑ a : {a : Fin N // a ≠ u}, ‖coef a‖ ^ 2
              ≤ ∑ _a : {a : Fin N // a ≠ u}, (25 : ℝ) :=
                Finset.sum_le_sum fun a _ ↦ by
                  have := hcoef_le a; nlinarith [norm_nonneg (coef a)]
            _ = (Fintype.card {a : Fin N // a ≠ u} : ℝ) * 25 := by simp
            _ ≤ (N : ℝ) * 25 := by gcongr
        have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1 q
        rw [mul_pow] at h2
        have hdiv : ((N : ℝ) ^ q * (25 : ℝ) ^ q) / (N : ℝ) ^ (2 * q) =
            (25 : ℝ) ^ q * ((N : ℝ)⁻¹) ^ q := by
          rw [inv_pow, show 2 * q = q + q by omega, pow_add]
          field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
        calc _ ≤ ((N : ℝ) ^ q * (25 : ℝ) ^ q) / (N : ℝ) ^ (2 * q) :=
              div_le_div_of_nonneg_right h2 (by positivity)
          _ = (25 : ℝ) ^ q * ((N : ℝ)⁻¹) ^ q := hdiv
          _ ≤ (25 : ℝ) ^ q * (B ^ 2) ^ q :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hinvN_le_B q) (by positivity)
          _ = (25 : ℝ) ^ q * B ^ (2 * q) := by rw [← pow_mul]
      have hsum_off :
          (∑ a : {a : Fin N // a ≠ u}, ∑ b ∈ Finset.univ.erase a, ‖Bmat a b‖ ^ 2) ^ q /
              (N : ℝ) ^ (2 * q) ≤ (25 : ℝ) ^ q * B ^ (2 * q) := by
        have h1 : ∑ a : {a : Fin N // a ≠ u}, ∑ b ∈ Finset.univ.erase a, ‖Bmat a b‖ ^ 2 ≤
            (N : ℝ) ^ 2 * (4 * B ^ 2) := by
          calc ∑ a : {a : Fin N // a ≠ u}, ∑ b ∈ Finset.univ.erase a, ‖Bmat a b‖ ^ 2
              ≤ ∑ a : {a : Fin N // a ≠ u}, ∑ _b ∈ Finset.univ.erase a, (4 * B ^ 2) :=
                Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b hb ↦ by
                  have := hBmat_le a b (Finset.ne_of_mem_erase hb).symm
                  nlinarith [norm_nonneg (Bmat a b)]
            _ ≤ ∑ _a : {a : Fin N // a ≠ u}, ((N : ℝ) * (4 * B ^ 2)) :=
                Finset.sum_le_sum fun a _ ↦ by
                  simp only [Finset.sum_const, nsmul_eq_mul]
                  have hc : ((Finset.univ.erase a).card : ℝ) ≤ N :=
                    le_trans (Nat.cast_le.mpr (Finset.card_le_univ _)) hcard_le
                  gcongr
            _ = (Fintype.card {a : Fin N // a ≠ u} : ℝ) * ((N : ℝ) * (4 * B ^ 2)) := by simp
            _ ≤ (N : ℝ) * ((N : ℝ) * (4 * B ^ 2)) := by gcongr
            _ = (N : ℝ) ^ 2 * (4 * B ^ 2) := by ring
        have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _) h1 q
        rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul] at h2
        calc _ ≤ ((N : ℝ) ^ (2 * q) * ((4 : ℝ) ^ q * B ^ (2 * q))) / (N : ℝ) ^ (2 * q) :=
              div_le_div_of_nonneg_right h2 (by positivity)
          _ = (4 : ℝ) ^ q * B ^ (2 * q) :=
              mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
          _ ≤ (25 : ℝ) ^ q * B ^ (2 * q) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) q)
                (by positivity)
      have hN_B : (1 + M) / (N : ℝ) ^ q ≤ (1 + M) * B ^ (2 * q) := by
        rw [div_eq_mul_inv, ← inv_pow]
        have := pow_le_pow_left₀ (by positivity) hinvN_le_B q
        rw [← pow_mul] at this
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hcomb := combine_three_terms_bound hq hM_ge (by positivity)
        (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q)
        (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q)
        hN_B hsum_coef hsum_off
      have hind_nn : 0 ≤ (fluctGoodEvent z B)ᶜ.indicator
          (fun _ ↦ Kbase * (1 + z.im⁻¹) ^ (2 * q)) x :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity) x
      linarith [h3sum.trans hcomb]
    · have hZ_ge1 : (1 : ℝ) ≤ 1 + z.im⁻¹ := by linarith [inv_nonneg.mpr hz.le]
      have hG_le (a b : Fin N) : ‖G a b‖ ≤ 1 + z.im⁻¹ :=
        (norm_minorRes_apply_le (isHermitian_hermMatrixOfUpper x) (insert u T) hz a b).trans
          (by linarith)
      have hsum_coef :
          (∑ a : {a : Fin N // a ≠ u}, ‖coef a‖ ^ 2) ^ q / (N : ℝ) ^ (2 * q) ≤
          (25 : ℝ) ^ q * (1 + z.im⁻¹) ^ (2 * q) := by
        have h1 :
            ∑ a : {a : Fin N // a ≠ u}, ‖coef a‖ ^ 2 ≤ (N : ℝ) * (1 + z.im⁻¹) ^ 2 := by
          calc ∑ a : {a : Fin N // a ≠ u}, ‖coef a‖ ^ 2
              ≤ ∑ _a : {a : Fin N // a ≠ u}, (1 + z.im⁻¹) ^ 2 :=
                Finset.sum_le_sum fun a _ ↦ by
                  dsimp only [coef]
                  by_cases haT : a.val ∈ T
                  · simp only [haT, not_true_eq_false, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
                    positivity
                  · simp only [haT, not_false_eq_true, ↓reduceIte]
                    exact pow_le_pow_left₀ (norm_nonneg _) (hG_le _ _) 2
            _ = (Fintype.card {a : Fin N // a ≠ u} : ℝ) * (1 + z.im⁻¹) ^ 2 := by simp
            _ ≤ (N : ℝ) * (1 + z.im⁻¹) ^ 2 := by gcongr
        have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1 q
        rw [mul_pow, ← pow_mul] at h2
        have hNq_le : (N : ℝ) ^ q ≤ (N : ℝ) ^ (2 * q) :=
          pow_le_pow_right₀ (by exact_mod_cast hN) (by omega)
        calc _ ≤ ((N : ℝ) ^ q * (1 + z.im⁻¹) ^ (2 * q)) / (N : ℝ) ^ (2 * q) :=
              div_le_div_of_nonneg_right h2 (by positivity)
          _ ≤ ((N : ℝ) ^ (2 * q) * (1 + z.im⁻¹) ^ (2 * q)) / (N : ℝ) ^ (2 * q) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNq_le (by positivity))
                (by positivity)
          _ = (1 + z.im⁻¹) ^ (2 * q) :=
              mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
          _ ≤ (25 : ℝ) ^ q * (1 + z.im⁻¹) ^ (2 * q) :=
              le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      have hsum_off :
          (∑ a : {a : Fin N // a ≠ u}, ∑ b ∈ Finset.univ.erase a, ‖Bmat a b‖ ^ 2) ^ q /
              (N : ℝ) ^ (2 * q) ≤ (25 : ℝ) ^ q * (1 + z.im⁻¹) ^ (2 * q) := by
        have h1 :
            ∑ a : {a : Fin N // a ≠ u}, ∑ b ∈ Finset.univ.erase a, ‖Bmat a b‖ ^ 2 ≤
            (N : ℝ) ^ 2 * (1 + z.im⁻¹) ^ 2 := by
          calc ∑ a : {a : Fin N // a ≠ u}, ∑ b ∈ Finset.univ.erase a, ‖Bmat a b‖ ^ 2
              ≤ ∑ a : {a : Fin N // a ≠ u},
                  ∑ _b ∈ Finset.univ.erase a, (1 + z.im⁻¹) ^ 2 :=
                Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
                  dsimp only [Bmat, Matrix.of_apply]
                  by_cases hT : a.val ∉ T ∧ b.val ∉ T
                  · simp only [hT]
                    exact pow_le_pow_left₀ (norm_nonneg _) (hG_le _ _) 2
                  · simp only [hT, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
                    positivity
            _ ≤ ∑ _a : {a : Fin N // a ≠ u}, ((N : ℝ) * (1 + z.im⁻¹) ^ 2) :=
                Finset.sum_le_sum fun a _ ↦ by
                  simp only [Finset.sum_const, nsmul_eq_mul]
                  have hc : ((Finset.univ.erase a).card : ℝ) ≤ N :=
                    le_trans (Nat.cast_le.mpr (Finset.card_le_univ _)) hcard_le
                  gcongr
            _ = (Fintype.card {a : Fin N // a ≠ u} : ℝ) * ((N : ℝ) * (1 + z.im⁻¹) ^ 2) := by
                simp
            _ ≤ (N : ℝ) * ((N : ℝ) * (1 + z.im⁻¹) ^ 2) := by gcongr
            _ = (N : ℝ) ^ 2 * (1 + z.im⁻¹) ^ 2 := by ring
        have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _) h1 q
        rw [mul_pow, ← pow_mul, ← pow_mul] at h2
        calc _ ≤ ((N : ℝ) ^ (2 * q) * (1 + z.im⁻¹) ^ (2 * q)) / (N : ℝ) ^ (2 * q) :=
              div_le_div_of_nonneg_right h2 (by positivity)
          _ = (1 + z.im⁻¹) ^ (2 * q) :=
              mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
          _ ≤ (25 : ℝ) ^ q * (1 + z.im⁻¹) ^ (2 * q) :=
              le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      have hN_Z : (1 + M) / (N : ℝ) ^ q ≤ (1 + M) * (1 + z.im⁻¹) ^ (2 * q) :=
        (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast hN))).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hZ_ge1))
      have hcomb := combine_three_terms_bound hq hM_ge (by positivity)
        (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q)
        (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q)
        hN_Z hsum_coef hsum_off
      rw [Set.indicator_of_mem (Set.mem_compl hxg)]
      linarith [h3sum.trans hcomb, show 0 ≤ Kbase * B ^ (2 * q) by positivity]
  exact hinner

/-- `L^{2q}` bound for a base factor `Q_u(-(G^{(T)}_{uu})⁻¹)`. -/
private lemma integral_norm_base_pow_le {N q Q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hQ : 4 * q ≤ Q)
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im) {B : ℝ} (hB_lo : (Real.sqrt N)⁻¹ ≤ B)
    (hB_hi : 8 * ((2 * q + 1 : ℕ) : ℝ) * B ≤ 1) {M : ℝ} (hM_ge : 1 ≤ M)
    (hmean : ∀ p : BUpIdx N, ∫ w, w ∂(μ p) = 0)
    (hLp : ∀ p : BUpIdx N, MemLp (fun w : ℂ ↦ w) (Q : ℝ≥0∞) (μ p))
    (hM : ∀ p : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ Q ∂(μ p) ≤ M)
    {u : Fin N} {T : Finset (Fin N)} (hT_card : T.card ≤ 2 * q) (huT : u ∉ T) (c : Bool) :
    ∫ x, ‖(BResFac.base u T c).eval (Measure.pi μ) z x‖ ^ (2 * q) ∂(Measure.pi μ) ≤
      3 * (3 : ℝ) ^ (2 * q) * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M)) *
        ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q *
          (B ^ (2 * q) +
            (1 + z.im⁻¹) ^ (2 * q) *
              ((Measure.pi μ) (fluctGoodEvent z B)ᶜ).toReal) := by
  set ν := Measure.pi μ
  set Kbase : ℝ := 3 * (3 : ℝ) ^ (2 * q) * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M)) *
      ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q
  have hinner (x : BUpIdx N → ℂ) :=
    integral_norm_base_mergeRow_le hN hq hQ μ hz hB_lo hB_hi hM_ge hmean hLp hM hT_card huT c x
  -- Integrate the inner bound over `x` via `measurePreserving_mergeRow` + `integrable_prod_iff`.
  have hmp := measurePreserving_mergeRow μ u
  have hv_base : (BResFac.base u T c).Valid (2 * q) := by
    rw [BResFac.valid_base_iff]; exact ⟨hT_card, huT⟩
  have hcont := BResFac.continuous_conjRawEval hz hv_base
  have hmeas_eval : AEStronglyMeasurable ((BResFac.base u T c).eval ν z) ν := by
    have hcond : AEStronglyMeasurable
        (condRowExp ν (BResFac.base u T c).u ((BResFac.base u T c).conjRawEval z)) ν := by
      have h1 : AEStronglyMeasurable
          (fun x ↦ ∫ y, (BResFac.base u T c).conjRawEval z
            (mergeRow (BResFac.base u T c).u x y) ∂ν) ν :=
        ((hcont.aemeasurable.comp_quasiMeasurePreserving
          (measurePreserving_mergeRow μ (BResFac.base u T c).u).quasiMeasurePreserving)
          |>.aestronglyMeasurable).integral_prod_right'
      have heq_c : condRowExp ν (BResFac.base u T c).u ((BResFac.base u T c).conjRawEval z) =
          fun x ↦ ∫ y, (BResFac.base u T c).conjRawEval z
            (mergeRow (BResFac.base u T c).u x y) ∂ν :=
        funext fun x ↦ condRowExp_def ν _ _ x
      rw [heq_c]
      exact h1
    have heq : (BResFac.base u T c).eval ν z =
        fun x ↦ (BResFac.base u T c).conjRawEval z x -
          condRowExp ν (BResFac.base u T c).u ((BResFac.base u T c).conjRawEval z) x :=
      funext fun x ↦ by rw [BResFac.eval_def, fluctOp_def]
    rw [heq]
    exact hcont.aestronglyMeasurable.sub hcond
  have hmeas_pow : AEStronglyMeasurable
      (fun x ↦ ‖(BResFac.base u T c).eval ν z x‖ ^ (2 * q)) ν := hmeas_eval.norm.pow (2 * q)
  have hmeas_prod : AEStronglyMeasurable
      (fun p : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦
        ‖(BResFac.base u T c).eval ν z (mergeRow u p.1 p.2)‖ ^ (2 * q)) (ν.prod ν) :=
    (hmeas_pow.aemeasurable.comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving).aestronglyMeasurable
  have hEc_meas : MeasurableSet (fluctGoodEvent (N := N) z B)ᶜ :=
    (measurableSet_fluctGoodEvent hz B).compl
  have hdom_int : Integrable (fun x ↦ Kbase * B ^ (2 * q) +
      ((fluctGoodEvent z B)ᶜ.indicator (fun _ ↦ Kbase * (1 + z.im⁻¹) ^ (2 * q)) x)) ν :=
    (integrable_const _).add ((integrable_const _).indicator hEc_meas)
  have houter_int : Integrable (fun x ↦ ∫ y,
      ‖(BResFac.base u T c).eval ν z (mergeRow u x y)‖ ^ (2 * q) ∂ν) ν :=
    Integrable.mono' hdom_int hmeas_prod.integral_prod_right' (ae_of_all ν fun x ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
      exact (hinner x).2)
  have hprod_int : Integrable (fun p : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦
      ‖(BResFac.base u T c).eval ν z (mergeRow u p.1 p.2)‖ ^ (2 * q)) (ν.prod ν) := by
    rw [integrable_prod_iff hmeas_prod]
    refine ⟨ae_of_all ν fun x ↦ (hinner x).1, ?_⟩
    exact houter_int.congr (ae_of_all ν fun x ↦ integral_congr_ae (ae_of_all ν fun y ↦
      (Real.norm_of_nonneg (by positivity)).symm))
  calc ∫ x, ‖(BResFac.base u T c).eval ν z x‖ ^ (2 * q) ∂ν
      = ∫ x, ‖(BResFac.base u T c).eval ν z x‖ ^ (2 * q)
          ∂((ν.prod ν).map fun p ↦ mergeRow u p.1 p.2) := by rw [hmp.map_eq]
    _ = ∫ p, ‖(BResFac.base u T c).eval ν z (mergeRow u p.1 p.2)‖ ^ (2 * q) ∂(ν.prod ν) :=
        integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hmeas_pow)
    _ = ∫ x, ∫ y, ‖(BResFac.base u T c).eval ν z (mergeRow u x y)‖ ^ (2 * q) ∂ν ∂ν :=
        integral_prod _ hprod_int
    _ ≤ ∫ x, (Kbase * B ^ (2 * q) +
          ((fluctGoodEvent z B)ᶜ.indicator (fun _ ↦ Kbase * (1 + z.im⁻¹) ^ (2 * q)) x)) ∂ν :=
        integral_mono houter_int hdom_int fun x ↦ (hinner x).2
    _ = Kbase * B ^ (2 * q) +
          Kbase * (1 + z.im⁻¹) ^ (2 * q) * (ν (fluctGoodEvent z B)ᶜ).toReal := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hEc_meas),
          integral_const, integral_indicator hEc_meas, setIntegral_const]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        ring
    _ = Kbase * (B ^ (2 * q) + (1 + z.im⁻¹) ^ (2 * q) * (ν (fluctGoodEvent z B)ᶜ).toReal) := by
        ring

/-- `L^{2q}` bound for a product factor `BResFac.prod u s atoms c`. -/
private lemma integral_norm_prod_pow_le {N q m : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hm : m ≤ 2 * q)
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB_hi : 8 * ((2 * q + 1 : ℕ) : ℝ) * B ≤ 1) {M : ℝ} (hM_ge : 1 ≤ M)
    (hLp : ∀ p : BUpIdx N,
      MemLp (fun w : ℂ ↦ w) ((2 * (16 * q ^ 2 + 4 * q) : ℕ) : ℝ≥0∞) (μ p))
    (hM : ∀ p : BUpIdx N,
      ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (2 * (16 * q ^ 2 + 4 * q)) ∂(μ p) ≤ M)
    {u : Fin N} {s : ℂ} {atoms : List (BResAtm N)} {c : Bool}
    (hv : (BResFac.prod u s atoms c).Valid m) :
    ∫ x, ‖(BResFac.prod u s atoms c).eval (Measure.pi μ) z x‖ ^ (2 * q) ∂(Measure.pi μ) ≤
      (2 : ℝ) ^ (2 * q) * (8 : ℝ) ^ (8 * q ^ 2) *
        B ^ (2 * q * (BResFac.prod u s atoms c).weight) +
      (2 : ℝ) ^ (2 * q) * (2 * M) *
        (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
        (1 + ‖z‖ + z.im⁻¹) ^ (16 * q ^ 2 + 2 * q) *
        Real.sqrt ((Measure.pi μ) (fluctGoodEvent z B)ᶜ).toReal := by
  set ν := Measure.pi μ
  set f := BResFac.prod u s atoms c
  set P : ℕ := 16 * q ^ 2 + 4 * q
  set Z : ℝ := 1 + ‖z‖ + z.im⁻¹
  have hZ_ge1 : 1 ≤ Z := by linarith [norm_nonneg z, inv_nonneg.mpr hz.le]
  have ⟨henv_int, henv_bd⟩ := integral_resEnvelope_pow_le (P := P) hN μ hz hM_ge hLp hM
  have hcont : Continuous (f.conjRawEval z) := BResFac.continuous_conjRawEval hz hv
  have hpt_all (x : BUpIdx N → ℂ) :
      ‖f.conjRawEval z x‖ ^ (2 * q) ≤
        Z ^ (8 * q ^ 2) * (resEnvelope z x) ^ (8 * q ^ 2 + 2 * q) := by
    have hraw := BResFac.norm_conjRawEval_le hz hv x
    have h1 : (1 + z.im⁻¹) ^ (2 * m) ≤ Z ^ (4 * q) :=
      (pow_le_pow_left₀ (by linarith [inv_nonneg.mpr hz.le])
        (by linarith [norm_nonneg z]) (2 * m)).trans (pow_le_pow_right₀ hZ_ge1 (by omega))
    have h2 : (resEnvelope z x) ^ (2 * m + 1) ≤ (resEnvelope z x) ^ (4 * q + 1) :=
      pow_le_pow_right₀ (one_le_resEnvelope hz x) (by omega)
    have h3 : ‖f.conjRawEval z x‖ ≤ Z ^ (4 * q) * (resEnvelope z x) ^ (4 * q + 1) :=
      hraw.trans (mul_le_mul h1 h2
        (pow_nonneg (by linarith [one_le_resEnvelope hz x]) _) (by positivity))
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 (2 * q)
    rw [mul_pow, ← pow_mul, ← pow_mul,
      show 4 * q * (2 * q) = 8 * q ^ 2 by ring,
      show (4 * q + 1) * (2 * q) = 8 * q ^ 2 + 2 * q by ring] at h4
    exact h4
  have henv_half_int : Integrable (fun x ↦ (resEnvelope z x) ^ (8 * q ^ 2 + 2 * q)) ν :=
    Integrable.mono' henv_int (((continuous_resEnvelope z).pow _).aestronglyMeasurable)
      (ae_of_all ν fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (by linarith [one_le_resEnvelope hz x]) _)]
        exact pow_le_pow_right₀ (one_le_resEnvelope hz x) (by dsimp only [P]; nlinarith))
  have hraw_int : Integrable (fun x ↦ ‖f.conjRawEval z x‖ ^ (2 * q)) ν :=
    Integrable.mono' (henv_half_int.const_mul (Z ^ (8 * q ^ 2)))
      (hcont.norm.pow (2 * q)).aestronglyMeasurable
      (ae_of_all ν fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt_all x)
  have hfluct := integral_norm_fluctOp_pow_le μ f.u (p := 2 * q) (by omega)
    hcont.aemeasurable hraw_int
  have hE_meas : MeasurableSet (fluctGoodEvent (N := N) z B) := measurableSet_fluctGoodEvent hz B
  have hsplit : ∫ x, ‖f.conjRawEval z x‖ ^ (2 * q) ∂ν =
      (∫ x in fluctGoodEvent z B, ‖f.conjRawEval z x‖ ^ (2 * q) ∂ν) +
        ∫ x in (fluctGoodEvent z B)ᶜ, ‖f.conjRawEval z x‖ ^ (2 * q) ∂ν :=
    (integral_add_compl hE_meas hraw_int).symm
  -- Good-event integral bound.
  have hgood : ∫ x in fluctGoodEvent z B, ‖f.conjRawEval z x‖ ^ (2 * q) ∂ν ≤
      (8 : ℝ) ^ (8 * q ^ 2) * B ^ (2 * q * f.weight) := by
    have hv2q : f.Valid (2 * q) := BResFac.valid_mono hv hm
    have hw_le : f.weight ≤ 4 * q := by
      have := BResFac.weight_le_of_valid (by omega : 1 ≤ 2 * q) hv2q
      omega
    have hpt_good : ∀ x ∈ fluctGoodEvent z B,
        ‖f.conjRawEval z x‖ ^ (2 * q) ≤ (8 : ℝ) ^ (8 * q ^ 2) * B ^ (2 * q * f.weight) := by
      intro x hx
      have h1 := BResFac.norm_conjRawEval_prod_le_of_good hz (r := 2 * q + 1)
        (by omega) (by omega) hB_nn hB_hi hv hx
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 (2 * q)
      rw [← pow_mul, mul_comm f.weight (2 * q), mul_pow] at h2
      have h8 : (8 : ℝ) ^ (2 * q * f.weight) ≤ (8 : ℝ) ^ (8 * q ^ 2) :=
        pow_le_pow_right₀ (by norm_num) (by nlinarith)
      exact h2.trans (mul_le_mul_of_nonneg_right h8 (by positivity))
    calc ∫ x in fluctGoodEvent z B, ‖f.conjRawEval z x‖ ^ (2 * q) ∂ν
        ≤ ∫ _x in fluctGoodEvent z B,
            ((8 : ℝ) ^ (8 * q ^ 2) * B ^ (2 * q * f.weight)) ∂ν :=
          setIntegral_mono_on hraw_int.integrableOn (integrableOn_const (by simp)) hE_meas hpt_good
      _ = (ν (fluctGoodEvent z B)).toReal *
            ((8 : ℝ) ^ (8 * q ^ 2) * B ^ (2 * q * f.weight)) := by
          rw [setIntegral_const]; simp [Measure.real]
      _ ≤ 1 * ((8 : ℝ) ^ (8 * q ^ 2) * B ^ (2 * q * f.weight)) :=
          mul_le_mul_of_nonneg_right (by
            have hle : ν (fluctGoodEvent z B) ≤ ν Set.univ :=
              measure_mono (Set.subset_univ _)
            rw [measure_univ] at hle
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)) (by positivity)
      _ = (8 : ℝ) ^ (8 * q ^ 2) * B ^ (2 * q * f.weight) := one_mul _
  -- Bad-event integral bound via Cauchy–Schwarz + envelope bound.
  have hbad : ∫ x in (fluctGoodEvent z B)ᶜ, ‖f.conjRawEval z x‖ ^ (2 * q) ∂ν ≤
      (2 * M) * (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) * Z ^ (16 * q ^ 2 + 2 * q) *
        Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal := by
    have hsq_eq : (fun x : BUpIdx N → ℂ ↦ ((resEnvelope z x) ^ (8 * q ^ 2 + 2 * q)) ^ 2) =
        fun x : BUpIdx N → ℂ ↦ (resEnvelope z x) ^ P := funext fun x ↦ by
      rw [← pow_mul]; congr 1; dsimp only [P]; ring
    have hcs := setIntegral_le_sqrt_mul_sqrt hE_meas.compl
      (fun x ↦ pow_nonneg (by linarith [one_le_resEnvelope hz x]) _)
      ((continuous_resEnvelope z).pow _).aestronglyMeasurable
      (by rw [hsq_eq]; exact henv_int)
    have hsqrt_le : Real.sqrt (∫ x, (resEnvelope z x) ^ P ∂ν) ≤
        (2 * M) * (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) * Z ^ (8 * q ^ 2 + 2 * q) := by
      have h3N_ge1 : (1 : ℝ) ≤ 3 * (N : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
        linarith
      have hsq_bound : (3 * (N : ℝ) ^ 2) ^ (P + 1) * (4 * M) * Z ^ P ≤
          ((2 * M) * (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
            Z ^ (8 * q ^ 2 + 2 * q)) ^ 2 := by
        have h1 : (3 * (N : ℝ) ^ 2) ^ (P + 1) ≤
            ((3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1)) ^ 2 := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ h3N_ge1 (by dsimp only [P]; omega)
        have h2 : 4 * M ≤ (2 * M) ^ 2 := by nlinarith
        have h3 : Z ^ P = (Z ^ (8 * q ^ 2 + 2 * q)) ^ 2 := by
          rw [← pow_mul]; congr 1; dsimp only [P]; ring
        rw [h3]
        have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h123 := mul_le_mul_of_nonneg_right h12
          (by positivity : 0 ≤ (Z ^ (8 * q ^ 2 + 2 * q)) ^ 2)
        calc (3 * (N : ℝ) ^ 2) ^ (P + 1) * (4 * M) * (Z ^ (8 * q ^ 2 + 2 * q)) ^ 2
            ≤ ((3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1)) ^ 2 * (2 * M) ^ 2 *
                (Z ^ (8 * q ^ 2 + 2 * q)) ^ 2 := h123
          _ = ((2 * M) * (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
                Z ^ (8 * q ^ 2 + 2 * q)) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt (henv_bd.trans hsq_bound)).trans_eq
        (Real.sqrt_sq (by positivity))
    calc ∫ x in (fluctGoodEvent z B)ᶜ, ‖f.conjRawEval z x‖ ^ (2 * q) ∂ν
        ≤ ∫ x in (fluctGoodEvent z B)ᶜ,
            Z ^ (8 * q ^ 2) * (resEnvelope z x) ^ (8 * q ^ 2 + 2 * q) ∂ν :=
          setIntegral_mono_on hraw_int.integrableOn (hcs.1.const_mul _) hE_meas.compl
            fun x _ ↦ hpt_all x
      _ = Z ^ (8 * q ^ 2) * ∫ x in (fluctGoodEvent z B)ᶜ,
            (resEnvelope z x) ^ (8 * q ^ 2 + 2 * q) ∂ν := integral_const_mul _ _
      _ ≤ Z ^ (8 * q ^ 2) *
            (Real.sqrt (∫ x, (resEnvelope z x) ^ P ∂ν) *
              Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal) := by
          rw [hsq_eq] at hcs
          exact mul_le_mul_of_nonneg_left hcs.2 (by positivity)
      _ ≤ Z ^ (8 * q ^ 2) *
            ((2 * M) * (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) * Z ^ (8 * q ^ 2 + 2 * q) *
              Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)) (by positivity)
      _ = (2 * M) * (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) * Z ^ (16 * q ^ 2 + 2 * q) *
            Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal := by
          rw [show 16 * q ^ 2 + 2 * q = 8 * q ^ 2 + (8 * q ^ 2 + 2 * q) by ring, pow_add]
          ring
  have heq_eval : (fun x ↦ ‖f.eval ν z x‖ ^ (2 * q)) =
      fun x ↦ ‖fluctOp ν f.u (f.conjRawEval z) x‖ ^ (2 * q) :=
    funext fun x ↦ by rw [BResFac.eval_def]
  rw [heq_eval]
  calc ∫ x, ‖fluctOp ν f.u (f.conjRawEval z) x‖ ^ (2 * q) ∂ν
      ≤ (2 : ℝ) ^ (2 * q) * ∫ x, ‖f.conjRawEval z x‖ ^ (2 * q) ∂ν := hfluct
    _ = (2 : ℝ) ^ (2 * q) *
          ((∫ x in fluctGoodEvent z B, ‖f.conjRawEval z x‖ ^ (2 * q) ∂ν) +
            ∫ x in (fluctGoodEvent z B)ᶜ, ‖f.conjRawEval z x‖ ^ (2 * q) ∂ν) := by
          rw [hsplit]
    _ ≤ (2 : ℝ) ^ (2 * q) *
          ((8 : ℝ) ^ (8 * q ^ 2) * B ^ (2 * q * f.weight) +
            (2 * M) * (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) * Z ^ (16 * q ^ 2 + 2 * q) *
              Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal) :=
        mul_le_mul_of_nonneg_left (add_le_add hgood hbad) (by positivity)
    _ = _ := by ring

/-- Unified `L^{2q}` bound for any valid resolvent factor (base or product). -/
theorem integral_norm_factor_pow_le {N q m : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hm : m ≤ 2 * q)
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im) {B : ℝ} (hB_lo : (Real.sqrt N)⁻¹ ≤ B)
    (hB_hi : 8 * ((2 * q + 1 : ℕ) : ℝ) * B ≤ 1) {M : ℝ} (hM_ge : 1 ≤ M)
    (hmean : ∀ p : BUpIdx N, ∫ w, w ∂(μ p) = 0)
    (hLp : ∀ p : BUpIdx N,
      MemLp (fun w : ℂ ↦ w) ((2 * (16 * q ^ 2 + 4 * q) : ℕ) : ℝ≥0∞) (μ p))
    (hM : ∀ p : BUpIdx N,
      ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (2 * (16 * q ^ 2 + 4 * q)) ∂(μ p) ≤ M)
    {f : BResFac N} (hv : f.Valid m) :
    ∫ x, ‖f.eval (Measure.pi μ) z x‖ ^ (2 * q) ∂(Measure.pi μ) ≤
      ((100 * q : ℝ) ^ (8 * q ^ 2) * M) *
        (B ^ (2 * q * f.weight) +
          (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
            (1 + ‖z‖ + z.im⁻¹) ^ (16 * q ^ 2 + 2 * q) *
            Real.sqrt ((Measure.pi μ) (fluctGoodEvent z B)ᶜ).toReal) := by
  set ν := Measure.pi μ
  set Z : ℝ := 1 + ‖z‖ + z.im⁻¹
  set K0 : ℝ := (100 * q : ℝ) ^ (8 * q ^ 2) * M
  set errT : ℝ := (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
      Z ^ (16 * q ^ 2 + 2 * q) * Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h100q : (1 : ℝ) ≤ 100 * q := by linarith
  have hZ_ge1 : 1 ≤ Z := by linarith [norm_nonneg z, inv_nonneg.mpr hz.le]
  have hB_pos : 0 < B :=
    lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))) hB_lo
  cases f with
  | base u Tset c =>
    have hv' := (BResFac.valid_base_iff u Tset c m).mp hv
    have hQ : 4 * q ≤ 2 * (16 * q ^ 2 + 4 * q) := by nlinarith
    have hbase := integral_norm_base_pow_le hN hq hQ μ hz hB_lo hB_hi hM_ge hmean hLp hM
      (hv'.1.trans hm) hv'.2 c
    have hK_le : 3 * (3 : ℝ) ^ (2 * q) * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M)) *
        ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q ≤ K0 := by
      have h1M : 1 + M ≤ 2 * M := by linarith
      have h25 : (25 : ℝ) ^ q = (5 : ℝ) ^ (2 * q) := by
        rw [pow_mul]; norm_num
      have h30 :
          (3 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * q) * (25 : ℝ) ^ q = (30 : ℝ) ^ (2 * q) := by
        rw [h25, ← mul_pow, ← mul_pow]; norm_num
      have h6 : (6 : ℝ) ≤ (100 * q : ℝ) ^ q :=
        (by linarith : (6 : ℝ) ≤ 100 * q).trans (le_self_pow₀ h100q (by omega))
      have h30' : (30 : ℝ) ^ (2 * q) ≤ (100 * q : ℝ) ^ (2 * q) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) (2 * q)
      have h4q1 : (4 * q : ℝ) ≤ (100 * q : ℝ) ^ q :=
        (by linarith : (4 * q : ℝ) ≤ 100 * q).trans (le_self_pow₀ h100q (by omega))
      have h4q4 : (4 * q : ℝ) ^ (4 * q) ≤ (100 * q : ℝ) ^ (4 * q) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (4 * q)
      have hprod : 6 * (30 : ℝ) ^ (2 * q) * (4 * q : ℝ) * (4 * q : ℝ) ^ (4 * q) ≤
          (100 * q : ℝ) ^ (8 * q ^ 2) := by
        calc 6 * (30 : ℝ) ^ (2 * q) * (4 * q : ℝ) * (4 * q : ℝ) ^ (4 * q)
            ≤ (100 * q : ℝ) ^ q * (100 * q : ℝ) ^ (2 * q) *
                (100 * q : ℝ) ^ q * (100 * q : ℝ) ^ (4 * q) := by
              have h1 := mul_le_mul h6 h30' (by positivity) (by positivity)
              have h2 := mul_le_mul h1 h4q1 (by positivity) (by positivity)
              exact mul_le_mul h2 h4q4 (by positivity) (by positivity)
          _ = (100 * q : ℝ) ^ (8 * q) := by
              rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ (100 * q : ℝ) ^ (8 * q ^ 2) := pow_le_pow_right₀ h100q (by nlinarith)
      calc 3 * (3 : ℝ) ^ (2 * q) * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (1 + M)) *
              ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q
          ≤ 3 * (3 : ℝ) ^ (2 * q) * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (2 * M)) *
              ((4 * q : ℝ) ^ (4 * q)) * (25 : ℝ) ^ q := by gcongr
        _ = (6 * ((3 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * q) * (25 : ℝ) ^ q) *
              (4 * q : ℝ) * (4 * q : ℝ) ^ (4 * q)) * M := by ring
        _ = (6 * (30 : ℝ) ^ (2 * q) * (4 * q : ℝ) * (4 * q : ℝ) ^ (4 * q)) * M := by rw [h30]
        _ ≤ K0 := mul_le_mul_of_nonneg_right hprod (by linarith)
    have hp_le_sqrt : (ν (fluctGoodEvent z B)ᶜ).toReal ≤
        Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal := by
      have hp_le1 : (ν (fluctGoodEvent z B)ᶜ).toReal ≤ 1 := by
        have h1 : ν (fluctGoodEvent z B)ᶜ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
        rw [measure_univ] at h1
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
      have hp_nn : 0 ≤ (ν (fluctGoodEvent z B)ᶜ).toReal := ENNReal.toReal_nonneg
      have hsq :
          (ν (fluctGoodEvent z B)ᶜ).toReal ^ 2 ≤ (ν (fluctGoodEvent z B)ᶜ).toReal := by
        nlinarith
      exact (Real.sqrt_sq hp_nn).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hbad_le : (1 + z.im⁻¹) ^ (2 * q) * (ν (fluctGoodEvent z B)ᶜ).toReal ≤ errT := by
      have h1 : (1 + z.im⁻¹) ^ (2 * q) ≤ Z ^ (16 * q ^ 2 + 2 * q) :=
        (pow_le_pow_left₀ (by linarith [inv_nonneg.mpr hz.le])
          (by linarith [norm_nonneg z]) (2 * q)).trans
          (pow_le_pow_right₀ hZ_ge1 (by nlinarith))
      have h3N : (1 : ℝ) ≤ (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) := by
        have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
        exact one_le_pow₀ (by linarith)
      have h2 := mul_le_mul h1 hp_le_sqrt ENNReal.toReal_nonneg (by positivity)
      exact h2.trans (by
        dsimp only [errT]
        have := le_mul_of_one_le_left (by positivity :
          0 ≤ Z ^ (16 * q ^ 2 + 2 * q) * Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal) h3N
        linarith)
    refine hbase.trans ?_
    simp only [BResFac.weight_base, mul_one]
    exact mul_le_mul hK_le (add_le_add le_rfl hbad_le) (by positivity) (by positivity)
  | prod u s atoms c =>
    have hprod := integral_norm_prod_pow_le hN hq hm μ hz hB_pos.le hB_hi hM_ge hLp hM hv
    have hgood_c : (2 : ℝ) ^ (2 * q) * (8 : ℝ) ^ (8 * q ^ 2) ≤ K0 := by
      have h1 : (2 : ℝ) ^ (2 * q) ≤ (2 : ℝ) ^ (8 * q ^ 2) :=
        pow_le_pow_right₀ (by norm_num) (by nlinarith)
      have h2 : (2 : ℝ) ^ (8 * q ^ 2) * (8 : ℝ) ^ (8 * q ^ 2) = (16 : ℝ) ^ (8 * q ^ 2) := by
        rw [← mul_pow]; norm_num
      have h3 : (16 : ℝ) ^ (8 * q ^ 2) ≤ (100 * q : ℝ) ^ (8 * q ^ 2) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) (8 * q ^ 2)
      calc (2 : ℝ) ^ (2 * q) * (8 : ℝ) ^ (8 * q ^ 2)
          ≤ (2 : ℝ) ^ (8 * q ^ 2) * (8 : ℝ) ^ (8 * q ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (16 : ℝ) ^ (8 * q ^ 2) := h2
        _ ≤ (100 * q : ℝ) ^ (8 * q ^ 2) := h3
        _ ≤ K0 := le_mul_of_one_le_right (by positivity) hM_ge
    have hbad_c : (2 : ℝ) ^ (2 * q) * (2 * M) ≤ K0 := by
      have h1 : (2 : ℝ) ^ (2 * q) * 2 = (2 : ℝ) ^ (2 * q + 1) := by rw [pow_succ]
      have h2 : (2 : ℝ) ^ (2 * q + 1) ≤ (100 * q : ℝ) ^ (8 * q ^ 2) :=
        (pow_le_pow_right₀ (by norm_num) (by nlinarith : 2 * q + 1 ≤ 8 * q ^ 2)).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) (8 * q ^ 2))
      calc (2 : ℝ) ^ (2 * q) * (2 * M) = (2 : ℝ) ^ (2 * q + 1) * M := by rw [← h1]; ring
        _ ≤ K0 := mul_le_mul_of_nonneg_right h2 (by linarith)
    refine hprod.trans ?_
    have h1 : (2 : ℝ) ^ (2 * q) * (8 : ℝ) ^ (8 * q ^ 2) *
        B ^ (2 * q * (BResFac.prod u s atoms c).weight) ≤
        K0 * B ^ (2 * q * (BResFac.prod u s atoms c).weight) :=
      mul_le_mul_of_nonneg_right hgood_c (by positivity)
    have h2 : (2 : ℝ) ^ (2 * q) * (2 * M) *
        (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
        Z ^ (16 * q ^ 2 + 2 * q) * Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal ≤ K0 * errT := by
      have hrew : (2 : ℝ) ^ (2 * q) * (2 * M) *
          (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
          Z ^ (16 * q ^ 2 + 2 * q) * Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal =
          ((2 : ℝ) ^ (2 * q) * (2 * M)) * errT := by dsimp only [errT]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hbad_c (by positivity)
    linarith [show K0 * (B ^ (2 * q * (BResFac.prod u s atoms c).weight) + errT) =
      K0 * B ^ (2 * q * (BResFac.prod u s atoms c).weight) + K0 * errT by ring]

end SingleFactorBounds

end ProbabilityTheory
