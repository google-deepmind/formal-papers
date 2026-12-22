module

public import PaperLib.Analysis.Semigroups.GearhartPruss
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Abstract Damped Second-Order Evolution Equations, Semigroups, and Observability

This module develops the abstract Hilbert-space theory of second-order damped evolution equations
`u'' + L u + B u' = 0` recast as first-order systems on `WithLp 2 (V × H)`:

* `norm_sq_le_mul_re_inner_of_isSelfAdjoint` — Cauchy–Schwarz domination for `0 ≤ B ≤ M_B I`.
* `dampedWaveDomain`, `dampedWaveGenerator` — energy-space domain and generator (`_def`, `@[simp]`).
* `re_inner_dampedWaveGenerator_self`, `isDissipative_dampedWaveGenerator`,
  `zero_mem_resolventSet_dampedWaveGenerator`, `isMDissipative_dampedWaveGenerator`,
  `dense_dampedWaveGenerator_domain` — dissipativity, `0`-invertibility, `m`-dissipativity, density.
* `dampedWaveSemigroup`, `dampedWaveSemigroup_generator`, `dampedWaveSemigroup_isComplexLinear`,
  `dampedWaveSemigroup_complexGenerator`, `dampedWaveSemigroup_unique`,
  `hasDerivAt_half_norm_sq_dampedWaveSemigroup` — semigroup generation, uniqueness, energy law.
* `resolvent_bounded_imag_iff_observability`, `observability_norm_iff_observability_mul_norm`,
  `dampedWaveSemigroup_isUniformlyExponentiallyStable_iff`,
  `dampedWaveSemigroup_isUniformlyExponentiallyStable_iff_mul_norm`,
  `family_resolvent_bounded_imag_iff_observability`, `family_observability_norm_iff_mul_norm`,
  `dampedWaveSemigroup_isUniformlyFamilyExponentiallyStable_iff`,
  `dampedWaveSemigroup_isUniformlyFamilyExponentiallyStable_iff_mul_norm` — single-system and
  uniform-family Liu observability–resolvent and exponential stability characterizations.
* Nontrivial witnesses on `ℂ`: `dampedHarmonicOscillator_isUniformlyExponentiallyStable`,
  `not_undampedHarmonicOscillator_isUniformlyExponentiallyStable`.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal Topology InnerProductSpace

namespace TauCeti.Semigroups

/-! ### Section 1: Inner-product, Young, and positive damping domination helpers -/

section Helpers

private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [inner_self_eq_norm_sq_to_K]

private lemma re_inner_le_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm x y)

private lemma neg_re_inner_le_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : -(⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ := by
  rw [← Complex.neg_re]
  exact ((Complex.re_le_norm _).trans (by rw [norm_neg])).trans (norm_inner_le_norm x y)

private lemma le_sqrt_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ b) : a ≤ Real.sqrt b := by
  simpa only [Real.sqrt_sq ha] using Real.sqrt_le_sqrt h

private lemma young_eighth (a b : ℝ) : a * b ≤ (1 / 8) * a ^ 2 + 2 * b ^ 2 := by
  have h0 : 0 ≤ (a / 2 - 2 * b) ^ 2 := sq_nonneg _
  have h1 : (1 / 8) * a ^ 2 + 2 * b ^ 2 - a * b = (1 / 2) * (a / 2 - 2 * b) ^ 2 := by ring
  linarith

private lemma young_quarter (a b : ℝ) : a * b ≤ (1 / 4) * a ^ 2 + b ^ 2 := by
  have h0 : 0 ≤ (a / 2 - b) ^ 2 := sq_nonneg _
  have h1 : (1 / 4) * a ^ 2 + b ^ 2 - a * b = (a / 2 - b) ^ 2 := by ring
  linarith

private lemma withLp_fst_le {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H]
    (f : V) (g : H) : ‖f‖ ≤ ‖WithLp.toLp 2 (f, g)‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg ‖g‖))

private lemma withLp_snd_le {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H]
    (f : V) (g : H) : ‖g‖ ≤ ‖WithLp.toLp 2 (f, g)‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg ‖f‖))

private lemma re_inner_smul_add_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {z : ℂ} {σ : ℝ} (hz : z.re = σ) {x y r : E} (hrel : z • x = y + r) :
    (⟪x, z • y⟫_ℂ).re = 2 * σ * (⟪x, y⟫_ℂ).re - ‖y‖ ^ 2 - (⟪r, y⟫_ℂ).re := by
  have hconj : starRingEnd ℂ z • x = ((2 * σ : ℝ) : ℂ) • x - y - r := by
    have hz' : starRingEnd ℂ z = ((2 * σ : ℝ) : ℂ) - z := by
      apply Complex.ext
      · simp [hz]; ring
      · simp
    rw [hz', sub_smul, hrel, sub_add_eq_sub_sub]
  rw [inner_smul_right, show z * ⟪x, y⟫_ℂ = ⟪starRingEnd ℂ z • x, y⟫_ℂ by
    rw [inner_smul_left, starRingEnd_self_apply], hconj, inner_sub_left, inner_sub_left,
    Complex.sub_re, Complex.sub_re, re_inner_self_eq_norm_sq, inner_smul_left,
    Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- **Cauchy–Schwarz domination for positive self-adjoint operators**: if `B : H →L[ℂ] H` is
self-adjoint and satisfies `0 ≤ Re ⟪v, B v⟫_ℂ ≤ M_B * ‖v‖²` for all `v : H`, then
`‖B v‖² ≤ M_B * Re ⟪v, B v⟫_ℂ` for all `v : H`. -/
theorem norm_sq_le_mul_re_inner_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {M_B : ℝ} (hB_sa : IsSelfAdjoint B)
    (hB_nonneg : ∀ v : H, 0 ≤ (⟪v, B v⟫_ℂ).re)
    (hB_le : ∀ v : H, (⟪v, B v⟫_ℂ).re ≤ M_B * ‖v‖ ^ 2) (v : H) :
    ‖B v‖ ^ 2 ≤ M_B * (⟪v, B v⟫_ℂ).re := by
  have hsym : ∀ x y : H, ⟪y, B x⟫_ℂ = starRingEnd ℂ ⟪x, B y⟫_ℂ := fun x y ↦ by
    rw [inner_conj_symm]; exact (hB_sa.isSymmetric y x).symm
  have hcs : ∀ x y : H, ‖⟪x, B y⟫_ℂ‖ ^ 2 ≤ (⟪x, B x⟫_ℂ).re * (⟪y, B y⟫_ℂ).re := fun x y ↦ by
    by_cases hxy : ⟪x, B y⟫_ℂ = 0
    · rw [hxy, norm_zero, sq, mul_zero]; exact mul_nonneg (hB_nonneg x) (hB_nonneg y)
    · set c : ℂ := starRingEnd ℂ ⟪x, B y⟫_ℂ / (‖⟪x, B y⟫_ℂ‖ : ℂ)
      have hc_norm : ‖c‖ = 1 := by
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hxy)]
      have hquad : ∀ t : ℝ,
          0 ≤ (⟪y, B y⟫_ℂ).re * t ^ 2 + 2 * ‖⟪x, B y⟫_ℂ‖ * t + (⟪x, B x⟫_ℂ).re := fun t ↦ by
        have h0 := hB_nonneg (x + ((t : ℂ) * c) • y)
        have h1 : c * ⟪x, B y⟫_ℂ = (‖⟪x, B y⟫_ℂ‖ : ℂ) := by
          rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
            Complex.ofReal_mul,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hxy))]
        have h2 : starRingEnd ℂ c * c = (1 : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm, one_pow,
            Complex.ofReal_one]
        have h3 : (starRingEnd ℂ ((t : ℂ) * c) * ((t : ℂ) * c * ⟪y, B y⟫_ℂ)).re =
            t ^ 2 * (⟪y, B y⟫_ℂ).re := by
          rw [map_mul, Complex.conj_ofReal,
            show (t : ℂ) * starRingEnd ℂ c * ((t : ℂ) * c * ⟪y, B y⟫_ℂ) =
              (t : ℂ) * (t : ℂ) * (starRingEnd ℂ c * c) * ⟪y, B y⟫_ℂ by ring,
            h2, mul_one, ← sq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        have h4 : ((t : ℂ) * c * ⟪x, B y⟫_ℂ).re = t * ‖⟪x, B y⟫_ℂ‖ := by
          rw [mul_assoc, h1, ← Complex.ofReal_mul, Complex.ofReal_re]
        have h5 : (starRingEnd ℂ ((t : ℂ) * c) * starRingEnd ℂ ⟪x, B y⟫_ℂ).re =
            t * ‖⟪x, B y⟫_ℂ‖ := by rw [← map_mul, Complex.conj_re, h4]
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
          inner_smul_right, inner_smul_left, inner_smul_right, hsym x y,
          Complex.add_re, Complex.add_re, Complex.add_re, h3, h4, h5] at h0; linarith
      rcases (hB_nonneg y).eq_or_lt with hy0 | hypos
      · have hbad := hquad (-(⟪x, B x⟫_ℂ).re / (2 * ‖⟪x, B y⟫_ℂ‖) - 1)
        have hne : 2 * ‖⟪x, B y⟫_ℂ‖ ≠ 0 := by positivity [norm_pos_iff.mpr hxy]
        rw [← hy0, zero_mul, zero_add] at hbad
        have hsimp : 2 * ‖⟪x, B y⟫_ℂ‖ * (-(⟪x, B x⟫_ℂ).re / (2 * ‖⟪x, B y⟫_ℂ‖) - 1) +
            (⟪x, B x⟫_ℂ).re = -(2 * ‖⟪x, B y⟫_ℂ‖) := by field_simp; ring
        linarith [norm_pos_iff.mpr hxy]
      · have hmin := hquad (-‖⟪x, B y⟫_ℂ‖ / (⟪y, B y⟫_ℂ).re)
        have hcalc : (⟪y, B y⟫_ℂ).re * (-‖⟪x, B y⟫_ℂ‖ / (⟪y, B y⟫_ℂ).re) ^ 2 +
            2 * ‖⟪x, B y⟫_ℂ‖ * (-‖⟪x, B y⟫_ℂ‖ / (⟪y, B y⟫_ℂ).re) + (⟪x, B x⟫_ℂ).re =
            ((⟪x, B x⟫_ℂ).re * (⟪y, B y⟫_ℂ).re - ‖⟪x, B y⟫_ℂ‖ ^ 2) / (⟪y, B y⟫_ℂ).re := by
          field_simp [hypos.ne']; ring
        rw [hcalc, div_nonneg_iff] at hmin
        rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  by_cases hBv : B v = 0
  · rw [hBv, norm_zero, sq, mul_zero, inner_zero_right, Complex.zero_re, mul_zero]
  · have h1 := hcs (B v) v
    rw [inner_self_eq_ofReal_norm_sq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      show (‖B v‖ ^ 2) ^ 2 = ‖B v‖ ^ 2 * ‖B v‖ ^ 2 by ring] at h1
    have hstep := h1.trans (mul_le_mul_of_nonneg_right (hB_le (B v)) (hB_nonneg v))
    nlinarith [pow_pos (norm_pos_iff.mpr hBv) 2]

private lemma norm_apply_le_of_norm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {B : H →L[ℂ] H} {M_B : ℝ} (hM_B : 0 ≤ M_B)
    (hB_dom : ∀ v : H, ‖B v‖ ^ 2 ≤ M_B * (⟪v, B v⟫_ℂ).re) (v : H) : ‖B v‖ ≤ M_B * ‖v‖ := by
  by_cases hBv : B v = 0
  · rw [hBv, norm_zero]; positivity
  · have h2 := (hB_dom v).trans (mul_le_mul_of_nonneg_left (re_inner_le_mul v (B v)) hM_B)
    nlinarith [norm_pos_iff.mpr hBv]

private lemma norm_adjoint_sq_le_of_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {M_B : ℝ} (hM_B : 0 ≤ M_B)
    (hB_acc : ∀ v : H, 0 ≤ (⟪v, B v⟫_ℂ).re)
    (hB_dom : ∀ v : H, ‖B v‖ ^ 2 ≤ M_B * (⟪v, B v⟫_ℂ).re) (v : H) :
    ‖ContinuousLinearMap.adjoint B v‖ ^ 2 ≤
      (9 * M_B) * (⟪v, ContinuousLinearMap.adjoint B v⟫_ℂ).re := by
  let S : H →L[ℂ] H := ((1 / 2 : ℝ) : ℂ) • (B + ContinuousLinearMap.adjoint B)
  have hS_sa : IsSelfAdjoint S := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    change ⟪((1 / 2 : ℝ) : ℂ) • (B x + ContinuousLinearMap.adjoint B x), y⟫_ℂ =
      ⟪x, ((1 / 2 : ℝ) : ℂ) • (B y + ContinuousLinearMap.adjoint B y)⟫_ℂ
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      Complex.conj_ofReal]; ring
  have hS_re : ∀ w : H, (⟪w, S w⟫_ℂ).re = (⟪w, B w⟫_ℂ).re := fun w ↦ by
    change (⟪w, ((1 / 2 : ℝ) : ℂ) • (B w + ContinuousLinearMap.adjoint B w)⟫_ℂ).re = _
    rw [inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm w (B w), Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]; ring
  have hS_dom : ‖S v‖ ^ 2 ≤ M_B * (⟪v, B v⟫_ℂ).re := by
    refine hS_re v ▸ norm_sq_le_mul_re_inner_of_isSelfAdjoint hS_sa
      (fun w ↦ by rw [hS_re]; exact hB_acc w) (fun w ↦ ?_) v
    rw [hS_re w]
    exact ((re_inner_le_mul w (B w)).trans
      (mul_le_mul_of_nonneg_left (norm_apply_le_of_norm_sq_le hM_B hB_dom w)
        (norm_nonneg w))).trans_eq (by ring)
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.conj_re]
  have htri : ‖ContinuousLinearMap.adjoint B v‖ ≤ 2 * ‖S v‖ + ‖B v‖ := by
    have hEq : ContinuousLinearMap.adjoint B v = (2 : ℂ) • S v - B v := by
      change ContinuousLinearMap.adjoint B v =
        (2 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (B v + ContinuousLinearMap.adjoint B v)) - B v
      rw [smul_smul]; norm_num
    exact hEq ▸ (norm_sub_le _ _).trans_eq (by rw [norm_smul]; norm_num)
  have hS_rt := le_sqrt_of_sq_le (norm_nonneg _) hS_dom
  have hB_rt := le_sqrt_of_sq_le (norm_nonneg _) (hB_dom v)
  have hle3 : ‖ContinuousLinearMap.adjoint B v‖ ≤ 3 * Real.sqrt (M_B * (⟪v, B v⟫_ℂ).re) := by
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hle3 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (mul_nonneg hM_B (hB_acc v))]; ring)

end Helpers

/-! ### Section 2: The damped second-order generator and energy-space calculus -/

section GeneratorDefinition

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The energy-space domain `D(L) × range j` of the first-order damped wave operator on
`WithLp 2 (V × H)`. -/
@[expose]
def dampedWaveDomain (j : V →L[ℂ] H) (L : V →ₗ.[ℂ] H) :
    Submodule ℂ (WithLp 2 (V × H)) where
  carrier := {U | (WithLp.ofLp U).1 ∈ L.domain ∧ (WithLp.ofLp U).2 ∈ LinearMap.range j.toLinearMap}
  zero_mem' := ⟨L.domain.zero_mem, Submodule.zero_mem _⟩
  add_mem' h₁ h₂ := ⟨L.domain.add_mem h₁.1 h₂.1, Submodule.add_mem _ h₁.2 h₂.2⟩
  smul_mem' c _ h := ⟨L.domain.smul_mem c h.1, Submodule.smul_mem _ c h.2⟩

/-- Membership characterization for `dampedWaveDomain`. -/
@[simp, grind =]
theorem mem_dampedWaveDomain_iff (j : V →L[ℂ] H) (L : V →ₗ.[ℂ] H) (U : WithLp 2 (V × H)) :
    U ∈ dampedWaveDomain j L ↔
      (WithLp.ofLp U).1 ∈ L.domain ∧ (WithLp.ofLp U).2 ∈ LinearMap.range j.toLinearMap := Iff.rfl

/-- The first-order damped second-order generator `A : WithLp 2 (V × H) →ₗ.[ℂ] WithLp 2 (V × H)`
on domain `D(L) × range j`, mapping `(u, j v) ↦ (v, -L u - B (j v))`. -/
def dampedWaveGenerator {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) (B : H →L[ℂ] H) :
    WithLp 2 (V × H) →ₗ.[ℂ] WithLp 2 (V × H) where
  domain := dampedWaveDomain j L
  toFun :=
    { toFun := fun U ↦ WithLp.toLp 2
        ((LinearEquiv.ofInjective j.toLinearMap hj).symm ⟨(WithLp.ofLp U.val).2, U.property.2⟩,
          -L ⟨(WithLp.ofLp U.val).1, U.property.1⟩ - B (WithLp.ofLp U.val).2)
      map_add' := fun U₁ U₂ ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by
          change ((LinearEquiv.ofInjective j.toLinearMap hj).symm
            (⟨(WithLp.ofLp U₁.val).2, U₁.property.2⟩ +
              ⟨(WithLp.ofLp U₂.val).2, U₂.property.2⟩) : V) = _
          rw [map_add]; rfl)
        (by
          change -L.toFun
              (⟨(WithLp.ofLp U₁.val).1, U₁.property.1⟩ +
                ⟨(WithLp.ofLp U₂.val).1, U₂.property.1⟩) -
            B ((WithLp.ofLp U₁.val).2 + (WithLp.ofLp U₂.val).2) =
            (-L.toFun ⟨(WithLp.ofLp U₁.val).1, U₁.property.1⟩ - B (WithLp.ofLp U₁.val).2) +
              (-L.toFun ⟨(WithLp.ofLp U₂.val).1, U₂.property.1⟩ - B (WithLp.ofLp U₂.val).2)
          rw [map_add, map_add]; abel)
      map_smul' := fun c U ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by
          change ((LinearEquiv.ofInjective j.toLinearMap hj).symm
            (c • ⟨(WithLp.ofLp U.val).2, U.property.2⟩) : V) = _
          rw [map_smul]; rfl)
        (by
          change -L.toFun (c • ⟨(WithLp.ofLp U.val).1, U.property.1⟩) -
              B (c • (WithLp.ofLp U.val).2) =
            c • (-L.toFun ⟨(WithLp.ofLp U.val).1, U.property.1⟩ - B (WithLp.ofLp U.val).2)
          rw [map_smul, map_smul, smul_sub, smul_neg]) }

/-- Domain of `dampedWaveGenerator`. -/
@[simp, grind =]
theorem dampedWaveGenerator_domain {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) (B : H →L[ℂ] H) :
    (dampedWaveGenerator hj L B).domain = dampedWaveDomain j L := (rfl)

/-- Membership in the domain of `dampedWaveGenerator`. -/
@[grind =]
theorem mem_dampedWaveGenerator_domain_iff {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) (B : H →L[ℂ] H) (U : WithLp 2 (V × H)) :
    U ∈ (dampedWaveGenerator hj L B).domain ↔
      (WithLp.ofLp U).1 ∈ L.domain ∧ (WithLp.ofLp U).2 ∈ LinearMap.range j.toLinearMap := (Iff.rfl)

/-- Definitional evaluation formula for `dampedWaveGenerator`. -/
theorem dampedWaveGenerator_def {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) (B : H →L[ℂ] H) (U : (dampedWaveGenerator hj L B).domain) :
    dampedWaveGenerator hj L B U =
      WithLp.toLp 2
        ((LinearEquiv.ofInjective j.toLinearMap hj).symm
            ⟨(WithLp.ofLp U.val).2,
              ((mem_dampedWaveGenerator_domain_iff hj L B U.val).mp U.property).2⟩,
          -L ⟨(WithLp.ofLp U.val).1,
              ((mem_dampedWaveGenerator_domain_iff hj L B U.val).mp U.property).1⟩ -
            B (WithLp.ofLp U.val).2) := (rfl)

/-- A pair `(u, j v)` with `u ∈ L.domain` and `v : V` belongs to the domain of
`dampedWaveGenerator`. -/
theorem toLp_mem_dampedWaveGenerator_domain {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) (B : H →L[ℂ] H) (u : L.domain) (v : V) :
    WithLp.toLp 2 ((u : V), j v) ∈ (dampedWaveGenerator hj L B).domain := ⟨u.property, v, rfl⟩

/-- Explicit action of `dampedWaveGenerator` on `(u, j v) ∈ D(L) × range j`:
`A (u, j v) = (v, -L u - B (j v))`. -/
@[simp]
theorem dampedWaveGenerator_apply_toLp {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) (B : H →L[ℂ] H) (u : L.domain) (v : V) :
    dampedWaveGenerator hj L B
        ⟨WithLp.toLp 2 ((u : V), j v), toLp_mem_dampedWaveGenerator_domain hj L B u v⟩ =
      WithLp.toLp 2 (v, -L u - B (j v)) := by
  rw [dampedWaveGenerator_def]
  exact WithLp.ofLp_injective 2
    (Prod.ext ((LinearEquiv.ofInjective j.toLinearMap hj).symm_apply_apply v) rfl)

private lemma exists_pair_of_mem_dampedWaveGenerator_domain {j : V →L[ℂ] H}
    (hj : Function.Injective j) (L : V →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (U : (dampedWaveGenerator hj L B).domain) :
    ∃ (u : L.domain) (v : V),
      (U : WithLp 2 (V × H)) = WithLp.toLp 2 ((u : V), j v) ∧
        dampedWaveGenerator hj L B U = WithLp.toLp 2 (v, -L u - B (j v)) := by
  have hmem := (mem_dampedWaveGenerator_domain_iff hj L B U.val).mp U.property
  let u : L.domain := ⟨(WithLp.ofLp U.val).1, hmem.1⟩
  obtain ⟨v, hv⟩ := hmem.2
  have hU_eq : (U : WithLp 2 (V × H)) = WithLp.toLp 2 ((u : V), j v) :=
    WithLp.ofLp_injective 2 (Prod.ext rfl hv.symm)
  exact ⟨u, v, hU_eq, by
    rw [show U = ⟨WithLp.toLp 2 ((u : V), j v), toLp_mem_dampedWaveGenerator_domain hj L B u v⟩ from
      Subtype.ext hU_eq, dampedWaveGenerator_apply_toLp]⟩

/-- Exact energy dissipation inner-product identity for `dampedWaveGenerator`:
`Re ⟪A U, U⟫_ℂ = -Re ⟪w, B w⟫_ℂ` where `w = (WithLp.ofLp U).2`. -/
theorem re_inner_dampedWaveGenerator_self {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (B : H →L[ℂ] H) (U : (dampedWaveGenerator hj L B).domain) :
    (⟪dampedWaveGenerator hj L B U, (U : WithLp 2 (V × H))⟫_ℂ).re =
      -(⟪(WithLp.ofLp (U : WithLp 2 (V × H))).2,
        B (WithLp.ofLp (U : WithLp 2 (V × H))).2⟫_ℂ).re := by
  obtain ⟨u, v, hU_eq, hAU_eq⟩ := exists_pair_of_mem_dampedWaveGenerator_domain hj L B U
  rw [hAU_eq, hU_eq, WithLp.prod_inner_apply]
  simp only [inner_sub_left, inner_neg_left, Complex.add_re, Complex.sub_re, Complex.neg_re]
  have hL : ⟪L u, j v⟫_ℂ = ⟪(u : V), v⟫_ℂ := by rw [← inner_conj_symm, hL_symm u v, inner_conj_symm]
  change (⟪v, (u : V)⟫_ℂ).re + (-(⟪L u, j v⟫_ℂ).re - (⟪B (j v), j v⟫_ℂ).re) =
    -(⟪j v, B (j v)⟫_ℂ).re
  rw [hL, ← inner_conj_symm v (u : V), ← inner_conj_symm (B (j v)) (j v),
    Complex.conj_re, Complex.conj_re]; ring

/-- The real restriction of `dampedWaveGenerator` is dissipative whenever `B` is accretive. -/
theorem isDissipative_dampedWaveGenerator {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    {B : H →L[ℂ] H} (hB_acc : ∀ v : H, 0 ≤ (⟪v, B v⟫_ℂ).re) :
    IsDissipative ((dampedWaveGenerator hj L B).restrictScalars ℝ) := by
  let _ : InnerProductSpace ℝ (WithLp 2 (V × H)) := InnerProductSpace.rclikeToReal ℂ _
  refine (isDissipative_iff_real_inner_nonpos _).mpr fun U ↦ ?_
  rw [real_inner_eq_re_inner, (dampedWaveGenerator hj L B).restrictScalars_apply ℝ U]
  have hU_mem : (U : WithLp 2 (V × H)) ∈ (dampedWaveGenerator hj L B).domain :=
    (LinearPMap.mem_restrictScalars_domain ℝ _).mp U.property
  change (⟪dampedWaveGenerator hj L B ⟨(U : WithLp 2 (V × H)), hU_mem⟩,
      (U : WithLp 2 (V × H))⟫_ℂ).re ≤ 0
  rw [re_inner_dampedWaveGenerator_self hj hL_symm B]
  linarith [hB_acc (WithLp.ofLp (U : WithLp 2 (V × H))).2]

end GeneratorDefinition

/-! ### Section 3: Invertibility at `0`, `m`-dissipativity, semigroup generation, and energy law -/

section ZeroResolventAndDensity

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma stiffness_injective {j : V →L[ℂ] H} {L : V →ₗ.[ℂ] H}
    (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ) :
    Function.Injective L.toFun := fun u₁ u₂ h ↦ Subtype.ext <| by
  have hsub : L (u₁ - u₂) = 0 := by change L.toFun (u₁ - u₂) = 0; rw [map_sub, h, sub_self]
  have h0 := congrArg Complex.re (hL_symm (u₁ - u₂) ((u₁ - u₂ : L.domain) : V))
  rw [hsub, inner_zero_right, Complex.zero_re, re_inner_self_eq_norm_sq] at h0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0.symm))

private lemma norm_le_norm_j_mul_stiffness {j : V →L[ℂ] H} {L : V →ₗ.[ℂ] H}
    (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ) (u : L.domain) :
    ‖(u : V)‖ ≤ ‖j‖ * ‖L u‖ := by
  by_cases hu : (u : V) = 0
  · rw [hu, norm_zero]; positivity
  · have h0 := congrArg Complex.re (hL_symm u (u : V))
    rw [re_inner_self_eq_norm_sq] at h0
    have hsq : ‖(u : V)‖ ^ 2 ≤ ‖j‖ * ‖(u : V)‖ * ‖L u‖ := calc
      ‖(u : V)‖ ^ 2 = (⟪j (u : V), L u⟫_ℂ).re := h0.symm
      _ ≤ ‖j (u : V)‖ * ‖L u‖ := re_inner_le_mul _ _
      _ ≤ (‖j‖ * ‖(u : V)‖) * ‖L u‖ := mul_le_mul_of_nonneg_right (j.le_opNorm _) (norm_nonneg _)
    nlinarith [norm_pos_iff.mpr hu]

/-- `0` lies in the complex resolvent set of `dampedWaveGenerator`, with explicit inverse
`(f, g) ↦ (L⁻¹ (g + B (j f)), -j f)`. -/
theorem zero_mem_resolventSet_dampedWaveGenerator {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) (B : H →L[ℂ] H) :
    (0 : ℂ) ∈ LinearPMap.continuousResolventSet (dampedWaveGenerator hj L B) := by
  rw [LinearPMap.mem_continuousResolventSet_iff]
  let eL : L.domain ≃ₗ[ℂ] H :=
    LinearEquiv.ofBijective L.toFun ⟨stiffness_injective hL_symm, hL_surj⟩
  have hLeL : ∀ g : H, L (eL.symm g) = g := fun g ↦ eL.apply_symm_apply g
  let Linv : H →L[ℂ] V :=
    (L.domain.subtype.comp eL.symm.toLinearMap).mkContinuous ‖j‖ fun g ↦ by
      simpa only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
        hLeL g] using norm_le_norm_j_mul_stiffness hL_symm (eL.symm g)
  let e : WithLp 2 (V × H) ≃L[ℂ] V × H := WithLp.prodContinuousLinearEquiv 2 ℂ V H
  let p₁ : WithLp 2 (V × H) →L[ℂ] V := (ContinuousLinearMap.fst ℂ V H).comp e.toContinuousLinearMap
  let p₂ : WithLp 2 (V × H) →L[ℂ] H := (ContinuousLinearMap.snd ℂ V H).comp e.toContinuousLinearMap
  let R : WithLp 2 (V × H) →L[ℂ] WithLp 2 (V × H) :=
    e.symm.toContinuousLinearMap.comp ((Linv.comp (p₂ + B.comp (j.comp p₁))).prod (-(j.comp p₁)))
  refine ⟨R, ⟨fun F ↦ ⟨(eL.symm _).property, -(WithLp.ofLp F).1, map_neg j _⟩, fun F ↦ ?_,
    fun U ↦ ?_⟩⟩
  · set f : V := (WithLp.ofLp F).1; set g : H := (WithLp.ofLp F).2
    have hsub : (⟨R F, ⟨(eL.symm _).property, -f, map_neg j f⟩⟩ :
          (dampedWaveGenerator hj L B).domain) =
        ⟨WithLp.toLp 2 ((eL.symm (g + B (j f)) : V), j (-f)),
          toLp_mem_dampedWaveGenerator_domain hj L B _ (-f)⟩ :=
      Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (map_neg j f).symm))
    rw [zero_smul, zero_sub, hsub, dampedWaveGenerator_apply_toLp, hLeL]
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by simp [f]) (by change -(-(g + B (j f)) - B (j (-f))) = g; simp)
  · obtain ⟨u, v, hU_eq, hAU_eq⟩ := exists_pair_of_mem_dampedWaveGenerator_domain hj L B U
    rw [zero_smul, zero_sub, hAU_eq, hU_eq]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ (by change -j (-v) = j v; rw [map_neg, neg_neg])
    change (eL.symm (-(-L u - B (j v)) + B (j (-v))) : V) = (u : V)
    rw [map_neg, map_neg, show -(-L u - B (j v)) + -B (j v) = L u by abel]
    exact congrArg Subtype.val (eL.symm_apply_apply u)

/-- Density of the domain of `dampedWaveGenerator` when `L.domain` is dense in `V` and `j` has
dense range in `H`. -/
theorem dense_dampedWaveGenerator_domain {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    Dense ((dampedWaveGenerator hj L B).domain : Set (WithLp 2 (V × H))) := by
  let e : WithLp 2 (V × H) ≃ₜ V × H := (WithLp.prodContinuousLinearEquiv 2 ℂ V H).toHomeomorph
  have hpre : e ⁻¹' ((L.domain : Set V) ×ˢ Set.range j) =
      ((dampedWaveGenerator hj L B).domain : Set (WithLp 2 (V × H))) := by
    ext U; simp only [Set.mem_preimage, Set.mem_prod, SetLike.mem_coe,
      mem_dampedWaveGenerator_domain_iff, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_range]; rfl
  rw [← hpre]; exact e.isOpenQuotientMap.dense_preimage_iff.mpr (hdenseL.prod hdensej)

end ZeroResolventAndDensity

section SemigroupGeneration

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →L[ℂ] H} (hj : Function.Injective j) {L : V →ₗ.[ℂ] H}
  (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
  (hL_surj : Function.Surjective L) {B : H →L[ℂ] H}
  (hB_acc : ∀ v : H, 0 ≤ (⟪v, B v⟫_ℂ).re)
include hL_symm hL_surj hB_acc

/-- The real restriction of `dampedWaveGenerator` is `m`-dissipative whenever `B` is accretive. -/
theorem isMDissipative_dampedWaveGenerator :
    IsMDissipative ((dampedWaveGenerator hj L B).restrictScalars ℝ) := by
  have hdiss := isDissipative_dampedWaveGenerator hj hL_symm hB_acc
  set A_R := (dampedWaveGenerator hj L B).restrictScalars ℝ
  have h0_mem : (0 : ℝ) ∈ LinearPMap.continuousResolventSet A_R :=
    LinearPMap.mem_continuousResolventSet_restrictScalars_iff.mpr
      (by simpa only [Complex.coe_algebraMap, Complex.ofReal_zero] using
        zero_mem_resolventSet_dampedWaveGenerator hj hL_symm hL_surj B)
  set lam : ℝ := 1 / (2 * (‖LinearPMap.resolvent A_R (0 : ℝ)‖ + 1))
  have hlam_pos : 0 < lam := by positivity
  have hsmall : ‖lam - (0 : ℝ)‖ * ‖LinearPMap.resolvent A_R (0 : ℝ)‖ < 1 := by
    rw [sub_zero, Real.norm_of_nonneg hlam_pos.le]
    have hden : 0 < ‖LinearPMap.resolvent A_R (0 : ℝ)‖ + 1 := by positivity
    calc lam * ‖LinearPMap.resolvent A_R (0 : ℝ)‖
        ≤ 1 / (2 * (‖LinearPMap.resolvent A_R (0 : ℝ)‖ + 1)) *
            (‖LinearPMap.resolvent A_R (0 : ℝ)‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
      _ = 1 / 2 := by field_simp [hden.ne']
      _ < 1 := by norm_num
  exact hdiss.isMDissipative hlam_pos
    (LinearPMap.smul_sub_bijective
      (TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one h0_mem hsmall)).surjective

section DenseDomain

variable (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j)
include hdenseL hdensej

/-- The unique complex-linear contraction semigroup on `WithLp 2 (V × H)` generated by
`dampedWaveGenerator hj L B` via the Lumer–Phillips theorem. -/
def dampedWaveSemigroup : ContractionSemigroup (WithLp 2 (V × H)) :=
  (isMDissipative_dampedWaveGenerator hj hL_symm hL_surj hB_acc).yosidaLimitSemigroup
    (by
      have hdom : ((((dampedWaveGenerator hj L B).restrictScalars ℝ).domain : Submodule ℝ _) :
          Set (WithLp 2 (V × H))) =
          ((dampedWaveGenerator hj L B).domain : Set (WithLp 2 (V × H))) := by ext U; simp
      rw [hdom]; exact dense_dampedWaveGenerator_domain hj L B hdenseL hdensej)

/-- The real infinitesimal generator of `dampedWaveSemigroup` is the real restriction of
`dampedWaveGenerator`. -/
@[simp]
theorem dampedWaveSemigroup_generator :
    (dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL
        hdensej).toStronglyContinuousSemigroup.generator =
      (dampedWaveGenerator hj L B).restrictScalars ℝ :=
  (isMDissipative_dampedWaveGenerator hj hL_symm hL_surj hB_acc).yosidaLimitSemigroup_generator _

/-- `dampedWaveSemigroup` is complex linear. -/
theorem dampedWaveSemigroup_isComplexLinear :
    (dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL
      hdensej).toStronglyContinuousSemigroup.IsComplexLinear :=
  StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
    (dampedWaveSemigroup_generator hj hL_symm hL_surj hB_acc hdenseL hdensej)

/-- The complex generator of `dampedWaveSemigroup` equals `dampedWaveGenerator hj L B`. -/
@[simp]
theorem dampedWaveSemigroup_complexGenerator :
    (dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL
        hdensej).toStronglyContinuousSemigroup.complexGenerator
        (dampedWaveSemigroup_isComplexLinear hj hL_symm hL_surj hB_acc hdenseL hdensej) =
      dampedWaveGenerator hj L B :=
  StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _
    (dampedWaveSemigroup_isComplexLinear hj hL_symm hL_surj hB_acc hdenseL hdensej)
    (dampedWaveSemigroup_generator hj hL_symm hL_surj hB_acc hdenseL hdensej)

/-- Uniqueness of the contraction semigroup generated by `dampedWaveGenerator`. -/
theorem dampedWaveSemigroup_unique :
    ∃! S : ContractionSemigroup (WithLp 2 (V × H)),
      S.toStronglyContinuousSemigroup.generator =
        (dampedWaveGenerator hj L B).restrictScalars ℝ :=
  ⟨dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL hdensej,
    dampedWaveSemigroup_generator hj hL_symm hL_surj hB_acc hdenseL hdensej,
    fun _ hS ↦ ContractionSemigroup.eq_of_generator_eq
      (hS.trans (dampedWaveSemigroup_generator hj hL_symm hL_surj hB_acc hdenseL hdensej).symm)⟩

/-- **Energy dissipation derivative law**: along any classical orbit `U(t) = S(t) U₀` starting in
`D(A)` at `t > 0`, the energy `E(t) = (1 / 2) * ‖U(t)‖²` satisfies
`E'(t) = -Re ⟪U(t).2, B (U(t).2)⟫_ℂ`. -/
theorem hasDerivAt_half_norm_sq_dampedWaveSemigroup
    (U₀ : (dampedWaveGenerator hj L B).domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        ‖(dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL
          hdensej).toStronglyContinuousSemigroup.realOperator s (U₀ : WithLp 2 (V × H))‖ ^ 2)
      (-(⟪(WithLp.ofLp ((dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL
          hdensej).toStronglyContinuousSemigroup.realOperator t (U₀ : WithLp 2 (V × H)))).2,
        B (WithLp.ofLp ((dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL
          hdensej).toStronglyContinuousSemigroup.realOperator t (U₀ : WithLp 2 (V × H)))).2⟫_ℂ).re)
      t := by
  set S := (dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL
    hdensej).toStronglyContinuousSemigroup
  have hgen := dampedWaveSemigroup_generator hj hL_symm hL_surj hB_acc hdenseL hdensej
  have hU₀_mem : (U₀ : WithLp 2 (V × H)) ∈ S.domain :=
    (S.mem_domain_iff_of_generator_eq_restrictScalars hgen).mpr U₀.property
  have hUt_A : S.realOperator t (U₀ : WithLp 2 (V × H)) ∈ (dampedWaveGenerator hj L B).domain :=
    (S.mem_domain_iff_of_generator_eq_restrictScalars hgen).mp (S.realOperator_mem_domain hU₀_mem)
  have horbit : HasDerivAt (fun s : ℝ ↦ S.realOperator s (U₀ : WithLp 2 (V × H)))
      (dampedWaveGenerator hj L B ⟨S.realOperator t (U₀ : WithLp 2 (V × H)), hUt_A⟩) t := by
    have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨U₀, hU₀_mem⟩ ht.le).hasDerivAt
      (Ici_mem_nhds ht)
    rwa [LinearPMap.congr_fun_restrictScalars ℝ hgen _ hUt_A] at h1
  let _ : InnerProductSpace ℝ (WithLp 2 (V × H)) := InnerProductSpace.rclikeToReal ℂ _
  have hhalf := (horbit.inner ℝ horbit).const_mul (1 / 2 : ℝ)
  have hfn : (fun s : ℝ ↦ (1 / 2 : ℝ) *
      ⟪S.realOperator s (U₀ : WithLp 2 (V × H)), S.realOperator s (U₀ : WithLp 2 (V × H))⟫_ℝ) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * ‖S.realOperator s (U₀ : WithLp 2 (V × H))‖ ^ 2 := by
    ext s; rw [real_inner_self_eq_norm_sq]
  rw [hfn] at hhalf; refine hhalf.congr_deriv ?_
  rw [real_inner_comm (S.realOperator t (U₀ : WithLp 2 (V × H))) _, ← two_mul, ← mul_assoc]
  norm_num
  rw [real_inner_eq_re_inner, RCLike.re_to_complex, ← inner_conj_symm, Complex.conj_re]
  exact re_inner_dampedWaveGenerator_self hj hL_symm B ⟨_, hUt_A⟩

end DenseDomain

end SemigroupGeneration

/-! ### Section 4: Liu's observability–resolvent equivalence (uniform constants) -/

section ObservabilityAlgebra

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma dampedWave_resolvent_eq_components {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) (B : H →L[ℂ] H) {z : ℂ} {f : V} {g : H}
    {U : (dampedWaveGenerator hj L B).domain}
    (hEq : z • (U : WithLp 2 (V × H)) - dampedWaveGenerator hj L B U = WithLp.toLp 2 (f, g)) :
    ∃ (u : L.domain) (v : V),
      (U : WithLp 2 (V × H)) = WithLp.toLp 2 ((u : V), j v) ∧
        z • (u : V) - v = f ∧ z • j v + L u + B (j v) = g := by
  obtain ⟨u, v, hU_eq, hAU_eq⟩ := exists_pair_of_mem_dampedWaveGenerator_domain hj L B U
  refine ⟨u, v, hU_eq, ?_, ?_⟩
  · have h := congrArg (fun p : WithLp 2 (V × H) ↦ (WithLp.ofLp p).1) hEq
    rw [hU_eq, hAU_eq] at h; simpa using h
  · have h := congrArg (fun p : WithLp 2 (V × H) ↦ (WithLp.ofLp p).2) hEq
    rw [hU_eq, hAU_eq] at h; change z • j v - (-L u - B (j v)) = g at h
    calc z • j v + L u + B (j v) = z • j v - (-L u - B (j v)) := by abel
      _ = g := h

private lemma stiffness_energy_identity {j : V →L[ℂ] H} {L : V →ₗ.[ℂ] H}
    (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ) (ω : ℝ) (u : L.domain) :
    ‖(u : V)‖ ^ 2 - ω ^ 2 * ‖j (u : V)‖ ^ 2 =
      (⟪j (u : V), L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)⟫_ℂ).re := by
  rw [inner_sub_right, inner_smul_right, hL_symm u (u : V), Complex.sub_re, Complex.re_ofReal_mul,
    re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq]

private lemma observability_mul_norm_of_norm_quantitative {j : V →L[ℂ] H}
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (B : H →L[ℂ] H) {c₀ C : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hC : 0 < C) (hobs : ∀ (ω : ℝ) (u : L.domain),
      C * ‖(u : V)‖ ≤ ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
        |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re) (ω : ℝ) (u : L.domain) :
    (1 / Real.sqrt (C⁻¹ ^ 2 + c₀⁻¹ * C⁻¹)) * |ω| * ‖j (u : V)‖ ≤
      ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
        |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re := by
  set E : ℝ := ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
    |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re
  have hE_nn : 0 ≤ E := add_nonneg (norm_nonneg _) (by positivity)
  have hu_le : ‖(u : V)‖ ≤ C⁻¹ * E := (le_inv_mul_iff₀ hC).mpr (hobs ω u)
  have hju_le : ‖j (u : V)‖ ≤ c₀⁻¹ * ‖(u : V)‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hc₀]; exact hcoerc (u : V)
  have hdiff : ω ^ 2 * ‖j (u : V)‖ ^ 2 ≤ ‖(u : V)‖ ^ 2 + ‖j (u : V)‖ * E := by
    have h1 := neg_re_inner_le_mul (j (u : V)) (L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V))
    have h2 : ‖j (u : V)‖ * ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ ≤ ‖j (u : V)‖ * E :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
    linarith [stiffness_energy_identity hL_symm ω u]
  have hsq : (|ω| * ‖j (u : V)‖) ^ 2 ≤ (C⁻¹ ^ 2 + c₀⁻¹ * C⁻¹) * E ^ 2 := by
    rw [mul_pow, sq_abs]
    have h1 : ‖(u : V)‖ ^ 2 ≤ C⁻¹ ^ 2 * E ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hu_le 2
    have h2 : ‖j (u : V)‖ * E ≤ c₀⁻¹ * C⁻¹ * E ^ 2 :=
      (mul_le_mul_of_nonneg_right
        (hju_le.trans (mul_le_mul_of_nonneg_left hu_le (by positivity))) hE_nn).trans_eq (by ring)
    linarith
  have hpos : 0 < C⁻¹ ^ 2 + c₀⁻¹ * C⁻¹ := by positivity
  rw [mul_assoc, one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hpos)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (by rw [mul_pow (Real.sqrt _), Real.sq_sqrt hpos.le]; exact hsq)

private lemma observability_norm_of_mul_norm_quantitative {j : V →L[ℂ] H}
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (B : H →L[ℂ] H) {c₀ C' : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hC' : 0 < C') (hobs : ∀ (ω : ℝ) (u : L.domain),
      C' * |ω| * ‖j (u : V)‖ ≤ ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
        |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re) (ω : ℝ) (u : L.domain) :
    min ((3 / 4) * c₀) (1 / Real.sqrt (C'⁻¹ ^ 2 + 2 / (c₀ * C'))) * ‖(u : V)‖ ≤
      ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
        |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re := by
  set E : ℝ := ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
    |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re
  have hE_nn : 0 ≤ E := add_nonneg (norm_nonneg _) (by positivity)
  have hju_le : ‖j (u : V)‖ ≤ c₀⁻¹ * ‖(u : V)‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hc₀]; exact hcoerc (u : V)
  have hupper : ‖(u : V)‖ ^ 2 - ω ^ 2 * ‖j (u : V)‖ ^ 2 ≤ ‖j (u : V)‖ * E := by
    rw [stiffness_energy_identity hL_symm ω u]
    exact (re_inner_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  by_cases hlow : |ω| ≤ c₀ / 2
  · have hω_sq : ω ^ 2 * ‖j (u : V)‖ ^ 2 ≤ (1 / 4) * ‖(u : V)‖ ^ 2 := by
      have h1 : ω ^ 2 ≤ (c₀ / 2) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlow 2
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖j (u : V)‖),
        pow_le_pow_left₀ (by positivity) (hcoerc (u : V)) 2]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ?_
    by_cases hu0 : (u : V) = 0
    · rw [hu0, norm_zero, mul_zero]; exact hE_nn
    · have h1 : (3 / 4) * ‖(u : V)‖ ^ 2 ≤ c₀⁻¹ * ‖(u : V)‖ * E := by
        linarith [mul_le_mul_of_nonneg_right hju_le hE_nn]
      have h2 : (3 / 4) * ‖(u : V)‖ ≤ c₀⁻¹ * E := by nlinarith [norm_pos_iff.mpr hu0]
      have h3 := mul_le_mul_of_nonneg_left h2 hc₀.le
      have h4 : c₀ * (c₀⁻¹ * E) = E := by rw [← mul_assoc, mul_inv_cancel₀ hc₀.ne', one_mul]
      linarith
  · push Not at hlow
    have hmul_le : |ω| * ‖j (u : V)‖ ≤ C'⁻¹ * E :=
      (le_inv_mul_iff₀ hC').mpr (by have := hobs ω u; rwa [mul_assoc] at this)
    have hj_E : ‖j (u : V)‖ ≤ (2 / (c₀ * C')) * E := by
      have h1 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hlow.le (norm_nonneg (j (u : V)))).trans hmul_le)
        (show 0 ≤ 2 / c₀ by positivity)
      have h2 : (2 / c₀) * ((c₀ / 2) * ‖j (u : V)‖) = ‖j (u : V)‖ := by field_simp [hc₀.ne']
      have h3 : (2 / c₀) * (C'⁻¹ * E) = (2 / (c₀ * C')) * E := by field_simp [hc₀.ne', hC'.ne']
      linarith
    have hsq : ‖(u : V)‖ ^ 2 ≤ (C'⁻¹ ^ 2 + 2 / (c₀ * C')) * E ^ 2 := by
      have h1 : ω ^ 2 * ‖j (u : V)‖ ^ 2 ≤ C'⁻¹ ^ 2 * E ^ 2 := by
        simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) hmul_le 2
      have h2 : ‖j (u : V)‖ * E ≤ (2 / (c₀ * C')) * E ^ 2 :=
        (mul_le_mul_of_nonneg_right hj_E hE_nn).trans_eq (by ring)
      linarith
    have hpos : 0 < C'⁻¹ ^ 2 + 2 / (c₀ * C') := by positivity
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans ?_
    rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hpos)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by rw [mul_pow, Real.sq_sqrt hpos.le]; exact hsq)

/-- Equivalence between the `‖u‖_V` and `|ω| * ‖j u‖_H` observability inequalities under Poincaré
coercivity `c₀ * ‖j u‖ ≤ ‖u‖`. -/
theorem observability_norm_iff_observability_mul_norm {j : V →L[ℂ] H}
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (B : H →L[ℂ] H) {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖) :
    (∃ C : ℝ, 0 < C ∧ ∀ (ω : ℝ) (u : L.domain),
        C * ‖(u : V)‖ ≤ ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
          |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℝ) (u : L.domain),
        C * |ω| * ‖j (u : V)‖ ≤ ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
          |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re :=
  ⟨fun ⟨C, hC, hobs⟩ ↦ ⟨1 / Real.sqrt (C⁻¹ ^ 2 + c₀⁻¹ * C⁻¹), by positivity,
      observability_mul_norm_of_norm_quantitative hL_symm B hc₀ hcoerc hC hobs⟩,
   fun ⟨C', hC', hobs⟩ ↦ ⟨min ((3 / 4) * c₀) (1 / Real.sqrt (C'⁻¹ ^ 2 + 2 / (c₀ * C'))),
      by positivity, observability_norm_of_mul_norm_quantitative hL_symm B hc₀ hcoerc hC' hobs⟩⟩

end ObservabilityAlgebra

section LiuObservability

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma mem_resolventSet_dampedWave_of_re_pos {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {B : H →L[ℂ] H}
    (hB_acc : ∀ v : H, 0 ≤ (⟪v, B v⟫_ℂ).re) {z : ℂ} (hz : 0 < z.re) :
    z ∈ LinearPMap.continuousResolventSet (dampedWaveGenerator hj L B) := by
  set A := dampedWaveGenerator hj L B
  have hA_diss : ∀ U : A.domain, (⟪A U, (U : WithLp 2 (V × H))⟫_ℂ).re ≤ 0 := fun U ↦ by
    rw [re_inner_dampedWaveGenerator_self hj hL_symm B U]; exact neg_nonpos.mpr (hB_acc _)
  have hA_m := isMDissipative_dampedWaveGenerator hj hL_symm hL_surj hB_acc
  have hbound : ∀ (w : ℂ) (_ : 0 < w.re) (x : A.domain),
      w.re * ‖(x : WithLp 2 (V × H))‖ ≤ ‖w • (x : WithLp 2 (V × H)) - A x‖ := fun w hw x ↦ by
    by_cases hx : (x : WithLp 2 (V × H)) = 0
    · rw [hx, norm_zero, mul_zero]; exact norm_nonneg _
    · have h1 : w.re * ‖(x : WithLp 2 (V × H))‖ ^ 2 ≤
          (⟪(x : WithLp 2 (V × H)), w • (x : WithLp 2 (V × H)) - A x⟫_ℂ).re := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_ofReal_norm_sq, Complex.sub_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          ← inner_conj_symm (x : WithLp 2 (V × H)) (A x), Complex.conj_re]
        linarith [hA_diss x]
      have h2 := re_inner_le_mul (x : WithLp 2 (V × H)) (w • (x : WithLp 2 (V × H)) - A x)
      nlinarith [norm_pos_iff.mpr hx]
  set σ : ℝ := z.re
  have hσ_mem : (σ : ℂ) ∈ LinearPMap.continuousResolventSet A := by
    simpa only [Complex.coe_algebraMap] using
      (LinearPMap.mem_continuousResolventSet_restrictScalars_iff (A := A) (mu := σ)).mp
        (hA_m.mem_continuousResolventSet hz)
  have hstep : ∀ n : ℕ, ∀ t : ℝ, |t| ≤ (n : ℝ) * (σ / 2) →
      ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet A := by
    intro n; induction n with
    | zero =>
      intro t ht; have ht0 : t = 0 := abs_nonpos_iff.mp (by simpa using ht)
      rw [ht0, Complex.ofReal_zero, zero_mul, add_zero]; exact hσ_mem
    | succ n ih =>
      intro t ht
      by_cases hle : |t| ≤ (n : ℝ) * (σ / 2)
      · exact ih t hle
      · push Not at hle
        set t' : ℝ := if σ / 2 < t then t - σ / 2 else if t < -(σ / 2) then t + σ / 2 else 0
        have hnn : 0 ≤ (n : ℝ) * (σ / 2) := by positivity
        have ht'_le : |t'| ≤ (n : ℝ) * (σ / 2) := by
          push_cast at ht
          have hadd : ((n : ℝ) + 1) * (σ / 2) = (n : ℝ) * (σ / 2) + σ / 2 := by ring
          dsimp only [t']; split_ifs with h1 h2
          · rw [abs_of_pos (by linarith)]; rw [abs_of_pos (by linarith)] at ht; linarith
          · rw [abs_of_neg (by linarith)]; rw [abs_of_neg (by linarith)] at ht; linarith
          · simpa using hnn
        have hdiff : |t - t'| ≤ σ / 2 := by
          dsimp only [t']; split_ifs with h1 h2
          · rw [show t - (t - σ / 2) = σ / 2 by ring, abs_of_pos (by positivity)]
          · rw [show t - (t + σ / 2) = -(σ / 2) by ring, abs_neg, abs_of_pos (by positivity)]
          · rw [sub_zero, abs_le]; constructor <;> linarith
        set lam : ℂ := (σ : ℂ) + (t' : ℂ) * Complex.I
        set mu : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
        have hlam_mem := ih t' ht'_le
        have hlam_norm : ‖LinearPMap.resolvent A lam‖ ≤ σ⁻¹ :=
          (LinearPMap.isResolventAt_resolvent hlam_mem).norm_le_inv hz
            (by simpa [lam, σ] using hbound lam (by simp [lam, σ, hz]))
        have hq : ‖mu - lam‖ * ‖LinearPMap.resolvent A lam‖ < 1 := by
          have hsub : mu - lam = ((t - t' : ℝ) : ℂ) * Complex.I := by
            dsimp only [lam, mu]; push_cast; ring
          rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          calc |t - t'| * ‖LinearPMap.resolvent A lam‖ ≤ σ / 2 * σ⁻¹ :=
                mul_le_mul hdiff hlam_norm (norm_nonneg _) (by positivity)
            _ = 1 / 2 := by field_simp [hz.ne']
            _ < 1 := by norm_num
        exact TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hlam_mem hq
  obtain ⟨n, hn⟩ := exists_nat_gt (|z.im| / (σ / 2))
  rw [← Complex.re_add_im z]
  exact hstep n z.im (by linarith [(div_lt_iff₀ (show 0 < σ / 2 by positivity)).mp hn])

private noncomputable def dampedSigma0 (c₀ C : ℝ) : ℝ :=
  min 1 (min (c₀ / 8) (min (C / 16) (c₀ * C / 8)))

private noncomputable def dampedResBoundG (c₀ M_B C : ℝ) : ℝ :=
  Real.sqrt (32 * C⁻¹ ^ 2 +
    8 * (8 * C⁻¹ ^ 2 * (1 + Real.sqrt M_B) ^ 2 + 2 * c₀⁻¹ ^ 2 * M_B + c₀⁻¹) ^ 2)

private noncomputable def dampedResBoundF (c₀ M_B C : ℝ) : ℝ :=
  let K₀' := dampedResBoundG c₀ (9 * M_B) C
  Real.sqrt (2 * (1 + 4 * c₀⁻¹ ^ 2 + c₀⁻¹ ^ 2 * M_B ^ 2) * K₀' ^ 2 + 2 * c₀⁻¹ * K₀' + K₀' ^ 2)

private noncomputable def dampedResBound (c₀ M_B C : ℝ) : ℝ :=
  2 * (dampedResBoundF c₀ M_B C + dampedResBoundG c₀ M_B C)

section QuantitativeBounds

variable {j : V →L[ℂ] H} (hj : Function.Injective j)
  {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
  (hL_surj : Function.Surjective L) {B : H →L[ℂ] H} {M_B c₀ C : ℝ}
  (hB_acc : ∀ v : H, 0 ≤ (⟪v, B v⟫_ℂ).re)
  (hM_B : 0 ≤ M_B) (hB_dom : ∀ v : H, ‖B v‖ ^ 2 ≤ M_B * (⟪v, B v⟫_ℂ).re)
  (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
  (hC : 0 < C) (hobs : ∀ (ω : ℝ) (u : L.domain),
    C * ‖(u : V)‖ ≤ ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
      |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re)
include hL_symm hL_surj hB_acc hM_B hB_dom hc₀ hcoerc hC hobs

private lemma resolvent_apply_zero_snd_le {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_le : σ ≤ dampedSigma0 c₀ C) (ω : ℝ) (g : H) :
    ‖LinearPMap.resolvent (dampedWaveGenerator hj L B)
        ((σ : ℂ) + (ω : ℂ) * Complex.I) (WithLp.toLp 2 (0, g))‖ ≤
      dampedResBoundG c₀ M_B C * ‖g‖ := by
  set z : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
  have hz_mem := mem_resolventSet_dampedWave_of_re_pos hj hL_symm hL_surj hB_acc
    (z := z) (by simp [z, hσ_pos])
  set U : (dampedWaveGenerator hj L B).domain :=
    ⟨(dampedWaveGenerator hj L B).resolvent z (WithLp.toLp 2 (0, g)),
      LinearPMap.resolvent_mem_domain hz_mem _⟩
  have hEq : z • (U : WithLp 2 (V × H)) - dampedWaveGenerator hj L B U = WithLp.toLp 2 (0, g) :=
    LinearPMap.smul_sub_apply_resolvent hz_mem _
  obtain ⟨u, v, hU_eq, hEq1, hEq2⟩ := dampedWave_resolvent_eq_components hj L B hEq
  have hjv_eq : j v = z • j (u : V) := by rw [(sub_eq_zero.mp hEq1).symm, map_smul]
  set uN : ℝ := ‖(U : WithLp 2 (V × H))‖
  set gN : ℝ := ‖g‖
  have hnorm_U_sq : uN ^ 2 = ‖(u : V)‖ ^ 2 + ‖j v‖ ^ 2 := by
    dsimp only [uN]; rw [hU_eq, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hu_le_U : ‖(u : V)‖ ≤ uN := by dsimp only [uN]; rw [hU_eq]; exact withLp_fst_le _ _
  have hjv_le_U : ‖j v‖ ≤ uN := by dsimp only [uN]; rw [hU_eq]; exact withLp_snd_le _ _
  have hju_le : ‖j (u : V)‖ ≤ c₀⁻¹ * ‖(u : V)‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hc₀]; exact hcoerc (u : V)
  have hju_U : ‖j (u : V)‖ ≤ c₀⁻¹ * uN :=
    hju_le.trans (mul_le_mul_of_nonneg_left hu_le_U (by positivity))
  have hdamp_le : (⟪j v, B (j v)⟫_ℂ).re ≤ uN * gN := by
    have h1 := congrArg (fun W ↦ (⟪(U : WithLp 2 (V × H)), W⟫_ℂ).re) hEq
    rw [inner_sub_right, inner_smul_right, inner_self_eq_ofReal_norm_sq, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      ← inner_conj_symm (U : WithLp 2 (V × H)) _, Complex.conj_re,
      re_inner_dampedWaveGenerator_self hj hL_symm B U, hU_eq, WithLp.prod_inner_apply] at h1
    simp only [inner_zero_right, zero_add, sub_neg_eq_add, z, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
      add_zero] at h1
    have h2 := (re_inner_le_mul (j v) g).trans (mul_le_mul_of_nonneg_right hjv_le_U (norm_nonneg g))
    linarith [show 0 ≤ σ * ‖WithLp.toLp 2 ((u : V), j v)‖ ^ 2 by positivity]
  let rt : ℝ := Real.sqrt (uN * gN)
  have hrt_sq : rt ^ 2 = uN * gN := Real.sq_sqrt (by positivity)
  have hB_le : ‖B (j v)‖ ≤ Real.sqrt M_B * rt := by
    rw [show Real.sqrt M_B * rt = Real.sqrt (M_B * (uN * gN)) from (Real.sqrt_mul hM_B _).symm]
    exact le_sqrt_of_sq_le (norm_nonneg _)
      ((hB_dom (j v)).trans (mul_le_mul_of_nonneg_left hdamp_le hM_B))
  have hω_damp : |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re ≤ rt := by
    have hrel : (⟪j v, B (j v)⟫_ℂ).re = (σ ^ 2 + ω ^ 2) * (⟪j (u : V), B (j (u : V))⟫_ℂ).re := by
      rw [hjv_eq, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
        mul_comm (starRingEnd ℂ z) z, Complex.mul_conj, Complex.normSq_apply,
        show z.re = σ by simp [z], show z.im = ω by simp [z], ← sq, ← sq, Complex.re_ofReal_mul]
    exact le_sqrt_of_sq_le (by positivity) <| by
      rw [mul_pow, sq_abs, Real.sq_sqrt (hB_acc _)]; nlinarith [sq_nonneg σ, hB_acc (j (u : V))]
  have hLu_norm : ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ ≤
      gN + ‖B (j v)‖ + 2 * σ * ‖j v‖ + σ ^ 2 * ‖j (u : V)‖ := by
    have hz2 : z * z = -((ω ^ 2 : ℝ) : ℂ) + (2 * (σ : ℂ)) * z - ((σ ^ 2 : ℝ) : ℂ) := by
      dsimp only [z]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have h1 : z • j v = -((ω ^ 2 : ℝ) : ℂ) • j (u : V) +
        (2 * σ : ℝ) • j v - (σ ^ 2 : ℝ) • j (u : V) := by
      rw [hjv_eq, smul_smul, hz2, sub_smul, add_smul, neg_smul, mul_smul,
        ← Complex.coe_smul (2 * σ), ← Complex.coe_smul (σ ^ 2)]; push_cast; rfl
    rw [show L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V) =
      g - B (j v) - (2 * σ : ℝ) • j v + (σ ^ 2 : ℝ) • j (u : V) by rw [← hEq2, h1, neg_smul]; abel]
    calc ‖g - B (j v) - (2 * σ : ℝ) • j v + (σ ^ 2 : ℝ) • j (u : V)‖
        ≤ ‖g - B (j v) - (2 * σ : ℝ) • j v‖ + ‖(σ ^ 2 : ℝ) • j (u : V)‖ := norm_add_le _ _
      _ ≤ ‖g - B (j v)‖ + ‖(2 * σ : ℝ) • j v‖ + ‖(σ ^ 2 : ℝ) • j (u : V)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ gN + ‖B (j v)‖ + ‖(2 * σ : ℝ) • j v‖ + ‖(σ ^ 2 : ℝ) • j (u : V)‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ = gN + ‖B (j v)‖ + 2 * σ * ‖j v‖ + σ ^ 2 * ‖j (u : V)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (sq_nonneg _)]
  have hσ_1 : σ ≤ 1 := hσ_le.trans (min_le_left _ _)
  have hσ_c : σ ≤ c₀ / 8 := hσ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_C : σ ≤ C / 16 :=
    hσ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_cC : σ ≤ c₀ * C / 8 :=
    hσ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h2σ_c : 2 * σ * c₀⁻¹ ≤ 1 / 4 := (mul_inv_le_iff₀ hc₀).mpr (by linarith)
  have hσ_sum : 2 * σ + σ ^ 2 * c₀⁻¹ ≤ C / 4 := by
    have : σ ^ 2 ≤ σ := by nlinarith
    have : σ ^ 2 * c₀⁻¹ ≤ C / 8 := (mul_inv_le_iff₀ hc₀).mpr (by linarith)
    linarith
  have hu_bound : ‖(u : V)‖ ≤ C⁻¹ * gN + C⁻¹ * (1 + Real.sqrt M_B) * rt + (1 / 4) * uN := by
    have h2 : 2 * σ * ‖j v‖ + σ ^ 2 * ‖j (u : V)‖ ≤ (C / 4) * uN := calc
      2 * σ * ‖j v‖ + σ ^ 2 * ‖j (u : V)‖ ≤ 2 * σ * uN + σ ^ 2 * (c₀⁻¹ * uN) := by gcongr
      _ = (2 * σ + σ ^ 2 * c₀⁻¹) * uN := by ring
      _ ≤ (C / 4) * uN := mul_le_mul_of_nonneg_right hσ_sum (norm_nonneg _)
    have h3 : C * ‖(u : V)‖ ≤ gN + (1 + Real.sqrt M_B) * rt + (C / 4) * uN := by linarith [hobs ω u]
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hC.le)
    rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at h4
    have h5 : C⁻¹ * (gN + (1 + Real.sqrt M_B) * rt + (C / 4) * uN) =
        C⁻¹ * gN + C⁻¹ * (1 + Real.sqrt M_B) * rt + (1 / 4) * uN := by
      calc C⁻¹ * (gN + (1 + Real.sqrt M_B) * rt + (C / 4) * uN)
          = C⁻¹ * gN + C⁻¹ * (1 + Real.sqrt M_B) * rt + (C⁻¹ * C) * ((1 / 4) * uN) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hC.ne', one_mul]
    linarith
  have hequip : ‖j v‖ ^ 2 ≤ ‖(u : V)‖ ^ 2 +
      2 * σ * c₀⁻¹ * uN ^ 2 + c₀⁻¹ * uN * ‖B (j v)‖ + c₀⁻¹ * uN * gN := by
    have h1 := congrArg (fun w : H ↦ (⟪j (u : V), w⟫_ℂ).re) hEq2
    rw [inner_add_right, inner_add_right, hL_symm u (u : V), Complex.add_re, Complex.add_re,
      re_inner_self_eq_norm_sq] at h1
    have hcross : (⟪j (u : V), z • j v⟫_ℂ).re = 2 * σ * (⟪j (u : V), j v⟫_ℂ).re - ‖j v‖ ^ 2 := by
      simpa using re_inner_smul_add_eq (E := H) (z := z) (by simp [z])
        (x := j (u : V)) (y := j v) (r := 0) (by rw [add_zero, hjv_eq])
    have h2 : (⟪j (u : V), j v⟫_ℂ).re ≤ c₀⁻¹ * uN ^ 2 :=
      ((re_inner_le_mul _ _).trans
        (mul_le_mul hju_U hjv_le_U (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have h3 : (⟪j (u : V), B (j v)⟫_ℂ).re ≤ c₀⁻¹ * uN * ‖B (j v)‖ :=
      (re_inner_le_mul _ _).trans (mul_le_mul_of_nonneg_right hju_U (norm_nonneg _))
    have h4 : -(⟪j (u : V), g⟫_ℂ).re ≤ c₀⁻¹ * uN * gN :=
      (neg_re_inner_le_mul _ _).trans (mul_le_mul_of_nonneg_right hju_U (norm_nonneg _))
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * σ by positivity)
    linarith
  have hu_sq : 2 * ‖(u : V)‖ ^ 2 ≤
      8 * C⁻¹ ^ 2 * gN ^ 2 + 8 * C⁻¹ ^ 2 * (1 + Real.sqrt M_B) ^ 2 * (uN * gN) +
        (1 / 4) * uN ^ 2 := by
    set p1 : ℝ := C⁻¹ * gN; set p2 : ℝ := C⁻¹ * (1 + Real.sqrt M_B) * rt
    have h1 : ‖(u : V)‖ ^ 2 ≤ (p1 + p2 + (1 / 4) * uN) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu_bound 2
    have h2 : (p1 + p2 + (1 / 4) * uN) ^ 2 ≤ 4 * p1 ^ 2 + 4 * p2 ^ 2 + (1 / 8) * uN ^ 2 := by
      have ha : 0 ≤ (p1 + p2 - (1 / 4) * uN) ^ 2 := sq_nonneg _
      have hb : 0 ≤ (p1 - p2) ^ 2 := sq_nonneg _; linarith
    have h3 : p2 ^ 2 = C⁻¹ ^ 2 * (1 + Real.sqrt M_B) ^ 2 * (uN * gN) := by
      rw [show p2 = C⁻¹ * (1 + Real.sqrt M_B) * rt from rfl, mul_pow, mul_pow, hrt_sq]
    have h4 : p1 ^ 2 = C⁻¹ ^ 2 * gN ^ 2 := mul_pow C⁻¹ gN 2
    linarith
  have hyoung1 : c₀⁻¹ * uN * ‖B (j v)‖ ≤ (1 / 8) * uN ^ 2 + 2 * c₀⁻¹ ^ 2 * M_B * (uN * gN) := by
    have h1 := (mul_le_mul_of_nonneg_left hB_le (show 0 ≤ c₀⁻¹ * uN by positivity)).trans_eq
      (show c₀⁻¹ * uN * (Real.sqrt M_B * rt) = uN * (c₀⁻¹ * Real.sqrt M_B * rt) by ring)
    have h2 := (young_eighth uN (c₀⁻¹ * Real.sqrt M_B * rt)).trans_eq
      (show (1 / 8) * uN ^ 2 + 2 * (c₀⁻¹ * Real.sqrt M_B * rt) ^ 2 =
          (1 / 8) * uN ^ 2 + 2 * c₀⁻¹ ^ 2 * M_B * (uN * gN) by
        rw [mul_pow, mul_pow, Real.sq_sqrt hM_B, hrt_sq]; ring)
    exact h1.trans h2
  let α : ℝ := 8 * C⁻¹ ^ 2 * (1 + Real.sqrt M_B) ^ 2 + 2 * c₀⁻¹ ^ 2 * M_B + c₀⁻¹
  have hmain : (3 / 8) * uN ^ 2 ≤ 8 * C⁻¹ ^ 2 * gN ^ 2 + α * (uN * gN) := by
    have hterm := mul_le_mul_of_nonneg_right h2σ_c (sq_nonneg uN)
    have hα : α * (uN * gN) = 8 * C⁻¹ ^ 2 * (1 + Real.sqrt M_B) ^ 2 * (uN * gN) +
        2 * c₀⁻¹ ^ 2 * M_B * (uN * gN) + c₀⁻¹ * uN * gN := by dsimp only [α]; ring
    linarith
  have hyoung2 : α * (uN * gN) ≤ (1 / 8) * uN ^ 2 + 2 * α ^ 2 * gN ^ 2 :=
    (show α * (uN * gN) = uN * (α * gN) by ring) ▸
      (young_eighth uN (α * gN)).trans_eq (by ring)
  have hU_sq : uN ^ 2 ≤ (dampedResBoundG c₀ M_B C * gN) ^ 2 := by
    rw [mul_pow, dampedResBoundG, Real.sq_sqrt (by positivity)]
    change uN ^ 2 ≤ (32 * C⁻¹ ^ 2 + 8 * α ^ 2) * gN ^ 2
    have hdistr : (32 * C⁻¹ ^ 2 + 8 * α ^ 2) * gN ^ 2 =
        32 * C⁻¹ ^ 2 * gN ^ 2 + 8 * α ^ 2 * gN ^ 2 := by ring
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hU_sq

private lemma resolvent_apply_zero_fst_le {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_le : σ ≤ dampedSigma0 c₀ C) (ω : ℝ) (f : V) :
    ‖LinearPMap.resolvent (dampedWaveGenerator hj L B)
        ((σ : ℂ) + (ω : ℂ) * Complex.I) (WithLp.toLp 2 (f, 0))‖ ≤
      dampedResBoundF c₀ M_B C * ‖f‖ := by
  let B' : H →L[ℂ] H := ContinuousLinearMap.adjoint B
  set z : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
  set z' : ℂ := (σ : ℂ) + ((-ω : ℝ) : ℂ) * Complex.I
  have hB'_acc : ∀ v : H, 0 ≤ (⟪v, B' v⟫_ℂ).re := fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.conj_re]; exact hB_acc v
  have hB'_dom := norm_adjoint_sq_le_of_norm_sq_le hM_B hB_acc hB_dom
  have hobs' : ∀ (ω' : ℝ) (u : L.domain),
      C * ‖(u : V)‖ ≤ ‖L u - ((ω' ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
        |ω'| * Real.sqrt (⟪j (u : V), B' (j (u : V))⟫_ℂ).re := fun ω' u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.conj_re]
    exact hobs ω' u
  have hz_mem := mem_resolventSet_dampedWave_of_re_pos hj hL_symm hL_surj hB_acc
    (z := z) (by simp [z, hσ_pos])
  have hz'_mem := mem_resolventSet_dampedWave_of_re_pos hj hL_symm hL_surj hB'_acc
    (z := z') (by simp [z', hσ_pos])
  set U : (dampedWaveGenerator hj L B).domain :=
    ⟨(dampedWaveGenerator hj L B).resolvent z (WithLp.toLp 2 (f, 0)),
      LinearPMap.resolvent_mem_domain hz_mem _⟩
  have hEq : z • (U : WithLp 2 (V × H)) - dampedWaveGenerator hj L B U = WithLp.toLp 2 (f, 0) :=
    LinearPMap.smul_sub_apply_resolvent hz_mem _
  obtain ⟨u, v, hU_eq, hU1, hU2⟩ := dampedWave_resolvent_eq_components hj L B hEq
  let K₀' : ℝ := dampedResBoundG c₀ (9 * M_B) C
  have hK₀'_nn : 0 ≤ K₀' := Real.sqrt_nonneg _
  have hjv_bound : ‖j v‖ ≤ K₀' * ‖f‖ := by
    by_cases hjv0 : j v = 0
    · rw [hjv0, norm_zero]; positivity
    · set W' : (dampedWaveGenerator hj L B').domain :=
        ⟨(dampedWaveGenerator hj L B').resolvent z' (WithLp.toLp 2 (0, j v)),
          LinearPMap.resolvent_mem_domain hz'_mem _⟩
      have hEq' : z' • (W' : WithLp 2 (V × H)) - dampedWaveGenerator hj L B' W' =
          WithLp.toLp 2 (0, j v) := LinearPMap.smul_sub_apply_resolvent hz'_mem _
      obtain ⟨w, q, hW'_eq, hW'1, hW'2⟩ := dampedWave_resolvent_eq_components hj L B' hEq'
      have hw_le : ‖(w : V)‖ ≤ K₀' * ‖j v‖ := by
        have h1 : ‖(w : V)‖ ≤ ‖(W' : WithLp 2 (V × H))‖ := by rw [hW'_eq]; exact withLp_fst_le _ _
        exact h1.trans (resolvent_apply_zero_snd_le hj hL_symm hL_surj hB'_acc (by positivity)
          hB'_dom hc₀ hcoerc hC hobs' hσ_pos hσ_le (-ω) (j v))
      have hpair : -⟪j v, j v⟫_ℂ = ⟪f, (w : V)⟫_ℂ := by
        have hz_conj : starRingEnd ℂ z = z' := by apply Complex.ext <;> simp [z, z']
        have hLHS : ⟪j v, j v⟫_ℂ = ⟪j v, z' • j q⟫_ℂ + ⟪v, (w : V)⟫_ℂ + ⟪B (j v), j q⟫_ℂ := by
          have := congrArg (fun x : H ↦ ⟪j v, x⟫_ℂ) hW'2.symm
          rw [inner_add_right, inner_add_right, hL_symm w v] at this
          rwa [show ⟪j v, B' (j q)⟫_ℂ = ⟪B (j v), j q⟫_ℂ from
            ContinuousLinearMap.adjoint_inner_right B (j v) (j q)] at this
        have hU2_inner : ⟪z • j v, j q⟫_ℂ + ⟪(u : V), q⟫_ℂ + ⟪B (j v), j q⟫_ℂ = 0 := by
          have h0 := congrArg (fun x : H ↦ ⟪x, j q⟫_ℂ) hU2
          have hLuw : ⟪L u, j q⟫_ℂ = ⟪(u : V), q⟫_ℂ := by
            rw [← inner_conj_symm, hL_symm u q, inner_conj_symm]
          simpa only [inner_add_left, inner_zero_left, hLuw] using h0
        have hcross1 : ⟪j v, z' • j q⟫_ℂ = ⟪z • j v, j q⟫_ℂ := by
          rw [inner_smul_right, inner_smul_left, hz_conj]
        have hcross2 : ⟪z • (u : V), (w : V)⟫_ℂ = ⟪(u : V), q⟫_ℂ := by
          rw [(sub_eq_zero.mp hW'1).symm, inner_smul_right, inner_smul_left, hz_conj]
        rw [hLHS, ← hU1, inner_sub_left, hcross1, hcross2]; linear_combination -hU2_inner
      have h1 : ‖-⟪j v, j v⟫_ℂ‖ = ‖j v‖ ^ 2 := by
        rw [norm_neg, inner_self_eq_ofReal_norm_sq, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]
      have hsq : ‖j v‖ ^ 2 ≤ K₀' * ‖f‖ * ‖j v‖ := calc
        ‖j v‖ ^ 2 = ‖⟪f, (w : V)⟫_ℂ‖ := by rw [← h1, hpair]
        _ ≤ ‖f‖ * ‖(w : V)‖ := norm_inner_le_norm f (w : V)
        _ ≤ ‖f‖ * (K₀' * ‖j v‖) := mul_le_mul_of_nonneg_left hw_le (norm_nonneg f)
        _ = K₀' * ‖f‖ * ‖j v‖ := by ring
      nlinarith [norm_pos_iff.mpr hjv0]
  have hju_le : ‖j (u : V)‖ ≤ c₀⁻¹ * ‖(u : V)‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hc₀]; exact hcoerc (u : V)
  have hjf_le : ‖j f‖ ≤ c₀⁻¹ * ‖f‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hc₀]; exact hcoerc f
  have hσ_1 : σ ≤ 1 := hσ_le.trans (min_le_left _ _)
  have hjv_sq : ‖j v‖ ^ 2 ≤ K₀' ^ 2 * ‖f‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hjv_bound 2
  have hu_sq : ‖(u : V)‖ ^ 2 ≤
      (2 * (1 + 4 * c₀⁻¹ ^ 2 + c₀⁻¹ ^ 2 * M_B ^ 2) * K₀' ^ 2 + 2 * c₀⁻¹ * K₀') * ‖f‖ ^ 2 := by
    have h1 := congrArg (fun w : H ↦ (⟪j (u : V), w⟫_ℂ).re) hU2
    rw [inner_add_right, inner_add_right, hL_symm u (u : V), inner_zero_right, Complex.zero_re,
      Complex.add_re, Complex.add_re, re_inner_self_eq_norm_sq] at h1
    have hcross : (⟪j (u : V), z • j v⟫_ℂ).re =
        2 * σ * (⟪j (u : V), j v⟫_ℂ).re - ‖j v‖ ^ 2 - (⟪j f, j v⟫_ℂ).re :=
      re_inner_smul_add_eq (E := H) (z := z) (by simp [z]) (x := j (u : V)) (y := j v) (r := j f)
        (by have := congrArg j hU1; rw [map_sub, map_smul] at this; exact eq_add_of_sub_eq' this)
    have ht1 : -(2 * σ * (⟪j (u : V), j v⟫_ℂ).re) ≤ 2 * c₀⁻¹ * ‖(u : V)‖ * ‖j v‖ := by
      have hle' := (neg_re_inner_le_mul (j (u : V)) (j v)).trans
        (mul_le_mul_of_nonneg_right hju_le (norm_nonneg _))
      calc -(2 * σ * (⟪j (u : V), j v⟫_ℂ).re) = 2 * σ * (-(⟪j (u : V), j v⟫_ℂ).re) := by ring
        _ ≤ 2 * σ * (c₀⁻¹ * ‖(u : V)‖ * ‖j v‖) := mul_le_mul_of_nonneg_left hle' (by positivity)
        _ ≤ 2 * 1 * (c₀⁻¹ * ‖(u : V)‖ * ‖j v‖) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * c₀⁻¹ * ‖(u : V)‖ * ‖j v‖ := by ring
    have ht2 : (⟪j f, j v⟫_ℂ).re ≤ c₀⁻¹ * K₀' * ‖f‖ ^ 2 := calc
      (⟪j f, j v⟫_ℂ).re ≤ c₀⁻¹ * ‖f‖ * ‖j v‖ :=
        (re_inner_le_mul _ _).trans (mul_le_mul_of_nonneg_right hjf_le (norm_nonneg _))
      _ ≤ c₀⁻¹ * ‖f‖ * (K₀' * ‖f‖) := mul_le_mul_of_nonneg_left hjv_bound (by positivity)
      _ = c₀⁻¹ * K₀' * ‖f‖ ^ 2 := by ring
    have ht3 : -(⟪j (u : V), B (j v)⟫_ℂ).re ≤ c₀⁻¹ * M_B * ‖(u : V)‖ * ‖j v‖ := calc
      -(⟪j (u : V), B (j v)⟫_ℂ).re ≤ (c₀⁻¹ * ‖(u : V)‖) * (M_B * ‖j v‖) :=
        (neg_re_inner_le_mul _ _).trans (mul_le_mul hju_le
          (norm_apply_le_of_norm_sq_le hM_B hB_dom (j v)) (norm_nonneg _) (by positivity))
      _ = c₀⁻¹ * M_B * ‖(u : V)‖ * ‖j v‖ := by ring
    have hy1 : 2 * c₀⁻¹ * ‖(u : V)‖ * ‖j v‖ ≤
        (1 / 4) * ‖(u : V)‖ ^ 2 + 4 * c₀⁻¹ ^ 2 * ‖j v‖ ^ 2 :=
      (show 2 * c₀⁻¹ * ‖(u : V)‖ * ‖j v‖ = ‖(u : V)‖ * (2 * c₀⁻¹ * ‖j v‖) by ring) ▸
        (young_quarter ‖(u : V)‖ (2 * c₀⁻¹ * ‖j v‖)).trans_eq (by ring)
    have hy2 : c₀⁻¹ * M_B * ‖(u : V)‖ * ‖j v‖ ≤
        (1 / 4) * ‖(u : V)‖ ^ 2 + c₀⁻¹ ^ 2 * M_B ^ 2 * ‖j v‖ ^ 2 :=
      (show c₀⁻¹ * M_B * ‖(u : V)‖ * ‖j v‖ = ‖(u : V)‖ * (c₀⁻¹ * M_B * ‖j v‖) by ring) ▸
        (young_quarter ‖(u : V)‖ (c₀⁻¹ * M_B * ‖j v‖)).trans_eq (by ring)
    have hjv_mul := mul_le_mul_of_nonneg_left hjv_sq
      (show 0 ≤ 1 + 4 * c₀⁻¹ ^ 2 + c₀⁻¹ ^ 2 * M_B ^ 2 by positivity)
    have hdistr1 : (1 + 4 * c₀⁻¹ ^ 2 + c₀⁻¹ ^ 2 * M_B ^ 2) * ‖j v‖ ^ 2 =
        ‖j v‖ ^ 2 + 4 * c₀⁻¹ ^ 2 * ‖j v‖ ^ 2 + c₀⁻¹ ^ 2 * M_B ^ 2 * ‖j v‖ ^ 2 := by ring
    have hdistr2 : (2 * (1 + 4 * c₀⁻¹ ^ 2 + c₀⁻¹ ^ 2 * M_B ^ 2) * K₀' ^ 2 + 2 * c₀⁻¹ * K₀') *
        ‖f‖ ^ 2 = 2 * ((1 + 4 * c₀⁻¹ ^ 2 + c₀⁻¹ ^ 2 * M_B ^ 2) * (K₀' ^ 2 * ‖f‖ ^ 2)) +
          2 * (c₀⁻¹ * K₀' * ‖f‖ ^ 2) := by ring
    linarith
  have hrad_nn : 0 ≤ 2 * (1 + 4 * c₀⁻¹ ^ 2 + c₀⁻¹ ^ 2 * M_B ^ 2) * K₀' ^ 2 +
      2 * c₀⁻¹ * K₀' + K₀' ^ 2 := by positivity
  have hU_sq : ‖(U : WithLp 2 (V × H))‖ ^ 2 ≤ (dampedResBoundF c₀ M_B C * ‖f‖) ^ 2 := by
    rw [hU_eq, WithLp.prod_norm_sq_eq_of_L2, mul_pow]
    change ‖(u : V)‖ ^ 2 + ‖j v‖ ^ 2 ≤ (dampedResBoundF c₀ M_B C) ^ 2 * ‖f‖ ^ 2
    rw [dampedResBoundF, Real.sq_sqrt hrad_nn]
    have hdistr : (2 * (1 + 4 * c₀⁻¹ ^ 2 + c₀⁻¹ ^ 2 * M_B ^ 2) * K₀' ^ 2 +
        2 * c₀⁻¹ * K₀' + K₀' ^ 2) * ‖f‖ ^ 2 =
        (2 * (1 + 4 * c₀⁻¹ ^ 2 + c₀⁻¹ ^ 2 * M_B ^ 2) * K₀' ^ 2 + 2 * c₀⁻¹ * K₀') * ‖f‖ ^ 2 +
          K₀' ^ 2 * ‖f‖ ^ 2 := by ring
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)) hU_sq

private lemma resolvent_bounded_imag_quantitative (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet (dampedWaveGenerator hj L B) ∧
      ‖LinearPMap.resolvent (dampedWaveGenerator hj L B) ((ω : ℂ) * Complex.I)‖ ≤
        dampedResBound c₀ M_B C := by
  set A := dampedWaveGenerator hj L B
  let K_half : ℝ := dampedResBoundF c₀ M_B C + dampedResBoundG c₀ M_B C
  have hK_half_nn : 0 ≤ K_half := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let σ : ℝ := min (dampedSigma0 c₀ C) (1 / (2 * (K_half + 1)))
  have hσ_pos : 0 < σ := lt_min (by dsimp only [dampedSigma0]; positivity) (by positivity)
  have hσ_le : σ ≤ dampedSigma0 c₀ C := min_le_left _ _
  set lam : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
  set mu : ℂ := (ω : ℂ) * Complex.I
  have hlam_mem := mem_resolventSet_dampedWave_of_re_pos hj hL_symm hL_surj hB_acc
    (z := lam) (by simp [lam, hσ_pos])
  have hRlam_le : ‖LinearPMap.resolvent A lam‖ ≤ K_half := by
    refine ContinuousLinearMap.opNorm_le_bound _ hK_half_nn fun F ↦ ?_
    set f : V := (WithLp.ofLp F).1; set g : H := (WithLp.ofLp F).2
    have hF_split : F = WithLp.toLp 2 (f, 0) + WithLp.toLp 2 (0, g) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [f]) (by simp [g]))
    have hf_le : ‖f‖ ≤ ‖F‖ := by simpa only [WithLp.toLp_ofLp] using withLp_fst_le f g
    have hg_le : ‖g‖ ≤ ‖F‖ := by simpa only [WithLp.toLp_ofLp] using withLp_snd_le f g
    calc ‖A.resolvent lam F‖
        ≤ ‖A.resolvent lam (WithLp.toLp 2 (f, 0))‖ + ‖A.resolvent lam (WithLp.toLp 2 (0, g))‖ := by
          conv_lhs => rw [hF_split, map_add]
          exact norm_add_le _ _
      _ ≤ dampedResBoundF c₀ M_B C * ‖f‖ + dampedResBoundG c₀ M_B C * ‖g‖ :=
          add_le_add
            (resolvent_apply_zero_fst_le hj hL_symm hL_surj hB_acc hM_B hB_dom hc₀ hcoerc hC hobs
              hσ_pos hσ_le ω f)
            (resolvent_apply_zero_snd_le hj hL_symm hL_surj hB_acc hM_B hB_dom hc₀ hcoerc hC hobs
              hσ_pos hσ_le ω g)
      _ ≤ dampedResBoundF c₀ M_B C * ‖F‖ + dampedResBoundG c₀ M_B C * ‖F‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hf_le (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left hg_le (Real.sqrt_nonneg _))
      _ = K_half * ‖F‖ := by dsimp only [K_half]; ring
  have hq_le : ‖mu - lam‖ * ‖LinearPMap.resolvent A lam‖ ≤ 1 / 2 := by
    rw [show mu - lam = -(σ : ℂ) by dsimp only [mu, lam]; ring, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hσ_pos.le]
    calc σ * ‖LinearPMap.resolvent A lam‖
        ≤ (1 / (2 * (K_half + 1))) * (K_half + 1) :=
          mul_le_mul (min_le_right _ _) (hRlam_le.trans (by linarith)) (norm_nonneg _)
            (by positivity)
      _ = 1 / 2 := by field_simp [show K_half + 1 ≠ 0 by positivity]
  have hq_lt : ‖mu - lam‖ * ‖LinearPMap.resolvent A lam‖ < 1 := hq_le.trans_lt (by norm_num)
  refine ⟨TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hlam_mem hq_lt, ?_⟩
  have hneu := LinearPMap.norm_resolvent_sub_sum_le (A := A) hlam_mem hq_lt 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at hneu
  calc ‖LinearPMap.resolvent A mu‖
      ≤ ‖LinearPMap.resolvent A lam‖ / (1 - ‖mu - lam‖ * ‖LinearPMap.resolvent A lam‖) := hneu
    _ ≤ K_half / (1 / 2) := div_le_div₀ hK_half_nn hRlam_le (by norm_num) (by linarith)
    _ = dampedResBound c₀ M_B C := by dsimp only [dampedResBound, K_half]; ring

end QuantitativeBounds

omit [CompleteSpace V] [CompleteSpace H] in
private lemma observability_of_resolvent_quantitative {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) {B : H →L[ℂ] H} {M_B K : ℝ}
    (hM_B : 0 ≤ M_B) (hB_dom : ∀ v : H, ‖B v‖ ^ 2 ≤ M_B * (⟪v, B v⟫_ℂ).re) (hK : 0 ≤ K)
    (hmem : ∀ ω : ℝ,
      ((ω : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet (dampedWaveGenerator hj L B))
    (hbound : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (dampedWaveGenerator hj L B) ((ω : ℂ) * Complex.I)‖ ≤ K)
    (ω : ℝ) (u : L.domain) :
    (1 / ((K + 1) * (1 + Real.sqrt M_B))) * ‖(u : V)‖ ≤
      ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
        |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re := by
  set z : ℂ := (ω : ℂ) * Complex.I
  set v : V := z • (u : V)
  set U : (dampedWaveGenerator hj L B).domain :=
    ⟨WithLp.toLp 2 ((u : V), j v), toLp_mem_dampedWaveGenerator_domain hj L B u v⟩
  have hleft := LinearPMap.resolvent_smul_sub_apply (hmem ω) U
  have hF_eq : z • (U : WithLp 2 (V × H)) - dampedWaveGenerator hj L B U =
      WithLp.toLp 2 (0, L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V) + z • B (j (u : V))) := by
    rw [dampedWaveGenerator_apply_toLp]
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by change z • (u : V) - v = 0; simp [v]) ?_
    change z • j (z • (u : V)) - (-L u - B (j (z • (u : V)))) =
      L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V) + z • B (j (u : V))
    have hz2 : z * z = -((ω ^ 2 : ℝ) : ℂ) := by
      dsimp only [z]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [map_smul, map_smul, smul_smul, hz2, neg_smul]; abel
  have hu_le_U : ‖(u : V)‖ ≤ ‖(U : WithLp 2 (V × H))‖ := withLp_fst_le (u : V) (j v)
  have hnorm_U : ‖(U : WithLp 2 (V × H))‖ ≤
      K * ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V) + z • B (j (u : V))‖ := by
    rw [← hleft, hF_eq]
    have hnorm_pair : ‖WithLp.toLp 2 ((0 : V),
        L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V) + z • B (j (u : V)))‖ ≤
        ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V) + z • B (j (u : V))‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
        (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hbound ω) hnorm_pair (norm_nonneg _) hK)
  have hB_le : ‖B (j (u : V))‖ ≤ Real.sqrt M_B * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re := by
    rw [← Real.sqrt_mul hM_B]; exact le_sqrt_of_sq_le (norm_nonneg _) (hB_dom (j (u : V)))
  have hF_le : ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V) + z • B (j (u : V))‖ ≤
      (1 + Real.sqrt M_B) * (‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
        |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re) := by
    have hnorm_z : ‖z‖ = |ω| := by
      dsimp only [z]; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V) + z • B (j (u : V))‖
        ≤ ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ + |ω| * ‖B (j (u : V))‖ := by
          rw [← hnorm_z, ← norm_smul]; exact norm_add_le _ _
      _ ≤ ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
            |ω| * (Real.sqrt M_B * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re) := by gcongr
      _ ≤ (1 + Real.sqrt M_B) * (‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
            |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re) := by
          have h1 : 0 ≤ ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ := norm_nonneg _
          have h2 : 0 ≤ |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re := by positivity
          nlinarith [Real.sqrt_nonneg M_B]
  have hden : 0 < (K + 1) * (1 + Real.sqrt M_B) := by positivity [Real.sqrt_nonneg M_B]
  rw [one_div, inv_mul_le_iff₀ hden]
  calc ‖(u : V)‖ ≤ K * ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V) + z • B (j (u : V))‖ :=
        hu_le_U.trans hnorm_U
    _ ≤ (K + 1) * ((1 + Real.sqrt M_B) * (‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
          |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re)) :=
        mul_le_mul (by linarith) hF_le (norm_nonneg _) (by linarith)
    _ = (K + 1) * (1 + Real.sqrt M_B) * (‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
          |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re) := by ring

section SingleSystem

variable {j : V →L[ℂ] H} (hj : Function.Injective j)
  {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
  (hL_surj : Function.Surjective L) {B : H →L[ℂ] H} {M_B c₀ : ℝ}
  (hB_acc : ∀ v : H, 0 ≤ (⟪v, B v⟫_ℂ).re)
  (hM_B : 0 ≤ M_B) (hB_dom : ∀ v : H, ‖B v‖ ^ 2 ≤ M_B * (⟪v, B v⟫_ℂ).re)
  (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
include hL_symm hL_surj hB_acc hM_B hB_dom hc₀ hcoerc

/-- **Liu's Observability–Resolvent Equivalence (single system)**: under damping domination and
Poincaré coercivity, uniform imaginary-axis resolvent boundedness of `dampedWaveGenerator` is
equivalent to the frequency-domain observability inequality on `L.domain`. -/
theorem resolvent_bounded_imag_iff_observability :
    ((∀ ω : ℝ,
        ((ω : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet (dampedWaveGenerator hj L B)) ∧
        ∃ K : ℝ, ∀ ω : ℝ,
          ‖LinearPMap.resolvent (dampedWaveGenerator hj L B) ((ω : ℂ) * Complex.I)‖ ≤ K) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℝ) (u : L.domain),
        C * ‖(u : V)‖ ≤ ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
          |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re := by
  constructor
  · rintro ⟨hmem, K, hbound⟩
    refine ⟨1 / ((max K 0 + 1) * (1 + Real.sqrt M_B)),
      by positivity [le_max_right K 0, Real.sqrt_nonneg M_B],
      observability_of_resolvent_quantitative hj L hM_B hB_dom (le_max_right K 0)
        hmem (fun ω ↦ (hbound ω).trans (le_max_left K 0))⟩
  · rintro ⟨C, hC, hobs⟩
    have hq := fun ω ↦ resolvent_bounded_imag_quantitative hj hL_symm hL_surj hB_acc hM_B hB_dom
      hc₀ hcoerc hC hobs ω
    exact ⟨fun ω ↦ (hq ω).1, dampedResBound c₀ M_B C, fun ω ↦ (hq ω).2⟩

/-- **Single-system exponential stability characterization (`‖u‖_V` form)**: the damped second-order
contraction semigroup is uniformly exponentially stable if and only if the frequency-domain
observability inequality holds with right-hand side `C * ‖u‖_V`. -/
theorem dampedWaveSemigroup_isUniformlyExponentiallyStable_iff
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    (dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL
        hdensej).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℝ) (u : L.domain),
        C * ‖(u : V)‖ ≤ ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
          |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re := by
  rw [(dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL
        hdensej).isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
      (dampedWaveSemigroup_isComplexLinear hj hL_symm hL_surj hB_acc hdenseL hdensej),
    dampedWaveSemigroup_complexGenerator]
  exact resolvent_bounded_imag_iff_observability hj hL_symm hL_surj hB_acc hM_B hB_dom hc₀ hcoerc

/-- **Single-system exponential stability characterization (`|ω| * ‖j u‖` form)**: the damped
second-order contraction semigroup is uniformly exponentially stable if and only if the
frequency-domain observability inequality holds with right-hand side `C * |ω| * ‖j u‖`. -/
theorem dampedWaveSemigroup_isUniformlyExponentiallyStable_iff_mul_norm
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    (dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL
        hdensej).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℝ) (u : L.domain),
        C * |ω| * ‖j (u : V)‖ ≤ ‖L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)‖ +
          |ω| * Real.sqrt (⟪j (u : V), B (j (u : V))⟫_ℂ).re :=
  (dampedWaveSemigroup_isUniformlyExponentiallyStable_iff hj hL_symm hL_surj hB_acc hM_B hB_dom
      hc₀ hcoerc hdenseL hdensej).trans
    (observability_norm_iff_observability_mul_norm hL_symm B hc₀ hcoerc)

end SingleSystem

end LiuObservability

/-! ### Section 5: Uniform family observability and exponential stability -/

section FamilyLiuObservability

/-- Uniform-family equivalence between the `‖u‖_V` and `|ω| * ‖j u‖_H` observability inequalities
under uniform Poincaré coercivity `c₀ > 0`. -/
theorem family_observability_norm_iff_mul_norm
    {ι : Type*} {V H : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    {j : ∀ i, V i →L[ℂ] H i} {L : ∀ i, V i →ₗ.[ℂ] H i}
    (hL_symm : ∀ i (u : (L i).domain) (w : V i), ⟪j i w, L i u⟫_ℂ = ⟪w, (u : V i)⟫_ℂ)
    (B : ∀ i, H i →L[ℂ] H i) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ i (u : V i), c₀ * ‖j i u‖ ≤ ‖u‖) :
    (∃ C : ℝ, 0 < C ∧ ∀ (i : ι) (ω : ℝ) (u : (L i).domain),
        C * ‖(u : V i)‖ ≤ ‖L i u - ((ω ^ 2 : ℝ) : ℂ) • j i (u : V i)‖ +
          |ω| * Real.sqrt (⟪j i (u : V i), B i (j i (u : V i))⟫_ℂ).re) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (i : ι) (ω : ℝ) (u : (L i).domain),
        C * |ω| * ‖j i (u : V i)‖ ≤ ‖L i u - ((ω ^ 2 : ℝ) : ℂ) • j i (u : V i)‖ +
          |ω| * Real.sqrt (⟪j i (u : V i), B i (j i (u : V i))⟫_ℂ).re :=
  ⟨fun ⟨C, hC, hobs⟩ ↦ ⟨1 / Real.sqrt (C⁻¹ ^ 2 + c₀⁻¹ * C⁻¹), by positivity, fun i ↦
      observability_mul_norm_of_norm_quantitative (hL_symm i) (B i) hc₀ (hcoerc i) hC (hobs i)⟩,
   fun ⟨C', hC', hobs⟩ ↦ ⟨min ((3 / 4) * c₀) (1 / Real.sqrt (C'⁻¹ ^ 2 + 2 / (c₀ * C'))),
      by positivity, fun i ↦
      observability_norm_of_mul_norm_quantitative (hL_symm i) (B i) hc₀ (hcoerc i) hC' (hobs i)⟩⟩

section CompleteFamily

variable {ι : Type*} {V H : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {j : ∀ i, V i →L[ℂ] H i} (hj : ∀ i, Function.Injective (j i))
  {L : ∀ i, V i →ₗ.[ℂ] H i}
  (hL_symm : ∀ i (u : (L i).domain) (w : V i), ⟪j i w, L i u⟫_ℂ = ⟪w, (u : V i)⟫_ℂ)
  (hL_surj : ∀ i, Function.Surjective (L i))
  {B : ∀ i, H i →L[ℂ] H i} {M_B c₀ : ℝ}
  (hB_acc : ∀ i (v : H i), 0 ≤ (⟪v, B i v⟫_ℂ).re)
  (hM_B : 0 ≤ M_B) (hB_dom : ∀ i (v : H i), ‖B i v‖ ^ 2 ≤ M_B * (⟪v, B i v⟫_ℂ).re)
  (hc₀ : 0 < c₀) (hcoerc : ∀ i (u : V i), c₀ * ‖j i u‖ ≤ ‖u‖)
include hL_symm hL_surj hB_acc hM_B hB_dom hc₀ hcoerc

/-- **Uniform-family Liu observability–resolvent equivalence**: for an arbitrary indexed family of
damped second-order systems with uniform damping domination `M_B ≥ 0` and uniform Poincaré
coercivity `c₀ > 0`, uniform imaginary-axis resolvent boundedness is equivalent to the uniform
frequency-domain observability inequality. -/
theorem family_resolvent_bounded_imag_iff_observability :
    ((∀ (i : ι) (ω : ℝ), ((ω : ℂ) * Complex.I) ∈
          LinearPMap.continuousResolventSet (dampedWaveGenerator (hj i) (L i) (B i))) ∧
        ∃ K : ℝ, ∀ (i : ι) (ω : ℝ),
          ‖LinearPMap.resolvent (dampedWaveGenerator (hj i) (L i) (B i))
            ((ω : ℂ) * Complex.I)‖ ≤ K) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (i : ι) (ω : ℝ) (u : (L i).domain),
        C * ‖(u : V i)‖ ≤ ‖L i u - ((ω ^ 2 : ℝ) : ℂ) • j i (u : V i)‖ +
          |ω| * Real.sqrt (⟪j i (u : V i), B i (j i (u : V i))⟫_ℂ).re := by
  constructor
  · rintro ⟨hmem, K, hbound⟩
    refine ⟨1 / ((max K 0 + 1) * (1 + Real.sqrt M_B)),
      by positivity [le_max_right K 0, Real.sqrt_nonneg M_B], fun i ↦
      observability_of_resolvent_quantitative (hj i) (L i) hM_B (hB_dom i)
        (le_max_right K 0) (hmem i) (fun ω ↦ (hbound i ω).trans (le_max_left K 0))⟩
  · rintro ⟨C, hC, hobs⟩
    have hq := fun i ω ↦ resolvent_bounded_imag_quantitative (hj i) (hL_symm i) (hL_surj i)
      (hB_acc i) hM_B (hB_dom i) hc₀ (hcoerc i) hC (hobs i) ω
    exact ⟨fun i ω ↦ (hq i ω).1, dampedResBound c₀ M_B C, fun i ω ↦ (hq i ω).2⟩

/-- **Uniform-family exponential stability characterization (`‖u‖_V` form)**: an indexed family of
damped second-order contraction semigroups with uniform damping domination and Poincaré coercivity
is uniformly exponentially stable if and only if the uniform `‖u‖_V` observability inequality
holds. -/
theorem dampedWaveSemigroup_isUniformlyFamilyExponentiallyStable_iff
    (hdenseL : ∀ i, Dense ((L i).domain : Set (V i))) (hdensej : ∀ i, DenseRange (j i)) :
    IsUniformlyFamilyExponentiallyStable (fun i ↦
        (dampedWaveSemigroup (hj i) (hL_symm i) (hL_surj i) (hB_acc i)
          (hdenseL i) (hdensej i)).toStronglyContinuousSemigroup) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (i : ι) (ω : ℝ) (u : (L i).domain),
        C * ‖(u : V i)‖ ≤ ‖L i u - ((ω ^ 2 : ℝ) : ℂ) • j i (u : V i)‖ +
          |ω| * Real.sqrt (⟪j i (u : V i), B i (j i (u : V i))⟫_ℂ).re := by
  rw [ContractionSemigroup.isUniformlyFamilyExponentiallyStable_iff_resolvent_bounded_imag
      (fun i ↦ dampedWaveSemigroup (hj i) (hL_symm i) (hL_surj i) (hB_acc i)
        (hdenseL i) (hdensej i))
      (fun i ↦ dampedWaveSemigroup_isComplexLinear (hj i) (hL_symm i) (hL_surj i) (hB_acc i)
        (hdenseL i) (hdensej i))]
  simp only [dampedWaveSemigroup_complexGenerator]
  exact family_resolvent_bounded_imag_iff_observability hj hL_symm hL_surj hB_acc hM_B hB_dom
    hc₀ hcoerc

/-- **Uniform-family exponential stability characterization (`|ω| * ‖j u‖` form)**: an indexed
family of damped second-order contraction semigroups with uniform damping domination and Poincaré
coercivity is uniformly exponentially stable if and only if the uniform `|ω| * ‖j u‖` observability
inequality holds. -/
theorem dampedWaveSemigroup_isUniformlyFamilyExponentiallyStable_iff_mul_norm
    (hdenseL : ∀ i, Dense ((L i).domain : Set (V i))) (hdensej : ∀ i, DenseRange (j i)) :
    IsUniformlyFamilyExponentiallyStable (fun i ↦
        (dampedWaveSemigroup (hj i) (hL_symm i) (hL_surj i) (hB_acc i)
          (hdenseL i) (hdensej i)).toStronglyContinuousSemigroup) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (i : ι) (ω : ℝ) (u : (L i).domain),
        C * |ω| * ‖j i (u : V i)‖ ≤ ‖L i u - ((ω ^ 2 : ℝ) : ℂ) • j i (u : V i)‖ +
          |ω| * Real.sqrt (⟪j i (u : V i), B i (j i (u : V i))⟫_ℂ).re :=
  (dampedWaveSemigroup_isUniformlyFamilyExponentiallyStable_iff hj hL_symm hL_surj hB_acc hM_B
      hB_dom hc₀ hcoerc hdenseL hdensej).trans
    (family_observability_norm_iff_mul_norm hL_symm B hc₀ hcoerc)

end CompleteFamily

end FamilyLiuObservability

/-! ### Section 6: Nontrivial witnesses on `ℂ` (`L = id`, `B = id` vs `B = 0`) -/

section Witnesses

/-- Positive nontrivial witness on `ℂ`: the damped harmonic oscillator `u'' + u + u' = 0`
(`L = id`, `B = id`) generates a uniformly exponentially stable contraction semigroup. -/
theorem dampedHarmonicOscillator_isUniformlyExponentiallyStable :
    StronglyContinuousSemigroup.IsUniformlyExponentiallyStable
      (dampedWaveSemigroup
        (show Function.Injective (ContinuousLinearMap.id ℂ ℂ) from fun _ _ h ↦ h)
        (L := (LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤) (fun _ _ ↦ rfl)
        (fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩) (B := ContinuousLinearMap.id ℂ ℂ)
        (fun v ↦ by rw [ContinuousLinearMap.id_apply, re_inner_self_eq_norm_sq]; exact sq_nonneg _)
        (dense_univ : Dense ((((LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤).domain : Submodule ℂ ℂ) :
          Set ℂ)) (fun x ↦ subset_closure ⟨x, rfl⟩)).toStronglyContinuousSemigroup := by
  refine (dampedWaveSemigroup_isUniformlyExponentiallyStable_iff (M_B := 1) (c₀ := 1)
    _ _ _ _ zero_le_one
    (fun v ↦ by rw [ContinuousLinearMap.id_apply, re_inner_self_eq_norm_sq, one_mul])
    zero_lt_one (fun u ↦ by simp) _ _).mpr ?_
  refine ⟨1 / 2, by norm_num, fun ω u ↦ ?_⟩
  simp only [ContinuousLinearMap.id_apply, re_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  have hsub : ((LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤) u - ((ω ^ 2 : ℝ) : ℂ) • (u : ℂ) =
      (((1 - ω ^ 2 : ℝ) : ℂ)) * (u : ℂ) := by
    change (u : ℂ) - ((ω ^ 2 : ℝ) : ℂ) • (u : ℂ) = _
    rw [smul_eq_mul]; push_cast; ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hω : 1 / 2 ≤ |ω|
  · nlinarith [abs_nonneg (1 - ω ^ 2), norm_nonneg (u : ℂ)]
  · push Not at hω
    have hsq : ω ^ 2 < 1 / 4 := by
      have hmul := mul_self_lt_mul_self (abs_nonneg ω) hω
      rw [abs_mul_abs_self, ← sq] at hmul; linarith
    have habs : 3 / 4 ≤ |1 - ω ^ 2| := by rw [abs_of_pos (by linarith)]; linarith
    nlinarith [abs_nonneg ω, norm_nonneg (u : ℂ)]

/-- Negative nontrivial witness on `ℂ`: the undamped harmonic oscillator `u'' + u = 0`
(`L = id`, `B = 0`) is not uniformly exponentially stable. -/
theorem not_undampedHarmonicOscillator_isUniformlyExponentiallyStable :
    ¬ StronglyContinuousSemigroup.IsUniformlyExponentiallyStable
      (dampedWaveSemigroup
        (show Function.Injective (ContinuousLinearMap.id ℂ ℂ) from fun _ _ h ↦ h)
        (L := (LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤) (fun _ _ ↦ rfl)
        (fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩) (B := (0 : ℂ →L[ℂ] ℂ))
        (fun _ ↦ by simp)
        (dense_univ : Dense ((((LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤).domain : Submodule ℂ ℂ) :
          Set ℂ)) (fun x ↦ subset_closure ⟨x, rfl⟩)).toStronglyContinuousSemigroup := by
  intro hstab
  obtain ⟨C, hC, hobs⟩ := (dampedWaveSemigroup_isUniformlyExponentiallyStable_iff
    (M_B := 0) (c₀ := 1) _ _ _ _ le_rfl (fun _ ↦ by simp) zero_lt_one (fun u ↦ by simp) _ _).mp
    hstab
  have h1 := hobs 1 ⟨1, Submodule.mem_top⟩
  simp at h1; linarith

end Witnesses

end TauCeti.Semigroups

end
