module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Foundations for Traveling-Wave Wedge Analysis and Sturm–Picone Speed Thresholds

This module provides the foundational vector fields, spectral invariants, wedge geometry,
second-order/four-dimensional correspondence, and subcritical Sturm–Picone nonexistence theory
for two-species reaction–diffusion traveling-wave systems $(U, V)$ solving
$$
  c U'(\xi) = U''(\xi) + F_1(U(\xi), V(\xi)), \qquad
  c V'(\xi) = d V''(\xi) + F_2(U(\xi), V(\xi)).
$$

## Main declarations

* `ODE.travWave4DField`, `ODE.travWave4DField_def`, `ODE.travWave4DField_apply`:
  Huang's four-dimensional traveling-wave vector field in `(X, Y, W, Z)` coordinates.
* `ODE.huangLinearWedgeField`, `ODE.huangLinearWedgeField_def`, `ODE.huangLinearWedgeField_apply`:
  planar linear comparison system `(W, Z)' = ((c²/d)(W - Z), -W)`.
* `ODE.huangWedgeSlope`, `ODE.huangWedgeSlope_def`, `ODE.one_lt_huangWedgeSlope`,
  `ODE.huangWedgeSlope_pos`, `ODE.huangWedgeSlope_eq`,
  `ODE.huangWedgeEigenval`, `ODE.huangWedgeEigenval_def`, `ODE.huangWedgeEigenval_neg`,
  `ODE.huangWedgeEigenval_mul_huangWedgeSlope`, `ODE.huangWedgeEigenval_eq_div_slope`:
  slope `m > 1` and negative eigenvalue `λ₁ < 0` of `ODE.huangLinearWedgeField`.
* `ODE.huangLinearWedge_line_invariant`, `ODE.huangLinearWedge_stableManifold`:
  global strictly decreasing stable-manifold solution of `ODE.huangLinearWedgeField` inside
  `0 < W < Z` with `t → ±∞` asymptotics and invariance of `Z = m * W`.
* `ODE.huangWedge`, `ODE.huangWedge_def`, `ODE.mem_huangWedge_iff`,
  `ODE.huangWedgeB₁`, `ODE.huangWedgeB₁_def`, `ODE.mem_huangWedgeB₁_iff`,
  `ODE.huangWedgeB₂`, `ODE.huangWedgeB₂_def`, `ODE.mem_huangWedgeB₂_iff`,
  `ODE.huangWedgeB₃`, `ODE.huangWedgeB₃_def`, `ODE.mem_huangWedgeB₃_iff`,
  `ODE.huangWedgeB₄`, `ODE.huangWedgeB₄_def`, `ODE.mem_huangWedgeB₄_iff`,
  `ODE.huangWedgeC₃`, `ODE.huangWedgeC₃_def`, `ODE.mem_huangWedgeC₃_iff`,
  `ODE.huangWedgeC₄`, `ODE.huangWedgeC₄_def`, `ODE.mem_huangWedgeC₄_iff`,
  `ODE.huangWedgeC₅`, `ODE.huangWedgeC₅_def`, `ODE.mem_huangWedgeC₅_iff`,
  `ODE.huangWedgeB₁_subset_huangWedge`, `ODE.huangWedgeB₂_subset_huangWedge`,
  `ODE.huangWedgeB₃_subset_huangWedge`, `ODE.huangWedgeB₄_subset_huangWedge`,
  `ODE.huangWedgeC₃_subset_huangWedge`, `ODE.huangWedgeC₄_subset_huangWedge`,
  `ODE.huangWedgeC₅_subset_huangWedge`:
  Huang's wedge region `0 ≤ X ≤ u₁`, `0 ≤ W`, `W / 2 ≤ Z ≤ m * W` and its boundary faces.
* `ODE.hasDerivAt_travWave4DField_of_secondOrder`,
  `ODE.secondOrder_of_hasDerivAt_travWave4DField`:
  exact equivalence between `C²` traveling-wave profiles `(U, V)` and `C¹` trajectories of
  `ODE.travWave4DField`.
* `ODE.eq_zero_of_subcritical_waveSpeed`:
  Sturm–Picone nonexistence of nonnegative nontrivial traveling-wave predator profiles for
  subcritical wave speeds `0 < c < 2 * d * √M`.

* W. Huang, *A geometric approach in the study of traveling wave solutions for some classes
  of non-monotone reaction–diffusion systems*, J. Differential Equations 260(3 (2016),
  2190–2224, `DOI: 10.1016/j.jde.2015.09.060`),

.
* `ODE.travWave4DField`, `ODE.travWave4DField_def`,
  `ODE.travWave4DField_apply`, `ODE.huangLinearWedgeField`, `ODE.huangLinearWedgeField_def`,
  `ODE.huangLinearWedgeField_apply`, `ODE.huangWedgeSlope`, `ODE.huangWedgeSlope_def`,
  `ODE.huangWedgeEigenval`, `ODE.huangWedgeEigenval_def`.
* `ODE.one_lt_huangWedgeSlope`,
  `ODE.huangWedgeSlope_pos`, `ODE.huangWedgeEigenval_neg`, `ODE.huangWedgeSlope_eq`,
  `ODE.huangWedgeEigenval_eq_div_slope`, `ODE.huangWedgeEigenval_mul_huangWedgeSlope`.
* `ODE.huangLinearWedge_line_invariant`,
  `ODE.huangLinearWedge_stableManifold`.
* `ODE.huangWedge`, `ODE.huangWedgeB₁`–`ODE.huangWedgeB₄`,
  `ODE.huangWedgeC₃`–`ODE.huangWedgeC₅`.
* `ODE.huangWedgeB₁_subset_huangWedge`–
  `ODE.huangWedgeB₄_subset_huangWedge`, `ODE.huangWedgeC₃_subset_huangWedge`–
  `ODE.huangWedgeC₅_subset_huangWedge`.
* `ODE.hasDerivAt_travWave4DField_of_secondOrder`,
  `ODE.secondOrder_of_hasDerivAt_travWave4DField`.
* `ODE.eq_zero_of_subcritical_waveSpeed`.

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace ODE

/-! ### 1. Traveling-Wave Vector Fields and Linear Wedge Invariants -/

section FieldsAndInvariants

/-- Huang's four-dimensional traveling-wave vector field on `(X, Y, W, Z) : ℝ × ℝ × ℝ × ℝ`:
`(c² (X - Y), F₁ X W, (c² / d) (W - Z), F₂ X W)`. -/
def travWave4DField (F₁ F₂ : ℝ → ℝ → ℝ) (c d : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  (c ^ 2 * (p.1 - p.2.1), F₁ p.1 p.2.2.1, (c ^ 2 / d) * (p.2.2.1 - p.2.2.2), F₂ p.1 p.2.2.1)

/-- Function-level unfolding of `ODE.travWave4DField`. -/
theorem travWave4DField_def (F₁ F₂ : ℝ → ℝ → ℝ) (c d : ℝ) :
    travWave4DField F₁ F₂ c d = fun p ↦
      (c ^ 2 * (p.1 - p.2.1), F₁ p.1 p.2.2.1, (c ^ 2 / d) * (p.2.2.1 - p.2.2.2),
        F₂ p.1 p.2.2.1) := rfl

/-- Pointwise evaluation of `ODE.travWave4DField`. -/
@[simp, grind =]
theorem travWave4DField_apply (F₁ F₂ : ℝ → ℝ → ℝ) (c d : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    travWave4DField F₁ F₂ c d p =
      (c ^ 2 * (p.1 - p.2.1), F₁ p.1 p.2.2.1, (c ^ 2 / d) * (p.2.2.1 - p.2.2.2),
        F₂ p.1 p.2.2.1) := rfl

/-- Linear planar comparison vector field `((c² / d) (W - Z), -W)` on `(W, Z) : ℝ × ℝ`
bounding the upper wedge boundary in Huang's traveling-wave reduction. -/
def huangLinearWedgeField (c d : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((c ^ 2 / d) * (q.1 - q.2), -q.1)

/-- Function-level unfolding of `ODE.huangLinearWedgeField`. -/
theorem huangLinearWedgeField_def (c d : ℝ) :
    huangLinearWedgeField c d = fun q ↦ ((c ^ 2 / d) * (q.1 - q.2), -q.1) := rfl

/-- Pointwise evaluation of `ODE.huangLinearWedgeField`. -/
@[simp, grind =]
theorem huangLinearWedgeField_apply (c d : ℝ) (q : ℝ × ℝ) :
    huangLinearWedgeField c d q = ((c ^ 2 / d) * (q.1 - q.2), -q.1) := rfl

/-- Stable-eigenvector slope `m = (c² + √(c⁴ + 4 d c²)) / (2 c²)` of `ODE.huangLinearWedgeField`. -/
def huangWedgeSlope (c d : ℝ) : ℝ :=
  (c ^ 2 + Real.sqrt (c ^ 4 + 4 * d * c ^ 2)) / (2 * c ^ 2)

/-- Definitional unfolding of `ODE.huangWedgeSlope`. -/
theorem huangWedgeSlope_def (c d : ℝ) :
    huangWedgeSlope c d = (c ^ 2 + Real.sqrt (c ^ 4 + 4 * d * c ^ 2)) / (2 * c ^ 2) := rfl

/-- Negative stable eigenvalue `λ₁ = (c² - √(c⁴ + 4 d c²)) / (2 d)` of
`ODE.huangLinearWedgeField`. -/
def huangWedgeEigenval (c d : ℝ) : ℝ :=
  (c ^ 2 - Real.sqrt (c ^ 4 + 4 * d * c ^ 2)) / (2 * d)

/-- Definitional unfolding of `ODE.huangWedgeEigenval`. -/
theorem huangWedgeEigenval_def (c d : ℝ) :
    huangWedgeEigenval c d = (c ^ 2 - Real.sqrt (c ^ 4 + 4 * d * c ^ 2)) / (2 * d) := rfl

private lemma c_sq_lt_sqrt_disc {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    c ^ 2 < Real.sqrt (c ^ 4 + 4 * d * c ^ 2) := by
  have hlt : (c ^ 2) ^ 2 < c ^ 4 + 4 * d * c ^ 2 := by
    have hpos : 0 < 4 * d * c ^ 2 := by positivity
    linarith [show (c ^ 2) ^ 2 = c ^ 4 by ring]
  exact Real.lt_sqrt_of_sq_lt hlt

/-- For `0 < c` and `0 < d`, the stable-eigenvector slope satisfies `1 < huangWedgeSlope c d`. -/
@[simp]
theorem one_lt_huangWedgeSlope {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    1 < huangWedgeSlope c d := by
  rw [huangWedgeSlope_def, one_lt_div (by positivity)]
  linarith [c_sq_lt_sqrt_disc hc hd]

/-- Positivity of `ODE.huangWedgeSlope c d` for `0 < c` and `0 < d`. -/
theorem huangWedgeSlope_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 < huangWedgeSlope c d :=
  zero_lt_one.trans (one_lt_huangWedgeSlope hc hd)

/-- For `0 < c` and `0 < d`, the stable eigenvalue `ODE.huangWedgeEigenval c d` is strictly
negative. -/
@[simp]
theorem huangWedgeEigenval_neg {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    huangWedgeEigenval c d < 0 := by
  rw [huangWedgeEigenval_def, div_neg_iff]
  right
  exact ⟨sub_neg.mpr (c_sq_lt_sqrt_disc hc hd), by positivity⟩

/-- Quadratic characteristic identity `(c² / d) * m * (m - 1) = 1` for
`m = huangWedgeSlope c d`. -/
@[simp]
theorem huangWedgeSlope_eq {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (c ^ 2 / d) * huangWedgeSlope c d * (huangWedgeSlope c d - 1) = 1 := by
  have hc0 : c ≠ 0 := hc.ne'
  have hd0 : d ≠ 0 := hd.ne'
  set S : ℝ := Real.sqrt (c ^ 4 + 4 * d * c ^ 2)
  have hS : S ^ 2 = c ^ 4 + 4 * d * c ^ 2 := Real.sq_sqrt (by positivity)
  rw [huangWedgeSlope_def]
  change (c ^ 2 / d) * ((c ^ 2 + S) / (2 * c ^ 2)) * ((c ^ 2 + S) / (2 * c ^ 2) - 1) = 1
  field_simp [hc0, hd0]
  linear_combination hS

/-- Eigenvector relation `(c² / d) * (1 - m) = λ₁` linking `ODE.huangWedgeSlope` and
`ODE.huangWedgeEigenval`. -/
theorem huangWedgeEigenval_eq_div_slope {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (c ^ 2 / d) * (1 - huangWedgeSlope c d) = huangWedgeEigenval c d := by
  have hc0 : c ≠ 0 := hc.ne'
  have hd0 : d ≠ 0 := hd.ne'
  set S : ℝ := Real.sqrt (c ^ 4 + 4 * d * c ^ 2)
  rw [huangWedgeSlope_def, huangWedgeEigenval_def]
  change (c ^ 2 / d) * (1 - (c ^ 2 + S) / (2 * c ^ 2)) = (c ^ 2 - S) / (2 * d)
  field_simp [hc0, hd0]
  ring

/-- Second eigenvector relation `λ₁ * m = -1` linking `ODE.huangWedgeEigenval` and
`ODE.huangWedgeSlope`. -/
theorem huangWedgeEigenval_mul_huangWedgeSlope {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    huangWedgeEigenval c d * huangWedgeSlope c d = -1 := by
  have h1 := huangWedgeEigenval_eq_div_slope hc hd
  have h2 := huangWedgeSlope_eq hc hd
  rw [← h1]
  linarith

end FieldsAndInvariants

/-! ### 2. Linear Wedge Stable Manifold Proposition -/

section LinearWedgeManifold

/-- **Invariance of the stable line `Z = m W`**. Any global `C¹` solution `q` of
`ODE.huangLinearWedgeField c d` (`0 < c`, `0 < d`) starting on `Z = m W` at some `t₀` remains on
`Z = m W` for all `t : ℝ`. -/
theorem huangLinearWedge_line_invariant {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {q : ℝ → ℝ × ℝ} (hq : ∀ t : ℝ, HasDerivAt q (huangLinearWedgeField c d (q t)) t)
    {t₀ : ℝ} (ht₀ : (q t₀).2 = huangWedgeSlope c d * (q t₀).1) :
    ∀ t : ℝ, (q t).2 = huangWedgeSlope c d * (q t).1 := by
  let m : ℝ := huangWedgeSlope c d
  let r : ℝ := c ^ 2 * m / d
  let Δ : ℝ → ℝ := fun t ↦ (q t).2 - m * (q t).1
  let G : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * Δ t
  have hm_eq : c ^ 2 * m * (m - 1) = d := by
    have h := huangWedgeSlope_eq hc hd
    have hd0 : d ≠ 0 := hd.ne'
    field_simp [hd0] at h
    exact h
  have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := fun t ↦ by
    have hq₁ : HasDerivAt (fun s ↦ (q s).1) ((c ^ 2 / d) * ((q t).1 - (q t).2)) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hq t)
    have hq₂ : HasDerivAt (fun s ↦ (q s).2) (-(q t).1) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hq t)
    have hΔ : HasDerivAt Δ (-(q t).1 - m * ((c ^ 2 / d) * ((q t).1 - (q t).2))) t :=
      hq₂.sub (hq₁.const_mul m)
    have hexp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r)).exp
    refine (hexp.mul hΔ).congr_deriv ?_
    have hd0 : d ≠ 0 := hd.ne'
    dsimp only [G, Δ]
    calc (-r * Real.exp (-r * t)) * ((q t).2 - m * (q t).1) +
          Real.exp (-r * t) * (-(q t).1 - m * ((c ^ 2 / d) * ((q t).1 - (q t).2)))
        = Real.exp (-r * t) * ((-(r * ((q t).2 - m * (q t).1))) - (q t).1 -
            m * ((c ^ 2 / d) * ((q t).1 - (q t).2))) := by ring
      _ = Real.exp (-r * t) * ((-( (c ^ 2 * m / d) * ((q t).2 - m * (q t).1))) - (q t).1 -
            m * ((c ^ 2 / d) * ((q t).1 - (q t).2))) := by rfl
      _ = Real.exp (-r * t) * ((c ^ 2 * m * (m - 1) - d) * (q t).1 / d) := by
            field_simp [hd0]; ring
      _ = 0 := by rw [hm_eq, sub_self, zero_mul, zero_div, mul_zero]
  have hG_const : ∀ t : ℝ, G t = G t₀ := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hG_deriv s).differentiableAt)
      (fun s ↦ (hG_deriv s).deriv) t t₀
  intro t
  have hGt := hG_const t
  have hGt₀ : G t₀ = 0 := by simp [G, Δ, m, ht₀]
  rw [hGt₀] at hGt
  have hΔt : Δ t = 0 := (mul_eq_zero.mp hGt).resolve_left (Real.exp_ne_zero _)
  exact sub_eq_zero.mp hΔt

/-- **Linear wedge stable manifold proposition**. For `0 < c`, `0 < d`, and `0 < W₀`, the
exponential curve `t ↦ (W₀ * exp (λ₁ t), m * W₀ * exp (λ₁ t))` with `λ₁ = huangWedgeEigenval c d`
and `m = huangWedgeSlope c d` solves `ODE.huangLinearWedgeField c d` globally on `ℝ`, is strictly
decreasing in both coordinates, satisfies `0 < W₁ t < Z₁ t` everywhere, converges to `(0, 0)` as
`t → +∞`, diverges to `+∞` in both coordinates as `t → -∞`, and any global solution starting on
`Z = m * W` stays on `Z = m * W`. -/
theorem huangLinearWedge_stableManifold {c d W₀ : ℝ} (hc : 0 < c) (hd : 0 < d) (hW₀ : 0 < W₀) :
    let m := huangWedgeSlope c d
    let lam := huangWedgeEigenval c d
    let W₁ : ℝ → ℝ := fun t ↦ W₀ * Real.exp (lam * t)
    let Z₁ : ℝ → ℝ := fun t ↦ m * W₀ * Real.exp (lam * t)
    (∀ t : ℝ, HasDerivAt (fun s ↦ (W₁ s, Z₁ s)) (huangLinearWedgeField c d (W₁ t, Z₁ t)) t) ∧
      (StrictAnti W₁ ∧ StrictAnti Z₁) ∧
      (∀ t : ℝ, 0 < W₁ t ∧ W₁ t < Z₁ t) ∧
      Tendsto (fun t ↦ (W₁ t, Z₁ t)) atTop (𝓝 (0, 0)) ∧
      (Tendsto W₁ atBot atTop ∧ Tendsto Z₁ atBot atTop) ∧
      (∀ q : ℝ → ℝ × ℝ, (∀ t : ℝ, HasDerivAt q (huangLinearWedgeField c d (q t)) t) →
        ∀ t₀ : ℝ, (q t₀).2 = m * (q t₀).1 → ∀ t : ℝ, (q t).2 = m * (q t).1) := by
  intro m lam W₁ Z₁
  have hm_gt : 1 < m := one_lt_huangWedgeSlope hc hd
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hlam_neg : lam < 0 := huangWedgeEigenval_neg hc hd
  have heig₁ : (c ^ 2 / d) * (1 - m) = lam := huangWedgeEigenval_eq_div_slope hc hd
  have heig₂ : lam * m = -1 := huangWedgeEigenval_mul_huangWedgeSlope hc hd
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩,
    fun q hq t₀ ht₀ ↦ huangLinearWedge_line_invariant hc hd hq ht₀⟩
  · intro t
    have hexp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).exp
    have hW : HasDerivAt W₁ ((c ^ 2 / d) * (W₁ t - Z₁ t)) t := by
      refine (hexp.const_mul W₀).congr_deriv ?_
      dsimp only [W₁, Z₁]
      calc W₀ * (lam * Real.exp (lam * t))
          = lam * (W₀ * Real.exp (lam * t)) := by ring
        _ = (c ^ 2 / d) * (1 - m) * (W₀ * Real.exp (lam * t)) := by rw [heig₁]
        _ = c ^ 2 / d * (W₀ * Real.exp (lam * t) - m * W₀ * Real.exp (lam * t)) := by ring
    have hZ : HasDerivAt Z₁ (-W₁ t) t := by
      refine (hexp.const_mul (m * W₀)).congr_deriv ?_
      dsimp only [W₁, Z₁]
      calc m * W₀ * (lam * Real.exp (lam * t))
          = (lam * m) * (W₀ * Real.exp (lam * t)) := by ring
        _ = (-1) * (W₀ * Real.exp (lam * t)) := by rw [heig₂]
        _ = -(W₀ * Real.exp (lam * t)) := by ring
    simpa only [huangLinearWedgeField_apply] using hW.prodMk hZ
  · intro s t hst
    dsimp only [W₁]
    exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst hlam_neg)) hW₀
  · intro s t hst
    dsimp only [Z₁]
    exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst hlam_neg)) (mul_pos hm_pos hW₀)
  · intro t
    have hWpos : 0 < W₁ t := mul_pos hW₀ (Real.exp_pos _)
    refine ⟨hWpos, ?_⟩
    dsimp only [W₁, Z₁]
    nlinarith [hm_gt, hWpos]
  · have hexp_top : Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop hlam_neg tendsto_id)
    have hW_top : Tendsto W₁ atTop (𝓝 0) := by
      simpa only [W₁, mul_zero] using hexp_top.const_mul W₀
    have hZ_top : Tendsto Z₁ atTop (𝓝 0) := by
      simpa only [Z₁, mul_zero] using hexp_top.const_mul (m * W₀)
    exact hW_top.prodMk_nhds hZ_top
  · have hexp_bot : Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atBot atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_const_nhds.neg_mul_atBot hlam_neg tendsto_id)
    exact Tendsto.const_mul_atTop hW₀ hexp_bot
  · have hexp_bot : Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atBot atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_const_nhds.neg_mul_atBot hlam_neg tendsto_id)
    exact Tendsto.const_mul_atTop (mul_pos hm_pos hW₀) hexp_bot

end LinearWedgeManifold

/-! ### 3. Wedge Region and Boundary Faces -/

section WedgeRegion

/-- Huang's closed wedge region `{(X, Y, W, Z) | 0 ≤ X ≤ u₁, 0 ≤ W, W / 2 ≤ Z ≤ m * W}`
in `ℝ × ℝ × ℝ × ℝ`. -/
def huangWedge (u₁ m : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ u₁ ∧ 0 ≤ p.2.2.1 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧ p.2.2.2 ≤ m * p.2.2.1}

/-- Defining equality for `ODE.huangWedge`. -/
theorem huangWedge_def (u₁ m : ℝ) :
    huangWedge u₁ m =
      {p : ℝ × ℝ × ℝ × ℝ |
        0 ≤ p.1 ∧ p.1 ≤ u₁ ∧ 0 ≤ p.2.2.1 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧ p.2.2.2 ≤ m * p.2.2.1} :=
  rfl

/-- Membership characterization for `ODE.huangWedge`. -/
@[simp, grind =]
theorem mem_huangWedge_iff {u₁ m : ℝ} {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ huangWedge u₁ m ↔
      0 ≤ p.1 ∧ p.1 ≤ u₁ ∧ 0 ≤ p.2.2.1 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧ p.2.2.2 ≤ m * p.2.2.1 :=
  Iff.rfl

/-- Upper slope boundary face `B₁ = {0 < X < u₁, 0 < W, Z = m * W}` of `ODE.huangWedge`. -/
def huangWedgeB₁ (u₁ m : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < u₁ ∧ 0 < p.2.2.1 ∧ p.2.2.2 = m * p.2.2.1}

/-- Defining equality for `ODE.huangWedgeB₁`. -/
theorem huangWedgeB₁_def (u₁ m : ℝ) :
    huangWedgeB₁ u₁ m =
      {p : ℝ × ℝ × ℝ × ℝ | 0 < p.1 ∧ p.1 < u₁ ∧ 0 < p.2.2.1 ∧ p.2.2.2 = m * p.2.2.1} :=
  rfl

/-- Membership characterization for `ODE.huangWedgeB₁`. -/
@[simp, grind =]
theorem mem_huangWedgeB₁_iff {u₁ m : ℝ} {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ huangWedgeB₁ u₁ m ↔ 0 < p.1 ∧ p.1 < u₁ ∧ 0 < p.2.2.1 ∧ p.2.2.2 = m * p.2.2.1 :=
  Iff.rfl

/-- Lower slope boundary face `B₂ = {0 < X < u₁, 0 < W, Z = W / 2}` of `ODE.huangWedge`. -/
def huangWedgeB₂ (u₁ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < u₁ ∧ 0 < p.2.2.1 ∧ p.2.2.2 = p.2.2.1 / 2}

/-- Defining equality for `ODE.huangWedgeB₂`. -/
theorem huangWedgeB₂_def (u₁ : ℝ) :
    huangWedgeB₂ u₁ =
      {p : ℝ × ℝ × ℝ × ℝ | 0 < p.1 ∧ p.1 < u₁ ∧ 0 < p.2.2.1 ∧ p.2.2.2 = p.2.2.1 / 2} :=
  rfl

/-- Membership characterization for `ODE.huangWedgeB₂`. -/
@[simp, grind =]
theorem mem_huangWedgeB₂_iff {u₁ : ℝ} {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ huangWedgeB₂ u₁ ↔ 0 < p.1 ∧ p.1 < u₁ ∧ 0 < p.2.2.1 ∧ p.2.2.2 = p.2.2.1 / 2 :=
  Iff.rfl

/-- Right exit face `B₃ = {X = u₁, Y < u₁, 0 < W / 2 ≤ Z ≤ m * W}` of `ODE.huangWedge`. -/
def huangWedgeB₃ (u₁ m : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 = u₁ ∧ p.2.1 < u₁ ∧ 0 < p.2.2.1 / 2 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧
    p.2.2.2 ≤ m * p.2.2.1}

/-- Defining equality for `ODE.huangWedgeB₃`. -/
theorem huangWedgeB₃_def (u₁ m : ℝ) :
    huangWedgeB₃ u₁ m =
      {p : ℝ × ℝ × ℝ × ℝ | p.1 = u₁ ∧ p.2.1 < u₁ ∧ 0 < p.2.2.1 / 2 ∧
        p.2.2.1 / 2 ≤ p.2.2.2 ∧ p.2.2.2 ≤ m * p.2.2.1} :=
  rfl

/-- Membership characterization for `ODE.huangWedgeB₃`. -/
@[simp, grind =]
theorem mem_huangWedgeB₃_iff {u₁ m : ℝ} {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ huangWedgeB₃ u₁ m ↔
      p.1 = u₁ ∧ p.2.1 < u₁ ∧ 0 < p.2.2.1 / 2 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧
        p.2.2.2 ≤ m * p.2.2.1 :=
  Iff.rfl

/-- Left exit face `B₄ = {X = 0, 0 < Y, 0 < W / 2 ≤ Z ≤ m * W}` of `ODE.huangWedge`. -/
def huangWedgeB₄ (m : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 = 0 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 / 2 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧
    p.2.2.2 ≤ m * p.2.2.1}

/-- Defining equality for `ODE.huangWedgeB₄`. -/
theorem huangWedgeB₄_def (m : ℝ) :
    huangWedgeB₄ m =
      {p : ℝ × ℝ × ℝ × ℝ | p.1 = 0 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 / 2 ∧
        p.2.2.1 / 2 ≤ p.2.2.2 ∧ p.2.2.2 ≤ m * p.2.2.1} :=
  rfl

/-- Membership characterization for `ODE.huangWedgeB₄`. -/
@[simp, grind =]
theorem mem_huangWedgeB₄_iff {m : ℝ} {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ huangWedgeB₄ m ↔
      p.1 = 0 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 / 2 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧
        p.2.2.2 ≤ m * p.2.2.1 :=
  Iff.rfl

/-- Right entrance face `C₃ = {X = u₁, u₁ ≤ Y, 0 < W / 2 ≤ Z ≤ m * W}` of `ODE.huangWedge`. -/
def huangWedgeC₃ (u₁ m : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 = u₁ ∧ u₁ ≤ p.2.1 ∧ 0 < p.2.2.1 / 2 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧
    p.2.2.2 ≤ m * p.2.2.1}

/-- Defining equality for `ODE.huangWedgeC₃`. -/
theorem huangWedgeC₃_def (u₁ m : ℝ) :
    huangWedgeC₃ u₁ m =
      {p : ℝ × ℝ × ℝ × ℝ | p.1 = u₁ ∧ u₁ ≤ p.2.1 ∧ 0 < p.2.2.1 / 2 ∧
        p.2.2.1 / 2 ≤ p.2.2.2 ∧ p.2.2.2 ≤ m * p.2.2.1} :=
  rfl

/-- Membership characterization for `ODE.huangWedgeC₃`. -/
@[simp, grind =]
theorem mem_huangWedgeC₃_iff {u₁ m : ℝ} {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ huangWedgeC₃ u₁ m ↔
      p.1 = u₁ ∧ u₁ ≤ p.2.1 ∧ 0 < p.2.2.1 / 2 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧
        p.2.2.2 ≤ m * p.2.2.1 :=
  Iff.rfl

/-- Left entrance face `C₄ = {X = 0, Y ≤ 0, 0 < W / 2 ≤ Z ≤ m * W}` of `ODE.huangWedge`, where
`Y ≤ 0` along `X = 0` yields `X' = c² (X - Y) = -c² Y ≥ 0` pointing into `0 ≤ X` (complementing
the strict exit face `ODE.huangWedgeB₄` where `0 < Y` yields `X' < 0`). -/
def huangWedgeC₄ (m : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 = 0 ∧ p.2.1 ≤ 0 ∧ 0 < p.2.2.1 / 2 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧
    p.2.2.2 ≤ m * p.2.2.1}

/-- Defining equality for `ODE.huangWedgeC₄`. -/
theorem huangWedgeC₄_def (m : ℝ) :
    huangWedgeC₄ m =
      {p : ℝ × ℝ × ℝ × ℝ | p.1 = 0 ∧ p.2.1 ≤ 0 ∧ 0 < p.2.2.1 / 2 ∧
        p.2.2.1 / 2 ≤ p.2.2.2 ∧ p.2.2.2 ≤ m * p.2.2.1} :=
  rfl

/-- Membership characterization for `ODE.huangWedgeC₄`. -/
@[simp, grind =]
theorem mem_huangWedgeC₄_iff {m : ℝ} {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ huangWedgeC₄ m ↔
      p.1 = 0 ∧ p.2.1 ≤ 0 ∧ 0 < p.2.2.1 / 2 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧
        p.2.2.2 ≤ m * p.2.2.1 :=
  Iff.rfl

/-- Predator-free edge `C₅ = {0 ≤ X ≤ u₁, W = 0, Z = 0}` of `ODE.huangWedge`. -/
def huangWedgeC₅ (u₁ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ u₁ ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 0}

/-- Defining equality for `ODE.huangWedgeC₅`. -/
theorem huangWedgeC₅_def (u₁ : ℝ) :
    huangWedgeC₅ u₁ =
      {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ u₁ ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 0} :=
  rfl

/-- Membership characterization for `ODE.huangWedgeC₅`. -/
@[simp, grind =]
theorem mem_huangWedgeC₅_iff {u₁ : ℝ} {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ huangWedgeC₅ u₁ ↔ 0 ≤ p.1 ∧ p.1 ≤ u₁ ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 0 :=
  Iff.rfl

/-- Inclusion `B₁ ⊆ huangWedge u₁ m` when `1 / 2 ≤ m`. -/
theorem huangWedgeB₁_subset_huangWedge {u₁ m : ℝ} (hm : 1 / 2 ≤ m) :
    huangWedgeB₁ u₁ m ⊆ huangWedge u₁ m := fun _ hp ↦
  ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, by rw [hp.2.2.2]; nlinarith [hp.2.2.1], hp.2.2.2.le⟩

/-- Inclusion `B₂ ⊆ huangWedge u₁ m` when `1 / 2 ≤ m`. -/
theorem huangWedgeB₂_subset_huangWedge {u₁ m : ℝ} (hm : 1 / 2 ≤ m) :
    huangWedgeB₂ u₁ ⊆ huangWedge u₁ m := fun _ hp ↦
  ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.ge, by rw [hp.2.2.2]; nlinarith [hp.2.2.1]⟩

/-- Inclusion `B₃ ⊆ huangWedge u₁ m` when `0 ≤ u₁`. -/
theorem huangWedgeB₃_subset_huangWedge {u₁ m : ℝ} (hu₁ : 0 ≤ u₁) :
    huangWedgeB₃ u₁ m ⊆ huangWedge u₁ m := fun _ hp ↦
  ⟨hp.1 ▸ hu₁, hp.1.le, by linarith [hp.2.2.1], hp.2.2.2.1, hp.2.2.2.2⟩

/-- Inclusion `B₄ ⊆ huangWedge u₁ m` when `0 ≤ u₁`. -/
theorem huangWedgeB₄_subset_huangWedge {u₁ m : ℝ} (hu₁ : 0 ≤ u₁) :
    huangWedgeB₄ m ⊆ huangWedge u₁ m := fun _ hp ↦
  ⟨hp.1.ge, hp.1 ▸ hu₁, by linarith [hp.2.2.1], hp.2.2.2.1, hp.2.2.2.2⟩

/-- Inclusion `C₃ ⊆ huangWedge u₁ m` when `0 ≤ u₁`. -/
theorem huangWedgeC₃_subset_huangWedge {u₁ m : ℝ} (hu₁ : 0 ≤ u₁) :
    huangWedgeC₃ u₁ m ⊆ huangWedge u₁ m := fun _ hp ↦
  ⟨hp.1 ▸ hu₁, hp.1.le, by linarith [hp.2.2.1], hp.2.2.2.1, hp.2.2.2.2⟩

/-- Inclusion `C₄ ⊆ huangWedge u₁ m` when `0 ≤ u₁`. -/
theorem huangWedgeC₄_subset_huangWedge {u₁ m : ℝ} (hu₁ : 0 ≤ u₁) :
    huangWedgeC₄ m ⊆ huangWedge u₁ m := fun _ hp ↦
  ⟨hp.1.ge, hp.1 ▸ hu₁, by linarith [hp.2.2.1], hp.2.2.2.1, hp.2.2.2.2⟩

/-- Inclusion `C₅ ⊆ huangWedge u₁ m`. -/
theorem huangWedgeC₅_subset_huangWedge {u₁ m : ℝ} :
    huangWedgeC₅ u₁ ⊆ huangWedge u₁ m := fun _ hp ↦
  ⟨hp.1, hp.2.1, hp.2.2.1.ge, by simp [hp.2.2.1, hp.2.2.2], by simp [hp.2.2.1, hp.2.2.2]⟩

end WedgeRegion

/-! ### 4. Second-Order Traveling-Wave and 4D Field Equivalence -/

section SecondOrderCorrespondence

/-- Forward correspondence from `C²` traveling-wave profiles `(U, V)` solving
`c U' = U'' + F₁(U, V)` and `c V' = d V'' + F₂(U, V)` to a global solution of
`ODE.travWave4DField F₁ F₂ c d` via Huang's coordinate change
`X(t) = U(ct)`, `Y(t) = U(ct) - U'(ct)/c`, `W(t) = V(ct)`, `Z(t) = V(ct) - (d/c) V'(ct)`. -/
theorem hasDerivAt_travWave4DField_of_secondOrder {F₁ F₂ : ℝ → ℝ → ℝ} {c d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) {U V : ℝ → ℝ}
    (hU_cd : ContDiff ℝ 2 U) (hV_cd : ContDiff ℝ 2 V)
    (hU_ode : ∀ ξ : ℝ, c * deriv U ξ = deriv (deriv U) ξ + F₁ (U ξ) (V ξ))
    (hV_ode : ∀ ξ : ℝ, c * deriv V ξ = d * deriv (deriv V) ξ + F₂ (U ξ) (V ξ)) :
    let Φ : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦
      (U (c * t), U (c * t) - deriv U (c * t) / c,
        V (c * t), V (c * t) - d * deriv V (c * t) / c)
    ∀ t : ℝ, HasDerivAt Φ (travWave4DField F₁ F₂ c d (Φ t)) t := by
  have hU_diff : Differentiable ℝ U := hU_cd.differentiable (by simp)
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable (by simp)
  have hUd_diff : Differentiable ℝ (deriv U) := hU_cd.differentiable_deriv_two
  have hVd_diff : Differentiable ℝ (deriv V) := hV_cd.differentiable_deriv_two
  intro Φ t
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  have hX : HasDerivAt (fun s ↦ U (c * s))
      (c ^ 2 * (U (c * t) - (U (c * t) - deriv U (c * t) / c))) t := by
    have hcomp := (hU_diff (c * t)).hasDerivAt.comp t hlin
    refine hcomp.congr_deriv ?_
    field_simp [hc]; ring
  have hY : HasDerivAt (fun s ↦ U (c * s) - deriv U (c * s) / c)
      (F₁ (U (c * t)) (V (c * t))) t := by
    have hcompU := (hU_diff (c * t)).hasDerivAt.comp t hlin
    have hcompUd := ((hUd_diff (c * t)).hasDerivAt.comp t hlin).div_const c
    refine (hcompU.sub hcompUd).congr_deriv ?_
    have hode := hU_ode (c * t)
    field_simp [hc]
    linarith
  have hW : HasDerivAt (fun s ↦ V (c * s))
      ((c ^ 2 / d) * (V (c * t) - (V (c * t) - d * deriv V (c * t) / c))) t := by
    have hcomp := (hV_diff (c * t)).hasDerivAt.comp t hlin
    refine hcomp.congr_deriv ?_
    field_simp [hc, hd]; ring
  have hZ : HasDerivAt (fun s ↦ V (c * s) - d * deriv V (c * s) / c)
      (F₂ (U (c * t)) (V (c * t))) t := by
    have hcompV := (hV_diff (c * t)).hasDerivAt.comp t hlin
    have hcompVd := (((hVd_diff (c * t)).hasDerivAt.comp t hlin).const_mul d).div_const c
    refine (hcompV.sub hcompVd).congr_deriv ?_
    have hode := hV_ode (c * t)
    field_simp [hc]
    linarith
  simpa only [Φ, travWave4DField_apply] using hX.prodMk (hY.prodMk (hW.prodMk hZ))

/-- Backward correspondence from a global solution `Φ = (X, Y, W, Z)` of
`ODE.travWave4DField F₁ F₂ c d` (`c ≠ 0`, `d ≠ 0`) with continuous forcing along `Φ` to `C²`
traveling-wave profiles `U(ξ) = X(ξ / c)` and `V(ξ) = W(ξ / c)` solving
`c U' = U'' + F₁(U, V)` and `c V' = d V'' + F₂(U, V)`. -/
theorem secondOrder_of_hasDerivAt_travWave4DField {F₁ F₂ : ℝ → ℝ → ℝ} {c d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ (travWave4DField F₁ F₂ c d (Φ t)) t)
    (hF₁_cont : Continuous (fun t ↦ F₁ (Φ t).1 (Φ t).2.2.1))
    (hF₂_cont : Continuous (fun t ↦ F₂ (Φ t).1 (Φ t).2.2.1)) :
    let U : ℝ → ℝ := fun ξ ↦ (Φ (ξ / c)).1
    let V : ℝ → ℝ := fun ξ ↦ (Φ (ξ / c)).2.2.1
    ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      (∀ ξ : ℝ, c * deriv U ξ = deriv (deriv U) ξ + F₁ (U ξ) (V ξ)) ∧
      (∀ ξ : ℝ, c * deriv V ξ = d * deriv (deriv V) ξ + F₂ (U ξ) (V ξ)) := by
  intro U V
  have hX_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (Φ s).1) (c ^ 2 * ((Φ t).1 - (Φ t).2.1)) t :=
    fun t ↦ (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ t)
  have hY_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (Φ s).2.1) (F₁ (Φ t).1 (Φ t).2.2.1) t :=
    fun t ↦ by
      have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ t)
      exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h2
  have hW_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (Φ s).2.2.1) ((c ^ 2 / d) * ((Φ t).2.2.1 - (Φ t).2.2.2)) t :=
    fun t ↦ by
      have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ t)
      have h3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h2
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h3
  have hZ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (Φ s).2.2.2) (F₂ (Φ t).1 (Φ t).2.2.1) t :=
    fun t ↦ by
      have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ t)
      have h3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h2
      exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h3
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦ (hΦ t).continuousAt
  have hX_cont : Continuous (fun t ↦ (Φ t).1) := continuous_fst.comp hΦ_cont
  have hY_cont : Continuous (fun t ↦ (Φ t).2.1) := continuous_fst.comp (continuous_snd.comp hΦ_cont)
  have hW_cont : Continuous (fun t ↦ (Φ t).2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hΦ_cont))
  have hZ_cont : Continuous (fun t ↦ (Φ t).2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hΦ_cont))
  have hU_deriv : ∀ ξ : ℝ, HasDerivAt U (c * ((Φ (ξ / c)).1 - (Φ (ξ / c)).2.1)) ξ := by
    intro ξ
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) ξ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' ξ).div_const c
    refine ((hX_deriv (ξ / c)).comp ξ hdiv).congr_deriv ?_
    field_simp [hc]
  have hV_deriv : ∀ ξ : ℝ,
      HasDerivAt V ((c / d) * ((Φ (ξ / c)).2.2.1 - (Φ (ξ / c)).2.2.2)) ξ := by
    intro ξ
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) ξ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' ξ).div_const c
    refine ((hW_deriv (ξ / c)).comp ξ hdiv).congr_deriv ?_
    field_simp [hc, hd]
  have hdU_eq : deriv U = fun ξ ↦ c * ((Φ (ξ / c)).1 - (Φ (ξ / c)).2.1) :=
    funext fun ξ ↦ (hU_deriv ξ).deriv
  have hdV_eq : deriv V = fun ξ ↦ (c / d) * ((Φ (ξ / c)).2.2.1 - (Φ (ξ / c)).2.2.2) :=
    funext fun ξ ↦ (hV_deriv ξ).deriv
  have hdU_deriv : ∀ ξ : ℝ,
      HasDerivAt (deriv U) (c ^ 2 * ((Φ (ξ / c)).1 - (Φ (ξ / c)).2.1) -
        F₁ (U ξ) (V ξ)) ξ := by
    intro ξ
    rw [hdU_eq]
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) ξ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' ξ).div_const c
    have hXc := (hX_deriv (ξ / c)).comp ξ hdiv
    have hYc := (hY_deriv (ξ / c)).comp ξ hdiv
    refine ((hXc.sub hYc).const_mul c).congr_deriv ?_
    dsimp only [U, V]; field_simp [hc]
  have hdV_deriv : ∀ ξ : ℝ,
      HasDerivAt (deriv V) ((c ^ 2 / (d ^ 2)) * ((Φ (ξ / c)).2.2.1 - (Φ (ξ / c)).2.2.2) -
        F₂ (U ξ) (V ξ) / d) ξ := by
    intro ξ
    rw [hdV_eq]
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) ξ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' ξ).div_const c
    have hWc := (hW_deriv (ξ / c)).comp ξ hdiv
    have hZc := (hZ_deriv (ξ / c)).comp ξ hdiv
    refine ((hWc.sub hZc).const_mul (c / d)).congr_deriv ?_
    dsimp only [U, V]; field_simp [hc, hd]
  have hU1 : ContDiff ℝ 1 (deriv U) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun ξ ↦ (hdU_deriv ξ).differentiableAt, ?_⟩
    rw [show deriv (deriv U) = fun ξ ↦
        c ^ 2 * ((Φ (ξ / c)).1 - (Φ (ξ / c)).2.1) - F₁ (U ξ) (V ξ)
        from funext fun ξ ↦ (hdU_deriv ξ).deriv]
    have hdiv_cont : Continuous (fun ξ : ℝ ↦ ξ / c) := continuous_id.div_const c
    exact (continuous_const.mul ((hX_cont.comp hdiv_cont).sub (hY_cont.comp hdiv_cont))).sub
      (hF₁_cont.comp hdiv_cont)
  have hV1 : ContDiff ℝ 1 (deriv V) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun ξ ↦ (hdV_deriv ξ).differentiableAt, ?_⟩
    rw [show deriv (deriv V) = fun ξ ↦
        (c ^ 2 / d ^ 2) * ((Φ (ξ / c)).2.2.1 - (Φ (ξ / c)).2.2.2) - F₂ (U ξ) (V ξ) / d
        from funext fun ξ ↦ (hdV_deriv ξ).deriv]
    have hdiv_cont : Continuous (fun ξ : ℝ ↦ ξ / c) := continuous_id.div_const c
    exact (continuous_const.mul ((hW_cont.comp hdiv_cont).sub (hZ_cont.comp hdiv_cont))).sub
      ((hF₂_cont.comp hdiv_cont).div_const d)
  have hU2 : ContDiff ℝ 2 U := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun ξ ↦ (hU_deriv ξ).differentiableAt, by simp, hU1⟩
  have hV2 : ContDiff ℝ 2 V := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun ξ ↦ (hV_deriv ξ).differentiableAt, by simp, hV1⟩
  refine ⟨hU2, hV2, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [(hU_deriv ξ).deriv, (hdU_deriv ξ).deriv]; ring
  · rw [(hV_deriv ξ).deriv, (hdV_deriv ξ).deriv]; field_simp [hd]; ring

end SecondOrderCorrespondence

/-! ### 5. Sturm–Picone Nonexistence for Subcritical Wave Speeds -/

section SubcriticalNonexistence

/-- **Sturm–Picone nonexistence below the minimum wave speed**. Suppose `(U, V)` are global
profiles with `V ∈ C²(ℝ)` satisfying `0 ≤ V ξ` everywhere and solving
`c V'(ξ) = d V''(ξ) + V(ξ) g(U(ξ), V(ξ))`, where `0 < d`, `0 < c`, `0 < M`,
`c < 2 d √M`, `g` is continuous at `(u₁, 0)` with `g(u₁, 0) = d M`, `ξ ↦ g(U(ξ), V(ξ))` is
continuous, `U(ξ) → u₁`, and `V(ξ) → 0` as `ξ → -∞`. Then `V(ξ) = 0` for all `ξ : ℝ`. -/
theorem eq_zero_of_subcritical_waveSpeed {U V : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {c d M u₁ : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hM : 0 < M) (hspeed : c < 2 * d * Real.sqrt M)
    (hV_cd : ContDiff ℝ 2 V)
    (hg_at : ContinuousAt (Function.uncurry g) (u₁, 0))
    (hg_comp : Continuous (fun ξ ↦ g (U ξ) (V ξ)))
    (hg_lim : g u₁ 0 = d * M)
    (hV_ode : ∀ ξ : ℝ, c * deriv V ξ = d * deriv (deriv V) ξ + V ξ * g (U ξ) (V ξ))
    (hU_bot : Tendsto U atBot (𝓝 u₁)) (hV_bot : Tendsto V atBot (𝓝 0))
    (hV_nn : ∀ ξ : ℝ, 0 ≤ V ξ) :
    ∀ ξ : ℝ, V ξ = 0 := by
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable (by simp)
  have hVd_diff : Differentiable ℝ (deriv V) := hV_cd.differentiable_deriv_two
  let μ : ℝ := -(c / (2 * d))
  let Vt : ℝ → ℝ := fun ξ ↦ Real.exp (μ * ξ) * V ξ
  let Vt' : ℝ → ℝ := fun ξ ↦ Real.exp (μ * ξ) * (deriv V ξ + μ * V ξ)
  let q₂ : ℝ → ℝ := fun ξ ↦ g (U ξ) (V ξ) / d - c ^ 2 / (4 * d ^ 2)
  have hVt_deriv : ∀ ξ : ℝ, HasDerivAt Vt (Vt' ξ) ξ := fun ξ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * ξ)) ξ := by
      simpa [mul_comm] using ((hasDerivAt_id' ξ).const_mul μ).exp
    refine (hexp.mul (hV_diff ξ).hasDerivAt).congr_deriv ?_
    dsimp only [Vt, Vt']; ring
  have hVt'_deriv : ∀ ξ : ℝ, HasDerivAt Vt' (-(q₂ ξ * Vt ξ)) ξ := fun ξ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * ξ)) ξ := by
      simpa [mul_comm] using ((hasDerivAt_id' ξ).const_mul μ).exp
    have hfac : HasDerivAt (fun s : ℝ ↦ deriv V s + μ * V s)
        (deriv (deriv V) ξ + μ * deriv V ξ) ξ :=
      (hVd_diff ξ).hasDerivAt.add ((hV_diff ξ).hasDerivAt.const_mul μ)
    refine (hexp.mul hfac).congr_deriv ?_
    have hode := hV_ode ξ
    have hd0 : d ≠ 0 := hd.ne'
    have hdd : d * deriv (deriv V) ξ = c * deriv V ξ - V ξ * g (U ξ) (V ξ) := by linarith
    dsimp only [Vt, Vt', q₂]
    calc (μ * Real.exp (μ * ξ)) * (deriv V ξ + μ * V ξ) +
          Real.exp (μ * ξ) * (deriv (deriv V) ξ + μ * deriv V ξ)
        = Real.exp (μ * ξ) * (deriv (deriv V) ξ + 2 * μ * deriv V ξ + μ ^ 2 * V ξ) := by ring
      _ = Real.exp (μ * ξ) * (d * deriv (deriv V) ξ + 2 * d * μ * deriv V ξ +
            d * μ ^ 2 * V ξ) / d := by field_simp [hd0]
      _ = Real.exp (μ * ξ) * ((c * deriv V ξ - V ξ * g (U ξ) (V ξ)) +
            2 * d * (-(c / (2 * d))) * deriv V ξ +
            d * (-(c / (2 * d))) ^ 2 * V ξ) / d := by rw [hdd]
      _ = -((g (U ξ) (V ξ) / d - c ^ 2 / (4 * d ^ 2)) * (Real.exp (μ * ξ) * V ξ)) := by
            field_simp [hd0]; ring
  have hVt_sl : ∀ S : Set ℝ, IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ Vt Vt' S :=
    fun S ↦ isSturmLiouvilleSolOn_iff.mpr fun ξ _ ↦
      ⟨zero_lt_one, by simpa only [div_one] using (hVt_deriv ξ).hasDerivWithinAt,
        (hVt'_deriv ξ).hasDerivWithinAt⟩
  have hq₂_cont : Continuous q₂ := (hg_comp.div_const d).sub continuous_const
  by_cases hzero : ∃ ξ₀ : ℝ, V ξ₀ = 0
  · obtain ⟨ξ₀, hVξ₀⟩ := hzero
    have hmin : IsLocalMin V ξ₀ :=
      Filter.Eventually.of_forall fun ξ ↦ by rw [hVξ₀]; exact hV_nn ξ
    have hdVξ₀ : deriv V ξ₀ = 0 := hmin.deriv_eq_zero
    have hVtξ₀ : Vt ξ₀ = 0 := by simp [Vt, hVξ₀]
    have hVt'ξ₀ : Vt' ξ₀ = 0 := by simp [Vt', hVξ₀, hdVξ₀]
    intro ξ
    have hV_Icc := eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const hq₂_cont.continuousOn
      (hVt_sl (Icc (min ξ ξ₀) (max ξ ξ₀))) ⟨min_le_right ξ ξ₀, le_max_right ξ ξ₀⟩
      hVtξ₀ hVt'ξ₀ ξ ⟨min_le_left ξ ξ₀, le_max_left ξ ξ₀⟩
    exact (mul_eq_zero.mp hV_Icc.1).resolve_left (Real.exp_ne_zero _)
  · push Not at hzero
    exfalso
    have hc_sq_lt : c ^ 2 < 4 * d ^ 2 * M := by
      have hsq : c ^ 2 < (2 * d * Real.sqrt M) ^ 2 :=
        sq_lt_sq' (by linarith [hc, Real.sqrt_pos.mpr hM]) hspeed
      rwa [mul_pow, mul_pow, Real.sq_sqrt hM.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    have hL_pos : 0 < M - c ^ 2 / (4 * d ^ 2) := by
      rw [sub_pos, div_lt_iff₀ (by positivity)]
      linarith
    let L : ℝ := M - c ^ 2 / (4 * d ^ 2)
    let ω : ℝ := Real.sqrt (L / 2)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (half_pos hL_pos)
    have hω_sq : ω ^ 2 = L / 2 := Real.sq_sqrt (half_pos hL_pos).le
    have hq₂_bot : Tendsto q₂ atBot (𝓝 L) := by
      have hg_tend : Tendsto (fun ξ ↦ g (U ξ) (V ξ)) atBot (𝓝 (d * M)) := by
        rw [← hg_lim]
        exact hg_at.tendsto.comp (hU_bot.prodMk_nhds hV_bot)
      have hdiv : Tendsto (fun ξ ↦ g (U ξ) (V ξ) / d) atBot (𝓝 M) := by
        have h := hg_tend.div_const d
        rwa [mul_div_cancel_left₀ M hd.ne'] at h
      simpa only [q₂, L] using hdiv.sub tendsto_const_nhds
    obtain ⟨ξs, hξs⟩ :=
      (hq₂_bot.eventually (Ioi_mem_nhds (show ω ^ 2 < L by linarith))).exists_forall_of_atBot
    let a : ℝ := ξs - Real.pi / ω - 1
    let b : ℝ := ξs - 1
    have hab : a < b := by
      have hpi_ω : 0 < Real.pi / ω := div_pos Real.pi_pos hω_pos
      dsimp only [a, b]; linarith
    let u : ℝ → ℝ := fun t ↦ Real.sin (ω * (t - a))
    let u₁ : ℝ → ℝ := fun t ↦ ω * Real.cos (ω * (t - a))
    have hu_sl : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ ω ^ 2) u u₁ (Icc a b) :=
      isSturmLiouvilleSolOn_iff.mpr fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ ω * (s - a)) ω t := by
          simpa only [mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul ω
        have hsin : HasDerivAt u (u₁ t) t := by
          simpa only [u, u₁, Function.comp_def] using
            ((Real.hasDerivAt_sin (ω * (t - a))).comp t hlin).congr_deriv (by ring)
        have hcos : HasDerivAt u₁ (-(ω ^ 2 * u t)) t := by
          simpa only [u, u₁, Function.comp_def] using
            (((Real.hasDerivAt_cos (ω * (t - a))).comp t hlin).const_mul ω).congr_deriv (by ring)
        exact ⟨zero_lt_one, by rw [div_one]; exact hsin.hasDerivWithinAt, hcos.hasDerivWithinAt⟩
    have hua : u a = 0 := by simp [u]
    have hub : u b = 0 := by
      have hba : b - a = Real.pi / ω := by dsimp only [a, b]; ring
      dsimp only [u]
      rw [hba, mul_div_cancel₀ _ hω_pos.ne', Real.sin_pi]
    have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hu_mid : u ((a + b) / 2) ≠ 0 := by
      have hmid_eq : ω * ((a + b) / 2 - a) = Real.pi / 2 := by
        have hba : b - a = Real.pi / ω := by dsimp only [a, b]; ring
        calc ω * ((a + b) / 2 - a) = ω * (b - a) / 2 := by ring
          _ = ω * (Real.pi / ω) / 2 := by rw [hba]
          _ = Real.pi / 2 := by rw [mul_div_cancel₀ _ hω_pos.ne']
      dsimp only [u]
      rw [hmid_eq, Real.sin_pi_div_two]
      exact one_ne_zero
    have hq_le : ∀ t ∈ Icc a b, ω ^ 2 ≤ q₂ t := fun t ht ↦
      (hξs t (by dsimp only [b] at ht; linarith [ht.2])).le
    have hq_lt : ω ^ 2 < q₂ ((a + b) / 2) :=
      hξs ((a + b) / 2) (by dsimp only [b] at hmid; linarith [hmid.2])
    obtain ⟨t, _, hVtt⟩ := exists_mem_Ioo_eq_zero_of_lt_q hab continuousOn_const continuousOn_const
      continuousOn_const hq₂_cont.continuousOn (fun _ _ ↦ le_rfl) hq_le hu_sl (hVt_sl (Icc a b))
      hua hub ⟨(a + b) / 2, hmid, hq_lt, hu_mid⟩
    exact hzero t ((mul_eq_zero.mp hVtt).resolve_left (Real.exp_ne_zero _))

end SubcriticalNonexistence

end ODE
