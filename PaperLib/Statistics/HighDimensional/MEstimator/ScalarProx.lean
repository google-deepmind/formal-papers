module

public import PaperLib.Analysis.Variational.MoreauDecomposition

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Differentiability

/-!
# Scalar Proximal Operators and Scaled Huber Calculus

Scalar proximal operators `ProbabilityTheory.scalarProx` for real-valued convex functions on `ℝ`,
their global optimality, uniqueness, subgradient characterization, `1`-Lipschitz nonexpansiveness,
Lipschitz residual bounds, closed-form soft thresholding (`κ * |u|`), self-contained scalar Huber
loss and derivative calculus (`ProbabilityTheory.scalarHuberLoss`,
`ProbabilityTheory.scalarHuberDeriv`), and closed-form scaled Huber proximal residuals.

## Main declarations

* `ProbabilityTheory.scalarProx`, `ProbabilityTheory.scalarProx_def`,
  `ProbabilityTheory.isMinOn_scalarProx`, `ProbabilityTheory.scalarProx_le`,
  `ProbabilityTheory.eq_scalarProx_iff_isMinOn`, `ProbabilityTheory.scalarProx_unique`,
  `ProbabilityTheory.sub_scalarProx_mem_subdifferential`,
  `ProbabilityTheory.eq_scalarProx_of_subgradient`,
  `ProbabilityTheory.lipschitzWith_scalarProx`,
  `ProbabilityTheory.lipschitzWith_id_sub_scalarProx`,
  `ProbabilityTheory.abs_sub_scalarProx_le`, `ProbabilityTheory.abs_sub_scalarProx_mul_le`.
* `ProbabilityTheory.scalarProx_mul_abs`, `ProbabilityTheory.sub_scalarProx_mul_abs`.
* `ProbabilityTheory.scalarHuberLoss`, `ProbabilityTheory.scalarHuberLoss_def`,
  `ProbabilityTheory.scalarHuberLoss_of_abs_le`, `ProbabilityTheory.scalarHuberLoss_of_lt_abs`,
  `ProbabilityTheory.scalarHuberLoss_zero_left`, `ProbabilityTheory.scalarHuberLoss_zero_right`,
  `ProbabilityTheory.scalarHuberLoss_neg`, `ProbabilityTheory.scalarHuberLoss_nonneg`,
  `ProbabilityTheory.scalarHuberLoss_mul`.
* `ProbabilityTheory.scalarHuberDeriv`, `ProbabilityTheory.scalarHuberDeriv_def`,
  `ProbabilityTheory.scalarHuberDeriv_zero_left`, `ProbabilityTheory.scalarHuberDeriv_zero_right`,
  `ProbabilityTheory.scalarHuberDeriv_of_abs_le`, `ProbabilityTheory.scalarHuberDeriv_of_le`,
  `ProbabilityTheory.scalarHuberDeriv_of_le_neg`, `ProbabilityTheory.abs_scalarHuberDeriv_le`,
  `ProbabilityTheory.monotone_scalarHuberDeriv`.
* `ProbabilityTheory.hasDerivAt_scalarHuberLoss`,
  `ProbabilityTheory.differentiable_scalarHuberLoss`, `ProbabilityTheory.deriv_scalarHuberLoss`,
  `ProbabilityTheory.convexOn_scalarHuberLoss`, `ProbabilityTheory.lipschitzWith_scalarHuberLoss`.
* `ProbabilityTheory.sub_scalarProx_mul_scalarHuberLoss`.

## Formalization notes

None.

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Scalar proximal operator and Huber / absolute-value formulas -/

/-- Scalar proximal operator `prox_f(x) = argmin_{u ∈ ℝ} ((x - u) ^ 2 / 2 + f u)`, defined via
`TauCeti.proximalMap` at unit step size. -/
def scalarProx (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  TauCeti.proximalMap (fun u : ℝ ↦ (f u : EReal)) 1 x

/-- Definitional unfolding of `scalarProx`. -/
theorem scalarProx_def (f : ℝ → ℝ) (x : ℝ) :
    scalarProx f x = TauCeti.proximalMap (fun u : ℝ ↦ (f u : EReal)) 1 x := by rfl

private lemma convex_epigraph_coe_of_convexOn {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) :
    Convex ℝ {p : ℝ × ℝ | (f p.1 : EReal) ≤ p.2} := by
  simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (E := ℝ) (Ω := univ) (u := f)).1 hconv

private lemma lowerSemicontinuous_coe_of_convexOn {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) :
    LowerSemicontinuous (fun u : ℝ ↦ (f u : EReal)) :=
  (continuous_coe_real_ereal.comp
    (continuousOn_univ.1 (hconv.continuousOn isOpen_univ))).lowerSemicontinuous

private lemma mem_resolvent_one_iff_forall_le {f : ℝ → ℝ} {x p : ℝ} :
    p ∈ TauCeti.moreauYosidaResolvent (fun u : ℝ ↦ (f u : EReal)) 1 x ↔
      ∀ u : ℝ, (x - p) ^ 2 / 2 + f p ≤ (x - u) ^ 2 / 2 + f u := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun u ↦ ?_
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, NNReal.coe_one, mul_one,
    Real.dist_eq, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith

/-- For convex `f : ℝ → ℝ`, `scalarProx f x` globally minimizes `u ↦ (x - u) ^ 2 / 2 + f u`. -/
theorem isMinOn_scalarProx {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) (x : ℝ) :
    IsMinOn (fun u : ℝ ↦ (x - u) ^ 2 / 2 + f u) univ (scalarProx f x) := by
  rw [isMinOn_univ_iff, ← mem_resolvent_one_iff_forall_le, scalarProx_def]
  exact TauCeti.proximalMap_mem_moreauYosidaResolvent (TauCeti.isProper_coe f)
    (convex_epigraph_coe_of_convexOn hconv) (lowerSemicontinuous_coe_of_convexOn hconv)
    zero_lt_one x

/-- Pointwise optimality inequality for `scalarProx f x` when `f` is convex on `ℝ`. -/
theorem scalarProx_le {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) (x u : ℝ) :
    (x - scalarProx f x) ^ 2 / 2 + f (scalarProx f x) ≤ (x - u) ^ 2 / 2 + f u :=
  isMinOn_univ_iff.1 (isMinOn_scalarProx hconv x) u

/-- Strong quadratic optimality characterization: for convex `f`, `p = scalarProx f x` iff `p`
globally minimizes `u ↦ (x - u) ^ 2 / 2 + f u`. -/
theorem eq_scalarProx_iff_isMinOn {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) {x p : ℝ} :
    p = scalarProx f x ↔ IsMinOn (fun u : ℝ ↦ (x - u) ^ 2 / 2 + f u) univ p := by
  rw [scalarProx_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (TauCeti.isProper_coe f) (convex_epigraph_coe_of_convexOn hconv)
    (lowerSemicontinuous_coe_of_convexOn hconv) zero_lt_one,
    mem_resolvent_one_iff_forall_le, isMinOn_univ_iff]

/-- Uniqueness of the scalar proximal minimizer for convex `f`. -/
theorem scalarProx_unique {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) {x p : ℝ}
    (hp : ∀ u : ℝ, (x - p) ^ 2 / 2 + f p ≤ (x - u) ^ 2 / 2 + f u) :
    p = scalarProx f x :=
  (eq_scalarProx_iff_isMinOn hconv).2 (isMinOn_univ_iff.2 hp)

/-- Subgradient optimality characterization of `scalarProx`: for convex `f`, `x - scalarProx f x`
is a subgradient of `f` at `scalarProx f x`. -/
theorem sub_scalarProx_mem_subdifferential {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) (x : ℝ) :
    ∀ u : ℝ, f (scalarProx f x) + (x - scalarProx f x) * (u - scalarProx f x) ≤ f u := by
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe f)
    (convex_epigraph_coe_of_convexOn hconv) (lowerSemicontinuous_coe_of_convexOn hconv)
    zero_lt_one x
  rw [TauCeti.mem_subdifferential_coe_iff] at hmem
  intro u; have hu := hmem u
  simp only [NNReal.coe_one, inv_one, one_smul, innerₗ_apply_apply, RCLike.inner_apply,
    conj_trivial] at hu
  rw [← scalarProx_def] at hu; linarith

/-- Conversely, if `x - p` is a subgradient of convex `f` at `p`, then `p = scalarProx f x`. -/
theorem eq_scalarProx_of_subgradient {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) {x p : ℝ}
    (hp : ∀ u : ℝ, f p + (x - p) * (u - p) ≤ f u) :
    p = scalarProx f x := by
  refine scalarProx_unique hconv fun u ↦ ?_
  nlinarith [hp u, sq_nonneg (u - p)]

/-- The scalar proximal operator `scalarProx f` is `1`-Lipschitz (nonexpansive) for convex `f`. -/
theorem lipschitzWith_scalarProx {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) :
    LipschitzWith 1 (scalarProx f) :=
  TauCeti.lipschitzWith_proximalMap (TauCeti.isProper_coe f)
    (convex_epigraph_coe_of_convexOn hconv) (lowerSemicontinuous_coe_of_convexOn hconv) zero_lt_one

/-- Nonexpansiveness of the proximal residual `x ↦ x - scalarProx f x` for convex `f`. -/
theorem lipschitzWith_id_sub_scalarProx {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) :
    LipschitzWith 1 (fun x : ℝ ↦ x - scalarProx f x) :=
  TauCeti.lipschitzWith_id_sub_proximalMap (TauCeti.isProper_coe f)
    (convex_epigraph_coe_of_convexOn hconv) (lowerSemicontinuous_coe_of_convexOn hconv) zero_lt_one

/-- If `f` is convex and `K`-Lipschitz on `ℝ`, then `|x - scalarProx f x| ≤ K` everywhere. -/
theorem abs_sub_scalarProx_le {f : ℝ → ℝ} {K : ℝ≥0} (hconv : ConvexOn ℝ univ f)
    (hLip : LipschitzWith K f) (x : ℝ) :
    |x - scalarProx f x| ≤ K := by
  set p := scalarProx f x
  rcases eq_or_ne (x - p) 0 with h0 | hne
  · simp [p, h0]
  · have hpos : 0 < |x - p| := abs_pos.2 hne
    set u := p + (x - p) / |x - p|
    have hsub := sub_scalarProx_mem_subdifferential hconv x u
    have hdist : |f u - f p| ≤ (K : ℝ) * |u - p| := by
      simpa [Real.dist_eq] using hLip.dist_le_mul u p
    have hup : u - p = (x - p) / |x - p| := by simp [u]
    have habs_up : |u - p| = 1 := by rw [hup, abs_div, abs_abs, div_self hpos.ne']
    have hprod : (x - p) * (u - p) = |x - p| := by
      rw [hup, mul_div_assoc', ← sq, ← sq_abs, sq, mul_div_cancel_right₀ _ hpos.ne']
    rw [hprod] at hsub; rw [habs_up, mul_one] at hdist
    linarith [le_abs_self (f u - f p)]

/-- If `ρ` is convex and `L`-Lipschitz with `0 ≤ κ` and `0 ≤ L`, then
`|x - scalarProx (fun u ↦ κ * ρ u) x| ≤ κ * L`. -/
theorem abs_sub_scalarProx_mul_le {ρ : ℝ → ℝ} {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ) (x : ℝ) :
    |x - scalarProx (fun u ↦ κ * ρ u) x| ≤ κ * L := by
  have hconv' : ConvexOn ℝ univ (fun u ↦ κ * ρ u) := hconv.smul hκ
  have hLip' : LipschitzWith ⟨κ * L, mul_nonneg hκ hL⟩ (fun u ↦ κ * ρ u) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have huv : |ρ u - ρ v| ≤ L * |u - v| := by
      have h0 := hLip.dist_le_mul u v
      rw [Real.dist_eq, Real.dist_eq] at h0
      exact h0
    simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hκ]
    calc κ * |ρ u - ρ v| ≤ κ * (L * |u - v|) := mul_le_mul_of_nonneg_left huv hκ
      _ = (⟨κ * L, mul_nonneg hκ hL⟩ : ℝ≥0) * |u - v| := (mul_assoc κ L |u - v|).symm
  exact abs_sub_scalarProx_le hconv' hLip' x

private lemma convexOn_univ_abs : ConvexOn ℝ univ (abs : ℝ → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Closed-form proximal operator of `u ↦ κ * |u|` for `0 ≤ κ`: soft thresholding at `κ`. -/
theorem scalarProx_mul_abs {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) :
    scalarProx (fun u ↦ κ * |u|) x =
      if |x| ≤ κ then 0 else if κ < x then x - κ else x + κ := by
  have hconv : ConvexOn ℝ univ (fun u : ℝ ↦ κ * |u|) := convexOn_univ_abs.smul hκ
  symm; refine eq_scalarProx_of_subgradient hconv fun u ↦ ?_
  split_ifs with h1 h2
  · simp only [abs_zero, mul_zero, zero_add, sub_zero]
    exact (le_abs_self _).trans ((abs_mul x u).le.trans
      (mul_le_mul_of_nonneg_right h1 (abs_nonneg u)))
  · rw [abs_of_pos (sub_pos.2 h2), show x - (x - κ) = κ by ring]; nlinarith [le_abs_self u]
  · have hxle : x ≤ -κ := by
      rcases le_total 0 x with hx0 | hx0
      · exact False.elim (h1 (by rw [abs_of_nonneg hx0]; exact not_lt.1 h2))
      · rw [abs_of_nonpos hx0] at h1; linarith
    rw [abs_of_nonpos (by linarith), show x - (x + κ) = -κ by ring]; nlinarith [neg_le_abs u]

/-- Proximal residual of `u ↦ κ * |u|` for `0 ≤ κ`: clipping to `[-κ, κ]`. -/
theorem sub_scalarProx_mul_abs {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) :
    x - scalarProx (fun u ↦ κ * |u|) x = max (-κ) (min κ x) := by
  rw [scalarProx_mul_abs hκ]; split_ifs with h1 h2
  · rcases abs_le.1 h1 with ⟨hlo, hhi⟩; rw [sub_zero, min_eq_right hhi, max_eq_right hlo]
  · rw [min_eq_left h2.le, max_eq_right (by linarith)]; ring
  · have hxle : x ≤ -κ := by
      rcases le_total 0 x with hx0 | hx0
      · exact False.elim (h1 (by rw [abs_of_nonneg hx0]; exact not_lt.1 h2))
      · rw [abs_of_nonpos hx0] at h1; linarith
    rw [min_eq_right (by linarith), max_eq_left hxle]; ring

/-! ### 2. Scalar Huber loss, derivative calculus, and proximal residual -/

/-- Symmetric scalar Huber loss with quadratic-to-linear threshold `lam` at `x`:
`(1 / 2) * x ^ 2` when `|x| ≤ lam` and `lam * (|x| - (1 / 2) * lam)` when `lam < |x|`. -/
def scalarHuberLoss (lam x : ℝ) : ℝ :=
  if |x| ≤ lam then (1 / 2) * x ^ 2 else lam * (|x| - (1 / 2) * lam)

/-- Definitional unfolding of `ProbabilityTheory.scalarHuberLoss`. -/
theorem scalarHuberLoss_def (lam x : ℝ) :
    scalarHuberLoss lam x =
      if |x| ≤ lam then (1 / 2) * x ^ 2 else lam * (|x| - (1 / 2) * lam) := by rfl

/-- In the quadratic region `|x| ≤ lam`, `scalarHuberLoss lam x = (1 / 2) * x ^ 2`. -/
@[simp, grind =]
theorem scalarHuberLoss_of_abs_le {lam x : ℝ} (h : |x| ≤ lam) :
    scalarHuberLoss lam x = (1 / 2) * x ^ 2 := by
  simp only [scalarHuberLoss_def, h, ↓reduceIte]

/-- In the linear tail region `lam < |x|`,
`scalarHuberLoss lam x = lam * (|x| - (1 / 2) * lam)`. -/
@[grind =]
theorem scalarHuberLoss_of_lt_abs {lam x : ℝ} (h : lam < |x|) :
    scalarHuberLoss lam x = lam * (|x| - (1 / 2) * lam) := by
  simp only [scalarHuberLoss_def, not_le.mpr h, ↓reduceIte]

/-- At threshold `lam = 0`, `scalarHuberLoss 0 x = 0`. -/
@[simp]
theorem scalarHuberLoss_zero_left (x : ℝ) : scalarHuberLoss 0 x = 0 := by
  rcases le_or_gt |x| 0 with h | h
  · rw [scalarHuberLoss_of_abs_le h, abs_eq_zero.mp (le_antisymm h (abs_nonneg x))]; ring
  · rw [scalarHuberLoss_of_lt_abs h]; ring

/-- At `x = 0`, `scalarHuberLoss lam 0 = 0` whenever `0 ≤ lam`. -/
theorem scalarHuberLoss_zero_right {lam : ℝ} (hlam : 0 ≤ lam) : scalarHuberLoss lam 0 = 0 := by
  rw [scalarHuberLoss_of_abs_le (by simpa using hlam)]; ring

/-- Even symmetry of `scalarHuberLoss lam`. -/
@[simp]
theorem scalarHuberLoss_neg (lam x : ℝ) : scalarHuberLoss lam (-x) = scalarHuberLoss lam x := by
  simp [scalarHuberLoss_def]

/-- For `0 ≤ lam`, `scalarHuberLoss lam x` is nonnegative for all `x`. -/
theorem scalarHuberLoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    0 ≤ scalarHuberLoss lam x := by
  rcases le_or_gt |x| lam with h | h
  · rw [scalarHuberLoss_of_abs_le h]; positivity
  · rw [scalarHuberLoss_of_lt_abs h]; exact mul_nonneg hlam (by linarith)

/-- Quadratic homogeneity of `scalarHuberLoss` under nonnegative joint rescaling of `(lam, x)`. -/
theorem scalarHuberLoss_mul {c : ℝ} (hc : 0 ≤ c) (lam x : ℝ) :
    scalarHuberLoss (c * lam) (c * x) = c ^ 2 * scalarHuberLoss lam x := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · simp only [scalarHuberLoss_def, abs_mul, abs_of_pos hc_pos, mul_le_mul_iff_right₀ hc_pos]
    split_ifs <;> ring

/-- Clipped linear Huber derivative `min lam (max (-lam) x)`. -/
def scalarHuberDeriv (lam x : ℝ) : ℝ :=
  min lam (max (-lam) x)

/-- Definitional unfolding of `ProbabilityTheory.scalarHuberDeriv`. -/
theorem scalarHuberDeriv_def (lam x : ℝ) :
    scalarHuberDeriv lam x = min lam (max (-lam) x) := by rfl

/-- At threshold `lam = 0`, `scalarHuberDeriv 0 x = 0`. -/
@[simp]
theorem scalarHuberDeriv_zero_left (x : ℝ) : scalarHuberDeriv 0 x = 0 := by
  rw [scalarHuberDeriv_def, neg_zero]
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, min_eq_left h]
  · rw [max_eq_left h, min_self]

/-- At `x = 0`, `scalarHuberDeriv lam 0 = 0` whenever `0 ≤ lam`. -/
theorem scalarHuberDeriv_zero_right {lam : ℝ} (hlam : 0 ≤ lam) :
    scalarHuberDeriv lam 0 = 0 := by
  rw [scalarHuberDeriv_def, max_eq_right (neg_nonpos.mpr hlam), min_eq_right hlam]

/-- In the interior region `|x| ≤ lam`, `scalarHuberDeriv lam x = x`. -/
@[simp, grind =]
theorem scalarHuberDeriv_of_abs_le {lam x : ℝ} (h : |x| ≤ lam) :
    scalarHuberDeriv lam x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rw [scalarHuberDeriv_def, max_eq_right h₁, min_eq_right h₂]

/-- In the upper tail `lam ≤ x` (with `0 ≤ lam`), `scalarHuberDeriv lam x = lam`. -/
theorem scalarHuberDeriv_of_le {lam x : ℝ} (hlam : 0 ≤ lam) (h : lam ≤ x) :
    scalarHuberDeriv lam x = lam := by
  rw [scalarHuberDeriv_def, max_eq_right (by linarith), min_eq_left h]

/-- In the lower tail `x ≤ -lam` (with `0 ≤ lam`), `scalarHuberDeriv lam x = -lam`. -/
theorem scalarHuberDeriv_of_le_neg {lam x : ℝ} (hlam : 0 ≤ lam) (h : x ≤ -lam) :
    scalarHuberDeriv lam x = -lam := by
  rw [scalarHuberDeriv_def, max_eq_left h, min_eq_right (by linarith)]

/-- Uniform magnitude bound `|scalarHuberDeriv lam x| ≤ lam` for `0 ≤ lam`. -/
theorem abs_scalarHuberDeriv_le {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    |scalarHuberDeriv lam x| ≤ lam := by
  rw [scalarHuberDeriv_def, abs_le]
  exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

/-- `scalarHuberDeriv lam` is monotone nondecreasing on `ℝ` for every `lam : ℝ`. -/
theorem monotone_scalarHuberDeriv (lam : ℝ) : Monotone (scalarHuberDeriv lam) :=
  fun _ _ hxy ↦ min_le_min_left lam (max_le_max_left (-lam) hxy)

private lemma hasDerivAt_scalarHuberLoss_pos_threshold {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (scalarHuberLoss lam) lam lam := by
  have hleft : HasDerivWithinAt (scalarHuberLoss lam) lam (Iic lam) lam := by
    have hquad : HasDerivWithinAt (fun x : ℝ ↦ (1 / 2) * x ^ 2) lam (Iic lam) lam := by
      have hd := (hasDerivAt_pow 2 lam).const_mul (1 / 2)
      convert hd.hasDerivWithinAt using 1; ring
    refine hquad.congr_of_eventuallyEq ?_
      (by rw [scalarHuberLoss_of_abs_le (by rw [abs_of_pos hlam])])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_self hlam)), self_mem_nhdsWithin]
      with x (hx_gt : -lam < x) (hx_le : x ≤ lam)
    exact scalarHuberLoss_of_abs_le (abs_le.mpr ⟨hx_gt.le, hx_le⟩)
  have hright : HasDerivWithinAt (scalarHuberLoss lam) lam (Ici lam) lam := by
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ lam * (x - (1 / 2) * lam)) lam (Ici lam) lam := by
      simpa using (((hasDerivAt_id lam).sub_const ((1 / 2) * lam)).const_mul lam).hasDerivWithinAt
    refine hlin.congr (fun x (hx : lam ≤ x) ↦ ?_)
      (by rw [scalarHuberLoss_of_abs_le (by rw [abs_of_pos hlam])]; ring)
    rcases hx.eq_or_lt with rfl | hlt
    · rw [scalarHuberLoss_of_abs_le (by rw [abs_of_pos hlam])]; ring
    · have habs : |x| = x := abs_of_pos (hlam.trans hlt)
      rw [scalarHuberLoss_of_lt_abs (habs.symm ▸ hlt), habs]
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact hleft.union hright

/-- For `0 ≤ lam`, `scalarHuberLoss lam` has derivative `scalarHuberDeriv lam x` everywhere. -/
theorem hasDerivAt_scalarHuberLoss {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    HasDerivAt (scalarHuberLoss lam) (scalarHuberDeriv lam x) x := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hzero : scalarHuberLoss 0 = fun _ ↦ (0 : ℝ) := funext scalarHuberLoss_zero_left
    rw [hzero, scalarHuberDeriv_zero_left]; exact hasDerivAt_const x 0
  · rcases lt_trichotomy |x| lam with hlt | heq | hgt
    · rw [scalarHuberDeriv_of_abs_le hlt.le]
      have hquad : HasDerivAt (fun t : ℝ ↦ (1 / 2) * t ^ 2) x x := by
        convert (hasDerivAt_pow 2 x).const_mul (1 / 2) using 1; ring
      obtain ⟨h₁, h₂⟩ := abs_lt.mp hlt
      refine hquad.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h₁ h₂] with t ht
      exact scalarHuberLoss_of_abs_le (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
    · rcases (abs_eq hlam_pos.le).mp heq with rfl | rfl
      · rw [scalarHuberDeriv_of_le hlam_pos.le le_rfl]
        exact hasDerivAt_scalarHuberLoss_pos_threshold hlam_pos
      · rw [scalarHuberDeriv_of_le_neg hlam_pos.le le_rfl]
        have hpos_neg : HasDerivAt (scalarHuberLoss lam) lam (- -lam) := by
          simpa using hasDerivAt_scalarHuberLoss_pos_threshold hlam_pos
        have hcomp := hpos_neg.comp (-lam) (hasDerivAt_neg (-lam))
        have hfun : (scalarHuberLoss lam ∘ Neg.neg) = scalarHuberLoss lam :=
          funext (scalarHuberLoss_neg lam)
        rw [hfun, mul_neg_one] at hcomp; exact hcomp
    · rcases lt_or_gt_of_ne (fun h0 : x = 0 ↦ by simp [h0, hlam_pos.not_gt] at hgt)
        with hneg | hpos
      · have hxlam : x < -lam := by rw [abs_of_neg hneg] at hgt; linarith
        rw [scalarHuberDeriv_of_le_neg hlam_pos.le hxlam.le]
        have hlin : HasDerivAt (fun t : ℝ ↦ lam * (-t - (1 / 2) * lam)) (-lam) x := by
          convert ((hasDerivAt_neg x).sub_const ((1 / 2) * lam)).const_mul lam using 1; ring
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hxlam] with t (ht : t < -lam)
        have htneg : t < 0 := ht.trans (neg_lt_zero.mpr hlam_pos)
        have htabs : lam < |t| := by rw [abs_of_neg htneg]; linarith
        rw [scalarHuberLoss_of_lt_abs htabs, abs_of_neg htneg]
      · have hlamx : lam < x := by rwa [abs_of_pos hpos] at hgt
        rw [scalarHuberDeriv_of_le hlam_pos.le hlamx.le]
        have hlin : HasDerivAt (fun t : ℝ ↦ lam * (t - (1 / 2) * lam)) lam x := by
          simpa using ((hasDerivAt_id x).sub_const ((1 / 2) * lam)).const_mul lam
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hlamx] with t (ht : lam < t)
        have htpos : 0 < t := hlam_pos.trans ht
        have htabs : lam < |t| := by rwa [abs_of_pos htpos]
        rw [scalarHuberLoss_of_lt_abs htabs, abs_of_pos htpos]

/-- `scalarHuberLoss lam` is everywhere differentiable on `ℝ` for `0 ≤ lam`. -/
theorem differentiable_scalarHuberLoss {lam : ℝ} (hlam : 0 ≤ lam) :
    Differentiable ℝ (scalarHuberLoss lam) :=
  fun x ↦ (hasDerivAt_scalarHuberLoss hlam x).differentiableAt

/-- Exact derivative of `scalarHuberLoss lam` for `0 ≤ lam`:
`deriv (scalarHuberLoss lam) x = scalarHuberDeriv lam x`. -/
@[simp]
theorem deriv_scalarHuberLoss {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    deriv (scalarHuberLoss lam) x = scalarHuberDeriv lam x :=
  (hasDerivAt_scalarHuberLoss hlam x).deriv

/-- For `0 ≤ lam`, `scalarHuberLoss lam` is convex on `ℝ`. -/
theorem convexOn_scalarHuberLoss {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ univ (scalarHuberLoss lam) := by
  refine Monotone.convexOn_univ_of_deriv (differentiable_scalarHuberLoss hlam) ?_
  rw [funext (deriv_scalarHuberLoss hlam)]
  exact monotone_scalarHuberDeriv lam

/-- For `0 ≤ lam`, `scalarHuberLoss lam` is globally `lam`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_scalarHuberLoss {lam : ℝ} (hlam : 0 ≤ lam) :
    LipschitzWith ⟨lam, hlam⟩ (scalarHuberLoss lam) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_scalarHuberLoss hlam) fun x ↦ ?_
  change |deriv (scalarHuberLoss lam) x| ≤ lam
  rw [deriv_scalarHuberLoss hlam x]
  exact abs_scalarHuberDeriv_le hlam x

private lemma convexOn_tangent_le {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) {x f' : ℝ}
    (hd : HasDerivAt f f' x) (u : ℝ) :
    f x + f' * (u - x) ≤ f u := by
  rcases lt_trichotomy u x with hlt | rfl | hgt
  · have hsl := ConvexOn.slope_le_of_hasDerivAt hconv (mem_univ u) (mem_univ x) hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at hsl
    linarith
  · simp
  · have hsl := ConvexOn.deriv_le_slope hconv (mem_univ x) (mem_univ u) hgt hd.differentiableAt
    rw [hd.deriv, slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at hsl
    linarith

/-- Closed-form proximal residual of the scaled Huber loss `scalarHuberLoss lam`:
`x - scalarProx (fun u ↦ κ * scalarHuberLoss lam u) x =
  κ * lam * max (-1) (min 1 (x / (lam * (1 + κ))))`
for all `0 < lam`, `0 < κ`, and `x : ℝ`. -/
theorem sub_scalarProx_mul_scalarHuberLoss {lam κ : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (x : ℝ) :
    x - scalarProx (fun u ↦ κ * scalarHuberLoss lam u) x =
      κ * lam * max (-1) (min 1 (x / (lam * (1 + κ)))) := by
  have hconv_h := convexOn_scalarHuberLoss hlam.le
  have hconv : ConvexOn ℝ univ (fun u ↦ κ * scalarHuberLoss lam u) := hconv_h.smul hκ.le
  set z := max (-1) (min 1 (x / (lam * (1 + κ))))
  set p := x - κ * lam * z
  suffices hp : p = scalarProx (fun u ↦ κ * scalarHuberLoss lam u) x by
    rw [← hp]; simp [p]
  have hz_eq : min lam (max (-lam) p) = lam * z := by
    have hden : 0 < lam * (1 + κ) := by positivity
    rcases le_or_gt (x / (lam * (1 + κ))) (-1) with hle | hgt
    · have hz1 : z = -1 := by
        dsimp only [z]
        rw [min_eq_right (hle.trans (by norm_num)), max_eq_left hle]
      have hx_le : x ≤ -lam * (1 + κ) := by
        have := (div_le_iff₀ hden).1 hle; linarith
      have hp_le : p ≤ -lam := by simp only [p, hz1]; linarith
      rw [hz1, max_eq_left hp_le, min_eq_right (by linarith)]; ring
    · rcases le_or_gt (x / (lam * (1 + κ))) 1 with hle1 | hgt1
      · have hz1 : z = x / (lam * (1 + κ)) := by
          dsimp only [z]
          rw [min_eq_right hle1, max_eq_right hgt.le]
        have hp_eq : p = lam * z := by
          simp only [p, hz1]; field_simp [hden.ne']; ring
        have hp_lo : -lam ≤ p := by
          rw [hp_eq, hz1]; nlinarith [mul_le_mul_of_nonneg_left hgt.le hlam.le]
        have hp_hi : p ≤ lam := by
          rw [hp_eq, hz1]; nlinarith [mul_le_mul_of_nonneg_left hle1 hlam.le]
        rw [max_eq_right hp_lo, min_eq_right hp_hi, hp_eq]
      · have hz1 : z = 1 := by
          dsimp only [z]
          rw [min_eq_left hgt1.le, max_eq_right (by norm_num)]
        have hx_gt : lam * (1 + κ) < x := by
          have := (lt_div_iff₀ hden).1 hgt1; linarith
        have hp_ge : lam ≤ p := by simp only [p, hz1]; linarith
        rw [hz1, max_eq_right (by linarith), min_eq_left hp_ge]; ring
  refine eq_scalarProx_of_subgradient hconv fun u ↦ ?_
  have hd : HasDerivAt (fun w ↦ κ * scalarHuberLoss lam w) (κ * (lam * z)) p := by
    rw [← hz_eq, ← scalarHuberDeriv_def]
    exact (hasDerivAt_scalarHuberLoss hlam.le p).const_mul κ
  have htan := convexOn_tangent_le hconv hd u
  have hxp : x - p = κ * (lam * z) := by simp only [p]; ring
  rwa [hxp]

end ProbabilityTheory

end

end
