/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Even-Order Two-Point Lidstone Boundary-Value Problems

Reusable analytical theory for two-point `(2m)`-th order Lidstone boundary-value problems on a
compact interval `[a, b]` (`a < b`), complementing the second-order Dirichlet theory in
`PaperLib.Analysis.ODE.DirichletBVP`.

## Main declarations

* Secant affine interpolant and Lidstone boundary predicates:
  `PaperLib.ODE.secantInterp`, `PaperLib.ODE.secantInterp_def`, `PaperLib.ODE.secantInterp_left`,
  `PaperLib.ODE.secantInterp_right`, `PaperLib.ODE.contDiff_secantInterp`,
  `PaperLib.ODE.hasDerivAt_secantInterp`, `PaperLib.ODE.iteratedDeriv_two_secantInterp`,
  `PaperLib.ODE.abs_secantInterp_le_max`, `PaperLib.ODE.IsHomogeneousLidstone`,
  `PaperLib.ODE.isHomogeneousLidstone_def`, `PaperLib.ODE.isHomogeneousLidstone_zero`,
  `PaperLib.ODE.isHomogeneousLidstone_succ_iff`, `PaperLib.ODE.isHomogeneousLidstone_zero_fn`,
  `PaperLib.ODE.IsHomogeneousLidstone.neg`, `PaperLib.ODE.IsHomogeneousLidstone.add`,
  `PaperLib.ODE.IsHomogeneousLidstone.sub`, `PaperLib.ODE.IsHomogeneousLidstone.const_mul`,
  `PaperLib.ODE.IsHomogeneousLidstone.step_down`, `PaperLib.ODE.HasLidstoneBoundary`,
  `PaperLib.ODE.hasLidstoneBoundary_def`,
  `PaperLib.ODE.isHomogeneousLidstone_iff_hasLidstoneBoundary_zero`,
  `PaperLib.ODE.isHomogeneousLidstone_sub_of_hasLidstoneBoundary`.
* Sharp second-order and iterated `(2m)`-th order Lidstone maximum-modulus enclosures:
  `PaperLib.ODE.abs_sub_secantInterp_le_quad`, `PaperLib.ODE.abs_le_max_add_sq_div_eight_mul`,
  `PaperLib.ODE.abs_le_lidstone_sum_of_iteratedDeriv_le`,
  `PaperLib.ODE.abs_le_of_isHomogeneousLidstone`,
  `PaperLib.ODE.abs_le_of_isHomogeneousLidstone_three`, `PaperLib.ODE.abs_le_lidstone_three_unit`.
* Contractive uniqueness and quantitative residual-boundary stability:
  `PaperLib.ODE.eqOn_Icc_of_lidstone_lipschitz`, `PaperLib.ODE.abs_sub_le_of_lidstone_residual`.
* Sixth-order Lidstone Green identity and dissipative uniqueness:
  `PaperLib.ODE.integral_iteratedDeriv_six_mul_eq_neg_integral_sq`,
  `PaperLib.ODE.eqOn_Icc_of_lidstone_three_dissipative`,
  `PaperLib.ODE.eqOn_Icc_of_lidstone_three_monotone`.
* Non-vacuity and sharpness witnesses:
  `PaperLib.ODE.exists_homogeneousLidstone_one_sharp`,
  `PaperLib.ODE.exists_resonant_homogeneousLidstone_three`.

## References

* Janavi Bhalala, B. Veena S. N. Rao, *Neural solver for sixth-order ordinary differential
  equations*, arXiv:2509.11541 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ODE

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Secant Affine Interpolant and Lidstone Boundary Predicates -/

section SecantAndBoundary

/-- Secant affine interpolant of `u : ℝ → ℝ` across the endpoints `a` and `b`:
`((b - x) / (b - a)) * u a + ((x - a) / (b - a)) * u b`. -/
@[expose]
noncomputable def secantInterp (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((b - x) / (b - a)) * u a + ((x - a) / (b - a)) * u b

/-- Definitional formula for `PaperLib.ODE.secantInterp`. -/
lemma secantInterp_def (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    secantInterp a b u x = ((b - x) / (b - a)) * u a + ((x - a) / (b - a)) * u b := rfl

@[simp, grind =]
lemma secantInterp_left {a b : ℝ} (hab : a < b) (u : ℝ → ℝ) :
    secantInterp a b u a = u a := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp [secantInterp_def, div_self hne]

@[simp, grind =]
lemma secantInterp_right {a b : ℝ} (hab : a < b) (u : ℝ → ℝ) :
    secantInterp a b u b = u b := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp [secantInterp_def, div_self hne]

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`) of the affine secant interpolant. -/
theorem contDiff_secantInterp {n : WithTop ℕ∞} (a b : ℝ) (u : ℝ → ℝ) :
    ContDiff ℝ n (secantInterp a b u) := by
  unfold secantInterp
  fun_prop

/-- Exact first derivative of `PaperLib.ODE.secantInterp a b u` at any point `x : ℝ`. -/
theorem hasDerivAt_secantInterp (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (secantInterp a b u) ((u b - u a) / (b - a)) x := by
  have h₁ := (((hasDerivAt_id x).const_sub b).div_const (b - a)).mul_const (u a)
  have h₂ := (((hasDerivAt_id x).sub_const a).div_const (b - a)).mul_const (u b)
  convert h₁.fun_add h₂ using 1
  · funext t; rfl
  · ring

/-- The second iterated derivative of the affine secant interpolant vanishes identically. -/
@[simp, grind =]
theorem iteratedDeriv_two_secantInterp (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 (secantInterp a b u) x = 0 := by
  have hd1 : deriv (secantInterp a b u) = fun _ ↦ (u b - u a) / (b - a) :=
    funext fun t ↦ (hasDerivAt_secantInterp a b u t).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]

/-- Maximum principle for the affine secant interpolant on `[a, b]` (`a < b`):
`|secantInterp a b u x| ≤ max |u a| |u b|`. -/
theorem abs_secantInterp_le_max {a b : ℝ} (hab : a < b) (u : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    |secantInterp a b u x| ≤ max |u a| |u b| := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw₁ : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have hw₂ : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp [hba.ne']
    ring
  calc
    |secantInterp a b u x|
      ≤ |((b - x) / (b - a)) * u a| + |((x - a) / (b - a)) * u b| :=
        abs_add_le _ _
    _ = ((b - x) / (b - a)) * |u a| + ((x - a) / (b - a)) * |u b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw₁, abs_of_nonneg hw₂]
    _ ≤ ((b - x) / (b - a)) * max |u a| |u b| + ((x - a) / (b - a)) * max |u a| |u b| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hw₁)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hw₂)
    _ = max |u a| |u b| := by
        rw [← add_mul, hsum, one_mul]

/-- Homogeneous `(2m)`-th order Lidstone boundary condition on `[a, b]`: all even-order
derivatives `u^{(2k)}` (`0 ≤ k < m`) vanish at both endpoints `a` and `b`. -/
@[expose]
def IsHomogeneousLidstone (m : ℕ) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ k < m, iteratedDeriv (2 * k) u a = 0 ∧ iteratedDeriv (2 * k) u b = 0

/-- Definitional unfolding of `PaperLib.ODE.IsHomogeneousLidstone`. -/
lemma isHomogeneousLidstone_def (m : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    IsHomogeneousLidstone m a b u =
      (∀ k < m, iteratedDeriv (2 * k) u a = 0 ∧ iteratedDeriv (2 * k) u b = 0) := rfl

lemma isHomogeneousLidstone_iff {m : ℕ} {a b : ℝ} {u : ℝ → ℝ} :
    IsHomogeneousLidstone m a b u ↔
      ∀ k < m, iteratedDeriv (2 * k) u a = 0 ∧ iteratedDeriv (2 * k) u b = 0 := Iff.rfl

@[simp, grind ←]
lemma isHomogeneousLidstone_zero (a b : ℝ) (u : ℝ → ℝ) :
    IsHomogeneousLidstone 0 a b u := by
  simp [IsHomogeneousLidstone]

/-- Splitting of `IsHomogeneousLidstone (m + 1) a b u` into `IsHomogeneousLidstone m a b u`
and vanishing of the `(2m)`-th derivative at `a` and `b`. -/
@[grind =]
lemma isHomogeneousLidstone_succ_iff (m : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    IsHomogeneousLidstone (m + 1) a b u ↔
      IsHomogeneousLidstone m a b u ∧
        iteratedDeriv (2 * m) u a = 0 ∧ iteratedDeriv (2 * m) u b = 0 := by
  simp only [IsHomogeneousLidstone, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · intro h
    exact ⟨fun k hk ↦ h k (Or.inl hk), h m (Or.inr rfl)⟩
  · rintro ⟨hm, htop⟩ k (hk | rfl)
    · exact hm k hk
    · exact htop

/-- The identically zero function satisfies homogeneous Lidstone boundary conditions of every
order. -/
@[simp]
lemma isHomogeneousLidstone_zero_fn (m : ℕ) (a b : ℝ) :
    IsHomogeneousLidstone m a b (0 : ℝ → ℝ) := fun _ _ ↦ by simp

/-- Closure of `PaperLib.ODE.IsHomogeneousLidstone` under pointwise negation. -/
lemma IsHomogeneousLidstone.neg {m : ℕ} {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsHomogeneousLidstone m a b u) :
    IsHomogeneousLidstone m a b (-u) := fun k hk ↦ by
  simp [(hu k hk).1, (hu k hk).2]

/-- Closure of `PaperLib.ODE.IsHomogeneousLidstone` under pointwise functional negation. -/
lemma IsHomogeneousLidstone.fun_neg {m : ℕ} {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsHomogeneousLidstone m a b u) :
    IsHomogeneousLidstone m a b (fun x ↦ -u x) := hu.neg

/-- Closure of `PaperLib.ODE.IsHomogeneousLidstone m a b` under addition of `C^{2m}` functions. -/
lemma IsHomogeneousLidstone.add {m : ℕ} {a b : ℝ} {u v : ℝ → ℝ}
    (hu_reg : ContDiff ℝ (2 * m : ℕ) u) (hv_reg : ContDiff ℝ (2 * m : ℕ) v)
    (hu : IsHomogeneousLidstone m a b u) (hv : IsHomogeneousLidstone m a b v) :
    IsHomogeneousLidstone m a b (u + v) := fun k hk ↦ by
  have hle : ((2 * k : ℕ) : WithTop ℕ∞) ≤ (2 * m : ℕ) := by
    exact_mod_cast (by omega : 2 * k ≤ 2 * m)
  have hu_k : ContDiff ℝ (2 * k : ℕ) u := hu_reg.of_le hle
  have hv_k : ContDiff ℝ (2 * k : ℕ) v := hv_reg.of_le hle
  rw [iteratedDeriv_add hu_k.contDiffAt hv_k.contDiffAt,
    iteratedDeriv_add hu_k.contDiffAt hv_k.contDiffAt,
    (hu k hk).1, (hv k hk).1, (hu k hk).2, (hv k hk).2]
  simp

/-- Closure of `PaperLib.ODE.IsHomogeneousLidstone m a b` under subtraction of `C^{2m}`
functions. -/
lemma IsHomogeneousLidstone.sub {m : ℕ} {a b : ℝ} {u v : ℝ → ℝ}
    (hu_reg : ContDiff ℝ (2 * m : ℕ) u) (hv_reg : ContDiff ℝ (2 * m : ℕ) v)
    (hu : IsHomogeneousLidstone m a b u) (hv : IsHomogeneousLidstone m a b v) :
    IsHomogeneousLidstone m a b (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hu_reg hv_reg.neg hv.neg

/-- Closure of `PaperLib.ODE.IsHomogeneousLidstone` under scalar multiplication by a real
constant. -/
lemma IsHomogeneousLidstone.const_mul {m : ℕ} {a b : ℝ} {u : ℝ → ℝ} (c : ℝ)
    (hu : IsHomogeneousLidstone m a b u) :
    IsHomogeneousLidstone m a b (fun x ↦ c * u x) := fun k hk ↦ by
  simp [(hu k hk).1, (hu k hk).2]

private lemma iteratedDeriv_add_eq (p q : ℕ) (u : ℝ → ℝ) :
    iteratedDeriv p (iteratedDeriv q u) = iteratedDeriv (p + q) u := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]

/-- Inductive step-down for homogeneous Lidstone boundary conditions: if `u` satisfies
`IsHomogeneousLidstone (m + 1) a b u`, then `u a = 0`, `u b = 0`, and `iteratedDeriv 2 u`
satisfies `IsHomogeneousLidstone m a b`. -/
theorem IsHomogeneousLidstone.step_down {m : ℕ} {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsHomogeneousLidstone (m + 1) a b u) :
    u a = 0 ∧ u b = 0 ∧ IsHomogeneousLidstone m a b (iteratedDeriv 2 u) := by
  have h0 := hu 0 (Nat.succ_pos m)
  simp only [mul_zero, iteratedDeriv_zero] at h0
  refine ⟨h0.1, h0.2, fun k hk ↦ ?_⟩
  rw [iteratedDeriv_add_eq, show 2 * k + 2 = 2 * (k + 1) by ring]
  exact hu (k + 1) (Nat.add_lt_add_right hk 1)

/-- Inhomogeneous `(2m)`-th order Lidstone boundary condition on `[a, b]` with prescribed even
derivative jets `α, β : Fin m → ℝ` at `a` and `b`. -/
@[expose]
def HasLidstoneBoundary (m : ℕ) (a b : ℝ) (α β : Fin m → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ k : Fin m, iteratedDeriv (2 * (k : ℕ)) u a = α k ∧ iteratedDeriv (2 * (k : ℕ)) u b = β k

/-- Definitional unfolding of `PaperLib.ODE.HasLidstoneBoundary`. -/
lemma hasLidstoneBoundary_def (m : ℕ) (a b : ℝ) (α β : Fin m → ℝ) (u : ℝ → ℝ) :
    HasLidstoneBoundary m a b α β u =
      (∀ k : Fin m,
        iteratedDeriv (2 * (k : ℕ)) u a = α k ∧ iteratedDeriv (2 * (k : ℕ)) u b = β k) := rfl

lemma hasLidstoneBoundary_iff {m : ℕ} {a b : ℝ} {α β : Fin m → ℝ} {u : ℝ → ℝ} :
    HasLidstoneBoundary m a b α β u ↔
      ∀ k : Fin m,
        iteratedDeriv (2 * (k : ℕ)) u a = α k ∧ iteratedDeriv (2 * (k : ℕ)) u b = β k := Iff.rfl

lemma isHomogeneousLidstone_iff_hasLidstoneBoundary_zero (m : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    IsHomogeneousLidstone m a b u ↔ HasLidstoneBoundary m a b 0 0 u := by
  simp only [IsHomogeneousLidstone, HasLidstoneBoundary, Pi.zero_apply]
  exact ⟨fun h k ↦ h k.val k.isLt, fun h k hk ↦ h ⟨k, hk⟩⟩

@[simp, grind ←]
lemma hasLidstoneBoundary_zero_order (a b : ℝ) (α β : Fin 0 → ℝ) (u : ℝ → ℝ) :
    HasLidstoneBoundary 0 a b α β u :=
  fun k ↦ k.elim0

@[simp, grind =]
lemma hasLidstoneBoundary_succ_zero_iff (m : ℕ) (a b : ℝ) (u : ℝ → ℝ) :
    HasLidstoneBoundary (m + 1) a b 0 0 u ↔ IsHomogeneousLidstone (m + 1) a b u :=
  (isHomogeneousLidstone_iff_hasLidstoneBoundary_zero (m + 1) a b u).symm

/-- Difference of two `C^{2m}` functions sharing the same inhomogeneous Lidstone boundary data
satisfies homogeneous Lidstone boundary conditions of order `m`. -/
theorem isHomogeneousLidstone_sub_of_hasLidstoneBoundary {m : ℕ} {a b : ℝ}
    {α β : Fin m → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁_reg : ContDiff ℝ (2 * m : ℕ) u₁) (hu₂_reg : ContDiff ℝ (2 * m : ℕ) u₂)
    (hu₁ : HasLidstoneBoundary m a b α β u₁) (hu₂ : HasLidstoneBoundary m a b α β u₂) :
    IsHomogeneousLidstone m a b (u₁ - u₂) := fun k hk ↦ by
  have hle : ((2 * k : ℕ) : WithTop ℕ∞) ≤ (2 * m : ℕ) := by
    exact_mod_cast (by omega : 2 * k ≤ 2 * m)
  have h₁k : ContDiff ℝ (2 * k : ℕ) u₁ := hu₁_reg.of_le hle
  have h₂k : ContDiff ℝ (2 * k : ℕ) u₂ := hu₂_reg.of_le hle
  have hb₁ := hu₁ ⟨k, hk⟩
  have hb₂ := hu₂ ⟨k, hk⟩
  rw [iteratedDeriv_sub h₁k.contDiffAt h₂k.contDiffAt,
    iteratedDeriv_sub h₁k.contDiffAt h₂k.contDiffAt,
    hb₁.1, hb₂.1, hb₁.2, hb₂.2]
  simp

end SecantAndBoundary

/-! ### 2. Sharp Second-Order and Iterated `(2m)`-th Order Lidstone Enclosures -/

section Enclosures

private lemma contDiff_two_hasDerivAt {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    HasDerivAt u (deriv u x) x :=
  (hu.differentiable (by decide)).differentiableAt.hasDerivAt

private lemma contDiff_two_deriv_hasDerivAt {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact ((contDiff_succ_iff_deriv.mp hu).2.2.differentiable one_ne_zero).differentiableAt.hasDerivAt

private lemma nonpos_Icc_of_zero_endpoints_of_iteratedDeriv_two_bound
    {a b M : ℝ} {w : ℝ → ℝ} (hab : a < b) (hw : ContDiff ℝ 2 w)
    (ha : w a = 0) (hb : w b = 0) (hM : 0 ≤ M)
    (hw₂ : ∀ x ∈ Ioo a b, iteratedDeriv 2 w x ≥ -M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    w x ≤ (M / 2) * ((x - a) * (b - x)) := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hba : 0 < b - a := sub_pos.mpr hab
  let K : ℝ := (b - a) ^ 2 / 8
  have hK_pos : 0 < K := div_pos (pow_pos hba 2) (by norm_num)
  let ε : ℝ := δ / K
  have hε : 0 < ε := div_pos hδ hK_pos
  have hMε_nn : 0 ≤ (M + ε) / 2 := div_nonneg (add_nonneg hM hε.le) zero_le_two
  let q : ℝ → ℝ := fun t ↦ (t - a) * (b - t)
  have hq_d1 : ∀ t, HasDerivAt q (a + b - 2 * t) t := fun t ↦ by
    have h₁ : HasDerivAt (fun s ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
    have h₂ : HasDerivAt (fun s ↦ b - s) (-1) t := (hasDerivAt_id t).const_sub b
    convert h₁.mul h₂ using 1
    ring
  have hq_d2 : ∀ t, HasDerivAt (fun s ↦ a + b - 2 * s) (-2) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub (a + b)
  let φ : ℝ → ℝ := fun t ↦ w t - ((M + ε) / 2) * q t
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    hw.continuous.continuousOn.sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_const.sub continuousOn_id)))
  have hφa : φ a = 0 := by simp [φ, q, ha]
  have hφb : φ b = 0 := by simp [φ, q, hb]
  have hφ_nonpos : φ x ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hφ_cont
    have hφc_pos : 0 < φ c := lt_of_lt_of_le hpos (hc_max hx)
    have hc_oo : c ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hc_mem.1 fun h ↦ by rw [← h, hφa] at hφc_pos; exact lt_irrefl 0 hφc_pos,
       lt_of_le_of_ne hc_mem.2 fun h ↦ by rw [h, hφb] at hφc_pos; exact lt_irrefl 0 hφc_pos⟩
    have hφ_d1 : ∀ t, HasDerivAt φ (deriv w t - ((M + ε) / 2) * (a + b - 2 * t)) t := fun t ↦
      (contDiff_two_hasDerivAt hw t).sub ((hq_d1 t).const_mul ((M + ε) / 2))
    have hφ_d2 : HasDerivAt (fun t ↦ deriv w t - ((M + ε) / 2) * (a + b - 2 * t))
        (iteratedDeriv 2 w c + (M + ε)) c := by
      convert (contDiff_two_deriv_hasDerivAt hw c).sub ((hq_d2 c).const_mul ((M + ε) / 2)) using 1
      ring
    have hloc := ODE.deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax
      (hc_max.isLocalMax (Icc_mem_nhds hc_oo.1 hc_oo.2))
      (Eventually.of_forall hφ_d1) hφ_d2
    linarith [hw₂ c hc_oo, hloc.2, hMε_nn]
  have hq_le : q x ≤ (b - a) ^ 2 / 4 := by
    dsimp [q]
    nlinarith [sq_nonneg (2 * x - (a + b))]
  have hεq : (ε / 2) * q x ≤ δ := by
    have h1 : (ε / 2) * q x ≤ ε * K := by
      dsimp [K]
      nlinarith [hε, hq_le]
    simpa [ε, div_mul_cancel₀ _ hK_pos.ne'] using h1
  dsimp [φ, q] at hφ_nonpos hεq
  linarith

/-- **Sharp second-order quadratic Lidstone comparison**: if `a < b`, `u` is `C²`, `0 ≤ M`, and
`|u''(x)| ≤ M` on `(a, b)`, then for all `x ∈ [a, b]`,
`|u x - secantInterp a b u x| ≤ (M / 2) * ((x - a) * (b - x))`. -/
theorem abs_sub_secantInterp_le_quad {a b M : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : ContDiff ℝ 2 u) (hM : 0 ≤ M)
    (hu₂ : ∀ x ∈ Ioo a b, |iteratedDeriv 2 u x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |u x - secantInterp a b u x| ≤ (M / 2) * ((x - a) * (b - x)) := by
  let w : ℝ → ℝ := fun t ↦ u t - secantInterp a b u t
  have hw_reg : ContDiff ℝ 2 w := hu.sub (contDiff_secantInterp a b u)
  have hwa : w a = 0 := by simp [w, secantInterp_left hab]
  have hwb : w b = 0 := by simp [w, secantInterp_right hab]
  have hw₂_eq : ∀ t, iteratedDeriv 2 w t = iteratedDeriv 2 u t := fun t ↦ by
    change iteratedDeriv 2 (u - secantInterp a b u) t = iteratedDeriv 2 u t
    rw [iteratedDeriv_sub hu.contDiffAt (contDiff_secantInterp a b u).contDiffAt,
      iteratedDeriv_two_secantInterp, sub_zero]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hneg := nonpos_Icc_of_zero_endpoints_of_iteratedDeriv_two_bound (w := -w) hab hw_reg.neg
      (by simp [hwa]) (by simp [hwb]) hM (fun t ht ↦ by
        rw [iteratedDeriv_neg, hw₂_eq t]
        linarith [(abs_le.mp (hu₂ t ht)).2]) hx
    simp only [Pi.neg_apply] at hneg
    linarith
  · exact nonpos_Icc_of_zero_endpoints_of_iteratedDeriv_two_bound hab hw_reg hwa hwb hM
      (fun t ht ↦ by rw [hw₂_eq t]; exact (abs_le.mp (hu₂ t ht)).1) hx

/-- **Sharp second-order inhomogeneous Lidstone maximum-modulus bound**: for `a < b`, `u` of
class `C²`, and `|u''| ≤ M` on `(a, b)` (`0 ≤ M`), every `x ∈ [a, b]` satisfies
`|u x| ≤ max |u a| |u b| + ((b - a) ^ 2 / 8) * M`. -/
theorem abs_le_max_add_sq_div_eight_mul {a b M : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : ContDiff ℝ 2 u) (hM : 0 ≤ M)
    (hu₂ : ∀ x ∈ Ioo a b, |iteratedDeriv 2 u x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |u x| ≤ max |u a| |u b| + ((b - a) ^ 2 / 8) * M := by
  have hquad := abs_sub_secantInterp_le_quad hab hu hM hu₂ hx
  have hsec := abs_secantInterp_le_max hab u hx
  have hmid : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * x - (a + b))]
  have htri : |u x| ≤ |secantInterp a b u x| + |u x - secantInterp a b u x| := by
    simpa [add_sub_cancel] using abs_add_le (secantInterp a b u x) (u x - secantInterp a b u x)
  nlinarith

private lemma contDiff_iteratedDeriv_two_of_succ {m : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (2 * (m + 1) : ℕ) u) :
    ContDiff ℝ (2 * m : ℕ) (iteratedDeriv 2 u) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv' (2 * m) 2 (by simpa [Nat.mul_succ] using hu)

/-- **Iterated `(2m)`-th order inhomogeneous Lidstone enclosure**: if `a < b`, `u` is `C^{2m}`,
`0 ≤ M`, and `|u^{(2m)}(x)| ≤ M` on `(a, b)`, then for all `x ∈ [a, b]`, `|u x|` is bounded by
`(∑ k ∈ range m, ((b - a)^2 / 8)^k * max |u^{(2k)}(a)| |u^{(2k)}(b)|) + ((b - a)^2 / 8)^m * M`. -/
theorem abs_le_lidstone_sum_of_iteratedDeriv_le (m : ℕ) {a b M : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : ContDiff ℝ (2 * m : ℕ) u) (hM : 0 ≤ M)
    (huM : ∀ x ∈ Ioo a b, |iteratedDeriv (2 * m) u x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |u x| ≤
      (∑ k ∈ Finset.range m,
        ((b - a) ^ 2 / 8) ^ k * max |iteratedDeriv (2 * k) u a| |iteratedDeriv (2 * k) u b|) +
      ((b - a) ^ 2 / 8) ^ m * M := by
  induction m generalizing u x with
  | zero =>
    have hu_cont : ContinuousOn (fun t ↦ |u t|) (Icc a b) := hu.continuous.abs.continuousOn
    have h_oo : ∀ t ∈ Ioo a b, |u t| ≤ M := fun t ht ↦ by simpa using huM t ht
    have h_cl : Icc a b ⊆ {t | |u t| ≤ M} := by
      rw [← closure_Ioo hab.ne]
      exact closure_minimal (fun t ht ↦ h_oo t ht) (isClosed_le hu.continuous.abs continuous_const)
    simpa using h_cl hx
  | succ m ih =>
    let q : ℝ := (b - a) ^ 2 / 8
    have hq_nn : 0 ≤ q := by dsimp [q]; positivity
    have hu₂_reg : ContDiff ℝ 2 u :=
      hu.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * (m + 1)))
    have hv_reg : ContDiff ℝ (2 * m : ℕ) (iteratedDeriv 2 u) :=
      contDiff_iteratedDeriv_two_of_succ hu
    let S : ℝ :=
      (∑ k ∈ Finset.range m,
        q ^ k * max |iteratedDeriv (2 * k) (iteratedDeriv 2 u) a|
          |iteratedDeriv (2 * k) (iteratedDeriv 2 u) b|) +
      q ^ m * M
    have hS_nn : 0 ≤ S := by
      refine add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hq_nn k) ?_)
        (mul_nonneg (pow_nonneg hq_nn m) hM)
      exact le_trans (abs_nonneg _) (le_max_left _ _)
    have hv_bound : ∀ t ∈ Ioo a b, |iteratedDeriv 2 u t| ≤ S := fun t ht ↦ by
      refine ih hv_reg (fun s hs ↦ ?_) (Ioo_subset_Icc_self ht)
      rw [iteratedDeriv_add_eq, show 2 * m + 2 = 2 * (m + 1) by ring]
      exact huM s hs
    have hstep := abs_le_max_add_sq_div_eight_mul hab hu₂_reg hS_nn hv_bound hx
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, mul_zero, iteratedDeriv_zero]
    have hshift :
        ∑ k ∈ Finset.range m,
          q ^ (k + 1) * max |iteratedDeriv (2 * (k + 1)) u a| |iteratedDeriv (2 * (k + 1)) u b| =
        q * ∑ k ∈ Finset.range m,
          q ^ k * max |iteratedDeriv (2 * k) (iteratedDeriv 2 u) a|
            |iteratedDeriv (2 * k) (iteratedDeriv 2 u) b| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDeriv_add_eq, show 2 * k + 2 = 2 * (k + 1) by ring, pow_succ']
      ring
    change |u x| ≤
      (∑ k ∈ Finset.range m,
        q ^ (k + 1) * max |iteratedDeriv (2 * (k + 1)) u a| |iteratedDeriv (2 * (k + 1)) u b| +
        max |u a| |u b|) + q ^ (m + 1) * M
    rw [hshift, pow_succ']
    dsimp [S, q] at hstep ⊢
    linarith

/-- **Homogeneous `(2m)`-th order Lidstone enclosure**: if `a < b`, `u` is `C^{2m}`,
`IsHomogeneousLidstone m a b u`, `0 ≤ M`, and `|u^{(2m)}(x)| ≤ M` on `(a, b)`, then
`|u x| ≤ ((b - a) ^ 2 / 8) ^ m * M` for all `x ∈ [a, b]`. -/
theorem abs_le_of_isHomogeneousLidstone (m : ℕ) {a b M : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : ContDiff ℝ (2 * m : ℕ) u) (hbc : IsHomogeneousLidstone m a b u)
    (hM : 0 ≤ M) (huM : ∀ x ∈ Ioo a b, |iteratedDeriv (2 * m) u x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |u x| ≤ ((b - a) ^ 2 / 8) ^ m * M := by
  have hsum := abs_le_lidstone_sum_of_iteratedDeriv_le m hab hu hM huM hx
  have hzero :
      (∑ k ∈ Finset.range m,
        ((b - a) ^ 2 / 8) ^ k * max |iteratedDeriv (2 * k) u a| |iteratedDeriv (2 * k) u b|) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk' := hbc k (Finset.mem_range.mp hk)
      simp [hk'.1, hk'.2]
  linarith

/-- **Sixth-order (`m = 3`) homogeneous Lidstone enclosure** on `[a, b]`:
`|u x| ≤ ((b - a) ^ 6 / 512) * M`. -/
theorem abs_le_of_isHomogeneousLidstone_three {a b M : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : ContDiff ℝ 6 u) (hbc : IsHomogeneousLidstone 3 a b u)
    (hM : 0 ≤ M) (huM : ∀ x ∈ Ioo a b, |iteratedDeriv 6 u x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |u x| ≤ ((b - a) ^ 6 / 512) * M := by
  have h := abs_le_of_isHomogeneousLidstone 3 hab (by simpa using hu) hbc hM
    (by simpa using huM) hx
  linarith [show ((b - a) ^ 2 / 8) ^ 3 * M = ((b - a) ^ 6 / 512) * M by ring]

/-- **Sixth-order (`m = 3`) inhomogeneous Lidstone enclosure on `[0, 1]`**: if `|u^{(6)}| ≤ M` on
`(0, 1)` and `|u^{(2k)}(0)|, |u^{(2k)}(1)| ≤ B` for `k < 3`, then for all `x ∈ [0, 1]`,
`|u x| ≤ (73 / 64) * B + (1 / 512) * M` (since `1 + 1/8 + 1/64 = 73/64`). -/
theorem abs_le_lidstone_three_unit {M B : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 6 u) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (huM : ∀ x ∈ Ioo 0 1, |iteratedDeriv 6 u x| ≤ M)
    (huB : ∀ k < 3, |iteratedDeriv (2 * k) u 0| ≤ B ∧ |iteratedDeriv (2 * k) u 1| ≤ B)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    |u x| ≤ (73 / 64) * B + (1 / 512) * M := by
  have hsum := abs_le_lidstone_sum_of_iteratedDeriv_le 3 zero_lt_one (by simpa using hu) hM
    (by simpa using huM) hx
  have hterm :
      ∑ k ∈ Finset.range 3,
        (((1 : ℝ) - 0) ^ 2 / 8) ^ k *
          max |iteratedDeriv (2 * k) u 0| |iteratedDeriv (2 * k) u 1| ≤
      ∑ k ∈ Finset.range 3, ((1 : ℝ) / 8) ^ k * B := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := huB k (Finset.mem_range.mp hk)
    rw [show ((1 : ℝ) - 0) ^ 2 / 8 = 1 / 8 by norm_num]
    exact mul_le_mul_of_nonneg_left (max_le hk'.1 hk'.2) (by positivity)
  have hrhs_nn : 0 ≤ (73 / 64) * B + (1 / 512) * M :=
    add_nonneg (mul_nonneg (by norm_num) hB) (mul_nonneg (by norm_num) hM)
  have hval : (∑ k ∈ Finset.range 3, ((1 : ℝ) / 8) ^ k * B) = (73 / 64) * B := by
    simp [Finset.sum_range_succ]
    ring
  have hrem : (((1 : ℝ) - 0) ^ 2 / 8) ^ 3 * M = (1 / 512) * M := by ring
  linarith [hrhs_nn]

end Enclosures

/-! ### 3. Contractive Uniqueness and Quantitative Residual-Boundary Stability -/

section StabilityAndUniqueness

/-- **Contractive uniqueness for `(2m)`-th order Lidstone BVPs**: if two `C^{2m}` functions
`u₁, u₂` have matching even-order boundary values at `a < b` up to order `2(m - 1)` and satisfy a
Lipschitz differential inequality `|u₁^{(2m)} - u₂^{(2m)}| ≤ L * |u₁ - u₂|` on `(a, b)` with
subcritical constant `L * ((b - a)^2 / 8)^m < 1`, then `u₁` and `u₂` agree on `[a, b]`. -/
theorem eqOn_Icc_of_lidstone_lipschitz {m : ℕ} {a b L : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hab : a < b) (hu₁ : ContDiff ℝ (2 * m : ℕ) u₁) (hu₂ : ContDiff ℝ (2 * m : ℕ) u₂)
    (hbc : ∀ k < m,
      iteratedDeriv (2 * k) u₁ a = iteratedDeriv (2 * k) u₂ a ∧
      iteratedDeriv (2 * k) u₁ b = iteratedDeriv (2 * k) u₂ b)
    (hL_nn : 0 ≤ L) (hL_lt : L * ((b - a) ^ 2 / 8) ^ m < 1)
    (hlip : ∀ x ∈ Ioo a b,
      |iteratedDeriv (2 * m) u₁ x - iteratedDeriv (2 * m) u₂ x| ≤ L * |u₁ x - u₂ x|) :
    EqOn u₁ u₂ (Icc a b) := by
  let w : ℝ → ℝ := u₁ - u₂
  have hw_reg : ContDiff ℝ (2 * m : ℕ) w := hu₁.sub hu₂
  have hw_bc : IsHomogeneousLidstone m a b w := fun k hk ↦ by
    have hle : ((2 * k : ℕ) : WithTop ℕ∞) ≤ (2 * m : ℕ) := by
      exact_mod_cast (by omega : 2 * k ≤ 2 * m)
    have h₁k : ContDiff ℝ (2 * k : ℕ) u₁ := hu₁.of_le hle
    have h₂k : ContDiff ℝ (2 * k : ℕ) u₂ := hu₂.of_le hle
    rw [iteratedDeriv_sub h₁k.contDiffAt h₂k.contDiffAt,
      iteratedDeriv_sub h₁k.contDiffAt h₂k.contDiffAt,
      (hbc k hk).1, (hbc k hk).2]
    simp
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hw_reg.continuous.abs.continuousOn
  let W : ℝ := |w x₀|
  have hW_nn : 0 ≤ W := abs_nonneg _
  have hw_le_W : ∀ x ∈ Icc a b, |w x| ≤ W := fun x hx ↦ hx₀_max hx
  have hw_ode : ∀ x ∈ Ioo a b, |iteratedDeriv (2 * m) w x| ≤ L * W := fun x hx ↦ by
    rw [iteratedDeriv_sub hu₁.contDiffAt hu₂.contDiffAt]
    exact (hlip x hx).trans
      (mul_le_mul_of_nonneg_left (hw_le_W x (Ioo_subset_Icc_self hx)) hL_nn)
  have hW_self : W ≤ ((b - a) ^ 2 / 8) ^ m * (L * W) :=
    abs_le_of_isHomogeneousLidstone m hab hw_reg hw_bc (mul_nonneg hL_nn hW_nn) hw_ode hx₀_mem
  have hW_zero : W = 0 := by
    by_contra hne
    have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hne)
    have h1 : 1 * W ≤ (L * ((b - a) ^ 2 / 8) ^ m) * W := by linarith
    have h2 : 1 ≤ L * ((b - a) ^ 2 / 8) ^ m := le_of_mul_le_mul_right h1 hW_pos
    linarith
  intro x hx
  have hx0 : |u₁ x - u₂ x| ≤ 0 := by simpa [w, hW_zero] using hw_le_W x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hx0)

/-- **Quantitative residual-boundary error bound for sixth-order Lidstone problems on `[0, 1]`**:
if `u, v ∈ C^6` satisfy boundary mismatch
`|u^{(2k)}(0) - v^{(2k)}(0)|, |u^{(2k)}(1) - v^{(2k)}(1)| ≤ B` (`k < 3`) and interior
Lipschitz-residual defect `|u^{(6)} - v^{(6)}| ≤ L * |u - v| + R` on `(0, 1)` with
`0 ≤ L < 512`, `0 ≤ B`, `0 ≤ R`, then `|u x - v x| ≤ (584 * B + R) / (512 - L)` on `[0, 1]`. -/
theorem abs_sub_le_of_lidstone_residual {L B R : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 6 u) (hv : ContDiff ℝ 6 v)
    (hL_nn : 0 ≤ L) (hL_lt : L < 512) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hbc : ∀ k < 3,
      |iteratedDeriv (2 * k) u 0 - iteratedDeriv (2 * k) v 0| ≤ B ∧
      |iteratedDeriv (2 * k) u 1 - iteratedDeriv (2 * k) v 1| ≤ B)
    (hres : ∀ x ∈ Ioo 0 1, |iteratedDeriv 6 u x - iteratedDeriv 6 v x| ≤ L * |u x - v x| + R)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    |u x - v x| ≤ (584 * B + R) / (512 - L) := by
  let w : ℝ → ℝ := u - v
  have hw_reg : ContDiff ℝ 6 w := hu.sub hv
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      hw_reg.continuous.abs.continuousOn
  let W : ℝ := |w x₀|
  have hW_nn : 0 ≤ W := abs_nonneg _
  have hw_le_W : ∀ t ∈ Icc 0 1, |w t| ≤ W := fun t ht ↦ hx₀_max ht
  have hw_bc : ∀ k < 3, |iteratedDeriv (2 * k) w 0| ≤ B ∧ |iteratedDeriv (2 * k) w 1| ≤ B :=
    fun k hk ↦ by
      have hle : ((2 * k : ℕ) : WithTop ℕ∞) ≤ 6 := by exact_mod_cast (by omega : 2 * k ≤ 6)
      have huk : ContDiff ℝ (2 * k : ℕ) u := hu.of_le hle
      have hvk : ContDiff ℝ (2 * k : ℕ) v := hv.of_le hle
      rw [iteratedDeriv_sub huk.contDiffAt hvk.contDiffAt,
        iteratedDeriv_sub huk.contDiffAt hvk.contDiffAt]
      exact hbc k hk
  have hw_ode : ∀ t ∈ Ioo 0 1, |iteratedDeriv 6 w t| ≤ L * W + R := fun t ht ↦ by
    rw [iteratedDeriv_sub hu.contDiffAt hv.contDiffAt]
    have h1 := hres t ht
    have h2 : L * |u t - v t| ≤ L * W :=
      mul_le_mul_of_nonneg_left (hw_le_W t (Ioo_subset_Icc_self ht)) hL_nn
    linarith
  have hW_enc : W ≤ (73 / 64) * B + (1 / 512) * (L * W + R) :=
    abs_le_lidstone_three_unit hw_reg (by positivity) hB hw_ode hw_bc hx₀_mem
  have h512 : (512 - L) * W ≤ 584 * B + R := by linarith
  have hpos : 0 < 512 - L := sub_pos.mpr hL_lt
  exact (hw_le_W x hx).trans ((le_div_iff₀' hpos).mpr h512)

end StabilityAndUniqueness

/-! ### 4. Sixth-Order Lidstone Green Identity and Dissipative Uniqueness -/

section GreenAndDissipative

private lemma hasDerivAt_iteratedDeriv_of_lt {n k : ℕ} {w : ℝ → ℝ}
    (hw : ContDiff ℝ (n : ℕ) w) (hk : k < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k w) (iteratedDeriv (k + 1) w x) x := by
  rw [iteratedDeriv_succ]
  exact (hw.differentiable_iteratedDeriv k (Nat.cast_lt.mpr hk)).differentiableAt.hasDerivAt

private lemma cont_iteratedDeriv_of_le {n k : ℕ} {w : ℝ → ℝ}
    (hw : ContDiff ℝ (n : ℕ) w) (hk : k ≤ n) :
    Continuous (iteratedDeriv k w) :=
  hw.continuous_iteratedDeriv k (Nat.cast_le.mpr hk)

private lemma ibp_iteratedDeriv_step {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ} (hw : ContDiff ℝ 6 w)
    {p q : ℕ} (hp : p < 6) (hq : q < 6) :
    ∫ x in a..b, iteratedDeriv (p + 1) w x * iteratedDeriv q w x =
      iteratedDeriv p w b * iteratedDeriv q w b -
      iteratedDeriv p w a * iteratedDeriv q w a -
      ∫ x in a..b, iteratedDeriv p w x * iteratedDeriv (q + 1) w x := by
  have hd_p : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (iteratedDeriv p w) (iteratedDeriv (p + 1) w x) x :=
    fun x _ ↦ hasDerivAt_iteratedDeriv_of_lt hw hp x
  have hd_q : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (iteratedDeriv q w) (iteratedDeriv (q + 1) w x) x :=
    fun x _ ↦ hasDerivAt_iteratedDeriv_of_lt hw hq x
  have hi_p : IntervalIntegrable (iteratedDeriv (p + 1) w) volume a b :=
    (cont_iteratedDeriv_of_le hw hp).continuousOn.intervalIntegrable_of_Icc hab
  have hi_q : IntervalIntegrable (iteratedDeriv (q + 1) w) volume a b :=
    (cont_iteratedDeriv_of_le hw hq).continuousOn.intervalIntegrable_of_Icc hab
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_q hd_p hi_q hi_p
  simpa only [mul_comm] using hibp

/-- **Three-fold integration-by-parts Green identity for sixth-order homogeneous Lidstone
functions**: if `a ≤ b` and `w` is `C^6` with `IsHomogeneousLidstone 3 a b w`
(`w = w'' = w'''' = 0` at `a, b`), then
`∫ x in a..b, w^{(6)}(x) w(x) = - ∫ x in a..b, (w'''(x))^2`. -/
theorem integral_iteratedDeriv_six_mul_eq_neg_integral_sq {a b : ℝ} {w : ℝ → ℝ}
    (hab : a ≤ b) (hw : ContDiff ℝ 6 w) (hbc : IsHomogeneousLidstone 3 a b w) :
    (∫ x in a..b, iteratedDeriv 6 w x * w x) = -∫ x in a..b, (iteratedDeriv 3 w x) ^ 2 := by
  have hb0 := hbc 0 (by decide)
  have hb1 := hbc 1 (by decide)
  have hb2 := hbc 2 (by decide)
  simp only [mul_zero, iteratedDeriv_zero, mul_one] at hb0 hb1
  have hstep1 := ibp_iteratedDeriv_step hab hw (p := 5) (q := 0) (by decide) (by decide)
  simp only [iteratedDeriv_zero, hb0.1, hb0.2, mul_zero, sub_self, zero_sub] at hstep1
  have hstep2 := ibp_iteratedDeriv_step hab hw (p := 4) (q := 1) (by decide) (by decide)
  have hb2' : iteratedDeriv 4 w a = 0 ∧ iteratedDeriv 4 w b = 0 := hb2
  simp only [hb2'.1, hb2'.2, zero_mul, sub_self, zero_sub] at hstep2
  have hstep3 := ibp_iteratedDeriv_step hab hw (p := 3) (q := 2) (by decide) (by decide)
  simp only [hb1.1, hb1.2, mul_zero, sub_self, zero_sub] at hstep3
  rw [hstep1, hstep2, neg_neg, hstep3]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

private lemma eq_zero_on_Icc_of_homogeneousLidstone_of_iteratedDeriv_two_eq_zero
    {m : ℕ} {a b : ℝ} {w : ℝ → ℝ} (hab : a < b) (hw : ContDiff ℝ (2 * m : ℕ) w)
    (hbc : IsHomogeneousLidstone m a b w)
    (hzero : ∀ x ∈ Ioo a b, iteratedDeriv (2 * m) w x = 0) :
    EqOn w 0 (Icc a b) := fun x hx ↦ by
  have h := abs_le_of_isHomogeneousLidstone m hab hw hbc le_rfl
    (fun t ht ↦ by simp [hzero t ht]) hx
  simpa using h

/-- **Arbitrary-interval dissipative uniqueness for sixth-order Lidstone BVPs**: if `a < b`,
`u₁, u₂` are `C^6` with matching Lidstone boundary values `u^{(2k)}(a), u^{(2k)}(b)` (`k < 3`),
and `0 ≤ (u₁^{(6)}(x) - u₂^{(6)}(x)) * (u₁(x) - u₂(x))` for all `x ∈ (a, b)`, then `u₁ = u₂` on
`[a, b]`. -/
theorem eqOn_Icc_of_lidstone_three_dissipative {a b : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hab : a < b) (hu₁ : ContDiff ℝ 6 u₁) (hu₂ : ContDiff ℝ 6 u₂)
    (hbc : ∀ k < 3,
      iteratedDeriv (2 * k) u₁ a = iteratedDeriv (2 * k) u₂ a ∧
      iteratedDeriv (2 * k) u₁ b = iteratedDeriv (2 * k) u₂ b)
    (hdiss : ∀ x ∈ Ioo a b,
      0 ≤ (iteratedDeriv 6 u₁ x - iteratedDeriv 6 u₂ x) * (u₁ x - u₂ x)) :
    EqOn u₁ u₂ (Icc a b) := by
  let w : ℝ → ℝ := u₁ - u₂
  have hw_reg : ContDiff ℝ 6 w := hu₁.sub hu₂
  have hw_bc : IsHomogeneousLidstone 3 a b w := fun k hk ↦ by
    have hle : ((2 * k : ℕ) : WithTop ℕ∞) ≤ 6 := by exact_mod_cast (by omega : 2 * k ≤ 6)
    have h₁k : ContDiff ℝ (2 * k : ℕ) u₁ := hu₁.of_le hle
    have h₂k : ContDiff ℝ (2 * k : ℕ) u₂ := hu₂.of_le hle
    rw [iteratedDeriv_sub h₁k.contDiffAt h₂k.contDiffAt,
      iteratedDeriv_sub h₁k.contDiffAt h₂k.contDiffAt,
      (hbc k hk).1, (hbc k hk).2]
    simp
  have hgreen := integral_iteratedDeriv_six_mul_eq_neg_integral_sq hab.le hw_reg hw_bc
  have hlhs_nn : 0 ≤ ∫ x in a..b, iteratedDeriv 6 w x * w x := by
    rw [intervalIntegral.integral_of_le hab.le]
    refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · have hb0 := (hw_bc 0 (by decide)).2
      simp only [mul_zero, iteratedDeriv_zero] at hb0
      simp [hb0]
    · have hd := hdiss x ⟨hx.1, hlt⟩
      rwa [← iteratedDeriv_sub hu₁.contDiffAt hu₂.contDiffAt] at hd
  have hsq_nonpos : (∫ x in a..b, (iteratedDeriv 3 w x) ^ 2) ≤ 0 := by linarith
  have hsq_nn : 0 ≤ ∫ x in a..b, (iteratedDeriv 3 w x) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun x _ ↦ sq_nonneg _
  have hsq_zero : ∫ x in a..b, (iteratedDeriv 3 w x) ^ 2 = 0 := le_antisymm hsq_nonpos hsq_nn
  have hw3_zero_oo : ∀ x ∈ Ioo a b, (iteratedDeriv 3 w x) ^ 2 = 0 := by
    intro x₀ hx₀
    by_contra hne
    have hpos_x₀ : 0 < (iteratedDeriv 3 w x₀) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hcont_sq : Continuous fun x ↦ (iteratedDeriv 3 w x) ^ 2 :=
      (cont_iteratedDeriv_of_le hw_reg (by decide)).pow 2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_sq.continuousAt _ hpos_x₀
    let c₁ : ℝ := max a (x₀ - δ / 2)
    let c₂ : ℝ := min b (x₀ + δ / 2)
    have hc₁_lt : c₁ < x₀ := max_lt hx₀.1 (by linarith)
    have hc₂_gt : x₀ < c₂ := lt_min hx₀.2 (by linarith)
    have hc_lt : c₁ < c₂ := hc₁_lt.trans hc₂_gt
    have hc_sub_a : a ≤ c₁ := le_max_left _ _
    have hc_sub_b : c₂ ≤ b := min_le_left _ _
    have hpos_on : ∀ x ∈ Ioo c₁ c₂, 0 < (iteratedDeriv 3 w x) ^ 2 := fun x hx ↦ by
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right a (x₀ - δ / 2), hx.1],
               by linarith [min_le_right b (x₀ + δ / 2), hx.2]⟩
      have hlt := hball hdist
      rw [Real.dist_eq] at hlt
      linarith [(abs_lt.mp hlt).1]
    have hint_pos : 0 < ∫ x in c₁..c₂, (iteratedDeriv 3 w x) ^ 2 :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (hcont_sq.intervalIntegrable (μ := volume) c₁ c₂) hpos_on hc_lt
    have hint_split1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (μ := volume) a c₁)
      (hcont_sq.intervalIntegrable (μ := volume) c₁ b)
    have hint_split2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (μ := volume) c₁ c₂)
      (hcont_sq.intervalIntegrable (μ := volume) c₂ b)
    have hI1 : 0 ≤ ∫ x in a..c₁, (iteratedDeriv 3 w x) ^ 2 :=
      intervalIntegral.integral_nonneg hc_sub_a fun x _ ↦ sq_nonneg _
    have hI3 : 0 ≤ ∫ x in c₂..b, (iteratedDeriv 3 w x) ^ 2 :=
      intervalIntegral.integral_nonneg hc_sub_b fun x _ ↦ sq_nonneg _
    linarith
  have hw3_eq : EqOn (iteratedDeriv 3 w) 0 (Ioo a b) :=
    fun x hx ↦ pow_eq_zero_iff two_ne_zero |>.mp (hw3_zero_oo x hx)
  have hw6_zero : ∀ x ∈ Ioo a b, iteratedDeriv 6 w x = 0 := fun x hx ↦ by
    have heq : EqOn (iteratedDeriv 3 (iteratedDeriv 3 w)) (iteratedDeriv 3 (0 : ℝ → ℝ)) (Ioo a b) :=
      hw3_eq.iteratedDeriv_of_isOpen isOpen_Ioo 3
    have hx' := heq hx
    rw [iteratedDeriv_add_eq] at hx'
    simpa using hx'
  have hw_zero := eq_zero_on_Icc_of_homogeneousLidstone_of_iteratedDeriv_two_eq_zero (m := 3)
    hab (by simpa using hw_reg) hw_bc (by simpa using hw6_zero)
  intro x hx
  exact sub_eq_zero.mp (hw_zero hx)

/-- **Arbitrary-interval monotone uniqueness for sixth-order Lidstone BVPs**: if `a < b`,
`u₁, u₂` are `C^6` solutions of `u^{(6)}(x) = F x (u x)` on `(a, b)` sharing all Lidstone boundary
values `u^{(2k)}(a), u^{(2k)}(b)` (`k < 3`), and `F x` is monotone nondecreasing on `ℝ` for every
`x ∈ (a, b)`, then `u₁ = u₂` on `[a, b]`. -/
theorem eqOn_Icc_of_lidstone_three_monotone {a b : ℝ} {F : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hab : a < b) (hu₁ : ContDiff ℝ 6 u₁) (hu₂ : ContDiff ℝ 6 u₂)
    (hbc : ∀ k < 3,
      iteratedDeriv (2 * k) u₁ a = iteratedDeriv (2 * k) u₂ a ∧
      iteratedDeriv (2 * k) u₁ b = iteratedDeriv (2 * k) u₂ b)
    (hode₁ : ∀ x ∈ Ioo a b, iteratedDeriv 6 u₁ x = F x (u₁ x))
    (hode₂ : ∀ x ∈ Ioo a b, iteratedDeriv 6 u₂ x = F x (u₂ x))
    (hmono : ∀ x ∈ Ioo a b, Monotone (F x)) :
    EqOn u₁ u₂ (Icc a b) := by
  refine eqOn_Icc_of_lidstone_three_dissipative hab hu₁ hu₂ hbc fun x hx ↦ ?_
  rw [hode₁ x hx, hode₂ x hx]
  rcases le_total (u₂ x) (u₁ x) with hle | hge
  · exact mul_nonneg (sub_nonneg.mpr (hmono x hx hle)) (sub_nonneg.mpr hle)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono x hx hge)) (sub_nonpos.mpr hge)

end GreenAndDissipative

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Sharpness witness for the `(b - a)^2 / 8` Lidstone constant (`m = 1`)**: for every `a < b`,
`u(x) = (x - a)(b - x) / 2` is `C^∞`, satisfies `IsHomogeneousLidstone 1 a b u`, has constant
second derivative `|u''(x)| = 1`, and attains `(b - a)^2 / 8` at the midpoint `(a + b) / 2`. -/
theorem exists_homogeneousLidstone_one_sharp {a b : ℝ} (hab : a < b) :
    ∃ u : ℝ → ℝ,
      ContDiff ℝ ⊤ u ∧
      IsHomogeneousLidstone 1 a b u ∧
      (∀ x, |iteratedDeriv 2 u x| = 1) ∧
      |u ((a + b) / 2)| = (b - a) ^ 2 / 8 := by
  let u : ℝ → ℝ := fun x ↦ (x - a) * (b - x) / 2
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · dsimp [u]; fun_prop
  · intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp [u]
  · intro x
    have hd1 : deriv u = fun t ↦ (a + b - 2 * t) / 2 := funext fun t ↦ by
      have h₁ : HasDerivAt (fun s ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
      have h₂ : HasDerivAt (fun s ↦ b - s) (-1) t := (hasDerivAt_id t).const_sub b
      convert ((h₁.mul h₂).div_const 2).deriv using 1
      ring
    have hd2 : deriv (deriv u) x = -1 := by
      rw [hd1]
      have h₃ : HasDerivAt (fun t ↦ (a + b - 2 * t) / 2) (-1) x := by
        convert (((hasDerivAt_id x).const_mul 2).const_sub (a + b)).div_const 2 using 1
        · funext t; simp
        · ring
      exact h₃.deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd2]
    norm_num
  · have hba : 0 < b - a := sub_pos.mpr hab
    have hval : u ((a + b) / 2) = (b - a) ^ 2 / 8 := by
      dsimp [u]; ring
    rw [hval, abs_of_pos (by positivity)]

/-- **Resonant non-uniqueness sharpness witness for sixth-order Lidstone BVPs (`m = 3`)**: on
`[0, 1]`, `w(x) = sin(π x)` is `C^∞`, satisfies `IsHomogeneousLidstone 3 0 1 w`, evaluates to
`w(1/2) = 1 ≠ 0`, and solves the sixth-order eigenvalue equation `w^{(6)}(x) = -π^6 w(x)` (showing
both that the dissipative sign hypothesis `0 ≤ w^{(6)} w` cannot be reversed and that contractive
uniqueness fails at the first eigenvalue `L = π^6 > 512`). -/
theorem exists_resonant_homogeneousLidstone_three :
    ∃ w : ℝ → ℝ,
      ContDiff ℝ ⊤ w ∧
      IsHomogeneousLidstone 3 0 1 w ∧
      w (1 / 2) = 1 ∧
      (∀ x, iteratedDeriv 6 w x = -Real.pi ^ 6 * w x) := by
  let w : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  have hw_smooth : ContDiff ℝ ⊤ w := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hw_even : ∀ k : ℕ, ∀ x : ℝ,
      iteratedDeriv (2 * k) w x = (-1 : ℝ) ^ k * Real.pi ^ (2 * k) * Real.sin (Real.pi * x) := by
    intro k x
    have hcomp := iteratedDeriv_comp_const_mul (n := 2 * k)
      (f := Real.sin) Real.contDiff_sin Real.pi
    have hx := congrFun hcomp x
    rw [Real.iteratedDeriv_even_sin] at hx
    simpa [w, mul_assoc, mul_left_comm, mul_comm] using hx
  refine ⟨w, hw_smooth, ?_, ?_, ?_⟩
  · intro k _
    rw [hw_even k 0, hw_even k 1]
    simp
  · dsimp [w]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  · intro x
    have h3 := hw_even 3 x
    dsimp [w] at h3 ⊢
    linarith

end Witnesses

end PaperLib.ODE
