/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HyperellipticPeriod.RiemannBilinear

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Local Holomorphic Branch Comparison Along Hyperelliptic Moduli Families

Building on `PaperLib.Analysis.HyperellipticPeriod.RiemannBilinear`, this module constructs the
anchored local holomorphic square root `anchoredSqrt c r w₀ w` of the hyperelliptic defining
polynomial `evalPoly (c w) (r w)` in a neighborhood of a base parameter `w₀ ∈ U`, proves its
spatial and parametric complex differentiability and joint continuity, and establishes the uniform
sign-comparison theorem `exists_anchoredSqrt_collar_and_sign` across all separating annuli when
every non-initial branch point avoids the negative real principal-argument slit.

## Main declarations

- `Hyperelliptic.bridgeCutLog`, `Hyperelliptic.bridgeCutLog_def`,
  `Hyperelliptic.bridgeCutSqrt`, `Hyperelliptic.bridgeCutSqrt_def`,
  `Hyperelliptic.anchoredSqrt`, `Hyperelliptic.anchoredSqrt_def`,
  `Hyperelliptic.anchoredSqrt_self`: anchored local holomorphic square-root branch and agreement
  with `spiralSqrt` at the base parameter `w₀`.
- `Hyperelliptic.anchoredSqrt_sq`, `Hyperelliptic.anchoredSqrt_ne_zero`: exact squaring identity
  and nonvanishing off the branch locus.
- `Hyperelliptic.differentiableAt_anchoredSqrt_right`,
  `Hyperelliptic.differentiableAt_anchoredSqrt_left`,
  `Hyperelliptic.continuousOn_anchoredSqrt`,
  `Hyperelliptic.continuousOn_deriv_anchoredSqrt_left`: spatial and parametric complex
  differentiability and joint continuity of `anchoredSqrt` and its parametric derivative.
- `Hyperelliptic.exists_anchoredSqrt_collar_and_sign`: uniform `±1` branch comparison between
  `anchoredSqrt c r w₀ w` and `spiralSqrt (c w) (r w)` across all separating collars near `w₀`
  (with sign `+1` whenever `c w₀ ∈ Complex.slitPlane`).

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate Interval Matrix Matrix.Norms.Elementwise Real

noncomputable section

namespace Hyperelliptic

/-! ### 1. Principal-slit continuity and local holomorphic branch comparison -/

section BranchComparison

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  rw [show ((1 : ℂ) / 2) = (2⁻¹ : ℂ) by norm_num]
  exact Complex.cpow_ofNat_inv_pow z 2

private lemma mem_slitPlane_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - 1)
  linarith [abs_lt.mp (h1.trans_lt hw)]

private lemma quotient_mem_slitPlane_of_dist {a b x : ℂ} (hab : ‖a - b‖ < ‖x - b‖) :
    (x - a) / (x - b) ∈ Complex.slitPlane := by
  have hxb : x - b ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hab)
  refine mem_slitPlane_of_norm_sub_one_lt_one ?_
  have heq : (x - a) / (x - b) - 1 = (b - a) / (x - b) := by field_simp [hxb]; ring
  rw [heq, norm_div, norm_sub_rev]
  exact (div_lt_one (norm_pos_iff.mpr hxb)).mpr hab

private lemma differentiableAt_cpow_half_of_mem_slitPlane {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hslit : f z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun w ↦ (f w) ^ ((1 : ℂ) / 2)) z :=
  (hf.hasDerivAt.cpow_const hslit).differentiableAt

private lemma continuousAt_cpow_half {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousAt (fun w : ℂ ↦ w ^ ((1 : ℂ) / 2)) z :=
  (differentiableAt_cpow_half_of_mem_slitPlane differentiableAt_id hz).continuousAt

private lemma continuousAt_clog' {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousAt Complex.log z :=
  (differentiableAt_id.clog hz).continuousAt

private lemma continuousOn_finset_sum_aux {X : Type*} [TopologicalSpace X]
    {ι : Type*} (u : Finset ι) {f : ι → X → ℂ} {s : Set X}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : ℂ)) s)
  | insert a t ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr fun x _ ↦ Finset.sum_insert ha

private lemma continuousOn_finset_prod_aux {X : Type*} [TopologicalSpace X]
    {ι : Type*} (u : Finset ι) {f : ι → X → ℂ} {s : Set X}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (1 : ℂ)) s)
  | insert a t ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr fun x _ ↦ Finset.prod_insert ha

private lemma continuousAt_finset_prod_aux {X : Type*} [TopologicalSpace X]
    {ι : Type*} (u : Finset ι) {f : ι → X → ℂ} {x₀ : X}
    (hf : ∀ i ∈ u, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∏ i ∈ u, f i x) x₀ := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : X ↦ (1 : ℂ)) x₀)
  | insert a t ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr (Eventually.of_forall fun x ↦ by simp [Finset.prod_insert ha])

/-- Logarithmic potential of the `m`-th even cut perturbed from `r₀` to `r_w`. -/
def bridgeCutLog {g : ℕ} (r₀ r_w : Fin (2 * g + 1) → ℂ) (m : Fin g) (x : ℂ) : ℂ :=
  Complex.log ((x - r_w ⟨2 * m.val, by omega⟩) / (x - r₀ ⟨2 * m.val, by omega⟩)) +
    cutLog (spiralSeg r₀ ⟨2 * m.val, by omega⟩) (spiralSegDeriv r₀ ⟨2 * m.val, by omega⟩) x +
    Complex.log ((x - r₀ ⟨2 * m.val + 1, by omega⟩) / (x - r_w ⟨2 * m.val + 1, by omega⟩))

/-- Unfolding identity for `Hyperelliptic.bridgeCutLog`. -/
theorem bridgeCutLog_def {g : ℕ} (r₀ r_w : Fin (2 * g + 1) → ℂ) (m : Fin g) (x : ℂ) :
    bridgeCutLog r₀ r_w m x =
      Complex.log ((x - r_w ⟨2 * m.val, by omega⟩) / (x - r₀ ⟨2 * m.val, by omega⟩)) +
        cutLog (spiralSeg r₀ ⟨2 * m.val, by omega⟩) (spiralSegDeriv r₀ ⟨2 * m.val, by omega⟩) x +
        Complex.log ((x - r₀ ⟨2 * m.val + 1, by omega⟩) /
          (x - r_w ⟨2 * m.val + 1, by omega⟩)) := rfl

/-- Local holomorphic square-root factor for the `m`-th even cut anchored at `r₀`. -/
def bridgeCutSqrt {g : ℕ} (r₀ r_w : Fin (2 * g + 1) → ℂ) (m : Fin g) (x : ℂ) : ℂ :=
  (x - r_w ⟨2 * m.val + 1, by omega⟩) *
    Complex.exp ((1 / 2 : ℂ) * bridgeCutLog r₀ r_w m x)

/-- Unfolding identity for `Hyperelliptic.bridgeCutSqrt`. -/
theorem bridgeCutSqrt_def {g : ℕ} (r₀ r_w : Fin (2 * g + 1) → ℂ) (m : Fin g) (x : ℂ) :
    bridgeCutSqrt r₀ r_w m x =
      (x - r_w ⟨2 * m.val + 1, by omega⟩) *
        Complex.exp ((1 / 2 : ℂ) * bridgeCutLog r₀ r_w m x) := rfl

/-- Local holomorphic square root of `evalPoly (c w) (r w)` anchored at `w₀`, using fixed outer
ray angle `spiralArg (r w₀) (Fin.last (2 * g))` and `bridgeCutSqrt` on the `g` even cuts. -/
def anchoredSqrt {g : ℕ} (c : ℂ → ℂ) (r : ℂ → Fin (2 * g + 1) → ℂ)
    (w₀ w x : ℂ) : ℂ :=
  (c w₀) ^ ((1 : ℂ) / 2) * (c w / c w₀) ^ ((1 : ℂ) / 2) *
    raySqrt (r w (Fin.last (2 * g))) (spiralArg (r w₀) (Fin.last (2 * g))) x *
    ∏ m : Fin g, bridgeCutSqrt (r w₀) (r w) m x

/-- Unfolding identity for `Hyperelliptic.anchoredSqrt`. -/
theorem anchoredSqrt_def {g : ℕ} (c : ℂ → ℂ) (r : ℂ → Fin (2 * g + 1) → ℂ)
    (w₀ w x : ℂ) :
    anchoredSqrt c r w₀ w x =
      (c w₀) ^ ((1 : ℂ) / 2) * (c w / c w₀) ^ ((1 : ℂ) / 2) *
        raySqrt (r w (Fin.last (2 * g))) (spiralArg (r w₀) (Fin.last (2 * g))) x *
        ∏ m : Fin g, bridgeCutSqrt (r w₀) (r w) m x := rfl

private lemma bridgeCutSqrt_self {g : ℕ} (r₀ : Fin (2 * g + 1) → ℂ) (m : Fin g) {x : ℂ}
    (hx0 : x ≠ r₀ ⟨2 * m.val, by omega⟩) (hx1 : x ≠ r₀ ⟨2 * m.val + 1, by omega⟩) :
    bridgeCutSqrt r₀ r₀ m x =
      cutSqrt (spiralSeg r₀ ⟨2 * m.val, by omega⟩)
        (spiralSegDeriv r₀ ⟨2 * m.val, by omega⟩) (r₀ ⟨2 * m.val + 1, by omega⟩) x := by
  unfold bridgeCutSqrt bridgeCutLog
  rw [div_self (sub_ne_zero.mpr hx0), div_self (sub_ne_zero.mpr hx1), Complex.log_one, zero_add,
    add_zero, cutSqrt_def]

/-- Agreement of `anchoredSqrt c r w₀ w₀` with `spiralSqrt (c w₀) (r w₀)` off the branch points. -/
@[simp]
theorem anchoredSqrt_self {g : ℕ} {c : ℂ → ℂ} {w₀ : ℂ} (hc₀ : c w₀ ≠ 0)
    (r : ℂ → Fin (2 * g + 1) → ℂ) {x : ℂ} (hx : ∀ k, x ≠ r w₀ k) :
    anchoredSqrt c r w₀ w₀ x = spiralSqrt (c w₀) (r w₀) x := by
  unfold anchoredSqrt
  rw [div_self hc₀, Complex.one_cpow, mul_one, spiralSqrt_def]
  congr 1
  exact Finset.prod_congr rfl fun m _ ↦
    bridgeCutSqrt_self (r w₀) m (hx ⟨2 * m.val, by omega⟩) (hx ⟨2 * m.val + 1, by omega⟩)

private lemma bridgeCutSqrt_sq {g : ℕ} {r₀ r_w : Fin (2 * g + 1) → ℂ}
    (hr₀ : IsOrderedModuli r₀) (m : Fin g) {x : ℂ}
    (hx_seg : x ∉ spiralSeg r₀ ⟨2 * m.val, by omega⟩ '' Icc 0 1)
    (hx_w0 : x ≠ r_w ⟨2 * m.val, by omega⟩)
    (hx_w1 : x ≠ r_w ⟨2 * m.val + 1, by omega⟩) :
    (bridgeCutSqrt r₀ r_w m x) ^ 2 =
      (x - r_w ⟨2 * m.val, by omega⟩) * (x - r_w ⟨2 * m.val + 1, by omega⟩) := by
  have hx_r0 : x - r₀ ⟨2 * m.val, by omega⟩ ≠ 0 := sub_ne_zero.mpr fun h ↦
    hx_seg ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [spiralSeg_zero]; exact h.symm⟩
  have hx_r1 : x - r₀ ⟨2 * m.val + 1, by omega⟩ ≠ 0 := sub_ne_zero.mpr fun h ↦
    hx_seg ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [spiralSeg_one]; exact h.symm⟩
  have hx_rw0 : x - r_w ⟨2 * m.val, by omega⟩ ≠ 0 := sub_ne_zero.mpr hx_w0
  have hx_rw1 : x - r_w ⟨2 * m.val + 1, by omega⟩ ≠ 0 := sub_ne_zero.mpr hx_w1
  have hcut_sq := cutSqrt_sq_of_notMem_spiralSeg hr₀ ⟨2 * m.val, by omega⟩ hx_seg
  have hc0 : (⟨2 * m.val, by omega⟩ : Fin (2 * g)).castSucc = ⟨2 * m.val, by omega⟩ := rfl
  have hs0 : (⟨2 * m.val, by omega⟩ : Fin (2 * g)).succ = ⟨2 * m.val + 1, by omega⟩ := rfl
  rw [hc0, hs0, cutSqrt_def, mul_pow, ← exp_natCast_mul,
    show (2 : ℕ) * ((1 / 2 : ℂ) * cutLog (spiralSeg r₀ ⟨2 * m.val, by omega⟩)
      (spiralSegDeriv r₀ ⟨2 * m.val, by omega⟩) x) =
      cutLog (spiralSeg r₀ ⟨2 * m.val, by omega⟩)
        (spiralSegDeriv r₀ ⟨2 * m.val, by omega⟩) x by push_cast; ring] at hcut_sq
  have hexp_cut : Complex.exp (cutLog (spiralSeg r₀ ⟨2 * m.val, by omega⟩)
      (spiralSegDeriv r₀ ⟨2 * m.val, by omega⟩) x) =
      (x - r₀ ⟨2 * m.val, by omega⟩) / (x - r₀ ⟨2 * m.val + 1, by omega⟩) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx_r1)
    rw [hcut_sq]
    field_simp [hx_r1]
  unfold bridgeCutSqrt bridgeCutLog
  rw [mul_pow, ← exp_natCast_mul,
    show (2 : ℕ) * ((1 / 2 : ℂ) *
      (Complex.log ((x - r_w ⟨2 * m.val, by omega⟩) / (x - r₀ ⟨2 * m.val, by omega⟩)) +
        cutLog (spiralSeg r₀ ⟨2 * m.val, by omega⟩)
          (spiralSegDeriv r₀ ⟨2 * m.val, by omega⟩) x +
        Complex.log ((x - r₀ ⟨2 * m.val + 1, by omega⟩) / (x - r_w ⟨2 * m.val + 1, by omega⟩)))) =
      Complex.log ((x - r_w ⟨2 * m.val, by omega⟩) / (x - r₀ ⟨2 * m.val, by omega⟩)) +
        cutLog (spiralSeg r₀ ⟨2 * m.val, by omega⟩)
          (spiralSegDeriv r₀ ⟨2 * m.val, by omega⟩) x +
        Complex.log ((x - r₀ ⟨2 * m.val + 1, by omega⟩) / (x - r_w ⟨2 * m.val + 1, by omega⟩)) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_add,
    Complex.exp_log (div_ne_zero hx_rw0 hx_r0),
    hexp_cut,
    Complex.exp_log (div_ne_zero hx_r1 hx_rw1)]
  field_simp [hx_r0, hx_r1, hx_rw1]

private lemma prod_fin_two_mul_add_one {g : ℕ} (f : Fin (2 * g + 1) → ℂ) :
    ∏ k : Fin (2 * g + 1), f k = f (Fin.last (2 * g)) *
      ∏ m : Fin g, (f ⟨2 * m.val, by omega⟩ * f ⟨2 * m.val + 1, by omega⟩) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h1 := Fin.prod_univ_castSucc (n := 2 * (g + 1)) f
    have h2 := Fin.prod_univ_castSucc (n := 2 * g + 1)
      (fun k : Fin (2 * g + 2) ↦ f ⟨k.val, by omega⟩)
    have hstep := ih (fun k : Fin (2 * g + 1) ↦ f ⟨k.val, by omega⟩)
    have hsplit : ∏ k : Fin (2 * (g + 1) + 1), f k =
        (∏ k : Fin (2 * g + 1), f ⟨k.val, by omega⟩) *
          f ⟨2 * g + 1, by omega⟩ * f (Fin.last (2 * (g + 1))) := by
      rw [h1]; exact congrArg (· * f (Fin.last (2 * (g + 1)))) h2
    rw [hsplit, hstep, Fin.prod_univ_castSucc]
    have hlast_g : (Fin.last g : Fin (g + 1)).val = g := rfl
    have hlast_2g : (Fin.last (2 * g) : Fin (2 * g + 1)).val = 2 * g := rfl
    simp only [Fin.val_castSucc, hlast_g, hlast_2g]; ring

/-- Exact squaring identity `(anchoredSqrt c r w₀ w x) ^ 2 = evalPoly (c w) (r w) x` off the
anchored even cuts of `r w₀` and the branch points `r w k`. -/
theorem anchoredSqrt_sq {g : ℕ} {c : ℂ → ℂ} {w₀ : ℂ} (hc₀ : c w₀ ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr₀ : IsOrderedModuli (r w₀)) (w : ℂ) {x : ℂ}
    (hx_seg : ∀ m : Fin g, x ∉ spiralSeg (r w₀) ⟨2 * m.val, by omega⟩ '' Icc 0 1)
    (hx_rw : ∀ k : Fin (2 * g + 1), x ≠ r w k) :
    (anchoredSqrt c r w₀ w x) ^ 2 = evalPoly (c w) (r w) x := by
  unfold anchoredSqrt
  rw [mul_pow, mul_pow, mul_pow, cpow_half_sq, cpow_half_sq, raySqrt_sq, ← Finset.prod_pow]
  have hprod : ∏ m : Fin g, (bridgeCutSqrt (r w₀) (r w) m x) ^ 2 =
      ∏ m : Fin g, ((x - r w ⟨2 * m.val, by omega⟩) * (x - r w ⟨2 * m.val + 1, by omega⟩)) :=
    Finset.prod_congr rfl fun m _ ↦
      bridgeCutSqrt_sq hr₀ m (hx_seg m) (hx_rw _) (hx_rw _)
  rw [hprod, evalPoly_def, prod_fin_two_mul_add_one (fun k ↦ x - r w k)]
  field_simp [hc₀]

/-- Nonvanishing of `anchoredSqrt c r w₀ w x` off the anchored even cuts and branch points. -/
theorem anchoredSqrt_ne_zero {g : ℕ} {c : ℂ → ℂ} {w₀ : ℂ} (hc₀ : c w₀ ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr₀ : IsOrderedModuli (r w₀)) {w : ℂ} (hcw : c w ≠ 0)
    {x : ℂ} (hx_seg : ∀ m : Fin g, x ∉ spiralSeg (r w₀) ⟨2 * m.val, by omega⟩ '' Icc 0 1)
    (hx_rw : ∀ k : Fin (2 * g + 1), x ≠ r w k) :
    anchoredSqrt c r w₀ w x ≠ 0 := fun h0 ↦ by
  have hsq := anchoredSqrt_sq hc₀ hr₀ w hx_seg hx_rw
  rw [h0, zero_pow two_ne_zero, eq_comm, evalPoly_eq_zero_iff] at hsq
  obtain ⟨k, hk⟩ := hsq.resolve_left hcw
  exact hx_rw k hk

/-- Spatial complex differentiability of `x ↦ anchoredSqrt c r w₀ w x`. -/
theorem differentiableAt_anchoredSqrt_right {g : ℕ} (c : ℂ → ℂ)
    (r : ℂ → Fin (2 * g + 1) → ℂ) (w₀ w : ℂ) {x : ℂ}
    (hx_seg : ∀ m : Fin g, x ∉ spiralSeg (r w₀) ⟨2 * m.val, by omega⟩ '' Icc 0 1)
    (hx_ray : ∀ t : ℝ, 0 ≤ t →
      x ≠ r w (Fin.last (2 * g)) +
        (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ)))
    (hx_d0 : ∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w₀ k‖)
    (hx_dw : ∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w k‖) :
    DifferentiableAt ℂ (anchoredSqrt c r w₀ w) x := by
  unfold anchoredSqrt
  have hray : DifferentiableAt ℂ
      (raySqrt (r w (Fin.last (2 * g))) (spiralArg (r w₀) (Fin.last (2 * g)))) x :=
    differentiableAt_raySqrt hx_ray
  have hprod : DifferentiableAt ℂ (fun z ↦ ∏ m : Fin g, bridgeCutSqrt (r w₀) (r w) m z) x := by
    refine DifferentiableAt.fun_finsetProd fun m _ ↦ ?_
    unfold bridgeCutSqrt bridgeCutLog
    let k0 : Fin (2 * g + 1) := ⟨2 * m.val, by omega⟩
    let k1 : Fin (2 * g + 1) := ⟨2 * m.val + 1, by omega⟩
    have hxr0 : x - r w₀ k0 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hx_d0 k0))
    have hxrw1 : x - r w k1 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hx_dw k1))
    have hd_num0 : DifferentiableAt ℂ (fun z : ℂ ↦ z - r w k0) x :=
      differentiableAt_id.sub_const (r w k0)
    have hd_den0 : DifferentiableAt ℂ (fun z : ℂ ↦ z - r w₀ k0) x :=
      differentiableAt_id.sub_const (r w₀ k0)
    have hlog0 : DifferentiableAt ℂ
        (fun z ↦ Complex.log ((z - r w k0) / (z - r w₀ k0))) x :=
      (hd_num0.div hd_den0 hxr0).clog (quotient_mem_slitPlane_of_dist (hx_d0 k0))
    have hcut : DifferentiableAt ℂ
        (cutLog (spiralSeg (r w₀) ⟨2 * m.val, by omega⟩)
          (spiralSegDeriv (r w₀) ⟨2 * m.val, by omega⟩)) x :=
      (hasDerivAt_cutLog (fun t _ ↦ hasDerivAt_spiralSeg (r w₀) _ t)
        (continuous_spiralSegDeriv (r w₀) _).continuousOn (hx_seg m)).differentiableAt
    have hd_num1 : DifferentiableAt ℂ (fun z : ℂ ↦ z - r w₀ k1) x :=
      differentiableAt_id.sub_const (r w₀ k1)
    have hd_den1 : DifferentiableAt ℂ (fun z : ℂ ↦ z - r w k1) x :=
      differentiableAt_id.sub_const (r w k1)
    have hlog1 : DifferentiableAt ℂ
        (fun z ↦ Complex.log ((z - r w₀ k1) / (z - r w k1))) x := by
      have hd1 : ‖r w₀ k1 - r w k1‖ < ‖x - r w k1‖ := by
        rw [norm_sub_rev]; exact hx_dw k1
      exact (hd_num1.div hd_den1 hxrw1).clog (quotient_mem_slitPlane_of_dist hd1)
    exact (differentiableAt_id.sub_const _).mul
      (((hlog0.add hcut).add hlog1).const_mul _).cexp
  exact ((differentiableAt_const _).mul hray).mul hprod

/-- Parametric complex differentiability of `w ↦ anchoredSqrt c r w₀ w x` at fixed `x`. -/
theorem differentiableAt_anchoredSqrt_left {g : ℕ} {c : ℂ → ℂ}
    {r : ℂ → Fin (2 * g + 1) → ℂ} {w₀ w : ℂ}
    (hc_diff : DifferentiableAt ℂ c w) (hc₀ : c w₀ ≠ 0)
    (hc_dist : ‖c w - c w₀‖ < ‖c w₀‖)
    (hr_diff : ∀ k, DifferentiableAt ℂ (fun ζ ↦ r ζ k) w) {x : ℂ}
    (hx_ray : ∀ t : ℝ, 0 ≤ t →
      x ≠ r w (Fin.last (2 * g)) +
        (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ)))
    (hx_d0 : ∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w₀ k‖)
    (hx_dw : ∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w k‖) :
    DifferentiableAt ℂ (fun ζ ↦ anchoredSqrt c r w₀ ζ x) w := by
  unfold anchoredSqrt
  have hc_slit : c w / c w₀ ∈ Complex.slitPlane := by
    refine mem_slitPlane_of_norm_sub_one_lt_one ?_
    have heq : c w / c w₀ - 1 = (c w - c w₀) / c w₀ := by field_simp [hc₀]
    rw [heq, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hc₀)).mpr hc_dist
  have hc_pow : DifferentiableAt ℂ (fun ζ ↦ (c ζ / c w₀) ^ ((1 : ℂ) / 2)) w :=
    differentiableAt_cpow_half_of_mem_slitPlane (hc_diff.div_const (c w₀)) hc_slit
  have hray : DifferentiableAt ℂ
      (fun ζ ↦ raySqrt (r ζ (Fin.last (2 * g))) (spiralArg (r w₀) (Fin.last (2 * g))) x) w := by
    simp_rw [raySqrt_def]
    have hslit := raySqrt_arg_mem_slitPlane hx_ray
    have hin : DifferentiableAt ℂ (fun ζ ↦ (x - r ζ (Fin.last (2 * g))) *
        Complex.exp (-Complex.I * ((spiralArg (r w₀) (Fin.last (2 * g)) + Real.pi : ℝ) : ℂ))) w :=
      ((differentiableAt_const x).sub (hr_diff (Fin.last (2 * g)))).mul_const _
    exact (differentiableAt_cpow_half_of_mem_slitPlane hin hslit).const_mul _
  have hprod : DifferentiableAt ℂ (fun ζ ↦ ∏ m : Fin g, bridgeCutSqrt (r w₀) (r ζ) m x) w := by
    refine DifferentiableAt.fun_finsetProd fun m _ ↦ ?_
    unfold bridgeCutSqrt bridgeCutLog
    let k0 : Fin (2 * g + 1) := ⟨2 * m.val, by omega⟩
    let k1 : Fin (2 * g + 1) := ⟨2 * m.val + 1, by omega⟩
    have hxrw1 : x - r w k1 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hx_dw k1))
    have hlog0 : DifferentiableAt ℂ
        (fun ζ ↦ Complex.log ((x - r ζ k0) / (x - r w₀ k0))) w :=
      (((differentiableAt_const x).sub (hr_diff k0)).div_const (x - r w₀ k0)).clog
        (quotient_mem_slitPlane_of_dist (hx_d0 k0))
    have hlog1 : DifferentiableAt ℂ
        (fun ζ ↦ Complex.log ((x - r w₀ k1) / (x - r ζ k1))) w := by
      have hd1 : ‖r w₀ k1 - r w k1‖ < ‖x - r w k1‖ := by
        rw [norm_sub_rev]; exact hx_dw k1
      exact ((differentiableAt_const (x - r w₀ k1)).div
        ((differentiableAt_const x).sub (hr_diff k1)) hxrw1).clog
        (quotient_mem_slitPlane_of_dist hd1)
    exact ((differentiableAt_const x).sub (hr_diff k1)).mul
      (((hlog0.add (differentiableAt_const _)).add hlog1).const_mul _).cexp
  exact (((differentiableAt_const _).mul hc_pow).mul hray).mul hprod

/-- Joint continuity of `p ↦ anchoredSqrt c r w₀ (φ p) (ψ p)` on `S`. -/
theorem continuousOn_anchoredSqrt {X : Type*} [TopologicalSpace X]
    {g : ℕ} {c : ℂ → ℂ} {r : ℂ → Fin (2 * g + 1) → ℂ} {w₀ : ℂ}
    {φ : X → ℂ} {ψ : X → ℂ} {S : Set X}
    (hc_cont : ContinuousOn (fun p ↦ c (φ p)) S) (hc₀ : c w₀ ≠ 0)
    (hc_dist : ∀ p ∈ S, ‖c (φ p) - c w₀‖ < ‖c w₀‖)
    (hr_cont : ∀ k, ContinuousOn (fun p ↦ r (φ p) k) S)
    (hψ_cont : ContinuousOn ψ S)
    (hx_seg : ∀ p ∈ S, ∀ m : Fin g,
      ψ p ∉ spiralSeg (r w₀) ⟨2 * m.val, by omega⟩ '' Icc 0 1)
    (hx_ray : ∀ p ∈ S, ∀ t : ℝ, 0 ≤ t →
      ψ p ≠ r (φ p) (Fin.last (2 * g)) +
        (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ)))
    (hx_d0 : ∀ p ∈ S, ∀ k : Fin (2 * g + 1), ‖r (φ p) k - r w₀ k‖ < ‖ψ p - r w₀ k‖)
    (hx_dw : ∀ p ∈ S, ∀ k : Fin (2 * g + 1), ‖r (φ p) k - r w₀ k‖ < ‖ψ p - r (φ p) k‖) :
    ContinuousOn (fun p ↦ anchoredSqrt c r w₀ (φ p) (ψ p)) S := by
  unfold anchoredSqrt
  have hc_pow : ContinuousOn (fun p ↦ (c (φ p) / c w₀) ^ ((1 : ℂ) / 2)) S := fun p hp ↦ by
    have hslit : c (φ p) / c w₀ ∈ Complex.slitPlane := by
      refine mem_slitPlane_of_norm_sub_one_lt_one ?_
      have heq : c (φ p) / c w₀ - 1 = (c (φ p) - c w₀) / c w₀ := by field_simp [hc₀]
      rw [heq, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hc₀)).mpr (hc_dist p hp)
    exact ContinuousAt.comp_continuousWithinAt (g := fun z : ℂ ↦ z ^ ((1 : ℂ) / 2))
      (f := fun q : X ↦ c (φ q) / c w₀) (continuousAt_cpow_half hslit) ((hc_cont p hp).div_const _)
  have hray : ContinuousOn (fun p ↦
      raySqrt (r (φ p) (Fin.last (2 * g))) (spiralArg (r w₀) (Fin.last (2 * g))) (ψ p)) S := by
    simp_rw [raySqrt_def]
    refine continuousOn_const.mul (fun p hp ↦ ?_)
    exact ContinuousAt.comp_continuousWithinAt (g := fun z : ℂ ↦ z ^ ((1 : ℂ) / 2))
      (f := fun q : X ↦ (ψ q - r (φ q) (Fin.last (2 * g))) *
        Complex.exp (-Complex.I * ((spiralArg (r w₀) (Fin.last (2 * g)) + Real.pi : ℝ) : ℂ)))
      (continuousAt_cpow_half (raySqrt_arg_mem_slitPlane (hx_ray p hp)))
      (((hψ_cont p hp).sub (hr_cont (Fin.last (2 * g)) p hp)).mul continuousWithinAt_const)
  have hprod : ContinuousOn (fun p ↦ ∏ m : Fin g, bridgeCutSqrt (r w₀) (r (φ p)) m (ψ p)) S := by
    refine continuousOn_finset_prod_aux Finset.univ fun m _ ↦ ?_
    unfold bridgeCutSqrt bridgeCutLog
    let k0 : Fin (2 * g + 1) := ⟨2 * m.val, by omega⟩
    let k1 : Fin (2 * g + 1) := ⟨2 * m.val + 1, by omega⟩
    have hlog0 : ContinuousOn
        (fun p ↦ Complex.log ((ψ p - r (φ p) k0) / (ψ p - r w₀ k0))) S := fun p hp ↦ by
      have hxr0 : ψ p - r w₀ k0 ≠ 0 :=
        norm_pos_iff.mp ((norm_nonneg _).trans_lt (hx_d0 p hp k0))
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.log)
        (f := fun q : X ↦ (ψ q - r (φ q) k0) / (ψ q - r w₀ k0))
        (continuousAt_clog' (quotient_mem_slitPlane_of_dist (hx_d0 p hp k0)))
        (((hψ_cont p hp).sub (hr_cont k0 p hp)).div
          ((hψ_cont p hp).sub continuousWithinAt_const) hxr0)
    have hcut : ContinuousOn
        (fun p ↦ cutLog (spiralSeg (r w₀) ⟨2 * m.val, by omega⟩)
          (spiralSegDeriv (r w₀) ⟨2 * m.val, by omega⟩) (ψ p)) S := fun p hp ↦
      ContinuousAt.comp_continuousWithinAt
        (g := cutLog (spiralSeg (r w₀) ⟨2 * m.val, by omega⟩)
          (spiralSegDeriv (r w₀) ⟨2 * m.val, by omega⟩))
        (f := ψ)
        ((hasDerivAt_cutLog (fun t _ ↦ hasDerivAt_spiralSeg (r w₀) _ t)
          (continuous_spiralSegDeriv (r w₀) _).continuousOn
          (hx_seg p hp m)).continuousAt)
        (hψ_cont p hp)
    have hlog1 : ContinuousOn
        (fun p ↦ Complex.log ((ψ p - r w₀ k1) / (ψ p - r (φ p) k1))) S := fun p hp ↦ by
      have hxrw1 : ψ p - r (φ p) k1 ≠ 0 :=
        norm_pos_iff.mp ((norm_nonneg _).trans_lt (hx_dw p hp k1))
      have hd1 : ‖r w₀ k1 - r (φ p) k1‖ < ‖ψ p - r (φ p) k1‖ := by
        rw [norm_sub_rev]; exact hx_dw p hp k1
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.log)
        (f := fun q : X ↦ (ψ q - r w₀ k1) / (ψ q - r (φ q) k1))
        (continuousAt_clog' (quotient_mem_slitPlane_of_dist hd1))
        (((hψ_cont p hp).sub continuousWithinAt_const).div
          ((hψ_cont p hp).sub (hr_cont k1 p hp)) hxrw1)
    exact (hψ_cont.sub (hr_cont k1)).mul
      (((hlog0.add hcut).add hlog1).const_mul _).cexp
  exact ((continuousOn_const.mul hc_pow).mul hray).mul hprod

/-- Joint continuity of the parametric derivative `(w, x) ↦ deriv (anchoredSqrt ... · x) w`. -/
theorem continuousOn_deriv_anchoredSqrt_left {g : ℕ}
    {c : ℂ → ℂ} {r : ℂ → Fin (2 * g + 1) → ℂ} {w₀ : ℂ} {V : Set ℂ} {K : Set ℂ}
    (hV_open : IsOpen V) (hc_diff : DifferentiableOn ℂ c V) (hc₀ : c w₀ ≠ 0)
    (hc_dist : ∀ w ∈ V, ‖c w - c w₀‖ < ‖c w₀‖)
    (hr_diff : ∀ k, DifferentiableOn ℂ (fun ζ ↦ r ζ k) V)
    (hr₀ : IsOrderedModuli (r w₀)) (hc_ne : ∀ w ∈ V, c w ≠ 0)
    (hx_seg : ∀ x ∈ K, ∀ m : Fin g,
      x ∉ spiralSeg (r w₀) ⟨2 * m.val, by omega⟩ '' Icc 0 1)
    (hx_ray : ∀ w ∈ V, ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t →
      x ≠ r w (Fin.last (2 * g)) +
        (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ)))
    (hx_d0 : ∀ w ∈ V, ∀ x ∈ K, ∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w₀ k‖)
    (hx_dw : ∀ w ∈ V, ∀ x ∈ K, ∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w k‖) :
    ContinuousOn (fun p : ℂ × ℂ ↦ deriv (fun ζ ↦ anchoredSqrt c r w₀ ζ p.2) p.1) (V ×ˢ K) := by
  let E : ℂ → ℂ → ℂ := fun w x ↦
    deriv c w * (∏ k : Fin (2 * g + 1), (x - r w k)) +
      c w * ∑ k : Fin (2 * g + 1),
        (∏ j ∈ Finset.univ.erase k, (x - r w j)) * (-deriv (fun ζ ↦ r ζ k) w)
  have hderiv_eq : ∀ p ∈ V ×ˢ K,
      deriv (fun ζ ↦ anchoredSqrt c r w₀ ζ p.2) p.1 =
        E p.1 p.2 / (2 * anchoredSqrt c r w₀ p.1 p.2) := by
    rintro ⟨w, x⟩ ⟨hw, hx⟩
    have hx_rw_all : ∀ ζ ∈ V, ∀ k : Fin (2 * g + 1), x ≠ r ζ k := fun ζ hζ k heq ↦ by
      have := hx_dw ζ hζ x hx k
      rw [heq, sub_self, norm_zero] at this
      exact not_lt_of_ge (norm_nonneg _) this
    have hd_anc : DifferentiableAt ℂ (fun ζ ↦ anchoredSqrt c r w₀ ζ x) w :=
      differentiableAt_anchoredSqrt_left
        ((hc_diff w hw).differentiableAt (hV_open.mem_nhds hw)) hc₀ (hc_dist w hw)
        (fun k ↦ ((hr_diff k) w hw).differentiableAt (hV_open.mem_nhds hw))
        (hx_ray w hw x hx) (hx_d0 w hw x hx) (hx_dw w hw x hx)
    have hsq_ev : (fun ζ ↦ (anchoredSqrt c r w₀ ζ x) ^ 2) =ᶠ[𝓝 w]
        fun ζ ↦ evalPoly (c ζ) (r ζ) x := by
      filter_upwards [hV_open.mem_nhds hw] with ζ hζ
      exact anchoredSqrt_sq hc₀ hr₀ ζ (hx_seg x hx) (hx_rw_all ζ hζ)
    have hd_poly : HasDerivAt (fun ζ ↦ evalPoly (c ζ) (r ζ) x) (E w x) w := by
      simp_rw [evalPoly_def]
      have hdc := ((hc_diff w hw).differentiableAt (hV_open.mem_nhds hw)).hasDerivAt
      have hd_prod : HasDerivAt (fun ζ ↦ ∏ k : Fin (2 * g + 1), (x - r ζ k))
          (∑ k : Fin (2 * g + 1),
            (∏ j ∈ Finset.univ.erase k, (x - r w j)) * (-deriv (fun ζ ↦ r ζ k) w)) w :=
        HasDerivAt.fun_finsetProd fun k _ ↦
          ((hasDerivAt_const w x).fun_sub
            (((hr_diff k) w hw).differentiableAt (hV_open.mem_nhds hw)).hasDerivAt).congr_deriv
            (by ring)
      exact (hdc.fun_mul hd_prod).congr_deriv rfl
    have heq_d := (HasDerivAt.fun_pow hd_anc.hasDerivAt 2).unique
      (hd_poly.congr_of_eventuallyEq hsq_ev)
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at heq_d
    have hanc_ne : anchoredSqrt c r w₀ w x ≠ 0 :=
      anchoredSqrt_ne_zero hc₀ hr₀ (hc_ne w hw) (hx_seg x hx) (hx_rw_all w hw)
    exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hanc_ne) (by linear_combination heq_d)
  refine ContinuousOn.congr ?_ hderiv_eq
  have hfst : MapsTo Prod.fst (V ×ˢ K) V := fun _ hp ↦ hp.1
  have hc'_cont : ContinuousOn (deriv c) V := (hc_diff.deriv hV_open).continuousOn
  have hr'_cont : ∀ k, ContinuousOn (deriv (fun ζ ↦ r ζ k)) V :=
    fun k ↦ ((hr_diff k).deriv hV_open).continuousOn
  have hr_fst : ∀ k, ContinuousOn (fun p : ℂ × ℂ ↦ r p.1 k) (V ×ˢ K) :=
    fun k ↦ (hr_diff k).continuousOn.comp continuousOn_fst hfst
  have hr'_fst : ∀ k, ContinuousOn (fun p : ℂ × ℂ ↦ deriv (fun ζ ↦ r ζ k) p.1) (V ×ˢ K) :=
    fun k ↦ (hr'_cont k).comp continuousOn_fst hfst
  have hE_cont : ContinuousOn (fun p : ℂ × ℂ ↦ E p.1 p.2) (V ×ˢ K) := by
    refine ((hc'_cont.comp continuousOn_fst hfst).mul
      (continuousOn_finset_prod_aux Finset.univ fun k _ ↦
        continuousOn_snd.sub (hr_fst k))).add ?_
    refine (hc_diff.continuousOn.comp continuousOn_fst hfst).mul
      (continuousOn_finset_sum_aux Finset.univ fun k _ ↦ ?_)
    exact (continuousOn_finset_prod_aux (Finset.univ.erase k) fun j _ ↦
      continuousOn_snd.sub (hr_fst j)).mul ((hr'_fst k).neg)
  have hanc_cont : ContinuousOn (fun p : ℂ × ℂ ↦ anchoredSqrt c r w₀ p.1 p.2) (V ×ˢ K) :=
    continuousOn_anchoredSqrt
      (hc_diff.continuousOn.comp continuousOn_fst hfst) hc₀
      (fun p hp ↦ hc_dist p.1 hp.1)
      hr_fst
      continuousOn_snd
      (fun p hp ↦ hx_seg p.2 hp.2)
      (fun p hp ↦ hx_ray p.1 hp.1 p.2 hp.2)
      (fun p hp ↦ hx_d0 p.1 hp.1 p.2 hp.2)
      (fun p hp ↦ hx_dw p.1 hp.1 p.2 hp.2)
  exact hE_cont.div (continuousOn_const.mul hanc_cont) fun p hp ↦
    mul_ne_zero two_ne_zero <| anchoredSqrt_ne_zero hc₀ hr₀ (hc_ne p.1 hp.1) (hx_seg p.2 hp.2)
      fun k heq ↦ by
        have hlt := hx_dw p.1 hp.1 p.2 hp.2 k
        rw [heq, sub_self, norm_zero] at hlt
        exact not_lt_of_ge (norm_nonneg _) hlt

private lemma norm_ofReal_mul_exp_I_pos {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = ρ := by
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]

/-- On any open annulus `{x | R₁ < ‖x‖ ∧ ‖x‖ < R₂}` where both `S` and `spiralSqrt c r` are
complex-differentiable square roots of `evalPoly c r`, their ratio is a single constant `±1`. -/
private lemma exists_sign_on_annulus {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ < R₂) {S : ℂ → ℂ}
    (hS_diff : ∀ x : ℂ, R₁ < ‖x‖ → ‖x‖ < R₂ → DifferentiableAt ℂ S x)
    (hS_sq : ∀ x : ℂ, R₁ < ‖x‖ → ‖x‖ < R₂ → (S x) ^ 2 = evalPoly c r x)
    (hcut : ∀ x : ℂ, R₁ < ‖x‖ → ‖x‖ < R₂ → x ∉ spiralBranchCuts r) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ x : ℂ, R₁ < ‖x‖ → ‖x‖ < R₂ → S x = ε * spiralSqrt c r x := by
  let A : Set ℂ := {x : ℂ | R₁ < ‖x‖ ∧ ‖x‖ < R₂}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hA_conn : IsPreconnected A := by
    let P : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
    have hP_cont : Continuous P := by fun_prop
    have himg : P '' (Ioo R₁ R₂ ×ˢ (Set.univ : Set ℝ)) = A := by
      ext z
      simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true, A,
        Set.mem_ofPred_eq, Prod.exists, P]
      constructor
      · rintro ⟨ρ, θ, ⟨h1, h2⟩, rfl⟩
        rw [norm_ofReal_mul_exp_I_pos (hR₁.trans_lt h1)]
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨‖z‖, Complex.arg z, ⟨h1, h2⟩, ?_⟩
        rw [mul_comm Complex.I]
        exact Complex.norm_mul_exp_arg_mul_I z
    rw [← himg]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image P hP_cont.continuousOn
  let q : ℂ → ℂ := fun x ↦ S x / spiralSqrt c r x
  have hq_sq : ∀ x ∈ A, (q x) ^ 2 = 1 := fun x hx ↦ by
    have hnot := hcut x hx.1 hx.2
    have hne := spiralSqrt_ne_zero hc hr hnot
    have hf_ne : evalPoly c r x ≠ 0 := by
      rw [evalPoly_def, ← spiralSqrt_sq c hr hnot]
      exact pow_ne_zero 2 hne
    rw [div_pow, hS_sq x hx.1 hx.2, spiralSqrt_sq c hr hnot, ← evalPoly_def, div_self hf_ne]
  have hq_diff : DifferentiableOn ℂ q A := fun x hx ↦
    ((hS_diff x hx.1 hx.2).div (differentiableAt_spiralSqrt c r (hcut x hx.1 hx.2))
      (spiralSqrt_ne_zero hc hr (hcut x hx.1 hx.2))).differentiableWithinAt
  have hq_deriv : ∀ x ∈ A, deriv q x = 0 := fun x hx ↦ by
    have hd : DifferentiableAt ℂ q x := (hq_diff x hx).differentiableAt (hA_open.mem_nhds hx)
    have hsq_ev : (fun z ↦ (q z) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hA_open.mem_nhds hx] with z hz using hq_sq z hz
    have heq := (HasDerivAt.fun_pow hd.hasDerivAt 2).unique
      ((hasDerivAt_const x (1 : ℂ)).congr_of_eventuallyEq hsq_ev)
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at heq
    have hqx_ne : q x ≠ 0 := fun h ↦ by
      have := hq_sq x hx; rw [h, zero_pow two_ne_zero] at this; exact zero_ne_one this
    exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero two_ne_zero hqx_ne)
  let ρ₀ : ℝ := (R₁ + R₂) / 2
  have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; linarith
  have hx₀_mem : (ρ₀ : ℂ) ∈ A := by
    have hnorm : ‖(ρ₀ : ℂ)‖ = ρ₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₀_pos]
    exact ⟨by rw [hnorm]; dsimp [ρ₀]; linarith, by rw [hnorm]; dsimp [ρ₀]; linarith⟩
  have hconst : ∀ x ∈ A, q x = q (ρ₀ : ℂ) := fun x hx ↦
    hA_open.is_const_of_deriv_eq_zero hA_conn hq_diff hq_deriv hx hx₀_mem
  refine ⟨q (ρ₀ : ℂ), sq_eq_one_iff.mp (hq_sq (ρ₀ : ℂ) hx₀_mem), fun x h1 h2 ↦ ?_⟩
  exact (div_eq_iff (spiralSqrt_ne_zero hc hr (hcut x h1 h2))).mp (hconst x ⟨h1, h2⟩)

/-- Two continuous square roots `S₁, S₂` of the same nowhere-vanishing function along `[a, b]`
have constant ratio `±1`. -/
private lemma sign_ratio_eq_along_curve {a b : ℝ} (hab : a ≤ b) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc a b)) {S₁ S₂ : ℂ → ℂ}
    (hS₁ : ContinuousOn S₁ (γ '' Icc a b))
    (hS₂ : ContinuousOn S₂ (γ '' Icc a b))
    (hS₂_ne : ∀ t ∈ Icc a b, S₂ (γ t) ≠ 0)
    (hsq : ∀ t ∈ Icc a b, (S₁ (γ t)) ^ 2 = (S₂ (γ t)) ^ 2) :
    S₁ (γ a) / S₂ (γ a) = S₁ (γ b) / S₂ (γ b) := by
  let q : ℝ → ℂ := fun t ↦ S₁ (γ t) / S₂ (γ t)
  have hq_cont : ContinuousOn q (Icc a b) :=
    (hS₁.comp hγ (mapsTo_image γ (Icc a b))).div
      (hS₂.comp hγ (mapsTo_image γ (Icc a b))) hS₂_ne
  have hq_vals : ∀ t ∈ Icc a b, q t = 1 ∨ q t = -1 := fun t ht ↦ by
    apply sq_eq_one_iff.mp
    rw [div_pow, hsq t ht, div_self (pow_ne_zero 2 (hS₂_ne t ht))]
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  by_contra hne
  have hconn : IsPreconnected (q '' Icc a b) := isPreconnected_Icc.image q hq_cont
  let U₁ : Set ℂ := ball (1 : ℂ) 1
  let U₂ : Set ℂ := ball (-1 : ℂ) 1
  have hsub : q '' Icc a b ⊆ U₁ ∪ U₂ := by
    rintro _ ⟨t, ht, rfl⟩
    rcases hq_vals t ht with h1 | h1
    · exact Or.inl (by simp [U₁, h1])
    · exact Or.inr (by simp [U₂, h1])
  have hdisj : Disjoint (q '' Icc a b ∩ U₁) (q '' Icc a b ∩ U₂) := by
    refine Set.disjoint_left.mpr fun z ⟨_, hz1⟩ ⟨_, hz2⟩ ↦ ?_
    have d1 : dist z 1 < 1 := hz1
    have d2 : dist z (-1) < 1 := hz2
    have d12 : (2 : ℝ) = dist (1 : ℂ) (-1) := by norm_num [dist_eq_norm]
    linarith [dist_triangle_left (1 : ℂ) (-1 : ℂ) z]
  rcases hq_vals a ha_mem with hqa | hqa <;> rcases hq_vals b hb_mem with hqb | hqb
  · exact hne (hqa.trans hqb.symm)
  · have hne1 : (q '' Icc a b ∩ U₁).Nonempty := ⟨q a, ⟨a, ha_mem, rfl⟩, by simp [U₁, hqa]⟩
    have hne2 : (q '' Icc a b ∩ U₂).Nonempty := ⟨q b, ⟨b, hb_mem, rfl⟩, by simp [U₂, hqb]⟩
    obtain ⟨z, hz⟩ := hconn U₁ U₂ isOpen_ball isOpen_ball hsub hne1 hne2
    exact Set.disjoint_left.mp hdisj ⟨hz.1, hz.2.1⟩ ⟨hz.1, hz.2.2⟩
  · have hne1 : (q '' Icc a b ∩ U₁).Nonempty := ⟨q b, ⟨b, hb_mem, rfl⟩, by simp [U₁, hqb]⟩
    have hne2 : (q '' Icc a b ∩ U₂).Nonempty := ⟨q a, ⟨a, ha_mem, rfl⟩, by simp [U₂, hqa]⟩
    obtain ⟨z, hz⟩ := hconn U₁ U₂ isOpen_ball isOpen_ball hsub hne1 hne2
    exact Set.disjoint_left.mp hdisj ⟨hz.1, hz.2.1⟩ ⟨hz.1, hz.2.2⟩
  · exact hne (hqa.trans hqb.symm)

/-- Along the antipodal spiral arc `ρ ↦ spiralPolar r₀ ρ π` on `[R_lo, R_hi]` (`0 < R_lo`),
every point has uniform positive distance from `spiralSlit r₀`. -/
private lemma exists_pos_dist_antipodal_arc {g : ℕ} (r₀ : Fin (2 * g + 1) → ℂ)
    {R_lo R_hi : ℝ} (hlo : 0 < R_lo) (hle : R_lo ≤ R_hi) :
    ∃ δ_arc > 0, ∀ ρ ∈ Icc R_lo R_hi, ∀ z ∈ spiralSlit r₀,
      δ_arc ≤ ‖spiralPolar r₀ ρ Real.pi - z‖ := by
  let K : Set ℂ := (fun ρ : ℝ ↦ spiralPolar r₀ ρ Real.pi) '' Icc R_lo R_hi
  have hK_comp : IsCompact K :=
    isCompact_Icc.image ((continuous_spiralPolar r₀).comp (continuous_id.prodMk continuous_const))
  have hdisj : Disjoint K (spiralSlit r₀) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨ρ, hρ, rfl⟩ hz
    exact ((bijOn_spiralPolar r₀).mapsTo (x := (ρ, Real.pi))
      ⟨hlo.trans_le hρ.1, Real.pi_pos, by linarith [Real.pi_pos]⟩).2 hz
  have hK_ne : K.Nonempty := ⟨spiralPolar r₀ R_lo Real.pi, R_lo, ⟨le_rfl, hle⟩, rfl⟩
  let S_cap : Set ℂ := spiralSlit r₀ ∩ closedBall 0 (R_hi + 1)
  have hScap_comp : IsCompact S_cap :=
    (isCompact_closedBall 0 (R_hi + 1)).inter_left (isClosed_spiralSlit r₀)
  by_cases hSne : S_cap.Nonempty
  · obtain ⟨⟨p₀, z₀⟩, hpz₀, hmin⟩ := (hK_comp.prod hScap_comp).exists_isMinOn
      (hK_ne.prod hSne) (continuous_fst.sub continuous_snd).norm.continuousOn
    have hpos : 0 < ‖p₀ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ by
      rw [heq] at hpz₀
      exact Set.disjoint_left.mp hdisj hpz₀.1 hpz₀.2.1)
    refine ⟨min 1 ‖p₀ - z₀‖, lt_min one_pos hpos, fun ρ hρ z hz ↦ ?_⟩
    by_cases hz_ball : ‖z‖ ≤ R_hi + 1
    · exact (min_le_right 1 _).trans
        (isMinOn_iff.mp hmin (spiralPolar r₀ ρ Real.pi, z)
          ⟨⟨ρ, hρ, rfl⟩, hz, by simpa [mem_closedBall_zero_iff] using hz_ball⟩)
    · push Not at hz_ball
      have hnorm_p : ‖spiralPolar r₀ ρ Real.pi‖ = ρ :=
        norm_spiralPolar r₀ (hlo.trans_le hρ.1).le Real.pi
      have htri : ‖z‖ - ‖spiralPolar r₀ ρ Real.pi‖ ≤ ‖spiralPolar r₀ ρ Real.pi - z‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le z _
      exact (min_le_left 1 _).trans (by linarith [hρ.2])
  · refine ⟨1, one_pos, fun ρ hρ z hz ↦ ?_⟩
    have hz_gt : R_hi + 1 < ‖z‖ := by
      by_contra hle_z; push Not at hle_z
      exact hSne ⟨z, hz, by simpa [mem_closedBall_zero_iff] using hle_z⟩
    have hnorm_p : ‖spiralPolar r₀ ρ Real.pi‖ = ρ :=
      norm_spiralPolar r₀ (hlo.trans_le hρ.1).le Real.pi
    have htri : ‖z‖ - ‖spiralPolar r₀ ρ Real.pi‖ ≤ ‖spiralPolar r₀ ρ Real.pi - z‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le z _
    linarith [hρ.2]

/-- Continuity of `(w, ρ) ↦ spiralAngle (r w) ρ` on `V ×ˢ Icc R_lo R_hi` (`R_lo > ‖r w₀ 1‖`)
when every non-initial branch point lies in `Complex.slitPlane`, yielding that the fixed antipodal
spiral arc `ρ ↦ spiralPolar (r w₀) ρ π` avoids `spiralSlit (r w)` for all `w` near `w₀`. -/
private lemma eventually_spiralSlit_avoid_antipodal_arc {g : ℕ} (hg : 1 ≤ g)
    {r : ℂ → Fin (2 * g + 1) → ℂ} {U : Set ℂ} (hU : IsOpen U) {w₀ : ℂ} (hw₀ : w₀ ∈ U)
    (hr_cont : ∀ k, ContinuousOn (fun w ↦ r w k) U)
    (hr_mod : ∀ w ∈ U, IsOrderedModuli (r w))
    (hr_slit : ∀ w ∈ U, ∀ k : Fin (2 * g + 1), k ≠ 0 → r w k ∈ Complex.slitPlane)
    {R_lo R_hi : ℝ} (hR_lo : ‖r w₀ ⟨1, by omega⟩‖ < R_lo) (_hR_le : R_lo ≤ R_hi) :
    ∀ᶠ w in 𝓝 w₀, ∀ ρ ∈ Icc R_lo R_hi, spiralPolar (r w₀) ρ Real.pi ∉ spiralSlit (r w) := by
  have hlo_pos : 0 < R_lo := (norm_nonneg _).trans_lt hR_lo
  have hr1_cont_at : ContinuousAt (fun w ↦ ‖r w ⟨1, by omega⟩‖) w₀ :=
    ((hr_cont ⟨1, by omega⟩ w₀ hw₀).continuousAt (hU.mem_nhds hw₀)).norm
  obtain ⟨δ₀, hδ₀, hball_U⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hw₀)
      (hr1_cont_at.eventually (by simpa using gt_mem_nhds hR_lo)))
  let V : Set ℂ := ball w₀ δ₀
  have hV_sub_U : V ⊆ U := fun w hw ↦ (hball_U hw).1
  have hV_r1 : ∀ w ∈ V, ‖r w ⟨1, by omega⟩‖ < R_lo := fun w hw ↦ (hball_U hw).2
  have hangle_formula : ∀ w ∈ V, ∀ ρ ∈ Icc R_lo R_hi,
      spiralAngle (r w) ρ = spiralArg (r w) ⟨1, by omega⟩ +
        ∑ k : Fin (2 * g) with k.val ≠ 0,
          (spiralArg (r w) k.succ - spiralArg (r w) k.castSucc) *
            max 0 (min 1 ((ρ - ‖r w k.castSucc‖) / (‖r w k.succ‖ - ‖r w k.castSucc‖))) := by
    intro w hw ρ hρ
    have hmod := hr_mod w (hV_sub_U hw)
    have h01 : ‖r w 0‖ < ‖r w ⟨1, by omega⟩‖ :=
      hmod (show (0 : Fin (2 * g + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one)
    have h1ρ : ‖r w ⟨1, by omega⟩‖ ≤ ρ := (hV_r1 w hw).le.trans hρ.1
    rw [spiralAngle_def]
    let k0 : Fin (2 * g) := ⟨0, by omega⟩
    let term : Fin (2 * g) → ℝ := fun k ↦
      (spiralArg (r w) k.succ - spiralArg (r w) k.castSucc) *
        max 0 (min 1 ((ρ - ‖r w k.castSucc‖) / (‖r w k.succ‖ - ‖r w k.castSucc‖)))
    have hsplit : ∑ k : Fin (2 * g), term k =
        term k0 + ∑ k : Fin (2 * g) with k.val ≠ 0, term k := by
      have heq_f : (Finset.univ.filter fun k : Fin (2 * g) ↦ k.val ≠ 0) =
          Finset.univ.erase k0 := by ext k; simp [k0, Fin.ext_iff]
      rw [heq_f, ← Finset.add_sum_erase _ term (Finset.mem_univ k0)]
    have hc0 : k0.castSucc = 0 := rfl
    have hs0 : k0.succ = ⟨1, by omega⟩ := rfl
    have hdiv_ge1 : 1 ≤ (ρ - ‖r w 0‖) / (‖r w ⟨1, by omega⟩‖ - ‖r w 0‖) :=
      (one_le_div (sub_pos.mpr h01)).mpr (by linarith)
    change spiralArg (r w) 0 + ∑ k : Fin (2 * g), term k = _
    rw [hsplit]
    dsimp only [term]
    rw [hc0, hs0, min_eq_left hdiv_ge1, max_eq_right zero_le_one, mul_one]
    ring
  have harg_cont_V : ∀ k : Fin (2 * g + 1), k ≠ 0 →
      ContinuousOn (fun w ↦ spiralArg (r w) k) V := fun k hk ↦ by
    have hkv : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    refine ContinuousOn.congr (f := fun w ↦ Complex.arg (r w k)) ?_
      (fun w _ ↦ by simp [spiralArg_def, hkv])
    exact fun w hw ↦ ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun ζ : ℂ ↦ r ζ k) (Complex.continuousAt_arg (hr_slit w (hV_sub_U hw) k hk))
      ((hr_cont k).mono hV_sub_U w hw)
  have hθ_cont : ContinuousOn (fun p : ℂ × ℝ ↦ spiralAngle (r p.1) p.2)
      (V ×ˢ Icc R_lo R_hi) := by
    have hfst : MapsTo Prod.fst (V ×ˢ Icc R_lo R_hi) V := fun _ hp ↦ hp.1
    have hsum_real : ∀ (u : Finset (Fin (2 * g))) (F : Fin (2 * g) → ℂ × ℝ → ℝ),
        (∀ k ∈ u, ContinuousOn (F k) (V ×ˢ Icc R_lo R_hi)) →
        ContinuousOn (fun p ↦ ∑ k ∈ u, F k p) (V ×ˢ Icc R_lo R_hi) := fun u F hF ↦ by
      classical
      induction u using Finset.induction_on with
      | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℂ × ℝ ↦ (0 : ℝ)) _)
      | insert a s ha ih =>
        exact ((hF a (Finset.mem_insert_self a s)).add
          (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))).congr
          fun p _ ↦ Finset.sum_insert ha
    refine ContinuousOn.congr ?_ (fun p hp ↦ hangle_formula p.1 hp.1 p.2 hp.2)
    have h1_ne : (⟨1, by omega⟩ : Fin (2 * g + 1)) ≠ 0 := by
      intro h; exact absurd (congrArg Fin.val h) (by simp)
    refine ((harg_cont_V ⟨1, by omega⟩ h1_ne).comp continuousOn_fst hfst).add
      (hsum_real (Finset.univ.filter fun k : Fin (2 * g) ↦ k.val ≠ 0) _ fun k hk ↦ ?_)
    have hkv : k.val ≠ 0 := (Finset.mem_filter.mp hk).2
    have hkc_ne : k.castSucc ≠ 0 := fun h ↦ hkv (by simpa using congrArg Fin.val h)
    have hks_ne : k.succ ≠ 0 := Fin.succ_ne_zero k
    have hrc : ContinuousOn (fun p : ℂ × ℝ ↦ ‖r p.1 k.castSucc‖) (V ×ˢ Icc R_lo R_hi) :=
      (((hr_cont k.castSucc).mono hV_sub_U).comp continuousOn_fst hfst).norm
    have hrs : ContinuousOn (fun p : ℂ × ℝ ↦ ‖r p.1 k.succ‖) (V ×ˢ Icc R_lo R_hi) :=
      (((hr_cont k.succ).mono hV_sub_U).comp continuousOn_fst hfst).norm
    have hquot : ContinuousOn
        (fun p : ℂ × ℝ ↦ (p.2 - ‖r p.1 k.castSucc‖) / (‖r p.1 k.succ‖ - ‖r p.1 k.castSucc‖))
        (V ×ˢ Icc R_lo R_hi) :=
      (continuousOn_snd.sub hrc).div (hrs.sub hrc) fun p hp ↦
        sub_ne_zero.mpr ((hr_mod p.1 (hV_sub_U hp.1) Fin.castSucc_lt_succ).ne')
    exact (((harg_cont_V k.succ hks_ne).comp continuousOn_fst hfst).sub
      ((harg_cont_V k.castSucc hkc_ne).comp continuousOn_fst hfst)).mul
      (continuousOn_const.sup (continuousOn_const.inf hquot))
  let K_prod : Set (ℂ × ℝ) := closedBall w₀ (δ₀ / 2) ×ˢ Icc R_lo R_hi
  have hK_sub : K_prod ⊆ V ×ˢ Icc R_lo R_hi :=
    Set.prod_mono (closedBall_subset_ball (half_lt_self hδ₀)) Subset.rfl
  have hK_uc : UniformContinuousOn (fun p : ℂ × ℝ ↦ spiralAngle (r p.1) p.2) K_prod :=
    ((isCompact_closedBall w₀ (δ₀ / 2)).prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hθ_cont.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at hK_uc
  obtain ⟨δ₁, hδ₁, huc⟩ := hK_uc (Real.pi / 2) (by positivity)
  filter_upwards [ball_mem_nhds w₀ (lt_min (half_pos hδ₀) hδ₁)] with w hw ρ hρ hmem_slit
  have hw_cb : w ∈ closedBall w₀ (δ₀ / 2) :=
    ball_subset_closedBall
      (Metric.mem_ball.mp hw |>.trans_le (min_le_left _ _) |> Metric.mem_ball.mpr)
  have hw₀_cb : w₀ ∈ closedBall w₀ (δ₀ / 2) := mem_closedBall_self (half_pos hδ₀).le
  have hdist_p : dist (w, ρ) (w₀, ρ) < δ₁ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
  have hang_lt : |spiralAngle (r w) ρ - spiralAngle (r w₀) ρ| < Real.pi / 2 := by
    simpa [Real.dist_eq] using huc (w, ρ) ⟨hw_cb, hρ⟩ (w₀, ρ) ⟨hw₀_cb, hρ⟩ hdist_p
  have hρ_pos : 0 < ρ := hlo_pos.trans_le hρ.1
  rw [mem_spiralSlit_iff] at hmem_slit
  rcases hmem_slit with hp0 | ⟨ρ', hρ', heq⟩
  · have hnorm := congrArg norm hp0
    rw [norm_spiralPolar (r w₀) hρ_pos.le Real.pi, norm_zero] at hnorm
    linarith
  · have hnorm : ρ = ρ' := by
      have := congrArg norm heq
      rwa [norm_spiralPolar (r w₀) hρ_pos.le Real.pi, norm_ofReal_mul_exp_I_pos hρ'] at this
    subst hnorm
    rw [spiralPolar_def] at heq
    have hexp := mul_left_cancel₀ (ofReal_ne_zero.mpr hρ_pos.ne') heq
    have h1 : Complex.exp (Complex.I *
        (((spiralAngle (r w₀) ρ + Real.pi - spiralAngle (r w) ρ : ℝ) : ℂ))) = 1 := by
      rw [ofReal_sub, mul_sub, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have him : spiralAngle (r w₀) ρ + Real.pi - spiralAngle (r w) ρ = (n : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add,
        mul_assoc, mul_re, sub_zero, intCast_re, intCast_im] at this
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have hbd := abs_lt.mp hang_lt
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hn_lt : n < 1 := by exact_mod_cast (by nlinarith : (n : ℝ) < 1)
    have hn_gt : 0 < n := by exact_mod_cast (by nlinarith : (0 : ℝ) < (n : ℝ))
    omega

/-- Master local branch-comparison theorem: near any `w₀ ∈ U` (assuming `1 ≤ g`), if `c w ≠ 0`,
`IsOrderedModuli (r w)`, and every non-initial branch point `r w k` (`k ≠ 0`) lies in
`Complex.slitPlane`, there exists an open ball `ball w₀ δ ⊆ U` on which:
1. Every separating radius `midRadius (r w₀) m` lies strictly inside a fixed open collar
   `(R_in m, R_out m) ⊆ (‖r w (2m+1)‖, ‖r w (2m+2)‖)` where `anchoredSqrt c r w₀ w` is spatially
   and parametrically holomorphic.
2. There is a single sign `ε(w) ∈ {1, -1}` (depending only on `w`, uniform across all `m : Fin g`)
   such that `anchoredSqrt c r w₀ w x = ε(w) * spiralSqrt (c w) (r w) x` on every separating
   collar `(R_in m, R_out m)`.
3. If moreover `c w₀ ∈ Complex.slitPlane`, then `ε(w) = 1` for all `w ∈ ball w₀ δ`. -/
theorem exists_anchoredSqrt_collar_and_sign {g : ℕ} (hg : 1 ≤ g)
    {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) (hc_ne : ∀ w ∈ U, c w ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr_mod : ∀ w ∈ U, IsOrderedModuli (r w))
    (hr_slit : ∀ w ∈ U, ∀ k : Fin (2 * g + 1), k ≠ 0 → r w k ∈ Complex.slitPlane)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) :
    ∃ δ > 0, ball w₀ δ ⊆ U ∧
      ∀ w ∈ ball w₀ δ,
        ‖c w - c w₀‖ < ‖c w₀‖ / 2 ∧
        ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
          (c w₀ ∈ Complex.slitPlane → ε = 1) ∧
          ∀ m : Fin g,
            let Δ_m := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖
            let R_in := ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ + Δ_m / 4
            let R_out := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - Δ_m / 4
            ‖r w ⟨2 * m.val + 1, by omega⟩‖ < R_in ∧
            R_out < ‖r w ⟨2 * m.val + 2, by omega⟩‖ ∧
            (∀ x : ℂ, R_in < ‖x‖ → ‖x‖ < R_out →
              anchoredSqrt c r w₀ w x = ε * spiralSqrt (c w) (r w) x) := by
  have hc₀ : c w₀ ≠ 0 := hc_ne w₀ hw₀
  have hr₀ : IsOrderedModuli (r w₀) := hr_mod w₀ hw₀
  let m0 : Fin g := ⟨0, hg⟩
  let R_lo : ℝ := ‖r w₀ ⟨1, by omega⟩‖ +
    (‖r w₀ ⟨2, by omega⟩‖ - ‖r w₀ ⟨1, by omega⟩‖) / 4
  let R_ext : ℝ := ‖r w₀ (Fin.last (2 * g))‖ + 2
  have h12_pos : 0 < ‖r w₀ ⟨2, by omega⟩‖ - ‖r w₀ ⟨1, by omega⟩‖ :=
    sub_pos.mpr
      (hr₀ (show (⟨1, by omega⟩ : Fin (2 * g + 1)) < ⟨2, by omega⟩ from Nat.lt_succ_self 1))
  have hR_lo_gt : ‖r w₀ ⟨1, by omega⟩‖ < R_lo := by dsimp [R_lo]; linarith
  have hR_lo_lt2 : R_lo < ‖r w₀ ⟨2, by omega⟩‖ := by dsimp [R_lo]; linarith
  have h2_le_last : ‖r w₀ ⟨2, by omega⟩‖ ≤ ‖r w₀ (Fin.last (2 * g))‖ :=
    hr₀.monotone (Fin.le_last _)
  have hR_le : R_lo ≤ R_ext := by dsimp [R_ext]; linarith
  have hlo_pos : 0 < R_lo := (norm_nonneg _).trans_lt hR_lo_gt
  obtain ⟨δ_arc, hδ_arc, hdist_arc⟩ := exists_pos_dist_antipodal_arc (r w₀) hlo_pos hR_le
  -- Minimum root gap η_gap across all 2g consecutive root pairs of r w₀:
  let gaps : Fin (2 * g) → ℝ := fun k ↦ ‖r w₀ k.succ‖ - ‖r w₀ k.castSucc‖
  have hgaps_pos : ∀ k : Fin (2 * g), 0 < gaps k := fun k ↦ sub_pos.mpr (hr₀ Fin.castSucc_lt_succ)
  have hne_2g : (Finset.univ : Finset (Fin (2 * g))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let η_r : ℝ := min (δ_arc / 3) ((Finset.univ.inf' hne_2g gaps) / 8)
  have hη_r_pos : 0 < η_r := lt_min (by positivity)
    (div_pos ((Finset.lt_inf'_iff hne_2g).mpr fun k _ ↦ hgaps_pos k) (by norm_num))
  have hη_r_arc : η_r ≤ δ_arc / 3 := min_le_left _ _
  have hη_r_gap : ∀ k : Fin (2 * g), η_r ≤ (‖r w₀ k.succ‖ - ‖r w₀ k.castSucc‖) / 8 := fun k ↦
    (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (Finset.inf'_le gaps (Finset.mem_univ k)) (by norm_num))
  -- Also continuity at p_ext = spiralPolar (r w₀) R_ext π when c w₀ ∈ slitPlane:
  let p_ext : ℂ := spiralPolar (r w₀) R_ext Real.pi
  have hR_ext_pos : 0 < R_ext := by dsimp [R_ext]; positivity
  have hp_ext_norm : ‖p_ext‖ = R_ext := norm_spiralPolar (r w₀) hR_ext_pos.le Real.pi
  -- Continuity of w ↦ spiralSqrt (c w) (r w) p_ext at w₀ when c w₀ ∈ Complex.slitPlane:
  have hcont_ext : c w₀ ∈ Complex.slitPlane →
      ∀ᶠ w in 𝓝 w₀, anchoredSqrt c r w₀ w p_ext / spiralSqrt (c w) (r w) p_ext ∈
        ball (1 : ℂ) 1 := by
    intro hc_slit
    let lastIdx : Fin (2 * g + 1) := Fin.last (2 * g)
    have hlast_ne : lastIdx ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [lastIdx] at this; omega
    have hlast_ne0 : lastIdx.val ≠ 0 := fun h ↦ hlast_ne (Fin.ext h)
    have hc_at : ContinuousAt c w₀ := (hc.continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
    have hr_at : ∀ k, ContinuousAt (fun w ↦ r w k) w₀ :=
      fun k ↦ ((hr k).continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
    have harg_at : ContinuousAt (fun w ↦ spiralArg (r w) lastIdx) w₀ := by
      have heq : (fun w ↦ spiralArg (r w) lastIdx) =ᶠ[𝓝 w₀] fun w ↦ Complex.arg (r w lastIdx) :=
        Eventually.of_forall fun w ↦ by simp [spiralArg_def, hlast_ne0]
      exact (ContinuousAt.comp (g := Complex.arg) (f := fun w ↦ r w lastIdx)
        (Complex.continuousAt_arg (hr_slit w₀ hw₀ lastIdx hlast_ne))
        (hr_at lastIdx)).congr heq.symm
    -- Outer expansion of spiralSqrt (c w) (r w) p_ext near w₀:
    have hp_ray_w₀ : ∀ t : ℝ, 0 ≤ t →
        p_ext ≠ r w₀ lastIdx +
          (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) lastIdx : ℂ)) := by
      intro t ht heq
      have hmem_ray : r w₀ lastIdx +
          (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) lastIdx : ℂ)) ∈
            spiralSlit (r w₀) := by
        have hsr : spiralRay (r w₀) t = r w₀ lastIdx +
            (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) lastIdx : ℂ)) := by
          rw [spiralRay_def, ofReal_add, add_mul, ← eq_norm_mul_exp_spiralArg]
        rw [← hsr]
        exact spiralRay_subset_spiralSlit hr₀ ⟨t, ht, rfl⟩
      have hd := hdist_arc R_ext ⟨hR_le, le_rfl⟩ _ hmem_ray
      rw [← heq, sub_self, norm_zero] at hd
      linarith
    have hslit_ray_w₀ := raySqrt_arg_mem_slitPlane hp_ray_w₀
    have hin_cont : ContinuousAt (fun w ↦ (p_ext - r w lastIdx) *
        Complex.exp (-Complex.I * ((spiralArg (r w) lastIdx + Real.pi : ℝ) : ℂ))) w₀ :=
      (continuousAt_const.sub (hr_at lastIdx)).mul
        ((continuousAt_const.mul ((harg_at.add continuousAt_const).ofReal)).cexp)
    have hev_ray_p : ∀ᶠ w in 𝓝 w₀, ∀ t : ℝ, 0 ≤ t →
        p_ext ≠ r w lastIdx +
          (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w) lastIdx : ℂ)) := by
      filter_upwards [hin_cont.eventually (Complex.isOpen_slitPlane.mem_nhds hslit_ray_w₀)]
        with w hw t ht heq
      have hexp_pi : Complex.exp (-Complex.I * ((spiralArg (r w) lastIdx + Real.pi : ℝ) : ℂ)) =
          -Complex.exp (-Complex.I * (spiralArg (r w) lastIdx : ℂ)) := by
        rw [ofReal_add, mul_add, Complex.exp_add,
          show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]; ring
      have hval : (p_ext - r w lastIdx) *
          Complex.exp (-Complex.I * ((spiralArg (r w) lastIdx + Real.pi : ℝ) : ℂ)) = -(t : ℂ) := by
        rw [heq, add_sub_cancel_left, hexp_pi, mul_neg, mul_assoc, ← Complex.exp_add,
          show Complex.I * (spiralArg (r w) lastIdx : ℂ) +
            -Complex.I * (spiralArg (r w) lastIdx : ℂ) = 0 by ring,
          Complex.exp_zero, mul_one]
      rw [hval] at hw
      rcases Complex.mem_slitPlane_iff.mp hw with hre | him
      · simp at hre; linarith
      · simp at him
    have hsp_cont : ContinuousAt (fun w ↦ spiralSqrt (c w) (r w) p_ext) w₀ := by
      have hev_eq : (fun w ↦ spiralSqrt (c w) (r w) p_ext) =ᶠ[𝓝 w₀]
          fun w ↦ (c w) ^ ((1 : ℂ) / 2) *
            raySqrt (r w lastIdx) (spiralArg (r w) lastIdx) p_ext *
            p_ext ^ g *
            ∏ m : Fin g,
              ((1 - r w ⟨2 * m.val, by omega⟩ / p_ext) ^ ((1 : ℂ) / 2) *
                (1 - r w ⟨2 * m.val + 1, by omega⟩ / p_ext) ^ ((1 : ℂ) / 2)) := by
        have hgt_ext : {t : ℝ | t < R_ext} ∈ 𝓝 ‖r w₀ lastIdx‖ :=
          gt_mem_nhds (by dsimp [R_ext]; linarith)
        filter_upwards [hU.mem_nhds hw₀, hev_ray_p,
          ((hr_at lastIdx).norm).eventually hgt_ext] with w hwU hray hn
        rw [spiralSqrt_def]
        have hmod := hr_mod w hwU
        have hprod : ∏ m : Fin g,
            cutSqrt (spiralSeg (r w) ⟨2 * m.val, by omega⟩)
              (spiralSegDeriv (r w) ⟨2 * m.val, by omega⟩) (r w ⟨2 * m.val + 1, by omega⟩) p_ext =
            ∏ m : Fin g,
              (p_ext * ((1 - r w ⟨2 * m.val, by omega⟩ / p_ext) ^ ((1 : ℂ) / 2) *
                (1 - r w ⟨2 * m.val + 1, by omega⟩ / p_ext) ^ ((1 : ℂ) / 2))) :=
          Finset.prod_congr rfl fun m _ ↦ by
            have hlt : ‖r w ⟨2 * m.val + 1, by omega⟩‖ < ‖p_ext‖ := by
              rw [hp_ext_norm]
              exact (hmod.monotone (Fin.le_last _)).trans_lt hn
            simpa [mul_assoc] using cutSqrt_eq_outer hmod ⟨2 * m.val, by omega⟩ hlt
        rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
      refine ContinuousAt.congr ?_ hev_eq.symm
      have hc_p : ContinuousAt (fun w ↦ (c w) ^ ((1 : ℂ) / 2)) w₀ :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((1 : ℂ) / 2)) (f := c)
          (continuousAt_cpow_half hc_slit) hc_at
      have hray_p : ContinuousAt
          (fun w ↦ raySqrt (r w lastIdx) (spiralArg (r w) lastIdx) p_ext) w₀ := by
        simp_rw [raySqrt_def]
        exact ((continuousAt_const.mul
          (((harg_at.add continuousAt_const).div_const 2).ofReal)).cexp).mul
          (ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((1 : ℂ) / 2))
            (f := fun w ↦ (p_ext - r w lastIdx) *
              Complex.exp (-Complex.I * ((spiralArg (r w) lastIdx + Real.pi : ℝ) : ℂ)))
            (continuousAt_cpow_half hslit_ray_w₀) hin_cont)
      have hfac_p : ∀ k : Fin (2 * g + 1),
          ContinuousAt (fun w ↦ (1 - r w k / p_ext) ^ ((1 : ℂ) / 2)) w₀ := fun k ↦ by
        have hk_lt : ‖r w₀ k‖ < ‖p_ext‖ := by
          rw [hp_ext_norm]; dsimp [R_ext]
          linarith [hr₀.monotone (Fin.le_last k)]
        have hslit_k : 1 - r w₀ k / p_ext ∈ Complex.slitPlane := by
          simpa [sub_eq_add_neg, neg_div] using
            TauCeti.one_add_div_mem_slitPlane (a := -r w₀ k) (z := p_ext) (by simpa using hk_lt)
        have hsub_k : ContinuousAt (fun w ↦ (1 : ℂ) - r w k / p_ext) w₀ :=
          ContinuousAt.sub continuousAt_const ((hr_at k).div_const p_ext)
        exact ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((1 : ℂ) / 2))
          (f := fun w ↦ (1 : ℂ) - r w k / p_ext)
          (continuousAt_cpow_half hslit_k) hsub_k
      exact ((hc_p.mul hray_p).mul continuousAt_const).mul
        (continuousAt_finset_prod_aux Finset.univ fun m _ ↦
          (hfac_p ⟨2 * m.val, by omega⟩).mul (hfac_p ⟨2 * m.val + 1, by omega⟩))
    -- Also anchoredSqrt c r w₀ · p_ext is differentiable (hence continuous) at w₀!
    have hd_anc_w₀ : DifferentiableAt ℂ (fun ζ ↦ anchoredSqrt c r w₀ ζ p_ext) w₀ :=
      differentiableAt_anchoredSqrt_left
        ((hc w₀ hw₀).differentiableAt (hU.mem_nhds hw₀)) hc₀
        (by simp [norm_pos_iff.mpr hc₀])
        (fun k ↦ ((hr k) w₀ hw₀).differentiableAt (hU.mem_nhds hw₀))
        hp_ray_w₀
        (fun k ↦ by
          rw [sub_self, norm_zero]
          exact norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ by
            have := congrArg norm heq
            rw [hp_ext_norm] at this
            dsimp [R_ext] at this
            linarith [hr₀.monotone (Fin.le_last k)]))
        (fun k ↦ by
          rw [sub_self, norm_zero]
          exact norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ by
            have := congrArg norm heq
            rw [hp_ext_norm] at this
            dsimp [R_ext] at this
            linarith [hr₀.monotone (Fin.le_last k)]))
    have hp_not_cuts0 : p_ext ∉ spiralBranchCuts (r w₀) := fun hmem ↦ by
      have hd := hdist_arc R_ext ⟨hR_le, le_rfl⟩ p_ext (spiralBranchCuts_subset_spiralSlit hr₀ hmem)
      rw [sub_self, norm_zero] at hd; linarith
    have hsp_ne0 : spiralSqrt (c w₀) (r w₀) p_ext ≠ 0 := spiralSqrt_ne_zero hc₀ hr₀ hp_not_cuts0
    have hquot_cont : ContinuousAt
        (fun w ↦ anchoredSqrt c r w₀ w p_ext / spiralSqrt (c w) (r w) p_ext) w₀ :=
      hd_anc_w₀.continuousAt.div hsp_cont hsp_ne0
    have hquot_val : anchoredSqrt c r w₀ w₀ p_ext / spiralSqrt (c w₀) (r w₀) p_ext = 1 := by
      rw [anchoredSqrt_self hc₀ r (fun k heq ↦ by
        have := congrArg norm heq; rw [hp_ext_norm] at this; dsimp [R_ext] at this
        linarith [hr₀.monotone (Fin.le_last k)]), div_self hsp_ne0]
    exact hquot_cont.eventually (hquot_val.symm ▸ isOpen_ball.mem_nhds (mem_ball_self one_pos))
  -- Combine all neighborhood conditions at w₀:
  have hev_arc := eventually_spiralSlit_avoid_antipodal_arc hg hU hw₀
    (fun k ↦ (hr k).continuousOn) hr_mod hr_slit hR_lo_gt hR_le
  have hev_c : {w | ‖c w - c w₀‖ < ‖c w₀‖ / 2} ∈ 𝓝 w₀ := by
    have hc_at : ContinuousAt c w₀ := (hc.continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
    exact Filter.mem_of_superset
      (hc_at (Metric.ball_mem_nhds _ (half_pos (norm_pos_iff.mpr hc₀))))
      fun w hw ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hev_r : (⋂ k : Fin (2 * g + 1), {w | ‖r w k - r w₀ k‖ < η_r}) ∈ 𝓝 w₀ :=
    Filter.iInter_mem.mpr fun k ↦ by
      have hr_at : ContinuousAt (fun w ↦ r w k) w₀ :=
        ((hr k).continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
      exact Filter.mem_of_superset (hr_at (Metric.ball_mem_nhds _ hη_r_pos))
        fun w hw ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hev_sign_ext : ∀ᶠ w in 𝓝 w₀,
      c w₀ ∈ Complex.slitPlane →
        anchoredSqrt c r w₀ w p_ext / spiralSqrt (c w) (r w) p_ext ∈ ball (1 : ℂ) 1 := by
    by_cases hc_s : c w₀ ∈ Complex.slitPlane
    · exact (hcont_ext hc_s).mono fun _ hw _ ↦ hw
    · exact Eventually.of_forall fun _ h ↦ absurd h hc_s
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hw₀)
      (Filter.inter_mem hev_c (Filter.inter_mem hev_r (Filter.inter_mem hev_arc hev_sign_ext))))
  refine ⟨δ, hδ_pos, fun w hw ↦ (hball hw).1, fun w hw ↦ ?_⟩
  obtain ⟨hwU, hwc, hwr_all, hw_arc, hw_ext_sign⟩ := hball hw
  have hwr : ∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < η_r :=
    fun k ↦ Set.mem_iInter.mp hwr_all k
  have hcw : c w ≠ 0 := hc_ne w hwU
  have hrw : IsOrderedModuli (r w) := hr_mod w hwU
  refine ⟨hwc, ?_⟩
  -- Define global sign ε := anchoredSqrt c r w₀ w p_ext / spiralSqrt (c w) (r w) p_ext!
  -- Check that along the antipodal arc γ(ρ) = spiralPolar (r w₀) ρ π for ρ ∈ [R_lo, R_ext],
  -- BOTH anchoredSqrt c r w₀ w and spiralSqrt (c w) (r w) are continuous and square to evalPoly!
  let γ_arc : ℝ → ℂ := fun ρ ↦ spiralPolar (r w₀) ρ Real.pi
  have hγ_cont : ContinuousOn γ_arc (Icc R_lo R_ext) :=
    ((continuous_spiralPolar (r w₀)).comp (continuous_id.prodMk continuous_const)).continuousOn
  have hγ_not_cuts_w : ∀ ρ ∈ Icc R_lo R_ext, γ_arc ρ ∉ spiralBranchCuts (r w) :=
    fun ρ hρ hmem ↦ hw_arc ρ hρ (spiralBranchCuts_subset_spiralSlit hrw hmem)
  have hγ_anc_ok : ∀ ρ ∈ Icc R_lo R_ext,
      (∀ m : Fin g, γ_arc ρ ∉ spiralSeg (r w₀) ⟨2 * m.val, by omega⟩ '' Icc 0 1) ∧
      (∀ t : ℝ, 0 ≤ t → γ_arc ρ ≠ r w (Fin.last (2 * g)) +
        (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ))) ∧
      (∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖γ_arc ρ - r w₀ k‖) ∧
      (∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖γ_arc ρ - r w k‖) := by
    intro ρ hρ
    have hslit_dist : ∀ z ∈ spiralSlit (r w₀), δ_arc ≤ ‖γ_arc ρ - z‖ := hdist_arc ρ hρ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hmem
      have hd := hslit_dist (γ_arc ρ) (spiralSeg_subset_spiralSlit hr₀ _ hmem)
      rw [sub_self, norm_zero] at hd; linarith
    · intro t ht heq
      let z_ray : ℂ := spiralRay (r w₀) t
      have hz_mem : z_ray ∈ spiralSlit (r w₀) := spiralRay_subset_spiralSlit hr₀ ⟨t, ht, rfl⟩
      have hz_eq : z_ray = r w₀ (Fin.last (2 * g)) +
          (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ)) := by
        dsimp [z_ray]; rw [spiralRay_def, ofReal_add, add_mul, ← eq_norm_mul_exp_spiralArg]
      have hd := hslit_dist z_ray hz_mem
      have hdiff : γ_arc ρ - z_ray = r w (Fin.last (2 * g)) - r w₀ (Fin.last (2 * g)) := by
        rw [heq, hz_eq]; ring
      rw [hdiff] at hd
      linarith [hwr (Fin.last (2 * g)), hη_r_arc]
    · intro k
      have hk_slit : r w₀ k ∈ spiralSlit (r w₀) := by
        by_cases hk : k = Fin.last (2 * g)
        · rw [hk]; exact spiralRay_subset_spiralSlit hr₀ ⟨0, le_rfl, spiralRay_zero _⟩
        · have hlt : k.val < 2 * g := by
            have := k.isLt; have hne : k.val ≠ 2 * g := fun h ↦ hk (Fin.ext h); omega
          exact spiralSeg_subset_spiralSlit hr₀ ⟨k.val, hlt⟩
            ⟨0, ⟨le_rfl, zero_le_one⟩, spiralSeg_zero _ _⟩
      linarith [hwr k, hη_r_arc, hslit_dist (r w₀ k) hk_slit]
    · intro k
      have hk_slit : r w₀ k ∈ spiralSlit (r w₀) := by
        by_cases hk : k = Fin.last (2 * g)
        · rw [hk]; exact spiralRay_subset_spiralSlit hr₀ ⟨0, le_rfl, spiralRay_zero _⟩
        · have hlt : k.val < 2 * g := by
            have := k.isLt; have hne : k.val ≠ 2 * g := fun h ↦ hk (Fin.ext h); omega
          exact spiralSeg_subset_spiralSlit hr₀ ⟨k.val, hlt⟩
            ⟨0, ⟨le_rfl, zero_le_one⟩, spiralSeg_zero _ _⟩
      have htri : ‖γ_arc ρ - r w₀ k‖ - ‖r w k - r w₀ k‖ ≤ ‖γ_arc ρ - r w k‖ := by
        calc ‖γ_arc ρ - r w₀ k‖ - ‖r w k - r w₀ k‖
            ≤ ‖(γ_arc ρ - r w₀ k) - (r w k - r w₀ k)‖ := norm_sub_norm_le _ _
          _ = ‖γ_arc ρ - r w k‖ := by ring_nf
      linarith [hwr k, hη_r_arc, hslit_dist (r w₀ k) hk_slit]
  let ε : ℂ := anchoredSqrt c r w₀ w p_ext / spiralSqrt (c w) (r w) p_ext
  have hp_ext_mem : R_ext ∈ Icc R_lo R_ext := ⟨hR_le, le_rfl⟩
  have hε_sq : ε ^ 2 = 1 := by
    dsimp [ε]
    have hnot := hγ_not_cuts_w R_ext hp_ext_mem
    have hne := spiralSqrt_ne_zero hcw hrw hnot
    have hf_ne : evalPoly (c w) (r w) p_ext ≠ 0 := by
      rw [evalPoly_def, ← spiralSqrt_sq (c w) hrw hnot]; exact pow_ne_zero 2 hne
    have hok := hγ_anc_ok R_ext hp_ext_mem
    have hrw_ne : ∀ k, p_ext ≠ r w k := fun k hk ↦ by
      have := hok.2.2.2 k; rw [show γ_arc R_ext = p_ext from rfl, hk, sub_self, norm_zero] at this
      exact not_lt_of_ge (norm_nonneg _) this
    rw [div_pow, anchoredSqrt_sq hc₀ hr₀ w hok.1 hrw_ne, spiralSqrt_sq (c w) hrw hnot,
      ← evalPoly_def, div_self hf_ne]
  have hε_pm : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε_sq
  have hε_one : c w₀ ∈ Complex.slitPlane → ε = 1 := fun hcs ↦ by
    have hb : ε ∈ ball (1 : ℂ) 1 := hw_ext_sign hcs
    rcases hε_pm with h1 | hm1
    · exact h1
    · rw [hm1, Metric.mem_ball, dist_eq_norm] at hb
      norm_num at hb
  refine ⟨ε, hε_pm, hε_one, fun m ↦ ?_⟩
  let k_odd : Fin (2 * g) := ⟨2 * m.val + 1, by omega⟩
  have hk_odd_c : k_odd.castSucc = ⟨2 * m.val + 1, by omega⟩ := rfl
  have hk_odd_s : k_odd.succ = ⟨2 * m.val + 2, by omega⟩ := rfl
  let Δ_m : ℝ := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖
  have hΔ_m_pos : 0 < Δ_m := sub_pos.mpr
    (hr₀ (show (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g + 1)) < ⟨2 * m.val + 2, by omega⟩ from
      Nat.lt_succ_self _))
  have hη_le_Δ : η_r ≤ Δ_m / 8 := by simpa [hk_odd_c, hk_odd_s, Δ_m] using hη_r_gap k_odd
  let R_in : ℝ := ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ + Δ_m / 4
  let R_out : ℝ := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - Δ_m / 4
  have hRin_gt : ‖r w ⟨2 * m.val + 1, by omega⟩‖ < R_in := by
    have hd := (abs_norm_sub_norm_le (r w ⟨2 * m.val + 1, by omega⟩)
      (r w₀ ⟨2 * m.val + 1, by omega⟩)).trans_lt (hwr _)
    dsimp [R_in]; linarith [abs_lt.mp hd]
  have hRout_lt : R_out < ‖r w ⟨2 * m.val + 2, by omega⟩‖ := by
    have hd := (abs_norm_sub_norm_le (r w ⟨2 * m.val + 2, by omega⟩)
      (r w₀ ⟨2 * m.val + 2, by omega⟩)).trans_lt (hwr _)
    dsimp [R_out]; linarith [abs_lt.mp hd]
  refine ⟨hRin_gt, hRout_lt, ?_⟩
  -- Verify anchoredSqrt is holomorphic on the open collar {R_in < ‖x‖ < R_out}:
  have hcollar_anc : ∀ x : ℂ, R_in < ‖x‖ → ‖x‖ < R_out →
      (∀ j : Fin g, x ∉ spiralSeg (r w₀) ⟨2 * j.val, by omega⟩ '' Icc 0 1) ∧
      (∀ t : ℝ, 0 ≤ t → x ≠ r w (Fin.last (2 * g)) +
        (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ))) ∧
      (∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w₀ k‖) ∧
      (∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w k‖) := by
    intro x hx1 hx2
    have hx_r0_gap : ∀ k : Fin (2 * g + 1), Δ_m / 4 ≤ |‖x‖ - ‖r w₀ k‖| := fun k ↦ by
      by_cases hk : k.val ≤ 2 * m.val + 1
      · have hle := hr₀.monotone (show k ≤ ⟨2 * m.val + 1, by omega⟩ from hk)
        rw [abs_of_pos (by dsimp [R_in] at hx1; linarith)]
        dsimp [R_in] at hx1; linarith
      · have hge := hr₀.monotone (show ⟨2 * m.val + 2, by omega⟩ ≤ k from by
          change 2 * m.val + 2 ≤ k.val; omega)
        rw [abs_sub_comm, abs_of_pos (by dsimp [R_out] at hx2; linarith)]
        dsimp [R_out] at hx2; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hmem
      have hnot := notMem_spiralBranchCuts_of_norm_mem_Ioo hr₀ m
        ⟨by dsimp [R_in] at hx1; linarith, by dsimp [R_out] at hx2; linarith⟩
      exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨j, hmem⟩))
    · intro t ht heq
      have hray0_norm : ‖r w₀ (Fin.last (2 * g)) +
          (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ))‖ =
          ‖r w₀ (Fin.last (2 * g))‖ + t := by
        have hsr : spiralRay (r w₀) t = r w₀ (Fin.last (2 * g)) +
            (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ)) := by
          rw [spiralRay_def, ofReal_add, add_mul, ← eq_norm_mul_exp_spiralArg]
        rw [← hsr, norm_spiralRay_eq (r w₀) ht]
      have htri : (‖r w₀ (Fin.last (2 * g))‖ + t) -
          ‖r w (Fin.last (2 * g)) - r w₀ (Fin.last (2 * g))‖ ≤ ‖x‖ := by
        rw [heq, ← hray0_norm]
        have h1 := norm_sub_norm_le
          (r w₀ (Fin.last (2 * g)) +
            (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ)))
          (r w₀ (Fin.last (2 * g)) - r w (Fin.last (2 * g)))
        rw [norm_sub_rev (r w₀ _) (r w _)] at h1
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1
      have h2_le : ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ ≤ ‖r w₀ (Fin.last (2 * g))‖ :=
        hr₀.monotone (Fin.le_last _)
      dsimp [R_out] at hx2
      linarith [hwr (Fin.last (2 * g)), hη_le_Δ, ht]
    · intro k
      exact (hwr k).trans_le (by linarith [hx_r0_gap k, abs_norm_sub_norm_le x (r w₀ k)])
    · intro k
      have htri : |‖x‖ - ‖r w₀ k‖| - ‖r w k - r w₀ k‖ ≤ ‖x - r w k‖ := by
        have h1 : ‖x - r w₀ k‖ - ‖r w k - r w₀ k‖ ≤ ‖x - r w k‖ := by
          calc ‖x - r w₀ k‖ - ‖r w k - r w₀ k‖
              ≤ ‖(x - r w₀ k) - (r w k - r w₀ k)‖ := norm_sub_norm_le _ _
            _ = ‖x - r w k‖ := by ring_nf
        linarith [abs_norm_sub_norm_le x (r w₀ k)]
      linarith [hwr k, hη_le_Δ, hx_r0_gap k]
  -- Apply exists_sign_on_annulus on (R_in, R_out):
  have hR_in_nn : 0 ≤ R_in := by dsimp [R_in]; positivity
  have hR_in_out : R_in < R_out := by dsimp [R_in, R_out, Δ_m]; linarith
  obtain ⟨ε_m, _, hε_m_eq⟩ := exists_sign_on_annulus hcw hrw hR_in_nn hR_in_out
    (fun x hx1 hx2 ↦ by
      have hok := hcollar_anc x hx1 hx2
      exact differentiableAt_anchoredSqrt_right c r w₀ w hok.1 hok.2.1 hok.2.2.1 hok.2.2.2)
    (fun x hx1 hx2 ↦ by
      have hok := hcollar_anc x hx1 hx2
      exact anchoredSqrt_sq hc₀ hr₀ w hok.1 fun k hk ↦ by
        have := hok.2.2.2 k; rw [hk, sub_self, norm_zero] at this
        exact not_lt_of_ge (norm_nonneg _) this)
    (fun x hx1 hx2 ↦ notMem_spiralBranchCuts_of_norm_mem_Ioo hrw m
      ⟨hRin_gt.trans hx1, hx2.trans hRout_lt⟩)
  -- Show ε_m = ε by evaluating along γ_arc from midRadius (r w₀) m to R_ext!
  let R_mid : ℝ := midRadius (r w₀) m
  have hR_mid_in_out : R_in < R_mid ∧ R_mid < R_out := by
    dsimp [R_mid, R_in, R_out, Δ_m]; rw [midRadius_def]; constructor <;> linarith
  have hR_mid_ge_lo : R_lo ≤ R_mid := by
    dsimp [R_lo, R_mid]; rw [midRadius_def]
    have h1 : ‖r w₀ ⟨1, by omega⟩‖ ≤ ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ :=
      hr₀.monotone (by change 1 ≤ 2 * m.val + 1; omega)
    have h2 : ‖r w₀ ⟨2, by omega⟩‖ ≤ ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ :=
      hr₀.monotone (by change 2 ≤ 2 * m.val + 2; omega)
    by_cases hm0 : m.val = 0
    · have hc1 : (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hc2 : (⟨2 * m.val + 2, by omega⟩ : Fin (2 * g + 1)) = ⟨2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hc1, hc2]; linarith
    · have h21 : ‖r w₀ ⟨2, by omega⟩‖ ≤ ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ :=
        hr₀.monotone (by change 2 ≤ 2 * m.val + 1; omega)
      linarith [hΔ_m_pos]
  have hR_mid_le_ext : R_mid ≤ R_ext := by
    dsimp [R_mid, R_ext]; rw [midRadius_def]
    have h1 := hr₀.monotone (Fin.le_last (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g + 1)))
    have h2 := hr₀.monotone (Fin.le_last (⟨2 * m.val + 2, by omega⟩ : Fin (2 * g + 1)))
    linarith
  have hsub_arc : Icc R_mid R_ext ⊆ Icc R_lo R_ext := Icc_subset_Icc_left hR_mid_ge_lo
  have hratio_eq := sign_ratio_eq_along_curve hR_mid_le_ext (hγ_cont.mono hsub_arc)
    (fun z hz ↦ by
      obtain ⟨ρ, hρ, rfl⟩ := hz
      have hok := hγ_anc_ok ρ (hsub_arc hρ)
      exact (differentiableAt_anchoredSqrt_right c r w₀ w hok.1 hok.2.1
        hok.2.2.1 hok.2.2.2).continuousAt.continuousWithinAt)
    (fun z hz ↦ by
      obtain ⟨ρ, hρ, rfl⟩ := hz
      exact (differentiableAt_spiralSqrt (c w) (r w)
        (hγ_not_cuts_w ρ (hsub_arc hρ))).continuousAt.continuousWithinAt)
    (fun ρ hρ ↦ spiralSqrt_ne_zero hcw hrw (hγ_not_cuts_w ρ (hsub_arc hρ)))
    (fun ρ hρ ↦ by
      have hok := hγ_anc_ok ρ (hsub_arc hρ)
      rw [anchoredSqrt_sq hc₀ hr₀ w hok.1 (fun k hk ↦ by
          have := hok.2.2.2 k; rw [hk, sub_self, norm_zero] at this
          exact not_lt_of_ge (norm_nonneg _) this),
        spiralSqrt_sq (c w) hrw (hγ_not_cuts_w ρ (hsub_arc hρ)), evalPoly_def])
  have hp_mid_norm : ‖γ_arc R_mid‖ = R_mid :=
    norm_spiralPolar (r w₀) (hlo_pos.trans_le hR_mid_ge_lo).le Real.pi
  have hε_m_val : anchoredSqrt c r w₀ w (γ_arc R_mid) / spiralSqrt (c w) (r w) (γ_arc R_mid) =
      ε_m := by
    have hne := spiralSqrt_ne_zero hcw hrw (hγ_not_cuts_w R_mid (hsub_arc ⟨le_rfl, hR_mid_le_ext⟩))
    rw [hε_m_eq (γ_arc R_mid) (hp_mid_norm.symm ▸ hR_mid_in_out.1)
      (hp_mid_norm.symm ▸ hR_mid_in_out.2), mul_div_cancel_right₀ _ hne]
  have hε_eq_εm : ε_m = ε := hε_m_val.symm.trans hratio_eq
  rw [hε_eq_εm] at hε_m_eq
  exact hε_m_eq

end BranchComparison

end Hyperelliptic

end
