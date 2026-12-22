module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smooth Maximum, Smooth Absolute Maximum, and $C^3$ Indicator Approximations

Constructs the Chernozhukov–Chetverikov–Kato (2013, Lemma A.2) and Zhang–Cheng (2018) smooth
maximum $F_\tau$, smooth absolute maximum $G_\tau$, quartic $C^3$ bump $g_0$, smooth indicator
$g_{\psi, z}$, and smooth maximum test function $h_{\tau, \psi, z}$, with two-sided sandwich
bounds, $C^3$ regularity on `EuclideanSpace ℝ ι`, sharp $\ell^1$ bounds on 1st–3rd coordinate
partial derivatives, global operator-norm bounds on 1st and 2nd Fréchet derivatives, an
$\ell^\infty$-Lipschitz bound, a third-order Taylor remainder bound, and a `Fin 2` witness.

## Main declarations

- `ProbabilityTheory.smoothMax`, `ProbabilityTheory.smoothAbsMax`,
  `ProbabilityTheory.smoothAbsMax_eq_smoothMax_sumElim`, `ProbabilityTheory.smoothMaxBump`,
  `ProbabilityTheory.smoothMaxBumpDerivBound`, `ProbabilityTheory.smoothIndicator`,
  `ProbabilityTheory.smoothMaxTest`: definitions and doubled-vector reduction.
- `ProbabilityTheory.sup'_le_smoothMax`, `ProbabilityTheory.smoothMax_sub_log_div_le_sup'`,
  `ProbabilityTheory.sup'_abs_le_smoothAbsMax`,
  `ProbabilityTheory.smoothAbsMax_sub_log_div_le_sup'_abs`,
  `ProbabilityTheory.smoothIndicator_eq_one_of_le`,
  `ProbabilityTheory.smoothIndicator_eq_zero_of_ge`, `ProbabilityTheory.smoothIndicator_mem_Icc`,
  `ProbabilityTheory.antitone_smoothIndicator`, `ProbabilityTheory.smoothMaxTest_eq_one_of_sup'_le`,
  `ProbabilityTheory.smoothMaxTest_eq_zero_of_le_sup'`, `ProbabilityTheory.smoothMaxTest_mem_Icc`:
  sandwich inequalities and monotonicity.
- `ProbabilityTheory.contDiff_smoothMaxBump`, `ProbabilityTheory.contDiff_smoothIndicator`,
  `ProbabilityTheory.abs_deriv_add_deriv2_add_deriv3_smoothMaxBump_le`,
  `ProbabilityTheory.contDiff_smoothMax_euclidean`,
  `ProbabilityTheory.contDiff_smoothAbsMax_euclidean`,
  `ProbabilityTheory.contDiff_smoothMaxTest_euclidean`: global $C^3$ regularity and bounds.
- `ProbabilityTheory.fderiv_smoothMax_single_nonneg`,
  `ProbabilityTheory.sum_fderiv_smoothMax_single`,
  `ProbabilityTheory.sum_abs_partial₂_smoothMax_le`,
  `ProbabilityTheory.sum_abs_partial₃_smoothMax_le`,
  `ProbabilityTheory.sum_abs_fderiv_smoothAbsMax_single_le`,
  `ProbabilityTheory.sum_abs_partial₂_smoothAbsMax_le`,
  `ProbabilityTheory.sum_abs_partial₃_smoothAbsMax_le`,
  `ProbabilityTheory.sum_abs_fderiv_smoothMaxTest_single_le`,
  `ProbabilityTheory.sum_abs_partial₂_smoothMaxTest_le`,
  `ProbabilityTheory.sum_abs_partial₃_smoothMaxTest_le`,
  `ProbabilityTheory.norm_fderiv_smoothMaxTest_le`,
  `ProbabilityTheory.norm_fderiv_fderiv_smoothMaxTest_le`: coordinate partial-derivative $\ell^1$
  and global Fréchet derivative operator-norm bounds.
- `ProbabilityTheory.abs_smoothMaxTest_sub_le`,
  `ProbabilityTheory.abs_smoothMaxTest_taylor2_remainder_le`,
  `ProbabilityTheory.smoothMax_fin_two_witness`: Lipschitz, Taylor remainder, and `Fin 2` witness.

## References

* Yunyi Zhang, Efstathios Paparoditis, Dimitris N. Politis, *Simultaneous statistical inference
  for second order parameters of time series under weak conditions*, arXiv:2110.14067 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Topology
open Filter Set

namespace ProbabilityTheory

/-! ### Core definitions -/

section Definitions

variable {ι : Type*} [Fintype ι]

/-- The smooth maximum $F_\tau(x) = \tau^{-1} \log \sum_{i \in \iota} \exp(\tau x_i)$ of a finite
real family `x : ι → ℝ` at inverse temperature `τ : ℝ`. -/
@[expose] noncomputable def smoothMax (τ : ℝ) (x : ι → ℝ) : ℝ :=
  τ⁻¹ * Real.log (∑ i : ι, Real.exp (τ * x i))

/-- Definitional expansion of `ProbabilityTheory.smoothMax`. -/
theorem smoothMax_def (τ : ℝ) (x : ι → ℝ) :
    smoothMax τ x = τ⁻¹ * Real.log (∑ i : ι, Real.exp (τ * x i)) := rfl

/-- Application form of `ProbabilityTheory.smoothMax`. -/
theorem smoothMax_apply (τ : ℝ) (x : ι → ℝ) :
    smoothMax τ x = τ⁻¹ * Real.log (∑ i : ι, Real.exp (τ * x i)) := rfl

/-- The smooth absolute maximum
$G_\tau(x) = \tau^{-1} \log (\sum_i \exp(\tau x_i) + \sum_i \exp(-\tau x_i))$
of a finite real family `x : ι → ℝ` at inverse temperature `τ : ℝ`. -/
@[expose] noncomputable def smoothAbsMax (τ : ℝ) (x : ι → ℝ) : ℝ :=
  τ⁻¹ * Real.log (∑ i : ι, Real.exp (τ * x i) + ∑ i : ι, Real.exp (-(τ * x i)))

/-- Definitional expansion of `ProbabilityTheory.smoothAbsMax`. -/
theorem smoothAbsMax_def (τ : ℝ) (x : ι → ℝ) :
    smoothAbsMax τ x =
      τ⁻¹ * Real.log (∑ i : ι, Real.exp (τ * x i) + ∑ i : ι, Real.exp (-(τ * x i))) := rfl

/-- Application form of `ProbabilityTheory.smoothAbsMax`. -/
theorem smoothAbsMax_apply (τ : ℝ) (x : ι → ℝ) :
    smoothAbsMax τ x =
      τ⁻¹ * Real.log (∑ i : ι, Real.exp (τ * x i) + ∑ i : ι, Real.exp (-(τ * x i))) := rfl

/-- `smoothAbsMax` coincides with `smoothMax` evaluated on the doubled vector `Sum.elim x (-x)`. -/
theorem smoothAbsMax_eq_smoothMax_sumElim (τ : ℝ) (x : ι → ℝ) :
    smoothAbsMax τ x = smoothMax τ (Sum.elim x (-x)) := by
  simp only [smoothAbsMax_def, smoothMax_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, mul_neg]

end Definitions

/-- The $C^3$ quartic bump $g_0(x) = (1 - \min(1, \max(x, 0))^4)^4$, equal to `1` on `(-∞, 0]`
and `0` on `[1, ∞)`. -/
@[expose] def smoothMaxBump (x : ℝ) : ℝ := (1 - min 1 (max x 0) ^ 4) ^ 4

/-- Definitional expansion of `ProbabilityTheory.smoothMaxBump`. -/
theorem smoothMaxBump_def (x : ℝ) : smoothMaxBump x = (1 - min 1 (max x 0) ^ 4) ^ 4 := rfl

/-- Application form of `ProbabilityTheory.smoothMaxBump`. -/
theorem smoothMaxBump_apply (x : ℝ) :
    smoothMaxBump x = (1 - min 1 (max x 0) ^ 4) ^ 4 := rfl

/-- Explicit positive uniform bound $g_* = 2000$ on
$|g_0'(x)| + |g_0''(x)| + |g_0'''(x)|$ for `smoothMaxBump`. -/
@[expose] def smoothMaxBumpDerivBound : ℝ := 2000

/-- Definitional expansion of `ProbabilityTheory.smoothMaxBumpDerivBound`. -/
theorem smoothMaxBumpDerivBound_def : smoothMaxBumpDerivBound = 2000 := rfl

/-- Positivity of `ProbabilityTheory.smoothMaxBumpDerivBound`. -/
theorem smoothMaxBumpDerivBound_pos : 0 < smoothMaxBumpDerivBound := by
  rw [smoothMaxBumpDerivBound_def]; norm_num

/-- The shifted and scaled $C^3$ smooth indicator $g_{\psi, z}(x) = g_0(\psi(x - z))$
approximating $\mathbf{1}_{(-\infty, z]}(x)$ with transition width $\psi^{-1}$. -/
@[expose] def smoothIndicator (ψ z x : ℝ) : ℝ := smoothMaxBump (ψ * (x - z))

/-- Definitional expansion of `ProbabilityTheory.smoothIndicator`. -/
theorem smoothIndicator_def (ψ z x : ℝ) : smoothIndicator ψ z x = smoothMaxBump (ψ * (x - z)) := rfl

/-- Application form of `ProbabilityTheory.smoothIndicator`. -/
theorem smoothIndicator_apply (ψ z x : ℝ) :
    smoothIndicator ψ z x = smoothMaxBump (ψ * (x - z)) := rfl

section SmoothMaxTestDef

variable {ι : Type*} [Fintype ι]

/-- The $C^3$ smooth maximum test function $h_{\tau, \psi, z}(x) = g_{\psi, z}(G_\tau(x))$
approximating $\mathbf{1}_{\{\max_i |x_i| \le z\}}$. -/
@[expose] noncomputable def smoothMaxTest (τ ψ z : ℝ) (x : ι → ℝ) : ℝ :=
  smoothIndicator ψ z (smoothAbsMax τ x)

/-- Definitional expansion of `ProbabilityTheory.smoothMaxTest`. -/
theorem smoothMaxTest_def (τ ψ z : ℝ) (x : ι → ℝ) :
    smoothMaxTest τ ψ z x = smoothIndicator ψ z (smoothAbsMax τ x) := rfl

/-- Application form of `ProbabilityTheory.smoothMaxTest`. -/
theorem smoothMaxTest_apply (τ ψ z : ℝ) (x : ι → ℝ) :
    smoothMaxTest τ ψ z x = smoothIndicator ψ z (smoothAbsMax τ x) := rfl

end SmoothMaxTestDef

/-! ### Sandwich inequalities and monotonicity -/

section Sandwich

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma sum_exp_mul_pos (τ : ℝ) (x : ι → ℝ) : 0 < ∑ i : ι, Real.exp (τ * x i) :=
  Finset.sum_pos (fun i _ ↦ Real.exp_pos (τ * x i)) Finset.univ_nonempty

/-- Upper sandwich inequality for `smoothMax`: for `0 < τ`,
`Finset.univ.sup' Finset.univ_nonempty x ≤ smoothMax τ x`. -/
theorem sup'_le_smoothMax {τ : ℝ} (hτ : 0 < τ) (x : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty x ≤ smoothMax τ x := by
  rw [smoothMax_def, Finset.sup'_le_iff]
  intro i hi
  have hlog : τ * x i ≤ Real.log (∑ j : ι, Real.exp (τ * x j)) := by
    rw [← Real.log_exp (τ * x i)]
    exact Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (f := fun j ↦ Real.exp (τ * x j)) (fun _ _ ↦ Real.exp_nonneg _) hi)
  calc x i = τ⁻¹ * (τ * x i) := by field_simp [hτ.ne']
    _ ≤ τ⁻¹ * Real.log (∑ j : ι, Real.exp (τ * x j)) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hτ.le)

/-- Lower sandwich inequality for `smoothMax`: for `0 < τ`,
`smoothMax τ x - Real.log (Fintype.card ι) / τ ≤ Finset.univ.sup' Finset.univ_nonempty x`. -/
theorem smoothMax_sub_log_div_le_sup' {τ : ℝ} (hτ : 0 < τ) (x : ι → ℝ) :
    smoothMax τ x - Real.log (Fintype.card ι) / τ ≤
      Finset.univ.sup' Finset.univ_nonempty x := by
  set M := Finset.univ.sup' Finset.univ_nonempty x
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i : ι, Real.exp (τ * x i) ≤ (Fintype.card ι : ℝ) * Real.exp (τ * M) :=
    (Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Finset.le_sup' x hi) hτ.le)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hlog : Real.log (∑ i : ι, Real.exp (τ * x i)) ≤ Real.log (Fintype.card ι) + τ * M :=
    (Real.log_le_log (sum_exp_mul_pos τ x) hsum).trans_eq
      (by rw [Real.log_mul hcard.ne' (Real.exp_ne_zero _), Real.log_exp])
  rw [smoothMax_def, div_eq_inv_mul]
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hτ.le)
  have hcancel : τ⁻¹ * (τ * M) = M := by field_simp [hτ.ne']
  linarith [mul_add τ⁻¹ (Real.log (Fintype.card ι)) (τ * M)]

/-- Upper sandwich inequality for `smoothAbsMax`: for `0 < τ`,
`Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) ≤ smoothAbsMax τ x`. -/
theorem sup'_abs_le_smoothAbsMax {τ : ℝ} (hτ : 0 < τ) (x : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) ≤ smoothAbsMax τ x := by
  rw [smoothAbsMax_eq_smoothMax_sumElim]
  refine (Finset.sup'_le _ _ fun i _ ↦ ?_).trans (sup'_le_smoothMax hτ (Sum.elim x (-x)))
  rcases le_or_gt 0 (x i) with hxi | hxi
  · rw [abs_of_nonneg hxi]; exact Finset.le_sup' (f := Sum.elim x (-x)) (Finset.mem_univ (.inl i))
  · rw [abs_of_neg hxi]; exact Finset.le_sup' (f := Sum.elim x (-x)) (Finset.mem_univ (.inr i))

/-- Lower sandwich inequality for `smoothAbsMax`: for `0 < τ`,
`smoothAbsMax τ x - Real.log (2 * Fintype.card ι) / τ ≤ sup'_i |x i|`. -/
theorem smoothAbsMax_sub_log_div_le_sup'_abs {τ : ℝ} (hτ : 0 < τ) (x : ι → ℝ) :
    smoothAbsMax τ x - Real.log (2 * Fintype.card ι) / τ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) := by
  rw [smoothAbsMax_eq_smoothMax_sumElim]
  have hcard : (Fintype.card (ι ⊕ ι) : ℝ) = 2 * Fintype.card ι := by
    simp only [Fintype.card_sum, Nat.cast_add]; ring
  have hsup : Finset.univ.sup' Finset.univ_nonempty (Sum.elim x (-x)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) :=
    Finset.sup'_le _ _ fun s _ ↦ by
      cases s with
      | inl i => exact (le_abs_self _).trans (Finset.le_sup' (f := fun j ↦ |x j|) (by simp))
      | inr i => exact (neg_le_abs _).trans (Finset.le_sup' (f := fun j ↦ |x j|) (by simp))
  have hsm := smoothMax_sub_log_div_le_sup' hτ (Sum.elim x (-x))
  rw [hcard] at hsm; exact hsm.trans hsup

end Sandwich

/-! ### Properties and $C^3$ regularity of `smoothMaxBump` and `smoothIndicator` -/

/-- `smoothMaxBump x = 1` whenever `x ≤ 0`. -/
theorem smoothMaxBump_eq_one_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothMaxBump x = 1 := by
  simp [smoothMaxBump_def, max_eq_right hx]

/-- `smoothMaxBump x = 0` whenever `1 ≤ x`. -/
theorem smoothMaxBump_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothMaxBump x = 0 := by
  simp [smoothMaxBump_def, max_eq_left (zero_le_one.trans hx), min_eq_left hx]

/-- On `[0, 1]`, `smoothMaxBump x = (1 - x ^ 4) ^ 4`. -/
theorem smoothMaxBump_eq_poly_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    smoothMaxBump x = (1 - x ^ 4) ^ 4 := by
  simp [smoothMaxBump_def, max_eq_left hx.1, min_eq_right hx.2]

/-- `smoothMaxBump` takes values in `[0, 1]`. -/
theorem smoothMaxBump_mem_Icc (x : ℝ) : smoothMaxBump x ∈ Icc (0 : ℝ) 1 := by
  set u := min (1 : ℝ) (max x 0)
  have hu0 : 0 ≤ u := le_min zero_le_one (le_max_right x 0)
  have hu4 : u ^ 4 ≤ 1 := (pow_le_pow_left₀ hu0 (min_le_left _ _) 4).trans_eq (one_pow 4)
  refine ⟨by rw [smoothMaxBump_def]; positivity, ?_⟩
  rw [smoothMaxBump_def]
  exact (pow_le_pow_left₀ (by linarith) (by linarith [pow_nonneg hu0 4]) 4).trans_eq (one_pow 4)

/-- `smoothMaxBump` is antitone on `ℝ`. -/
theorem antitone_smoothMaxBump : Antitone smoothMaxBump := fun x y hxy ↦ by
  set ux := min (1 : ℝ) (max x 0)
  set uy := min (1 : ℝ) (max y 0)
  have hux0 : 0 ≤ ux := le_min zero_le_one (le_max_right x 0)
  have hle : ux ≤ uy := min_le_min_left 1 (max_le_max_right 0 hxy)
  have hpow : ux ^ 4 ≤ uy ^ 4 := pow_le_pow_left₀ hux0 hle 4
  have huy4 : uy ^ 4 ≤ 1 :=
    (pow_le_pow_left₀ (hux0.trans hle) (min_le_left _ _) 4).trans_eq (one_pow 4)
  rw [smoothMaxBump_def, smoothMaxBump_def]; exact pow_le_pow_left₀ (by linarith) (by linarith) 4

/-- `smoothIndicator ψ z x = 1` whenever `0 < ψ` and `x ≤ z`. -/
theorem smoothIndicator_eq_one_of_le {ψ z x : ℝ} (hψ : 0 < ψ) (hx : x ≤ z) :
    smoothIndicator ψ z x = 1 :=
  smoothMaxBump_eq_one_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hψ.le (sub_nonpos.mpr hx))

/-- `smoothIndicator ψ z x = 0` whenever `0 < ψ` and `z + ψ⁻¹ ≤ x`. -/
theorem smoothIndicator_eq_zero_of_ge {ψ z x : ℝ} (hψ : 0 < ψ) (hx : z + ψ⁻¹ ≤ x) :
    smoothIndicator ψ z x = 0 :=
  smoothMaxBump_eq_zero_of_one_le <| by
    calc (1 : ℝ) = ψ * ψ⁻¹ := (mul_inv_cancel₀ hψ.ne').symm
      _ ≤ ψ * (x - z) := mul_le_mul_of_nonneg_left (by linarith) hψ.le

/-- `smoothIndicator ψ z x` lies in `[0, 1]` for all `ψ, z, x : ℝ`. -/
theorem smoothIndicator_mem_Icc (ψ z x : ℝ) : smoothIndicator ψ z x ∈ Icc (0 : ℝ) 1 :=
  smoothMaxBump_mem_Icc (ψ * (x - z))

/-- `smoothIndicator ψ z` is antitone for `0 < ψ`. -/
theorem antitone_smoothIndicator {ψ : ℝ} (hψ : 0 < ψ) (z : ℝ) :
    Antitone (smoothIndicator ψ z) := fun _ _ hxy ↦
  antitone_smoothMaxBump (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy z) hψ.le)

section SmoothMaxTestSandwich

variable {ι : Type*} [Fintype ι]

/-- `smoothMaxTest τ ψ z x` lies in `[0, 1]` for all `τ, ψ, z, x`. -/
theorem smoothMaxTest_mem_Icc (τ ψ z : ℝ) (x : ι → ℝ) :
    0 ≤ smoothMaxTest τ ψ z x ∧ smoothMaxTest τ ψ z x ≤ 1 :=
  smoothIndicator_mem_Icc ψ z (smoothAbsMax τ x)

variable [Nonempty ι]

/-- `smoothMaxTest τ ψ z x = 1` when `max_i |x i| ≤ z - log (2 * |ι|) / τ`. -/
theorem smoothMaxTest_eq_one_of_sup'_le {τ ψ z : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) {x : ι → ℝ}
    (hx : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) ≤
      z - Real.log (2 * Fintype.card ι) / τ) : smoothMaxTest τ ψ z x = 1 :=
  smoothIndicator_eq_one_of_le hψ (by linarith [smoothAbsMax_sub_log_div_le_sup'_abs hτ x])

/-- `smoothMaxTest τ ψ z x = 0` when `z + ψ⁻¹ ≤ max_i |x i|`. -/
theorem smoothMaxTest_eq_zero_of_le_sup' {τ ψ z : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) {x : ι → ℝ}
    (hx : z + ψ⁻¹ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)) :
    smoothMaxTest τ ψ z x = 0 :=
  smoothIndicator_eq_zero_of_ge hψ (hx.trans (sup'_abs_le_smoothAbsMax hτ x))

end SmoothMaxTestSandwich

/-! ### Piecewise gluing for $C^3$ regularity of `smoothMaxBump` -/

private lemma hasDerivAt_clamp_comp {p p' : ℝ → ℝ}
    (hp : ∀ x, HasDerivAt p (p' x) x) (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) (x : ℝ) :
    HasDerivAt (fun t ↦ p (min 1 (max t 0))) (p' (min 1 (max x 0))) x := by
  have hcl0 : ∀ y ≤ 0, min (1 : ℝ) (max y 0) = 0 := fun y hy ↦ by simp [max_eq_right hy]
  have hcl1 : ∀ y, 1 ≤ y → min (1 : ℝ) (max y 0) = 1 := fun y hy ↦ by
    simp [max_eq_left (zero_le_one.trans hy), min_eq_left hy]
  have hclI : ∀ y ∈ Icc (0 : ℝ) 1, min (1 : ℝ) (max y 0) = y := fun y hy ↦ by
    simp [max_eq_left hy.1, min_eq_right hy.2]
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [hcl0 x hx0.le, hp'0]
    exact (hasDerivAt_const x (p 0)).congr_of_eventuallyEq
      (by filter_upwards [eventually_lt_nhds hx0] with y hy; rw [hcl0 y hy.le])
  · rw [hcl0 0 le_rfl, hp'0]
    have hL : HasDerivWithinAt (fun t ↦ p (min 1 (max t 0))) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (p 0)).hasDerivWithinAt.congr (fun y hy ↦ by rw [hcl0 y hy])
        (by rw [hcl0 0 le_rfl])
    have hp0 : HasDerivWithinAt p 0 (Ici 0) 0 := by simpa [hp'0] using (hp 0).hasDerivWithinAt
    have hR : HasDerivWithinAt (fun t ↦ p (min 1 (max t 0))) 0 (Ici 0) 0 :=
      hp0.congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one),
          self_mem_nhdsWithin] with y hy1 hy0; rw [hclI y ⟨hy0, hy1.le⟩]) (by rw [hcl0 0 le_rfl])
    have hu := hL.union hR; rw [Iic_union_Ici] at hu; exact hu.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · rw [hclI x ⟨hx0.le, hx1.le⟩]
      exact (hp x).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds hx0, eventually_lt_nhds hx1] with y hy0 hy1
        rw [hclI y ⟨hy0.le, hy1.le⟩])
    · rw [hcl1 1 le_rfl, hp'1]
      have hp1 : HasDerivWithinAt p 0 (Iic 1) 1 := by simpa [hp'1] using (hp 1).hasDerivWithinAt
      have hL : HasDerivWithinAt (fun t ↦ p (min 1 (max t 0))) 0 (Iic 1) 1 :=
        hp1.congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one),
            self_mem_nhdsWithin] with y hy0 hy1; rw [hclI y ⟨hy0.le, hy1⟩]) (by rw [hcl1 1 le_rfl])
      have hR : HasDerivWithinAt (fun t ↦ p (min 1 (max t 0))) 0 (Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) (p 1)).hasDerivWithinAt.congr (fun y hy ↦ by rw [hcl1 y hy])
          (by rw [hcl1 1 le_rfl])
      have hu := hL.union hR; rw [Iic_union_Ici] at hu; exact hu.hasDerivAt Filter.univ_mem
    · rw [hcl1 x hx1.le, hp'1]
      exact (hasDerivAt_const x (p 1)).congr_of_eventuallyEq
        (by filter_upwards [eventually_gt_nhds hx1] with y hy; rw [hcl1 y hy.le])

private def bumpPoly (x : ℝ) : ℝ := (1 - x ^ 4) ^ 4

private def bumpPoly1 (x : ℝ) : ℝ := -16 * x ^ 3 * (1 - x ^ 4) ^ 3

private def bumpPoly2 (x : ℝ) : ℝ := -48 * x ^ 2 * (1 - x ^ 4) ^ 2 * (1 - 5 * x ^ 4)

private def bumpPoly3 (x : ℝ) : ℝ := -96 * x * (1 - x ^ 4) * (1 - 20 * x ^ 4 + 35 * x ^ 8)

private lemma hasDerivAt_bumpPoly (x : ℝ) : HasDerivAt bumpPoly (bumpPoly1 x) x := by
  have ha : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 4) (-4 * x ^ 3) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 4 x) using 1; ring
  have h := ha.pow 4
  rwa [show (4 : ℕ) * (1 - x ^ 4) ^ (4 - 1) * (-4 * x ^ 3) = bumpPoly1 x by unfold bumpPoly1; ring]
    at h

private lemma hasDerivAt_bumpPoly1 (x : ℝ) : HasDerivAt bumpPoly1 (bumpPoly2 x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -16 * t ^ 3) (-48 * x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).const_mul (-16 : ℝ) using 1; ring
  have ha : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 4) (-4 * x ^ 3) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 4 x) using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 4) ^ 3) (-12 * x ^ 3 * (1 - x ^ 4) ^ 2) x := by
    convert ha.pow 3 using 1; ring
  have h := h1.mul h2
  rwa [show -48 * x ^ 2 * (1 - x ^ 4) ^ 3 + -16 * x ^ 3 * (-12 * x ^ 3 * (1 - x ^ 4) ^ 2) =
      bumpPoly2 x by unfold bumpPoly2; ring] at h

private lemma hasDerivAt_bumpPoly2 (x : ℝ) : HasDerivAt bumpPoly2 (bumpPoly3 x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -48 * t ^ 2) (-96 * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (-48 : ℝ) using 1; ring
  have ha : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 4) (-4 * x ^ 3) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 4 x) using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 4) ^ 2) (-8 * x ^ 3 * (1 - x ^ 4)) x := by
    convert ha.pow 2 using 1; ring
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 - 5 * t ^ 4) (-20 * x ^ 3) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 4 x).const_mul (5 : ℝ)) using 1; ring
  have h12 : HasDerivAt (fun t : ℝ ↦ -48 * t ^ 2 * (1 - t ^ 4) ^ 2)
      (-96 * x * (1 - x ^ 4) ^ 2 + -48 * x ^ 2 * (-8 * x ^ 3 * (1 - x ^ 4))) x := h1.mul h2
  have h := h12.mul h3
  have hval : (-96 * x * (1 - x ^ 4) ^ 2 + -48 * x ^ 2 * (-8 * x ^ 3 * (1 - x ^ 4))) *
      (1 - 5 * x ^ 4) + -48 * x ^ 2 * (1 - x ^ 4) ^ 2 * (-20 * x ^ 3) = bumpPoly3 x := by
    unfold bumpPoly3; ring
  rwa [hval] at h

private lemma hasDerivAt_clamped0 (x : ℝ) :
    HasDerivAt smoothMaxBump (bumpPoly1 (min 1 (max x 0))) x :=
  hasDerivAt_clamp_comp hasDerivAt_bumpPoly (by simp [bumpPoly1]) (by simp [bumpPoly1]) x

private lemma hasDerivAt_clamped1 (x : ℝ) :
    HasDerivAt (fun t ↦ bumpPoly1 (min 1 (max t 0))) (bumpPoly2 (min 1 (max x 0))) x :=
  hasDerivAt_clamp_comp hasDerivAt_bumpPoly1 (by simp [bumpPoly2]) (by simp [bumpPoly2]) x

private lemma hasDerivAt_clamped2 (x : ℝ) :
    HasDerivAt (fun t ↦ bumpPoly2 (min 1 (max t 0))) (bumpPoly3 (min 1 (max x 0))) x :=
  hasDerivAt_clamp_comp hasDerivAt_bumpPoly2 (by simp [bumpPoly3]) (by simp [bumpPoly3]) x

private lemma deriv_smoothMaxBump_eq :
    deriv smoothMaxBump = fun x ↦ bumpPoly1 (min 1 (max x 0)) :=
  funext fun x ↦ (hasDerivAt_clamped0 x).deriv

private lemma deriv2_smoothMaxBump_eq :
    deriv^[2] smoothMaxBump = fun x ↦ bumpPoly2 (min 1 (max x 0)) := by
  change deriv (deriv smoothMaxBump) = _; rw [deriv_smoothMaxBump_eq]
  exact funext fun x ↦ (hasDerivAt_clamped1 x).deriv

private lemma deriv3_smoothMaxBump_eq :
    deriv^[3] smoothMaxBump = fun x ↦ bumpPoly3 (min 1 (max x 0)) := by
  change deriv (deriv^[2] smoothMaxBump) = _; rw [deriv2_smoothMaxBump_eq]
  exact funext fun x ↦ (hasDerivAt_clamped2 x).deriv

/-- `smoothMaxBump` is globally $C^3$ on `ℝ`. -/
theorem contDiff_smoothMaxBump : ContDiff ℝ 3 smoothMaxBump := by
  have hc3 : Continuous (fun x : ℝ ↦ bumpPoly3 (min 1 (max x 0))) := by unfold bumpPoly3; fun_prop
  have hc2 : ContDiff ℝ 1 (fun x : ℝ ↦ bumpPoly2 (min 1 (max x 0))) :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_clamped2 x).differentiableAt,
      by rwa [show deriv (fun x : ℝ ↦ bumpPoly2 (min 1 (max x 0))) = _ from
        funext fun x ↦ (hasDerivAt_clamped2 x).deriv]⟩
  have hc1 : ContDiff ℝ 2 (fun x : ℝ ↦ bumpPoly1 (min 1 (max x 0))) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_clamped1 x).differentiableAt, by simp, ?_⟩
    rwa [show deriv (fun x : ℝ ↦ bumpPoly1 (min 1 (max x 0))) = _ from
      funext fun x ↦ (hasDerivAt_clamped1 x).deriv]
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (hasDerivAt_clamped0 x).differentiableAt, by simp, by rwa [deriv_smoothMaxBump_eq]⟩

/-- `smoothIndicator ψ z` is globally $C^3$ on `ℝ`. -/
theorem contDiff_smoothIndicator (ψ z : ℝ) : ContDiff ℝ 3 (smoothIndicator ψ z) :=
  contDiff_smoothMaxBump.comp (by fun_prop : ContDiff ℝ 3 (fun x : ℝ ↦ ψ * (x - z)))

/-- Uniform explicit bound
$|g_0'(x)| + |g_0''(x)| + |g_0'''(x)| \le \mathrm{smoothMaxBumpDerivBound}$ for all `x : ℝ`. -/
theorem abs_deriv_add_deriv2_add_deriv3_smoothMaxBump_le (x : ℝ) :
    |deriv smoothMaxBump x| + |deriv^[2] smoothMaxBump x| + |deriv^[3] smoothMaxBump x| ≤
      smoothMaxBumpDerivBound := by
  rw [deriv_smoothMaxBump_eq, deriv2_smoothMaxBump_eq, deriv3_smoothMaxBump_eq,
    smoothMaxBumpDerivBound_def]
  set u := min (1 : ℝ) (max x 0)
  have hu0 : 0 ≤ u := le_min zero_le_one (le_max_right x 0)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 := by nlinarith
  have hu4 : u ^ 4 ≤ 1 := by nlinarith
  have hu4_nn : 0 ≤ u ^ 4 := by positivity
  have h1u4_nn : 0 ≤ 1 - u ^ 4 := by linarith
  have h1u4_le : 1 - u ^ 4 ≤ 1 := by linarith
  have h1 : |bumpPoly1 u| ≤ 16 := by
    rw [bumpPoly1, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16),
      abs_of_nonneg (by positivity : 0 ≤ u ^ 3),
      abs_of_nonneg (by positivity : 0 ≤ (1 - u ^ 4) ^ 3)]
    have hpow : (1 - u ^ 4) ^ 3 ≤ 1 := (pow_le_pow_left₀ h1u4_nn h1u4_le 3).trans_eq (one_pow 3)
    linarith [(mul_le_mul hu3 hpow (by positivity) zero_le_one).trans_eq (one_mul 1)]
  have h2 : |bumpPoly2 u| ≤ 192 := by
    rw [bumpPoly2, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 48),
      abs_of_nonneg (by positivity : 0 ≤ u ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ (1 - u ^ 4) ^ 2)]
    have hpow : (1 - u ^ 4) ^ 2 ≤ 1 := (pow_le_pow_left₀ h1u4_nn h1u4_le 2).trans_eq (one_pow 2)
    have hfac : |1 - 5 * u ^ 4| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hprod : 48 * u ^ 2 * (1 - u ^ 4) ^ 2 ≤ 48 := by
      linarith [(mul_le_mul hu2 hpow (by positivity) zero_le_one).trans_eq (one_mul 1)]
    exact (mul_le_mul hprod hfac (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have h3 : |bumpPoly3 u| ≤ 1536 := by
    rw [bumpPoly3, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 96),
      abs_of_nonneg hu0, abs_of_nonneg h1u4_nn]
    have hfac : |1 - 20 * u ^ 4 + 35 * u ^ 8| ≤ 16 := abs_le.mpr ⟨by
      have := sq_nonneg (u ^ 4 - 2 / 7)
      linarith [show 1 - 20 * u ^ 4 + 35 * u ^ 8 = 35 * (u ^ 4 - 2 / 7) ^ 2 - 13 / 7 by ring], by
      have : 0 ≤ (1 - u ^ 4) * (15 + 35 * u ^ 4) := by positivity
      linarith [show 1 - 20 * u ^ 4 + 35 * u ^ 8 = 16 - (1 - u ^ 4) * (15 + 35 * u ^ 4) by ring]⟩
    have hprod : 96 * u * (1 - u ^ 4) ≤ 96 := by
      linarith [(mul_le_mul hu1 h1u4_le h1u4_nn zero_le_one).trans_eq (one_mul 1)]
    exact (mul_le_mul hprod hfac (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  linarith

private lemma deriv_iter_affine_comp {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (ψ z : ℝ) :
    (deriv (fun t ↦ g (ψ * (t - z))) = fun t ↦ deriv g (ψ * (t - z)) * ψ) ∧
    (deriv^[2] (fun t ↦ g (ψ * (t - z))) = fun t ↦ deriv^[2] g (ψ * (t - z)) * ψ ^ 2) ∧
    (deriv^[3] (fun t ↦ g (ψ * (t - z))) = fun t ↦ deriv^[3] g (ψ * (t - z)) * ψ ^ 3) := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ ψ * (r - z)) ψ t := fun t ↦ by
    simpa using ((hasDerivAt_id t).sub_const z).const_mul ψ
  have hg1 : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hg2 : ContDiff ℝ 1 (deriv^[2] g) := (contDiff_succ_iff_deriv.mp hg1).2.2
  have hd1 : deriv (fun t ↦ g (ψ * (t - z))) = fun t ↦ deriv g (ψ * (t - z)) * ψ := funext fun t ↦
    (((hg.differentiable (by norm_num) _).hasDerivAt).comp t (hlin t)).deriv
  have hd2 : deriv^[2] (fun t ↦ g (ψ * (t - z))) = fun t ↦ deriv^[2] g (ψ * (t - z)) * ψ ^ 2 := by
    change deriv (deriv (fun t ↦ g (ψ * (t - z)))) = _; rw [hd1]
    refine funext fun t ↦ ?_
    change deriv (fun y ↦ deriv g (ψ * (y - z)) * ψ) t = deriv (deriv g) (ψ * (t - z)) * ψ ^ 2
    exact ((((hg1.differentiable (by norm_num) _).hasDerivAt).comp t (hlin t)).mul_const ψ
      ).deriv.trans (by ring)
  have hd3 : deriv^[3] (fun t ↦ g (ψ * (t - z))) = fun t ↦ deriv^[3] g (ψ * (t - z)) * ψ ^ 3 := by
    change deriv (deriv^[2] (fun t ↦ g (ψ * (t - z)))) = _; rw [hd2]
    refine funext fun t ↦ ?_
    change deriv (fun y ↦ deriv^[2] g (ψ * (y - z)) * ψ ^ 2) t =
      deriv (deriv^[2] g) (ψ * (t - z)) * ψ ^ 3
    exact ((((hg2.differentiable (by norm_num) _).hasDerivAt).comp t (hlin t)).mul_const (ψ ^ 2)
      ).deriv.trans (by ring)
  exact ⟨hd1, hd2, hd3⟩

/-- First derivative bound `|deriv (smoothIndicator ψ z) x| ≤ smoothMaxBumpDerivBound * ψ`
for `0 < ψ`. -/
theorem abs_deriv_smoothIndicator_le {ψ : ℝ} (hψ : 0 < ψ) (z x : ℝ) :
    |deriv (smoothIndicator ψ z) x| ≤ smoothMaxBumpDerivBound * ψ := by
  change |deriv (fun t ↦ smoothMaxBump (ψ * (t - z))) x| ≤ _
  rw [congrFun (deriv_iter_affine_comp contDiff_smoothMaxBump ψ z).1 x, abs_mul, abs_of_pos hψ]
  have hb := abs_deriv_add_deriv2_add_deriv3_smoothMaxBump_le (ψ * (x - z))
  have h1 : |deriv smoothMaxBump (ψ * (x - z))| ≤ smoothMaxBumpDerivBound := by
    linarith [abs_nonneg (deriv^[2] smoothMaxBump (ψ * (x - z))),
      abs_nonneg (deriv^[3] smoothMaxBump (ψ * (x - z)))]
  exact mul_le_mul_of_nonneg_right h1 hψ.le

/-- Second derivative bound
`|deriv^[2] (smoothIndicator ψ z) x| ≤ smoothMaxBumpDerivBound * ψ ^ 2` for `0 < ψ`. -/
theorem abs_deriv2_smoothIndicator_le {ψ : ℝ} (hψ : 0 < ψ) (z x : ℝ) :
    |deriv^[2] (smoothIndicator ψ z) x| ≤ smoothMaxBumpDerivBound * ψ ^ 2 := by
  change |deriv^[2] (fun t ↦ smoothMaxBump (ψ * (t - z))) x| ≤ _
  rw [congrFun (deriv_iter_affine_comp contDiff_smoothMaxBump ψ z).2.1 x, abs_mul,
    abs_of_pos (sq_pos_of_pos hψ)]
  have hb := abs_deriv_add_deriv2_add_deriv3_smoothMaxBump_le (ψ * (x - z))
  have h2 : |deriv^[2] smoothMaxBump (ψ * (x - z))| ≤ smoothMaxBumpDerivBound := by
    linarith [abs_nonneg (deriv smoothMaxBump (ψ * (x - z))),
      abs_nonneg (deriv^[3] smoothMaxBump (ψ * (x - z)))]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg ψ)

/-- Third derivative bound
`|deriv^[3] (smoothIndicator ψ z) x| ≤ smoothMaxBumpDerivBound * ψ ^ 3` for `0 < ψ`. -/
theorem abs_deriv3_smoothIndicator_le {ψ : ℝ} (hψ : 0 < ψ) (z x : ℝ) :
    |deriv^[3] (smoothIndicator ψ z) x| ≤ smoothMaxBumpDerivBound * ψ ^ 3 := by
  change |deriv^[3] (fun t ↦ smoothMaxBump (ψ * (t - z))) x| ≤ _
  rw [congrFun (deriv_iter_affine_comp contDiff_smoothMaxBump ψ z).2.2 x, abs_mul,
    abs_of_pos (pow_pos hψ 3)]
  have hb := abs_deriv_add_deriv2_add_deriv3_smoothMaxBump_le (ψ * (x - z))
  have h3 : |deriv^[3] smoothMaxBump (ψ * (x - z))| ≤ smoothMaxBumpDerivBound := by
    linarith [abs_nonneg (deriv smoothMaxBump (ψ * (x - z))),
      abs_nonneg (deriv^[2] smoothMaxBump (ψ * (x - z)))]
  exact mul_le_mul_of_nonneg_right h3 (pow_nonneg hψ.le 3)

/-! ### $C^3$ regularity and coordinate partial derivatives on `EuclideanSpace ℝ ι` -/

section EuclideanHelpers

private noncomputable abbrev p1 {α : Type*} [DecidableEq α]
    (f : EuclideanSpace ℝ α → ℝ) (i : α) (x : EuclideanSpace ℝ α) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

private noncomputable abbrev p2 {α : Type*} [DecidableEq α]
    (f : EuclideanSpace ℝ α → ℝ) (i j : α) (x : EuclideanSpace ℝ α) : ℝ :=
  p1 (p1 f i) j x

private noncomputable abbrev p3 {α : Type*} [DecidableEq α]
    (f : EuclideanSpace ℝ α → ℝ) (i j k : α) (x : EuclideanSpace ℝ α) : ℝ :=
  p1 (p2 f i j) k x

private lemma contDiff_p1 {α : Type*} [Fintype α] [DecidableEq α]
    {f : EuclideanSpace ℝ α → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (a : α) :
    ContDiff ℝ (n : ℕ) (p1 f a) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)).contDiff.comp
    (hf.fderiv_right (by norm_cast))

private lemma contDiff_exp_sum_euclidean {ι : Type*} [Fintype ι] (τ : ℝ) :
    ContDiff ℝ 3 (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, Real.exp (τ * x i)) :=
  ContDiff.sum fun i _ ↦
    Real.contDiff_exp.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

private lemma sum_proj_single {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (i : ι) :
    (∑ j : ι, c j • EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.single i 1) = c i := by
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
    PiLp.single_apply]
  rw [Finset.sum_eq_single i] <;> simp_all

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  symm
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma abs_coord_le_norm {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (i : ι) :
    |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma hasDerivAt_line_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • y)) (fderiv ℝ f (x + t • y) y) t :=
  (hf (x + t • y)).hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const y).const_add x)

private lemma hasFDerivAt_scalar_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {G : E → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g (G x)) (hG : DifferentiableAt ℝ G x) :
    HasFDerivAt (fun y ↦ g (G y)) (deriv g (G x) • fderiv ℝ G x) x := by
  have hc := hg.hasDerivAt.hasFDerivAt.comp x hG.hasFDerivAt
  have heq : ContinuousLinearMap.toSpanSingleton ℝ (deriv g (G x)) ∘L fderiv ℝ G x =
      deriv g (G x) • fderiv ℝ G x := by
    ext v; simp [mul_comm]
  rwa [heq] at hc

private noncomputable def doubleLinearMap {ι : Type*} [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Sum.elim (⇑x) (-⇑x))
      map_add' := fun x y ↦ by ext s; cases s with | inl i => simp | inr i => simp; ring
      map_smul' := fun c x ↦ by ext s; cases s with | inl i => simp | inr i => simp }

private lemma doubleLinearMap_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    doubleLinearMap (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single (Sum.inl i : ι ⊕ ι) 1 -
        EuclideanSpace.single (Sum.inr i : ι ⊕ ι) 1 := by
  ext s
  cases s with
  | inl j =>
    simp only [doubleLinearMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.toLp_apply, Sum.elim_inl, PiLp.sub_apply, PiLp.single_apply,
      Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sub_zero]
  | inr j =>
    simp only [doubleLinearMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.toLp_apply, Sum.elim_inr, Pi.neg_apply, PiLp.sub_apply,
      PiLp.single_apply, reduceCtorEq, ↓reduceIte, Sum.inr.injEq, zero_sub]

private lemma p1_comp_doubleLinearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ (ι ⊕ ι) → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f (doubleLinearMap x)) (i : ι) :
    p1 (fun y ↦ f (doubleLinearMap y)) i x =
      p1 f (Sum.inl i) (doubleLinearMap x) - p1 f (Sum.inr i) (doubleLinearMap x) := by
  change fderiv ℝ (f ∘ doubleLinearMap) x (EuclideanSpace.single i 1) = _
  rw [fderiv_comp x hf doubleLinearMap.differentiableAt, doubleLinearMap.fderiv]
  simp only [ContinuousLinearMap.comp_apply, doubleLinearMap_single, map_sub, p1]

end EuclideanHelpers

section EuclideanCalculus

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `smoothMax τ` is globally $C^3$ on `EuclideanSpace ℝ ι`. -/
theorem contDiff_smoothMax_euclidean (τ : ℝ) :
    ContDiff ℝ 3 (fun x : EuclideanSpace ℝ ι ↦ smoothMax τ x) :=
  contDiff_const.mul ((contDiff_exp_sum_euclidean τ).log fun x ↦ (sum_exp_mul_pos τ x).ne')

/-- `smoothAbsMax τ` is globally $C^3$ on `EuclideanSpace ℝ ι`. -/
theorem contDiff_smoothAbsMax_euclidean (τ : ℝ) :
    ContDiff ℝ 3 (fun x : EuclideanSpace ℝ ι ↦ smoothAbsMax τ x) := by
  have hsum : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ ι ↦
      ∑ i : ι, Real.exp (τ * x i) + ∑ i : ι, Real.exp (-(τ * x i))) :=
    (contDiff_exp_sum_euclidean τ).add (ContDiff.sum fun i _ ↦
      Real.contDiff_exp.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).neg)
  exact contDiff_const.mul (hsum.log fun x ↦ (add_pos (sum_exp_mul_pos τ x)
    (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty)).ne')

/-- `smoothMaxTest τ ψ z` is globally $C^3$ on `EuclideanSpace ℝ ι`. -/
theorem contDiff_smoothMaxTest_euclidean (τ ψ z : ℝ) :
    ContDiff ℝ 3 (fun x : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z x) :=
  (contDiff_smoothIndicator ψ z).comp (contDiff_smoothAbsMax_euclidean τ)

private noncomputable def softmaxWeight (τ : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  Real.exp (τ * x i) / ∑ j : ι, Real.exp (τ * x j)

private lemma softmaxWeight_nonneg (τ : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    0 ≤ softmaxWeight τ x i :=
  div_nonneg (Real.exp_nonneg _) (sum_exp_mul_pos τ x).le

private lemma sum_softmaxWeight (τ : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, softmaxWeight τ x i = 1 := by
  simp only [softmaxWeight, ← Finset.sum_div]; exact div_self (sum_exp_mul_pos τ x).ne'

private lemma hasFDerivAt_smoothMax_euclidean {τ : ℝ} (hτ : τ ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ smoothMax τ y)
      (∑ i : ι, softmaxWeight τ x i • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hfull :=
    ((HasFDerivAt.fun_sum fun i _ ↦ by
      simpa [smul_smul] using
        (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).const_mul τ).exp).log
      (sum_exp_mul_pos τ x).ne').const_mul τ⁻¹
  have heq :
      τ⁻¹ • ((∑ j : ι, Real.exp (τ * x j))⁻¹ •
          ∑ i : ι, (Real.exp (τ * x i) * τ) • EuclideanSpace.proj (𝕜 := ℝ) i) =
        ∑ i : ι, softmaxWeight τ x i • EuclideanSpace.proj (𝕜 := ℝ) i := by
    ext v
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, smul_eq_mul,
      Finset.mul_sum, softmaxWeight]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hτ, (sum_exp_mul_pos τ x).ne']
  rw [← heq]; exact hfull

private lemma hasFDerivAt_softmaxWeight [DecidableEq ι] (τ : ℝ) (i : ι)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ softmaxWeight τ y i)
      (∑ j : ι, (τ * (softmaxWeight τ x i * (if i = j then 1 else 0) -
          softmaxWeight τ x i * softmaxWeight τ x j)) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  set S := ∑ j : ι, Real.exp (τ * x j)
  have hS : S ≠ 0 := (sum_exp_mul_pos τ x).ne'
  have hexp : ∀ j : ι, HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ Real.exp (τ * y j))
      ((Real.exp (τ * x j) * τ) • EuclideanSpace.proj (𝕜 := ℝ) j) x := fun j ↦ by
    simpa [smul_smul] using
      (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x)).const_mul τ).exp
  have hden := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hexp j
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (∑ j : ι, Real.exp (τ * y j))⁻¹)
      ((-S ^ 2)⁻¹ • ∑ j : ι, (Real.exp (τ * x j) * τ) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
    have hi := (hasFDerivAt_inv' (𝕜 := ℝ) hS).comp x hden
    have heq : (-ContinuousLinearMap.mulLeftRight ℝ ℝ S⁻¹ S⁻¹) ∘L
        ∑ j : ι, (Real.exp (τ * x j) * τ) • EuclideanSpace.proj (𝕜 := ℝ) j =
      (-S ^ 2)⁻¹ • ∑ j : ι, (Real.exp (τ * x j) * τ) • EuclideanSpace.proj (𝕜 := ℝ) j := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.mulLeftRight_apply, smul_apply, smul_eq_mul]
      field_simp [hS]
    rwa [heq] at hi
  have hm := (hexp i).mul hinv
  have hfun : (fun y : EuclideanSpace ℝ ι ↦ Real.exp (τ * y i)) *
      (fun y : EuclideanSpace ℝ ι ↦ (∑ j : ι, Real.exp (τ * y j))⁻¹) =
      fun y : EuclideanSpace ℝ ι ↦ softmaxWeight τ y i := by
    ext y; simp only [Pi.mul_apply, softmaxWeight, div_eq_mul_inv]
  rw [hfun] at hm
  have hdelta : ∀ v : EuclideanSpace ℝ ι,
      ∑ j : ι, τ * (Real.exp (τ * x i) / S * (if i = j then (1 : ℝ) else 0) -
          Real.exp (τ * x i) / S * (Real.exp (τ * x j) / S)) * v j =
        τ * (Real.exp (τ * x i) / S) * v i -
          ∑ j : ι, τ * (Real.exp (τ * x i) / S) * (Real.exp (τ * x j) / S) * v j := fun v ↦ by
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single i] <;> simp_all [Ne.symm]
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  have heq :
      Real.exp (τ * x i) • ((-S ^ 2)⁻¹ •
          ∑ j : ι, (Real.exp (τ * x j) * τ) • EuclideanSpace.proj (𝕜 := ℝ) j) +
        S⁻¹ • ((Real.exp (τ * x i) * τ) • EuclideanSpace.proj (𝕜 := ℝ) i) =
      ∑ j : ι, (τ * (softmaxWeight τ x i * (if i = j then 1 else 0) -
          softmaxWeight τ x i * softmaxWeight τ x j)) • EuclideanSpace.proj (𝕜 := ℝ) j := by
    ext v
    simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply,
      smul_eq_mul, softmaxWeight]
    rw [hdelta v, Finset.mul_sum, Finset.mul_sum,
      show S⁻¹ * (Real.exp (τ * x i) * τ * v i) = τ * (Real.exp (τ * x i) / S) * v i by
        field_simp [hS],
      show ∑ j : ι, Real.exp (τ * x i) * ((-S ^ 2)⁻¹ * (Real.exp (τ * x j) * τ * v j)) =
        -(∑ j : ι, τ * (Real.exp (τ * x i) / S) * (Real.exp (τ * x j) / S) * v j) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hS]]
    ring
  rwa [heq] at hm

private lemma p1_smoothMax_eq [DecidableEq ι] {τ : ℝ} (hτ : τ ≠ 0) (x : EuclideanSpace ℝ ι)
    (i : ι) : p1 (fun y : EuclideanSpace ℝ ι ↦ smoothMax τ y) i x = softmaxWeight τ x i := by
  rw [p1, (hasFDerivAt_smoothMax_euclidean hτ x).fderiv, sum_proj_single]

private lemma p1_softmaxWeight_eq [DecidableEq ι] (τ : ℝ) (i j : ι) (x : EuclideanSpace ℝ ι) :
    p1 (fun y : EuclideanSpace ℝ ι ↦ softmaxWeight τ y i) j x =
      τ * (softmaxWeight τ x i * (if i = j then 1 else 0) -
        softmaxWeight τ x i * softmaxWeight τ x j) := by
  rw [p1, (hasFDerivAt_softmaxWeight τ i x).fderiv, sum_proj_single]

private lemma p2_smoothMax_eq [DecidableEq ι] {τ : ℝ} (hτ : τ ≠ 0) (x : EuclideanSpace ℝ ι)
    (i j : ι) : p2 (fun y : EuclideanSpace ℝ ι ↦ smoothMax τ y) i j x =
      τ * (softmaxWeight τ x i * (if i = j then 1 else 0) -
        softmaxWeight τ x i * softmaxWeight τ x j) := by
  rw [p2, show p1 (fun y : EuclideanSpace ℝ ι ↦ smoothMax τ y) i = fun y ↦ softmaxWeight τ y i from
    funext fun y ↦ p1_smoothMax_eq hτ y i, p1_softmaxWeight_eq]

private lemma p3_smoothMax_eq [DecidableEq ι] {τ : ℝ} (hτ : τ ≠ 0) (x : EuclideanSpace ℝ ι)
    (i j k : ι) : p3 (fun y : EuclideanSpace ℝ ι ↦ smoothMax τ y) i j k x =
      τ ^ 2 * (softmaxWeight τ x i *
        ((if i = j then (1 : ℝ) else 0) * (if i = k then 1 else 0) -
          (if i = j then 1 else 0) * softmaxWeight τ x k -
          (if i = k then 1 else 0) * softmaxWeight τ x j -
          (if j = k then 1 else 0) * softmaxWeight τ x j +
          2 * softmaxWeight τ x j * softmaxWeight τ x k)) := by
  rw [p3, show p2 (fun y : EuclideanSpace ℝ ι ↦ smoothMax τ y) i j =
      fun y ↦ τ * (softmaxWeight τ y i * (if i = j then 1 else 0) -
        softmaxWeight τ y i * softmaxWeight τ y j) from funext fun y ↦ p2_smoothMax_eq hτ y i j]
  have hwi := (hasFDerivAt_softmaxWeight τ i x).differentiableAt.hasFDerivAt
  have hwj := (hasFDerivAt_softmaxWeight τ j x).differentiableAt.hasFDerivAt
  have hcomb : HasFDerivAt
      (fun y : EuclideanSpace ℝ ι ↦ τ * (softmaxWeight τ y i * (if i = j then (1 : ℝ) else 0) -
        softmaxWeight τ y i * softmaxWeight τ y j)) _ x :=
    ((hwi.mul_const (if i = j then (1 : ℝ) else 0)).sub (hwi.mul hwj)).const_mul τ
  rw [p1, hcomb.fderiv]
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, show ∀ a b,
      fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ softmaxWeight τ y a) x (EuclideanSpace.single b 1) =
        p1 (fun y : EuclideanSpace ℝ ι ↦ softmaxWeight τ y a) b x from fun _ _ ↦ rfl,
    p1_softmaxWeight_eq]
  ring

/-- Nonnegativity of first coordinate partial derivatives of `smoothMax`. -/
theorem fderiv_smoothMax_single_nonneg [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    0 ≤ fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ smoothMax τ y) x (EuclideanSpace.single i 1) := by
  change 0 ≤ p1 _ i x; rw [p1_smoothMax_eq hτ.ne' x i]; exact softmaxWeight_nonneg τ x i

/-- The first coordinate partial derivatives of `smoothMax` sum to `1`. -/
theorem sum_fderiv_smoothMax_single [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ smoothMax τ y) x
      (EuclideanSpace.single i 1) = 1 := by
  simp_rw [show ∀ i, fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ smoothMax τ y) x
    (EuclideanSpace.single i 1) = softmaxWeight τ x i from p1_smoothMax_eq hτ.ne' x]
  exact sum_softmaxWeight τ x

/-- $\ell^1$ bound on second coordinate partial derivatives of `smoothMax`:
$\sum_{i, j} |\partial_j \partial_i F_\tau(x)| \le 2 \tau$. -/
theorem sum_abs_partial₂_smoothMax_le [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, ∑ j : ι,
      |fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦
        fderiv ℝ (fun w : EuclideanSpace ℝ ι ↦ smoothMax τ w) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1)| ≤ 2 * τ := by
  change ∑ i, ∑ j, |p2 (fun y : EuclideanSpace ℝ ι ↦ smoothMax τ y) i j x| ≤ 2 * τ
  simp_rw [p2_smoothMax_eq hτ.ne' x]
  set p := softmaxWeight τ x
  have hp_nn : ∀ i, 0 ≤ p i := softmaxWeight_nonneg τ x
  have hp_sum : ∑ i : ι, p i = 1 := sum_softmaxWeight τ x
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, (τ * (p i * (if i = j then (1 : ℝ) else 0)) + τ * (p i * p j)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_pos hτ]
        have htri := abs_sub (p i * (if i = j then (1 : ℝ) else 0)) (p i * p j)
        rw [abs_of_nonneg (mul_nonneg (hp_nn i) (by split_ifs <;> norm_num)),
          abs_of_nonneg (mul_nonneg (hp_nn i) (hp_nn j))] at htri
        linarith [mul_le_mul_of_nonneg_left htri hτ.le]
    _ = τ * (∑ i : ι, ∑ j : ι, p i * (if i = j then (1 : ℝ) else 0)) +
        τ * (∑ i : ι, ∑ j : ι, p i * p j) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * τ := by
      have hdiag : ∑ i : ι, ∑ j : ι, p i * (if i = j then (1 : ℝ) else 0) = 1 :=
        (Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_eq_single i] <;> simp_all [Ne.symm]).trans
          hp_sum
      have hprod : ∑ i : ι, ∑ j : ι, p i * p j = 1 := by
        simp_rw [← Finset.mul_sum, hp_sum, mul_one, hp_sum]
      rw [hdiag, hprod]; ring

/-- $\ell^1$ bound on third coordinate partial derivatives of `smoothMax`:
$\sum_{i, j, k} |\partial_k \partial_j \partial_i F_\tau(x)| \le 6 \tau^2$. -/
theorem sum_abs_partial₃_smoothMax_le [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι,
      |fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦
        fderiv ℝ (fun w : EuclideanSpace ℝ ι ↦
          fderiv ℝ (fun u : EuclideanSpace ℝ ι ↦ smoothMax τ u) w (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single j 1)) x (EuclideanSpace.single k 1)| ≤ 6 * τ ^ 2 := by
  change ∑ i, ∑ j, ∑ k, |p3 (fun y : EuclideanSpace ℝ ι ↦ smoothMax τ y) i j k x| ≤ 6 * τ ^ 2
  simp_rw [p3_smoothMax_eq hτ.ne' x]
  set p := softmaxWeight τ x
  have hp_nn : ∀ i, 0 ≤ p i := softmaxWeight_nonneg τ x
  have hp_sum : ∑ i : ι, p i = 1 := sum_softmaxWeight τ x
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, ∑ k : ι,
          τ ^ 2 * (p i * ((if i = j then (1 : ℝ) else 0) * (if i = k then 1 else 0) +
            (if i = j then 1 else 0) * p k + (if i = k then 1 else 0) * p j +
            (if j = k then 1 else 0) * p j + 2 * p j * p k)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hτ), abs_mul, abs_of_nonneg (hp_nn i)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hp_nn i)) (sq_nonneg τ)
        have h1 : 0 ≤ (if i = j then (1 : ℝ) else 0) * (if i = k then 1 else 0) := by
          split_ifs <;> norm_num
        have h2 : 0 ≤ (if i = j then (1 : ℝ) else 0) * p k :=
          mul_nonneg (by split_ifs <;> norm_num) (hp_nn k)
        have h3 : 0 ≤ (if i = k then (1 : ℝ) else 0) * p j :=
          mul_nonneg (by split_ifs <;> norm_num) (hp_nn j)
        have h4 : 0 ≤ (if j = k then (1 : ℝ) else 0) * p j :=
          mul_nonneg (by split_ifs <;> norm_num) (hp_nn j)
        have h5 : 0 ≤ 2 * p j * p k := mul_nonneg (mul_nonneg zero_le_two (hp_nn j)) (hp_nn k)
        rw [abs_le]; constructor <;> linarith
    _ = τ ^ 2 * (
          (∑ i, ∑ j, ∑ k, p i * ((if i = j then (1 : ℝ) else 0) * (if i = k then 1 else 0))) +
          (∑ i, ∑ j, ∑ k, p i * ((if i = j then (1 : ℝ) else 0) * p k)) +
          (∑ i, ∑ j, ∑ k, p i * ((if i = k then (1 : ℝ) else 0) * p j)) +
          (∑ i, ∑ j, ∑ k, p i * ((if j = k then (1 : ℝ) else 0) * p j)) +
          (∑ i, ∑ j, ∑ k, p i * (2 * p j * p k))) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 6 * τ ^ 2 := by
      have hpp : ∑ i : ι, ∑ j : ι, p i * p j = 1 := by
        simp_rw [← Finset.mul_sum, hp_sum, mul_one, hp_sum]
      have ht1 : ∑ i : ι, ∑ j : ι, ∑ k : ι,
          p i * ((if i = j then (1 : ℝ) else 0) * (if i = k then 1 else 0)) = 1 := by simp [hp_sum]
      have ht2 : ∑ i : ι, ∑ j : ι, ∑ k : ι, p i * ((if i = j then (1 : ℝ) else 0) * p k) = 1 := by
        simpa [Finset.sum_ite_eq, Finset.mul_sum] using hpp
      have ht3 : ∑ i : ι, ∑ j : ι, ∑ k : ι, p i * ((if i = k then (1 : ℝ) else 0) * p j) = 1 := by
        simpa [← Finset.mul_sum] using hpp
      have ht4 : ∑ i : ι, ∑ j : ι, ∑ k : ι, p i * ((if j = k then (1 : ℝ) else 0) * p j) = 1 := by
        simpa [← Finset.mul_sum] using hpp
      have ht5 : ∑ i : ι, ∑ j : ι, ∑ k : ι, p i * (2 * p j * p k) = 2 := by
        simp_rw [show ∀ i j k : ι, p i * (2 * p j * p k) = 2 * ((p i * p j) * p k) by
          intro _ _ _; ring, ← Finset.mul_sum, ← Finset.sum_mul, hpp, hp_sum]; ring
      rw [ht1, ht2, ht3, ht4, ht5]; ring

/-! #### Transfer from `smoothMax` to `smoothAbsMax` via `doubleLinearMap` -/

private lemma p1_smoothAbsMax_eq [DecidableEq ι] (τ : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    p1 (fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y) i x =
      p1 (fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦ smoothMax τ y) (Sum.inl i) (doubleLinearMap x) -
      p1 (fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦ smoothMax τ y) (Sum.inr i) (doubleLinearMap x) := by
  have hcomp : (fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y) =
      fun y ↦ smoothMax τ (doubleLinearMap y) :=
    funext fun y ↦ smoothAbsMax_eq_smoothMax_sumElim τ y
  rw [hcomp]
  exact p1_comp_doubleLinearMap ((contDiff_smoothMax_euclidean τ).differentiable (by norm_num) _) i

private lemma p2_smoothAbsMax_eq [DecidableEq ι] (τ : ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    let F := fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦ smoothMax τ y
    p2 (fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y) i j x =
      (p2 F (Sum.inl i) (Sum.inl j) (doubleLinearMap x) -
       p2 F (Sum.inl i) (Sum.inr j) (doubleLinearMap x)) -
      (p2 F (Sum.inr i) (Sum.inl j) (doubleLinearMap x) -
       p2 F (Sum.inr i) (Sum.inr j) (doubleLinearMap x)) := by
  intro F
  rw [p2, show p1 (fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y) i =
    fun y ↦ p1 F (Sum.inl i) (doubleLinearMap y) - p1 F (Sum.inr i) (doubleLinearMap y) from
    funext fun y ↦ p1_smoothAbsMax_eq τ y i]
  have hd : ∀ a, DifferentiableAt ℝ (p1 F a) (doubleLinearMap x) := fun a ↦
    (contDiff_p1 (n := 2) (contDiff_smoothMax_euclidean τ) a).differentiable (by norm_num) _
  have hc : ∀ a, DifferentiableAt ℝ (fun y ↦ p1 F a (doubleLinearMap y)) x := fun a ↦
    (hd a).comp x doubleLinearMap.differentiableAt
  rw [p1, fderiv_fun_sub (hc (Sum.inl i)) (hc (Sum.inr i))]
  simp only [sub_apply]
  change p1 (fun y ↦ p1 F (Sum.inl i) (doubleLinearMap y)) j x -
    p1 (fun y ↦ p1 F (Sum.inr i) (doubleLinearMap y)) j x = _
  rw [p1_comp_doubleLinearMap (hd _), p1_comp_doubleLinearMap (hd _)]

private lemma p3_smoothAbsMax_eq [DecidableEq ι] (τ : ℝ) (x : EuclideanSpace ℝ ι) (i j k : ι) :
    let F := fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦ smoothMax τ y
    let d3 := fun a b c ↦ p3 F a b c (doubleLinearMap x)
    p3 (fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y) i j k x =
      ((d3 (Sum.inl i) (Sum.inl j) (Sum.inl k) - d3 (Sum.inl i) (Sum.inl j) (Sum.inr k)) -
       (d3 (Sum.inl i) (Sum.inr j) (Sum.inl k) - d3 (Sum.inl i) (Sum.inr j) (Sum.inr k))) -
      ((d3 (Sum.inr i) (Sum.inl j) (Sum.inl k) - d3 (Sum.inr i) (Sum.inl j) (Sum.inr k)) -
       (d3 (Sum.inr i) (Sum.inr j) (Sum.inl k) - d3 (Sum.inr i) (Sum.inr j) (Sum.inr k))) := by
  intro F d3
  rw [p3, show p2 (fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y) i j = fun y ↦
      (p2 F (Sum.inl i) (Sum.inl j) (doubleLinearMap y) -
       p2 F (Sum.inl i) (Sum.inr j) (doubleLinearMap y)) -
      (p2 F (Sum.inr i) (Sum.inl j) (doubleLinearMap y) -
       p2 F (Sum.inr i) (Sum.inr j) (doubleLinearMap y)) from
      funext fun y ↦ p2_smoothAbsMax_eq τ y i j]
  have hd : ∀ a b, DifferentiableAt ℝ (p2 F a b) (doubleLinearMap x) := fun a b ↦
    (contDiff_p1 (n := 1)
      (contDiff_p1 (n := 2) (contDiff_smoothMax_euclidean τ) a) b).differentiable (by norm_num) _
  have hc : ∀ a b, DifferentiableAt ℝ (fun y ↦ p2 F a b (doubleLinearMap y)) x := fun a b ↦
    (hd a b).comp x doubleLinearMap.differentiableAt
  rw [p1, fderiv_fun_sub ((hc _ _).fun_sub (hc _ _)) ((hc _ _).fun_sub (hc _ _))]
  simp only [sub_apply]
  rw [fderiv_fun_sub (hc _ _) (hc _ _), fderiv_fun_sub (hc _ _) (hc _ _)]
  simp only [sub_apply]
  change (p1 (fun y ↦ p2 F (.inl i) (.inl j) (doubleLinearMap y)) k x -
      p1 (fun y ↦ p2 F (.inl i) (.inr j) (doubleLinearMap y)) k x) -
    (p1 (fun y ↦ p2 F (.inr i) (.inl j) (doubleLinearMap y)) k x -
      p1 (fun y ↦ p2 F (.inr i) (.inr j) (doubleLinearMap y)) k x) = _
  simp only [p1_comp_doubleLinearMap (hd _ _), d3, p3]

/-- $\ell^1$ bound on first coordinate partial derivatives of `smoothAbsMax`:
$\sum_i |\partial_i G_\tau(x)| \le 1$. -/
theorem sum_abs_fderiv_smoothAbsMax_single_le [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, |fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y) x
      (EuclideanSpace.single i 1)| ≤ 1 := by
  set d1 := fun a : ι ⊕ ι ↦
    p1 (fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦ smoothMax τ y) a (doubleLinearMap x)
  calc
    _ = ∑ i : ι, |d1 (Sum.inl i) - d1 (Sum.inr i)| :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show fderiv ℝ _ x _ = p1 _ i x from rfl, p1_smoothAbsMax_eq]
    _ ≤ ∑ i : ι, (d1 (Sum.inl i) + d1 (Sum.inr i)) := Finset.sum_le_sum fun i _ ↦ by
        have := fderiv_smoothMax_single_nonneg hτ (doubleLinearMap x) (Sum.inl i)
        have := fderiv_smoothMax_single_nonneg hτ (doubleLinearMap x) (Sum.inr i)
        rw [abs_le]; constructor <;> linarith
    _ = ∑ s : ι ⊕ ι, d1 s := by rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    _ = 1 := sum_fderiv_smoothMax_single hτ (doubleLinearMap x)

/-- $\ell^1$ bound on second coordinate partial derivatives of `smoothAbsMax`:
$\sum_{i, j} |\partial_j \partial_i G_\tau(x)| \le 2 \tau$. -/
theorem sum_abs_partial₂_smoothAbsMax_le [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, ∑ j : ι,
      |fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦
        fderiv ℝ (fun w : EuclideanSpace ℝ ι ↦ smoothAbsMax τ w) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1)| ≤ 2 * τ := by
  change ∑ i, ∑ j, |p2 (fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y) i j x| ≤ 2 * τ
  set d2 := fun a b : ι ⊕ ι ↦
    p2 (fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦ smoothMax τ y) a b (doubleLinearMap x)
  calc
    _ = ∑ i : ι, ∑ j : ι,
          |(d2 (Sum.inl i) (Sum.inl j) - d2 (Sum.inl i) (Sum.inr j)) -
            (d2 (Sum.inr i) (Sum.inl j) - d2 (Sum.inr i) (Sum.inr j))| :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [p2_smoothAbsMax_eq]
    _ ≤ ∑ i : ι, ∑ j : ι,
          (|d2 (Sum.inl i) (Sum.inl j)| + |d2 (Sum.inl i) (Sum.inr j)| +
            (|d2 (Sum.inr i) (Sum.inl j)| + |d2 (Sum.inr i) (Sum.inr j)|)) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
    _ = ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, |d2 a b| := by
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    _ ≤ 2 * τ := sum_abs_partial₂_smoothMax_le hτ (doubleLinearMap x)

/-- $\ell^1$ bound on third coordinate partial derivatives of `smoothAbsMax`:
$\sum_{i, j, k} |\partial_k \partial_j \partial_i G_\tau(x)| \le 6 \tau^2$. -/
theorem sum_abs_partial₃_smoothAbsMax_le [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι,
      |fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦
        fderiv ℝ (fun w : EuclideanSpace ℝ ι ↦
          fderiv ℝ (fun u : EuclideanSpace ℝ ι ↦ smoothAbsMax τ u) w (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single j 1)) x (EuclideanSpace.single k 1)| ≤ 6 * τ ^ 2 := by
  change ∑ i, ∑ j, ∑ k, |p3 (fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y) i j k x| ≤ 6 * τ ^ 2
  set d3 := fun a b c : ι ⊕ ι ↦
    p3 (fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦ smoothMax τ y) a b c (doubleLinearMap x)
  calc
    _ = ∑ i : ι, ∑ j : ι, ∑ k : ι,
          |((d3 (Sum.inl i) (Sum.inl j) (Sum.inl k) - d3 (Sum.inl i) (Sum.inl j) (Sum.inr k)) -
            (d3 (Sum.inl i) (Sum.inr j) (Sum.inl k) - d3 (Sum.inl i) (Sum.inr j) (Sum.inr k))) -
           ((d3 (Sum.inr i) (Sum.inl j) (Sum.inl k) - d3 (Sum.inr i) (Sum.inl j) (Sum.inr k)) -
            (d3 (Sum.inr i) (Sum.inr j) (Sum.inl k) - d3 (Sum.inr i) (Sum.inr j) (Sum.inr k)))| :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        by rw [p3_smoothAbsMax_eq]
    _ ≤ ∑ i : ι, ∑ j : ι, ∑ k : ι,
          (((|d3 (.inl i) (.inl j) (.inl k)| + |d3 (.inl i) (.inl j) (.inr k)|) +
            (|d3 (.inl i) (.inr j) (.inl k)| + |d3 (.inl i) (.inr j) (.inr k)|)) +
           ((|d3 (.inr i) (.inl j) (.inl k)| + |d3 (.inr i) (.inl j) (.inr k)|) +
            (|d3 (.inr i) (.inr j) (.inl k)| + |d3 (.inr i) (.inr j) (.inr k)|))) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
        (abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _)))
          ((abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))))
    _ = ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, ∑ c : ι ⊕ ι, |d3 a b c| := by
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    _ ≤ 6 * τ ^ 2 := sum_abs_partial₃_smoothMax_le hτ (doubleLinearMap x)

/-! #### Chain-rule partial derivatives and bounds for `smoothMaxTest` -/

private lemma p1_smoothMaxTest_eq [DecidableEq ι] (τ ψ z : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    p1 (fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y) i x =
      deriv (smoothIndicator ψ z) (smoothAbsMax τ x) *
        p1 (fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y) i x := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y)
      (deriv (smoothIndicator ψ z) (smoothAbsMax τ x) •
        fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y) x) x :=
    hasFDerivAt_scalar_comp
      ((contDiff_smoothIndicator ψ z).differentiable (by norm_num) _)
      ((contDiff_smoothAbsMax_euclidean τ).differentiable (by norm_num) x)
  rw [p1, hd.fderiv]; simp [p1, smul_eq_mul]

private lemma p2_smoothMaxTest_eq [DecidableEq ι] (τ ψ z : ℝ) (x : EuclideanSpace ℝ ι)
    (i j : ι) :
    let G := fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y
    p2 (fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y) i j x =
      deriv^[2] (smoothIndicator ψ z) (G x) * (p1 G i x * p1 G j x) +
        deriv (smoothIndicator ψ z) (G x) * p2 G i j x := by
  intro G
  rw [p2, show p1 (fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y) i =
      fun y ↦ deriv (smoothIndicator ψ z) (G y) * p1 G i y from
      funext fun y ↦ p1_smoothMaxTest_eq τ ψ z y i]
  have hcd_g1 : ContDiff ℝ 2 (deriv (smoothIndicator ψ z)) :=
    (contDiff_succ_iff_deriv.mp (contDiff_smoothIndicator ψ z)).2.2
  have h1 := hasFDerivAt_scalar_comp (hcd_g1.differentiable (by norm_num) _)
    ((contDiff_smoothAbsMax_euclidean τ).differentiable (by norm_num) x)
  have h2 := ((contDiff_p1 (n := 2) (contDiff_smoothAbsMax_euclidean τ) i).differentiable
    (by norm_num) x).hasFDerivAt
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦
      deriv (smoothIndicator ψ z) (G y) * p1 G i y) _ x := h1.mul h2
  rw [p1, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change deriv (smoothIndicator ψ z) (G x) * p2 G i j x +
      p1 G i x * (deriv^[2] (smoothIndicator ψ z) (G x) * p1 G j x) = _
  ring

private lemma p3_smoothMaxTest_eq [DecidableEq ι] (τ ψ z : ℝ) (x : EuclideanSpace ℝ ι)
    (i j k : ι) :
    let G := fun y : EuclideanSpace ℝ ι ↦ smoothAbsMax τ y
    p3 (fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y) i j k x =
      deriv^[3] (smoothIndicator ψ z) (G x) * (p1 G i x * p1 G j x * p1 G k x) +
        deriv^[2] (smoothIndicator ψ z) (G x) *
          (p2 G i j x * p1 G k x + p2 G i k x * p1 G j x + p2 G j k x * p1 G i x) +
        deriv (smoothIndicator ψ z) (G x) * p3 G i j k x := by
  intro G
  rw [p3, show p2 (fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y) i j =
      fun y ↦ deriv^[2] (smoothIndicator ψ z) (G y) * (p1 G i y * p1 G j y) +
        deriv (smoothIndicator ψ z) (G y) * p2 G i j y from
      funext fun y ↦ p2_smoothMaxTest_eq τ ψ z y i j]
  have hG := (contDiff_smoothAbsMax_euclidean τ).differentiable (by norm_num) x
  have hcd_g1 : ContDiff ℝ 2 (deriv (smoothIndicator ψ z)) :=
    (contDiff_succ_iff_deriv.mp (contDiff_smoothIndicator ψ z)).2.2
  have hcd_g2 : ContDiff ℝ 1 (deriv^[2] (smoothIndicator ψ z)) :=
    (contDiff_succ_iff_deriv.mp hcd_g1).2.2
  have hg1 := hasFDerivAt_scalar_comp (hcd_g1.differentiable (by norm_num) (G x)) hG
  have hg2 := hasFDerivAt_scalar_comp (hcd_g2.differentiable (by norm_num) (G x)) hG
  have hdGi := ((contDiff_p1 (n := 2) (contDiff_smoothAbsMax_euclidean τ) i).differentiable
    (by norm_num) x).hasFDerivAt
  have hdGj := ((contDiff_p1 (n := 2) (contDiff_smoothAbsMax_euclidean τ) j).differentiable
    (by norm_num) x).hasFDerivAt
  have hd2Gij := ((contDiff_p1 (n := 1) (contDiff_p1 (n := 2) (contDiff_smoothAbsMax_euclidean τ) i)
    j).differentiable (by norm_num) x).hasFDerivAt
  have htot : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦
      deriv^[2] (smoothIndicator ψ z) (G y) * (p1 G i y * p1 G j y) +
        deriv (smoothIndicator ψ z) (G y) * p2 G i j y) _ x :=
    (hg2.mul (hdGi.mul hdGj)).add (hg1.mul hd2Gij)
  rw [p1, htot.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change deriv^[2] (smoothIndicator ψ z) (G x) * (p1 G i x * p2 G j k x + p1 G j x * p2 G i k x) +
      p1 G i x * p1 G j x * (deriv^[3] (smoothIndicator ψ z) (G x) * p1 G k x) +
      (deriv (smoothIndicator ψ z) (G x) * p3 G i j k x +
      p2 G i j x * (deriv^[2] (smoothIndicator ψ z) (G x) * p1 G k x)) = _
  ring

/-- $\ell^1$ bound on first coordinate partial derivatives of `smoothMaxTest`:
$\sum_i |\partial_i h_{\tau, \psi, z}(x)| \le g_* \psi$. -/
theorem sum_abs_fderiv_smoothMaxTest_single_le [DecidableEq ι] {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ)
    (z : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, |fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y) x
      (EuclideanSpace.single i 1)| ≤ smoothMaxBumpDerivBound * ψ := by
  change ∑ i, |p1 _ i x| ≤ _
  simp_rw [p1_smoothMaxTest_eq τ ψ z x, abs_mul, ← Finset.mul_sum]
  exact (mul_le_mul (abs_deriv_smoothIndicator_le hψ z _)
    (sum_abs_fderiv_smoothAbsMax_single_le hτ x) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg smoothMaxBumpDerivBound_pos.le hψ.le)).trans_eq (mul_one _)

/-- $\ell^1$ bound on second coordinate partial derivatives of `smoothMaxTest`:
$\sum_{i, j} |\partial_j \partial_i h_{\tau, \psi, z}(x)| \le g_* (\psi^2 + 2 \psi \tau)$. -/
theorem sum_abs_partial₂_smoothMaxTest_le [DecidableEq ι] {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ)
    (z : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, ∑ j : ι,
      |fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦
        fderiv ℝ (fun w : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z w) y
          (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)| ≤
      smoothMaxBumpDerivBound * (ψ ^ 2 + 2 * ψ * τ) := by
  change ∑ i, ∑ j, |p2 _ i j x| ≤ _
  set G := fun w : EuclideanSpace ℝ ι ↦ smoothAbsMax τ w
  have h1 : ∑ i : ι, |p1 G i x| ≤ 1 := sum_abs_fderiv_smoothAbsMax_single_le hτ x
  have h2 : ∑ i : ι, ∑ j : ι, |p2 G i j x| ≤ 2 * τ := sum_abs_partial₂_smoothAbsMax_le hτ x
  have h1_nn : 0 ≤ ∑ i : ι, |p1 G i x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2_nn : 0 ≤ ∑ i : ι, ∑ j : ι, |p2 G i j x| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc
    _ ≤ ∑ i : ι, ∑ j : ι,
          (|deriv^[2] (smoothIndicator ψ z) (G x)| * (|p1 G i x| * |p1 G j x|) +
            |deriv (smoothIndicator ψ z) (G x)| * |p2 G i j x|) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [p2_smoothMaxTest_eq]
        exact (abs_add_le _ _).trans (by simp only [abs_mul]; exact le_rfl)
    _ = |deriv^[2] (smoothIndicator ψ z) (G x)| * ((∑ i, |p1 G i x|) * (∑ j, |p1 G j x|)) +
        |deriv (smoothIndicator ψ z) (G x)| * (∑ i, ∑ j, |p2 G i j x|) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (smoothMaxBumpDerivBound * ψ ^ 2) * (1 * 1) + (smoothMaxBumpDerivBound * ψ) * (2 * τ) :=
      add_le_add
        (mul_le_mul (abs_deriv2_smoothIndicator_le hψ z _) (mul_le_mul h1 h1 h1_nn zero_le_one)
          (mul_nonneg h1_nn h1_nn) (mul_nonneg smoothMaxBumpDerivBound_pos.le (sq_nonneg ψ)))
        (mul_le_mul (abs_deriv_smoothIndicator_le hψ z _) h2 h2_nn
          (mul_nonneg smoothMaxBumpDerivBound_pos.le hψ.le))
    _ = smoothMaxBumpDerivBound * (ψ ^ 2 + 2 * ψ * τ) := by ring

/-- $\ell^1$ bound on third coordinate partial derivatives of `smoothMaxTest`:
$\sum_{i, j, k} |\partial_k \partial_j \partial_i h_{\tau, \psi, z}(x)| \le
g_* (\psi^3 + 6 \tau \psi^2 + 6 \psi \tau^2)$. -/
theorem sum_abs_partial₃_smoothMaxTest_le [DecidableEq ι] {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ)
    (z : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι,
      |fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦
        fderiv ℝ (fun w : EuclideanSpace ℝ ι ↦
          fderiv ℝ (fun u : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z u) w
            (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single k 1)| ≤
      smoothMaxBumpDerivBound * (ψ ^ 3 + 6 * τ * ψ ^ 2 + 6 * ψ * τ ^ 2) := by
  change ∑ i, ∑ j, ∑ k, |p3 _ i j k x| ≤ _
  set G := fun w : EuclideanSpace ℝ ι ↦ smoothAbsMax τ w
  have h1 : ∑ i : ι, |p1 G i x| ≤ 1 := sum_abs_fderiv_smoothAbsMax_single_le hτ x
  have h2 : ∑ i : ι, ∑ j : ι, |p2 G i j x| ≤ 2 * τ := sum_abs_partial₂_smoothAbsMax_le hτ x
  have h3 : ∑ i : ι, ∑ j : ι, ∑ k : ι, |p3 G i j k x| ≤ 6 * τ ^ 2 :=
    sum_abs_partial₃_smoothAbsMax_le hτ x
  have h1_nn : 0 ≤ ∑ i : ι, |p1 G i x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3_nn : 0 ≤ ∑ i : ι, ∑ j : ι, ∑ k : ι, |p3 G i j k x| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA : ∑ i : ι, ∑ j : ι, ∑ k : ι, |p1 G i x| * |p1 G j x| * |p1 G k x| =
      (∑ i : ι, |p1 G i x|) ^ 3 := by
    have h2' : ∑ i : ι, ∑ j : ι, |p1 G i x| * |p1 G j x| = (∑ i : ι, |p1 G i x|) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h2']; ring
  have hB1 : ∑ i : ι, ∑ j : ι, ∑ k : ι, |p2 G i j x| * |p1 G k x| =
      (∑ i : ι, ∑ j : ι, |p2 G i j x|) * (∑ k : ι, |p1 G k x|) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hB2 : ∑ i : ι, ∑ j : ι, ∑ k : ι, |p2 G i k x| * |p1 G j x| =
      (∑ i : ι, ∑ k : ι, |p2 G i k x|) * (∑ j : ι, |p1 G j x|) := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hB3 : ∑ i : ι, ∑ j : ι, ∑ k : ι, |p2 G j k x| * |p1 G i x| =
      (∑ j : ι, ∑ k : ι, |p2 G j k x|) * (∑ i : ι, |p1 G i x|) := by
    simp_rw [show ∀ i : ι, ∑ j : ι, ∑ k : ι, |p2 G j k x| * |p1 G i x| =
      (∑ j : ι, ∑ k : ι, |p2 G j k x|) * |p1 G i x| from fun _ ↦ by simp_rw [← Finset.sum_mul],
      ← Finset.mul_sum]
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, ∑ k : ι,
          (|deriv^[3] (smoothIndicator ψ z) (G x)| * (|p1 G i x| * |p1 G j x| * |p1 G k x|) +
            |deriv^[2] (smoothIndicator ψ z) (G x)| *
              (|p2 G i j x| * |p1 G k x| + |p2 G i k x| * |p1 G j x| + |p2 G j k x| * |p1 G i x|) +
            |deriv (smoothIndicator ψ z) (G x)| * |p3 G i j k x|) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
        rw [p3_smoothMaxTest_eq]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · simp only [abs_mul]; exact le_rfl
        · rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have htri : |p2 G i j x * p1 G k x + p2 G i k x * p1 G j x + p2 G j k x * p1 G i x| ≤
              |p2 G i j x * p1 G k x| + |p2 G i k x * p1 G j x| + |p2 G j k x * p1 G i x| := by
            linarith [abs_add_le (p2 G i j x * p1 G k x + p2 G i k x * p1 G j x)
              (p2 G j k x * p1 G i x), abs_add_le (p2 G i j x * p1 G k x) (p2 G i k x * p1 G j x)]
          simpa only [abs_mul] using htri
        · rw [abs_mul]
    _ = |deriv^[3] (smoothIndicator ψ z) (G x)| * (∑ i, |p1 G i x|) ^ 3 +
        |deriv^[2] (smoothIndicator ψ z) (G x)| *
          (3 * ((∑ i, ∑ j, |p2 G i j x|) * (∑ k, |p1 G k x|))) +
        |deriv (smoothIndicator ψ z) (G x)| * (∑ i, ∑ j, ∑ k, |p3 G i j k x|) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hf : ∀ (c : ℝ) (f : ι → ι → ι → ℝ),
          ∑ i, ∑ j, ∑ k, c * f i j k = c * ∑ i, ∑ j, ∑ k, f i j k := fun _ _ ↦ by
        simp_rw [← Finset.mul_sum]
      rw [hf, hf, hf, hf, hf, hA, hB1, hB2, hB3]; ring
    _ ≤ (smoothMaxBumpDerivBound * ψ ^ 3) * 1 ^ 3 +
        (smoothMaxBumpDerivBound * ψ ^ 2) * (3 * (2 * τ * 1)) +
        (smoothMaxBumpDerivBound * ψ) * (6 * τ ^ 2) :=
      add_le_add (add_le_add
        (mul_le_mul (abs_deriv3_smoothIndicator_le hψ z _) (pow_le_pow_left₀ h1_nn h1 3)
          (pow_nonneg h1_nn 3) (mul_nonneg smoothMaxBumpDerivBound_pos.le (pow_nonneg hψ.le 3)))
        (mul_le_mul (abs_deriv2_smoothIndicator_le hψ z _)
          (mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 h1_nn (by positivity)) (by norm_num))
          (by positivity) (mul_nonneg smoothMaxBumpDerivBound_pos.le (sq_nonneg ψ))))
        (mul_le_mul (abs_deriv_smoothIndicator_le hψ z _) h3 h3_nn
          (mul_nonneg smoothMaxBumpDerivBound_pos.le hψ.le))
    _ = smoothMaxBumpDerivBound * (ψ ^ 3 + 6 * τ * ψ ^ 2 + 6 * ψ * τ ^ 2) := by ring

/-! #### Global operator-norm bounds on `fderiv` and `fderiv (fderiv _)` of `smoothMaxTest` -/

private lemma abs_sum_mul_le_of_le {α : Type*} [Fintype α] {a b : α → ℝ} {M B : ℝ}
    (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (hb : ∑ i : α, |b i| ≤ B) :
    |∑ i : α, a i * b i| ≤ B * M := by
  calc |∑ i : α, a i * b i| ≤ ∑ i : α, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : α, M * |b i| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
    _ = M * ∑ i : α, |b i| := (Finset.mul_sum _ _ _).symm
    _ ≤ M * B := mul_le_mul_of_nonneg_left hb hM
    _ = B * M := mul_comm _ _

/-- Global uniform operator-norm bound on `fderiv ℝ (smoothMaxTest τ ψ z) x`:
`‖fderiv ℝ H x‖ ≤ smoothMaxBumpDerivBound * ψ` for all `x : EuclideanSpace ℝ ι`. -/
theorem norm_fderiv_smoothMaxTest_le {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) (z : ℝ)
    (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y) x‖ ≤
      smoothMaxBumpDerivBound * ψ := by
  classical
  set H := fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg smoothMaxBumpDerivBound_pos.le hψ.le)
    fun v ↦ ?_
  have hexp : fderiv ℝ H x v = ∑ i : ι, v i * p1 H i x := by
    conv_lhs => arg 2; rw [euclideanSpace_eq_sum_single v]
    simp only [map_sum, map_smul, smul_eq_mul, p1]
  rw [Real.norm_eq_abs, hexp]
  exact abs_sum_mul_le_of_le (norm_nonneg v) (abs_coord_le_norm v)
    (sum_abs_fderiv_smoothMaxTest_single_le hτ hψ z x)

/-- Global uniform operator-norm bound on `fderiv ℝ (fderiv ℝ (smoothMaxTest τ ψ z)) x`:
`‖fderiv ℝ (fderiv ℝ H) x‖ ≤ smoothMaxBumpDerivBound * (ψ ^ 2 + 2 * ψ * τ)` for all
`x : EuclideanSpace ℝ ι`. -/
theorem norm_fderiv_fderiv_smoothMaxTest_le {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) (z : ℝ)
    (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y)) x‖ ≤
      smoothMaxBumpDerivBound * (ψ ^ 2 + 2 * ψ * τ) := by
  classical
  set H := fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y
  have hbound_nn : 0 ≤ smoothMaxBumpDerivBound * (ψ ^ 2 + 2 * ψ * τ) := by
    have := smoothMaxBumpDerivBound_pos; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hbound_nn (norm_nonneg v)) fun w ↦ ?_
  have hdiff : DifferentiableAt ℝ (fderiv ℝ H) x :=
    ((contDiff_smoothMaxTest_euclidean τ ψ z).fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
      ).differentiable (by norm_num) x
  have hclm_eval : ∀ i : ι,
      fderiv ℝ (fderiv ℝ H) x v (EuclideanSpace.single i 1) = fderiv ℝ (p1 H i) x v := fun i ↦
    congrArg (fun L ↦ L v)
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp
        x hdiff.hasFDerivAt).fderiv).symm
  have hexp : fderiv ℝ (fderiv ℝ H) x v w =
      ∑ p : ι × ι, (w p.1 * v p.2) * p2 H p.1 p.2 x := by
    rw [Fintype.sum_prod_type]
    conv_lhs => arg 2; rw [euclideanSpace_eq_sum_single w]
    simp only [map_sum, map_smul, smul_eq_mul, hclm_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => arg 2; arg 2; rw [euclideanSpace_eq_sum_single v]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, p2, p1]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Real.norm_eq_abs, hexp]
  have hb2 : ∑ q : ι × ι, |p2 H q.1 q.2 x| ≤ smoothMaxBumpDerivBound * (ψ ^ 2 + 2 * ψ * τ) := by
    rw [Fintype.sum_prod_type]; exact sum_abs_partial₂_smoothMaxTest_le hτ hψ z x
  have hle := abs_sum_mul_le_of_le (mul_nonneg (norm_nonneg w) (norm_nonneg v))
    (fun q : ι × ι ↦ by
      rw [abs_mul]; exact mul_le_mul (abs_coord_le_norm w q.1) (abs_coord_le_norm v q.2)
        (abs_nonneg _) (norm_nonneg w)) hb2
  exact hle.trans_eq (by ring)

/-! ### Lipschitz and third-order Taylor remainder bounds for `smoothMaxTest` -/

/-- $\ell^\infty$-Lipschitz bound for `smoothMaxTest`: for `0 < τ` and `0 < ψ`,
$|h_{\tau, \psi, z}(x) - h_{\tau, \psi, z}(y)| \le g_* \psi \max_i |x_i - y_i|$. -/
theorem abs_smoothMaxTest_sub_le {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) (z : ℝ)
    (x y : EuclideanSpace ℝ ι) :
    |smoothMaxTest τ ψ z x - smoothMaxTest τ ψ z y| ≤
      smoothMaxBumpDerivBound * ψ *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - y i|) := by
  classical
  set H := fun w : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z w
  set d := x - y
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - y i|)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans
    (Finset.le_sup' (f := fun i ↦ |x i - y i|) (Finset.mem_univ (Classical.arbitrary ι)))
  have hH_diff : Differentiable ℝ H :=
    (contDiff_smoothMaxTest_euclidean τ ψ z).differentiable (by norm_num)
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ H (y + t • d) d‖ ≤ smoothMaxBumpDerivBound * ψ * M := fun t _ ↦ by
    have hexp : fderiv ℝ H (y + t • d) d = ∑ i : ι, d i * p1 H i (y + t • d) := by
      conv_lhs => arg 2; rw [euclideanSpace_eq_sum_single d]
      simp only [map_sum, map_smul, smul_eq_mul, p1]
    rw [Real.norm_eq_abs, hexp]
    exact abs_sum_mul_le_of_le hM_nn
      (fun i ↦ Finset.le_sup' (f := fun j ↦ |x j - y j|) (Finset.mem_univ i))
      (sum_abs_fderiv_smoothMaxTest_single_le hτ hψ z _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_line_path hH_diff y d t).hasDerivWithinAt) hbd
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [H, d, M, Real.norm_eq_abs] using hmvt

private lemma nonneg_on_Icc_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f' t) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t := fun t ht ↦ by
  have hm : MonotoneOn f (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
    (fun r _ ↦ (hd r).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by rw [(hd r).deriv]; exact hnn r (interior_subset hr))
  rw [← h0]; exact hm (left_mem_Icc.mpr zero_le_one) ht ht.1

private lemma taylor_order2_remainder_le_div_six {f : ℝ → ℝ} {C : ℝ}
    (hf : ContDiff ℝ 3 f) (hbd : ∀ t ∈ Icc (0 : ℝ) 1, |deriv^[3] f t| ≤ C) :
    |f 1 - f 0 - deriv f 0 - (1 / 2 : ℝ) * deriv^[2] f 0| ≤ (1 / 6 : ℝ) * C := by
  have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hf2 : ContDiff ℝ 1 (deriv^[2] f) := (contDiff_succ_iff_deriv.mp hf1).2.2
  let g : ℝ → ℝ := fun t ↦ f t - f 0 - deriv f 0 * t - (1 / 2 : ℝ) * deriv^[2] f 0 * t ^ 2
  let g1 : ℝ → ℝ := fun t ↦ deriv f t - deriv f 0 - deriv^[2] f 0 * t
  let g2 : ℝ → ℝ := fun t ↦ deriv^[2] f t - deriv^[2] f 0
  have hg2 : ∀ t, HasDerivAt g2 (deriv^[3] f t) t := fun t ↦
    ((hf2.differentiable (by norm_num) t).hasDerivAt).sub_const _
  have hg1 : ∀ t, HasDerivAt g1 (g2 t) t := fun t ↦
    (((hf1.differentiable (by norm_num) t).hasDerivAt).sub_const _).sub
      (by simpa using (hasDerivAt_id t).const_mul (deriv^[2] f 0))
  have hg : ∀ t, HasDerivAt g (g1 t) t := fun t ↦
    ((((hf.differentiable (by norm_num) t).hasDerivAt).sub_const _).sub
      (by simpa using (hasDerivAt_id t).const_mul (deriv f 0))).sub
      (by convert (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * deriv^[2] f 0) using 1; ring)
  have hsign : ∀ s : ℝ, s = 1 ∨ s = -1 → s * g 1 ≤ (1 / 6 : ℝ) * C := fun s hs ↦ by
    have hφ2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ C * t - s * g2 t :=
      nonneg_on_Icc_of_deriv_nonneg (by simp [g2]) (fun t ↦
        (by simpa using (hasDerivAt_id t).const_mul C : HasDerivAt (fun r ↦ C * r) C t).sub
          ((hg2 t).const_mul s))
        (fun t ht ↦ by have h := abs_le.mp (hbd t ht); rcases hs with rfl | rfl <;> linarith)
    have hφ1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 / 2 : ℝ) * C * t ^ 2 - s * g1 t :=
      nonneg_on_Icc_of_deriv_nonneg (by simp [g1]) (fun t ↦
        (by convert (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * C) using 1; ring :
          HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * C * r ^ 2) (C * t) t).sub ((hg1 t).const_mul s)) hφ2
    have hφ0 : 0 ≤ (1 / 6 : ℝ) * C * (1 : ℝ) ^ 3 - s * g 1 :=
      nonneg_on_Icc_of_deriv_nonneg (by simp [g]) (fun t ↦
        (by convert (hasDerivAt_pow 3 t).const_mul ((1 / 6 : ℝ) * C) using 1; ring :
          HasDerivAt (fun r : ℝ ↦ (1 / 6 : ℝ) * C * r ^ 3) ((1 / 2 : ℝ) * C * t ^ 2) t).sub
          ((hg t).const_mul s)) hφ1 1 (right_mem_Icc.mpr zero_le_one)
    linarith
  have h1 := hsign 1 (Or.inl rfl); have h2 := hsign (-1) (Or.inr rfl)
  rw [show f 1 - f 0 - deriv f 0 - (1 / 2 : ℝ) * deriv^[2] f 0 = g 1 by simp [g], abs_le]
  constructor <;> linarith

/-- Third-order Taylor remainder bound for `smoothMaxTest` on `EuclideanSpace ℝ ι`:
for `0 < τ`, `0 < ψ`, and any `x y : EuclideanSpace ℝ ι`, the second-order Taylor remainder of
$h_{\tau, \psi, z}(x + y)$ around $x$ is bounded by
$\frac{1}{6} g_* (\psi^3 + 6 \tau \psi^2 + 6 \psi \tau^2) (\max_i |y_i|)^3$. -/
theorem abs_smoothMaxTest_taylor2_remainder_le [DecidableEq ι] {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ)
    (z : ℝ) (x y : EuclideanSpace ℝ ι) :
    |smoothMaxTest τ ψ z (x + y) - smoothMaxTest τ ψ z x -
        ∑ i : ι, fderiv ℝ (fun w : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z w) x
          (EuclideanSpace.single i 1) * y i -
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          fderiv ℝ (fun w : EuclideanSpace ℝ ι ↦
            fderiv ℝ (fun u : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z u) w
              (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) * (y i * y j)| ≤
      (1 / 6 : ℝ) * smoothMaxBumpDerivBound * (ψ ^ 3 + 6 * τ * ψ ^ 2 + 6 * ψ * τ ^ 2) *
        (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|)) ^ 3 := by
  set H := fun w : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z w
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans
    (Finset.le_sup' (f := fun i ↦ |y i|) (Finset.mem_univ (Classical.arbitrary ι)))
  have hH_cd : ContDiff ℝ 3 H := contDiff_smoothMaxTest_euclidean τ ψ z
  let φ : ℝ → ℝ := fun t ↦ H (x + t • y)
  have hφ_cd : ContDiff ℝ 3 φ :=
    hH_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hdir : ∀ {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ f (x + s • y)) (∑ i : ι, y i * p1 f i (x + t • y)) t :=
    fun {f} hf t ↦ by
      have hd := hasDerivAt_line_path hf x y t
      have heq : fderiv ℝ f (x + t • y) y = ∑ i : ι, y i * p1 f i (x + t • y) := by
        conv_lhs => arg 2; rw [euclideanSpace_eq_sum_single y]
        simp only [map_sum, map_smul, smul_eq_mul, p1]
      rwa [heq] at hd
  have hφ1 : ∀ t : ℝ, deriv φ t = ∑ i : ι, y i * p1 H i (x + t • y) := fun t ↦
    (hdir (hH_cd.differentiable (by norm_num)) t).deriv
  have hφ2 : ∀ t : ℝ, deriv^[2] φ t = ∑ i : ι, ∑ j : ι, (y i * y j) * p2 H i j (x + t • y) :=
    fun t ↦ by
      change deriv (deriv φ) t = _; rw [funext hφ1]
      have ht : ∀ i : ι, HasDerivAt (fun s : ℝ ↦ y i * p1 H i (x + s • y))
          (y i * ∑ j : ι, y j * p2 H i j (x + t • y)) t := fun i ↦
        (hdir ((contDiff_p1 (n := 2) hH_cd i).differentiable (by norm_num)) t).const_mul (y i)
      rw [(HasDerivAt.fun_sum fun i _ ↦ ht i).deriv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hφ3 : ∀ t : ℝ, deriv^[3] φ t =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, (y i * y j * y k) * p3 H i j k (x + t • y) := fun t ↦ by
    change deriv (deriv^[2] φ) t = _; rw [funext hφ2]
    have ht : ∀ i j : ι, HasDerivAt (fun s : ℝ ↦ (y i * y j) * p2 H i j (x + s • y))
        ((y i * y j) * ∑ k : ι, y k * p3 H i j k (x + t • y)) t := fun i j ↦
      (hdir ((contDiff_p1 (n := 1) (contDiff_p1 (n := 2) hH_cd i) j).differentiable (by norm_num))
        t).const_mul (y i * y j)
    rw [(HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ht i j).deriv]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  set C := smoothMaxBumpDerivBound * (ψ ^ 3 + 6 * τ * ψ ^ 2 + 6 * ψ * τ ^ 2) * M ^ 3
  have hbd3 : ∀ t ∈ Icc (0 : ℝ) 1, |deriv^[3] φ t| ≤ C := fun t _ ↦ by
    rw [hφ3 t]
    have hsum : ∑ i : ι, ∑ j : ι, ∑ k : ι, (y i * y j * y k) * p3 H i j k (x + t • y) =
        ∑ q : ι × ι × ι, (y q.1 * y q.2.1 * y q.2.2) * p3 H q.1 q.2.1 q.2.2 (x + t • y) := by
      simp only [Fintype.sum_prod_type]
    rw [hsum]
    exact (abs_sum_mul_le_of_le (pow_nonneg hM_nn 3) (fun q : ι × ι × ι ↦ by
      rw [abs_mul, abs_mul]
      have hle : ∀ a, |y a| ≤ M := fun a ↦ Finset.le_sup' (f := fun b ↦ |y b|) (Finset.mem_univ a)
      exact (mul_le_mul (mul_le_mul (hle q.1) (hle q.2.1) (abs_nonneg _) hM_nn) (hle q.2.2)
        (abs_nonneg _) (mul_nonneg hM_nn hM_nn)).trans_eq (by ring))
      (by simp only [Fintype.sum_prod_type]; exact sum_abs_partial₃_smoothMaxTest_le hτ hψ z _))
  have hrem := taylor_order2_remainder_le_div_six hφ_cd hbd3
  have hd1_0 : deriv φ 0 = ∑ i : ι, p1 H i x * y i := by
    rw [hφ1 0]; simp only [zero_smul, add_zero]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hd2_0 : deriv^[2] φ 0 = ∑ i : ι, ∑ j : ι, p2 H i j x * (y i * y j) := by
    rw [hφ2 0]; simp only [zero_smul, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [show φ 1 = H (x + y) by simp [φ], show φ 0 = H x by simp [φ], hd1_0, hd2_0] at hrem
  exact hrem.trans_eq (by ring)

end EuclideanCalculus

/-! ### Nontrivial witness on `Fin 2` -/

/-- Nontrivial witness on `Fin 2`: at `τ = 1`, `ψ = 1`, `z = 2`, the vector `x = ![0, 0]`
satisfies `smoothMax 1 x = Real.log 2`, `smoothAbsMax 1 x = Real.log 4`, and
`smoothMaxTest 1 1 2 x = 1`, while `y = ![4, 0]` attains `smoothMaxTest 1 1 2 y = 0`. -/
theorem smoothMax_fin_two_witness :
    let x : Fin 2 → ℝ := ![0, 0]
    let y : Fin 2 → ℝ := ![4, 0]
    smoothMax 1 x = Real.log 2 ∧ smoothAbsMax 1 x = Real.log 4 ∧
      smoothMaxTest 1 1 2 x = 1 ∧ smoothMaxTest 1 1 2 y = 0 := by
  intro x y
  have hx_sm : smoothMax 1 x = Real.log 2 := by
    simp only [smoothMax_def, Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.exp_zero, inv_one, one_mul]; norm_num
  have hx_abs : smoothAbsMax 1 x = Real.log 4 := by
    simp only [smoothAbsMax_def, Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_zero, Real.exp_zero, inv_one, one_mul]; norm_num
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
    rw [← Real.exp_natCast_mul] at h4; norm_num at h4; exact h4
  have hx_test : smoothMaxTest 1 1 2 x = 1 := by
    rw [smoothMaxTest_def, hx_abs]; exact smoothIndicator_eq_one_of_le one_pos hlog4
  have hy_sup : (4 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ |y i|) := by
    rw [show (4 : ℝ) = |y 0| by simp [y]]
    exact Finset.le_sup' (f := fun i : Fin 2 ↦ |y i|) (Finset.mem_univ (0 : Fin 2))
  exact ⟨hx_sm, hx_abs, hx_test,
    smoothMaxTest_eq_zero_of_le_sup' one_pos one_pos (by linarith [inv_one (G := ℝ)])⟩

end ProbabilityTheory
