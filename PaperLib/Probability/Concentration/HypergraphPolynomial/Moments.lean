module

public import PaperLib.Probability.Concentration.HypergraphPolynomial.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Order.Lattice

/-!
# `L^q` Moment Bounds and Kim--Vu / Schudy--Sviridenko Hypergraph Polynomial Concentration

This module proves the inductive `L^q` upper- and lower-tail moment bounds
(`ProbabilityTheory.hypergraphPoly_moment_bound`) via `moment_efronStein_posPart_pi`, and derives
the exponential concentration inequality (`ProbabilityTheory.hypergraphPoly_kimVu_concentration`)
with the Schudy--Sviridenko (2012) corrected exponent `lam ^ k`.

## Main declarations

- `ProbabilityTheory.hypergraphPoly_moment_bound`: inductive `L^q` moment bounds for `(f - μ₀)_+`
  and `(μ₀ - f)_+` in terms of `q ^ k * √(μ * μ')`.
- `ProbabilityTheory.hypergraphPoly_kimVu_concentration`: exponential tail bound with exponent
  `-lam + (k - 1) * log #H.verts` at deviation `C * lam ^ k * √(μ * μ')`.

## References

* Jop Briët, Davi Castro-Silva, *On the threshold for Szemer\'edi's theorem with random
  differences*, arXiv:2304.03234 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 3. `L^q` Moment Bounds and Kim--Vu / Schudy--Sviridenko Concentration -/

section MomentAndKimVu

private lemma integral_rpow_inv_eq_toReal_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ} (hq : 0 < q) {A : Ω → ℝ} (hA0 : ∀ x, 0 ≤ A x) (hAm : Measurable A) :
    (∫ x, (A x) ^ q ∂P) ^ (1 / q) = (eLpNorm A (ENNReal.ofReal q) P).toReal := by
  have hp0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_eLpNorm' hp0 hptop hAm.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hq.le, ← ENNReal.toReal_rpow]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ Real.rpow_nonneg (hA0 x) q)
    (hAm.pow_const q).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal (hA0 x), ENNReal.ofReal_rpow_of_nonneg (hA0 x) hq.le]

private lemma integral_rpow_inv_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ} (hq : 1 ≤ q) {A B : Ω → ℝ} (hA0 : ∀ x, 0 ≤ A x) (hB0 : ∀ x, 0 ≤ B x)
    (hAm : Measurable A) (hBm : Measurable B)
    (hAq : MemLp A (ENNReal.ofReal q) P) (hBq : MemLp B (ENNReal.ofReal q) P) :
    (∫ x, (A x + B x) ^ q ∂P) ^ (1 / q) ≤
      (∫ x, (A x) ^ q ∂P) ^ (1 / q) + (∫ x, (B x) ^ q ∂P) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  rw [integral_rpow_inv_eq_toReal_eLpNorm hq0 (fun x ↦ add_nonneg (hA0 x) (hB0 x)) (hAm.add hBm),
    integral_rpow_inv_eq_toReal_eLpNorm hq0 hA0 hAm,
    integral_rpow_inv_eq_toReal_eLpNorm hq0 hB0 hBm,
    ← ENNReal.toReal_add hAq.eLpNorm_lt_top.ne hBq.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAq.eLpNorm_lt_top.ne, hBq.eLpNorm_lt_top.ne⟩)
    (eLpNorm_add_le hp1)

private lemma integral_rpow_inv_mul_cauchySchwarz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ} (hq : 0 < q) {U M : Ω → ℝ} (hU0 : ∀ x, 0 ≤ U x) (hM0 : ∀ x, 0 ≤ M x)
    (hU2 : MemLp (fun x ↦ (U x) ^ (q / 2)) (ENNReal.ofReal 2) P)
    (hM2 : MemLp (fun x ↦ (M x) ^ (q / 2)) (ENNReal.ofReal 2) P) :
    (∫ x, (U x * M x) ^ (q / 2) ∂P) ^ (1 / q) ≤
      Real.sqrt ((∫ x, (U x) ^ q ∂P) ^ (1 / q)) * Real.sqrt ((∫ x, (M x) ^ q ∂P) ^ (1 / q)) := by
  have hconj : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hU0 x) _)
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hM0 x) _) hU2 hM2
  have hmul : (fun x ↦ (U x * M x) ^ (q / 2)) = fun x ↦ (U x) ^ (q / 2) * (M x) ^ (q / 2) :=
    funext fun x ↦ Real.mul_rpow (hU0 x) (hM0 x)
  have hU_eq : (fun x ↦ ((U x) ^ (q / 2)) ^ (2 : ℝ)) = fun x ↦ (U x) ^ q := funext fun x ↦ by
    rw [← Real.rpow_mul (hU0 x), div_mul_cancel₀ _ two_ne_zero]
  have hM_eq : (fun x ↦ ((M x) ^ (q / 2)) ^ (2 : ℝ)) = fun x ↦ (M x) ^ q := funext fun x ↦ by
    rw [← Real.rpow_mul (hM0 x), div_mul_cancel₀ _ two_ne_zero]
  rw [hmul]
  rw [hU_eq, hM_eq, one_div] at hcs
  have hnn : 0 ≤ ∫ x, (U x) ^ (q / 2) * (M x) ^ (q / 2) ∂P :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hU0 x) _) (Real.rpow_nonneg (hM0 x) _)
  have hrpow := Real.rpow_le_rpow hnn hcs (one_div_nonneg.mpr hq.le)
  have hU_nn : 0 ≤ ∫ x, (U x) ^ q ∂P := integral_nonneg fun x ↦ Real.rpow_nonneg (hU0 x) _
  have hM_nn : 0 ≤ ∫ x, (M x) ^ q ∂P := integral_nonneg fun x ↦ Real.rpow_nonneg (hM0 x) _
  rw [Real.mul_rpow (Real.rpow_nonneg hU_nn _) (Real.rpow_nonneg hM_nn _),
    ← Real.rpow_mul hU_nn, ← Real.rpow_mul hM_nn] at hrpow
  simpa only [Real.sqrt_eq_rpow, ← Real.rpow_mul hU_nn, ← Real.rpow_mul hM_nn, one_div,
    mul_comm (q⁻¹ : ℝ) (2⁻¹ : ℝ)] using hrpow

private lemma self_bounding_quadratic_solve {z a m : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (h : z ≤ a * Real.sqrt (m + z)) : z ≤ 2 * a * Real.sqrt m + a ^ 2 := by
  have hsqrt_le : Real.sqrt (m + z) ≤ Real.sqrt m + Real.sqrt z := by
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    rw [add_sq, Real.sq_sqrt hm, Real.sq_sqrt hz]
    linarith [mul_nonneg (Real.sqrt_nonneg m) (Real.sqrt_nonneg z)]
  have h1 : z ≤ a * Real.sqrt m + a * Real.sqrt z :=
    h.trans (by nlinarith [mul_le_mul_of_nonneg_left hsqrt_le ha])
  have h2 : 2 * a * Real.sqrt z ≤ a ^ 2 + z := by
    have hsq : 0 ≤ (a - Real.sqrt z) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hz]
  linarith

private lemma posPart_moment_le_of_vplus_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) {q : ℝ} (hq : 2 ≤ q)
    {f U M : (V → ℕ) → ℝ} (hfm : Measurable f) (hUm : Measurable U) (hMm : Measurable M)
    (hU0 : ∀ x, 0 ≤ U x) (hM0 : ∀ x, 0 ≤ M x)
    {Cf CU CM : ℝ}
    (hCf : ∀ x : V → ℕ, (∀ v, x v = 0 ∨ x v = 1) → |f x| ≤ Cf)
    (hCU : ∀ x : V → ℕ, (∀ v, x v = 0 ∨ x v = 1) → |U x| ≤ CU)
    (hCM : ∀ x : V → ℕ, (∀ v, x v = 0 ∨ x v = 1) → |M x| ≤ CM)
    (hV : ∀ x : V → ℕ, (∀ v, x v = 0 ∨ x v = 1) →
      efronSteinVPlus (fun _ : V ↦ Ber((1 : ℕ), 0, p)) f x ≤ U x * M x) :
    (∫ x : V → ℕ, (max (f x - ∫ y, f y ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) 0) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
      Real.sqrt (2 * bblmKappa * q) *
        (Real.sqrt ((∫ x : V → ℕ, (U x) ^ q
          ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q)) *
        Real.sqrt ((∫ x : V → ℕ, (M x) ^ q
          ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q))) := by
  let μ_ber : V → Measure ℕ := fun _ ↦ Ber((1 : ℕ), 0, p)
  let P : Measure (V → ℕ) := Measure.pi μ_ber
  have hq0 : 0 < q := by linarith
  have hfq : MemLp f (ENNReal.ofReal q) P := memLp_ae_bound_berPi p hfm hCf _
  have hCv : ∀ x : V → ℕ, (∀ v, x v = 0 ∨ x v = 1) →
      |Real.sqrt (efronSteinVPlus μ_ber f x)| ≤ Real.sqrt (max (0 : ℝ) CU * max (0 : ℝ) CM) :=
    fun x hx ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((hV x hx).trans (mul_le_mul
        (le_max_of_le_right ((le_abs_self _).trans (hCU x hx)))
        (le_max_of_le_right ((le_abs_self _).trans (hCM x hx))) (hM0 x) (le_max_left _ _)))
  have hvq : MemLp (fun x ↦ Real.sqrt (efronSteinVPlus μ_ber f x)) (ENNReal.ofReal q) P :=
    memLp_ae_bound_berPi p (measurable_efronSteinVPlus μ_ber hfm).sqrt hCv _
  have hmes := moment_efronStein_posPart_pi μ_ber hq hfm hfq hvq
  have hpt : ∀ᵐ x ∂P, (Real.sqrt (efronSteinVPlus μ_ber f x)) ^ q ≤ (U x * M x) ^ (q / 2) := by
    filter_upwards [ae_zero_or_one_berPi (V := V) p] with x hx
    have hV0 := efronSteinVPlus_nonneg μ_ber f x
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV0, mul_comm (1 / 2 : ℝ) q, ← div_eq_mul_one_div]
    exact Real.rpow_le_rpow hV0 (hV x hx) (by linarith)
  have hint_UM : Integrable (fun x ↦ (U x * M x) ^ (q / 2)) P := by
    refine Integrable.of_bound (((hUm.mul hMm).pow_const (q / 2)).aestronglyMeasurable)
      ((max (0 : ℝ) CU * max (0 : ℝ) CM) ^ (q / 2)) ?_
    filter_upwards [ae_zero_or_one_berPi (V := V) p] with x hx
    have hnn := mul_nonneg (hU0 x) (hM0 x)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
    exact Real.rpow_le_rpow hnn (mul_le_mul
      (le_max_of_le_right ((le_abs_self _).trans (hCU x hx)))
      (le_max_of_le_right ((le_abs_self _).trans (hCM x hx))) (hM0 x) (le_max_left _ _))
      (by linarith)
  have hmono := Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      hint_UM hpt) (one_div_nonneg.mpr hq0.le)
  have hU2 : MemLp (fun x ↦ (U x) ^ (q / 2)) (ENNReal.ofReal 2) P :=
    memLp_ae_bound_berPi p (hUm.pow_const (q / 2)) (C := (max (0 : ℝ) CU) ^ (q / 2))
      (fun x hx ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (hU0 x) _)]
        exact Real.rpow_le_rpow (hU0 x) (le_max_of_le_right ((le_abs_self _).trans (hCU x hx)))
          (by linarith)) _
  have hM2 : MemLp (fun x ↦ (M x) ^ (q / 2)) (ENNReal.ofReal 2) P :=
    memLp_ae_bound_berPi p (hMm.pow_const (q / 2)) (C := (max (0 : ℝ) CM) ^ (q / 2))
      (fun x hx ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (hM0 x) _)]
        exact Real.rpow_le_rpow (hM0 x) (le_max_of_le_right ((le_abs_self _).trans (hCM x hx)))
          (by linarith)) _
  exact hmes.trans (mul_le_mul_of_nonneg_left
    (hmono.trans (integral_rpow_inv_mul_cauchySchwarz hq0 hU0 hM0 hU2 hM2)) (Real.sqrt_nonneg _))

private lemma hypergraphPoly_L_norm_le_mean_plus_posPart {V E : Type*} [Fintype V] [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) (hw : ∀ e ∈ H.edges, 0 ≤ w e)
    {q : ℝ} (hq : 1 ≤ q) :
    (∫ x : V → ℕ, (hypergraphPoly H w (fun v ↦ (x v : ℝ))) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
      hypergraphPolyPartialExp H w p ∅ +
        (∫ x : V → ℕ,
          (max (hypergraphPoly H w (fun v ↦ (x v : ℝ)) -
            hypergraphPolyPartialExp H w p ∅) 0) ^ q
          ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) := by
  let P := Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))
  let f : (V → ℕ) → ℝ := fun x ↦ hypergraphPoly H w (fun v ↦ (x v : ℝ))
  let μ₀ : ℝ := hypergraphPolyPartialExp H w p ∅
  let Y : (V → ℕ) → ℝ := fun x ↦ max (f x - μ₀) 0
  have hq0 : 0 < q := by linarith
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ hypergraphPoly_nonneg hw (fun v ↦ Nat.cast_nonneg _)
  have hμ0 : 0 ≤ μ₀ := hypergraphPolyPartialExp_nonneg p ∅ hw
  have hY0 : ∀ x, 0 ≤ Y x := fun x ↦ le_max_right _ _
  have hfm : Measurable f := by
    simpa only [hypergraphPolyPartial_empty] using measurable_hypergraphPolyPartial H w ∅
  have hYm : Measurable Y := (hfm.sub measurable_const).max measurable_const
  have hYq : MemLp Y (ENNReal.ofReal q) P :=
    memLp_ae_bound_berPi p hYm (fun x hx ↦ by
      rw [abs_of_nonneg (hY0 x)]
      have hfx : f x ≤ ∑ e ∈ H.edges, w e := hypergraphPoly_le_sum_weights hw hx
      exact max_le (by linarith) (Finset.sum_nonneg hw)) _
  have hpt : ∀ x, (f x) ^ q ≤ (μ₀ + Y x) ^ q := fun x ↦
    Real.rpow_le_rpow (hf0 x) (by dsimp [Y]; linarith [le_max_left (f x - μ₀) 0]) hq0.le
  have hmono : (∫ x, (f x) ^ q ∂P) ^ (1 / q) ≤ (∫ x, (μ₀ + Y x) ^ q ∂P) ^ (1 / q) := by
    refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (hf0 _) _)
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (hf0 _) _) ?_
        (ae_of_all _ hpt)) (one_div_nonneg.mpr hq0.le)
    have hadd_mem : MemLp (fun x ↦ μ₀ + Y x) (ENNReal.ofReal q) P := (memLp_const μ₀).add hYq
    refine (hadd_mem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0)
      ENNReal.ofReal_ne_top).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (add_nonneg hμ0 (hY0 x))]
  have hmink := integral_rpow_inv_add_le hq (fun _ ↦ hμ0) hY0 measurable_const hYm
    (memLp_const μ₀) hYq
  have hconst : (∫ _ : V → ℕ, μ₀ ^ q ∂P) ^ (1 / q) = μ₀ := by
    rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul hμ0, mul_one_div_cancel hq0.ne',
      Real.rpow_one]
  exact hmono.trans (hmink.trans_eq (by rw [hconst]))

private lemma hypergraphPoly_posPart_selfBound {Z c μ₀ μ μ' qpow : ℝ}
    (hZ0 : 0 ≤ Z) (hc0 : 0 ≤ c) (hμ0 : 0 ≤ μ₀) (hμ' : 0 ≤ μ')
    (hμ0_le : μ₀ ≤ μ) (hμ'_le : μ' ≤ μ) (hq1 : 1 ≤ qpow)
    (hstep : Z ≤ c * Real.sqrt (qpow * μ') * Real.sqrt (μ₀ + Z)) :
    Z ≤ (2 * c + c ^ 2) * qpow * Real.sqrt (μ * μ') := by
  have hμ'_sqrt : μ' ≤ Real.sqrt (μ * μ') := by
    calc μ' = Real.sqrt (μ' ^ 2) := (Real.sqrt_sq hμ').symm
      _ ≤ Real.sqrt (μ * μ') := Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_q : Real.sqrt qpow ≤ qpow := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  have hquad := self_bounding_quadratic_solve hZ0
    (mul_nonneg hc0 (Real.sqrt_nonneg _)) hμ0 hstep
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) hμ')] at hquad
  have ht1 : 2 * (c * Real.sqrt (qpow * μ')) * Real.sqrt μ₀ ≤
      2 * c * qpow * Real.sqrt (μ * μ') := by
    calc 2 * (c * Real.sqrt (qpow * μ')) * Real.sqrt μ₀
        = 2 * c * Real.sqrt qpow * Real.sqrt (μ₀ * μ') := by
          rw [Real.sqrt_mul (by linarith), Real.sqrt_mul hμ0]; ring
      _ ≤ 2 * c * qpow * Real.sqrt (μ * μ') := by gcongr
  have ht2 : c ^ 2 * (qpow * μ') ≤ c ^ 2 * qpow * Real.sqrt (μ * μ') := by
    rw [← mul_assoc]; gcongr
  calc Z ≤ 2 * (c * Real.sqrt (qpow * μ')) * Real.sqrt μ₀ + c ^ 2 * (qpow * μ') := hquad
    _ ≤ 2 * c * qpow * Real.sqrt (μ * μ') + c ^ 2 * qpow * Real.sqrt (μ * μ') := add_le_add ht1 ht2
    _ = (2 * c + c ^ 2) * qpow * Real.sqrt (μ * μ') := by ring

private lemma hypergraphPoly_moment_bound_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type*} [Fintype V] [DecidableEq V]
      (H : MultiHypergraph V E) (w : E → ℝ),
      (∀ e ∈ H.edges, 0 ≤ w e) → (∀ e ∈ H.edges, #(H.inc e) ≤ 1) →
      ∀ (p : unitInterval) {q : ℝ}, 2 ≤ q →
      (∫ x : V → ℕ, (max (hypergraphPoly H w (fun v ↦ (x v : ℝ)) -
          hypergraphPolyPartialExp H w p ∅) 0) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
        C * q * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ∧
      (∫ x : V → ℕ, (max (hypergraphPolyPartialExp H w p ∅ -
          hypergraphPoly H w (fun v ↦ (x v : ℝ))) 0) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
        C * q * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) := by
  refine ⟨2 * Real.sqrt (2 * bblmKappa) + 2 * bblmKappa,
    by have := bblmKappa_pos; positivity, ?_⟩
  intro V E _ _ H w hw hk p q hq
  let P : Measure (V → ℕ) := Measure.pi (fun _ ↦ Ber((1 : ℕ), 0, p))
  let f : (V → ℕ) → ℝ := fun x ↦ hypergraphPoly H w (fun v ↦ (x v : ℝ))
  let μ₀ : ℝ := hypergraphPolyPartialExp H w p ∅
  let μ : ℝ := maxPolyExp H w p
  let μ' : ℝ := maxDerivExp H w p
  have hq0 : 0 < q := by linarith
  have hfm : Measurable f := by
    simpa only [hypergraphPolyPartial_empty] using measurable_hypergraphPolyPartial H w ∅
  have hf_mean : ∫ y, f y ∂P = μ₀ := integral_hypergraphPoly H w p
  have hneg_mean : ∫ y, (-f) y ∂P = -μ₀ := by change ∫ y, -f y ∂P = -μ₀; rw [integral_neg, hf_mean]
  have hμ0_nn : 0 ≤ μ₀ := hypergraphPolyPartialExp_nonneg p ∅ hw
  have hμ_nn : 0 ≤ μ := maxPolyExp_nonneg p hw
  have hμ'_nn : 0 ≤ μ' := maxDerivExp_nonneg p hw
  have hM_le : ∀ x : V → ℝ, maxSinglePartial H w x ≤ μ' := fun x ↦ by
    rw [maxSinglePartial_def]; split_ifs
    · refine Finset.sup'_le _ _ fun v _ ↦ ?_
      have hconst : hypergraphPolyPartial H w {v} x = hypergraphPolyPartialExp H w p {v} := by
        rw [hypergraphPolyPartial_def, hypergraphPolyPartialExp_def]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
        have hv_in : v ∈ H.inc e := Finset.singleton_subset_iff.mp hve
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp
          (le_antisymm (hk e heE) (Finset.card_pos.mpr ⟨v, hv_in⟩))
        have huv : v = u := by simpa [hu] using hv_in
        have hsdiff : H.inc e \ {v} = ∅ := by rw [Finset.sdiff_eq_empty_iff_subset, hu, huv]
        rw [hsdiff, Finset.prod_empty, Finset.card_empty, pow_zero]
      rw [hconst]; exact hypergraphPolyPartialExp_le_maxDerivExp p (Finset.singleton_nonempty v) hw
    · exact hμ'_nn
  have hg_le : ∀ x : V → ℝ, hypergraphPoly (derivHypergraph H) (derivWeights w p) x ≤ μ :=
    fun x ↦ by
    have hconst : hypergraphPoly (derivHypergraph H) (derivWeights w p) x =
        hypergraphPolyPartialExp (derivHypergraph H) (derivWeights w p) p ∅ := by
      rw [hypergraphPoly_def, hypergraphPolyPartialExp_def, Finset.filter_true_of_mem]
      · refine Finset.sum_congr rfl fun ve hve ↦ ?_
        have hve' := MultiHypergraph.mem_flags_iff.mp (derivHypergraph_edges H ▸ hve)
        have hinc_eq : (derivHypergraph H).inc ve = H.inc ve.2 \ {ve.1} := by
          rw [derivHypergraph_inc, ite_eq_left hve'.2]
        have hcard0 : #((derivHypergraph H).inc ve) = 0 := by
          rw [hinc_eq, ← Finset.erase_eq, Finset.card_erase_of_mem hve'.2]
          have := hk ve.2 hve'.1; omega
        simp [Finset.card_eq_zero.mp hcard0]
      · intro _ _; exact Finset.empty_subset _
    rw [hconst]
    have h1 := hypergraphPolyPartialExp_derivHypergraph_le hw hk p ∅
    have h1' : hypergraphPolyPartialExp (derivHypergraph H) (derivWeights w p) p ∅ ≤ μ₀ := by
      simpa only [Nat.cast_one, one_mul] using h1
    exact h1'.trans (hypergraphPolyPartialExp_le_maxPolyExp p ∅ hw)
  have hCf : ∀ x : V → ℕ, (∀ v, x v = 0 ∨ x v = 1) → |f x| ≤ ∑ e ∈ H.edges, w e := fun x hx ↦ by
    rw [abs_of_nonneg (hypergraphPoly_nonneg hw fun _ ↦ Nat.cast_nonneg _)]
    exact hypergraphPoly_le_sum_weights hw hx
  have hconst_int : ∀ c : ℝ, 0 ≤ c → (∫ _ : V → ℕ, c ^ q ∂P) ^ (1 / q) = c := fun c hc ↦ by
    rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul hc, mul_one_div_cancel hq0.ne',
      Real.rpow_one]
  have hpos_mom := posPart_moment_le_of_vplus_le p hq hfm hfm measurable_const
    (fun _ ↦ hypergraphPoly_nonneg hw fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ hμ'_nn)
    hCf hCf (fun _ _ ↦ by rw [abs_of_nonneg hμ'_nn]) (fun x hx ↦ by
      simpa [f] using (efronSteinVPlus_hypergraphPoly_le hw hk p hx).trans (by
        rw [Nat.cast_one, one_mul]
        exact mul_le_mul_of_nonneg_left (hM_le _)
          (hypergraphPoly_nonneg hw fun _ ↦ Nat.cast_nonneg _)))
  rw [hf_mean, hconst_int μ' hμ'_nn] at hpos_mom
  have hLnorm := hypergraphPoly_L_norm_le_mean_plus_posPart H w p hw (by linarith : 1 ≤ q)
  set Z := (∫ x, (max (f x - μ₀) 0) ^ q ∂P) ^ (1 / q)
  have hZ0 : 0 ≤ Z :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _) _
  have hstep : Z ≤ Real.sqrt (2 * bblmKappa) * Real.sqrt (q * μ') * Real.sqrt (μ₀ + Z) := by
    have hκ := bblmKappa_pos
    have hfq_nn : 0 ≤ (∫ x, f x ^ q ∂P) ^ (1 / q) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (hypergraphPoly_nonneg hw fun _ ↦ Nat.cast_nonneg _) _) _
    calc Z ≤ Real.sqrt (2 * bblmKappa * q) *
            (Real.sqrt ((∫ x, f x ^ q ∂P) ^ (1 / q)) * Real.sqrt μ') := hpos_mom
      _ ≤ Real.sqrt (2 * bblmKappa * q) * (Real.sqrt (μ₀ + Z) * Real.sqrt μ') := by gcongr
      _ = Real.sqrt (2 * bblmKappa) * Real.sqrt (q * μ') * Real.sqrt (μ₀ + Z) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hq0.le]; ring
  have hpos_res := hypergraphPoly_posPart_selfBound hZ0 (Real.sqrt_nonneg _) hμ0_nn hμ'_nn
    (hypergraphPolyPartialExp_le_maxPolyExp p ∅ hw) (maxDerivExp_le_maxPolyExp p hw)
    (by linarith) hstep
  rw [Real.sq_sqrt (by have := bblmKappa_pos; positivity)] at hpos_res
  have hneg_mom := posPart_moment_le_of_vplus_le p hq hfm.neg measurable_const measurable_const
    (fun _ ↦ hμ_nn) (fun _ ↦ hμ'_nn) (fun x hx ↦ by simpa using hCf x hx)
    (fun _ _ ↦ by rw [abs_of_nonneg hμ_nn]) (fun _ _ ↦ by rw [abs_of_nonneg hμ'_nn])
    (fun x hx ↦ (efronSteinVPlus_neg_hypergraphPoly_le hw p hx).trans
      (mul_le_mul (hg_le _) (hM_le _) (maxSinglePartial_nonneg hw fun _ ↦ Nat.cast_nonneg _) hμ_nn))
  rw [hneg_mean, hconst_int μ hμ_nn, hconst_int μ' hμ'_nn] at hneg_mom
  have hpos_eq : (fun x ↦ (max ((-f) x - -μ₀) 0) ^ q) = fun x ↦ (max (μ₀ - f x) 0) ^ q := by
    ext x; dsimp; rw [sub_neg_eq_add, neg_add_eq_sub]
  change _ ≤ _ at hneg_mom
  rw [hpos_eq] at hneg_mom
  have hneg_res : (∫ x, (max (μ₀ - f x) 0) ^ q ∂P) ^ (1 / q) ≤
      (2 * Real.sqrt (2 * bblmKappa) + 2 * bblmKappa) * q * Real.sqrt (μ * μ') := by
    have hκ := bblmKappa_pos
    have hsqrt_q : Real.sqrt q ≤ q := by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    have hconst : Real.sqrt (2 * bblmKappa) ≤ 2 * Real.sqrt (2 * bblmKappa) + 2 * bblmKappa := by
      linarith [Real.sqrt_nonneg (2 * bblmKappa)]
    calc (∫ x, (max (μ₀ - f x) 0) ^ q ∂P) ^ (1 / q)
        ≤ Real.sqrt (2 * bblmKappa * q) * (Real.sqrt μ * Real.sqrt μ') := hneg_mom
      _ = Real.sqrt (2 * bblmKappa) * Real.sqrt q * Real.sqrt (μ * μ') := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hμ_nn]
      _ ≤ (2 * Real.sqrt (2 * bblmKappa) + 2 * bblmKappa) * q * Real.sqrt (μ * μ') := by gcongr
  exact ⟨hpos_res, hneg_res⟩

private lemma integrable_maxSinglePartial_rpow {V E : Type*} [Fintype V] [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) {q : ℝ} (hq0 : 0 ≤ q)
    (hw : ∀ e ∈ H.edges, 0 ≤ w e) :
    Integrable (fun x : V → ℕ ↦ (maxSinglePartial H w (fun v ↦ (x v : ℝ))) ^ q)
      (Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p)) := by
  have hMm : Measurable (fun x : V → ℕ ↦ maxSinglePartial H w (fun v ↦ (x v : ℝ))) := by
    simp_rw [maxSinglePartial_def]
    split_ifs with hV
    · exact Finset.measurable_sup'' hV fun v _ ↦ measurable_hypergraphPolyPartial H w {v}
    · exact measurable_const
  refine Integrable.of_bound (hMm.pow_const q).aestronglyMeasurable ((∑ e ∈ H.edges, w e) ^ q) ?_
  filter_upwards [ae_zero_or_one_berPi (V := V) p] with x hx
  have h0 : 0 ≤ maxSinglePartial H w (fun v ↦ (x v : ℝ)) :=
    maxSinglePartial_nonneg hw fun _ ↦ Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
  refine Real.rpow_le_rpow h0 ?_ hq0
  rw [maxSinglePartial_def]
  split_ifs
  · exact Finset.sup'_le _ _ fun v _ ↦ hypergraphPolyPartial_le_sum_weights hw {v} hx
  · exact Finset.sum_nonneg hw

private lemma integrable_hypergraphPolyPartial_rpow {V E : Type*} [Fintype V] [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) (A : Finset V)
    {q : ℝ} (hq0 : 0 ≤ q) (hw : ∀ e ∈ H.edges, 0 ≤ w e) :
    Integrable (fun x : V → ℕ ↦ (hypergraphPolyPartial H w A (fun u ↦ (x u : ℝ))) ^ q)
      (Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p)) := by
  refine Integrable.of_bound
    ((measurable_hypergraphPolyPartial H w A).pow_const q).aestronglyMeasurable
    ((∑ e ∈ H.edges, w e) ^ q) ?_
  filter_upwards [ae_zero_or_one_berPi (V := V) p] with x hx
  have h0 := hypergraphPolyPartial_nonneg (H := H) (w := w) A hw
    (fun _ ↦ Nat.cast_nonneg _) (x := fun u ↦ (x u : ℝ))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
  exact Real.rpow_le_rpow h0 (hypergraphPolyPartial_le_sum_weights hw A hx) hq0

private lemma hypergraphPolyPartial_singleton_moment_le {V E : Type*} [Fintype V] [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) (v : V)
    {k : ℕ} {q Ck : ℝ} (hw : ∀ e ∈ H.edges, 0 ≤ w e) (hq1 : 1 ≤ q) (hCk0 : 0 ≤ Ck)
    (hih_v :
      (∫ x : V → ℕ, (max (hypergraphPoly (hypergraphVertexLink H v) w (fun u ↦ (x u : ℝ)) -
          hypergraphPolyPartialExp (hypergraphVertexLink H v) w p ∅) 0) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
        Ck * q ^ k * Real.sqrt (maxPolyExp (hypergraphVertexLink H v) w p *
          maxDerivExp (hypergraphVertexLink H v) w p)) :
    (∫ x : V → ℕ, (hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ))) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
      (1 + Ck) * q ^ k * maxDerivExp H w p := by
  let P := Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))
  let Hv := hypergraphVertexLink H v
  let μ' := maxDerivExp H w p
  have hμ'_nn : 0 ≤ μ' := maxDerivExp_nonneg p hw
  have hwv : ∀ e ∈ Hv.edges, 0 ≤ w e := fun e he ↦ hw e (Finset.mem_filter.mp he).1
  have hsqrtv : Real.sqrt (maxPolyExp Hv w p * maxDerivExp Hv w p) ≤ μ' := by
    calc Real.sqrt (maxPolyExp Hv w p * maxDerivExp Hv w p)
        ≤ Real.sqrt (μ' ^ 2) := Real.sqrt_le_sqrt (by
          rw [sq]; exact mul_le_mul (maxPolyExp_hypergraphVertexLink_le p v hw)
            (maxDerivExp_hypergraphVertexLink_le p v hw) (maxDerivExp_nonneg p hwv) hμ'_nn)
      _ = μ' := Real.sqrt_sq hμ'_nn
  have hE_le : hypergraphPolyPartialExp Hv w p ∅ ≤ μ' := by
    rw [hypergraphPolyPartialExp_hypergraphVertexLink, ite_eq_right (Finset.notMem_empty v)]
    exact hypergraphPolyPartialExp_le_maxDerivExp p (Finset.singleton_nonempty v) hw
  have hL := hypergraphPoly_L_norm_le_mean_plus_posPart Hv w p hwv hq1
  have hpow_ge1 : 1 ≤ q ^ k := one_le_pow₀ hq1
  have hpoly_pt : ∀ x : V → ℕ, hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ)) =
      hypergraphPoly Hv w (fun u ↦ (x u : ℝ)) := fun x ↦
    (hypergraphPoly_hypergraphVertexLink H w v _).symm
  simp_rw [hpoly_pt]
  calc (∫ x, (hypergraphPoly Hv w (fun u ↦ (x u : ℝ))) ^ q ∂P) ^ (1 / q)
      ≤ hypergraphPolyPartialExp Hv w p ∅ +
          (∫ x, (max (hypergraphPoly Hv w (fun u ↦ (x u : ℝ)) -
            hypergraphPolyPartialExp Hv w p ∅) 0) ^ q ∂P) ^ (1 / q) := hL
    _ ≤ μ' + Ck * q ^ k * μ' :=
        add_le_add hE_le
          (hih_v.trans (mul_le_mul_of_nonneg_left hsqrtv (mul_nonneg hCk0 (by positivity))))
    _ ≤ 1 * q ^ k * μ' + Ck * q ^ k * μ' := by gcongr; nlinarith
    _ = (1 + Ck) * q ^ k * μ' := by ring

private lemma maxSinglePartial_rpow_le_sum {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} {w : E → ℝ} (hw : ∀ e ∈ H.edges, 0 ≤ w e)
    (hV : H.verts.Nonempty) (q : ℝ) (x : V → ℕ) :
    (maxSinglePartial H w (fun u ↦ (x u : ℝ))) ^ q ≤
      ∑ v ∈ H.verts, (hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ))) ^ q := by
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := Finset.exists_mem_eq_sup' hV
    (fun v ↦ hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ)))
  have hmx : maxSinglePartial H w (fun u ↦ (x u : ℝ)) =
      hypergraphPolyPartial H w {v₀} (fun u ↦ (x u : ℝ)) := by
    rw [maxSinglePartial_def, dite_eq_left hV, hv₀_eq]
  rw [hmx]
  exact Finset.single_le_sum
    (f := fun v ↦ (hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ))) ^ q)
    (fun v _ ↦ Real.rpow_nonneg
      (hypergraphPolyPartial_nonneg {v} hw fun _ ↦ Nat.cast_nonneg _) q) hv₀

private lemma maxSinglePartial_moment_le {V E : Type*} [Fintype V] [DecidableEq V]
    (H : MultiHypergraph V E) (w : E → ℝ) (p : unitInterval) {k : ℕ} {q Ck : ℝ}
    (hw : ∀ e ∈ H.edges, 0 ≤ w e)
    (hq1 : 1 ≤ q) (hq_log : Real.log #H.verts ≤ q) (hCk0 : 0 ≤ Ck)
    (hih : ∀ v ∈ H.verts,
      (∫ x : V → ℕ, (max (hypergraphPoly (hypergraphVertexLink H v) w (fun u ↦ (x u : ℝ)) -
          hypergraphPolyPartialExp (hypergraphVertexLink H v) w p ∅) 0) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
        Ck * q ^ k * Real.sqrt (maxPolyExp (hypergraphVertexLink H v) w p *
          maxDerivExp (hypergraphVertexLink H v) w p)) :
    (∫ x : V → ℕ, (maxSinglePartial H w (fun u ↦ (x u : ℝ))) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
      Real.exp 1 * (1 + Ck) * q ^ k * maxDerivExp H w p := by
  have hq0 : 0 < q := by linarith
  by_cases hV : H.verts.Nonempty
  · have hfv_Lq : ∀ v ∈ H.verts,
        (∫ x : V → ℕ, (hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ))) ^ q
          ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
          (1 + Ck) * q ^ k * maxDerivExp H w p := fun v hv ↦
      hypergraphPolyPartial_singleton_moment_le H w p v hw hq1 hCk0 (hih v hv)
    have hsum_pt : ∀ x : V → ℕ,
        (maxSinglePartial H w (fun u ↦ (x u : ℝ))) ^ q ≤
          ∑ v ∈ H.verts, (hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ))) ^ q :=
      maxSinglePartial_rpow_le_sum hw hV q
    have hint_M := integrable_maxSinglePartial_rpow H w p hq0.le hw
    have hint_v : ∀ v ∈ H.verts,
        Integrable (fun x : V → ℕ ↦ (hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ))) ^ q)
          (Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p)) :=
      fun v _ ↦ integrable_hypergraphPolyPartial_rpow H w p {v} hq0.le hw
    have hint_sum :
        ∫ x : V → ℕ, (maxSinglePartial H w (fun u ↦ (x u : ℝ))) ^ q
          ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) ≤
          ∑ v ∈ H.verts, ((1 + Ck) * q ^ k * maxDerivExp H w p) ^ q := by
      calc ∫ x, (maxSinglePartial H w (fun u ↦ (x u : ℝ))) ^ q
            ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))
          ≤ ∫ x, ∑ v ∈ H.verts,
              (hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ))) ^ q
              ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) :=
            integral_mono hint_M (integrable_finsetSum _ hint_v) hsum_pt
        _ = ∑ v ∈ H.verts,
              ∫ x, (hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ))) ^ q
                ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) :=
            integral_finsetSum _ hint_v
        _ ≤ ∑ v ∈ H.verts, ((1 + Ck) * q ^ k * maxDerivExp H w p) ^ q := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hnn : 0 ≤ ∫ x, (hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ))) ^ q
                ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) :=
              integral_nonneg fun _ ↦ Real.rpow_nonneg
                (hypergraphPolyPartial_nonneg {v} hw fun _ ↦ Nat.cast_nonneg _) _
            calc ∫ x, (hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ))) ^ q
                  ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))
                = ((∫ x, (hypergraphPolyPartial H w {v} (fun u ↦ (x u : ℝ))) ^ q
                    ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q)) ^ q := by
                  rw [← Real.rpow_mul hnn, one_div_mul_cancel hq0.ne', Real.rpow_one]
              _ ≤ ((1 + Ck) * q ^ k * maxDerivExp H w p) ^ q :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hnn _) (hfv_Lq v hv) hq0.le
    rw [Finset.sum_const, nsmul_eq_mul] at hint_sum
    have hpow_le := Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg
        (maxSinglePartial_nonneg hw fun _ ↦ Nat.cast_nonneg _) _)
      hint_sum (one_div_nonneg.mpr hq0.le)
    have hR_nn : 0 ≤ (1 + Ck) * q ^ k * maxDerivExp H w p :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hq0.le _)) (maxDerivExp_nonneg p hw)
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hR_nn _),
      ← Real.rpow_mul hR_nn, mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow_le
    have hexp1 : (#H.verts : ℝ) ^ (1 / q) ≤ Real.exp 1 := by
      have hn_pos : (0 : ℝ) < #H.verts := Nat.cast_pos.mpr (Finset.one_le_card.mpr hV)
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [mul_one_div]; exact (div_le_one hq0).mpr hq_log
    exact hpow_le.trans (by
      calc (#H.verts : ℝ) ^ (1 / q) * ((1 + Ck) * q ^ k * maxDerivExp H w p)
          ≤ Real.exp 1 * ((1 + Ck) * q ^ k * maxDerivExp H w p) :=
            mul_le_mul_of_nonneg_right hexp1 hR_nn
        _ = Real.exp 1 * (1 + Ck) * q ^ k * maxDerivExp H w p := by ring)
  · have hM_zero : ∀ x : V → ℕ, maxSinglePartial H w (fun u ↦ (x u : ℝ)) = 0 := fun x ↦ by
      rw [maxSinglePartial_def, dite_eq_right fun h ↦ absurd h hV]
    simp_rw [hM_zero, Real.zero_rpow hq0.ne', integral_zero,
      Real.zero_rpow (one_div_ne_zero hq0.ne')]
    have hD := maxDerivExp_nonneg p hw
    positivity

private lemma hypergraphPoly_moment_bound_type :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [DecidableEq V]
      (H : MultiHypergraph V E) (w : E → ℝ),
      (∀ e ∈ H.edges, 0 ≤ w e) → (∀ e ∈ H.edges, #(H.inc e) ≤ k) →
      ∀ (p : unitInterval) {q : ℝ},
      (if k ≤ 1 then (2 : ℝ) else max 2 (Real.log #H.verts)) ≤ q →
      (∫ x : V → ℕ, (max (hypergraphPoly H w (fun v ↦ (x v : ℝ)) -
          hypergraphPolyPartialExp H w p ∅) 0) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
        C * q ^ k * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ∧
      (∫ x : V → ℕ, (max (hypergraphPolyPartialExp H w p ∅ -
          hypergraphPoly H w (fun v ↦ (x v : ℝ))) 0) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
        C * q ^ k * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun {V E} _ _ H w hw hk p {q} hq ↦ ?_⟩
    have hq0 : 0 < q := by norm_num at hq; linarith
    have heq : ∀ x : V → ℕ,
        hypergraphPoly H w (fun v ↦ (x v : ℝ)) = hypergraphPolyPartialExp H w p ∅ := fun x ↦ by
      rw [hypergraphPoly_def, hypergraphPolyPartialExp_def, Finset.filter_true_of_mem]
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk e he))]
      · intro _ _; exact Finset.empty_subset _
    have hzero : ∀ x : V → ℕ,
        (max (hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅) 0) ^ q =
          0 := fun x ↦ by rw [heq x, sub_self, max_self, Real.zero_rpow hq0.ne']
    have hzero' : ∀ x : V → ℕ,
        (max (hypergraphPolyPartialExp H w p ∅ - hypergraphPoly H w (fun v ↦ (x v : ℝ))) 0) ^ q =
          0 := fun x ↦ by rw [heq x, sub_self, max_self, Real.zero_rpow hq0.ne']
    simp_rw [hzero, hzero', integral_zero, Real.zero_rpow (one_div_ne_zero hq0.ne')]
    have hnn : 0 ≤ 1 * q ^ 0 * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) := by positivity
    exact ⟨hnn, hnn⟩
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨C₁, hC₁, hspec⟩ := hypergraphPoly_moment_bound_one
      refine ⟨C₁, hC₁, fun {V E} _ _ H w hw hk p {q} hq ↦ ?_⟩
      simp only [Nat.zero_add, le_refl, ite_true] at hq
      simpa only [Nat.zero_add, pow_one] using hspec H w hw hk p hq
    · obtain ⟨Ck, hCk_pos, hCk⟩ := ih
      let K : ℝ := Real.exp 1 * (1 + Ck)
      let C_A : ℝ := Real.sqrt (2 * bblmKappa * ((k + 1 : ℕ) : ℝ) * K)
      let C_plus : ℝ := 2 * C_A + C_A ^ 2
      let C_minus : ℝ := Real.sqrt (2 * bblmKappa * ((k + 1 : ℕ) : ℝ) * (1 + Ck) * K)
      refine ⟨max C_plus C_minus,
        lt_of_lt_of_le (by have := bblmKappa_pos; positivity) (le_max_left _ _), ?_⟩
      intro V E _ _ H w hw hk p q hq
      have hq_max : max 2 (Real.log #H.verts) ≤ q := by
        have hnot : ¬ (k + 1 ≤ 1) := by omega
        rwa [ite_eq_right hnot] at hq
      have hq2 : 2 ≤ q := (le_max_left _ _).trans hq_max
      have hq1 : 1 ≤ q := by linarith
      have hq0 : 0 < q := by linarith
      have hq_log : Real.log #H.verts ≤ q := (le_max_right _ _).trans hq_max
      have hq_ih : ∀ {E' : Type} (H' : MultiHypergraph V E'), #H'.verts ≤ #H.verts →
          (if k ≤ 1 then (2 : ℝ) else max 2 (Real.log #H'.verts)) ≤ q := fun H' hcard ↦ by
        split_ifs
        · exact hq2
        · refine max_le hq2 ?_
          rcases Nat.eq_zero_or_pos #H'.verts with h0 | hpos
          · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
          · exact (Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hcard)).trans hq_log
      let P : Measure (V → ℕ) := Measure.pi (fun _ ↦ Ber((1 : ℕ), 0, p))
      let f : (V → ℕ) → ℝ := fun x ↦ hypergraphPoly H w (fun v ↦ (x v : ℝ))
      let μ₀ : ℝ := hypergraphPolyPartialExp H w p ∅
      let μ : ℝ := maxPolyExp H w p
      let μ' : ℝ := maxDerivExp H w p
      have hμ0_nn : 0 ≤ μ₀ := hypergraphPolyPartialExp_nonneg p ∅ hw
      have hμ_nn : 0 ≤ μ := maxPolyExp_nonneg p hw
      have hμ'_nn : 0 ≤ μ' := maxDerivExp_nonneg p hw
      have hfm : Measurable f := by
        simpa only [hypergraphPolyPartial_empty] using measurable_hypergraphPolyPartial H w ∅
      have hf_mean : ∫ y, f y ∂P = μ₀ := integral_hypergraphPoly H w p
      have hneg_mean : ∫ y, (-f) y ∂P = -μ₀ := by
        change ∫ y, -f y ∂P = -μ₀; rw [integral_neg, hf_mean]
      have hCf : ∀ x : V → ℕ, (∀ v, x v = 0 ∨ x v = 1) → |f x| ≤ ∑ e ∈ H.edges, w e :=
        fun x hx ↦ by
        rw [abs_of_nonneg (hypergraphPoly_nonneg hw fun _ ↦ Nat.cast_nonneg _)]
        exact hypergraphPoly_le_sum_weights hw hx
      let M : (V → ℕ) → ℝ := fun x ↦ maxSinglePartial H w (fun v ↦ (x v : ℝ))
      have hM0 : ∀ x, 0 ≤ M x := fun x ↦ maxSinglePartial_nonneg hw fun _ ↦ Nat.cast_nonneg _
      have hMm : Measurable M := by
        dsimp [M]; simp_rw [maxSinglePartial_def]; split_ifs with hV
        · exact Finset.measurable_sup'' hV fun v _ ↦ measurable_hypergraphPolyPartial H w {v}
        · exact measurable_const
      have hCM : ∀ x : V → ℕ, (∀ v, x v = 0 ∨ x v = 1) → |M x| ≤ ∑ e ∈ H.edges, w e :=
        fun x hx ↦ by
        rw [abs_of_nonneg (hM0 x)]; dsimp [M]; rw [maxSinglePartial_def]; split_ifs
        · exact Finset.sup'_le _ _ fun v _ ↦ hypergraphPolyPartial_le_sum_weights hw {v} hx
        · exact Finset.sum_nonneg hw
      have hMq_bound : (∫ x, (M x) ^ q ∂P) ^ (1 / q) ≤ K * q ^ k * μ' := by
        refine maxSinglePartial_moment_le H w p hw hq1 hq_log hCk_pos.le fun v _ ↦ ?_
        refine (hCk (hypergraphVertexLink H v) w
          (fun e he ↦ hw e (Finset.mem_filter.mp (hypergraphVertexLink_edges H v ▸ he)).1)
          (fun e he ↦ ?_) p (hq_ih (hypergraphVertexLink H v) le_rfl)).1
        have he' := Finset.mem_filter.mp (hypergraphVertexLink_edges H v ▸ he)
        have hinc_eq : (hypergraphVertexLink H v).inc e = H.inc e \ {v} := by
          rw [hypergraphVertexLink_inc, ite_eq_left he'.2]
        rw [hinc_eq, ← Finset.erase_eq, Finset.card_erase_of_mem he'.2]
        have := hk e he'.1; omega
      have hpos_mom := posPart_moment_le_of_vplus_le p hq2 hfm (hfm.const_mul ((k + 1 : ℕ) : ℝ)) hMm
        (fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (hypergraphPoly_nonneg hw fun _ ↦ Nat.cast_nonneg _))
        hM0 hCf (fun x hx ↦ by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hCf x hx) (Nat.cast_nonneg _))
        hCM (fun x hx ↦ efronSteinVPlus_hypergraphPoly_le hw hk p hx)
      rw [hf_mean] at hpos_mom
      have hscale_U : (∫ x, (((k + 1 : ℕ) : ℝ) * f x) ^ q ∂P) ^ (1 / q) =
          ((k + 1 : ℕ) : ℝ) * (∫ x, (f x) ^ q ∂P) ^ (1 / q) := by
        have hsplit : (fun x ↦ (((k + 1 : ℕ) : ℝ) * f x) ^ q) =
            fun x ↦ ((k + 1 : ℕ) : ℝ) ^ q * (f x) ^ q := funext fun x ↦
          Real.mul_rpow (Nat.cast_nonneg _) (hypergraphPoly_nonneg hw fun _ ↦ Nat.cast_nonneg _)
        rw [hsplit, integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg
            (hypergraphPoly_nonneg hw fun _ ↦ Nat.cast_nonneg _) _),
          ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
      rw [hscale_U] at hpos_mom
      have hLnorm := hypergraphPoly_L_norm_le_mean_plus_posPart H w p hw hq1
      set Z := (∫ x, (max (f x - μ₀) 0) ^ q ∂P) ^ (1 / q)
      have hZ0 : 0 ≤ Z :=
        Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _) _
      have hstep : Z ≤ C_A * Real.sqrt (q ^ (k + 1) * μ') * Real.sqrt (μ₀ + Z) := by
        have h1 : Real.sqrt (((k + 1 : ℕ) : ℝ) * (∫ x, (f x) ^ q ∂P) ^ (1 / q)) ≤
            Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (μ₀ + Z) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLnorm) (Real.sqrt_nonneg _)
        have h2 : Real.sqrt ((∫ x, (M x) ^ q ∂P) ^ (1 / q)) ≤ Real.sqrt (K * q ^ k * μ') :=
          Real.sqrt_le_sqrt hMq_bound
        have hA : Real.sqrt (2 * bblmKappa * q) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (K * q ^ k * μ')) =
            C_A * Real.sqrt (q ^ (k + 1) * μ') := by
          have hκ := bblmKappa_pos
          have hK0 : 0 ≤ K := by positivity
          dsimp [C_A]
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
            ← Real.sqrt_mul (by positivity)]
          congr 1; rw [pow_succ']; ring
        calc Z ≤ Real.sqrt (2 * bblmKappa * q) *
                (Real.sqrt (((k + 1 : ℕ) : ℝ) * (∫ x, (f x) ^ q ∂P) ^ (1 / q)) *
                  Real.sqrt ((∫ x, (M x) ^ q ∂P) ^ (1 / q))) := hpos_mom
          _ ≤ Real.sqrt (2 * bblmKappa * q) *
                ((Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (μ₀ + Z)) *
                  Real.sqrt (K * q ^ k * μ')) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity))
                (Real.sqrt_nonneg _)
          _ = (Real.sqrt (2 * bblmKappa * q) *
                (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (K * q ^ k * μ'))) *
                Real.sqrt (μ₀ + Z) := by ring
          _ = C_A * Real.sqrt (q ^ (k + 1) * μ') * Real.sqrt (μ₀ + Z) := by rw [hA]
      have hpos_res := (hypergraphPoly_posPart_selfBound hZ0 (by positivity) hμ0_nn hμ'_nn
        (hypergraphPolyPartialExp_le_maxPolyExp p ∅ hw) (maxDerivExp_le_maxPolyExp p hw)
        (one_le_pow₀ hq1) hstep).trans (by gcongr)
      -- Lower tail `‖(μ₀ - f)_+‖_q`
      let H' := derivHypergraph H
      let w' := derivWeights (V := V) w p
      let g : (V → ℕ) → ℝ := fun x ↦ hypergraphPoly H' w' (fun v ↦ (x v : ℝ))
      have hw' : ∀ ve ∈ H'.edges, 0 ≤ w' ve := fun ve hve ↦
        mul_nonneg (unitInterval.nonneg p)
          (hw ve.2 (MultiHypergraph.mem_flags_iff.mp (derivHypergraph_edges H ▸ hve)).1)
      have hk' : ∀ ve ∈ H'.edges, #(H'.inc ve) ≤ k := fun ve hve ↦ by
        have hve' := MultiHypergraph.mem_flags_iff.mp (derivHypergraph_edges H ▸ hve)
        have hinc_eq : H'.inc ve = H.inc ve.2 \ {ve.1} := by
          rw [derivHypergraph_inc, ite_eq_left hve'.2]
        rw [hinc_eq, ← Finset.erase_eq, Finset.card_erase_of_mem hve'.2]
        have := hk ve.2 hve'.1; omega
      have hgm : Measurable g := by
        simpa only [hypergraphPolyPartial_empty] using measurable_hypergraphPolyPartial H' w' ∅
      have hg0 : ∀ x, 0 ≤ g x := fun x ↦ hypergraphPoly_nonneg hw' fun _ ↦ Nat.cast_nonneg _
      have hCg : ∀ x : V → ℕ, (∀ v, x v = 0 ∨ x v = 1) → |g x| ≤ ∑ ve ∈ H'.edges, w' ve :=
        fun x hx ↦ by rw [abs_of_nonneg (hg0 x)]; exact hypergraphPoly_le_sum_weights hw' hx
      have hih_g := (hCk H' w' hw' hk' p (hq_ih H' le_rfl)).1
      have hsqrt_g : Real.sqrt (maxPolyExp H' w' p * maxDerivExp H' w' p) ≤
          ((k + 1 : ℕ) : ℝ) * Real.sqrt (μ * μ') := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg (k + 1)), ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        calc maxPolyExp H' w' p * maxDerivExp H' w' p
            ≤ (((k + 1 : ℕ) : ℝ) * μ) * (((k + 1 : ℕ) : ℝ) * μ') :=
              mul_le_mul (maxPolyExp_derivHypergraph_le hw hk p)
                (maxDerivExp_derivHypergraph_le hw hk p) (maxDerivExp_nonneg p hw') (by positivity)
          _ = ((k + 1 : ℕ) : ℝ) ^ 2 * (μ * μ') := by ring
      have hE_g_le : hypergraphPolyPartialExp H' w' p ∅ ≤ ((k + 1 : ℕ) : ℝ) * μ :=
        (hypergraphPolyPartialExp_derivHypergraph_le hw hk p ∅).trans
          (mul_le_mul_of_nonneg_left (hypergraphPolyPartialExp_le_maxPolyExp p ∅ hw)
            (Nat.cast_nonneg _))
      have hsqrt_mu : Real.sqrt (μ * μ') ≤ μ := by
        calc Real.sqrt (μ * μ') ≤ Real.sqrt (μ ^ 2) :=
            Real.sqrt_le_sqrt (by
              rw [sq]; exact mul_le_mul_of_nonneg_left (maxDerivExp_le_maxPolyExp p hw) hμ_nn)
          _ = μ := Real.sqrt_sq hμ_nn
      have hpow_k_ge1 : 1 ≤ q ^ k := one_le_pow₀ hq1
      have hg_Lq : (∫ x, (g x) ^ q ∂P) ^ (1 / q) ≤ ((k + 1 : ℕ) : ℝ) * (1 + Ck) * q ^ k * μ :=
        calc (∫ x, (g x) ^ q ∂P) ^ (1 / q)
            ≤ hypergraphPolyPartialExp H' w' p ∅ +
                (∫ x, (max (g x - hypergraphPolyPartialExp H' w' p ∅) 0) ^ q ∂P) ^ (1 / q) :=
              hypergraphPoly_L_norm_le_mean_plus_posPart H' w' p hw' hq1
          _ ≤ ((k + 1 : ℕ) : ℝ) * μ +
                Ck * q ^ k * (((k + 1 : ℕ) : ℝ) * Real.sqrt (μ * μ')) :=
              add_le_add hE_g_le (hih_g.trans (mul_le_mul_of_nonneg_left hsqrt_g (by positivity)))
          _ ≤ ((k + 1 : ℕ) : ℝ) * q ^ k * μ + Ck * q ^ k * (((k + 1 : ℕ) : ℝ) * μ) := by
              gcongr; nlinarith
          _ = ((k + 1 : ℕ) : ℝ) * (1 + Ck) * q ^ k * μ := by ring
      have hneg_mom := posPart_moment_le_of_vplus_le p hq2 hfm.neg hgm hMm hg0 hM0
        (fun x hx ↦ by simpa using hCf x hx) hCg hCM
        (fun x hx ↦ efronSteinVPlus_neg_hypergraphPoly_le hw p hx)
      rw [hneg_mean] at hneg_mom
      have hpos_eq : (fun x ↦ (max ((-f) x - -μ₀) 0) ^ q) = fun x ↦ (max (μ₀ - f x) 0) ^ q := by
        ext x; dsimp; rw [sub_neg_eq_add, neg_add_eq_sub]
      change _ ≤ _ at hneg_mom
      rw [hpos_eq] at hneg_mom
      have hsqrt_qq : Real.sqrt (q * q ^ k * q ^ k) ≤ q ^ (k + 1) := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        calc q * q ^ k * q ^ k = q ^ (2 * k + 1) := by ring
          _ ≤ q ^ (2 * k + 2) := pow_le_pow_right₀ hq1 (by omega)
          _ = (q ^ (k + 1)) ^ 2 := by ring
      have hneg_res : (∫ x, (max (μ₀ - f x) 0) ^ q ∂P) ^ (1 / q) ≤
          max C_plus C_minus * q ^ (k + 1) * Real.sqrt (μ * μ') := by
        calc (∫ x, (max (μ₀ - f x) 0) ^ q ∂P) ^ (1 / q)
            ≤ Real.sqrt (2 * bblmKappa * q) *
                (Real.sqrt ((∫ x, (g x) ^ q ∂P) ^ (1 / q)) *
                  Real.sqrt ((∫ x, (M x) ^ q ∂P) ^ (1 / q))) := hneg_mom
          _ ≤ Real.sqrt (2 * bblmKappa * q) *
                (Real.sqrt (((k + 1 : ℕ) : ℝ) * (1 + Ck) * q ^ k * μ) *
                  Real.sqrt (K * q ^ k * μ')) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hg_Lq)
                (Real.sqrt_le_sqrt hMq_bound) (Real.sqrt_nonneg _) (by positivity))
                (Real.sqrt_nonneg _)
          _ = C_minus * Real.sqrt (q * q ^ k * q ^ k) * Real.sqrt (μ * μ') := by
              have hκ := bblmKappa_pos
              have hK0 : 0 ≤ K := by positivity
              dsimp [C_minus]
              rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
                ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
              congr 1; ring
          _ ≤ C_minus * q ^ (k + 1) * Real.sqrt (μ * μ') := by gcongr
          _ ≤ max C_plus C_minus * q ^ (k + 1) * Real.sqrt (μ * μ') := by
              gcongr; exact le_max_right _ _
      exact ⟨hpos_res.trans (by gcongr; exact le_max_left _ _), hneg_res⟩

/-- **`L^q` moment bounds for multilinear hypergraph polynomials**: for every `k : ℕ`, there exists
`C > 0` depending only on `k` such that for any multi-hypergraph `H` of edge size at most `k` with
nonnegative weights `w` and any `q ≥ max 2 (log #V(H))` (`q ≥ 2` when `k ≤ 1`), both
`‖(f(X) - E[f(X)])_+‖_q` and `‖(E[f(X)] - f(X))_+‖_q` are bounded by `C * q ^ k * √(μ * μ')`. -/
theorem hypergraphPoly_moment_bound :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type*} [Fintype V] [DecidableEq V]
      (H : MultiHypergraph V E) (w : E → ℝ),
      (∀ e ∈ H.edges, 0 ≤ w e) → (∀ e ∈ H.edges, #(H.inc e) ≤ k) →
      ∀ (p : unitInterval) {q : ℝ},
      (if k ≤ 1 then (2 : ℝ) else max 2 (Real.log #H.verts)) ≤ q →
      (∫ x : V → ℕ, (max (hypergraphPoly H w (fun v ↦ (x v : ℝ)) -
          hypergraphPolyPartialExp H w p ∅) 0) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
        C * q ^ k * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ∧
      (∫ x : V → ℕ, (max (hypergraphPolyPartialExp H w p ∅ -
          hypergraphPoly H w (fun v ↦ (x v : ℝ))) 0) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))) ^ (1 / q) ≤
        C * q ^ k * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) := by
  intro k
  obtain ⟨C, hC, hspec⟩ := hypergraphPoly_moment_bound_type k
  refine ⟨C, hC, fun {V E} _ _ H w hw hk p {q} hq ↦ ?_⟩
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eE : H.edges ≃ Fin #H.edges := H.edges.equivFin
  let H₀ : MultiHypergraph (Fin (Fintype.card V)) (Fin #H.edges) :=
    { verts := H.verts.map eV.toEmbedding
      edges := Finset.univ
      inc := fun i ↦ (H.inc (eE.symm i).val).map eV.toEmbedding
      inc_subset_verts := fun i _ ↦
        Finset.map_subset_map.mpr (H.inc_subset_verts (eE.symm i).property)
      inc_eq_empty_of_notMem := fun _ h ↦ absurd (Finset.mem_univ _) h }
  let w₀ : Fin #H.edges → ℝ := fun i ↦ w (eE.symm i).val
  have hw₀ : ∀ i ∈ H₀.edges, 0 ≤ w₀ i := fun i _ ↦ hw _ (eE.symm i).property
  have hk₀ : ∀ i ∈ H₀.edges, #(H₀.inc i) ≤ k := fun i _ ↦ by
    change #((H.inc (eE.symm i).val).map eV.toEmbedding) ≤ k
    rw [Finset.card_map]; exact hk _ (eE.symm i).property
  have hverts_card : #H₀.verts = #H.verts := Finset.card_map _
  have hq₀ : (if k ≤ 1 then (2 : ℝ) else max 2 (Real.log #H₀.verts)) ≤ q := by rwa [hverts_card]
  have hpart_map : ∀ A : Finset V,
      hypergraphPolyPartialExp H w p A =
        hypergraphPolyPartialExp H₀ w₀ p (A.map eV.toEmbedding) := fun A ↦ by
    rw [hypergraphPolyPartialExp_def, hypergraphPolyPartialExp_def,
      Finset.sum_filter, ← Finset.sum_coe_sort H.edges, Finset.sum_filter, ← Equiv.sum_comp eE.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub_iff : A ⊆ H.inc (eE.symm i).val ↔ A.map eV.toEmbedding ⊆ H₀.inc i :=
      Finset.map_subset_map.symm
    have hsdiff : H₀.inc i \ A.map eV.toEmbedding =
        (H.inc (eE.symm i).val \ A).map eV.toEmbedding := by
      ext u; simp only [H₀, Finset.mem_sdiff, Finset.mem_map]
      constructor
      · rintro ⟨⟨v, hv, hvu⟩, hnu⟩
        exact ⟨v, ⟨hv, fun hvA ↦ hnu ⟨v, hvA, hvu⟩⟩, hvu⟩
      · rintro ⟨v, ⟨hv, hvA⟩, hvu⟩
        refine ⟨⟨v, hv, hvu⟩, fun ⟨v', hv', hv'u⟩ ↦ ?_⟩
        exact hvA ((eV.injective (by simpa using hvu.trans hv'u.symm)) ▸ hv')
    have hcard_eq : #(H.inc (eE.symm i).val \ A) = #(H₀.inc i \ A.map eV.toEmbedding) := by
      rw [hsdiff, Finset.card_map]
    by_cases hsub : A ⊆ H.inc (eE.symm i).val
    · rw [ite_eq_left hsub, ite_eq_left (hsub_iff.mp hsub), hcard_eq]
    · rw [ite_eq_right hsub, ite_eq_right (fun h ↦ hsub (hsub_iff.mpr h))]
  have hpart_map_symm : ∀ B : Finset (Fin (Fintype.card V)),
      hypergraphPolyPartialExp H₀ w₀ p B =
        hypergraphPolyPartialExp H w p (B.map eV.symm.toEmbedding) := fun B ↦ by
    have hB : (B.map eV.symm.toEmbedding).map eV.toEmbedding = B := by ext u; simp
    rw [hpart_map (B.map eV.symm.toEmbedding), hB]
  have hmax_part : ∀ i : ℕ, maxPartialExp H w p i = maxPartialExp H₀ w₀ p i := fun i ↦ by
    rw [maxPartialExp_def, maxPartialExp_def]
    by_cases hne : (H.verts.powersetCard i).Nonempty
    · have hi : i ≤ #H.verts := Finset.powersetCard_nonempty.mp hne
      have hne₀ : (H₀.verts.powersetCard i).Nonempty :=
        Finset.powersetCard_nonempty.mpr (hverts_card ▸ hi)
      rw [dite_eq_left hne, dite_eq_left hne₀]
      refine le_antisymm (Finset.sup'_le _ _ fun A hA ↦ ?_) (Finset.sup'_le _ _ fun B hB ↦ ?_)
      · rcases Finset.mem_powersetCard.mp hA with ⟨hAV, hAc⟩
        rw [hpart_map A]
        exact Finset.le_sup' _ (Finset.mem_powersetCard.mpr
          ⟨Finset.map_subset_map.mpr hAV, by rw [Finset.card_map, hAc]⟩)
      · rcases Finset.mem_powersetCard.mp hB with ⟨hBV, hBc⟩
        rw [hpart_map_symm B]
        have hsubV : B.map eV.symm.toEmbedding ⊆ H.verts := fun v hv ↦ by
          rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
          rcases Finset.mem_map.mp (hBV hu) with ⟨v', hv', heq⟩
          have hveq : eV.symm (eV v') = eV.symm u := congrArg eV.symm (by simpa using heq)
          rw [eV.symm_apply_apply] at hveq
          exact hveq ▸ hv'
        exact Finset.le_sup' _ (Finset.mem_powersetCard.mpr ⟨hsubV, by rw [Finset.card_map, hBc]⟩)
    · have hi : #H.verts < i := by rw [Finset.powersetCard_nonempty] at hne; omega
      have hne₀ : ¬ (H₀.verts.powersetCard i).Nonempty := by
        rw [Finset.powersetCard_nonempty]; omega
      rw [dite_eq_right fun h ↦ absurd h hne, dite_eq_right fun h ↦ absurd h hne₀]
  have hμ_eq : maxPolyExp H w p = maxPolyExp H₀ w₀ p := by
    rw [maxPolyExp_def, maxPolyExp_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) (Finset.sup'_le _ _ fun i hi ↦ ?_)
    · rw [hmax_part i]
      exact Finset.le_sup' _ (by rw [Finset.mem_range, hverts_card]; exact Finset.mem_range.mp hi)
    · rw [← hmax_part i]
      exact Finset.le_sup' _ (by rw [Finset.mem_range, ← hverts_card]; exact Finset.mem_range.mp hi)
  have hμ'_eq : maxDerivExp H w p = maxDerivExp H₀ w₀ p := by
    rw [maxDerivExp_def, maxDerivExp_def, hverts_card]
    split_ifs with h1
    · refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) (Finset.sup'_le _ _ fun i hi ↦ ?_)
      · rw [hmax_part i]; exact Finset.le_sup' _ hi
      · rw [← hmax_part i]; exact Finset.le_sup' _ hi
    · rfl
  have hμ0_eq : hypergraphPolyPartialExp H w p ∅ = hypergraphPolyPartialExp H₀ w₀ p ∅ := by
    simpa using hpart_map ∅
  let Φ : (Fin (Fintype.card V) → ℕ) ≃ᵐ (V → ℕ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℕ) eV.symm
  have hmp : MeasurePreserving Φ
      (Measure.pi fun _ : Fin (Fintype.card V) ↦ Ber((1 : ℕ), 0, p))
      (Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p)) :=
    measurePreserving_piCongrLeft (fun _ : V ↦ Ber((1 : ℕ), 0, p)) eV.symm
  have hpoly_map : ∀ y : Fin (Fintype.card V) → ℕ,
      hypergraphPoly H w (fun v ↦ (Φ y v : ℝ)) = hypergraphPoly H₀ w₀ (fun i ↦ (y i : ℝ)) :=
    fun y ↦ by
    rw [hypergraphPoly_def, hypergraphPoly_def, ← Finset.sum_coe_sort H.edges,
      ← Equiv.sum_comp eE.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    change _ = ∏ j ∈ (H.inc (eE.symm i).val).map eV.toEmbedding, (y j : ℝ)
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hint_eq1 :
      ∫ x : V → ℕ, (max (hypergraphPoly H w (fun v ↦ (x v : ℝ)) -
          hypergraphPolyPartialExp H w p ∅) 0) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) =
      ∫ y : Fin (Fintype.card V) → ℕ, (max (hypergraphPoly H₀ w₀ (fun i ↦ (y i : ℝ)) -
          hypergraphPolyPartialExp H₀ w₀ p ∅) 0) ^ q
        ∂Measure.pi (fun _ : Fin (Fintype.card V) ↦ Ber((1 : ℕ), 0, p)) := by
    rw [← hmp.integral_comp']
    simp_rw [hpoly_map, hμ0_eq]
  have hint_eq2 :
      ∫ x : V → ℕ, (max (hypergraphPolyPartialExp H w p ∅ -
          hypergraphPoly H w (fun v ↦ (x v : ℝ))) 0) ^ q
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) =
      ∫ y : Fin (Fintype.card V) → ℕ, (max (hypergraphPolyPartialExp H₀ w₀ p ∅ -
          hypergraphPoly H₀ w₀ (fun i ↦ (y i : ℝ))) 0) ^ q
        ∂Measure.pi (fun _ : Fin (Fintype.card V) ↦ Ber((1 : ℕ), 0, p)) := by
    rw [← hmp.integral_comp']
    simp_rw [hpoly_map, hμ0_eq]
  rw [hint_eq1, hint_eq2, hμ_eq, hμ'_eq]
  exact hspec H₀ w₀ hw₀ hk₀ p hq₀

/-- **Schudy--Sviridenko / Kim--Vu hypergraph polynomial concentration**: for every `k : ℕ`, there
exist constants `C, C' > 0` depending only on `k` such that for any multi-hypergraph `H` of edge
size at most `k` with nonnegative edge weights `w`, any `p : unitInterval`, and any `lam > 1`,
`P(|f(X) - E[f(X)]| > C * lam ^ k * √(μ * μ')) ≤ C' * exp (-lam + (k - 1) * log #V(H))`. -/
theorem hypergraphPoly_kimVu_concentration :
    ∀ k : ℕ, ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ {V E : Type*} [Fintype V] [DecidableEq V]
        (H : MultiHypergraph V E) (w : E → ℝ),
        (∀ e ∈ H.edges, 0 ≤ w e) → (∀ e ∈ H.edges, #(H.inc e) ≤ k) →
        ∀ (p : unitInterval) {lam : ℝ}, 1 < lam →
        (Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p)).real
          {x | C * lam ^ k * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) <
            |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅|} ≤
          C' * Real.exp (-lam + ((k : ℝ) - 1) * Real.log #(H.verts)) := by
  intro k
  obtain ⟨Ck, hCk, hmom⟩ := hypergraphPoly_moment_bound k
  refine ⟨Real.exp 1 * Ck, 2 * Real.exp 2, mul_pos (Real.exp_pos 1) hCk,
    mul_pos two_pos (Real.exp_pos 2), ?_⟩
  intro V E _ _ H w hw hk p lam hlam
  let P := Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))
  let f : (V → ℕ) → ℝ := fun x ↦ hypergraphPoly H w (fun v ↦ (x v : ℝ))
  let μ₀ : ℝ := hypergraphPolyPartialExp H w p ∅
  let μ : ℝ := maxPolyExp H w p
  let μ' : ℝ := maxDerivExp H w p
  by_cases hk0 : k = 0
  · subst hk0
    have heq : ∀ x : V → ℕ, f x = μ₀ := fun x ↦ by
      dsimp [f, μ₀]
      rw [hypergraphPoly_def, hypergraphPolyPartialExp_def, Finset.filter_true_of_mem]
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk e he))]
      · intro _ _; exact Finset.empty_subset _
    have hempty : {x : V → ℕ | Real.exp 1 * Ck * lam ^ 0 * Real.sqrt (μ * μ') < |f x - μ₀|} =
        ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, heq x, sub_self,
        abs_zero]
      exact mul_nonneg (mul_nonneg (mul_pos (Real.exp_pos 1) hCk).le (by positivity))
        (Real.sqrt_nonneg _)
    rw [hempty, measureReal_empty]
    exact mul_nonneg (by positivity) (Real.exp_pos _).le
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hlog_nn : 0 ≤ ((k : ℝ) - 1) * Real.log #H.verts := by
      have hk1r : 0 ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
      have hl : 0 ≤ Real.log #H.verts := by
        rcases Nat.eq_zero_or_pos #H.verts with h0 | hpos
        · simp [h0]
        · exact Real.log_nonneg (by exact_mod_cast hpos)
      exact mul_nonneg hk1r hl
    by_cases hlam_thr : lam < if k ≤ 1 then (2 : ℝ) else max 2 (Real.log #H.verts)
    · refine measureReal_le_one.trans ?_
      by_cases hlam2 : lam < 2
      · have hexp_ge : Real.exp (-2) ≤ Real.exp (-lam + ((k : ℝ) - 1) * Real.log #H.verts) :=
          Real.exp_le_exp.mpr (by linarith)
        calc (1 : ℝ) ≤ 2 := by norm_num
          _ = 2 * Real.exp 2 * Real.exp (-2) := by rw [Real.exp_neg]; field_simp
          _ ≤ 2 * Real.exp 2 * Real.exp (-lam + ((k : ℝ) - 1) * Real.log #H.verts) :=
              mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      · have hnot1 : ¬ (k ≤ 1) := fun h ↦ by rw [ite_eq_left h] at hlam_thr; exact hlam2 hlam_thr
        have hk2 : 2 ≤ k := Nat.lt_of_not_ge hnot1
        rw [ite_eq_right hnot1] at hlam_thr
        have hlam_log : lam < Real.log #H.verts :=
          (lt_max_iff.mp hlam_thr).resolve_left hlam2
        have hlog_le : Real.log #H.verts ≤ ((k : ℝ) - 1) * Real.log #H.verts := by
          have hk1r : 1 ≤ (k : ℝ) - 1 := by
            have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
            linarith
          exact le_mul_of_one_le_left (by linarith) hk1r
        have hexp_ge : 1 ≤ Real.exp (-lam + ((k : ℝ) - 1) * Real.log #H.verts) :=
          Real.one_le_exp (by linarith)
        have h2exp : (1 : ℝ) ≤ 2 * Real.exp 2 := by
          have := Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num); linarith
        calc (1 : ℝ) ≤ 2 * Real.exp 2 * 1 := by linarith
          _ ≤ 2 * Real.exp 2 * Real.exp (-lam + ((k : ℝ) - 1) * Real.log #H.verts) :=
              mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    · push Not at hlam_thr
      obtain ⟨hpos_mom, hneg_mom⟩ := hmom H w hw hk p hlam_thr
      have hlam0 : 0 < lam := by linarith
      have hfm : Measurable f := by
        simpa only [hypergraphPolyPartial_empty] using measurable_hypergraphPolyPartial H w ∅
      have hμ0_nn : 0 ≤ μ₀ := hypergraphPolyPartialExp_nonneg p ∅ hw
      have hYb_p : ∀ x : V → ℕ, (∀ v, x v = 0 ∨ x v = 1) →
          max (f x - μ₀) 0 ≤ ∑ e ∈ H.edges, w e + μ₀ := fun x hx ↦
        max_le (by linarith [hypergraphPoly_le_sum_weights hw hx])
          (add_nonneg (Finset.sum_nonneg hw) hμ0_nn)
      have hYb_n : ∀ x : V → ℕ, (∀ v, x v = 0 ∨ x v = 1) →
          max (μ₀ - f x) 0 ≤ ∑ e ∈ H.edges, w e + μ₀ := fun x _ ↦ by
        have hf0 : 0 ≤ f x := hypergraphPoly_nonneg hw (fun v ↦ Nat.cast_nonneg (x v))
        exact max_le (by linarith [Finset.sum_nonneg hw]) (add_nonneg (Finset.sum_nonneg hw) hμ0_nn)
      by_cases hs : Real.sqrt (μ * μ') = 0
      · have hzero_ae : ∀ {Y : (V → ℕ) → ℝ}, Measurable Y → (∀ x, 0 ≤ Y x) →
            (∀ x, (∀ v, x v = 0 ∨ x v = 1) → Y x ≤ ∑ e ∈ H.edges, w e + μ₀) →
            (∫ x, (Y x) ^ lam ∂P) ^ (1 / lam) ≤ 0 → ∀ᵐ x ∂P, Y x = 0 := by
          intro Y hYm hY0 hYb hmomY
          have hInt : Integrable (fun x ↦ (Y x) ^ lam) P := by
            refine Integrable.of_bound (hYm.pow_const lam).aestronglyMeasurable
              ((∑ e ∈ H.edges, w e + μ₀) ^ lam) ?_
            filter_upwards [ae_zero_or_one_berPi (V := V) p] with x hx
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hY0 x) _)]
            exact Real.rpow_le_rpow (hY0 x) (hYb x hx) hlam0.le
          have hint0 : ∫ x, (Y x) ^ lam ∂P = 0 := by
            by_contra hne
            have hpos_i : 0 < ∫ x, (Y x) ^ lam ∂P :=
              lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (hY0 _) _) (Ne.symm hne)
            have hpos_r : 0 < (∫ x, (Y x) ^ lam ∂P) ^ (1 / lam) := Real.rpow_pos_of_pos hpos_i _
            linarith
          have hae := (integral_eq_zero_iff_of_nonneg_ae
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (hY0 _) _) hInt).mp hint0
          filter_upwards [hae] with x hx
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hY0 x) (Ne.symm hne)) lam).ne' hx
        have hp_le0 : (∫ x, (max (f x - μ₀) 0) ^ lam ∂P) ^ (1 / lam) ≤ 0 := by
          simpa [f, μ₀, μ, μ', P, hs] using hpos_mom
        have hn_le0 : (∫ x, (max (μ₀ - f x) 0) ^ lam ∂P) ^ (1 / lam) ≤ 0 := by
          simpa [f, μ₀, μ, μ', P, hs] using hneg_mom
        have hae_p := hzero_ae ((hfm.sub measurable_const).max measurable_const)
          (fun _ ↦ le_max_right _ _) hYb_p hp_le0
        have hae_n := hzero_ae ((measurable_const.sub hfm).max measurable_const)
          (fun _ ↦ le_max_right _ _) hYb_n hn_le0
        have hnull : P {x | Real.exp 1 * Ck * lam ^ k * Real.sqrt (μ * μ') < |f x - μ₀|} = 0 := by
          rw [hs, mul_zero]
          refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 (hae_p.and hae_n))
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rintro ⟨hp, hn⟩
          have h1 : f x - μ₀ ≤ 0 := (le_max_left (f x - μ₀) 0).trans_eq hp
          have h2 : μ₀ - f x ≤ 0 := (le_max_left (μ₀ - f x) 0).trans_eq hn
          rw [show f x - μ₀ = 0 by linarith, abs_zero] at hx
          exact lt_irrefl _ hx
        rw [measureReal_def, hnull, ENNReal.toReal_zero]
        exact mul_nonneg (by positivity) (Real.exp_pos _).le
      · have hs_pos : 0 < Real.sqrt (μ * μ') :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
        let T : ℝ := Real.exp 1 * Ck * lam ^ k * Real.sqrt (μ * μ')
        have hT_pos : 0 < T := by positivity
        have htail : ∀ {Y : (V → ℕ) → ℝ}, Measurable Y → (∀ x, 0 ≤ Y x) →
            (∀ x, (∀ v, x v = 0 ∨ x v = 1) → Y x ≤ ∑ e ∈ H.edges, w e + μ₀) →
            (∫ x, (Y x) ^ lam ∂P) ^ (1 / lam) ≤ Ck * lam ^ k * Real.sqrt (μ * μ') →
            P.real {x | T ≤ Y x} ≤ Real.exp (-lam) := fun {Y} hYm hY0 hYb hmomY ↦ by
          have hInt : Integrable (fun x ↦ (Y x) ^ lam) P := by
            refine Integrable.of_bound (hYm.pow_const lam).aestronglyMeasurable
              ((∑ e ∈ H.edges, w e + μ₀) ^ lam) ?_
            filter_upwards [ae_zero_or_one_berPi (V := V) p] with x hx
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hY0 x) _)]
            exact Real.rpow_le_rpow (hY0 x) (hYb x hx) hlam0.le
          have hmarkov := mul_meas_ge_le_integral_of_nonneg
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (hY0 _) _) hInt (T ^ lam)
          have hset : {x | T ≤ Y x} ⊆ {x | T ^ lam ≤ (Y x) ^ lam} := fun x hx ↦
            Real.rpow_le_rpow hT_pos.le hx hlam0.le
          have hmeas_le : T ^ lam * P.real {x | T ≤ Y x} ≤ ∫ x, (Y x) ^ lam ∂P :=
            (mul_le_mul_of_nonneg_left (measureReal_mono hset) (Real.rpow_nonneg hT_pos.le _)).trans
              hmarkov
          have hInt_le : ∫ x, (Y x) ^ lam ∂P ≤ (Ck * lam ^ k * Real.sqrt (μ * μ')) ^ lam := by
            have hnn : 0 ≤ ∫ x, (Y x) ^ lam ∂P :=
              integral_nonneg fun _ ↦ Real.rpow_nonneg (hY0 _) _
            calc ∫ x, (Y x) ^ lam ∂P
                = ((∫ x, (Y x) ^ lam ∂P) ^ (1 / lam)) ^ lam := by
                  rw [← Real.rpow_mul hnn, one_div_mul_cancel hlam0.ne', Real.rpow_one]
              _ ≤ (Ck * lam ^ k * Real.sqrt (μ * μ')) ^ lam :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hmomY hlam0.le
          have hTpow : 0 < T ^ lam := Real.rpow_pos_of_pos hT_pos _
          rw [← le_div_iff₀' hTpow] at hmeas_le
          refine hmeas_le.trans ((div_le_div_of_nonneg_right hInt_le hTpow.le).trans ?_)
          rw [← Real.div_rpow (by positivity) hT_pos.le]
          have hrat : Ck * lam ^ k * Real.sqrt (μ * μ') / T = Real.exp (-1) := by
            dsimp [T]; rw [Real.exp_neg]; field_simp [hCk.ne', hlam0.ne', hs_pos.ne']
          rw [hrat, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
          exact le_of_eq (congrArg Real.exp (by ring))
        have htp : P.real {x | T ≤ max (f x - μ₀) 0} ≤ Real.exp (-lam) :=
          htail ((hfm.sub measurable_const).max measurable_const) (fun _ ↦ le_max_right _ _)
            hYb_p hpos_mom
        have htn : P.real {x | T ≤ max (μ₀ - f x) 0} ≤ Real.exp (-lam) :=
          htail ((measurable_const.sub hfm).max measurable_const) (fun _ ↦ le_max_right _ _)
            hYb_n hneg_mom
        have hunion : {x : V → ℕ | T < |f x - μ₀|} ⊆
            {x | T ≤ max (f x - μ₀) 0} ∪ {x | T ≤ max (μ₀ - f x) 0} := fun x hx ↦ by
          simp only [Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
          rcases le_or_gt 0 (f x - μ₀) with hge | hlt
          · left; rw [abs_of_nonneg hge] at hx; exact hx.le.trans (le_max_left _ _)
          · right; rw [abs_of_neg hlt, neg_sub] at hx; exact hx.le.trans (le_max_left _ _)
        have hcomb : P.real {x : V → ℕ | T < |f x - μ₀|} ≤ 2 * Real.exp (-lam) :=
          (measureReal_mono hunion).trans ((measureReal_union_le _ _).trans (by linarith))
        have hexp_le : Real.exp (-lam) ≤ Real.exp (-lam + ((k : ℝ) - 1) * Real.log #H.verts) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2exp : (2 : ℝ) ≤ 2 * Real.exp 2 := by
          have := Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num); linarith
        exact hcomb.trans (mul_le_mul h2exp hexp_le (Real.exp_pos _).le (by positivity))

end MomentAndKimVu


end ProbabilityTheory
