module

public import PaperLib.Analysis.Pseudodifferential.UniformSharpBounds
public import PaperLib.Analysis.Pseudodifferential.UniformAdjointBounds
public import PaperLib.Analysis.PseudodifferentialHyperbolic.FriedrichsMollifier
public import PaperLib.Analysis.PseudodifferentialHyperbolic.HyperbolicEnergy
public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import PaperLib.Analysis.PseudodifferentialHyperbolic.TimeDependentSymbols
public import PaperLib.Analysis.PseudodifferentialHyperbolic.UniformSharp

import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier

/-!
# Friedrichs Mollifier Symbol and Uniform Commutator Estimates

This module realizes the Friedrichs mollifier `J_ε` (`ε ∈ ℝ`) with Fourier symbol
`(ε² ‖ζ‖² + 1)⁻¹` as a spatially constant uniform order-`0` Kohn–Nirenberg symbol
`mollifierSymbol n ε`, provides the transparent `L²` / `H^s` realizations `symbolMollifierL2`,
`symbolMollifierCLM`, `symbolMollifierLiftCLM`, and `symbolMollifierLift1CLM` together with
uniform `S⁰` seminorm bounds over `ε ∈ [0, 1]`, proves commutation of the isometric Bessel shift
`besselShiftCLM` with `mollifierCLM`, `mollifierLift1CLM`, and `mollifierLiftCLM`, and develops
the Friedrichs commutator `[J_ε, Op(a)]` for first-order scalar uniform symbols
`a ∈ S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ))`.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.PseudodifferentialHyperbolic.mollifierSymbol`,
  `PaperLib.PseudodifferentialHyperbolic.coefficient_mollifierSymbol`,
  `PaperLib.PseudodifferentialHyperbolic.isSpatialConst_mollifierSymbol`,
  `PaperLib.PseudodifferentialHyperbolic.isUniform_mollifierSymbol`,
  `PaperLib.PseudodifferentialHyperbolic.symbolMollifierL2`,
  `PaperLib.PseudodifferentialHyperbolic.symbolMollifierCLM`,
  `PaperLib.PseudodifferentialHyperbolic.symbolMollifierLiftCLM`,
  `PaperLib.PseudodifferentialHyperbolic.symbolMollifierLift1CLM`,
  `PaperLib.PseudodifferentialHyperbolic.toDistr_sobolevMap_mollifierSymbol`,
  `PaperLib.PseudodifferentialHyperbolic.sobolevMap_mollifierSymbol`,
  `PaperLib.PseudodifferentialHyperbolic.exists_uniformSeminorm_mollifierSymbol_le`
* `PaperLib.PseudodifferentialHyperbolic.besselShiftCLM_mollifierCLM`,
  `PaperLib.PseudodifferentialHyperbolic.besselShiftCLM_mollifierLift1CLM`,
  `PaperLib.PseudodifferentialHyperbolic.besselShiftCLM_mollifierLiftCLM`,
  `PaperLib.PseudodifferentialHyperbolic.inclusion_mollifierLift1CLM_comm`
* `PaperLib.PseudodifferentialHyperbolic.mollifierCommSymbol`,
  `PaperLib.PseudodifferentialHyperbolic.mollifierCommSymbol_def`,
  `PaperLib.PseudodifferentialHyperbolic.isUniform_mollifierCommSymbol`,
  `PaperLib.PseudodifferentialHyperbolic.mollifierCommCLM`,
  `PaperLib.PseudodifferentialHyperbolic.mollifierCommCLM_def`,
  `PaperLib.PseudodifferentialHyperbolic.toDistr_mollifierCommCLM`,
  `PaperLib.PseudodifferentialHyperbolic.exists_norm_mollifierCommCLM_le`,
  `PaperLib.PseudodifferentialHyperbolic.uniform_tendsto_mollifierCommCLM_zero_on_Icc`
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform Set TauCeti
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff Topology

namespace PaperLib.PseudodifferentialHyperbolic

open _root_.PseudodifferentialHyperbolic

/-! ### Section 1: Friedrichs mollifier as a uniform `S⁰` symbol -/

section MollifierSymbol

variable {n : ℕ}

/-- Pointwise rescaled Japanese-bracket inequality: for every `c : ℝ`, `k : ℕ`, and `ξ ∈ ℝⁿ`,
`|c|^k (1 + ‖c • ξ‖²)^((-2 - k) / 2) ≤ max 1 (|c|^k) (1 + ‖ξ‖²)^((0 - k) / 2)`. -/
private lemma rescaled_bracket_bound (c : ℝ) (k : ℕ) (ξ : CoordinateSpace n) :
    |c| ^ k * (1 + ‖c • ξ‖ ^ 2) ^ ((-2 - (k : ℝ)) / 2) ≤
      max 1 (|c| ^ k) * (1 + ‖ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) := by
  have h1ξ : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have h1c : (0 : ℝ) < 1 + ‖c • ξ‖ ^ 2 := by positivity
  have hnorm_sq : ‖c • ξ‖ ^ 2 = c ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hdrop : (1 + ‖c • ξ‖ ^ 2) ^ ((-2 - (k : ℝ)) / 2) ≤
      (1 + ‖c • ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖c • ξ‖]) (by linarith)
  rcases le_total |c| 1 with hc | hc
  · have hc2 : c ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg c) hc 2
    have hpow : |c| ^ k * (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) ≤
        (1 + ‖c • ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
      have h1 : (c ^ 2 * (1 + ‖ξ‖ ^ 2)) ^ ((k : ℝ) / 2) ≤
          (1 + ‖c • ξ‖ ^ 2) ^ ((k : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (by rw [hnorm_sq]; nlinarith [sq_nonneg ‖ξ‖])
          (by positivity)
      rw [Real.mul_rpow (sq_nonneg c) h1ξ.le, ← sq_abs c, ← Real.rpow_natCast |c| 2,
        ← Real.rpow_mul (abs_nonneg c),
        show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast] at h1
      exact h1
    have hinv : |c| ^ k * (1 + ‖c • ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) ≤
        (1 + ‖ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) := by
      rw [show (0 - (k : ℝ)) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg h1c.le,
        Real.rpow_neg h1ξ.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos h1c _)]
      have hcancel : (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.rpow_pos_of_pos h1ξ _).ne'
      calc |c| ^ k = (|c| ^ k * (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)) *
              ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2))⁻¹ := by rw [mul_assoc, hcancel, mul_one]
        _ ≤ (1 + ‖c • ξ‖ ^ 2) ^ ((k : ℝ) / 2) *
              ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2))⁻¹ := by gcongr
        _ = _ := mul_comm _ _
    calc |c| ^ k * (1 + ‖c • ξ‖ ^ 2) ^ ((-2 - (k : ℝ)) / 2)
        ≤ |c| ^ k * (1 + ‖c • ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) := by gcongr
      _ ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) := by simpa using hinv
      _ ≤ max 1 (|c| ^ k) * (1 + ‖ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) := by gcongr; exact le_max_left _ _
  · have hc2 : 1 ≤ c ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hc 2
    have hrpow : (1 + ‖c • ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) ≤
        (1 + ‖ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) :=
      Real.rpow_le_rpow_of_nonpos h1ξ (by rw [hnorm_sq]; nlinarith [sq_nonneg ‖ξ‖])
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc |c| ^ k * (1 + ‖c • ξ‖ ^ 2) ^ ((-2 - (k : ℝ)) / 2)
        ≤ |c| ^ k * (1 + ‖c • ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) := by gcongr
      _ ≤ |c| ^ k * (1 + ‖ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) := by gcongr
      _ ≤ max 1 (|c| ^ k) * (1 + ‖ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) := by gcongr; exact le_max_right _ _

/-- Pointwise identification of the mollifier frequency slice with a rescaled order-`(-2)`
Japanese bracket symbol. -/
private lemma mollifierFreq_eq_japaneseBracket (n : ℕ) (ε : ℝ) :
    (fun ξ : CoordinateSpace n ↦
        (((ε ^ 2 * ‖(2 * π)⁻¹ • ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
      (fun η : CoordinateSpace n ↦ (japaneseBracket n ℂ (-2)).coefficient (0, η)) ∘
        ((ε / (2 * π)) • ContinuousLinearMap.id ℝ (CoordinateSpace n)) := by
  funext ξ
  simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    coefficient_japaneseBracket]
  congr 2
  have hexp : (-2 : ℝ) / 2 = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]
  congr 1
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    div_eq_mul_inv, mul_pow]
  ring

/-- The Friedrichs mollifier `J_ε` as a spatially constant uniform order-`0` Kohn–Nirenberg symbol
with angular-frequency coefficient `(ε² ‖(2π)⁻¹ ξ‖² + 1)⁻¹ · id_ℂ`. -/
def mollifierSymbol (n : ℕ) (ε : ℝ) : Symbol n ℂ ℂ 0 :=
  Symbol.ofFrequency
    (fun ξ : CoordinateSpace n ↦
      (((ε ^ 2 * ‖(2 * π)⁻¹ • ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (by
      rw [mollifierFreq_eq_japaneseBracket]
      exact ((japaneseBracket n ℂ (-2)).contDiff_coefficient.comp
        (contDiff_prodMk_right 0)).comp
        ((ε / (2 * π)) • ContinuousLinearMap.id ℝ (CoordinateSpace n)).contDiff)
    (fun k ↦ by
      rw [mollifierFreq_eq_japaneseBracket]
      set h : CoordinateSpace n → ℂ →L[ℂ] ℂ :=
        fun η ↦ (japaneseBracket n ℂ (-2)).coefficient (0, η)
      set L : CoordinateSpace n →L[ℝ] CoordinateSpace n :=
        (ε / (2 * π)) • ContinuousLinearMap.id ℝ (CoordinateSpace n)
      have hh : ContDiff ℝ ∞ h :=
        (japaneseBracket n ℂ (-2)).contDiff_coefficient.comp (contDiff_prodMk_right 0)
      obtain ⟨G, _, hG⟩ :=
        (japaneseBracket n ℂ (-2)).exists_norm_iteratedFDeriv_coordinateDeriv_le
          isCompact_singleton [] k
      have hG_nonneg : 0 ≤ max G 0 := le_max_right _ _
      refine ⟨max G 0 * max 1 (|ε / (2 * π)| ^ k), fun ξ ↦ ?_⟩
      have hL_norm : ‖L‖ ≤ |ε / (2 * π)| := by
        calc ‖L‖ = |ε / (2 * π)| * ‖ContinuousLinearMap.id ℝ (CoordinateSpace n)‖ := by
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |ε / (2 * π)| * 1 := by
              gcongr; exact ContinuousLinearMap.norm_id_le
          _ = |ε / (2 * π)| := mul_one _
      have hcomp := L.norm_iteratedFDeriv_comp_right_le hh ξ (i := k) (by exact_mod_cast le_top)
      have hderiv : ‖iteratedFDeriv ℝ k h (L ξ)‖ ≤
          max G 0 * (1 + ‖(ε / (2 * π)) • ξ‖ ^ 2) ^ ((-2 - (k : ℝ)) / 2) := by
        have h1 := hG 0 rfl (L ξ)
        simp only [coordinateDeriv_nil] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left G 0) (by positivity))
      calc ‖iteratedFDeriv ℝ k (h ∘ L) ξ‖
          ≤ ‖iteratedFDeriv ℝ k h (L ξ)‖ * ‖L‖ ^ k := hcomp
        _ ≤ (max G 0 * (1 + ‖(ε / (2 * π)) • ξ‖ ^ 2) ^ ((-2 - (k : ℝ)) / 2)) *
              |ε / (2 * π)| ^ k := by
            gcongr
        _ = max G 0 * (|ε / (2 * π)| ^ k *
              (1 + ‖(ε / (2 * π)) • ξ‖ ^ 2) ^ ((-2 - (k : ℝ)) / 2)) := by ring
        _ ≤ max G 0 * (max 1 (|ε / (2 * π)| ^ k) *
              (1 + ‖ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2)) :=
            mul_le_mul_of_nonneg_left (rescaled_bracket_bound (ε / (2 * π)) k ξ) hG_nonneg
        _ = max G 0 * max 1 (|ε / (2 * π)| ^ k) *
              (1 + ‖ξ‖ ^ 2) ^ ((0 - (k : ℝ)) / 2) := by ring)

@[simp]
theorem coefficient_mollifierSymbol (n : ℕ) (ε : ℝ) (p : CoordinateSpace n × CoordinateSpace n) :
    (mollifierSymbol n ε).coefficient p =
      (((ε ^ 2 * ‖(2 * π)⁻¹ • p.2‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ :=
  Symbol.coefficient_ofFrequency _ _ p

/-- The Friedrichs mollifier symbol `mollifierSymbol n ε` is spatially constant. -/
theorem isSpatialConst_mollifierSymbol (n : ℕ) (ε : ℝ) : IsSpatialConst (mollifierSymbol n ε) :=
  isSpatialConst_iff.2 fun _ _ ↦ by simp

/-- The Friedrichs mollifier symbol `mollifierSymbol n ε` is uniform of order `0`. -/
theorem isUniform_mollifierSymbol (n : ℕ) (ε : ℝ) : (mollifierSymbol n ε).IsUniform :=
  (isSpatialConst_mollifierSymbol n ε).isUniform

/-- Chain rule for iterated coordinate derivatives under uniform dilation `ξ ↦ c • ξ`. -/
private lemma coordinateDeriv_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : CoordinateSpace n → F} (hf : ContDiff ℝ ∞ f) (c : ℝ) (β : List (Fin n))
    (ξ : CoordinateSpace n) :
    coordinateDeriv β (fun η ↦ f (c • η)) ξ = c ^ β.length • coordinateDeriv β f (c • ξ) := by
  induction β using List.reverseRecOn generalizing f with
  | nil => simp [coordinateDeriv_nil]
  | append_singleton β j ih =>
    have hf1 : ContDiff ℝ ∞ (coordinateDeriv [j] f) := by
      have hcd := hf.fderiv_right (m := ∞) (by simp)
      have hfun : coordinateDeriv [j] f =
          (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ f := by
        funext η
        rw [coordinateDeriv_cons, coordinateDeriv_nil]
        rfl
      rw [hfun]
      exact (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))).contDiff.comp hcd
    have hstep : coordinateDeriv [j] (fun η ↦ f (c • η)) =
        fun η ↦ c • coordinateDeriv [j] f (c • η) := by
      funext η
      rw [coordinateDeriv_cons, coordinateDeriv_nil, coordinateDeriv_cons, coordinateDeriv_nil]
      let L : CoordinateSpace n →L[ℝ] CoordinateSpace n :=
        c • ContinuousLinearMap.id ℝ (CoordinateSpace n)
      have hfd : HasFDerivAt f (fderiv ℝ f (L η)) (L η) :=
        (hf.differentiable (by simp) _).hasFDerivAt
      have hcomp := hfd.comp η L.hasFDerivAt
      rw [show (f ∘ L) = fun ζ ↦ f (c • ζ) from rfl] at hcomp
      rw [hcomp.fderiv]
      simp [L]
    have hsmul : coordinateDeriv β (fun η ↦ c • coordinateDeriv [j] f (c • η)) ξ =
        c • coordinateDeriv β (fun η ↦ coordinateDeriv [j] f (c • η)) ξ := by
      let S : F →L[ℝ] F := c • ContinuousLinearMap.id ℝ F
      have hcd_inner : ContDiff ℝ β.length (fun η ↦ coordinateDeriv [j] f (c • η)) :=
        (hf1.comp (c • ContinuousLinearMap.id ℝ (CoordinateSpace n)).contDiff).of_le
          (by exact_mod_cast le_top)
      simpa [S, Function.comp_def] using S.coordinateDeriv_comp_left β hcd_inner ξ
    rw [coordinateDeriv_append, coordinateDeriv_append, hstep, hsmul, ih hf1,
      smul_smul, List.length_append, List.length_singleton, pow_add, pow_one, mul_comm]

/-- Uniform `S⁰` seminorm bounds for `mollifierSymbol n ε` independent of `ε ∈ [0, 1]`. -/
theorem exists_uniformSeminorm_mollifierSymbol_le (n : ℕ) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      uniformSeminorm α β (mollifierSymbol n ε) ≤ C := by
  by_cases hα : α = []
  · subst hα
    let C : ℝ := uniformSeminorm [] β (japaneseBracket n ℂ (-2))
    have hC0 : 0 ≤ C :=
      uniformSeminorm_nonneg [] β (isUniform_japaneseBracket (n := n) (V := ℂ) (-2))
    refine ⟨C, hC0, fun ε hε ↦ ?_⟩
    have h2π : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    have h2π_pos : (0 : ℝ) < 2 * π := by positivity
    set c : ℝ := ε / (2 * π)
    have hc_nonneg : 0 ≤ c := div_nonneg hε.1 h2π_pos.le
    have hc_le_one : c ≤ 1 := (div_le_one h2π_pos).mpr (hε.2.trans h2π)
    have hc_abs : |c| ≤ 1 := by rwa [abs_of_nonneg hc_nonneg]
    have hmax : max 1 (|c| ^ β.length) = 1 :=
      max_eq_left (pow_le_one₀ (abs_nonneg c) hc_abs)
    refine uniformSeminorm_le_bound [] β (mollifierSymbol n ε) hC0 fun x ξ ↦ ?_
    set h : CoordinateSpace n → ℂ →L[ℂ] ℂ :=
      fun η ↦ (japaneseBracket n ℂ (-2)).coefficient (0, η)
    have hh : ContDiff ℝ ∞ h :=
      (japaneseBracket n ℂ (-2)).contDiff_coefficient.comp (contDiff_prodMk_right 0)
    have hslice : (fun η ↦ (mollifierSymbol n ε).coefficient (x, η)) = fun η ↦ h (c • η) := by
      funext η
      have heq := congrFun (mollifierFreq_eq_japaneseBracket n ε) η
      simpa only [coefficient_mollifierSymbol, Function.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, h, c] using heq
    have hmd : mixedDeriv [] β (mollifierSymbol n ε).coefficient x ξ =
        c ^ β.length • mixedDeriv [] β (japaneseBracket n ℂ (-2)).coefficient 0 (c • ξ) := by
      simp only [mixedDeriv_def, coordinateDeriv_nil, hslice]
      exact coordinateDeriv_comp_smul hh c β ξ
    rw [hmd, norm_smul, Real.norm_eq_abs, abs_pow]
    have hjb := le_uniformSeminorm [] β
      (isUniform_japaneseBracket (n := n) (V := ℂ) (-2)) 0 (c • ξ)
    have hbr := rescaled_bracket_bound c β.length ξ
    rw [hmax, one_mul] at hbr
    calc |c| ^ β.length *
            ‖mixedDeriv [] β (japaneseBracket n ℂ (-2)).coefficient 0 (c • ξ)‖
        ≤ |c| ^ β.length * (C * (1 + ‖c • ξ‖ ^ 2) ^ ((-2 - (β.length : ℝ)) / 2)) := by gcongr
      _ = C * (|c| ^ β.length * (1 + ‖c • ξ‖ ^ 2) ^ ((-2 - (β.length : ℝ)) / 2)) := by ring
      _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((0 - (β.length : ℝ)) / 2) := by gcongr
  · refine ⟨0, le_rfl, fun ε _ ↦ ?_⟩
    rw [(isSpatialConst_mollifierSymbol n ε).uniformSeminorm_eq_zero_of_ne hα β]

private def symbolMollSym (ε : ℝ) (ξ : CoordinateSpace n) : ℂ :=
  (((ε ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ)

private lemma continuous_symbolMollSym (ε : ℝ) : Continuous (symbolMollSym (n := n) ε) :=
  Complex.continuous_ofReal.comp <|
    Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity

private lemma norm_symbolMollSym_le_one (ε : ℝ) (ξ : CoordinateSpace n) :
    ‖symbolMollSym ε ξ‖ ≤ 1 := by
  rw [symbolMollSym, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ε, sq_nonneg ‖ξ‖])

/-- Friedrichs mollifier `J_ε` on `L²(ℝⁿ, ℂ)` with Fourier symbol `(ε² ‖ξ‖² + 1)⁻¹`. -/
def symbolMollifierL2 (ε : ℝ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    TauCeti.scalarMulL2 (symbolMollSym ε) (continuous_symbolMollSym ε)
      ⟨1, norm_symbolMollSym_le_one ε⟩ ∘L
    (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).toLinearIsometry.toContinuousLinearMap

/-- Friedrichs mollifier `J_ε` on `H^s(ℝⁿ, ℂ)` realizing the quantization of
`mollifierSymbol n ε`. -/
def symbolMollifierCLM (s ε : ℝ) :
    H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{s}(CoordinateSpace n, ℂ) :=
  (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ s
      2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    symbolMollifierL2 ε ∘L
    (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ s 2).toLinearIsometry.toContinuousLinearMap

private def symbolMollLiftSym (ε : ℝ) (ξ : CoordinateSpace n) : ℂ :=
  ((((1 + ‖ξ‖ ^ 2) * (ε ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ))

private lemma continuous_symbolMollLiftSym (ε : ℝ) :
    Continuous (symbolMollLiftSym (n := n) ε) :=
  Complex.continuous_ofReal.comp <|
    (by fun_prop : Continuous fun ξ : CoordinateSpace n ↦ 1 + ‖ξ‖ ^ 2).mul
      (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity)

private lemma norm_symbolMollLiftSym_le {ε : ℝ} (hε : 0 < ε) (ξ : CoordinateSpace n) :
    ‖symbolMollLiftSym ε ξ‖ ≤ max 1 (ε ^ 2)⁻¹ := by
  rw [symbolMollLiftSym, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < ε ^ 2 * ‖ξ‖ ^ 2 + 1)]
  have h1 : (1 : ℝ) ≤ max 1 (ε ^ 2)⁻¹ := le_max_left _ _
  have h2 : (ε ^ 2)⁻¹ ≤ max 1 (ε ^ 2)⁻¹ := le_max_right _ _
  have h3 : ‖ξ‖ ^ 2 ≤ max 1 (ε ^ 2)⁻¹ * (ε ^ 2 * ‖ξ‖ ^ 2) := by
    calc ‖ξ‖ ^ 2 = (ε ^ 2)⁻¹ * (ε ^ 2 * ‖ξ‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul]
      _ ≤ max 1 (ε ^ 2)⁻¹ * (ε ^ 2 * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  linarith

/-- Order-`2` smoothing lift `J_ε : H^s(ℝⁿ, ℂ) →L[ℂ] H^{s + 2}(ℝⁿ, ℂ)` for `ε > 0`. -/
def symbolMollifierLiftCLM (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{s + 2}(CoordinateSpace n, ℂ) :=
  (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ (s + 2)
      2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    TauCeti.scalarMulL2 (symbolMollLiftSym ε) (continuous_symbolMollLiftSym ε)
      ⟨max 1 (ε ^ 2)⁻¹, norm_symbolMollLiftSym_le hε⟩ ∘L
    (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).toLinearIsometry.toContinuousLinearMap ∘L
    (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ s 2).toLinearIsometry.toContinuousLinearMap

/-- Order-`1` smoothing lift `J_ε : H^s(ℝⁿ, ℂ) →L[ℂ] H^{s + 1}(ℝⁿ, ℂ)` for `ε > 0`. -/
def symbolMollifierLift1CLM (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{s + 1}(CoordinateSpace n, ℂ) :=
  BesselPotentialSpace.inclusion (show s + 1 ≤ s + 2 by linarith) ∘L symbolMollifierLiftCLM s hε

private lemma scalarMulL2_congr_apply {a b : CoordinateSpace n → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hba : ∃ C, ∀ x, ‖a x‖ ≤ C) (hbb : ∃ C, ∀ x, ‖b x‖ ≤ C) (hab : ∀ x, a x = b x)
    (f : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    TauCeti.scalarMulL2 a ha hba f = TauCeti.scalarMulL2 b hb hbb f := by
  rw [TauCeti.scalarMulL2_eq_iff]
  filter_upwards [TauCeti.coeFn_scalarMulL2 b hb hbb f] with x hx
  rw [hx, hab x]

@[simp]
theorem toLp_symbolMollifierCLM (s ε : ℝ) (u : H^{s}(CoordinateSpace n, ℂ)) :
    (symbolMollifierCLM s ε u).toLp = symbolMollifierL2 ε u.toLp := by
  simp [symbolMollifierCLM]

theorem norm_symbolMollifierL2_le_one (ε : ℝ) : ‖symbolMollifierL2 (n := n) ε‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  simp only [symbolMollifierL2, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map, one_mul]
  have h := (TauCeti.scalarMulL2 (symbolMollSym ε) (continuous_symbolMollSym ε)
    ⟨1, norm_symbolMollSym_le_one ε⟩).le_of_opNorm_le
    (TauCeti.norm_scalarMulL2_le _ _ zero_le_one (norm_symbolMollSym_le_one ε))
    ((Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ) u)
  simpa [LinearIsometryEquiv.norm_map] using h

theorem norm_symbolMollifierCLM_le_one (s ε : ℝ) : ‖symbolMollifierCLM (n := n) s ε‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_symbolMollifierCLM, one_mul,
    ← BesselPotentialSpace.norm_toLp_eq]
  simpa using (symbolMollifierL2 ε).le_of_opNorm_le (norm_symbolMollifierL2_le_one ε) u.toLp

theorem inclusion_symbolMollifierCLM {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (ε : ℝ)
    (u : H^{s₂}(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.inclusion h (symbolMollifierCLM s₂ ε u) =
      symbolMollifierCLM s₁ ε (BesselPotentialSpace.inclusion h u) := by
  apply BesselPotentialSpace.injective_toLp _ _ _ _
  apply (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).injective
  rw [TauCeti.fourier_inclusion_toLp_eq h, toLp_symbolMollifierCLM, toLp_symbolMollifierCLM]
  simp only [symbolMollifierL2, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  rw [TauCeti.fourier_inclusion_toLp_eq h, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply, TauCeti.scalarMulL2_comp, TauCeti.scalarMulL2_comp]
  exact scalarMulL2_congr_apply _ _ _ _ (fun _ ↦ mul_comm _ _) _

theorem inclusion_symbolMollifierLiftCLM (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : H^{s}(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.inclusion (show s ≤ s + 2 by linarith) (symbolMollifierLiftCLM s hε u) =
      symbolMollifierCLM s ε u := by
  apply BesselPotentialSpace.injective_toLp _ _ _ _
  apply (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).injective
  rw [TauCeti.fourier_inclusion_toLp_eq, toLp_symbolMollifierCLM,
    ← BesselPotentialSpace.toLpₗᵢ_apply]
  simp only [symbolMollifierLiftCLM, symbolMollifierL2, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  rw [← ContinuousLinearMap.comp_apply, TauCeti.scalarMulL2_comp,
    BesselPotentialSpace.toLpₗᵢ_apply]
  refine scalarMulL2_congr_apply _ _ _ _ (fun ξ ↦ ?_) _
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  simp only [symbolMollLiftSym, symbolMollSym, show (s - (s + 2)) / 2 = -1 by ring,
    Real.rpow_neg_one, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

theorem inclusion_symbolMollifierLift1CLM (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : H^{s}(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) (symbolMollifierLift1CLM s hε u) =
      symbolMollifierCLM s ε u := by
  have h1 : BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith)
      (symbolMollifierLift1CLM s hε u) =
      BesselPotentialSpace.inclusion (show s ≤ s + 2 by linarith)
        (symbolMollifierLiftCLM s hε u) :=
    BesselPotentialSpace.ext (by simp [symbolMollifierLift1CLM])
  rw [h1, inclusion_symbolMollifierLiftCLM]

theorem norm_sub_symbolMollifierCLM_le_of_inclusion (s ε : ℝ)
    (v : H^{s + 1}(CoordinateSpace n, ℂ)) :
    ‖BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v -
        symbolMollifierCLM s ε (BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v)‖ ≤
      (|ε| / 2) * ‖v‖ := by
  let F := Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ
  rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq (f := v),
    ← F.norm_map, ← F.norm_map v.toLp, ← BesselPotentialSpace.toLpₗᵢ_apply, map_sub, map_sub,
    BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_apply, toLp_symbolMollifierCLM]
  simp only [symbolMollifierL2, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply, F]
  rw [TauCeti.fourier_inclusion_toLp_eq]
  let w₁ : CoordinateSpace n → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - (s + 1)) / 2) : ℝ) : ℂ)
  let w_diff : CoordinateSpace n → ℂ := fun ξ ↦ (1 - symbolMollSym ε ξ) * w₁ ξ
  have hw_cont : Continuous w_diff :=
    (continuous_const.sub (continuous_symbolMollSym ε)).mul
      (Complex.continuous_ofReal.comp <|
        Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
  have hw_pt : ∀ ξ : CoordinateSpace n, ‖w_diff ξ‖ ≤ |ε| / 2 := fun ξ ↦ by
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hden : (0 : ℝ) < ε ^ 2 * ‖ξ‖ ^ 2 + 1 := by positivity
    have h1 : 1 - symbolMollSym ε ξ =
        (((ε ^ 2 * ‖ξ‖ ^ 2 * (ε ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ)) := by
      simp only [symbolMollSym, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 1
      field_simp [hden.ne']
      ring
    have h2 : w₁ ξ = (((√(1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) := by
      simp only [w₁, show (s - (s + 1)) / 2 = -(1 / 2) by ring, Real.rpow_neg hpos.le,
        ← Real.sqrt_eq_rpow]
    rw [show w_diff ξ = (1 - symbolMollSym ε ξ) * w₁ ξ from rfl, h1, h2, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hamgm : 2 * (|ε| * ‖ξ‖) ≤ ε ^ 2 * ‖ξ‖ ^ 2 + 1 := by
      have hsq : 0 ≤ (|ε| * ‖ξ‖ - 1) ^ 2 := sq_nonneg _
      have habs : (|ε| * ‖ξ‖) ^ 2 = ε ^ 2 * ‖ξ‖ ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith
    have hsqrt_le : ‖ξ‖ ≤ √(1 + ‖ξ‖ ^ 2) :=
      calc ‖ξ‖ = √(‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
        _ ≤ √(1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hstep1 : ε ^ 2 * ‖ξ‖ ^ 2 * (ε ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ ≤ |ε| * ‖ξ‖ / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hden zero_lt_two]
      have hsq : ε ^ 2 * ‖ξ‖ ^ 2 = (|ε| * ‖ξ‖) * (|ε| * ‖ξ‖) := by rw [← sq, mul_pow, sq_abs]
      rw [hsq]
      nlinarith [mul_nonneg (abs_nonneg ε) (norm_nonneg ξ)]
    have hstep2 : ‖ξ‖ * (√(1 + ‖ξ‖ ^ 2))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr hpos)]
      exact hsqrt_le
    calc ε ^ 2 * ‖ξ‖ ^ 2 * (ε ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ * (√(1 + ‖ξ‖ ^ 2))⁻¹
        ≤ (|ε| * ‖ξ‖ / 2) * (√(1 + ‖ξ‖ ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hstep1 (by positivity)
      _ = (|ε| / 2) * (‖ξ‖ * (√(1 + ‖ξ‖ ^ 2))⁻¹) := by ring
      _ ≤ (|ε| / 2) * 1 := mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = |ε| / 2 := mul_one _
  have hw₁_cont : Continuous w₁ :=
    Complex.continuous_ofReal.comp <|
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  have hw₁_bd : ∃ C, ∀ ξ, ‖w₁ ξ‖ ≤ C := ⟨1, fun ξ ↦ by
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    simp only [w₁, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (by linarith)⟩
  have hsub : TauCeti.scalarMulL2 w₁ hw₁_cont hw₁_bd (F v.toLp) -
      TauCeti.scalarMulL2 (symbolMollSym ε) (continuous_symbolMollSym ε)
        ⟨1, norm_symbolMollSym_le_one ε⟩
        (TauCeti.scalarMulL2 w₁ hw₁_cont hw₁_bd (F v.toLp)) =
      TauCeti.scalarMulL2 w_diff hw_cont ⟨|ε| / 2, hw_pt⟩ (F v.toLp) := by
    have hcomp := TauCeti.scalarMulL2_comp (continuous_symbolMollSym ε) hw₁_cont
      ⟨1, norm_symbolMollSym_le_one ε⟩ hw₁_bd
    rw [← ContinuousLinearMap.comp_apply, hcomp, ← sub_apply, ← TauCeti.scalarMulL2_sub]
    exact scalarMulL2_congr_apply _ _ _ _ (fun ξ ↦ by dsimp only [w_diff]; ring) _
  change ‖TauCeti.scalarMulL2 w₁ hw₁_cont hw₁_bd (F v.toLp) -
      TauCeti.scalarMulL2 (symbolMollSym ε) (continuous_symbolMollSym ε)
        ⟨1, norm_symbolMollSym_le_one ε⟩
        (TauCeti.scalarMulL2 w₁ hw₁_cont hw₁_bd (F v.toLp))‖ ≤ _
  rw [hsub]
  exact (TauCeti.scalarMulL2 w_diff hw_cont ⟨|ε| / 2, hw_pt⟩).le_of_opNorm_le
    (TauCeti.norm_scalarMulL2_le hw_cont _ (by positivity) hw_pt) _

theorem tendsto_symbolMollifierCLM_zero (s : ℝ) (u : H^{s}(CoordinateSpace n, ℂ)) :
    Tendsto (fun ε : ℝ ↦ symbolMollifierCLM s ε u) (𝓝 0) (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM
    (E := CoordinateSpace n) (F := ℂ) (p := 2) s ENNReal.ofNat_ne_top
  rw [Metric.denseRange_iff] at hdense
  obtain ⟨φ, hφ⟩ := hdense u (η / 3) (by linarith)
  let v : H^{s + 1}(CoordinateSpace n, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 φ
  have hv_inc : BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 φ :=
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM _ φ
  let δ : ℝ := (η / 3) / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  rw [dist_eq_norm]
  have h1 : ‖symbolMollifierCLM s ε u -
      symbolMollifierCLM s ε (BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v)‖ ≤
      η / 3 := by
    rw [← map_sub, hv_inc]
    have hnorm := (symbolMollifierCLM s ε).le_of_opNorm_le (norm_symbolMollifierCLM_le_one s ε)
      (u - SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)
    rw [one_mul, ← dist_eq_norm] at hnorm
    exact hnorm.trans hφ.le
  have h2 : ‖symbolMollifierCLM s ε
      (BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v) -
      BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v‖ < η / 3 := by
    rw [norm_sub_rev]
    refine (norm_sub_symbolMollifierCLM_le_of_inclusion s ε v).trans_lt ?_
    have hmul : |ε| * (‖v‖ + 1) < η / 3 := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp hε
    nlinarith [abs_nonneg ε, norm_nonneg v]
  have h3 : ‖BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v - u‖ < η / 3 := by
    rw [hv_inc, ← dist_eq_norm, dist_comm]; exact hφ
  have htri : ‖symbolMollifierCLM s ε u - u‖ ≤
      ‖symbolMollifierCLM s ε u -
          symbolMollifierCLM s ε
            (BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v)‖ +
        ‖symbolMollifierCLM s ε (BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v) -
          BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v‖ +
        ‖BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v - u‖ := by
    have heq : symbolMollifierCLM s ε u - u =
        (symbolMollifierCLM s ε u -
          symbolMollifierCLM s ε
            (BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v)) +
          (symbolMollifierCLM s ε
            (BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v) -
            BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v) +
          (BesselPotentialSpace.inclusion (show s ≤ s + 1 by linarith) v - u) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

theorem uniform_tendsto_symbolMollifierCLM_on_Icc {T s : ℝ} {f : ℝ → H^{s}(CoordinateSpace n, ℂ)}
    (hf : ContinuousOn f (Icc 0 T)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ → ∀ t ∈ Icc 0 T, ‖symbolMollifierCLM s ε (f t) - f t‖ < η := by
  classical
  have hcomp : IsCompact (f '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hf
  have hcov : f '' Icc 0 T ⊆ ⋃ y ∈ f '' Icc 0 T, Metric.ball y (η / 3) :=
    fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self (by linarith))
  obtain ⟨S, -, hS_fin, hS_cov⟩ :=
    hcomp.elim_finite_subcover_image (fun y _ ↦ Metric.isOpen_ball) hcov
  have hδ_each :
      ∀ y : S, ∃ δ > 0, ∀ ε : ℝ, |ε| < δ → ‖symbolMollifierCLM s ε y.val - y.val‖ < η / 3 :=
    fun y ↦ by
      have ht := Metric.tendsto_nhds.mp (tendsto_symbolMollifierCLM_zero s y.val) (η / 3)
        (by linarith)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ht
      exact ⟨δ, hδ, fun ε hε ↦ by
        simpa [dist_eq_norm] using hball (by simpa [dist_zero_right] using hε)⟩
  choose δy hδy_pos hδy using hδ_each
  have hfin_aux : ∀ F : Finset (H^{s}(CoordinateSpace n, ℂ)), (∀ y ∈ F, y ∈ S) →
      ∃ δ > 0, ∀ y ∈ F, ∀ ε : ℝ, |ε| < δ → ‖symbolMollifierCLM s ε y - y‖ < η / 3 := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨1, one_pos, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | insert a t ha ih =>
      intro hsub
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih fun y hy ↦ hsub y (Finset.mem_insert_of_mem hy)
      have ha_mem : a ∈ S := hsub a (Finset.mem_insert_self a t)
      have hδa := hδy_pos ⟨a, ha_mem⟩
      refine ⟨min δ₁ (δy ⟨a, ha_mem⟩), lt_min hδ₁ hδa, fun y hy ε hε ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hyt
      · exact hδy ⟨y, ha_mem⟩ ε (lt_of_lt_of_le hε (min_le_right _ _))
      · exact h₁ y hyt ε (lt_of_lt_of_le hε (min_le_left _ _))
  have hfin := hfin_aux hS_fin.toFinset fun y hy ↦ hS_fin.mem_toFinset.mp hy
  obtain ⟨δ, hδ, hδ_all⟩ := hfin
  refine ⟨δ, hδ, fun ε hε t ht ↦ ?_⟩
  have hmem : f t ∈ ⋃ y ∈ S, Metric.ball y (η / 3) := hS_cov (Set.mem_image_of_mem f ht)
  obtain ⟨y, hyS, hyt⟩ := Set.mem_iUnion₂.mp hmem
  rw [Metric.mem_ball, dist_eq_norm] at hyt
  have h1 : ‖symbolMollifierCLM s ε (f t) - symbolMollifierCLM s ε y‖ < η / 3 := by
    rw [← map_sub]
    have hnorm := (symbolMollifierCLM s ε).le_of_opNorm_le (norm_symbolMollifierCLM_le_one s ε)
      (f t - y)
    rw [one_mul] at hnorm
    exact hnorm.trans_lt hyt
  have h2 : ‖symbolMollifierCLM s ε y - y‖ < η / 3 :=
    hδ_all y (hS_fin.mem_toFinset.mpr hyS) ε hε
  have htri : ‖symbolMollifierCLM s ε (f t) - f t‖ ≤
      ‖symbolMollifierCLM s ε (f t) - symbolMollifierCLM s ε y‖ +
        ‖symbolMollifierCLM s ε y - y‖ + ‖y - f t‖ := by
    have heq : symbolMollifierCLM s ε (f t) - f t =
        (symbolMollifierCLM s ε (f t) - symbolMollifierCLM s ε y) +
          (symbolMollifierCLM s ε y - y) + (y - f t) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev] at hyt
  linarith

/-- On `H^s(ℝⁿ, ℂ)`, the Kohn–Nirenberg quantization `sobolevMap s (mollifierSymbol n ε)` agrees
with `symbolMollifierCLM s ε` up to the canonical order copy `s - 0 = s`. -/
theorem sobolevMap_mollifierSymbol (s ε : ℝ) (u : H^{s}(CoordinateSpace n, ℂ)) :
    (sobolevMap s (mollifierSymbol n ε) (isUniform_mollifierSymbol n ε) u).copy s (by ring) =
      symbolMollifierCLM s ε u := by
  let L₁ : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{s}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : s ≤ s - 0) ∘L
      sobolevMap s (mollifierSymbol n ε) (isUniform_mollifierSymbol n ε)
  let L₂ : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{s}(CoordinateSpace n, ℂ) :=
    symbolMollifierCLM s ε
  have hcopy : (sobolevMap s (mollifierSymbol n ε) (isUniform_mollifierSymbol n ε) u).copy s
      (by ring) = L₁ u := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_copy _ (by ring)]
    simp [L₁]
  rw [hcopy]
  have hF_lp : ∀ ψ : 𝓢(CoordinateSpace n, ℂ),
      (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ) (ψ.toLp 2 volume) = (𝓕 ψ).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq
  have hL : L₁ = L₂ := by
    refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun φ ↦ ?_
    apply BesselPotentialSpace.injective_toLp _ _ _ _
    apply (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).injective
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, sobolevMap_toBesselPotentialSpaceCLM,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      (isSpatialConst_mollifierSymbol n ε).quantizeUniformCLM_eq,
      toLp_symbolMollifierCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM]
    set ψ₁_pre : 𝓢(CoordinateSpace n, ℂ) :=
      SchwartzMap.fourierMultiplierCLM ℂ
        (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (quantizeFrequencyCLM (fun ξ ↦ (mollifierSymbol n ε).coefficient (0, ξ)) φ)
    set ψ₂_pre : 𝓢(CoordinateSpace n, ℂ) :=
      SchwartzMap.fourierMultiplierCLM ℂ
        (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ
    have hmoll_eq : (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ)
        (symbolMollifierL2 ε (ψ₂_pre.toLp 2 volume)) =
        TauCeti.scalarMulL2 (symbolMollSym ε) (continuous_symbolMollSym ε)
          ⟨1, norm_symbolMollSym_le_one ε⟩
          ((Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ) (ψ₂_pre.toLp 2 volume)) :=
      (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).apply_symm_apply _
    change (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ) (ψ₁_pre.toLp 2 volume) =
      (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ) (symbolMollifierL2 ε (ψ₂_pre.toLp 2 volume))
    rw [hmoll_eq, hF_lp, hF_lp]
    symm
    rw [TauCeti.scalarMulL2_eq_iff]
    filter_upwards [(𝓕 ψ₁_pre).coeFn_toLp (p := 2) (by norm_num) volume,
      (𝓕 ψ₂_pre).coeFn_toLp (p := 2) (by norm_num) volume] with ζ h1 h2
    rw [h1, h2]
    dsimp only [ψ₁_pre, ψ₂_pre, symbolMollSym]
    have htg_s : (fun η : CoordinateSpace n ↦
        (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp
        (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace n) (s / 2))
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply htg_s,
      SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply htg_s,
      fourier_quantizeFrequencyCLM_apply (hasTemperateGrowth_coefficient_zero _),
      coefficient_mollifierSymbol]
    have h2π : (2 * π : ℝ) ≠ 0 := by positivity
    have hcancel : (2 * π)⁻¹ • ((2 * π) • ζ) = ζ := by
      rw [smul_smul, inv_mul_cancel₀ h2π, one_smul]
    simp only [hcancel, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  exact congrArg (fun T ↦ T u) hL

/-- Tempered-distribution identity between `sobolevMap s (mollifierSymbol n ε)` and
`symbolMollifierCLM s ε`. -/
theorem toDistr_sobolevMap_mollifierSymbol (s ε : ℝ) (u : H^{s}(CoordinateSpace n, ℂ)) :
    (sobolevMap s (mollifierSymbol n ε) (isUniform_mollifierSymbol n ε) u).toDistr =
      (symbolMollifierCLM s ε u).toDistr := by
  rw [← sobolevMap_mollifierSymbol s ε u, BesselPotentialSpace.toDistr_copy _ (by ring)]

end MollifierSymbol

/-! ### Section 2: Commutation of `besselShiftCLM` with Friedrichs mollifiers -/

section BesselShiftComm

variable {n : ℕ}

/-- The Bessel shift `besselShiftCLM s m` commutes with `TauCeti.mollifierCLM`. -/
theorem besselShiftCLM_mollifierCLM (s m ε : ℝ) (u : H^{s}(CoordinateSpace n, ℂ)) :
    besselShiftCLM s m (TauCeti.mollifierCLM s ε u) =
      TauCeti.mollifierCLM (s - m) ε (besselShiftCLM s m u) :=
  BesselPotentialSpace.injective_toLp _ _ _ _ (by simp [toLp_besselShiftCLM,
    TauCeti.toLp_mollifierCLM])

/-- The Bessel shift `besselShiftCLM` commutes with the order-1 smoothing lift
`TauCeti.mollifierLift1CLM`, up to the canonical order copy `s + 1 - m = s - m + 1`. -/
theorem besselShiftCLM_mollifierLift1CLM (s m : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : H^{s}(CoordinateSpace n, ℂ)) :
    (besselShiftCLM (s + 1) m (TauCeti.mollifierLift1CLM s hε u)).copy (s - m + 1) (by ring) =
      TauCeti.mollifierLift1CLM (s - m) hε (besselShiftCLM s m u) := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_besselShiftCLM,
    ← BesselPotentialSpace.toDistr_inclusion (show s ≤ s + 1 by linarith),
    TauCeti.inclusion_mollifierLift1CLM, ← toDistr_besselShiftCLM, besselShiftCLM_mollifierCLM,
    ← TauCeti.inclusion_mollifierLift1CLM (s - m) hε, BesselPotentialSpace.toDistr_inclusion]

/-- The Bessel shift `besselShiftCLM` commutes with the order-2 smoothing lift
`TauCeti.mollifierLiftCLM`, up to the canonical order copy `s + 2 - m = s - m + 2`. -/
theorem besselShiftCLM_mollifierLiftCLM (s m : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : H^{s}(CoordinateSpace n, ℂ)) :
    (besselShiftCLM (s + 2) m (TauCeti.mollifierLiftCLM s hε u)).copy (s - m + 2) (by ring) =
      TauCeti.mollifierLiftCLM (s - m) hε (besselShiftCLM s m u) := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_besselShiftCLM,
    ← BesselPotentialSpace.toDistr_inclusion (show s ≤ s + 2 by linarith),
    TauCeti.inclusion_mollifierLiftCLM, ← toDistr_besselShiftCLM, besselShiftCLM_mollifierCLM,
    ← TauCeti.inclusion_mollifierLiftCLM (s - m) hε, BesselPotentialSpace.toDistr_inclusion]

/-- Applying `mollifierLift1CLM s hε` after the inclusion `H^{s + 1} ↪ H^s` recovers
`mollifierCLM (s + 1) ε`. -/
theorem inclusion_mollifierLift1CLM_comm (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (v : H^{s + 1}(CoordinateSpace n, ℂ)) :
    TauCeti.mollifierLift1CLM s hε (BesselPotentialSpace.inclusion (by linarith) v) =
      TauCeti.mollifierCLM (s + 1) ε v := by
  apply BesselPotentialSpace.ext
  rw [← BesselPotentialSpace.toDistr_inclusion (show s ≤ s + 1 by linarith),
    TauCeti.inclusion_mollifierLift1CLM, ← TauCeti.inclusion_mollifierCLM,
    BesselPotentialSpace.toDistr_inclusion]

end BesselShiftComm

/-! ### Section 3: Friedrichs commutator `[J_ε, Op(a)]` for scalar `S¹` symbols -/

section FriedrichsCommutator

variable {n : ℕ}

/-- The order-`0` Friedrichs commutator symbol `j_ε #_u a - j_ε · a` for a scalar first-order
uniform symbol `a ∈ S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ))`. -/
def mollifierCommSymbol (ε : ℝ) {a : Symbol n ℂ ℂ 1} (ha : a.IsUniform) : Symbol n ℂ ℂ 0 :=
  Symbol.inclusion (by norm_num : (0 : ℝ) + 1 - (1 : ℕ) ≤ 0)
    (Symbol.uniformSharpRemainder (mollifierSymbol n ε) (isUniform_mollifierSymbol n ε) a ha 1)

/-- Definitional unfolding of `mollifierCommSymbol`. -/
theorem mollifierCommSymbol_def (ε : ℝ) {a : Symbol n ℂ ℂ 1} (ha : a.IsUniform) :
    mollifierCommSymbol ε ha =
      Symbol.inclusion (by norm_num : (0 : ℝ) + 1 - (1 : ℕ) ≤ 0)
        (Symbol.uniformSharpRemainder (mollifierSymbol n ε)
          (isUniform_mollifierSymbol n ε) a ha 1) := by
  rfl

/-- `mollifierCommSymbol ε ha` is a uniform order-`0` symbol. -/
theorem isUniform_mollifierCommSymbol (ε : ℝ) {a : Symbol n ℂ ℂ 1} (ha : a.IsUniform) :
    (mollifierCommSymbol ε ha).IsUniform :=
  (Symbol.isUniform_uniformSharpRemainder _ _ _ _ _).inclusion _

/-- The Friedrichs commutator operator `[J_ε, Op(a)] : H⁰(ℝⁿ, ℂ) →L[ℂ] H⁰(ℝⁿ, ℂ)` realized as the
`H⁰` Sobolev quantization of `mollifierCommSymbol ε ha`. -/
def mollifierCommCLM (ε : ℝ) {a : Symbol n ℂ ℂ 1} (ha : a.IsUniform) :
    H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
  BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - 0) ∘L
    sobolevMap 0 (mollifierCommSymbol ε ha) (isUniform_mollifierCommSymbol ε ha)

/-- Definitional unfolding of `mollifierCommCLM`. -/
theorem mollifierCommCLM_def (ε : ℝ) {a : Symbol n ℂ ℂ 1} (ha : a.IsUniform) :
    mollifierCommCLM ε ha =
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - 0) ∘L
        sobolevMap 0 (mollifierCommSymbol ε ha) (isUniform_mollifierCommSymbol ε ha) := by
  rfl

/-- All `ℂ`-linear maps `ℂ →L[ℂ] ℂ` commute under composition. -/
private lemma clm_complex_comp_comm (f g : ℂ →L[ℂ] ℂ) : f.comp g = g.comp f := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have hf : ∀ w : ℂ, f w = w * f 1 := fun w ↦ by
    simpa [smul_eq_mul] using f.map_smul w (1 : ℂ)
  have hg : ∀ w : ℂ, g w = w * g 1 := fun w ↦ by
    simpa [smul_eq_mul] using g.map_smul w (1 : ℂ)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hf (g z), hg z, hg (f z),
    hf z]
  ring

/-- Congruence of `sobolevMap` with respect to equal symbols and uniformity proofs. -/
private lemma sobolevMap_congr_symbol {s m : ℝ} {a b : Symbol n ℂ ℂ m}
    (hab : a = b) (ha : a.IsUniform) (hb : b.IsUniform) :
    sobolevMap s a ha = sobolevMap s b hb := by
  subst hab
  exact sobolevMap_congr_proof s a ha hb

/-- On `H^0`, quantizing `uniformSharp (mollifierSymbol n ε) a` agrees with applying
`sobolevMap (-1) (mollifierSymbol n ε)` after `sobolevMap 0 a`. -/
private lemma toDistr_sobolevMap_uniformSharp_mollifier (ε : ℝ) {a : Symbol n ℂ ℂ 1}
    (ha : a.IsUniform) (u : H^{0}(CoordinateSpace n, ℂ)) :
    (sobolevMap 0
        (Symbol.uniformSharp (mollifierSymbol n ε) a ha)
        ((isUniform_mollifierSymbol n ε).uniformSharp ha) u).toDistr =
      (sobolevMap (-1) (mollifierSymbol n ε) (isUniform_mollifierSymbol n ε)
        ((sobolevMap 0 a ha u).copy (-1) (by ring))).toDistr := by
  let L₁ : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{-1}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - (0 + 1)) ∘L
      sobolevMap 0
        (Symbol.uniformSharp (mollifierSymbol n ε) a ha)
        ((isUniform_mollifierSymbol n ε).uniformSharp ha)
  let L₂ : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{-1}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ -1 - 0) ∘L
      sobolevMap (-1) (mollifierSymbol n ε) (isUniform_mollifierSymbol n ε) ∘L
      BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - 1) ∘L
      sobolevMap 0 a ha
  have hL : L₁ = L₂ := by
    refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun φ ↦ ?_
    apply BesselPotentialSpace.ext
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, sobolevMap_toBesselPotentialSpaceCLM,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
    congr 1
    refine SchwartzMap.ext fun x ↦ ?_
    rw [Symbol.quantizeUniformCLM_apply, Symbol.quantizeUniformCLM_apply,
      Symbol.quantizeSchwartzValue_uniformSharp]
  have hcopy : ((sobolevMap 0 a ha u).copy (-1) (by ring)) =
      BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - 1) (sobolevMap 0 a ha u) :=
    BesselPotentialSpace.ext (by rw [BesselPotentialSpace.toDistr_copy _ (by ring)]; simp)
  have hu := congrArg (fun T ↦ (T u).toDistr) hL
  simpa only [L₁, L₂, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    ← hcopy] using hu

/-- Distributional commutator formula: for `ε > 0` and `a ∈ S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ))`,
`mollifierCommCLM ε ha u` agrees in `𝓢'(ℝⁿ, ℂ)` with `J_ε (Op(a) u) - Op(a) (J_ε u)`. -/
theorem toDistr_mollifierCommCLM {ε : ℝ} (hε : 0 < ε) {a : Symbol n ℂ ℂ 1} (ha : a.IsUniform)
    (u : H^{0}(CoordinateSpace n, ℂ)) :
    (mollifierCommCLM ε ha u).toDistr =
      (symbolMollifierLift1CLM (-1) hε ((sobolevMap 0 a ha u).copy (-1) (by ring))).toDistr -
        (sobolevMap 1 a ha ((symbolMollifierLift1CLM 0 hε u).copy 1 (by ring))).toDistr := by
  have hsym : Symbol.inclusion (by norm_num : (0 : ℝ) + 1 - (1 : ℕ) ≤ 0 + 1)
      (Symbol.uniformSharpRemainder (mollifierSymbol n ε) (isUniform_mollifierSymbol n ε) a ha 1) =
      Symbol.uniformSharp (mollifierSymbol n ε) a ha -
        (mollifierSymbol n ε).comp a := by
    ext1
    funext p
    rw [Symbol.coefficient_inclusion, Symbol.coefficient_sub, Pi.sub_apply,
      ← Symbol.coefficient_uniformSharp_sub_comp]
  have hcomp_eq : Symbol.inclusion (by linarith : (1 : ℝ) + 0 ≤ 0 + 1)
      (a.comp (mollifierSymbol n ε)) = (mollifierSymbol n ε).comp a := by
    ext1
    funext p
    rw [Symbol.coefficient_inclusion, Symbol.coefficient_comp, Symbol.coefficient_comp,
      clm_complex_comp_comm]
  have hremU := Symbol.isUniform_uniformSharpRemainder (mollifierSymbol n ε)
    (isUniform_mollifierSymbol n ε) a ha 1
  have hsharpU : (Symbol.uniformSharp (mollifierSymbol n ε) a ha).IsUniform :=
    (isUniform_mollifierSymbol n ε).uniformSharp ha
  have hcompU : ((mollifierSymbol n ε).comp a).IsUniform :=
    (isUniform_mollifierSymbol n ε).comp ha
  have hsubU : (Symbol.uniformSharp (mollifierSymbol n ε) a ha -
      (mollifierSymbol n ε).comp a).IsUniform := by
    rw [← hsym]
    exact hremU.inclusion _
  have hstep1 : (mollifierCommCLM ε ha u).toDistr =
      (sobolevMap 0
        (Symbol.uniformSharp (mollifierSymbol n ε) a ha)
        hsharpU u).toDistr -
      (sobolevMap 0 ((mollifierSymbol n ε).comp a) hcompU u).toDistr := by
    rw [mollifierCommCLM_def, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.toDistr_inclusion]
    dsimp only [mollifierCommSymbol]
    rw [toDistr_sobolevMap_inclusion 0 _ _ hremU,
      ← toDistr_sobolevMap_inclusion 0 (by norm_num : (0 : ℝ) + 1 - (1 : ℕ) ≤ 0 + 1) _ hremU]
    have hcongr := congrArg (fun T ↦ (T u).toDistr)
      (sobolevMap_congr_symbol (s := 0) hsym (hremU.inclusion _) hsubU)
    rw [hcongr, sobolevMap_sub 0 hsharpU hcompU hsubU, sub_apply,
      BesselPotentialSpace.toDistr_sub]
  have hterm1 : (sobolevMap 0
      (Symbol.uniformSharp (mollifierSymbol n ε) a ha)
      hsharpU u).toDistr =
      (symbolMollifierLift1CLM (-1) hε ((sobolevMap 0 a ha u).copy (-1) (by ring))).toDistr := by
    rw [toDistr_sobolevMap_uniformSharp_mollifier ε ha u, toDistr_sobolevMap_mollifierSymbol,
      ← inclusion_symbolMollifierLift1CLM (-1) hε, BesselPotentialSpace.toDistr_inclusion]
  have hterm2 : (sobolevMap 0 ((mollifierSymbol n ε).comp a) hcompU u).toDistr =
      (sobolevMap 1 a ha ((symbolMollifierLift1CLM 0 hε u).copy 1 (by ring))).toDistr := by
    have hswap : (sobolevMap 0 ((mollifierSymbol n ε).comp a) hcompU u).toDistr =
        (sobolevMap 0 (a.comp (mollifierSymbol n ε))
          (ha.comp (isUniform_mollifierSymbol n ε)) u).toDistr := by
      rw [← toDistr_sobolevMap_inclusion 0 (by linarith : (1 : ℝ) + 0 ≤ 0 + 1)
        (a.comp (mollifierSymbol n ε)) (ha.comp (isUniform_mollifierSymbol n ε))]
      exact congrArg (fun T ↦ (T u).toDistr)
        (sobolevMap_congr_symbol (s := 0) hcomp_eq.symm hcompU
          ((ha.comp (isUniform_mollifierSymbol n ε)).inclusion _))
    rw [hswap, ← toDistr_sobolevMap_comp_of_isSpatialConst 0 a ha (mollifierSymbol n ε)
      (isSpatialConst_mollifierSymbol n ε) u]
    have hjm : sobolevMap 0 (mollifierSymbol n ε) (isUniform_mollifierSymbol n ε) u =
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) - 0 ≤ 1)
          ((symbolMollifierLift1CLM 0 hε u).copy 1 (by ring)) := by
      apply BesselPotentialSpace.ext
      rw [toDistr_sobolevMap_mollifierSymbol, BesselPotentialSpace.toDistr_inclusion,
        BesselPotentialSpace.toDistr_copy _ (by ring),
        ← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 0 + 1 by linarith),
        inclusion_symbolMollifierLift1CLM]
    rw [hjm, ← ContinuousLinearMap.comp_apply,
      ← inclusion_comp_sobolevMap (by linarith : (0 : ℝ) - 0 ≤ 1) a ha,
      ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
  rw [hstep1, hterm1, hterm2]

/-- Uniform `H⁰` operator-norm bound for the Friedrichs commutator `[J_ε, Op(a)]` over all
`ε ∈ [0, 1]` and all first-order uniform scalar symbols `a ∈ S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ))`. -/
theorem exists_norm_mollifierCommCLM_le (n : ℕ) :
    ∃ (C : ℝ) (K₁ K₂ : ℕ), 0 ≤ C ∧
      ∀ {ε : ℝ}, ε ∈ Set.Icc 0 1 →
        ∀ {a : Symbol n ℂ ℂ 1} (ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
          (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
            uniformSeminorm γ δ a ≤ Ma) →
          ‖mollifierCommCLM ε ha‖ ≤ C * Ma := by
  obtain ⟨C₀, K, hC₀, hCV⟩ := exists_norm_sobolevMap_zero_le n ℂ
  have hrem (γ δ : List (Fin n)) :=
    exists_uniformSeminorm_uniformSharpRemainder_le (n := n) (V := ℂ) (W := ℂ) (U := ℂ) 0 1 1 γ δ
  choose Crem J₁ J₂ L₁ L₂ hCrem0 hCrem using hrem
  let idx : Type :=
    Σ (p : Fin (K + 1)) (_ : Fin p → Fin n) (q : Fin (K + 1)), Fin q → Fin n
  let toPair : idx → List (Fin n) × List (Fin n) :=
    fun ⟨_, u, _, v⟩ ↦ (List.ofFn u, List.ofFn v)
  let C_sum : ℝ := ∑ i : idx, Crem (toPair i).1 (toPair i).2
  have hC_sum0 : 0 ≤ C_sum := Finset.sum_nonneg fun i _ ↦ hCrem0 _ _
  let J₁max : ℕ := Finset.univ.sup fun i : idx ↦ J₁ (toPair i).1 (toPair i).2
  let J₂max : ℕ := Finset.univ.sup fun i : idx ↦ J₂ (toPair i).1 (toPair i).2
  let K₁ : ℕ := Finset.univ.sup fun i : idx ↦ L₁ (toPair i).1 (toPair i).2
  let K₂ : ℕ := Finset.univ.sup fun i : idx ↦ L₂ (toPair i).1 (toPair i).2
  choose Cm hCm0 hCm using exists_uniformSeminorm_mollifierSymbol_le n
  let idxJ : Type :=
    Σ (p : Fin (J₁max + 1)) (_ : Fin p → Fin n) (q : Fin (J₂max + 1)), Fin q → Fin n
  let Mj : ℝ := ∑ j : idxJ, Cm (List.ofFn j.2.1) (List.ofFn j.2.2.2)
  have hMj0 : 0 ≤ Mj := Finset.sum_nonneg fun j _ ↦ hCm0 _ _
  have hMj_le : ∀ {ε : ℝ}, ε ∈ Set.Icc (0 : ℝ) 1 →
      ∀ γ δ : List (Fin n), γ.length ≤ J₁max → δ.length ≤ J₂max →
        uniformSeminorm γ δ (mollifierSymbol n ε) ≤ Mj := fun {ε} hε γ δ hγ hδ ↦ by
    let p : Fin (J₁max + 1) := ⟨γ.length, Nat.lt_succ_of_le hγ⟩
    let q : Fin (J₂max + 1) := ⟨δ.length, Nat.lt_succ_of_le hδ⟩
    let j : idxJ := ⟨p, fun k ↦ γ.get k, q, fun k ↦ δ.get k⟩
    have h1 : List.ofFn j.2.1 = γ := List.ofFn_get γ
    have h2 : List.ofFn j.2.2.2 = δ := List.ofFn_get δ
    refine (hCm γ δ ε hε).trans ?_
    rw [← h1, ← h2]
    exact Finset.single_le_sum (f := fun j' : idxJ ↦ Cm (List.ofFn j'.2.1) (List.ofFn j'.2.2.2))
      (fun j' _ ↦ hCm0 _ _) (Finset.mem_univ j)
  refine ⟨C₀ * (C_sum * Mj), K₁, K₂, by positivity, fun {ε} hε {a} ha {Ma} hMa0 hMa ↦ ?_⟩
  have hsem : ∀ γ δ : List (Fin n), γ.length ≤ K → δ.length ≤ K →
      uniformSeminorm γ δ (mollifierCommSymbol ε ha) ≤ C_sum * Mj * Ma := fun γ δ hγ hδ ↦ by
    let p : Fin (K + 1) := ⟨γ.length, Nat.lt_succ_of_le hγ⟩
    let q : Fin (K + 1) := ⟨δ.length, Nat.lt_succ_of_le hδ⟩
    let i : idx := ⟨p, fun k ↦ γ.get k, q, fun k ↦ δ.get k⟩
    have hi1 : (toPair i).1 = γ := List.ofFn_get γ
    have hi2 : (toPair i).2 = δ := List.ofFn_get δ
    have hJ₁ : J₁ γ δ ≤ J₁max := by
      rw [← hi1, ← hi2]; exact Finset.le_sup (f := fun i' : idx ↦ J₁ (toPair i').1 (toPair i').2)
        (Finset.mem_univ i)
    have hJ₂ : J₂ γ δ ≤ J₂max := by
      rw [← hi1, ← hi2]; exact Finset.le_sup (f := fun i' : idx ↦ J₂ (toPair i').1 (toPair i').2)
        (Finset.mem_univ i)
    have hL₁ : L₁ γ δ ≤ K₁ := by
      rw [← hi1, ← hi2]; exact Finset.le_sup (f := fun i' : idx ↦ L₁ (toPair i').1 (toPair i').2)
        (Finset.mem_univ i)
    have hL₂ : L₂ γ δ ≤ K₂ := by
      rw [← hi1, ← hi2]; exact Finset.le_sup (f := fun i' : idx ↦ L₂ (toPair i').1 (toPair i').2)
        (Finset.mem_univ i)
    have hC_le : Crem γ δ ≤ C_sum := by
      rw [← hi1, ← hi2]
      exact Finset.single_le_sum (f := fun i' : idx ↦ Crem (toPair i').1 (toPair i').2)
        (fun i' _ ↦ hCrem0 _ _) (Finset.mem_univ i)
    have hinc := uniformSeminorm_inclusion_le (by norm_num : (0 : ℝ) + 1 - (1 : ℕ) ≤ 0) γ δ
      (Symbol.isUniform_uniformSharpRemainder (mollifierSymbol n ε)
        (isUniform_mollifierSymbol n ε) a ha 1)
    have hbd := hCrem γ δ (isUniform_mollifierSymbol n ε) ha hMj0 hMa0
      (fun γ' δ' hγ' hδ' ↦ hMj_le hε γ' δ' (hγ'.trans hJ₁) (hδ'.trans hJ₂))
      (fun γ' δ' hγ' hδ' ↦ hMa γ' δ' (hγ'.trans hL₁) (hδ'.trans hL₂))
    calc uniformSeminorm γ δ (mollifierCommSymbol ε ha)
        ≤ uniformSeminorm γ δ (Symbol.uniformSharpRemainder (mollifierSymbol n ε)
            (isUniform_mollifierSymbol n ε) a ha 1) := hinc
      _ ≤ Crem γ δ * Mj * Ma := hbd
      _ ≤ C_sum * Mj * Ma := by gcongr
  have hop := hCV (isUniform_mollifierCommSymbol ε ha) (by positivity) hsem
  calc ‖mollifierCommCLM ε ha‖
      ≤ ‖(BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - 0) :
            H^{0 - 0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))‖ *
          ‖sobolevMap 0 (mollifierCommSymbol ε ha) (isUniform_mollifierCommSymbol ε ha)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (C₀ * (C_sum * Mj * Ma)) := by
        gcongr
        exact BesselPotentialSpace.norm_inclusion_le _
    _ = C₀ * (C_sum * Mj) * Ma := by ring

/-- Action of `mollifierCommCLM ε ha` on an `H¹` element `v` embedded into `H⁰`:
`[J_ε, Op(a)] v = (J_ε - I)(Op(a) v) + Op(a)((I - J_ε) v)` in `H⁰(ℝⁿ, ℂ)`. -/
private lemma mollifierCommCLM_inclusion_eq {ε : ℝ} (hε : 0 < ε) {a : Symbol n ℂ ℂ 1}
    (ha : a.IsUniform) (v : H^{1}(CoordinateSpace n, ℂ)) :
    mollifierCommCLM ε ha (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v) =
      (symbolMollifierCLM 0 ε
          (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1) (sobolevMap 1 a ha v)) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1) (sobolevMap 1 a ha v)) +
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
        (sobolevMap 1 a ha (v - symbolMollifierCLM 1 ε v)) := by
  apply BesselPotentialSpace.ext
  rw [toDistr_mollifierCommCLM hε ha]
  have h1 : (sobolevMap 0 a ha (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v)).copy
      (-1) (by ring) =
      BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1) (sobolevMap 1 a ha v)) := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_copy _ (by ring), BesselPotentialSpace.toDistr_inclusion,
      BesselPotentialSpace.toDistr_inclusion, ← ContinuousLinearMap.comp_apply,
      ← inclusion_comp_sobolevMap (by linarith : (0 : ℝ) ≤ 1) a ha,
      ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
  have h2 : (symbolMollifierLift1CLM 0 hε
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v)).copy 1 (by ring) =
      symbolMollifierCLM 1 ε v := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_copy _ (by ring),
      ← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 0 + 1 by linarith),
      inclusion_symbolMollifierLift1CLM, ← inclusion_symbolMollifierCLM,
      BesselPotentialSpace.toDistr_inclusion]
  have hterm1 : (symbolMollifierLift1CLM (-1) hε
      ((sobolevMap 0 a ha (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v)).copy
        (-1) (by ring))).toDistr =
      (symbolMollifierCLM 0 ε
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
          (sobolevMap 1 a ha v))).toDistr := by
    rw [h1, ← BesselPotentialSpace.toDistr_inclusion (show (-1 : ℝ) ≤ -1 + 1 by linarith),
      inclusion_symbolMollifierLift1CLM, ← inclusion_symbolMollifierCLM,
      BesselPotentialSpace.toDistr_inclusion]
  rw [hterm1, h2, BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_sub,
    BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_inclusion, map_sub,
    BesselPotentialSpace.toDistr_sub]
  abel

/-- **Uniform-on-`[0, T]` strong convergence of the Friedrichs commutator to `0`**:
for any continuous family `a ∈ C([0, T], S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ)))` whose `H¹ → H⁰`
quantization is operator-norm continuous on `[0, T]` and any `u ∈ C([0, T], H⁰(ℝⁿ, ℂ))`,
`sup_{t ∈ [0, T]} ‖[J_ε, Op(a(t))] u(t)‖_{H⁰} → 0` as `ε → 0⁺`. -/
theorem uniform_tendsto_mollifierCommCLM_zero_on_Icc
    {T : ℝ}
    {a : ℝ → Symbol n ℂ ℂ 1}
    (ha : ContinuousOnUniform (Set.Icc 0 T) a)
    (haU : ∀ t, (a t).IsUniform)
    (hOp_cont : ContinuousOn (fun t ↦ sobolevMap 1 (a t) (haU t)) (Set.Icc 0 T))
    {u : ℝ → H^{0}(CoordinateSpace n, ℂ)} (hu : ContinuousOn u (Set.Icc 0 T))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → ∀ t ∈ Set.Icc 0 T,
      ‖mollifierCommCLM ε (haU t) (u t)‖ < η := by
  let ι01 : H^{1}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1)
  let ι00 : H^{1 - 1}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
  obtain ⟨C, K₁, K₂, hC0, hcomm_bd⟩ := exists_norm_mollifierCommCLM_le n
  obtain ⟨Ma, hMa0, hMa⟩ :=
    ContinuousOnUniform.exists_uniformSeminorm_bound_on_Icc ha K₁ K₂
  let M_comm : ℝ := C * Ma
  have hM_comm0 : 0 ≤ M_comm := mul_nonneg hC0 hMa0
  obtain ⟨M_op', hM_op'⟩ := isCompact_Icc.exists_bound_of_continuousOn hOp_cont
  let M_op : ℝ := max M_op' 0
  have hM_op0 : 0 ≤ M_op := le_max_right _ _
  obtain ⟨δr, hδr_pos, hδr⟩ :=
    uniform_tendsto_symbolMollifierCLM_on_Icc hu (show 0 < η / (3 * (M_comm + 1)) by positivity)
  let r : ℝ := δr / 2
  have hr : 0 < r := half_pos hδr_pos
  have hr_abs : |r| < δr := by rw [abs_of_pos hr]; exact half_lt_self hδr_pos
  let v : ℝ → H^{1}(CoordinateSpace n, ℂ) := fun t ↦
    BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ 0 + 1)
      (symbolMollifierLift1CLM 0 hr (u t))
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    ((BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ 0 + 1) ∘L
      symbolMollifierLift1CLM 0 hr).continuous).comp_continuousOn hu
  have hv_inc : ∀ t, ι01 (v t) = symbolMollifierCLM 0 r (u t) := fun t ↦ by
    apply BesselPotentialSpace.ext
    simp only [ι01, v, BesselPotentialSpace.toDistr_inclusion]
    rw [← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 0 + 1 by linarith),
      inclusion_symbolMollifierLift1CLM]
  let w : ℝ → H^{0}(CoordinateSpace n, ℂ) := fun t ↦ ι00 (sobolevMap 1 (a t) (haU t) (v t))
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    ι00.continuous.comp_continuousOn (hOp_cont.clm_apply hv_cont)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    uniform_tendsto_symbolMollifierCLM_on_Icc hw_cont (show 0 < η / 3 by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    uniform_tendsto_symbolMollifierCLM_on_Icc hv_cont
      (show 0 < η / (3 * (M_op + 1)) by positivity)
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos),
    fun ε hε_pos hε_lt t ht ↦ ?_⟩
  have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε_lt (min_le_left _ _)).le
  have hε_δ₁ : |ε| < δ₁ := by
    rw [abs_of_pos hε_pos]; exact lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hε_δ₂ : |ε| < δ₂ := by
    rw [abs_of_pos hε_pos]; exact lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hA : ‖mollifierCommCLM ε (haU t) (u t - ι01 (v t))‖ < η / 3 := by
    have hcomm_le := hcomm_bd ⟨hε_pos.le, hε_le1⟩ (haU t) hMa0
      (fun γ δ hγ hδ ↦ hMa t ht γ δ hγ hδ)
    have hnorm := (mollifierCommCLM ε (haU t)).le_of_opNorm_le hcomm_le (u t - ι01 (v t))
    have hdiff : ‖u t - ι01 (v t)‖ < η / (3 * (M_comm + 1)) := by
      rw [hv_inc t, norm_sub_rev]; exact hδr r hr_abs t ht
    calc ‖mollifierCommCLM ε (haU t) (u t - ι01 (v t))‖
        ≤ M_comm * ‖u t - ι01 (v t)‖ := hnorm
      _ ≤ M_comm * (η / (3 * (M_comm + 1))) := mul_le_mul_of_nonneg_left hdiff.le hM_comm0
      _ < (M_comm + 1) * (η / (3 * (M_comm + 1))) := by gcongr; linarith
      _ = η / 3 := by field_simp [show M_comm + 1 ≠ 0 by linarith]
  have hB1 : ‖symbolMollifierCLM 0 ε (w t) - w t‖ < η / 3 := hδ₁ ε hε_δ₁ t ht
  have hB2 : ‖ι00 (sobolevMap 1 (a t) (haU t) (v t - symbolMollifierCLM 1 ε (v t)))‖ <
      η / 3 := by
    have hinc := ι00.le_of_opNorm_le (BesselPotentialSpace.norm_inclusion_le _)
      (sobolevMap 1 (a t) (haU t) (v t - symbolMollifierCLM 1 ε (v t)))
    rw [one_mul] at hinc
    have hop := (sobolevMap 1 (a t) (haU t)).le_of_opNorm_le
      ((hM_op' t ht).trans (le_max_left M_op' 0)) (v t - symbolMollifierCLM 1 ε (v t))
    have hdiff : ‖v t - symbolMollifierCLM 1 ε (v t)‖ < η / (3 * (M_op + 1)) := by
      rw [norm_sub_rev]; exact hδ₂ ε hε_δ₂ t ht
    calc ‖ι00 (sobolevMap 1 (a t) (haU t) (v t - symbolMollifierCLM 1 ε (v t)))‖
        ≤ M_op * ‖v t - symbolMollifierCLM 1 ε (v t)‖ := hinc.trans hop
      _ ≤ M_op * (η / (3 * (M_op + 1))) := mul_le_mul_of_nonneg_left hdiff.le hM_op0
      _ < (M_op + 1) * (η / (3 * (M_op + 1))) := by gcongr; linarith
      _ = η / 3 := by field_simp [show M_op + 1 ≠ 0 by linarith]
  have hsplit : mollifierCommCLM ε (haU t) (u t) =
      mollifierCommCLM ε (haU t) (u t - ι01 (v t)) +
        ((symbolMollifierCLM 0 ε (w t) - w t) +
          ι00 (sobolevMap 1 (a t) (haU t) (v t - symbolMollifierCLM 1 ε (v t)))) := by
    rw [← mollifierCommCLM_inclusion_eq hε_pos (haU t) (v t), ← map_add, sub_add_cancel]
  rw [hsplit]
  have h1 := norm_add_le (mollifierCommCLM ε (haU t) (u t - ι01 (v t)))
    ((symbolMollifierCLM 0 ε (w t) - w t) +
      ι00 (sobolevMap 1 (a t) (haU t) (v t - symbolMollifierCLM 1 ε (v t))))
  have h2 := norm_add_le (symbolMollifierCLM 0 ε (w t) - w t)
    (ι00 (sobolevMap 1 (a t) (haU t) (v t - symbolMollifierCLM 1 ε (v t))))
  linarith

end FriedrichsCommutator

end PaperLib.PseudodifferentialHyperbolic
