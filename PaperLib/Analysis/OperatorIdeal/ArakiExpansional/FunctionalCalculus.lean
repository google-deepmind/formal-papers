module

public import PaperLib.Analysis.OperatorIdeal.ArakiExpansional.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Laplace–Resolvent Identity and Araki's Perturbed Fourier Functional Calculus

Building on the spectral unitary group `LinearPMap.expUnitary` and Dyson simplex expansional
`LinearPMap.arakiExpansional` from `PaperLib.Analysis.OperatorIdeal.ArakiExpansional.Basic`,
this module establishes the Laplace–resolvent representation of the perturbed expansional and
constructs the analytic Fourier functional calculus `LinearPMap.arakiFuncCalc` (`f(D + t R)`) for
an unbounded self-adjoint operator `D` on a complex Hilbert space `H` perturbed by a bounded, not
necessarily self-adjoint or normal operator `R : H →L[ℂ] H`.

Specifically, we prove the half-line Laplace transform identities equating the exponentially damped
integrals of `expUnitary`, `arakiExpansionalTerm`, and `arakiExpansional` at negative times with
the unperturbed resolvent and its Neumann perturbation series, introduce the real-analytic Fourier
moment admissibility predicate `LinearPMap.IsArakiAdmissible`, define the Taylor operator
coefficients `LinearPMap.arakiFuncCalcTerm` and full perturbed calculus `LinearPMap.arakiFuncCalc`,
establish geometric operator-norm bounds and norm-convergent power-series expansions on the disk
`|t| * C * ‖R‖ < 1`, verify spectral evaluation at `t = 0` on eigenvectors, and provide concrete
Gaussian admissibility and Cauchy non-admissibility witnesses.

## Main declarations

* `LinearPMap.laplace_expUnitary_neg`, `LinearPMap.laplace_arakiExpansionalTerm_neg`,
  `LinearPMap.laplace_arakiExpansional_neg`: half-line Laplace transform identities expressing the
  unperturbed resolvent and Neumann-perturbed resolvent via negative-time Dyson expansionals.
* `LinearPMap.IsArakiAdmissible`, `LinearPMap.isArakiAdmissible_iff`,
  `LinearPMap.IsArakiAdmissible.integrable_mul_exp`: Fourier representation predicate with
  factorial `L¹` moment growth `∫ |fHat ξ| |ξ|^n ≤ C^(n+1) n!` and exponential moment integrability.
* `LinearPMap.arakiFuncCalcTerm`,
  `LinearPMap.norm_arakiFuncCalcTerm_le`: `n`-th Taylor operator coefficient of the perturbed
  functional calculus and its operator-norm bound `C^(n+1) ‖R‖^n`.
* `LinearPMap.arakiFuncCalc`, `LinearPMap.arakiFuncCalc_congr_ae`,
  `LinearPMap.norm_arakiFuncCalc_le`, `LinearPMap.summable_norm_arakiFuncCalcTerm`,
  `LinearPMap.hasSum_arakiFuncCalcTerm`, `LinearPMap.arakiFuncCalc_eq_tsum`,
  `LinearPMap.arakiFuncCalc_zero_apply_of_apply_eq_smul`: perturbed Araki functional calculus
  `f(D + t R)`, operator-norm bound `C / (1 - |t| C ‖R‖)`, norm-convergent perturbation series,
  and unperturbed eigenvector evaluation.
* `LinearPMap.arakiGaussianWeight`, `LinearPMap.isArakiAdmissible_gaussian`,
  `LinearPMap.not_isArakiAdmissible_cauchyWeight`: concrete Gaussian witness and Cauchy
  moment-divergence counterexample.

## References

* Alain Connes, Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral
  Action*, arXiv:2511.23257 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal NNReal Pointwise

namespace LinearPMap

/-! ### 1. Half-line Laplace–resolvent representation -/

private lemma integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ n * Real.exp (-τ)) (Ioi 0) ∧
      (∫ τ in Ioi (0 : ℝ), τ ^ n * Real.exp (-τ)) = (n.factorial : ℝ) := by
  have hint : IntegrableOn (fun τ : ℝ ↦ τ ^ n * Real.exp (-τ)) (Ioi 0) := by
    have h1 := integrableOn_rpow_mul_exp_neg_rpow (s := (n : ℝ)) (p := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one
    exact h1.congr_fun (fun τ _ ↦ by
      dsimp only; rw [Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi
  have hval : ∫ τ in Ioi (0 : ℝ), τ ^ n * Real.exp (-τ) = (n.factorial : ℝ) := by
    have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := 1)
      (by positivity) zero_lt_one
    rw [add_sub_cancel_right, div_one, Real.one_rpow, one_mul,
      Real.Gamma_nat_eq_factorial] at hg
    rw [← hg]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
      rw [Real.rpow_natCast, one_mul]
  exact ⟨hint, hval⟩

section LaplaceResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Laplace transform of the unperturbed unitary group:
`I • ∫ τ in Ioi 0, exp(-τ) • e^{-i τ D} x = -D.resolvent I x = (D - i)⁻¹ x`. -/
theorem laplace_expUnitary_neg (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (x : H) :
    I • (∫ τ in Ioi (0 : ℝ), Real.exp (-τ) • D.expUnitary hD (-τ) x) =
      -(D.resolvent I x) := by
  have hIm : (I : ℂ).im ≠ 0 := by simp
  set P := D.spectralPVM hD
  have hint_vec : ∀ v : H,
      Integrable (fun τ : ℝ ↦ Real.exp (-τ) • D.expUnitary hD (-τ) v)
        (volume.restrict (Ioi (0 : ℝ))) := fun v ↦ by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).mul_const ‖v‖)
      ((Real.continuous_exp.comp continuous_neg).smul
        ((continuous_expUnitary_apply D hD v).comp continuous_neg)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_expUnitary_apply]
  let L : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun v ↦ I • ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) • D.expUnitary hD (-τ) v
      map_add' := fun u v ↦ by
        simp_rw [ContinuousLinearMap.map_add, smul_add]
        rw [integral_add (hint_vec u) (hint_vec v), smul_add]
      map_smul' := fun c v ↦ by
        simp_rw [ContinuousLinearMap.map_smul, smul_comm (Real.exp _) c]
        rw [integral_smul, smul_comm]; rfl }
    1 fun v ↦ by
      change ‖I • ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) • D.expUnitary hD (-τ) v‖ ≤ 1 * ‖v‖
      rw [one_mul, norm_smul, Complex.norm_I, one_mul]
      calc
        ‖∫ τ in Ioi (0 : ℝ), Real.exp (-τ) • D.expUnitary hD (-τ) v‖
          ≤ ∫ τ in Ioi (0 : ℝ), ‖Real.exp (-τ) • D.expUnitary hD (-τ) v‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) * ‖v‖ :=
            setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_expUnitary_apply]
        _ = ‖v‖ := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  suffices hL : L = -D.resolvent I from congrArg (fun T : H →L[ℂ] H ↦ T x) hL
  refine ContinuousLinearMap.eq_of_diagonal L (-D.resolvent I) fun v ↦ ?_
  have hinnerL : ⟪v, L v⟫_ℂ =
      I * ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) * ⟪v, D.expUnitary hD (-τ) v⟫_ℂ := by
    change ⟪v, I • ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) • D.expUnitary hD (-τ) v⟫_ℂ = _
    rw [inner_smul_right]
    change I * (innerSL ℂ v) (∫ τ in Ioi (0 : ℝ), Real.exp (-τ) • D.expUnitary hD (-τ) v) = _
    rw [← (innerSL ℂ v).integral_comp_comm (hint_vec v)]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by simp
  rw [hinnerL]
  have hdiag_exp : ∀ τ : ℝ, ⟪v, D.expUnitary hD (-τ) v⟫_ℂ =
      ∫ r : ℝ, Complex.exp (-(I * (r : ℂ)) * (τ : ℂ)) ∂(P.diag v) := fun τ ↦ by
    rw [expUnitary_def, ← P.integral_diag_eq_inner_integral]
    exact integral_congr_ae (Eventually.of_forall fun r ↦ by
      rw [expUnitarySymbol_apply]; congr 1; push_cast; ring)
  simp_rw [hdiag_exp]
  set μIoi := volume.restrict (Ioi (0 : ℝ))
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      (Real.exp (-p.1) : ℂ) * Complex.exp (-(I * (p.2 : ℂ)) * (p.1 : ℂ)))
      (μIoi.prod (P.diag v)) := by
    refine Integrable.mono'
      (Integrable.mul_prod (integrableOn_exp_neg_Ioi 0) (integrable_const (1 : ℝ)))
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with p
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      show -(I * (p.2 : ℂ)) * (p.1 : ℂ) = ((-p.2 * p.1 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hfub : (∫ τ : ℝ, (Real.exp (-τ) : ℂ) *
        (∫ r : ℝ, Complex.exp (-(I * (r : ℂ)) * (τ : ℂ)) ∂(P.diag v)) ∂μIoi) =
      ∫ r : ℝ, (∫ τ : ℝ,
        (Real.exp (-τ) : ℂ) * Complex.exp (-(I * (r : ℂ)) * (τ : ℂ)) ∂μIoi) ∂(P.diag v) := by
    simp_rw [← integral_const_mul]; exact integral_integral_swap hprod_int
  rw [hfub, ← integral_const_mul]
  have hinner_res : ⟪v, (-D.resolvent I) v⟫_ℂ = ∫ r : ℝ, -(I - (r : ℂ))⁻¹ ∂(P.diag v) := by
    rw [_root_.neg_apply, inner_neg_right, ← spectralPVM_resolvent hD hIm,
      ← P.integral_diag_eq_inner_integral, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun r ↦ by simp)
  rw [hinner_res]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  have hexp_comb : ∀ τ : ℝ, (Real.exp (-τ) : ℂ) * Complex.exp (-(I * (r : ℂ)) * (τ : ℂ)) =
      Complex.exp ((-1 - I * (r : ℂ)) * (τ : ℂ)) := fun τ ↦ by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hexp_comb]
  have hre : (-1 - I * (r : ℂ)).re < 0 := by simp
  rw [show (∫ τ : ℝ, Complex.exp ((-1 - I * (r : ℂ)) * (τ : ℂ)) ∂μIoi) =
    ∫ τ in Ioi (0 : ℝ), Complex.exp ((-1 - I * (r : ℂ)) * (τ : ℂ)) from rfl,
    integral_exp_mul_complex_Ioi hre 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  have hden1 : -1 - I * (r : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this
  have hden2 : I - (r : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this
  field_simp [hden1, hden2]
  linear_combination -(1 : ℂ) * Complex.I_sq

/-- Termwise Laplace identity for `arakiExpansionalTerm`:
`I • ∫ τ in Ioi 0, exp(-τ) • E_n(-τ) x = -(D.resolvent I) ((R ∘L D.resolvent I)^n x)`,
equivalently `(-1)^(n+1) B_0 (R B_0)^n x` for `B_0 = -D.resolvent I = (D - i)⁻¹`. -/
theorem laplace_arakiExpansionalTerm_neg (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) :
    ∀ (n : ℕ) (x : H),
      I • (∫ τ in Ioi (0 : ℝ), Real.exp (-τ) • arakiExpansionalTerm D hD R (-τ) n x) =
        -(D.resolvent I (((R.comp (D.resolvent I)) ^ n) x))
  | 0, x => by
      simp only [arakiExpansionalTerm_zero, pow_zero, one_apply_eq_self]
      exact laplace_expUnitary_neg D hD x
  | n + 1, x => by
      have hconv : ∀ τ : ℝ, 0 < τ →
          arakiExpansionalTerm D hD R (-τ) (n + 1) x =
            (-I) • ∫ σ in Ioc (0 : ℝ) τ,
              D.expUnitary hD (-(τ - σ)) (R (arakiExpansionalTerm D hD R (-σ) n x)) := by
        intro τ hτ
        rw [arakiExpansionalTerm_succ_eq_intervalIntegral]
        have hneg := intervalIntegral.integral_comp_neg
          (fun u : ℝ ↦ D.expUnitary hD (-τ - u) (R (arakiExpansionalTerm D hD R u n x)))
          (a := (0 : ℝ)) (b := τ)
        simp only [neg_zero] at hneg
        rw [intervalIntegral.integral_symm (-τ) 0, _root_.smul_neg, ← _root_.neg_smul,
          ← hneg, intervalIntegral.integral_of_le hτ.le]
        exact congrArg ((-I) • ·) (setIntegral_congr_fun measurableSet_Ioc fun σ _ ↦ by
          congr 2; ring)
      have hstep :
          (∫ τ in Ioi (0 : ℝ), Real.exp (-τ) • arakiExpansionalTerm D hD R (-τ) (n + 1) x) =
          (-I) • ∫ τ in Ioi (0 : ℝ), ∫ σ in Ioc (0 : ℝ) τ,
            Real.exp (-τ) •
              D.expUnitary hD (-(τ - σ)) (R (arakiExpansionalTerm D hD R (-σ) n x)) := by
        rw [← integral_smul]
        exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
          rw [hconv τ hτ, smul_comm, ← integral_smul]
      rw [hstep, smul_smul, show I * -I = (1 : ℂ) by simp, one_smul]
      set Φ : ℝ × ℝ → H := fun q ↦
        Real.exp (-q.1) • D.expUnitary hD (-q.1)
          (R (Real.exp (-q.2) • arakiExpansionalTerm D hD R (-q.2) n x))
      have hΦ_cont : Continuous Φ := by
        dsimp only [Φ]
        refine (Real.continuous_exp.comp continuous_neg.fst').smul
          ((continuous_expUnitary_prod D hD).comp (continuous_neg.fst'.prodMk ?_))
        exact R.continuous.comp ((Real.continuous_exp.comp continuous_neg.snd').smul
          ((continuous_arakiExpansionalTerm_apply D hD R n x).comp continuous_neg.snd'))
      have hΦ_int : IntegrableOn Φ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
        have hσ_int : IntegrableOn
            (fun σ : ℝ ↦ Real.exp (-σ) * ((σ * ‖R‖) ^ n / (n.factorial : ℝ) * (‖R‖ * ‖x‖)))
            (Ioi 0) :=
          IntegrableOn.congr_fun
            ((integrableOn_pow_mul_exp_neg_Ioi n).1.const_mul
              ((‖R‖ ^ n / (n.factorial : ℝ)) * (‖R‖ * ‖x‖)))
            (fun σ _ ↦ by rw [mul_pow]; ring) measurableSet_Ioi
        have hprod_maj : Integrable
            (fun p : ℝ × ℝ ↦ Real.exp (-p.1) *
              (Real.exp (-p.2) * ((p.2 * ‖R‖) ^ n / (n.factorial : ℝ) * (‖R‖ * ‖x‖))))
            ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
          rw [← Measure.prod_restrict]
          exact Integrable.mul_prod (integrableOn_exp_neg_Ioi 0) hσ_int
        refine Integrable.mono' hprod_maj hΦ_cont.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
          with ⟨ρ, σ⟩ ⟨_, hσ⟩
        dsimp only [Φ]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_expUnitary_apply,
          R.map_smul_of_tower, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc
          Real.exp (-ρ) * (Real.exp (-σ) * ‖R (arakiExpansionalTerm D hD R (-σ) n x)‖)
            ≤ Real.exp (-ρ) * (Real.exp (-σ) *
                (‖R‖ * (((|-σ| * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖))) := by
                gcongr
                exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                  ((ContinuousLinearMap.le_opNorm _ x).trans
                    (mul_le_mul_of_nonneg_right (norm_arakiExpansionalTerm_le D hD R (-σ) n)
                      (norm_nonneg x))) (norm_nonneg R))
          _ = Real.exp (-ρ) *
                (Real.exp (-σ) * ((σ * ‖R‖) ^ n / (n.factorial : ℝ) * (‖R‖ * ‖x‖))) := by
                rw [abs_neg, abs_of_nonneg hσ.out.le]; ring
      have hswap :
          (∫ τ in Ioi (0 : ℝ), ∫ σ in Ioc (0 : ℝ) τ,
            Real.exp (-τ) •
              D.expUnitary hD (-(τ - σ)) (R (arakiExpansionalTerm D hD R (-σ) n x))) =
          ∫ σ in Ioi (0 : ℝ), ∫ ρ in Ioi (0 : ℝ), Φ (ρ, σ) := by
        set G : ℝ × ℝ → H := fun p ↦ Real.exp (-p.2) •
          D.expUnitary hD (-(p.2 - p.1)) (R (arakiExpansionalTerm D hD R (-p.1) n x))
        let shear : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
          { toFun := fun q ↦ (q.1, q.2 + q.1)
            invFun := fun p ↦ (p.1, p.2 - p.1)
            left_inv := fun ⟨σ, ρ⟩ ↦ by simp
            right_inv := fun ⟨σ, τ⟩ ↦ by simp
            measurable_toFun := measurable_fst.prodMk (measurable_snd.add measurable_fst)
            measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
        have hshear_mp : MeasurePreserving shear volume volume :=
          (MeasurePreserving.id volume).skew_product (measurable_snd.add measurable_fst)
            (Eventually.of_forall fun σ ↦ (measurePreserving_add_right volume σ).map_eq)
        set T : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
        have hTm : MeasurableSet T :=
          (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_fst measurable_snd)
        have hpreT : shear ⁻¹' T = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
          ext ⟨σ, ρ⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, T, Set.mem_ofPred_eq, shear,
            MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
        have hG_comp : ∀ q : ℝ × ℝ, G (shear q) = Φ (q.2, q.1) := fun ⟨σ, ρ⟩ ↦ by
          dsimp only [G, Φ, shear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          rw [show -(ρ + σ) = -ρ + -σ by ring, Real.exp_add, show -(ρ + σ - σ) = -ρ by ring,
            mul_smul, ← (D.expUnitary hD (-ρ)).map_smul_of_tower, ← R.map_smul_of_tower]
        have hΦ_swap_int : IntegrableOn (fun q : ℝ × ℝ ↦ Φ (q.2, q.1))
            (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := hΦ_int.swap
        have hGT_int : IntegrableOn G T := by
          have := (hshear_mp.integrableOn_comp_preimage shear.measurableEmbedding (f := G)
            (s := T)).1
          rw [hpreT] at this
          exact this (hΦ_swap_int.congr_fun (fun q _ ↦ (hG_comp q).symm)
            (measurableSet_Ioi.prod measurableSet_Ioi))
        calc
          (∫ τ in Ioi (0 : ℝ), ∫ σ in Ioc (0 : ℝ) τ, G (σ, τ))
            = ∫ τ, ∫ σ, T.indicator G (σ, τ) := by
                rw [← integral_indicator measurableSet_Ioi]
                refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
                by_cases hτ : 0 < τ
                · rw [indicator_of_mem hτ, integral_Ioc_eq_integral_Ioo,
                    ← integral_indicator measurableSet_Ioo]
                  refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
                  by_cases hσ : σ ∈ Ioo (0 : ℝ) τ
                  · simp [T, hσ.1, hσ.2]
                  · have hnot : (σ, τ) ∉ T := fun h ↦ hσ ⟨h.1, h.2⟩
                    simp [hσ, hnot]
                · rw [indicator_of_notMem hτ]
                  refine (integral_eq_zero_of_ae (Eventually.of_forall fun σ ↦ ?_)).symm
                  have hnot : (σ, τ) ∉ T := fun h ↦ hτ (h.1.trans h.2)
                  simp [hnot]
          _ = ∫ p, T.indicator G p :=
                (integral_prod_symm _ ((integrable_indicator_iff hTm).2 hGT_int)).symm
          _ = ∫ p in T, G p := integral_indicator hTm
          _ = ∫ q in shear ⁻¹' T, G (shear q) :=
                (hshear_mp.setIntegral_preimage_emb shear.measurableEmbedding G T).symm
          _ = ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), Φ (q.2, q.1) := by
                rw [hpreT]; simp_rw [hG_comp]
          _ = ∫ σ in Ioi (0 : ℝ), ∫ ρ in Ioi (0 : ℝ), Φ (ρ, σ) :=
                setIntegral_prod (fun q : ℝ × ℝ ↦ Φ (q.2, q.1)) hΦ_swap_int
      rw [hswap]
      have hfub_out : (∫ σ in Ioi (0 : ℝ), ∫ ρ in Ioi (0 : ℝ), Φ (ρ, σ)) =
          ∫ ρ in Ioi (0 : ℝ), ∫ σ in Ioi (0 : ℝ), Φ (ρ, σ) := by
        have hΦ_prod : Integrable Φ
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
          rw [Measure.prod_restrict]; exact hΦ_int
        exact (integral_integral_swap hΦ_prod).symm
      rw [hfub_out]
      have hσ_int_vec : Integrable
          (fun σ : ℝ ↦ Real.exp (-σ) • arakiExpansionalTerm D hD R (-σ) n x)
          (volume.restrict (Ioi (0 : ℝ))) := by
        have hmaj : IntegrableOn
            (fun σ : ℝ ↦ Real.exp (-σ) * (((σ * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖)) (Ioi 0) :=
          IntegrableOn.congr_fun
            ((integrableOn_pow_mul_exp_neg_Ioi n).1.const_mul
              ((‖R‖ ^ n / (n.factorial : ℝ)) * ‖x‖))
            (fun σ _ ↦ by rw [mul_pow]; ring) measurableSet_Ioi
        refine Integrable.mono' hmaj
          (((Real.continuous_exp.comp continuous_neg).smul
            ((continuous_arakiExpansionalTerm_apply D hD R n x).comp
              continuous_neg)).aestronglyMeasurable.restrict) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ x).trans
          (mul_le_mul_of_nonneg_right
            (by simpa [abs_of_pos hσ] using norm_arakiExpansionalTerm_le D hD R (-σ) n)
            (norm_nonneg x))) (Real.exp_nonneg _)
      set y : H := ∫ σ in Ioi (0 : ℝ), Real.exp (-σ) • arakiExpansionalTerm D hD R (-σ) n x
      have hpull : ∀ ρ : ℝ, (∫ σ in Ioi (0 : ℝ), Φ (ρ, σ)) =
          Real.exp (-ρ) • D.expUnitary hD (-ρ) (R y) := fun ρ ↦ by
        dsimp only [Φ]
        rw [integral_smul]
        congr 1
        change (∫ σ in Ioi (0 : ℝ), ((D.expUnitary hD (-ρ)).comp R)
          (Real.exp (-σ) • arakiExpansionalTerm D hD R (-σ) n x)) =
          ((D.expUnitary hD (-ρ)).comp R) y
        exact ((D.expUnitary hD (-ρ)).comp R).integral_comp_comm hσ_int_vec
      simp_rw [hpull]
      have hy_eq : y = (-I) • (-(D.resolvent I (((R.comp (D.resolvent I)) ^ n) x))) := by
        have h1 := congrArg ((-I) • ·) (laplace_arakiExpansionalTerm_neg D hD R n x)
        rwa [smul_smul, show (-I : ℂ) * I = 1 by simp, one_smul] at h1
      have hrho_eq : (∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ) • D.expUnitary hD (-ρ) (R y)) =
          (-I) • (-(D.resolvent I (R y))) := by
        have h1 := congrArg ((-I) • ·) (laplace_expUnitary_neg D hD (R y))
        rwa [smul_smul, show (-I : ℂ) * I = 1 by simp, one_smul] at h1
      rw [hrho_eq, hy_eq]
      simp only [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_neg, _root_.smul_neg,
        neg_neg, smul_smul, show (-I : ℂ) * (-I) = -1 by simp, neg_one_smul, pow_succ']
      rfl

/-- Laplace–resolvent representation of Araki's Dyson expansional: writing
`B_0 = -D.resolvent I = (D - i)⁻¹`, for `|t| * ‖R‖ < 1` the operator `1 + t • (R ∘L B_0)` is
invertible in `H →L[ℂ] H` and
`I • ∫ τ in Ioi 0, exp(-τ) • arakiExpansional D hD R t (-τ) x` equals
`(B_0 ∘L Ring.inverse (1 + t • (R ∘L B_0))) x`. -/
theorem laplace_arakiExpansional_neg (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {t : ℝ} (ht : |t| * ‖R‖ < 1) (x : H) :
    I • (∫ τ in Ioi (0 : ℝ), Real.exp (-τ) • arakiExpansional D hD R t (-τ) x) =
      ((-D.resolvent I).comp (Ring.inverse (1 + (t : ℂ) • (R.comp (-D.resolvent I))))) x := by
  set B₀ : H →L[ℂ] H := -D.resolvent I
  have hB₀_norm : ‖B₀‖ ≤ 1 := by
    rw [norm_neg]; simpa using hD.norm_resolvent_le (z := I) (by simp)
  have hnorm_tRB : ‖-((t : ℂ) • (R.comp B₀))‖ < 1 := by
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |t| * ‖R.comp B₀‖ ≤ |t| * (‖R‖ * ‖B₀‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le R B₀) (abs_nonneg t)
      _ ≤ |t| * (‖R‖ * 1) := by gcongr
      _ = |t| * ‖R‖ := by ring
      _ < 1 := ht
  let g : ℕ → ℝ → H := fun n τ ↦
    Real.exp (-τ) • (t ^ n • arakiExpansionalTerm D hD R (-τ) n x)
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦
    ((Real.continuous_exp.comp continuous_neg).smul
      (continuous_const.smul
        ((continuous_arakiExpansionalTerm_apply D hD R n x).comp
          continuous_neg))).aestronglyMeasurable.restrict
  let u : ℕ → ℝ → ℝ := fun n τ ↦
    Real.exp (-τ) * (((|t| * τ * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖)
  have hg_bound : ∀ n, ∀ᵐ τ ∂(volume.restrict (Ioi (0 : ℝ))), ‖g n τ‖ ≤ u n τ := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    dsimp only [g, u]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_smul, Real.norm_eq_abs, abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    calc
      |t| ^ n * ‖arakiExpansionalTerm D hD R (-τ) n x‖
        ≤ |t| ^ n * (((|-τ| * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ x).trans
              (mul_le_mul_of_nonneg_right (norm_arakiExpansionalTerm_le D hD R (-τ) n)
                (norm_nonneg x))) (by positivity)
      _ = ((|t| * τ * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖ := by
          rw [abs_neg, abs_of_pos hτ, ← mul_assoc, ← mul_div_assoc, ← mul_pow, mul_assoc]
  have hu_int : ∀ n, IntegrableOn (u n) (Ioi 0) := fun n ↦
    IntegrableOn.congr_fun
      ((integrableOn_pow_mul_exp_neg_Ioi n).1.const_mul
        (((|t| * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖))
      (fun τ _ ↦ by
        dsimp only [u]; rw [show |t| * τ * ‖R‖ = (|t| * ‖R‖) * τ by ring, mul_pow]; ring)
      measurableSet_Ioi
  have hg_int : ∀ n, Integrable (g n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦
    Integrable.mono' (hu_int n) (hg_meas n) (hg_bound n)
  have hu_sum : Summable (fun n ↦ ∫ τ in Ioi (0 : ℝ), u n τ) := by
    have heval : ∀ n : ℕ, ∫ τ in Ioi (0 : ℝ), u n τ = (|t| * ‖R‖) ^ n * ‖x‖ := fun n ↦ by
      have hfn : EqOn (u n)
          (fun τ : ℝ ↦ (((|t| * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖) * (τ ^ n * Real.exp (-τ)))
          (Ioi 0) := fun τ _ ↦ by
        dsimp only [u]; rw [show |t| * τ * ‖R‖ = (|t| * ‖R‖) * τ by ring, mul_pow]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hfn, integral_const_mul,
        (integrableOn_pow_mul_exp_neg_Ioi n).2]
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hfac_ne]
    simp_rw [heval]
    exact (summable_geometric_of_lt_one (by positivity) ht).mul_right ‖x‖
  have hg_norm_sum : Summable (fun n ↦ ∫ τ in Ioi (0 : ℝ), ‖g n τ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ integral_mono_ae (hg_int n).norm (hu_int n) (hg_bound n)) hu_sum
  have htsum_pt : (fun τ : ℝ ↦ ∑' n, g n τ) =
      fun τ ↦ Real.exp (-τ) • arakiExpansional D hD R t (-τ) x := funext fun τ ↦
    (((hasSum_arakiExpansionalTerm D hD R t (-τ)).mapL
      (ContinuousLinearMap.apply ℂ H x)).const_smul (Real.exp (-τ))).tsum_eq
  have hdom_I : I • (∫ τ in Ioi (0 : ℝ), Real.exp (-τ) • arakiExpansional D hD R t (-τ) x) =
      ∑' n, I • ∫ τ in Ioi (0 : ℝ), g n τ := by
    rw [← htsum_pt]
    exact ((hasSum_integral_of_summable_integral_norm hg_int hg_norm_sum).const_smul I).tsum_eq.symm
  rw [hdom_I]
  have hgeom : Ring.inverse (1 + (t : ℂ) • (R.comp B₀)) =
      ∑' n : ℕ, (-((t : ℂ) • (R.comp B₀))) ^ n := by
    rw [show 1 + (t : ℂ) • (R.comp B₀) = 1 - (-((t : ℂ) • (R.comp B₀))) by abel]
    exact NormedRing.inverse_one_sub _ hnorm_tRB
  have hgeom_sum : Summable (fun n : ℕ ↦ (-((t : ℂ) • (R.comp B₀))) ^ n) :=
    summable_geometric_of_norm_lt_one hnorm_tRB
  have hgeom_app : B₀ ((Ring.inverse (1 + (t : ℂ) • (R.comp B₀))) x) =
      ∑' n : ℕ, B₀ (((-((t : ℂ) • (R.comp B₀))) ^ n) x) := by
    rw [hgeom]
    exact (((hgeom_sum.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)).mapL B₀).tsum_eq).symm
  rw [ContinuousLinearMap.comp_apply, hgeom_app]
  refine tsum_congr fun n ↦ ?_
  dsimp only [g]
  have hpull_t : (∫ τ in Ioi (0 : ℝ),
        Real.exp (-τ) • (t ^ n • arakiExpansionalTerm D hD R (-τ) n x)) =
      t ^ n • ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) • arakiExpansionalTerm D hD R (-τ) n x := by
    simp_rw [smul_comm (Real.exp (-_)) (t ^ n)]; exact integral_smul (t ^ n) _
  rw [hpull_t, smul_comm I (t ^ n), laplace_arakiExpansionalTerm_neg D hD R n x]
  have hRB : R.comp B₀ = -(R.comp (D.resolvent I)) := by ext v; simp [B₀]
  have hpow_neg : (-((t : ℂ) • (R.comp B₀))) ^ n =
      (t : ℂ) ^ n • (R.comp (D.resolvent I)) ^ n := by rw [hRB, _root_.smul_neg, neg_neg, smul_pow]
  rw [hpow_neg]; simp [B₀, ← Complex.coe_smul]

end LaplaceResolvent

/-! ### 2. Analytic Fourier admissibility and exponential moment bounds -/

/-- Araki Fourier admissibility: `f : ℝ → ℂ` is represented by `fHat : ℝ → ℂ` with analytic
moment growth constant `C ≥ 1` when `f x = ∫ ξ, fHat ξ * exp(i ξ x)` for all `x : ℝ` and every
moment `ξ ↦ ‖fHat ξ‖ * |ξ| ^ n` is integrable with `∫ ξ, ‖fHat ξ‖ * |ξ| ^ n ≤ C ^ (n + 1) * n!`. -/
def IsArakiAdmissible (f fHat : ℝ → ℂ) (C : ℝ) : Prop :=
  1 ≤ C ∧
  (∀ x : ℝ, f x = ∫ ξ : ℝ, fHat ξ * Complex.exp (I * (ξ : ℂ) * (x : ℂ))) ∧
  (∀ n : ℕ, Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * |ξ| ^ n) ∧
    (∫ ξ : ℝ, ‖fHat ξ‖ * |ξ| ^ n) ≤ C ^ (n + 1) * (n.factorial : ℝ)) ∧
  AEStronglyMeasurable fHat volume

@[simp, grind =]
theorem isArakiAdmissible_iff {f fHat : ℝ → ℂ} {C : ℝ} :
    IsArakiAdmissible f fHat C ↔
      1 ≤ C ∧
      (∀ x : ℝ, f x = ∫ ξ : ℝ, fHat ξ * Complex.exp (I * (ξ : ℂ) * (x : ℂ))) ∧
      (∀ n : ℕ, Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * |ξ| ^ n) ∧
        (∫ ξ : ℝ, ‖fHat ξ‖ * |ξ| ^ n) ≤ C ^ (n + 1) * (n.factorial : ℝ)) ∧
      AEStronglyMeasurable fHat volume := (Iff.rfl)

namespace IsArakiAdmissible

/-- Lower bound `1 ≤ C` on the admissibility constant. -/
theorem one_le {f fHat : ℝ → ℂ} {C : ℝ} (h : IsArakiAdmissible f fHat C) : 1 ≤ C := h.1

/-- Strict positivity `0 < C` of the admissibility constant. -/
theorem pos {f fHat : ℝ → ℂ} {C : ℝ} (h : IsArakiAdmissible f fHat C) : 0 < C :=
  zero_lt_one.trans_le h.one_le

/-- Pointwise Fourier integral representation `f x = ∫ ξ, fHat ξ * exp(i ξ x)`. -/
theorem fourier_eq {f fHat : ℝ → ℂ} {C : ℝ} (h : IsArakiAdmissible f fHat C) (x : ℝ) :
    f x = ∫ ξ : ℝ, fHat ξ * Complex.exp (I * (ξ : ℂ) * (x : ℂ)) := h.2.1 x

/-- Integrability of the `n`-th absolute Fourier moment `ξ ↦ ‖fHat ξ‖ * |ξ| ^ n`. -/
theorem integrable_moment {f fHat : ℝ → ℂ} {C : ℝ} (h : IsArakiAdmissible f fHat C) (n : ℕ) :
    Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * |ξ| ^ n) := (h.2.2.1 n).1

/-- Factorial upper bound `∫ ξ, ‖fHat ξ‖ * |ξ| ^ n ≤ C ^ (n + 1) * n!` on the `n`-th moment. -/
theorem integral_moment_le {f fHat : ℝ → ℂ} {C : ℝ} (h : IsArakiAdmissible f fHat C) (n : ℕ) :
    (∫ ξ : ℝ, ‖fHat ξ‖ * |ξ| ^ n) ≤ C ^ (n + 1) * (n.factorial : ℝ) := (h.2.2.1 n).2

/-- Almost-everywhere strong measurability of the Fourier weight `fHat`. -/
theorem aestronglyMeasurable {f fHat : ℝ → ℂ} {C : ℝ} (h : IsArakiAdmissible f fHat C) :
    AEStronglyMeasurable fHat volume := h.2.2.2

/-- Integrability of `fHat` on `ℝ` (`n = 0` moment). -/
theorem integrable_fHat {f fHat : ℝ → ℂ} {C : ℝ} (h : IsArakiAdmissible f fHat C) :
    Integrable fHat := by
  rw [← integrable_norm_iff h.aestronglyMeasurable]
  simpa using h.integrable_moment 0

/-- Monotonicity of `IsArakiAdmissible` in the growth constant `C ≤ C'`. -/
theorem mono {f fHat : ℝ → ℂ} {C C' : ℝ} (h : IsArakiAdmissible f fHat C) (hCC' : C ≤ C') :
    IsArakiAdmissible f fHat C' :=
  ⟨h.one_le.trans hCC', h.fourier_eq, fun n ↦ ⟨h.integrable_moment n,
    (h.integral_moment_le n).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h.pos.le hCC' (n + 1)) (Nat.cast_nonneg _))⟩, h.aestronglyMeasurable⟩

/-- Exponential integrability of `‖fHat ξ‖ * exp(α * |ξ|)` whenever `0 ≤ α` and `α * C < 1`. -/
theorem integrable_mul_exp {f fHat : ℝ → ℂ} {C α : ℝ} (h : IsArakiAdmissible f fHat C)
    (hα0 : 0 ≤ α) (hα : α * C < 1) :
    Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * Real.exp (α * |ξ|)) ∧
      (∫ ξ : ℝ, ‖fHat ξ‖ * Real.exp (α * |ξ|)) ≤ C / (1 - α * C) := by
  have hC0 : 0 < C := h.pos
  let g : ℕ → ℝ → ℝ := fun n ξ ↦ ‖fHat ξ‖ * ((α * |ξ|) ^ n / (n.factorial : ℝ))
  have hg_int : ∀ n, Integrable (g n) := fun n ↦ by
    have hfn : g n = fun ξ ↦ (α ^ n / (n.factorial : ℝ)) * (‖fHat ξ‖ * |ξ| ^ n) := by
      ext ξ; dsimp only [g]; rw [mul_pow]; ring
    rw [hfn]; exact (h.integrable_moment n).const_mul _
  have hg_norm : ∀ n, ∫ ξ, ‖g n ξ‖ ≤ C * (α * C) ^ n := fun n ↦ by
    have hnn : ∀ ξ, ‖g n ξ‖ = (α ^ n / (n.factorial : ℝ)) * (‖fHat ξ‖ * |ξ| ^ n) := fun ξ ↦ by
      dsimp only [g]; rw [Real.norm_of_nonneg (by positivity), mul_pow]; ring
    simp_rw [hnn]; rw [integral_const_mul]
    calc
      (α ^ n / (n.factorial : ℝ)) * (∫ ξ, ‖fHat ξ‖ * |ξ| ^ n)
        ≤ (α ^ n / (n.factorial : ℝ)) * (C ^ (n + 1) * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (h.integral_moment_le n) (by positivity)
      _ = C * (α * C) ^ n := by
          have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          rw [pow_succ', mul_pow]; field_simp [hfac]
  have hsum_int : Summable (fun n ↦ ∫ ξ, ‖g n ξ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hg_norm
      ((summable_geometric_of_lt_one (by positivity) hα).mul_left C)
  have hpt : ∀ ξ : ℝ, HasSum (fun n ↦ g n ξ) (‖fHat ξ‖ * Real.exp (α * |ξ|)) := fun ξ ↦ by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (α * |ξ|)).hasSum.mul_left ‖fHat ξ‖
  have htsum_eq : (fun ξ : ℝ ↦ ∑' n, g n ξ) = fun ξ ↦ ‖fHat ξ‖ * Real.exp (α * |ξ|) :=
    funext fun ξ ↦ (hpt ξ).tsum_eq
  have hint_tot : Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * Real.exp (α * |ξ|)) := by
    refine ⟨h.aestronglyMeasurable.norm.mul (Continuous.aestronglyMeasurable (by fun_prop)), ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [← (hpt _).tsum_eq]
    refine (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_lt ?_
    rw [lintegral_tsum fun n ↦ (hg_int n).1.eNorm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg_int _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_int]
    exact ENNReal.ofReal_lt_top
  have hint_eq := hasSum_integral_of_summable_integral_norm hg_int hsum_int
  rw [htsum_eq] at hint_eq
  refine ⟨hint_tot, ?_⟩
  rw [← hint_eq.tsum_eq]
  calc
    (∑' n, ∫ ξ, g n ξ)
      ≤ ∑' n, ∫ ξ, ‖g n ξ‖ :=
        Summable.tsum_le_tsum (fun n ↦ (le_abs_self _).trans
          (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm (g n)))
          hint_eq.summable hsum_int
    _ ≤ ∑' n, C * (α * C) ^ n :=
        Summable.tsum_le_tsum hg_norm hsum_int
          ((summable_geometric_of_lt_one (by positivity) hα).mul_left C)
    _ = C / (1 - α * C) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hα, div_eq_mul_inv]

end IsArakiAdmissible

/-! ### 3. Perturbed Araki Fourier functional calculus -/

section ArakiFuncCalc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def arakiFuncCalcTermRaw (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (fHat : ℝ → ℂ) (n : ℕ) (x : H) : H :=
  ∫ ξ : ℝ, fHat ξ • arakiExpansionalTerm D hD R ξ n x

private lemma arakiFuncCalcTermRaw_def (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (fHat : ℝ → ℂ) (n : ℕ) (x : H) :
    arakiFuncCalcTermRaw D hD R fHat n x =
      ∫ ξ : ℝ, fHat ξ • arakiExpansionalTerm D hD R ξ n x := (rfl)

private lemma norm_smul_arakiExpansionalTerm_le (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (fHat : ℝ → ℂ) (n : ℕ) (x : H) (ξ : ℝ) :
    ‖fHat ξ • arakiExpansionalTerm D hD R ξ n x‖ ≤
      (‖R‖ ^ n / (n.factorial : ℝ) * ‖x‖) * (‖fHat ξ‖ * |ξ| ^ n) := by
  rw [norm_smul]
  calc
    ‖fHat ξ‖ * ‖arakiExpansionalTerm D hD R ξ n x‖
      ≤ ‖fHat ξ‖ * (((|ξ| * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ x).trans
          (mul_le_mul_of_nonneg_right (norm_arakiExpansionalTerm_le D hD R ξ n) (norm_nonneg x)))
          (norm_nonneg _)
    _ = (‖R‖ ^ n / (n.factorial : ℝ) * ‖x‖) * (‖fHat ξ‖ * |ξ| ^ n) := by rw [mul_pow]; ring

private lemma integrable_arakiFuncCalcTerm_of_moment (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {fHat : ℝ → ℂ} (hf_meas : AEStronglyMeasurable fHat volume) {n : ℕ}
    (hmom : Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * |ξ| ^ n)) (x : H) :
    Integrable (fun ξ : ℝ ↦ fHat ξ • arakiExpansionalTerm D hD R ξ n x) :=
  Integrable.mono' (hmom.const_mul (‖R‖ ^ n / (n.factorial : ℝ) * ‖x‖))
    (hf_meas.smul (continuous_arakiExpansionalTerm_apply D hD R n x).aestronglyMeasurable)
    (Eventually.of_forall (norm_smul_arakiExpansionalTerm_le D hD R fHat n x))

private lemma norm_arakiFuncCalcTermRaw_le (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {fHat : ℝ → ℂ} (hf_meas : AEStronglyMeasurable fHat volume) {n : ℕ}
    (hmom : Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * |ξ| ^ n)) (x : H) :
    ‖arakiFuncCalcTermRaw D hD R fHat n x‖ ≤
      ((‖R‖ ^ n / (n.factorial : ℝ)) * ∫ ξ : ℝ, ‖fHat ξ‖ * |ξ| ^ n) * ‖x‖ := by
  rw [arakiFuncCalcTermRaw_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (integrable_arakiFuncCalcTerm_of_moment D hD R hf_meas hmom x).norm
    (hmom.const_mul _) (norm_smul_arakiExpansionalTerm_le D hD R fHat n x)).trans_eq ?_
  rw [integral_const_mul]; ring

/-- The `n`-th Taylor operator coefficient `arakiFuncCalcTerm D hD R fHat n : H →L[ℂ] H` of the
perturbed Araki functional calculus, equal to `x ↦ ∫ ξ, fHat ξ • E_n(D, R; ξ) x` when the `n`-th
Fourier moment is integrable (and `0` otherwise). -/
def arakiFuncCalcTerm (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (fHat : ℝ → ℂ) (n : ℕ) : H →L[ℂ] H :=
  @dite _ (AEStronglyMeasurable fHat volume ∧ Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * |ξ| ^ n))
    (Classical.propDecidable _)
    (fun h ↦ LinearMap.mkContinuous
      { toFun := arakiFuncCalcTermRaw D hD R fHat n
        map_add' := fun x y ↦ by
          simp_rw [arakiFuncCalcTermRaw_def, ContinuousLinearMap.map_add, smul_add]
          exact integral_add (integrable_arakiFuncCalcTerm_of_moment D hD R h.1 h.2 x)
            (integrable_arakiFuncCalcTerm_of_moment D hD R h.1 h.2 y)
        map_smul' := fun c x ↦ by
          simp_rw [arakiFuncCalcTermRaw_def, ContinuousLinearMap.map_smul, smul_comm (fHat _) c]
          rw [integral_smul]; rfl }
      ((‖R‖ ^ n / (n.factorial : ℝ)) * ∫ ξ : ℝ, ‖fHat ξ‖ * |ξ| ^ n)
      (norm_arakiFuncCalcTermRaw_le D hD R h.1 h.2))
    (fun _ ↦ 0)

/-- Unfolding characterization of `LinearPMap.arakiFuncCalcTerm` on moment-integrable weights. -/
theorem arakiFuncCalcTerm_apply_of_integrable (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {fHat : ℝ → ℂ} (hf_meas : AEStronglyMeasurable fHat volume) {n : ℕ}
    (hmom : Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * |ξ| ^ n)) (x : H) :
    arakiFuncCalcTerm D hD R fHat n x =
      ∫ ξ : ℝ, fHat ξ • arakiExpansionalTerm D hD R ξ n x := by
  have hcond : AEStronglyMeasurable fHat volume ∧ Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * |ξ| ^ n) :=
    ⟨hf_meas, hmom⟩
  simp [arakiFuncCalcTerm, hcond, arakiFuncCalcTermRaw_def]

/-- Integral evaluation of `LinearPMap.arakiFuncCalcTerm` under `IsArakiAdmissible`. -/
theorem arakiFuncCalcTerm_apply {f fHat : ℝ → ℂ} {C : ℝ} (hf : IsArakiAdmissible f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) (n : ℕ) (x : H) :
    arakiFuncCalcTerm D hD R fHat n x =
      ∫ ξ : ℝ, fHat ξ • arakiExpansionalTerm D hD R ξ n x :=
  arakiFuncCalcTerm_apply_of_integrable D hD R hf.aestronglyMeasurable (hf.integrable_moment n) x

/-- Operator norm bound `‖arakiFuncCalcTerm D hD R fHat n‖ ≤ C ^ (n + 1) * ‖R‖ ^ n` for an
`IsArakiAdmissible` symbol. -/
theorem norm_arakiFuncCalcTerm_le {f fHat : ℝ → ℂ} {C : ℝ} (hf : IsArakiAdmissible f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) (n : ℕ) :
    ‖arakiFuncCalcTerm D hD R fHat n‖ ≤ C ^ (n + 1) * ‖R‖ ^ n := by
  have hC0 : 0 < C := hf.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [arakiFuncCalcTerm_apply hf D hD R n x, ← arakiFuncCalcTermRaw_def]
  refine (norm_arakiFuncCalcTermRaw_le D hD R hf.aestronglyMeasurable
    (hf.integrable_moment n) x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  calc
    (‖R‖ ^ n / (n.factorial : ℝ)) * (∫ ξ : ℝ, ‖fHat ξ‖ * |ξ| ^ n)
      ≤ (‖R‖ ^ n / (n.factorial : ℝ)) * (C ^ (n + 1) * (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hf.integral_moment_le n) (by positivity)
    _ = C ^ (n + 1) * ‖R‖ ^ n := by
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hfac]

private def arakiFuncCalcRaw (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (fHat : ℝ → ℂ) (t : ℝ) (x : H) : H :=
  ∫ ξ : ℝ, fHat ξ • arakiExpansional D hD R t ξ x

private lemma arakiFuncCalcRaw_def (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (fHat : ℝ → ℂ) (t : ℝ) (x : H) :
    arakiFuncCalcRaw D hD R fHat t x =
      ∫ ξ : ℝ, fHat ξ • arakiExpansional D hD R t ξ x := (rfl)

private lemma norm_smul_arakiExpansional_le (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (fHat : ℝ → ℂ) (t : ℝ) (x : H) (ξ : ℝ) :
    ‖fHat ξ • arakiExpansional D hD R t ξ x‖ ≤
      (‖fHat ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|)) * ‖x‖ := by
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right
      (by simpa [mul_comm |ξ| ‖R‖, mul_assoc] using norm_arakiExpansional_le D hD R t ξ)
      (norm_nonneg x))) (norm_nonneg _)

private lemma integrable_arakiFuncCalc_of_exp (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {fHat : ℝ → ℂ} (hf_meas : AEStronglyMeasurable fHat volume) {t : ℝ}
    (hexp : Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|))) (x : H) :
    Integrable (fun ξ : ℝ ↦ fHat ξ • arakiExpansional D hD R t ξ x) :=
  Integrable.mono' (hexp.mul_const ‖x‖)
    (hf_meas.smul (continuous_arakiExpansional_apply D hD R t x).aestronglyMeasurable)
    (Eventually.of_forall (norm_smul_arakiExpansional_le D hD R fHat t x))

private lemma norm_arakiFuncCalcRaw_le (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {fHat : ℝ → ℂ} (hf_meas : AEStronglyMeasurable fHat volume) {t : ℝ}
    (hexp : Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|))) (x : H) :
    ‖arakiFuncCalcRaw D hD R fHat t x‖ ≤
      (∫ ξ : ℝ, ‖fHat ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|)) * ‖x‖ := by
  rw [arakiFuncCalcRaw_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (integral_mono (integrable_arakiFuncCalc_of_exp D hD R hf_meas hexp x).norm
    (hexp.mul_const ‖x‖) (norm_smul_arakiExpansional_le D hD R fHat t x)).trans_eq
    (integral_mul_const _ _)

/-- Perturbed Araki Fourier functional calculus `arakiFuncCalc D hD R fHat t : H →L[ℂ] H`
(`f(D + t R)`), defined by `x ↦ ∫ ξ, fHat ξ • arakiExpansional D hD R t ξ x` whenever
`ξ ↦ ‖fHat ξ‖ * exp(|t| * ‖R‖ * |ξ|)` is integrable (in particular whenever
`IsArakiAdmissible f fHat C` and `|t| * C * ‖R‖ < 1`), and `0` otherwise. -/
def arakiFuncCalc (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (fHat : ℝ → ℂ) (t : ℝ) : H →L[ℂ] H :=
  @dite _
    (AEStronglyMeasurable fHat volume ∧
      Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|)))
    (Classical.propDecidable _)
    (fun h ↦ LinearMap.mkContinuous
      { toFun := arakiFuncCalcRaw D hD R fHat t
        map_add' := fun x y ↦ by
          simp_rw [arakiFuncCalcRaw_def, ContinuousLinearMap.map_add, smul_add]
          exact integral_add (integrable_arakiFuncCalc_of_exp D hD R h.1 h.2 x)
            (integrable_arakiFuncCalc_of_exp D hD R h.1 h.2 y)
        map_smul' := fun c x ↦ by
          simp_rw [arakiFuncCalcRaw_def, ContinuousLinearMap.map_smul, smul_comm (fHat _) c]
          rw [integral_smul]; rfl }
      (∫ ξ : ℝ, ‖fHat ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|))
      (norm_arakiFuncCalcRaw_le D hD R h.1 h.2))
    (fun _ ↦ 0)

/-- Unfolding characterization of `LinearPMap.arakiFuncCalc` under exponential integrability. -/
theorem arakiFuncCalc_def_of_integrable (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {fHat : ℝ → ℂ} (hf_meas : AEStronglyMeasurable fHat volume) {t : ℝ}
    (hexp : Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|))) (x : H) :
    arakiFuncCalc D hD R fHat t x =
      ∫ ξ : ℝ, fHat ξ • arakiExpansional D hD R t ξ x := by
  have hcond : AEStronglyMeasurable fHat volume ∧
      Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|)) := ⟨hf_meas, hexp⟩
  simp [arakiFuncCalc, hcond, arakiFuncCalcRaw_def]

/-- Integral evaluation of `LinearPMap.arakiFuncCalc` for `IsArakiAdmissible f fHat C` and
`|t| * C * ‖R‖ < 1`. -/
theorem arakiFuncCalc_apply {f fHat : ℝ → ℂ} {C : ℝ} (hf : IsArakiAdmissible f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) {t : ℝ}
    (ht : |t| * C * ‖R‖ < 1) (x : H) :
    arakiFuncCalc D hD R fHat t x =
      ∫ ξ : ℝ, fHat ξ • arakiExpansional D hD R t ξ x :=
  arakiFuncCalc_def_of_integrable D hD R hf.aestronglyMeasurable
    (hf.integrable_mul_exp (by positivity) (by linarith)).1 x

/-- Almost-everywhere congruence of `LinearPMap.arakiFuncCalc` in the Fourier weight `fHat`. -/
theorem arakiFuncCalc_congr_ae (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    {fHat₁ fHat₂ : ℝ → ℂ} (h : fHat₁ =ᵐ[volume] fHat₂) (t : ℝ) :
    arakiFuncCalc D hD R fHat₁ t = arakiFuncCalc D hD R fHat₂ t := by
  have hmeas_iff : AEStronglyMeasurable fHat₁ volume ↔ AEStronglyMeasurable fHat₂ volume :=
    ⟨fun h1 ↦ h1.congr h, fun h2 ↦ h2.congr h.symm⟩
  have hint_iff : Integrable (fun ξ : ℝ ↦ ‖fHat₁ ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|)) ↔
      Integrable (fun ξ : ℝ ↦ ‖fHat₂ ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|)) :=
    integrable_congr (h.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  by_cases hc₁ : AEStronglyMeasurable fHat₁ volume ∧
      Integrable (fun ξ : ℝ ↦ ‖fHat₁ ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|))
  · have hc₂ : AEStronglyMeasurable fHat₂ volume ∧
        Integrable (fun ξ : ℝ ↦ ‖fHat₂ ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|)) :=
      ⟨hmeas_iff.mp hc₁.1, hint_iff.mp hc₁.2⟩
    ext x
    rw [arakiFuncCalc_def_of_integrable D hD R hc₁.1 hc₁.2 x,
      arakiFuncCalc_def_of_integrable D hD R hc₂.1 hc₂.2 x]
    exact integral_congr_ae (h.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  · have hc₂ : ¬(AEStronglyMeasurable fHat₂ volume ∧
        Integrable (fun ξ : ℝ ↦ ‖fHat₂ ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|))) :=
      fun h2 ↦ hc₁ ⟨hmeas_iff.mpr h2.1, hint_iff.mpr h2.2⟩
    simp [arakiFuncCalc, hc₁, hc₂]

/-- Geometric operator-norm bound on the perturbed Araki functional calculus: for
`IsArakiAdmissible f fHat C` and `|t| * C * ‖R‖ < 1`,
`‖arakiFuncCalc D hD R fHat t‖ ≤ C / (1 - |t| * C * ‖R‖)`. -/
theorem norm_arakiFuncCalc_le {f fHat : ℝ → ℂ} {C : ℝ} (hf : IsArakiAdmissible f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) {t : ℝ}
    (ht : |t| * C * ‖R‖ < 1) :
    ‖arakiFuncCalc D hD R fHat t‖ ≤ C / (1 - |t| * C * ‖R‖) := by
  have hC0 : 0 < C := hf.pos
  have h1 : 0 < 1 - |t| * C * ‖R‖ := sub_pos.mpr ht
  obtain ⟨hexp_int, hexp_le⟩ := hf.integrable_mul_exp (α := |t| * ‖R‖) (by positivity) (by linarith)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [arakiFuncCalc_apply hf D hD R ht x, ← arakiFuncCalcRaw_def]
  exact (norm_arakiFuncCalcRaw_le D hD R hf.aestronglyMeasurable hexp_int x).trans
    (mul_le_mul_of_nonneg_right (by simpa [mul_right_comm |t| ‖R‖ C] using hexp_le) (norm_nonneg x))

/-- Absolute operator-norm summability of the perturbed functional calculus power series for
`|t| * C * ‖R‖ < 1`. -/
theorem summable_norm_arakiFuncCalcTerm {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : IsArakiAdmissible f fHat C) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {t : ℝ} (ht : |t| * C * ‖R‖ < 1) :
    Summable (fun n : ℕ ↦ ‖t ^ n • arakiFuncCalcTerm D hD R fHat n‖) := by
  have hC0 : 0 < C := hf.pos
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) ht).mul_left C)
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  calc
    |t| ^ n * ‖arakiFuncCalcTerm D hD R fHat n‖
      ≤ |t| ^ n * (C ^ (n + 1) * ‖R‖ ^ n) :=
        mul_le_mul_of_nonneg_left (norm_arakiFuncCalcTerm_le hf D hD R n) (by positivity)
    _ = C * (|t| * C * ‖R‖) ^ n := by rw [pow_succ']; ring

/-- Operator-norm power-series expansion of `arakiFuncCalc D hD R fHat t` for
`|t| * C * ‖R‖ < 1`:
`HasSum (fun n ↦ t ^ n • arakiFuncCalcTerm D hD R fHat n) (arakiFuncCalc D hD R fHat t)`. -/
theorem hasSum_arakiFuncCalcTerm {f fHat : ℝ → ℂ} {C : ℝ} (hf : IsArakiAdmissible f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) {t : ℝ}
    (ht : |t| * C * ‖R‖ < 1) :
    HasSum (fun n : ℕ ↦ t ^ n • arakiFuncCalcTerm D hD R fHat n)
      (arakiFuncCalc D hD R fHat t) := by
  have hC0 : 0 < C := hf.pos
  have hsum : Summable (fun n : ℕ ↦ t ^ n • arakiFuncCalcTerm D hD R fHat n) :=
    .of_norm (summable_norm_arakiFuncCalcTerm hf D hD R ht)
  suffices heq : arakiFuncCalc D hD R fHat t =
      ∑' n : ℕ, t ^ n • arakiFuncCalcTerm D hD R fHat n from heq ▸ hsum.hasSum
  ext x
  have happ : (∑' n : ℕ, t ^ n • arakiFuncCalcTerm D hD R fHat n) x =
      ∑' n : ℕ, (t ^ n • arakiFuncCalcTerm D hD R fHat n) x :=
    (hsum.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)).tsum_eq.symm
  rw [arakiFuncCalc_apply hf D hD R ht x, happ]
  let g : ℕ → ℝ → H := fun n ξ ↦ fHat ξ • (t ^ n • arakiExpansionalTerm D hD R ξ n x)
  let u : ℕ → ℝ → ℝ := fun n ξ ↦
    ((|t| * ‖R‖) ^ n / (n.factorial : ℝ) * ‖x‖) * (‖fHat ξ‖ * |ξ| ^ n)
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) volume := fun n ↦
    hf.aestronglyMeasurable.smul
      (continuous_const.smul
        (continuous_arakiExpansionalTerm_apply D hD R n x)).aestronglyMeasurable
  have hg_bound : ∀ n, ∀ᵐ ξ ∂volume, ‖g n ξ‖ ≤ u n ξ := fun n ↦ by
    filter_upwards with ξ
    dsimp only [g, u]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_pow]
    calc
      ‖fHat ξ‖ * (|t| ^ n * ‖arakiExpansionalTerm D hD R ξ n x‖)
        ≤ ‖fHat ξ‖ * (|t| ^ n * (((|ξ| * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ x).trans
              (mul_le_mul_of_nonneg_right (norm_arakiExpansionalTerm_le D hD R ξ n)
                (norm_nonneg x))) (by positivity)) (norm_nonneg _)
      _ = ((|t| * ‖R‖) ^ n / (n.factorial : ℝ) * ‖x‖) * (‖fHat ξ‖ * |ξ| ^ n) := by
          rw [mul_pow, mul_pow]; ring
  have hu_int : ∀ n, Integrable (u n) := fun n ↦ (hf.integrable_moment n).const_mul _
  have hg_int : ∀ n, Integrable (g n) := fun n ↦
    Integrable.mono' (hu_int n) (hg_meas n) (hg_bound n)
  have hu_sum : Summable (fun n ↦ ∫ ξ, u n ξ) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ by dsimp [u]; positivity)
      (fun n ↦ ?_)
      (((summable_geometric_of_lt_one (by positivity) ht).mul_left C).mul_right ‖x‖)
    dsimp only [u]; rw [integral_const_mul]
    calc
      ((|t| * ‖R‖) ^ n / (n.factorial : ℝ) * ‖x‖) * (∫ ξ, ‖fHat ξ‖ * |ξ| ^ n)
        ≤ ((|t| * ‖R‖) ^ n / (n.factorial : ℝ) * ‖x‖) * (C ^ (n + 1) * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf.integral_moment_le n) (by positivity)
      _ = C * (|t| * C * ‖R‖) ^ n * ‖x‖ := by
          have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          rw [pow_succ', mul_pow, mul_pow]; field_simp [hfac]; ring
  have hg_norm_sum : Summable (fun n ↦ ∫ ξ, ‖g n ξ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ integral_mono_ae (hg_int n).norm (hu_int n) (hg_bound n)) hu_sum
  have htsum_pt : (fun ξ : ℝ ↦ ∑' n, g n ξ) =
      fun ξ ↦ fHat ξ • arakiExpansional D hD R t ξ x := funext fun ξ ↦
    (((hasSum_arakiExpansionalTerm D hD R t ξ).mapL
      (ContinuousLinearMap.apply ℂ H x)).const_smul (fHat ξ)).tsum_eq
  rw [← htsum_pt, (hasSum_integral_of_summable_integral_norm hg_int hg_norm_sum).tsum_eq.symm]
  refine tsum_congr fun n ↦ ?_
  dsimp only [g]
  simp_rw [smul_comm (fHat _) (t ^ n)]
  rw [integral_smul, _root_.smul_apply, arakiFuncCalcTerm_apply hf D hD R n x]

/-- Series identity `arakiFuncCalc D hD R fHat t = ∑' n, t ^ n • arakiFuncCalcTerm D hD R fHat n`
for `|t| * C * ‖R‖ < 1`. -/
theorem arakiFuncCalc_eq_tsum {f fHat : ℝ → ℂ} {C : ℝ} (hf : IsArakiAdmissible f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) {t : ℝ}
    (ht : |t| * C * ‖R‖ < 1) :
    arakiFuncCalc D hD R fHat t = ∑' n : ℕ, t ^ n • arakiFuncCalcTerm D hD R fHat n :=
  (hasSum_arakiFuncCalcTerm hf D hD R ht).tsum_eq.symm

/-- Spectral evaluation at `t = 0` on eigenvectors: if `e ∈ D.domain` satisfies
`D ⟨e, he⟩ = (lam : ℂ) • e` (`lam : ℝ`) and `IsArakiAdmissible f fHat C`, then
`arakiFuncCalc D hD R fHat 0 e = f lam • e`. -/
theorem arakiFuncCalc_zero_apply_of_apply_eq_smul {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : IsArakiAdmissible f fHat C) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {e : H} (he : e ∈ D.domain) {lam : ℝ}
    (hDe : D ⟨e, he⟩ = (lam : ℂ) • e) :
    arakiFuncCalc D hD R fHat 0 e = f lam • e := by
  have ht0 : |(0 : ℝ)| * C * ‖R‖ < 1 := by simp
  rw [arakiFuncCalc_apply hf D hD R ht0 e, hf.fourier_eq lam, ← integral_smul_const]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [arakiExpansional_zero_t, expUnitary_apply_of_apply_eq_smul hD he hDe ξ, smul_smul]

end ArakiFuncCalc

/-! ### 4. Concrete Gaussian witness and Cauchy moment-divergence counterexample -/

section Witnesses

/-- Fourier weight `(2 * √π)⁻¹ * exp(-ξ^2 / 4)` representing the Gaussian `x ↦ exp(-x^2)`. -/
def arakiGaussianWeight (ξ : ℝ) : ℂ :=
  (((2 * √Real.pi)⁻¹ : ℝ) : ℂ) * Complex.exp (-(ξ : ℂ) ^ 2 / 4)

/-- Unfolding formula for `LinearPMap.arakiGaussianWeight`. -/
theorem arakiGaussianWeight_def (ξ : ℝ) :
    arakiGaussianWeight ξ = (((2 * √Real.pi)⁻¹ : ℝ) : ℂ) * Complex.exp (-(ξ : ℂ) ^ 2 / 4) := (rfl)

@[simp, grind =]
theorem norm_arakiGaussianWeight (ξ : ℝ) :
    ‖arakiGaussianWeight ξ‖ = (2 * √Real.pi)⁻¹ * Real.exp (-(ξ ^ 2 / 4)) := by
  rw [arakiGaussianWeight_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))]
  congr 1
  have hcast : (-(ξ : ℂ) ^ 2 / 4 : ℂ) = ((-(ξ ^ 2 / 4) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

private lemma integrable_abs_pow_mul_exp_neg_abs (n : ℕ) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ n * Real.exp (-|ξ|)) ∧
      (∫ ξ : ℝ, |ξ| ^ n * Real.exp (-|ξ|)) = 2 * (n.factorial : ℝ) := by
  let fn : ℝ → ℝ := fun ξ ↦ |ξ| ^ n * Real.exp (-|ξ|)
  obtain ⟨hIoi, hIoi_val⟩ := integrableOn_pow_mul_exp_neg_Ioi n
  have hpos : IntegrableOn fn (Ioi 0) :=
    hIoi.congr_fun (fun ξ hξ ↦ by dsimp [fn]; rw [abs_of_pos hξ]) measurableSet_Ioi
  have hpos_val : ∫ ξ in Ioi (0 : ℝ), fn ξ = (n.factorial : ℝ) := by
    rw [← hIoi_val]
    exact setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ by dsimp [fn]; rw [abs_of_pos hξ]
  have hIci : IntegrableOn fn (Ici 0) := hpos.congr_set_ae Ioi_ae_eq_Ici.symm
  have hIci_val : ∫ ξ in Ici (0 : ℝ), fn ξ = (n.factorial : ℝ) := by
    rw [← hpos_val, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  have he : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  have hpre : e ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext ξ; simp [e]
  have hcomp : fn ∘ e = fn := by ext ξ; simp [fn, e]
  have hIic : IntegrableOn fn (Iic 0) := by
    have h1 := (he.integrableOn_comp_preimage e.measurableEmbedding (f := fn) (s := Ici 0)).2 hIci
    rwa [hpre, hcomp] at h1
  have hIic_val : ∫ ξ in Iic (0 : ℝ), fn ξ = (n.factorial : ℝ) := by
    have h1 := he.setIntegral_preimage_emb e.measurableEmbedding fn (Ici 0)
    rw [hpre] at h1; simpa [fn, e] using h1.trans hIci_val
  have huniv : IntegrableOn fn univ := by
    rw [← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hpos
  refine ⟨integrableOn_univ.mp huniv, ?_⟩
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hpos, hIic_val, hpos_val]
  ring

/-- Concrete admissibility witness: the Gaussian `x ↦ exp(-x^2)` is `IsArakiAdmissible` with
Fourier weight `arakiGaussianWeight` (`(2 * √π)⁻¹ * exp(-ξ^2 / 4)`) and constant `C = 3`. -/
theorem isArakiAdmissible_gaussian :
    IsArakiAdmissible (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) arakiGaussianWeight 3 := by
  refine ⟨by norm_num, fun x ↦ ?_, fun n ↦ ?_, ?_⟩
  · have hfg := fourierIntegral_gaussian (b := (1 / 4 : ℂ)) (by norm_num : 0 < (1 / 4 : ℂ).re)
      (x : ℂ)
    have hrew : (fun ξ : ℝ ↦ arakiGaussianWeight ξ * Complex.exp (I * (ξ : ℂ) * (x : ℂ))) =
        fun ξ : ℝ ↦ (((2 * √Real.pi)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (I * (x : ℂ) * (ξ : ℂ)) * Complex.exp (-(1 / 4 : ℂ) * (ξ : ℂ) ^ 2)) := by
      ext ξ; rw [arakiGaussianWeight_def]
      rw [show (-(ξ : ℂ) ^ 2 / 4 : ℂ) = -(1 / 4 : ℂ) * (ξ : ℂ) ^ 2 by ring,
        show I * (ξ : ℂ) * (x : ℂ) = I * (x : ℂ) * (ξ : ℂ) by ring]; ring
    rw [hrew, integral_const_mul, hfg]
    rw [show ((Real.pi : ℂ) / (1 / 4 : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      show -(x : ℂ) ^ 2 / (4 * (1 / 4 : ℂ)) = -(x : ℂ) ^ 2 by ring,
      (Complex.ofReal_cpow (by positivity : 0 ≤ 4 * Real.pi) (1 / 2 : ℝ)).symm,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_four,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (by positivity : (2 * √Real.pi : ℝ) ≠ 0), Complex.ofReal_one, one_mul]
  · obtain ⟨hint_abs, hval_abs⟩ := integrable_abs_pow_mul_exp_neg_abs n
    have hmaj : Integrable (fun ξ : ℝ ↦
        ((2 * √Real.pi)⁻¹ * Real.exp 1) * (|ξ| ^ n * Real.exp (-|ξ|))) := hint_abs.const_mul _
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ ‖arakiGaussianWeight ξ‖ * |ξ| ^ n) volume := by
      simp_rw [norm_arakiGaussianWeight]; exact Continuous.aestronglyMeasurable (by fun_prop)
    have hpt : ∀ ξ : ℝ, ‖arakiGaussianWeight ξ‖ * |ξ| ^ n ≤
        ((2 * √Real.pi)⁻¹ * Real.exp 1) * (|ξ| ^ n * Real.exp (-|ξ|)) := fun ξ ↦ by
      rw [norm_arakiGaussianWeight]
      have hsq : -(ξ ^ 2 / 4) ≤ 1 - |ξ| := by
        linarith [sq_nonneg (|ξ| - 2), sq_abs ξ]
      have hexp_le : Real.exp (-(ξ ^ 2 / 4)) ≤ Real.exp 1 * Real.exp (-|ξ|) :=
        (Real.exp_le_exp.mpr hsq).trans_eq (by rw [sub_eq_add_neg, Real.exp_add])
      calc
        (2 * √Real.pi)⁻¹ * Real.exp (-(ξ ^ 2 / 4)) * |ξ| ^ n
          ≤ (2 * √Real.pi)⁻¹ * (Real.exp 1 * Real.exp (-|ξ|)) * |ξ| ^ n := by gcongr
        _ = ((2 * √Real.pi)⁻¹ * Real.exp 1) * (|ξ| ^ n * Real.exp (-|ξ|)) := by ring
    have hint : Integrable (fun ξ : ℝ ↦ ‖arakiGaussianWeight ξ‖ * |ξ| ^ n) :=
      Integrable.mono' hmaj hmeas (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt ξ)
    refine ⟨hint, ?_⟩
    calc
      (∫ ξ : ℝ, ‖arakiGaussianWeight ξ‖ * |ξ| ^ n)
        ≤ ∫ ξ : ℝ, ((2 * √Real.pi)⁻¹ * Real.exp 1) * (|ξ| ^ n * Real.exp (-|ξ|)) :=
          integral_mono hint hmaj hpt
      _ = (Real.exp 1 / √Real.pi) * (n.factorial : ℝ) := by
          rw [integral_const_mul, hval_abs]
          have hpi_ne : (√Real.pi : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
          field_simp [hpi_ne]
      _ ≤ 3 * (n.factorial : ℝ) := by
          gcongr
          have h1 : 1 ≤ √Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
          have he_inv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
            have hstep : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
              linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
            have hpow6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) :=
              (pow_le_pow_left₀ (by norm_num) hstep 6).trans_eq
                (by rw [← Real.exp_natCast_mul]; congr 1; norm_num)
            exact (by norm_num : (1 / 3 : ℝ) ≤ (5 / 6) ^ 6).trans hpow6
          have he3 : Real.exp 1 ≤ 3 := by
            rw [show (1 : ℝ) = -(-1) by ring, Real.exp_neg,
              inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            simpa using he_inv
          exact (div_le_self (Real.exp_nonneg 1) h1).trans he3
      _ ≤ (3 : ℝ) ^ (n + 1) * (n.factorial : ℝ) := by
          gcongr
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
            (Nat.succ_le_succ (Nat.zero_le n))
  · unfold arakiGaussianWeight; exact Continuous.aestronglyMeasurable (by fun_prop)

/-- Concrete sharpness counterexample: the Cauchy Fourier weight `ξ ↦ (1 + ξ^2)⁻¹` (whose Fourier
transform is `π * exp(-|x|)`) fails `IsArakiAdmissible` for every `f` and `C` because its second
moment diverges on `[1, ∞)`. -/
theorem not_isArakiAdmissible_cauchyWeight (f : ℝ → ℂ) (C : ℝ) :
    ¬ IsArakiAdmissible f (fun ξ : ℝ ↦ ((1 + ξ ^ 2)⁻¹ : ℂ)) C := by
  intro hf
  have hmom : Integrable (fun ξ : ℝ ↦ ‖((1 + ξ ^ 2)⁻¹ : ℂ)‖ * |ξ| ^ 2) := hf.integrable_moment 2
  set B : ℝ := ∫ ξ : ℝ, ‖((1 + ξ ^ 2)⁻¹ : ℂ)‖ * |ξ| ^ 2
  set K : ℝ := max 0 (2 * B + 2)
  have hK0 : 0 ≤ K := le_max_left _ _
  have hsub_le : (∫ ξ in Icc (1 : ℝ) (1 + K), ‖((1 + ξ ^ 2)⁻¹ : ℂ)‖ * |ξ| ^ 2) ≤ B :=
    setIntegral_le_integral hmom (Eventually.of_forall fun _ ↦ by positivity)
  have hlow : (1 / 2 : ℝ) * K ≤ ∫ ξ in Icc (1 : ℝ) (1 + K), ‖((1 + ξ ^ 2)⁻¹ : ℂ)‖ * |ξ| ^ 2 := by
    have hval : ∫ _ in Icc (1 : ℝ) (1 + K), (1 / 2 : ℝ) = (1 / 2 : ℝ) * K := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
        add_sub_cancel_left, mul_comm]
    rw [← hval]
    refine setIntegral_mono_on continuousOn_const.integrableOn_Icc hmom.integrableOn
      measurableSet_Icc fun ξ hξ ↦ ?_
    have hξ1 : 1 ≤ ξ := hξ.1
    have hpos : 0 < 1 + ξ ^ 2 := by positivity
    rw [norm_inv, show (1 + (ξ : ℂ) ^ 2) = ((1 + ξ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hpos.le, sq_abs, inv_mul_eq_div,
      div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  linarith [le_max_right 0 (2 * B + 2)]

end Witnesses

end LinearPMap

end
