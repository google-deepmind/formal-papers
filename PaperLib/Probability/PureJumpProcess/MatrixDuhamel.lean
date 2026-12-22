module

public import PaperLib.Probability.MarkovProcess.JumpLyapunov
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Matrix and Banach-Algebra Duhamel Perturbation Formulas

First- and second-order Duhamel perturbation formulas for exponentials in noncommutative real
Banach algebras and finite-state continuous-time Markov jump generators under standard Lean axioms:

1. **First-order Banach-algebra Duhamel (`NormedSpace`)**:
   `NormedSpace.exp_smul_sub_exp_smul_eq_integral`,
   `NormedSpace.exp_smul_sub_exp_smul_eq_integral_symm`, `NormedSpace.expFDeriv_smul_apply`,
   `NormedSpace.hasFDerivAt_exp_smul_comp`, `NormedSpace.hasDerivAt_exp_smul_comp`.
2. **Triangle Fubini & second-order Duhamel (`NormedSpace`)**:
   `NormedSpace.intervalIntegral_integral_triangle_swap`,
   `NormedSpace.duhamel_nested_integral_swap`,
   `NormedSpace.duhamelVariationCLM`, `NormedSpace.hasFDerivAt_integral_exp_smul_mul_exp_smul`,
   `NormedSpace.hasDerivAt_integral_exp_smul_mul_exp_smul`,
   `NormedSpace.hasDerivAt_second_order_duhamel`,
   `NormedSpace.hasDerivAt_deriv_exp_smul_of_contDiffOn`.
3. **Matrix Duhamel & `mulVec` (`Matrix`)**: `Matrix.matrixIntervalIntegral_eq_intervalIntegral`,
   `Matrix.matrixIntervalIntegral_mulVec_apply`, `Matrix.mulVecLeftCLM`,
   `Matrix.duhamelIntegralCLM`, `Matrix.exp_smul_sub_exp_smul_eq_matrixIntervalIntegral`,
   `Matrix.exp_smul_sub_exp_smul_eq_matrixIntervalIntegral_symm`,
   `Matrix.hasDerivAt_exp_smul_matrix_comp`, `Matrix.hasFDerivAt_exp_smul_matrix_comp`,
   `Matrix.hasDerivAt_exp_smul_matrix_mulVec`, `Matrix.hasDerivAt_exp_smul_matrix_mulVec_apply`,
   `Matrix.hasFDerivAt_exp_smul_matrix_mulVec`, `Matrix.hasDerivAt_second_order_matrix_duhamel`,
   `Matrix.hasDerivAt_second_order_matrix_mulVec`.
4. **Finite-state jump-operator BPA (`ProbabilityTheory`)**: `ProbabilityTheory.jumpOpMatrix`,
   `ProbabilityTheory.hasDerivAt_exp_smul_jumpOp`,
   `ProbabilityTheory.hasDerivAt_deriv_exp_smul_jumpOp`,
   `ProbabilityTheory.hasDerivAt_deriv_exp_smul_jumpOp_of_contDiffOn`.
5. **Witnesses (`Matrix`, `ProbabilityTheory`)**: `Matrix.twoStateGen`,
   `Matrix.exp_smul_twoStateGen`, `Matrix.noncommFlipGen`, `Matrix.noncommFlipGen_noncomm_witness`,
   `ProbabilityTheory.noncommFlipGen_bpa_witness`, `Matrix.exists_noncomm_isMarkovGenerator`.

## Main declarations

* `NormedSpace.exp_smul_sub_exp_smul_eq_integral`,
  `NormedSpace.exp_smul_sub_exp_smul_eq_integral_symm`,
  `NormedSpace.hasFDerivAt_exp_smul_comp`, `NormedSpace.hasDerivAt_exp_smul_comp`,
  `NormedSpace.duhamel_nested_integral_swap`, `NormedSpace.hasDerivAt_second_order_duhamel`.
* `Matrix.hasDerivAt_exp_smul_matrix_mulVec`, `Matrix.hasFDerivAt_exp_smul_matrix_mulVec`,
  `Matrix.hasDerivAt_second_order_matrix_mulVec`.
* `ProbabilityTheory.jumpOpMatrix`, `ProbabilityTheory.hasDerivAt_exp_smul_jumpOp`,
  `ProbabilityTheory.hasDerivAt_deriv_exp_smul_jumpOp`.
* `Matrix.noncommFlipGen_noncomm_witness`, `ProbabilityTheory.noncommFlipGen_bpa_witness`.

## References

* Quentin Badolle, Ankit Gupta, Mustafa Khammash, *Unbiased Estimation of Second-Order Parameter
  Sensitivities for Stochastic Reaction Networks*, arXiv:2410.11471 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Matrix Topology Interval

/-! ### 1. First-order Banach-algebra Duhamel perturbation and differentiation -/

namespace NormedSpace

section FirstOrderBanach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
private lemma integral_unit_duhamel_rescale (X Y Z : A) (t : ℝ) :
    (∫ s in (0 : ℝ)..1,
      NormedSpace.exp ((1 - s) • (t • X)) * (t • Y) * NormedSpace.exp (s • (t • Z))) =
    ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • X) * Y * NormedSpace.exp ((t - u) • Z) := by
  let g : ℝ → A := fun u ↦ NormedSpace.exp (u • X) * Y * NormedSpace.exp ((t - u) • Z)
  have hcongr : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • (t • X)) * (t • Y) *
      NormedSpace.exp (s • (t • Z))) = t • ∫ s in (0 : ℝ)..1, g (t - t * s) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [g, smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [show (1 - s) * t = t - t * s by ring, show s * t = t - (t - t * s) by ring]
  have hsub := intervalIntegral.smul_integral_comp_sub_mul (a := (0 : ℝ)) (b := 1) g t t
  simp only [mul_one, mul_zero, sub_self, sub_zero] at hsub; exact hcongr.trans hsub

/-- **Duhamel's scaled finite-increment perturbation formula** in a real Banach algebra. -/
theorem exp_smul_sub_exp_smul_eq_integral (X Y : A) (t : ℝ) :
    NormedSpace.exp (t • Y) - NormedSpace.exp (t • X) =
      ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Y) * (Y - X) * NormedSpace.exp ((t - u) • X) := by
  have hbase := TauCeti.exp_add_sub_exp_eq_integral (t • X) (t • (Y - X))
  have hsum : t • X + t • (Y - X) = t • Y := by rw [← smul_add, add_sub_cancel]
  rw [hsum] at hbase; exact hbase.trans (integral_unit_duhamel_rescale Y (Y - X) X t)

/-- **Symmetric Duhamel finite-increment perturbation formula** in a real Banach algebra. -/
theorem exp_smul_sub_exp_smul_eq_integral_symm (X Y : A) (t : ℝ) :
    NormedSpace.exp (t • Y) - NormedSpace.exp (t • X) =
      ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • X) * (Y - X) * NormedSpace.exp ((t - u) • Y) := by
  have hneg := congrArg Neg.neg (exp_smul_sub_exp_smul_eq_integral Y X t)
  rw [neg_sub, ← intervalIntegral.integral_neg] at hneg
  exact hneg.trans (intervalIntegral.integral_congr fun _ _ ↦ by rw [← neg_mul, ← mul_neg, neg_sub])

/-- Integral representation `(t • TauCeti.expFDeriv ℝ (t • X)) Y = ∫ u in 0..t, ...`. -/
theorem expFDeriv_smul_apply (X Y : A) (t : ℝ) :
    (t • TauCeti.expFDeriv ℝ (t • X)) Y =
      ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • X) * Y * NormedSpace.exp ((t - u) • X) := by
  rw [smul_apply, ← map_smul, TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ)]
  exact integral_unit_duhamel_rescale X Y X t

/-- First parametric Fréchet derivative of `ξ ↦ NormedSpace.exp (t • Q ξ)` at `p`. -/
theorem hasFDerivAt_exp_smul_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → A} {DQ : E →L[ℝ] A} {p : E} (hQ : HasFDerivAt Q DQ p) (t : ℝ) :
    HasFDerivAt (fun ξ ↦ NormedSpace.exp (t • Q ξ))
      ((t • TauCeti.expFDeriv ℝ (t • Q p)).comp DQ) p := by
  refine ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (t • Q p)).comp p (hQ.const_smul t)).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  simp [ContinuousLinearMap.comp_apply, smul_apply]

/-- First parametric derivative of `ξ ↦ NormedSpace.exp (t • Q ξ)` as a Duhamel integral. -/
theorem hasDerivAt_exp_smul_comp {Q : ℝ → A} {Q' : A} {p : ℝ}
    (hQ : HasDerivAt Q Q' p) (t : ℝ) :
    HasDerivAt (fun ξ ↦ NormedSpace.exp (t • Q ξ))
      (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Q p) * Q' * NormedSpace.exp ((t - u) • Q p)) p := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, expFDeriv_smul_apply] using (hasFDerivAt_exp_smul_comp hQ.hasFDerivAt t).hasDerivAt

private lemma hasDerivAt_exp_neg_smul (X : A) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • X))
      (-(NormedSpace.exp ((-r) • X) * X)) r := by
  have hcomp := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (-r)).scomp r (hasDerivAt_neg r)
  simpa only [Function.comp_def, neg_one_smul] using hcomp

end FirstOrderBanach

/-! ### 2. Triangle Fubini swap and second-order Banach-algebra Duhamel formula -/

section SecondOrderBanach

/-- **Triangle Fubini swap for interval integrals** on any `a b : ℝ` (including `b < a`). -/
theorem intervalIntegral_integral_triangle_swap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : ℝ × ℝ → F} {a b : ℝ}
    (hK : ContinuousOn K (Set.uIcc a b ×ˢ Set.uIcc a b)) :
    (∫ u in a..b, ∫ v in a..u, K (u, v)) = ∫ v in a..b, ∫ u in v..b, K (u, v) := by
  suffices hle : ∀ {c d : ℝ} {G : ℝ × ℝ → F}, c ≤ d → ContinuousOn G (Set.Icc c d ×ˢ Set.Icc c d) →
      (∫ u in c..d, ∫ v in c..u, G (u, v)) = ∫ v in c..d, ∫ u in v..d, G (u, v) by
    rcases le_total a b with hab | hba
    · exact hle hab (by simpa [Set.uIcc_of_le hab] using hK)
    · have hK' : ContinuousOn (fun p : ℝ × ℝ ↦ K (p.2, p.1)) (Set.Icc b a ×ˢ Set.Icc b a) :=
        hK.comp continuous_swap.continuousOn fun p hp ↦ by
          rw [Set.uIcc_of_ge hba]; exact ⟨hp.2, hp.1⟩
      have hlhs : (∫ u in b..a, ∫ v in b..u, K (v, u)) = ∫ v in a..b, ∫ u in v..b, K (u, v) := by
        rw [show (fun u ↦ ∫ v in b..u, K (v, u)) = fun u ↦ -∫ v in u..b, K (v, u) from
          funext fun u ↦ intervalIntegral.integral_symm u b, intervalIntegral.integral_neg]
        exact (intervalIntegral.integral_symm b a).symm
      have hrhs : (∫ v in b..a, ∫ u in v..a, K (v, u)) = ∫ u in a..b, ∫ v in a..u, K (u, v) := by
        rw [show (fun v ↦ ∫ u in v..a, K (v, u)) = fun v ↦ -∫ u in a..v, K (v, u) from
          funext fun v ↦ intervalIntegral.integral_symm a v, intervalIntegral.integral_neg]
        exact (intervalIntegral.integral_symm b a).symm
      exact hrhs.symm.trans ((hle hba hK').symm.trans hlhs)
  intro c d G hcd hG
  let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let H : ℝ → ℝ → F := fun u v ↦ tri.indicator G (u, v)
  have hH_int : IntegrableOn (Function.uncurry H) (Set.uIoc c d ×ˢ Set.uIoc c d) volume := by
    rw [Set.uIoc_of_le hcd]
    exact ((hG.integrableOn_compact' (isCompact_Icc.prod isCompact_Icc)
      (measurableSet_Icc.prod measurableSet_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have hL : (∫ u in c..d, ∫ v in c..u, G (u, v)) = ∫ u in c..d, ∫ v in c..d, H u v := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hcd] at hu
    exact (intervalIntegral.integral_indicator (μ := volume) (f := fun v ↦ G (u, v)) hu).symm.trans
      (intervalIntegral.integral_congr fun v _ ↦ by simp [H, tri, Set.indicator_apply])
  have hR : (∫ v in c..d, ∫ u in c..d, H u v) = ∫ v in c..d, ∫ u in v..d, G (u, v) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv ↦ ?_)
    rw [Set.uIoc_of_le hcd] at hv
    rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hv.2,
      show (fun u ↦ H u v) = Set.indicator (Set.Ici v) (fun u ↦ G (u, v)) from by
        ext u; simp [H, tri, Set.indicator_apply, Set.mem_Ici],
      setIntegral_indicator measurableSet_Ici,
      show Set.Ioc c d ∩ Set.Ici v = Set.Icc v d from by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, hud⟩, hvu⟩ ↦ ⟨hvu, hud⟩,
          fun ⟨hvu, hud⟩ ↦ ⟨⟨hv.1.trans_le hvu, hud⟩, hvu⟩⟩,
      integral_Icc_eq_integral_Ioc]
  exact hL.trans ((intervalIntegral_intervalIntegral_swap hH_int).trans hR)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private lemma continuous_exp_smul_algebra (X : A) :
    Continuous fun r : ℝ ↦ NormedSpace.exp (r • X) :=
  (NormedSpace.contDiff_exp ℝ (k := 1)).continuous.comp (continuous_id.smul continuous_const)

private lemma continuous_expFDeriv_smul_algebra (X : A) :
    Continuous fun r : ℝ ↦ TauCeti.expFDeriv ℝ (r • X) :=
  (((NormedSpace.contDiff_exp ℝ (k := 1)).continuous_fderiv (by norm_num)).congr
    fun x ↦ TauCeti.fderiv_exp x).comp (continuous_id.smul continuous_const)

/-- **Nested Duhamel Fubini reduction**: swaps `∫₀ᵗ E_Y(u) Z exp((t-u)X) du` into
`∫₀ᵗ exp(vX) Y E_Z(t-v) dv`. -/
theorem duhamel_nested_integral_swap (X Y Z : A) (t : ℝ) :
    (∫ u in (0 : ℝ)..t,
      (∫ v in (0 : ℝ)..u, NormedSpace.exp (v • X) * Y * NormedSpace.exp ((u - v) • X)) *
        Z * NormedSpace.exp ((t - u) • X)) =
    ∫ v in (0 : ℝ)..t, NormedSpace.exp (v • X) * Y * (∫ w in (0 : ℝ)..(t - v),
      NormedSpace.exp (w • X) * Z * NormedSpace.exp ((t - v - w) • X)) := by
  let K : ℝ × ℝ → A := fun p ↦ NormedSpace.exp (p.2 • X) * Y *
    NormedSpace.exp ((p.1 - p.2) • X) * Z * NormedSpace.exp ((t - p.1) • X)
  have hexp := continuous_exp_smul_algebra X
  have hK_cont : Continuous K := ((((hexp.comp continuous_snd).mul continuous_const).mul
    (hexp.comp (continuous_fst.sub continuous_snd))).mul continuous_const).mul
    (hexp.comp (continuous_const.sub continuous_fst))
  have hlhs : (∫ u in (0 : ℝ)..t, (∫ v in (0 : ℝ)..u,
      NormedSpace.exp (v • X) * Y * NormedSpace.exp ((u - v) • X)) * Z *
      NormedSpace.exp ((t - u) • X)) = ∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..u, K (u, v) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hint : IntervalIntegrable
        (fun v ↦ NormedSpace.exp (v • X) * Y * NormedSpace.exp ((u - v) • X)) volume 0 u :=
      ((hexp.mul continuous_const).mul
        (hexp.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 u
    let R : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip (Z * NormedSpace.exp ((t - u) • X))
    simpa only [R, K, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      mul_assoc] using (R.intervalIntegral_comp_comm hint).symm
  have hrhs : (∫ v in (0 : ℝ)..t, ∫ u in v..t, K (u, v)) = ∫ v in (0 : ℝ)..t,
      NormedSpace.exp (v • X) * Y * (∫ w in (0 : ℝ)..(t - v),
        NormedSpace.exp (w • X) * Z * NormedSpace.exp ((t - v - w) • X)) := by
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hint : IntervalIntegrable
        (fun u ↦ NormedSpace.exp ((u - v) • X) * Z * NormedSpace.exp ((t - u) • X)) volume v t :=
      (((hexp.comp (continuous_id.sub continuous_const)).mul continuous_const).mul
        (hexp.comp (continuous_const.sub continuous_id))).intervalIntegrable v t
    let L : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A (NormedSpace.exp (v • X) * Y)
    have hsub : (∫ u in v..t, NormedSpace.exp ((u - v) • X) * Z * NormedSpace.exp ((t - u) • X)) =
        ∫ w in (0 : ℝ)..(t - v),
          NormedSpace.exp (w • X) * Z * NormedSpace.exp ((t - v - w) • X) := by
      have hs := intervalIntegral.integral_comp_sub_right (a := v) (b := t)
        (fun w ↦ NormedSpace.exp (w • X) * Z * NormedSpace.exp ((t - v - w) • X)) v
      simp only [sub_self] at hs; rw [← hs]
      exact intervalIntegral.integral_congr fun u _ ↦ by rw [show t - v - (u - v) = t - u by ring]
    calc (∫ u in v..t, K (u, v)) = ∫ u in v..t,
          L (NormedSpace.exp ((u - v) • X) * Z * NormedSpace.exp ((t - u) • X)) :=
        intervalIntegral.integral_congr fun u _ ↦ by
          simp only [K, L, ContinuousLinearMap.mul_apply', mul_assoc]
      _ = L (∫ u in v..t, NormedSpace.exp ((u - v) • X) * Z * NormedSpace.exp ((t - u) • X)) :=
        L.intervalIntegral_comp_comm hint
      _ = _ := by rw [hsub]; rfl
  exact hlhs.trans ((intervalIntegral_integral_triangle_swap hK_cont.continuousOn).trans hrhs)

/-- Fréchet derivative of `(X, Y) ↦ ∫ u in 0..t, exp (u • X) * Y * exp ((t - u) • X)`. -/
def duhamelVariationCLM (X Y : A) (t : ℝ) : (A × A) →L[ℝ] A :=
  fderiv ℝ (fun z : A × A ↦
    ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • z.1) * z.2 * NormedSpace.exp ((t - u) • z.1)) (X, Y)

omit [CompleteSpace A] in
/-- Definitional expansion of `NormedSpace.duhamelVariationCLM`. -/
theorem duhamelVariationCLM_def (X Y : A) (t : ℝ) :
    duhamelVariationCLM X Y t = fderiv ℝ (fun z : A × A ↦
      ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • z.1) * z.2 * NormedSpace.exp ((t - u) • z.1))
      (X, Y) := rfl

private theorem hasFDerivAt_duhamelKernel (X Y : A) (t : ℝ) :
    HasFDerivAt (fun z : A × A ↦
      ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • z.1) * z.2 * NormedSpace.exp ((t - u) • z.1))
      (∫ u in (0 : ℝ)..t, fderiv ℝ (fun z : A × A ↦
        NormedSpace.exp (u • z.1) * z.2 * NormedSpace.exp ((t - u) • z.1)) (X, Y)) (X, Y) := by
  let K : (A × A) → ℝ → A :=
    fun z u ↦ NormedSpace.exp (u • z.1) * z.2 * NormedSpace.exp ((t - u) • z.1)
  have hcont : ContDiff ℝ 1 K.uncurry :=
    (((NormedSpace.contDiff_exp ℝ (k := 1)).comp (contDiff_snd.smul
      (contDiff_fst.comp contDiff_fst))).mul (contDiff_snd.comp contDiff_fst)).mul
      ((NormedSpace.contDiff_exp ℝ (k := 1)).comp
        ((contDiff_const.sub contDiff_snd).smul (contDiff_fst.comp contDiff_fst)))
  exact intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    Filter.univ_mem hcont.contDiffOn

/-- **3-term Duhamel evaluation** of `NormedSpace.duhamelVariationCLM`. -/
@[simp, grind =]
theorem duhamelVariationCLM_apply (X Y : A) (t : ℝ) (h₁ h₂ : A) :
    duhamelVariationCLM X Y t (h₁, h₂) =
      (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • X) * h₂ * NormedSpace.exp ((t - u) • X)) +
      (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • X) * h₁ * (∫ v in (0 : ℝ)..(t - u),
        NormedSpace.exp (v • X) * Y * NormedSpace.exp ((t - u - v) • X))) +
      (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • X) * Y * (∫ v in (0 : ℝ)..(t - u),
        NormedSpace.exp (v • X) * h₁ * NormedSpace.exp ((t - u - v) • X))) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (X + s • h₁, Y + s • h₂)) (h₁, h₂) 0 := by
    have ha : HasDerivAt (fun s : ℝ ↦ X + s • h₁) h₁ 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const h₁).const_add X
    have hb : HasDerivAt (fun s : ℝ ↦ Y + s • h₂) h₂ 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const h₂).const_add Y
    exact ha.prodMk hb
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..t,
      NormedSpace.exp (u • (X + s • h₁)) * (Y + s • h₂) * NormedSpace.exp ((t - u) • (X + s • h₁)))
      (duhamelVariationCLM X Y t (h₁, h₂)) 0 := by
    rw [duhamelVariationCLM_def, (hasFDerivAt_duhamelKernel X Y t).fderiv]
    exact (hasFDerivAt_duhamelKernel X Y t).comp_hasDerivAt_of_eq 0 hline (by simp)
  let F : ℝ → ℝ → A := fun s u ↦ NormedSpace.exp (u • (X + s • h₁)) * (Y + s • h₂) *
    NormedSpace.exp ((t - u) • (X + s • h₁))
  let F' : ℝ → ℝ → A := fun s u ↦
    ((u • TauCeti.expFDeriv ℝ (u • (X + s • h₁))) h₁) * (Y + s • h₂) *
        NormedSpace.exp ((t - u) • (X + s • h₁)) +
      NormedSpace.exp (u • (X + s • h₁)) * h₂ * NormedSpace.exp ((t - u) • (X + s • h₁)) +
      NormedSpace.exp (u • (X + s • h₁)) * (Y + s • h₂) *
        (((t - u) • TauCeti.expFDeriv ℝ ((t - u) • (X + s • h₁))) h₁)
  have hF_diff (s u : ℝ) : HasDerivAt (fun s' ↦ F s' u) (F' s u) s := by
    have hL : HasDerivAt (fun s' : ℝ ↦ X + s' • h₁) h₁ s := by
      simpa using ((hasDerivAt_id' s).smul_const h₁).const_add X
    have hR : HasDerivAt (fun s' : ℝ ↦ Y + s' • h₂) h₂ s := by
      simpa using ((hasDerivAt_id' s).smul_const h₂).const_add Y
    have h1 : HasDerivAt (fun s' ↦ NormedSpace.exp (u • (X + s' • h₁)))
        ((u • TauCeti.expFDeriv ℝ (u • (X + s • h₁))) h₁) s := by
      simpa [Function.comp_def, smul_apply] using
        (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (u • (X + s • h₁))).comp_hasDerivAt s (hL.const_smul u)
    have h3 : HasDerivAt (fun s' ↦ NormedSpace.exp ((t - u) • (X + s' • h₁)))
        (((t - u) • TauCeti.expFDeriv ℝ ((t - u) • (X + s • h₁))) h₁) s := by
      simpa [Function.comp_def, smul_apply] using
        (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) ((t - u) • (X + s • h₁))).comp_hasDerivAt s
          (hL.const_smul (t - u))
    exact ((h1.fun_mul hR).fun_mul h3).congr_deriv (by dsimp [F']; noncomm_ring)
  have hexp_c : Continuous fun z : A ↦ NormedSpace.exp z :=
    (NormedSpace.contDiff_exp ℝ (k := 1)).continuous
  have hfexp_c : Continuous fun z : A ↦ TauCeti.expFDeriv ℝ z h₁ :=
    (((NormedSpace.contDiff_exp ℝ (k := 1)).continuous_fderiv (by norm_num)).congr
      fun z ↦ TauCeti.fderiv_exp z).clm_apply continuous_const
  have hL_c : Continuous fun p : ℝ × ℝ ↦ X + p.1 • h₁ :=
    continuous_const.add (continuous_fst.smul continuous_const)
  have hR_c : Continuous fun p : ℝ × ℝ ↦ Y + p.1 • h₂ :=
    continuous_const.add (continuous_fst.smul continuous_const)
  have hF_c : Continuous F.uncurry :=
    ((hexp_c.comp (continuous_snd.smul hL_c)).mul hR_c).mul
      (hexp_c.comp ((continuous_const.sub continuous_snd).smul hL_c))
  have hF'_c : Continuous F'.uncurry :=
    ((((continuous_snd.smul (hfexp_c.comp (continuous_snd.smul hL_c))).mul hR_c).mul
        (hexp_c.comp ((continuous_const.sub continuous_snd).smul hL_c))).add
      (((hexp_c.comp (continuous_snd.smul hL_c)).mul continuous_const).mul
        (hexp_c.comp ((continuous_const.sub continuous_snd).smul hL_c)))).add
      (((hexp_c.comp (continuous_snd.smul hL_c)).mul hR_c).mul
        ((continuous_const.sub continuous_snd).smul
          (hfexp_c.comp ((continuous_const.sub continuous_snd).smul hL_c))))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ [[0, t]]) hF'_c.continuousOn
  have hd_rhs := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (bound := fun _ ↦ C) (x₀ := 0) (a := 0) (b := t)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun s ↦
      (hF_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t)
    (hF'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun u hu s hs ↦ hC (s, u) ⟨hs, Set.uIoc_subset_uIcc hu⟩)
    intervalIntegrable_const
    (ae_of_all _ fun u _ s _ ↦ hF_diff s u)).2
  have heq := hd_lhs.unique hd_rhs
  have hexp := continuous_exp_smul_algebra X; have hfexp := continuous_expFDeriv_smul_algebra X
  have hE1 : Continuous fun u : ℝ ↦
      ∫ v in (0 : ℝ)..u, NormedSpace.exp (v • X) * h₁ * NormedSpace.exp ((u - v) • X) := by
    rw [show (fun u ↦ ∫ v in (0 : ℝ)..u, NormedSpace.exp (v • X) * h₁ *
        NormedSpace.exp ((u - v) • X)) = fun u ↦ (u • TauCeti.expFDeriv ℝ (u • X)) h₁ from
      funext fun u ↦ (expFDeriv_smul_apply X h₁ u).symm]
    exact (continuous_id.smul hfexp).clm_apply continuous_const
  have hE3 : Continuous fun u : ℝ ↦ ∫ v in (0 : ℝ)..(t - u),
      NormedSpace.exp (v • X) * h₁ * NormedSpace.exp ((t - u - v) • X) := by
    rw [show (fun u ↦ ∫ v in (0 : ℝ)..(t - u), NormedSpace.exp (v • X) * h₁ *
        NormedSpace.exp ((t - u - v) • X)) =
        fun u ↦ ((t - u) • TauCeti.expFDeriv ℝ ((t - u) • X)) h₁ from
      funext fun u ↦ (expFDeriv_smul_apply X h₁ (t - u)).symm]
    exact ((continuous_const.sub continuous_id).smul
      (hfexp.comp (continuous_const.sub continuous_id))).clm_apply continuous_const
  have ht1 : Continuous fun u ↦ (∫ v in (0 : ℝ)..u, NormedSpace.exp (v • X) * h₁ *
      NormedSpace.exp ((u - v) • X)) * Y * NormedSpace.exp ((t - u) • X) :=
    (hE1.mul continuous_const).mul (hexp.comp (continuous_const.sub continuous_id))
  have ht2 : Continuous fun u ↦ NormedSpace.exp (u • X) * h₂ * NormedSpace.exp ((t - u) • X) :=
    (hexp.mul continuous_const).mul (hexp.comp (continuous_const.sub continuous_id))
  have ht3 : Continuous fun u ↦ NormedSpace.exp (u • X) * Y * ∫ v in (0 : ℝ)..(t - u),
      NormedSpace.exp (v • X) * h₁ * NormedSpace.exp ((t - u - v) • X) :=
    (hexp.mul continuous_const).mul hE3
  have h12_int : IntervalIntegrable
      (fun u ↦ (∫ v in (0 : ℝ)..u, NormedSpace.exp (v • X) * h₁ * NormedSpace.exp ((u - v) • X)) *
          Y * NormedSpace.exp ((t - u) • X) +
        NormedSpace.exp (u • X) * h₂ * NormedSpace.exp ((t - u) • X)) volume 0 t :=
    (ht1.add ht2).intervalIntegrable 0 t
  rw [heq]
  have hF'0 : (fun u ↦ F' 0 u) = fun u ↦
      (∫ v in (0 : ℝ)..u, NormedSpace.exp (v • X) * h₁ * NormedSpace.exp ((u - v) • X)) *
          Y * NormedSpace.exp ((t - u) • X) +
        NormedSpace.exp (u • X) * h₂ * NormedSpace.exp ((t - u) • X) +
        NormedSpace.exp (u • X) * Y * (∫ v in (0 : ℝ)..(t - u),
          NormedSpace.exp (v • X) * h₁ * NormedSpace.exp ((t - u - v) • X)) := by
    ext u; dsimp [F']; simp only [zero_smul, add_zero, expFDeriv_smul_apply]
  rw [hF'0, intervalIntegral.integral_add h12_int (ht3.intervalIntegrable 0 t),
    intervalIntegral.integral_add (ht1.intervalIntegrable 0 t) (ht2.intervalIntegrable 0 t),
    duhamel_nested_integral_swap X h₁ Y t]; abel

/-- Parametric Fréchet derivative of a first-order Duhamel integral. -/
theorem hasFDerivAt_integral_exp_smul_mul_exp_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q R : E → A} {DQ DR : E →L[ℝ] A} {p : E}
    (hQ : HasFDerivAt Q DQ p) (hR : HasFDerivAt R DR p) (t : ℝ) :
    HasFDerivAt (fun ξ ↦ ∫ u in (0 : ℝ)..t,
        NormedSpace.exp (u • Q ξ) * R ξ * NormedSpace.exp ((t - u) • Q ξ))
      ((duhamelVariationCLM (Q p) (R p) t).comp (DQ.prod DR)) p := by
  have hk := hasFDerivAt_duhamelKernel (Q p) (R p) t; rw [← hk.fderiv] at hk
  exact hk.comp p (hQ.prodMk hR)

/-- **3-term second-order Duhamel derivative** of a one-parameter first-order Duhamel integral. -/
theorem hasDerivAt_integral_exp_smul_mul_exp_smul {Q R : ℝ → A} {Q' R' : A} {p : ℝ}
    (hQ : HasDerivAt Q Q' p) (hR : HasDerivAt R R' p) (t : ℝ) :
    HasDerivAt (fun ξ ↦ ∫ u in (0 : ℝ)..t,
        NormedSpace.exp (u • Q ξ) * R ξ * NormedSpace.exp ((t - u) • Q ξ))
      ((∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Q p) * R' * NormedSpace.exp ((t - u) • Q p)) +
      (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Q p) * Q' * (∫ v in (0 : ℝ)..(t - u),
        NormedSpace.exp (v • Q p) * R p * NormedSpace.exp ((t - u - v) • Q p))) +
      (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Q p) * R p * (∫ v in (0 : ℝ)..(t - u),
        NormedSpace.exp (v • Q p) * Q' * NormedSpace.exp ((t - u - v) • Q p)))) p := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, duhamelVariationCLM_apply] using
    (hasFDerivAt_integral_exp_smul_mul_exp_smul hQ.hasFDerivAt hR.hasFDerivAt t).hasDerivAt

/-- **Second-order parametric Duhamel formula** for `Q : ℝ → ℝ → A`. -/
theorem hasDerivAt_second_order_duhamel {Q : ℝ → ℝ → A} {Q₂ : ℝ → A} {Q₁ Q₁₂ : A}
    {p₁ p₂ : ℝ} (h₁ : HasDerivAt (fun s₁ ↦ Q s₁ p₂) Q₁ p₁)
    (h₂ : ∀ᶠ s₁ in 𝓝 p₁, HasDerivAt (fun s₂ ↦ Q s₁ s₂) (Q₂ s₁) p₂)
    (h₁₂ : HasDerivAt Q₂ Q₁₂ p₁) (t : ℝ) :
    HasDerivAt (fun s₁ ↦ deriv (fun s₂ ↦ NormedSpace.exp (t • Q s₁ s₂)) p₂)
      ((∫ u in (0 : ℝ)..t,
        NormedSpace.exp (u • Q p₁ p₂) * Q₁₂ * NormedSpace.exp ((t - u) • Q p₁ p₂)) +
      (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Q p₁ p₂) * Q₁ * (∫ v in (0 : ℝ)..(t - u),
        NormedSpace.exp (v • Q p₁ p₂) * Q₂ p₁ * NormedSpace.exp ((t - u - v) • Q p₁ p₂))) +
      (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Q p₁ p₂) * Q₂ p₁ * (∫ v in (0 : ℝ)..(t - u),
        NormedSpace.exp (v • Q p₁ p₂) * Q₁ * NormedSpace.exp ((t - u - v) • Q p₁ p₂)))) p₁ :=
  (hasDerivAt_integral_exp_smul_mul_exp_smul h₁ h₁₂ t).congr_of_eventuallyEq
    (h₂.mono fun _ hs₁ ↦ (hasDerivAt_exp_smul_comp hs₁ t).deriv)

/-- **Second-order directional Duhamel formula** for a `C²` family `Q : E → A`. -/
theorem hasDerivAt_deriv_exp_smul_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q : E → A} {U : Set E} (hU : IsOpen U) (hQ : ContDiffOn ℝ 2 Q U)
    {p : E} (hp : p ∈ U) (v₁ v₂ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fun ξ ↦ NormedSpace.exp (t • Q ξ)) (p + s • v₁) v₂)
      ((∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Q p) *
          fderiv ℝ (fun ξ ↦ fderiv ℝ Q ξ v₂) p v₁ * NormedSpace.exp ((t - u) • Q p)) +
      (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Q p) * fderiv ℝ Q p v₁ * (∫ v in (0 : ℝ)..(t - u),
        NormedSpace.exp (v • Q p) * fderiv ℝ Q p v₂ * NormedSpace.exp ((t - u - v) • Q p))) +
      (∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Q p) * fderiv ℝ Q p v₂ * (∫ v in (0 : ℝ)..(t - u),
        NormedSpace.exp (v • Q p) * fderiv ℝ Q p v₁ * NormedSpace.exp ((t - u - v) • Q p))))
      0 := by
  have h_diff_Q : ∀ ξ ∈ U, HasFDerivAt Q (fderiv ℝ Q ξ) ξ := fun ξ hξ ↦
    ((hQ.differentiableOn (by simp) ξ hξ).differentiableAt (hU.mem_nhds hξ)).hasFDerivAt
  have hline : HasDerivAt (fun s₁ : ℝ ↦ p + s₁ • v₁) v₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v₁ |>.const_add p
  have h1 : HasDerivAt (fun s₁ : ℝ ↦ Q (p + s₁ • v₁)) (fderiv ℝ Q p v₁) 0 := by
    have hc := (h_diff_Q p hp).comp_hasDerivAt_of_eq 0 hline (by simp)
    simpa [Function.comp_def] using hc
  have h_nhd : ∀ᶠ s₁ : ℝ in 𝓝 0, p + s₁ • v₁ ∈ U :=
    ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.tendsto).eventually
      (by simpa using hU.mem_nhds hp)
  have h_Q2_nhd : ∀ᶠ s₁ : ℝ in 𝓝 0,
      fderiv ℝ (fun ξ ↦ NormedSpace.exp (t • Q ξ)) (p + s₁ • v₁) v₂ =
        ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Q (p + s₁ • v₁)) *
          fderiv ℝ Q (p + s₁ • v₁) v₂ * NormedSpace.exp ((t - u) • Q (p + s₁ • v₁)) := by
    filter_upwards [h_nhd] with s₁ hs₁
    rw [(hasFDerivAt_exp_smul_comp (h_diff_Q (p + s₁ • v₁) hs₁) t).fderiv]
    simp only [ContinuousLinearMap.comp_apply, expFDeriv_smul_apply]
  have hfderiv_Q_v2 : ContDiffOn ℝ 1 (fun ξ ↦ fderiv ℝ Q ξ v₂) U :=
    (ContinuousLinearMap.apply ℝ A v₂).contDiff.comp_contDiffOn
      (hQ.fderiv_of_isOpen hU (by norm_num))
  have h12 : HasDerivAt (fun s₁ : ℝ ↦ fderiv ℝ Q (p + s₁ • v₁) v₂)
      (fderiv ℝ (fun ξ ↦ fderiv ℝ Q ξ v₂) p v₁) 0 := by
    have hd := ((hfderiv_Q_v2.differentiableOn (by simp) p hp).differentiableAt
      (hU.mem_nhds hp)).hasFDerivAt
    have hc := hd.comp_hasDerivAt_of_eq 0 hline (by simp)
    simpa [Function.comp_def] using hc
  simpa only [zero_smul, add_zero] using
    (hasDerivAt_integral_exp_smul_mul_exp_smul h1 h12 t).congr_of_eventuallyEq h_Q2_nhd

end SecondOrderBanach

end NormedSpace

/-! ### 3. Matrix Duhamel perturbation formulas and `mulVec` specialization -/

namespace Matrix

section MatrixDuhamel

variable {m n S : Type*}

private lemma intervalIntegrable_sum_smul_const {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (c : ι → ℝ → ℝ) (v : ι → E) (a b : ℝ)
    (hc : ∀ i ∈ s, IntervalIntegrable (c i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, c i u • v i) volume a b := by
  have h : (fun u ↦ ∑ i ∈ s, c i u • v i) = ∑ i ∈ s, fun u ↦ c i u • v i := by ext u; simp
  rw [h]; exact IntervalIntegrable.sum s fun i hi ↦
    ⟨(hc i hi).1.smul_const (v i), (hc i hi).2.smul_const (v i)⟩

private lemma intervalIntegral_eq_of_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ι : Type*} [Fintype ι] (b : ι → E) (coord : ι → E →ₗ[ℝ] ℝ)
    (C : ℝ) (hC : ∀ i v, ‖coord i v‖ ≤ C * ‖v‖)
    (hbasis : ∀ v : E, v = ∑ i, coord i v • b i) {F : ℝ → E} {a c : ℝ}
    (hF : ∀ i, IntervalIntegrable (fun u ↦ coord i (F u)) volume a c) (i : ι) :
    coord i (∫ u in a..c, F u) = ∫ u in a..c, coord i (F u) := by
  have hsum : F = fun u ↦ ∑ j, coord j (F u) • b j := funext fun u ↦ hbasis (F u)
  have hF_int : IntervalIntegrable F volume a c := by
    rw [hsum]
    exact intervalIntegrable_sum_smul_const Finset.univ (fun j u ↦ coord j (F u)) b a c
      fun j _ ↦ hF j
  exact ((coord i).mkContinuous C (hC i)).intervalIntegral_comp_comm hF_int |>.symm

private lemma algebra_intervalIntegral_eq_of_basis {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {ι : Type*} [Fintype ι] (b : ι → A) (coord : ι → A →ₗ[ℝ] ℝ)
    (C : ℝ) (hC : ∀ i v, ‖coord i v‖ ≤ C * ‖v‖)
    (hbasis : ∀ v : A, v = ∑ i, coord i v • b i) {F : ℝ → A} {a c : ℝ}
    (hF : ∀ i, IntervalIntegrable (fun u ↦ coord i (F u)) volume a c) (i : ι) :
    coord i (∫ u in a..c, F u) = ∫ u in a..c, coord i (F u) :=
  intervalIntegral_eq_of_basis b coord C hC hbasis hF i

private lemma matrix_eq_sum_single_aux [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℝ) :
    M = ∑ p : m × n, M p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
  ext r c; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by simp [hi'])
      (by simp), Finset.sum_eq_single c (fun j' _ hj' ↦ by simp [hj']) (by simp)]
  simp

section MatrixOperatorBridge
open scoped Matrix.Norms.Operator

/-- Bridge between Bochner interval integrals on `Matrix m n ℝ` and
`Matrix.matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_eq_intervalIntegral [Fintype m] [Fintype n]
    {F : ℝ → Matrix m n ℝ} {a b : ℝ}
    (hF : ∀ i j, IntervalIntegrable (fun u ↦ F u i j) volume a b) :
    (∫ u in a..b, F u) = Matrix.matrixIntervalIntegral F a b := by
  classical
  ext i j
  let coord : m × n → Matrix m n ℝ →ₗ[ℝ] ℝ := fun p ↦
    { toFun := fun M ↦ M p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h := intervalIntegral_eq_of_basis (fun p : m × n ↦ Matrix.single p.1 p.2 (1 : ℝ)) coord 1
    (fun p M ↦ by
      change ‖M p.1 p.2‖ ≤ 1 * ‖M‖
      rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm M p.1 p.2)
    (fun M ↦ matrix_eq_sum_single_aux M) (fun p ↦ hF p.1 p.2) (i, j)
  change (∫ u in a..b, F u) i j = ∫ u in a..b, F u i j at h
  simpa only [Matrix.matrixIntervalIntegral_apply] using h

end MatrixOperatorBridge

section MatrixRingBridge
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private lemma matrix_ring_intervalIntegral_eq [Fintype S] [DecidableEq S]
    {F : ℝ → Matrix S S ℝ} {a b : ℝ}
    (hF : ∀ i j, IntervalIntegrable (fun u ↦ F u i j) volume a b) :
    (∫ u in a..b, F u) = Matrix.matrixIntervalIntegral F a b := by
  let _ : CompleteSpace (Matrix S S ℝ) := inferInstanceAs (CompleteSpace (S → S → ℝ))
  ext i j
  let coord : S × S → Matrix S S ℝ →ₗ[ℝ] ℝ := fun p ↦
    { toFun := fun M ↦ M p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h := algebra_intervalIntegral_eq_of_basis (fun p : S × S ↦ Matrix.single p.1 p.2 (1 : ℝ))
    coord 1
    (fun p M ↦ by
      change ‖M p.1 p.2‖ ≤ 1 * ‖M‖
      rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm M p.1 p.2)
    (fun M ↦ matrix_eq_sum_single_aux M) (fun p ↦ hF p.1 p.2) (i, j)
  change (∫ u in a..b, F u) i j = ∫ u in a..b, F u i j at h
  simpa only [Matrix.matrixIntervalIntegral_apply] using h

end MatrixRingBridge

/-- Commuting `Matrix.mulVec` evaluation at `x` with `Matrix.matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_mulVec_apply [Fintype n] {F : ℝ → Matrix m n ℝ} {a b : ℝ}
    {f : n → ℝ} {x : m} (hF : ∀ j, IntervalIntegrable (fun u ↦ F u x j) volume a b) :
    (Matrix.matrixIntervalIntegral F a b *ᵥ f) x = ∫ u in a..b, (F u *ᵥ f) x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.matrixIntervalIntegral_apply]
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦ (hF j).mul_const (f j)]

/-- Left matrix-vector action `M ↦ M *ᵥ f` bundled as a continuous linear map. -/
def mulVecLeftCLM [Fintype S] (f : S → ℝ) : Matrix S S ℝ →L[ℝ] (S → ℝ) :=
  { toFun := fun M ↦ M *ᵥ f
    map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ f
    map_smul' := fun c M ↦ Matrix.smul_mulVec c M f
    cont := continuous_id.matrix_mulVec continuous_const }

/-- Definitional expansion of `Matrix.mulVecLeftCLM`. -/
theorem mulVecLeftCLM_def [Fintype S] (f : S → ℝ) :
    mulVecLeftCLM f =
      { toFun := fun M ↦ M *ᵥ f
        map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ f
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M f
        cont := (mulVecLeftCLM f).cont } := rfl

/-- Evaluation of `Matrix.mulVecLeftCLM`. -/
@[simp, grind =]
theorem mulVecLeftCLM_apply [Fintype S] (f : S → ℝ) (M : Matrix S S ℝ) :
    mulVecLeftCLM f M = M *ᵥ f := rfl

private lemma hasDerivAt_mulVec_apply [Fintype n] {g : ℝ → Matrix m n ℝ} {g' : Matrix m n ℝ}
    {p : ℝ} (hg : HasDerivAt g g' p) (f : n → ℝ) (x : m) :
    HasDerivAt (fun s ↦ (g s *ᵥ f) x) ((g' *ᵥ f) x) p := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦
    ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hg) x) j).mul_const (f j))

private lemma hasDerivAt_mulVec [Fintype n] {g : ℝ → Matrix m n ℝ} {g' : Matrix m n ℝ} {p : ℝ}
    (hg : HasDerivAt g g' p) (f : n → ℝ) :
    HasDerivAt (fun s ↦ g s *ᵥ f) (g' *ᵥ f) p :=
  hasDerivAt_pi.mpr fun x ↦ hasDerivAt_mulVec_apply hg f x

variable [Fintype S] [DecidableEq S]

private lemma continuous_exp_smul_mul_exp_smul (X Y Z : Matrix S S ℝ) (t : ℝ) :
    Continuous fun u : ℝ ↦ NormedSpace.exp (u • X) * Y * NormedSpace.exp ((t - u) • Z) :=
  ((Matrix.continuous_exp_smul X).matrix_mul continuous_const).matrix_mul
    ((Matrix.continuous_exp_smul Z).comp (continuous_const.sub continuous_id))

/-- Continuous linear map representing the Fréchet derivative of `X ↦ NormedSpace.exp (t • X)`. -/
def duhamelIntegralCLM (X : Matrix S S ℝ) (t : ℝ) : Matrix S S ℝ →L[ℝ] Matrix S S ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ Matrix.matrixIntervalIntegral
        (fun u ↦ NormedSpace.exp (u • X) * Y * NormedSpace.exp ((t - u) • X)) 0 t
      map_add' := fun Y₁ Y₂ ↦ by
        rw [← Matrix.matrixIntervalIntegral_add
          (fun i j ↦ Matrix.intervalIntegrable_apply_of_continuous
            (continuous_exp_smul_mul_exp_smul X Y₁ X t) 0 t i j)
          (fun i j ↦ Matrix.intervalIntegrable_apply_of_continuous
            (continuous_exp_smul_mul_exp_smul X Y₂ X t) 0 t i j)]
        congr 1; ext u i j; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Y ↦ by
        rw [RingHom.id_apply, ← Matrix.matrixIntervalIntegral_smul]
        congr 1; ext u i j; simp }

/-- Definitional expansion of `Matrix.duhamelIntegralCLM`. -/
theorem duhamelIntegralCLM_def (X : Matrix S S ℝ) (t : ℝ) :
    duhamelIntegralCLM X t = LinearMap.toContinuousLinearMap
      { toFun := fun Y ↦ Matrix.matrixIntervalIntegral
          (fun u ↦ NormedSpace.exp (u • X) * Y * NormedSpace.exp ((t - u) • X)) 0 t
        map_add' := (duhamelIntegralCLM X t).toLinearMap.map_add'
        map_smul' := (duhamelIntegralCLM X t).toLinearMap.map_smul' } := rfl

/-- Evaluation of `Matrix.duhamelIntegralCLM` on a perturbation matrix `Y`. -/
@[simp, grind =]
theorem duhamelIntegralCLM_apply (X Y : Matrix S S ℝ) (t : ℝ) :
    duhamelIntegralCLM X t Y = Matrix.matrixIntervalIntegral
      (fun u ↦ NormedSpace.exp (u • X) * Y * NormedSpace.exp ((t - u) • X)) 0 t := rfl

section MatrixRingDuhamel
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private lemma completeSpace_matrix_ring :
    @CompleteSpace (Matrix S S ℝ)
      Matrix.linftyOpNormedRing.toNonUnitalNormedRing.toNormedAddCommGroup.toUniformSpace :=
  inferInstanceAs (CompleteSpace (S → S → ℝ))

/-- **Duhamel's scaled finite-increment perturbation formula** on `Matrix S S ℝ`. -/
theorem exp_smul_sub_exp_smul_eq_matrixIntervalIntegral (A B : Matrix S S ℝ) (t : ℝ) :
    NormedSpace.exp (t • B) - NormedSpace.exp (t • A) = Matrix.matrixIntervalIntegral
      (fun u ↦ NormedSpace.exp (u • B) * (B - A) * NormedSpace.exp ((t - u) • A)) 0 t := by
  let _ := completeSpace_matrix_ring (S := S)
  rw [← matrix_ring_intervalIntegral_eq fun i j ↦ Matrix.intervalIntegrable_apply_of_continuous
    (continuous_exp_smul_mul_exp_smul B (B - A) A t) 0 t i j]
  exact NormedSpace.exp_smul_sub_exp_smul_eq_integral A B t

/-- **Symmetric Duhamel finite-increment perturbation formula** on `Matrix S S ℝ`. -/
theorem exp_smul_sub_exp_smul_eq_matrixIntervalIntegral_symm (A B : Matrix S S ℝ) (t : ℝ) :
    NormedSpace.exp (t • B) - NormedSpace.exp (t • A) = Matrix.matrixIntervalIntegral
      (fun u ↦ NormedSpace.exp (u • A) * (B - A) * NormedSpace.exp ((t - u) • B)) 0 t := by
  let _ := completeSpace_matrix_ring (S := S)
  rw [← matrix_ring_intervalIntegral_eq fun i j ↦ Matrix.intervalIntegrable_apply_of_continuous
    (continuous_exp_smul_mul_exp_smul A (B - A) B t) 0 t i j]
  exact NormedSpace.exp_smul_sub_exp_smul_eq_integral_symm A B t

/-- First parametric derivative of `ξ ↦ NormedSpace.exp (t • Q ξ)`. -/
theorem hasDerivAt_exp_smul_matrix_comp {Q : ℝ → Matrix S S ℝ} {Q' : Matrix S S ℝ} {p : ℝ}
    (hQ : HasDerivAt Q Q' p) (t : ℝ) :
    HasDerivAt (fun ξ ↦ NormedSpace.exp (t • Q ξ)) (Matrix.matrixIntervalIntegral
      (fun u ↦ NormedSpace.exp (u • Q p) * Q' * NormedSpace.exp ((t - u) • Q p)) 0 t) p := by
  let _ := completeSpace_matrix_ring (S := S)
  rw [← matrix_ring_intervalIntegral_eq fun i j ↦ Matrix.intervalIntegrable_apply_of_continuous
    (continuous_exp_smul_mul_exp_smul (Q p) Q' (Q p) t) 0 t i j]
  exact NormedSpace.hasDerivAt_exp_smul_comp hQ t

/-- First parametric Fréchet derivative of `ξ ↦ NormedSpace.exp (t • Q ξ)`. -/
theorem hasFDerivAt_exp_smul_matrix_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → Matrix S S ℝ} {DQ : E →L[ℝ] Matrix S S ℝ} {p : E}
    (hQ : HasFDerivAt Q DQ p) (t : ℝ) :
    HasFDerivAt (fun ξ ↦ NormedSpace.exp (t • Q ξ))
      ((duhamelIntegralCLM (Q p) t).comp DQ) p := by
  let _ := completeSpace_matrix_ring (S := S)
  refine (NormedSpace.hasFDerivAt_exp_smul_comp hQ t).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  change (t • TauCeti.expFDeriv ℝ (t • Q p)) (DQ h) = Matrix.matrixIntervalIntegral
    (fun u ↦ NormedSpace.exp (u • Q p) * DQ h * NormedSpace.exp ((t - u) • Q p)) 0 t
  have h1 : (t • TauCeti.expFDeriv ℝ (t • Q p)) (DQ h) =
      ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • Q p) * DQ h * NormedSpace.exp ((t - u) • Q p) := by
    convert NormedSpace.expFDeriv_smul_apply (Q p) (DQ h) t
    all_goals rfl
  exact h1.trans (matrix_ring_intervalIntegral_eq fun i j ↦
    Matrix.intervalIntegrable_apply_of_continuous
      (continuous_exp_smul_mul_exp_smul (Q p) (DQ h) (Q p) t) 0 t i j)

private lemma continuous_nested_duhamel (X Y Z : Matrix S S ℝ) (t : ℝ) :
    Continuous fun u : ℝ ↦ NormedSpace.exp (u • X) * Y * Matrix.matrixIntervalIntegral
      (fun v ↦ NormedSpace.exp (v • X) * Z * NormedSpace.exp ((t - u - v) • X)) 0 (t - u) := by
  let _ := completeSpace_matrix_ring (S := S)
  have h_eq : (fun u : ℝ ↦ Matrix.matrixIntervalIntegral
      (fun v ↦ NormedSpace.exp (v • X) * Z * NormedSpace.exp ((t - u - v) • X)) 0 (t - u)) =
      fun u ↦ ((t - u) • TauCeti.expFDeriv ℝ ((t - u) • X)) Z := by
    funext u
    refine (matrix_ring_intervalIntegral_eq fun a b ↦ Matrix.intervalIntegrable_apply_of_continuous
      (continuous_exp_smul_mul_exp_smul X Z X (t - u)) 0 (t - u) a b).symm.trans ?_
    convert (NormedSpace.expFDeriv_smul_apply X Z (t - u)).symm
    all_goals rfl
  have hfderiv_cont : Continuous fun r : ℝ ↦ TauCeti.expFDeriv ℝ (r • X) :=
    (((NormedSpace.contDiff_exp ℝ (k := 1)).continuous_fderiv (by norm_num)).congr
      fun z ↦ TauCeti.fderiv_exp z).comp (continuous_id.smul continuous_const)
  have hE : Continuous fun u : ℝ ↦ Matrix.matrixIntervalIntegral
      (fun v ↦ NormedSpace.exp (v • X) * Z * NormedSpace.exp ((t - u - v) • X)) 0 (t - u) := by
    rw [h_eq]; exact ((continuous_const.sub continuous_id).smul
      (hfderiv_cont.comp (continuous_const.sub continuous_id))).clm_apply continuous_const
  exact ((Matrix.continuous_exp_smul X).matrix_mul continuous_const).matrix_mul hE

/-- **Second-order matrix Duhamel formula** in `Matrix.matrixIntervalIntegral` form. -/
theorem hasDerivAt_second_order_matrix_duhamel {Q : ℝ → ℝ → Matrix S S ℝ}
    {Q₂ : ℝ → Matrix S S ℝ} {Q₁ Q₁₂ : Matrix S S ℝ} {p₁ p₂ : ℝ}
    (h₁ : HasDerivAt (fun s₁ ↦ Q s₁ p₂) Q₁ p₁)
    (h₂ : ∀ᶠ s₁ in 𝓝 p₁, HasDerivAt (fun s₂ ↦ Q s₁ s₂) (Q₂ s₁) p₂)
    (h₁₂ : HasDerivAt Q₂ Q₁₂ p₁) (t : ℝ) :
    HasDerivAt (fun s₁ ↦ deriv (fun s₂ ↦ NormedSpace.exp (t • Q s₁ s₂)) p₂)
      (Matrix.matrixIntervalIntegral
        (fun u ↦ NormedSpace.exp (u • Q p₁ p₂) * Q₁₂ * NormedSpace.exp ((t - u) • Q p₁ p₂)) 0 t +
      Matrix.matrixIntervalIntegral
        (fun u ↦ NormedSpace.exp (u • Q p₁ p₂) * Q₁ * Matrix.matrixIntervalIntegral
          (fun v ↦ NormedSpace.exp (v • Q p₁ p₂) * Q₂ p₁ *
            NormedSpace.exp ((t - u - v) • Q p₁ p₂)) 0 (t - u)) 0 t +
      Matrix.matrixIntervalIntegral
        (fun u ↦ NormedSpace.exp (u • Q p₁ p₂) * Q₂ p₁ * Matrix.matrixIntervalIntegral
          (fun v ↦ NormedSpace.exp (v • Q p₁ p₂) * Q₁ *
            NormedSpace.exp ((t - u - v) • Q p₁ p₂)) 0 (t - u)) 0 t) p₁ := by
  let _ := completeSpace_matrix_ring (S := S)
  have h1 := (matrix_ring_intervalIntegral_eq fun i j ↦
    Matrix.intervalIntegrable_apply_of_continuous
      (continuous_exp_smul_mul_exp_smul (Q p₁ p₂) Q₁₂ (Q p₁ p₂) t) 0 t i j).symm
  have h2 := (matrix_ring_intervalIntegral_eq fun i j ↦
    Matrix.intervalIntegrable_apply_of_continuous
      (continuous_nested_duhamel (Q p₁ p₂) Q₁ (Q₂ p₁) t) 0 t i j).symm
  have h3 := (matrix_ring_intervalIntegral_eq fun i j ↦
    Matrix.intervalIntegrable_apply_of_continuous
      (continuous_nested_duhamel (Q p₁ p₂) (Q₂ p₁) Q₁ t) 0 t i j).symm
  have hinner (Y : Matrix S S ℝ) (u : ℝ) : Matrix.matrixIntervalIntegral
      (fun v ↦ NormedSpace.exp (v • Q p₁ p₂) * Y * NormedSpace.exp ((t - u - v) • Q p₁ p₂))
      0 (t - u) = ∫ v in (0 : ℝ)..(t - u),
        NormedSpace.exp (v • Q p₁ p₂) * Y * NormedSpace.exp ((t - u - v) • Q p₁ p₂) :=
    (matrix_ring_intervalIntegral_eq fun a b ↦ Matrix.intervalIntegrable_apply_of_continuous
      (continuous_exp_smul_mul_exp_smul (Q p₁ p₂) Y (Q p₁ p₂) (t - u)) 0 (t - u) a b).symm
  simp_rw [hinner] at h2 h3 ⊢; rw [h1, h2, h3]
  exact NormedSpace.hasDerivAt_second_order_duhamel h₁ h₂ h₁₂ t

end MatrixRingDuhamel

/-- First parametric derivative of `ξ ↦ NormedSpace.exp (t • Q ξ) *ᵥ f`. -/
theorem hasDerivAt_exp_smul_matrix_mulVec {Q : ℝ → Matrix S S ℝ} {Q' : Matrix S S ℝ} {p : ℝ}
    (hQ : HasDerivAt Q Q' p) (t : ℝ) (f : S → ℝ) :
    HasDerivAt (fun ξ ↦ NormedSpace.exp (t • Q ξ) *ᵥ f) (Matrix.matrixIntervalIntegral
      (fun u ↦ NormedSpace.exp (u • Q p) * Q' * NormedSpace.exp ((t - u) • Q p)) 0 t *ᵥ f) p :=
  hasDerivAt_mulVec (hasDerivAt_exp_smul_matrix_comp hQ t) f

/-- Coordinatewise first parametric derivative of `ξ ↦ (NormedSpace.exp (t • Q ξ) *ᵥ f) x`. -/
theorem hasDerivAt_exp_smul_matrix_mulVec_apply {Q : ℝ → Matrix S S ℝ} {Q' : Matrix S S ℝ} {p : ℝ}
    (hQ : HasDerivAt Q Q' p) (t : ℝ) (f : S → ℝ) (x : S) :
    HasDerivAt (fun ξ ↦ (NormedSpace.exp (t • Q ξ) *ᵥ f) x) (∫ u in (0 : ℝ)..t,
      ((NormedSpace.exp (u • Q p) * Q' * NormedSpace.exp ((t - u) • Q p)) *ᵥ f) x) p := by
  have hc := hasDerivAt_mulVec_apply (hasDerivAt_exp_smul_matrix_comp hQ t) f x
  rw [matrixIntervalIntegral_mulVec_apply fun j ↦ Matrix.intervalIntegrable_apply_of_continuous
    (continuous_exp_smul_mul_exp_smul (Q p) Q' (Q p) t) 0 t x j] at hc
  exact hc

/-- First parametric Fréchet derivative of `ξ ↦ NormedSpace.exp (t • Q ξ) *ᵥ f`. -/
theorem hasFDerivAt_exp_smul_matrix_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → Matrix S S ℝ} {DQ : E →L[ℝ] Matrix S S ℝ} {p : E}
    (hQ : HasFDerivAt Q DQ p) (t : ℝ) (f : S → ℝ) :
    HasFDerivAt (fun ξ ↦ NormedSpace.exp (t • Q ξ) *ᵥ f)
      ((mulVecLeftCLM f).comp ((duhamelIntegralCLM (Q p) t).comp DQ)) p := by
  open scoped Matrix.Norms.Operator in
  exact (mulVecLeftCLM f).hasFDerivAt.comp p (hasFDerivAt_exp_smul_matrix_comp hQ t)

/-- **Coordinatewise second-order matrix Duhamel formula** for `mulVec`. -/
theorem hasDerivAt_second_order_matrix_mulVec {Q : ℝ → ℝ → Matrix S S ℝ}
    {Q₂ : ℝ → Matrix S S ℝ} {Q₁ Q₁₂ : Matrix S S ℝ} {p₁ p₂ : ℝ}
    (h₁ : HasDerivAt (fun s₁ ↦ Q s₁ p₂) Q₁ p₁)
    (h₂ : ∀ᶠ s₁ in 𝓝 p₁, HasDerivAt (fun s₂ ↦ Q s₁ s₂) (Q₂ s₁) p₂)
    (h₁₂ : HasDerivAt Q₂ Q₁₂ p₁) (t : ℝ) (f : S → ℝ) (x : S) :
    HasDerivAt (fun s₁ ↦ deriv (fun s₂ ↦ (NormedSpace.exp (t • Q s₁ s₂) *ᵥ f) x) p₂)
      (∫ u in (0 : ℝ)..t,
        (((NormedSpace.exp (u • Q p₁ p₂) * Q₁₂ * NormedSpace.exp ((t - u) • Q p₁ p₂)) *ᵥ f) x +
        ((NormedSpace.exp (u • Q p₁ p₂) * Q₁ * Matrix.matrixIntervalIntegral
          (fun v ↦ NormedSpace.exp (v • Q p₁ p₂) * Q₂ p₁ *
            NormedSpace.exp ((t - u - v) • Q p₁ p₂)) 0 (t - u)) *ᵥ f) x +
        ((NormedSpace.exp (u • Q p₁ p₂) * Q₂ p₁ * Matrix.matrixIntervalIntegral
          (fun v ↦ NormedSpace.exp (v • Q p₁ p₂) * Q₁ *
            NormedSpace.exp ((t - u - v) • Q p₁ p₂)) 0 (t - u)) *ᵥ f) x)) p₁ := by
  have hev : (fun s₁ ↦ deriv (fun s₂ ↦ (NormedSpace.exp (t • Q s₁ s₂) *ᵥ f) x) p₂) =ᶠ[𝓝 p₁]
      fun s₁ ↦ (deriv (fun s₂ ↦ NormedSpace.exp (t • Q s₁ s₂)) p₂ *ᵥ f) x := by
    filter_upwards [h₂] with s₁ hs₁
    have hd := hasDerivAt_exp_smul_matrix_comp hs₁ t
    have hdc := hasDerivAt_mulVec_apply hd f x
    open scoped Matrix.Norms.Operator in
    exact hdc.deriv.trans (congrArg (fun M : Matrix S S ℝ ↦ (M *ᵥ f) x) hd.deriv).symm
  have hmain := (hasDerivAt_mulVec_apply
    (hasDerivAt_second_order_matrix_duhamel h₁ h₂ h₁₂ t) f x).congr_of_eventuallyEq hev
  have h1_int : IntervalIntegrable
      (fun u ↦ ((NormedSpace.exp (u • Q p₁ p₂) * Q₁₂ *
        NormedSpace.exp ((t - u) • Q p₁ p₂)) *ᵥ f) x) volume 0 t :=
    ((continuous_apply x).comp ((continuous_exp_smul_mul_exp_smul (Q p₁ p₂) Q₁₂
      (Q p₁ p₂) t).matrix_mulVec continuous_const)).intervalIntegrable 0 t
  have h23_int (Y Z : Matrix S S ℝ) : IntervalIntegrable
      (fun u ↦ ((NormedSpace.exp (u • Q p₁ p₂) * Y * Matrix.matrixIntervalIntegral
        (fun v ↦ NormedSpace.exp (v • Q p₁ p₂) * Z * NormedSpace.exp ((t - u - v) • Q p₁ p₂))
        0 (t - u)) *ᵥ f) x) volume 0 t :=
    ((continuous_apply x).comp ((continuous_nested_duhamel (Q p₁ p₂) Y Z t).matrix_mulVec
      continuous_const)).intervalIntegrable 0 t
  have h12_int : IntervalIntegrable
      (fun u ↦ ((NormedSpace.exp (u • Q p₁ p₂) * Q₁₂ *
        NormedSpace.exp ((t - u) • Q p₁ p₂)) *ᵥ f) x +
        ((NormedSpace.exp (u • Q p₁ p₂) * Q₁ * Matrix.matrixIntervalIntegral
          (fun v ↦ NormedSpace.exp (v • Q p₁ p₂) * Q₂ p₁ *
            NormedSpace.exp ((t - u - v) • Q p₁ p₂)) 0 (t - u)) *ᵥ f) x) volume 0 t :=
    h1_int.add (h23_int Q₁ (Q₂ p₁))
  refine hmain.congr_deriv ?_
  simp only [Matrix.add_mulVec, Pi.add_apply,
    matrixIntervalIntegral_mulVec_apply (fun j ↦ Matrix.intervalIntegrable_apply_of_continuous
      (continuous_exp_smul_mul_exp_smul (Q p₁ p₂) Q₁₂ (Q p₁ p₂) t) 0 t x j),
    matrixIntervalIntegral_mulVec_apply (fun j ↦ Matrix.intervalIntegrable_apply_of_continuous
      (continuous_nested_duhamel (Q p₁ p₂) Q₁ (Q₂ p₁) t) 0 t x j),
    matrixIntervalIntegral_mulVec_apply (fun j ↦ Matrix.intervalIntegrable_apply_of_continuous
      (continuous_nested_duhamel (Q p₁ p₂) (Q₂ p₁) Q₁ t) 0 t x j)]
  rw [← intervalIntegral.integral_add h1_int (h23_int Q₁ (Q₂ p₁)),
    ← intervalIntegral.integral_add h12_int (h23_int (Q₂ p₁) Q₁)]

end MatrixDuhamel

end Matrix

/-! ### 4. Finite-state jump-operator BPA sensitivity formulas -/

namespace ProbabilityTheory

section JumpOpSensitivity

variable {S ι : Type*} [Fintype ι] [DecidableEq S]

/-- Conservative zero-row-sum rate matrix on `S` associated with jump maps `Δ : ι → S → S` and
channel rates `r : ι → S → ℝ`. -/
def jumpOpMatrix (Δ : ι → S → S) (r : ι → S → ℝ) : Matrix S S ℝ :=
  fun x y ↦ (∑ k with Δ k x = y, r k x) - (if x = y then ∑ k, r k x else 0)

/-- Definitional expansion of `ProbabilityTheory.jumpOpMatrix`. -/
theorem jumpOpMatrix_def (Δ : ι → S → S) (r : ι → S → ℝ) :
    jumpOpMatrix Δ r =
      fun x y ↦ (∑ k with Δ k x = y, r k x) - (if x = y then ∑ k, r k x else 0) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.jumpOpMatrix`. -/
@[simp, grind =]
theorem jumpOpMatrix_apply (Δ : ι → S → S) (r : ι → S → ℝ) (x y : S) :
    jumpOpMatrix Δ r x y = (∑ k with Δ k x = y, r k x) - (if x = y then ∑ k, r k x else 0) := rfl

/-- `ProbabilityTheory.jumpOpMatrix` maps zero rates to the zero matrix. -/
@[simp]
theorem jumpOpMatrix_zero (Δ : ι → S → S) : jumpOpMatrix Δ (0 : ι → S → ℝ) = 0 := by ext x y; simp

/-- Additivity of `ProbabilityTheory.jumpOpMatrix` in the rate family. -/
theorem jumpOpMatrix_add (Δ : ι → S → S) (r₁ r₂ : ι → S → ℝ) :
    jumpOpMatrix Δ (r₁ + r₂) = jumpOpMatrix Δ r₁ + jumpOpMatrix Δ r₂ := by
  ext x y; simp only [jumpOpMatrix_apply, Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib]
  split_ifs <;> ring

/-- Scalar homogeneity of `ProbabilityTheory.jumpOpMatrix` in the rate family. -/
theorem jumpOpMatrix_smul (Δ : ι → S → S) (c : ℝ) (r : ι → S → ℝ) :
    jumpOpMatrix Δ (c • r) = c • jumpOpMatrix Δ r := by
  ext x y
  simp only [jumpOpMatrix_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, ← Finset.mul_sum]
  split_ifs <;> ring

/-- Differentiation of `ξ ↦ jumpOpMatrix Δ (fun k x ↦ Φ k x ξ)` along a scalar parameter. -/
theorem hasDerivAt_jumpOpMatrix [Finite S] (Δ : ι → S → S) {Φ : ι → S → ℝ → ℝ} {Φ' : ι → S → ℝ}
    {θ : ℝ} (hΦ : ∀ k x, HasDerivAt (Φ k x) (Φ' k x) θ) :
    HasDerivAt (fun ξ ↦ jumpOpMatrix Δ (fun k x ↦ Φ k x ξ)) (jumpOpMatrix Δ Φ') θ := by
  let _ : Fintype S := Fintype.ofFinite S
  open scoped Matrix.Norms.Elementwise in
  refine hasDerivAt_pi.mpr fun x ↦ hasDerivAt_pi.mpr fun y ↦ ?_
  simp only [jumpOpMatrix_apply]
  refine HasDerivAt.sub (HasDerivAt.fun_sum fun k _ ↦ hΦ k x) ?_
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]; exact HasDerivAt.fun_sum fun k _ ↦ hΦ k x
  · simp only [hxy, ↓reduceIte]; exact hasDerivAt_const θ 0

section FintypeState

variable [Fintype S]

/-- Every row of `ProbabilityTheory.jumpOpMatrix Δ r` sums to `0`. -/
theorem sum_jumpOpMatrix_row (Δ : ι → S → S) (r : ι → S → ℝ) (x : S) :
    ∑ y : S, jumpOpMatrix Δ r x y = 0 := by
  simp only [jumpOpMatrix_apply, Finset.sum_sub_distrib]
  simp [Finset.sum_fiberwise Finset.univ (fun k ↦ Δ k x) (fun k ↦ r k x)]

/-- Matrix-vector action of `ProbabilityTheory.jumpOpMatrix Δ r` equals
`ProbabilityTheory.jumpOp Δ r`. -/
theorem jumpOpMatrix_mulVec (Δ : ι → S → S) (r : ι → S → ℝ) (g : S → ℝ) :
    jumpOpMatrix Δ r *ᵥ g = jumpOp Δ r g := by
  ext x
  simp only [Matrix.mulVec, dotProduct, jumpOpMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, jumpOp_apply]
  have hpart : ∑ y : S, (∑ k ∈ Finset.univ.filter (fun k ↦ Δ k x = y), r k x) * g y =
      ∑ k : ι, r k x * g (Δ k x) := by
    have h1 (y : S) : (∑ k ∈ Finset.univ.filter (fun k ↦ Δ k x = y), r k x) * g y =
        ∑ k ∈ Finset.univ.filter (fun k ↦ Δ k x = y), r k x * g (Δ k x) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    simp_rw [h1]; exact Finset.sum_fiberwise Finset.univ (fun k ↦ Δ k x) (fun k ↦ r k x * g (Δ k x))
  rw [hpart, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pointwise evaluation of `jumpOpMatrix Δ r *ᵥ g`. -/
@[simp, grind =]
theorem jumpOpMatrix_mulVec_apply (Δ : ι → S → S) (r : ι → S → ℝ) (g : S → ℝ) (x : S) :
    (jumpOpMatrix Δ r *ᵥ g) x = jumpOp Δ r g x := by rw [jumpOpMatrix_mulVec]

/-- Whenever all rates `r k x` are nonnegative, `jumpOpMatrix Δ r` is a Markov generator. -/
theorem isMarkovGenerator_jumpOpMatrix (Δ : ι → S → S) {r : ι → S → ℝ}
    (hr : ∀ k x, 0 ≤ r k x) : (jumpOpMatrix Δ r).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun x y hxy ↦ ?_, sum_jumpOpMatrix_row Δ r⟩
  simp only [jumpOpMatrix_apply, hxy, ↓reduceIte, sub_zero]
  exact Finset.sum_nonneg fun k _ ↦ hr k x

/-- `jumpOpMatrix Δ r` equals `jumpRateMatrix` of the aggregated off-diagonal rates. -/
theorem jumpOpMatrix_eq_jumpRateMatrix (Δ : ι → S → S) (r : ι → S → ℝ) :
    jumpOpMatrix Δ r = jumpRateMatrix (fun x y ↦ ∑ k with Δ k x = y, r k x) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp only [jumpOpMatrix_apply, ↓reduceIte, jumpRateMatrix_diag]
    have hfib := Finset.sum_fiberwise Finset.univ (fun k : ι ↦ Δ k x) (fun k ↦ r k x)
    rw [← hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]; ring
  · simp only [jumpOpMatrix_apply, hxy, ↓reduceIte, sub_zero, jumpRateMatrix_of_ne _ hxy]

private theorem jumpOp_exp_mulVec_apply_eq (Δ : ι → S → S) (Q : Matrix S S ℝ)
    (r : ι → S → ℝ) (B : Matrix S S ℝ) (f : S → ℝ) (x : S) :
    ((Q * jumpOpMatrix Δ r * B) *ᵥ f) x =
      ∑ y : S, Q x y * ∑ k : ι, r k y * ((B *ᵥ f) (Δ k y) - (B *ᵥ f) y) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, jumpOpMatrix_mulVec]
  simp only [Matrix.mulVec, dotProduct, jumpOp_apply]

/-- **First-order finite-state BPA sensitivity formula**. -/
theorem hasDerivAt_exp_smul_jumpOp (Δ : ι → S → S) {Φ : ι → S → ℝ → ℝ} {Φ' : ι → S → ℝ} {θ : ℝ}
    (hΦ : ∀ k y, HasDerivAt (Φ k y) (Φ' k y) θ) (t : ℝ) (f : S → ℝ) (x : S) :
    HasDerivAt
      (fun ξ ↦ (NormedSpace.exp (t • jumpOpMatrix Δ (fun k y ↦ Φ k y ξ)) *ᵥ f) x)
      (∫ u in (0 : ℝ)..t,
        ∑ y : S, NormedSpace.exp (u • jumpOpMatrix Δ (fun k z ↦ Φ k z θ)) x y *
          ∑ k : ι, Φ' k y *
            ((NormedSpace.exp ((t - u) • jumpOpMatrix Δ (fun k z ↦ Φ k z θ)) *ᵥ f) (Δ k y) -
              (NormedSpace.exp ((t - u) • jumpOpMatrix Δ (fun k z ↦ Φ k z θ)) *ᵥ f) y)) θ :=
  (Matrix.hasDerivAt_exp_smul_matrix_mulVec_apply
    (hasDerivAt_jumpOpMatrix Δ hΦ) t f x).congr_deriv
    (intervalIntegral.integral_congr fun _ _ ↦ jumpOp_exp_mulVec_apply_eq Δ _ Φ' _ f x)

/-- **Second-order 3-term finite-state BPA sensitivity formula**. -/
theorem hasDerivAt_deriv_exp_smul_jumpOp (Δ : ι → S → S)
    {Φ : ι → S → ℝ → ℝ → ℝ} {Φ₂ : ι → S → ℝ → ℝ} {Φ₁ Φ₁₂ : ι → S → ℝ} {p₁ p₂ : ℝ}
    (h₁ : ∀ k y, HasDerivAt (fun s₁ ↦ Φ k y s₁ p₂) (Φ₁ k y) p₁)
    (h₂ : ∀ k y, ∀ᶠ s₁ in 𝓝 p₁, HasDerivAt (fun s₂ ↦ Φ k y s₁ s₂) (Φ₂ k y s₁) p₂)
    (h₁₂ : ∀ k y, HasDerivAt (fun s₁ ↦ Φ₂ k y s₁) (Φ₁₂ k y) p₁)
    (t : ℝ) (f : S → ℝ) (x : S) :
    let Q : ℝ → ℝ → Matrix S S ℝ := fun s₁ s₂ ↦ jumpOpMatrix Δ (fun k z ↦ Φ k z s₁ s₂)
    let Ψ : S → ℝ → ℝ := fun z r ↦ (NormedSpace.exp (r • Q p₁ p₂) *ᵥ f) z
    let S₁ : S → ℝ → ℝ := fun z r ↦
      ∫ v in (0 : ℝ)..r, ∑ y : S, NormedSpace.exp (v • Q p₁ p₂) z y *
        ∑ k : ι, Φ₁ k y * (Ψ (Δ k y) (r - v) - Ψ y (r - v))
    let S₂ : S → ℝ → ℝ := fun z r ↦
      ∫ v in (0 : ℝ)..r, ∑ y : S, NormedSpace.exp (v • Q p₁ p₂) z y *
        ∑ k : ι, Φ₂ k y p₁ * (Ψ (Δ k y) (r - v) - Ψ y (r - v))
    HasDerivAt (fun s₁ ↦ deriv (fun s₂ ↦ (NormedSpace.exp (t • Q s₁ s₂) *ᵥ f) x) p₂)
      (∫ u in (0 : ℝ)..t, ∑ y : S, NormedSpace.exp (u • Q p₁ p₂) x y * ∑ k : ι,
        (Φ₁₂ k y * (Ψ (Δ k y) (t - u) - Ψ y (t - u)) +
          Φ₁ k y * (S₂ (Δ k y) (t - u) - S₂ y (t - u)) +
          Φ₂ k y p₁ * (S₁ (Δ k y) (t - u) - S₁ y (t - u)))) p₁ := by
  intro Q Ψ S₁ S₂
  have hQ₁ : HasDerivAt (fun s₁ ↦ Q s₁ p₂) (jumpOpMatrix Δ Φ₁) p₁ :=
    hasDerivAt_jumpOpMatrix Δ fun k y ↦ h₁ k y
  have h₂_all : ∀ᶠ s₁ in 𝓝 p₁, ∀ k y, HasDerivAt (fun s₂ ↦ Φ k y s₁ s₂) (Φ₂ k y s₁) p₂ := by
    rw [eventually_all]; intro k; rw [eventually_all]; exact h₂ k
  have hQ₂ : ∀ᶠ s₁ in 𝓝 p₁,
      HasDerivAt (fun s₂ ↦ Q s₁ s₂) (jumpOpMatrix Δ (fun k y ↦ Φ₂ k y s₁)) p₂ :=
    h₂_all.mono fun s₁ hs₁ ↦ hasDerivAt_jumpOpMatrix Δ hs₁
  have hQ₁₂ : HasDerivAt (fun s₁ ↦ jumpOpMatrix Δ (fun k y ↦ Φ₂ k y s₁))
      (jumpOpMatrix Δ Φ₁₂) p₁ := hasDerivAt_jumpOpMatrix Δ h₁₂
  refine (Matrix.hasDerivAt_second_order_matrix_mulVec hQ₁ hQ₂ hQ₁₂ t f x).congr_deriv
    (intervalIntegral.integral_congr fun u _ ↦ ?_)
  have hS_eq (r : ι → S → ℝ) (z : S) :
      (Matrix.matrixIntervalIntegral (fun v ↦ NormedSpace.exp (v • Q p₁ p₂) * jumpOpMatrix Δ r *
          NormedSpace.exp ((t - u - v) • Q p₁ p₂)) 0 (t - u) *ᵥ f) z =
        ∫ v in (0 : ℝ)..(t - u), ∑ y : S, NormedSpace.exp (v • Q p₁ p₂) z y *
          ∑ k : ι, r k y * (Ψ (Δ k y) (t - u - v) - Ψ y (t - u - v)) := by
    have hcont : Continuous fun v : ℝ ↦ NormedSpace.exp (v • Q p₁ p₂) * jumpOpMatrix Δ r *
        NormedSpace.exp ((t - u - v) • Q p₁ p₂) :=
      ((Matrix.continuous_exp_smul (Q p₁ p₂)).matrix_mul continuous_const).matrix_mul
        ((Matrix.continuous_exp_smul (Q p₁ p₂)).comp (continuous_const.sub continuous_id))
    rw [Matrix.matrixIntervalIntegral_mulVec_apply
      (fun j ↦ Matrix.intervalIntegrable_apply_of_continuous hcont 0 (t - u) z j)]
    exact intervalIntegral.integral_congr fun v _ ↦ jumpOp_exp_mulVec_apply_eq Δ _ r _ f z
  have hT1 := jumpOp_exp_mulVec_apply_eq Δ (NormedSpace.exp (u • Q p₁ p₂)) Φ₁₂
    (NormedSpace.exp ((t - u) • Q p₁ p₂)) f x
  have hT2 : ((NormedSpace.exp (u • Q p₁ p₂) * jumpOpMatrix Δ Φ₁ *
      Matrix.matrixIntervalIntegral (fun v ↦ NormedSpace.exp (v • Q p₁ p₂) *
        jumpOpMatrix Δ (fun k y ↦ Φ₂ k y p₁) * NormedSpace.exp ((t - u - v) • Q p₁ p₂))
        0 (t - u)) *ᵥ f) x =
      ∑ y : S, NormedSpace.exp (u • Q p₁ p₂) x y *
        ∑ k : ι, Φ₁ k y * (S₂ (Δ k y) (t - u) - S₂ y (t - u)) := by
    rw [jumpOp_exp_mulVec_apply_eq]
    refine Finset.sum_congr rfl fun y _ ↦ congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    dsimp only [S₂, Ψ]
    rw [hS_eq (fun k y ↦ Φ₂ k y p₁) (Δ k y), hS_eq (fun k y ↦ Φ₂ k y p₁) y]
  have hT3 : ((NormedSpace.exp (u • Q p₁ p₂) * jumpOpMatrix Δ (fun k y ↦ Φ₂ k y p₁) *
      Matrix.matrixIntervalIntegral (fun v ↦ NormedSpace.exp (v • Q p₁ p₂) *
        jumpOpMatrix Δ Φ₁ * NormedSpace.exp ((t - u - v) • Q p₁ p₂)) 0 (t - u)) *ᵥ f) x =
      ∑ y : S, NormedSpace.exp (u • Q p₁ p₂) x y *
        ∑ k : ι, Φ₂ k y p₁ * (S₁ (Δ k y) (t - u) - S₁ y (t - u)) := by
    rw [jumpOp_exp_mulVec_apply_eq]
    refine Finset.sum_congr rfl fun y _ ↦ congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    dsimp only [S₁, Ψ]
    rw [hS_eq Φ₁ (Δ k y), hS_eq Φ₁ y]
  rw [hT1, hT2, hT3]
  dsimp only [Ψ, S₁, S₂]; simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- **Second-order directional BPA sensitivity formula** for a `C²` rate family `Φ : ι → S → E → ℝ`
on an open neighborhood `U` of `θ` along directions `v₁, v₂ : E`. -/
theorem hasDerivAt_deriv_exp_smul_jumpOp_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Δ : ι → S → S) {Φ : ι → S → E → ℝ} {U : Set E} (hU : IsOpen U)
    (hΦ : ∀ k y, ContDiffOn ℝ 2 (Φ k y) U) {θ : E} (hθ : θ ∈ U) (v₁ v₂ : E)
    (t : ℝ) (f : S → ℝ) (x : S) :
    let Q : E → Matrix S S ℝ := fun ξ ↦ jumpOpMatrix Δ (fun k z ↦ Φ k z ξ)
    let Ψ : S → ℝ → ℝ := fun z r ↦ (NormedSpace.exp (r • Q θ) *ᵥ f) z
    let Φ₁ : ι → S → ℝ := fun k y ↦ fderiv ℝ (Φ k y) θ v₁
    let Φ₂ : ι → S → ℝ := fun k y ↦ fderiv ℝ (Φ k y) θ v₂
    let Φ₁₂ : ι → S → ℝ := fun k y ↦ fderiv ℝ (fun ξ ↦ fderiv ℝ (Φ k y) ξ v₂) θ v₁
    let S₁ : S → ℝ → ℝ := fun z r ↦
      ∫ v in (0 : ℝ)..r, ∑ y : S, NormedSpace.exp (v • Q θ) z y *
        ∑ k : ι, Φ₁ k y * (Ψ (Δ k y) (r - v) - Ψ y (r - v))
    let S₂ : S → ℝ → ℝ := fun z r ↦
      ∫ v in (0 : ℝ)..r, ∑ y : S, NormedSpace.exp (v • Q θ) z y *
        ∑ k : ι, Φ₂ k y * (Ψ (Δ k y) (r - v) - Ψ y (r - v))
    HasDerivAt (fun s₁ : ℝ ↦ deriv (fun s₂ : ℝ ↦
        (NormedSpace.exp (t • Q (θ + s₁ • v₁ + s₂ • v₂)) *ᵥ f) x) 0)
      (∫ u in (0 : ℝ)..t, ∑ y : S, NormedSpace.exp (u • Q θ) x y * ∑ k : ι,
        (Φ₁₂ k y * (Ψ (Δ k y) (t - u) - Ψ y (t - u)) +
          Φ₁ k y * (S₂ (Δ k y) (t - u) - S₂ y (t - u)) +
          Φ₂ k y * (S₁ (Δ k y) (t - u) - S₁ y (t - u)))) 0 := by
  intro Q Ψ Φ₁ Φ₂ Φ₁₂ S₁ S₂
  let Φ' : ι → S → ℝ → ℝ → ℝ := fun k y s₁ s₂ ↦ Φ k y (θ + s₁ • v₁ + s₂ • v₂)
  let Φ₂' : ι → S → ℝ → ℝ := fun k y s₁ ↦ fderiv ℝ (Φ k y) (θ + s₁ • v₁) v₂
  have h_diff (k : ι) (y : S) : ∀ ξ ∈ U, HasFDerivAt (Φ k y) (fderiv ℝ (Φ k y) ξ) ξ :=
    fun ξ hξ ↦ ((hΦ k y).differentiableOn (by simp) ξ hξ |>.differentiableAt
      (hU.mem_nhds hξ)).hasFDerivAt
  have h₁ (k : ι) (y : S) : HasDerivAt (fun s₁ : ℝ ↦ Φ' k y s₁ 0) (Φ₁ k y) 0 := by
    have hline : HasDerivAt (fun s₁ : ℝ ↦ θ + s₁ • v₁ + (0 : ℝ) • v₂) v₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₁).const_add θ
    have hc := (h_diff k y θ hθ).comp_hasDerivAt_of_eq 0 hline (by simp)
    simpa [Φ', Φ₁, Function.comp_def] using hc
  have h_nhd : ∀ᶠ s₁ : ℝ in 𝓝 0, θ + s₁ • v₁ ∈ U :=
    ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.tendsto).eventually
      (by simpa using hU.mem_nhds hθ)
  have h₂ (k : ι) (y : S) : ∀ᶠ s₁ in 𝓝 0,
      HasDerivAt (fun s₂ : ℝ ↦ Φ' k y s₁ s₂) (Φ₂' k y s₁) 0 := by
    filter_upwards [h_nhd] with s₁ hs₁
    have hline : HasDerivAt (fun s₂ : ℝ ↦ θ + s₁ • v₁ + s₂ • v₂) v₂ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₂).const_add (θ + s₁ • v₁)
    have hc := (h_diff k y (θ + s₁ • v₁) hs₁).comp_hasDerivAt_of_eq 0 hline (by simp)
    simpa [Φ', Φ₂', Function.comp_def] using hc
  have h₁₂ (k : ι) (y : S) : HasDerivAt (fun s₁ : ℝ ↦ Φ₂' k y s₁) (Φ₁₂ k y) 0 := by
    have hf1 : ContDiffOn ℝ 1 (fun ξ ↦ fderiv ℝ (Φ k y) ξ v₂) U :=
      (ContinuousLinearMap.apply ℝ ℝ v₂).contDiff.comp_contDiffOn
        ((hΦ k y).fderiv_of_isOpen hU (by norm_num))
    have hd := ((hf1.differentiableOn (by simp) θ hθ).differentiableAt
      (hU.mem_nhds hθ)).hasFDerivAt
    have hline : HasDerivAt (fun s₁ : ℝ ↦ θ + s₁ • v₁) v₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₁).const_add θ
    have hc := hd.comp_hasDerivAt_of_eq 0 hline (by simp)
    simpa [Φ₂', Φ₁₂, Function.comp_def] using hc
  have hres := hasDerivAt_deriv_exp_smul_jumpOp Δ h₁ h₂ h₁₂ t f x
  have hΦ20 (k : ι) (y : S) : Φ₂' k y 0 = Φ₂ k y := by simp [Φ₂', Φ₂]
  have hQ0 : jumpOpMatrix Δ (fun k z ↦ Φ' k z 0 0) = Q θ := by congr 1; ext k z; simp [Φ']
  dsimp only at hres
  refine hres.congr_deriv (intervalIntegral.integral_congr fun u _ ↦
    Finset.sum_congr rfl fun y _ ↦ ?_)
  dsimp only [Ψ, S₁, S₂]; simp_rw [hQ0, hΦ20]

end FintypeState

end JumpOpSensitivity

end ProbabilityTheory

/-! ### 5. Non-vacuity and non-commutativity witnesses -/

namespace Matrix

section Witnesses

/-- Two-state Markov generator with upward rate `a` (`0 → 1`) and downward rate `b` (`1 → 0`). -/
def twoStateGen (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -a else a) else (if j = 0 then b else -b)

/-- Definitional expansion of `Matrix.twoStateGen`. -/
theorem twoStateGen_def (a b : ℝ) :
    twoStateGen a b = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -a else a) else (if j = 0 then b else -b) := rfl

/-- Entrywise evaluation of `Matrix.twoStateGen`. -/
@[simp, grind =]
theorem twoStateGen_apply (a b : ℝ) (i j : Fin 2) :
    twoStateGen a b i j =
      if i = 0 then (if j = 0 then -a else a) else (if j = 0 then b else -b) := rfl

/-- `Matrix.twoStateGen a b` is a `Matrix.IsMarkovGenerator` whenever `0 ≤ a` and `0 ≤ b`. -/
theorem isMarkovGenerator_twoStateGen {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (twoStateGen a b).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [twoStateGen_apply]
  · fin_cases i <;> simp [twoStateGen_apply, Fin.sum_univ_two]

/-- Idempotent-scaling identity for `twoStateGen a b`: `Q * Q = -(a + b) • Q`. -/
theorem twoStateGen_mul_self (a b : ℝ) :
    twoStateGen a b * twoStateGen a b = -(a + b) • twoStateGen a b := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, twoStateGen_apply] <;> ring

section TwoStateExp
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Exact closed-form exponential for `twoStateGen a b` (`a + b ≠ 0`). -/
theorem exp_smul_twoStateGen {a b : ℝ} (hab : a + b ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • twoStateGen a b) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ((1 - Real.exp (-(a + b) * t)) / (a + b)) • twoStateGen a b := by
  let _ := completeSpace_matrix_ring (S := Fin 2)
  let Q := twoStateGen a b
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((1 - Real.exp (-(a + b) * r)) / (a + b)) • Q
  have hF_deriv (r : ℝ) : HasDerivAt F (Real.exp (-(a + b) * r) • Q) r := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(a + b) * s))
        (-(a + b) * Real.exp (-(a + b) * r)) r := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(a + b) * s) (-(a + b)) r := by
        simpa using (hasDerivAt_id' r).const_mul (-(a + b))
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-(a + b) * r)).comp r hlin
    have hcoeff : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-(a + b) * s)) / (a + b))
        (Real.exp (-(a + b) * r)) r := by
      have hnum : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-(a + b) * s))
          ((a + b) * Real.exp (-(a + b) * r)) r :=
        ((hasDerivAt_const r (1 : ℝ)).fun_sub hexp).congr_deriv (by ring)
      exact (hnum.div_const (a + b)).congr_deriv (mul_div_cancel_left₀ _ hab)
    exact ((hasDerivAt_const r (1 : Matrix (Fin 2) (Fin 2) ℝ)).fun_add
      (hcoeff.smul_const Q)).congr_deriv (by simp)
  have hQF (r : ℝ) : Q * F r = Real.exp (-(a + b) * r) • Q := by
    have hc : 1 + (1 - Real.exp (-(a + b) * r)) / (a + b) * -(a + b) =
        Real.exp (-(a + b) * r) := by field_simp [hab]; ring
    simp only [F, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    have h1 : Q + ((1 - Real.exp (-(a + b) * r)) / (a + b)) • (Q * Q) =
        ((1 : ℝ) + (1 - Real.exp (-(a + b) * r)) / (a + b) * -(a + b)) • Q := by
      rw [twoStateGen_mul_self, smul_smul, add_smul, one_smul]
    rw [h1, hc]
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦ NormedSpace.exp ((-r) • Q) * F r
  have hG_deriv (r : ℝ) : HasDerivAt G 0 r := by
    have hE : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • Q))
        (-(NormedSpace.exp ((-r) • Q) * Q)) r := by
      convert NormedSpace.hasDerivAt_exp_neg_smul Q r
      all_goals rfl
    refine (hE.fun_mul (hF_deriv r)).congr_deriv ?_
    simp only [neg_mul, Matrix.mul_assoc, hQF, Matrix.mul_smul, neg_add_cancel]
  have hGt : NormedSpace.exp ((-t) • Q) * F t = 1 := by
    have hG_const : G t = G 0 :=
      is_const_of_deriv_eq_zero (fun r ↦ (hG_deriv r).differentiableAt)
        (fun r ↦ (hG_deriv r).deriv) t 0
    have hG0 : G 0 = 1 := by simp [G, F]
    exact hG_const.trans hG0
  calc NormedSpace.exp (t • Q) = NormedSpace.exp (t • Q) * 1 := (Matrix.mul_one _).symm
    _ = NormedSpace.exp (t • Q) * (NormedSpace.exp ((-t) • Q) * F t) := by rw [hGt]
    _ = (NormedSpace.exp (t • Q) * NormedSpace.exp ((-t) • Q)) * F t :=
      (Matrix.mul_assoc _ _ _).symm
    _ = F t := by
      rw [← Matrix.exp_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]

end TwoStateExp

/-- Concrete two-parameter non-commuting Markov generator family on `Fin 2`. -/
def noncommFlipGen (s₁ s₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoStateGen (1 + s₁ + s₁ * s₂) (2 + s₂)

/-- Definitional expansion of `Matrix.noncommFlipGen`. -/
theorem noncommFlipGen_def (s₁ s₂ : ℝ) :
    noncommFlipGen s₁ s₂ = twoStateGen (1 + s₁ + s₁ * s₂) (2 + s₂) := rfl

/-- Entrywise evaluation of `Matrix.noncommFlipGen`. -/
@[simp, grind =]
theorem noncommFlipGen_apply (s₁ s₂ : ℝ) (i j : Fin 2) :
    noncommFlipGen s₁ s₂ i j =
      if i = 0 then (if j = 0 then -(1 + s₁ + s₁ * s₂) else (1 + s₁ + s₁ * s₂))
      else (if j = 0 then (2 + s₂) else -(2 + s₂)) := rfl

/-- Non-vacuity and non-commutativity witness on `Fin 2`. -/
theorem noncommFlipGen_noncomm_witness :
    let Q := noncommFlipGen 0 0
    let Q₁ := twoStateGen 1 0
    let Q₂ := twoStateGen 0 1
    let Q₁₂ := twoStateGen 1 0
    Q.IsMarkovGenerator ∧ Q ≠ 0 ∧ Q₁₂ ≠ 0 ∧
      Q * Q₁ ≠ Q₁ * Q ∧ Q * Q₂ ≠ Q₂ * Q ∧ Q₁ * Q₂ ≠ Q₂ * Q₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [noncommFlipGen_def]; exact isMarkovGenerator_twoStateGen (by norm_num) (by norm_num)
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; norm_num [noncommFlipGen_apply] at h01
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; norm_num [twoStateGen_apply] at h01
  · intro h; have h01 := congr_fun (congr_fun h 0) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, noncommFlipGen_apply, twoStateGen_apply] at h01
  · intro h; have h01 := congr_fun (congr_fun h 0) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, noncommFlipGen_apply, twoStateGen_apply] at h01
  · intro h; have h01 := congr_fun (congr_fun h 0) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, twoStateGen_apply] at h01

/-- General `[Nontrivial S]` non-commutativity witness for finite-state Markov generators. -/
theorem exists_noncomm_isMarkovGenerator {S : Type*} [Fintype S] [Nontrivial S] :
    ∃ Q₁ Q₂ : Matrix S S ℝ,
      Q₁.IsMarkovGenerator ∧ Q₂.IsMarkovGenerator ∧ Q₁ * Q₂ ≠ Q₂ * Q₁ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let Q₁ : Matrix S S ℝ := fun x y ↦
    if x = a then (if y = a then -1 else if y = b then 1 else 0) else 0
  let Q₂ : Matrix S S ℝ := fun x y ↦
    if x = b then (if y = b then -1 else if y = a then 1 else 0) else 0
  have hgen : ∀ u v : S, u ≠ v → (Matrix.of fun x y ↦ if x = u then
      (if y = u then (-1 : ℝ) else if y = v then 1 else 0) else 0).IsMarkovGenerator := by
    intro u v huv; rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
    refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [Matrix.of_apply]; split_ifs with hx hu hv <;> try exact le_rfl
      · exact absurd (hx.trans hu.symm) hxy
      · exact zero_le_one
    · by_cases hx : x = u
      · simp only [Matrix.of_apply, hx, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]; simp only [↓reduceIte]
        have hr : ∑ y ∈ Finset.univ.erase u,
            (if y = u then (-1 : ℝ) else if y = v then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single v (fun y hy hyv ↦ by
            have hyu : y ≠ u := Finset.ne_of_mem_erase hy; simp [hyu, hyv])
            (fun hv' ↦ absurd (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩) hv')]
          simp [huv.symm]
        rw [hr, neg_add_cancel]
      · simp [hx]
  refine ⟨Q₁, Q₂, hgen a b hab, hgen b a hab.symm, fun hcomm ↦ ?_⟩
  have hentry := congr_fun (congr_fun hcomm a) b
  have h12 : (Q₁ * Q₂) a b = -1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp [Q₁, Q₂, hab.symm]
    · intro y _ hyb; simp only [Q₁, Q₂]; split_ifs <;> simp_all
    · intro hb'; exact absurd (Finset.mem_univ b) hb'
  have h21 : (Q₂ * Q₁) a b = 0 := by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun y _ ↦ by simp [Q₂, hab]
  linarith

end Witnesses

end Matrix

namespace ProbabilityTheory

section FinTwoBPAWitness

private def finTwoFlipMap (_ : Unit) (i : Fin 2) : Fin 2 := 1 - i

private theorem jumpOpMatrix_finTwoFlip (a b : ℝ) :
    jumpOpMatrix finTwoFlipMap (fun _ i ↦ if i = 0 then a else b) = Matrix.twoStateGen a b := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [jumpOpMatrix_apply, finTwoFlipMap, Matrix.twoStateGen_apply]

private theorem hasDerivAt_noncommFlipGen_closed :
    let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    HasDerivAt (fun s₁ ↦ deriv (fun s₂ ↦
        (NormedSpace.exp ((1 : ℝ) • Matrix.noncommFlipGen s₁ s₂) *ᵥ f) 0) 0)
      ((-5 + 2 * Real.exp (-3)) / 27) 0 := by
  intro f
  let φ : ℝ → ℝ := fun c ↦ (1 - Real.exp (-c)) / c
  let φ' : ℝ → ℝ := fun c ↦ ((c + 1) * Real.exp (-c) - 1) / c ^ 2
  have hφ_deriv {c : ℝ} (hc : c ≠ 0) : HasDerivAt φ (φ' c) c := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-c)) c := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-c)).comp c (hasDerivAt_neg c)
    have hnum : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-c)) c := by
      simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub hexp
    refine (hnum.div (hasDerivAt_id' c) hc).congr_deriv ?_
    dsimp only [φ']; field_simp [hc]; ring
  have hφ'_deriv : HasDerivAt φ' ((2 - 17 * Real.exp (-3)) / 27) 3 := by
    have h1 : HasDerivAt (fun c : ℝ ↦ c + 1) 1 3 := (hasDerivAt_id' 3).add_const 1
    have h2 : HasDerivAt (fun c : ℝ ↦ Real.exp (-c)) (-Real.exp (-3)) 3 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-3)).comp 3 (hasDerivAt_neg 3)
    have hnum : HasDerivAt (fun c : ℝ ↦ (c + 1) * Real.exp (-c) - 1) (-3 * Real.exp (-3)) 3 :=
      ((h1.mul h2).sub_const 1).congr_deriv (by ring)
    have hden : HasDerivAt (fun c : ℝ ↦ c ^ 2) 6 3 :=
      ((hasDerivAt_id' (3 : ℝ)).fun_pow 2).congr_deriv (by norm_num)
    exact (hnum.div hden (by norm_num)).congr_deriv (by ring)
  have hclosed_eval (s₁ s₂ : ℝ) (hc : 3 + s₁ + s₂ + s₁ * s₂ ≠ 0) :
      (NormedSpace.exp ((1 : ℝ) • Matrix.noncommFlipGen s₁ s₂) *ᵥ f) 0 =
        1 - (1 + s₁ + s₁ * s₂) * φ (3 + s₁ + s₂ + s₁ * s₂) := by
    have hsum : (1 + s₁ + s₁ * s₂) + (2 + s₂) = 3 + s₁ + s₂ + s₁ * s₂ := by ring
    have h_exp := Matrix.exp_smul_twoStateGen (a := 1 + s₁ + s₁ * s₂) (b := 2 + s₂)
      (by rwa [hsum]) (1 : ℝ)
    rw [Matrix.noncommFlipGen_def, h_exp]
    simp [Matrix.mulVec, dotProduct, Matrix.twoStateGen_apply, f, hsum, φ]
    ring
  have hs2_deriv {s₁ : ℝ} (hs1 : 3 + s₁ ≠ 0) :
      HasDerivAt (fun s₂ ↦ (NormedSpace.exp ((1 : ℝ) • Matrix.noncommFlipGen s₁ s₂) *ᵥ f) 0)
        (-(s₁ * φ (3 + s₁) + (1 + s₁) ^ 2 * φ' (3 + s₁))) 0 := by
    have hc_nhd : ∀ᶠ s₂ in 𝓝 (0 : ℝ), 3 + s₁ + s₂ + s₁ * s₂ ≠ 0 := by
      have hcont : ContinuousAt (fun s₂ : ℝ ↦ 3 + s₁ + s₂ + s₁ * s₂) 0 := by fun_prop
      exact hcont.tendsto.eventually (isOpen_ne.mem_nhds (by simpa using hs1))
    have ha : HasDerivAt (fun s₂ : ℝ ↦ 1 + s₁ + s₁ * s₂) s₁ 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 + s₁)).add ((hasDerivAt_id' 0).const_mul s₁)).congr_deriv
        (by ring)
    have hc_d : HasDerivAt (fun s₂ : ℝ ↦ 3 + s₁ + s₂ + s₁ * s₂) (1 + s₁) 0 :=
      (((hasDerivAt_const (0 : ℝ) (3 + s₁)).add (hasDerivAt_id' 0)).add
        ((hasDerivAt_id' 0).const_mul s₁)).congr_deriv (by ring)
    have hφ_c : HasDerivAt (fun s₂ ↦ φ (3 + s₁ + s₂ + s₁ * s₂)) (φ' (3 + s₁) * (1 + s₁)) 0 := by
      simpa [Function.comp_def] using (hφ_deriv (by simpa using hs1)).comp 0 hc_d
    have hmain : HasDerivAt (fun s₂ ↦ 1 - (1 + s₁ + s₁ * s₂) * φ (3 + s₁ + s₂ + s₁ * s₂))
        (-(s₁ * φ (3 + s₁) + (1 + s₁) ^ 2 * φ' (3 + s₁))) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (ha.fun_mul hφ_c)).congr_deriv ?_
      simp only [mul_zero, add_zero]; ring
    refine hmain.congr_of_eventuallyEq (hc_nhd.mono fun s₂ hs₂ ↦ ?_)
    exact hclosed_eval s₁ s₂ hs₂
  have hev : (fun s₁ ↦ deriv (fun s₂ ↦
      (NormedSpace.exp ((1 : ℝ) • Matrix.noncommFlipGen s₁ s₂) *ᵥ f) 0) 0) =ᶠ[𝓝 0]
      fun s₁ ↦ -(s₁ * φ (3 + s₁) + (1 + s₁) ^ 2 * φ' (3 + s₁)) := by
    have hne : ∀ᶠ s₁ in 𝓝 (0 : ℝ), 3 + s₁ ≠ 0 :=
      ((continuous_const.add continuous_id).continuousAt.tendsto).eventually
        (isOpen_ne.mem_nhds (by norm_num))
    exact hne.mono fun s₁ hs1 ↦ (hs2_deriv hs1).deriv
  have hd_lin : HasDerivAt (fun s₁ : ℝ ↦ 3 + s₁) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) (3 : ℝ)).add (hasDerivAt_id' 0)).congr_deriv (by ring)
  have hd_φ : HasDerivAt (fun s₁ ↦ φ (3 + s₁)) (φ' 3) 0 := by
    simpa [Function.comp_def] using (hφ_deriv (by norm_num)).comp 0 hd_lin
  have hd_φ' : HasDerivAt (fun s₁ ↦ φ' (3 + s₁)) ((2 - 17 * Real.exp (-3)) / 27) 0 := by
    simpa [Function.comp_def] using hφ'_deriv.comp_of_eq 0 hd_lin (by norm_num)
  have hd_sq : HasDerivAt (fun s₁ : ℝ ↦ (1 + s₁) ^ 2) 2 0 := by
    have h1 : HasDerivAt (fun s₁ : ℝ ↦ 1 + s₁) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id' 0)).congr_deriv (by ring)
    exact (h1.fun_pow 2).congr_deriv (by norm_num)
  have hprod := (((hasDerivAt_id' (0 : ℝ)).fun_mul hd_φ).fun_add (hd_sq.fun_mul hd_φ')).fun_neg
  refine (hprod.congr_deriv ?_).congr_of_eventuallyEq hev
  simp only [add_zero, one_pow, one_mul, zero_mul, φ, φ']; norm_num; ring

/-- **Explicit verification of the 3-term second-order Duhamel / BPA formula on `Fin 2`**. -/
theorem noncommFlipGen_bpa_witness :
    let Δ : Unit → Fin 2 → Fin 2 := fun _ i ↦ 1 - i
    let Φ₂ : Unit → Fin 2 → ℝ → ℝ := fun _ i s₁ ↦ if i = 0 then s₁ else 1
    let Φ₁ : Unit → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
    let Φ₁₂ : Unit → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
    let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let Q := Matrix.noncommFlipGen
    let Ψ : Fin 2 → ℝ → ℝ := fun z r ↦ (NormedSpace.exp (r • Q 0 0) *ᵥ f) z
    let S₁ : Fin 2 → ℝ → ℝ := fun z r ↦
      ∫ v in (0 : ℝ)..r, ∑ y : Fin 2, NormedSpace.exp (v • Q 0 0) z y *
        ∑ k : Unit, Φ₁ k y * (Ψ (Δ k y) (r - v) - Ψ y (r - v))
    let S₂ : Fin 2 → ℝ → ℝ := fun z r ↦
      ∫ v in (0 : ℝ)..r, ∑ y : Fin 2, NormedSpace.exp (v • Q 0 0) z y *
        ∑ k : Unit, Φ₂ k y 0 * (Ψ (Δ k y) (r - v) - Ψ y (r - v))
    let term1 := ∫ u in (0 : ℝ)..(1 : ℝ),
      ∑ y : Fin 2, NormedSpace.exp (u • Q 0 0) 0 y *
        ∑ k : Unit, Φ₁₂ k y * (Ψ (Δ k y) (1 - u) - Ψ y (1 - u))
    let bpaSum := ∫ u in (0 : ℝ)..(1 : ℝ),
      ∑ y : Fin 2, NormedSpace.exp (u • Q 0 0) 0 y *
        ∑ k : Unit,
          (Φ₁₂ k y * (Ψ (Δ k y) (1 - u) - Ψ y (1 - u)) +
            Φ₁ k y * (S₂ (Δ k y) (1 - u) - S₂ y (1 - u)) +
            Φ₂ k y 0 * (S₁ (Δ k y) (1 - u) - S₁ y (1 - u)))
    HasDerivAt (fun s₁ ↦ deriv (fun s₂ ↦
        (NormedSpace.exp ((1 : ℝ) • Q s₁ s₂) *ᵥ f) 0) 0) bpaSum 0 ∧
      bpaSum = (-5 + 2 * Real.exp (-3)) / 27 ∧
      term1 = (-6 - 3 * Real.exp (-3)) / 27 ∧
      0 < bpaSum - term1 := by
  intro Δ Φ₂ Φ₁ Φ₁₂ f Q Ψ S₁ S₂ term1 bpaSum
  let Φ : Unit → Fin 2 → ℝ → ℝ → ℝ := fun _ i s₁ s₂ ↦
    if i = 0 then 1 + s₁ + s₁ * s₂ else 2 + s₂
  have hQ_eq (s₁ s₂ : ℝ) : jumpOpMatrix Δ (fun k z ↦ Φ k z s₁ s₂) = Q s₁ s₂ := by
    change jumpOpMatrix finTwoFlipMap (fun _ z ↦ if z = 0 then 1 + s₁ + s₁ * s₂ else 2 + s₂) =
      Matrix.twoStateGen (1 + s₁ + s₁ * s₂) (2 + s₂)
    exact jumpOpMatrix_finTwoFlip (1 + s₁ + s₁ * s₂) (2 + s₂)
  have h₁ (k : Unit) (y : Fin 2) : HasDerivAt (fun s₁ ↦ Φ k y s₁ 0) (Φ₁ k y) 0 := by
    fin_cases y
    · change HasDerivAt (fun s₁ : ℝ ↦ 1 + s₁ + s₁ * 0) 1 0
      exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id' 0)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const 0)).congr_deriv (by ring)
    · change HasDerivAt (fun _ : ℝ ↦ (2 : ℝ) + 0) 0 0
      simpa using hasDerivAt_const (0 : ℝ) (2 : ℝ)
  have h₂ (k : Unit) (y : Fin 2) : ∀ᶠ s₁ in 𝓝 (0 : ℝ),
      HasDerivAt (fun s₂ ↦ Φ k y s₁ s₂) (Φ₂ k y s₁) 0 := by
    refine Filter.Eventually.of_forall fun s₁ ↦ ?_
    fin_cases y
    · change HasDerivAt (fun s₂ : ℝ ↦ 1 + s₁ + s₁ * s₂) s₁ 0
      exact ((hasDerivAt_const (0 : ℝ) (1 + s₁)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).const_mul s₁)).congr_deriv (by ring)
    · change HasDerivAt (fun s₂ : ℝ ↦ 2 + s₂) 1 0
      exact ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_add (hasDerivAt_id' 0)).congr_deriv (by ring)
  have h₁₂ (k : Unit) (y : Fin 2) : HasDerivAt (fun s₁ ↦ Φ₂ k y s₁) (Φ₁₂ k y) 0 := by
    fin_cases y
    · change HasDerivAt (fun s₁ : ℝ ↦ s₁) 1 0; exact hasDerivAt_id' (0 : ℝ)
    · change HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0; exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have hbpa := hasDerivAt_deriv_exp_smul_jumpOp Δ h₁ h₂ h₁₂ (1 : ℝ) f 0
  have hQ_00 : jumpOpMatrix Δ (fun k z ↦ Φ k z 0 0) = Q 0 0 := hQ_eq 0 0
  have hbpa' : HasDerivAt (fun s₁ ↦ deriv (fun s₂ ↦
      (NormedSpace.exp ((1 : ℝ) • Q s₁ s₂) *ᵥ f) 0) 0) bpaSum 0 := by
    dsimp only at hbpa
    have hlhs : (fun s₁ ↦ deriv (fun s₂ ↦ (NormedSpace.exp ((1 : ℝ) • Q s₁ s₂) *ᵥ f) 0) 0) =
        (fun s₁ ↦ deriv (fun s₂ ↦ (NormedSpace.exp ((1 : ℝ) • jumpOpMatrix Δ
          (fun k z ↦ Φ k z s₁ s₂)) *ᵥ f) 0) 0) := by
      ext s₁; congr 1; ext s₂; rw [hQ_eq s₁ s₂]
    rw [hlhs]
    dsimp only [bpaSum, S₁, S₂, Ψ]
    convert hbpa using 1
    simp only [hQ_00]
  have hbpa_eq : bpaSum = (-5 + 2 * Real.exp (-3)) / 27 :=
    hbpa'.unique hasDerivAt_noncommFlipGen_closed
  have hterm1 : term1 = (-6 - 3 * Real.exp (-3)) / 27 := by
    have hexp_q (r : ℝ) : NormedSpace.exp (r • Q 0 0) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ((1 - Real.exp (-3 * r)) / 3) • Matrix.twoStateGen 1 2 := by
      have h := Matrix.exp_smul_twoStateGen (a := 1) (b := 2) (by norm_num) r
      norm_num at h; simpa [Q, Matrix.noncommFlipGen_def] using h
    have hint_eq (u : ℝ) : (∑ y : Fin 2, NormedSpace.exp (u • Q 0 0) 0 y *
        ∑ k : Unit, Φ₁₂ k y * (Ψ (Δ k y) (1 - u) - Ψ y (1 - u))) =
        -(2 / 3 : ℝ) * Real.exp (-3 * (1 - u)) - (1 / 3 : ℝ) * Real.exp (-3) := by
      simp only [Fintype.sum_unique, Fin.sum_univ_two, Φ₁₂, Ψ, Δ, f]
      rw [hexp_q u, hexp_q (1 - u)]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.twoStateGen_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h2 : Real.exp (-3 * u) * Real.exp (-3 * (1 - u)) = Real.exp (-3) := by
        rw [← Real.exp_add]; congr 1; ring
      have hn1 : -(3 * u) = -3 * u := by ring
      have hn2 : -(3 * (1 - u)) = -3 * (1 - u) := by ring
      norm_num; rw [hn1, hn2]; linear_combination -(1 / 3 : ℝ) * h2
    let F : ℝ → ℝ := fun u ↦
      -(2 / 9 : ℝ) * Real.exp (-3 * (1 - u)) - (1 / 3 : ℝ) * Real.exp (-3) * u
    have hF (u : ℝ) : HasDerivAt F
        (-(2 / 3 : ℝ) * Real.exp (-3 * (1 - u)) - (1 / 3 : ℝ) * Real.exp (-3)) u := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -3 * (1 - s)) 3 u :=
        (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).const_mul (-3)).congr_deriv
          (by ring)
      have hexp : HasDerivAt (fun s ↦ Real.exp (-3 * (1 - s))) (3 * Real.exp (-3 * (1 - u))) u := by
        simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp _).comp u hlin
      exact ((hexp.const_mul (-(2 / 9 : ℝ))).fun_sub
        ((hasDerivAt_id' u).const_mul ((1 / 3 : ℝ) * Real.exp (-3)))).congr_deriv (by ring)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u)
      ((by fun_prop : Continuous fun u : ℝ ↦
        -(2 / 3 : ℝ) * Real.exp (-3 * (1 - u)) - (1 / 3 : ℝ) * Real.exp (-3)).intervalIntegrable
        0 1)
    rw [show term1 = ∫ u in (0 : ℝ)..(1 : ℝ),
        (-(2 / 3 : ℝ) * Real.exp (-3 * (1 - u)) - (1 / 3 : ℝ) * Real.exp (-3)) from
      intervalIntegral.integral_congr fun u _ ↦ hint_eq u, hFTC]
    simp only [F, sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]; ring
  exact ⟨hbpa', hbpa_eq, hterm1, by rw [hbpa_eq, hterm1]; linarith [Real.exp_pos (-3)]⟩

end FinTwoBPAWitness

end ProbabilityTheory
