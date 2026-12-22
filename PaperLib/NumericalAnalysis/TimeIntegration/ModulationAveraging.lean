module

public import PaperLib.NumericalAnalysis.TimeIntegration.OscillatoryDamping
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.Analysis.Semigroups.Group.Unitary
public import TauCeti.Dynamics.Flow.TimeDependent

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Modulation Equations and Smooth-Kernel Temporally Averaged Vector Fields

Analytical infrastructure for highly oscillatory differential equations
$\frac{du}{dt} + \frac{1}{\varepsilon}\mathcal{L} u = \mathcal{N}(u)$ and smooth-kernel
temporal averaging of modulation vector fields:

1. **Modulation transformation and vector fields**: `modulationTransform`, `modulationVecField`,
   exact differential equivalence `hasDerivAt_modulationTransform_iff`, strongly continuous
   group formulation `groupModulationVecField`, and norm/Lipschitz preservation under unitary
   groups (`norm_groupModulationVecField_of_isUnitary`,
   `norm_groupModulationVecField_sub_of_isUnitary`).
2. **Smooth-kernel temporally averaged vector field `averagedVecField`**: normalized `[-1/2, 1/2]`
   representation (`averagedVecField_eq_normalized`), scalar and oscillatory factorization
   (`averagedVecField_smul`, `averagedVecField_smul_osc`), pointwise norm and spatial Lipschitz
   preservation (`norm_averagedVecField_le`, `norm_averagedVecField_sub_le`), Fubini/interval
   integrability identities (`intervalIntegrable_averagedVecField_comp`,
   `integral_averagedVecField_eq_integral_shift`), and commutation with
   `TauCeti.timeDependentSuspension` (`lipschitzWith_timeDependentSuspension_averagedVecField`,
   `lipschitzWith_timeDependentSuspension_smul_averagedVecField`).

## Main declarations

- `NumericalAnalysis.modulationTransform`, `NumericalAnalysis.modulationVecField`,
  `NumericalAnalysis.hasDerivAt_modulationTransform_iff`,
  `NumericalAnalysis.groupModulationVecField`,
  `NumericalAnalysis.norm_groupModulationVecField_of_isUnitary`,
  `NumericalAnalysis.norm_groupModulationVecField_sub_of_isUnitary`.
- `NumericalAnalysis.averagedVecField`, `NumericalAnalysis.averagedVecField_eq_normalized`,
  `NumericalAnalysis.averagedVecField_smul`, `NumericalAnalysis.averagedVecField_smul_osc`,
  `NumericalAnalysis.norm_averagedVecField_le`, `NumericalAnalysis.norm_averagedVecField_sub_le`,
  `NumericalAnalysis.intervalIntegrable_averagedVecField_comp`,
  `NumericalAnalysis.integral_averagedVecField_eq_integral_shift`,
  `NumericalAnalysis.lipschitzWith_timeDependentSuspension_averagedVecField`,
  `NumericalAnalysis.lipschitzWith_timeDependentSuspension_smul_averagedVecField`.

## References

* Juliane Rosemeier, Terry Haut, Beth Wingate, *Multi-level Parareal algorithm with Averaging
  for Oscillatory Problems*, arXiv:2211.17239 (2022) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace NumericalAnalysis

/-! ### Part 1: Modulation Transform and Differential Equivalence -/

section ModulationTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Modulation change of variables `w = exp ((t / ε) • L) u`. -/
@[expose] public noncomputable def modulationTransform (L : E →L[ℝ] E) (ε t : ℝ) (u : E) : E :=
  NormedSpace.exp ((t / ε) • L) u

omit [CompleteSpace E] in
public lemma modulationTransform_def (L : E →L[ℝ] E) (ε t : ℝ) (u : E) :
    modulationTransform L ε t u = NormedSpace.exp ((t / ε) • L) u := rfl

/-- Transformed modulation vector field
`t w ↦ exp ((t / ε) • L) (N₀ (exp (-(t / ε) • L) w))`. -/
@[expose]
public noncomputable def modulationVecField (L : E →L[ℝ] E) (ε : ℝ) (N₀ : E → E)
    (t : ℝ) (w : E) : E :=
  NormedSpace.exp ((t / ε) • L) (N₀ (NormedSpace.exp ((-(t / ε)) • L) w))

omit [CompleteSpace E] in
public lemma modulationVecField_def (L : E →L[ℝ] E) (ε : ℝ) (N₀ : E → E) (t : ℝ) (w : E) :
    modulationVecField L ε N₀ t w =
      NormedSpace.exp ((t / ε) • L) (N₀ (NormedSpace.exp ((-(t / ε)) • L) w)) := rfl

private lemma exp_smul_comm_apply (L : E →L[ℝ] E) (s : ℝ) (x : E) :
    L (NormedSpace.exp (s • L) x) = NormedSpace.exp (s • L) (L x) := by
  have h := congr_arg (fun T : E →L[ℝ] E ↦ T x)
    ((hasDerivAt_exp_smul_const L s).unique (hasDerivAt_exp_smul_const' L s))
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h.symm

/-- Exact equivalence between the fast-oscillatory evolution `u' + ε⁻¹ • L u = N₀ u` and the
modulation equation `w' = modulationVecField L ε N₀ t w` under `w = modulationTransform L ε t u`. -/
public theorem hasDerivAt_modulationTransform_iff (L : E →L[ℝ] E) {ε : ℝ} (hε : ε ≠ 0)
    (N₀ : E → E) (u : ℝ → E) (t : ℝ) :
    HasDerivAt u (-(1 / ε) • L (u t) + N₀ (u t)) t ↔
      HasDerivAt (fun τ ↦ modulationTransform L ε τ (u τ))
        (modulationVecField L ε N₀ t (modulationTransform L ε t (u t))) t := by
  let u_fast : ℝ → E := fun s ↦ u (ε * s)
  let w_fast : ℝ → E := fun s ↦ NormedSpace.exp (s • L) (u_fast s)
  have hw_eq : (fun τ ↦ modulationTransform L ε τ (u τ)) = fun τ ↦ w_fast (τ / ε) := by
    ext τ
    simp only [modulationTransform_def, w_fast, u_fast, mul_div_cancel₀ τ hε]
  have hu_eq : (fun τ ↦ u_fast (τ / ε)) = u := by
    ext τ
    simp only [u_fast, mul_div_cancel₀ τ hε]
  have hut_eq : u_fast (t / ε) = u t := by
    simp only [u_fast, mul_div_cancel₀ t hε]
  have hwt_eq : w_fast (t / ε) = modulationTransform L ε t (u t) := by
    simp only [modulationTransform_def, w_fast, hut_eq]
  have hinv_cancel :
      NormedSpace.exp ((-(t / ε)) • L) (modulationTransform L ε t (u t)) = u t := by
    rw [modulationTransform_def, ← ContinuousLinearMap.exp_add_smul_apply, neg_add_cancel,
      zero_smul, NormedSpace.exp_zero]
    simp
  constructor
  · intro hu
    have hu_fast : HasDerivAt u_fast (-(L (u t)) + ε • N₀ (u t)) (t / ε) := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ε * s) ε (t / ε) := by
        simpa only [mul_one] using (hasDerivAt_id' (t / ε)).const_mul ε
      have hcomp := hu.scomp_of_eq (t / ε) hlin (mul_div_cancel₀ t hε).symm
      refine hcomp.congr_deriv ?_
      rw [smul_add, smul_smul, mul_neg, mul_one_div_cancel hε, neg_one_smul]
    have hw_fast : HasDerivAt w_fast
        (ε • modulationVecField L ε N₀ t (modulationTransform L ε t (u t))) (t / ε) := by
      have hprod := (hasDerivAt_exp_smul_const' L (t / ε)).clm_apply hu_fast
      refine hprod.congr_deriv ?_
      rw [hut_eq, modulationVecField_def, hinv_cancel, map_add, map_neg, map_smul]
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, exp_smul_comm_apply]
      abel
    have hdiv := hw_fast.scomp t ((hasDerivAt_id' t).div_const ε)
    rw [show w_fast ∘ (fun τ ↦ τ / ε) = fun τ ↦ modulationTransform L ε τ (u τ) from hw_eq.symm]
      at hdiv
    refine hdiv.congr_deriv ?_
    rw [smul_smul, one_div, inv_mul_cancel₀ hε, one_smul]
  · intro hw
    rw [hw_eq] at hw
    have hw_fast : HasDerivAt w_fast
        (ε • modulationVecField L ε N₀ t (modulationTransform L ε t (u t))) (t / ε) := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ε * s) ε (t / ε) := by
        simpa only [mul_one] using (hasDerivAt_id' (t / ε)).const_mul ε
      have hrew : (fun s ↦ w_fast ((ε * s) / ε)) = w_fast := by
        ext s
        simp only [mul_div_cancel_left₀ s hε]
      have hcomp := hw.scomp_of_eq (t / ε) hlin (mul_div_cancel₀ t hε).symm
      simpa only [Function.comp_def, hrew] using hcomp
    have hexp_neg : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • L))
        ((-1 : ℝ) • (L * NormedSpace.exp ((-(t / ε)) • L))) (t / ε) :=
      (hasDerivAt_exp_smul_const' L (-(t / ε))).scomp (t / ε) (hasDerivAt_id' (t / ε)).neg
    have hprod := hexp_neg.clm_apply hw_fast
    have hrew_ufast : (fun s ↦ NormedSpace.exp ((-s) • L) (w_fast s)) = u_fast := by
      ext s
      simp only [w_fast, ← ContinuousLinearMap.exp_add_smul_apply, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero, one_apply_eq_self]
    rw [hrew_ufast] at hprod
    have hu_fast : HasDerivAt u_fast (-(L (u t)) + ε • N₀ (u t)) (t / ε) := by
      refine hprod.congr_deriv ?_
      rw [hwt_eq, modulationVecField_def, hinv_cancel, map_smul,
        ← ContinuousLinearMap.exp_add_smul_apply, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero]
      simp only [smul_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        one_apply_eq_self]
      rw [hinv_cancel, neg_smul, one_smul]
    have hdiv := hu_fast.scomp t ((hasDerivAt_id' t).div_const ε)
    rw [show u_fast ∘ (fun τ ↦ τ / ε) = u from hu_eq] at hdiv
    refine hdiv.congr_deriv ?_
    rw [smul_add, smul_neg, smul_smul, one_div_mul_cancel hε, one_smul, neg_smul]

end ModulationTransform

section GroupModulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Group-based modulation vector field `t w ↦ U (t / ε) (N₀ (U (-(t / ε)) w))` on a strongly
continuous one-parameter group `U`. -/
@[expose]
public noncomputable def groupModulationVecField
    (U : TauCeti.Semigroups.StronglyContinuousGroup E) (ε : ℝ)
    (N₀ : E → E) (t : ℝ) (w : E) : E :=
  U (t / ε) (N₀ (U (-(t / ε)) w))

public lemma groupModulationVecField_def
    (U : TauCeti.Semigroups.StronglyContinuousGroup E) (ε : ℝ)
    (N₀ : E → E) (t : ℝ) (w : E) :
    groupModulationVecField U ε N₀ t w = U (t / ε) (N₀ (U (-(t / ε)) w)) := rfl

@[simp]
public theorem groupModulationVecField_zero_time
    (U : TauCeti.Semigroups.StronglyContinuousGroup E) (ε : ℝ) (N₀ : E → E) (w : E) :
    groupModulationVecField U ε N₀ 0 w = N₀ w := by
  simp [groupModulationVecField_def]

/-- A unitary strongly continuous group preserves pointwise bounds of the nonlinearity `N₀`. -/
public theorem norm_groupModulationVecField_of_isUnitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {U : TauCeti.Semigroups.StronglyContinuousGroup H}
    (hU : U.IsUnitary) (ε : ℝ) {N₀ : H → H} {M : ℝ} (hM : ∀ x : H, ‖N₀ x‖ ≤ M) (t : ℝ)
    (w : H) :
    ‖groupModulationVecField U ε N₀ t w‖ ≤ M := by
  rw [groupModulationVecField_def, hU.norm_map]; exact hM _

/-- A unitary strongly continuous group preserves Lipschitz constants of the nonlinearity `N₀`. -/
public theorem norm_groupModulationVecField_sub_of_isUnitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {U : TauCeti.Semigroups.StronglyContinuousGroup H}
    (hU : U.IsUnitary) (ε : ℝ) {N₀ : H → H} {K : ℝ}
    (hK : ∀ x y : H, ‖N₀ x - N₀ y‖ ≤ K * ‖x - y‖) (t : ℝ) (w₁ w₂ : H) :
    ‖groupModulationVecField U ε N₀ t w₁ - groupModulationVecField U ε N₀ t w₂‖ ≤
      K * ‖w₁ - w₂‖ := by
  rw [groupModulationVecField_def, groupModulationVecField_def, ← map_sub, hU.norm_map]
  refine (hK _ _).trans_eq ?_
  rw [← map_sub, hU.norm_map]

end GroupModulation

/-! ### Part 2: Smooth-Kernel Temporally Averaged Vector Field -/

section AveragedVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth-kernel temporally averaged vector field
`η⁻¹ • ∫ s in (-η / 2)..(η / 2), avgBump (s / η) • N (t + s) x` for `0 < η`, and `N t x`
for `η ≤ 0`. -/
@[expose] public noncomputable def averagedVecField (N : ℝ → E → E) (η t : ℝ) (x : E) : E :=
  if 0 < η then (1 / η) • ∫ s in (-η / 2)..(η / 2), avgBump (s / η) • N (t + s) x else N t x

public lemma averagedVecField_def (N : ℝ → E → E) (η t : ℝ) (x : E) :
    averagedVecField N η t x =
      if 0 < η then (1 / η) • ∫ s in (-η / 2)..(η / 2), avgBump (s / η) • N (t + s) x
      else N t x := rfl

@[simp]
public theorem averagedVecField_zero (N : ℝ → E → E) (t : ℝ) (x : E) :
    averagedVecField N 0 t x = N t x := by
  simp only [averagedVecField_def, lt_irrefl, ↓reduceIte]

/-- Normalized `[-1 / 2, 1 / 2]` integral representation of `averagedVecField` when `0 < η`. -/
public theorem averagedVecField_eq_normalized (N : ℝ → E → E) {η : ℝ} (hη : 0 < η)
    (t : ℝ) (x : E) :
    averagedVecField N η t x =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), avgBump u • N (t + η * u) x := by
  simp only [averagedVecField_def, hη, ↓reduceIte]
  let g : ℝ → E := fun u ↦ avgBump u • N (t + η * u) x
  have hcomp := intervalIntegral.integral_comp_div (f := g) hη.ne' (a := -η / 2) (b := η / 2)
  have harg : ∀ s : ℝ, g (s / η) = avgBump (s / η) • N (t + s) x := fun s ↦ by
    dsimp only [g]; rw [mul_div_cancel₀ s hη.ne']
  simp only [harg] at hcomp
  rw [show (-η / 2) / η = (-1 / 2 : ℝ) by field_simp [hη.ne'],
    show (η / 2) / η = (1 / 2 : ℝ) by field_simp [hη.ne']] at hcomp
  rw [hcomp, smul_smul, one_div, inv_mul_cancel₀ hη.ne', one_smul]

/-- Scalar homogeneity of `averagedVecField` under real scaling of the vector field. -/
public theorem averagedVecField_smul (N : ℝ → E → E) (c η t : ℝ) (x : E) :
    averagedVecField (fun τ z ↦ c • N τ z) η t x = c • averagedVecField N η t x := by
  by_cases hη : 0 < η
  · rw [averagedVecField_eq_normalized _ hη, averagedVecField_eq_normalized _ hη]
    have hrew : (fun u : ℝ ↦ avgBump u • (c • N (t + η * u) x)) =
        fun u : ℝ ↦ c • (avgBump u • N (t + η * u) x) := funext fun u ↦ smul_comm _ _ _
    rw [hrew, intervalIntegral.integral_smul]
  · simp [averagedVecField_def, hη]

/-- Exact oscillatory damping factorization for complex modulation vector fields
`N t x = c * exp (i * r * t) * f x`. -/
public theorem averagedVecField_smul_osc {r η : ℝ} (c : ℂ) (f : ℂ → ℂ) (t : ℝ) (x : ℂ) :
    averagedVecField (fun τ z ↦ c * Complex.exp (Complex.I * ((r * τ : ℝ) : ℂ)) * f z) η t x =
      avgDamping r η * (c * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) * f x) := by
  by_cases hη : 0 < η
  · rw [averagedVecField_eq_normalized _ hη, avgDamping_eq_normalized hη]
    have hrew : (fun u : ℝ ↦ avgBump u •
          (c * Complex.exp (Complex.I * ((r * (t + η * u) : ℝ) : ℂ)) * f x)) =
        fun u : ℝ ↦
          ((avgBump u : ℂ) * Complex.exp (Complex.I * ((r * η * u : ℝ) : ℂ))) *
            (c * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) * f x) := by
      ext u
      rw [Complex.real_smul, show r * (t + η * u) = r * t + r * η * u by ring]
      push_cast
      rw [mul_add, Complex.exp_add]
      ring
    rw [hrew, intervalIntegral.integral_mul_const]
  · simp [averagedVecField_def, avgDamping_def, hη]

/-- Pointwise norm bound preservation for `averagedVecField` on any subset `S : Set E`. -/
public theorem norm_averagedVecField_le {N : ℝ → E → E} {S : Set E} {a b M : ℝ}
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2) (Set.Icc a b ×ˢ S))
    (hbnd : ∀ τ ∈ Set.Icc a b, ∀ x ∈ S, ‖N τ x‖ ≤ M) {η t : ℝ} (hη : 0 ≤ η)
    (ht : a + η / 2 ≤ t) (ht' : t + η / 2 ≤ b) {x : E} (hx : x ∈ S) :
    ‖averagedVecField N η t x‖ ≤ M := by
  rcases hη.eq_or_lt with rfl | hη_pos
  · rw [averagedVecField_zero]
    exact hbnd t ⟨by linarith, by linarith⟩ x hx
  · rw [averagedVecField_eq_normalized _ hη_pos]
    have hIcc : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), t + η * u ∈ Set.Icc a b := fun u hu ↦ by
      constructor <;> nlinarith [hu.1, hu.2]
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ avgBump u • N (t + η * u) x) volume
        (-1 / 2 : ℝ) (1 / 2) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      exact continuous_avgBump.continuousOn.smul (hcont.comp
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).prodMk
          continuousOn_const) fun u hu ↦ ⟨hIcc u hu, hx⟩)
    have h1 : ‖∫ u in (-1 / 2 : ℝ)..(1 / 2), avgBump u • N (t + η * u) x‖ ≤
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖avgBump u • N (t + η * u) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    have h2 : (∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖avgBump u • N (t + η * u) x‖) ≤
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), avgBump u * M :=
      intervalIntegral.integral_mono_on (by norm_num) hint1.norm
        ((continuous_avgBump.mul_const M).intervalIntegrable _ _) fun u hu ↦ by
          rw [norm_smul, Real.norm_of_nonneg (avgBump_nonneg u)]
          exact mul_le_mul_of_nonneg_left (hbnd _ (hIcc u hu) x hx) (avgBump_nonneg u)
    exact (h1.trans h2).trans_eq (by
      rw [intervalIntegral.integral_mul_const]
      simpa [one_div] using congrArg (· * M) integral_avgBump |>.trans (one_mul M))

/-- Pointwise spatial Lipschitz preservation for `averagedVecField` on `S : Set E`. -/
public theorem norm_averagedVecField_sub_le {N : ℝ → E → E} {S : Set E} {a b K : ℝ}
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2) (Set.Icc a b ×ˢ S))
    (hlip : ∀ τ ∈ Set.Icc a b, ∀ x ∈ S, ∀ y ∈ S, ‖N τ x - N τ y‖ ≤ K * ‖x - y‖)
    {η t : ℝ} (hη : 0 ≤ η) (ht : a + η / 2 ≤ t) (ht' : t + η / 2 ≤ b)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖averagedVecField N η t x - averagedVecField N η t y‖ ≤ K * ‖x - y‖ := by
  rcases hη.eq_or_lt with rfl | hη_pos
  · simp only [averagedVecField_zero]
    exact hlip t ⟨by linarith, by linarith⟩ x hx y hy
  · rw [averagedVecField_eq_normalized _ hη_pos, averagedVecField_eq_normalized _ hη_pos]
    have hIcc : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), t + η * u ∈ Set.Icc a b := fun u hu ↦ by
      constructor <;> nlinarith [hu.1, hu.2]
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ avgBump u • N (t + η * u) x) volume
        (-1 / 2 : ℝ) (1 / 2) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      exact continuous_avgBump.continuousOn.smul (hcont.comp
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).prodMk
          continuousOn_const) fun u hu ↦ ⟨hIcc u hu, hx⟩)
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ avgBump u • N (t + η * u) y) volume
        (-1 / 2 : ℝ) (1 / 2) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      exact continuous_avgBump.continuousOn.smul (hcont.comp
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).prodMk
          continuousOn_const) fun u hu ↦ ⟨hIcc u hu, hy⟩)
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hpt : ∀ u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        ‖avgBump u • N (t + η * u) x - avgBump u • N (t + η * u) y‖ ≤
          avgBump u * (K * ‖x - y‖) := fun u hu ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (avgBump_nonneg u)]
      exact mul_le_mul_of_nonneg_left
        (hlip _ (hIcc u (Ioc_subset_Icc_self hu)) x hx y hy) (avgBump_nonneg u)
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2)) (by norm_num) (Eventually.of_forall hpt)
      ((continuous_avgBump.mul_const (K * ‖x - y‖)).intervalIntegrable _ _)
    exact hle.trans_eq (by
      rw [intervalIntegral.integral_mul_const]
      simpa [one_div] using congrArg (· * (K * ‖x - y‖)) integral_avgBump |>.trans (one_mul _))

private lemma integrable_averaged_comp_prod {N : ℝ → E → E} {S : Set E} {T η : ℝ}
    (hη : 0 < η)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ S))
    {g : ℝ → E} (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_mem : ∀ τ ∈ Set.Icc 0 T, g τ ∈ S)
    {t : ℝ} (htT : t ≤ T) :
    Integrable (fun p : ℝ × ℝ ↦ avgBump p.2 • N (p.1 + η * p.2) (g p.1))
      ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)))) := by
  have hIcc : IntegrableOn (fun p : ℝ × ℝ ↦ avgBump p.2 • N (p.1 + η * p.2) (g p.1))
      (Set.Icc 0 t ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 + η * p.2, g p.1))
        (Set.Icc 0 t ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      (continuousOn_fst.add (continuousOn_const.mul continuousOn_snd)).prodMk
        (hg_cont.comp continuousOn_fst fun p hp ↦ ⟨hp.1.1, hp.1.2.trans htT⟩)
    refine (continuous_avgBump.comp continuous_snd).continuousOn.smul (hcont.comp hmap ?_)
    rintro ⟨τ, u⟩ ⟨⟨hτ0, hτt⟩, hu1, hu2⟩
    refine ⟨⟨?_, ?_⟩, hg_mem τ ⟨hτ0, hτt.trans htT⟩⟩
    · nlinarith
    · nlinarith
  rw [Measure.prod_restrict]
  exact hIcc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Interval integrability of `τ ↦ averagedVecField N η τ (g τ)` along a continuous trajectory `g`
in `S` on `[0, t] ⊆ [0, T]`. -/
public theorem intervalIntegrable_averagedVecField_comp {N : ℝ → E → E} {S : Set E} {T η : ℝ}
    (hη : 0 ≤ η)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ S))
    {g : ℝ → E} (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_mem : ∀ τ ∈ Set.Icc 0 T, g τ ∈ S)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun τ ↦ averagedVecField N η τ (g τ)) volume 0 t := by
  rcases hη.eq_or_lt with rfl | hη_pos
  · have hrew : (fun τ ↦ averagedVecField N 0 τ (g τ)) = fun τ ↦ N τ (g τ) := by
      ext τ; exact averagedVecField_zero N τ (g τ)
    rw [hrew]
    refine ContinuousOn.intervalIntegrable_of_Icc ht0 ?_
    refine hcont.comp (continuousOn_id.prodMk (hg_cont.mono (Set.Icc_subset_Icc le_rfl htT))) ?_
    intro τ hτ
    dsimp only [id]
    have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans htT⟩
    exact ⟨⟨by linarith [hτT.1], by linarith [hτT.2]⟩, hg_mem τ hτT⟩
  · have hleft := (integrable_averaged_comp_prod hη_pos hcont hg_cont hg_mem htT).integral_prod_left
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    refine hleft.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ ↦ ?_)
    dsimp only
    rw [averagedVecField_eq_normalized N hη_pos, intervalIntegral.integral_of_le (by norm_num)]

/-- Fubini swap expressing `∫ τ in 0..t, averagedVecField N η τ (g τ)` as an outer bump integral of
shifted trajectory integrals for `0 < η`. -/
public theorem integral_averagedVecField_eq_integral_shift {N : ℝ → E → E} {S : Set E} {T η : ℝ}
    (hη : 0 < η)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ S))
    {g : ℝ → E} (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_mem : ∀ τ ∈ Set.Icc 0 T, g τ ∈ S)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (∫ τ in (0 : ℝ)..t, averagedVecField N η τ (g τ) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), avgBump u • ∫ τ in (0 : ℝ)..t, N (τ + η * u) (g τ)) ∧
    IntervalIntegrable (fun u ↦ avgBump u • ∫ τ in (0 : ℝ)..t, N (τ + η * u) (g τ))
      volume (-1 / 2 : ℝ) (1 / 2) := by
  let Φ : ℝ × ℝ → E := fun p ↦ avgBump p.2 • N (p.1 + η * p.2) (g p.1)
  have hint_Ioc := integrable_averaged_comp_prod hη hcont hg_cont hg_mem htT
  constructor
  · calc ∫ τ in (0 : ℝ)..t, averagedVecField N η τ (g τ)
        = ∫ τ in Set.Ioc 0 t, ∫ u in Set.Ioc (-1 / 2 : ℝ) (1 / 2), Φ (τ, u) := by
            rw [intervalIntegral.integral_of_le ht0]
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
            rw [averagedVecField_eq_normalized N hη, intervalIntegral.integral_of_le (by norm_num)]
      _ = ∫ p, Φ p ∂((volume.restrict (Set.Ioc 0 t)).prod
            (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)))) :=
            (MeasureTheory.integral_prod Φ hint_Ioc).symm
      _ = ∫ u in Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∫ τ in Set.Ioc 0 t, Φ (τ, u) :=
            MeasureTheory.integral_prod_symm Φ hint_Ioc
      _ = ∫ u in (-1 / 2 : ℝ)..(1 / 2),
            avgBump u • ∫ τ in (0 : ℝ)..t, N (τ + η * u) (g τ) := by
            rw [← intervalIntegral.integral_of_le (by norm_num)]
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            simp only [Φ, MeasureTheory.integral_smul, intervalIntegral.integral_of_le ht0]
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine hint_Ioc.integral_prod_right.congr (ae_restrict_of_forall_mem measurableSet_Ioc
      fun u _ ↦ ?_)
    simp only [MeasureTheory.integral_smul, intervalIntegral.integral_of_le ht0]

/-- Averaging commutes with `TauCeti.timeDependentSuspension`, preserving any global Lipschitz
constant `K` of `TauCeti.timeDependentSuspension N`. -/
public theorem lipschitzWith_timeDependentSuspension_averagedVecField (N : ℝ → E → E) (η : ℝ)
    {K : ℝ≥0} (hN : LipschitzWith K (TauCeti.timeDependentSuspension N)) :
    LipschitzWith K (TauCeti.timeDependentSuspension (averagedVecField N η)) := by
  by_cases hη : 0 < η
  · rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩
    rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
      Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
      averagedVecField_eq_normalized N hη, averagedVecField_eq_normalized N hη]
    have hcontN : Continuous fun p : ℝ × E ↦ N p.1 p.2 := by
      rw [Metric.continuous_iff]
      intro p ε hε
      refine ⟨ε / ((K : ℝ) + 1), by positivity, fun q hq ↦ ?_⟩
      have hdist := hN.dist_le_mul q p
      rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
        Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hdist
      dsimp only at hdist
      rcases lt_or_ge 0 (dist q p) with hpos | hle
      · calc dist (N q.1 q.2) (N p.1 p.2) ≤ (K : ℝ) * dist q p := hdist
          _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) :=
              mul_lt_mul' (le_add_of_nonneg_right zero_le_one) hq hpos.le (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      · have h0 : dist q p = 0 := le_antisymm hle dist_nonneg
        rw [h0, mul_zero] at hdist
        exact hdist.trans_lt hε
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ avgBump u • N (t₁ + η * u) x₁) volume
        (-1 / 2 : ℝ) (1 / 2) :=
      (continuous_avgBump.smul (hcontN.comp ((continuous_const.add
        (continuous_const.mul continuous_id)).prodMk continuous_const))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ avgBump u • N (t₂ + η * u) x₂) volume
        (-1 / 2 : ℝ) (1 / 2) :=
      (continuous_avgBump.smul (hcontN.comp ((continuous_const.add
        (continuous_const.mul continuous_id)).prodMk continuous_const))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hpt : ∀ u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        ‖avgBump u • N (t₁ + η * u) x₁ - avgBump u • N (t₂ + η * u) x₂‖ ≤
          avgBump u * ((K : ℝ) * dist (t₁, x₁) (t₂, x₂)) := by
      intro u _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (avgBump_nonneg u)]
      refine mul_le_mul_of_nonneg_left ?_ (avgBump_nonneg u)
      have hdist := hN.dist_le_mul (t₁ + η * u, x₁) (t₂ + η * u, x₂)
      rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
        Prod.dist_eq, Prod.dist_eq] at hdist
      dsimp only at hdist
      rw [dist_self, max_eq_right dist_nonneg, dist_eq_norm] at hdist
      simpa [Prod.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub] using hdist
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2)) (by norm_num) (Eventually.of_forall hpt)
      ((continuous_avgBump.mul_const _).intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const, integral_avgBump, one_mul] at hle
    exact hle
  · have heq : TauCeti.timeDependentSuspension (averagedVecField N η) =
        TauCeti.timeDependentSuspension N := by
      funext ⟨t, x⟩; simp [TauCeti.timeDependentSuspension_apply, averagedVecField_def, hη]
    rwa [heq]

/-- Preserved global Lipschitz bound for the rescaled suspension
`(t, x) ↦ (1, ε • averagedVecField N η t x)`. -/
public theorem lipschitzWith_timeDependentSuspension_smul_averagedVecField
    (N : ℝ → E → E) (ε η : ℝ)
    {K : ℝ≥0} (hN : LipschitzWith K (TauCeti.timeDependentSuspension fun τ x ↦ ε • N τ x)) :
    LipschitzWith K
      (TauCeti.timeDependentSuspension fun τ x ↦ ε • averagedVecField N η τ x) := by
  have heq : (fun τ x ↦ ε • averagedVecField N η τ x) =
      averagedVecField (fun τ x ↦ ε • N τ x) η := by
    ext τ x; exact (averagedVecField_smul N ε η τ x).symm
  rw [heq]
  exact lipschitzWith_timeDependentSuspension_averagedVecField _ η hN

end AveragedVectorField

end NumericalAnalysis
