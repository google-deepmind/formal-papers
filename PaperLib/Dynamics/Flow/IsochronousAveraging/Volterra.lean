module

public import PaperLib.Dynamics.Flow.IsochronousAveraging.Basic
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic

import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Topology.Instances.Real.TwistedExtension

/-!
# Isochronous Averaging: Volterra Picard Equivalence and Uniqueness

Bounded Volterra Picard operator and its explicit Dyson variation-of-constants inverse on
$C([0, 1], E)$, smooth dependence of the unit-time inverse Dyson operator, interval locality of
Dyson series, symmetrized $C^2$ perturbed vector fields, and global-in-$U$ right-derivative ODE
uniqueness and $T$-periodic gluing.

## Main declarations

- `PaperLib.Dynamics.dysonSeriesLeft_congr`: interval locality of `TauCeti.dysonSeriesLeft`.
- `PaperLib.Dynamics.volterraOperator`, `PaperLib.Dynamics.volterraInverse`,
  `PaperLib.Dynamics.volterraEquiv`: bounded Volterra Picard operator on $C([0, 1], E)$, explicit
  Dyson variation-of-constants inverse, and continuous linear equivalence.
- `PaperLib.Dynamics.contDiff_dysonSeries_neg_unit`: $C^\infty$ dependence of the unit-time
  inverse Dyson operator $A \mapsto \Gamma^R(-A)(1)$ on $A \in C([0, 1], \mathcal{L}(E, E))$.
- `PaperLib.Dynamics.symmetrizedPerturbedField`,
  `PaperLib.Dynamics.contDiffOn_two_symmetrizedPerturbedField`,
  `PaperLib.Dynamics.hasFDerivAt_symmetrizedPerturbedField_zero_right`: two-sided $C^2$
  symmetrized perturbed vector field and its linearization at $\varepsilon = 0$.
- `PaperLib.Dynamics.eqOn_of_hasDerivWithinAt_Ici`,
  `PaperLib.Dynamics.exists_periodic_c2_of_hasDerivWithinAt_Ici`:
  global-in-$U$ trajectory uniqueness for $C^1$ vector fields and $C^2$ $T$-periodic gluing.

## References

* Clara Cufí-Cabré, Jaume Llibre, *Limit cycles of linear vector fields on $(\mathbb{S}^2)^m
  \times \mathbb{R}^n$*, arXiv:2207.07006 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set intervalIntegral
open scoped ContinuousMap ContDiff NNReal Topology

namespace PaperLib.Dynamics

/-! ### Interval locality of Dyson series and the Volterra Picard equivalence -/

noncomputable section VolterraOperator

section DysonLocality

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- Interval locality of the left Dyson series: `TauCeti.dysonSeriesLeft` at time `t` depends
only on the values on `uIcc 0 t`. -/
theorem dysonSeriesLeft_congr {p₁ p₂ : ℝ → B} {t : ℝ} (h : EqOn p₁ p₂ (uIcc 0 t)) :
    TauCeti.dysonSeriesLeft p₁ t = TauCeti.dysonSeriesLeft p₂ t := by
  apply MulOpposite.op_injective
  rw [TauCeti.op_dysonSeriesLeft, TauCeti.op_dysonSeriesLeft]
  exact TauCeti.dysonSeries_congr fun r hr ↦ congrArg MulOpposite.op (h hr)

end DysonLocality

section VolterraNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounded linear Volterra Picard operator $L_A : C([0, 1], E) \to_L C([0, 1], E)$ sending $h$ to
$s \mapsto h(s) - \int_0^s A(\pi_{[0,1]}(r))\,h(\pi_{[0,1]}(r))\,dr$. -/
def volterraOperator (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E) :=
  ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E) -
    ContinuousMap.unitIntervalIntegral.comp (ContinuousMap.applyContinuousLinearMap A)

/-- Definitional unfolding of `PaperLib.Dynamics.volterraOperator`. -/
theorem volterraOperator_def (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    volterraOperator A = ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E) -
      ContinuousMap.unitIntervalIntegral.comp (ContinuousMap.applyContinuousLinearMap A) := by rfl

@[simp, grind =]
theorem volterraOperator_apply (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E))
    (h : C(Icc (0 : ℝ) 1, E)) (s : Icc (0 : ℝ) 1) :
    volterraOperator A h s =
      h s - ∫ r in (0 : ℝ)..s,
        A (projIcc 0 1 zero_le_one r) (h (projIcc 0 1 zero_le_one r)) := by
  simp [volterraOperator]

@[simp, grind =]
theorem volterraOperator_zero :
    volterraOperator (0 : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) =
      ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E) := by
  ext h s; simp

/-- Smooth ($C^\infty$) affine dependence of `PaperLib.Dynamics.volterraOperator` on the
operator path $A \in C([0, 1], \mathcal{L}(E, E))$. -/
theorem contDiff_volterraOperator : ContDiff ℝ ∞ (volterraOperator (E := E)) :=
  contDiff_const.sub (((ContinuousLinearMap.compL ℝ C(Icc (0 : ℝ) 1, E) C(Icc (0 : ℝ) 1, E)
    C(Icc (0 : ℝ) 1, E) ContinuousMap.unitIntervalIntegral).comp
      ContinuousMap.applyContinuousLinearMap).contDiff)

/-- Uniqueness kernel property: $L_A k = 0 \implies k = 0$ on $C([0, 1], E)$. -/
theorem volterraOperator_eq_zero_imp (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E))
    {k : C(Icc (0 : ℝ) 1, E)} (hk : volterraOperator A k = 0) : k = 0 := by
  let φ : ℝ → ℝ := fun t ↦ ‖k (projIcc 0 1 zero_le_one t)‖
  have hφ : ContinuousOn φ (Icc 0 1) :=
    (continuous_norm.comp (k.continuous.comp continuous_projIcc)).continuousOn
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≤ 0 + ‖A‖ * ∫ r in (0 : ℝ)..t, φ r := by
    intro t ht
    have hkt : k ⟨t, ht⟩ = ∫ r in (0 : ℝ)..t,
        A (projIcc 0 1 zero_le_one r) (k (projIcc 0 1 zero_le_one r)) := by
      have h0 : volterraOperator A k ⟨t, ht⟩ = 0 := by rw [hk]; rfl
      rw [volterraOperator_apply, sub_eq_zero] at h0
      exact h0
    have hnorm_pt : ∀ r, ‖A (projIcc 0 1 zero_le_one r) (k (projIcc 0 1 zero_le_one r))‖ ≤
        ‖A‖ * φ r := fun r ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A _) (norm_nonneg _))
    rw [show φ t = ‖k ⟨t, ht⟩‖ by simp [φ, projIcc_of_mem zero_le_one ht], hkt, zero_add,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le ht.1 (Filter.Eventually.of_forall
      fun r _ ↦ hnorm_pt r) ((continuous_const.mul (continuous_norm.comp
        (k.continuous.comp continuous_projIcc))).intervalIntegrable _ _)
  have hgr := fun s (hs : s ∈ Icc (0 : ℝ) 1) ↦
    TauCeti.le_mul_exp_of_le_add_mul_integral hφ.integrableOn_Icc (norm_nonneg A)
      (ae_restrict_of_forall_mem measurableSet_Icc hbound) hs (hbound s hs)
  ext s
  have hs := hgr s s.property
  simp only [φ, projIcc_val zero_le_one s, zero_mul, norm_le_zero_iff] at hs
  exact hs

end VolterraNormed

section VolterraComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Explicit bounded linear inverse $L_A^{-1} : C([0, 1], E) \to_L C([0, 1], E)$ of
`PaperLib.Dynamics.volterraOperator`, given by the variation-of-constants Dyson formula
$g \mapsto \bigl(s \mapsto g(s) + \Gamma^L_A(s)\int_0^s \Gamma^R_{-A}(r)\,A(r)\,g(r)\,dr\bigr)$. -/
def volterraInverse (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E) :=
  let ΓL : C(Icc (0 : ℝ) 1, E →L[ℝ] E) :=
    ⟨fun s ↦ TauCeti.dysonSeriesLeft (fun r ↦ A (projIcc 0 1 zero_le_one r)) s,
      (TauCeti.continuous_dysonSeriesLeft (A.continuous.comp continuous_projIcc)).comp
        continuous_subtypeVal⟩
  let ΓR : C(Icc (0 : ℝ) 1, E →L[ℝ] E) :=
    ⟨fun s ↦ TauCeti.dysonSeries (-(fun r ↦ A (projIcc 0 1 zero_le_one r))) s,
      (TauCeti.continuous_dysonSeries (A.continuous.comp continuous_projIcc).neg).comp
        continuous_subtypeVal⟩
  ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E) +
    (ContinuousMap.applyContinuousLinearMap ΓL).comp
      (ContinuousMap.unitIntervalIntegral.comp
        ((ContinuousMap.applyContinuousLinearMap ΓR).comp
          (ContinuousMap.applyContinuousLinearMap A)))

/-- Definitional unfolding of `PaperLib.Dynamics.volterraInverse`. -/
theorem volterraInverse_def (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    volterraInverse A =
      let ΓL : C(Icc (0 : ℝ) 1, E →L[ℝ] E) :=
        ⟨fun s ↦ TauCeti.dysonSeriesLeft (fun r ↦ A (projIcc 0 1 zero_le_one r)) s,
          (TauCeti.continuous_dysonSeriesLeft (A.continuous.comp continuous_projIcc)).comp
            continuous_subtypeVal⟩
      let ΓR : C(Icc (0 : ℝ) 1, E →L[ℝ] E) :=
        ⟨fun s ↦ TauCeti.dysonSeries (-(fun r ↦ A (projIcc 0 1 zero_le_one r))) s,
          (TauCeti.continuous_dysonSeries (A.continuous.comp continuous_projIcc).neg).comp
            continuous_subtypeVal⟩
      ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E) +
        (ContinuousMap.applyContinuousLinearMap ΓL).comp
          (ContinuousMap.unitIntervalIntegral.comp
            ((ContinuousMap.applyContinuousLinearMap ΓR).comp
              (ContinuousMap.applyContinuousLinearMap A))) := by rfl

/-- Explicit Dyson variation-of-constants evaluation formula for
`PaperLib.Dynamics.volterraInverse`. -/
theorem volterraInverse_apply (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E))
    (g : C(Icc (0 : ℝ) 1, E)) (s : Icc (0 : ℝ) 1) :
    volterraInverse A g s =
      g s + TauCeti.dysonSeriesLeft (fun r ↦ A (projIcc 0 1 zero_le_one r)) s
        (∫ r in (0 : ℝ)..s,
          TauCeti.dysonSeries (-(fun τ ↦ A (projIcc 0 1 zero_le_one τ))) r
            (A (projIcc 0 1 zero_le_one r) (g (projIcc 0 1 zero_le_one r)))) := by
  rw [volterraInverse_def]
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ContinuousMap.applyContinuousLinearMap_apply, ContinuousMap.unitIntervalIntegral_apply,
    ContinuousMap.coe_mk]
  congr 2
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le s.property.1] at hr
  simp [projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans s.property.2⟩]

/-- Right-inverse identity $L_A(L_A^{-1} g) = g$ for `PaperLib.Dynamics.volterraOperator`. -/
theorem volterraOperator_volterraInverse_apply (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E))
    (g : C(Icc (0 : ℝ) 1, E)) :
    volterraOperator A (volterraInverse A g) = g := by
  let A_ext : ℝ → E →L[ℝ] E := fun r ↦ A (projIcc 0 1 zero_le_one r)
  let g_ext : ℝ → E := fun r ↦ g (projIcc 0 1 zero_le_one r)
  have hA : Continuous A_ext := A.continuous.comp continuous_projIcc
  have hg : Continuous g_ext := g.continuous.comp continuous_projIcc
  let w : ℝ → E := fun t ↦ TauCeti.dysonSeriesLeft A_ext t
    (∫ r in (0 : ℝ)..t, TauCeti.dysonSeries (-A_ext) r (A_ext r (g_ext r)))
  have hw_deriv : ∀ t, HasDerivAt w (A_ext t (g_ext t + w t)) t := fun t ↦ by
    have hd := TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hA (hA.clm_apply hg) 0 t
    have hwd : w = fun r ↦ TauCeti.dysonSeriesLeft A_ext r
        (0 + ∫ s in (0 : ℝ)..r, TauCeti.dysonSeries (-A_ext) s (A_ext s (g_ext s))) := by
      ext r; simp [w]
    rw [← hwd] at hd
    exact hd.congr_deriv (by rw [map_add, add_comm]; simp [w])
  have hw0 : w 0 = 0 := by simp [w]
  have hval : ∀ s : Icc (0 : ℝ) 1, volterraInverse A g s = g s + w s := fun s ↦ by
    simpa [w, A_ext, g_ext] using volterraInverse_apply A g s
  ext s
  rw [volterraOperator_apply, hval s]
  have hint_eq : (∫ r in (0 : ℝ)..(s : ℝ),
      A (projIcc 0 1 zero_le_one r) (volterraInverse A g (projIcc 0 1 zero_le_one r))) =
      ∫ r in (0 : ℝ)..(s : ℝ), A_ext r (g_ext r + w r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le s.property.1] at hr
    simp [A_ext, g_ext, hval, projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans s.property.2⟩]
  have hint_ftc : (∫ r in (0 : ℝ)..(s : ℝ), A_ext r (g_ext r + w r)) = w s - w 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hw_deriv r)
      ((hA.clm_apply (hg.add (continuous_iff_continuousAt.2
        fun t ↦ (hw_deriv t).continuousAt))).intervalIntegrable _ _)
  rw [hint_eq, hint_ftc, hw0, sub_zero, add_sub_cancel_right]

/-- Left-inverse identity $L_A^{-1}(L_A h) = h$ for `PaperLib.Dynamics.volterraOperator`. -/
theorem volterraInverse_volterraOperator_apply (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E))
    (h : C(Icc (0 : ℝ) 1, E)) : volterraInverse A (volterraOperator A h) = h := by
  have hdiff : volterraOperator A (volterraInverse A (volterraOperator A h) - h) = 0 := by
    rw [map_sub, volterraOperator_volterraInverse_apply, sub_self]
  exact sub_eq_zero.1 (volterraOperator_eq_zero_imp A hdiff)

/-- Operator-level right-inverse identity `volterraOperator A ∘L volterraInverse A = id`. -/
theorem volterraOperator_comp_volterraInverse (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    (volterraOperator A).comp (volterraInverse A) =
      ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E) :=
  ContinuousLinearMap.ext (volterraOperator_volterraInverse_apply A)

/-- Operator-level left-inverse identity `volterraInverse A ∘L volterraOperator A = id`. -/
theorem volterraInverse_comp_volterraOperator (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    (volterraInverse A).comp (volterraOperator A) =
      ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E) :=
  ContinuousLinearMap.ext (volterraInverse_volterraOperator_apply A)

/-- The Volterra Picard operator bundled as a continuous linear equivalence
$C([0, 1], E) \simeq_L C([0, 1], E)$ with inverse `PaperLib.Dynamics.volterraInverse`. -/
def volterraEquiv (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    C(Icc (0 : ℝ) 1, E) ≃L[ℝ] C(Icc (0 : ℝ) 1, E) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (volterraOperator A) (volterraInverse A)
    (volterraOperator_comp_volterraInverse A) (volterraInverse_comp_volterraOperator A)

/-- Definitional unfolding of `PaperLib.Dynamics.volterraEquiv`. -/
theorem volterraEquiv_def (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    volterraEquiv A =
      ContinuousLinearEquiv.ofContinuousLinearMap (volterraOperator A) (volterraInverse A)
        (volterraOperator_comp_volterraInverse A)
        (volterraInverse_comp_volterraOperator A) := by rfl

@[simp, grind =]
theorem coe_volterraEquiv (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    (volterraEquiv A : C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E)) = volterraOperator A := by rfl

@[simp, grind =]
theorem volterraEquiv_apply (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) (h : C(Icc (0 : ℝ) 1, E)) :
    volterraEquiv A h = volterraOperator A h := by rfl

@[simp, grind =]
theorem coe_volterraEquiv_symm (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    ((volterraEquiv A).symm : C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E)) =
      volterraInverse A := by rfl

@[simp, grind =]
theorem volterraEquiv_symm_apply (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) (g : C(Icc (0 : ℝ) 1, E)) :
    (volterraEquiv A).symm g = volterraInverse A g := by rfl

@[simp, grind =]
theorem volterraEquiv_zero :
    volterraEquiv (0 : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) =
      ContinuousLinearEquiv.refl ℝ C(Icc (0 : ℝ) 1, E) := by ext h s; simp

private def clampedRightDysonNegCM (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    C(Icc (0 : ℝ) 1, E →L[ℝ] E) :=
  ⟨fun s ↦ TauCeti.dysonSeries (-(fun r ↦ A (projIcc 0 1 zero_le_one r))) s,
    (TauCeti.continuous_dysonSeries (A.continuous.comp continuous_projIcc).neg).comp
      continuous_subtypeVal⟩

/-- The unit-time inverse Dyson operator $A \mapsto \Gamma^R(-A)(1)$ depends $C^\infty$-smoothly on
the continuous operator path $A \in C([0, 1], \mathcal{L}(E, E))$. -/
theorem contDiff_dysonSeries_neg_unit :
    ContDiff ℝ ∞ (fun A : C(Icc (0 : ℝ) 1, E →L[ℝ] E) ↦
      TauCeti.dysonSeries (-(fun r ↦ A (projIcc 0 1 zero_le_one r))) 1) := by
  let X := E →L[ℝ] E
  let rightMulNeg : C(Icc (0 : ℝ) 1, X) →L[ℝ] C(Icc (0 : ℝ) 1, X →L[ℝ] X) :=
    (-(ContinuousLinearMap.mul ℝ X).flip).compLeftContinuous ℝ (Icc (0 : ℝ) 1)
  let c₁ : C(Icc (0 : ℝ) 1, X) := ContinuousMap.const _ (ContinuousLinearMap.id ℝ E)
  let Φ : C(Icc (0 : ℝ) 1, X) × C(Icc (0 : ℝ) 1, X) → C(Icc (0 : ℝ) 1, X) :=
    fun q ↦ volterraOperator (rightMulNeg q.1) q.2 - c₁
  have hΦ_smooth : ContDiff ℝ ∞ Φ :=
    ((contDiff_volterraOperator.comp (rightMulNeg.contDiff.comp contDiff_fst)).clm_apply
      contDiff_snd).sub contDiff_const
  have hμ_zero : ∀ A : C(Icc (0 : ℝ) 1, X), Φ (A, clampedRightDysonNegCM A) = 0 := by
    intro A
    let A_ext : ℝ → X := fun r ↦ A (projIcc 0 1 zero_le_one r)
    have hA : Continuous A_ext := A.continuous.comp continuous_projIcc
    ext s
    simp only [Φ, sub_apply, zero_apply, volterraOperator_apply, c₁, ContinuousMap.const_apply]
    have hint : (∫ r in (0 : ℝ)..(s : ℝ),
        rightMulNeg A (projIcc 0 1 zero_le_one r)
          (clampedRightDysonNegCM A (projIcc 0 1 zero_le_one r))) =
        ∫ r in (0 : ℝ)..(s : ℝ), TauCeti.dysonSeries (-A_ext) r * (-A_ext r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le s.property.1] at hr
      simp [rightMulNeg, clampedRightDysonNegCM, A_ext,
        projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans s.property.2⟩]
    have hftc : (∫ r in (0 : ℝ)..(s : ℝ), TauCeti.dysonSeries (-A_ext) r * (-A_ext r)) =
        TauCeti.dysonSeries (-A_ext) s - TauCeti.dysonSeries (-A_ext) 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ TauCeti.hasDerivAt_dysonSeries hA.neg r)
        (((TauCeti.continuous_dysonSeries hA.neg).mul hA.neg).intervalIntegrable _ _)
    rw [hint, hftc, TauCeti.dysonSeries_zero]
    simp [clampedRightDysonNegCM, A_ext]
  have hμ_smooth : ContDiff ℝ ∞ (clampedRightDysonNegCM (E := E)) := by
    rw [contDiff_iff_contDiffAt]
    intro A₀
    let u : C(Icc (0 : ℝ) 1, X) × C(Icc (0 : ℝ) 1, X) := (A₀, clampedRightDysonNegCM A₀)
    have hΦ_at : ContDiffAt ℝ ∞ Φ u := hΦ_smooth.contDiffAt
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    have heq_fderiv : fderiv ℝ Φ u ∘L
        ContinuousLinearMap.inr ℝ C(Icc (0 : ℝ) 1, X) C(Icc (0 : ℝ) 1, X) =
        volterraOperator (rightMulNeg A₀) :=
      ((hΦ_at.differentiableAt hn).hasFDerivAt.comp (clampedRightDysonNegCM A₀)
        (hasFDerivAt_prodMk_right A₀ (clampedRightDysonNegCM A₀))).unique
          ((volterraOperator (rightMulNeg A₀)).hasFDerivAt.sub_const c₁)
    have hinv : (fderiv ℝ Φ u ∘L
        ContinuousLinearMap.inr ℝ C(Icc (0 : ℝ) 1, X) C(Icc (0 : ℝ) 1, X)).IsInvertible := by
      rw [heq_fderiv]
      exact ⟨volterraEquiv (rightMulNeg A₀), rfl⟩
    obtain ⟨O, hO, hA₀O, hψO⟩ := ContDiffOn.exists_isOpen_contDiffOn_implicitFunction
      hΦ_smooth.contDiffOn isOpen_univ (mem_univ u) hn hinv
    refine (hψO.contDiffAt (hO.mem_nhds hA₀O)).congr_of_eventuallyEq ?_
    filter_upwards [hΦ_at.eventually_apply_implicitFunction hn hinv] with A hA_imp
    rw [hμ_zero A₀] at hA_imp
    have hdiff : volterraOperator (rightMulNeg A)
        (clampedRightDysonNegCM A - hΦ_at.implicitFunction hn hinv A) = 0 := by
      rw [map_sub, sub_eq_zero.1 (hμ_zero A), sub_eq_zero.1 hA_imp, sub_self]
    exact sub_eq_zero.1 (volterraOperator_eq_zero_imp (rightMulNeg A) hdiff)
  exact (ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)).contDiff.comp
    hμ_smooth

end VolterraComplete

end VolterraOperator

/-! ### Symmetrized perturbed vector field, uniqueness in $U$, and $T$-periodic gluing -/

noncomputable section SymmetrizedFieldAndUniqueness

section SymmetrizedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-sided symmetrized perturbed vector field
$F(t, x, \varepsilon) = F_0(t, x) + \varepsilon F_1(t, x) + \varepsilon^2 F_2(t, x, |\varepsilon|)$
built via `PaperLib.Dynamics.modulatedQuadRemainder`. -/
def symmetrizedPerturbedField (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (p : ℝ × E × ℝ) : E :=
  F₀ (p.1, p.2.1) + p.2.2 • F₁ (p.1, p.2.1) +
    modulatedQuadRemainder (fun q : (ℝ × E) × ℝ ↦ F₂ (q.1.1, q.1.2, q.2)) ((p.1, p.2.1), p.2.2)

/-- Definitional unfolding of `PaperLib.Dynamics.symmetrizedPerturbedField`. -/
theorem symmetrizedPerturbedField_def (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (p : ℝ × E × ℝ) :
    symmetrizedPerturbedField F₀ F₁ F₂ p =
      F₀ (p.1, p.2.1) + p.2.2 • F₁ (p.1, p.2.1) +
        modulatedQuadRemainder (fun q : (ℝ × E) × ℝ ↦ F₂ (q.1.1, q.1.2, q.2))
          ((p.1, p.2.1), p.2.2) := by rfl

@[simp, grind =]
theorem symmetrizedPerturbedField_apply (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (t : ℝ) (x : E) (ε : ℝ) :
    symmetrizedPerturbedField F₀ F₁ F₂ (t, x, ε) =
      F₀ (t, x) + ε • F₁ (t, x) +
        modulatedQuadRemainder (fun q : (ℝ × E) × ℝ ↦ F₂ (q.1.1, q.1.2, q.2)) ((t, x), ε) := by rfl

@[simp high, grind =]
theorem symmetrizedPerturbedField_zero_right (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (t : ℝ) (x : E) :
    symmetrizedPerturbedField F₀ F₁ F₂ (t, x, 0) = F₀ (t, x) := by simp

/-- For $\varepsilon \ge 0$, `PaperLib.Dynamics.symmetrizedPerturbedField` agrees with
$F_0(t, x) + \varepsilon F_1(t, x) + \varepsilon^2 F_2(t, x, \varepsilon)$. -/
theorem symmetrizedPerturbedField_of_nonneg (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (t : ℝ) (x : E) {ε : ℝ} (hε : 0 ≤ ε) :
    symmetrizedPerturbedField F₀ F₁ F₂ (t, x, ε) =
      F₀ (t, x) + ε • F₁ (t, x) + ε ^ 2 • F₂ (t, x, ε) := by
  rw [symmetrizedPerturbedField_apply,
    modulatedQuadRemainder_of_nonneg _ (show 0 ≤ (((t, x), ε) : (ℝ × E) × ℝ).2 from hε)]

/-- Preservation of time periodicity on $U \times (-\varepsilon_0, \varepsilon_0)$ by
`PaperLib.Dynamics.symmetrizedPerturbedField`. -/
theorem symmetrizedPerturbedField_periodic {U : Set E} {T ε₀ : ℝ}
    {F₀ F₁ : ℝ × E → E} {F₂ : ℝ × E × ℝ → E}
    (hF₀_per : ∀ x ∈ U, Function.Periodic (fun t ↦ F₀ (t, x)) T)
    (hF₁_per : ∀ x ∈ U, Function.Periodic (fun t ↦ F₁ (t, x)) T)
    (hF₂_per : ∀ x ∈ U, ∀ ε ∈ Ico 0 ε₀, Function.Periodic (fun t ↦ F₂ (t, x, ε)) T)
    {x : E} (hx : x ∈ U) {ε : ℝ} (hε : ε ∈ Ioo (-ε₀) ε₀) :
    Function.Periodic (fun t ↦ symmetrizedPerturbedField F₀ F₁ F₂ (t, x, ε)) T := fun t ↦ by
  have habs : |ε| ∈ Ico 0 ε₀ := ⟨abs_nonneg ε, abs_lt.2 hε⟩
  simp [symmetrizedPerturbedField_apply, hF₀_per x hx t, hF₁_per x hx t, hF₂_per x hx |ε| habs t]

/-- Two-sided $C^2$ regularity of `PaperLib.Dynamics.symmetrizedPerturbedField` on
$\mathbb{R} \times U \times (-\varepsilon_0, \varepsilon_0)$. -/
theorem contDiffOn_two_symmetrizedPerturbedField {U : Set E} {ε₀ : ℝ}
    {F₀ F₁ : ℝ × E → E} {F₂ : ℝ × E × ℝ → E}
    (hU : IsOpen U) (hε₀ : 0 < ε₀)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀)) :
    ContDiffOn ℝ 2 (symmetrizedPerturbedField F₀ F₁ F₂)
      (univ ×ˢ U ×ˢ Ioo (-ε₀) ε₀) := by
  let Ω : Set (ℝ × E × ℝ) := univ ×ˢ U ×ˢ Ioo (-ε₀) ε₀
  have hproj : ContDiffOn ℝ 2 (fun p : ℝ × E × ℝ ↦ (p.1, p.2.1)) Ω :=
    contDiffOn_fst.prodMk (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _))
  have hmaps_proj : MapsTo (fun p : ℝ × E × ℝ ↦ (p.1, p.2.1)) Ω (univ ×ˢ U) :=
    fun p hp ↦ ⟨hp.1, hp.2.1⟩
  let g : (ℝ × E) × ℝ → E := fun q ↦ F₂ (q.1.1, q.1.2, q.2)
  have hg : ContDiffOn ℝ 2 g ((univ ×ˢ U) ×ˢ Ico 0 ε₀) :=
    hF₂.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      (fun q hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hmod := contDiffOn_two_modulatedQuadRemainder (isOpen_univ.prod hU) hε₀ hg
  have h2 : ContDiffOn ℝ 2
      (fun p : ℝ × E × ℝ ↦ modulatedQuadRemainder g ((p.1, p.2.1), p.2.2)) Ω :=
    hmod.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn (fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  exact ((hF₀.comp hproj hmaps_proj).add
    ((contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)).smul
      (hF₁.comp hproj hmaps_proj))).add h2

/-- Joint Fréchet derivative of $(y, \varepsilon) \mapsto F(t, y, \varepsilon)$ at $(x, 0)$ for
$x \in U$: the spatial derivative is $D_x F_0(t, x)$ and the $\varepsilon$-derivative is
$F_1(t, x)$. -/
theorem hasFDerivAt_symmetrizedPerturbedField_zero_right {U : Set E} {ε₀ : ℝ}
    {F₀ F₁ : ℝ × E → E} {F₂ : ℝ × E × ℝ → E}
    (hU : IsOpen U) (hε₀ : 0 < ε₀)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (t : ℝ) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun q : E × ℝ ↦ symmetrizedPerturbedField F₀ F₁ F₂ (t, q.1, q.2))
      ((fderiv ℝ (fun y ↦ F₀ (t, y)) x).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F₁ (t, x))) (x, 0) := by
  have hF₀_diff : DifferentiableAt ℝ (fun y ↦ F₀ (t, y)) x :=
    ((hF₀.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hx⟩)).differentiableAt
      (by simp)).comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hF₁_diff : DifferentiableAt ℝ (fun y ↦ F₁ (t, y)) x :=
    ((hF₁.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hx⟩)).differentiableAt
      (by simp)).comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hd0 : HasFDerivAt (fun q : E × ℝ ↦ F₀ (t, q.1))
      ((fderiv ℝ (fun y ↦ F₀ (t, y)) x).comp (ContinuousLinearMap.fst ℝ E ℝ)) (x, 0) := by
    change HasFDerivAt ((fun y ↦ F₀ (t, y)) ∘ (ContinuousLinearMap.fst ℝ E ℝ)) _ (x, 0)
    exact hF₀_diff.hasFDerivAt.comp (x, 0) (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
  have hd1 : HasFDerivAt (fun q : E × ℝ ↦ q.2 • F₁ (t, q.1))
      ((ContinuousLinearMap.snd ℝ E ℝ).smulRight (F₁ (t, x))) (x, 0) := by
    have h1_comp : HasFDerivAt (fun q : E × ℝ ↦ F₁ (t, q.1))
        ((fderiv ℝ (fun y ↦ F₁ (t, y)) x).comp (ContinuousLinearMap.fst ℝ E ℝ)) (x, 0) := by
      change HasFDerivAt ((fun y ↦ F₁ (t, y)) ∘ (ContinuousLinearMap.fst ℝ E ℝ)) _ (x, 0)
      exact hF₁_diff.hasFDerivAt.comp (x, 0) (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
    exact (((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt (x := (x, (0 : ℝ)))).smul
      h1_comp).congr_fderiv (by ext v <;> simp)
  let g : (ℝ × E) × ℝ → E := fun q ↦ F₂ (q.1.1, q.1.2, q.2)
  have hc : ContinuousOn g ((univ ×ˢ U) ×ˢ Ico 0 ε₀) :=
    hF₂.continuousOn.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
      (fun q (hq : q ∈ (univ ×ˢ U) ×ˢ Ico (0 : ℝ) ε₀) ↦ ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hg_cont : ContinuousWithinAt g ((univ ×ˢ U) ×ˢ Ico 0 ε₀) ((t, x), 0) :=
    hc.continuousWithinAt ⟨⟨trivial, hx⟩, le_rfl, hε₀⟩
  have hd_mod : HasFDerivAt (fun q : E × ℝ ↦ modulatedQuadRemainder g ((t, q.1), q.2))
      (0 : (E × ℝ) →L[ℝ] E) (x, 0) := by
    have hbase : HasFDerivAt (modulatedQuadRemainder g) (0 : ((ℝ × E) × ℝ) →L[ℝ] E) ((t, x), 0) :=
      hasFDerivAt_modulatedQuadRemainder_zero_right (isOpen_univ.prod hU) ⟨trivial, hx⟩ hε₀ hg_cont
    have hinner : HasFDerivAt (fun q : E × ℝ ↦ ((t, q.1), q.2))
        (((0 : (E × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ E ℝ)).prod
          (ContinuousLinearMap.snd ℝ E ℝ)) (x, 0) :=
      ((hasFDerivAt_const t (x, (0 : ℝ))).prodMk
        (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt).prodMk
          (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using
      hbase.comp (x, (0 : ℝ)) hinner
  have hsum := (hd0.add hd1).add hd_mod
  have hfun : ((fun q : E × ℝ ↦ F₀ (t, q.1)) + (fun q : E × ℝ ↦ q.2 • F₁ (t, q.1)) +
      (fun q : E × ℝ ↦ modulatedQuadRemainder g ((t, q.1), q.2))) =
      fun q : E × ℝ ↦ symmetrizedPerturbedField F₀ F₁ F₂ (t, q.1, q.2) := by
    ext q
    change F₀ (t, q.1) + q.2 • F₁ (t, q.1) + modulatedQuadRemainder g ((t, q.1), q.2) =
      symmetrizedPerturbedField F₀ F₁ F₂ (t, q.1, q.2)
    rw [symmetrizedPerturbedField_apply]
  rw [hfun, add_zero] at hsum
  exact hsum

end SymmetrizedField

section GlobalInUUniquenessAndPeriodicGluing

/-- **Global-in-$U$ right-derivative ODE uniqueness.** Two continuous curves
$x, y : \mathbb{R} \to E$ on $[a, b]$ starting at the same initial point $y(a) = x(a)$, staying in
an open set $U \subseteq E$, and solving $\dot{u}^+(t) = V(t, u(t))$ for $t \in [a, b)$ under a
$C^1$ vector field $V$ on $\mathbb{R} \times U$ coincide on all of $[a, b]$. -/
theorem eqOn_of_hasDerivWithinAt_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {V : ℝ × E → E} (hV : ContDiffOn ℝ 1 V (univ ×ˢ U))
    {a b : ℝ} {x y : ℝ → E}
    (hx_cont : ContinuousOn x (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hx_mem : ∀ t ∈ Ico a b, x t ∈ U)
    (hx_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt x (V (t, x t)) (Ici t) t)
    (hy_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt y (V (t, y t)) (Ici t) t)
    (h0 : y a = x a) :
    EqOn y x (Icc a b) := by
  by_contra hne_all
  have hD_ne : {t ∈ Icc a b | y t ≠ x t}.Nonempty := by
    rw [Set.EqOn] at hne_all
    push Not at hne_all
    rcases hne_all with ⟨t, ht, hne⟩
    exact ⟨t, ht, hne⟩
  let D : Set ℝ := {t ∈ Icc a b | y t ≠ x t}
  have hD_bdd : BddBelow D := ⟨a, fun t ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf D
  have ht₀_ge : a ≤ t₀ := le_csInf hD_ne fun t ht ↦ ht.1.1
  have ht₀_le : t₀ ≤ b := by
    rcases hD_ne with ⟨t₁, ht₁⟩
    exact (csInf_le hD_bdd ht₁).trans ht₁.1.2
  have ht₀_Icc : t₀ ∈ Icc a b := ⟨ht₀_ge, ht₀_le⟩
  have heq_t₀ : y t₀ = x t₀ := by
    by_contra hne₀
    have ha_lt : a < t₀ := lt_of_le_of_ne ht₀_ge fun heq_a ↦ hne₀ (heq_a ▸ h0)
    have hev : {t | y t - x t ≠ 0} ∈ 𝓝[Icc a b] t₀ :=
      ((hy_cont t₀ ht₀_Icc).sub (hx_cont t₀ ht₀_Icc)).eventually
        (isOpen_ne.mem_nhds (sub_ne_zero.2 hne₀))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let s : ℝ := max a (t₀ - r / 2)
    have hs_lt : s < t₀ := max_lt ha_lt (by linarith)
    have hs_Icc : s ∈ Icc a b := ⟨le_max_left _ _, hs_lt.le.trans ht₀_le⟩
    have hs_ball : s ∈ ball t₀ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hs_lt)]
      have hge : t₀ - r / 2 ≤ s := le_max_right _ _
      linarith
    exact absurd (csInf_le hD_bdd ⟨hs_Icc, sub_ne_zero.1 (hball ⟨hs_ball, hs_Icc⟩)⟩)
      (not_le.2 hs_lt)
  have ht₀_lt_b : t₀ < b := by
    refine lt_of_le_of_ne ht₀_le fun htb ↦ (fun hmem : t₀ ∈ D ↦ hmem.2 heq_t₀) ?_
    rcases hD_ne with ⟨t₁, ht₁⟩
    have ht₁_eq : t₁ = t₀ := le_antisymm (ht₁.1.2.trans (htb ▸ le_rfl)) (csInf_le hD_bdd ht₁)
    exact ht₁_eq ▸ ht₁
  have hmem_prod : (t₀, x t₀) ∈ univ ×ˢ U := ⟨trivial, hx_mem t₀ ⟨ht₀_ge, ht₀_lt_b⟩⟩
  obtain ⟨K, W, hW, hLip⟩ :=
    (hV.contDiffAt ((isOpen_univ.prod hU).mem_nhds hmem_prod)).exists_lipschitzOnWith
  rw [nhds_prod_eq] at hW
  obtain ⟨I, hI, B, hB, hIB⟩ := Filter.mem_prod_iff.mp hW
  have hLip_B : ∀ t ∈ I, LipschitzOnWith K (fun w ↦ V (t, w)) B := fun t ht w₁ hw₁ w₂ hw₂ ↦ by
    have h := hLip (x := (t, w₁)) (y := (t, w₂)) (hIB ⟨ht, hw₁⟩) (hIB ⟨ht, hw₂⟩)
    simpa only [Prod.edist_eq, edist_self, zero_max] using h
  have hev_t₀ : {t | t ∈ I ∧ x t ∈ B ∧ y t ∈ B} ∈ 𝓝[Icc a b] t₀ :=
    Filter.inter_mem (nhdsWithin_le_nhds hI)
      (Filter.inter_mem ((hx_cont t₀ ht₀_Icc).eventually hB)
        ((hy_cont t₀ ht₀_Icc).eventually (heq_t₀.symm ▸ hB)))
  obtain ⟨r, hr, hnear⟩ := Metric.mem_nhdsWithin_iff.mp hev_t₀
  let δ : ℝ := min (r / 2) (b - t₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (sub_pos.2 ht₀_lt_b)
  have hδ_le_b : t₀ + δ ≤ b := by have hle : δ ≤ b - t₀ := min_le_right _ _; linarith
  have hsub_Icc : Icc t₀ (t₀ + δ) ⊆ Icc a b :=
    fun t ht ↦ ⟨ht₀_ge.trans ht.1, ht.2.trans hδ_le_b⟩
  have hsub_Ico : Ico t₀ (t₀ + δ) ⊆ Ico a b :=
    fun t ht ↦ ⟨ht₀_ge.trans ht.1, lt_of_lt_of_le ht.2 hδ_le_b⟩
  have hnear_seg : ∀ t ∈ Ico t₀ (t₀ + δ), t ∈ I ∧ x t ∈ B ∧ y t ∈ B := fun t ht ↦
    hnear ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
              have hlt : δ ≤ r / 2 := min_le_left _ _
              linarith [ht.2], hsub_Icc ⟨ht.1, ht.2.le⟩⟩
  have heq_seg : EqOn y x (Icc t₀ (t₀ + δ)) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun t w ↦ V (t, w)) (s := fun _ ↦ B) (K := K)
      (fun t ht ↦ hLip_B t (hnear_seg t ht).1) (hy_cont.mono hsub_Icc)
      (fun t ht ↦ hy_deriv t (hsub_Ico ht)) (fun t ht ↦ (hnear_seg t ht).2.2)
      (hx_cont.mono hsub_Icc) (fun t ht ↦ hx_deriv t (hsub_Ico ht))
      (fun t ht ↦ (hnear_seg t ht).2.1) heq_t₀
  obtain ⟨t₁, ht₁_D, ht₁_lt⟩ := exists_lt_of_csInf_lt hD_ne (lt_add_of_pos_right t₀ hδ_pos)
  exact ht₁_D.2 (heq_seg ⟨csInf_le hD_bdd ht₁_D, ht₁_lt.le⟩)

/-- **Periodic $C^2$ gluing of an ODE solution over one period.** Given a curve
$x : \mathbb{R} \to E$ continuous on $[0, T]$ ($T > 0$) with $x(T) = x(0)$, staying in an open set
$U \subseteq E$, and solving $\dot{x}^+(t) = V(t, x(t))$ on $[0, T)$ for a $T$-periodic $C^2$
vector field $V$ on $\mathbb{R} \times U$, there exists a global $T$-periodic $C^2$ solution
$y : \mathbb{R} \to E$ agreeing with $x$ on $[0, T]$ and solving $\dot{y}(t) = V(t, y(t))$ at every
$t \in \mathbb{R}$. -/
theorem exists_periodic_c2_of_hasDerivWithinAt_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : Set E} {T : ℝ} (hT : 0 < T)
    {V : ℝ × E → E} (hV : ContDiffOn ℝ 2 V (univ ×ˢ U))
    (hV_per : ∀ w ∈ U, Function.Periodic (fun t ↦ V (t, w)) T)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Icc 0 T)) (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ U)
    (hx_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (V (t, x t)) (Ici t) t)
    (hx_end : x T = x 0) :
    ∃ y : ℝ → E, ContDiff ℝ 2 y ∧ Function.Periodic y T ∧ EqOn y x (Icc 0 T) ∧
      (∀ t, y t ∈ U) ∧ ∀ t, HasDerivAt y (V (t, y t)) t := by
  obtain ⟨y, hy_cont, hy_per_app, hy_eq⟩ :=
    TauCeti.exists_continuous_add_eq_apply_eqOn hT (Homeomorph.refl E) hx_cont hx_end
  have hy_per : Function.Periodic y T := fun t ↦ by simpa using hy_per_app t
  have hshift : ∀ t : ℝ, y (t - ⌊t / T⌋ * T) = y t ∧
      t - ⌊t / T⌋ * T ∈ Ico 0 T ∧ t < ⌊t / T⌋ * T + T := fun t ↦ by
    have hk_le : (⌊t / T⌋ : ℝ) * T ≤ t := (le_div_iff₀ hT).1 (Int.floor_le (t / T))
    have hk_lt : t < (⌊t / T⌋ : ℝ) * T + T := by
      have h1 := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (t / T))
      linarith
    exact ⟨by simpa [zsmul_eq_mul] using (hy_per.sub_zsmul_eq (x := t) ⌊t / T⌋),
      ⟨sub_nonneg.2 hk_le, sub_lt_iff_lt_add'.2 hk_lt⟩, hk_lt⟩
  have hy_mem : ∀ t, y t ∈ U := fun t ↦ by
    obtain ⟨heq_t, hs_Ico, -⟩ := hshift t
    rw [← heq_t, hy_eq ⟨hs_Ico.1, hs_Ico.2.le⟩]
    exact hx_mem _ ⟨hs_Ico.1, hs_Ico.2.le⟩
  have hy_rderiv : ∀ t, HasDerivWithinAt y (V (t, y t)) (Ici t) t := fun t ↦ by
    let k : ℤ := ⌊t / T⌋
    let s : ℝ := t - (k : ℝ) * T
    obtain ⟨heq_t, hs_Ico, ht_lt⟩ := hshift t
    have htrans : HasDerivWithinAt (fun τ ↦ x (τ - (k : ℝ) * T)) (V (s, x s)) (Ici t) t := by
      simpa [Function.comp_def] using (hx_deriv s hs_Ico).scomp t
        ((hasDerivAt_id t).sub_const ((k : ℝ) * T)).hasDerivWithinAt
        (fun τ hτ ↦ sub_le_sub_right hτ _)
    have hev_eq : y =ᶠ[𝓝[≥] t] fun τ ↦ x (τ - (k : ℝ) * T) := by
      filter_upwards [Ico_mem_nhdsGE ht_lt] with τ hτ
      have hτ_Icc : τ - (k : ℝ) * T ∈ Icc 0 T :=
        ⟨hs_Ico.1.trans (sub_le_sub_right hτ.1 _), (sub_lt_iff_lt_add'.2 hτ.2).le⟩
      have hper_τ : y (τ - (k : ℝ) * T) = y τ := by
        simpa [zsmul_eq_mul] using (hy_per.sub_zsmul_eq (x := τ) k)
      exact hper_τ.symm.trans (hy_eq hτ_Icc)
    have hyt_eq_xs : y t = x s := heq_t.symm.trans (hy_eq ⟨hs_Ico.1, hs_Ico.2.le⟩)
    have hd_y := htrans.congr_of_eventuallyEq hev_eq hyt_eq_xs
    have hV_eq : V (s, x s) = V (t, y t) := by
      rw [← hyt_eq_xs]
      simpa [s, zsmul_eq_mul] using ((hV_per (y t) (hy_mem t)).sub_zsmul_eq (x := t) k)
    rwa [hV_eq] at hd_y
  have hVy_cont : Continuous fun t ↦ V (t, y t) :=
    hV.continuousOn.comp_continuous (continuous_id.prodMk hy_cont) (fun t ↦ ⟨trivial, hy_mem t⟩)
  have hy_deriv : ∀ t, HasDerivAt y (V (t, y t)) t := fun t ↦
    ((hVy_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (y 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ eq_add_of_sub_eq'
        (intervalIntegral.integral_eq_sub_of_hasDeriv_right hy_cont.continuousOn
          (fun σ _ ↦ (hy_rderiv σ).Ioi_of_Ici) (hVy_cont.intervalIntegrable 0 τ)).symm)
  have hy_c1 : ContDiff ℝ 1 y := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hy_deriv t).differentiableAt, by simp,
      (funext fun t ↦ (hy_deriv t).deriv) ▸ contDiff_zero.2 hVy_cont⟩
  have hy_c2 : ContDiff ℝ 2 y := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hy_deriv t).differentiableAt, by simp, ?_⟩
    rw [funext fun t ↦ (hy_deriv t).deriv]
    exact (hV.of_le (by norm_num)).comp_contDiff (contDiff_id.prodMk hy_c1)
      (fun t ↦ ⟨trivial, hy_mem t⟩)
  exact ⟨y, hy_c2, hy_per, hy_eq, hy_mem, hy_deriv⟩

end GlobalInUUniquenessAndPeriodicGluing

end SymmetrizedFieldAndUniqueness

end PaperLib.Dynamics
