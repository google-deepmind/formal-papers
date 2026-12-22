module

public import PaperLib.Analysis.PDE.DirichletInhomogeneousHeat
public import PaperLib.Analysis.PDE.PerturbedDirichletHeat

import PaperLib.Analysis.PDE.PerturbedDirichletSpectrum
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Perturbed Dirichlet Heat Evolution: Existence, Smoothing, and Backward Uniqueness

Spectral Fourier-series existence, instantaneous $C^1((0, \infty); W_0^{1,2}(\Omega))$
regularization, gradient decay bounds, and backward uniqueness for symmetric relatively
form-bounded perturbed Dirichlet heat evolutions $\partial_t u - \Delta u = P u$ on bounded open
domains $\Omega \subseteq E$ under standard Lean axioms.

## Main declarations

* `MeasureTheory.exists_isPerturbedDirichletHeat`: global existence of a perturbed Dirichlet heat
  evolution on any bounded open set $\Omega$ for any $u_0 \in L^2(\Omega)$.
* `MeasureTheory.isPerturbedDirichletHeatOn_smoothing_and_bounds`: instantaneous
  $C^1((0, T]; W^{1,2}_0(\Omega))$ smoothing, pointwise weak PDE, forward energy bound, gradient
  decay bound, and backward uniqueness for any `IsPerturbedDirichletHeatOn Ω P T u`.
* `MeasureTheory.exists_hasDerivAt_dirichletHeatLift_of_isPerturbedDirichletHeat`: global
  $C^1((0, \infty); W^{1,2}_0(\Omega))$ smoothing on `(0, ∞)`.
* `MeasureTheory.norm_gradient_sq_le_of_isPerturbedDirichletHeatOn`: gradient decay estimate on
  `(0, T]`.
* `MeasureTheory.eq_zero_of_isPerturbedDirichletHeatOn_terminal_zero`: backward uniqueness from
  `u T = 0`.

## References

* Can Zhang, *Quantitative unique continuation for the heat equation with Coulomb potentials*,
  arXiv:1707.07744 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter InnerProductSpace Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Spectral existence, `C^1((0, ∞); W^{1,2}_0)` smoothing, and backward uniqueness -/

section SpectralAndSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isFiniteMeasure_restrict_Ioo_local (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma continuous_memLp_Ioo {F : Type*} [NormedAddCommGroup F] (a b : ℝ) {g : ℝ → F}
    (hg : Continuous g) : MemLp g 2 (volume.restrict (Ioo a b)) :=
  hg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2

private def w1p0GradientL (Ω : Opens E) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp E 2 (volume.restrict (Ω : Set E)) :=
  (TauCeti.W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).comp
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL

private lemma w1p0GradientL_apply (Ω : Opens E) (w : TauCeti.W1p0 volume Ω 2) :
    w1p0GradientL Ω w = TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) := by
  simp [w1p0GradientL]

private def specU {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : Type*}
    (b : HilbertBasis s ℝ H) (κ : s → ℝ) (F : Finset s) (c : s → ℝ) (t : ℝ) : H :=
  ∑ g ∈ F, (Real.exp (-κ g * t) * c g) • b g

private def specUV {Ω : Opens E} {s : Type*} (κ : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2)
    (F : Finset s) (c : s → ℝ) (t : ℝ) : TauCeti.W1p0 volume Ω 2 :=
  ∑ g ∈ F, (Real.exp (-κ g * t) * c g) • w g

private def specUV' {Ω : Opens E} {s : Type*} (κ : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2)
    (F : Finset s) (c : s → ℝ) (t : ℝ) : TauCeti.W1p0 volume Ω 2 :=
  ∑ g ∈ F, (-κ g * Real.exp (-κ g * t) * c g) • w g

private lemma hasDerivAt_specUV {Ω : Opens E} {s : Type*} (κ : s → ℝ)
    (w : s → TauCeti.W1p0 volume Ω 2) (F : Finset s) (c : s → ℝ) (t : ℝ) :
    HasDerivAt (specUV κ w F c) (specUV' κ w F c t) t :=
  HasDerivAt.fun_sum fun g _ ↦
    ((((((hasDerivAt_id' t).const_mul (-κ g)).congr_deriv (mul_one _)).exp).mul_const
      (c g)).congr_deriv (by ring)).smul_const (w g)

private lemma specUV_weak_pde {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (κ : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (hval : ∀ g, TauCeti.W1p0.valueL (w g) = b g)
    (heig : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ -
        ⟪P (w g), TauCeti.W1p0.valueL v⟫_ℝ = κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ)
    (F : Finset s) (c : s → ℝ) (t : ℝ) (v : TauCeti.W1p0 volume Ω 2) :
    ⟪TauCeti.W1p0.valueL (specUV' κ w F c t), TauCeti.W1p0.valueL v⟫_ℝ +
      ⟪TauCeti.W1p.gradient (specUV κ w F c t : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
      ⟪P (specUV κ w F c t), TauCeti.W1p0.valueL v⟫_ℝ := by
  have h1 : TauCeti.W1p0.valueL (specUV' κ w F c t) =
      ∑ g ∈ F, (-κ g * Real.exp (-κ g * t) * c g) • b g := by
    simp only [specUV', map_sum, map_smul, hval]
  have h2 : w1p0GradientL Ω (specUV κ w F c t) =
      ∑ g ∈ F, (Real.exp (-κ g * t) * c g) • w1p0GradientL Ω (w g) := by
    simp only [specUV, map_sum, map_smul]
  have h3 : P (specUV κ w F c t) = ∑ g ∈ F, (Real.exp (-κ g * t) * c g) • P (w g) := by
    simp only [specUV, map_sum, map_smul]
  rw [h1, ← w1p0GradientL_apply, h2, h3, sum_inner, sum_inner, sum_inner,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, w1p0GradientL_apply]
  have hg := congrArg (fun z ↦ Real.exp (-κ g * t) * c g * z) (heig g v)
  simp only [mul_sub] at hg
  linarith [hg, show Real.exp (-κ g * t) * c g * (κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ) =
    -((-κ g * Real.exp (-κ g * t) * c g) * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ) by ring]

private lemma spec_exp_sum_le {s : Type*} (κ lam : s → ℝ) {C₀ : ℝ}
    (hκ : ∀ g, κ g = lam g - C₀) (F : Finset s) (c f : s → ℝ) (t B : ℝ)
    (hf : ∀ g ∈ F, f g * Real.exp (-2 * lam g * t) ≤ B) :
    ∑ g ∈ F, f g * (Real.exp (-κ g * t) * c g) ^ 2 ≤
      B * Real.exp (2 * C₀ * t) * ∑ g ∈ F, c g ^ 2 := by
  have hexp : ∀ g, (Real.exp (-κ g * t)) ^ 2 =
      Real.exp (2 * C₀ * t) * Real.exp (-2 * lam g * t) := fun g ↦ by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; rw [hκ g]; ring
  calc ∑ g ∈ F, f g * (Real.exp (-κ g * t) * c g) ^ 2
      = ∑ g ∈ F, Real.exp (2 * C₀ * t) * (f g * Real.exp (-2 * lam g * t)) * c g ^ 2 := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [mul_pow, hexp g]; ring
    _ ≤ ∑ g ∈ F, Real.exp (2 * C₀ * t) * B * c g ^ 2 := by
        refine Finset.sum_le_sum fun g hg ↦ ?_; have := hf g hg; gcongr
    _ = B * Real.exp (2 * C₀ * t) * ∑ g ∈ F, c g ^ 2 := by rw [← Finset.mul_sum]; ring

private lemma specU_norm_sq_le {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    {κ lam : s → ℝ} (hlam : ∀ g, 0 ≤ lam g) {C₀ : ℝ} (hκ : ∀ g, κ g = lam g - C₀)
    (F : Finset s) (c : s → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖specU b κ F c t‖ ^ 2 ≤ Real.exp (2 * C₀ * t) * ∑ g ∈ F, c g ^ 2 := by
  rw [specU, orthonormal_finset_sum_norm_sq b F]
  simpa only [one_mul] using spec_exp_sum_le κ lam hκ F c (fun _ ↦ 1) t 1 fun g _ ↦ by
    simpa only [one_mul] using Real.exp_le_one_iff.mpr (by nlinarith [hlam g, ht])

private lemma specUV_norm_sq_le {Ω : Opens E} {s : Type*}
    {κ lam : s → ℝ} (hlam : ∀ g, 0 ≤ lam g) {θ C₀ : ℝ} (hθ : θ < 1)
    (hκ : ∀ g, κ g = lam g - C₀) (w : s → TauCeti.W1p0 volume Ω 2)
    (hUV_bd : ∀ (F : Finset s) (d : s → ℝ),
      ‖∑ g ∈ F, d g • w g‖ ^ 2 ≤ (min (1 - θ) 1)⁻¹ * ∑ g ∈ F, (lam g + 1) * d g ^ 2)
    (F : Finset s) (c : s → ℝ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    ‖specUV κ w F c t‖ ^ 2 ≤
      (min (1 - θ) 1)⁻¹ * (t₀⁻¹ + 1) * Real.exp (2 * C₀ * t) * ∑ g ∈ F, c g ^ 2 := by
  have hγ : 0 ≤ (min (1 - θ) 1)⁻¹ := (inv_pos.mpr (lt_min (sub_pos.mpr hθ) one_pos)).le
  have hsum := spec_exp_sum_le κ lam hκ F c (fun g ↦ lam g + 1) t (t₀⁻¹ + 1) fun g _ ↦ by
    have h1 := pow_mul_exp_neg_le 1 (hlam g) ht₀ ht
    rw [pow_one, Nat.cast_one] at h1
    have h0 : Real.exp (-2 * lam g * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hlam g, ht₀, ht])
    linarith [h1, h0, inv_nonneg.mpr ht₀.le, show (1 : ℝ) / (2 * t₀) = (1 / 2) * t₀⁻¹ by ring]
  refine (hUV_bd F _).trans ((mul_le_mul_of_nonneg_left hsum hγ).trans_eq (by ring))

private lemma specUV_grad_norm_sq_le {Ω : Opens E} {s : Type*}
    {κ lam : s → ℝ} (hlam : ∀ g, 0 ≤ lam g) {θ C₀ : ℝ}
    (hκ : ∀ g, κ g = lam g - C₀) (w : s → TauCeti.W1p0 volume Ω 2)
    (hgrad_bd : ∀ (F : Finset s) (d : s → ℝ),
      (1 - θ) * ‖TauCeti.W1p.gradient ((∑ g ∈ F, d g • w g : TauCeti.W1p0 volume Ω 2) :
        TauCeti.W1p volume Ω 2)‖ ^ 2 ≤ ∑ g ∈ F, lam g * d g ^ 2)
    (F : Finset s) (c : s → ℝ) {t : ℝ} (ht : 0 < t) :
    (1 - θ) * ‖TauCeti.W1p.gradient (specUV κ w F c t : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      (1 + t⁻¹) * Real.exp (2 * C₀ * t) * ∑ g ∈ F, c g ^ 2 := by
  refine (hgrad_bd F _).trans (spec_exp_sum_le κ lam hκ F c lam t (1 + t⁻¹) fun g _ ↦ ?_)
  have h1 := pow_mul_exp_neg_le 1 (hlam g) ht le_rfl
  rw [pow_one, Nat.cast_one] at h1
  linarith [inv_nonneg.mpr ht.le, show (1 : ℝ) / (2 * t) = (1 / 2) * t⁻¹ by ring]

private lemma specUV'_norm_sq_le {Ω : Opens E} {s : Type*}
    {κ lam : s → ℝ} (hlam : ∀ g, 0 ≤ lam g) {θ C₀ : ℝ} (hθ : θ < 1)
    (hκ : ∀ g, κ g = lam g - C₀) (w : s → TauCeti.W1p0 volume Ω 2)
    (hUV_bd : ∀ (F : Finset s) (d : s → ℝ),
      ‖∑ g ∈ F, d g • w g‖ ^ 2 ≤ (min (1 - θ) 1)⁻¹ * ∑ g ∈ F, (lam g + 1) * d g ^ 2)
    (F : Finset s) (c : s → ℝ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    ‖specUV' κ w F c t‖ ^ 2 ≤
      (min (1 - θ) 1)⁻¹ * (2 * ((27 / 8 : ℝ) * (t₀ ^ 3)⁻¹ + (t₀ ^ 2)⁻¹ +
        C₀ ^ 2 * t₀⁻¹ + C₀ ^ 2)) * Real.exp (2 * C₀ * t) * ∑ g ∈ F, c g ^ 2 := by
  have hγ : 0 ≤ (min (1 - θ) 1)⁻¹ := (inv_pos.mpr (lt_min (sub_pos.mpr hθ) one_pos)).le
  have hsum := spec_exp_sum_le κ lam hκ F c (fun g ↦ (lam g + 1) * (-κ g) ^ 2) t
    (2 * ((27 / 8 : ℝ) * (t₀ ^ 3)⁻¹ + (t₀ ^ 2)⁻¹ + C₀ ^ 2 * t₀⁻¹ + C₀ ^ 2)) fun g _ ↦ by
      have hκ_sq : (-κ g) ^ 2 ≤ 2 * lam g ^ 2 + 2 * C₀ ^ 2 := by
        rw [hκ g]; nlinarith [sq_nonneg (lam g + C₀)]
      have hmul : (lam g + 1) * (-κ g) ^ 2 ≤
          2 * (lam g ^ 3 + lam g ^ 2 + C₀ ^ 2 * lam g + C₀ ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hκ_sq (by linarith [hlam g] : 0 ≤ lam g + 1)]
      have hl1 : lam g * Real.exp (-2 * lam g * t) ≤ t₀⁻¹ := by
        have h := pow_mul_exp_neg_le 1 (hlam g) ht₀ ht
        rw [pow_one, Nat.cast_one] at h
        linarith [inv_nonneg.mpr ht₀.le, show (1 : ℝ) / (2 * t₀) = (1 / 2) * t₀⁻¹ by ring]
      have hl2 : lam g ^ 2 * Real.exp (-2 * lam g * t) ≤ (t₀ ^ 2)⁻¹ := by
        simpa only [Nat.cast_ofNat, div_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0), one_div,
          inv_pow] using pow_mul_exp_neg_le 2 (hlam g) ht₀ ht
      have hl3 : lam g ^ 3 * Real.exp (-2 * lam g * t) ≤ (27 / 8 : ℝ) * (t₀ ^ 3)⁻¹ := by
        simpa only [Nat.cast_ofNat, show (3 / (2 * t₀) : ℝ) ^ 3 = (27 / 8 : ℝ) * (t₀ ^ 3)⁻¹ by
          ring] using pow_mul_exp_neg_le 3 (hlam g) ht₀ ht
      have h0 : Real.exp (-2 * lam g * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hlam g, ht₀, ht])
      nlinarith [mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-2 * lam g * t)).le, sq_nonneg C₀]
  have hrew : ∑ g ∈ F, (lam g + 1) * (-κ g * Real.exp (-κ g * t) * c g) ^ 2 =
      ∑ g ∈ F, (lam g + 1) * (-κ g) ^ 2 * (Real.exp (-κ g * t) * c g) ^ 2 :=
    Finset.sum_congr rfl fun g _ ↦ by ring
  refine (hUV_bd F _).trans ?_
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left hsum hγ).trans_eq (by ring)

private lemma specUV_integral_norm_sq_le {Ω : Opens E} {s : Type*}
    {κ lam : s → ℝ} (hlam : ∀ g, 0 ≤ lam g) {θ C₀ : ℝ} (hθ : θ < 1)
    (hκ : ∀ g, κ g = lam g - C₀) (w : s → TauCeti.W1p0 volume Ω 2)
    (hUV_bd : ∀ (F : Finset s) (d : s → ℝ),
      ‖∑ g ∈ F, d g • w g‖ ^ 2 ≤ (min (1 - θ) 1)⁻¹ * ∑ g ∈ F, (lam g + 1) * d g ^ 2)
    (F : Finset s) (c : s → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Ioo 0 T, ‖specUV κ w F c t‖ ^ 2 ≤
      (min (1 - θ) 1)⁻¹ * Real.exp (2 * max C₀ 0 * T) * (1 / 2 + T) * ∑ g ∈ F, c g ^ 2 := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  have hγ : 0 ≤ (min (1 - θ) 1)⁻¹ := (inv_pos.mpr (lt_min (sub_pos.mpr hθ) one_pos)).le
  have hcont : Continuous (specUV κ w F c) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_specUV κ w F c t).continuousAt
  have hint_lhs : IntegrableOn (fun t ↦ ‖specUV κ w F c t‖ ^ 2) (Ioo 0 T) volume :=
    (hcont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let G : s → ℝ → ℝ := fun g t ↦ ((min (1 - θ) 1)⁻¹ * Real.exp (2 * max C₀ 0 * T) * c g ^ 2) *
    (lam g * Real.exp (-2 * lam g * t) + Real.exp (-2 * lam g * t))
  have hG_int : ∀ g ∈ F, Integrable (G g) (volume.restrict (Ioo 0 T)) := fun g _ ↦
    ((((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).const_mul _).continuousOn
      |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hexp : ∀ g t, (Real.exp (-κ g * t)) ^ 2 =
      Real.exp (2 * C₀ * t) * Real.exp (-2 * lam g * t) := fun g t ↦ by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; rw [hκ g]; ring
  have hpt : ∀ t ∈ Ioo 0 T, ‖specUV κ w F c t‖ ^ 2 ≤ ∑ g ∈ F, G g t := fun t ht ↦ by
    refine (hUV_bd F _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have hexp_le : Real.exp (2 * C₀ * t) ≤ Real.exp (2 * max C₀ 0 * T) :=
      Real.exp_le_exp.mpr (by nlinarith [le_max_left C₀ 0, le_max_right C₀ 0, ht.1, ht.2])
    have hnn : 0 ≤ lam g * Real.exp (-2 * lam g * t) + Real.exp (-2 * lam g * t) := by
      have := hlam g; positivity
    have hrew : (min (1 - θ) 1)⁻¹ * ((lam g + 1) * (Real.exp (-κ g * t) * c g) ^ 2) =
        ((min (1 - θ) 1)⁻¹ * Real.exp (2 * C₀ * t) * c g ^ 2) *
          (lam g * Real.exp (-2 * lam g * t) + Real.exp (-2 * lam g * t)) := by
      rw [mul_pow, hexp g t]; ring
    rw [hrew]; dsimp only [G]; gcongr
  calc ∫ t in Ioo 0 T, ‖specUV κ w F c t‖ ^ 2
      ≤ ∫ t in Ioo 0 T, ∑ g ∈ F, G g t :=
        setIntegral_mono_on hint_lhs (integrable_finsetSum F hG_int) measurableSet_Ioo hpt
    _ = ∑ g ∈ F, ∫ t in Ioo 0 T, G g t := integral_finsetSum F hG_int
    _ ≤ ∑ g ∈ F, ((min (1 - θ) 1)⁻¹ * Real.exp (2 * max C₀ 0 * T) * c g ^ 2) * (1 / 2 + T) := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        have hi1 : IntegrableOn (fun t ↦ lam g * Real.exp (-2 * lam g * t)) (Ioo 0 T) volume :=
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        have hi2 : IntegrableOn (fun t ↦ Real.exp (-2 * lam g * t)) (Ioo 0 T) volume :=
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        have hint_g : ∫ t in Ioo 0 T, (lam g * Real.exp (-2 * lam g * t) +
            Real.exp (-2 * lam g * t)) ≤ 1 / 2 + T := by
          rw [integral_add hi1 hi2]
          have h2 := setIntegral_mono_on hi2
            (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne)
            measurableSet_Ioo fun t ht ↦
              Real.exp_le_one_iff.mpr (by nlinarith [hlam g, ht.1])
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hT, sub_zero, smul_eq_mul, mul_one]
            at h2
          linarith [integral_mul_exp_neg_two_mul_le (hlam g) hT]
        dsimp only [G]; rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hint_g (by positivity)
    _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ by ring

private lemma spec_diff_finset_eq {G s : Type*} [DecidableEq s] [AddCommGroup G] [Module ℝ G]
    (F₁ F₂ : Finset s) (c f : s → ℝ) (e : s → G) :
    (∑ g ∈ F₁, (f g * c g) • e g) - (∑ g ∈ F₂, (f g * c g) • e g) =
      ∑ g ∈ F₁ ∪ F₂, (f g * ((if g ∈ F₁ then c g else 0) - if g ∈ F₂ then c g else 0)) • e g := by
  have hsub : ∀ F U : Finset s, F ⊆ U → ∀ d : s → ℝ,
      ∑ g ∈ F, (f g * d g) • e g = ∑ g ∈ U, (f g * (if g ∈ F then d g else 0)) • e g :=
    fun F U hFU d ↦ (Finset.sum_congr rfl fun g hg ↦ by simp [hg]).trans
      (Finset.sum_subset hFU fun g _ hg ↦ by simp [hg])
  rw [hsub F₁ (F₁ ∪ F₂) Finset.subset_union_left c,
    hsub F₂ (F₁ ∪ F₂) Finset.subset_union_right c, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [← sub_smul, ← mul_sub]

private lemma spec_uniformCauchySeqOn {G s : Type*} [DecidableEq s] [NormedAddCommGroup G]
    (seq : Finset s → (s → ℝ) → ℝ → G)
    (hdiff : ∀ F₁ F₂ c t, seq F₁ c t - seq F₂ c t = seq (F₁ ∪ F₂)
      (fun g ↦ (if g ∈ F₁ then c g else 0) - if g ∈ F₂ then c g else 0) t)
    (FSeq : ℕ → Finset s) (a : s → ℝ)
    (hΔa : ∀ N m n, N ≤ m → N ≤ n →
      ∑ g ∈ FSeq m ∪ FSeq n,
        ((if g ∈ FSeq m then a g else 0) - if g ∈ FSeq n then a g else 0) ^ 2 ≤
        4 * ((1 / 2 : ℝ) ^ N) ^ 2)
    (S : Set ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ F d, ∀ t ∈ S, ‖seq F d t‖ ^ 2 ≤ M * ∑ g ∈ F, d g ^ 2) :
    UniformCauchySeqOn (fun k t ↦ seq (FSeq k) a t) atTop S :=
  uniformCauchySeqOn_of_dyadic_sq_le _ S (4 * M) fun N m n hm hn t ht ↦ by
    rw [hdiff (FSeq m) (FSeq n) a t]
    exact (hbd _ _ t ht).trans ((mul_le_mul_of_nonneg_left (hΔa N m n hm hn) hM).trans_eq
      (by ring))

private lemma spec_strongDual_diff_opNorm_le {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (κ : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (hval : ∀ g, TauCeti.W1p0.valueL (w g) = b g)
    (heig : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ -
        ⟪P (w g), TauCeti.W1p0.valueL v⟫_ℝ = κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ)
    (F₁ F₂ : Finset s) (c : s → ℝ) (t : ℝ) :
    ‖(TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (TauCeti.W1p0.valueL (specUV' κ w F₁ c t)) -
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (TauCeti.W1p0.valueL (specUV' κ w F₂ c t))‖ ≤
      (‖P‖ + 1) * ‖specUV κ w F₁ c t - specUV κ w F₂ c t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_eq :
      ((TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (TauCeti.W1p0.valueL (specUV' κ w F₁ c t)) -
        (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (TauCeti.W1p0.valueL (specUV' κ w F₂ c t))) v =
        ⟪P (specUV κ w F₁ c t - specUV κ w F₂ c t), TauCeti.W1p0.valueL v⟫_ℝ -
          ⟪TauCeti.W1p.gradient ((specUV κ w F₁ c t - specUV κ w F₂ c t :
              TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by
    simp only [sub_apply, ContinuousLinearMap.gelfandDual_apply, map_sub,
      Submodule.coe_sub, inner_sub_left]
    linarith [specUV_weak_pde b κ w P hval heig F₁ c t v,
      specUV_weak_pde b κ w P hval heig F₂ c t v]
  rw [Real.norm_eq_abs, hv_eq]
  have hv_n : ‖TauCeti.W1p0.valueL v‖ ≤ ‖v‖ := by
    rw [TauCeti.W1p0.valueL_apply]
    exact (TauCeti.W1p.norm_value_le (v : TauCeti.W1p volume Ω 2)).trans_eq rfl
  have hg_n : ∀ z : TauCeti.W1p0 volume Ω 2,
      ‖TauCeti.W1p.gradient (z : TauCeti.W1p volume Ω 2)‖ ≤ ‖z‖ := fun z ↦
    (TauCeti.W1p.norm_gradient_le (z : TauCeti.W1p volume Ω 2)).trans_eq rfl
  have h1' := (abs_real_inner_le_norm (P (specUV κ w F₁ c t - specUV κ w F₂ c t))
    (TauCeti.W1p0.valueL v)).trans (mul_le_mul (P.le_opNorm _) hv_n (norm_nonneg _) (by positivity))
  have h2' := (abs_real_inner_le_norm
    (TauCeti.W1p.gradient ((specUV κ w F₁ c t - specUV κ w F₂ c t : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2)) (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2))).trans
    (mul_le_mul (hg_n _) (hg_n v) (norm_nonneg _) (norm_nonneg _))
  linarith [abs_sub
    ⟪P (specUV κ w F₁ c t - specUV κ w F₂ c t), TauCeti.W1p0.valueL v⟫_ℝ
    ⟪TauCeti.W1p.gradient ((specUV κ w F₁ c t - specUV κ w F₂ c t : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2), TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ]

private lemma spec_backward_unique {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (κ : s → ℝ) (FSeq : ℕ → Finset s) (a : s → ℝ)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (ha : ∀ g, a g = ⟪b g, u₀⟫_ℝ)
    (hFSeq_lt : ∀ k, ‖u₀ - ∑ g ∈ FSeq k, a g • b g‖ < (1 / 2 : ℝ) ^ k)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu_pt : ∀ t, 0 ≤ t → Tendsto (fun k ↦ specU b κ (FSeq k) a t) atTop (𝓝 (u t)))
    (T : ℝ) (hT : 0 < T) (huT : u T = 0) (t : ℝ) (ht : t ∈ Icc 0 T) : u t = 0 := by
  have ha_zero : ∀ g : s, a g = 0 := fun g ↦ by
    by_cases hfreq : ∀ N : ℕ, ∃ k ≥ N, g ∈ FSeq k
    · choose φ hφ_ge hφ_mem using hfreq
      have hu_T_lim : Tendsto (fun n ↦ ⟪b g, specU b κ (FSeq (φ n)) a T⟫_ℝ) atTop
          (𝓝 ⟪b g, u T⟫_ℝ) :=
        (tendsto_const_nhds (x := b g)).inner ((hu_pt T hT.le).comp
          (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun n hn ↦ le_trans hn (hφ_ge n)⟩))
      have hval_eq : ∀ n, ⟪b g, specU b κ (FSeq (φ n)) a T⟫_ℝ = Real.exp (-κ g * T) * a g :=
        fun n ↦ by
          rw [specU, inner_sum, Finset.sum_eq_single g
            (fun g' _ hne ↦ by rw [real_inner_smul_right, b.orthonormal.2 hne.symm, mul_zero])
            (fun hnot ↦ absurd (hφ_mem n) hnot),
            real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one g,
            one_pow, mul_one]
      have hexp_a : Real.exp (-κ g * T) * a g = 0 := by
        simpa only [huT, inner_zero_right] using
          (tendsto_nhds_unique (hu_T_lim.congr fun n ↦ hval_eq n) tendsto_const_nhds).symm
      exact (mul_eq_zero.mp hexp_a).resolve_left (Real.exp_pos _).ne'
    · push Not at hfreq
      obtain ⟨N, hN⟩ := hfreq
      have hle : ∀ k ≥ N, |a g| ≤ (1 / 2 : ℝ) ^ k := fun k hk ↦ by
        have h_orth : ⟪b g, u₀ - ∑ g' ∈ FSeq k, a g' • b g'⟫_ℝ = a g := by
          rw [inner_sub_right, inner_sum, Finset.sum_eq_zero (fun g' hg' ↦ by
            rw [real_inner_smul_right, b.orthonormal.2 (ne_of_mem_of_not_mem hg' (hN k hk)).symm,
              mul_zero]), sub_zero, ha g]
        rw [← h_orth]
        exact (abs_real_inner_le_norm _ _).trans (by
          rw [b.orthonormal.norm_eq_one g, one_mul]; exact (hFSeq_lt k).le)
      exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
        (Filter.eventually_atTop.2 ⟨N, hle⟩)) (abs_nonneg _))
  have hu_k_zero : ∀ k, specU b κ (FSeq k) a t = 0 := fun k ↦ by
    simp only [specU, ha_zero, mul_zero, zero_smul, Finset.sum_const_zero]
  exact tendsto_nhds_unique (hu_pt t ht.1) (tendsto_const_nhds.congr fun k ↦ (hu_k_zero k).symm)

private lemma spec_isPerturbedDirichletHeatOn {Ω : Opens E} {s : Type*} [DecidableEq s]
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (κ lam : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    {θ C₀ : ℝ} (hθ : θ < 1) (hlam : ∀ g, 0 ≤ lam g) (hκ_lam : ∀ g, κ g = lam g - C₀)
    (hval : ∀ g, TauCeti.W1p0.valueL (w g) = b g)
    (heig : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ -
        ⟪P (w g), TauCeti.W1p0.valueL v⟫_ℝ = κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ)
    (hUV_bd : ∀ (F : Finset s) (d : s → ℝ),
      ‖∑ g ∈ F, d g • w g‖ ^ 2 ≤ (min (1 - θ) 1)⁻¹ * ∑ g ∈ F, (lam g + 1) * d g ^ 2)
    (FSeq : ℕ → Finset s) (a : s → ℝ) (Δa : ℕ → ℕ → s → ℝ)
    (hΔa_eq : ∀ m n g, Δa m n g = (if g ∈ FSeq m then a g else 0) - if g ∈ FSeq n then a g else 0)
    (hΔa_norm : ∀ N m n, N ≤ m → N ≤ n →
      ∑ g ∈ FSeq m ∪ FSeq n, Δa m n g ^ 2 ≤ 4 * ((1 / 2 : ℝ) ^ N) ^ 2)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) (uV : ℝ → TauCeti.W1p0 volume Ω 2)
    {T : ℝ} (hT : 0 < T)
    (hu_unif : TendstoUniformlyOn (fun k t ↦ specU b κ (FSeq k) a t) u atTop (Icc 0 T))
    (huV_pt : ∀ t ∈ Ioi 0, Tendsto (fun k ↦ specUV κ w (FSeq k) a t) atTop (𝓝 (uV t)))
    (huV_val : ∀ t ∈ Ioi 0, TauCeti.W1p0.valueL (uV t) = u t) :
    IsPerturbedDirichletHeatOn Ω P T u := by
  refine (isPerturbedDirichletHeatOn_iff Ω P T u).2 ?_
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  let ι := TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  let uSeq := fun k t ↦ specU b κ (FSeq k) a t
  let uVSeq := fun k t ↦ specUV κ w (FSeq k) a t
  let uVDerivSeq := fun k t ↦ specUV' κ w (FSeq k) a t
  have huV_cont_k : ∀ k, Continuous (uVSeq k) := fun k ↦
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_specUV κ w (FSeq k) a τ).continuousAt
  have huV'_cont_k : ∀ k, Continuous (uVDerivSeq k) := fun k ↦
    continuous_finsetSum (FSeq k) fun _ _ ↦ by fun_prop
  have hu_cont_k : ∀ k, Continuous (uSeq k) := fun k ↦
    continuous_finsetSum (FSeq k) fun _ _ ↦ by fun_prop
  have hu_eq_val : ∀ k t, ι (uVSeq k t) = uSeq k t := fun k t ↦ by
    simp only [uVSeq, uSeq, specUV, specU, ι, map_sum, map_smul, hval]
  have hdiff_uV : ∀ m n t, uVSeq m t - uVSeq n t = specUV κ w (FSeq m ∪ FSeq n) (Δa m n) t :=
    fun m n t ↦ (spec_diff_finset_eq (FSeq m) (FSeq n) a _ w).trans
      (Finset.sum_congr rfl fun g _ ↦ by rw [hΔa_eq m n g])
  have hγ_nn : 0 ≤ (min (1 - θ) 1)⁻¹ := (inv_pos.mpr (lt_min (sub_pos.mpr hθ) one_pos)).le
  let C_uV : ℝ := 4 * ((min (1 - θ) 1)⁻¹ * Real.exp (2 * max C₀ 0 * T) * (1 / 2 + T))
  have huV_mem : ∀ k, MemLp (uVSeq k) 2 (volume.restrict (Ioo 0 T)) := fun k ↦
    continuous_memLp_Ioo 0 T (huV_cont_k k)
  have huV_int_diff : ∀ N m n, N ≤ m → N ≤ n →
      ∫ t in Ioo 0 T, ‖uVSeq m t - uVSeq n t‖ ^ 2 ≤ C_uV * ((1 / 2 : ℝ) ^ N) ^ 2 :=
    fun N m n hm hn ↦ by
      simp_rw [hdiff_uV m n]
      have h5 := specUV_integral_norm_sq_le hlam hθ hκ_lam w hUV_bd (FSeq m ∪ FSeq n) (Δa m n) hT.le
      exact h5.trans ((mul_le_mul_of_nonneg_left (hΔa_norm N m n hm hn)
        (mul_nonneg (mul_nonneg hγ_nn (Real.exp_pos _).le) (by linarith))).trans_eq
        (by dsimp only [C_uV]; ring))
  obtain ⟨W, nsW, hnsW_mono, hW_mem, _, hW_ae⟩ :=
    exists_memLp_limit_of_integral_sq_cauchy huV_mem C_uV huV_int_diff
  have huV_ae_W : uV =ᵐ[volume.restrict (Ioo 0 T)] W := by
    filter_upwards [hW_ae, ae_restrict_mem measurableSet_Ioo] with t ht_lim ht_oo
    exact tendsto_nhds_unique ((huV_pt t ht_oo.1).comp hnsW_mono.tendsto_atTop) ht_lim
  have huV_mem_lim : MemLp uV 2 (volume.restrict (Ioo 0 T)) := hW_mem.ae_eq huV_ae_W.symm
  let L := ι.gelfandDual.comp ι
  let u'Seq : ℕ → ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2) := fun k t ↦ L (uVDerivSeq k t)
  have hu'_mem : ∀ k, MemLp (u'Seq k) 2 (volume.restrict (Ioo 0 T)) := fun k ↦
    L.comp_memLp' (continuous_memLp_Ioo 0 T (huV'_cont_k k))
  obtain ⟨U'Lim, ns, hns_mono, hU'_mem, hU'_L2, hns_ae⟩ :=
    exists_memLp_limit_of_integral_sq_cauchy hu'_mem
      ((‖P‖ + 1) ^ 2 * C_uV) fun N m n hm hn ↦ by
        have h1 : IntegrableOn (fun t ↦ ‖u'Seq m t - u'Seq n t‖ ^ 2) (Ioo 0 T) volume :=
          (memLp_two_iff_integrable_sq_norm
            ((hu'_mem m).sub (hu'_mem n)).aestronglyMeasurable).mp ((hu'_mem m).sub (hu'_mem n))
        have h2 : IntegrableOn (fun t ↦ (‖P‖ + 1) ^ 2 * ‖uVSeq m t - uVSeq n t‖ ^ 2)
            (Ioo 0 T) volume :=
          ((memLp_two_iff_integrable_sq_norm
            ((huV_mem m).sub (huV_mem n)).aestronglyMeasurable).mp
            ((huV_mem m).sub (huV_mem n))).const_mul _
        have hmono := setIntegral_mono_on h1 h2 measurableSet_Ioo fun t _ ↦ by
          have h_op := spec_strongDual_diff_opNorm_le b κ w P hval heig (FSeq m) (FSeq n) a t
          dsimp only [u'Seq, L, uVSeq, ContinuousLinearMap.comp_apply]
          exact (pow_le_pow_left₀ (norm_nonneg _) h_op 2).trans_eq (mul_pow _ _ _)
        rw [integral_const_mul] at hmono
        exact hmono.trans ((mul_le_mul_of_nonneg_left (huV_int_diff N m n hm hn)
          (sq_nonneg (‖P‖ + 1))).trans_eq (by ring))
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    hu_unif.continuousOn (.of_forall fun k ↦ (hu_cont_k k).continuousOn)
  have hweak_u := hasWeakLineDerivOn_gelfandDual_of_tendstoUniformlyOn hT hU'_mem hu_eq_val
    (fun k t ↦ hasDerivAt_specUV κ w (FSeq k) a t) hu_cont_k huV'_cont_k hu_unif hu_cont hU'_L2
  have hae_lift : ∀ᵐ t ∂volume.restrict (Ioo 0 T), uV t = dirichletHeatLift Ω u t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      (dirichletHeatLift_eq_of_valueL_eq Ω (huV_val t ht.1)).symm
  have hf_mem : MemLp (fun t ↦ P (dirichletHeatLift Ω u t)) 2 (volume.restrict (Ioo 0 T)) :=
    (P.comp_memLp' huV_mem_lim).ae_eq (hae_lift.mono fun t ht ↦ by
      dsimp only [Function.comp_apply]; rw [ht])
  have hpde_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p0 volume Ω 2,
      U'Lim t v + ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪P (dirichletHeatLift Ω u t), ι v⟫_ℝ := by
    filter_upwards [hns_ae, ae_restrict_mem measurableSet_Ioo, hae_lift]
      with t ht_u' ht_oo hlift_t v
    have h1 : Tendsto (fun i ↦ ⟪ι (uVDerivSeq (ns i) t), ι v⟫_ℝ) atTop (𝓝 (U'Lim t v)) :=
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto (U'Lim t)).comp ht_u').congr fun i ↦
        by simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, u'Seq, L,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply]
    have h2 : Tendsto (fun i ↦ ⟪TauCeti.W1p.gradient (uVSeq (ns i) t : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ) atTop
        (𝓝 ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ) := by
      simpa only [Function.comp_apply, w1p0GradientL_apply] using
        (((w1p0GradientL Ω).continuous.tendsto (uV t)).comp
          ((huV_pt t ht_oo.1).comp hns_mono.tendsto_atTop)).inner (𝕜 := ℝ)
          (tendsto_const_nhds (x := TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)))
    have h3 : Tendsto (fun i ↦ ⟪P (uVSeq (ns i) t), ι v⟫_ℝ) atTop (𝓝 ⟪P (uV t), ι v⟫_ℝ) :=
      ((P.continuous.tendsto (uV t)).comp
        ((huV_pt t ht_oo.1).comp hns_mono.tendsto_atTop)).inner (𝕜 := ℝ)
        (tendsto_const_nhds (x := ι v))
    have heq := tendsto_nhds_unique (h1.add h2)
      (h3.congr fun i ↦ (specUV_weak_pde b κ w P hval heig (FSeq (ns i)) a t v).symm)
    rw [← hlift_t]; exact heq
  exact (isWeakDirichletHeatEvolution_iff Ω T _ u).2 ⟨hT, hu_cont, hf_mem, uV, U'Lim,
    huV_mem_lim, (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ huV_val t ht.1,
    hU'_mem, hweak_u, hpde_ae⟩

private lemma exists_spectral_perturbed_evolution {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsymm : ∀ v w : TauCeti.W1p0 volume Ω 2,
      ⟪P v, TauCeti.W1p0.valueL w⟫_ℝ = ⟪TauCeti.W1p0.valueL v, P w⟫_ℝ)
    {θ C₀ : ℝ} (hθ : θ < 1) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∃ (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)))
      (uV uV' : ℝ → TauCeti.W1p0 volume Ω 2),
      IsPerturbedDirichletHeat Ω P u ∧ u 0 = u₀ ∧
      (∀ t ∈ Ioi 0, TauCeti.W1p0.valueL (uV t) = u t) ∧
      ContinuousOn uV (Ioi 0) ∧ ContinuousOn uV' (Ioi 0) ∧
      (∀ t ∈ Ioi 0, HasDerivAt uV (uV' t) t) ∧
      (∀ t ∈ Ioi 0, ∀ v : TauCeti.W1p0 volume Ω 2,
        ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
          ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
          ⟪P (uV t), TauCeti.W1p0.valueL v⟫_ℝ) ∧
      (∀ t ∈ Ioi 0, ‖TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
        ((1 + t⁻¹) / (1 - θ)) * Real.exp (2 * C₀ * t) * ‖u₀‖ ^ 2) ∧
      (∀ T, 0 < T → u T = 0 → ∀ t ∈ Icc 0 T, u t = 0) := by
  classical
  obtain ⟨s, b, κ, lam, w, hlam, hκ_lam, hval, heig, hUV_bd, hgrad_bd⟩ :=
    exists_perturbed_dirichlet_eigenbasis Ω hΩ hsymm hθ hbound
  let ι := TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  let a : s → ℝ := fun g ↦ ⟪b g, u₀⟫_ℝ
  have hrepr : ∀ r > 0, ∃ F₀ : Finset s, ‖u₀ - ∑ g ∈ F₀, a g • b g‖ < r := fun r hr ↦ by
    obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 (b.hasSum_repr u₀) r hr)
    exact ⟨F₀, by simpa only [dist_comm, dist_eq_norm, b.repr_apply_apply, a] using hF₀ F₀ le_rfl⟩
  choose FSeq hFSeq_lt using fun k : ℕ ↦ hrepr ((1 / 2 : ℝ) ^ k) (by positivity)
  have hu0_approx : ∀ k, ‖u₀ - ∑ g ∈ FSeq k, a g • b g‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := fun k ↦
    pow_le_pow_left₀ (norm_nonneg _) (hFSeq_lt k).le 2
  have hpow : ∀ {N m : ℕ}, N ≤ m → ((1 / 2 : ℝ) ^ m) ^ 2 ≤ ((1 / 2 : ℝ) ^ N) ^ 2 := fun hNm ↦
    pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by positivity) (by norm_num) hNm) 2
  let Δa : ℕ → ℕ → s → ℝ := fun m n g ↦
    (if g ∈ FSeq m then a g else 0) - if g ∈ FSeq n then a g else 0
  have hΔa_norm : ∀ N m n, N ≤ m → N ≤ n →
      ∑ g ∈ FSeq m ∪ FSeq n, Δa m n g ^ 2 ≤ 4 * ((1 / 2 : ℝ) ^ N) ^ 2 := fun N m n hm hn ↦ by
    have heq : (∑ g ∈ FSeq m, a g • b g) - ∑ g ∈ FSeq n, a g • b g =
        ∑ g ∈ FSeq m ∪ FSeq n, Δa m n g • b g := by
      simpa only [one_mul] using spec_diff_finset_eq (FSeq m) (FSeq n) a (fun _ ↦ 1) (fun g ↦ b g)
    rw [← orthonormal_finset_sum_norm_sq b (FSeq m ∪ FSeq n) (Δa m n), ← heq]
    have htri : ‖(∑ g ∈ FSeq m, a g • b g) - ∑ g ∈ FSeq n, a g • b g‖ ≤
        ‖u₀ - ∑ g ∈ FSeq m, a g • b g‖ + ‖u₀ - ∑ g ∈ FSeq n, a g • b g‖ := by
      rw [show (∑ g ∈ FSeq m, a g • b g) - ∑ g ∈ FSeq n, a g • b g =
        (u₀ - ∑ g ∈ FSeq n, a g • b g) - (u₀ - ∑ g ∈ FSeq m, a g • b g) by abel]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖u₀ - ∑ g ∈ FSeq m, a g • b g‖ - ‖u₀ - ∑ g ∈ FSeq n, a g • b g‖),
      (hu0_approx m).trans (hpow hm), (hu0_approx n).trans (hpow hn)]
  let uSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun k t ↦ specU b κ (FSeq k) a t
  let uVSeq : ℕ → ℝ → TauCeti.W1p0 volume Ω 2 := fun k t ↦ specUV κ w (FSeq k) a t
  let uVDerivSeq : ℕ → ℝ → TauCeti.W1p0 volume Ω 2 := fun k t ↦ specUV' κ w (FSeq k) a t
  have hu_eq_val : ∀ k t, ι (uVSeq k t) = uSeq k t := fun k t ↦ by
    simp only [uVSeq, uSeq, specUV, specU, ι, map_sum, map_smul, hval]
  have hγ_nn : 0 ≤ (min (1 - θ) 1)⁻¹ := (inv_pos.mpr (lt_min (sub_pos.mpr hθ) one_pos)).le
  have hu_ucauchy : ∀ T, 0 < T → UniformCauchySeqOn uSeq atTop (Icc 0 T) := fun T _ ↦
    spec_uniformCauchySeqOn (specU b κ)
      (fun F₁ F₂ c t ↦ spec_diff_finset_eq F₁ F₂ c _ (fun g ↦ b g))
      FSeq a hΔa_norm (Icc 0 T) (Real.exp_pos (2 * C₀ * T)).le fun F d t ht ↦
        (specU_norm_sq_le b hlam hκ_lam F d ht.1).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hC₀, ht.2]))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have h1θ : 0 ≤ 1 - θ := (sub_pos.mpr hθ).le
  have huV_ucauchy : ∀ t₀ T, 0 < t₀ → t₀ ≤ T →
      UniformCauchySeqOn uVSeq atTop (Icc t₀ T) := fun t₀ T ht₀ _ ↦
    spec_uniformCauchySeqOn (specUV κ w)
      (fun F₁ F₂ c t ↦ spec_diff_finset_eq F₁ F₂ c _ w) FSeq a hΔa_norm (Icc t₀ T)
      (M := (min (1 - θ) 1)⁻¹ * (t₀⁻¹ + 1) * Real.exp (2 * C₀ * T))
      (mul_nonneg (mul_nonneg hγ_nn (by positivity)) (Real.exp_pos _).le) fun F d t ht ↦
        (specUV_norm_sq_le hlam hθ hκ_lam w hUV_bd F d ht₀ ht.1).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [hC₀, ht.2])) (mul_nonneg hγ_nn (by positivity)))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have huV'_ucauchy : ∀ t₀ T, 0 < t₀ → t₀ ≤ T →
      UniformCauchySeqOn uVDerivSeq atTop (Icc t₀ T) := fun t₀ T ht₀ _ ↦
    spec_uniformCauchySeqOn (specUV' κ w)
      (fun F₁ F₂ c t ↦ spec_diff_finset_eq F₁ F₂ c _ w) FSeq a hΔa_norm (Icc t₀ T)
      (M := (min (1 - θ) 1)⁻¹ * (2 * ((27 / 8 : ℝ) * (t₀ ^ 3)⁻¹ + (t₀ ^ 2)⁻¹ +
        C₀ ^ 2 * t₀⁻¹ + C₀ ^ 2)) * Real.exp (2 * C₀ * T))
      (mul_nonneg (mul_nonneg hγ_nn (by positivity)) (Real.exp_pos _).le) fun F d t ht ↦
        (specUV'_norm_sq_le hlam hθ hκ_lam w hUV_bd F d ht₀ ht.1).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [hC₀, ht.2])) (mul_nonneg hγ_nn (by positivity)))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun t ↦ limUnder atTop (fun k ↦ uSeq k t)
  let uV : ℝ → TauCeti.W1p0 volume Ω 2 := fun t ↦ limUnder atTop (fun k ↦ uVSeq k t)
  let uV' : ℝ → TauCeti.W1p0 volume Ω 2 := fun t ↦ limUnder atTop (fun k ↦ uVDerivSeq k t)
  have hu_pt : ∀ t, 0 ≤ t → Tendsto (fun k ↦ uSeq k t) atTop (𝓝 (u t)) := fun t ht ↦
    ((hu_ucauchy (max t 1) (by positivity)).cauchySeq ⟨ht, le_max_left t 1⟩).tendsto_limUnder
  have hu_unif : ∀ T, 0 < T → TendstoUniformlyOn uSeq u atTop (Icc 0 T) := fun T hT ↦
    (hu_ucauchy T hT).tendstoUniformlyOn_of_tendsto fun t ht ↦ hu_pt t ht.1
  have huV_pt : ∀ t ∈ Ioi 0, Tendsto (fun k ↦ uVSeq k t) atTop (𝓝 (uV t)) := fun t ht ↦
    ((huV_ucauchy t t ht le_rfl).cauchySeq ⟨le_rfl, le_rfl⟩).tendsto_limUnder
  have huV'_pt : ∀ t ∈ Ioi 0, Tendsto (fun k ↦ uVDerivSeq k t) atTop (𝓝 (uV' t)) := fun t ht ↦
    ((huV'_ucauchy t t ht le_rfl).cauchySeq ⟨le_rfl, le_rfl⟩).tendsto_limUnder
  have huV_unif : ∀ t₀ T, 0 < t₀ → t₀ ≤ T → TendstoUniformlyOn uVSeq uV atTop (Icc t₀ T) :=
    fun t₀ T ht₀ hle ↦ (huV_ucauchy t₀ T ht₀ hle).tendstoUniformlyOn_of_tendsto fun t ht ↦
      huV_pt t (ht₀.trans_le ht.1)
  have huV'_unif : ∀ t₀ T, 0 < t₀ → t₀ ≤ T → TendstoUniformlyOn uVDerivSeq uV' atTop (Icc t₀ T) :=
    fun t₀ T ht₀ hle ↦ (huV'_ucauchy t₀ T ht₀ hle).tendstoUniformlyOn_of_tendsto fun t ht ↦
      huV'_pt t (ht₀.trans_le ht.1)
  have hu0 : u 0 = u₀ := by
    refine tendsto_nhds_unique (hu_pt 0 le_rfl) (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_pow_half_sq_mul_lt 1 hε; rw [one_mul] at hN
    refine Filter.eventually_atTop.2 ⟨N, fun k hk ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    rw [dist_comm, dist_eq_norm, show uSeq k 0 = ∑ g ∈ FSeq k, a g • b g by simp [uSeq, specU]]
    exact (hu0_approx k).trans_lt ((hpow hk).trans_lt hN)
  have huV_val : ∀ t ∈ Ioi 0, ι (uV t) = u t := fun t ht ↦
    tendsto_nhds_unique (((ι.continuous.tendsto (uV t)).comp (huV_pt t ht)).congr
      fun k ↦ hu_eq_val k t) (hu_pt t ht.le)
  have huV_cont_k : ∀ k, Continuous (uVSeq k) := fun k ↦
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_specUV κ w (FSeq k) a τ).continuousAt
  have huV'_cont_k : ∀ k, Continuous (uVDerivSeq k) := fun k ↦
    continuous_finsetSum (FSeq k) fun _ _ ↦ by fun_prop
  have huV_cont : ContinuousOn uV (Ioi 0) :=
    continuousOn_Ioi_of_tendstoUniformlyOn huV_cont_k huV_unif
  have huV'_cont : ContinuousOn uV' (Ioi 0) :=
    continuousOn_Ioi_of_tendstoUniformlyOn huV'_cont_k huV'_unif
  have huV_deriv : ∀ t ∈ Ioi 0, HasDerivAt uV (uV' t) t := fun t ht ↦ by
    have ht0 : 0 < t / 2 := by linarith [ht.out]
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
      ((huV'_unif (t / 2) (t + 1) ht0 (by linarith [ht.out])).mono Ioo_subset_Icc_self)
      (.of_forall fun k τ _ ↦ hasDerivAt_specUV κ w (FSeq k) a τ)
      (fun τ hτ ↦ huV_pt τ (ht0.trans hτ.1)) ⟨by linarith [ht.out], by linarith [ht.out]⟩
  have hpde_pt : ∀ t ∈ Ioi 0, ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪ι (uV' t), ι v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ = ⟪P (uV t), ι v⟫_ℝ :=
    fun t ht v ↦ by
      have h1 : Tendsto (fun k ↦ ⟪ι (uVDerivSeq k t), ι v⟫_ℝ) atTop (𝓝 ⟪ι (uV' t), ι v⟫_ℝ) :=
        ((ι.continuous.tendsto (uV' t)).comp (huV'_pt t ht)).inner (𝕜 := ℝ)
          (tendsto_const_nhds (x := ι v))
      have h2 : Tendsto (fun k ↦ ⟪TauCeti.W1p.gradient (uVSeq k t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ) atTop
          (𝓝 ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ) := by
        simpa only [Function.comp_apply, w1p0GradientL_apply] using
          (((w1p0GradientL Ω).continuous.tendsto (uV t)).comp (huV_pt t ht)).inner (𝕜 := ℝ)
            (tendsto_const_nhds (x := TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)))
      have h3 : Tendsto (fun k ↦ ⟪P (uVSeq k t), ι v⟫_ℝ) atTop (𝓝 ⟪P (uV t), ι v⟫_ℝ) :=
        ((P.continuous.tendsto (uV t)).comp (huV_pt t ht)).inner (𝕜 := ℝ)
          (tendsto_const_nhds (x := ι v))
      simpa only [w1p0GradientL_apply] using tendsto_nhds_unique (h1.add h2)
        (h3.congr fun k ↦ (specUV_weak_pde b κ w P hval heig (FSeq k) a t v).symm)
  have hgrad_dec : ∀ t ∈ Ioi 0,
      ‖TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
        ((1 + t⁻¹) / (1 - θ)) * Real.exp (2 * C₀ * t) * ‖u₀‖ ^ 2 := fun t ht ↦ by
    have hlim : Tendsto (fun k ↦ (1 - θ) * ‖w1p0GradientL Ω (uVSeq k t)‖ ^ 2) atTop
        (𝓝 ((1 - θ) * ‖w1p0GradientL Ω (uV t)‖ ^ 2)) :=
      tendsto_const_nhds.mul ((((w1p0GradientL Ω).continuous.tendsto (uV t)).comp
        (huV_pt t ht)).norm.pow 2)
    have hle_k : ∀ k, (1 - θ) * ‖w1p0GradientL Ω (uVSeq k t)‖ ^ 2 ≤
        (1 + t⁻¹) * Real.exp (2 * C₀ * t) * ‖u₀‖ ^ 2 := fun k ↦ by
      rw [w1p0GradientL_apply]
      have hsum_le : ∑ g ∈ FSeq k, a g ^ 2 ≤ ‖u₀‖ ^ 2 := by
        rw [← orthonormal_finset_sum_norm_sq b (FSeq k) a]
        have hsub : ‖u₀ - ∑ g ∈ FSeq k, a g • b g‖ ^ 2 = ‖u₀‖ ^ 2 - ∑ g ∈ FSeq k, a g ^ 2 := by
          rw [norm_sub_sq_real, orthonormal_finset_sum_norm_sq b (FSeq k) a, inner_sum]
          have h2 : ∑ g ∈ FSeq k, ⟪u₀, a g • b g⟫_ℝ = ∑ g ∈ FSeq k, a g ^ 2 :=
            Finset.sum_congr rfl fun g _ ↦ by
              rw [real_inner_smul_right, real_inner_comm (b g) u₀]; dsimp only [a]; ring
          rw [h2]; ring
        linarith [sq_nonneg ‖u₀ - ∑ g ∈ FSeq k, a g • b g‖,
          orthonormal_finset_sum_norm_sq b (FSeq k) a]
      exact (specUV_grad_norm_sq_le hlam hκ_lam w hgrad_bd (FSeq k) a ht).trans
        (mul_le_mul_of_nonneg_left hsum_le (by have := ht.out; positivity))
    have hres := le_of_tendsto hlim (.of_forall hle_k)
    rw [w1p0GradientL_apply] at hres
    rw [mul_assoc, mul_assoc, div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hθ)]
    simpa only [mul_assoc] using hres
  have hpert : IsPerturbedDirichletHeat Ω P u :=
    (isPerturbedDirichletHeat_iff Ω P u).2 fun T hT ↦
      spec_isPerturbedDirichletHeatOn b κ lam w P hθ hlam hκ_lam hval heig hUV_bd
        FSeq a Δa (fun _ _ _ ↦ rfl) hΔa_norm u uV hT (hu_unif T hT) huV_pt huV_val
  exact ⟨u, uV, uV', hpert, hu0, huV_val, huV_cont, huV'_cont, huV_deriv, hpde_pt, hgrad_dec,
    spec_backward_unique b κ FSeq a (fun _ ↦ rfl) hFSeq_lt hu_pt⟩

/-- **Global spectral existence** for the homogeneous perturbed Dirichlet heat equation
`\partial_t u - \Delta u = P u` on a bounded open domain `Ω` when `P` is `L²`-symmetric and
satisfies a relative form bound `|⟪P w, w⟫| ≤ θ ‖∇w‖² + C₀ ‖w‖²` with `θ < 1` and `C₀ ≥ 0`. -/
theorem exists_isPerturbedDirichletHeat {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsymm : ∀ v w : TauCeti.W1p0 volume Ω 2,
      ⟪P v, TauCeti.W1p0.valueL w⟫_ℝ = ⟪TauCeti.W1p0.valueL v, P w⟫_ℝ)
    {θ C₀ : ℝ} (hθ : θ < 1) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∃ u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)),
      IsPerturbedDirichletHeat Ω P u ∧ u 0 = u₀ := by
  obtain ⟨u, _, _, hu, hu0, _⟩ :=
    exists_spectral_perturbed_evolution hΩ hsymm hθ hC₀ hbound u₀
  exact ⟨u, hu, hu0⟩

/-- **Instantaneous `C^1((0, T]; W^{1,2}_0(\Omega))` smoothing, pointwise weak PDE, energy and
gradient bounds, and backward uniqueness** for any `hu : IsPerturbedDirichletHeatOn Ω P T u`
on a bounded open domain `Ω`. -/
theorem isPerturbedDirichletHeatOn_smoothing_and_bounds {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E))
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsymm : ∀ v w : TauCeti.W1p0 volume Ω 2,
      ⟪P v, TauCeti.W1p0.valueL w⟫_ℝ = ⟪TauCeti.W1p0.valueL v, P w⟫_ℝ)
    {θ C₀ : ℝ} (hθ : θ < 1) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    {T : ℝ} {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu : IsPerturbedDirichletHeatOn Ω P T u) :
    ∃ uV' : ℝ → TauCeti.W1p0 volume Ω 2,
      (∀ t ∈ Ioc 0 T, TauCeti.W1p0.valueL (dirichletHeatLift Ω u t) = u t) ∧
      ContinuousOn (dirichletHeatLift Ω u) (Ioc 0 T) ∧
      ContinuousOn uV' (Ioc 0 T) ∧
      (∀ t ∈ Ioc 0 T, HasDerivWithinAt (dirichletHeatLift Ω u) (uV' t) (Ioc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (dirichletHeatLift Ω u) (uV' t) t) ∧
      (∀ t ∈ Ioc 0 T, ∀ v : TauCeti.W1p0 volume Ω 2,
        ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
          ⟪TauCeti.W1p.gradient (dirichletHeatLift Ω u t : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
          ⟪P (dirichletHeatLift Ω u t), TauCeti.W1p0.valueL v⟫_ℝ) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ‖u t‖ ^ 2 ≤ Real.exp (2 * C₀ * (t - s)) * ‖u s‖ ^ 2) ∧
      (∀ t ∈ Ioc 0 T,
        ‖TauCeti.W1p.gradient (dirichletHeatLift Ω u t : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
          ((1 + t⁻¹) / (1 - θ)) * Real.exp (2 * C₀ * t) * ‖u 0‖ ^ 2) ∧
      (u T = 0 → ∀ t ∈ Icc 0 T, u t = 0) := by
  have hT := ((isWeakDirichletHeatEvolution_iff Ω T _ u).1
    ((isPerturbedDirichletHeatOn_iff Ω P T u).1 hu)).1
  obtain ⟨u₁, uV, uV', hu₁, hu₁0, huV_val, huV_cont, huV'_cont, huV_deriv, hpde, hgrad_dec,
    hback⟩ := exists_spectral_perturbed_evolution hΩ hsymm hθ hC₀ hbound (u 0)
  have heq : EqOn u₁ u (Icc 0 T) :=
    eqOn_of_isPerturbedDirichletHeatOn (hu₁.on hT) hu hθ.le hC₀ hbound hu₁0
  have hlift_eq : EqOn (dirichletHeatLift Ω u) uV (Ioc 0 T) := fun t ht ↦
    dirichletHeatLift_eq_of_valueL_eq Ω ((huV_val t ht.1).trans (heq (Ioc_subset_Icc_self ht)))
  refine ⟨uV', fun t ht ↦ ?_, huV_cont.mono Ioc_subset_Ioi_self |>.congr hlift_eq,
    huV'_cont.mono Ioc_subset_Ioi_self, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht v ↦ ?_,
    fun s t hs hst htT ↦ norm_sq_le_exp_mul_of_isPerturbedDirichletHeatOn hu hθ.le hC₀ hbound
      hs hst htT,
    fun t ht ↦ ?_, fun huT t ht ↦ ?_⟩
  · rw [hlift_eq ht, huV_val t ht.1, heq (Ioc_subset_Icc_self ht)]
  · exact ((huV_deriv t ht.1).hasDerivWithinAt.mono (Ioc_subset_Ioi_self)).congr
      (fun τ hτ ↦ hlift_eq hτ) (hlift_eq ht)
  · exact (huV_deriv t ht.1).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦ hlift_eq (Ioo_subset_Ioc_self hτ))
  · rw [hlift_eq ht]; exact hpde t ht.1 v
  · rw [hlift_eq ht]; exact hgrad_dec t ht.1
  · have hu₁T : u₁ T = 0 := by rw [heq ⟨hT.le, le_rfl⟩, huT]
    rw [← heq ht]; exact hback T hT hu₁T t ht

/-- **Global `C^1((0, ∞); W^{1,2}_0(\Omega))` smoothing** for any global perturbed Dirichlet
heat evolution on a bounded open domain `Ω`. -/
theorem exists_hasDerivAt_dirichletHeatLift_of_isPerturbedDirichletHeat {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E))
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsymm : ∀ v w : TauCeti.W1p0 volume Ω 2,
      ⟪P v, TauCeti.W1p0.valueL w⟫_ℝ = ⟪TauCeti.W1p0.valueL v, P w⟫_ℝ)
    {θ C₀ : ℝ} (hθ : θ < 1) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))} (hu : IsPerturbedDirichletHeat Ω P u) :
    ∃ uV' : ℝ → TauCeti.W1p0 volume Ω 2,
      (∀ t ∈ Ioi 0, TauCeti.W1p0.valueL (dirichletHeatLift Ω u t) = u t) ∧
      ContinuousOn (dirichletHeatLift Ω u) (Ioi 0) ∧
      ContinuousOn uV' (Ioi 0) ∧
      (∀ t ∈ Ioi 0, HasDerivAt (dirichletHeatLift Ω u) (uV' t) t) ∧
      (∀ t ∈ Ioi 0, HasDerivWithinAt (dirichletHeatLift Ω u) (uV' t) (Ioi 0) t) ∧
      (∀ t ∈ Ioi 0, ∀ v : TauCeti.W1p0 volume Ω 2,
        ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
          ⟪TauCeti.W1p.gradient (dirichletHeatLift Ω u t : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
          ⟪P (dirichletHeatLift Ω u t), TauCeti.W1p0.valueL v⟫_ℝ) := by
  obtain ⟨u₁, uV, uV', hu₁, hu₁0, huV_val, huV_cont, huV'_cont, huV_deriv, hpde, _⟩ :=
    exists_spectral_perturbed_evolution hΩ hsymm hθ hC₀ hbound (u 0)
  have heq := eqOn_of_isPerturbedDirichletHeat hu₁ hu hθ.le hC₀ hbound hu₁0
  have hlift_eq : EqOn (dirichletHeatLift Ω u) uV (Ioi 0) := fun t ht ↦
    dirichletHeatLift_eq_of_valueL_eq Ω ((huV_val t ht).trans (heq t ht.out.le))
  refine ⟨uV', fun t ht ↦ ?_, huV_cont.congr hlift_eq, huV'_cont, fun t ht ↦ ?_,
    fun t ht ↦ ((huV_deriv t ht).hasDerivWithinAt).congr (fun τ hτ ↦ hlift_eq hτ) (hlift_eq ht),
    fun t ht v ↦ ?_⟩
  · rw [hlift_eq ht, huV_val t ht, heq t ht.out.le]
  · exact (huV_deriv t ht).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (isOpen_Ioi.mem_nhds ht) fun τ hτ ↦ hlift_eq hτ)
  · rw [hlift_eq ht]; exact hpde t ht v

/-- **Gradient decay bound** on `(0, T]` for any perturbed Dirichlet heat evolution on a bounded
open domain `Ω`. -/
theorem norm_gradient_sq_le_of_isPerturbedDirichletHeatOn {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E))
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsymm : ∀ v w : TauCeti.W1p0 volume Ω 2,
      ⟪P v, TauCeti.W1p0.valueL w⟫_ℝ = ⟪TauCeti.W1p0.valueL v, P w⟫_ℝ)
    {θ C₀ : ℝ} (hθ : θ < 1) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    {T : ℝ} {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu : IsPerturbedDirichletHeatOn Ω P T u) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ‖TauCeti.W1p.gradient (dirichletHeatLift Ω u t : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      ((1 + t⁻¹) / (1 - θ)) * Real.exp (2 * C₀ * t) * ‖u 0‖ ^ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, hgrad_dec, _⟩ :=
    isPerturbedDirichletHeatOn_smoothing_and_bounds hΩ hsymm hθ hC₀ hbound hu
  exact hgrad_dec t ht

/-- **Backward uniqueness** on `[0, T]` for any perturbed Dirichlet heat evolution on a bounded
open domain `Ω`: if `u T = 0`, then `u t = 0` for all `t ∈ [0, T]`. -/
theorem eq_zero_of_isPerturbedDirichletHeatOn_terminal_zero {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E))
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsymm : ∀ v w : TauCeti.W1p0 volume Ω 2,
      ⟪P v, TauCeti.W1p0.valueL w⟫_ℝ = ⟪TauCeti.W1p0.valueL v, P w⟫_ℝ)
    {θ C₀ : ℝ} (hθ : θ < 1) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    {T : ℝ} {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu : IsPerturbedDirichletHeatOn Ω P T u) (huT : u T = 0) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hback⟩ :=
    isPerturbedDirichletHeatOn_smoothing_and_bounds hΩ hsymm hθ hC₀ hbound hu
  exact hback huT

end SpectralAndSmoothing

end MeasureTheory

end
