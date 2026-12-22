module

public import PaperLib.Analysis.FractionalSobolev.HarmonicMorseStability

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Linearized Coercivity for Harmonic Ground States

This module establishes the spectral coercivity properties of the real and imaginary linearized
operators `L_+` and `L_-` around a positive nondegenerate harmonic ground state
`u₀ = u lam₀ ∈ HarmonicFracSobolev E hs` (`0 < s ≤ 1`, `2 < q < 2^*_s`, `lam₀ < λ_{1,s}`),
strictly under standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Main results

* `PaperLib.RealFracSobolev.tendsto_harmonicToLpQCLM_of_weak_tendsto`:
  weak convergence in `HarmonicFracSobolev E hs` (with uniform norm bound) upgrades to strong
  `L^q` convergence.
* `PaperLib.RealFracSobolev.exists_pos_coercive_imagForm`:
  coercivity of `L_-` on `u₀^{⊥_{L²}}` for every positive ground state (`0 < s ≤ 1`).
* `PaperLib.RealFracSobolev.harmonicLinearizedForm_deriv_eq_inner`:
  slope identity `L_+(u'(λ₀), v) = ⟪u₀, v⟫_{L²}` and `2 L_+(u'(λ₀), u'(λ₀)) = (M ∘ u)'(λ₀)`.
* `PaperLib.RealFracSobolev.exists_pos_coercive_realForm_of_neg_slope`:
  coercivity of `L_+` on `u₀^{⊥_{L²}}` when `(M ∘ u)'(λ₀) < 0`.
* `PaperLib.RealFracSobolev.exists_neg_dir_and_coercive_of_pos_slope`:
  existence of a mass-orthogonal negative direction `y` with `L_+(y, y) < 0` and coercivity of
  `L_+` on `{v | L_+(y, v) = 0}` when `(M ∘ u)'(λ₀) > 0`.

## References

* M. Grillakis, J. Shatah, and W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. **74** (1987), no. 1, 160–197, §§2–4
  (doi:10.1016/0022-1236(87)90044-9).
* M. Stanislavova and A. G. Stefanov, *On the spectral stability of the harmonic-potential
  fractional Schrödinger equation*, J. Evol. Equ. **21** (2021), 671–697.

*:
  * `exists_pos_coercive_imagForm`.
  * `harmonicLinearizedForm_deriv_eq_inner`,
    `exists_pos_coercive_realForm_of_neg_slope`, `exists_neg_dir_and_coercive_of_pos_slope`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology
open TauCeti TauCeti.RealFracSobolev

namespace PaperLib.RealFracSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Imaginary Linearized Form and Weak-to-Strong Compactness -/

section WeakCompactnessAndForms

/-- Imaginary linearized bilinear form `L_{-,λ}(u)(v, w)` around `u ∈ HarmonicFracSobolev E hs`. -/
def harmonicImagForm {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u v w : HarmonicFracSobolev E hs) : ℝ :=
  harmonicSchrodingerForm v w - lam * ⟪v.toFracSobolev.toLp, w.toFracSobolev.toLp⟫_ℝ -
    ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
      v.toFracSobolev.toLp x * w.toFracSobolev.toLp x

/-- Imaginary linearized quadratic form `L_{-,λ}(u)(v, v)`. -/
def harmonicImagQuadForm {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u v : HarmonicFracSobolev E hs) : ℝ :=
  harmonicSchrodingerEnergy v - lam * harmonicMass v -
    ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2

theorem harmonicImagQuadForm_def {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u v : HarmonicFracSobolev E hs) :
    harmonicImagQuadForm q lam u v =
      harmonicSchrodingerEnergy v - lam * harmonicMass v -
        ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2 := by
  rw [harmonicImagQuadForm]

@[simp]
theorem harmonicImagForm_self {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u v : HarmonicFracSobolev E hs) :
    harmonicImagForm q lam u v v = harmonicImagQuadForm q lam u v := by
  rw [harmonicImagForm, harmonicImagQuadForm, harmonicSchrodingerForm_self,
    harmonicMass_eq_inner_self]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ by ring)

theorem harmonicLinearizedForm_self {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u v : HarmonicFracSobolev E hs) :
    harmonicLinearizedForm q lam u v v = harmonicLinearizedQuadForm q lam u v := by
  rw [harmonicLinearizedForm_def, harmonicLinearizedQuadForm_def, harmonicSchrodingerForm_self,
    harmonicMass_eq_inner_self]
  congr 1; congr 1
  refine integral_congr_ae (.of_forall fun x ↦ by ring)

theorem harmonicLinearizedForm_symm {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u v w : HarmonicFracSobolev E hs) :
    harmonicLinearizedForm q lam u v w = harmonicLinearizedForm q lam u w v := by
  rw [harmonicLinearizedForm_def, harmonicLinearizedForm_def, harmonicSchrodingerForm_symm,
    real_inner_comm]
  congr 1; congr 1
  refine integral_congr_ae (.of_forall fun x ↦ by ring)

/-- Continuous linear map `v ↦ ∫ |u|^{q-2} v w` via `nemytskiiDerivCLM` and
`harmonicDualOfLpConj`. -/
def harmonicWeightPairCLM [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (u : HarmonicFracSobolev E hs) :
    HarmonicFracSobolev E hs →L[ℝ] StrongDual ℝ (HarmonicFracSobolev E hs) :=
  (1 / (q - 1) : ℝ) •
    ((harmonicDualOfLpConj hs hq).comp
      ((nemytskiiDerivCLM (isSubcritNemytskiiKernel_power hq.1)
        (harmonicToLpQCLM hs hq.1.le hq.2 u)).comp
        (harmonicToLpQCLM hs hq.1.le hq.2)))

theorem harmonicWeightPairCLM_apply [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (u v w : HarmonicFracSobolev E hs) :
    harmonicWeightPairCLM hs hq u v w =
      ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        v.toFracSobolev.toLp x * w.toFracSobolev.toLp x := by
  have hqm1 : (q - 1 : ℝ) ≠ 0 := by linarith [hq.1]
  simp only [harmonicWeightPairCLM, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [harmonicDualOfLpConj_apply]
  have hae : (fun x : E ↦
      (nemytskiiDerivCLM (isSubcritNemytskiiKernel_power hq.1)
        (harmonicToLpQCLM hs hq.1.le hq.2 u) (harmonicToLpQCLM hs hq.1.le hq.2 v)) x *
        w.toFracSobolev.toLp x) =ᵐ[volume]
      fun x : E ↦ (q - 1) * (|u.toFracSobolev.toLp x| ^ (q - 2) *
        v.toFracSobolev.toLp x * w.toFracSobolev.toLp x) := by
    filter_upwards [nemytskiiDerivCLM_coeFn_ae (isSubcritNemytskiiKernel_power hq.1)
        (harmonicToLpQCLM hs hq.1.le hq.2 u) (harmonicToLpQCLM hs hq.1.le hq.2 v),
      harmonicToLpQCLM_ae hs hq.1.le hq.2 u,
      harmonicToLpQCLM_ae hs hq.1.le hq.2 v] with x hnd hu hv
    rw [hnd, hu, hv]; ring
  rw [integral_congr_ae hae, integral_const_mul]
  field_simp [hqm1]

theorem integrable_weight_mul_mul [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q) (u v w : HarmonicFracSobolev E hs) :
    Integrable (fun x : E ↦ |u.toFracSobolev.toLp x| ^ (q - 2) *
      v.toFracSobolev.toLp x * w.toFracSobolev.toLp x) volume := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
  have hqm1 : (q - 1 : ℝ) ≠ 0 := by linarith [hq.1]
  let g := nemytskiiDerivCLM (isSubcritNemytskiiKernel_power hq.1)
    (harmonicToLpQCLM hs hq.1.le hq.2 u) (harmonicToLpQCLM hs hq.1.le hq.2 v)
  have hint := (integral_lp_conj_pair_bound hq.1 g (harmonicToLpQCLM hs hq.1.le hq.2 w)).1
  refine (hint.const_mul (q - 1)⁻¹).congr ?_
  filter_upwards [nemytskiiDerivCLM_coeFn_ae (isSubcritNemytskiiKernel_power hq.1)
      (harmonicToLpQCLM hs hq.1.le hq.2 u) (harmonicToLpQCLM hs hq.1.le hq.2 v),
    harmonicToLpQCLM_ae hs hq.1.le hq.2 u, harmonicToLpQCLM_ae hs hq.1.le hq.2 v,
    harmonicToLpQCLM_ae hs hq.1.le hq.2 w] with x hnd hu hv hw
  dsimp only [g]
  rw [hnd, hu, hv, hw]
  field_simp [hqm1]

/-- Continuous bilinear form `harmonicLinearizedForm q lam u` as a CLM into `StrongDual`. -/
def harmonicLinearizedCLM [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (lam : ℝ) (u : HarmonicFracSobolev E hs) :
    HarmonicFracSobolev E hs →L[ℝ] StrongDual ℝ (HarmonicFracSobolev E hs) :=
  harmonicShiftedFormCLM hs lam - (q - 1) • harmonicWeightPairCLM hs hq u

theorem harmonicLinearizedCLM_apply [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (lam : ℝ) (u v w : HarmonicFracSobolev E hs) :
    harmonicLinearizedCLM hs hq lam u v w = harmonicLinearizedForm q lam u v w := by
  simp only [harmonicLinearizedCLM, sub_apply, smul_apply, harmonicShiftedFormCLM_apply,
    harmonicWeightPairCLM_apply, harmonicLinearizedForm_def, smul_eq_mul]

/-- Weak convergence in `HarmonicFracSobolev E hs` (with uniform norm bound) implies strong `L^q`
convergence via compact embedding `isCompactOperator_harmonicToLpQCLM`. -/
theorem tendsto_harmonicToLpQCLM_of_weak_tendsto [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {v : ℕ → HarmonicFracSobolev E hs} {v₀ : HarmonicFracSobolev E hs}
    (hbd : ∃ M : ℝ, ∀ n, ‖v n‖ ≤ M)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (HarmonicFracSobolev E hs) (v n))
      atTop (𝓝 (toWeakSpace ℝ (HarmonicFracSobolev E hs) v₀))) :
    Tendsto (fun n ↦ harmonicToLpQCLM hs hq.1.le hq.2 (v n))
      atTop (𝓝 (harmonicToLpQCLM hs hq.1.le hq.2 v₀)) := by
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  let D := harmonicDualOfLpConj (E := E) hs hq
  let Kpow := isSubcritNemytskiiKernel_power hq.1
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨Kset, hKset, hKsub⟩ :=
    (isCompactOperator_harmonicToLpQCLM (E := E) hs hq.1.le hq.2).image_closedBall_subset_compact M
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨f_star, _, ψ, hψ, hf_lim⟩ := hKset.tendsto_subseq fun k ↦
    hKsub ⟨v (ns k), mem_closedBall_zero_iff.mpr (hM (ns k)), rfl⟩
  have hJv_eq : J v₀ = f_star := by
    let d := J v₀ - f_star
    let gd := nemytskiiPower hq.1 d
    have hw_sub : Tendsto (fun k ↦ toWeakSpace ℝ _ (v (ns (ψ k))))
        atTop (𝓝 (toWeakSpace ℝ _ v₀)) :=
      hw.comp (hns.comp hψ.tendsto_atTop)
    have hlim_weak : Tendsto (fun k ↦ D gd (v (ns (ψ k)))) atTop (𝓝 (D gd v₀)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_sub) (D gd)
    have hD_eq : ∀ y : HarmonicFracSobolev E hs, D gd y = ∫ x : E, gd x * (J y) x := fun y ↦ by
      rw [harmonicDualOfLpConj_apply]
      refine integral_congr_ae ?_
      filter_upwards [harmonicToLpQCLM_ae hs hq.1.le hq.2 y] with x hx
      exact congrArg (gd x * ·) hx.symm
    have hlim_strong : Tendsto (fun k ↦ D gd (v (ns (ψ k))))
        atTop (𝓝 (∫ x : E, gd x * f_star x)) := by
      simp_rw [hD_eq]
      exact tendsto_integral_lp_pair hq.1 tendsto_const_nhds hf_lim
    have heq := tendsto_nhds_unique hlim_weak hlim_strong
    rw [hD_eq] at heq
    have hsub_int : (∫ x : E, gd x * d x) = 0 := by
      rw [← sub_eq_zero] at heq
      rw [← heq, ← integral_sub (integral_lp_conj_pair_bound hq.1 gd (J v₀)).1
        (integral_lp_conj_pair_bound hq.1 gd f_star).1]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (J v₀) f_star] with x hx
      dsimp only [d]; rw [hx, Pi.sub_apply, mul_sub]
    have hq0 : 0 < q := by linarith [hq.1]
    have heq_int : (∫ x : E, gd x * d x) = ∫ x : E, |d x| ^ q := by
      refine integral_congr_ae ?_
      filter_upwards [nemytskiiMap_coeFn_ae Kpow d] with x hn
      dsimp only [gd]; rw [nemytskiiPower_def, hn]
      by_cases hx0 : d x = 0
      · simp [hx0, Real.zero_rpow hq0.ne']
      · calc |d x| ^ (q - 2) * d x * d x = |d x| ^ (q - 2) * |d x| ^ (2 : ℝ) := by
              rw [Real.rpow_two, sq_abs]; ring
          _ = |d x| ^ q := by rw [← Real.rpow_add (abs_pos.mpr hx0)]; congr 1; ring
    have hint_d : Integrable (fun x : E ↦ |d x| ^ q) volume := by
      refine (integral_lp_conj_pair_bound hq.1 gd d).1.congr ?_
      filter_upwards [nemytskiiMap_coeFn_ae Kpow d] with x hn
      dsimp only [gd]; rw [nemytskiiPower_def, hn]
      by_cases hx0 : d x = 0
      · simp [hx0, Real.zero_rpow hq0.ne']
      · calc |d x| ^ (q - 2) * d x * d x = |d x| ^ (q - 2) * |d x| ^ (2 : ℝ) := by
              rw [Real.rpow_two, sq_abs]; ring
          _ = |d x| ^ q := by rw [← Real.rpow_add (abs_pos.mpr hx0)]; congr 1; ring
    have hd_ae0 : ∀ᵐ x : E ∂volume, |d x| ^ q = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hint_d).mp (heq_int.symm.trans hsub_int)
    have hd0 : d = 0 := Lp.ext <| by
      filter_upwards [hd_ae0, Lp.coeFn_zero ℝ (ENNReal.ofReal q) volume] with x hx hz
      have habs : |d x| = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) q).ne' hx
      rw [abs_eq_zero.mp habs, hz, Pi.zero_apply]
    exact sub_eq_zero.mp hd0
  exact ⟨ψ, hJv_eq ▸ hf_lim⟩

/-- Unified compact-perturbation coercivity lemma: if `B_λ(v, v) - c ∫ |u|^{q-2} v² > 0` for all
nonzero `v ∈ ker ℓ` (`λ < λ_{1,s}`), then there exists `α > 0` such that
`α ‖v‖² ≤ B_λ(v, v) - c ∫ |u|^{q-2} v²` for all `v ∈ ker ℓ`. -/
theorem exists_pos_coercive_of_strict_pos_on_ker [Nontrivial E] {s q lam c : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (hlam : lam < harmonicFirstEigenvalue E hs)
    (u : HarmonicFracSobolev E hs)
    (ℓ : StrongDual ℝ (HarmonicFracSobolev E hs))
    (hpos : ∀ v : HarmonicFracSobolev E hs, v ≠ 0 → ℓ v = 0 →
      0 < harmonicShiftedFormCLM hs lam v v -
        c * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2) :
    ∃ α : ℝ, 0 < α ∧ ∀ v : HarmonicFracSobolev E hs, ℓ v = 0 →
      α * ‖v‖ ^ 2 ≤ harmonicShiftedFormCLM hs lam v v -
        c * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2 := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
  let Q : HarmonicFracSobolev E hs → ℝ := fun v ↦
    harmonicShiftedFormCLM hs lam v v -
      c * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2
  have hQ_smul : ∀ (t : ℝ) (v : HarmonicFracSobolev E hs), Q (t • v) = t ^ 2 * Q v := fun t v ↦ by
    dsimp only [Q]
    have hB : harmonicShiftedFormCLM hs lam (t • v) (t • v) =
        t ^ 2 * harmonicShiftedFormCLM hs lam v v := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    have hI : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        ((t • v).toFracSobolev.toLp x) ^ 2) =
        t ^ 2 * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul t v.toFracSobolev.toLp] with x hx
      rw [InhomogFracSobolev.toFracSobolev_smul, RealFracSobolev.toLp_smul, hx, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [hB, hI]; ring
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ v : HarmonicFracSobolev E hs,
      ℓ v = 0 ∧ ‖v‖ = 1 ∧ Q v < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨w, hℓw, hQw⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    have hw_ne : w ≠ 0 := by
      intro h0; subst h0
      have hQ0 : Q 0 = 0 := by
        have := hQ_smul 0 0; simpa using this
      change Q 0 < _ at hQw
      rw [hQ0, norm_zero, zero_pow two_ne_zero, mul_zero] at hQw
      exact lt_irrefl 0 hQw
    have hn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨‖w‖⁻¹ • w, by simp [map_smul, hℓw], by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn_pos.ne'], ?_⟩
    rw [hQ_smul]
    calc (‖w‖⁻¹) ^ 2 * Q w < (‖w‖⁻¹) ^ 2 * (1 / ((n : ℝ) + 1) * ‖w‖ ^ 2) :=
          mul_lt_mul_of_pos_left hQw (sq_pos_of_pos (inv_pos.mpr hn_pos))
      _ = 1 / ((n : ℝ) + 1) := by field_simp [hn_pos.ne']
  choose vn hvn_ker hvn_norm hvn_Q using hseq
  obtain ⟨v₀, φ, hφ, hw_φ⟩ := InhomogFracSobolev.exists_weak_tendsto_subseq
    ⟨1, fun n ↦ (hvn_norm n).le⟩
  have hℓv₀ : ℓ v₀ = 0 := by
    have hlim : Tendsto (fun k ↦ ℓ (vn (φ k))) atTop (𝓝 (ℓ v₀)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_φ) ℓ
    have hconst : (fun k ↦ ℓ (vn (φ k))) = fun _ ↦ (0 : ℝ) := funext fun k ↦ hvn_ker (φ k)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hJq : Tendsto (fun k ↦ harmonicToLpQCLM hs hq.1.le hq.2 (vn (φ k)))
      atTop (𝓝 (harmonicToLpQCLM hs hq.1.le hq.2 v₀)) :=
    tendsto_harmonicToLpQCLM_of_weak_tendsto hs hq ⟨1, fun k ↦ (hvn_norm (φ k)).le⟩ hw_φ
  -- Convergence of the weighted integral `∫ |u|^{q-2} (vn (φ k))² → ∫ |u|^{q-2} v₀²`.
  let Kpow := isSubcritNemytskiiKernel_power hq.1
  let DN := nemytskiiDerivCLM Kpow (harmonicToLpQCLM hs hq.1.le hq.2 u)
  have hW_eq : ∀ y : HarmonicFracSobolev E hs,
      (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (y.toFracSobolev.toLp x) ^ 2) =
      (1 / (q - 1)) * ∫ x : E, (DN (harmonicToLpQCLM hs hq.1.le hq.2 y)) x *
        (harmonicToLpQCLM hs hq.1.le hq.2 y) x := fun y ↦ by
    have hqm1 : (q - 1 : ℝ) ≠ 0 := by linarith [hq.1]
    have hae : (fun x : E ↦ (DN (harmonicToLpQCLM hs hq.1.le hq.2 y)) x *
        (harmonicToLpQCLM hs hq.1.le hq.2 y) x) =ᵐ[volume]
        fun x : E ↦ (q - 1) * (|u.toFracSobolev.toLp x| ^ (q - 2) *
          (y.toFracSobolev.toLp x) ^ 2) := by
      filter_upwards [nemytskiiDerivCLM_coeFn_ae Kpow (harmonicToLpQCLM hs hq.1.le hq.2 u)
          (harmonicToLpQCLM hs hq.1.le hq.2 y),
        harmonicToLpQCLM_ae hs hq.1.le hq.2 u,
        harmonicToLpQCLM_ae hs hq.1.le hq.2 y] with x hnd hu hy
      rw [hnd, hu, hy]; ring
    rw [integral_congr_ae hae, integral_const_mul]
    field_simp [hqm1]
  have hW_lim : Tendsto (fun k ↦ ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        ((vn (φ k)).toFracSobolev.toLp x) ^ 2)
      atTop (𝓝 (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v₀.toFracSobolev.toLp x) ^ 2)) := by
    simp_rw [hW_eq]
    exact (tendsto_integral_lp_pair hq.1 (DN.continuous.tendsto _ |>.comp hJq) hJq).const_mul _
  -- Weak lower semicontinuity of `B_λ(v, v)` yields `Q v₀ ≤ 0`, hence `v₀ = 0`.
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := isCoercive_harmonicShiftedFormCLM hs hlam
  have hB_lsc : ∀ k : ℕ, 2 * harmonicShiftedFormCLM hs lam v₀ (vn (φ k)) -
      harmonicShiftedFormCLM hs lam v₀ v₀ ≤
      harmonicShiftedFormCLM hs lam (vn (φ k)) (vn (φ k)) := fun k ↦ by
    have hnn : 0 ≤ harmonicShiftedFormCLM hs lam (vn (φ k) - v₀) (vn (φ k) - v₀) :=
      le_trans (by positivity) (hc₀ (vn (φ k) - v₀))
    simp only [map_sub, sub_apply] at hnn
    rw [harmonicShiftedFormCLM_symm hs lam (vn (φ k)) v₀] at hnn
    linarith
  have hB_weak : Tendsto (fun k ↦ harmonicShiftedFormCLM hs lam v₀ (vn (φ k)))
      atTop (𝓝 (harmonicShiftedFormCLM hs lam v₀ v₀)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_φ)
      (harmonicShiftedFormCLM hs lam v₀)
  have hQ_lim_le : Tendsto (fun k ↦ (2 * harmonicShiftedFormCLM hs lam v₀ (vn (φ k)) -
      harmonicShiftedFormCLM hs lam v₀ v₀) -
      c * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * ((vn (φ k)).toFracSobolev.toLp x) ^ 2)
      atTop (𝓝 (Q v₀)) := by
    have h1 : Tendsto (fun k ↦ 2 * harmonicShiftedFormCLM hs lam v₀ (vn (φ k)) -
        harmonicShiftedFormCLM hs lam v₀ v₀) atTop
        (𝓝 (harmonicShiftedFormCLM hs lam v₀ v₀)) := by
      have hlim2 := (hB_weak.const_mul 2).sub_const (harmonicShiftedFormCLM hs lam v₀ v₀)
      have heq2 : 2 * harmonicShiftedFormCLM hs lam v₀ v₀ -
          harmonicShiftedFormCLM hs lam v₀ v₀ = harmonicShiftedFormCLM hs lam v₀ v₀ := by ring
      rwa [heq2] at hlim2
    exact h1.sub (hW_lim.const_mul c)
  have hQ_upper : Tendsto (fun k ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hQv₀_nonpos : Q v₀ ≤ 0 :=
    le_of_tendsto_of_tendsto hQ_lim_le hQ_upper (.of_forall fun k ↦ by
      have h1 := hB_lsc k
      have h2 := hvn_Q (φ k)
      dsimp only [Q] at h2
      linarith)
  have hv₀_zero : v₀ = 0 := by
    by_contra hne
    exact absurd (hpos v₀ hne hℓv₀) (not_lt.mpr hQv₀_nonpos)
  -- Since `v₀ = 0`, `∫ |u|^{q-2} (vn (φ k))² → 0`, so `c₀ ≤ B_λ(vn (φ k), vn (φ k)) → 0`.
  have hW_zero : Tendsto (fun k ↦ ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        ((vn (φ k)).toFracSobolev.toLp x) ^ 2) atTop (𝓝 0) := by
    rw [hv₀_zero] at hW_lim
    have h0 : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        ((0 : HarmonicFracSobolev E hs).toFracSobolev.toLp x) ^ 2) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
      filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx
      change _ = (0 : ℝ)
      rw [InhomogFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero, hx]; simp
    rwa [h0] at hW_lim
  have hupper_zero : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1) +
      c * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * ((vn (φ k)).toFracSobolev.toLp x) ^ 2)
      atTop (𝓝 0) := by
    simpa using hQ_upper.add (hW_zero.const_mul c)
  have hc₀_le0 : c₀ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hupper_zero (.of_forall fun k ↦ by
      have h1 := hc₀ (vn (φ k))
      rw [hvn_norm (φ k), mul_one, mul_one] at h1
      have h2 := hvn_Q (φ k)
      dsimp only [Q] at h2
      linarith)
  linarith

end WeakCompactnessAndForms

/-! ### 2. Coercivity of `L_-` on `u₀^{⊥_{L²}}` -/

section LMinusCoercivity

private lemma harmonicImagQuadForm_nonneg_and_eq_zero_iff [Nontrivial E]
    {s q lam : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    (hq : IsHarmonicSobolevSubcritical E s q) (hlam : lam < harmonicFirstEigenvalue E hs)
    {u : HarmonicFracSobolev E hs} (hu : IsPositiveHarmonicGroundState q lam u) :
    (∀ w : HarmonicFracSobolev E hs, 0 ≤ harmonicImagQuadForm q lam u w) ∧
    (∀ w : HarmonicFracSobolev E hs, harmonicImagQuadForm q lam u w = 0 →
      ∃ c : ℝ, w = c • u) := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  have hu_gs : IsHarmonicGroundState q lam u := hu.1
  have hu_pos : ∀ᵐ x : E ∂volume, 0 < u.toFracSobolev.toLp x := hu.2
  have hAu_pos : 0 < ∫ x : E, |u.toFracSobolev.toLp x| ^ q :=
    integral_abs_rpow_pos_of_ne_zero hq hu_gs.1
  have hAu_eq : harmonicSchrodingerEnergy u - lam * harmonicMass u =
      ∫ x : E, |u.toFracSobolev.toLp x| ^ q := by
    have hn := isHarmonicWeakSolution_implies_nehari hq0.ne' hu_gs.2.1
    rw [harmonicNehariFunctional_def] at hn; linarith
  have hact_u : harmonicActionFunctional q lam u =
      (1 / 2 - 1 / q) * (∫ x : E, |u.toFracSobolev.toLp x| ^ q) := by
    rw [harmonicActionFunctional_def, hAu_eq]; ring
  have hhalf_sub : 0 < 1 / 2 - 1 / q := by
    have : 2 < q := hq.1
    rw [sub_pos, one_div_lt_one_div hq0 two_pos]; exact this
  -- Key weighted AM-GM + Nehari estimate for any nonzero `w`.
  have hmain : ∀ w : HarmonicFracSobolev E hs, w ≠ 0 →
      0 ≤ harmonicImagQuadForm q lam u w ∧
      (harmonicImagQuadForm q lam u w = 0 →
        ∃ t : ℝ, 0 < t ∧ ∀ᵐ x : E ∂volume,
          |w.toFracSobolev.toLp x| = t * u.toFracSobolev.toLp x) := fun w hw_ne ↦ by
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := isCoercive_harmonicShiftedFormCLM hs hlam
    have hAw_pos : 0 < harmonicSchrodingerEnergy w - lam * harmonicMass w := by
      have h1 := hc₀ w
      rw [harmonicShiftedFormCLM_self] at h1
      exact lt_of_lt_of_le (by positivity) h1
    have hBw_pos : 0 < ∫ x : E, |w.toFracSobolev.toLp x| ^ q :=
      integral_abs_rpow_pos_of_ne_zero hq hw_ne
    set Au := ∫ x : E, |u.toFracSobolev.toLp x| ^ q
    set Aw := harmonicSchrodingerEnergy w - lam * harmonicMass w
    set Bw := ∫ x : E, |w.toFracSobolev.toLp x| ^ q
    -- From Nehari minimality: `Au^{(q-2)/q} * Bw^{2/q} ≤ Aw`.
    have hneh := harmonicActionFunctional_le_nehari_quotient hq.1 hu_gs w hAw_pos hBw_pos
    rw [hact_u] at hneh
    have hneh1 : Au * Bw ^ (2 / (q - 2)) ≤ Aw ^ (q / (q - 2)) := by
      have h1 : (1 / 2 - 1 / q) * (Au * Bw ^ (2 / (q - 2))) ≤
          (1 / 2 - 1 / q) * Aw ^ (q / (q - 2)) := by
        have := (le_div_iff₀ (Real.rpow_pos_of_pos hBw_pos _)).mp hneh
        linarith
      exact le_of_mul_le_mul_left h1 hhalf_sub
    have hneh_rpow : Au ^ ((q - 2) / q) * Bw ^ (2 / q) ≤ Aw := by
      have hpow := Real.rpow_le_rpow (by positivity) hneh1 (show 0 ≤ (q - 2) / q by positivity)
      rw [Real.mul_rpow hAu_pos.le (Real.rpow_nonneg hBw_pos.le _),
        ← Real.rpow_mul hBw_pos.le, ← Real.rpow_mul hAw_pos.le] at hpow
      have he1 : (2 / (q - 2)) * ((q - 2) / q) = 2 / q := by field_simp [hqm2.ne', hq0.ne']
      have he2 : (q / (q - 2)) * ((q - 2) / q) = 1 := by field_simp [hqm2.ne', hq0.ne']
      rw [he1, he2, Real.rpow_one] at hpow
      exact hpow
    -- Scale `w` by `s₀ = (Au / Bw)^{1/q}` so `∫ |s₀ w|^q = Au`, then apply weighted AM-GM.
    set s₀ : ℝ := (Au / Bw) ^ (1 / q)
    have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos (div_pos hAu_pos hBw_pos) _
    have hs₀_q : s₀ ^ q = Au / Bw := by
      dsimp only [s₀]
      rw [← Real.rpow_mul (div_pos hAu_pos hBw_pos).le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hs₀_sq_eq : Au / s₀ ^ 2 = Au ^ ((q - 2) / q) * Bw ^ (2 / q) := by
      have hs₂ : s₀ ^ 2 = Au ^ (2 / q) / Bw ^ (2 / q) := by
        dsimp only [s₀]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_pos hAu_pos hBw_pos).le,
          Real.div_rpow hAu_pos.le hBw_pos.le]
        have he2 : (1 / q) * ((2 : ℕ) : ℝ) = 2 / q := by push_cast; ring
        rw [he2]
      have hAu_div : Au / Au ^ (2 / q) = Au ^ ((q - 2) / q) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hAu_pos _).ne', ← Real.rpow_add hAu_pos]
        have : (q - 2) / q + 2 / q = 1 := by field_simp [hq0.ne']; ring
        rw [this, Real.rpow_one]
      rw [hs₂, div_div_eq_mul_div, mul_div_right_comm, hAu_div]
    have hw₁ : 0 < (q - 2) / q := by positivity
    have hw₂ : 0 < 2 / q := by positivity
    have hsum1 : (q - 2) / q + 2 / q = 1 := by field_simp [hq0.ne']; ring
    have hpt : ∀ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (s₀ * |w.toFracSobolev.toLp x|) ^ 2 ≤
        ((q - 2) / q) * |u.toFracSobolev.toLp x| ^ q +
          (2 / q) * (s₀ ^ q * |w.toFracSobolev.toLp x| ^ q) := fun x ↦ by
      have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
        (Real.rpow_nonneg (abs_nonneg (u.toFracSobolev.toLp x)) q)
        (mul_nonneg (Real.rpow_nonneg hs₀_pos.le q)
          (Real.rpow_nonneg (abs_nonneg (w.toFracSobolev.toLp x)) q)) hsum1
      have hlhs : (|u.toFracSobolev.toLp x| ^ q) ^ ((q - 2) / q) *
          (s₀ ^ q * |w.toFracSobolev.toLp x| ^ q) ^ (2 / q) =
          |u.toFracSobolev.toLp x| ^ (q - 2) * (s₀ * |w.toFracSobolev.toLp x|) ^ 2 := by
        rw [← Real.rpow_mul (abs_nonneg _), Real.mul_rpow (Real.rpow_nonneg hs₀_pos.le q)
          (Real.rpow_nonneg (abs_nonneg _) q), ← Real.rpow_mul hs₀_pos.le,
          ← Real.rpow_mul (abs_nonneg _)]
        have e1 : q * ((q - 2) / q) = q - 2 := by field_simp [hq0.ne']
        have e2 : q * (2 / q) = 2 := by field_simp [hq0.ne']
        rw [e1, e2, Real.rpow_two, Real.rpow_two]; ring
      rwa [hlhs] at hgm
    have hint_u : Integrable (fun x : E ↦ |u.toFracSobolev.toLp x| ^ q) volume := by
      have := integrable_weight_mul_mul hs hq u u u
      refine this.congr (.of_forall fun x ↦ ?_)
      by_cases hx0 : u.toFracSobolev.toLp x = 0
      · simp [hx0, Real.zero_rpow hq0.ne']
      · calc |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * u.toFracSobolev.toLp x
            = |u.toFracSobolev.toLp x| ^ (q - 2) * |u.toFracSobolev.toLp x| ^ (2 : ℝ) := by
              rw [Real.rpow_two, sq_abs]; ring
          _ = |u.toFracSobolev.toLp x| ^ q := by
              rw [← Real.rpow_add (abs_pos.mpr hx0)]; congr 1; ring
    have hint_w : Integrable (fun x : E ↦ |w.toFracSobolev.toLp x| ^ q) volume := by
      have := integrable_weight_mul_mul hs hq w w w
      refine this.congr (.of_forall fun x ↦ ?_)
      by_cases hx0 : w.toFracSobolev.toLp x = 0
      · simp [hx0, Real.zero_rpow hq0.ne']
      · calc |w.toFracSobolev.toLp x| ^ (q - 2) * w.toFracSobolev.toLp x * w.toFracSobolev.toLp x
            = |w.toFracSobolev.toLp x| ^ (q - 2) * |w.toFracSobolev.toLp x| ^ (2 : ℝ) := by
              rw [Real.rpow_two, sq_abs]; ring
          _ = |w.toFracSobolev.toLp x| ^ q := by
              rw [← Real.rpow_add (abs_pos.mpr hx0)]; congr 1; ring
    have hint_lhs : Integrable (fun x : E ↦
        |u.toFracSobolev.toLp x| ^ (q - 2) * (s₀ * |w.toFracSobolev.toLp x|) ^ 2) volume := by
      refine ((integrable_weight_mul_mul hs hq u w w).const_mul (s₀ ^ 2)).congr
        (.of_forall fun x ↦ ?_)
      dsimp only
      rw [mul_pow, sq_abs]; ring
    have hint_rhs : Integrable (fun x : E ↦
        ((q - 2) / q) * |u.toFracSobolev.toLp x| ^ q +
          (2 / q) * (s₀ ^ q * |w.toFracSobolev.toLp x| ^ q)) volume :=
      (hint_u.const_mul _).add ((hint_w.const_mul _).const_mul _)
    have hint_le : ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        (s₀ * |w.toFracSobolev.toLp x|) ^ 2 ≤ Au := by
      calc ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (s₀ * |w.toFracSobolev.toLp x|) ^ 2
          ≤ ∫ x : E, (((q - 2) / q) * |u.toFracSobolev.toLp x| ^ q +
              (2 / q) * (s₀ ^ q * |w.toFracSobolev.toLp x| ^ q)) :=
            integral_mono hint_lhs hint_rhs hpt
        _ = ((q - 2) / q) * Au + (2 / q) * (s₀ ^ q * Bw) := by
            rw [integral_add (hint_u.const_mul _) ((hint_w.const_mul _).const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul]
        _ = Au := by rw [hs₀_q, div_mul_cancel₀ _ hBw_pos.ne']; field_simp [hq0.ne']; ring
    have hscaled_lhs : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        (s₀ * |w.toFracSobolev.toLp x|) ^ 2) =
        s₀ ^ 2 * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (w.toFracSobolev.toLp x) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [mul_pow, sq_abs]; ring
    have hI_le : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        (w.toFracSobolev.toLp x) ^ 2) ≤ Au / s₀ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hs₀_pos), mul_comm, ← hscaled_lhs]
      exact hint_le
    have hQ_nn : 0 ≤ harmonicImagQuadForm q lam u w := by
      rw [harmonicImagQuadForm]
      have : ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (w.toFracSobolev.toLp x) ^ 2 ≤ Aw :=
        hI_le.trans (hs₀_sq_eq.le.trans hneh_rpow)
      linarith
    refine ⟨hQ_nn, fun hQ0 ↦ ?_⟩
    rw [harmonicImagQuadForm] at hQ0
    have hI_eq_Au : ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        (s₀ * |w.toFracSobolev.toLp x|) ^ 2 = Au := by
      have hle1 : ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
          (w.toFracSobolev.toLp x) ^ 2 ≤ Au / s₀ ^ 2 := hI_le
      have hge1 : Au / s₀ ^ 2 ≤ Aw := hs₀_sq_eq.le.trans hneh_rpow
      have heq_I : ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
          (w.toFracSobolev.toLp x) ^ 2 = Au / s₀ ^ 2 := by linarith
      rw [hscaled_lhs, heq_I, mul_div_cancel₀ _ (sq_pos_of_pos hs₀_pos).ne']
    have hdiff_zero : ∫ x : E, ((((q - 2) / q) * |u.toFracSobolev.toLp x| ^ q +
        (2 / q) * (s₀ ^ q * |w.toFracSobolev.toLp x| ^ q)) -
        |u.toFracSobolev.toLp x| ^ (q - 2) * (s₀ * |w.toFracSobolev.toLp x|) ^ 2) = 0 := by
      rw [integral_sub hint_rhs hint_lhs, integral_add (hint_u.const_mul _)
        ((hint_w.const_mul _).const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul, hI_eq_Au, hs₀_q, div_mul_cancel₀ _ hBw_pos.ne']
      field_simp [hq0.ne']; ring
    have hae_eq := (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun x ↦ sub_nonneg.mpr (hpt x)) (hint_rhs.sub hint_lhs)).mp hdiff_zero
    refine ⟨s₀⁻¹, inv_pos.mpr hs₀_pos, ?_⟩
    filter_upwards [hae_eq, hu_pos] with x hxeq hux
    simp only [Pi.zero_apply] at hxeq
    have hgm_eq : (|u.toFracSobolev.toLp x| ^ q) ^ ((q - 2) / q) *
        (s₀ ^ q * |w.toFracSobolev.toLp x| ^ q) ^ (2 / q) =
        ((q - 2) / q) * |u.toFracSobolev.toLp x| ^ q +
          (2 / q) * (s₀ ^ q * |w.toFracSobolev.toLp x| ^ q) := by
      have hlhs : (|u.toFracSobolev.toLp x| ^ q) ^ ((q - 2) / q) *
          (s₀ ^ q * |w.toFracSobolev.toLp x| ^ q) ^ (2 / q) =
          |u.toFracSobolev.toLp x| ^ (q - 2) * (s₀ * |w.toFracSobolev.toLp x|) ^ 2 := by
        rw [← Real.rpow_mul (abs_nonneg _), Real.mul_rpow (Real.rpow_nonneg hs₀_pos.le q)
          (Real.rpow_nonneg (abs_nonneg _) q), ← Real.rpow_mul hs₀_pos.le,
          ← Real.rpow_mul (abs_nonneg _)]
        have e1 : q * ((q - 2) / q) = q - 2 := by field_simp [hq0.ne']
        have e2 : q * (2 / q) = 2 := by field_simp [hq0.ne']
        rw [e1, e2, Real.rpow_two, Real.rpow_two]; ring
      rw [hlhs]; linarith
    have hp_eq := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw₁ hw₂
      (Real.rpow_nonneg (abs_nonneg _) q)
      (mul_nonneg (Real.rpow_nonneg hs₀_pos.le q) (Real.rpow_nonneg (abs_nonneg _) q))
      hsum1).mp hgm_eq
    have hprod_eq : (s₀ * |w.toFracSobolev.toLp x|) ^ q = (u.toFracSobolev.toLp x) ^ q := by
      rw [Real.mul_rpow hs₀_pos.le (abs_nonneg _), ← hp_eq, abs_of_pos hux]
    have hbase : s₀ * |w.toFracSobolev.toLp x| = u.toFracSobolev.toLp x := by
      have h1 := congrArg (· ^ (1 / q)) hprod_eq
      rw [← Real.rpow_mul (mul_nonneg hs₀_pos.le (abs_nonneg _)),
        ← Real.rpow_mul hux.le, mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one] at h1
      exact h1
    rw [← hbase, inv_mul_cancel_left₀ hs₀_pos.ne']
  -- Assemble nonnegativity and kernel characterization via `w = w_+ - w_-`.
  have hnn : ∀ w : HarmonicFracSobolev E hs, 0 ≤ harmonicImagQuadForm q lam u w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw
      rw [harmonicImagQuadForm, harmonicSchrodingerEnergy_def, harmonicKineticEnergy_zero,
        harmonicPotentialEnergy_zero, harmonicMass_zero, add_zero, mul_zero, sub_zero]
      have h0 : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
          ((0 : HarmonicFracSobolev E hs).toFracSobolev.toLp x) ^ 2) = 0 := by
        refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
        filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx
        change _ = (0 : ℝ)
        rw [InhomogFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero, hx]; simp
      rw [h0, sub_zero]
    · exact (hmain w hw).1
  refine ⟨hnn, fun w hQw ↦ ?_⟩
  set wp := harmonicPosPart hs₁ w
  set wm := harmonicNegPart hs₁ w
  have hmul0 : ∀ᵐ x : E ∂volume, wp.toFracSobolev.toLp x * wm.toFracSobolev.toLp x = 0 := by
    filter_upwards [harmonicPosPart_toLp_ae hs₁ w, harmonicNegPart_toLp_ae hs₁ w] with x hp hm
    rw [hp, hm]
    rcases le_total 0 (w.toFracSobolev.toLp x) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
    · rw [max_eq_right h, zero_mul]
  have hsplit : harmonicImagQuadForm q lam u wp + harmonicImagQuadForm q lam u wm ≤
      harmonicImagQuadForm q lam u w := by
    have hBw : harmonicShiftedFormCLM hs lam w w =
        harmonicShiftedFormCLM hs lam wp wp - 2 * harmonicShiftedFormCLM hs lam wp wm +
          harmonicShiftedFormCLM hs lam wm wm := by
      have hw_eq : w = wp - wm := (harmonicPosPart_sub_negPart hs₁ w).symm
      rw [hw_eq]
      simp only [map_sub, sub_apply]
      rw [harmonicShiftedFormCLM_symm hs lam wm wp]; ring
    have hcross := harmonicShiftedFormCLM_posPart_negPart_nonpos hs₁ lam w
    have hIw : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (w.toFracSobolev.toLp x) ^ 2) =
        (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (wp.toFracSobolev.toLp x) ^ 2) +
          (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (wm.toFracSobolev.toLp x) ^ 2) := by
      rw [← integral_add
        ((integrable_weight_mul_mul hs hq u wp wp).congr (.of_forall fun _ ↦ by ring))
        ((integrable_weight_mul_mul hs hq u wm wm).congr (.of_forall fun _ ↦ by ring))]
      refine integral_congr_ae ?_
      filter_upwards [harmonicPosPart_toLp_ae hs₁ w, harmonicNegPart_toLp_ae hs₁ w] with x hp hm
      rw [hp, hm]
      rcases le_total 0 (w.toFracSobolev.toLp x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    rw [harmonicImagQuadForm, harmonicImagQuadForm, harmonicImagQuadForm,
      ← harmonicShiftedFormCLM_self, ← harmonicShiftedFormCLM_self,
      ← harmonicShiftedFormCLM_self]
    linarith
  have hQwp : harmonicImagQuadForm q lam u wp = 0 :=
    le_antisymm (by linarith [hnn wm]) (hnn wp)
  have hQwm : harmonicImagQuadForm q lam u wm = 0 :=
    le_antisymm (by linarith [hnn wp]) (hnn wm)
  have hwp_prop : ∃ c₁ : ℝ, 0 ≤ c₁ ∧ wp = c₁ • u := by
    by_cases h0 : wp = 0
    · exact ⟨0, le_rfl, by simp [h0]⟩
    · obtain ⟨t, ht_pos, hae⟩ := (hmain wp h0).2 hQwp
      refine ⟨t, ht_pos.le, InhomogFracSobolev.ext (RealFracSobolev.ext (Lp.ext ?_))⟩
      filter_upwards [hae, harmonicPosPart_toLp_ae hs₁ w,
        Lp.coeFn_smul t u.toFracSobolev.toLp] with x hx hp hsm
      change wp.toFracSobolev.toLp x = (t • u.toFracSobolev).toLp x
      rw [RealFracSobolev.toLp_smul, hsm, Pi.smul_apply, smul_eq_mul]
      have hwp_nn : 0 ≤ wp.toFracSobolev.toLp x := by rw [hp]; exact le_max_right _ _
      rwa [abs_of_nonneg hwp_nn] at hx
  have hwm_prop : ∃ c₂ : ℝ, 0 ≤ c₂ ∧ wm = c₂ • u := by
    by_cases h0 : wm = 0
    · exact ⟨0, le_rfl, by simp [h0]⟩
    · obtain ⟨t, ht_pos, hae⟩ := (hmain wm h0).2 hQwm
      refine ⟨t, ht_pos.le, InhomogFracSobolev.ext (RealFracSobolev.ext (Lp.ext ?_))⟩
      filter_upwards [hae, harmonicNegPart_toLp_ae hs₁ w,
        Lp.coeFn_smul t u.toFracSobolev.toLp] with x hx hm hsm
      change wm.toFracSobolev.toLp x = (t • u.toFracSobolev).toLp x
      rw [RealFracSobolev.toLp_smul, hsm, Pi.smul_apply, smul_eq_mul]
      have hwm_nn : 0 ≤ wm.toFracSobolev.toLp x := by rw [hm]; exact le_max_right _ _
      rwa [abs_of_nonneg hwm_nn] at hx
  obtain ⟨c₁, _, hwp_eq⟩ := hwp_prop
  obtain ⟨c₂, _, hwm_eq⟩ := hwm_prop
  refine ⟨c₁ - c₂, ?_⟩
  rw [← harmonicPosPart_sub_negPart hs₁ w]
  change wp - wm = (c₁ - c₂) • u
  rw [hwp_eq, hwm_eq, sub_smul]

/-- **Coercivity of `L_-` on `u₀^{⊥_{L²}}`** (`0 < s ≤ 1`): for every positive ground state
`u` at `lam < harmonicFirstEigenvalue E hs`, there exists `c₋ > 0` such that
`c₋ ‖w‖² ≤ harmonicImagQuadForm q lam u w` whenever `⟪u.toLp, w.toLp⟫_ℝ = 0`. -/
theorem exists_pos_coercive_imagForm [Nontrivial E] {s q lam : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    (hq : IsHarmonicSobolevSubcritical E s q) (hlam : lam < harmonicFirstEigenvalue E hs)
    {u : HarmonicFracSobolev E hs} (hu : IsPositiveHarmonicGroundState q lam u) :
    ∃ c_im : ℝ, 0 < c_im ∧ ∀ w : HarmonicFracSobolev E hs,
      ⟪u.toFracSobolev.toLp, w.toFracSobolev.toLp⟫_ℝ = 0 →
      c_im * ‖w‖ ^ 2 ≤ harmonicImagQuadForm q lam u w := by
  obtain ⟨hnn, hker⟩ := harmonicImagQuadForm_nonneg_and_eq_zero_iff hs₁ hq hlam hu
  have hstrict : ∀ w : HarmonicFracSobolev E hs, w ≠ 0 →
      harmonicL2DualCLM hs u w = 0 →
      0 < harmonicShiftedFormCLM hs lam w w -
        1 * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (w.toFracSobolev.toLp x) ^ 2 := by
    intro w hw_ne horth
    rw [one_mul, harmonicShiftedFormCLM_self]
    change 0 < harmonicImagQuadForm q lam u w
    refine lt_of_le_of_ne (hnn w) fun h0 ↦ ?_
    obtain ⟨c, rfl⟩ := hker w h0.symm
    rw [harmonicL2DualCLM_apply, InhomogFracSobolev.toFracSobolev_smul, RealFracSobolev.toLp_smul,
      inner_smul_right, ← harmonicMass_eq_inner_self] at horth
    have hMu : 0 < harmonicMass u := by
      rw [harmonicMass_eq_norm_toLp_sq]
      refine sq_pos_of_pos (norm_pos_iff.mpr fun hlp0 ↦ hu.1.1 ?_)
      exact InhomogFracSobolev.ext (RealFracSobolev.ext hlp0)
    have hc0 : c = 0 := (mul_eq_zero.mp horth).resolve_right hMu.ne'
    exact hw_ne (by simp [hc0])
  obtain ⟨c_im, hc_pos, hcoerc⟩ := exists_pos_coercive_of_strict_pos_on_ker hq hlam
    u (harmonicL2DualCLM hs u) hstrict
  refine ⟨c_im, hc_pos, fun w horth ↦ ?_⟩
  have h := hcoerc w (by rwa [harmonicL2DualCLM_apply])
  rwa [one_mul, harmonicShiftedFormCLM_self] at h

end LMinusCoercivity

/-! ### 3. Slope Identity and Coercivity of `L_+` -/

section LPlusCoercivity

/-- **Unified Morse-index-`1` strict positivity lemma**: if `u₀` has `HasHarmonicMorseIndexOne`
and `IsHarmonicNondegenerate` and `w` satisfies `L_+(w, w) < 0`, then `L_+(v, v) > 0` for every
nonzero `v` satisfying `L_+(w, v) = 0`. -/
theorem harmonicLinearizedQuadForm_pos_of_neg_dir [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) {u₀ w : HarmonicFracSobolev E hs}
    (hmorse : HasHarmonicMorseIndexOne q lam u₀)
    (hnd : IsHarmonicNondegenerate q lam u₀)
    (hw_neg : harmonicLinearizedQuadForm q lam u₀ w < 0) :
    ∀ v : HarmonicFracSobolev E hs, v ≠ 0 →
      harmonicLinearizedForm q lam u₀ w v = 0 →
      0 < harmonicLinearizedQuadForm q lam u₀ v := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
  let L := harmonicLinearizedCLM hs hq lam u₀
  have hL_apply : ∀ a b, L a b = harmonicLinearizedForm q lam u₀ a b :=
    harmonicLinearizedCLM_apply hs hq lam u₀
  have hL_self : ∀ a, L a a = harmonicLinearizedQuadForm q lam u₀ a := fun a ↦ by
    rw [hL_apply, harmonicLinearizedForm_self]
  have hL_symm : ∀ a b, L a b = L b a := fun a b ↦ by
    rw [hL_apply, hL_apply, harmonicLinearizedForm_symm]
  obtain ⟨_, ℓ₀, _, hℓ₀⟩ := hmorse
  -- Step 1: nonnegativity on `{v | L w v = 0}`.
  have hnonneg : ∀ v : HarmonicFracSobolev E hs, L w v = 0 → 0 ≤ L v v := fun v hLwv ↦ by
    by_cases hℓv : ℓ₀ v = 0
    · rw [hL_self]; exact hℓ₀ v hℓv
    · let a : ℝ := ℓ₀ v
      let b : ℝ := -ℓ₀ w
      have hker : ℓ₀ (a • w + b • v) = 0 := by
        simp [a, b, map_add, map_smul, smul_eq_mul]; ring
      have hnn : 0 ≤ L (a • w + b • v) (a • w + b • v) := by
        rw [hL_self]; exact hℓ₀ _ hker
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hnn
      rw [hL_symm v w, hLwv] at hnn
      rw [← hL_self] at hw_neg
      by_contra hneg
      push Not at hneg
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero hℓv
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      nlinarith
  -- Step 2: strict positivity via nondegeneracy.
  intro v hv_ne hLwv
  rw [← hL_apply] at hLwv
  rw [← hL_self]
  refine lt_of_le_of_ne (hnonneg v hLwv) fun h0 ↦ hv_ne (hnd v fun z ↦ ?_)
  rw [← hL_apply]
  have hLww_ne : L w w ≠ 0 := by rw [hL_self]; exact hw_neg.ne
  let α : ℝ := L w z / L w w
  let z_perp : HarmonicFracSobolev E hs := z - α • w
  have hLz : L w z_perp = 0 := by
    simp only [z_perp, map_sub, map_smul, smul_eq_mul, α]
    rw [div_mul_cancel₀ _ hLww_ne, sub_self]
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * L v z_perp + t ^ 2 * L z_perp z_perp := fun t ↦ by
    have hLw_comb : L w (v + t • z_perp) = 0 := by
      simp [map_add, map_smul, hLwv, hLz]
    have hnn := hnonneg (v + t • z_perp) hLw_comb
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hnn
    rw [← h0, hL_symm z_perp v] at hnn
    linarith
  have hLvz_perp : L v z_perp = 0 := by
    by_contra hne
    set A := L z_perp z_perp
    set B := L v z_perp
    have h1 := hquad (-B / (|A| + 1))
    have hden : 0 < |A| + 1 := by positivity
    have hA_le : A ≤ |A| + 1 := (le_abs_self A).trans (by linarith)
    have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hne
    have hmul : (-B / (|A| + 1)) ^ 2 * A ≤ B ^ 2 / (|A| + 1) := by
      rw [div_pow, neg_sq]
      calc B ^ 2 / (|A| + 1) ^ 2 * A
          ≤ B ^ 2 / (|A| + 1) ^ 2 * (|A| + 1) :=
            mul_le_mul_of_nonneg_left hA_le (by positivity)
        _ = B ^ 2 / (|A| + 1) := by field_simp [hden.ne']
    have hlin : 2 * (-B / (|A| + 1)) * B = -2 * (B ^ 2 / (|A| + 1)) := by ring
    have hpos_frac : 0 < B ^ 2 / (|A| + 1) := div_pos hB2 hden
    linarith
  have hz_eq : z = α • w + z_perp := by simp [z_perp]
  rw [hz_eq, map_add, map_smul, hL_symm v w, hLwv, hLvz_perp, smul_zero, add_zero]

/-- **Slope identity for a differentiable branch of harmonic ground states**:
differentiating `B_λ(u(λ), v) = ∫ |u(λ)|^{q-2} u(λ) v` at `lam₀` yields
`L_{+,λ₀}(u'(λ₀), v) = ⟪u(λ₀), v⟫_{L²}` for all `v` and
`deriv (fun lam ↦ harmonicMass (u lam)) lam₀ = 2 * L_{+,λ₀}(u'(λ₀), u'(λ₀))`. -/
theorem harmonicLinearizedForm_deriv_eq_inner [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    {u : ℝ → HarmonicFracSobolev E hs}
    (hu_branch : ∀ lam < harmonicFirstEigenvalue E hs,
      IsPositiveHarmonicGroundState q lam (u lam))
    (hu_diff : DifferentiableAt ℝ u lam₀) :
    (∀ v : HarmonicFracSobolev E hs,
      harmonicLinearizedForm q lam₀ (u lam₀) (deriv u lam₀) v =
        ⟪(u lam₀).toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ) ∧
    deriv (fun lam ↦ harmonicMass (u lam)) lam₀ =
      2 * harmonicLinearizedQuadForm q lam₀ (u lam₀) (deriv u lam₀) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
  set χ : HarmonicFracSobolev E hs := deriv u lam₀
  have hdu : HasDerivAt u χ lam₀ := hu_diff.hasDerivAt
  have h1 : ∀ v : HarmonicFracSobolev E hs,
      harmonicLinearizedForm q lam₀ (u lam₀) χ v =
        ⟪(u lam₀).toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ := fun v ↦ by
    -- Express the weak equation residual `F lam = 0` near `lam₀` via smooth maps.
    let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
    let D := harmonicDualOfLpConj (E := E) hs hq
    let Kpow := isSubcritNemytskiiKernel_power hq.1
    let N := nemytskiiPower (E := E) hq.1
    let B₀ : StrongDual ℝ (HarmonicFracSobolev E hs) :=
      (harmonicShiftedFormCLM hs 0).flip v
    let Mv : StrongDual ℝ (HarmonicFracSobolev E hs) :=
      (harmonicL2DualCLM hs).flip v
    let Ev : StrongDual ℝ (Lp ℝ (ENNReal.ofReal (conjPowerExp q)) volume) :=
      D.flip v
    let F : ℝ → ℝ := fun lam ↦ B₀ (u lam) - lam * Mv (u lam) - Ev (N (J (u lam)))
    have hF_zero : F =ᶠ[𝓝 lam₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlam₀] with lam hlam
      have hweak := (hu_branch lam hlam).1.2.1 v
      dsimp only [F, B₀, Mv, Ev, N, D, J]
      simp only [ContinuousLinearMap.flip_apply, harmonicShiftedFormCLM_apply, zero_mul, sub_zero,
        harmonicL2DualCLM_apply]
      rw [harmonicDualOfLpConj_apply]
      have hae : (fun x : E ↦ (nemytskiiPower hq.1 (harmonicToLpQCLM hs hq.1.le hq.2 (u lam))) x *
          v.toFracSobolev.toLp x) =ᵐ[volume]
          fun x : E ↦ |(u lam).toFracSobolev.toLp x| ^ (q - 2) *
            (u lam).toFracSobolev.toLp x * v.toFracSobolev.toLp x := by
        filter_upwards [nemytskiiMap_coeFn_ae Kpow (harmonicToLpQCLM hs hq.1.le hq.2 (u lam)),
          harmonicToLpQCLM_ae hs hq.1.le hq.2 (u lam)] with x hn hu
        rw [nemytskiiPower_def, hn, hu]
      rw [integral_congr_ae hae]
      linarith
    have hdF0 : HasDerivAt F 0 lam₀ :=
      (hasDerivAt_const lam₀ (0 : ℝ)).congr_of_eventuallyEq hF_zero
    have hd_B₀ : HasDerivAt (fun lam ↦ B₀ (u lam)) (B₀ χ) lam₀ :=
      B₀.hasFDerivAt.comp_hasDerivAt lam₀ hdu
    have hd_Mv : HasDerivAt (fun lam ↦ lam * Mv (u lam))
        (1 * Mv (u lam₀) + lam₀ * Mv χ) lam₀ :=
      (hasDerivAt_id lam₀).mul (Mv.hasFDerivAt.comp_hasDerivAt lam₀ hdu)
    have hd_N : HasDerivAt (fun lam ↦ Ev (N (J (u lam))))
        (Ev (nemytskiiDerivCLM Kpow (J (u lam₀)) (J χ))) lam₀ := by
      have h1_N : HasFDerivAt N (nemytskiiDerivCLM Kpow (J (u lam₀))) (J (u lam₀)) :=
        (hasStrictFDerivAt_nemytskiiMap Kpow (J (u lam₀))).hasFDerivAt
      have h2_N : HasFDerivAt (fun x ↦ Ev (N x))
          (Ev.comp (nemytskiiDerivCLM Kpow (J (u lam₀)))) (J (u lam₀)) :=
        Ev.hasFDerivAt.comp (J (u lam₀)) h1_N
      simpa [Function.comp_def] using
        h2_N.comp_hasDerivAt lam₀ (J.hasFDerivAt.comp_hasDerivAt lam₀ hdu)
    have hdF := (hd_B₀.sub hd_Mv).sub hd_N
    have hderiv_eq := hdF.unique hdF0
    have hEv_eq : Ev (nemytskiiDerivCLM Kpow (J (u lam₀)) (J χ)) =
        (q - 1) * ∫ x : E, |(u lam₀).toFracSobolev.toLp x| ^ (q - 2) *
          χ.toFracSobolev.toLp x * v.toFracSobolev.toLp x := by
      dsimp only [Ev, D, J]
      rw [ContinuousLinearMap.flip_apply, harmonicDualOfLpConj_apply, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [nemytskiiDerivCLM_coeFn_ae Kpow
          (harmonicToLpQCLM hs hq.1.le hq.2 (u lam₀)) (harmonicToLpQCLM hs hq.1.le hq.2 χ),
        harmonicToLpQCLM_ae hs hq.1.le hq.2 (u lam₀),
        harmonicToLpQCLM_ae hs hq.1.le hq.2 χ] with x hnd hu hx
      rw [hnd, hu, hx]; ring
    have hB₀_eq : B₀ χ = harmonicSchrodingerForm χ v := by
      simp [B₀, harmonicShiftedFormCLM_apply]
    have hMv_eq : ∀ w, Mv w = ⟪w.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ := fun w ↦ by
      simp [Mv, harmonicL2DualCLM_apply]
    rw [hB₀_eq, hMv_eq, hMv_eq, hEv_eq, one_mul] at hderiv_eq
    rw [harmonicLinearizedForm_def]
    linarith
  refine ⟨h1, ?_⟩
  have hM_eq : (fun lam ↦ harmonicMass (u lam)) =
      fun lam ↦ ⟪InhomogFracSobolev.toL2CLM hs _ _ (u lam),
        InhomogFracSobolev.toL2CLM hs _ _ (u lam)⟫_ℝ := by
    ext lam
    rw [harmonicMass_eq_inner_self, InhomogFracSobolev.toL2CLM_apply]
  have hdL2 : HasDerivAt (fun lam ↦ InhomogFracSobolev.toL2CLM hs _ _ (u lam))
      (InhomogFracSobolev.toL2CLM hs _ _ χ) lam₀ :=
    (InhomogFracSobolev.toL2CLM hs _ _).hasFDerivAt.comp_hasDerivAt lam₀ hdu
  have hdM : HasDerivAt (fun lam ↦ harmonicMass (u lam))
      (⟪InhomogFracSobolev.toL2CLM hs _ _ (u lam₀), InhomogFracSobolev.toL2CLM hs _ _ χ⟫_ℝ +
        ⟪InhomogFracSobolev.toL2CLM hs _ _ χ, InhomogFracSobolev.toL2CLM hs _ _ (u lam₀)⟫_ℝ)
      lam₀ := by
    rw [hM_eq]; exact hdL2.inner ℝ hdL2
  rw [hdM.deriv, InhomogFracSobolev.toL2CLM_apply, InhomogFracSobolev.toL2CLM_apply,
    real_inner_comm ((u lam₀).toFracSobolev.toLp), ← two_mul, ← h1 χ, harmonicLinearizedForm_self]

/-- **Coercivity of `L_+` on `u₀^{⊥_{L²}}` when `(M ∘ u)'(λ₀) < 0`**. -/
theorem exists_pos_coercive_realForm_of_neg_slope [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    {u : ℝ → HarmonicFracSobolev E hs}
    (hu_branch : ∀ lam < harmonicFirstEigenvalue E hs,
      IsPositiveHarmonicGroundState q lam (u lam))
    (hnd : IsHarmonicNondegenerate q lam₀ (u lam₀))
    (hu_diff : DifferentiableAt ℝ u lam₀)
    (hslope : deriv (fun lam ↦ harmonicMass (u lam)) lam₀ < 0) :
    ∃ c_re : ℝ, 0 < c_re ∧ ∀ v : HarmonicFracSobolev E hs,
      ⟪(u lam₀).toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ = 0 →
      c_re * ‖v‖ ^ 2 ≤ harmonicLinearizedQuadForm q lam₀ (u lam₀) v := by
  obtain ⟨hχ_eq, hM_deriv⟩ := harmonicLinearizedForm_deriv_eq_inner hq hlam₀ hu_branch hu_diff
  have hmorse : HasHarmonicMorseIndexOne q lam₀ (u lam₀) :=
    hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq (hu_branch lam₀ hlam₀).1
  have hχ_neg : harmonicLinearizedQuadForm q lam₀ (u lam₀) (deriv u lam₀) < 0 := by linarith
  have hstrict : ∀ v : HarmonicFracSobolev E hs, v ≠ 0 →
      harmonicL2DualCLM hs (u lam₀) v = 0 →
      0 < harmonicShiftedFormCLM hs lam₀ v v -
        (q - 1) * ∫ x : E, |(u lam₀).toFracSobolev.toLp x| ^ (q - 2) *
          (v.toFracSobolev.toLp x) ^ 2 := fun v hv_ne horth ↦ by
    rw [harmonicShiftedFormCLM_self]
    change 0 < harmonicLinearizedQuadForm q lam₀ (u lam₀) v
    refine harmonicLinearizedQuadForm_pos_of_neg_dir hq hmorse hnd hχ_neg v hv_ne ?_
    rw [hχ_eq v, ← harmonicL2DualCLM_apply]; exact horth
  obtain ⟨c_re, hc_pos, hcoerc⟩ := exists_pos_coercive_of_strict_pos_on_ker hq hlam₀
    (u lam₀) (harmonicL2DualCLM hs (u lam₀)) hstrict
  refine ⟨c_re, hc_pos, fun v horth ↦ ?_⟩
  have h := hcoerc v (by rwa [harmonicL2DualCLM_apply])
  rwa [harmonicShiftedFormCLM_self] at h

/-- **Mass-orthogonal negative direction and coercivity of `L_+` when `(M ∘ u)'(λ₀) > 0`**:
there exists `y ∈ HarmonicFracSobolev E hs` with `⟪u₀, y⟫_{L²} = 0`, `L_+(y, y) < 0`, and `c_y > 0`
such that `c_y ‖v‖² ≤ L_+(v, v)` for all `v` with `L_+(y, v) = 0`. -/
theorem exists_neg_dir_and_coercive_of_pos_slope [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    {u : ℝ → HarmonicFracSobolev E hs}
    (hu_branch : ∀ lam < harmonicFirstEigenvalue E hs,
      IsPositiveHarmonicGroundState q lam (u lam))
    (hnd : IsHarmonicNondegenerate q lam₀ (u lam₀))
    (hu_diff : DifferentiableAt ℝ u lam₀)
    (hslope : 0 < deriv (fun lam ↦ harmonicMass (u lam)) lam₀) :
    ∃ (y : HarmonicFracSobolev E hs) (c_y : ℝ),
      0 < c_y ∧
      ⟪(u lam₀).toFracSobolev.toLp, y.toFracSobolev.toLp⟫_ℝ = 0 ∧
      harmonicLinearizedQuadForm q lam₀ (u lam₀) y < 0 ∧
      ∀ v : HarmonicFracSobolev E hs,
        harmonicLinearizedForm q lam₀ (u lam₀) y v = 0 →
        c_y * ‖v‖ ^ 2 ≤ harmonicLinearizedQuadForm q lam₀ (u lam₀) v := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
  set u₀ := u lam₀
  set χ := deriv u lam₀
  obtain ⟨hχ_eq, hM_deriv⟩ := harmonicLinearizedForm_deriv_eq_inner hq hlam₀ hu_branch hu_diff
  have hmorse : HasHarmonicMorseIndexOne q lam₀ u₀ :=
    hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq (hu_branch lam₀ hlam₀).1
  have hLχχ_pos : 0 < harmonicLinearizedQuadForm q lam₀ u₀ χ := by linarith
  have hinner_uχ : ⟪u₀.toFracSobolev.toLp, χ.toFracSobolev.toLp⟫_ℝ =
      harmonicLinearizedQuadForm q lam₀ u₀ χ := by
    rw [← hχ_eq χ, harmonicLinearizedForm_self]
  let L := harmonicLinearizedCLM hs hq lam₀ u₀
  have hL_apply : ∀ a b, L a b = harmonicLinearizedForm q lam₀ u₀ a b :=
    harmonicLinearizedCLM_apply hs hq lam₀ u₀
  have hL_self : ∀ a, L a a = harmonicLinearizedQuadForm q lam₀ u₀ a := fun a ↦ by
    rw [hL_apply, harmonicLinearizedForm_self]
  set α : ℝ := harmonicMass u₀ / harmonicLinearizedQuadForm q lam₀ u₀ χ
  set y : HarmonicFracSobolev E hs := u₀ - α • χ
  have hy_orth : ⟪u₀.toFracSobolev.toLp, y.toFracSobolev.toLp⟫_ℝ = 0 := by
    simp only [y, InhomogFracSobolev.toFracSobolev_sub, InhomogFracSobolev.toFracSobolev_smul,
      RealFracSobolev.toLp_sub, RealFracSobolev.toLp_smul, inner_sub_right, inner_smul_right,
      hinner_uχ, α]
    rw [← harmonicMass_eq_inner_self, div_mul_cancel₀ _ hLχχ_pos.ne', sub_self]
  have hy_neg : harmonicLinearizedQuadForm q lam₀ u₀ y < 0 := by
    rw [← hL_self]
    simp only [y, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hL_self u₀, hL_self χ, hL_apply χ u₀, hL_apply u₀ χ,
      harmonicLinearizedForm_symm q lam₀ u₀ u₀ χ, hχ_eq u₀, ← harmonicMass_eq_inner_self]
    have hval : harmonicLinearizedQuadForm q lam₀ u₀ u₀ - α * harmonicMass u₀ -
        α * (harmonicMass u₀ - α * harmonicLinearizedQuadForm q lam₀ u₀ χ) =
        harmonicLinearizedQuadForm q lam₀ u₀ u₀ -
          (harmonicMass u₀) ^ 2 / harmonicLinearizedQuadForm q lam₀ u₀ χ := by
      dsimp only [α]; field_simp [hLχχ_pos.ne']; ring
    change harmonicLinearizedQuadForm q lam₀ u₀ u₀ - α * harmonicMass u₀ -
        α * (harmonicMass u₀ - α * harmonicLinearizedQuadForm q lam₀ u₀ χ) < 0
    rw [hval]
    have hsq_nn : 0 ≤ (harmonicMass u₀) ^ 2 / harmonicLinearizedQuadForm q lam₀ u₀ χ := by
      positivity
    linarith [hmorse.1]
  have hstrict : ∀ v : HarmonicFracSobolev E hs, v ≠ 0 → L y v = 0 →
      0 < harmonicShiftedFormCLM hs lam₀ v v -
        (q - 1) * ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2 := by
    intro v hv_ne hLyv
    rw [harmonicShiftedFormCLM_self]
    change 0 < harmonicLinearizedQuadForm q lam₀ u₀ v
    exact harmonicLinearizedQuadForm_pos_of_neg_dir hq hmorse hnd hy_neg v hv_ne
      (by rwa [← hL_apply])
  obtain ⟨c_y, hc_pos, hcoerc⟩ := exists_pos_coercive_of_strict_pos_on_ker hq hlam₀
    u₀ (L y) hstrict
  refine ⟨y, c_y, hc_pos, hy_orth, hy_neg, fun v hLyv ↦ ?_⟩
  have h := hcoerc v (by rwa [hL_apply])
  rwa [harmonicShiftedFormCLM_self] at h

end LPlusCoercivity

end PaperLib.RealFracSobolev
