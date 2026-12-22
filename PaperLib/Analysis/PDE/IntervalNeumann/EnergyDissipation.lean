/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PDE.IntervalNeumann.CosineParseval
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# One-Dimensional Neumann Parabolic Energy Dissipation and `L²` Arc-Length Bound

Defines the one-dimensional Neumann Dirichlet–reaction energy functional
`PaperLib.PDE.neumannEnergy` on `[0, L]` (`0 < L`) and establishes the exact parabolic energy
dissipation identity, `L²` arc-length bound, and convergence of the modified Lyapunov functional
for classical solutions of `u_t - d₁ u_{xx} = f(u) + g(x, t)` with exponentially decaying forcing
`g`, proved via Fourier-cosine modes without assuming mixed derivatives `u_{xt}` under standard
Lean axioms.

## Main definitions

* `PaperLib.PDE.neumannEnergy`, `PaperLib.PDE.neumannEnergy_def`: 1D Neumann energy functional.

## Main results

* `PaperLib.PDE.neumannEnergy_dissipation_and_arcLength`: continuity of `E(t)`, exact energy
  dissipation identity `E(t₂) - E(t₁) = -∫_{t₁}^{t₂} (R(t) + G(t)) dt`, `L²` arc-length bound, and
  monotone convergence of the modified Lyapunov functional `H(t)` to `E_inf`.

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PaperLib.PDE

open MeasureTheory Filter Metric Real Set Topology intervalIntegral
open scoped Real Interval

private abbrev IccZ (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

private lemma ae_ne (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by rw [ae_iff]; simp

private lemma ii_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := (hf.mono (by rw [uIcc_of_le hab])).intervalIntegrable

private lemma hasSum_tendsto_Icc_neg {f : ℤ → ℝ} {s : ℝ} (h : HasSum f s) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ IccZ N, f n) atTop (𝓝 s) :=
  h.comp <| tendsto_atTop_atTop.mpr fun b ↦ ⟨b.sup Int.natAbs, fun N hN x hx ↦ by
    rw [Finset.mem_Icc]
    have h1 : (x.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr ((Finset.le_sup (f :=
      Int.natAbs) hx).trans hN)
    exact ⟨by omega, by omega⟩⟩


private lemma contDiffOn_two_deriv_props {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Icc 0 L)) :
    ContinuousOn v (Icc 0 L) ∧ ContinuousOn (derivWithin v (Icc 0 L)) (Icc 0 L) ∧
      ContinuousOn (derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L)) (Icc 0 L) ∧
      (∀ x ∈ Ioo 0 L, HasDerivAt v (derivWithin v (Icc 0 L) x) x ∧
        derivWithin v (Icc 0 L) x = deriv v x) ∧
      (∀ x ∈ Ioo 0 L, HasDerivAt (derivWithin v (Icc 0 L)) (deriv (deriv v) x) x ∧
        derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L) x = deriv (deriv v) x) := by
  have hu : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have hv1 : ContDiffOn ℝ 1 (derivWithin v (Icc 0 L)) (Icc 0 L) :=
    hv.derivWithin hu (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd1 : ∀ x ∈ Ioo 0 L, HasDerivAt v (derivWithin v (Icc 0 L) x) x ∧
      derivWithin v (Icc 0 L) x = deriv v x := fun x hx ↦ by
    have hda := (hv.differentiableOn (by norm_num) x
      (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact ⟨hda, hda.deriv.symm⟩
  have hd2 : ∀ x ∈ Ioo 0 L, HasDerivAt (derivWithin v (Icc 0 L)) (deriv (deriv v) x) x ∧
      derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L) x = deriv (deriv v) x := fun x hx ↦ by
    have hda := (hv1.differentiableOn (by norm_num) x
      (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hev : derivWithin v (Icc 0 L) =ᶠ[𝓝 x] deriv v :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hd1 y hy).2
    have heq : derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L) x = deriv (deriv v) x := by
      rw [← hda.deriv, hev.deriv_eq]
    exact ⟨heq ▸ hda, heq⟩
  exact ⟨hv.continuousOn, hv1.continuousOn,
    (hv1.derivWithin hu (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn, hd1, hd2⟩


private lemma derivWithin_eq_zero_of_neumann {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv0 : HasDerivWithinAt v 0 (Ici 0) 0) (hvL : HasDerivWithinAt v 0 (Iic L) L) :
    derivWithin v (Icc 0 L) 0 = 0 ∧ derivWithin v (Icc 0 L) L = 0 :=
  ⟨(hv0.mono Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc hL 0 (left_mem_Icc.mpr hL.le)),
   (hvL.mono Icc_subset_Iic_self).derivWithin (uniqueDiffOn_Icc hL L (right_mem_Icc.mpr hL.le))⟩


/-! ### Section 3: Neumann Energy Functional, Dissipation Identity, and `L²` Arc-Length Bound -/

section EnergyDissipation

/-- One-dimensional Neumann energy functional on `[0, L]`:
`E(v) = ∫_0^L (d₁ / 2 * (v'(x))^2 - F(v(x))) dx`. -/
def neumannEnergy (L d₁ : ℝ) (F v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (d₁ / 2 * derivWithin v (Set.Icc 0 L) x ^ 2 - F (v x))

/-- Unfolding formula for `neumannEnergy`. -/
theorem neumannEnergy_def (L d₁ : ℝ) (F v : ℝ → ℝ) :
    neumannEnergy L d₁ F v =
      ∫ x in (0 : ℝ)..L, (d₁ / 2 * derivWithin v (Set.Icc 0 L) x ^ 2 - F (v x)) := by rfl

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_of_ae_cont {L : ℝ} {h hc : ℝ → ℝ} (hcc : ContinuousOn hc (Icc 0 L))
    (heq : ∀ x ∈ Ioo 0 L, h x = hc x) : MemLp h 2 (volume.restrict (Ioc 0 L)) := by
  refine (hcc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
    Ioc_subset_Icc_self 2).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_ne L)] with x hx hxL
  exact (heq x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩).symm

private lemma integrable_sq_of_memLp {L : ℝ} {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioc 0 L))) :
    IntegrableOn (fun x ↦ h x ^ 2) (Ioc 0 L) volume :=
  (hh.integrable_mul hh).congr (Filter.Eventually.of_forall fun x ↦ (sq (h x)).symm)

private lemma integral_sq_le_mul_sq {L C : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioc 0 L))) (hbd : ∀ x ∈ Icc 0 L, |h x| ≤ C) :
    ∫ x in (0 : ℝ)..L, h x ^ 2 ≤ L * C ^ 2 := by
  simpa [intervalIntegral.integral_const, smul_eq_mul] using integral_mono_on hL.le
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 (integrable_sq_of_memLp hh))
    intervalIntegrable_const fun x hx ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2

private lemma sq_sum_inv_mul_le {L : ℝ} (hL : 0 < L) (s : Finset ℤ) (x y : ℤ → ℝ) :
    (∑ n ∈ s, L⁻¹ * x n * y n) ^ 2 ≤ (∑ n ∈ s, L⁻¹ * x n ^ 2) * (∑ n ∈ s, L⁻¹ * y n ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun n ↦ Real.sqrt L⁻¹ * x n)
    (fun n ↦ Real.sqrt L⁻¹ * y n)
  have h1 : ∀ n : ℤ, (Real.sqrt L⁻¹ * x n) * (Real.sqrt L⁻¹ * y n) = L⁻¹ * x n * y n := fun n ↦ by
    rw [show (Real.sqrt L⁻¹ * x n) * (Real.sqrt L⁻¹ * y n) = (Real.sqrt L⁻¹) ^ 2 * x n * y n by
      ring, Real.sq_sqrt (by positivity)]
  have h2 : ∀ (z : ℤ → ℝ) (n : ℤ), (Real.sqrt L⁻¹ * z n) ^ 2 = L⁻¹ * z n ^ 2 := fun z n ↦ by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [h1, h2] using hcs

private lemma integral_deriv_deriv_mul_cos {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Icc 0 L))
    (hv0 : HasDerivWithinAt v 0 (Ici 0) 0) (hvL : HasDerivWithinAt v 0 (Iic L) L) (n : ℤ) :
    ∫ x in (0 : ℝ)..L, deriv (deriv v) x * Real.cos ((n : ℝ) * π * x / L) =
      -((n : ℝ) * π / L) ^ 2 * ∫ x in (0 : ℝ)..L, v x * Real.cos ((n : ℝ) * π * x / L) := by
  let k : ℝ := (n : ℝ) * π / L; let v' : ℝ → ℝ := derivWithin v (Icc 0 L)
  let v'' : ℝ → ℝ := derivWithin v' (Icc 0 L)
  obtain ⟨hv_cont, hv'_cont, hv''_cont, hvd1, hvd2⟩ := contDiffOn_two_deriv_props hL hv
  obtain ⟨hv'0, hv'L⟩ := derivWithin_eq_zero_of_neumann hL hv0 hvL
  have hcos_d : ∀ x, HasDerivAt (fun y : ℝ ↦ Real.cos (k * y)) (-k * Real.sin (k * x)) x :=
    fun x ↦ ((Real.hasDerivAt_cos (k * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul k)).congr_deriv (by ring)
  have hsin_d : ∀ x, HasDerivAt (fun y : ℝ ↦ Real.sin (k * y)) (k * Real.cos (k * x)) x :=
    fun x ↦ ((Real.hasDerivAt_sin (k * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul k)).congr_deriv (by ring)
  have hcongr : ∫ x in (0 : ℝ)..L, deriv (deriv v) x * Real.cos ((n : ℝ) * π * x / L) =
      ∫ x in (0 : ℝ)..L, Real.cos (k * x) * v'' x := by
    refine integral_congr_ae ?_; filter_upwards [ae_ne L] with x hxL hx
    rw [uIoc_of_le hL.le] at hx
    rw [← (hvd2 x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩).2, mul_comm,
      show (n : ℝ) * π * x / L = k * x by dsimp [k]; ring]
  have hibp1 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x ↦ Real.cos (k * x)) (v := v') (u' := fun x ↦ -k * Real.sin (k * x)) (v' := v'')
    (Real.continuous_cos.comp (continuous_const_mul k)).continuousOn (by rwa [uIcc_of_le hL.le])
    (fun x _ ↦ hcos_d x) (fun x hx ↦ by
      have hx' : x ∈ Ioo 0 L := by simpa [min_eq_left hL.le, max_eq_right hL.le] using hx
      dsimp only [v', v'']; rw [(hvd2 x hx').2]; exact (hvd2 x hx').1)
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const_mul k))).intervalIntegrable
      0 L) (ii_Icc hL.le hv''_cont)
  rw [show v' L = 0 from hv'L, show v' 0 = 0 from hv'0, mul_zero, mul_zero, sub_self,
    zero_sub] at hibp1
  have hibp2 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x ↦ Real.sin (k * x)) (v := v) (u' := fun x ↦ k * Real.cos (k * x)) (v' := v')
    (Real.continuous_sin.comp (continuous_const_mul k)).continuousOn (by rwa [uIcc_of_le hL.le])
    (fun x _ ↦ hsin_d x)
    (fun x hx ↦ (hvd1 x (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hx)).1)
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const_mul k))).intervalIntegrable
      0 L) (ii_Icc hL.le hv'_cont)
  have hsinL : Real.sin (k * L) = 0 := by
    rw [show k * L = (n : ℝ) * π by dsimp [k]; field_simp [hL.ne'] ]
    exact Real.sin_int_mul_pi n
  rw [hsinL, zero_mul, mul_zero, Real.sin_zero, zero_mul, sub_self, zero_sub] at hibp2
  have h1 : -∫ x in (0 : ℝ)..L, -k * Real.sin (k * x) * v' x =
      k * ∫ x in (0 : ℝ)..L, Real.sin (k * x) * v' x := by
    rw [show (fun x ↦ -k * Real.sin (k * x) * v' x) = fun x ↦ (-k) * (Real.sin (k * x) * v' x) from
      funext fun x ↦ by ring, intervalIntegral.integral_const_mul]; ring
  have h2 : -∫ x in (0 : ℝ)..L, k * Real.cos (k * x) * v x =
      -k * ∫ x in (0 : ℝ)..L, v x * Real.cos ((n : ℝ) * π * x / L) := by
    rw [show (fun x ↦ k * Real.cos (k * x) * v x) =
        fun x ↦ k * (v x * Real.cos ((n : ℝ) * π * x / L)) from
      funext fun x ↦ by dsimp [k]; ring_nf, intervalIntegral.integral_const_mul]; ring
  rw [hcongr, hibp1, h1, hibp2, h2]; ring

private lemma continuousOn_intervalIntegral_Ici {L T₀ : ℝ} (hL : 0 < L) {Φ : ℝ → ℝ → ℝ}
    (hΦ : ContinuousOn (Function.uncurry Φ) (Icc 0 L ×ˢ Ici T₀)) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..L, Φ x t) (Ici T₀) := fun t₀ ht₀ ↦ by
  have hΦ_K : ContinuousOn (Function.uncurry Φ) (Icc 0 L ×ˢ Icc T₀ (t₀ + 1)) :=
    hΦ.mono (Set.prod_mono Subset.rfl fun t ht ↦ ht.1)
  obtain ⟨pM, _, hpM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.mpr hL.le).prod ⟨t₀, ht₀, by linarith⟩) hΦ_K.abs
  have hcont_s : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..L, Φ x t) (Icc T₀ (t₀ + 1)) := by
    simp_rw [integral_of_le hL.le]
    refine continuousOn_of_dominated (bound := fun _ ↦ |Φ pM.1 pM.2|)
      (fun t ht ↦ ((hΦ_K.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
        ⟨hx, ht⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun t ht ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs]
        exact hpM (show (x, t) ∈ Icc 0 L ×ˢ Icc T₀ (t₀ + 1) from ⟨Ioc_subset_Icc_self hx, ht⟩))
      (integrable_const _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hΦ_K.comp (continuousOn_const.prodMk continuousOn_id)
          (s := Icc T₀ (t₀ + 1)) fun t ht ↦ ⟨Ioc_subset_Icc_self hx, ht⟩)
  exact (hcont_s t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio (t₀ + 1), isOpen_Iio, by simp, fun t ht ↦ ⟨ht.2, le_of_lt ht.1⟩⟩)

private lemma intervalIntegrable_of_tendsto_cont_bdd {T₀ t₁ t₂ C : ℝ} (hT : T₀ ≤ t₁)
    (ht : t₁ ≤ t₂) {S : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hcont : ∀ N : ℕ, ContinuousOn (S N) (Ici T₀))
    (hlim : ∀ t ∈ Icc t₁ t₂, Tendsto (fun N ↦ S N t) atTop (𝓝 (φ t)))
    (hbdd : ∀ t ∈ Icc t₁ t₂, |φ t| ≤ C) : IntervalIntegrable φ volume t₁ t₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine (integrable_const C).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ ((hcont N).mono (show Ioc t₁ t₂ ⊆ Ici T₀ from fun t ht' ↦
        hT.trans ht'.1.le)).aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht' using
          hlim t (Ioc_subset_Icc_self ht'))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  rw [Real.norm_eq_abs]; exact hbdd t (Ioc_subset_Icc_self ht')

private lemma tendsto_atTop_of_antitoneOn_bddBelow {T₁ : ℝ} {H : ℝ → ℝ}
    (hanti : AntitoneOn H (Ici T₁)) (hbdd : ∃ c : ℝ, ∀ t ≥ T₁, c ≤ H t) :
    ∃ E_inf : ℝ, Tendsto H atTop (𝓝 E_inf) := by
  obtain ⟨c, hc⟩ := hbdd; let H' : ℝ → ℝ := fun t ↦ H (max T₁ t)
  refine ⟨⨅ t, H' t, (tendsto_atTop_ciInf
    (fun _ _ hab ↦ hanti (le_max_left _ _) (le_max_left _ _) (max_le_max_left T₁ hab))
    ⟨c, by rintro _ ⟨t, rfl⟩; exact hc _ (le_max_left _ _)⟩).congr' ?_⟩
  filter_upwards [eventually_ge_atTop T₁] with t ht; exact congrArg H (max_eq_right ht)

private lemma hasDerivAt_intervalIntegral_param {L T₁ t C : ℝ} (hL : 0 < L) (ht : T₁ < t)
    {Φ Φ' : ℝ → ℝ → ℝ}
    (hΦ_meas : ∀ s > T₁, AEStronglyMeasurable (Φ s) (volume.restrict (Ioc 0 L)))
    (hΦ_int : IntegrableOn (Φ t) (Ioc 0 L) volume)
    (hΦ'_meas : AEStronglyMeasurable (Φ' t) (volume.restrict (Ioc 0 L)))
    (hbd : ∀ s > T₁, ∀ x ∈ Ioo 0 L, |Φ' s x| ≤ C)
    (hd : ∀ s > T₁, ∀ x ∈ Ioo 0 L, HasDerivAt (fun r ↦ Φ r x) (Φ' s x) s) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..L, Φ s x) (∫ x in (0 : ℝ)..L, Φ' t x) t := by
  simpa only [integral_of_le hL.le] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc 0 L)) (s := Ioi T₁) (x₀ := t) (F := Φ) (F' := Φ')
    (bound := fun _ ↦ C) (isOpen_Ioi.mem_nhds ht)
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hΦ_meas s hs)
    hΦ_int hΦ'_meas
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_ne L)] with
          x hx hxL s hs
        rw [Real.norm_eq_abs]; exact hbd s hs x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩)
    (integrable_const C)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_ne L)] with
          x hx hxL s hs
        exact hd s hs x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩)).2

private lemma dirichlet_diff_of_cosCoeff {L d₁ T₀ T₁ t₁ t₂ K₂ M_ut : ℝ} (hL : 0 < L)
    (hd₁ : 0 < d₁) (hT : T₀ < T₁) (ht₁ : T₁ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hK₂ : 0 ≤ K₂)
    (hMut : 0 ≤ M_ut) {u U : ℝ → ℝ → ℝ} {c q w : ℤ → ℝ → ℝ}
    (hu_reg : ∀ t > T₀, ContDiffOn ℝ 2 (fun y ↦ u y t) (Icc 0 L))
    (hmem_uxx : ∀ t > T₀, MemLp (fun x ↦ deriv (deriv (fun y ↦ u y t)) x) 2
      (volume.restrict (Ioc 0 L)))
    (hmem_U : ∀ t > T₀, MemLp (fun x ↦ U x t) 2 (volume.restrict (Ioc 0 L)))
    (hu_c2 : ∀ t ≥ T₁, ∀ x ∈ Icc 0 L, |deriv (deriv (fun y ↦ u y t)) x| ≤ K₂)
    (hU_bd : ∀ t ≥ T₁, ∀ x ∈ Icc 0 L, |U x t| ≤ M_ut)
    (hc_cont : ∀ n : ℤ, ContinuousOn (c n) (Ici T₀))
    (hq_cont : ∀ n : ℤ, ContinuousOn (q n) (Ici T₀))
    (hw_cont : ∀ n : ℤ, ContinuousOn (w n) (Ici T₀))
    (hc_eq : ∀ n : ℤ, ∀ t > T₀, c n t = ∫ x in (0 : ℝ)..L, u x t * Real.cos ((n : ℝ) * π * x / L))
    (hq_def : ∀ n : ℤ, ∀ t, q n t = -((n : ℝ) * π / L) ^ 2 * c n t)
    (hq_eq : ∀ n : ℤ, ∀ t > T₀,
      ∫ x in (0 : ℝ)..L, deriv (deriv (fun y ↦ u y t)) x * Real.cos ((n : ℝ) * π * x / L) = q n t)
    (hw_eq : ∀ n : ℤ, ∀ t > T₀,
      ∫ x in (0 : ℝ)..L, U x t * Real.cos ((n : ℝ) * π * x / L) = w n t)
    (hc_deriv : ∀ n : ℤ, ∀ t > T₁, HasDerivAt (c n) (w n t) t) :
    ((d₁ / 2) * ∫ x in (0 : ℝ)..L, derivWithin (fun y ↦ u y t₂) (Icc 0 L) x ^ 2) -
        ((d₁ / 2) * ∫ x in (0 : ℝ)..L, derivWithin (fun y ↦ u y t₁) (Icc 0 L) x ^ 2) =
      ∫ t in t₁..t₂, -d₁ * ∫ x in (0 : ℝ)..L, deriv (deriv (fun y ↦ u y t)) x * U x t ∧
      IntervalIntegrable (fun t ↦ -d₁ * ∫ x in (0 : ℝ)..L, deriv (deriv (fun y ↦ u y t)) x * U x t)
        volume t₁ t₂ := by
  have hT01 : T₀ ≤ t₁ := by linarith
  let D_N : ℕ → ℝ → ℝ := fun N t ↦ (d₁ / 2) * ∑ n ∈ IccZ N, L⁻¹ * ((n : ℝ) * π / L) ^ 2 * c n t ^ 2
  let D_N' : ℕ → ℝ → ℝ := fun N t ↦ -d₁ * ∑ n ∈ IccZ N, L⁻¹ * q n t * w n t
  have hDN_cont : ∀ N, ContinuousOn (D_N N) (Ici T₀) := fun N ↦
    continuousOn_const.mul (continuousOn_sum_finset _ fun n _ ↦
      continuousOn_const.mul ((hc_cont n).pow 2))
  have hDN'_cont : ∀ N, ContinuousOn (D_N' N) (Ici T₀) := fun N ↦
    continuousOn_const.mul (continuousOn_sum_finset _ fun n _ ↦
      (continuousOn_const.mul (hq_cont n)).mul (hw_cont n))
  have hDN_diff : ∀ N, D_N N t₂ - D_N N t₁ = ∫ t in t₁..t₂, D_N' N t := fun N ↦ by
    symm; refine integral_eq_sub_of_hasDerivAt_of_le ht₁₂
      ((hDN_cont N).mono fun t ht ↦ hT01.trans ht.1) (fun t ht ↦ ?_)
      (ii_Icc ht₁₂ ((hDN'_cont N).mono fun t ht ↦ hT01.trans ht.1))
    have hsum_d : HasDerivAt (fun s ↦ ∑ n ∈ IccZ N, L⁻¹ * ((n : ℝ) * π / L) ^ 2 * c n s ^ 2)
        (∑ n ∈ IccZ N, L⁻¹ * ((n : ℝ) * π / L) ^ 2 * (2 * c n t * w n t)) t :=
      HasDerivAt.fun_sum fun n _ ↦ by
        have hd := hc_deriv n t (lt_of_le_of_lt ht₁ ht.1)
        exact (by simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring) :
          HasDerivAt (fun s ↦ c n s ^ 2) _ t).const_mul _
    refine (hsum_d.const_mul (d₁ / 2)).congr_deriv ?_
    dsimp only [D_N']; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hq_def n t]; ring
  have hDN_lim : ∀ t > T₀, Tendsto (fun N ↦ D_N N t) atTop
      (𝓝 ((d₁ / 2) * ∫ x in (0 : ℝ)..L, derivWithin (fun y ↦ u y t) (Icc 0 L) x ^ 2)) :=
    fun t ht ↦ ((hasSum_tendsto_Icc_neg
      (hasSum_dirichlet_intervalCosCoeff hL (hu_reg t ht))).const_mul (d₁ / 2)).congr fun N ↦ by
        dsimp only [D_N]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [hc_eq n t ht]
  have hDN'_lim : ∀ t > T₀, Tendsto (fun N ↦ D_N' N t) atTop
      (𝓝 (-d₁ * ∫ x in (0 : ℝ)..L, deriv (deriv (fun y ↦ u y t)) x * U x t)) := fun t ht ↦ by
    simpa only [hq_eq _ t ht, hw_eq _ t ht] using (hasSum_tendsto_Icc_neg
      (hasSum_mul_intervalCosCoeff hL (hmem_uxx t ht) (hmem_U t ht))).const_mul (-d₁)
  have hDN'_bd : ∀ N, ∀ t ∈ Icc t₁ t₂, |D_N' N t| ≤ d₁ * L * K₂ * M_ut := fun N t ht ↦ by
    have htT1 : T₁ ≤ t := ht₁.trans ht.1
    have hhs1 := hasSum_sq_intervalCosCoeff hL (hmem_uxx t (by linarith))
    have hhs2 := hasSum_sq_intervalCosCoeff hL (hmem_U t (by linarith))
    have hs1 : ∑ n ∈ IccZ N, L⁻¹ * q n t ^ 2 ≤ L * K₂ ^ 2 := by
      have h := hhs1.summable.sum_le_tsum (IccZ N) fun _ _ ↦ by positivity
      rw [hhs1.tsum_eq] at h; simp only [hq_eq _ t (by linarith)] at h
      exact h.trans (integral_sq_le_mul_sq hL (hmem_uxx t (by linarith)) (hu_c2 t htT1))
    have hs2 : ∑ n ∈ IccZ N, L⁻¹ * w n t ^ 2 ≤ L * M_ut ^ 2 := by
      have h := hhs2.summable.sum_le_tsum (IccZ N) fun _ _ ↦ by positivity
      rw [hhs2.tsum_eq] at h; simp only [hw_eq _ t (by linarith)] at h
      exact h.trans (integral_sq_le_mul_sq hL (hmem_U t (by linarith)) (hU_bd t htT1))
    have habs : |∑ n ∈ IccZ N, L⁻¹ * q n t * w n t| ≤ L * K₂ * M_ut := by
      have h1 := Real.sqrt_le_sqrt <|
        ((sq_sum_inv_mul_le hL (IccZ N) (fun n ↦ q n t) (fun n ↦ w n t)).trans
          (mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))).trans_eq
            (show L * K₂ ^ 2 * (L * M_ut ^ 2) = (L * K₂ * M_ut) ^ 2 by ring)
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
    dsimp only [D_N']; rw [abs_mul, abs_neg, abs_of_pos hd₁]
    exact (mul_le_mul_of_nonneg_left habs hd₁.le).trans_eq (by ring)
  have hD_int_lim : Tendsto (fun N ↦ ∫ t in t₁..t₂, D_N' N t) atTop
      (𝓝 (∫ t in t₁..t₂, -d₁ * ∫ x in (0 : ℝ)..L, deriv (deriv (fun y ↦ u y t)) x * U x t)) := by
    simp_rw [integral_of_le ht₁₂]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ d₁ * L * K₂ * M_ut)
      (fun N ↦ ((hDN'_cont N).mono (show Ioc t₁ t₂ ⊆ Ici T₀ from fun t ht ↦
        hT01.trans ht.1.le)).aestronglyMeasurable measurableSet_Ioc) (integrable_const _)
      (fun N ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs]; exact hDN'_bd N t (Ioc_subset_Icc_self ht))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
        hDN'_lim t (by linarith [ht.1]))
  have hlhs := (hDN_lim t₂ (by linarith)).sub (hDN_lim t₁ (by linarith))
  simp_rw [hDN_diff] at hlhs
  exact ⟨tendsto_nhds_unique hlhs hD_int_lim,
    intervalIntegrable_of_tendsto_cont_bdd hT01 ht₁₂ hDN'_cont
      (fun t ht ↦ hDN'_lim t (by linarith [ht.1])) (C := d₁ * L * K₂ * M_ut)
      (fun t ht ↦ le_of_tendsto (hDN'_lim t (by linarith [ht.1])).abs
        (Filter.Eventually.of_forall fun N ↦ hDN'_bd N t ht))⟩

private lemma l2_arcLength_of_cosCoeff {L T₀ T₁ t₁ t₂ : ℝ} (hL : 0 < L) (hT : T₀ < T₁)
    (ht₁ : T₁ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) {u U : ℝ → ℝ → ℝ} {c w : ℤ → ℝ → ℝ}
    (hmem_u : ∀ t ≥ T₀, MemLp (fun x ↦ u x t) 2 (volume.restrict (Ioc 0 L)))
    (hmem_U : ∀ t > T₀, MemLp (fun x ↦ U x t) 2 (volume.restrict (Ioc 0 L)))
    (hc_cont : ∀ n : ℤ, ContinuousOn (c n) (Ici T₀))
    (hw_cont : ∀ n : ℤ, ContinuousOn (w n) (Ici T₀))
    (hc_eq : ∀ n : ℤ, ∀ t ≥ T₀, c n t = ∫ x in (0 : ℝ)..L, u x t * Real.cos ((n : ℝ) * π * x / L))
    (hw_eq : ∀ n : ℤ, ∀ t > T₀,
      ∫ x in (0 : ℝ)..L, U x t * Real.cos ((n : ℝ) * π * x / L) = w n t)
    (hc_deriv : ∀ n : ℤ, ∀ t > T₁, HasDerivAt (c n) (w n t) t)
    (hVi : IntervalIntegrable (fun t ↦ Real.sqrt (∫ x in (0 : ℝ)..L, U x t ^ 2)) volume t₁ t₂) :
    Real.sqrt (∫ x in (0 : ℝ)..L, (u x t₂ - u x t₁) ^ 2) ≤
      ∫ t in t₁..t₂, Real.sqrt (∫ x in (0 : ℝ)..L, U x t ^ 2) := by
  have hT01 : T₀ ≤ t₁ := by linarith
  have : IsFiniteMeasure (volume.restrict (Ioc 0 L)) := isFiniteMeasure_restrict.2 (by simp)
  have hcdiff : ∀ n : ℤ, c n t₂ - c n t₁ = ∫ t in t₁..t₂, w n t := fun n ↦
    (integral_eq_sub_of_hasDerivAt_of_le ht₁₂ ((hc_cont n).mono fun t ht ↦ hT01.trans ht.1)
      (fun t ht ↦ hc_deriv n t (lt_of_le_of_lt ht₁ ht.1))
      (ii_Icc ht₁₂ ((hw_cont n).mono fun t ht ↦ hT01.trans ht.1))).symm
  have hSN_le : ∀ N : ℕ, Real.sqrt (∑ n ∈ IccZ N, L⁻¹ * (c n t₂ - c n t₁) ^ 2) ≤
      ∫ t in t₁..t₂, Real.sqrt (∫ x in (0 : ℝ)..L, U x t ^ 2) := fun N ↦ by
    set S_N : ℝ := ∑ n ∈ IccZ N, L⁻¹ * (c n t₂ - c n t₁) ^ 2
    have hSN_nn : 0 ≤ S_N := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hSN_eq : S_N = ∫ t in t₁..t₂, ∑ n ∈ IccZ N, L⁻¹ * (c n t₂ - c n t₁) * w n t := by
      rw [integral_finsetSum (f := fun n t ↦ L⁻¹ * (c n t₂ - c n t₁) * w n t) fun n _ ↦
        ii_Icc ht₁₂ ((continuousOn_const.mul (hw_cont n)).mono fun t ht ↦ hT01.trans ht.1)]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [intervalIntegral.integral_const_mul, ← hcdiff n]; ring
    have hpt_le : ∀ t ∈ Icc t₁ t₂, ∑ n ∈ IccZ N, L⁻¹ * (c n t₂ - c n t₁) * w n t ≤
        Real.sqrt S_N * Real.sqrt (∫ x in (0 : ℝ)..L, U x t ^ 2) := fun t ht ↦ by
      have hhs := hasSum_sq_intervalCosCoeff hL (hmem_U t (by linarith [ht.1]))
      have hle_V2 : ∑ n ∈ IccZ N, L⁻¹ * w n t ^ 2 ≤ ∫ x in (0 : ℝ)..L, U x t ^ 2 := by
        have h := hhs.summable.sum_le_tsum (IccZ N) fun _ _ ↦ by positivity
        rw [hhs.tsum_eq] at h; simpa only [hw_eq _ t (by linarith [ht.1])] using h
      have hsq_le : (∑ n ∈ IccZ N, L⁻¹ * (c n t₂ - c n t₁) * w n t) ^ 2 ≤
          (Real.sqrt S_N * Real.sqrt (∫ x in (0 : ℝ)..L, U x t ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hSN_nn,
          Real.sq_sqrt (integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)]
        exact (sq_sum_inv_mul_le hL (IccZ N) (fun n ↦ c n t₂ - c n t₁) (fun n ↦ w n t)).trans
          (mul_le_mul_of_nonneg_left hle_V2 hSN_nn)
      exact (le_abs_self _).trans <| by
        have h := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h
    have hSN_le_mul : S_N ≤
        Real.sqrt S_N * ∫ t in t₁..t₂, Real.sqrt (∫ x in (0 : ℝ)..L, U x t ^ 2) :=
      hSN_eq.le.trans <| (integral_mono_on ht₁₂ (ii_Icc ht₁₂ ((continuousOn_sum_finset _ fun n _ ↦
        continuousOn_const.mul (hw_cont n)).mono fun t ht ↦ hT01.trans ht.1))
        (hVi.const_mul _) hpt_le).trans_eq (intervalIntegral.integral_const_mul _ _)
    rcases hSN_nn.eq_or_lt with h0 | hpos
    · rw [← h0, Real.sqrt_zero]; exact integral_nonneg ht₁₂ fun _ _ ↦ Real.sqrt_nonneg _
    · refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.mpr hpos); rwa [Real.mul_self_sqrt hSN_nn]
  have hlim_diff : Tendsto (fun N : ℕ ↦ Real.sqrt (∑ n ∈ IccZ N, L⁻¹ * (c n t₂ - c n t₁) ^ 2))
      atTop (𝓝 (Real.sqrt (∫ x in (0 : ℝ)..L, (u x t₂ - u x t₁) ^ 2))) := by
    refine ((Real.continuous_sqrt.tendsto _).comp (hasSum_tendsto_Icc_neg
      (hasSum_sq_intervalCosCoeff hL ((hmem_u t₂ (by linarith)).sub
        (hmem_u t₁ (by linarith)))))).congr fun N ↦
      congrArg Real.sqrt (Finset.sum_congr rfl fun n _ ↦ ?_)
    congr 2
    have hcos_u : ContinuousOn (fun x : ℝ ↦ Real.cos ((n : ℝ) * π * x / L)) [[0, L]] :=
      (Real.continuous_cos.comp (by fun_prop)).continuousOn
    rw [hc_eq n t₂ (by linarith), hc_eq n t₁ (by linarith)]
    dsimp only [Pi.sub_apply]; simp_rw [sub_mul]
    exact integral_sub (((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2
      ((hmem_u t₂ (by linarith)).integrable one_le_two)).mul_continuousOn hcos_u)
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2
        ((hmem_u t₁ (by linarith)).integrable one_le_two)).mul_continuousOn hcos_u)
  exact le_of_tendsto hlim_diff (Filter.Eventually.of_forall hSN_le)

private lemma continuousOn_of_dissipation_bdd {T₁ C : ℝ} (hC : 0 ≤ C) {E R G : ℝ → ℝ}
    (hRG : ∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ →
      IntervalIntegrable R volume t₁ t₂ ∧ IntervalIntegrable G volume t₁ t₂)
    (hdiss : ∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ → E t₂ - E t₁ = -∫ t in t₁..t₂, (R t + G t))
    (hbdd : ∀ t ≥ T₁, |R t + G t| ≤ C) : ContinuousOn E (Ici T₁) :=
  ((lipschitzOnWith_iff_dist_le_mul (K := Real.toNNReal C)).mpr fun t₁ ht₁ t₂ ht₂ ↦ by
    wlog ht₁₂ : t₁ ≤ t₂ generalizing t₁ t₂
    · rw [dist_comm (E t₁), dist_comm t₁]; exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge ht₁₂)
    obtain ⟨hRi, hGi⟩ := hRG t₁ t₂ ht₁ ht₁₂
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (E t₁), hdiss t₁ t₂ ht₁ ht₁₂, abs_neg,
      abs_sub_comm t₁, abs_of_nonneg (sub_nonneg.mpr ht₁₂), Real.coe_toNNReal C hC]
    exact (abs_integral_le_integral_abs ht₁₂).trans <|
      (integral_mono_on ht₁₂ (hRi.add hGi).abs intervalIntegrable_const fun t ht ↦
        hbdd t (ht₁.trans ht.1)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])).continuousOn

private lemma modified_lyapunov_of_dissipation {L T₀ T₁ C_g μ c_bd : ℝ} (hL : 0 < L)
    (hT : T₀ < T₁) (hμ : 0 < μ) {A g : ℝ → ℝ → ℝ} {E : ℝ → ℝ}
    (hmem_A : ∀ t > T₀, MemLp (fun x ↦ A x t) 2 (volume.restrict (Ioc 0 L)))
    (hmem_g : ∀ t ≥ T₀, MemLp (fun x ↦ g x t) 2 (volume.restrict (Ioc 0 L)))
    (hg_decay : ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, |g x t| ≤ C_g * Real.exp (-μ * t))
    (hRG : ∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ →
      IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..L, A x t ^ 2) volume t₁ t₂ ∧
      IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..L, A x t * g x t) volume t₁ t₂)
    (hdiss : ∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ →
      E t₂ - E t₁ = -∫ t in t₁..t₂, ((∫ x in (0 : ℝ)..L, A x t ^ 2) +
        ∫ x in (0 : ℝ)..L, A x t * g x t))
    (hE_ge : ∀ t ≥ T₁, c_bd ≤ E t) :
    ∃ E_inf : ℝ,
      let H := fun t ↦ E t + (L * C_g ^ 2 / (4 * μ)) * Real.exp (-2 * μ * t)
      AntitoneOn H (Ici T₁) ∧ Tendsto H atTop (𝓝 E_inf) ∧ Tendsto E atTop (𝓝 E_inf) ∧
        ∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ →
          H t₂ - H t₁ ≤ -(1 / 2 : ℝ) * ∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L, A x t ^ 2 := by
  let R : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, A x t ^ 2
  let G : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, A x t * g x t
  let H : ℝ → ℝ := fun t ↦ E t + (L * C_g ^ 2 / (4 * μ)) * Real.exp (-2 * μ * t)
  have hHT : ENNReal.HolderTriple 2 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
  have hH_diss : ∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ → H t₂ - H t₁ ≤ -(1 / 2 : ℝ) * ∫ t in t₁..t₂, R t :=
    fun t₁ t₂ ht₁ ht₁₂ ↦ by
      obtain ⟨hRi, hGi⟩ := hRG t₁ t₂ ht₁ ht₁₂
      have hexp_ii : IntervalIntegrable (fun t ↦ (L * C_g ^ 2 / 2) * Real.exp (-2 * μ * t))
          volume t₁ t₂ :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const_mul _))).intervalIntegrable t₁ t₂
      have hexp_int : ∫ t in t₁..t₂, (L * C_g ^ 2 / 2) * Real.exp (-2 * μ * t) =
          (L * C_g ^ 2 / (4 * μ)) * (Real.exp (-2 * μ * t₁) - Real.exp (-2 * μ * t₂)) := by
        have hd : ∀ t : ℝ, HasDerivAt
            (fun s ↦ -(L * C_g ^ 2 / (4 * μ)) * Real.exp (-2 * μ * s))
            ((L * C_g ^ 2 / 2) * Real.exp (-2 * μ * t)) t := fun t ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ -2 * μ * s) (-2 * μ) t := by
            simpa [mul_assoc] using (hasDerivAt_id t).const_mul (-2 * μ)
          exact (((Real.hasDerivAt_exp (-2 * μ * t)).comp t hlin).const_mul
            (-(L * C_g ^ 2 / (4 * μ)))).congr_deriv (by field_simp [hμ.ne']; ring)
        linarith [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hexp_ii]
      have hpt : ∀ t ∈ Icc t₁ t₂, -(R t + G t) ≤
          -(1 / 2 : ℝ) * R t + (L * C_g ^ 2 / 2) * Real.exp (-2 * μ * t) := fun t ht ↦ by
        have ht0 : T₀ < t := by linarith [ht.1]
        have hiA2 : IntervalIntegrable (fun x ↦ A x t ^ 2) volume 0 L :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2
            (integrable_sq_of_memLp (hmem_A t ht0))
        have hiAg : IntervalIntegrable (fun x ↦ A x t * g x t) volume 0 L :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2
            ((hmem_A t ht0).integrable_mul (hmem_g t ht0.le))
        have hneg : IntervalIntegrable (fun x ↦ -(A x t ^ 2 + A x t * g x t)) volume 0 L :=
          (hiA2.add hiAg).neg
        have hle := integral_mono_on hL.le hneg ((hiA2.const_mul (-(1 / 2 : ℝ))).add
          (intervalIntegrable_const (c := (C_g ^ 2 / 2) * Real.exp (-2 * μ * t)))) fun x hx ↦ by
            have hg2 : g x t ^ 2 ≤ C_g ^ 2 * Real.exp (-2 * μ * t) := by
              have h1 := pow_le_pow_left₀ (abs_nonneg _) (hg_decay t ht0.le x hx) 2
              rw [sq_abs, mul_pow, ← exp_natCast_mul] at h1; exact h1.trans_eq (by congr 2; ring)
            nlinarith [sq_nonneg (A x t + g x t)]
        rw [intervalIntegral.integral_neg, integral_add hiA2 hiAg,
          integral_add (hiA2.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
          sub_zero] at hle
        dsimp only [R, G]; linarith
      have hneg_RG : IntervalIntegrable (fun t ↦ -(R t + G t)) volume t₁ t₂ := (hRi.add hGi).neg
      have hint_le := integral_mono_on ht₁₂ hneg_RG
        ((hRi.const_mul (-(1 / 2 : ℝ))).add hexp_ii) hpt
      rw [intervalIntegral.integral_neg, integral_add (hRi.const_mul _) hexp_ii,
        intervalIntegral.integral_const_mul, hexp_int, ← hdiss t₁ t₂ ht₁ ht₁₂] at hint_le
      dsimp only [H]; linarith
  have hH_anti : AntitoneOn H (Ici T₁) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
    have : 0 ≤ ∫ t in t₁..t₂, R t :=
      integral_nonneg ht₁₂ fun _ _ ↦ integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
    linarith [hH_diss t₁ t₂ ht₁ ht₁₂]
  obtain ⟨E_inf, hH_lim⟩ := tendsto_atTop_of_antitoneOn_bddBelow hH_anti ⟨c_bd, fun t ht ↦ by
    have : 0 ≤ (L * C_g ^ 2 / (4 * μ)) * Real.exp (-2 * μ * t) := by positivity
    dsimp only [H]; linarith [hE_ge t ht]⟩
  have hexp_zero : Tendsto (fun t ↦ (L * C_g ^ 2 / (4 * μ)) * Real.exp (-2 * μ * t)) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)).const_mul (L * C_g ^ 2 / (4 * μ))
  exact ⟨E_inf, hH_anti, hH_lim,
    by simpa only [sub_zero] using (hH_lim.sub hexp_zero).congr fun t ↦ by dsimp only [H]; ring,
    hH_diss⟩

/-- **Parabolic energy dissipation identity, `L²` arc-length bound, and Lyapunov convergence.**
For a classical solution `u` of `u_t - d₁ u_{xx} = f(u) + g(x, t)` on `[0, L] × [T₀, ∞)` with
homogeneous Neumann boundary conditions, uniform `C²` bound `|u_{xx}| ≤ K₂` for `t ≥ T₀ + 1`, and
exponentially decaying forcing `|g(x, t)| ≤ C_g exp(-μ t)`, establishes continuity of the energy
`E(t)`, interval integrability of `R, G, V`, the exact energy dissipation identity
`E(t₂) - E(t₁) = -∫_{t₁}^{t₂} (R(t) + G(t)) dt` (without assuming `u_{xt}`), the `L²` arc-length
bound `‖u(·, t₂) - u(·, t₁)‖_{L²} ≤ ∫_{t₁}^{t₂} V`, and monotonicity and convergence of the
modified Lyapunov functional `H(t) = E(t) + (L C_g² / (4 μ)) exp(-2 μ t)` to `E_inf`. -/
theorem neumannEnergy_dissipation_and_arcLength
    {L d₁ T₀ m M δ C_g μ K₂ : ℝ} {f F : ℝ → ℝ} {g u : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hd₁ : 0 < d₁) (hT₀ : 0 ≤ T₀) (hmM : m ≤ M) (hδ : 0 < δ)
    (hC_g : 0 ≤ C_g) (hμ : 0 < μ) (hK₂ : 0 ≤ K₂)
    (hf_cont : ContinuousOn f (Set.Ioo (m - δ) (M + δ)))
    (hF_deriv : ∀ s ∈ Set.Ioo (m - δ) (M + δ), HasDerivAt F (f s) s)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 L ×ˢ Set.Ici T₀))
    (hg_cont : ContinuousOn (Function.uncurry g) (Set.Icc 0 L ×ˢ Set.Ici T₀))
    (hu_bds : ∀ t ≥ T₀, ∀ x ∈ Set.Icc 0 L, m ≤ u x t ∧ u x t ≤ M)
    (hu_reg : ∀ t > T₀, ContDiffOn ℝ 2 (fun y ↦ u y t) (Set.Icc 0 L))
    (hu_pde : ∀ t > T₀, ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (u x) t ∧
      deriv (u x) t - d₁ * deriv (deriv (fun y ↦ u y t)) x = f (u x t) + g x t)
    (hu_bc : ∀ t > T₀, HasDerivWithinAt (fun y ↦ u y t) 0 (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ u y t) 0 (Set.Iic L) L)
    (hu_c2 : ∀ t ≥ T₀ + 1, ∀ x ∈ Set.Icc 0 L, |deriv (deriv (fun y ↦ u y t)) x| ≤ K₂)
    (hg_decay : ∀ t ≥ T₀, ∀ x ∈ Set.Icc 0 L, |g x t| ≤ C_g * Real.exp (-μ * t)) :
    let T₁ := T₀ + 1
    let E := fun t ↦ neumannEnergy L d₁ F (fun y ↦ u y t)
    let A := fun x t ↦ d₁ * deriv (deriv (fun y ↦ u y t)) x + f (u x t)
    let R := fun t ↦ ∫ x in (0 : ℝ)..L, A x t ^ 2
    let G := fun t ↦ ∫ x in (0 : ℝ)..L, A x t * g x t
    let V := fun t ↦ Real.sqrt (∫ x in (0 : ℝ)..L, (A x t + g x t) ^ 2)
    ContinuousOn E (Set.Ici T₁) ∧
      (∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ →
        IntervalIntegrable R MeasureTheory.volume t₁ t₂ ∧
        IntervalIntegrable G MeasureTheory.volume t₁ t₂ ∧
        IntervalIntegrable V MeasureTheory.volume t₁ t₂) ∧
      (∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ → E t₂ - E t₁ = -∫ t in t₁..t₂, (R t + G t)) ∧
      (∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ →
        Real.sqrt (∫ x in (0 : ℝ)..L, (u x t₂ - u x t₁) ^ 2) ≤ ∫ t in t₁..t₂, V t) ∧
      ∃ E_inf : ℝ,
        let H := fun t ↦ E t + (L * C_g ^ 2 / (4 * μ)) * Real.exp (-2 * μ * t)
        AntitoneOn H (Set.Ici T₁) ∧
          Filter.Tendsto H Filter.atTop (nhds E_inf) ∧
          Filter.Tendsto E Filter.atTop (nhds E_inf) ∧
          ∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ → H t₂ - H t₁ ≤ -(1 / 2 : ℝ) * ∫ t in t₁..t₂, R t := by
  let T₁ : ℝ := T₀ + 1; let E : ℝ → ℝ := fun t ↦ neumannEnergy L d₁ F (fun y ↦ u y t)
  let A : ℝ → ℝ → ℝ := fun x t ↦ d₁ * deriv (deriv (fun y ↦ u y t)) x + f (u x t)
  let R : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, A x t ^ 2
  let G : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, A x t * g x t
  let V : ℝ → ℝ := fun t ↦ Real.sqrt (∫ x in (0 : ℝ)..L, (A x t + g x t) ^ 2)
  have hT01_lt : T₀ < T₁ := by dsimp only [T₁]; linarith
  have hIcc_sub : Icc m M ⊆ Ioo (m - δ) (M + δ) := fun _ hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hf_Icc : ContinuousOn f (Icc m M) := hf_cont.mono hIcc_sub
  have hF_Icc : ContinuousOn F (Icc m M) := fun s hs ↦
    (hF_deriv s (hIcc_sub hs)).continuousAt.continuousWithinAt
  obtain ⟨sf, _, hsf_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hmM) hf_Icc.abs
  obtain ⟨sF, _, hsF_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hmM) hF_Icc.abs
  set M_f : ℝ := |f sf|; set M_F : ℝ := |F sF|; set M_A : ℝ := d₁ * K₂ + M_f
  set M_ut : ℝ := M_A + C_g
  have hMf_nn : 0 ≤ M_f := abs_nonneg _; have hMA_nn : 0 ≤ M_A := by positivity
  have hMut_nn : 0 ≤ M_ut := by positivity
  have hf_bd : ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, |f (u x t)| ≤ M_f := fun t ht x hx ↦
    hsf_max (hu_bds t ht x hx)
  have hF_bd : ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, |F (u x t)| ≤ M_F := fun t ht x hx ↦
    hsF_max (hu_bds t ht x hx)
  have hg_bd : ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, |g x t| ≤ C_g := fun t ht x hx ↦
    (hg_decay t ht x hx).trans <| by
      have := Real.exp_le_one_iff.mpr (show -μ * t ≤ 0 by nlinarith [hT₀, hμ, ht]); nlinarith [hC_g]
  have hA_bd : ∀ t ≥ T₁, ∀ x ∈ Icc 0 L, |A x t| ≤ M_A := fun t ht x hx ↦
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_of_pos hd₁]
      exact add_le_add (mul_le_mul_of_nonneg_left (hu_c2 t ht x hx) hd₁.le)
        (hf_bd t (by linarith) x hx)
  have hAg_bd : ∀ t ≥ T₁, ∀ x ∈ Icc 0 L, |A x t + g x t| ≤ M_ut := fun t ht x hx ↦
    (abs_add_le _ _).trans (add_le_add (hA_bd t ht x hx) (hg_bd t (by linarith) x hx))
  have hut_eq : ∀ t > T₀, ∀ x ∈ Ioo 0 L, deriv (u x) t = A x t + g x t := fun t ht x hx ↦ by
    linarith [(hu_pde t ht x hx).2]
  have hfu_cont : ContinuousOn (Function.uncurry fun x t ↦ f (u x t)) (Icc 0 L ×ˢ Ici T₀) :=
    hf_Icc.comp hu_cont fun p hp ↦ hu_bds p.2 hp.2 p.1 hp.1
  have hFu_cont : ContinuousOn (Function.uncurry fun x t ↦ F (u x t)) (Icc 0 L ×ˢ Ici T₀) :=
    hF_Icc.comp hu_cont fun p hp ↦ hu_bds p.2 hp.2 p.1 hp.1
  have hslice : ∀ {Φ : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry Φ) (Icc 0 L ×ˢ Ici T₀) →
      ∀ t ≥ T₀, MemLp (fun x ↦ Φ x t) 2 (volume.restrict (Ioc 0 L)) := fun hΦ t ht ↦
    memLp_of_ae_cont (hΦ.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht⟩)
      fun _ _ ↦ rfl
  have hmem_u := hslice hu_cont; have hmem_fu := hslice hfu_cont; have hmem_g := hslice hg_cont
  have hmem_uxx : ∀ t > T₀, MemLp (fun x ↦ deriv (deriv (fun y ↦ u y t)) x) 2
      (volume.restrict (Ioc 0 L)) := fun t ht ↦ by
    obtain ⟨_, _, hv2, _, hvd2⟩ := contDiffOn_two_deriv_props hL (hu_reg t ht)
    exact memLp_of_ae_cont hv2 fun x hx ↦ (hvd2 x hx).2.symm
  have hmem_A : ∀ t > T₀, MemLp (fun x ↦ A x t) 2 (volume.restrict (Ioc 0 L)) := fun t ht ↦
    ((hmem_uxx t ht).const_mul d₁).add (hmem_fu t ht.le)
  have hmem_Ag : ∀ t > T₀, MemLp (fun x ↦ A x t + g x t) 2 (volume.restrict (Ioc 0 L)) :=
    fun t ht ↦ (hmem_A t ht).add (hmem_g t ht.le)
  have hHT : ENNReal.HolderTriple 2 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
  have hii_mul : ∀ {h₁ h₂ : ℝ → ℝ}, MemLp h₁ 2 (volume.restrict (Ioc 0 L)) →
      MemLp h₂ 2 (volume.restrict (Ioc 0 L)) →
      IntervalIntegrable (fun x ↦ h₁ x * h₂ x) volume 0 L :=
    fun hh₁ hh₂ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 (hh₁.integrable_mul hh₂)
  have habs_mul_int : ∀ {h₁ h₂ : ℝ → ℝ} {C₁ C₂ : ℝ}, 0 ≤ C₁ →
      MemLp h₁ 2 (volume.restrict (Ioc 0 L)) → MemLp h₂ 2 (volume.restrict (Ioc 0 L)) →
      (∀ x ∈ Icc 0 L, |h₁ x| ≤ C₁) → (∀ x ∈ Icc 0 L, |h₂ x| ≤ C₂) →
      |∫ x in (0 : ℝ)..L, h₁ x * h₂ x| ≤ L * (C₁ * C₂) := fun hC₁ hh₁ hh₂ hb₁ hb₂ ↦
    (abs_integral_le_integral_abs hL.le).trans <|
      (integral_mono_on hL.le (hii_mul hh₁ hh₂).abs intervalIntegrable_const fun x hx ↦ by
        rw [abs_mul]; exact mul_le_mul (hb₁ x hx) (hb₂ x hx) (abs_nonneg _) hC₁).trans_eq
        (by simp [intervalIntegral.integral_const, smul_eq_mul]; ring)
  let c : ℤ → ℝ → ℝ := fun n t ↦ ∫ x in (0 : ℝ)..L, u x t * Real.cos ((n : ℝ) * π * x / L)
  let f_hat : ℤ → ℝ → ℝ := fun n t ↦ ∫ x in (0 : ℝ)..L, f (u x t) * Real.cos ((n : ℝ) * π * x / L)
  let b : ℤ → ℝ → ℝ := fun n t ↦ ∫ x in (0 : ℝ)..L, g x t * Real.cos ((n : ℝ) * π * x / L)
  let q : ℤ → ℝ → ℝ := fun n t ↦ -((n : ℝ) * π / L) ^ 2 * c n t
  let a : ℤ → ℝ → ℝ := fun n t ↦ d₁ * q n t + f_hat n t
  have hcos_c : ∀ n : ℤ, ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos ((n : ℝ) * π * p.1 / L))
      (Icc 0 L ×ˢ Ici T₀) := fun n ↦
    (Real.continuous_cos.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ _)).continuousOn
  have hc_cont : ∀ n, ContinuousOn (c n) (Ici T₀) := fun n ↦
    continuousOn_intervalIntegral_Ici hL (hu_cont.mul (hcos_c n))
  have hf_hat_cont : ∀ n, ContinuousOn (f_hat n) (Ici T₀) := fun n ↦
    continuousOn_intervalIntegral_Ici hL (hfu_cont.mul (hcos_c n))
  have hb_cont : ∀ n, ContinuousOn (b n) (Ici T₀) := fun n ↦
    continuousOn_intervalIntegral_Ici hL (hg_cont.mul (hcos_c n))
  have hq_cont : ∀ n, ContinuousOn (q n) (Ici T₀) := fun n ↦ continuousOn_const.mul (hc_cont n)
  have ha_cont : ∀ n, ContinuousOn (a n) (Ici T₀) := fun n ↦
    (continuousOn_const.mul (hq_cont n)).add (hf_hat_cont n)
  have hq_eq : ∀ n : ℤ, ∀ t > T₀,
      ∫ x in (0 : ℝ)..L, deriv (deriv (fun y ↦ u y t)) x * Real.cos ((n : ℝ) * π * x / L) = q n t :=
    fun n t ht ↦ integral_deriv_deriv_mul_cos hL (hu_reg t ht) (hu_bc t ht).1 (hu_bc t ht).2 n
  have hmem_cos : ∀ n : ℤ, MemLp (fun x : ℝ ↦ Real.cos ((n : ℝ) * π * x / L)) 2
      (volume.restrict (Ioc 0 L)) := fun n ↦
    memLp_of_ae_cont (Real.continuous_cos.comp (by fun_prop)).continuousOn fun _ _ ↦ rfl
  have ha_eq : ∀ n : ℤ, ∀ t > T₀,
      ∫ x in (0 : ℝ)..L, A x t * Real.cos ((n : ℝ) * π * x / L) = a n t := fun n t ht ↦ by
    simp_rw [A, add_mul]
    rw [integral_add (hii_mul ((hmem_uxx t ht).const_mul d₁) (hmem_cos n))
      (hii_mul (hmem_fu t ht.le) (hmem_cos n)),
      show (fun x ↦ d₁ * deriv (deriv (fun y ↦ u y t)) x * Real.cos ((n : ℝ) * π * x / L)) =
        fun x ↦ d₁ * (deriv (deriv (fun y ↦ u y t)) x * Real.cos ((n : ℝ) * π * x / L)) from
        funext fun x ↦ by ring, intervalIntegral.integral_const_mul, hq_eq n t ht]
  have hab_eq : ∀ n : ℤ, ∀ t > T₀,
      ∫ x in (0 : ℝ)..L, (A x t + g x t) * Real.cos ((n : ℝ) * π * x / L) = a n t + b n t :=
    fun n t ht ↦ by
      simp_rw [add_mul]
      rw [integral_add (hii_mul (hmem_A t ht) (hmem_cos n))
        (hii_mul (hmem_g t ht.le) (hmem_cos n)), ha_eq n t ht]
  have hc_deriv : ∀ n : ℤ, ∀ t > T₁, HasDerivAt (c n) (a n t + b n t) t := fun n t ht ↦ by
    refine (hasDerivAt_intervalIntegral_param hL ht
      (Φ := fun s x ↦ u x s * Real.cos ((n : ℝ) * π * x / L))
      (Φ' := fun s x ↦ deriv (u x) s * Real.cos ((n : ℝ) * π * x / L)) (C := M_ut)
      (fun s hs ↦ (hmem_u s (by linarith)).aestronglyMeasurable.mul
        (hmem_cos n).aestronglyMeasurable) ((hmem_u t (by linarith)).integrable_mul (hmem_cos n))
      (((hmem_Ag t (by linarith)).aestronglyMeasurable.mul (hmem_cos n).aestronglyMeasurable).congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_ne L)] with
              x hx hxL
            simp only [Pi.mul_apply]
            rw [hut_eq t (by linarith) x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩]))
      (fun s hs x hx ↦ by
        rw [hut_eq s (by linarith) x hx, abs_mul]
        exact (mul_le_mul (hAg_bd s hs.le x (Ioo_subset_Icc_self hx)) (Real.abs_cos_le_one _)
          (abs_nonneg _) hMut_nn).trans_eq (mul_one _))
      (fun s hs x hx ↦ (hu_pde s (by linarith) x hx).1.hasDerivAt.mul_const _)).congr_deriv ?_
    rw [← hab_eq n t (by linarith)]; refine integral_congr_ae ?_
    filter_upwards [ae_ne L] with x hxL hx
    rw [uIoc_of_le hL.le] at hx; rw [hut_eq t (by linarith) x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩]
  let P : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, F (u x t)
  have hP_cont : ContinuousOn P (Ici T₀) := continuousOn_intervalIntegral_Ici hL hFu_cont
  have hP_deriv : ∀ t > T₁, HasDerivAt P (∫ x in (0 : ℝ)..L, f (u x t) * (A x t + g x t)) t :=
    fun t ht ↦ by
      refine (hasDerivAt_intervalIntegral_param hL ht (Φ := fun s x ↦ F (u x s))
        (Φ' := fun s x ↦ f (u x s) * deriv (u x) s) (C := M_f * M_ut)
        (fun s hs ↦ ((hFu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
          ⟨hx, hT01_lt.le.trans hs.le⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc)
        (((hFu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
          ⟨hx, hT01_lt.le.trans ht.le⟩).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (((hmem_fu t (by linarith)).aestronglyMeasurable.mul
          (hmem_Ag t (by linarith)).aestronglyMeasurable).congr
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_ne L)] with
                x hx hxL
              simp only [Pi.mul_apply]
              rw [hut_eq t (by linarith) x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩]))
        (fun s hs x hx ↦ by
          rw [hut_eq s (by linarith) x hx, abs_mul]
          exact mul_le_mul (hf_bd s (by linarith) x (Ioo_subset_Icc_self hx))
            (hAg_bd s hs.le x (Ioo_subset_Icc_self hx)) (abs_nonneg _) hMf_nn)
        (fun s hs x hx ↦ (hF_deriv (u x s) (hIcc_sub (hu_bds s (by linarith) x
          (Ioo_subset_Icc_self hx)))).comp s
          (hu_pde s (by linarith) x hx).1.hasDerivAt)).congr_deriv ?_
      refine integral_congr_ae ?_; filter_upwards [ae_ne L] with x hxL hx
      rw [uIoc_of_le hL.le] at hx; rw [hut_eq t (by linarith) x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩]
  have hR_bdd : ∀ t ≥ T₁, |R t| ≤ L * M_A ^ 2 := fun t ht ↦ by
    rw [abs_of_nonneg (integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)]
    exact integral_sq_le_mul_sq hL (hmem_A t (by linarith)) (hA_bd t ht)
  have hG_bdd : ∀ t ≥ T₁, |G t| ≤ L * (M_A * C_g) := fun t ht ↦
    habs_mul_int hMA_nn (hmem_A t (by linarith)) (hmem_g t (by linarith)) (hA_bd t ht)
      (hg_bd t (by linarith))
  have hV_bdd : ∀ t ≥ T₁, |V t| ≤ Real.sqrt L * M_ut := fun t ht ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (integral_sq_le_mul_sq hL (hmem_Ag t (by linarith))
      (hAg_bd t ht))).trans_eq (by rw [Real.sqrt_mul hL.le, Real.sqrt_sq hMut_nn])
  have hInt_RGV : ∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ →
      IntervalIntegrable R volume t₁ t₂ ∧ IntervalIntegrable G volume t₁ t₂ ∧
      IntervalIntegrable V volume t₁ t₂ := fun t₁ t₂ ht₁ ht₁₂ ↦
    ⟨intervalIntegrable_of_tendsto_cont_bdd (by linarith) ht₁₂
        (S := fun N t ↦ ∑ n ∈ IccZ N, L⁻¹ * a n t ^ 2)
        (fun N ↦ continuousOn_sum_finset _ fun n _ ↦ continuousOn_const.mul ((ha_cont n).pow 2))
        (fun t ht ↦ by simpa only [ha_eq _ t (by linarith [ht.1])] using
          hasSum_tendsto_Icc_neg (hasSum_sq_intervalCosCoeff hL (hmem_A t (by linarith [ht.1]))))
        (fun t ht ↦ hR_bdd t (ht₁.trans ht.1)),
     intervalIntegrable_of_tendsto_cont_bdd (by linarith) ht₁₂
        (S := fun N t ↦ ∑ n ∈ IccZ N, L⁻¹ * a n t * b n t)
        (fun N ↦ continuousOn_sum_finset _ fun n _ ↦
          (continuousOn_const.mul (ha_cont n)).mul (hb_cont n))
        (fun t ht ↦ by
          simpa only [ha_eq _ t (by linarith [ht.1])] using hasSum_tendsto_Icc_neg
            (hasSum_mul_intervalCosCoeff hL (hmem_A t (by linarith [ht.1]))
              (hmem_g t (by linarith [ht.1]))))
        (fun t ht ↦ hG_bdd t (ht₁.trans ht.1)),
     intervalIntegrable_of_tendsto_cont_bdd (by linarith) ht₁₂
        (S := fun N t ↦ Real.sqrt (∑ n ∈ IccZ N, L⁻¹ * (a n t + b n t) ^ 2))
        (fun N ↦ (continuousOn_sum_finset _ fun n _ ↦
          continuousOn_const.mul (((ha_cont n).add (hb_cont n)).pow 2)).sqrt)
        (fun t ht ↦ (Real.continuous_sqrt.tendsto _).comp <| by
          simpa only [hab_eq _ t (by linarith [ht.1])] using hasSum_tendsto_Icc_neg
            (hasSum_sq_intervalCosCoeff hL (hmem_Ag t (by linarith [ht.1]))))
        (fun t ht ↦ hV_bdd t (ht₁.trans ht.1))⟩
  have hE_diss : ∀ t₁ t₂, T₁ ≤ t₁ → t₁ ≤ t₂ → E t₂ - E t₁ = -∫ t in t₁..t₂, (R t + G t) :=
    fun t₁ t₂ ht₁ ht₁₂ ↦ by
      have hfAg_int : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..L, f (u x t) * (A x t + g x t))
          volume t₁ t₂ :=
        intervalIntegrable_of_tendsto_cont_bdd (by linarith) ht₁₂
          (S := fun N t ↦ ∑ n ∈ IccZ N, L⁻¹ * f_hat n t * (a n t + b n t))
          (fun N ↦ continuousOn_sum_finset _ fun n _ ↦
            (continuousOn_const.mul (hf_hat_cont n)).mul ((ha_cont n).add (hb_cont n)))
          (fun t ht ↦ by
            simpa only [hab_eq _ t (by linarith [ht.1])] using hasSum_tendsto_Icc_neg
              (hasSum_mul_intervalCosCoeff hL (hmem_fu t (by linarith [ht.1]))
                (hmem_Ag t (by linarith [ht.1]))))
          (C := L * (M_f * M_ut)) fun t ht ↦ habs_mul_int hMf_nn (hmem_fu t (by linarith [ht.1]))
            (hmem_Ag t (by linarith [ht.1])) (hf_bd t (by linarith [ht.1]))
            (hAg_bd t (ht₁.trans ht.1))
      have hP_diff : P t₂ - P t₁ = ∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L, f (u x t) * (A x t + g x t) :=
        (integral_eq_sub_of_hasDerivAt_of_le ht₁₂
          (hP_cont.mono fun t ht ↦ show T₀ ≤ t by linarith [ht.1, ht₁, hT01_lt])
          (fun t ht ↦ hP_deriv t (lt_of_le_of_lt ht₁ ht.1)) hfAg_int).symm
      obtain ⟨hD_diff, hD_int⟩ := dirichlet_diff_of_cosCoeff hL hd₁ hT01_lt ht₁ ht₁₂ hK₂ hMut_nn
        hu_reg hmem_uxx hmem_Ag hu_c2 hAg_bd hc_cont hq_cont (fun n ↦ (ha_cont n).add (hb_cont n))
        (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) hq_eq hab_eq hc_deriv
      have hE_eq : ∀ t > T₀, E t = ((d₁ / 2) * ∫ x in (0 : ℝ)..L,
          derivWithin (fun y ↦ u y t) (Icc 0 L) x ^ 2) - P t := fun t ht ↦ by
        dsimp only [E, P]; rw [neumannEnergy_def]
        rw [integral_sub
          (show IntervalIntegrable (fun x ↦ d₁ / 2 * derivWithin (fun y ↦ u y t) (Icc 0 L) x ^ 2)
            volume 0 L from ii_Icc hL.le (continuousOn_const.mul
              ((contDiffOn_two_deriv_props hL (hu_reg t ht)).2.1.pow 2)))
          (show IntervalIntegrable (fun x ↦ F (u x t)) volume 0 L from ii_Icc hL.le
            (hFu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht.le⟩)),
          intervalIntegral.integral_const_mul]
      rw [hE_eq t₂ (by linarith), hE_eq t₁ (by linarith), show (((d₁ / 2) * ∫ x in (0 : ℝ)..L,
          derivWithin (fun y ↦ u y t₂) (Icc 0 L) x ^ 2) - P t₂) -
          (((d₁ / 2) * ∫ x in (0 : ℝ)..L, derivWithin (fun y ↦ u y t₁) (Icc 0 L) x ^ 2) - P t₁) =
          (((d₁ / 2) * ∫ x in (0 : ℝ)..L, derivWithin (fun y ↦ u y t₂) (Icc 0 L) x ^ 2) -
            ((d₁ / 2) * ∫ x in (0 : ℝ)..L, derivWithin (fun y ↦ u y t₁) (Icc 0 L) x ^ 2)) -
          (P t₂ - P t₁) by ring, hD_diff, hP_diff, ← integral_sub hD_int hfAg_int,
        ← intervalIntegral.integral_neg]
      refine integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le ht₁₂] at ht; have ht0 : T₀ < t := by linarith [ht.1]
      have hcomb : (d₁ * ∫ x in (0 : ℝ)..L, deriv (deriv (fun y ↦ u y t)) x *
          (A x t + g x t)) + (∫ x in (0 : ℝ)..L, f (u x t) * (A x t + g x t)) = R t + G t := by
        rw [← intervalIntegral.integral_const_mul,
          show (fun x ↦ d₁ * (deriv (deriv (fun y ↦ u y t)) x * (A x t + g x t))) =
            fun x ↦ d₁ * deriv (deriv (fun y ↦ u y t)) x * (A x t + g x t) from
            funext fun x ↦ by ring,
          ← integral_add (hii_mul ((hmem_uxx t ht0).const_mul d₁) (hmem_Ag t ht0))
            (hii_mul (hmem_fu t ht0.le) (hmem_Ag t ht0)),
          ← integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2
            (integrable_sq_of_memLp (hmem_A t ht0)))
            (hii_mul (hmem_A t ht0) (hmem_g t ht0.le))]
        exact integral_congr fun x _ ↦ by dsimp only [A]; ring
      linarith
  have hE_ge : ∀ t ≥ T₁, -(L * M_F) ≤ E t := fun t ht ↦ by
    dsimp only [E]; rw [neumannEnergy_def]
    simpa [intervalIntegral.integral_const, smul_eq_mul] using integral_mono_on hL.le
      (intervalIntegrable_const (c := -M_F))
      (show IntervalIntegrable (fun x ↦ d₁ / 2 * derivWithin (fun y ↦ u y t) (Icc 0 L) x ^ 2 -
          F (u x t)) volume 0 L from ii_Icc hL.le ((continuousOn_const.mul
        ((contDiffOn_two_deriv_props hL (hu_reg t (by linarith))).2.1.pow 2)).sub (hFu_cont.comp
        (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hT01_lt.le.trans ht⟩)))
      fun x hx ↦ by
        nlinarith [(le_abs_self _).trans (hF_bd t (by linarith) x hx),
          sq_nonneg (derivWithin (fun y ↦ u y t) (Icc 0 L) x)]
  exact ⟨continuousOn_of_dissipation_bdd (C := L * M_A ^ 2 + L * (M_A * C_g)) (by positivity)
      (fun t₁ t₂ ht₁ ht₁₂ ↦ ⟨(hInt_RGV t₁ t₂ ht₁ ht₁₂).1, (hInt_RGV t₁ t₂ ht₁ ht₁₂).2.1⟩) hE_diss
      fun t ht ↦ (abs_add_le _ _).trans (add_le_add (hR_bdd t ht) (hG_bdd t ht)),
    hInt_RGV, hE_diss,
    fun t₁ t₂ ht₁ ht₁₂ ↦ l2_arcLength_of_cosCoeff hL hT01_lt ht₁ ht₁₂ hmem_u hmem_Ag hc_cont
      (fun n ↦ (ha_cont n).add (hb_cont n)) (fun _ _ _ ↦ rfl) hab_eq hc_deriv
      (hInt_RGV t₁ t₂ ht₁ ht₁₂).2.2,
    modified_lyapunov_of_dissipation hL hT01_lt hμ hmem_A hmem_g hg_decay
      (fun t₁ t₂ ht₁ ht₁₂ ↦ ⟨(hInt_RGV t₁ t₂ ht₁ ht₁₂).1, (hInt_RGV t₁ t₂ ht₁ ht₁₂).2.1⟩)
      hE_diss hE_ge⟩

end EnergyDissipation

end PaperLib.PDE

end
