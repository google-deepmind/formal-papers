/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.PowerApprox
public import PaperLib.Analysis.Sobolev.SharpEuclidean.Rigidity

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Sharp Euclidean `W^{1,p}` Sobolev Inequality on `D^{1,p}_0(ℝⁿ)`

This module proves the sharp Euclidean `W^{1,p}` Sobolev inequality on `D^{1,p}_0(ℝⁿ)` (`1 < p < n`)
via the optimal-transport method of Cordero-Erausquin--Nazaret--Villani (2004), combining McCann's
monotone rearrangement (`PaperLib.Analysis.Sobolev.SharpEuclidean.Transport`), Alexandrov trace
integration by parts (`PaperLib.Analysis.Sobolev.SharpEuclidean.Rigidity`), and smooth
power-nonlinearity approximation (`PaperLib.Analysis.Sobolev.SharpEuclidean.PowerApprox`).

It also extracts the exact equality-case witnesses for normalized nonnegative extremals, used in
`PaperLib.Analysis.Sobolev.SharpEuclidean.Extremals` to classify all extremals as Talenti
bubbles.

## Main declarations

* `TauCeti.cenv_transport_of_normalized_posPart`: core CENV optimal-transport bound for normalized
  positive parts together with the exact equality-case witnesses (`φ`, `H`, `wseq`, Monge--Ampère
  equation, operator AM--GM rigidity, trace IBP equality, and pointwise Hölder gradient law).
* `TauCeti.sharp_sobolev_posPart_integral`: sharp Euclidean Sobolev inequality for `max u 0` with
  gradient energy restricted to `{y | 0 < u y}`.
* `TauCeti.sharp_sobolev_d1p0_integral`: sharp Euclidean Sobolev inequality on `D^{1,p}_0(ℝⁿ)` in
  Bochner integral form.
* `TauCeti.sharp_sobolev_d1p0_rpow`: sharp Euclidean Sobolev inequality in `p`-th power form.
* `TauCeti.sharp_sobolev_d1p0`: sharp Euclidean Sobolev inequality in `Lp`-norm form.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Real Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

/-! ### 1. Hölder inequality with equality characterization on a domain -/

section HolderAndPushforward

/-- Hölder's inequality with a.e. equality characterization via Young's inequality for nonnegative
functions `A ∈ L^p(D)` and `B ∈ L^{p'}(D)` with positive integrals. -/
private theorem integral_mul_le_holder_and_eq {n : ℕ} {p pConj : ℝ}
    (hHolder : p.HolderConjugate pConj) {D : Set (EuclideanSpace ℝ (Fin n))}
    {A B : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA_nn : ∀ x, 0 ≤ A x) (hB_nn : ∀ x, 0 ≤ B x)
    (hAp_int : IntegrableOn (fun x ↦ A x ^ p) D)
    (hBp_int : IntegrableOn (fun x ↦ B x ^ pConj) D)
    (hAB_int : IntegrableOn (fun x ↦ A x * B x) D)
    (hAp_pos : 0 < ∫ x in D, A x ^ p) (hBp_pos : 0 < ∫ x in D, B x ^ pConj) :
    let α := (∫ x in D, A x ^ p) ^ (1 / p)
    let β := (∫ x in D, B x ^ pConj) ^ (1 / pConj)
    (∫ x in D, A x * B x ≤ α * β) ∧
    ((∫ x in D, A x * B x = α * β) →
      ∀ᵐ x ∂volume.restrict D, (A x / α) ^ p = (B x / β) ^ pConj) := by
  intro α β
  have hp0 : 0 < p := hHolder.pos
  have hpConj0 : 0 < pConj := hHolder.symm.pos
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hAp_pos _
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hBp_pos _
  have hα_pow : α ^ p = ∫ x in D, A x ^ p := by
    dsimp [α]; rw [← Real.rpow_mul hAp_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hβ_pow : β ^ pConj = ∫ x in D, B x ^ pConj := by
    dsimp [β]; rw [← Real.rpow_mul hBp_pos.le, one_div_mul_cancel hpConj0.ne', Real.rpow_one]
  have hYoung_pt : ∀ x, (A x / α) * (B x / β) ≤
      (A x / α) ^ p / p + (B x / β) ^ pConj / pConj := fun x ↦
    Real.young_inequality_of_nonneg (div_nonneg (hA_nn x) hα_pos.le)
      (div_nonneg (hB_nn x) hβ_pos.le) hHolder
  have h1_int : IntegrableOn (fun x ↦ (A x / α) ^ p / p) D :=
    (hAp_int.div_const (α ^ p * p)).congr (.of_forall fun x ↦ by
      dsimp only; rw [Real.div_rpow (hA_nn x) hα_pos.le, div_div])
  have h2_int : IntegrableOn (fun x ↦ (B x / β) ^ pConj / pConj) D :=
    (hBp_int.div_const (β ^ pConj * pConj)).congr (.of_forall fun x ↦ by
      dsimp only; rw [Real.div_rpow (hB_nn x) hβ_pos.le, div_div])
  have hYoung_rhs_int : IntegrableOn (fun x ↦ (A x / α) ^ p / p + (B x / β) ^ pConj / pConj) D :=
    h1_int.add h2_int
  have hYoung_rhs_val : ∫ x in D, ((A x / α) ^ p / p + (B x / β) ^ pConj / pConj) = 1 := by
    have h1 : ∫ x in D, (A x / α) ^ p / p = 1 / p := by
      have hpt : (fun x ↦ (A x / α) ^ p / p) = fun x ↦ (A x ^ p) / (α ^ p * p) :=
        funext fun x ↦ by rw [Real.div_rpow (hA_nn x) hα_pos.le, div_div]
      rw [hpt, integral_div, hα_pow]; field_simp [hAp_pos.ne', hp0.ne']
    have h2 : ∫ x in D, (B x / β) ^ pConj / pConj = 1 / pConj := by
      have hpt : (fun x ↦ (B x / β) ^ pConj / pConj) =
          fun x ↦ (B x ^ pConj) / (β ^ pConj * pConj) :=
        funext fun x ↦ by rw [Real.div_rpow (hB_nn x) hβ_pos.le, div_div]
      rw [hpt, integral_div, hβ_pow]; field_simp [hBp_pos.ne', hpConj0.ne']
    rw [integral_add h1_int h2_int, h1, h2]
    simpa only [one_div] using hHolder.inv_add_inv_eq_one
  have hYoung_lhs_int : IntegrableOn (fun x ↦ (A x / α) * (B x / β)) D :=
    (hAB_int.div_const (α * β)).congr (.of_forall fun x ↦ by ring)
  have hYoung_lhs_val : ∫ x in D, (A x / α) * (B x / β) = (∫ x in D, A x * B x) / (α * β) := by
    have hpt : (fun x ↦ (A x / α) * (B x / β)) = fun x ↦ (A x * B x) / (α * β) :=
      funext fun x ↦ by ring
    rw [hpt, integral_div]
  refine ⟨?_, fun heq ↦ ?_⟩
  · have hint := integral_mono hYoung_lhs_int hYoung_rhs_int hYoung_pt
    rwa [hYoung_lhs_val, hYoung_rhs_val, div_le_one (mul_pos hα_pos hβ_pos)] at hint
  · have hdiff_zero : ∫ x in D,
        (((A x / α) ^ p / p + (B x / β) ^ pConj / pConj) - (A x / α) * (B x / β)) = 0 := by
      rw [integral_sub hYoung_rhs_int hYoung_lhs_int, hYoung_rhs_val, hYoung_lhs_val,
        heq, div_self (mul_pos hα_pos hβ_pos).ne', sub_self]
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun x ↦ sub_nonneg.mpr (hYoung_pt x))
      (hYoung_rhs_int.sub hYoung_lhs_int)).mp hdiff_zero
    refine hae_zero.mono fun x hx ↦ ?_
    have heq_y : (A x / α) * (B x / β) = (A x / α) ^ p / p + (B x / β) ^ pConj / pConj :=
      (sub_eq_zero.mp hx).symm
    exact (Real.young_inequality_eq_iff_of_nonneg (div_nonneg (hA_nn x) hα_pos.le)
      (div_nonneg (hB_nn x) hβ_pos.le) hHolder).mp heq_y

/-- A proper convex potential `φ : ℝⁿ → EReal` with a.e. positive Alexandrov Hessian `H` on
`{φ ≠ ⊤}`. -/
private def IsAlexandrovConvexPotential {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Prop :=
  Convex ℝ {z : EuclideanSpace ℝ (Fin n) × ℝ | φ z.1 ≤ z.2} ∧
    (∀ x, φ x ≠ ⊥) ∧
    (∀ᵐ x : EuclideanSpace ℝ (Fin n), φ x ≠ ⊤ →
      (H x).IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
        ∀ y' ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ x',
          ‖y' - gradient (fun z ↦ (φ z).toReal) x - H x (x' - x)‖ ≤ ε * ‖x' - x‖)

/-- McCann transport between `max uFn 0 ^ p* dx` and `talentiProfile p ^ p* dy` with the two exact
CENV pushforward integral identities on `D = interior {φ ≠ ⊤}`. -/
private theorem exists_cenv_mccann_pushforward {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {uFn : EuclideanSpace ℝ (Fin n) → ℝ}
    (huFn_mem : MemLp uFn (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hnorm : ∫ x : EuclideanSpace ℝ (Fin n),
      max (uFn x) 0 ^ sobolevConjugate n p = 1) :
    let q : ℝ := cenvExp n p
    let pConj : ℝ := p / (p - 1)
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (uFn x) 0 ^ q
    ∃ (φ : EuclideanSpace ℝ (Fin n) → EReal)
      (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      let D : Set (EuclideanSpace ℝ (Fin n)) := interior {z | φ z ≠ ⊤}
      let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (φ z).toReal
      let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient F
      IsAlexandrovConvexPotential φ H ∧
      AEStronglyMeasurable T (volume.restrict D) ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∉ D → v x = 0) ∧
      (∀ᵐ x ∂volume.restrict D,
        0 < max (uFn x) 0 ^ sobolevConjugate n p →
          max (uFn x) 0 ^ sobolevConjugate n p =
            (H x).det * talentiProfile p (T x) ^ sobolevConjugate n p) ∧
      IntegrableOn (fun x ↦ v x * (H x).det ^ (1 / (n : ℝ))) D ∧
      (∫ x in D, v x * (H x).det ^ (1 / (n : ℝ)) =
        ∫ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ q) ∧
      IntegrableOn (fun x ↦ (max (uFn x) 0 ^ (q - 1) * ‖T x‖) ^ pConj) D ∧
      (∫ x in D, (max (uFn x) 0 ^ (q - 1) * ‖T x‖) ^ pConj =
        ∫ y : EuclideanSpace ℝ (Fin n),
          talentiProfile p y ^ sobolevConjugate n p * ‖y‖ ^ pConj) := by
  intro q pConj v
  have hn : 2 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hp.trans hpn)
  have hn1 : 1 ≤ n := by omega
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  have hq1 : 1 < q := one_lt_cenvExp hn hp hpn
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  have hpConj0 : 0 < pConj := div_pos hp0 hp1
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (uFn x) 0 ^ sobolevConjugate n p
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ talentiProfile p y ^ sobolevConjugate n p
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ Real.rpow_nonneg (talentiProfile_nonneg hp hpn y) _
  have hf_meas : AEStronglyMeasurable f volume :=
    ((continuous_id.max continuous_const).rpow_const fun _ ↦
      Or.inr hpstar_pos.le).comp_aestronglyMeasurable huFn_mem.aestronglyMeasurable
  have hf_int : Integrable f volume := by
    have hu_int : Integrable (fun x ↦ ‖uFn x‖ ^ sobolevConjugate n p) volume := by
      have h := huFn_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
        ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hpstar_pos.le] at h
    refine hu_int.mono' hf_meas (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nn x), Real.norm_eq_abs]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _))
      hpstar_pos.le
  have hg_int : Integrable g volume := integrable_talentiProfile_rpow_sobolevConjugate hp hpn
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity fun y ↦ ENNReal.ofReal (g y)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn), hnorm, ENNReal.ofReal_one]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nn),
      integral_talentiProfile_rpow_sobolevConjugate hp hpn, ENNReal.ofReal_one]
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hν_ac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hμ_rn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity₀ volume hf_meas.aemeasurable.ennreal_ofReal
  have hν_rn : ν.rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (g y) :=
    Measure.rnDeriv_withDensity₀ volume hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  obtain ⟨φ, hconv, _, hbot, hφ_ae, hlaw, _, H, hH, hrn⟩ :=
    exists_mccann_transport_and_rnDeriv_ae_eq hμ_ac hν_ac
  set D : Set (EuclideanSpace ℝ (Fin n)) := interior {z : EuclideanSpace ℝ (Fin n) | φ z ≠ ⊤}
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (φ z).toReal
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient F
  have hD_open : IsOpen D := isOpen_interior
  have hF_weak : HasWeakFDerivOn volume ⟨D, hD_open⟩ F (fderiv ℝ F) :=
    (((convexOn_toReal hconv hbot).subset interior_subset
      (convex_setOf_ne_top hconv).interior).locallyLipschitzOn hD_open).hasWeakFDerivOn_fderiv
  have hT_meas_D : AEStronglyMeasurable T (volume.restrict D) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous
      |>.comp_aestronglyMeasurable hF_weak.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hf_zero_compl : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∉ D → f x = 0 := by
    have hmemD : ∀ᵐ x ∂μ, x ∈ D := hφ_ae.mono fun x hx ↦ mem_interior_iff_mem_nhds.mpr hx.1
    rw [ae_withDensity_iff' hf_meas.aemeasurable.ennreal_ofReal] at hmemD
    refine hmemD.mono fun x hx hxnotD ↦ ?_
    by_contra hne
    exact hxnotD (hx (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hf_nn x) (Ne.symm hne))).ne')
  have hv_zero_compl : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∉ D → v x = 0 := by
    refine hf_zero_compl.mono fun x hx hxnotD ↦ ?_
    have hmax0 : max (uFn x) 0 = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)) _).ne'
        (hx hxnotD)
    change max (uFn x) 0 ^ q = 0
    rw [hmax0, Real.zero_rpow hq0.ne']
  have hMA_pos : ∀ᵐ x ∂volume.restrict D, 0 < f x → f x = (H x).det * g (T x) := by
    have hμmap : ∀ᵐ y ∂μ.map (∇ fun x ↦ (φ x).toReal),
        ν.rnDeriv volume y = ENNReal.ofReal (g y) := by
      rw [hlaw.map_eq]; exact hν_ac hν_rn
    have hν_rn_T_μ : ∀ᵐ x ∂μ, ν.rnDeriv volume (T x) = ENNReal.ofReal (g (T x)) :=
      ae_of_ae_map (p := fun y ↦ ν.rnDeriv volume y = ENNReal.ofReal (g y))
        hlaw.aemeasurable hμmap
    rw [ae_withDensity_iff' hf_meas.aemeasurable.ennreal_ofReal] at hν_rn_T_μ
    rw [ae_restrict_iff' hD_open.measurableSet]
    filter_upwards [hμ_rn, hrn, hH, hν_rn_T_μ] with x hμx hrnx hHx hνx hxD hfx_pos
    have hHpos : (H x).IsPositive := (hHx (interior_subset hxD)).1
    have hdet_nn : 0 ≤ (H x).det := by
      rw [ContinuousLinearMap.det,
        hHpos.isSymmetric.det_eq_prod_eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ))]
      exact Finset.prod_nonneg fun i _ ↦ eigenvalues_nonneg_of_isPositive hHpos i
    have h1 : ENNReal.ofReal (f x) = ENNReal.ofReal (H x).det * ENNReal.ofReal (g (T x)) := by
      rw [← hμx, hrnx, Set.indicator_of_mem hxD, hνx (ENNReal.ofReal_pos.mpr hfx_pos).ne']
    rw [← ENNReal.ofReal_mul hdet_nn] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff hfx_pos.le (mul_nonneg hdet_nn (hg_nn _))).mp h1
  -- General lintegral pushforward along `T`: `∫⁻_D ofReal (f x * ψ (T x)) = ∫⁻ ofReal (g y * ψ y)`.
  have hlpush : ∀ {ψ : EuclideanSpace ℝ (Fin n) → ℝ}, (∀ y, 0 ≤ ψ y) → Measurable ψ →
      ∫⁻ x in D, ENNReal.ofReal (f x * ψ (T x)) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (g y * ψ y) := fun {ψ} hψ_nn hψ_m ↦ by
    have h1 : ∫⁻ x in D, ENNReal.ofReal (f x * ψ (T x)) =
        ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (f x) * ENNReal.ofReal (ψ (T x)) := by
      rw [← lintegral_indicator hD_open.measurableSet]
      refine lintegral_congr_ae (hf_zero_compl.mono fun x hx ↦ ?_)
      by_cases hxD : x ∈ D
      · rw [Set.indicator_of_mem hxD, ENNReal.ofReal_mul (hf_nn x)]
      · rw [Set.indicator_of_notMem hxD]; dsimp only
        rw [hx hxD, ENNReal.ofReal_zero, zero_mul]
    have h2 : ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (f x) * ENNReal.ofReal (ψ (T x)) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (g y) * ENNReal.ofReal (ψ y) := by
      have hψ_ae : AEMeasurable (fun y ↦ ENNReal.ofReal (ψ y)) ν :=
        hψ_m.ennreal_ofReal.aemeasurable
      calc ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (f x) * ENNReal.ofReal (ψ (T x))
          = ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (ψ (T x)) ∂μ :=
            (lintegral_withDensity_eq_lintegral_mul₀' hf_meas.aemeasurable.ennreal_ofReal
              (hψ_m.ennreal_ofReal.comp_aemeasurable hlaw.aemeasurable)).symm
        _ = ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (ψ y) ∂μ.map T :=
            (lintegral_map' hψ_m.ennreal_ofReal.aemeasurable hlaw.aemeasurable).symm
        _ = ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (ψ y) ∂ν := by rw [hlaw.map_eq]
        _ = ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (g y) * ENNReal.ofReal (ψ y) :=
            lintegral_withDensity_eq_lintegral_mul₀'
              hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal hψ_ae
    exact h1.trans (h2.trans (lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hg_nn y)).symm))
  -- Identity 1: `∫_D v * (det H)^(1/n) = ∫ V^q`.
  have hdet_ident : ∀ᵐ x ∂volume.restrict D,
      v x * (H x).det ^ (1 / (n : ℝ)) =
        f x * talentiProfile p (T x) ^ (-sobolevConjugate n p / (n : ℝ)) := by
    filter_upwards [hMA_pos] with x hMAx
    rcases eq_or_lt_of_le (hf_nn x) with hfx0 | hfx_pos
    · have hmax0 : max (uFn x) 0 = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)) _).ne'
          hfx0.symm
      have hv0 : v x = 0 := by change max (uFn x) 0 ^ q = 0; rw [hmax0, Real.zero_rpow hq0.ne']
      rw [← hfx0, hv0, zero_mul, zero_mul]
    · have hVg_pos : 0 < g (T x) := Real.rpow_pos_of_pos (talentiProfile_pos hp hpn _) _
      have hdet_eq : (H x).det = f x / g (T x) := by
        rw [eq_div_iff hVg_pos.ne']; exact (hMAx hfx_pos).symm
      have hdet_rpow : (H x).det ^ (1 / (n : ℝ)) =
          f x ^ (1 / (n : ℝ)) * talentiProfile p (T x) ^ (-sobolevConjugate n p / (n : ℝ)) := by
        rw [hdet_eq, Real.div_rpow hfx_pos.le hVg_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hVg_pos.le,
          show g (T x) ^ (-(1 / (n : ℝ))) =
            talentiProfile p (T x) ^ (-sobolevConjugate n p / (n : ℝ)) by
            dsimp [g]; rw [← Real.rpow_mul (talentiProfile_nonneg hp hpn _)]; congr 1; ring]
      have hv_f : v x * f x ^ (1 / (n : ℝ)) = f x := by
        have hm_pos : 0 < max (uFn x) 0 := by
          by_contra hle; push Not at hle
          exact hfx_pos.ne' (by
            dsimp [f]; rw [le_antisymm hle (le_max_right _ _), Real.zero_rpow hpstar_pos.ne'])
        change max (uFn x) 0 ^ q * (max (uFn x) 0 ^ sobolevConjugate n p) ^ (1 / (n : ℝ)) =
          max (uFn x) 0 ^ sobolevConjugate n p
        rw [← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos, mul_one_div, cenvExp_add_div_n hn1]
      rw [hdet_rpow, ← mul_assoc, hv_f]
  have hV_cont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
      talentiProfile p y ^ (-sobolevConjugate n p / (n : ℝ)) :=
    (contDiff_talentiProfile hp).continuous.rpow_const fun y ↦
      Or.inl (talentiProfile_pos hp hpn y).ne'
  have hVq_lint : ∫⁻ x in D, ENNReal.ofReal (v x * (H x).det ^ (1 / (n : ℝ))) =
      ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ q) := by
    rw [lintegral_congr_ae (hdet_ident.mono fun x hx ↦ congrArg ENNReal.ofReal hx),
      hlpush (fun y ↦ Real.rpow_nonneg (talentiProfile_nonneg hp hpn y) _) hV_cont.measurable,
      ofReal_integral_eq_lintegral_ofReal (integrable_talentiProfile_rpow_cenvExp hn hp hpn)
        (.of_forall fun y ↦ Real.rpow_nonneg (talentiProfile_nonneg hp hpn y) _)]
    refine lintegral_congr fun y ↦ congrArg ENNReal.ofReal ?_
    dsimp [g]
    rw [← Real.rpow_add (talentiProfile_pos hp hpn y),
      show sobolevConjugate n p + -sobolevConjugate n p / (n : ℝ) = q by
        dsimp [q]; rw [cenvExp_eq_mul_one_sub_inv hn1]; ring]
  have hv_det_meas_D : AEStronglyMeasurable (fun x ↦ v x * (H x).det ^ (1 / (n : ℝ)))
      (volume.restrict D) :=
    (hf_meas.restrict.mul (hV_cont.comp_aestronglyMeasurable hT_meas_D)).congr
      (hdet_ident.mono fun _ hx ↦ hx.symm)
  have hv_det_nn_D : 0 ≤ᵐ[volume.restrict D] fun x ↦ v x * (H x).det ^ (1 / (n : ℝ)) :=
    hdet_ident.mono fun x hx ↦ by
      dsimp only; rw [hx]
      exact mul_nonneg (hf_nn x) (Real.rpow_nonneg (talentiProfile_nonneg hp hpn _) _)
  have hv_det_int_D : IntegrableOn (fun x ↦ v x * (H x).det ^ (1 / (n : ℝ))) D :=
    ⟨hv_det_meas_D, by
      rw [hasFiniteIntegral_iff_ofReal hv_det_nn_D, hVq_lint]; exact ENNReal.ofReal_lt_top⟩
  have hInt_v_det : ∫ x in D, v x * (H x).det ^ (1 / (n : ℝ)) =
      ∫ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ q := by
    rw [integral_eq_lintegral_of_nonneg_ae hv_det_nn_D hv_det_meas_D, hVq_lint,
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦
        Real.rpow_nonneg (talentiProfile_nonneg hp hpn y) _)]
  -- Identity 2: `∫_D (max uFn 0 ^ (q - 1) * ‖T‖)^{p'} = ∫ V^{p*} * ‖y‖^{p'}`.
  have hBp_eq : ∀ x, (max (uFn x) 0 ^ (q - 1) * ‖T x‖) ^ pConj = f x * ‖T x‖ ^ pConj := fun x ↦ by
    dsimp [f]
    rw [Real.mul_rpow (Real.rpow_nonneg (le_max_right _ _) _) (norm_nonneg _),
      ← Real.rpow_mul (le_max_right _ _), cenvExp_sub_one_mul_conj hp hpn]
  have hBp_lint : ∫⁻ x in D, ENNReal.ofReal ((max (uFn x) 0 ^ (q - 1) * ‖T x‖) ^ pConj) =
      ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ sobolevConjugate n p * ‖y‖ ^ pConj) := by
    simp_rw [hBp_eq]
    rw [hlpush (fun y ↦ Real.rpow_nonneg (norm_nonneg y) _)
        ((continuous_norm.rpow_const fun _ ↦ Or.inr hpConj0.le).measurable),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_talentiProfile_rpow_mul_norm_rpow hn hp hpn)
        (.of_forall fun y ↦ mul_nonneg (hg_nn y) (Real.rpow_nonneg (norm_nonneg _) _))]
  have hBp_meas_D : AEStronglyMeasurable (fun x ↦ (max (uFn x) 0 ^ (q - 1) * ‖T x‖) ^ pConj)
      (volume.restrict D) := by
    have hB_m : AEStronglyMeasurable (fun x ↦ max (uFn x) 0 ^ (q - 1) * ‖T x‖)
        (volume.restrict D) :=
      (((continuous_id.max continuous_const).rpow_const fun _ ↦
        Or.inr hq1_pos.le).comp_aestronglyMeasurable huFn_mem.aestronglyMeasurable.restrict).mul
        hT_meas_D.norm
    exact (continuous_id.rpow_const fun _ ↦ Or.inr hpConj0.le).comp_aestronglyMeasurable hB_m
  have hBp_int_D : IntegrableOn (fun x ↦ (max (uFn x) 0 ^ (q - 1) * ‖T x‖) ^ pConj) D :=
    ⟨hBp_meas_D, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦
        Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (norm_nonneg _)) _),
        hBp_lint]
      exact ENNReal.ofReal_lt_top⟩
  have hInt_Bp : ∫ x in D, (max (uFn x) 0 ^ (q - 1) * ‖T x‖) ^ pConj =
      ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ sobolevConjugate n p * ‖y‖ ^ pConj := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦
        Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (norm_nonneg _)) _)
        hBp_meas_D, hBp_lint, ENNReal.toReal_ofReal (integral_nonneg fun y ↦
        mul_nonneg (hg_nn y) (Real.rpow_nonneg (norm_nonneg _) _))]
  exact ⟨φ, H, ⟨hconv, hbot, hH⟩, hT_meas_D, hv_zero_compl, hMA_pos,
    hv_det_int_D, hInt_v_det, hBp_int_D, hInt_Bp⟩

end HolderAndPushforward

/-! ### 2. CENV mass-transport inequality and equality extraction -/

section SharpInequality

/-- Abstract CENV inequality-and-rigidity chain on plain functions `uFn : ℝⁿ → ℝ` and
`DuFn : ℝⁿ → ℝⁿ` avoiding `D1p0`/`Lp` reduction inside `whnf`. -/
private theorem cenv_chain_core {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {uFn : EuclideanSpace ℝ (Fin n) → ℝ}
    {DuFn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (huFn_mem : MemLp uFn (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hDuFn_mem : MemLp DuFn (ENNReal.ofReal p) volume)
    (hnorm : ∫ x : EuclideanSpace ℝ (Fin n),
      max (uFn x) 0 ^ sobolevConjugate n p = 1)
    {wseq : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)}
    (hr1 : 1 ≤ sobolevConjugate n p / cenvExp n p)
    (hv_meas : AEStronglyMeasurable (fun x ↦ max (uFn x) 0 ^ cenvExp n p) volume)
    (hv_int : Integrable
      (fun x ↦ |max (uFn x) 0 ^ cenvExp n p| ^ (sobolevConjugate n p / cenvExp n p)) volume)
    (hDv_int : Integrable
      (fun x ↦ (cenvExp n p * max (uFn x) 0 ^ (cenvExp n p - 1)) • DuFn x) volume)
    (hw_lim : Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ‖wseq k x - max (uFn x) 0 ^ cenvExp n p‖ₑ ^ (sobolevConjugate n p / cenvExp n p))
      atTop (𝓝 0))
    (hDw_lim : Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) x -
        (cenvExp n p * max (uFn x) 0 ^ (cenvExp n p - 1)) • DuFn x‖ₑ) atTop (𝓝 0)) :
    let q : ℝ := cenvExp n p
    let r : ℝ := sobolevConjugate n p / q
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (uFn x) 0 ^ q
    let Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ (q * max (uFn x) 0 ^ (q - 1)) • DuFn x
    1 ≤ sharpSobolevConst n p ^ p *
        ∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 < uFn x}, ‖DuFn x‖ ^ p ∧
    (sharpSobolevConst n p ^ p * ∫ x : EuclideanSpace ℝ (Fin n), ‖DuFn x‖ ^ p = 1 →
      ∃ (φ : EuclideanSpace ℝ (Fin n) → EReal)
        (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
        let D : Set (EuclideanSpace ℝ (Fin n)) := interior {z | φ z ≠ ⊤}
        let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (φ z).toReal
        IsAlexandrovConvexPotential φ H ∧
        (∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∉ D → v x = 0) ∧
        IntegrableOn (fun x ↦ ‖Dv x‖ * ‖gradient F x‖) D ∧
        (∀ᵐ x ∂volume.restrict D,
          0 < max (uFn x) 0 ^ sobolevConjugate n p →
            max (uFn x) 0 ^ sobolevConjugate n p =
              (H x).det * talentiProfile p (gradient F x) ^ sobolevConjugate n p) ∧
        (∀ᵐ x ∂volume.restrict D,
          0 < v x →
            H x = (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap / (n : ℝ)) •
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ∧
        (∫ x in D, v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap =
          -∫ x in D, ⟪Dv x, gradient F x⟫_ℝ) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ᵐ x ∂volume.restrict D,
            ‖Dv x‖ = C * v x ^ r * ‖gradient F x‖ ^ (1 / (p - 1))) := by
  intro q r v Dv
  have hn : 2 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hp.trans hpn)
  have hn1 : 1 ≤ n := by omega
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  have hq1 : 1 < q := one_lt_cenvExp hn hp hpn
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  set pConj : ℝ := p / (p - 1)
  have hHolder : p.HolderConjugate pConj :=
    Real.holderConjugate_iff.mpr ⟨hp, by dsimp [pConj]; field_simp [hp0.ne', hp1.ne']; ring⟩
  have hDu_p_int : Integrable (fun x ↦ ‖DuFn x‖ ^ p) volume := by
    have h := hDuFn_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hpush := exists_cenv_mccann_pushforward hp hpn huFn_mem hnorm
  dsimp only at hpush
  obtain ⟨φ, H, ⟨hconv, hbot, hH⟩, hT_meas_D, hv_zero_compl, hMA_pos,
    hv_det_int_D, hInt_v_det, hBp_int_D, hInt_Bp⟩ := hpush
  set D : Set (EuclideanSpace ℝ (Fin n)) := interior {z : EuclideanSpace ℝ (Fin n) | φ z ≠ ⊤}
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (φ z).toReal
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient F
  set Spos : Set (EuclideanSpace ℝ (Fin n)) := {x : EuclideanSpace ℝ (Fin n) | 0 < uFn x}
  set A : EuclideanSpace ℝ (Fin n) → ℝ := Spos.indicator fun x ↦ ‖DuFn x‖
  set B : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (uFn x) 0 ^ (q - 1) * ‖T x‖
  have hA_nn : ∀ x, 0 ≤ A x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) x
  have hB_nn : ∀ x, 0 ≤ B x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (norm_nonneg _)
  have hSpos_nm : NullMeasurableSet Spos volume :=
    huFn_mem.aestronglyMeasurable.aemeasurable.nullMeasurable
      (measurableSet_lt measurable_const measurable_id)
  have hA_meas : AEStronglyMeasurable A volume :=
    hDuFn_mem.aestronglyMeasurable.norm.indicator₀ hSpos_nm
  have hB_meas_D : AEStronglyMeasurable B (volume.restrict D) :=
    (((continuous_id.max continuous_const).rpow_const fun _ ↦
      Or.inr hq1_pos.le).comp_aestronglyMeasurable huFn_mem.aestronglyMeasurable.restrict).mul
      hT_meas_D.norm
  have hAp_int_all : Integrable (fun x ↦ A x ^ p) volume := by
    refine hDu_p_int.mono'
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable hA_meas)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hA_nn x) _)]
    dsimp [A]
    by_cases hx : x ∈ Spos
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Real.zero_rpow hp0.ne']
      exact Real.rpow_nonneg (norm_nonneg _) _
  have hAp_int_D : IntegrableOn (fun x ↦ A x ^ p) D := hAp_int_all.integrableOn
  have hDvT_eq_AB : ∀ x, ‖Dv x‖ * ‖T x‖ = q * (A x * B x) := fun x ↦ by
    dsimp [Dv, A, B]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg (le_max_right _ _) _))]
    by_cases hx : x ∈ Spos
    · rw [Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx, max_eq_right (not_lt.mp hx), Real.zero_rpow hq1_pos.ne']
      ring
  have hAB_int_D : IntegrableOn (fun x ↦ A x * B x) D := by
    refine ((hAp_int_D.div_const p).add (hBp_int_D.div_const pConj)).mono'
      (hA_meas.restrict.mul hB_meas_D) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hA_nn x) (hB_nn x))]
    exact Real.young_inequality_of_nonneg (hA_nn x) (hB_nn x) hHolder
  have hDvF_int : IntegrableOn (fun x ↦ ‖Dv x‖ * ‖T x‖) D :=
    (hAB_int_D.const_mul q).congr (.of_forall fun x ↦ (hDvT_eq_AB x).symm)
  have hibp := alexandrov_trace_ibp hconv hbot hH hr1 hv_meas hv_int hDv_int hw_lim hDw_lim
    (.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _) hv_zero_compl hDvF_int
    (EuclideanSpace.basisFun (Fin n) ℝ)
  dsimp only at hibp
  obtain ⟨hvtr_int, hibp_le, _⟩ := hibp
  have hAMGM_ae : ∀ᵐ x ∂volume.restrict D,
      v x * (H x).det ^ (1 / (n : ℝ)) ≤
        (1 / (n : ℝ)) * (v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap) := by
    rw [ae_restrict_iff' isOpen_interior.measurableSet]
    refine hH.mono fun x hHx hxD ↦ ?_
    calc v x * (H x).det ^ (1 / (n : ℝ))
        ≤ v x * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (det_rpow_inv_le_trace_div hn1 (hHx (interior_subset hxD)).1)
            (Real.rpow_nonneg (le_max_right _ _) _)
      _ = (1 / (n : ℝ)) *
          (v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap) := by ring
  have hstep_AMGM : ∫ x in D, v x * (H x).det ^ (1 / (n : ℝ)) ≤
      (1 / (n : ℝ)) *
        ∫ x in D, v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap := by
    rw [← integral_const_mul]
    exact integral_mono_ae hv_det_int_D (hvtr_int.const_mul _) hAMGM_ae
  have hstep_IBP : (1 / (n : ℝ)) *
        ∫ x in D, v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap ≤
      (1 / (n : ℝ)) * (-∫ x in D, ⟪Dv x, T x⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hibp_le (by positivity)
  have hinner_int_D : IntegrableOn (fun x ↦ ⟪Dv x, T x⟫_ℝ) D :=
    hDvF_int.mono' (hDv_int.aestronglyMeasurable.restrict.inner hT_meas_D)
      (.of_forall fun x ↦ abs_real_inner_le_norm _ _)
  have hstep_CS : (1 / (n : ℝ)) * (-∫ x in D, ⟪Dv x, T x⟫_ℝ) ≤
      (q / (n : ℝ)) * ∫ x in D, A x * B x := by
    rw [← integral_neg]
    have hle : ∫ x in D, -⟪Dv x, T x⟫_ℝ ≤ ∫ x in D, q * (A x * B x) := by
      refine integral_mono hinner_int_D.neg (hAB_int_D.const_mul q) fun x ↦ ?_
      rw [← hDvT_eq_AB x]
      exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    rw [integral_const_mul] at hle
    calc (1 / (n : ℝ)) * ∫ x in D, -⟪Dv x, T x⟫_ℝ
        ≤ (1 / (n : ℝ)) * (q * ∫ x in D, A x * B x) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (q / (n : ℝ)) * ∫ x in D, A x * B x := by ring
  have hCalib := integral_talentiProfile_rpow_cenvExp_eq hn hp hpn
  have hVq_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ q := hCalib.1
  have hInt_Bp_pos : 0 < ∫ x in D, B x ^ pConj := by
    rw [hInt_Bp]
    by_contra hle; push Not at hle
    have h0 : ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ sobolevConjugate n p * ‖y‖ ^ pConj = 0 :=
      le_antisymm hle (integral_nonneg fun y ↦
        mul_nonneg (Real.rpow_nonneg (talentiProfile_nonneg hp hpn y) _)
          (Real.rpow_nonneg (norm_nonneg _) _))
    have hcal := hCalib.2
    rw [h0, Real.zero_rpow (div_pos hp1 hp0).ne', mul_zero] at hcal
    exact hVq_pos.ne' hcal
  have hInt_Ap_pos : 0 < ∫ x in D, A x ^ p := by
    by_contra hle; push Not at hle
    have h0 : ∫ x in D, A x ^ p = 0 :=
      le_antisymm hle (integral_nonneg fun x ↦ Real.rpow_nonneg (hA_nn x) _)
    have hA0 : (fun x ↦ A x ^ p) =ᵐ[volume.restrict D] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ Real.rpow_nonneg (hA_nn x) _)
        hAp_int_D).mp h0
    have hAB0 : ∫ x in D, A x * B x = 0 :=
      integral_eq_zero_of_ae (hA0.mono fun x hx ↦ by
        have hAx0 : A x = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hA_nn x) (Ne.symm hne)) _).ne' hx
        simp [hAx0])
    have hchain := (hInt_v_det.symm.trans_le hstep_AMGM).trans (hstep_IBP.trans hstep_CS)
    rw [hAB0, mul_zero] at hchain
    exact hVq_pos.not_ge hchain
  obtain ⟨hHolder_le, hHolder_eq_iff⟩ := integral_mul_le_holder_and_eq hHolder hA_nn hB_nn
    hAp_int_D hBp_int_D hAB_int_D hInt_Ap_pos hInt_Bp_pos
  set α : ℝ := (∫ x in D, A x ^ p) ^ (1 / p)
  set β : ℝ := (∫ x in D, B x ^ pConj) ^ (1 / pConj)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hInt_Ap_pos _
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hInt_Bp_pos _
  have hα_pow : α ^ p = ∫ x in D, A x ^ p := by
    dsimp [α]; rw [← Real.rpow_mul hInt_Ap_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hstep_Holder : (q / (n : ℝ)) * ∫ x in D, A x * B x ≤ (q / (n : ℝ)) * (α * β) :=
    mul_le_mul_of_nonneg_left hHolder_le (by positivity)
  have hAp_int_Spos : ∫ x in D, A x ^ p ≤ ∫ x in Spos, ‖DuFn x‖ ^ p := by
    have h1 : ∫ x in D, A x ^ p ≤ ∫ x : EuclideanSpace ℝ (Fin n), A x ^ p :=
      setIntegral_le_integral hAp_int_all (.of_forall fun x ↦ Real.rpow_nonneg (hA_nn x) _)
    have h2 : ∫ x : EuclideanSpace ℝ (Fin n), A x ^ p = ∫ x in Spos, ‖DuFn x‖ ^ p := by
      rw [← integral_indicator₀ hSpos_nm]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [A]
      by_cases hx : x ∈ Spos
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Real.zero_rpow hp0.ne']
    exact h2 ▸ h1
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  have hβ_eq : β = (∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ sobolevConjugate n p * ‖y‖ ^ pConj) ^ ((p - 1) / p) := by
    dsimp [β]; rw [hInt_Bp, show 1 / pConj = (p - 1) / p by dsimp [pConj]; field_simp]
  have hα_ge : (sharpSobolevConst n p)⁻¹ ≤ α := by
    have hchain := ((hInt_v_det.symm.trans_le hstep_AMGM).trans hstep_IBP).trans
      (hstep_CS.trans hstep_Holder)
    rw [hCalib.2, ← hβ_eq] at hchain
    have hfac : 0 < q / (n : ℝ) * β := by positivity
    exact le_of_mul_le_mul_left (by linarith : q / (n : ℝ) * β * (sharpSobolevConst n p)⁻¹ ≤
      q / (n : ℝ) * β * α) hfac
  have hineq_Spos : 1 ≤ sharpSobolevConst n p ^ p * ∫ x in Spos, ‖DuFn x‖ ^ p := by
    have h1 : (sharpSobolevConst n p)⁻¹ ^ p ≤ α ^ p :=
      Real.rpow_le_rpow (inv_nonneg.mpr hS_pos.le) hα_ge hp0.le
    rw [Real.inv_rpow hS_pos.le, hα_pow] at h1
    have hSp : 0 < sharpSobolevConst n p ^ p := Real.rpow_pos_of_pos hS_pos p
    calc (1 : ℝ) = sharpSobolevConst n p ^ p * (sharpSobolevConst n p ^ p)⁻¹ :=
          (mul_inv_cancel₀ hSp.ne').symm
      _ ≤ sharpSobolevConst n p ^ p * ∫ x in Spos, ‖DuFn x‖ ^ p :=
          mul_le_mul_of_nonneg_left (h1.trans hAp_int_Spos) hSp.le
  refine ⟨hineq_Spos, fun heq_glob ↦ ?_⟩
  have hSpos_le_all : ∫ x in Spos, ‖DuFn x‖ ^ p ≤ ∫ x : EuclideanSpace ℝ (Fin n), ‖DuFn x‖ ^ p :=
    setIntegral_le_integral hDu_p_int (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hInt_Ap_le : ∫ x in D, A x ^ p ≤ (sharpSobolevConst n p ^ p)⁻¹ := by
    have h2 : ∫ x : EuclideanSpace ℝ (Fin n), ‖DuFn x‖ ^ p = (sharpSobolevConst n p ^ p)⁻¹ :=
      eq_inv_of_mul_eq_one_right heq_glob
    exact h2 ▸ (hAp_int_Spos.trans hSpos_le_all)
  have hα_le : α ≤ (sharpSobolevConst n p)⁻¹ := by
    have h1 : α ^ p ≤ (sharpSobolevConst n p)⁻¹ ^ p := by
      rw [hα_pow, Real.inv_rpow hS_pos.le]; exact hInt_Ap_le
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hα_pos.le p) h1 (by positivity : (0 : ℝ) ≤ 1 / p)
    rwa [← Real.rpow_mul hα_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (inv_nonneg.mpr hS_pos.le), mul_one_div_cancel hp0.ne', Real.rpow_one] at h2
  have hα_eq : α = (sharpSobolevConst n p)⁻¹ := le_antisymm hα_le hα_ge
  have hend_eq : ∫ x in D, v x * (H x).det ^ (1 / (n : ℝ)) = (q / (n : ℝ)) * (α * β) := by
    rw [hInt_v_det, hCalib.2, ← hβ_eq, hα_eq]; ring
  have hAMGM_eq : ∫ x in D, v x * (H x).det ^ (1 / (n : ℝ)) =
      (1 / (n : ℝ)) *
        ∫ x in D, v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap := by
    linarith [hstep_AMGM, hstep_IBP, hstep_CS, hstep_Holder, hend_eq]
  have hIBP_eq_scaled : (1 / (n : ℝ)) *
        ∫ x in D, v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap =
      (1 / (n : ℝ)) * (-∫ x in D, ⟪Dv x, T x⟫_ℝ) := by
    linarith [hstep_IBP, hstep_CS, hstep_Holder, hend_eq, hAMGM_eq]
  have hIBP_eq : ∫ x in D, v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap =
      -∫ x in D, ⟪Dv x, T x⟫_ℝ :=
    mul_left_cancel₀ (one_div_ne_zero hn0.ne') hIBP_eq_scaled
  have hHolder_eq : ∫ x in D, A x * B x = α * β :=
    mul_left_cancel₀ (div_pos hq0 hn0).ne'
      (by linarith [hstep_Holder, hstep_CS, hend_eq, hAMGM_eq, hIBP_eq_scaled])
  have hAMGM_rig : ∀ᵐ x ∂volume.restrict D,
      0 < v x →
        H x = (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap / (n : ℝ)) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hdiff_zero : ∫ x in D,
        ((1 / (n : ℝ)) * (v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap) -
          v x * (H x).det ^ (1 / (n : ℝ))) = 0 := by
      rw [integral_sub (hvtr_int.const_mul _) hv_det_int_D, integral_const_mul, hAMGM_eq, sub_self]
    have hae_diff := (integral_eq_zero_iff_of_nonneg_ae (hAMGM_ae.mono fun _ h ↦ sub_nonneg.mpr h)
      ((hvtr_int.const_mul _).sub hv_det_int_D)).mp hdiff_zero
    have hH_D : ∀ᵐ x ∂volume.restrict D, (H x).IsPositive := by
      rw [ae_restrict_iff' isOpen_interior.measurableSet]
      exact hH.mono fun x hx hxD ↦ (hx (interior_subset hxD)).1
    filter_upwards [hae_diff, hH_D] with x hdx hHpos hvpos
    have h0 : (1 / (n : ℝ)) *
        (v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap) -
        v x * (H x).det ^ (1 / (n : ℝ)) = 0 := hdx
    have hmul : v x * (H x).det ^ (1 / (n : ℝ)) =
        v x * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap / (n : ℝ)) := by
      have hring : (1 / (n : ℝ)) *
          (v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap) =
          v x * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap / (n : ℝ)) := by
        ring
      linarith
    exact (det_rpow_inv_eq_trace_div_iff hn1 hHpos).mp (mul_left_cancel₀ hvpos.ne' hmul)
  have hYoung_ae := hHolder_eq_iff hHolder_eq
  set C : ℝ := q * (α / β ^ (1 / (p - 1)))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hDv_law : ∀ᵐ x ∂volume.restrict D, ‖Dv x‖ = C * v x ^ r * ‖T x‖ ^ (1 / (p - 1)) := by
    refine hYoung_ae.mono fun x hx ↦ ?_
    have hA_eq : A x = (α / β ^ (1 / (p - 1))) * B x ^ (1 / (p - 1)) := by
      have h1 := congrArg (fun t : ℝ ↦ t ^ (1 / p)) hx
      rw [← Real.rpow_mul (div_nonneg (hA_nn x) hα_pos.le), mul_one_div_cancel hp0.ne',
        Real.rpow_one, ← Real.rpow_mul (div_nonneg (hB_nn x) hβ_pos.le),
        show pConj * (1 / p) = 1 / (p - 1) by dsimp [pConj]; field_simp [hp0.ne', hp1.ne'],
        Real.div_rpow (hB_nn x) hβ_pos.le, div_eq_iff hα_pos.ne'] at h1
      rw [h1]; ring
    have hDv_norm : ‖Dv x‖ = q * max (uFn x) 0 ^ (q - 1) * A x := by
      dsimp [Dv, A]
      rw [norm_smul,
        Real.norm_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg (le_max_right _ _) _))]
      by_cases hxS : x ∈ Spos
      · rw [Set.indicator_of_mem hxS]
      · rw [Set.indicator_of_notMem hxS, max_eq_right (not_lt.mp hxS), Real.zero_rpow hq1_pos.ne']
        ring
    rw [hDv_norm, hA_eq]
    dsimp [B, C, v, r]
    rw [Real.mul_rpow (Real.rpow_nonneg (le_max_right _ _) _) (norm_nonneg _),
      ← Real.rpow_mul (le_max_right _ _)]
    have hexp_u : max (uFn x) 0 ^ (q - 1) * max (uFn x) 0 ^ ((q - 1) * (1 / (p - 1))) =
        (max (uFn x) 0 ^ q) ^ (sobolevConjugate n p / q) := by
      rw [← Real.rpow_mul (le_max_right _ _), mul_div_cancel₀ _ hq0.ne']
      rcases eq_or_lt_of_le (le_max_right (uFn x) 0) with h0 | hpos
      · rw [← h0, Real.zero_rpow hq1_pos.ne', zero_mul, Real.zero_rpow hpstar_pos.ne']
      · rw [← Real.rpow_add hpos]
        congr 1
        calc (q - 1) + (q - 1) * (1 / (p - 1))
            = (q - 1) * (p / (p - 1)) := by field_simp [hp1.ne']; ring
          _ = sobolevConjugate n p := cenvExp_sub_one_mul_conj hp hpn
    calc q * max (uFn x) 0 ^ (q - 1) *
          (α / β ^ (1 / (p - 1)) * (max (uFn x) 0 ^ ((q - 1) * (1 / (p - 1))) *
            ‖T x‖ ^ (1 / (p - 1))))
        = q * (α / β ^ (1 / (p - 1))) *
            (max (uFn x) 0 ^ (q - 1) * max (uFn x) 0 ^ ((q - 1) * (1 / (p - 1)))) *
            ‖T x‖ ^ (1 / (p - 1)) := by ring
      _ = q * (α / β ^ (1 / (p - 1))) * (max (uFn x) 0 ^ q) ^ (sobolevConjugate n p / q) *
            ‖T x‖ ^ (1 / (p - 1)) := by rw [hexp_u]
  exact ⟨φ, H, ⟨hconv, hbot, hH⟩, hv_zero_compl, hDvF_int, hMA_pos, hAMGM_rig, hIBP_eq,
    C, hC_pos, hDv_law⟩

/-- Core Cordero-Erausquin--Nazaret--Villani (2004) mass-transport estimate for any
`u ∈ D^{1,p}_0(ℝⁿ)` whose positive part is normalized by `∫ max u 0 ^ p* = 1`:
1. Sharp positive-part energy lower bound `1 ≤ S_{n,p}^p * ∫_{u > 0} ‖∇u‖^p`;
2. When global equality `S_{n,p}^p * ∫ ‖∇u‖^p = 1` holds, extracts the McCann convex potential `φ`,
   Alexandrov Hessian `H`, smooth power-approximation sequence `wseq`, Monge--Ampère equation,
   operator AM--GM rigidity on `{v > 0}`, trace integration-by-parts equality, and pointwise Hölder
   gradient law `‖Dv‖ = C * v ^ (p* / q) * ‖∇F‖ ^ (1 / (p - 1))` a.e. on `D = interior {φ ≠ ⊤}`. -/
theorem cenv_transport_of_normalized_posPart {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))
    (hnorm : ∫ x : EuclideanSpace ℝ (Fin n),
      max ((D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) x) 0 ^ sobolevConjugate n p = 1) :
    let hexp := inv_sobolevConjugate_add_inv_finrank n hp hpn
    let uFn : EuclideanSpace ℝ (Fin n) → ℝ :=
      (D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ)
    let DuFn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      (u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    let q : ℝ := cenvExp n p
    let r : ℝ := sobolevConjugate n p / q
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (uFn x) 0 ^ q
    let Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ (q * max (uFn x) 0 ^ (q - 1)) • DuFn x
    1 ≤ sharpSobolevConst n p ^ p *
        ∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 < uFn x}, ‖DuFn x‖ ^ p ∧
    (sharpSobolevConst n p ^ p * ∫ x : EuclideanSpace ℝ (Fin n), ‖DuFn x‖ ^ p = 1 →
      ∃ (φ : EuclideanSpace ℝ (Fin n) → EReal)
        (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (wseq : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
        let D : Set (EuclideanSpace ℝ (Fin n)) := interior {z | φ z ≠ ⊤}
        let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (φ z).toReal
        Convex ℝ {z : EuclideanSpace ℝ (Fin n) × ℝ | φ z.1 ≤ z.2} ∧
        (∀ x, φ x ≠ ⊥) ∧
        (∀ᵐ x : EuclideanSpace ℝ (Fin n), φ x ≠ ⊤ →
          (H x).IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
            ∀ y' ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ x',
              ‖y' - gradient F x - H x (x' - x)‖ ≤ ε * ‖x' - x‖) ∧
        1 ≤ r ∧
        AEStronglyMeasurable v volume ∧
        Integrable (fun x ↦ |v x| ^ r) volume ∧
        Integrable Dv volume ∧
        Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖wseq k x - v x‖ₑ ^ r) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n),
          ‖gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) x - Dv x‖ₑ) atTop (𝓝 0) ∧
        (∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∉ D → v x = 0) ∧
        IntegrableOn (fun x ↦ ‖Dv x‖ * ‖gradient F x‖) D ∧
        (∀ᵐ x ∂volume.restrict D,
          0 < max (uFn x) 0 ^ sobolevConjugate n p →
            max (uFn x) 0 ^ sobolevConjugate n p =
              (H x).det * talentiProfile p (gradient F x) ^ sobolevConjugate n p) ∧
        (∀ᵐ x ∂volume.restrict D,
          0 < v x →
            H x = (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap / (n : ℝ)) •
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ∧
        (∫ x in D, v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap =
          -∫ x in D, ⟪Dv x, gradient F x⟫_ℝ) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ᵐ x ∂volume.restrict D,
            ‖Dv x‖ = C * v x ^ r * ‖gradient F x‖ ^ (1 / (p - 1))) := by
  intro hexp uFn DuFn q r v Dv
  have hn : 2 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hp.trans hpn)
  have huFn_mem : MemLp uFn (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    memLp_volume_of_restrict_top (Lp.memLp (D1p0.sobolevEmbeddingL hexp u))
  have hDuFn_mem : MemLp DuFn (ENNReal.ofReal p) volume :=
    memLp_volume_of_restrict_top (Lp.memLp u.val)
  obtain ⟨hr1, hv_meas, hv_int, hDv_int, wseq, hw_lim, hDw_lim⟩ :=
    exists_testFunction_approx_rpow_d1p0 hn hp hpn u
  obtain ⟨hineq, heq⟩ := cenv_chain_core hp hpn huFn_mem hDuFn_mem hnorm
    hr1 hv_meas hv_int hDv_int hw_lim hDw_lim
  refine ⟨hineq, fun hglob ↦ ?_⟩
  obtain ⟨φ, H, ⟨hconv, hbot, hH⟩, hv_zero_compl, hDvF_int, hMA_pos, hAMGM_rig, hIBP_eq,
    C, hC_pos, hDv_law⟩ := heq hglob
  exact ⟨φ, H, wseq, hconv, hbot, hH, hr1, hv_meas, hv_int, hDv_int, hw_lim, hDw_lim,
    hv_zero_compl, hDvF_int, hMA_pos, hAMGM_rig, hIBP_eq, C, hC_pos, hDv_law⟩

/-- Sharp Euclidean Sobolev inequality for the positive part of any `u ∈ D^{1,p}_0(ℝⁿ)`
(`1 < p < n`):
`(∫ max u 0 ^ p*) ^ ((n - p) / n) ≤ S_{n,p}^p * ∫_{u > 0} ‖∇u‖^p`. -/
theorem sharp_sobolev_posPart_integral {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    (∫ y : EuclideanSpace ℝ (Fin n),
      max ((D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) y) 0 ^ sobolevConjugate n p) ^
        (((n : ℝ) - p) / (n : ℝ)) ≤
      sharpSobolevConst n p ^ p *
        ∫ y in {y : EuclideanSpace ℝ (Fin n) |
          0 < (D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
            EuclideanSpace ℝ (Fin n) → ℝ) y},
          ‖(u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  let hexp := inv_sobolevConjugate_add_inv_finrank n hp hpn
  set uFn : EuclideanSpace ℝ (Fin n) → ℝ :=
    (D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ)
  set DuFn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  set Ipos : ℝ := ∫ y : EuclideanSpace ℝ (Fin n), max (uFn y) 0 ^ sobolevConjugate n p
  have hIpos_nn : 0 ≤ Ipos := integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
  rcases eq_or_lt_of_le hIpos_nn with hI0 | hI_pos
  · rw [← hI0, Real.zero_rpow (div_pos hnp hn0).ne']
    exact mul_nonneg (Real.rpow_nonneg (sharpSobolevConst_pos hp hpn).le _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  set c : ℝ := Ipos ^ (-(1 / sobolevConjugate n p))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hI_pos _
  have hcu_ae : (D1p0.sobolevEmbeddingL hexp (c • u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun y ↦ c * uFn y := by
    rw [map_smul]
    exact (ae_eq_volume_of_restrict_top (Lp.coeFn_smul c (D1p0.sobolevEmbeddingL hexp u))).mono
      fun y hy ↦ by simpa [uFn, smul_eq_mul] using hy
  have hcDu_ae : ((c • u).val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      fun y ↦ c • DuFn y :=
    (ae_eq_volume_of_restrict_top (Lp.coeFn_smul c u.val)).mono fun y hy ↦ by simpa [DuFn] using hy
  have hnorm_cu : ∫ y : EuclideanSpace ℝ (Fin n),
      max ((D1p0.sobolevEmbeddingL hexp (c • u) : EuclideanSpace ℝ (Fin n) → ℝ) y) 0 ^
        sobolevConjugate n p = 1 := by
    have hcongr : (fun y ↦
        max ((D1p0.sobolevEmbeddingL hexp (c • u) : EuclideanSpace ℝ (Fin n) → ℝ) y) 0 ^
          sobolevConjugate n p) =ᵐ[volume]
        fun y ↦ c ^ sobolevConjugate n p * max (uFn y) 0 ^ sobolevConjugate n p :=
      hcu_ae.mono fun y hy ↦ by
        dsimp only
        rw [hy, show max (c * uFn y) 0 = c * max (uFn y) 0 by
            rw [mul_max_of_nonneg _ _ hc_pos.le, mul_zero],
          Real.mul_rpow hc_pos.le (le_max_right _ _)]
    rw [integral_congr_ae hcongr, integral_const_mul]
    change c ^ sobolevConjugate n p * Ipos = 1
    dsimp only [c]
    rw [← Real.rpow_mul hI_pos.le, neg_mul, one_div_mul_cancel hpstar_pos.ne',
      Real.rpow_neg_one, inv_mul_cancel₀ hI_pos.ne']
  have hcore := (cenv_transport_of_normalized_posPart hp hpn (c • u) hnorm_cu).1
  have hgrad_scale :
      ∫ y in {y : EuclideanSpace ℝ (Fin n) |
        0 < (D1p0.sobolevEmbeddingL hexp (c • u) : EuclideanSpace ℝ (Fin n) → ℝ) y},
        ‖((c • u).val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p =
      c ^ p * ∫ y in {y : EuclideanSpace ℝ (Fin n) | 0 < uFn y}, ‖DuFn y‖ ^ p := by
    have hset_ae : ({y : EuclideanSpace ℝ (Fin n) |
        0 < (D1p0.sobolevEmbeddingL hexp (c • u) : EuclideanSpace ℝ (Fin n) → ℝ) y} :
          Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] {y | 0 < uFn y} := by
      filter_upwards [hcu_ae] with y hy
      simp only [hy, mul_pos_iff_of_pos_left hc_pos]
    rw [setIntegral_congr_set hset_ae]
    have hfn_ae : (fun y ↦
          ‖((c • u).val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p) =ᵐ[
          volume.restrict {y | 0 < uFn y}] fun y ↦ c ^ p * ‖DuFn y‖ ^ p :=
      ae_restrict_of_ae (hcDu_ae.mono fun y hy ↦ by
        dsimp only
        rw [hy, norm_smul, Real.norm_of_nonneg hc_pos.le, Real.mul_rpow hc_pos.le (norm_nonneg _)])
    rw [integral_congr_ae hfn_ae, integral_const_mul]
  rw [hgrad_scale] at hcore
  have hcp_eq : c ^ p = Ipos ^ (-(((n : ℝ) - p) / (n : ℝ))) := by
    dsimp [c]
    rw [← Real.rpow_mul hI_pos.le]
    congr 1; rw [sobolevConjugate_def]; field_simp [hp0.ne', hn0.ne', hnp.ne']
  have hIpow : 0 < Ipos ^ (((n : ℝ) - p) / (n : ℝ)) := Real.rpow_pos_of_pos hI_pos _
  calc Ipos ^ (((n : ℝ) - p) / (n : ℝ))
      = Ipos ^ (((n : ℝ) - p) / (n : ℝ)) * 1 := (mul_one _).symm
    _ ≤ Ipos ^ (((n : ℝ) - p) / (n : ℝ)) *
          (sharpSobolevConst n p ^ p *
            (c ^ p * ∫ y in {y | 0 < uFn y}, ‖DuFn y‖ ^ p)) :=
        mul_le_mul_of_nonneg_left hcore hIpow.le
    _ = sharpSobolevConst n p ^ p *
          ((Ipos ^ (((n : ℝ) - p) / (n : ℝ)) * c ^ p) *
            ∫ y in {y | 0 < uFn y}, ‖DuFn y‖ ^ p) := by ring
    _ = sharpSobolevConst n p ^ p * ∫ y in {y | 0 < uFn y}, ‖DuFn y‖ ^ p := by
        rw [hcp_eq, ← Real.rpow_add hI_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Subadditivity of `t ↦ t ^ θ` for `0 < θ < 1`. -/
theorem rpow_add_le_add_rpow_of_lt_one {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hθ0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hθ0.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ θ := by
    have hlt : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab) hlt hθ1.le
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ θ := by
    have hlt : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab) hlt hθ1.le
  have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ θ + (b / (a + b)) ^ θ := by
    have : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
    linarith
  rw [Real.div_rpow ha_pos.le hab.le, Real.div_rpow hb_pos.le hab.le, ← add_div,
    one_le_div (Real.rpow_pos_of_pos hab θ)] at hsum
  exact hsum

/-- Strict subadditivity of `t ↦ t ^ θ` for `θ < 1` when `0 < a` and `0 < b`. -/
theorem rpow_add_lt_add_rpow_of_lt_one {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ1 : θ < 1) :
    (a + b) ^ θ < a ^ θ + b ^ θ := by
  have hab : 0 < a + b := add_pos ha hb
  have h1 : a / (a + b) < (a / (a + b)) ^ θ := by
    have hlt : a / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (div_pos ha hab) hlt hθ1
  have h2 : b / (a + b) < (b / (a + b)) ^ θ := by
    have hlt : b / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (div_pos hb hab) hlt hθ1
  have hsum : (1 : ℝ) < (a / (a + b)) ^ θ + (b / (a + b)) ^ θ := by
    have : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
    linarith
  rw [Real.div_rpow ha.le hab.le, Real.div_rpow hb.le hab.le, ← add_div,
    one_lt_div (Real.rpow_pos_of_pos hab θ)] at hsum
  exact hsum

/-- **Sharp Euclidean `W^{1,p}` Sobolev inequality on `D^{1,p}_0(ℝⁿ)`** (`1 < p < n`), in Bochner
integral form:
`(∫ y, |u y| ^ p*) ^ ((n - p) / n) ≤ S_{n,p}^p * ∫ y, ‖∇u y‖ ^ p`. -/
theorem sharp_sobolev_d1p0_integral {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    (∫ y : EuclideanSpace ℝ (Fin n),
      |(D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) y| ^ sobolevConjugate n p) ^
        (((n : ℝ) - p) / (n : ℝ)) ≤
      sharpSobolevConst n p ^ p *
        ∫ y : EuclideanSpace ℝ (Fin n),
          ‖(u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  let hexp := inv_sobolevConjugate_add_inv_finrank n hp hpn
  set uFn : EuclideanSpace ℝ (Fin n) → ℝ :=
    (D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ)
  set DuFn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  have huFn_mem : MemLp uFn (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    memLp_volume_of_restrict_top (Lp.memLp (D1p0.sobolevEmbeddingL hexp u))
  have hDuFn_mem : MemLp DuFn (ENNReal.ofReal p) volume :=
    memLp_volume_of_restrict_top (Lp.memLp u.val)
  have hDu_p_int : Integrable (fun x ↦ ‖DuFn x‖ ^ p) volume := by
    have h := hDuFn_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hu_abs_int : Integrable (fun x ↦ |uFn x| ^ sobolevConjugate n p) volume := by
    have h := huFn_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hpstar_pos.le] at h
    exact h.congr (.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hpos_int : Integrable (fun x ↦ max (uFn x) 0 ^ sobolevConjugate n p) volume := by
    refine hu_abs_int.mono'
      (((continuous_id.max continuous_const).rpow_const fun _ ↦
        Or.inr hpstar_pos.le).comp_aestronglyMeasurable huFn_mem.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hpstar_pos.le
  have hneg_int : Integrable (fun x ↦ max (-uFn x) 0 ^ sobolevConjugate n p) volume := by
    refine hu_abs_int.mono'
      (((continuous_neg.max continuous_const).rpow_const fun _ ↦
        Or.inr hpstar_pos.le).comp_aestronglyMeasurable huFn_mem.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le (neg_le_abs _) (abs_nonneg _)) hpstar_pos.le
  have hsplit_abs : ∫ y : EuclideanSpace ℝ (Fin n), |uFn y| ^ sobolevConjugate n p =
      (∫ y : EuclideanSpace ℝ (Fin n), max (uFn y) 0 ^ sobolevConjugate n p) +
        ∫ y : EuclideanSpace ℝ (Fin n), max (-uFn y) 0 ^ sobolevConjugate n p := by
    rw [← integral_add hpos_int hneg_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rcases le_total 0 (uFn y) with hy | hy
    · rw [abs_of_nonneg hy, max_eq_left hy, max_eq_right (neg_nonpos.mpr hy),
        Real.zero_rpow hpstar_pos.ne', add_zero]
    · rw [abs_of_nonpos hy, max_eq_right hy, max_eq_left (neg_nonneg.mpr hy),
        Real.zero_rpow hpstar_pos.ne', zero_add]
  have hpos_ineq := sharp_sobolev_posPart_integral hp hpn u
  have hneg_ineq_raw := sharp_sobolev_posPart_integral hp hpn (-u)
  have hneg_u_ae : (D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun y ↦ -uFn y := by
    rw [map_neg]
    exact (ae_eq_volume_of_restrict_top (Lp.coeFn_neg (D1p0.sobolevEmbeddingL hexp u))).mono
      fun y hy ↦ by simpa [uFn] using hy
  have hneg_Du_ae : ((-u).val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      fun y ↦ -DuFn y :=
    (ae_eq_volume_of_restrict_top (Lp.coeFn_neg u.val)).mono fun y hy ↦ by simpa [DuFn] using hy
  have hneg_ineq : (∫ y : EuclideanSpace ℝ (Fin n), max (-uFn y) 0 ^ sobolevConjugate n p) ^
        (((n : ℝ) - p) / (n : ℝ)) ≤
      sharpSobolevConst n p ^ p *
        ∫ y in {y : EuclideanSpace ℝ (Fin n) | uFn y < 0}, ‖DuFn y‖ ^ p := by
    have hL : ∫ y : EuclideanSpace ℝ (Fin n),
        max ((D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) y) 0 ^
          sobolevConjugate n p =
        ∫ y : EuclideanSpace ℝ (Fin n), max (-uFn y) 0 ^ sobolevConjugate n p :=
      integral_congr_ae (hneg_u_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    have hset_ae : ({y : EuclideanSpace ℝ (Fin n) |
        0 < (D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) y} :
          Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] {y | uFn y < 0} := by
      filter_upwards [hneg_u_ae] with y hy
      simp only [hy, neg_pos]
    have hR : ∫ y in {y : EuclideanSpace ℝ (Fin n) |
          0 < (D1p0.sobolevEmbeddingL hexp (-u) : EuclideanSpace ℝ (Fin n) → ℝ) y},
          ‖((-u).val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p =
        ∫ y in {y : EuclideanSpace ℝ (Fin n) | uFn y < 0}, ‖DuFn y‖ ^ p := by
      rw [setIntegral_congr_set hset_ae]
      exact integral_congr_ae (ae_restrict_of_ae (hneg_Du_ae.mono fun y hy ↦ by
        dsimp only; rw [hy, norm_neg]))
    rw [hL, hR] at hneg_ineq_raw
    exact hneg_ineq_raw
  have hθ0 : 0 < ((n : ℝ) - p) / (n : ℝ) := div_pos hnp hn0
  have hθ1 : ((n : ℝ) - p) / (n : ℝ) < 1 := (div_lt_one hn0).mpr (by linarith)
  have hSneg_nm : NullMeasurableSet {y : EuclideanSpace ℝ (Fin n) | uFn y < 0} volume :=
    huFn_mem.aestronglyMeasurable.aemeasurable.nullMeasurable
      (measurableSet_lt measurable_id measurable_const)
  have hdisj : Disjoint {y : EuclideanSpace ℝ (Fin n) | 0 < uFn y}
      {y : EuclideanSpace ℝ (Fin n) | uFn y < 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (show 0 < uFn _ from h1) h2
  have hgrad_sum :
      (∫ y in {y : EuclideanSpace ℝ (Fin n) | 0 < uFn y}, ‖DuFn y‖ ^ p) +
        (∫ y in {y : EuclideanSpace ℝ (Fin n) | uFn y < 0}, ‖DuFn y‖ ^ p) ≤
      ∫ y : EuclideanSpace ℝ (Fin n), ‖DuFn y‖ ^ p := by
    rw [← setIntegral_union₀ hdisj.aedisjoint hSneg_nm hDu_p_int.integrableOn
      hDu_p_int.integrableOn]
    exact setIntegral_le_integral hDu_p_int (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  calc (∫ y : EuclideanSpace ℝ (Fin n), |uFn y| ^ sobolevConjugate n p) ^
          (((n : ℝ) - p) / (n : ℝ))
      = ((∫ y : EuclideanSpace ℝ (Fin n), max (uFn y) 0 ^ sobolevConjugate n p) +
          ∫ y : EuclideanSpace ℝ (Fin n), max (-uFn y) 0 ^ sobolevConjugate n p) ^
          (((n : ℝ) - p) / (n : ℝ)) := by rw [hsplit_abs]
    _ ≤ (∫ y : EuclideanSpace ℝ (Fin n), max (uFn y) 0 ^ sobolevConjugate n p) ^
            (((n : ℝ) - p) / (n : ℝ)) +
          (∫ y : EuclideanSpace ℝ (Fin n), max (-uFn y) 0 ^ sobolevConjugate n p) ^
            (((n : ℝ) - p) / (n : ℝ)) :=
        rpow_add_le_add_rpow_of_lt_one
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _) hθ0 hθ1
    _ ≤ sharpSobolevConst n p ^ p *
            (∫ y in {y : EuclideanSpace ℝ (Fin n) | 0 < uFn y}, ‖DuFn y‖ ^ p) +
          sharpSobolevConst n p ^ p *
            (∫ y in {y : EuclideanSpace ℝ (Fin n) | uFn y < 0}, ‖DuFn y‖ ^ p) :=
        add_le_add hpos_ineq hneg_ineq
    _ = sharpSobolevConst n p ^ p *
          ((∫ y in {y : EuclideanSpace ℝ (Fin n) | 0 < uFn y}, ‖DuFn y‖ ^ p) +
            (∫ y in {y : EuclideanSpace ℝ (Fin n) | uFn y < 0}, ‖DuFn y‖ ^ p)) := by ring
    _ ≤ sharpSobolevConst n p ^ p * ∫ y : EuclideanSpace ℝ (Fin n), ‖DuFn y‖ ^ p :=
        mul_le_mul_of_nonneg_left hgrad_sum
          (Real.rpow_nonneg (sharpSobolevConst_pos hp hpn).le _)

/-- **Sharp Euclidean `W^{1,p}` Sobolev inequality on `D^{1,p}_0(ℝⁿ)`** (`1 < p < n`), in
`p`-th power form: `‖u‖_{L^{p*}} ^ p ≤ S_{n,p}^p * ‖∇u‖_{L^p} ^ p`. -/
theorem sharp_sobolev_d1p0_rpow {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    ‖D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u‖ ^ p ≤
      sharpSobolevConst n p ^ p * ‖u‖ ^ p := by
  rw [norm_sobolevEmbeddingL_rpow_eq_integral hp hpn u, norm_d1p0_rpow_eq_integral hp u]
  exact sharp_sobolev_d1p0_integral hp hpn u

/-- **Sharp Euclidean `W^{1,p}` Sobolev inequality on `D^{1,p}_0(ℝⁿ)`** (`1 < p < n`), in
`Lp`-norm form: `‖u‖_{L^{p*}} ≤ S_{n,p} * ‖∇u‖_{L^p}`. -/
theorem sharp_sobolev_d1p0 {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    ‖D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u‖ ≤
      sharpSobolevConst n p * ‖u‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS : 0 ≤ sharpSobolevConst n p := (sharpSobolevConst_pos hp hpn).le
  have : Fact (1 ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨ENNReal.one_le_ofReal.mpr (one_lt_sobolevConjugate hp hpn).le⟩
  set a : ℝ := ‖D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u‖
  have ha : 0 ≤ a := norm_nonneg _
  have hpow : a ^ p ≤ (sharpSobolevConst n p * ‖u‖) ^ p := by
    rw [Real.mul_rpow hS (norm_nonneg u)]
    exact sharp_sobolev_d1p0_rpow hp hpn u
  have h := Real.rpow_le_rpow (Real.rpow_nonneg ha p) hpow (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← Real.rpow_mul ha, mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul (mul_nonneg hS (norm_nonneg u)), mul_one_div_cancel hp0.ne',
    Real.rpow_one] at h

end SharpInequality

end TauCeti
