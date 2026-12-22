/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesPatch
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global Mixed Dirichlet–Neumann Stokes Higher Elliptic Regularity

This module proves the global `H^{k+2} × H^{k+1}` higher elliptic regularity and Agmon–Douglis–
Nirenberg shift estimate for weak mixed Dirichlet–Neumann Stokes solutions on bounded `C^{k+2,γ}`
domains with separated boundary partitions `(ΓD, ΓN)`:
1. Local step-`j` lifts on interior patches (`stokes_local_interior_lift`), Dirichlet boundary
   patches (`stokes_local_dirichlet_lift`), and Neumann boundary patches
   (`stokes_local_neumann_lift`), all built from `stokes_chart_step_lift`.
2. Finite-subcover gluing via `TauCeti.Wkp.exists_glue` (`stokes_global_step_lift`).
3. Inductive bootstrap from `(u, p) ∈ H¹ × L²` to `(U, P) ∈ H^{k+2} × H^{k+1}`
   (`stokes_mixed_boundary_regularity_proof`).
-/

open MeasureTheory Set Filter Topology TopologicalSpace TauCeti BigOperators NNReal ENorm
open scoped ContDiff InnerProductSpace Gradient NNReal ENNReal

namespace TauCeti.PDE

public section

section Helpers

variable {d : ℕ}

private theorem vecPartialBoundaryTraceL_eq_zero_of_mem_w1p0 (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) {v : SobolevH1Vec Ω}
    (hv : ∀ i : Fin d, v i ∈ w1p0Submodule volume Ω 2) :
    vecPartialBoundaryTraceL hd hLip Γ v = 0 := by
  let v₀ : SobolevH10Vec Ω := WithLp.toLp 2 fun i => ⟨v i, hv i⟩
  have hEq : sobolevH10VecInclL v₀ = v := PiLp.ext fun i => sobolevH10VecInclL_apply v₀ i
  rw [← hEq, ← mem_mixedDirichletSubmodule_iff]
  exact sobolevH10VecInclL_mem_mixedDirichletSubmodule hd hLip Γ v₀

private theorem sobolevHkVecCastLEL_comp_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (U : SobolevHkVec Ω c) :
    sobolevHkVecCastLEL hab (sobolevHkVecCastLEL hbc U) =
      sobolevHkVecCastLEL (hab.trans hbc) U := by
  refine PiLp.ext fun i => Wkp.ext a ?_
  simp only [sobolevHkVecCastLEL_apply, value_wkpCastLEL]

private theorem wkpCastLEL_comp_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (P : Wkp volume Ω 2 c) :
    wkpCastLEL hab (wkpCastLEL hbc P) = wkpCastLEL (hab.trans hbc) P := by
  refine Wkp.ext a ?_
  simp only [value_wkpCastLEL]

private theorem l2_inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫_ℝ = ∫ y : α, f y * g y ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

private noncomputable def piLpMapL {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Fin d ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 fun i => T (u i)
      map_add' := fun u v => PiLp.ext fun i => map_add T (u i) (v i)
      map_smul' := fun c u => PiLp.ext fun i => map_smul T c (u i) }
    ‖T‖ fun u => le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

private theorem norm_piLpMapL_le_of_le {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (hT : ∀ x, ‖T x‖ ≤ ‖x‖)
    (u : PiLp 2 (fun _ : Fin d ↦ X)) : ‖piLpMapL T u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ => by gcongr; exact hT (u i)) (norm_nonneg u)

private noncomputable def sobolevHkVecRestrictL {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) (m : ℕ) : SobolevHkVec Ω m →L[ℝ] SobolevHkVec U m :=
  piLpMapL (Wkp.restrictL (mu := volume) (p := 2) hU m)

private theorem sobolevHkVecRestrictL_apply {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) (m : ℕ) (u : SobolevHkVec Ω m) (i : Fin d) :
    sobolevHkVecRestrictL hU m u i = Wkp.restrictL hU m (u i) := rfl

private theorem norm_sobolevHkVecRestrictL_le {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) (m : ℕ) (u : SobolevHkVec Ω m) :
    ‖sobolevHkVecRestrictL hU m u‖ ≤ ‖u‖ :=
  norm_piLpMapL_le_of_le (Wkp.restrictL hU m) (Wkp.norm_restrictL_le hU m) u

private noncomputable def sobolevH1VecRestrictL {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) : SobolevH1Vec Ω →L[ℝ] SobolevH1Vec U :=
  piLpMapL (W1p.restrictL (mu := volume) (p := 2) hU)

private theorem sobolevH1VecRestrictL_apply {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) (u : SobolevH1Vec Ω) (i : Fin d) :
    sobolevH1VecRestrictL hU u i = W1p.restrictL hU (u i) := rfl

private theorem sobolevHkVecRestrictL_one_eq {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) (u : SobolevH1Vec Ω) :
    (sobolevHkVecRestrictL hU 1 u : SobolevH1Vec U) = sobolevH1VecRestrictL hU u :=
  PiLp.ext fun i =>
    congrFun (congrArg DFunLike.coe (Wkp.restrictL_one (mu := volume) (p := 2) hU)) (u i)

private theorem sobolevHkVecCastLEL_restrict_eq {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) {a b : ℕ} (hab : a ≤ b) (u : SobolevHkVec Ω b) :
    sobolevHkVecCastLEL hab (sobolevHkVecRestrictL hU b u) =
      sobolevHkVecRestrictL hU a (sobolevHkVecCastLEL hab u) := by
  refine PiLp.ext fun i => Wkp.ext a (Lp.ext ?_)
  filter_upwards [Wkp.value_restrictL_ae hU b (u i),
    Wkp.value_restrictL_ae hU a (wkpCastLEL hab (u i))] with x h1 h2
  rw [sobolevHkVecCastLEL_apply, value_wkpCastLEL, sobolevHkVecRestrictL_apply, h1,
    sobolevHkVecRestrictL_apply, sobolevHkVecCastLEL_apply, h2, value_wkpCastLEL]

private theorem inner_sobolevGradL_eq_sum_gradient {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : SobolevH1Vec Ω) :
    ⟪sobolevGradL u, sobolevGradL v⟫_ℝ =
      ∑ i : Fin d, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply]
  have hi : ∀ j : Fin d,
      ⟪(sobolevGradL u).ofLp i |>.ofLp j, (sobolevGradL v).ofLp i |>.ofLp j⟫_ℝ =
      ∫ x, ⟪w1pPartialDerivL j (u i) x, w1pPartialDerivL j (v i) x⟫_ℝ
        ∂volume.restrict (Ω : Set _) :=
    fun j => by rw [sobolevGradL_apply, sobolevGradL_apply, L2.inner_def]
  simp_rw [hi]
  rw [← integral_finsetSum Finset.univ fun j _ =>
      L2.integrable_inner (w1pPartialDerivL j (u i)) (w1pPartialDerivL j (v i)), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun j : Fin d => w1pPartialDerivL_apply_ae j (u i),
    ae_all_iff.2 fun j : Fin d => w1pPartialDerivL_apply_ae j (v i)] with x h1 h2
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [h1 j, h2 j, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

private theorem inner_sobolevGradL_restrict_ext {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) (u : SobolevH1Vec Ω) (v_U : SobolevH1Vec U) (v_Ω : SobolevH1Vec Ω)
    (hgrad : ∀ i : Fin d, W1p.gradient (v_Ω i) =ᵐ[volume.restrict (Ω : Set _)]
      (U : Set _).indicator (W1p.gradient (v_U i))) :
    ⟪sobolevGradL u, sobolevGradL v_Ω⟫_ℝ =
      ⟪sobolevGradL (sobolevH1VecRestrictL hU u), sobolevGradL v_U⟫_ℝ := by
  rw [inner_sobolevGradL_eq_sum_gradient, inner_sobolevGradL_eq_sum_gradient]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sobolevH1VecRestrictL_apply, L2.inner_def, L2.inner_def]
  have hsub : (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    SetLike.coe_subset_coe.mpr hU
  have hg_res := ae_restrict_of_ae (s := (Ω : Set _)) ((ae_restrict_iff' U.isOpen.measurableSet).1
    (W1p.gradient_restrictL_ae hU (u i)))
  have hae : (fun x => ⟪W1p.gradient (u i) x, W1p.gradient (v_Ω i) x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set _)]
      (U : Set _).indicator (fun x =>
        ⟪W1p.gradient (W1p.restrictL hU (u i)) x, W1p.gradient (v_U i) x⟫_ℝ) := by
    filter_upwards [hgrad i, hg_res] with x h1 h2
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, h1, indicator_of_mem hxU, h2 hxU]
    · rw [indicator_of_notMem hxU, h1, indicator_of_notMem hxU, inner_zero_right]
  rw [integral_congr_ae hae, integral_indicator U.isOpen.measurableSet,
    Measure.restrict_restrict U.isOpen.measurableSet, inter_eq_left.mpr hsub]

private theorem inner_l2_sobolevDivL_restrict_ext {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) {j : ℕ} (P : Wkp volume Ω 2 j)
    (v_U : SobolevH1Vec U) (v_Ω : SobolevH1Vec Ω)
    (hgrad : ∀ i : Fin d, W1p.gradient (v_Ω i) =ᵐ[volume.restrict (Ω : Set _)]
      (U : Set _).indicator (W1p.gradient (v_U i))) :
    ⟪Wkp.value j P, sobolevDivL v_Ω⟫_ℝ =
      ⟪Wkp.value j (Wkp.restrictL hU j P), sobolevDivL v_U⟫_ℝ := by
  rw [sobolevDivL_apply, sobolevDivL_apply, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def, L2.inner_def]
  have hsub : (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    SetLike.coe_subset_coe.mpr hU
  have hp_res := ae_restrict_of_ae (s := (Ω : Set _)) ((ae_restrict_iff' U.isOpen.measurableSet).1
    (Wkp.value_restrictL_ae hU j P))
  have hv_res := ae_restrict_of_ae (s := (Ω : Set _)) ((ae_restrict_iff' U.isOpen.measurableSet).1
    (w1pPartialDerivL_apply_ae i (v_U i)))
  have hae : (fun x => ⟪Wkp.value j P x, w1pPartialDerivL i (v_Ω i) x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set _)]
      (U : Set _).indicator (fun x =>
        ⟪Wkp.value j (Wkp.restrictL hU j P) x, w1pPartialDerivL i (v_U i) x⟫_ℝ) := by
    filter_upwards [w1pPartialDerivL_apply_ae i (v_Ω i), hgrad i, hp_res, hv_res] with x h1 h2 h3 h4
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, h1, h2, indicator_of_mem hxU, h4 hxU, h3 hxU]
    · rw [indicator_of_notMem hxU, h1, h2, indicator_of_notMem hxU, inner_zero_left,
        inner_zero_right]
  rw [integral_congr_ae hae, integral_indicator U.isOpen.measurableSet,
    Measure.restrict_restrict U.isOpen.measurableSet, inter_eq_left.mpr hsub]

private theorem inner_l2_vec_restrict_ext {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) (f : SobolevHkVec Ω 0) (v_U : SobolevH1Vec U) (v_Ω : SobolevH1Vec Ω)
    (hval : ∀ i : Fin d, W1p.value (v_Ω i) =ᵐ[volume.restrict (Ω : Set _)]
      (U : Set _).indicator (W1p.value (v_U i))) :
    ⟪f, sobolevH1VecValueL v_Ω⟫_ℝ =
      ⟪sobolevHkVecRestrictL hU 0 f, sobolevH1VecValueL v_U⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sobolevH1VecValueL_apply, sobolevH1VecValueL_apply, sobolevHkVecRestrictL_apply,
    L2.inner_def, L2.inner_def]
  have hsub : (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    SetLike.coe_subset_coe.mpr hU
  have hf_res := ae_restrict_of_ae (s := (Ω : Set _)) ((ae_restrict_iff' U.isOpen.measurableSet).1
    (Wkp.value_restrictL_ae hU 0 (f i)))
  have hae : (fun x => ⟪(f i : Lp ℝ 2 _) x, W1p.value (v_Ω i) x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set _)]
      (U : Set _).indicator (fun x =>
        ⟪(Wkp.restrictL hU 0 (f i) : Lp ℝ 2 _) x, W1p.value (v_U i) x⟫_ℝ) := by
    filter_upwards [hval i, hf_res] with x h1 h2
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, h1, indicator_of_mem hxU]
      have hf' := h2 hxU
      rw [Wkp.value_zero, Wkp.value_zero] at hf'
      rw [hf']
    · rw [indicator_of_notMem hxU, h1, indicator_of_notMem hxU, inner_zero_right]
  rw [integral_congr_ae hae, integral_indicator U.isOpen.measurableSet,
    Measure.restrict_restrict U.isOpen.measurableSet, inter_eq_left.mpr hsub]

private theorem sobolevDivL_restrict_eq {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) {j : ℕ} (u : SobolevH1Vec Ω) (g : Wkp volume Ω 2 (j + 1))
    (hdiv : sobolevDivL u = Wkp.value (j + 1) g) :
    sobolevDivL (sobolevH1VecRestrictL hU u) =
      Wkp.value (j + 1) (Wkp.restrictL hU (j + 1) g) := by
  refine Lp.ext ?_
  have hsub : (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    SetLike.coe_subset_coe.mpr hU
  have hd_eq : sobolevDivL u =ᵐ[volume.restrict (U : Set _)] Wkp.value (j + 1) g :=
    ae_restrict_of_ae_restrict_of_subset hsub (Lp.ext_iff.1 hdiv)
  have hs1 := Lp.coeFn_finsetSum Finset.univ
    (fun i : Fin d => w1pPartialDerivL i (sobolevH1VecRestrictL hU u i))
  have hs2 := ae_restrict_of_ae_restrict_of_subset hsub
    (Lp.coeFn_finsetSum Finset.univ (fun i : Fin d => w1pPartialDerivL i (u i)))
  have hp1 := ae_all_iff.2 fun i : Fin d =>
    w1pPartialDerivL_apply_ae i (sobolevH1VecRestrictL hU u i)
  have hp2 := ae_all_iff.2 fun i : Fin d =>
    ae_restrict_of_ae_restrict_of_subset hsub (w1pPartialDerivL_apply_ae i (u i))
  have hgr := ae_all_iff.2 fun i : Fin d => W1p.gradient_restrictL_ae hU (u i)
  filter_upwards [hd_eq, hs1, hs2, hp1, hp2, hgr, Wkp.value_restrictL_ae hU (j + 1) g]
    with x hd h1 h2 h3 h4 h5 h6
  rw [h6, ← hd, sobolevDivL_apply, sobolevDivL_apply, h1, h2, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h3 i, h4 i, sobolevH1VecRestrictL_apply, h5 i]

private theorem map_unrotVec_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (T : X →L[ℝ] Y) (a : X) (b : Fin (d - 1) → X) (i : Fin d) :
    T ((unrotVec g_chart a b) i) =
      (chartFrame g_chart none i) • T a +
      ∑ m : Fin (d - 1), (chartFrame g_chart (some m) i) • T (b m) := by
  rw [unrotVec_apply, map_add, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun m _ => map_smul T _ _

private theorem map_unrotVec_eq_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (T : X →L[ℝ] Y) {a : X} {b : Fin (d - 1) → X} (ha : T a = 0) (hb : ∀ m, T (b m) = 0)
    (i : Fin d) : T ((unrotVec g_chart a b) i) = 0 := by
  rw [map_unrotVec_apply, ha, smul_zero, zero_add]
  exact Finset.sum_eq_zero fun m _ => by rw [hb m, smul_zero]

private theorem map_rotCompL_eq_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (T : X →L[ℝ] Y) (α : Option (Fin (d - 1))) {u : PiLp 2 fun _ : Fin d => X}
    (hu : ∀ i, T (u i) = 0) : T (rotCompL g_chart α u) = 0 := by
  rw [rotCompL_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hu i, smul_zero]

private theorem rotCompL_vecPartialBoundaryTraceL (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (α : Option (Fin (d - 1))) (u : SobolevH1Vec Ω) :
    rotCompL g_chart α (vecPartialBoundaryTraceL hd hLip Γ u) =
      partialBoundaryTraceL hd hLip Γ (rotCompL g_chart α u) := by
  rw [show vecPartialBoundaryTraceL hd hLip Γ u =
      WithLp.toLp 2 fun i => partialBoundaryTraceL hd hLip Γ (u i) from
    PiLp.ext fun i => vecPartialBoundaryTraceL_apply hd hLip Γ u i]
  exact (rotCompL_piLpMap g_chart (partialBoundaryTraceL hd hLip Γ) α u).symm

private theorem value_unrotVec_ae_zero_of_ae_zero {Ω_int : Opens (EuclideanSpace ℝ (Fin d))}
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    {S : Set (EuclideanSpace ℝ (Fin d))}
    {a : W1p volume Ω_int 2} {b : Fin (d - 1) → W1p volume Ω_int 2}
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω_int : Set _), x ∉ S → W1p.value a x = 0)
    (hb0 : ∀ m, ∀ᵐ x ∂volume.restrict (Ω_int : Set _), x ∉ S → W1p.value (b m) x = 0)
    (i : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω_int : Set _), x ∉ S → W1p.value ((unrotVec g_chart a b) i) x = 0 := by
  have hval_lin : W1p.value ((unrotVec g_chart a b) i) =
      (chartFrame g_chart none i) • W1p.value a +
      ∑ m : Fin (d - 1), (chartFrame g_chart (some m) i) • W1p.value (b m) :=
    map_unrotVec_apply g_chart
      (W1p.value (mu := volume) (Omega := Ω_int) (p := 2)) a b i
  have hadd := Lp.coeFn_add ((chartFrame g_chart none i) • W1p.value a)
    (∑ m : Fin (d - 1), (chartFrame g_chart (some m) i) • W1p.value (b m))
  have hsum := Lp.coeFn_finsetSum Finset.univ fun m : Fin (d - 1) =>
    (chartFrame g_chart (some m) i) • W1p.value (b m)
  have hsm0 := Lp.coeFn_smul (chartFrame g_chart none i) (W1p.value a)
  have hsmm := ae_all_iff.2 fun m : Fin (d - 1) =>
    Lp.coeFn_smul (chartFrame g_chart (some m) i) (W1p.value (b m))
  filter_upwards [ha0, ae_all_iff.2 hb0, hadd, hsum, hsm0, hsmm] with x hx0 hxm ha hs hs0 hsm hxnot
  rw [hval_lin, ha, Pi.add_apply, hs0, Pi.smul_apply, smul_eq_mul, hx0 hxnot, mul_zero,
    zero_add, hs, Finset.sum_apply]
  exact Finset.sum_eq_zero fun m _ => by
    rw [hsm m, Pi.smul_apply, smul_eq_mul, hxm m hxnot, mul_zero]

private theorem ext_w1p_localizeL_of_ae_zero {Ω_int Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_int : Ω_int ≤ Ω) {S W₁ : Set (EuclideanSpace ℝ (Fin d))} (hS_closed : IsClosed S)
    (hW₁_open : IsOpen W₁) (hS_sub : S ⊆ W₁)
    (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₂_cd : ContDiff ℝ ∞ η₂)
    {M₂ : ℝ} (hM₂ : 0 ≤ M₂) (hη₂_bd : ∀ x, |η₂ x| ≤ M₂) (hη₂_grad : ∀ x, ‖∇ η₂ x‖ ≤ M₂)
    (hη₂_cpt : HasCompactSupport η₂) (hη₂_sub : tsupport η₂ ⊆ (Ω_int : Set _))
    (hη₂_one : ∀ x ∈ W₁, η₂ x = 1) (u : W1p volume Ω_int 2)
    (hu0 : ∀ᵐ x ∂volume.restrict (Ω_int : Set _), x ∉ S → W1p.value u x = 0) :
    let extL := W1p.localizeL hΩ_int η₂ hη₂_cd hM₂ (fun x _ => hη₂_bd x)
      (fun x _ => hη₂_grad x) (fun _ hx => hη₂_sub hx.2)
    extL u ∈ w1p0Submodule volume Ω 2 ∧
    (W1p.value (extL u) =ᵐ[volume.restrict (Ω : Set _)] (Ω_int : Set _).indicator (W1p.value u)) ∧
    (W1p.gradient (extL u) =ᵐ[volume.restrict (Ω : Set _)]
      (Ω_int : Set _).indicator (W1p.gradient u)) := by
  intro extL
  have hg_int_zero : ∀ᵐ x ∂volume.restrict (Ω_int : Set _), x ∉ S → W1p.gradient u x = 0 :=
    W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed hS_closed hu0
  have hη₂_grad0 : ∀ x ∈ W₁, ∇ η₂ x = 0 := fun x hx => by
    have heq : η₂ =ᶠ[𝓝 x] Function.const (EuclideanSpace ℝ (Fin d)) (1 : ℝ) :=
      Filter.eventually_of_mem (hW₁_open.mem_nhds hx) hη₂_one
    rw [heq.gradient_eq, gradient_const]
  have hval := W1p.value_localizeL_ae hΩ_int hη₂_cd hM₂ (fun x _ => hη₂_bd x)
    (fun x _ => hη₂_grad x) (fun _ hx => hη₂_sub hx.2) u
  have hv0 := ae_restrict_of_ae (s := (Ω : Set _))
    ((ae_restrict_iff' Ω_int.isOpen.measurableSet).1 hu0)
  have hg0 := ae_restrict_of_ae (s := (Ω : Set _))
    ((ae_restrict_iff' Ω_int.isOpen.measurableSet).1 hg_int_zero)
  refine ⟨W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hη₂_cpt
      (hη₂_sub.trans (SetLike.coe_subset_coe.mpr hΩ_int)) ?_, ?_, ?_⟩
  · filter_upwards [hval] with x hx hxnot
    rw [hx]; by_cases hxI : x ∈ (Ω_int : Set _)
    · rw [indicator_of_mem hxI, image_eq_zero_of_notMem_tsupport hxnot, zero_smul]
    · rw [indicator_of_notMem hxI]
  · filter_upwards [hval, hv0] with x hx hv0'
    rw [hx]; by_cases hxI : x ∈ (Ω_int : Set _)
    · rw [indicator_of_mem hxI, indicator_of_mem hxI]
      by_cases hxt : x ∈ S
      · rw [hη₂_one x (hS_sub hxt), one_smul]
      · rw [hv0' hxI hxt, smul_zero]
    · rw [indicator_of_notMem hxI, indicator_of_notMem hxI]
  · filter_upwards [W1p.gradient_localizeL_ae hΩ_int hη₂_cd hM₂ (fun x _ => hη₂_bd x)
      (fun x _ => hη₂_grad x) (fun _ hx => hη₂_sub hx.2) u, hv0, hg0] with x hx hv0' hg0'
    rw [hx]; by_cases hxI : x ∈ (Ω_int : Set _)
    · rw [indicator_of_mem hxI, indicator_of_mem hxI]
      by_cases hxt : x ∈ S
      · rw [hη₂_one x (hS_sub hxt), hη₂_grad0 x (hS_sub hxt), one_smul, smul_zero, add_zero]
      · rw [hv0' hxI hxt, hg0' hxI hxt, smul_zero, zero_smul, add_zero]
    · rw [indicator_of_notMem hxI, indicator_of_notMem hxI]

private theorem ext_w1p_chartPullback_ae {Ω_int Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_int : Ω_int ≤ Ω) {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ M₂ : ℝ}
    (hchart : (Ω_int : Set _).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁) (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₂_cd : ContDiff ℝ ∞ η₂)
    (hM₂ : 0 ≤ M₂) (hη₂_bd : ∀ x, |η₂ x| ≤ M₂) (hη₂_grad : ∀ x, ‖∇ η₂ x‖ ≤ M₂)
    (hη₂_cpt : HasCompactSupport η₂) (hη₂_sub : tsupport η₂ ⊆ (Ω_int : Set _))
    {W₁ : Set (EuclideanSpace ℝ (Fin d))} (hW₁_open : IsOpen W₁)
    (hη₁_sub_W₁ : tsupport η₁ ⊆ W₁) (hη₂_one : ∀ x ∈ W₁, η₂ x = 1)
    (w₀ : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (w' : Fin (d - 1) →
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let pb := chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
    let v_int : SobolevH1Vec Ω_int := unrotVec g_chart (pb w₀) (fun m => pb (w' m))
    let extL : W1p volume Ω_int 2 →L[ℝ] W1p volume Ω 2 :=
      W1p.localizeL hΩ_int η₂ hη₂_cd hM₂ (fun x _ => hη₂_bd x) (fun x _ => hη₂_grad x)
        (fun _ hx => hη₂_sub hx.2)
    let v_Ω : SobolevH1Vec Ω := WithLp.toLp 2 fun i => extL (v_int i)
    (∀ i : Fin d, v_Ω i ∈ w1p0Submodule volume Ω 2) ∧
    (∀ i : Fin d, W1p.value (v_Ω i) =ᵐ[volume.restrict (Ω : Set _)]
      (Ω_int : Set _).indicator (W1p.value (v_int i))) ∧
    (∀ i : Fin d, W1p.gradient (v_Ω i) =ᵐ[volume.restrict (Ω : Set _)]
      (Ω_int : Set _).indicator (W1p.gradient (v_int i))) := by
  intro pb v_int extL v_Ω
  have hpb0 : ∀ w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2,
      ∀ᵐ x ∂volume.restrict (Ω_int : Set _), x ∉ tsupport η₁ → W1p.value (pb w) x = 0 := fun w => by
    filter_upwards [value_chartPullbackTestL_ae hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w]
      with x hx hxnot
    by_cases hxU : x ∈ (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _)
    · rw [hx, indicator_of_mem hxU, image_eq_zero_of_notMem_tsupport hxnot, zero_mul]
    · rw [hx, indicator_of_notMem hxU]
  have hall : ∀ i : Fin d,
      extL (v_int i) ∈ w1p0Submodule volume Ω 2 ∧
      (W1p.value (extL (v_int i)) =ᵐ[volume.restrict (Ω : Set _)]
        (Ω_int : Set _).indicator (W1p.value (v_int i))) ∧
      (W1p.gradient (extL (v_int i)) =ᵐ[volume.restrict (Ω : Set _)]
        (Ω_int : Set _).indicator (W1p.gradient (v_int i))) := fun i =>
    ext_w1p_localizeL_of_ae_zero hΩ_int (isClosed_tsupport η₁) hW₁_open hη₁_sub_W₁
      η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_cpt hη₂_sub hη₂_one (v_int i)
      (value_unrotVec_ae_zero_of_ae_zero g_chart (hpb0 w₀) (fun m => hpb0 (w' m)) i)
  exact ⟨fun i => (hall i).1, fun i => (hall i).2.1, fun i => (hall i).2.2⟩

private theorem integral_halfSpaceTrace_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {j : ℕ}
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ y : E,
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
          (Wkp.firstOrder j (0 : Wkp (volume : Measure (WithLp 2 (ℝ × E)))
            (normalHalfSpace (E := E) 0) 2 (j + 1))) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y = 0 := by
  let fo := Wkp.firstOrderL (mu := (volume : Measure (WithLp 2 (ℝ × E))))
    (Omega := normalHalfSpace (E := E) 0) (p := 2) j
  let tr := W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
  have h0 : tr (Wkp.firstOrder j (0 : Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (j + 1))) = 0 :=
    (congrArg tr ((Wkp.firstOrderL_apply j 0).symm.trans fo.map_zero)).trans tr.map_zero
  change ∫ y : E, tr (Wkp.firstOrder j _) y * tr w y = 0
  rw [h0]
  refine (integral_congr_ae ?_).trans (MeasureTheory.integral_zero E ℝ)
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with y hy
  rw [hy, Pi.zero_apply, zero_mul]

private theorem halfSpaceTrace_zero_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] {j : ℕ}
    (w₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (w' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ((∫ y : E,
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
          (Wkp.firstOrder j (0 : Wkp (volume : Measure (WithLp 2 (ℝ × E)))
            (normalHalfSpace (E := E) 0) 2 (j + 1))) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w₀ y) +
      ∑ i : ι, ∫ y : E,
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
          (Wkp.firstOrder j (0 : Wkp (volume : Measure (WithLp 2 (ℝ × E)))
            (normalHalfSpace (E := E) 0) 2 (j + 1))) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (w' i) y) = 0 := by
  rw [integral_halfSpaceTrace_zero w₀,
    Finset.sum_eq_zero (fun i _ => integral_halfSpaceTrace_zero (w' i)), add_zero]

private def LocalStokesLiftProp {k j : ℕ} {γ ν : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (V : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) : Prop :=
  let hd := Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim
  let hLip := hP.isBoundedLipschitzDomain
  ∀ (f : SobolevHkVec Ω j) (g : Wkp volume Ω 2 (j + 1)) (U_D : SobolevHkVec Ω (k + 2))
    (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hLip ΓD))
    (U_j : SobolevHkVec Ω (j + 1)) (P_j : Wkp volume Ω 2 j),
    let u₁ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_j
    let uD : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D
    (∀ v : MixedDirichletH1Vec hd hLip ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL hd hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL hd hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ) →
    u₁ - uD ∈ mixedDirichletSubmodule hd hLip ΓD →
    (∀ v : MixedDirichletH1Vec hd hLip ΓD,
      ν * ⟪sobolevGradL u₁, sobolevGradL (v : SobolevH1Vec Ω)⟫_ℝ -
        ⟪Wkp.value j P_j, sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ =
        ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
          G_N v) →
    sobolevDivL u₁ = Wkp.value (j + 1) g →
    ∃ (U_loc : SobolevHkVec (V ⊓ Ω) (j + 2)) (P_loc : Wkp volume (V ⊓ Ω) 2 (j + 1)),
      (∀ i : Fin d,
        Wkp.value (j + 2) (U_loc i) =ᵐ[volume.restrict ((V ⊓ Ω : Opens _) : Set _)]
          Wkp.value (j + 1) (U_j i)) ∧
      (Wkp.value (j + 1) P_loc =ᵐ[volume.restrict ((V ⊓ Ω : Opens _) : Set _)]
        Wkp.value j P_j) ∧
      ‖U_loc‖ + ‖P_loc‖ ≤ C * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖)

end Helpers

section LocalLifts

variable {d : ℕ}

private theorem stokes_interior_weak_eq {k j : ℕ} {ν : ℝ}
    {Ω_int Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_int : Ω_int ≤ Ω) {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ M₂ : ℝ}
    (hchart : (Ω_int : Set _).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁) (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_cyl : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₂_cd : ContDiff ℝ ∞ η₂)
    (hM₂ : 0 ≤ M₂) (hη₂_bd : ∀ x, |η₂ x| ≤ M₂) (hη₂_grad : ∀ x, ‖∇ η₂ x‖ ≤ M₂)
    (hη₂_cpt : HasCompactSupport η₂) (hη₂_sub : tsupport η₂ ⊆ (Ω_int : Set _))
    {W₁ : Set (EuclideanSpace ℝ (Fin d))} (hW₁_open : IsOpen W₁)
    (hη₁_sub_W₁ : tsupport η₁ ⊆ W₁) (hη₂_one : ∀ x ∈ W₁, η₂ x = 1)
    (f : SobolevHkVec Ω j) (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hLip ΓD))
    (U_j : SobolevHkVec Ω (j + 1)) (P_j : Wkp volume Ω 2 j)
    (hGN : ∀ v : MixedDirichletH1Vec hd hLip ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL hd hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL hd hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    (hweak : ∀ v : MixedDirichletH1Vec hd hLip ΓD,
      ν * ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_j),
          sobolevGradL (v : SobolevH1Vec Ω)⟫_ℝ -
        ⟪Wkp.value j P_j, sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ =
        ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
          G_N v)
    (w₀ : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (w' : Fin (d - 1) →
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let pb := chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl
    let v_int : SobolevH1Vec Ω_int := unrotVec g_chart (pb w₀) (fun i => pb (w' i))
    ν * ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega)
          (sobolevHkVecRestrictL hΩ_int (j + 1) U_j)), sobolevGradL v_int⟫_ℝ -
      ⟪Wkp.value j (Wkp.restrictL hΩ_int j P_j), sobolevDivL v_int⟫_ℝ =
      ⟪sobolevHkVecCastLEL (Nat.zero_le j) (sobolevHkVecRestrictL hΩ_int j f),
          sobolevH1VecValueL v_int⟫_ℝ +
      ((∫ y : E,
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
            (Wkp.firstOrder j (0 : Wkp volume (normalHalfSpace (E := E) 0) 2 (j + 1))) y *
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w₀ y) +
        ∑ i : Fin (d - 1), ∫ y : E,
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
            (Wkp.firstOrder j (0 : Wkp volume (normalHalfSpace (E := E) 0) 2 (j + 1))) y *
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (w' i) y) := by
  intro E pb v_int
  let u₁ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_j
  have hu1_int : (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega)
        (sobolevHkVecRestrictL hΩ_int (j + 1) U_j) : SobolevH1Vec Ω_int) =
      sobolevH1VecRestrictL hΩ_int u₁ :=
    (sobolevHkVecCastLEL_restrict_eq hΩ_int (show 1 ≤ j + 1 by omega) U_j).trans
      (sobolevHkVecRestrictL_one_eq hΩ_int u₁)
  have hmain : ν * ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega)
          (sobolevHkVecRestrictL hΩ_int (j + 1) U_j)), sobolevGradL v_int⟫_ℝ -
        ⟪Wkp.value j (Wkp.restrictL hΩ_int j P_j), sobolevDivL v_int⟫_ℝ =
        ⟪sobolevHkVecCastLEL (Nat.zero_le j) (sobolevHkVecRestrictL hΩ_int j f),
          sobolevH1VecValueL v_int⟫_ℝ := by
    have hext := ext_w1p_chartPullback_ae hΩ_int hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl
      η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_cpt hη₂_sub hW₁_open hη₁_sub_W₁ hη₂_one w₀ w'
    let extL : W1p volume Ω_int 2 →L[ℝ] W1p volume Ω 2 :=
      W1p.localizeL hΩ_int η₂ hη₂_cd hM₂ (fun x _ => hη₂_bd x) (fun x _ => hη₂_grad x)
        (fun _ hx => hη₂_sub hx.2)
    let v_Ω : SobolevH1Vec Ω := WithLp.toLp 2 fun i => extL (v_int i)
    have hv_memD : v_Ω ∈ mixedDirichletSubmodule hd hLip ΓD := by
      rw [mem_mixedDirichletSubmodule_iff]
      exact vecPartialBoundaryTraceL_eq_zero_of_mem_w1p0 hd hLip ΓD hext.1
    have hGN0 : G_N ⟨v_Ω, hv_memD⟩ = 0 := by
      rw [hGN ⟨v_Ω, hv_memD⟩, vecPartialBoundaryTraceL_eq_zero_of_mem_w1p0 hd hLip ΓN hext.1,
        inner_zero_right]
    have hw_Ω : ν * ⟪sobolevGradL u₁, sobolevGradL v_Ω⟫_ℝ -
        ⟪Wkp.value j P_j, sobolevDivL v_Ω⟫_ℝ =
        ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL v_Ω⟫_ℝ :=
      (hweak ⟨v_Ω, hv_memD⟩).trans ((congrArg (_ + ·) hGN0).trans (add_zero _))
    have h1 : ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega)
          (sobolevHkVecRestrictL hΩ_int (j + 1) U_j)), sobolevGradL v_int⟫_ℝ =
        ⟪sobolevGradL u₁, sobolevGradL v_Ω⟫_ℝ :=
      (congrArg (fun x => ⟪sobolevGradL x, sobolevGradL v_int⟫_ℝ) hu1_int).trans
        (inner_sobolevGradL_restrict_ext hΩ_int u₁ v_int v_Ω hext.2.2).symm
    have h2 : ⟪Wkp.value j (Wkp.restrictL hΩ_int j P_j), sobolevDivL v_int⟫_ℝ =
        ⟪Wkp.value j P_j, sobolevDivL v_Ω⟫_ℝ :=
      (inner_l2_sobolevDivL_restrict_ext hΩ_int P_j v_int v_Ω hext.2.2).symm
    have h3 : ⟪sobolevHkVecCastLEL (Nat.zero_le j) (sobolevHkVecRestrictL hΩ_int j f),
          sobolevH1VecValueL v_int⟫_ℝ =
        ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL v_Ω⟫_ℝ :=
      (congrArg (fun x => ⟪x, sobolevH1VecValueL v_int⟫_ℝ)
        (sobolevHkVecCastLEL_restrict_eq hΩ_int (Nat.zero_le j) f)).trans
        (inner_l2_vec_restrict_ext hΩ_int (sobolevHkVecCastLEL (Nat.zero_le j) f)
          v_int v_Ω hext.2.1).symm
    exact (congrArg₂ (fun a b => ν * a - b) h1 h2).trans (hw_Ω.trans h3.symm)
  exact hmain.trans ((add_zero _).symm.trans
    (congrArg (_ + ·) (halfSpaceTrace_zero_sum (E := E) (j := j) w₀ w').symm))

/-- **Interior local step-`j` Stokes lift**: around any interior point `z ∈ Ω`, there is an open
neighborhood `V ∋ z` and a uniform constant `C > 0` such that every weak mixed Stokes solution
`(U_j, P_j) ∈ H^{j+1}(Ω) × H^j(Ω)` lifts on `V ⊓ Ω` to `H^{j+2} × H^{j+1}`. -/
private theorem stokes_local_interior_lift {k j : ℕ} (hjk : j ≤ k) {γ ν : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hν : 0 < ν) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (Ω : Set _)) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      z ∈ (V : Set _) ∧ 0 < C ∧ LocalStokesLiftProp (j := j) (ν := ν) hP V C := by
  let hd := Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim
  let hLip := hP.isBoundedLipschitzDomain
  have hd2 : 2 ≤ d := hP.isBoundedCkHolderDomain.two_le_dim
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let b : OrthonormalBasis (Fin (d - 1)) ℝ E := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.1 Ω.isOpen z hz
  let r : ℝ := R / 6
  have hr : 0 < r := by positivity
  have hball6r : Metric.ball z (6 * r) ⊆ (Ω : Set _) := by
    have h6 : 6 * r = R := by dsimp only [r]; ring
    rwa [h6]
  let p₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (r, (0 : E))
  let g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.constVAdd ℝ _ (-z)).trans
      ((euclideanSplitEquiv hd).toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.constVAdd ℝ _ p₀))
  have hg_z : g_chart z = p₀ := by
    change p₀ +ᵥ (euclideanSplitEquiv hd) ((-z) +ᵥ z) = p₀
    rw [vadd_eq_add, vadd_eq_add, neg_add_cancel, map_zero, add_zero]
  let Ω_int : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Metric.ball z (6 * r) ∩ {x | 0 < (g_chart x).fst},
      Metric.isOpen_ball.inter (isOpen_lt continuous_const
        ((WithLp.prod_continuous_ofLp 2 ℝ E).fst.comp g_chart.continuous))⟩
  have hΩ_int : Ω_int ≤ Ω := fun x hx => hball6r hx.1
  let ψ_loc : E → ℝ := fun _ => 0
  have hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc := contDiff_const
  have hψ_bd : ∀ i, 1 ≤ i → i ≤ k + 2 → ∀ y, ‖iteratedFDeriv ℝ i ψ_loc y‖ ≤ 0 := fun i hi _ y => by
    rw [iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, norm_zero]
  have hψ_grad0 : ∀ y, _root_.gradient ψ_loc y = 0 := fun y => by
    change _root_.gradient (Function.const E (0 : ℝ)) y = 0
    rw [gradient_const]
  have hψ_grad : IsBoundedContDiffVec b (k + 1) (fun y => _root_.gradient ψ_loc y) :=
    (isBoundedContDiffVec_iff b (k + 1) _).2 fun i => by
      have hEq : (fun y : E => ⟪_root_.gradient ψ_loc y, b i⟫_ℝ) = fun _ => 0 :=
        funext fun y => by rw [hψ_grad0 y, inner_zero_left]
      rw [hEq]
      exact IsBoundedContDiff.const (k + 1) 0
  have hosc : ∀ y, ‖_root_.gradient ψ_loc y - (0 : E)‖ ≤ 1 / 4 := fun y => by
    rw [hψ_grad0 y, sub_zero, norm_zero]; norm_num
  have hsetup := interior_chart_setup hr g_chart hg_z
  have hchart_int : (Ω_int : Set _).IsLipschitzChartWith 0 g_chart ψ_loc (3 * r) r := hsetup.1
  have hball_half_cyl : Metric.ball z (r / 2) ⊆ g_chart ⁻¹' normalCylinder (3 * r) r := hsetup.2.1
  have hball_half_int : Metric.ball z (r / 2) ⊆ (Ω_int : Set _) := hsetup.2.2
  obtain ⟨V, W₁, η₁, M₁, η₂, M₂, hzV, hVW₁, hW₁_open, hW₁_sub,
    hη₁_cd, hM₁, hη₁_bd, hη₁_grad, hη₁_sub_W₁, hη₁_one_V,
    hη₂_cd, hM₂, hη₂_bd, hη₂_grad, hη₂_cpt, hη₂_ts, hη₂_one⟩ :=
    exists_nested_cutoffs_in_open Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity : 0 < r / 2))
  have hVO_int_sub : V ⊓ Ω_int ≤ chartEpigraph g_chart hψ_cd.continuous := fun x hx => by
    rw [mem_chartEpigraph]
    exact hx.2.2
  have hVO_le : V ⊓ Ω ≤ V ⊓ Ω_int := fun x hx => ⟨hx.1, hball_half_int (hW₁_sub (hVW₁ hx.1))⟩
  have hη₁_cyl : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder (3 * r) r :=
    hη₁_sub_W₁.trans (hW₁_sub.trans hball_half_cyl)
  refine Exists.elim (stokes_chart_step_lift hd2 hjk hν false le_rfl hψ_cd hψ_bd hψ_grad hosc
    hchart_int η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl
    η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad (hη₂_ts.trans hball_half_cyl)
    hW₁_open hη₁_sub_W₁ hη₂_one hη₁_one_V hVO_int_sub) fun C hCs => ?_
  have hC := hCs.1
  have hstep := hCs.2
  refine ⟨V, C, hzV, hC, fun f g U_D G_N_lift G_N U_j P_j => ?_⟩
  intro u₁ _ hGN _ hweak hdiv
  let f_int := sobolevHkVecRestrictL hΩ_int j f
  let g_int := Wkp.restrictL hΩ_int (j + 1) g
  let U_int := sobolevHkVecRestrictL hΩ_int (j + 1) U_j
  let P_int := Wkp.restrictL hΩ_int j P_j
  have hu1_int : (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_int : SobolevH1Vec Ω_int) =
      sobolevH1VecRestrictL hΩ_int u₁ :=
    (sobolevHkVecCastLEL_restrict_eq hΩ_int (show 1 ≤ j + 1 by omega) U_j).trans
      (sobolevHkVecRestrictL_one_eq hΩ_int u₁)
  have hdiv_int : sobolevDivL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_int) =
      Wkp.value (j + 1) g_int := by
    rw [hu1_int]
    exact sobolevDivL_restrict_eq hΩ_int u₁ g hdiv
  obtain ⟨U_loc', P_loc', hU_ae', hP_ae', hbd'⟩ :=
    hstep f_int g_int 0 (fun _ => 0) U_int P_int (fun h => by cases h)
      (fun w₀ w' _ => stokes_interior_weak_eq hd hLip hΩ_int hchart_int η₁ hη₁_cd hM₁ hη₁_bd
        hη₁_grad hη₁_cyl η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_cpt (hη₂_ts.trans hball_half_int)
        hW₁_open hη₁_sub_W₁ hη₂_one f G_N_lift G_N U_j P_j hGN hweak w₀ w') hdiv_int
  refine ⟨sobolevHkVecRestrictL hVO_le (j + 2) U_loc', Wkp.restrictL hVO_le (j + 1) P_loc',
    fun i => ?_, ?_, ?_⟩
  · have h1 := Wkp.value_restrictL_ae hVO_le (j + 2) (U_loc' i)
    have h2 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVO_le) (hU_ae' i)
    have h3 := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (hVO_le.trans inf_le_right))
      (Wkp.value_restrictL_ae hΩ_int (j + 1) (U_j i))
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [sobolevHkVecRestrictL_apply, hx1, hx2, sobolevHkVecRestrictL_apply, hx3]
  · have h1 := Wkp.value_restrictL_ae hVO_le (j + 1) P_loc'
    have h2 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVO_le) hP_ae'
    have h3 := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (hVO_le.trans inf_le_right))
      (Wkp.value_restrictL_ae hΩ_int j P_j)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  · have h0_sum : (‖(0 : Wkp volume (normalHalfSpace (E := E) 0) 2 (j + 1))‖ +
        ∑ _ : Fin (d - 1), ‖(0 : Wkp volume (normalHalfSpace (E := E) 0) 2 (j + 1))‖) = 0 := by simp
    rw [h0_sum, add_zero] at hbd'
    have hsum_le : ‖f_int‖ + ‖g_int‖ + ‖U_int‖ + ‖P_int‖ ≤
        ‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖ := by
      linarith only [norm_sobolevHkVecRestrictL_le hΩ_int j f,
        Wkp.norm_restrictL_le hΩ_int (j + 1) g, norm_sobolevHkVecRestrictL_le hΩ_int (j + 1) U_j,
        Wkp.norm_restrictL_le hΩ_int j P_j, norm_nonneg U_D, norm_nonneg G_N_lift]
    calc ‖sobolevHkVecRestrictL hVO_le (j + 2) U_loc'‖ + ‖Wkp.restrictL hVO_le (j + 1) P_loc'‖
        ≤ ‖U_loc'‖ + ‖P_loc'‖ :=
          add_le_add (norm_sobolevHkVecRestrictL_le hVO_le (j + 2) U_loc')
            (Wkp.norm_restrictL_le hVO_le (j + 1) P_loc')
      _ ≤ C * (‖f_int‖ + ‖g_int‖ + ‖U_int‖ + ‖P_int‖) := hbd'
      _ ≤ C * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖) :=
          mul_le_mul_of_nonneg_left hsum_le hC.le

private theorem inner_add_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : ℝ) (x y z : E) : ⟪x + ν • y, z⟫_ℝ = ⟪x, z⟫_ℝ + ν * ⟪y, z⟫_ℝ := by
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]

private theorem stokes_gn_zero_of_mem_w1p0 (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g_N : PiLp 2 (fun _ : Fin d => Lp ℝ 2 ((euclideanSurfaceMeasure Ω).restrict ΓN)))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hLip ΓD))
    (hGN : ∀ v : MixedDirichletH1Vec hd hLip ΓD,
      G_N v = ⟪g_N, vecPartialBoundaryTraceL hd hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    {v_Ω : SobolevH1Vec Ω} (hv_w1p0 : ∀ i : Fin d, v_Ω i ∈ w1p0Submodule volume Ω 2)
    (hv_memD : v_Ω ∈ mixedDirichletSubmodule hd hLip ΓD) :
    G_N ⟨v_Ω, hv_memD⟩ = 0 :=
  (hGN ⟨v_Ω, hv_memD⟩).trans
    ((congrArg (⟪g_N, ·⟫_ℝ)
      (vecPartialBoundaryTraceL_eq_zero_of_mem_w1p0 hd hLip ΓN hv_w1p0)).trans
      (inner_zero_right _))

private theorem stokes_dirichlet_weak_shift {k j : ℕ} (hjk : j ≤ k) {ν q_val : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : SobolevHkVec Ω j) (U_D : SobolevHkVec Ω (k + 2))
    (U_j : SobolevHkVec Ω (j + 1)) (v_Ω : SobolevH1Vec Ω)
    (hv_w1p0 : ∀ i : Fin d, v_Ω i ∈ w1p0Submodule volume Ω 2)
    (hw_Ω : ν * ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_j),
        sobolevGradL v_Ω⟫_ℝ - q_val =
      ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL v_Ω⟫_ℝ) :
    let U_D2 : SobolevHkVec Ω (j + 2) := sobolevHkVecCastLEL (show j + 2 ≤ k + 2 by omega) U_D
    let U_D1 : SobolevHkVec Ω (j + 1) := sobolevHkVecCastLEL (show j + 1 ≤ k + 2 by omega) U_D
    ν * ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) (U_j - U_D1)),
        sobolevGradL v_Ω⟫_ℝ - q_val =
      ⟪sobolevHkVecCastLEL (Nat.zero_le j) (f + ν • sobolevLaplacianL (Ω := Ω) j U_D2),
        sobolevH1VecValueL v_Ω⟫_ℝ := by
  intro U_D2 U_D1
  let u₁ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_j
  let uD₂ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ j + 2 by omega) U_D2
  have hu_sub : sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) (U_j - U_D1) = u₁ - uD₂ := by
    let cast1 := sobolevHkVecCastLEL (Ω := Ω) (show 1 ≤ j + 1 by omega)
    refine (cast1.map_sub U_j U_D1).trans (congrArg (u₁ - ·) ?_)
    exact (sobolevHkVecCastLEL_comp_apply (show 1 ≤ j + 1 by omega)
      (show j + 1 ≤ k + 2 by omega) U_D).trans
      (sobolevHkVecCastLEL_comp_apply (show 1 ≤ j + 2 by omega)
        (show j + 2 ≤ k + 2 by omega) U_D).symm
  have hgrad_sub : sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) (U_j - U_D1)) =
      sobolevGradL u₁ - sobolevGradL uD₂ :=
    (congrArg sobolevGradL hu_sub).trans (sobolevGradL.map_sub u₁ uD₂)
  have hgrad_til : ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) (U_j - U_D1)),
        sobolevGradL v_Ω⟫_ℝ =
      ⟪sobolevGradL u₁, sobolevGradL v_Ω⟫_ℝ +
        ⟪sobolevHkVecCastLEL (Nat.zero_le j) (sobolevLaplacianL (Ω := Ω) j U_D2),
          sobolevH1VecValueL v_Ω⟫_ℝ := by
    refine (congrArg (⟪·, sobolevGradL v_Ω⟫_ℝ) hgrad_sub).trans ?_
    rw [inner_sub_left, inner_sobolevGradL_eq_neg_laplacian_of_mem_w1p0 j U_D2 hv_w1p0,
      sub_neg_eq_add]
  have hftil_eq : ⟪sobolevHkVecCastLEL (Nat.zero_le j)
        (f + ν • sobolevLaplacianL (Ω := Ω) j U_D2), sobolevH1VecValueL v_Ω⟫_ℝ =
      ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL v_Ω⟫_ℝ +
        ν * ⟪sobolevHkVecCastLEL (Nat.zero_le j) (sobolevLaplacianL (Ω := Ω) j U_D2),
          sobolevH1VecValueL v_Ω⟫_ℝ := by
    let T := sobolevHkVecCastLEL (Ω := Ω) (Nat.zero_le j)
    have h1 : T (f + ν • sobolevLaplacianL (Ω := Ω) j U_D2) =
        T f + ν • T (sobolevLaplacianL (Ω := Ω) j U_D2) :=
      (T.map_add f _).trans (congrArg (T f + ·) (T.map_smul ν _))
    exact (congrArg (⟪·, sobolevH1VecValueL v_Ω⟫_ℝ) h1).trans
      (inner_add_smul_left ν (T f) (T (sobolevLaplacianL (Ω := Ω) j U_D2))
        (sobolevH1VecValueL v_Ω))
  exact (congrArg (· - q_val)
      ((congrArg (ν * ·) hgrad_til).trans (mul_add _ _ _))).trans
    ((add_sub_right_comm _ _ _).trans
      ((congrArg (· + _) hw_Ω).trans hftil_eq.symm))

/-- **Dirichlet boundary local step-`j` Stokes lift**: around any `z ∈ ΓD`, lifting by `U_D`
reduces to homogeneous Dirichlet data on a localized `C^{k+2}` boundary chart disjoint from `ΓN`. -/
private theorem stokes_local_dirichlet_lift {k j : ℕ} (hjk : j ≤ k) {γ ν : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hν : 0 < ν) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ ΓD) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      z ∈ (V : Set _) ∧ 0 < C ∧ LocalStokesLiftProp (j := j) (ν := ν) hP V C := by
  let hd := Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim
  let hLip := hP.isBoundedLipschitzDomain
  have hd2 : 2 ≤ d := hP.isBoundedCkHolderDomain.two_le_dim
  let E := EuclideanSpace ℝ (Fin (d - 1))
  obtain ⟨g_chart, ψ_loc, a_c, δ, K, L_fl, a₀, V, W₁, η₁, M₁, η₂, M₂,
    hL_fl, hψ_cd, hψ_bd, hψ_grad, hosc, hchart, hzV, hW₁_open,
    hη₁_cd, hM₁, hη₁_bd, hη₁_grad, hη₁_sub_W₁, hη₁_one_V, hη₁_cyl, hη₁_disjN,
    hη₂_cd, hM₂, hη₂_bd, hη₂_grad, hη₂_cyl, hη₂_one, hVO_ineq⟩ :=
    boundary_chart_cutoffs hP.isBoundedCkHolderDomain hP.isClosed_neumann
      (hP.dirichlet_subset_frontier hz) (Set.disjoint_left.1 hP.disjoint hz)
  have hVO_sub : V ⊓ Ω ≤ chartEpigraph g_chart hψ_cd.continuous := fun x hx => by
    rw [mem_chartEpigraph]; exact hVO_ineq x hx
  refine Exists.elim (stokes_chart_step_lift hd2 hjk hν true hL_fl hψ_cd hψ_bd hψ_grad
    hosc hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl
    η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_cyl
    hW₁_open hη₁_sub_W₁ hη₂_one hη₁_one_V hVO_sub) fun C_s hCs => ?_
  have hC_s := hCs.1
  have hstep := hCs.2
  let K_D : ℝ := 1 + ν * ‖sobolevLaplacianL (Ω := Ω) j‖ + ‖sobolevDivHkL (Ω := Ω) (j + 1)‖
  let C_tot : ℝ := C_s * K_D + 1
  have hC_tot : 0 < C_tot := by dsimp only [C_tot, K_D]; positivity
  refine ⟨V, C_tot, hzV, hC_tot, fun f g U_D G_N_lift G_N U_j P_j => ?_⟩
  intro u₁ uD hGN hu_dir hweak hdiv
  let U_D2 : SobolevHkVec Ω (j + 2) := sobolevHkVecCastLEL (show j + 2 ≤ k + 2 by omega) U_D
  let U_D1 : SobolevHkVec Ω (j + 1) := sobolevHkVecCastLEL (show j + 1 ≤ k + 2 by omega) U_D
  let U_til : SobolevHkVec Ω (j + 1) := U_j - U_D1
  let f_til : SobolevHkVec Ω j := f + ν • sobolevLaplacianL (Ω := Ω) j U_D2
  let g_til : Wkp volume Ω 2 (j + 1) := g - sobolevDivHkL (Ω := Ω) (j + 1) U_D2
  have hu_til1 : (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_til : SobolevH1Vec Ω) =
      u₁ - uD := by
    let cast1 := sobolevHkVecCastLEL (Ω := Ω) (show 1 ≤ j + 1 by omega)
    change cast1 (U_j - U_D1) = u₁ - uD
    rw [cast1.map_sub]
    congr 1
    exact sobolevHkVecCastLEL_comp_apply (show 1 ≤ j + 1 by omega) (show j + 1 ≤ k + 2 by omega) U_D
  have hdir_til : true = true → ∀ α : Option (Fin (d - 1)),
      chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl
        (rotCompL g_chart α (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_til)) ∈
        w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 := fun _ α => by
    refine chartForwardLocalizeL_mem_w1p0Submodule hd hLip hP.isClosed_dirichlet
      hP.isClosed_neumann hP.union_eq_frontier hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl
      hη₁_disjN ?_
    refine (congrArg (fun x =>
        partialBoundaryTraceL hd hLip ΓD (rotCompL g_chart α x)) hu_til1).trans
      (map_rotCompL_eq_zero g_chart (partialBoundaryTraceL hd hLip ΓD) α fun i => ?_)
    have h0 : vecPartialBoundaryTraceL hd hLip ΓD (u₁ - uD) = 0 :=
      (mem_mixedDirichletSubmodule_iff hd hLip ΓD _).1 hu_dir
    exact (vecPartialBoundaryTraceL_apply hd hLip ΓD (u₁ - uD) i).symm.trans (by rw [h0]; simp)
  let pb := chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl
  have hweak_til : ∀ (w₀ : W1p volume (normalHalfSpace (E := E) 0) 2)
      (w' : Fin (d - 1) → W1p volume (normalHalfSpace (E := E) 0) 2),
      (true = true → w₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 ∧
        ∀ i, w' i ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) →
      let v_Ω : SobolevH1Vec Ω := unrotVec g_chart (pb w₀) (fun i => pb (w' i))
      ν * ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_til),
          sobolevGradL v_Ω⟫_ℝ -
        ⟪Wkp.value j P_j, sobolevDivL v_Ω⟫_ℝ =
        ⟪sobolevHkVecCastLEL (Nat.zero_le j) f_til, sobolevH1VecValueL v_Ω⟫_ℝ +
        ((∫ y : E,
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
              (Wkp.firstOrder j (0 : Wkp volume (normalHalfSpace (E := E) 0) 2 (j + 1))) y *
              W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w₀ y) +
          ∑ i : Fin (d - 1), ∫ y : E,
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
              (Wkp.firstOrder j (0 : Wkp volume (normalHalfSpace (E := E) 0) 2 (j + 1))) y *
              W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (w' i) y) := by
    intro w₀ w' hw0 v_Ω
    have hv_w1p0 : ∀ i : Fin d, v_Ω i ∈ w1p0Submodule volume Ω 2 := fun i => by
      rw [unrotVec_apply]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _
        (chartPullbackTestL_mem_w1p0Submodule hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl
          (hw0 rfl).1))
        (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
          (chartPullbackTestL_mem_w1p0Submodule hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl
            ((hw0 rfl).2 m)))
    have hv_memD : v_Ω ∈ mixedDirichletSubmodule hd hLip ΓD :=
      (mem_mixedDirichletSubmodule_iff hd hLip ΓD v_Ω).2
        (vecPartialBoundaryTraceL_eq_zero_of_mem_w1p0 hd hLip ΓD hv_w1p0)
    have hGN0 := stokes_gn_zero_of_mem_w1p0 hd hLip _ G_N hGN hv_w1p0 hv_memD
    have hw_Ω := (hweak ⟨v_Ω, hv_memD⟩).trans ((congrArg (_ + ·) hGN0).trans (add_zero _))
    exact (stokes_dirichlet_weak_shift hjk f U_D U_j v_Ω hv_w1p0 hw_Ω).trans
      ((add_zero _).symm.trans
        (congrArg (_ + ·) (halfSpaceTrace_zero_sum (E := E) (j := j) w₀ w').symm))
  have hdiv_til : sobolevDivL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_til) =
      Wkp.value (j + 1) g_til := by
    let uD₂ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ j + 2 by omega) U_D2
    have hcast_UD : uD = uD₂ :=
      (sobolevHkVecCastLEL_comp_apply (show 1 ≤ j + 2 by omega)
        (show j + 2 ≤ k + 2 by omega) U_D).symm
    have hdiv_UD : sobolevDivL uD₂ =
        Wkp.value (j + 1) (sobolevDivHkL (Ω := Ω) (j + 1) U_D2) :=
      (value_sobolevDivHkL_eq_sobolevDivL (j + 1) U_D2).symm.trans (by
        simpa only [Wkp.value_zero] using
          value_wkpCastLEL (Nat.zero_le (j + 1)) (sobolevDivHkL (Ω := Ω) (j + 1) U_D2))
    have hdiv_sub : sobolevDivL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_til) =
        sobolevDivL u₁ - sobolevDivL uD₂ :=
      (congrArg sobolevDivL (hu_til1.trans (congrArg (u₁ - ·) hcast_UD))).trans
        (sobolevDivL.map_sub u₁ uD₂)
    refine hdiv_sub.trans ((congrArg₂ (· - ·) hdiv hdiv_UD).trans ?_)
    dsimp only [g_til]
    rw [← Wkp.valueL_apply, ← Wkp.valueL_apply, ← Wkp.valueL_apply,
      ContinuousLinearMap.map_sub]
  obtain ⟨U_til_loc, P_loc, hU_til_ae, hP_ae, hbd_til⟩ :=
    hstep f_til g_til 0 (fun _ => 0) U_til P_j hdir_til hweak_til hdiv_til
  let U_D_loc : SobolevHkVec (V ⊓ Ω) (j + 2) := sobolevHkVecRestrictL inf_le_right (j + 2) U_D2
  refine ⟨U_til_loc + U_D_loc, P_loc, fun i => ?_, hP_ae, ?_⟩
  · have hadd := Lp.coeFn_add (Wkp.value (j + 2) (U_til_loc i)) (Wkp.value (j + 2) (U_D_loc i))
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (inf_le_right : V ⊓ Ω ≤ Ω))
      (Lp.coeFn_sub (Wkp.value (j + 1) (U_j i)) (Wkp.value (j + 1) (U_D1 i)))
    have hUD_val : Wkp.value (j + 2) (U_D2 i) = Wkp.value (j + 1) (U_D1 i) := by
      dsimp only [U_D2, U_D1]
      rw [sobolevHkVecCastLEL_apply, sobolevHkVecCastLEL_apply, value_wkpCastLEL, value_wkpCastLEL]
    have hUD_res := Wkp.value_restrictL_ae (inf_le_right : V ⊓ Ω ≤ Ω) (j + 2) (U_D2 i)
    have hval_add : Wkp.value (j + 2) ((U_til_loc + U_D_loc) i) =
        Wkp.value (j + 2) (U_til_loc i) + Wkp.value (j + 2) (U_D_loc i) := by
      rw [PiLp.add_apply, ← Wkp.valueL_apply, ContinuousLinearMap.map_add,
        Wkp.valueL_apply, Wkp.valueL_apply]
    have hval_sub : Wkp.value (j + 1) (U_til i) =
        Wkp.value (j + 1) (U_j i) - Wkp.value (j + 1) (U_D1 i) := by
      dsimp only [U_til]
      rw [PiLp.sub_apply, ← Wkp.valueL_apply, ContinuousLinearMap.map_sub,
        Wkp.valueL_apply, Wkp.valueL_apply]
    filter_upwards [hU_til_ae i, hadd, hsub_ae, hUD_res] with x hx1 hx2 hx3 hx4
    rw [hval_add, hx2, Pi.add_apply, hx1, hval_sub, hx3, Pi.sub_apply,
      sobolevHkVecRestrictL_apply, hx4, hUD_val, sub_add_cancel]
  · have h0_sum : (‖(0 : Wkp volume (normalHalfSpace (E := E) 0) 2 (j + 1))‖ +
        ∑ _ : Fin (d - 1), ‖(0 : Wkp volume (normalHalfSpace (E := E) 0) 2 (j + 1))‖) = 0 := by simp
    rw [h0_sum, add_zero] at hbd_til
    have hUD2_bd : ‖U_D2‖ ≤ ‖U_D‖ := norm_sobolevHkVecCastLEL_le _ U_D
    have hUD_loc_bd : ‖U_D_loc‖ ≤ ‖U_D‖ :=
      (norm_sobolevHkVecRestrictL_le inf_le_right (j + 2) U_D2).trans hUD2_bd
    have hf_til_bd : ‖f_til‖ ≤ ‖f‖ + ν * ‖sobolevLaplacianL (Ω := Ω) j‖ * ‖U_D‖ := by
      have h1 : ‖f_til‖ ≤ ‖f‖ + ‖ν • sobolevLaplacianL (Ω := Ω) j U_D2‖ := norm_add_le _ _
      rw [norm_smul, Real.norm_of_nonneg hν.le] at h1
      have h3 := mul_le_mul_of_nonneg_left
        (((sobolevLaplacianL (Ω := Ω) j).le_opNorm U_D2).trans
          (mul_le_mul_of_nonneg_left hUD2_bd (norm_nonneg _))) hν.le
      linarith only [h1, h3]
    have hg_til_bd : ‖g_til‖ ≤ ‖g‖ + ‖sobolevDivHkL (Ω := Ω) (j + 1)‖ * ‖U_D‖ := by
      have h1 : ‖g_til‖ ≤ ‖g‖ + ‖sobolevDivHkL (Ω := Ω) (j + 1) U_D2‖ := norm_sub_le _ _
      have h2 := ((sobolevDivHkL (Ω := Ω) (j + 1)).le_opNorm U_D2).trans
        (mul_le_mul_of_nonneg_left hUD2_bd (norm_nonneg _))
      linarith only [h1, h2]
    have hU_til_bd : ‖U_til‖ ≤ ‖U_j‖ + ‖U_D‖ :=
      (norm_sub_le U_j U_D1).trans (add_le_add le_rfl (norm_sobolevHkVecCastLEL_le _ U_D))
    have hData_le : ‖f_til‖ + ‖g_til‖ + ‖U_til‖ + ‖P_j‖ ≤
        K_D * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖) := by
      have hKD_ge1 : 1 ≤ K_D := by
        dsimp only [K_D]
        linarith only [mul_nonneg hν.le (norm_nonneg (sobolevLaplacianL (Ω := Ω) j)),
          norm_nonneg (sobolevDivHkL (Ω := Ω) (j + 1))]
      have hKeq : K_D * ‖U_D‖ = ‖U_D‖ + ν * ‖sobolevLaplacianL (Ω := Ω) j‖ * ‖U_D‖ +
          ‖sobolevDivHkL (Ω := Ω) (j + 1)‖ * ‖U_D‖ := by dsimp only [K_D]; ring
      have hdist : K_D * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖) =
          K_D * ‖f‖ + K_D * ‖g‖ + K_D * ‖U_D‖ + K_D * ‖G_N_lift‖ + K_D * ‖U_j‖ + K_D * ‖P_j‖ := by
        ring
      linarith only [hf_til_bd, hg_til_bd, hU_til_bd, hKeq, hdist,
        le_mul_of_one_le_left (norm_nonneg f) hKD_ge1,
        le_mul_of_one_le_left (norm_nonneg g) hKD_ge1,
        le_mul_of_one_le_left (norm_nonneg U_j) hKD_ge1,
        le_mul_of_one_le_left (norm_nonneg P_j) hKD_ge1,
        mul_nonneg (zero_le_one.trans hKD_ge1) (norm_nonneg G_N_lift)]
    have hUD_le_all : ‖U_D‖ ≤ ‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖ := by
      linarith only [norm_nonneg f, norm_nonneg g, norm_nonneg G_N_lift,
        norm_nonneg U_j, norm_nonneg P_j]
    calc ‖U_til_loc + U_D_loc‖ + ‖P_loc‖
        ≤ (‖U_til_loc‖ + ‖P_loc‖) + ‖U_D_loc‖ := by
          have htri := norm_add_le U_til_loc U_D_loc
          linarith only [htri]
      _ ≤ C_s * (‖f_til‖ + ‖g_til‖ + ‖U_til‖ + ‖P_j‖) + ‖U_D‖ :=
          add_le_add hbd_til hUD_loc_bd
      _ ≤ C_s * (K_D * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖)) +
            (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hData_le hC_s.le) hUD_le_all
      _ = C_tot * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖) := by
          dsimp only [C_tot]; ring

private theorem stokes_neumann_weak_eq {k j : ℕ} (hjk : j ≤ k) {ν : ℝ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (T : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 →L[ℝ]
      W1p volume Ω 2)
    (hT_D : ∀ w, partialBoundaryTraceL hd hLip ΓD (T w) = 0)
    (f : SobolevHkVec Ω j) (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hLip ΓD))
    (U_j : SobolevHkVec Ω (j + 1)) (P_j : Wkp volume Ω 2 j)
    (G_eff : Option (Fin (d - 1)) →
      Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (hG_pair : ∀ (α : Option (Fin (d - 1)))
      (w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2),
      ⟪partialBoundaryTraceL hd hLip ΓN
          (Wkp.firstOrder j (rotCompL g_chart α
            (sobolevHkVecCastLEL (show j + 1 ≤ k + 1 by omega) G_N_lift))),
        partialBoundaryTraceL hd hLip ΓN (T w)⟫_ℝ =
      ⟪W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (G_eff α)),
        W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 w⟫_ℝ)
    (hGN : ∀ v : MixedDirichletH1Vec hd hLip ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL hd hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL hd hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    (hweak : ∀ v : MixedDirichletH1Vec hd hLip ΓD,
      ν * ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_j),
          sobolevGradL (v : SobolevH1Vec Ω)⟫_ℝ -
        ⟪Wkp.value j P_j, sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ =
        ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
          G_N v)
    (w₀ : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (w' : Fin (d - 1) →
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let v_Ω : SobolevH1Vec Ω := unrotVec g_chart (T w₀) (fun i => T (w' i))
    ν * ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_j), sobolevGradL v_Ω⟫_ℝ -
      ⟪Wkp.value j P_j, sobolevDivL v_Ω⟫_ℝ =
      ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL v_Ω⟫_ℝ +
      ((∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (G_eff none)) y *
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w₀ y) +
        ∑ i : Fin (d - 1), ∫ y : E,
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (G_eff (some i))) y *
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (w' i) y) := by
  intro E v_Ω
  let G_j : SobolevHkVec Ω (j + 1) := sobolevHkVecCastLEL (show j + 1 ≤ k + 1 by omega) G_N_lift
  have hv_memD : v_Ω ∈ mixedDirichletSubmodule hd hLip ΓD := by
    rw [mem_mixedDirichletSubmodule_iff]
    refine PiLp.ext fun i => (vecPartialBoundaryTraceL_apply hd hLip ΓD v_Ω i).trans ?_
    have hz0 : (0 : PiLp 2 fun _ : Fin d =>
        Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set _)).restrict ΓD)) i = 0 := by simp
    exact (map_unrotVec_eq_zero g_chart (partialBoundaryTraceL hd hLip ΓD)
      (hT_D w₀) (fun m => hT_D (w' m)) i).trans hz0.symm
  have hGN_eq : G_N ⟨v_Ω, hv_memD⟩ =
      (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (G_eff none)) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w₀ y) +
      ∑ i : Fin (d - 1), ∫ y : E,
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (G_eff (some i))) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (w' i) y := by
    refine (hGN ⟨v_Ω, hv_memD⟩).trans ?_
    have hG_cast : sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift =
        sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) G_j :=
      (sobolevHkVecCastLEL_comp_apply (show 1 ≤ j + 1 by omega)
        (show j + 1 ≤ k + 1 by omega) G_N_lift).symm
    have h1 : ⟪vecPartialBoundaryTraceL hd hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
          vecPartialBoundaryTraceL hd hLip ΓN v_Ω⟫_ℝ =
        ⟪vecPartialBoundaryTraceL hd hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) G_j),
          vecPartialBoundaryTraceL hd hLip ΓN v_Ω⟫_ℝ :=
      congrArg (fun x => ⟪vecPartialBoundaryTraceL hd hLip ΓN x,
        vecPartialBoundaryTraceL hd hLip ΓN v_Ω⟫_ℝ) hG_cast
    have hrot_tr : ∀ α : Option (Fin (d - 1)),
        rotCompL g_chart α (vecPartialBoundaryTraceL hd hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) G_j)) =
        partialBoundaryTraceL hd hLip ΓN (Wkp.firstOrder j (rotCompL g_chart α G_j)) := fun α =>
      (rotCompL_vecPartialBoundaryTraceL hd hLip ΓN g_chart α _).trans
        (congrArg (partialBoundaryTraceL hd hLip ΓN)
          (rotCompL_sobolevHkVecCastLEL_one g_chart j α G_j).symm)
    have hrot_v : ∀ α : Option (Fin (d - 1)),
        rotCompL g_chart α (vecPartialBoundaryTraceL hd hLip ΓN v_Ω) =
        partialBoundaryTraceL hd hLip ΓN (T (Option.elim α w₀ w')) := fun α =>
      (rotCompL_vecPartialBoundaryTraceL hd hLip ΓN g_chart α v_Ω).trans
        (congrArg (partialBoundaryTraceL hd hLip ΓN)
          ((rotCompL_unrotVec g_chart _ _ α).trans (by cases α <;> rfl)))
    have hterm : ∀ α : Option (Fin (d - 1)),
        ⟪rotCompL g_chart α (vecPartialBoundaryTraceL hd hLip ΓN
            (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) G_j)),
          rotCompL g_chart α (vecPartialBoundaryTraceL hd hLip ΓN v_Ω)⟫_ℝ =
        ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (G_eff α)) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Option.elim α w₀ w') y := fun α =>
      (congrArg₂ (⟪·, ·⟫_ℝ) (hrot_tr α) (hrot_v α)).trans
        ((hG_pair α (Option.elim α w₀ w')).trans (l2_inner_eq_integral_mul _ _))
    exact h1.trans ((sum_inner_eq_rotCompL g_chart _ _).trans
      (congrArg₂ (· + ·) (hterm none) (Finset.sum_congr rfl fun i _ => hterm (some i))))
  exact (hweak ⟨v_Ω, hv_memD⟩).trans (congrArg (_ + ·) hGN_eq)

/-- **Neumann boundary local step-`j` Stokes lift**: around any `z ∈ ΓN`, using a localized
`C^{k+2}` boundary chart disjoint from `ΓD` and the Neumann trace bridge
`exists_neumann_chart_trace_bridge`, every weak mixed Stokes solution lifts on `V ⊓ Ω`. -/
private theorem stokes_local_neumann_lift {k j : ℕ} (hjk : j ≤ k) {γ ν : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hν : 0 < ν) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ ΓN) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      z ∈ (V : Set _) ∧ 0 < C ∧ LocalStokesLiftProp (j := j) (ν := ν) hP V C := by
  let hd := Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim
  let hLip := hP.isBoundedLipschitzDomain
  have hd2 : 2 ≤ d := hP.isBoundedCkHolderDomain.two_le_dim
  let E := EuclideanSpace ℝ (Fin (d - 1))
  obtain ⟨g_chart, ψ_loc, a_c, δ, K, L_fl, a₀, V, W₁, η₁, M₁, η₂, M₂,
    hL_fl, hψ_cd, hψ_bd, hψ_grad, hosc, hchart, hzV, hW₁_open,
    hη₁_cd, hM₁, hη₁_bd, hη₁_grad, hη₁_sub_W₁, hη₁_one_V, hη₁_cyl, hη₁_disjD,
    hη₂_cd, hM₂, hη₂_bd, hη₂_grad, hη₂_cyl, hη₂_one, hVO_ineq⟩ :=
    boundary_chart_cutoffs hP.isBoundedCkHolderDomain hP.isClosed_dirichlet
      (hP.neumann_subset_frontier hz) (Set.disjoint_right.1 hP.disjoint hz)
  have hVO_sub : V ⊓ Ω ≤ chartEpigraph g_chart hψ_cd.continuous := fun x hx => by
    rw [mem_chartEpigraph]; exact hVO_ineq x hx
  refine Exists.elim (stokes_chart_step_lift hd2 hjk hν false hL_fl hψ_cd hψ_bd hψ_grad
    hosc hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl
    η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_cyl
    hW₁_open hη₁_sub_W₁ hη₂_one hη₁_one_V hVO_sub) fun C_s hCs => ?_
  have hC_s := hCs.1
  have hstep := hCs.2
  refine Exists.elim (exists_neumann_chart_trace_bridge (k := j) hd hLip
    hP.isClosed_dirichlet hP.isClosed_neumann hP.union_eq_frontier hP.disjoint hL_fl
    (hψ_cd.of_le (by exact_mod_cast (by omega : j + 2 ≤ k + 2)))
    (fun i hi1 hi2 y => hψ_bd i hi1 (by omega) y)
    (hψ_grad.of_le (by omega)) hchart
    η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl hη₁_disjD) fun C_N hCNs => ?_
  have hC_N := hCNs.1
  have hbridge := hCNs.2
  let C_rot : ℝ := ∑ α : Option (Fin (d - 1)), ‖rotCompL (X := Wkp volume Ω 2 (j + 1)) g_chart α‖
  let K_N : ℝ := max 1 (C_N * C_rot)
  have hK_N : 0 < K_N := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨V, C_s * K_N, hzV, mul_pos hC_s hK_N, fun f g U_D G_N_lift G_N U_j P_j => ?_⟩
  intro u₁ _ hGN _ hweak hdiv
  let G_j : SobolevHkVec Ω (j + 1) := sobolevHkVecCastLEL (show j + 1 ≤ k + 1 by omega) G_N_lift
  let pb := chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_cyl
  have hlift_all : ∀ α : Option (Fin (d - 1)),
      ∃ G_eff : Wkp volume (normalHalfSpace (E := E) 0) 2 (j + 1),
        ‖G_eff‖ ≤ C_N * ‖rotCompL g_chart α G_j‖ ∧
        ∀ w : W1p volume (normalHalfSpace (E := E) 0) 2,
          ⟪partialBoundaryTraceL hd hLip ΓN (Wkp.firstOrder j (rotCompL g_chart α G_j)),
            partialBoundaryTraceL hd hLip ΓN (pb w)⟫_ℝ =
          ⟪W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j G_eff),
            W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 w⟫_ℝ :=
    fun α => hbridge (rotCompL g_chart α G_j)
  choose G_eff hG_norm hG_pair using hlift_all
  let G₀ := G_eff none
  let G' : Fin (d - 1) → Wkp volume (normalHalfSpace (E := E) 0) 2 (j + 1) :=
    fun i => G_eff (some i)
  have hpb_D : ∀ w, partialBoundaryTraceL hd hLip ΓD (pb w) = 0 := fun w =>
    chartPullbackTestL_partialBoundaryTraceL_eq_zero hd hLip hchart η₁ hη₁_cd hM₁ hη₁_bd
      hη₁_grad hη₁_cyl hη₁_disjD hP.isClosed_dirichlet w
  obtain ⟨U_loc, P_loc, hU_ae, hP_ae, hbd⟩ :=
    hstep f g G₀ G' U_j P_j (fun h => by cases h)
      (fun w₀ w' _ => stokes_neumann_weak_eq hjk hd hLip g_chart pb hpb_D
        f G_N_lift G_N U_j P_j G_eff hG_pair hGN hweak w₀ w') hdiv
  refine ⟨U_loc, P_loc, hU_ae, hP_ae, ?_⟩
  have hG_sum : ‖G₀‖ + ∑ i : Fin (d - 1), ‖G' i‖ ≤ C_N * C_rot * ‖G_N_lift‖ := by
    have hopt : ‖G₀‖ + ∑ i : Fin (d - 1), ‖G' i‖ =
        ∑ α : Option (Fin (d - 1)), ‖G_eff α‖ :=
      (Fintype.sum_option (fun α : Option (Fin (d - 1)) => ‖G_eff α‖)).symm
    rw [hopt]
    have hGj_bd : ‖G_j‖ ≤ ‖G_N_lift‖ := norm_sobolevHkVecCastLEL_le _ G_N_lift
    calc ∑ α : Option (Fin (d - 1)), ‖G_eff α‖
        ≤ ∑ α : Option (Fin (d - 1)), C_N * ‖rotCompL g_chart α G_j‖ :=
          Finset.sum_le_sum fun α _ => hG_norm α
      _ ≤ ∑ α : Option (Fin (d - 1)),
            C_N * (‖rotCompL (X := Wkp volume Ω 2 (j + 1)) g_chart α‖ * ‖G_j‖) :=
          Finset.sum_le_sum fun α _ =>
            mul_le_mul_of_nonneg_left
              ((rotCompL (X := Wkp volume Ω 2 (j + 1)) g_chart α).le_opNorm G_j) hC_N.le
      _ = C_N * C_rot * ‖G_j‖ := by
          dsimp only [C_rot]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ ≤ C_N * C_rot * ‖G_N_lift‖ :=
          mul_le_mul_of_nonneg_left hGj_bd
            (mul_nonneg hC_N.le (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hData_le : ‖f‖ + ‖g‖ + (‖G₀‖ + ∑ i : Fin (d - 1), ‖G' i‖) + ‖U_j‖ + ‖P_j‖ ≤
      K_N * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖) := by
    have h1 : 1 ≤ K_N := le_max_left _ _
    have hG1 : ‖G₀‖ + ∑ i : Fin (d - 1), ‖G' i‖ ≤ K_N * ‖G_N_lift‖ :=
      hG_sum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hdist : K_N * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖) =
        K_N * ‖f‖ + K_N * ‖g‖ + K_N * ‖U_D‖ + K_N * ‖G_N_lift‖ + K_N * ‖U_j‖ + K_N * ‖P_j‖ := by
      ring
    linarith only [le_mul_of_one_le_left (norm_nonneg f) h1,
      le_mul_of_one_le_left (norm_nonneg g) h1, hG1,
      le_mul_of_one_le_left (norm_nonneg U_j) h1, le_mul_of_one_le_left (norm_nonneg P_j) h1,
      mul_nonneg hK_N.le (norm_nonneg U_D), hdist]
  calc ‖U_loc‖ + ‖P_loc‖
      ≤ C_s * (‖f‖ + ‖g‖ + (‖G₀‖ + ∑ i, ‖G' i‖) + ‖U_j‖ + ‖P_j‖) := hbd
    _ ≤ C_s * (K_N * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖)) :=
        mul_le_mul_of_nonneg_left hData_le hC_s.le
    _ = (C_s * K_N) * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖) := by ring

/-- Unified local step-`j` Stokes lift around any point `z ∈ closure Ω`. -/
private theorem stokes_local_step_lift {k j : ℕ} (hjk : j ≤ k) {γ ν : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hν : 0 < ν) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure (Ω : Set _)) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      z ∈ (V : Set _) ∧ 0 < C ∧ LocalStokesLiftProp (j := j) (ν := ν) hP V C := by
  have hcl : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      (Ω : Set (EuclideanSpace ℝ (Fin d))) ∪ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [closure_eq_interior_union_frontier, Ω.isOpen.interior_eq]
  rw [hcl, ← hP.union_eq_frontier] at hz
  rcases hz with hzΩ | (hzD | hzN)
  · exact stokes_local_interior_lift hjk hP hν hzΩ
  · exact stokes_local_dirichlet_lift hjk hP hν hzD
  · exact stokes_local_neumann_lift hjk hP hν hzN

end LocalLifts

section GlobalBootstrap

variable {d : ℕ}

/-- **Global step-`j` Stokes regularity lift**: finite-subcover gluing over compact `closure Ω`
lifts every `(U_j, P_j) ∈ H^{j+1}(Ω) × H^j(Ω)` (`j ≤ k`) to `(U_{j+1}, P_{j+1}) ∈ H^{j+2} × H^{j+1}`
with a uniform linear shift bound. -/
private theorem stokes_global_step_lift {k j : ℕ} (hjk : j ≤ k) {γ ν : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hν : 0 < ν) :
    let hd := Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim
    let hLip := hP.isBoundedLipschitzDomain
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SobolevHkVec Ω j) (g : Wkp volume Ω 2 (j + 1)) (U_D : SobolevHkVec Ω (k + 2))
        (G_N_lift : SobolevHkVec Ω (k + 1))
        (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hLip ΓD))
        (U_j : SobolevHkVec Ω (j + 1)) (P_j : Wkp volume Ω 2 j),
        let u₁ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_j
        let uD : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D
        (∀ v : MixedDirichletH1Vec hd hLip ΓD,
          G_N v = ⟪vecPartialBoundaryTraceL hd hLip ΓN
              (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
            vecPartialBoundaryTraceL hd hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ) →
        u₁ - uD ∈ mixedDirichletSubmodule hd hLip ΓD →
        (∀ v : MixedDirichletH1Vec hd hLip ΓD,
          ν * ⟪sobolevGradL u₁, sobolevGradL (v : SobolevH1Vec Ω)⟫_ℝ -
            ⟪Wkp.value j P_j, sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ =
            ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
              G_N v) →
        sobolevDivL u₁ = Wkp.value (j + 1) g →
        ∃ (U_next : SobolevHkVec Ω (j + 2)) (P_next : Wkp volume Ω 2 (j + 1)),
          sobolevHkVecCastLEL (show j + 1 ≤ j + 2 by omega) U_next = U_j ∧
          wkpCastLEL (show j ≤ j + 1 by omega) P_next = P_j ∧
          ‖U_next‖ + ‖P_next‖ ≤ C * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖) := by
  intro hd hLip
  have hloc : ∀ z : closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ),
        (z : EuclideanSpace ℝ (Fin d)) ∈ (V : Set _) ∧ 0 < C ∧
        LocalStokesLiftProp (j := j) (ν := ν) hP V C :=
    fun z => stokes_local_step_lift hjk hP hν z.property
  choose V_pt C_pt hzV hC_pt hlift_pt using hloc
  have hcomp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hP.isBoundedCkHolderDomain.isBounded.isCompact_closure
  obtain ⟨s, hs_cov⟩ := hcomp.elim_finite_subcover
    (fun z : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) =>
      (V_pt z : Set (EuclideanSpace ℝ (Fin d))))
    (fun z => (V_pt z).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hzV ⟨x, hx⟩⟩)
  let W : s → Opens (EuclideanSpace ℝ (Fin d)) := fun m => V_pt m.val ⊓ Ω
  have hW_le : ∀ m : s, W m ≤ Ω := fun _ => inf_le_right
  have hW_cov : Ω ≤ ⨆ m : s, W m := fun x hx => by
    obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.1 (hs_cov (subset_closure hx))
    exact Opens.mem_iSup.2 ⟨⟨z, hzs⟩, ⟨hxz, hx⟩⟩
  let C_glob : ℝ := ((d : ℝ) + 1) * (∑ m : s, C_pt m.val) + 1
  have hC_glob : 0 < C_glob := by
    have : 0 ≤ ∑ m : s, C_pt m.val := Finset.sum_nonneg fun m _ => (hC_pt m.val).le
    dsimp only [C_glob]; positivity
  refine ⟨C_glob, hC_glob, fun f g U_D G_N_lift G_N U_j P_j => ?_⟩
  intro u₁ uD hGN hu_dir hweak hdiv
  choose U_loc P_loc hU_loc_ae hP_loc_ae hloc_bd using
    fun m : s => hlift_pt m.val f g U_D G_N_lift G_N U_j P_j hGN hu_dir hweak hdiv
  choose U_comp hU_comp_ae _ hU_comp_norm using fun i : Fin d =>
    Wkp.exists_glue hW_le hW_cov (j + 2) (fun m : s => U_loc m i) (fun m => hU_loc_ae m i)
  obtain ⟨P_next, hP_next_ae, -, hP_next_norm⟩ :=
    Wkp.exists_glue hW_le hW_cov (j + 1) P_loc hP_loc_ae
  let U_next : SobolevHkVec Ω (j + 2) := WithLp.toLp 2 U_comp
  refine ⟨U_next, P_next, ?_, ?_, ?_⟩
  · refine PiLp.ext fun i => Wkp.ext (j + 1) (Lp.ext ?_)
    rw [sobolevHkVecCastLEL_apply, value_wkpCastLEL]; exact hU_comp_ae i
  · refine Wkp.ext j (Lp.ext ?_)
    rw [value_wkpCastLEL]; exact hP_next_ae
  · let D : ℝ := ‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_j‖ + ‖P_j‖
    have hD_nn : 0 ≤ D := by
      dsimp only [D]
      linarith only [norm_nonneg f, norm_nonneg g, norm_nonneg U_D, norm_nonneg G_N_lift,
        norm_nonneg U_j, norm_nonneg P_j]
    have hU_next_bd : ‖U_next‖ ≤ (d : ℝ) * (∑ m : s, ‖U_loc m‖) := by
      have h1 : ‖U_next‖ ≤ ∑ i : Fin d, ‖U_comp i‖ :=
        le_of_sq_le_sq (by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
          (Finset.sum_nonneg fun i _ => norm_nonneg _)
      have h2 : ∑ i : Fin d, ‖U_comp i‖ ≤ ∑ _i : Fin d, ∑ m : s, ‖U_loc m‖ :=
        Finset.sum_le_sum fun i _ =>
          (hU_comp_norm i).trans
            (Finset.sum_le_sum fun m _ => PiLp.norm_apply_le (U_loc m) i)
      have h3 : (∑ _i : Fin d, ∑ m : s, ‖U_loc m‖) = (d : ℝ) * (∑ m : s, ‖U_loc m‖) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      linarith only [h1, h2, h3]
    have hUP_sum : (d : ℝ) * (∑ m : s, ‖U_loc m‖) + ∑ m : s, ‖P_loc m‖ ≤
        ((d : ℝ) + 1) * (∑ m : s, (‖U_loc m‖ + ‖P_loc m‖)) := by
      rw [Finset.sum_add_distrib, add_mul, one_mul, mul_add]
      have hnnU : 0 ≤ ∑ m : s, ‖U_loc m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hnnP : 0 ≤ ∑ m : s, ‖P_loc m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith only [hnnU, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hnnP]
    have hsum_bd : ∑ m : s, (‖U_loc m‖ + ‖P_loc m‖) ≤ (∑ m : s, C_pt m.val) * D := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun m _ => hloc_bd m
    calc ‖U_next‖ + ‖P_next‖
        ≤ (d : ℝ) * (∑ m : s, ‖U_loc m‖) + ∑ m : s, ‖P_loc m‖ :=
          add_le_add hU_next_bd hP_next_norm
      _ ≤ ((d : ℝ) + 1) * (∑ m : s, (‖U_loc m‖ + ‖P_loc m‖)) := hUP_sum
      _ ≤ ((d : ℝ) + 1) * ((∑ m : s, C_pt m.val) * D) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = (((d : ℝ) + 1) * (∑ m : s, C_pt m.val)) * D := by ring
      _ ≤ C_glob * D :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_glob]; linarith only) hD_nn

/-- **Global mixed Dirichlet–Neumann Stokes `H^{k+2} × H^{k+1}` regularity theorem** ((Lean with
standard axioms)
implementation backing `TauCeti.PDE.stokes_mixed_boundary_regularity`). -/
theorem stokes_mixed_boundary_regularity_proof {k : ℕ} {γ ν : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hν : 0 < ν) :
    let hd := Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim
    let hLip := hP.isBoundedLipschitzDomain
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SobolevHkVec Ω k) (g : Wkp volume Ω 2 (k + 1)) (U_D : SobolevHkVec Ω (k + 2))
        (G_N_lift : SobolevHkVec Ω (k + 1))
        (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hLip ΓD))
        (u : SobolevH1Vec Ω)
        (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        let uD : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D
        (∀ v : MixedDirichletH1Vec hd hLip ΓD,
          G_N v = ⟪vecPartialBoundaryTraceL hd hLip ΓN
              (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
            vecPartialBoundaryTraceL hd hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ) →
        u - uD ∈ mixedDirichletSubmodule hd hLip ΓD →
        (∀ v : MixedDirichletH1Vec hd hLip ΓD,
          ν * ⟪sobolevGradL u, sobolevGradL (v : SobolevH1Vec Ω)⟫_ℝ -
            ⟪p, sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ =
            ⟪sobolevHkVecCastLEL (Nat.zero_le k) f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
              G_N v) →
        sobolevDivL u = wkpCastLEL (Nat.zero_le (k + 1)) g →
        ∃ (U : SobolevHkVec Ω (k + 2)) (P : Wkp volume Ω 2 (k + 1)),
          sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U = u ∧
          wkpCastLEL (Nat.zero_le (k + 1)) P = p ∧
          ‖U‖ + ‖P‖ ≤ C * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖ + ‖p‖) := by
  intro hd hLip
  have hind : ∀ m : ℕ, m ≤ k + 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (f : SobolevHkVec Ω k) (g : Wkp volume Ω 2 (k + 1)) (U_D : SobolevHkVec Ω (k + 2))
          (G_N_lift : SobolevHkVec Ω (k + 1))
          (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hLip ΓD))
          (u : SobolevH1Vec Ω)
          (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
          let uD : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D
          (∀ v : MixedDirichletH1Vec hd hLip ΓD,
            G_N v = ⟪vecPartialBoundaryTraceL hd hLip ΓN
                (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
              vecPartialBoundaryTraceL hd hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ) →
          u - uD ∈ mixedDirichletSubmodule hd hLip ΓD →
          (∀ v : MixedDirichletH1Vec hd hLip ΓD,
            ν * ⟪sobolevGradL u, sobolevGradL (v : SobolevH1Vec Ω)⟫_ℝ -
              ⟪p, sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ =
              ⟪sobolevHkVecCastLEL (Nat.zero_le k) f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
                G_N v) →
          sobolevDivL u = wkpCastLEL (Nat.zero_le (k + 1)) g →
          ∃ (U_m : SobolevHkVec Ω (m + 1)) (P_m : Wkp volume Ω 2 m),
            sobolevHkVecCastLEL (show 1 ≤ m + 1 by omega) U_m = u ∧
            wkpCastLEL (Nat.zero_le m) P_m = p ∧
            ‖U_m‖ + ‖P_m‖ ≤ C * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖ + ‖p‖) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, one_pos, fun f g U_D G_N_lift G_N u p _ _ _ _ =>
        ⟨u, p, by rw [sobolevHkVecCastLEL_refl 1]; rfl, by rw [wkpCastLEL_refl 0]; rfl, ?_⟩⟩
      change ‖u‖ + ‖p‖ ≤ 1 * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖ + ‖p‖)
      linarith only [norm_nonneg f, norm_nonneg g, norm_nonneg U_D, norm_nonneg G_N_lift]
    | succ m ih =>
      intro hmk
      refine Exists.elim (ih (by omega)) fun C_m hCms => ?_
      refine Exists.elim (stokes_global_step_lift (show m ≤ k by omega) hP hν)
        fun C_step hCsteps => ?_
      refine ⟨C_step * (1 + C_m), mul_pos hCsteps.1 (by linarith only [hCms.1]),
        fun f g U_D G_N_lift G_N u p => ?_⟩
      intro uD hGN hu_dir hweak hdiv
      obtain ⟨U_m, P_m, hUm_eq, hPm_eq, hUm_bd⟩ :=
        hCms.2 f g U_D G_N_lift G_N u p hGN hu_dir hweak hdiv
      let f_m : SobolevHkVec Ω m := sobolevHkVecCastLEL (show m ≤ k by omega) f
      let g_m : Wkp volume Ω 2 (m + 1) := wkpCastLEL (show m + 1 ≤ k + 1 by omega) g
      let u_m : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ m + 1 by omega) U_m
      have hPm_val : Wkp.value m P_m = p := by
        simpa only [Wkp.value_zero, hPm_eq] using (value_wkpCastLEL (Nat.zero_le m) P_m).symm
      have hf_m_val : sobolevHkVecCastLEL (Nat.zero_le m) f_m =
          sobolevHkVecCastLEL (Nat.zero_le k) f :=
        sobolevHkVecCastLEL_comp_apply (Nat.zero_le m) (show m ≤ k by omega) f
      have hg_m_val : Wkp.value (m + 1) g_m = wkpCastLEL (Nat.zero_le (k + 1)) g :=
        (value_wkpCastLEL (show m + 1 ≤ k + 1 by omega) g).trans (by
          simpa only [Wkp.value_zero] using (value_wkpCastLEL (Nat.zero_le (k + 1)) g).symm)
      have hweak_m : ∀ v : MixedDirichletH1Vec hd hLip ΓD,
          ν * ⟪sobolevGradL u_m, sobolevGradL (v : SobolevH1Vec Ω)⟫_ℝ -
            ⟪Wkp.value m P_m, sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ =
            ⟪sobolevHkVecCastLEL (Nat.zero_le m) f_m, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
              G_N v := fun v =>
        (congrArg₂ (fun a b => ν * a - b)
          (congrArg (fun x => ⟪sobolevGradL x, sobolevGradL (v : SobolevH1Vec Ω)⟫_ℝ) hUm_eq)
          (congrArg (fun q => ⟪q, sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ) hPm_val)).trans
          ((hweak v).trans (congrArg (· + G_N v)
            (congrArg (fun x : SobolevHkVec Ω 0 =>
              ⟪x, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ) hf_m_val).symm))
      have hdiv_m : sobolevDivL u_m = Wkp.value (m + 1) g_m := by
        rw [show u_m = u from hUm_eq, hg_m_val]; exact hdiv
      have hu_dir_m : u_m - uD ∈ mixedDirichletSubmodule hd hLip ΓD := by
        rwa [show u_m = u from hUm_eq]
      obtain ⟨U_next, P_next, hUn_eq, hPn_eq, hUn_bd⟩ :=
        hCsteps.2 f_m g_m U_D G_N_lift G_N U_m P_m hGN hu_dir_m hweak_m hdiv_m
      refine ⟨U_next, P_next, ?_, ?_, ?_⟩
      · rw [← sobolevHkVecCastLEL_comp_apply (show 1 ≤ m + 1 by omega)
          (show m + 1 ≤ m + 2 by omega) U_next, hUn_eq]; exact hUm_eq
      · rw [← wkpCastLEL_comp_apply (Nat.zero_le m) (show m ≤ m + 1 by omega) P_next, hPn_eq]
        exact hPm_eq
      · let D : ℝ := ‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖ + ‖p‖
        have hsum_le : ‖f_m‖ + ‖g_m‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_m‖ + ‖P_m‖ ≤ (1 + C_m) * D := by
          have h1 : ‖f_m‖ + ‖g_m‖ + ‖U_D‖ + ‖G_N_lift‖ ≤ D := by
            dsimp only [D]
            linarith only [norm_sobolevHkVecCastLEL_le (show m ≤ k by omega) f,
              norm_wkpCastLEL_le (show m + 1 ≤ k + 1 by omega) g, norm_nonneg u, norm_nonneg p]
          linarith only [h1, hUm_bd, show (1 + C_m) * D = D + C_m * D by ring]
        calc ‖U_next‖ + ‖P_next‖
            ≤ C_step * (‖f_m‖ + ‖g_m‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖U_m‖ + ‖P_m‖) := hUn_bd
          _ ≤ C_step * ((1 + C_m) * D) := mul_le_mul_of_nonneg_left hsum_le hCsteps.1.le
          _ = C_step * (1 + C_m) * D := by ring
  exact hind (k + 1) le_rfl

end GlobalBootstrap

end

end TauCeti.PDE
