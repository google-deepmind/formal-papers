/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.NeumannTrace

import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Neumann Boundary Chart Higher Elliptic Regularity Lift

Proves the local `H^{k+2}` Sobolev lift for weak mixed Navier--Lamé solutions around any Neumann
boundary point `x₀ ∈ Γ_N` (`TauCeti.PDE.neumann_chart_lame_lift`), combining the boundary-trace
integration-by-parts identity (`TauCeti.PDE.frontierTrace_chart_eq_volume_ibp`) with
`TauCeti.PDE.lame_model_higher_regularity` (`isHalf = true`, `isDir = false`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
open PaperLib.Analysis.PDE (lameShearCoeff)

namespace TauCeti.PDE

section NeumannLocalLift

variable {d k : ℕ}

private def neumannTangentialCoordCLM (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearMap.comp
      (euclideanSplitEquiv hd).toContinuousLinearMap)

private lemma neumannTangentialCoordCLM_apply (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    neumannTangentialCoordCLM hd z = tangentialCoord z := by
  simp [neumannTangentialCoordCLM]

private lemma orthog_symm_entry
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    Q.symm (EuclideanSpace.single a (1 : ℝ)) b = Q (EuclideanSpace.single b (1 : ℝ)) a := by
  have h1 : Q.symm (EuclideanSpace.single a (1 : ℝ)) b =
      ⟪Q.symm (EuclideanSpace.single a (1 : ℝ)), EuclideanSpace.single b (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  have h2 : Q (EuclideanSpace.single b (1 : ℝ)) a =
      ⟪EuclideanSpace.single a (1 : ℝ), Q (EuclideanSpace.single b (1 : ℝ))⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  rw [h1, h2]
  have h3 := Q.inner_map_map (Q.symm (EuclideanSpace.single a (1 : ℝ)))
    (EuclideanSpace.single b (1 : ℝ))
  rw [Q.apply_symm_apply] at h3
  exact h3.symm

private lemma orthog_row_symm_sum
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (c b : Fin d) :
    ∑ a : Fin d, Q (EuclideanSpace.single c (1 : ℝ)) a *
        Q.symm (EuclideanSpace.single a (1 : ℝ)) b =
      if c = b then 1 else 0 := by
  have h := Q.inner_map_map (EuclideanSpace.single c (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h
  simp only [RCLike.inner_apply, conj_trivial, map_one, one_mul, PiLp.single_apply] at h
  calc ∑ a : Fin d, Q (EuclideanSpace.single c (1 : ℝ)) a *
          Q.symm (EuclideanSpace.single a (1 : ℝ)) b
      = ∑ a : Fin d, Q (EuclideanSpace.single b (1 : ℝ)) a *
          Q (EuclideanSpace.single c (1 : ℝ)) a :=
        Finset.sum_congr rfl fun a _ ↦ by rw [orthog_symm_entry Q a b, mul_comm]
    _ = if c = b then 1 else 0 := by simpa only [eq_comm] using h

private lemma neumann_sum4_mul_congr (A : Fin d → Fin d → Fin d → Fin d → ℝ)
    (P Q B : Fin d → Fin d → ℝ) (hPQ : ∀ a α, P a α = Q a α) :
    (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, A a α b β * P a α * B b β) =
    (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, A a α b β * Q a α * B b β) :=
  Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [hPQ a α]

private lemma w1pPartialDerivL_restrict_ofTestFunctionₗ_ae
    {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V) (α : Fin d) (φ : 𝓓(V, ℝ)) :
    (w1pPartialDerivL α (W1p.restrictL hUV (W1p.ofTestFunctionₗ volume V 2 φ)) :
        EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
        fun z ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) := by
  have hgrad_V : (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (V : Set _)] fun z ↦ ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) z := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  filter_upwards [w1pPartialDerivL_apply_ae α
      (W1p.restrictL hUV (W1p.ofTestFunctionₗ volume V 2 φ)),
    W1p.gradient_restrictL_ae hUV (W1p.ofTestFunctionₗ volume V 2 φ),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hUV) hgrad_V]
    with z h1 h2 h3
  rw [h1, h2, h3, _root_.gradient, InnerProductSpace.toDual_symm_apply]

private lemma coeFn_finsetSum_smul_ae {α ι F : Type*} [Countable ι] [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal}
    (s : Finset ι) (c : ι → ℝ) (f : ι → Lp F p μ) :
    (⇑(∑ i ∈ s, c i • f i) : α → F) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i • f i x := by
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i ↦ c i • f i),
    ae_all_iff.mpr fun i : ι ↦ Lp.coeFn_smul (c i) (f i)] with x hx1 hx2
  rw [hx1]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hx2 i, Pi.smul_apply]

private lemma neumann_chart_exists_bdry_rhs (hd0 : 0 < d) (C : BoundaryGraphChart d)
    (hcd : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) C.profile)
    (W_mid : Opens (EuclideanSpace ℝ (Fin d)))
    (hHW_comp : IsCompact (closure ((modelDomain d true ⊓ W_mid :
      Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))))
    (G_flat_wkp : SobolevHkVec (modelDomain d true ⊓ W_mid) (k + 1)) :
    ∃ (f_bdry : Fin d → Wkp volume (modelDomain d true ⊓ W_mid) 2 k)
      (F_bdry : Fin d → Fin d → Wkp volume (modelDomain d true ⊓ W_mid) 2 (k + 1)),
      (∀ a : Fin d,
        (Wkp.value k (f_bdry a) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict ((modelDomain d true ⊓ W_mid : Opens _) : Set _)]
            fun z ↦ -(Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2) *
              w1pPartialDerivL ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩
                (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a) z)) ∧
      (∀ a α : Fin d,
        (Wkp.value (k + 1) (F_bdry a α) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict ((modelDomain d true ⊓ W_mid : Opens _) : Set _)]
            fun z ↦ if α = ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩ then
              -(Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2) *
                W1p.value (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a) z)
            else 0) := by
  let H := modelDomain d true
  let iLast : Fin d := ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩
  let Jt : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2)
  have hJt_cd1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Jt := by
    have h1 := (contDiff_surfaceFactor (m := k + 1) hcd).comp
      ((neumannTangentialCoordCLM hd0).contDiff.of_le le_top)
    have heq : (fun y' ↦ Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)) ∘
        neumannTangentialCoordCLM hd0 = Jt :=
      funext fun z ↦ by simp [Jt, neumannTangentialCoordCLM_apply]
    rwa [heq] at h1
  have hJt_cd0 : ContDiff ℝ (k : WithTop ℕ∞) Jt :=
    hJt_cd1.of_le (by exact_mod_cast Nat.le_succ k)
  have hval_cast : ∀ a : Fin d,
      W1p.value (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a) =
        Wkp.value (k + 1) (G_flat_wkp a) := fun a ↦ by
    rw [sobolevHkVecCastLEL_apply, ← Wkp.value_one, value_wkpCastLEL]
  have hf_ex : ∀ a : Fin d, ∃ fb : Wkp volume (H ⊓ W_mid) 2 k,
      (Wkp.value k fb : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((H ⊓ W_mid : Opens _) : Set _)]
          fun z ↦ -(Jt z *
            w1pPartialDerivL iLast
              (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a) z) := fun a ↦ by
    obtain ⟨D, hD⟩ := Wkp.exists_hasWeakLineDerivOn_value k (G_flat_wkp a)
      (EuclideanSpace.single iLast (1 : ℝ))
    have hD_ae : (Wkp.value k D : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((H ⊓ W_mid : Opens _) : Set _)]
          w1pPartialDerivL iLast
            (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a) := by
      have hbase := (W1p.hasWeakFDerivOn
        (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a)).hasWeakLineDerivOn
          (EuclideanSpace.single iLast (1 : ℝ))
      rw [hval_cast a] at hbase
      filter_upwards [hD.ae_eq hbase,
        w1pPartialDerivL_apply_ae iLast
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a)] with z h1 h2
      rw [h1, h2, innerSL_apply_apply]
    obtain ⟨T, hT⟩ := exists_wkp_value_ae_eq_mul_of_contDiff_nat hHW_comp k hJt_cd0 D
    refine ⟨-T, ?_⟩
    have hneg : Wkp.value k (-T) = -(Wkp.value k T) := by
      rw [← Wkp.valueL_apply, map_neg, Wkp.valueL_apply]
    rw [hneg]
    filter_upwards [Lp.coeFn_neg (Wkp.value k T), hT, hD_ae] with z h1 h2 h3
    rw [h1, Pi.neg_apply, h2, h3]
  have hF_ex : ∀ a : Fin d, ∃ S : Wkp volume (H ⊓ W_mid) 2 (k + 1),
      (Wkp.value (k + 1) S : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((H ⊓ W_mid : Opens _) : Set _)]
          fun z ↦ -(Jt z *
            W1p.value (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a) z) := fun a ↦ by
    obtain ⟨T, hT⟩ := exists_wkp_value_ae_eq_mul_of_contDiff_nat hHW_comp (k + 1) hJt_cd1
      (G_flat_wkp a)
    refine ⟨-T, ?_⟩
    have hneg : Wkp.value (k + 1) (-T) = -(Wkp.value (k + 1) T) := by
      rw [← Wkp.valueL_apply, map_neg, Wkp.valueL_apply]
    rw [hneg]
    filter_upwards [Lp.coeFn_neg (Wkp.value (k + 1) T), hT] with z h1 h2
    rw [h1, Pi.neg_apply, h2, hval_cast a]
  choose f_bdry hf_bdry using hf_ex
  choose S hS using hF_ex
  refine ⟨f_bdry, fun a α ↦ if α = iLast then S a else 0, hf_bdry, fun a α ↦ ?_⟩
  by_cases hα : α = iLast
  · simp only [hα, ite_true]
    simpa only [iLast, ite_true] using hS a
  · have hα' : α ≠ ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩ := hα
    simp only [hα, hα', ite_false]
    have hzero : Wkp.value (k + 1) (0 : Wkp volume (H ⊓ W_mid) 2 (k + 1)) = 0 := by
      rw [← Wkp.valueL_apply, map_zero]
    rw [hzero]
    exact Lp.coeFn_zero ℝ 2 _

private lemma neumann_chart_build_test {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_closed : IsClosed ΓD) (C : BoundaryGraphChart d) {r_b r_sep M : ℝ}
    (hrb0 : 0 < r_b) (hrb_sep : r_b ≤ r_sep) (hM0 : 0 ≤ M)
    (hr_sep : ∀ x ∈ ball C.center r_sep, x ∉ ΓD) (h0 : C.profile 0 = 0)
    (hcd : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) C.profile)
    (hbd : ∀ j, j ≤ k + 2 → ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      ‖iteratedFDeriv ℝ j C.profile y'‖ ≤ M)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    (φ : Fin d → 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2), ℝ)) :
    let r_flat : ℝ := r_b / (2 * (1 + M))
    let W_mid := ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2)
    let g := chartAffineIsometry C
    ∃ v : MixedDirichletH1Vec hd0 hLip ΓD,
      (∀ a : Fin d,
        (W1p.value ((v : SobolevH1Vec Ω) a) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Ω : Set _)]
            fun x ↦ ∑ b : Fin d, g.symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
              (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))) ∧
      (∀ a : Fin d,
        (frontierTraceEuclidL hd0 hLip ((v : SobolevH1Vec Ω) a) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ ∑ b : Fin d, g.symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
              (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))) ∧
      (∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set _),
        x ∉ ((Ω ⊓ chartPreOpen hd0 C hcd.continuous W_mid : Opens _) : Set _) →
          W1p.value ((v : SobolevH1Vec Ω) a) x = 0) ∧
      (∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set _),
        x ∉ ((Ω ⊓ chartPreOpen hd0 C hcd.continuous W_mid : Opens _) : Set _) →
          W1p.gradient ((v : SobolevH1Vec Ω) a) x = 0) := by
  intro r_flat W_mid g
  have hr_flat0 : 0 < r_flat := div_pos hrb0 (by positivity)
  let hψ := hcd.continuous
  let hcd1 : ContDiff ℝ (1 : ℕ) C.profile := hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))
  let φ_top : Fin d → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := fun a ↦
    testFunctionMono (le_top : W_mid ≤ ⊤) (φ a)
  let v_flat_top : SobolevH1Vec (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
    WithLp.toLp 2 fun a : Fin d ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ_top a)
  have hcov_inv_top := isChangeOfVariables_shearInv hd0 le_rfl hM0 hcd1
    (fun i hi hin y' ↦ by obtain rfl : i = 1 := (by omega); exact hbd 1 (by omega) y')
    (show MapsTo (shearInv C.profile) ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) from fun _ _ ↦ trivial)
  let v_mid_top : SobolevH1Vec (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
    WithLp.toLp 2 fun a : Fin d ↦
      W1p.compL (shearInv C.profile) (by simp) hcov_inv_top.differentiableOn hcov_inv_top.injOn
        hcov_inv_top.mapsTo (fun y hy ↦ hcov_inv_top.norm_fderiv_le y hy)
        hcov_inv_top.pos hcov_inv_top.le_abs_det (v_flat_top a)
  have htop_gsymm : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) =
      g.symm ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) := by ext x; simp
  let v_top : SobolevH1Vec (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
    pullVecAffineL g.symm htop_gsymm v_mid_top
  let v_val : SobolevH1Vec Ω := restrictVecH1 (le_top : Ω ≤ ⊤) v_top
  let V_cont : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun a x ↦
    ∑ b : Fin d, g.symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
      (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))
  have hmp_inv : MeasurePreserving (shearInv C.profile) volume volume :=
    measurePreserving_shearInv hd0 hψ
  have hv_val_top_ae : ∀ a : Fin d,
      (W1p.value (v_top a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] V_cont a := fun a ↦ by
    have h1 : (W1p.value (v_top a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume] fun x ↦ ∑ b : Fin d,
          g.symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
            W1p.value (v_mid_top b) (g.symm x) := by
      simpa [v_top, Opens.coe_top, Measure.restrict_univ] using
        pullVecAffineL_value_ae g.symm htop_gsymm v_mid_top a
    have h2 : ∀ b : Fin d, (W1p.value (v_mid_top b) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume] fun y ↦ W1p.value (v_flat_top b) (shearInv C.profile y) := fun b ↦ by
      simpa [v_mid_top, Opens.coe_top, Measure.restrict_univ] using
        W1p.value_compL_ae (shearInv C.profile) (by simp) hcov_inv_top.differentiableOn
          hcov_inv_top.injOn hcov_inv_top.mapsTo (fun y hy ↦ hcov_inv_top.norm_fderiv_le y hy)
          hcov_inv_top.pos hcov_inv_top.le_abs_det (v_flat_top b)
    have h3 : ∀ b : Fin d, (W1p.value (v_flat_top b) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume] fun z ↦ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z := fun b ↦ by
      simpa [v_flat_top, φ_top] using W1p.value_ofTestFunctionₗ_top_ae (p := 2) (φ_top b)
    filter_upwards [h1,
      ae_all_iff.mpr fun b ↦ g.symm.measurePreserving.quasiMeasurePreserving.ae (h2 b),
      ae_all_iff.mpr fun b ↦ g.symm.measurePreserving.quasiMeasurePreserving.ae
        (hmp_inv.quasiMeasurePreserving.ae (h3 b))] with x hx1 hx2 hx3
    rw [hx1]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hx2 b, hx3 b]
  have hv_val_ae : ∀ a : Fin d,
      (W1p.value (v_val a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] V_cont a := fun a ↦ by
    rw [show v_val a = W1p.restrictL (le_top : Ω ≤ ⊤) (v_top a) from restrictVecH1_apply _ v_top a]
    exact (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (v_top a)).trans
      (ae_restrict_of_ae (hv_val_top_ae a))
  have hshearInv_cont : Continuous (shearInv C.profile) :=
    (shearFwdHomeomorph hd0 hψ).symm.continuous.congr fun y ↦ shearFwdHomeomorph_symm_apply hd0 hψ y
  have hV_cont : ∀ a : Fin d, Continuous (V_cont a) := fun a ↦
    continuous_finsetSum Finset.univ fun b _ ↦
      continuous_const.mul ((φ b).continuous.comp (hshearInv_cont.comp g.symm.continuous))
  have hv_trace : ∀ a : Fin d,
      (frontierTraceEuclidL hd0 hLip (v_val a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] V_cont a := fun a ↦
    frontierTraceEuclidL_ae_eq_of_continuousOn hd0 hLip (hV_cont a).continuousOn (hv_val_ae a)
  have hnot_pre_not_tsupp : ∀ {x : EuclideanSpace ℝ (Fin d)} (b : Fin d),
      x ∉ (chartPreOpen hd0 C hψ W_mid : Set _) →
        shearInv C.profile (g.symm x) ∉ tsupport (φ b : EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun {x} b hx hmem ↦ hx (by
      rw [coe_chartPreOpen, coe_chartMidOpen, mem_preimage, mem_preimage]
      exact (φ b).tsupport_subset hmem)
  have hcl_sub : closure (chartPreOpen hd0 C hψ W_mid : Set _) ⊆ ball C.center r_b :=
    closure_chartPreOpen_subset_ball hd0 C hψ hrb0 hM0 h0 hlip
      (ball_subset_ball (half_le_self hr_flat0.le))
  have hv_mem : v_val ∈ mixedDirichletSubmodule hd0 hLip ΓD := by
    rw [mem_mixedDirichletSubmodule_iff]
    refine PiLp.ext fun a ↦ Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    rw [vecPartialBoundaryTraceL_apply]
    filter_upwards [partialBoundaryTraceL_ae_eq hd0 hLip ΓD (v_val a),
      ae_restrict_of_ae (hv_trace a), ae_restrict_mem hΓD_closed.measurableSet]
      with x hx1 hx2 hxΓD
    rw [hx1, hx2, Pi.zero_apply]
    have hx_not : x ∉ (chartPreOpen hd0 C hψ W_mid : Set _) := fun hmem ↦
      hr_sep x (ball_subset_ball hrb_sep (hcl_sub (subset_closure hmem))) hxΓD
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hnot_pre_not_tsupp b hx_not), mul_zero]
  refine ⟨⟨v_val, hv_mem⟩, hv_val_ae, hv_trace, ?_, ?_⟩
  · intro a
    filter_upwards [hv_val_ae a, ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hxΩ hnot
    have hx_not : x ∉ (chartPreOpen hd0 C hψ W_mid : Set _) := fun hmem ↦ hnot ⟨hxΩ, hmem⟩
    rw [hx1]
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hnot_pre_not_tsupp b hx_not), mul_zero]
  · intro a
    have hg_top_sum : W1p.gradient (v_top a) =
        ∑ b : Fin d, (g.symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) •
          W1p.gradient (W1p.compAffineIsometryEquivL g.symm htop_gsymm (v_mid_top b)) := by
      dsimp only [v_top]
      rw [pullVecAffineL_apply, map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ map_smul _ _ _
    have hg_aff : ∀ b : Fin d,
        (W1p.gradient (W1p.compAffineIsometryEquivL g.symm htop_gsymm (v_mid_top b)) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume] fun x ↦ g.symm.linearIsometryEquiv.symm
          (W1p.gradient (v_mid_top b) (g.symm x)) := fun b ↦ by
      simpa [Opens.coe_top, Measure.restrict_univ] using
        W1p.gradient_compAffineIsometryEquivL_ae g.symm htop_gsymm (v_mid_top b)
    have hg_mid : ∀ b : Fin d,
        (W1p.gradient (v_mid_top b) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume] fun y ↦ (fderiv ℝ (shearInv C.profile) y).adjoint
          (W1p.gradient (v_flat_top b) (shearInv C.profile y)) := fun b ↦ by
      simpa [v_mid_top, Opens.coe_top, Measure.restrict_univ] using
        W1p.gradient_compL_ae (shearInv C.profile) (by simp) hcov_inv_top.differentiableOn
          hcov_inv_top.injOn hcov_inv_top.mapsTo (fun y hy ↦ hcov_inv_top.norm_fderiv_le y hy)
          hcov_inv_top.pos hcov_inv_top.le_abs_det (v_flat_top b)
    have hg_flat : ∀ b : Fin d,
        (W1p.gradient (v_flat_top b) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume] fun z ↦ ∇ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z := fun b ↦ by
      simpa [v_flat_top, φ_top] using W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) (φ_top b)
    have hg_sum_ae : (W1p.gradient (v_top a) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume] fun x ↦ ∑ b : Fin d,
          (g.symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) •
            W1p.gradient (W1p.compAffineIsometryEquivL g.symm htop_gsymm (v_mid_top b)) x := by
      rw [hg_top_sum]
      simpa only [Opens.coe_top, Measure.restrict_univ] using coeFn_finsetSum_smul_ae Finset.univ
        (fun b : Fin d ↦ g.symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b)
        (fun b : Fin d ↦
          W1p.gradient (W1p.compAffineIsometryEquivL g.symm htop_gsymm (v_mid_top b)))
    filter_upwards [W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) (v_top a),
      ae_restrict_of_ae hg_sum_ae,
      ae_all_iff.mpr fun b ↦ ae_restrict_of_ae (hg_aff b),
      ae_all_iff.mpr fun b ↦ ae_restrict_of_ae
        (g.symm.measurePreserving.quasiMeasurePreserving.ae (hg_mid b)),
      ae_all_iff.mpr fun b ↦ ae_restrict_of_ae
        (g.symm.measurePreserving.quasiMeasurePreserving.ae
          (hmp_inv.quasiMeasurePreserving.ae (hg_flat b))),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hr hs ha hm hf hxΩ hnot
    have hx_not : x ∉ (chartPreOpen hd0 C hψ W_mid : Set _) := fun hmem ↦ hnot ⟨hxΩ, hmem⟩
    rw [restrictVecH1_apply, hr, hs]
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [ha b, hm b, hf b]
      have hgz : ∇ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x)) = 0 := by
        rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ (hnot_pre_not_tsupp b hx_not), map_zero]
      rw [hgz, map_zero, map_zero, smul_zero]

private lemma neumann_chart_test_pull_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (C : BoundaryGraphChart d) {M : ℝ} (hM0 : 0 ≤ M)
    (hcd1 : ContDiff ℝ (1 : ℕ) C.profile)
    (hM1 : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 C.profile y'‖ ≤ M)
    (W_mid : Opens (EuclideanSpace ℝ (Fin d)))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_mid : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹'
          ((Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_mid : Opens _) : Set _))
    (hpre_H : ((modelDomain d true ⊓ W_mid : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_mid : Opens _) : Set _))
    (φ : Fin d → 𝓓(W_mid, ℝ)) (v_val : SobolevH1Vec Ω)
    (hv_val_ae : ∀ a : Fin d,
      (W1p.value (v_val a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ ∑ b : Fin d,
            (chartAffineIsometry C).symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
              (φ b : EuclideanSpace ℝ (Fin d) → ℝ)
                (shearInv C.profile ((chartAffineIsometry C).symm x))) :
    pullVecShearW1p hd0 hM0 hcd1 hM1 (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
        (pullVecAffineL (chartAffineIsometry C) hpre_Ny
          (restrictVecH1 (inf_le_left : Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_mid ≤ Ω) v_val)) =
      WithLp.toLp 2 (fun c : Fin d ↦
        W1p.restrictL (inf_le_right : modelDomain d true ⊓ W_mid ≤ W_mid)
          (W1p.ofTestFunctionₗ volume W_mid 2 (φ c))) := by
  let g := chartAffineIsometry C
  let hψ := hcd1.continuous
  let H := modelDomain d true
  let N_y := chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ W_mid
  let N_x := Ω ⊓ chartPreOpen hd0 C hψ W_mid
  let v_mid : SobolevH1Vec N_y := pullVecAffineL g hpre_Ny (restrictVecH1 inf_le_left v_val)
  have hmp_s : MeasurePreserving (shearFwd C.profile)
      (volume.restrict ((H ⊓ W_mid : Opens _) : Set _)) (volume.restrict (N_y : Set _)) := by
    have h1 := (measurePreserving_shearFwd hd0 hψ).restrict_preimage N_y.isOpen.measurableSet
    rwa [← hpre_H] at h1
  have hmp_g : MeasurePreserving g (volume.restrict (N_y : Set _))
      (volume.restrict (N_x : Set _)) := by
    have h1 := g.measurePreserving.restrict_preimage N_x.isOpen.measurableSet
    rwa [← hpre_Ny] at h1
  refine PiLp.ext fun c ↦ W1p.ext_value (Lp.ext ?_)
  rw [pullVecShearW1p_apply]
  filter_upwards [W1p.value_compL_ae (shearFwd C.profile) (by simp) _ _ _ _ _ _ (v_mid c),
    hmp_s.quasiMeasurePreserving.ae
      (pullVecAffineL_value_ae g hpre_Ny (restrictVecH1 inf_le_left v_val) c),
    ae_all_iff.mpr fun a ↦ hmp_s.quasiMeasurePreserving.ae (hmp_g.quasiMeasurePreserving.ae
      (W1p.value_restrictL_ae (inf_le_left : N_x ≤ Ω) (v_val a))),
    ae_all_iff.mpr fun a ↦ hmp_s.quasiMeasurePreserving.ae (hmp_g.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_left : N_x ≤ Ω))
        (hv_val_ae a))),
    W1p.value_restrictL_ae (inf_le_right : H ⊓ W_mid ≤ W_mid)
      (W1p.ofTestFunctionₗ volume W_mid 2 (φ c)),
    ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (inf_le_right : H ⊓ W_mid ≤ W_mid))
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (φ c))]
    with z h1 h2 h3 h4 h5 h6
  rw [h1, h2, h5, h6]
  have hstep : (∑ a : Fin d, g.linearIsometryEquiv (EuclideanSpace.single c (1 : ℝ)) a *
      W1p.value (restrictVecH1 (inf_le_left : N_x ≤ Ω) v_val a) (g (shearFwd C.profile z))) =
      ∑ a : Fin d, ∑ b : Fin d,
        g.linearIsometryEquiv (EuclideanSpace.single c (1 : ℝ)) a *
          (g.symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
            (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [restrictVecH1_apply, h3 a, h4 a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [g.symm_apply_apply, shearInv_shearFwd hd0]
  rw [hstep, Finset.sum_comm]
  calc ∑ b : Fin d, ∑ a : Fin d,
          g.linearIsometryEquiv (EuclideanSpace.single c (1 : ℝ)) a *
            (g.symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
              (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z)
      = ∑ b : Fin d, (∑ a : Fin d,
          g.linearIsometryEquiv (EuclideanSpace.single c (1 : ℝ)) a *
            g.symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) *
          (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ b : Fin d, (if c = b then (1 : ℝ) else 0) * (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z :=
        Finset.sum_congr rfl fun b _ ↦ by
          have hsymm : g.symm.linearIsometryEquiv = g.linearIsometryEquiv.symm := rfl
          rw [hsymm, orthog_row_symm_sum g.linearIsometryEquiv c b]
    _ = (φ c : EuclideanSpace ℝ (Fin d) → ℝ) z := by simp

private lemma neumann_chart_f_integral {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (C : BoundaryGraphChart d) {M L c : ℝ} (hM0 : 0 ≤ M)
    (hcd1 : ContDiff ℝ (1 : ℕ) C.profile)
    (hM1 : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 C.profile y'‖ ≤ M)
    (W_mid : Opens (EuclideanSpace ℝ (Fin d)))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_mid : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹'
          ((Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_mid : Opens _) : Set _))
    (hpre_H : ((modelDomain d true ⊓ W_mid : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_mid : Opens _) : Set _))
    (hcov_f : Wkp.IsChangeOfVariables k (modelDomain d true ⊓ W_mid)
      (chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_mid) (shearFwd C.profile) L c)
    (f : SobolevHkVec Ω k)
    (f_flat_wkp : SobolevHkVec (modelDomain d true ⊓ W_mid) k)
    (hf_flat : f_flat_wkp = pullVecWkp k hcov_f
      (pullVecAffineWkp k (chartAffineIsometry C)
        (hpre_Ny ▸ mapsTo_preimage (chartAffineIsometry C) _) (restrictVecHk k inf_le_left f)))
    (v_val : SobolevH1Vec Ω) (φ : Fin d → 𝓓(W_mid, ℝ))
    (hv_val0 : ∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      x ∉ ((Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_mid : Opens _) : Set _) →
        W1p.value (v_val a) x = 0)
    (hv_pull : pullVecShearW1p hd0 hM0 hcd1 hM1
        (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
        (pullVecAffineL (chartAffineIsometry C) hpre_Ny
          (restrictVecH1 (inf_le_left : Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_mid ≤ Ω) v_val)) =
      WithLp.toLp 2 (fun a : Fin d ↦
        W1p.restrictL (inf_le_right : modelDomain d true ⊓ W_mid ≤ W_mid)
          (W1p.ofTestFunctionₗ volume W_mid 2 (φ a)))) :
    ⟪sobolevHkVecCastLEL (Nat.zero_le k) f, sobolevH1VecValueL v_val⟫_ℝ =
      ∫ z in ((modelDomain d true ⊓ W_mid : Opens _) : Set _),
        ∑ a : Fin d, Wkp.value k (f_flat_wkp a) z *
          (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z := by
  let g := chartAffineIsometry C
  let H := modelDomain d true
  let hψ := hcd1.continuous
  let N_y := chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ W_mid
  let N_x := Ω ⊓ chartPreOpen hd0 C hψ W_mid
  let f_mid_wkp : SobolevHkVec N_y k :=
    pullVecAffineWkp k g (hpre_Ny ▸ mapsTo_preimage g _) (restrictVecHk k inf_le_left f)
  let v_mid : SobolevH1Vec N_y :=
    pullVecAffineL g hpre_Ny (restrictVecH1 (inf_le_left : N_x ≤ Ω) v_val)
  have hmp_s : MeasurePreserving (shearFwd C.profile)
      (volume.restrict ((H ⊓ W_mid : Opens _) : Set _)) (volume.restrict (N_y : Set _)) := by
    have h1 := (measurePreserving_shearFwd hd0 hψ).restrict_preimage N_y.isOpen.measurableSet
    rwa [← hpre_H] at h1
  rw [inner_sobolevH1VecValueL_eq_restrict (inf_le_left : N_x ≤ Ω) _ v_val hv_val0,
    integral_dot_pullVecAffine g hpre_Ny _ (restrictVecH1 inf_le_left v_val)]
  have hmp_emb : MeasurableEmbedding (shearFwd C.profile) := by
    have heq : shearFwd C.profile = ⇑(shearFwdHomeomorph hd0 hψ) :=
      funext fun z ↦ (shearFwdHomeomorph_apply hd0 hψ z).symm
    rw [heq]; exact (shearFwdHomeomorph hd0 hψ).measurableEmbedding
  have hcov_f' := (measurePreserving_shearFwd hd0 hψ).setIntegral_preimage_emb hmp_emb
    (fun y ↦ ∑ a : Fin d,
      (∑ b : Fin d, g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
        Wkp.value 0 (sobolevHkVecCastLEL (Nat.zero_le k) f b) (g y)) *
        W1p.value (v_mid a) y) (N_y : Set (EuclideanSpace ℝ (Fin d)))
  rw [← hpre_H] at hcov_f'
  rw [← hcov_f']
  refine integral_congr_ae ?_
  have hmp_g : MeasurePreserving g (volume.restrict (N_y : Set _))
      (volume.restrict (N_x : Set _)) := by
    have h1 := g.measurePreserving.restrict_preimage N_x.isOpen.measurableSet
    rwa [← hpre_Ny] at h1
  have hf_mid_ae : ∀ a : Fin d,
      (Wkp.value k (f_mid_wkp a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (N_y : Set _)]
          fun y ↦ ∑ b : Fin d, g.linearIsometryEquiv (EuclideanSpace.single a 1) b *
            Wkp.value 0 (sobolevHkVecCastLEL (Nat.zero_le k) f b) (g y) := fun a ↦ by
    filter_upwards [pullVecAffineWkp_value_ae k g (hpre_Ny ▸ mapsTo_preimage g _)
        (restrictVecHk k inf_le_left f) a,
      ae_all_iff.mpr fun b ↦ hmp_g.quasiMeasurePreserving.ae
        (Wkp.value_restrictL_ae (inf_le_left : N_x ≤ Ω) k (f b))] with y h1 h2
    rw [h1]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [restrictVecHk_apply, h2 b, sobolevHkVecCastLEL_apply,
      value_wkpCastLEL (Nat.zero_le k) (f b)]
  have hv_flat_ae : ∀ a : Fin d,
      (fun z ↦ W1p.value (v_mid a) (shearFwd C.profile z))
        =ᵐ[volume.restrict ((H ⊓ W_mid : Opens _) : Set _)]
          fun z ↦ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z := fun a ↦ by
    have hcomp := congrArg (fun q : SobolevH1Vec (H ⊓ W_mid) ↦ W1p.value (q a)) hv_pull
    filter_upwards [W1p.value_compL_ae (shearFwd C.profile) (by simp) _ _ _ _ _ _ (v_mid a),
      W1p.value_restrictL_ae (inf_le_right : H ⊓ W_mid ≤ W_mid)
        (W1p.ofTestFunctionₗ volume W_mid 2 (φ a)),
      ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (inf_le_right : H ⊓ W_mid ≤ W_mid))
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (φ a))] with z h1 h2 h3
    rw [← h1, ← pullVecShearW1p_apply, hcomp, h2, h3]
  filter_upwards [ae_all_iff.mpr fun a ↦ Wkp.value_compL_ae hcov_f (f_mid_wkp a),
    ae_all_iff.mpr fun a ↦ hmp_s.quasiMeasurePreserving.ae (hf_mid_ae a),
    ae_all_iff.mpr hv_flat_ae] with z h1 h2 h3
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hf_flat, pullVecWkp_apply, h1 a, h2 a, h3 a]

private lemma neumann_chart_bilin_flat {μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hd0 : 0 < d)
    (C : BoundaryGraphChart d) {M : ℝ} (hM0 : 0 ≤ M)
    (hcd1 : ContDiff ℝ (1 : ℕ) C.profile)
    (hM1 : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 C.profile y'‖ ≤ M)
    (W_mid : Opens (EuclideanSpace ℝ (Fin d)))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_mid : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹'
          ((Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_mid : Opens _) : Set _))
    (hpre_H : ((modelDomain d true ⊓ W_mid : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_mid : Opens _) : Set _))
    (u v_val : SobolevH1Vec Ω)
    (u_flat : SobolevH1Vec (modelDomain d true ⊓ W_mid))
    (hu_flat : u_flat = pullVecShearW1p hd0 hM0 hcd1 hM1
      (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
      (pullVecAffineL (chartAffineIsometry C) hpre_Ny (restrictVecH1 inf_le_left u)))
    (φ : Fin d → 𝓓(W_mid, ℝ))
    (hv_grad0 : ∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      x ∉ ((Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_mid : Opens _) : Set _) →
        W1p.gradient (v_val a) x = 0)
    (hv_pull : pullVecShearW1p hd0 hM0 hcd1 hM1
        (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
        (pullVecAffineL (chartAffineIsometry C) hpre_Ny
          (restrictVecH1 (inf_le_left : Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_mid ≤ Ω) v_val)) =
      WithLp.toLp 2 (fun a : Fin d ↦
        W1p.restrictL (inf_le_right : modelDomain d true ⊓ W_mid ≤ W_mid)
          (W1p.ofTestFunctionₗ volume W_mid 2 (φ a)))) :
    isotropicElasticBilin μ lam u v_val =
      ∫ z in ((modelDomain d true ⊓ W_mid : Opens _) : Set _),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd0 μ lam C.profile z a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (u_flat b) z := by
  let g := chartAffineIsometry C
  let N_x := Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_mid
  have h1 := isotropicElasticBilin_eq_restrict (inf_le_left : N_x ≤ Ω) μ lam u v_val hv_grad0
  have h2 := (isotropicElasticBilin_pullVecAffineL g hpre_Ny μ lam
    (restrictVecH1 (inf_le_left : N_x ≤ Ω) u)
    (restrictVecH1 (inf_le_left : N_x ≤ Ω) v_val)).symm
  have h3 := isotropicElasticBilin_eq_lameShearCoeff hd0 μ lam hM0 hcd1 hM1 hpre_H
    (pullVecAffineL g hpre_Ny (restrictVecH1 (inf_le_left : N_x ≤ Ω) u))
    (pullVecAffineL g hpre_Ny (restrictVecH1 (inf_le_left : N_x ≤ Ω) v_val))
  dsimp only at h3
  rw [hv_pull] at h3
  rw [h1, h2, h3, hu_flat]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun α ↦
    w1pPartialDerivL_restrict_ofTestFunctionₗ_ae (inf_le_right : modelDomain d true ⊓ W_mid ≤ W_mid)
      α (φ a)] with z hφd
  exact neumann_sum4_mul_congr (lameShearCoeff hd0 μ lam C.profile z) _ _ _ fun a α ↦ by
    simpa only [WithLp.ofLp_toLp] using hφd a α

private lemma neumann_chart_GN_rot_sum {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓN_sub : ΓN ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) (hψ : Continuous C.profile)
    (W_mid : Opens (EuclideanSpace ℝ (Fin d)))
    (G1 v_val : SobolevH1Vec Ω) (φ : Fin d → 𝓓(W_mid, ℝ))
    (hv_trace : ∀ a : Fin d,
      (frontierTraceEuclidL hd0 hLip (v_val a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ ∑ b : Fin d,
            (chartAffineIsometry C).symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
              (φ b : EuclideanSpace ℝ (Fin d) → ℝ)
                (shearInv C.profile ((chartAffineIsometry C).symm x))) :
    let g := chartAffineIsometry C
    let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    let G_rot : Fin d → W1p volume Ω 2 := fun b ↦
      ∑ a : Fin d, (g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a) • G1 a
    ⟪vecPartialBoundaryTraceL hd0 hLip ΓN G1, vecPartialBoundaryTraceL hd0 hLip ΓN v_val⟫_ℝ =
      ∑ b : Fin d, ∫ x in ΓN, frontierTraceEuclidL hd0 hLip (G_rot b) x *
        (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x)) ∂σ := by
  intro g σ G_rot
  have hσ_fin : IsFiniteMeasure (σ.restrict ΓN) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono hΓN_sub).trans_lt
          (euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hLip)⟩
  let hH_homeo : Homeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    g.symm.toHomeomorph.trans (shearFwdHomeomorph hd0 hψ).symm
  have hφ_mem : ∀ b : Fin d,
      MemLp (fun x ↦ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x)))
        2 (σ.restrict ΓN) := fun b ↦ by
    have heq : (fun x ↦ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))) =
        (φ b : EuclideanSpace ℝ (Fin d) → ℝ) ∘ hH_homeo :=
      funext fun x ↦ by simp [hH_homeo, shearFwdHomeomorph_symm_apply]
    have hc : Continuous (fun x ↦
        (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))) := by
      rw [heq]; exact (φ b).continuous.comp hH_homeo.continuous
    have hsupp : HasCompactSupport (fun x ↦
        (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))) := by
      rw [heq]; exact (φ b).hasCompactSupport.comp_homeomorph hH_homeo
    exact hc.memLp_of_hasCompactSupport (p := 2) (μ := σ.restrict ΓN) hsupp
  have hterm_int : ∀ a b : Fin d,
      Integrable (fun x ↦ frontierTraceEuclidL hd0 hLip (G1 a) x *
          (g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a *
            (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))))
        (σ.restrict ΓN) := fun a b ↦ by
    have h1 := (Lp.memLp (partialBoundaryTraceL hd0 hLip ΓN (G1 a))).integrable_mul
      ((hφ_mem b).const_mul (g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a))
    refine h1.congr ?_
    filter_upwards [partialBoundaryTraceL_ae_eq hd0 hLip ΓN (G1 a)] with x hx
    dsimp only [Pi.mul_apply]
    rw [hx]
  have hLHS : ⟪vecPartialBoundaryTraceL hd0 hLip ΓN G1,
        vecPartialBoundaryTraceL hd0 hLip ΓN v_val⟫_ℝ =
      ∑ a : Fin d, ∑ b : Fin d, ∫ x in ΓN,
        frontierTraceEuclidL hd0 hLip (G1 a) x *
          (g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a *
            (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))) ∂σ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [vecPartialBoundaryTraceL_apply, vecPartialBoundaryTraceL_apply, L2.inner_def]
    have hcongr : (∫ x in ΓN, ⟪partialBoundaryTraceL hd0 hLip ΓN (G1 a) x,
          partialBoundaryTraceL hd0 hLip ΓN (v_val a) x⟫_ℝ ∂σ) =
        ∫ x in ΓN, ∑ b : Fin d, frontierTraceEuclidL hd0 hLip (G1 a) x *
          (g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a *
            (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))) ∂σ := by
      refine integral_congr_ae ?_
      filter_upwards [partialBoundaryTraceL_ae_eq hd0 hLip ΓN (G1 a),
        partialBoundaryTraceL_ae_eq hd0 hLip ΓN (v_val a),
        ae_restrict_of_ae (hv_trace a)] with x hG hv hvt
      rw [RCLike.inner_apply, conj_trivial, hG, hv, hvt, mul_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsymm : g.symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b =
          g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a :=
        orthog_symm_entry g.linearIsometryEquiv a b
      rw [hsymm]
    rw [hcongr]
    exact integral_finsetSum Finset.univ fun b _ ↦ hterm_int a b
  rw [hLHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← integral_finsetSum Finset.univ fun a _ ↦ hterm_int a b]
  refine integral_congr_ae ?_
  have htr_sum : frontierTraceEuclidL hd0 hLip (G_rot b) =
      ∑ a : Fin d, (g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a) •
        frontierTraceEuclidL hd0 hLip (G1 a) := by
    dsimp only [G_rot]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
  have htr_ae : (frontierTraceEuclidL hd0 hLip (G_rot b) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[σ] fun x ↦ ∑ a : Fin d,
        g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a *
          frontierTraceEuclidL hd0 hLip (G1 a) x := by
    rw [htr_sum]
    simpa only [smul_eq_mul] using coeFn_finsetSum_smul_ae Finset.univ
      (fun a : Fin d ↦ g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a)
      (fun a : Fin d ↦ frontierTraceEuclidL hd0 hLip (G1 a))
  filter_upwards [ae_restrict_of_ae htr_ae] with x hx
  rw [hx, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma neumann_chart_G_rot_flat_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (C : BoundaryGraphChart d) {L c : ℝ}
    (hψ : Continuous C.profile) (W_mid : Opens (EuclideanSpace ℝ (Fin d)))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ W_mid : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹' ((Ω ⊓ chartPreOpen hd0 C hψ W_mid : Opens _) : Set _))
    (hpre_H : ((modelDomain d true ⊓ W_mid : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ W_mid : Opens _) : Set _))
    (hcov_G : Wkp.IsChangeOfVariables (k + 1) (modelDomain d true ⊓ W_mid)
      (chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ W_mid) (shearFwd C.profile) L c)
    (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_flat_wkp : SobolevHkVec (modelDomain d true ⊓ W_mid) (k + 1))
    (hG_flat : G_flat_wkp = pullVecWkp (k + 1) hcov_G
      (pullVecAffineWkp (k + 1) (chartAffineIsometry C)
        (hpre_Ny ▸ mapsTo_preimage (chartAffineIsometry C) _)
        (restrictVecHk (k + 1) inf_le_left G_N_lift)))
    (b : Fin d) :
    let g := chartAffineIsometry C
    let G1 : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift
    let G_rot_b : W1p volume Ω 2 :=
      ∑ a : Fin d, (g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a) • G1 a
    (W1p.value (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp b) :
        EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict ((modelDomain d true ⊓ W_mid : Opens _) : Set _)]
        fun z ↦ W1p.value G_rot_b (g (shearFwd C.profile z)) := by
  intro g G1 G_rot_b
  let H := modelDomain d true
  let N_y := chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ W_mid
  let N_x := Ω ⊓ chartPreOpen hd0 C hψ W_mid
  let G_mid_wkp : SobolevHkVec N_y (k + 1) :=
    pullVecAffineWkp (k + 1) g (hpre_Ny ▸ mapsTo_preimage g _)
      (restrictVecHk (k + 1) inf_le_left G_N_lift)
  have hmp_s : MeasurePreserving (shearFwd C.profile)
      (volume.restrict ((H ⊓ W_mid : Opens _) : Set _)) (volume.restrict (N_y : Set _)) := by
    have h1 := (measurePreserving_shearFwd hd0 hψ).restrict_preimage N_y.isOpen.measurableSet
    rwa [← hpre_H] at h1
  have hmp_g : MeasurePreserving g (volume.restrict (N_y : Set _))
      (volume.restrict (N_x : Set _)) := by
    have h1 := g.measurePreserving.restrict_preimage N_x.isOpen.measurableSet
    rwa [← hpre_Ny] at h1
  have hG_rot_val : W1p.value G_rot_b =
      ∑ a : Fin d, (g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a) •
        W1p.value (G1 a) := by
    dsimp only [G_rot_b]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
  have hG_rot_ae : (W1p.value G_rot_b : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ ∑ a : Fin d,
        g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a * W1p.value (G1 a) x := by
    rw [hG_rot_val]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun a : Fin d ↦
        (g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a) • W1p.value (G1 a)),
      ae_all_iff.mpr fun a : Fin d ↦
        Lp.coeFn_smul (g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a)
          (W1p.value (G1 a))] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hx2 a, Pi.smul_apply, smul_eq_mul]
  have hcast : W1p.value (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp b) =
      Wkp.value (k + 1) (G_flat_wkp b) := by
    rw [sobolevHkVecCastLEL_apply, ← Wkp.value_one, value_wkpCastLEL]
  rw [hcast, hG_flat, pullVecWkp_apply]
  filter_upwards [Wkp.value_compL_ae hcov_G (G_mid_wkp b),
    hmp_s.quasiMeasurePreserving.ae (pullVecAffineWkp_value_ae (k + 1) g
      (hpre_Ny ▸ mapsTo_preimage g _) (restrictVecHk (k + 1) inf_le_left G_N_lift) b),
    ae_all_iff.mpr fun a ↦ hmp_s.quasiMeasurePreserving.ae (hmp_g.quasiMeasurePreserving.ae
      (Wkp.value_restrictL_ae (inf_le_left : N_x ≤ Ω) (k + 1) (G_N_lift a))),
    hmp_s.quasiMeasurePreserving.ae (hmp_g.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_left : N_x ≤ Ω))
        hG_rot_ae))] with z h1 h2 h3 h4
  rw [h1, h2, h4]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [restrictVecHk_apply, h3 a]
  congr 1
  have hcast_a : W1p.value (G1 a) = Wkp.value (k + 1) (G_N_lift a) := by
    rw [sobolevHkVecCastLEL_apply, ← Wkp.value_one, value_wkpCastLEL]
  rw [hcast_a]

private lemma neumann_chart_GN_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓN_sub : ΓN ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcover : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) {r₀ r_b r_sep M L c : ℝ}
    (hr₀ : 0 < r₀) (hrb0 : 0 < r_b) (hrb_r₀ : r_b ≤ r₀) (hrb_sep : r_b ≤ r_sep)
    (hM0 : 0 ≤ M) (hr_sep : ∀ x ∈ ball C.center r_sep, x ∉ ΓD) (h0 : C.profile 0 = 0)
    (hcd : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) C.profile)
    (hbd : ∀ j, j ≤ k + 2 → ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      ‖iteratedFDeriv ℝ j C.profile y'‖ ≤ M)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    (hmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous
          (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)) : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹'
          ((Ω ⊓ chartPreOpen hd0 C hcd.continuous
            (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)) : Opens _) :
            Set _))
    (hpre_H :
      ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _) =
        shearFwd C.profile ⁻¹'
          ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous
            (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)) : Opens _) :
            Set _))
    (hcov_G : Wkp.IsChangeOfVariables (k + 1)
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2))
      (chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous
        (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)))
      (shearFwd C.profile) L c)
    (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_flat_wkp : SobolevHkVec
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2))
      (k + 1))
    (hG_flat : G_flat_wkp = pullVecWkp (k + 1) hcov_G
      (pullVecAffineWkp (k + 1) (chartAffineIsometry C)
        (hpre_Ny ▸ mapsTo_preimage (chartAffineIsometry C) _)
        (restrictVecHk (k + 1) inf_le_left G_N_lift)))
    (f_bdry : Fin d → Wkp volume
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2))
      2 k)
    (F_bdry : Fin d → Fin d → Wkp volume
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2))
      2 (k + 1))
    (hf_bdry : ∀ a : Fin d,
      (Wkp.value k (f_bdry a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict
          ((modelDomain d true ⊓
            ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _)]
          fun z ↦ -(Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2) *
            w1pPartialDerivL ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩
              (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a) z))
    (hF_bdry : ∀ a α : Fin d,
      (Wkp.value (k + 1) (F_bdry a α) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict
          ((modelDomain d true ⊓
            ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _)]
          fun z ↦ if α = ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩ then
            -(Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2) *
              W1p.value (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a) z)
          else 0)
    (v_val : SobolevH1Vec Ω)
    (φ : Fin d → 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2), ℝ))
    (hv_trace : ∀ a : Fin d,
      (frontierTraceEuclidL hd0 hLip (v_val a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ ∑ b : Fin d,
            (chartAffineIsometry C).symm.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
              (φ b : EuclideanSpace ℝ (Fin d) → ℝ)
                (shearInv C.profile ((chartAffineIsometry C).symm x))) :
    ⟪vecPartialBoundaryTraceL hd0 hLip ΓN
        (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
      vecPartialBoundaryTraceL hd0 hLip ΓN v_val⟫_ℝ =
      ∫ z in ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _),
        (∑ b : Fin d, Wkp.value k (f_bdry b) z * (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z +
          ∑ b : Fin d, ∑ α : Fin d, Wkp.value (k + 1) (F_bdry b α) z *
            fderiv ℝ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1)) := by
  let W_mid := ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)
  let H := modelDomain d true
  let iLast : Fin d := ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩
  let g := chartAffineIsometry C
  let G1 : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift
  let G_rot : Fin d → W1p volume Ω 2 := fun b ↦
    ∑ a : Fin d, (g.linearIsometryEquiv (EuclideanSpace.single b (1 : ℝ)) a) • G1 a
  have hcd2 : ContDiff ℝ (2 : ℕ) C.profile :=
    hcd.of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega))
  rw [neumann_chart_GN_rot_sum hd0 hLip hΓN_sub C hcd.continuous W_mid G1 v_val φ hv_trace]
  have hterm_ibp : ∀ b : Fin d,
      (∫ x in ΓN, frontierTraceEuclidL hd0 hLip (G_rot b) x *
          (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
        ∫ z in ((H ⊓ W_mid : Opens _) : Set _),
          (Wkp.value k (f_bdry b) z * (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z +
            ∑ α : Fin d, Wkp.value (k + 1) (F_bdry b α) z *
              fderiv ℝ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1)) := by
    intro b
    have hGb_ae := neumann_chart_G_rot_flat_ae hd0 C hcd.continuous W_mid hpre_Ny hpre_H
      hcov_G G_N_lift G_flat_wkp hG_flat b
    rw [frontierTrace_chart_eq_volume_ibp hd0 hLip hΓN_sub hcover C hr₀ hrb0 hrb_r₀ hrb_sep hM0
      hr_sep h0 hcd2 (hbd 1 (by omega)) hlip hmatch (G_rot b)
      (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp b) hGb_ae (φ b)]
    refine integral_congr_ae ?_
    filter_upwards [hf_bdry b, ae_all_iff.mpr fun α ↦ hF_bdry b α] with z hfb hFb
    rw [hfb]
    congr 1
    symm
    calc ∑ α : Fin d, Wkp.value (k + 1) (F_bdry b α) z *
            fderiv ℝ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1)
        = ∑ α : Fin d, (if α = iLast then
            -(Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2) *
              W1p.value (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp b) z) *
            fderiv ℝ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) else 0) :=
          Finset.sum_congr rfl fun α _ ↦ by
            rw [hFb α]
            split_ifs <;> simp
      _ = _ := by simp [iLast]
  have hInt_b : ∀ b : Fin d,
      Integrable (fun z ↦ Wkp.value k (f_bdry b) z * (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z +
          ∑ α : Fin d, Wkp.value (k + 1) (F_bdry b α) z *
            fderiv ℝ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1))
        (volume.restrict ((H ⊓ W_mid : Opens _) : Set _)) := fun b ↦ by
    have h1 : Integrable (fun z ↦ Wkp.value k (f_bdry b) z *
        (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z)
        (volume.restrict ((H ⊓ W_mid : Opens _) : Set _)) :=
      (Lp.memLp (Wkp.value k (f_bdry b))).integrable_mul
        (((φ b).continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
          (φ b).hasCompactSupport).restrict _)
    have h2 : Integrable (fun z ↦ ∑ α : Fin d, Wkp.value (k + 1) (F_bdry b α) z *
        fderiv ℝ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1))
        (volume.restrict ((H ⊓ W_mid : Opens _) : Set _)) :=
      integrable_finsetSum Finset.univ fun α _ ↦ by
        have hc : Continuous fun z ↦
            fderiv ℝ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) :=
          ((φ b).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
        have hsupp : HasCompactSupport fun z ↦
            fderiv ℝ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) :=
          ((φ b).hasCompactSupport.fderiv ℝ).comp_left
            (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single α 1))
            (by simp)
        exact (Lp.memLp (Wkp.value (k + 1) (F_bdry b α))).integrable_mul
          ((hc.memLp_of_hasCompactSupport (p := 2) (μ := volume) hsupp).restrict _)
    exact h1.add h2
  calc ∑ b : Fin d, ∫ x in ΓN, frontierTraceEuclidL hd0 hLip (G_rot b) x *
          (φ b : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      = ∑ b : Fin d, ∫ z in ((H ⊓ W_mid : Opens _) : Set _),
          (Wkp.value k (f_bdry b) z * (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z +
            ∑ α : Fin d, Wkp.value (k + 1) (F_bdry b α) z *
              fderiv ℝ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1)) :=
        Finset.sum_congr rfl fun b _ ↦ hterm_ibp b
    _ = ∫ z in ((H ⊓ W_mid : Opens _) : Set _),
          ∑ b : Fin d,
            (Wkp.value k (f_bdry b) z * (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z +
              ∑ α : Fin d, Wkp.value (k + 1) (F_bdry b α) z *
                fderiv ℝ (φ b : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1)) :=
        (integral_finsetSum Finset.univ fun b _ ↦ hInt_b b).symm
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [Finset.sum_add_distrib]

private lemma neumann_chart_combine_rhs (W_mid : Opens (EuclideanSpace ℝ (Fin d)))
    (f_flat_wkp : SobolevHkVec (modelDomain d true ⊓ W_mid) k)
    (f_bdry : Fin d → Wkp volume (modelDomain d true ⊓ W_mid) 2 k)
    (F_bdry : Fin d → Fin d → Wkp volume (modelDomain d true ⊓ W_mid) 2 (k + 1))
    (φ : Fin d → 𝓓(W_mid, ℝ)) :
    (∫ z in ((modelDomain d true ⊓ W_mid : Opens _) : Set _),
        ∑ a : Fin d, Wkp.value k (f_flat_wkp a) z * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z) +
      (∫ z in ((modelDomain d true ⊓ W_mid : Opens _) : Set _),
        (∑ a : Fin d, Wkp.value k (f_bdry a) z * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z +
          ∑ a : Fin d, ∑ α : Fin d, Wkp.value (k + 1) (F_bdry a α) z *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1))) =
      ∫ z in ((modelDomain d true ⊓ W_mid : Opens _) : Set _),
        (∑ a : Fin d, Wkp.value k (f_flat_wkp a + f_bdry a) z *
            (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z +
          ∑ a : Fin d, ∑ α : Fin d, Wkp.value (k + 1) (F_bdry a α) z *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1)) := by
  let H := modelDomain d true
  have hInt_f : Integrable (fun z ↦ ∑ a : Fin d, Wkp.value k (f_flat_wkp a) z *
      (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z)
      (volume.restrict ((H ⊓ W_mid : Opens _) : Set _)) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      (Lp.memLp (Wkp.value k (f_flat_wkp a))).integrable_mul
        (((φ a).continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
          (φ a).hasCompactSupport).restrict _)
  have hInt_b : Integrable (fun z ↦ ∑ a : Fin d, Wkp.value k (f_bdry a) z *
      (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z)
      (volume.restrict ((H ⊓ W_mid : Opens _) : Set _)) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      (Lp.memLp (Wkp.value k (f_bdry a))).integrable_mul
        (((φ a).continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
          (φ a).hasCompactSupport).restrict _)
  have hInt_F : Integrable (fun z ↦ ∑ a : Fin d, ∑ α : Fin d, Wkp.value (k + 1) (F_bdry a α) z *
      fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1))
      (volume.restrict ((H ⊓ W_mid : Opens _) : Set _)) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun α _ ↦ by
        have hc : Continuous fun z ↦
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) :=
          ((φ a).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
        have hsupp : HasCompactSupport fun z ↦
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) :=
          ((φ a).hasCompactSupport.fderiv ℝ).comp_left
            (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single α 1))
            (by simp)
        exact (Lp.memLp (Wkp.value (k + 1) (F_bdry a α))).integrable_mul
          ((hc.memLp_of_hasCompactSupport (p := 2) (μ := volume) hsupp).restrict _)
  have hInt_bF : Integrable (fun z ↦
      (∑ a : Fin d, Wkp.value k (f_bdry a) z * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z) +
        ∑ a : Fin d, ∑ α : Fin d, Wkp.value (k + 1) (F_bdry a α) z *
          fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1))
      (volume.restrict ((H ⊓ W_mid : Opens _) : Set _)) := hInt_b.add hInt_F
  rw [← integral_add hInt_f hInt_bF]
  refine integral_congr_ae ?_
  have hadd_ae : ∀ a : Fin d,
      (Wkp.value k (f_flat_wkp a + f_bdry a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((H ⊓ W_mid : Opens _) : Set _)]
          fun z ↦ Wkp.value k (f_flat_wkp a) z + Wkp.value k (f_bdry a) z := fun a ↦ by
    have h : Wkp.value k (f_flat_wkp a + f_bdry a) =
        Wkp.value k (f_flat_wkp a) + Wkp.value k (f_bdry a) := by
      rw [← Wkp.valueL_apply, ← Wkp.valueL_apply, ← Wkp.valueL_apply, map_add]
    rw [h]
    exact Lp.coeFn_add (Wkp.value k (f_flat_wkp a)) (Wkp.value k (f_bdry a))
  filter_upwards [ae_all_iff.mpr hadd_ae] with z hadd
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hadd a, add_mul]

private lemma neumann_chart_weak_pde {μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_closed : IsClosed ΓD) (hΓN_sub : ΓN ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcover : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) {r₀ r_b r_sep M L c : ℝ}
    (hr₀ : 0 < r₀) (hrb0 : 0 < r_b) (hrb_r₀ : r_b ≤ r₀) (hrb_sep : r_b ≤ r_sep)
    (hM0 : 0 ≤ M) (hr_sep : ∀ x ∈ ball C.center r_sep, x ∉ ΓD) (h0 : C.profile 0 = 0)
    (hcd : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) C.profile)
    (hbd : ∀ j, j ≤ k + 2 → ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      ‖iteratedFDeriv ℝ j C.profile y'‖ ≤ M)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    (hmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous
          (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)) : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹'
          ((Ω ⊓ chartPreOpen hd0 C hcd.continuous
            (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)) : Opens _) :
            Set _))
    (hpre_H :
      ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _) =
        shearFwd C.profile ⁻¹'
          ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous
            (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)) : Opens _) :
            Set _))
    (hcov_f : Wkp.IsChangeOfVariables k
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2))
      (chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous
        (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)))
      (shearFwd C.profile) L c)
    (hcov_G : Wkp.IsChangeOfVariables (k + 1)
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2))
      (chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous
        (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)))
      (shearFwd C.profile) L c)
    (f : SobolevHkVec Ω k) (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd0 hLip ΓD))
    (u : SobolevH1Vec Ω)
    (hGN : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL hd0 hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL hd0 hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    (hpde : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
        ⟪sobolevHkVecCastLEL (Nat.zero_le k) f,
          sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v)
    (u_flat : SobolevH1Vec
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)))
    (hu_flat : u_flat = pullVecShearW1p hd0 hM0
      (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))) (hbd 1 (by omega))
      (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
      (pullVecAffineL (chartAffineIsometry C) hpre_Ny (restrictVecH1 inf_le_left u)))
    (f_flat_wkp : SobolevHkVec
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)) k)
    (hf_flat : f_flat_wkp = pullVecWkp k hcov_f
      (pullVecAffineWkp k (chartAffineIsometry C)
        (hpre_Ny ▸ mapsTo_preimage (chartAffineIsometry C) _) (restrictVecHk k inf_le_left f)))
    (G_flat_wkp : SobolevHkVec
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2))
      (k + 1))
    (hG_flat : G_flat_wkp = pullVecWkp (k + 1) hcov_G
      (pullVecAffineWkp (k + 1) (chartAffineIsometry C)
        (hpre_Ny ▸ mapsTo_preimage (chartAffineIsometry C) _)
        (restrictVecHk (k + 1) inf_le_left G_N_lift)))
    (f_bdry : Fin d → Wkp volume
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2))
      2 k)
    (F_bdry : Fin d → Fin d → Wkp volume
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2))
      2 (k + 1))
    (hf_bdry : ∀ a : Fin d,
      (Wkp.value k (f_bdry a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict
          ((modelDomain d true ⊓
            ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _)]
          fun z ↦ -(Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2) *
            w1pPartialDerivL ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩
              (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a) z))
    (hF_bdry : ∀ a α : Fin d,
      (Wkp.value (k + 1) (F_bdry a α) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict
          ((modelDomain d true ⊓
            ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _)]
          fun z ↦ if α = ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩ then
            -(Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2) *
              W1p.value (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_flat_wkp a) z)
          else 0)
    (φ : Fin d → 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2), ℝ)) :
    ∫ z in ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd0 μ lam C.profile z a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (u_flat b) z =
      ∫ z in ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _),
        (∑ a : Fin d, Wkp.value k (f_flat_wkp a + f_bdry a) z *
            (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z +
          ∑ a : Fin d, ∑ α : Fin d, Wkp.value (k + 1) (F_bdry a α) z *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1)) := by
  let W_mid := ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)
  have hcd1 : ContDiff ℝ (1 : ℕ) C.profile :=
    hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))
  obtain ⟨v, hv_val_ae, hv_trace, hv_val0, hv_grad0⟩ :=
    neumann_chart_build_test hd0 hLip hΓD_closed C hrb0 hrb_sep hM0 hr_sep h0 hcd hbd hlip φ
  have hv_pull := neumann_chart_test_pull_eq hd0 C hM0 hcd1 (hbd 1 (by omega)) W_mid hpre_Ny hpre_H
    φ (v : SobolevH1Vec Ω) hv_val_ae
  have hLHS := neumann_chart_bilin_flat (μ := μ) (lam := lam) hd0 C hM0 hcd1 (hbd 1 (by omega))
    W_mid hpre_Ny hpre_H u (v : SobolevH1Vec Ω) u_flat hu_flat φ hv_grad0 hv_pull
  have hf_int := neumann_chart_f_integral hd0 C hM0 hcd1 (hbd 1 (by omega)) W_mid hpre_Ny hpre_H
    hcov_f f f_flat_wkp hf_flat (v : SobolevH1Vec Ω) φ hv_val0 hv_pull
  have hGN_int : G_N v =
      ∫ z in ((modelDomain d true ⊓ W_mid : Opens _) : Set _),
        (∑ a : Fin d, Wkp.value k (f_bdry a) z * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z +
          ∑ a : Fin d, ∑ α : Fin d, Wkp.value (k + 1) (F_bdry a α) z *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1)) :=
    (hGN v).trans (neumann_chart_GN_eq hd0 hLip hΓN_sub hcover C hr₀ hrb0 hrb_r₀ hrb_sep hM0 hr_sep
      h0 hcd hbd hlip hmatch hpre_Ny hpre_H hcov_G G_N_lift G_flat_wkp hG_flat f_bdry F_bdry
      hf_bdry hF_bdry (v : SobolevH1Vec Ω) φ hv_trace)
  have hcomb := neumann_chart_combine_rhs W_mid f_flat_wkp f_bdry F_bdry φ
  exact hLHS.symm.trans ((hpde v).trans ((congrArg₂ (· + ·) hf_int hGN_int).trans hcomb))

/-- Neumann-boundary local `H^{k+2}` lift around any point `x₀ ∈ ΓN`. -/
theorem neumann_chart_lame_lift {γ μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    (f : SobolevHkVec Ω k)
    (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec
      (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
      hP.isBoundedLipschitzDomain ΓD))
    (u : SobolevH1Vec Ω)
    (hGN : ∀ v : MixedDirichletH1Vec
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    (hpde : ∀ v : MixedDirichletH1Vec
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD,
      isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
        ⟪sobolevHkVecCastLEL (Nat.zero_le k) f,
          sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ ΓN) :
    ∃ V : Opens (EuclideanSpace ℝ (Fin d)), x₀ ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∃ U : SobolevHkVec (Ω ⊓ V) (k + 2),
        sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U =
          restrictVecH1 (inf_le_left : Ω ⊓ V ≤ Ω) u := by
  have hd : 2 ≤ d := hP.isBoundedCkHolderDomain.two_le_dim
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  have hLip := hP.isBoundedLipschitzDomain
  rcases isBoundedCkHolderDomain_iff.mp hP.isBoundedCkHolderDomain with ⟨_, _, _, r₀, M, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hMpos, _, hcharts⟩
  obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts x₀ (hP.neumann_subset_frontier hx₀)
  have hx₀D : x₀ ∉ ΓD := Set.disjoint_right.mp hP.disjoint hx₀
  obtain ⟨r_sep, hr_sep0, hr_sep⟩ :=
    Metric.isOpen_iff.mp hP.isClosed_dirichlet.isOpen_compl x₀ hx₀D
  let r_b : ℝ := min r₀ r_sep
  have hrb0 : 0 < r_b := lt_min hr₀ hr_sep0
  have hrb_r₀ : r_b ≤ r₀ := min_le_left _ _
  have hrb_sep : r_b ≤ r_sep := min_le_right _ _
  let r_flat : ℝ := r_b / (2 * (1 + M))
  have hr_flat0 : 0 < r_flat := div_pos hrb0 (by positivity)
  have hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖ := fun y' ↦ by
    have hdiff : Differentiable ℝ C.profile :=
      (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))).differentiable one_ne_zero
    have hfd : ∀ x, ‖fderiv ℝ C.profile x‖ ≤ M := fun x ↦ by
      rw [← norm_iteratedFDeriv_one]; exact hbd 1 (by omega) x
    have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff x)
      (fun x _ ↦ hfd x) (mem_univ 0) (mem_univ y')
    simpa [h0, Real.norm_eq_abs] using h1
  let g := chartAffineIsometry C
  let hψ := hcd.continuous
  let H := modelDomain d true
  let W_mid := ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2)
  let V_flat := ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 4)
  let N_y := chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ W_mid
  let N_x := Ω ⊓ chartPreOpen hd0 C hψ W_mid
  let V_x := chartPreOpen hd0 C hψ V_flat
  have hW_sub : (W_mid : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball 0 r_flat :=
    ball_subset_ball (by linarith)
  have hpre_Ny : (N_y : Set _) = g ⁻¹' (N_x : Set _) := by ext y; simp [N_y, N_x, g]
  have hpre_H : ((H ⊓ W_mid : Opens _) : Set _) = shearFwd C.profile ⁻¹' (N_y : Set _) :=
    chart_domain_preimage_eq hd0 C hψ hr₀ hrb0 hrb_r₀ hMpos.le h0 hlip hmatch hW_sub
  have hcov_fwd := isChangeOfVariables_shearFwd hd0 (show 1 ≤ k + 2 by omega) hMpos.le hcd
    (fun i _ hi y' ↦ hbd i hi y') (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
  let u_mid : SobolevH1Vec N_y := pullVecAffineL g hpre_Ny (restrictVecH1 inf_le_left u)
  let u_flat : SobolevH1Vec (H ⊓ W_mid) :=
    pullVecShearW1p hd0 hMpos.le (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega)))
      (hbd 1 (by omega)) (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _) u_mid
  let f_mid_wkp : SobolevHkVec N_y k :=
    pullVecAffineWkp k g (hpre_Ny ▸ mapsTo_preimage g _) (restrictVecHk k inf_le_left f)
  let f_flat_wkp : SobolevHkVec (H ⊓ W_mid) k :=
    pullVecWkp k (hcov_fwd.mono (by omega)) f_mid_wkp
  let G_mid_wkp : SobolevHkVec N_y (k + 1) :=
    pullVecAffineWkp (k + 1) g (hpre_Ny ▸ mapsTo_preimage g _)
      (restrictVecHk (k + 1) inf_le_left G_N_lift)
  let G_flat_wkp : SobolevHkVec (H ⊓ W_mid) (k + 1) :=
    pullVecWkp (k + 1) (hcov_fwd.mono (by omega)) G_mid_wkp
  have hHW_comp : IsCompact (closure ((H ⊓ W_mid : Opens _) : Set _)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2)).of_isClosed_subset
      isClosed_closure ((closure_mono inter_subset_right).trans closure_ball_subset_closedBall)
  obtain ⟨f_bdry, F_bdry, hf_bdry, hF_bdry⟩ :=
    neumann_chart_exists_bdry_rhs hd0 C hcd W_mid hHW_comp G_flat_wkp
  have hsol : IsModelLameWeakSol hd0 true false μ lam C.profile W_mid
      (fun a ↦ f_flat_wkp a + f_bdry a) F_bdry u_flat := by
    refine (isModelLameWeakSol_iff ..).2 ⟨fun h ↦ Bool.noConfusion h, ?_⟩
    rw [modelTestDomain_false]
    intro φ
    exact neumann_chart_weak_pde hd0 hLip hP.isClosed_dirichlet hP.neumann_subset_frontier
      hP.union_eq_frontier C hr₀ hrb0 hrb_r₀ hrb_sep hMpos.le (fun x hx ↦ hr_sep (hcent ▸ hx))
      h0 hcd hbd hlip hmatch hpre_Ny hpre_H (hcov_fwd.mono (by omega)) (hcov_fwd.mono (by omega))
      f G_N_lift G_N u hGN hpde u_flat rfl f_flat_wkp rfl G_flat_wkp rfl f_bdry F_bdry
      hf_bdry hF_bdry φ
  have hVW : closure (V_flat : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W_mid : Set _) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hV_comp : IsCompact (closure (V_flat : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 4)).of_isClosed_subset
      isClosed_closure closure_ball_subset_closedBall
  obtain ⟨U_lift, hU_lift⟩ := lame_model_higher_regularity hd k true false hμ hbulk hcd
    hV_comp hVW (fun a ↦ f_flat_wkp a + f_bdry a) F_bdry u_flat hsol
  have hpre_V : ((H ⊓ V_flat : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat : Opens _) : Set _) :=
    chart_domain_preimage_eq hd0 C hψ hr₀ hrb0 hrb_r₀ hMpos.le h0 hlip hmatch
      ((subset_closure.trans hVW).trans hW_sub)
  have hpre_gV : ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat : Opens _) : Set _) =
      g ⁻¹' ((Ω ⊓ V_x : Opens _) : Set _) := by ext y; simp [V_x, g]
  have hU_lift_eq : sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_lift =
      pullVecShearW1p hd0 hMpos.le (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega)))
        (hbd 1 (by omega)) (hpre_V ▸ mapsTo_preimage (shearFwd C.profile) _)
        (pullVecAffineL g hpre_gV (restrictVecH1 (inf_le_left : Ω ⊓ V_x ≤ Ω) u)) := by
    rw [hU_lift]
    refine PiLp.ext fun a ↦ W1p.ext_value (Lp.ext ?_)
    have hle_VW : H ⊓ V_flat ≤ H ⊓ W_mid := inf_le_inf_left _ (subset_closure.trans hVW)
    have hle_VN : Ω ⊓ V_x ≤ N_x := inf_le_inf_left _ fun x hx ↦ by
      change x ∈ (V_x : Set _) at hx
      change x ∈ (chartPreOpen hd0 C hψ W_mid : Set _)
      simp only [V_x, coe_chartPreOpen, coe_chartMidOpen, mem_preimage] at hx ⊢
      exact (subset_closure.trans hVW) hx
    have hle_VyNy : chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat ≤ N_y :=
      inf_le_inf_left _ fun y hy ↦ by
        change y ∈ (chartMidOpen hd0 C hψ V_flat : Set _) at hy
        change y ∈ (chartMidOpen hd0 C hψ W_mid : Set _)
        simp only [coe_chartMidOpen, mem_preimage] at hy ⊢
        exact (subset_closure.trans hVW) hy
    have hmp_sV : MeasurePreserving (shearFwd C.profile)
        (volume.restrict ((H ⊓ V_flat : Opens _) : Set _))
        (volume.restrict ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat : Opens _) :
          Set _)) := by
      have h1 := (measurePreserving_shearFwd hd0 hψ).restrict_preimage
        (chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat).isOpen.measurableSet
      rwa [← hpre_V] at h1
    have hmp_gV : MeasurePreserving g
        (volume.restrict ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat : Opens _) : Set _))
        (volume.restrict ((Ω ⊓ V_x : Opens _) : Set _)) := by
      have h1 := g.measurePreserving.restrict_preimage (Ω ⊓ V_x).isOpen.measurableSet
      rwa [← hpre_gV] at h1
    rw [pullVecShearW1p_apply]
    filter_upwards [W1p.value_restrictL_ae hle_VW (u_flat a),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle_VW)
        (W1p.value_compL_ae (shearFwd C.profile) (by simp) _ _ _ _ _ _ (u_mid a)),
      W1p.value_compL_ae (shearFwd C.profile) (by simp) _ _ _ _ _ _
        (pullVecAffineL g hpre_gV (restrictVecH1 (inf_le_left : Ω ⊓ V_x ≤ Ω) u) a),
      hmp_sV.quasiMeasurePreserving.ae (pullVecAffineL_value_ae g hpre_gV
        (restrictVecH1 (inf_le_left : Ω ⊓ V_x ≤ Ω) u) a),
      hmp_sV.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr hle_VyNy)
        (pullVecAffineL_value_ae g hpre_Ny (restrictVecH1 inf_le_left u) a)),
      ae_all_iff.mpr fun b ↦ hmp_sV.quasiMeasurePreserving.ae (hmp_gV.quasiMeasurePreserving.ae
        (W1p.value_restrictL_ae (inf_le_left : Ω ⊓ V_x ≤ Ω) (u b))),
      ae_all_iff.mpr fun b ↦ hmp_sV.quasiMeasurePreserving.ae (hmp_gV.quasiMeasurePreserving.ae
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle_VN)
          (W1p.value_restrictL_ae (inf_le_left : N_x ≤ Ω) (u b))))]
      with z h1 h2 h3 h4 h5 h6 h7
    rw [h1, pullVecShearW1p_apply, h2, h3, h4, h5]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [restrictVecH1_apply] at h6 h7 ⊢
    rw [h6 b, h7 b]
  obtain ⟨U_x, hU_x⟩ := chart_lame_back_lift hd0 (show 1 ≤ k + 2 by omega) C hMpos.le hcd
    (fun j _ hj y' ↦ hbd j hj y') hpre_V u U_lift hU_lift_eq
  exact ⟨V_x, hcent ▸ center_mem_chartPreOpen hd0 C hψ h0 (mem_ball_self (by linarith)),
    U_x, hU_x⟩

end NeumannLocalLift

end TauCeti.PDE
