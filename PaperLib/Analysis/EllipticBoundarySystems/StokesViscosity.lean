/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesLocal
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Chart-Localized Sheared Viscosity Commutator

This module establishes the sheared cutoff gradient smoothness helpers and the exact sheared
viscosity cutoff commutator `exists_sheared_viscosity_commutator` on a localized `C^{k+2}`
boundary chart `(g_chart, ψ_loc)` with nested cutoffs `η₁ ≺ η₂`.
-/

open MeasureTheory Set Filter Topology TopologicalSpace TauCeti BigOperators NNReal ENorm
open scoped ContDiff InnerProductSpace Gradient NNReal ENNReal

namespace TauCeti.PDE

public section

/-! ### Section 1: Sheared cutoff helpers and viscosity commutator -/

section ShearedViscosity

variable {d : ℕ}

/-- Adjoint identity for `shearGrad` inside an `ℝ`-inner product:
`⟪shearGrad v g, S⟫ = ⟪g, (S.fst - ⟪v, S.snd⟫, S.snd)⟫`. -/
theorem inner_shearGrad_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (g S : WithLp 2 (ℝ × E)) :
    ⟪shearGrad v g, S⟫_ℝ =
      ⟪g, WithLp.toLp 2 (S.fst - ⟪v, S.snd⟫_ℝ, S.snd)⟫_ℝ := by
  simp only [WithLp.prod_inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  change S.fst * (shearGrad v g).fst + ⟪(shearGrad v g).snd, S.snd⟫_ℝ =
    (S.fst - ⟪v, S.snd⟫_ℝ) * g.fst + ⟪g.snd, S.snd⟫_ℝ
  rw [fst_shearGrad, snd_shearGrad, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  ring

theorem shearDiv_eq_shearGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : E) (g₀ : WithLp 2 (ℝ × E)) (g' : ι → WithLp 2 (ℝ × E)) :
    shearDiv b v g₀ g' =
      (shearGrad v g₀).fst + ∑ i : ι, ⟪(shearGrad v (g' i)).snd, b i⟫_ℝ := by
  rw [shearDiv_def, fst_shearGrad]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [snd_shearGrad, inner_sub_left, inner_smul_left, RCLike.conj_to_real]

theorem rotCompL_sobolevH1VecValueL {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (α : Option (Fin (d - 1))) (v : SobolevH1Vec Ω) :
    rotCompL g α (sobolevH1VecValueL v) = W1p.value (rotCompL g α v) := by
  have hval : sobolevH1VecValueL v =
      WithLp.toLp 2 fun i => W1p.value (mu := volume) (Omega := Ω) (p := 2) (v i) :=
    PiLp.ext fun i => sobolevH1VecValueL_apply v i
  exact (congrArg (rotCompL g α) hval).trans
    (rotCompL_piLpMap g (W1p.value (mu := volume) (Omega := Ω) (p := 2)) α v).symm

theorem rotCompL_sobolevHkVecCastLEL_one {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (j : ℕ) (α : Option (Fin (d - 1))) (U : SobolevHkVec Ω (j + 1)) :
    Wkp.firstOrder j (rotCompL g α U) =
      rotCompL g α (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U) := by
  have h1 : sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U =
      WithLp.toLp 2 fun i => Wkp.firstOrderL j (U i) :=
    PiLp.ext fun i => by
      rw [sobolevHkVecCastLEL_apply]
      exact wkpCastLEL_one_eq_firstOrderL j (U i)
  exact (Wkp.firstOrderL_apply j _).symm.trans
    ((rotCompL_piLpMap g (Wkp.firstOrderL j) α U).trans (congrArg (rotCompL g α) h1.symm))

/-- Finite sums of globally bounded `C^m` functions are globally bounded `C^m`. -/
theorem isBoundedContDiff_finset_sum {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (s : Finset ι) (f : ι → F → ℝ)
    (hf : ∀ i ∈ s, IsBoundedContDiff m (f i)) :
    IsBoundedContDiff m (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using IsBoundedContDiff.const (F := F) m 0
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Smoothness and boundedness of the sheared cutoff gradient vector
`S z = shearGrad (∇ ψ_loc z.snd) (∇ η_fl z)` and its adjoint vector
`T z = (S.fst - ⟪∇ ψ_loc, S.snd⟫, S.snd)` in the canonical half-space basis. -/
theorem isBoundedContDiff_shearCutCoeff {k : ℕ}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
      (fun y => _root_.gradient ψ_loc y))
    {η₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
    let e := halfSpaceBasis b
    let η_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
      fun z => η₁ (g_chart.symm ((graphFlattening ψ_loc hψ_cd.continuous).symm z))
    let S : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
      fun z => shearGrad (_root_.gradient ψ_loc z.snd) (_root_.gradient η_fl z)
    let T : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
      fun z => WithLp.toLp 2 ((S z).fst - ⟪_root_.gradient ψ_loc z.snd, (S z).snd⟫_ℝ, (S z).snd)
    (∀ α : Option (Fin (d - 1)), IsBoundedContDiff (k + 1) (fun z => ⟪e α, S z⟫_ℝ)) ∧
    (∀ α : Option (Fin (d - 1)), IsBoundedContDiff (k + 1) (fun z => ⟪e α, T z⟫_ℝ)) := by
  intro b e η_fl S T
  have hcut := isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp
  have hη_fl : IsBoundedContDiff (k + 2) η_fl := hcut.1
  have hgrad_coord : ∀ (v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) z,
      ⟪v, _root_.gradient η_fl z⟫_ℝ = fderiv ℝ η_fl z v := fun v z => by
    rw [real_inner_comm, inner_gradient_left]
  have hS : ∀ α : Option (Fin (d - 1)), IsBoundedContDiff (k + 1) (fun z => ⟪e α, S z⟫_ℝ) := by
    intro α
    cases α with
    | none =>
      have heq : (fun z => ⟪e none, S z⟫_ℝ) = fun z => fderiv ℝ η_fl z (e none) := by
        funext z
        rw [← hgrad_coord (e none) z]
        simp only [e, S, halfSpaceBasis_none, WithLp.prod_inner_apply, inner_zero_left, add_zero]
        change ⟪(1 : ℝ), (shearGrad (_root_.gradient ψ_loc z.snd) (_root_.gradient η_fl z)).fst⟫_ℝ =
          ⟪(1 : ℝ), (_root_.gradient η_fl z).fst⟫_ℝ
        rw [fst_shearGrad]
      rw [heq]
      exact hη_fl.deriv (e none)
    | some i =>
      have heq : (fun z => ⟪e (some i), S z⟫_ℝ) =
          fun z => fderiv ℝ η_fl z (e (some i)) -
            fderiv ℝ η_fl z (e none) * ⟪_root_.gradient ψ_loc z.snd, b i⟫_ℝ := by
        funext z
        have h0 : (_root_.gradient η_fl z).fst = fderiv ℝ η_fl z (e none) := by
          calc (_root_.gradient η_fl z).fst
              = ⟪e none, _root_.gradient η_fl z⟫_ℝ := by
                simp only [e, halfSpaceBasis_none, WithLp.prod_inner_apply, inner_zero_left,
                  add_zero, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_one]
                rfl
            _ = fderiv ℝ η_fl z (e none) := hgrad_coord (e none) z
        have hi : ⟪b i, (_root_.gradient η_fl z).snd⟫_ℝ = fderiv ℝ η_fl z (e (some i)) := by
          calc ⟪b i, (_root_.gradient η_fl z).snd⟫_ℝ
              = ⟪e (some i), _root_.gradient η_fl z⟫_ℝ := by
                simp only [e, halfSpaceBasis_some, WithLp.prod_inner_apply, inner_zero_left,
                  zero_add]
                rfl
            _ = fderiv ℝ η_fl z (e (some i)) := hgrad_coord (e (some i)) z
        have h1 : ⟪e (some i), S z⟫_ℝ = ⟪b i, (S z).snd⟫_ℝ := by
          simp [e, WithLp.prod_inner_apply]
        rw [h1, show (S z).snd = (_root_.gradient η_fl z).snd -
          (_root_.gradient η_fl z).fst • _root_.gradient ψ_loc z.snd from snd_shearGrad _ _,
          inner_sub_right, inner_smul_right, h0, hi, real_inner_comm (b i)]
      rw [heq]
      exact (hη_fl.deriv (e (some i))).sub
        ((hη_fl.deriv (e none)).mul (hψ_grad.coord_comp_snd i))
  refine ⟨hS, fun α => ?_⟩
  cases α with
  | none =>
    have heq : (fun z => ⟪e none, T z⟫_ℝ) =
        fun z => ⟪e none, S z⟫_ℝ -
          ∑ i : Fin (d - 1), ⟪_root_.gradient ψ_loc z.snd, b i⟫_ℝ * ⟪e (some i), S z⟫_ℝ := by
      funext z
      have h0 : ⟪e none, T z⟫_ℝ = (S z).fst - ⟪_root_.gradient ψ_loc z.snd, (S z).snd⟫_ℝ := by
        simp [e, T, WithLp.prod_inner_apply]
      have hS0 : ⟪e none, S z⟫_ℝ = (S z).fst := by
        simp [e, WithLp.prod_inner_apply]
      rw [h0, hS0, ← b.sum_inner_mul_inner]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hSi : ⟪e (some i), S z⟫_ℝ = ⟪b i, (S z).snd⟫_ℝ := by
        simp [e, WithLp.prod_inner_apply]
      rw [hSi, real_inner_comm (b i)]
    rw [heq]
    exact (hS none).sub (isBoundedContDiff_finset_sum Finset.univ _ fun i _ =>
      (hψ_grad.coord_comp_snd i).mul (hS (some i)))
  | some i =>
    have heq : (fun z => ⟪e (some i), T z⟫_ℝ) = fun z => ⟪e (some i), S z⟫_ℝ := by
      funext z
      simp [e, T, WithLp.prod_inner_apply]
    rw [heq]
    exact hS (some i)

theorem coe_chartEpigraph_eq_preimage'
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hcont : Continuous ψ_loc) :
    (chartEpigraph g_chart hcont : Set (EuclideanSpace ℝ (Fin d))) =
      g_chart ⁻¹' (normalEpigraph ⟨ψ_loc, hcont⟩ :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
  Set.ext fun x => by simp [mem_chartEpigraph, mem_normalEpigraph]

theorem coe_normalEpigraph_eq_preimage'
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hcont : Continuous ψ_loc) :
    (normalEpigraph ⟨ψ_loc, hcont⟩ :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      g_chart.symm ⁻¹' (chartEpigraph g_chart hcont : Set (EuclideanSpace ℝ (Fin d))) := by
  ext y
  simp [mem_chartEpigraph, mem_normalEpigraph]

theorem mem_omega_of_mem_chartEpigraph_tsupport
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη_supp : tsupport η ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hxU : x ∈ (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _))
    (hxη : x ∈ tsupport η) : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hcyl : g_chart x ∈ normalCylinder a_c δ := hη_supp hxη
  have hiff := hchart.mem_iff hcyl
  have hepi : ψ_loc (g_chart x).snd < (g_chart x).fst := by
    simpa [mem_chartEpigraph] using hxU
  simpa [g_chart.symm_apply_apply] using hiff.2 hepi

theorem setIntegral_omega_eq_halfSpace_of_chart
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_zero : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      x ∉ (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _) → F x = 0) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F x =
      ∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        (Ω : Set _).indicator F
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)) := by
  let U_chart := chartEpigraph g_chart hchart.lipschitzWith.continuous
  let epi := normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩
  have h1 : ∫ x in (Ω : Set _), F x =
      ∫ x in (U_chart : Set _), (Ω : Set _).indicator F x := by
    have ha : ∫ x in (Ω : Set _), F x =
        ∫ x in (Ω : Set _), (U_chart : Set _).indicator F x := by
      refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hF_zero] with x hx hxΩ
      by_cases hxU : x ∈ (U_chart : Set _)
      · rw [indicator_of_mem hxU]
      · rw [indicator_of_notMem hxU, hx hxΩ hxU]
    rw [ha, ← integral_indicator Ω.isOpen.measurableSet,
      ← integral_indicator U_chart.isOpen.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [indicator_indicator, indicator_indicator, Set.inter_comm]
  rw [h1]
  have hmp_fl := measurePreserving_graphFlattening_symm_halfSpace hchart.lipschitzWith.continuous
  have hmp_g : MeasurePreserving g_chart.symm (volume.restrict (epi : Set _))
      (volume.restrict (U_chart : Set _)) :=
    (coe_normalEpigraph_eq_preimage' hchart.lipschitzWith.continuous) ▸
      g_chart.symm.measurePreserving.restrict_preimage U_chart.isOpen.measurableSet
  have hmp := hmp_g.comp hmp_fl
  let Φ_homeo := (graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm.trans
    g_chart.symm.toHomeomorph
  exact (hmp.integral_comp Φ_homeo.measurableEmbedding ((Ω : Set _).indicator F)).symm

theorem chartForwardLocalizeL_eq_w1pBoundedSMulL
    {k j : ℕ} (_hjk : j ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁)
    (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    {η₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {W₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hη₁_sub_W₁ : tsupport η₁ ⊆ W₁) (hη₂_one : ∀ x ∈ W₁, η₂ x = 1)
    (u : Wkp volume Ω 2 (j + 1))
    (u_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (hu_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value (j + 1) u_fl z =
        (Ω : Set _).indicator (fun x => η₂ x * Wkp.value (j + 1) u x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))) :
    let η_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
      fun z => η₁ (g_chart.symm ((graphFlattening ψ_loc hψ_cd.continuous).symm z))
    let hη_fl : IsBoundedContDiff 1 η_fl :=
      ((isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp).1).of_le (by omega)
    chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp (Wkp.firstOrder j u) =
      w1pBoundedSMulL (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0)
        hη_fl (Wkp.firstOrder j u_fl) := by
  intro η_fl hη_fl
  refine W1p.ext_value (Lp.ext ?_)
  have hv1 := value_chartForwardLocalizeL_ae hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
    (Wkp.firstOrder j u)
  have hv2 := value_w1pBoundedSMulL_ae
    (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) hη_fl (Wkp.firstOrder j u_fl)
  filter_upwards [hv1, hv2, hu_fl_ae] with z hz1 hz2 hz3
  rw [hz1, hz2, Wkp.value_firstOrder, Wkp.value_firstOrder, hz3]
  let x := g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)
  by_cases hxΩ : x ∈ (Ω : Set _)
  · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
    by_cases hxt : x ∈ tsupport η₁
    · rw [hη₂_one x (hη₁_sub_W₁ hxt), one_mul]
    · have h0 : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hxt
      change η₁ x * Wkp.value (j + 1) u x = η₁ x * (η₂ x * Wkp.value (j + 1) u x)
      rw [h0, zero_mul, zero_mul]
  · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, mul_zero]

theorem memLp_shearGrad_w1p {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ E}
    {a : E → E} (ha : IsBoundedContDiffVec b 1 a)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    MemLp (fun z => shearGrad (a z.snd) (W1p.gradient w z)) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
  obtain ⟨M, hM0, hM⟩ := ha.bounded
  have ha_cont : Continuous (fun z : WithLp 2 (ℝ × E) => a z.snd) :=
    ha.continuous.comp (WithLp.sndL 2 ℝ ℝ E).continuous
  have hmeas : AEStronglyMeasurable (fun z => shearGrad (a z.snd) (W1p.gradient w z))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
    have hfst : AEStronglyMeasurable (fun z => (W1p.gradient w z).fst)
        (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) :=
      (WithLp.fstL 2 ℝ ℝ E).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    have hsnd : AEStronglyMeasurable (fun z => (W1p.gradient w z).snd)
        (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) :=
      (WithLp.sndL 2 ℝ ℝ E).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    have hpair : AEStronglyMeasurable
        (fun z => ((W1p.gradient w z).fst,
          (W1p.gradient w z).snd - (W1p.gradient w z).fst • a z.snd))
        (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) :=
      hfst.prodMk (hsnd.sub (hfst.smul ha_cont.aestronglyMeasurable))
    have hfun : (fun z => shearGrad (a z.snd) (W1p.gradient w z)) =
        fun z => (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm
          ((W1p.gradient w z).fst,
            (W1p.gradient w z).snd - (W1p.gradient w z).fst • a z.snd) := by
      funext z
      exact WithLp.ofLp_injective 2 (Prod.ext (fst_shearGrad _ _) (snd_shearGrad _ _))
    rw [hfun]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp_aestronglyMeasurable
      hpair
  refine MemLp.of_le ((Lp.memLp (W1p.gradient w)).norm.const_mul (1 + M)) hmeas ?_
  filter_upwards with z
  have hle := norm_shearGrad_le (a z.snd) (W1p.gradient w z)
  have h1 : 1 + ‖a z.snd‖ ≤ 1 + M := by linarith [hM z.snd]
  have h2 : (1 + ‖a z.snd‖) * ‖W1p.gradient w z‖ ≤ (1 + M) * ‖W1p.gradient w z‖ :=
    mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hnn : 0 ≤ (1 + M) * ‖W1p.gradient w z‖ := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hle.trans h2

/-- Inner product with a fixed vector preserves `MemLp`. -/
theorem memLp_inner_const_left {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : ℝ≥0∞}
    (v : F) {f : α → F} (hf : MemLp f p μ) :
    MemLp (fun z => ⟪v, f z⟫_ℝ) p μ := by
  refine MemLp.of_le (hf.norm.const_mul ‖v‖)
    (aestronglyMeasurable_const.inner hf.aestronglyMeasurable) ?_
  filter_upwards with z
  have hnn : 0 ≤ ‖v‖ * ‖f z‖ := mul_nonneg (norm_nonneg v) (norm_nonneg (f z))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using abs_real_inner_le_norm v (f z)

private theorem firstOrder_eq_chartForwardLocalizeL {j : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₂ : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₂_cd : ContDiff ℝ ∞ η₂)
    (hM₂ : 0 ≤ M₂) (hη₂_bd : ∀ x, |η₂ x| ≤ M₂)
    (hη₂_grad : ∀ x, ‖∇ η₂ x‖ ≤ M₂)
    (hη₂_supp : tsupport η₂ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (u : Wkp volume Ω 2 (j + 1))
    (u_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (hu_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value (j + 1) u_fl z =
        (Ω : Set _).indicator (fun x => η₂ x * Wkp.value (j + 1) u x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))) :
    Wkp.firstOrder j u_fl =
      chartForwardLocalizeL hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_supp
        (Wkp.firstOrder j u) := by
  refine W1p.ext_value (Lp.ext ?_)
  have hv2 := value_chartForwardLocalizeL_ae hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad
    hη₂_supp (Wkp.firstOrder j u)
  filter_upwards [hu_fl_ae, hv2] with z h1 h2
  rw [Wkp.value_firstOrder, h1, h2, Wkp.value_firstOrder]

private theorem sheared_viscosity_omega_eq {k j : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ M₂ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁)
    (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₂_cd : ContDiff ℝ ∞ η₂)
    (hM₂ : 0 ≤ M₂) (hη₂_bd : ∀ x, |η₂ x| ≤ M₂)
    (hη₂_grad : ∀ x, ‖∇ η₂ x‖ ≤ M₂)
    (hη₂_supp : tsupport η₂ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    {W₁ : Set (EuclideanSpace ℝ (Fin d))} (hW₁_open : IsOpen W₁)
    (hη₁_sub_W₁ : tsupport η₁ ⊆ W₁) (hη₂_one : ∀ x ∈ W₁, η₂ x = 1)
    (u : Wkp volume Ω 2 (j + 1))
    (u_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (hu_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value (j + 1) u_fl z =
        (Ω : Set _).indicator (fun x => η₂ x * Wkp.value (j + 1) u x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)))
    (w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let fl := graphFlattening ψ_loc hψ_cd.continuous
    let η_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
      fun z => η₁ (g_chart.symm (fl.symm z))
    let S : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
      fun z => shearGrad (_root_.gradient ψ_loc z.snd) (_root_.gradient η_fl z)
    ⟪W1p.gradient (Wkp.firstOrder j u),
      W1p.gradient (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w)⟫_ℝ =
      ∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        ⟪shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient (Wkp.firstOrder j u_fl) z),
         η_fl z • shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z) +
           W1p.value w z • S z⟫_ℝ := by
  intro fl η_fl S
  have hcut := isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp
  have hu_fl₁_eq := firstOrder_eq_chartForwardLocalizeL hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad
    hη₂_supp u u_fl hu_fl_ae
  refine (L2.inner_def _ _).trans ?_
  have h_iso : ∫ x in (Ω : Set _),
        ⟪W1p.gradient (Wkp.firstOrder j u) x,
         W1p.gradient (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w) x⟫_ℝ =
      ∫ x in (Ω : Set _),
        ⟪g_chart.linearIsometryEquiv (W1p.gradient (Wkp.firstOrder j u) x),
         g_chart.linearIsometryEquiv
           (W1p.gradient (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
             hη₁_supp w) x)⟫_ℝ :=
    setIntegral_congr_ae Ω.isOpen.measurableSet
      (Filter.Eventually.of_forall fun x _ => (g_chart.linearIsometryEquiv.inner_map_map _ _).symm)
  refine h_iso.trans ?_
  have hgv_ae := gradient_chartPullbackTestL_ae hψ_cd hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
    hη₁_supp w
  have hF_zero : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      x ∉ (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _) →
        ⟪g_chart.linearIsometryEquiv (W1p.gradient (Wkp.firstOrder j u) x),
         g_chart.linearIsometryEquiv
           (W1p.gradient (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
             hη₁_supp w) x)⟫_ℝ = 0 := by
    filter_upwards [hgv_ae] with x hx hxU
    exact (congrArg _ (hx.trans (indicator_of_notMem hxU _))).trans (inner_zero_right _)
  refine (setIntegral_omega_eq_halfSpace_of_chart hchart hF_zero).trans ?_
  have hmp_fl := measurePreserving_graphFlattening_symm_halfSpace hchart.lipschitzWith.continuous
  have hmp_g : MeasurePreserving g_chart.symm
      (volume.restrict (normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩ : Set _))
      (volume.restrict (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _)) :=
    (coe_normalEpigraph_eq_preimage' hchart.lipschitzWith.continuous) ▸
      g_chart.symm.measurePreserving.restrict_preimage
        (chartEpigraph g_chart hchart.lipschitzWith.continuous).isOpen.measurableSet
  have hgv_pull := (hmp_g.comp hmp_fl).quasiMeasurePreserving.ae
    (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hgv_ae))
  have hgu_on := gradient_chartForwardLocalizeL_on_ae hψ_cd hchart η₂ hη₂_cd hM₂ hη₂_bd
    hη₂_grad hη₂_supp hW₁_open hη₂_one (Wkp.firstOrder j u)
  refine integral_congr_ae ?_
  filter_upwards [hgv_pull, hgu_on,
    ae_restrict_mem (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0).isOpen.measurableSet]
    with z hgv hgu hzH
  let x := g_chart.symm (fl.symm z)
  have hxU : x ∈ (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _) := by
    dsimp only [x, fl]
    rw [coe_chartEpigraph_eq_preimage' hchart.lipschitzWith.continuous, Set.mem_preimage,
      g_chart.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
    simp only [ContinuousMap.coe_mk]
    have hzH' : 0 < z.fst := by simpa [mem_normalHalfSpace] using hzH
    change ψ_loc z.snd < z.fst + ψ_loc z.snd
    linarith only [hzH']
  by_cases hxW : x ∈ W₁
  · have hxη₂ : x ∈ tsupport η₂ :=
      subset_tsupport η₂ (by rw [Function.mem_support, hη₂_one x hxW]; exact one_ne_zero)
    have hxΩ : x ∈ (Ω : Set _) :=
      mem_omega_of_mem_chartEpigraph_tsupport hchart hη₂_supp hxU hxη₂
    have hgv' := hgv hxΩ
    dsimp only [Function.comp_apply] at hgv'
    have hfl_inv : graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x) = z := by
      dsimp only [x, fl]
      rw [g_chart.apply_symm_apply]
      exact Homeomorph.apply_symm_apply _ z
    have hgu' := (hgu hxW).2
    rw [← hu_fl₁_eq] at hgu'
    refine (indicator_of_mem hxΩ _).trans ?_
    refine congrArg₂ (inner ℝ) hgu'.symm ?_
    refine hgv'.trans ((indicator_of_mem hxU _).trans ?_)
    exact congrArg₂ (· + ·)
      (congrArg (fun p => η₁ x • shearGrad (_root_.gradient ψ_loc p.snd) (W1p.gradient w p))
        hfl_inv)
      (congrArg₂ (· • ·) (congrArg (W1p.value w) hfl_inv) (hcut.2 z))
  · have hxt : x ∉ tsupport η₁ := fun hm => hxW (hη₁_sub_W₁ hm)
    have hη₁_0 : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hxt
    have hgrad_η₁_0 : ∇ η₁ x = 0 := by
      have hnhds : η₁ =ᶠ[𝓝 x] Function.const _ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.1 hxt
      rw [hnhds.gradient_eq, gradient_const]
    have hS0 : S z = 0 := by
      have h := (hcut.2 z).symm
      change S z = g_chart.linearIsometryEquiv (∇ η₁ x) at h
      rw [h, hgrad_η₁_0, map_zero]
    have hRHS0 : ⟪shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient (Wkp.firstOrder j u_fl) z),
        η_fl z • shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z) +
          W1p.value w z • S z⟫_ℝ = 0 := by
      have h0 : η_fl z • shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z) +
          W1p.value w z • S z = 0 := by
        change η₁ x • _ + _ = 0
        rw [hη₁_0, hS0, zero_smul, smul_zero, add_zero]
      exact (congrArg _ h0).trans (inner_zero_right _)
    refine Eq.trans ?_ hRHS0.symm
    by_cases hxΩ : x ∈ (Ω : Set _)
    · refine (indicator_of_mem hxΩ _).trans ?_
      have hgv' := hgv hxΩ
      dsimp only [Function.comp_apply] at hgv'
      have hgv0 : g_chart.linearIsometryEquiv
          (W1p.gradient (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w) x) =
          0 := by
        refine hgv'.trans ((indicator_of_mem hxU _).trans ?_)
        rw [hη₁_0, hgrad_η₁_0, zero_smul, map_zero, smul_zero, add_zero]
      exact (congrArg _ hgv0).trans (inner_zero_right _)
    · exact indicator_of_notMem hxΩ _

private theorem sheared_viscosity_diff_term1
    {ψ_grad : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1))}
    {S T : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    (hT_eq : ∀ z, T z = WithLp.toLp 2 ((S z).fst - ⟪ψ_grad z.snd, (S z).snd⟫_ℝ, (S z).snd))
    (hT_bd : ∀ α : Option (Fin (d - 1)),
      IsBoundedContDiff 0
        (fun z => ⟪halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) α, T z⟫_ℝ))
    (u_fl₁ w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let e := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    ∫ z in (H : Set _),
        W1p.value u_fl₁ z * ⟪S z, shearGrad (ψ_grad z.snd) (W1p.gradient w z)⟫_ℝ =
      ∑ α : Option (Fin (d - 1)),
        ∫ z in (H : Set _),
          (⟪e α, T z⟫_ℝ * W1p.value u_fl₁ z) * ⟪e α, W1p.gradient w z⟫_ℝ := by
  intro e H
  have hint : ∀ α : Option (Fin (d - 1)), Integrable (fun z =>
      (⟪e α, T z⟫_ℝ * W1p.value u_fl₁ z) * ⟪e α, W1p.gradient w z⟫_ℝ)
      (volume.restrict (H : Set _)) := fun α => by
    obtain ⟨MT, hMT⟩ := (hT_bd α).bounded
    have hMT0 : 0 ≤ MT := le_trans (abs_nonneg _) (hMT 0)
    have h1 : MemLp (fun z => ⟪e α, T z⟫_ℝ * W1p.value u_fl₁ z) 2
        (volume.restrict (H : Set _)) := by
      refine MemLp.of_le ((Lp.memLp (W1p.value u_fl₁)).const_mul MT)
        ((hT_bd α).continuous.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (W1p.value u_fl₁))) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hMT0]
      exact mul_le_mul_of_nonneg_right (hMT z) (abs_nonneg _)
    have h2 := memLp_inner_const_left (e α) (Lp.memLp (W1p.gradient w))
    simpa only [Pi.mul_def] using h1.integrable_mul h2
  have hpt : ∀ z, W1p.value u_fl₁ z * ⟪S z, shearGrad (ψ_grad z.snd) (W1p.gradient w z)⟫_ℝ =
      ∑ α : Option (Fin (d - 1)),
        (⟪e α, T z⟫_ℝ * W1p.value u_fl₁ z) * ⟪e α, W1p.gradient w z⟫_ℝ := fun z => by
    rw [real_inner_comm _ (S z), inner_shearGrad_right, ← hT_eq z, ← e.sum_inner_mul_inner,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [real_inner_comm (W1p.gradient w z) (e α)]
    ring
  exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
    (integral_finsetSum Finset.univ fun α _ => hint α)

private theorem sheared_viscosity_diff_term2
    {ψ_grad : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1))}
    {S T : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    (hT_eq : ∀ z, T z = WithLp.toLp 2 ((S z).fst - ⟪ψ_grad z.snd, (S z).snd⟫_ℝ, (S z).snd))
    (hT_bd : ∀ α : Option (Fin (d - 1)),
      IsBoundedContDiff 0
        (fun z => ⟪halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) α, T z⟫_ℝ))
    (u_fl₁ w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let e := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    ∫ z in (H : Set _),
        W1p.value w z * ⟪shearGrad (ψ_grad z.snd) (W1p.gradient u_fl₁ z), S z⟫_ℝ =
      ∑ α : Option (Fin (d - 1)),
        ∫ z in (H : Set _),
          (⟪e α, T z⟫_ℝ * ⟪e α, W1p.gradient u_fl₁ z⟫_ℝ) * W1p.value w z := by
  intro e H
  have hint : ∀ α : Option (Fin (d - 1)), Integrable (fun z =>
      (⟪e α, T z⟫_ℝ * ⟪e α, W1p.gradient u_fl₁ z⟫_ℝ) * W1p.value w z)
      (volume.restrict (H : Set _)) := fun α => by
    obtain ⟨MT, hMT⟩ := (hT_bd α).bounded
    have hMT0 : 0 ≤ MT := le_trans (abs_nonneg _) (hMT 0)
    have h2 := memLp_inner_const_left (e α) (Lp.memLp (W1p.gradient u_fl₁))
    have h1 : MemLp (fun z => ⟪e α, T z⟫_ℝ * ⟪e α, W1p.gradient u_fl₁ z⟫_ℝ) 2
        (volume.restrict (H : Set _)) := by
      refine MemLp.of_le (h2.const_mul MT)
        ((hT_bd α).continuous.aestronglyMeasurable.mul h2.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hMT0]
      exact mul_le_mul_of_nonneg_right (hMT z) (abs_nonneg _)
    simpa only [Pi.mul_def] using h1.integrable_mul (Lp.memLp (W1p.value w))
  have hpt : ∀ z, W1p.value w z * ⟪shearGrad (ψ_grad z.snd) (W1p.gradient u_fl₁ z), S z⟫_ℝ =
      ∑ α : Option (Fin (d - 1)),
        (⟪e α, T z⟫_ℝ * ⟪e α, W1p.gradient u_fl₁ z⟫_ℝ) * W1p.value w z := fun z => by
    rw [inner_shearGrad_right, ← hT_eq z, ← e.sum_inner_mul_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [real_inner_comm (W1p.gradient u_fl₁ z) (e α)]
    ring
  exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
    (integral_finsetSum Finset.univ fun α _ => hint α)

private theorem integrable_shearGrad_S_terms
    {ψ_grad : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1))}
    (hψ_grad1 : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) 1 ψ_grad)
    {η_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hη_fl1 : IsBoundedContDiff 1 η_fl)
    {S : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    (hS_bd0 : ∀ α : Option (Fin (d - 1)),
      IsBoundedContDiff 0
        (fun z => ⟪halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) α, S z⟫_ℝ))
    (u_fl₁ w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    Integrable (fun z =>
        η_fl z * ⟪shearGrad (ψ_grad z.snd) (W1p.gradient u_fl₁ z),
          shearGrad (ψ_grad z.snd) (W1p.gradient w z)⟫_ℝ)
        (volume.restrict (H : Set _)) ∧
      Integrable (fun z =>
        W1p.value u_fl₁ z * ⟪S z, shearGrad (ψ_grad z.snd) (W1p.gradient w z)⟫_ℝ)
        (volume.restrict (H : Set _)) ∧
      Integrable (fun z =>
        W1p.value w z * ⟪shearGrad (ψ_grad z.snd) (W1p.gradient u_fl₁ z), S z⟫_ℝ)
        (volume.restrict (H : Set _)) := by
  intro H
  let e := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
  have hmem_gu := memLp_shearGrad_w1p hψ_grad1 u_fl₁
  have hmem_gw := memLp_shearGrad_w1p hψ_grad1 w
  obtain ⟨M_ηfl, hM_ηfl⟩ := hη_fl1.bounded
  have hM_ηfl0 : 0 ≤ M_ηfl := le_trans (abs_nonneg _) (hM_ηfl 0)
  have hmem_S : ∀ α : Option (Fin (d - 1)), ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |⟪e α, S z⟫_ℝ| ≤ M := fun α => by
    obtain ⟨M, hM⟩ := (hS_bd0 α).bounded
    exact ⟨max M 0, le_max_right _ _, fun z => (hM z).trans (le_max_left _ _)⟩
  choose M_S hM_S0 hM_S using hmem_S
  have hS_bd : ∀ z, ‖S z‖ ≤ ∑ α : Option (Fin (d - 1)), M_S α := fun z => by
    have hrep : S z = ∑ α : Option (Fin (d - 1)), ⟪e α, S z⟫_ℝ • e α := by
      simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr' (S z)).symm
    rw [hrep]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, e.orthonormal.1 α, mul_one]
    exact hM_S α z
  have hS_meas : AEStronglyMeasurable S (volume.restrict (H : Set _)) := by
    have hrep : S = fun z => ∑ α : Option (Fin (d - 1)), ⟪e α, S z⟫_ℝ • e α := by
      funext z
      simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr' (S z)).symm
    rw [hrep]
    have hsum : ∀ s : Finset (Option (Fin (d - 1))),
        AEStronglyMeasurable (fun z => ∑ α ∈ s, ⟪e α, S z⟫_ℝ • e α)
          (volume.restrict (H : Set _)) := by
      intro s
      refine Finset.induction_on s ?_ fun a s has ih => ?_
      · simpa only [Finset.sum_empty] using aestronglyMeasurable_const
      · have hterm : AEStronglyMeasurable (fun z => ⟪e a, S z⟫_ℝ • e a)
            (volume.restrict (H : Set _)) :=
          (hS_bd0 a).continuous.aestronglyMeasurable.smul_const (e a)
        have hfun : (fun z => ∑ α ∈ insert a s, ⟪e α, S z⟫_ℝ • e α) =
            (fun z => ⟪e a, S z⟫_ℝ • e a) + (fun z => ∑ α ∈ s, ⟪e α, S z⟫_ℝ • e α) := by
          funext z
          exact Finset.sum_insert has
        rw [hfun]
        exact hterm.add ih
    exact hsum Finset.univ
  refine ⟨?_, ?_, ?_⟩
  · have h1 : MemLp (fun z => η_fl z • shearGrad (ψ_grad z.snd) (W1p.gradient u_fl₁ z)) 2
        (volume.restrict (H : Set _)) := by
      refine MemLp.of_le (hmem_gu.norm.const_mul M_ηfl)
        (hη_fl1.continuous.aestronglyMeasurable.smul hmem_gu.aestronglyMeasurable) ?_
      filter_upwards with z
      have hnn : 0 ≤ M_ηfl * ‖shearGrad (ψ_grad z.snd) (W1p.gradient u_fl₁ z)‖ :=
        mul_nonneg hM_ηfl0 (norm_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (hM_ηfl z) (norm_nonneg _)
    simpa only [inner_smul_left, RCLike.conj_to_real] using
      integrable_real_inner_of_memLp h1 hmem_gw
  · have h1 : MemLp (fun z => W1p.value u_fl₁ z • S z) 2 (volume.restrict (H : Set _)) := by
      refine MemLp.of_le
        ((Lp.memLp (W1p.value u_fl₁)).norm.const_mul (∑ α : Option (Fin (d - 1)), M_S α))
        ((Lp.aestronglyMeasurable (W1p.value u_fl₁)).smul hS_meas) ?_
      filter_upwards with z
      have hMn : 0 ≤ ∑ α : Option (Fin (d - 1)), M_S α := Finset.sum_nonneg fun α _ => hM_S0 α
      have hnn : 0 ≤ (∑ α : Option (Fin (d - 1)), M_S α) * |W1p.value u_fl₁ z| :=
        mul_nonneg hMn (abs_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hS_bd z) (abs_nonneg _)
    simpa only [inner_smul_left, RCLike.conj_to_real] using
      integrable_real_inner_of_memLp h1 hmem_gw
  · have h1 : MemLp (fun z => W1p.value w z • S z) 2 (volume.restrict (H : Set _)) := by
      refine MemLp.of_le
        ((Lp.memLp (W1p.value w)).norm.const_mul (∑ α : Option (Fin (d - 1)), M_S α))
        ((Lp.aestronglyMeasurable (W1p.value w)).smul hS_meas) ?_
      filter_upwards with z
      have hMn : 0 ≤ ∑ α : Option (Fin (d - 1)), M_S α := Finset.sum_nonneg fun α _ => hM_S0 α
      have hnn : 0 ≤ (∑ α : Option (Fin (d - 1)), M_S α) * |W1p.value w z| :=
        mul_nonneg hMn (abs_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hS_bd z) (abs_nonneg _)
    simpa only [inner_smul_right] using integrable_real_inner_of_memLp hmem_gu h1

private theorem sheared_viscosity_diff_eq {k : ℕ}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
      (fun y => _root_.gradient ψ_loc y))
    {η₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (u_fl₁ w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let e := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    let fl := graphFlattening ψ_loc hψ_cd.continuous
    let η_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
      fun z => η₁ (g_chart.symm (fl.symm z))
    let hη_fl1 : IsBoundedContDiff 1 η_fl :=
      ((isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp).1).of_le (by omega)
    let S : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
      fun z => shearGrad (_root_.gradient ψ_loc z.snd) (_root_.gradient η_fl z)
    let T : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
      fun z => WithLp.toLp 2 ((S z).fst - ⟪_root_.gradient ψ_loc z.snd, (S z).snd⟫_ℝ, (S z).snd)
    (∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        ⟪shearGrad (_root_.gradient ψ_loc z.snd)
          (W1p.gradient (w1pBoundedSMulL
            (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) hη_fl1 u_fl₁) z),
         shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z)⟫_ℝ) -
      (∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        ⟪shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient u_fl₁ z),
         η_fl z • shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z) +
           W1p.value w z • S z⟫_ℝ) =
      ∑ α : Option (Fin (d - 1)),
        ((∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
            (⟪e α, T z⟫_ℝ * W1p.value u_fl₁ z) * ⟪e α, W1p.gradient w z⟫_ℝ) -
         (∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
            (⟪e α, T z⟫_ℝ * ⟪e α, W1p.gradient u_fl₁ z⟫_ℝ) * W1p.value w z)) := by
  intro e fl η_fl hη_fl1 S T
  have hST := isBoundedContDiff_shearCutCoeff hψ_cd hψ_grad hη₁_cd hη₁_supp
  obtain ⟨hint_main, hint_Su, hint_Sw⟩ := integrable_shearGrad_S_terms
    (hψ_grad.of_le (by omega)) hη_fl1 (fun α => (hST.1 α).of_le (Nat.zero_le _)) u_fl₁ w
  have hH_eq : ∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        ⟪shearGrad (_root_.gradient ψ_loc z.snd)
          (W1p.gradient (w1pBoundedSMulL
            (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) hη_fl1 u_fl₁) z),
         shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z)⟫_ℝ =
      ∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        (η_fl z * ⟪shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient u_fl₁ z),
            shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z)⟫_ℝ +
         W1p.value u_fl₁ z *
            ⟪S z, shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z)⟫_ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_w1pBoundedSMulL_ae
      (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) hη_fl1 u_fl₁] with z hz
    rw [hz, shearGrad_add, shearGrad_smul, shearGrad_smul,
      inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  have hΩ_expand : ∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        ⟪shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient u_fl₁ z),
         η_fl z • shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z) +
           W1p.value w z • S z⟫_ℝ =
      (∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        η_fl z * ⟪shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient u_fl₁ z),
          shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z)⟫_ℝ) +
      (∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        W1p.value w z *
          ⟪shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient u_fl₁ z), S z⟫_ℝ) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun z =>
      (inner_add_right _ _ _).trans
        (congrArg₂ (· + ·) (inner_smul_right _ _ _) (inner_smul_right _ _ _)))).trans
      (integral_add hint_main hint_Sw)
  have h1 := sheared_viscosity_diff_term1 (fun _ => rfl)
    (fun α => (hST.2 α).of_le (Nat.zero_le _)) u_fl₁ w
  have h2 := sheared_viscosity_diff_term2 (fun _ => rfl)
    (fun α => (hST.2 α).of_le (Nat.zero_le _)) u_fl₁ w
  refine (congrArg₂ (· - ·) (hH_eq.trans (integral_add hint_main hint_Su)) hΩ_expand).trans ?_
  exact (add_sub_add_left_eq_sub _ _ _).trans
    ((congrArg₂ (· - ·) h1 h2).trans (Finset.sum_sub_distrib _ _).symm)

private theorem sheared_viscosity_ibp_single {j : ℕ}
    {c : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hc : IsBoundedContDiff (j + 1) c)
    (v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (u_fl U_α : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (hU : U_α = wkpBoundedSMulL (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0)
      (j + 1) hc u_fl)
    (w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    (∫ z in (H : Set _),
        (c z * W1p.value (Wkp.firstOrder j u_fl) z) * ⟪v, W1p.gradient w z⟫_ℝ) =
      -(∫ z in (H : Set _),
          Wkp.value j (wkpLineDerivL (Ω := H) j v U_α) z * W1p.value w z) -
        v.fst * ∫ y : EuclideanSpace ℝ (Fin (d - 1)),
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j U_α) y *
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y := by
  intro H
  have hibp := setIntegral_halfSpace_product_ibp 0 (Wkp.firstOrder j U_α) w v
  have hint1 : Integrable (fun z =>
      ⟪v, W1p.gradient (Wkp.firstOrder j U_α) z⟫_ℝ * W1p.value w z)
      (volume.restrict (H : Set _)) := by
    have h1 := memLp_inner_const_left v (Lp.memLp (W1p.gradient (Wkp.firstOrder j U_α)))
    simpa only [Pi.mul_def] using h1.integrable_mul (Lp.memLp (W1p.value w))
  have hint2 : Integrable (fun z =>
      W1p.value (Wkp.firstOrder j U_α) z * ⟪v, W1p.gradient w z⟫_ℝ)
      (volume.restrict (H : Set _)) := by
    have h2 := memLp_inner_const_left v (Lp.memLp (W1p.gradient w))
    simpa only [Pi.mul_def] using
      (Lp.memLp (W1p.value (Wkp.firstOrder j U_α))).integrable_mul h2
  rw [integral_add hint1 hint2] at hibp
  have hterm1 : ∫ z in (H : Set _),
        ⟪v, W1p.gradient (Wkp.firstOrder j U_α) z⟫_ℝ * W1p.value w z =
      ∫ z in (H : Set _),
        Wkp.value j (wkpLineDerivL (Ω := H) j v U_α) z * W1p.value w z := by
    refine integral_congr_ae ?_
    filter_upwards [value_wkpLineDerivL_eq_inner_grad_ae (U := H) j v U_α] with z hz
    rw [hz, real_inner_comm]
  have hterm2 : ∫ z in (H : Set _),
        W1p.value (Wkp.firstOrder j U_α) z * ⟪v, W1p.gradient w z⟫_ℝ =
      ∫ z in (H : Set _),
        (c z * W1p.value (Wkp.firstOrder j u_fl) z) * ⟪v, W1p.gradient w z⟫_ℝ := by
    subst hU
    refine integral_congr_ae ?_
    filter_upwards [value_wkpBoundedSMulL_ae (Ω := H) (j + 1) hc u_fl] with z hz
    rw [Wkp.value_firstOrder, hz, Wkp.value_firstOrder]
  linarith only [hibp, hterm1, hterm2]

private theorem integral_neg_sum_sub_sum_mul {ι : Type*} [Fintype ι] {j : ℕ}
    {Ω : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))}
    (a b : ι → Wkp volume Ω 2 j) (w : W1p volume Ω 2) :
    ∫ z in (Ω : Set _), Wkp.value j (-(∑ α : ι, a α) - ∑ α : ι, b α) z * W1p.value w z =
      ∑ α : ι,
        (-(∫ z in (Ω : Set _), Wkp.value j (a α) z * W1p.value w z) -
          ∫ z in (Ω : Set _), Wkp.value j (b α) z * W1p.value w z) := by
  have hlp : Wkp.value j (-(∑ α : ι, a α) - ∑ α : ι, b α) =
      -(∑ α : ι, Wkp.value j (a α)) - ∑ α : ι, Wkp.value j (b α) := by
    simp only [← Wkp.valueL_apply, map_sub, map_neg, map_sum]
  have hsum1 := Lp.coeFn_finsetSum Finset.univ (fun α : ι => Wkp.value j (a α))
  have hsum2 := Lp.coeFn_finsetSum Finset.univ (fun α : ι => Wkp.value j (b α))
  have hae : ∀ᵐ z ∂volume.restrict (Ω : Set _),
      Wkp.value j (-(∑ α : ι, a α) - ∑ α : ι, b α) z * W1p.value w z =
        ∑ α : ι,
          (-(Wkp.value j (a α) z * W1p.value w z) - Wkp.value j (b α) z * W1p.value w z) := by
    rw [hlp]
    filter_upwards [Lp.coeFn_sub (-(∑ α : ι, Wkp.value j (a α))) (∑ α : ι, Wkp.value j (b α)),
      Lp.coeFn_neg (∑ α : ι, Wkp.value j (a α)), hsum1, hsum2] with z hsub hneg hs1 hs2
    rw [hsub, Pi.sub_apply, hneg, Pi.neg_apply, hs1, hs2, Finset.sum_apply, Finset.sum_apply,
      sub_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
  have hi1 : ∀ α : ι, Integrable (fun z => Wkp.value j (a α) z * W1p.value w z)
      (volume.restrict (Ω : Set _)) := fun α => by
    simpa only [Pi.mul_def] using
      (Lp.memLp (Wkp.value j (a α))).integrable_mul (Lp.memLp (W1p.value w))
  have hi2 : ∀ α : ι, Integrable (fun z => Wkp.value j (b α) z * W1p.value w z)
      (volume.restrict (Ω : Set _)) := fun α => by
    simpa only [Pi.mul_def] using
      (Lp.memLp (Wkp.value j (b α))).integrable_mul (Lp.memLp (W1p.value w))
  have hi1n : ∀ α : ι, Integrable (fun z => -(Wkp.value j (a α) z * W1p.value w z))
      (volume.restrict (Ω : Set _)) := fun α => (hi1 α).neg
  have hi : ∀ α : ι, Integrable
      (fun z => -(Wkp.value j (a α) z * W1p.value w z) - Wkp.value j (b α) z * W1p.value w z)
      (volume.restrict (Ω : Set _)) := fun α => (hi1n α).sub (hi2 α)
  refine (integral_congr_ae hae).trans ((integral_finsetSum Finset.univ fun α _ => hi α).trans ?_)
  refine Finset.sum_congr rfl fun α _ => ?_
  exact (integral_sub (hi1n α) (hi2 α)).trans (congrArg (· - _) (integral_neg _))

private theorem integral_lp_neg_mul {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (f g : Lp ℝ 2 μ) :
    ∫ y : E, ((-f : Lp ℝ 2 μ) : E → ℝ) y * (g : E → ℝ) y ∂μ =
    -(∫ y : E, (f : E → ℝ) y * (g : E → ℝ) y ∂μ) := by
  refine (integral_congr_ae ?_).trans (integral_neg _)
  filter_upwards [Lp.coeFn_neg f] with y hy
  rw [hy, Pi.neg_apply, neg_mul]

private theorem integral_halfSpaceTrace_neg {j : ℕ}
    (u : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    ∫ y : EuclideanSpace ℝ (Fin (d - 1)),
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (-u)) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y =
    -(∫ y : EuclideanSpace ℝ (Fin (d - 1)),
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j u) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) := by
  have hfo : Wkp.firstOrder j (-u) = -Wkp.firstOrder j u := by
    rw [← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply]
    exact (Wkp.firstOrderL j).map_neg u
  have htr : W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (-u)) =
      -W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j u) :=
    (congrArg (W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0) hfo).trans
      ((W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0).map_neg _)
  exact (congrArg
      (fun (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))) =>
        ∫ y : EuclideanSpace ℝ (Fin (d - 1)),
          (f : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) y *
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y)
      htr).trans
    (integral_lp_neg_mul _ _)

private theorem sum_option_halfSpaceBasis_fst_neg (g : Option (Fin (d - 1)) → ℝ) :
    ∑ α : Option (Fin (d - 1)),
      -((halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) α).fst * g α) =
    -(g none) := by
  rw [Fintype.sum_option]
  have hsome : ∀ i : Fin (d - 1),
      (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (some i)).fst = 0 := fun i => by
    simp
  have hnone :
      (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) none).fst = 1 := by
    simp
  simp only [hsome, zero_mul, neg_zero, Finset.sum_const_zero, add_zero, hnone, one_mul]

private theorem sheared_viscosity_ibp_eq {j : ℕ}
    {T : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    (hT_j1 : ∀ α : Option (Fin (d - 1)),
      IsBoundedContDiff (j + 1)
        (fun z => ⟪halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) α, T z⟫_ℝ))
    (hT_j : ∀ α : Option (Fin (d - 1)),
      IsBoundedContDiff j
        (fun z => ⟪halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) α, T z⟫_ℝ))
    (u_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let e := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let F_val : Wkp volume H 2 j :=
      -(∑ α : Option (Fin (d - 1)),
          wkpLineDerivL (Ω := H) j (e α) (wkpBoundedSMulL (Ω := H) (j + 1) (hT_j1 α) u_fl)) -
      (∑ α : Option (Fin (d - 1)),
          wkpBoundedSMulL (Ω := H) j (hT_j α) (wkpLineDerivL (Ω := H) j (e α) u_fl))
    let G_val : Wkp volume H 2 (j + 1) := -(wkpBoundedSMulL (Ω := H) (j + 1) (hT_j1 none) u_fl)
    ∑ α : Option (Fin (d - 1)),
      ((∫ z in (H : Set _),
          (⟪e α, T z⟫_ℝ * W1p.value (Wkp.firstOrder j u_fl) z) * ⟪e α, W1p.gradient w z⟫_ℝ) -
       (∫ z in (H : Set _),
          (⟪e α, T z⟫_ℝ * ⟪e α, W1p.gradient (Wkp.firstOrder j u_fl) z⟫_ℝ) * W1p.value w z)) =
      (∫ z in (H : Set _), Wkp.value j F_val z * W1p.value w z) +
      (∫ y : EuclideanSpace ℝ (Fin (d - 1)),
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j G_val) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) := by
  intro e H F_val G_val
  let U : Option (Fin (d - 1)) → Wkp volume H 2 (j + 1) :=
    fun α => wkpBoundedSMulL (Ω := H) (j + 1) (hT_j1 α) u_fl
  let A : Option (Fin (d - 1)) → Wkp volume H 2 j :=
    fun α => wkpLineDerivL (Ω := H) j (e α) (U α)
  let B : Option (Fin (d - 1)) → Wkp volume H 2 j :=
    fun α => wkpBoundedSMulL (Ω := H) j (hT_j α) (wkpLineDerivL (Ω := H) j (e α) u_fl)
  let g_tr : Option (Fin (d - 1)) → ℝ := fun α =>
    ∫ y : EuclideanSpace ℝ (Fin (d - 1)),
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (U α)) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y
  have hIBP : ∀ α : Option (Fin (d - 1)),
      (∫ z in (H : Set _),
        (⟪e α, T z⟫_ℝ * W1p.value (Wkp.firstOrder j u_fl) z) * ⟪e α, W1p.gradient w z⟫_ℝ) =
      -(∫ z in (H : Set _), Wkp.value j (A α) z * W1p.value w z) - (e α).fst * g_tr α :=
    fun α => sheared_viscosity_ibp_single (hT_j1 α) (e α) u_fl (U α) rfl w
  have hterm_snd : ∀ α : Option (Fin (d - 1)),
      (∫ z in (H : Set _),
        (⟪e α, T z⟫_ℝ * ⟪e α, W1p.gradient (Wkp.firstOrder j u_fl) z⟫_ℝ) * W1p.value w z) =
      ∫ z in (H : Set _), Wkp.value j (B α) z * W1p.value w z := fun α => by
    refine integral_congr_ae ?_
    filter_upwards [value_wkpBoundedSMulL_ae (Ω := H) j (hT_j α)
        (wkpLineDerivL (Ω := H) j (e α) u_fl),
      value_wkpLineDerivL_eq_inner_grad_ae (U := H) j (e α) u_fl] with z h1 h2
    rw [h1, h2, real_inner_comm (W1p.gradient (Wkp.firstOrder j u_fl) z) (e α)]
  have hF_eq : ∫ z in (H : Set _), Wkp.value j F_val z * W1p.value w z =
      ∑ α : Option (Fin (d - 1)),
        (-(∫ z in (H : Set _), Wkp.value j (A α) z * W1p.value w z) -
         (∫ z in (H : Set _), Wkp.value j (B α) z * W1p.value w z)) :=
    integral_neg_sum_sub_sum_mul A B w
  have hG_eq : ∫ y : EuclideanSpace ℝ (Fin (d - 1)),
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j G_val) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y =
      ∑ α : Option (Fin (d - 1)), -((e α).fst * g_tr α) :=
    (integral_halfSpaceTrace_neg (U none) w).trans (sum_option_halfSpaceBasis_fst_neg g_tr).symm
  refine Eq.trans ?_ (congrArg₂ (· + ·) hF_eq.symm hG_eq.symm)
  refine Eq.trans ?_ Finset.sum_add_distrib
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hIBP α, hterm_snd α]
  ring

/-- **Sheared viscosity cutoff commutator**: for nested cutoffs `η₁ ≺ η₂` on a `C^{k+2}` chart and
`u ∈ W^{j+1,2}(Ω)` (`j ≤ k`) with forward lift `u_fl ∈ W^{j+1,2}(H)` via `η₂`, the commutator
between the sheared half-space Dirichlet form on `chartForwardLocalizeL ... η₁ u` and the physical
Dirichlet form on `u` against `chartPullbackTestL ... η₁ w` splits into a `W^{j,2}(H)` bulk term
and a `W^{j+1,2}(H)` boundary trace term with linear norm bounds in `u_fl`. -/
theorem exists_sheared_viscosity_commutator {k j : ℕ} (hjk : j ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ M₂ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
      (fun y => _root_.gradient ψ_loc y))
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁)
    (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₂_cd : ContDiff ℝ ∞ η₂)
    (hM₂ : 0 ≤ M₂) (hη₂_bd : ∀ x, |η₂ x| ≤ M₂)
    (hη₂_grad : ∀ x, ‖∇ η₂ x‖ ≤ M₂)
    (hη₂_supp : tsupport η₂ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    {W₁ : Set (EuclideanSpace ℝ (Fin d))} (hW₁_open : IsOpen W₁)
    (hη₁_sub_W₁ : tsupport η₁ ⊆ W₁) (hη₂_one : ∀ x ∈ W₁, η₂ x = 1) :
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let H := normalHalfSpace (E := E) 0
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Wkp volume Ω 2 (j + 1)) (u_fl : Wkp volume H 2 (j + 1)),
        (∀ᵐ z ∂volume.restrict (H : Set _),
          Wkp.value (j + 1) u_fl z =
            (Ω : Set _).indicator (fun x => η₂ x * Wkp.value (j + 1) u x)
              (g_chart.symm
                ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))) →
        ∃ (F_comm : Wkp volume H 2 j) (G_comm : Wkp volume H 2 (j + 1)),
          ‖F_comm‖ + ‖G_comm‖ ≤ C * ‖u_fl‖ ∧
          ∀ w : W1p volume H 2,
            (∫ z in (H : Set _),
              ⟪shearGrad (_root_.gradient ψ_loc z.snd)
                (W1p.gradient (chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
                  hη₁_supp (Wkp.firstOrder j u)) z),
               shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z)⟫_ℝ) -
              ⟪W1p.gradient (Wkp.firstOrder j u),
                W1p.gradient (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
                  hη₁_supp w)⟫_ℝ =
              (∫ z in (H : Set _), Wkp.value j F_comm z * W1p.value w z) +
              (∫ y : E,
                W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j G_comm) y *
                  W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) := by
  intro E H
  let e := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
  let fl := graphFlattening ψ_loc hψ_cd.continuous
  let η_fl : WithLp 2 (ℝ × E) → ℝ := fun z => η₁ (g_chart.symm (fl.symm z))
  let S : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) :=
    fun z => shearGrad (_root_.gradient ψ_loc z.snd) (_root_.gradient η_fl z)
  let T : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) :=
    fun z => WithLp.toLp 2 ((S z).fst - ⟪_root_.gradient ψ_loc z.snd, (S z).snd⟫_ℝ, (S z).snd)
  have hST := isBoundedContDiff_shearCutCoeff hψ_cd hψ_grad hη₁_cd hη₁_supp
  have hT_j1 : ∀ α : Option (Fin (d - 1)), IsBoundedContDiff (j + 1) (fun z => ⟪e α, T z⟫_ℝ) :=
    fun α => (hST.2 α).of_le (by omega)
  have hT_j : ∀ α : Option (Fin (d - 1)), IsBoundedContDiff j (fun z => ⟪e α, T z⟫_ℝ) :=
    fun α => (hST.2 α).of_le (by omega)
  let F_op : Wkp volume H 2 (j + 1) →L[ℝ] Wkp volume H 2 j :=
    -(∑ α : Option (Fin (d - 1)),
        (wkpLineDerivL (Ω := H) j (e α)).comp (wkpBoundedSMulL (Ω := H) (j + 1) (hT_j1 α))) -
    (∑ α : Option (Fin (d - 1)),
        (wkpBoundedSMulL (Ω := H) j (hT_j α)).comp (wkpLineDerivL (Ω := H) j (e α)))
  let G_op : Wkp volume H 2 (j + 1) →L[ℝ] Wkp volume H 2 (j + 1) :=
    -(wkpBoundedSMulL (Ω := H) (j + 1) (hT_j1 none))
  refine ⟨‖F_op‖ + ‖G_op‖ + 1, by positivity, fun u u_fl hu_fl_ae => ?_⟩
  refine ⟨F_op u_fl, G_op u_fl, ?_, fun w => ?_⟩
  · calc ‖F_op u_fl‖ + ‖G_op u_fl‖
        ≤ ‖F_op‖ * ‖u_fl‖ + ‖G_op‖ * ‖u_fl‖ :=
          add_le_add (F_op.le_opNorm u_fl) (G_op.le_opNorm u_fl)
      _ ≤ ‖F_op‖ * ‖u_fl‖ + ‖G_op‖ * ‖u_fl‖ + 1 * ‖u_fl‖ := by
          linarith only [norm_nonneg u_fl]
      _ = (‖F_op‖ + ‖G_op‖ + 1) * ‖u_fl‖ := by ring
  · have hu_hat := chartForwardLocalizeL_eq_w1pBoundedSMulL hjk hψ_cd hchart η₁ hη₁_cd hM₁ hη₁_bd
      hη₁_grad hη₁_supp hη₁_sub_W₁ hη₂_one u u_fl hu_fl_ae
    have hΩ := sheared_viscosity_omega_eq hψ_cd hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
      η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_supp hW₁_open hη₁_sub_W₁ hη₂_one u u_fl hu_fl_ae w
    have hD := sheared_viscosity_diff_eq hψ_cd hψ_grad hη₁_cd hη₁_supp (Wkp.firstOrder j u_fl) w
    have hI := sheared_viscosity_ibp_eq hT_j1 hT_j u_fl w
    have hF_def : F_op u_fl =
        -(∑ α : Option (Fin (d - 1)),
            wkpLineDerivL (Ω := H) j (e α) (wkpBoundedSMulL (Ω := H) (j + 1) (hT_j1 α) u_fl)) -
        (∑ α : Option (Fin (d - 1)),
            wkpBoundedSMulL (Ω := H) j (hT_j α) (wkpLineDerivL (Ω := H) j (e α) u_fl)) := by
      simp only [F_op, FunLike.coe_sub, FunLike.coe_neg, FunLike.coe_sum,
        ContinuousLinearMap.coe_comp, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
        Function.comp_apply]
    have hG_def : G_op u_fl = -(wkpBoundedSMulL (Ω := H) (j + 1) (hT_j1 none) u_fl) := by
      simp only [G_op, FunLike.coe_neg, Pi.neg_apply]
    have hL1 : (∫ z in (H : Set _),
          ⟪shearGrad (_root_.gradient ψ_loc z.snd)
            (W1p.gradient (chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
              hη₁_supp (Wkp.firstOrder j u)) z),
           shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z)⟫_ℝ) =
        ∫ z in (H : Set _),
          ⟪shearGrad (_root_.gradient ψ_loc z.snd)
            (W1p.gradient (w1pBoundedSMulL (Ω := H)
              ((isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp).1.of_le (by omega))
              (Wkp.firstOrder j u_fl)) z),
           shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z)⟫_ℝ := by
      rw [hu_hat]
    refine (congrArg₂ (· - ·) hL1 hΩ).trans (hD.trans (hI.trans ?_))
    exact congrArg₂ (· + ·)
      (congrArg (fun (x : Wkp volume H 2 j) => ∫ z in (H : Set _), Wkp.value j x z * W1p.value w z)
        hF_def.symm)
      (congrArg (fun (x : Wkp volume H 2 (j + 1)) => ∫ y : E,
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j x) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) hG_def.symm)

end ShearedViscosity

end

end TauCeti.PDE
