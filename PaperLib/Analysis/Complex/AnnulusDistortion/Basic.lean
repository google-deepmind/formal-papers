/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.ThreeCircles
public import PaperLib.Analysis.Quasiconformal.QuasiconformalMap
public import PaperLib.Analysis.Quasiconformal.SphericalRing
public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.Quasiconformal.AnnulusRigidity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Equivalence
import TauCeti.Analysis.Complex.Conformal.SimplyConnected

/-!
# Conformal Disks, Conformal Annuli, Schottky Rigidity, and Ring Modulus

This module establishes the Grötzsch parallel-series inequality for the planar conformal
$2$-modulus, the `1`-quasiconformal bridge for planar biholomorphisms, Schottky's aspect-ratio
rigidity theorem for concentric annuli, conformal disks (`Complex.IsConformalDisk`) with their
Riemann-mapping and basepoint-homogeneity characterizations, conformal annuli
(`Complex.IsConformalAnnulusWith`, `Complex.IsConformalAnnulus`), and the conformally invariant
ring modulus `Complex.ringModulus`.

## Main declarations

* `MeasureTheory.sum_inv_conformalModulus_le_inv`: Grötzsch's parallel-series inequality for the
  planar conformal $2$-modulus across pairwise disjoint measurable supports.
* `Complex.IsBiholomorphicOn.symm`, `Complex.IsBiholomorphicOn.isOpen_iff`,
  `Complex.isBiholomorphicOn_iff_of_isOpen`, `Complex.IsBiholomorphicOn.isQuasiconformalMapOn_one`,
  `Complex.isBiholomorphicEquiv_openAnnulusAt_iff`: planar biholomorphism equivalences, the
  `1`-quasiconformal bridge, and Schottky's theorem for concentric annuli.
* `Complex.IsConformalDisk`, `Complex.isConformalDisk_iff_isSimplyConnected`,
  `Complex.IsConformalDisk.exists_isBiholomorphicOn_apply_eq_zero`: conformal disks, Riemann
  mapping characterization, and basepoint homogeneity.
* `Complex.IsConformalAnnulusWith`, `Complex.IsConformalAnnulus`, `Complex.ringModulus`,
  `Complex.ringModulus_eq_of_isConformalAnnulusWith`, `Complex.ringModulus_pos_iff`,
  `Complex.IsBiholomorphicOn.ringModulus_eq`: conformal annuli and well-definedness, positivity
  characterization, and conformal invariance of `Complex.ringModulus`.

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Bornology Filter Metric Set
open PaperLib.MeasureTheory
open scoped ENNReal Real Topology

namespace MeasureTheory

/-- **Grötzsch's Parallel-Series Inequality for Conformal $2$-Modulus**: if $\Gamma$ is minorized
by curve families $(\Gamma_i)_{i \in I}$ supported on pairwise disjoint measurable subsets
$(U_i)_{i \in I}$ of $\mathbb{R}^2$, with $0 < M_2(\Gamma_i) < \infty$ for every $i \in I$ and
$0 < M_2(\Gamma)$, then $\sum_{i \in I} M_2(\Gamma_i)^{-1} \le M_2(\Gamma)^{-1}$. -/
theorem sum_inv_conformalModulus_le_inv {ι : Type*} (I : Finset ι)
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin 2))}
    {Γi : ι → Set (ℝ → EuclideanSpace ℝ (Fin 2))}
    {Ui : ι → Set (EuclideanSpace ℝ (Fin 2))}
    (hdisj : (I : Set ι).PairwiseDisjoint Ui)
    (hmeas : ∀ i ∈ I, MeasurableSet (Ui i))
    (hsupp : ∀ i ∈ I, IsCurveFamilySupportedIn (Ui i) (Γi i))
    (hmin : ∀ i ∈ I, CurveFamilyMinorized Γ (Γi i))
    (hpos : ∀ i ∈ I, 0 < conformalModulus 2 (Γi i))
    (hfin : ∀ i ∈ I, conformalModulusExt 2 (Γi i) ≠ ⊤)
    (hΓ_pos : 0 < conformalModulus 2 Γ) :
    ∑ i ∈ I, (conformalModulus 2 (Γi i))⁻¹ ≤ (conformalModulus 2 Γ)⁻¹ := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp [inv_nonneg.mpr hΓ_pos.le]
  set m : ι → ℝ := fun i ↦ conformalModulus 2 (Γi i)
  set S : ℝ := ∑ i ∈ I, (m i)⁻¹
  have hS_pos : 0 < S := Finset.sum_pos (fun i hi ↦ inv_pos.mpr (hpos i hi)) hIne
  set w : ι → ℝ := fun i ↦ (m i)⁻¹ / S
  have hw_nn : ∀ i ∈ I, 0 ≤ w i := fun i hi ↦ div_nonneg (inv_nonneg.mpr (hpos i hi).le) hS_pos.le
  have hw_sum : ∑ i ∈ I, w i = 1 := by
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hS_pos.ne'
  have hw_sq_m : ∑ i ∈ I, w i ^ 2 * m i = S⁻¹ := by
    have hterm : ∀ i ∈ I, w i ^ 2 * m i = (m i)⁻¹ * (S ^ 2)⁻¹ := fun i hi ↦ by
      have hm_ne : m i ≠ 0 := (hpos i hi).ne'
      dsimp only [w]; field_simp [hm_ne, hS_pos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    change S * (S ^ 2)⁻¹ = S⁻¹
    field_simp [hS_pos.ne']
  rw [le_inv_comm₀ hS_pos hΓ_pos]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set Cw : ℝ := ∑ i ∈ I, w i ^ 2
  have hCw_pos : 0 < Cw + 1 := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    zero_lt_one
  set δ : ℝ := ε / (Cw + 1)
  have hδ : 0 < δ := div_pos hε hCw_pos
  have hex : ∀ i ∈ I, ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞,
      ρ ∈ admissibleDensities (Γi i) ∧
      (∫⁻ x, ρ x ^ (2 : ℝ)) ≤ ENNReal.ofReal (m i + δ) := fun i hi ↦ by
    have hlt : conformalModulusExt 2 (Γi i) < ENNReal.ofReal (m i + δ) := by
      rw [← ENNReal.ofReal_toReal (hfin i hi), ← conformalModulus_eq_toReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (add_pos (hpos i hi) hδ)).mpr (lt_add_of_pos_right _ hδ)
    rw [conformalModulusExt_def, conformalPModulusExt_def, curvePModulus_def] at hlt
    obtain ⟨_, ⟨ρ, hρ, rfl⟩, hρ_lt⟩ := sInf_lt_iff.mp hlt
    exact ⟨ρ, hρ, hρ_lt.le⟩
  choose ρi hρi_adm hρi_int using fun (i : I) ↦ hex i.val i.property
  let ρf : ι → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun i ↦
    if hi : i ∈ I then (Ui i).indicator (ρi ⟨i, hi⟩) else 0
  have hρf_meas : ∀ i ∈ I, Measurable (ρf i) := fun i hi ↦ by
    simp only [ρf, hi, ↓reduceDIte]
    exact (hρi_adm ⟨i, hi⟩).1.indicator (hmeas i hi)
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun x ↦ ∑ i ∈ I, ENNReal.ofReal (w i) * ρf i x
  have hρ_adm : ρ ∈ admissibleDensities Γ := by
    refine ⟨Finset.measurable_sum I fun i hi ↦ measurable_const.mul (hρf_meas i hi),
      fun γ hγ hrect ↦ ?_⟩
    have h_i : ∀ i ∈ I, 1 ≤ curveELIntegral (ρf i) γ := fun i hi ↦ by
      obtain ⟨a, ha, b, hb, hη_mem⟩ := curveFamilyMinorized_iff.mp (hmin i hi) γ hγ
      let η := Metric.affineSubcurve γ a b
      have hη_rect : Metric.IsRectifiableCurve η := hrect.affineSubcurve ha hb
      have hind_eq : curveELIntegral (ρf i) η = curveELIntegral (ρi ⟨i, hi⟩) η := by
        rw [hη_rect.curveELIntegral_eq, hη_rect.curveELIntegral_eq]
        refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        obtain ⟨t, ht, rfl⟩ : s ∈ variationOnFromTo η (Icc 0 1) 0 '' Icc 0 1 :=
          hη_rect.image_variationOnFromTo_Icc.symm ▸ hs
        have hmem_U : naturalParameterization η (Icc 0 1) 0
            (variationOnFromTo η (Icc 0 1) 0 t) ∈ Ui i := by
          rw [hη_rect.naturalParameterization_variationOnFromTo ht]
          exact hsupp i hi η hη_mem ht
        simp [ρf, hi, indicator_of_mem hmem_U]
      exact ((hρi_adm ⟨i, hi⟩).2 η hη_mem hη_rect).trans
        (hind_eq ▸ hrect.curveELIntegral_affineSubcurve_le (ρf i) ha hb)
    rw [hrect.curveELIntegral_eq]
    let L := (eVariationOn γ (Icc 0 1)).toReal
    let β := naturalParameterization γ (Icc 0 1) 0
    have hβ_ae : AEMeasurable β (volume.restrict (Icc 0 L)) :=
      hrect.lipschitzOnWith_naturalParameterization.continuousOn.aemeasurable measurableSet_Icc
    have hsum_int : (∫⁻ s in Icc (0 : ℝ) L, ρ (β s)) =
        ∑ i ∈ I, ENNReal.ofReal (w i) * curveELIntegral (ρf i) γ := by
      dsimp only [ρ]
      refine (lintegral_finsetSum' I (f := fun i s ↦ ENNReal.ofReal (w i) * ρf i (β s))
        fun i hi ↦ ((hρf_meas i hi).comp_aemeasurable hβ_ae).const_mul _).trans ?_
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      refine (lintegral_const_mul'' (ENNReal.ofReal (w i)) (f := fun a ↦ ρf i (β a))
        ((hρf_meas i hi).comp_aemeasurable hβ_ae)).trans
        (congrArg (ENNReal.ofReal (w i) * ·) (hrect.curveELIntegral_eq (ρf i)).symm)
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (∑ i ∈ I, w i) := by rw [hw_sum, ENNReal.ofReal_one]
      _ = ∑ i ∈ I, ENNReal.ofReal (w i) * 1 := by
          rw [ENNReal.ofReal_sum_of_nonneg hw_nn]
          exact Finset.sum_congr rfl fun i _ ↦ (mul_one _).symm
      _ ≤ ∑ i ∈ I, ENNReal.ofReal (w i) * curveELIntegral (ρf i) γ :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_right (h_i i hi) _
      _ = ∫⁻ s in Icc (0 : ℝ) L, ρ (β s) := hsum_int.symm
  have hρ_sq : ∀ x, ρ x ^ (2 : ℝ) =
      ∑ i ∈ I, ENNReal.ofReal (w i ^ 2) * ρf i x ^ (2 : ℝ) := fun x ↦ by
    by_cases hx : ∃ i ∈ I, x ∈ Ui i
    · rcases hx with ⟨i₀, hi₀, hxi₀⟩
      have hzero : ∀ j ∈ I, j ≠ i₀ → ρf j x = 0 := fun j hj hj_ne ↦ by
        have hnot : x ∉ Ui j := Disjoint.notMem_of_mem_left (hdisj hi₀ hj hj_ne.symm) hxi₀
        simp [ρf, hj, indicator_of_notMem hnot]
      have hlhs : ρ x = ENNReal.ofReal (w i₀) * ρf i₀ x :=
        Finset.sum_eq_single i₀ (fun j hj hj_ne ↦ by simp [hzero j hj hj_ne])
          (fun hni ↦ False.elim (hni hi₀))
      have hrhs : (∑ j ∈ I, ENNReal.ofReal (w j ^ 2) * ρf j x ^ (2 : ℝ)) =
          ENNReal.ofReal (w i₀ ^ 2) * ρf i₀ x ^ (2 : ℝ) :=
        Finset.sum_eq_single i₀ (fun j hj hj_ne ↦ by simp [hzero j hj hj_ne])
          (fun hni ↦ False.elim (hni hi₀))
      rw [hlhs, hrhs, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      congr 1
      rw [ENNReal.rpow_ofNat, ENNReal.ofReal_pow (hw_nn i₀ hi₀)]
    · push Not at hx
      have hzero : ∀ j ∈ I, ρf j x = 0 := fun j hj ↦ by
        simp [ρf, hj, indicator_of_notMem (hx j hj)]
      have hlhs : ρ x = 0 := Finset.sum_eq_zero fun j hj ↦ by simp [hzero j hj]
      have hrhs : (∑ j ∈ I, ENNReal.ofReal (w j ^ 2) * ρf j x ^ (2 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hzero j hj]
      rw [hlhs, hrhs, ENNReal.zero_rpow_of_pos zero_lt_two]
  have hmod_ext : conformalModulusExt 2 Γ ≤ ENNReal.ofReal (S⁻¹ + ε) := by
    calc conformalModulusExt 2 Γ
        ≤ ∫⁻ x, ρ x ^ (2 : ℝ) := by
          rw [conformalModulusExt_def, conformalPModulusExt_def, curvePModulus_def]
          exact sInf_le (mem_image_of_mem _ hρ_adm)
      _ = ∑ i ∈ I, ENNReal.ofReal (w i ^ 2) * ∫⁻ x, ρf i x ^ (2 : ℝ) := by
          rw [lintegral_congr hρ_sq, lintegral_finsetSum I fun i hi ↦
            ((hρf_meas i hi).pow_const (2 : ℝ)).const_mul _]
          exact Finset.sum_congr rfl fun i hi ↦
            lintegral_const_mul _ ((hρf_meas i hi).pow_const (2 : ℝ))
      _ ≤ ∑ i ∈ I, ENNReal.ofReal (w i ^ 2) * ENNReal.ofReal (m i + δ) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_right ?_ _
          refine (lintegral_mono fun x ↦ ?_).trans (hρi_int ⟨i, hi⟩)
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          simp only [ρf, hi, ↓reduceDIte]
          exact indicator_le_self _ _ x
      _ = ENNReal.ofReal (∑ i ∈ I, w i ^ 2 * (m i + δ)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦
            mul_nonneg (sq_nonneg _) (add_pos (hpos i hi) hδ).le]
          exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_mul (sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (S⁻¹ + ε) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp : (∑ i ∈ I, w i ^ 2 * (m i + δ)) = S⁻¹ + δ * Cw := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sq_m, mul_comm _ δ]
            rfl
          rw [hexp]
          have hδCw : δ * Cw ≤ ε := by
            dsimp [δ]
            rw [div_mul_eq_mul_div, div_le_iff₀ hCw_pos]
            nlinarith
          linarith
  rw [conformalModulus_eq_toReal]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmod_ext).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end MeasureTheory

namespace Complex

/-! ### 1. Planar Biholomorphisms, 1-Quasiconformal Bridge, and Schottky Annulus Rigidity -/

/-- The canonical inverse `Function.invFunOn f U` of a biholomorphic map is biholomorphic. -/
theorem IsBiholomorphicOn.symm {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {f : E₁ → E₂} {U : Set E₁} {V : Set E₂} (hf : IsBiholomorphicOn f U V) :
    IsBiholomorphicOn (Function.invFunOn f U) V U := by
  obtain ⟨hfd, hbij, g, hgd, hleft, _⟩ := isBiholomorphicOn_iff.mp hf
  have heq : EqOn (Function.invFunOn f U) g V := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
    exact (hbij.injOn.leftInvOn_invFunOn hz).trans (hleft hz).symm
  have hmaps : MapsTo (Function.invFunOn f U) V U := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw; simpa [hbij.injOn.leftInvOn_invFunOn hz] using hz
  exact IsBiholomorphicOn.of_inv (hgd.congr heq) hfd hmaps hbij.mapsTo
    hbij.surjOn.rightInvOn_invFunOn hbij.injOn.leftInvOn_invFunOn

/-- A planar biholomorphism `f : ℂ → ℂ` from `U` onto `V` preserves openness in both directions. -/
theorem IsBiholomorphicOn.isOpen_iff {f : ℂ → ℂ} {U V : Set ℂ} (hf : IsBiholomorphicOn f U V) :
    IsOpen U ↔ IsOpen V := by
  refine ⟨fun hU ↦ ?_, fun hV ↦ ?_⟩
  · obtain ⟨hfd, hbij, -⟩ := isBiholomorphicOn_iff.mp hf
    exact hbij.image_eq ▸ TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hfd hbij.injOn
  · obtain ⟨hgd, hgbij, -⟩ := isBiholomorphicOn_iff.mp hf.symm
    exact hgbij.image_eq ▸ TauCeti.isOpen_image_of_differentiableOn_of_injOn hV hgd hgbij.injOn

/-- On an open subset `U ⊆ ℂ`, `f` is biholomorphic onto `V` iff holomorphic and bijective. -/
theorem isBiholomorphicOn_iff_of_isOpen {f : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) :
    IsBiholomorphicOn f U V ↔ DifferentiableOn ℂ f U ∧ BijOn f U V :=
  ⟨fun hf ↦ ⟨(isBiholomorphicOn_iff.mp hf).1, (isBiholomorphicOn_iff.mp hf).2.1⟩,
   fun ⟨hfd, hbij⟩ ↦ isBiholomorphicOn_iff.mpr ⟨hfd, hbij, Function.invFunOn f U,
     hbij.image_eq ▸ DifferentiableOn.invFunOn hfd hU hbij.injOn,
     hbij.injOn.leftInvOn_invFunOn, hbij.surjOn.rightInvOn_invFunOn⟩⟩

private noncomputable def mulLeftRealCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ c * v, map_add' := mul_add c,
      map_smul' := fun r v ↦ by simp [Complex.real_smul, mul_left_comm],
      invFun := fun v ↦ c⁻¹ * v, left_inv := inv_mul_cancel_left₀ hc,
      right_inv := mul_inv_cancel_left₀ hc }

@[simp] private lemma mulLeftRealCLE_apply (c : ℂ) (hc : c ≠ 0) (v : ℂ) :
    mulLeftRealCLE c hc v = c * v := rfl

/-- Conjugating a planar biholomorphism between open sets by `Complex.orthonormalBasisOneI.repr`
produces a `1`-quasiconformal map on `EuclideanSpace ℝ (Fin 2)`. -/
theorem IsBiholomorphicOn.isQuasiconformalMapOn_one {f : ℂ → ℂ} {U V : Set ℂ}
    (hf : IsBiholomorphicOn f U V) (hU : IsOpen U) :
    MeasureTheory.IsQuasiconformalMapOn 1
      (orthonormalBasisOneI.repr ∘ f ∘ orthonormalBasisOneI.repr.symm)
      (orthonormalBasisOneI.repr '' U) (orthonormalBasisOneI.repr '' V) := by
  classical
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr
  have hV : IsOpen V := hf.isOpen_iff.mp hU
  obtain ⟨hfd, hbij, -⟩ := isBiholomorphicOn_iff.mp hf
  have hbij_e : BijOn (ι ∘ f ∘ ι.symm) (ι '' U) (ι '' V) :=
    ⟨by rintro _ ⟨z, hz, rfl⟩; exact ⟨f z, hbij.mapsTo hz, by simp [Function.comp_apply]⟩,
     by rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
        simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at heq
        exact congrArg ι (hbij.injOn hz₁ hz₂ (ι.injective heq)),
     by rintro _ ⟨w, hw, rfl⟩; obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
        exact ⟨ι z, ⟨z, hz, rfl⟩, by simp [Function.comp_apply]⟩⟩
  have hsmooth : ContDiffOn ℝ 1 (ι ∘ f ∘ ι.symm) (ι '' U) :=
    ι.contDiff.contDiffOn.comp (((hfd.contDiffOn hU).of_le le_top).restrict_scalars ℝ |>.comp
      ι.symm.contDiff.contDiffOn (by rintro _ ⟨z, hz, rfl⟩; simpa using hz)) (mapsTo_univ _ _)
  have hderiv : ∀ z ∈ U, deriv f z ≠ 0 := fun z hz ↦
    TauCeti.deriv_ne_zero_of_injOn hfd hU hbij.injOn hz
  let df : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ if hc : deriv f (ι.symm x) = 0 then ContinuousLinearEquiv.refl ℝ _
      else ι.symm.toContinuousLinearEquiv.trans
        ((mulLeftRealCLE (deriv f (ι.symm x)) hc).trans ι.toContinuousLinearEquiv)
  refine MeasureTheory.isQuasiconformalMapOn_of_contDiffOn (df := df) Nat.two_pos
    (ι.toHomeomorph.isOpenMap U hU) (ι.toHomeomorph.isOpenMap V hV) hbij_e hsmooth
    (fun x hx ↦ ?_) le_rfl (fun x hx ↦ ?_)
  · have hz : ι.symm x ∈ U := by rcases hx with ⟨w, hw, rfl⟩; change ι.symm (ι w) ∈ U; simpa
    have hc : deriv f (ι.symm x) ≠ 0 := hderiv _ hz
    have hdf : df x = ι.symm.toContinuousLinearEquiv.trans
        ((mulLeftRealCLE (deriv f (ι.symm x)) hc).trans ι.toContinuousLinearEquiv) := by
      simp [df, hc]
    have hf_fderiv : HasFDerivAt f
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv f (ι.symm x)) |>.restrictScalars ℝ)
        (ι.symm x) :=
      ((hfd.differentiableAt (hU.mem_nhds hz)).hasDerivAt.hasFDerivAt).restrictScalars ℝ
    refine (ι.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      (hf_fderiv.comp x ι.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
      |>.congr_fderiv ?_)
    ext v; simp [hdf, ContinuousLinearMap.smulRight_apply, mul_comm]
  · have hz : ι.symm x ∈ U := by rcases hx with ⟨w, hw, rfl⟩; change ι.symm (ι w) ∈ U; simpa
    have hc : deriv f (ι.symm x) ≠ 0 := hderiv _ hz
    have hdf : df x = ι.symm.toContinuousLinearEquiv.trans
        ((mulLeftRealCLE (deriv f (ι.symm x)) hc).trans ι.toContinuousLinearEquiv) := by
      simp [df, hc]
    have htfae := (df x).conformal_dilatation_tfae
    have hex : ∃ c : ℝ, 0 < c ∧ ∀ v, ‖df x v‖ = c * ‖v‖ :=
      ⟨‖deriv f (ι.symm x)‖, norm_pos_iff.mpr hc, fun v ↦ by simp [hdf]⟩
    exact ⟨((htfae.out 5 1).mp hex : (df x).outerDilatation = 1).le,
      ((htfae.out 5 2).mp hex : (df x).innerDilatation = 1).le⟩

/-- `Complex.orthonormalBasisOneI.repr` maps `openAnnulusAt c r₁ r₂` onto
`Metric.sphericalRing r₁ r₂ (Complex.orthonormalBasisOneI.repr c)`. -/
theorem image_orthonormalBasisOneI_openAnnulusAt (c : ℂ) (r₁ r₂ : ℝ) :
    orthonormalBasisOneI.repr '' openAnnulusAt c r₁ r₂ =
      Metric.sphericalRing r₁ r₂ (orthonormalBasisOneI.repr c) := by
  let ι := orthonormalBasisOneI.repr
  ext x; simp only [mem_image, mem_openAnnulusAt, Metric.mem_sphericalRing_iff, dist_eq_norm]
  refine ⟨fun ⟨z, hz, hx⟩ ↦ hx ▸ by simpa [← map_sub, ι.norm_map] using hz,
    fun hx ↦ ⟨ι.symm x, ?_, ι.apply_symm_apply x⟩⟩
  rwa [← ι.norm_map (ι.symm x - c), map_sub, ι.apply_symm_apply]

/-- **Schottky's Theorem for Concentric Annuli**: for `0 < r₁ < r₂` and `0 < s₁ < s₂`,
`openAnnulusAt c₁ r₁ r₂` and `openAnnulusAt c₂ s₁ s₂` are biholomorphically equivalent iff
`r₂ / r₁ = s₂ / s₁`. -/
theorem isBiholomorphicEquiv_openAnnulusAt_iff {c₁ c₂ : ℂ} {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    IsBiholomorphicEquiv (openAnnulusAt c₁ r₁ r₂) (openAnnulusAt c₂ s₁ s₂) ↔
      r₂ / r₁ = s₂ / s₁ := by
  rw [isBiholomorphicEquiv_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hratio ↦ ?_⟩
  · have hqc := hf.isQuasiconformalMapOn_one (isOpen_openAnnulusAt c₁ r₁ r₂)
    rw [image_orthonormalBasisOneI_openAnnulusAt, image_orthonormalBasisOneI_openAnnulusAt] at hqc
    exact (MeasureTheory.exists_isQuasiconformalMapOn_one_sphericalRing_iff (n := 2)
      (by omega) hr₁ hr hs₁ hs).mp ⟨_, hqc⟩
  · let a : ℝ := s₁ / r₁
    have ha : 0 < a := div_pos hs₁ hr₁
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hs₂_eq : a * r₂ = s₂ := by
      calc a * r₂ = s₁ * (r₂ / r₁) := by dsimp [a]; ring
        _ = s₁ * (s₂ / s₁) := by rw [hratio]
        _ = s₂ := mul_div_cancel₀ s₂ hs₁.ne'
    let f : ℂ → ℂ := fun z ↦ c₂ + (a : ℂ) * (z - c₁)
    let g : ℂ → ℂ := fun w ↦ c₁ + (a : ℂ)⁻¹ * (w - c₂)
    refine ⟨f, IsBiholomorphicOn.of_inv (g := g)
      (((differentiableOn_id.sub (differentiableOn_const c₁)).const_mul _).const_add c₂)
      (((differentiableOn_id.sub (differentiableOn_const c₂)).const_mul _).const_add c₁)
      (fun z hz ↦ ?_) (fun w hw ↦ ?_)
      (fun z _ ↦ by simp [f, g, inv_mul_cancel_left₀ ha_ne])
      (fun w _ ↦ by simp [f, g, mul_inv_cancel_left₀ ha_ne])⟩
    · rw [mem_openAnnulusAt] at hz ⊢
      have hnorm : ‖f z - c₂‖ = a * ‖z - c₁‖ := by simp [f, Complex.norm_real, abs_of_pos ha]
      rw [hnorm]
      exact ⟨(div_mul_cancel₀ s₁ hr₁.ne').symm.trans_lt (mul_lt_mul_of_pos_left hz.1 ha),
        (mul_lt_mul_of_pos_left hz.2 ha).trans_eq hs₂_eq⟩
    · rw [mem_openAnnulusAt] at hw ⊢
      have hnorm : ‖g w - c₁‖ = a⁻¹ * ‖w - c₂‖ := by simp [g, Complex.norm_real, abs_of_pos ha]
      rw [hnorm]
      exact ⟨(lt_inv_mul_iff₀ ha).mpr (by simpa [a, div_mul_cancel₀ s₁ hr₁.ne'] using hw.1),
        (inv_mul_lt_iff₀ ha).mpr (hs₂_eq ▸ hw.2)⟩

/-! ### 2. Conformal Disks, Conformal Annuli, and Ring Modulus -/

/-- A subset `U ⊆ ℂ` is a **conformal disk** if it is biholomorphic onto `Metric.ball (0 : ℂ) 1`. -/
def IsConformalDisk (U : Set ℂ) : Prop := ∃ f : ℂ → ℂ, IsBiholomorphicOn f U (ball 0 1)

/-- Definitional unfolding of `Complex.IsConformalDisk`. -/
theorem isConformalDisk_def (U : Set ℂ) :
    IsConformalDisk U = ∃ f : ℂ → ℂ, IsBiholomorphicOn f U (ball 0 1) := by rfl

/-- Equivalence characterization of `Complex.IsConformalDisk`. -/
@[simp, grind =] theorem isConformalDisk_iff {U : Set ℂ} :
    IsConformalDisk U ↔ ∃ f : ℂ → ℂ, IsBiholomorphicOn f U (ball 0 1) := by rfl

/-- Every conformal disk in `ℂ` is open. -/
theorem IsConformalDisk.isOpen {U : Set ℂ} (hU : IsConformalDisk U) : IsOpen U :=
  let ⟨_, hf⟩ := hU; hf.isOpen_iff.mpr isOpen_ball

/-- Every conformal disk in `ℂ` is nonempty. -/
theorem IsConformalDisk.nonempty {U : Set ℂ} (hU : IsConformalDisk U) : U.Nonempty := by
  obtain ⟨_, hf⟩ := hU
  obtain ⟨z, hz, -⟩ := (isBiholomorphicOn_iff.mp hf).2.1.surjOn (mem_ball_self zero_lt_one)
  exact ⟨z, hz⟩

private lemma isSimplyConnected_ball_complex {c : ℂ} {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (ball c r) := by
  have : ContractibleSpace (ball c r) := (convex_ball c r).contractibleSpace ⟨c, mem_ball_self hr⟩
  exact inferInstanceAs (SimplyConnectedSpace (ball c r))

/-- Every conformal disk in `ℂ` is simply connected. -/
theorem IsConformalDisk.isSimplyConnected {U : Set ℂ} (hU : IsConformalDisk U) :
    IsSimplyConnected U := by
  obtain ⟨_, hf⟩ := hU; obtain ⟨hgd, hgbij, -⟩ := isBiholomorphicOn_iff.mp hf.symm
  exact hgbij.image_eq ▸ TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn
    isOpen_ball (isSimplyConnected_ball_complex zero_lt_one) hgd hgbij.injOn

/-- Every conformal disk in `ℂ` is connected. -/
theorem IsConformalDisk.isConnected {U : Set ℂ} (hU : IsConformalDisk U) : IsConnected U :=
  hU.isSimplyConnected.isPathConnected.isConnected

/-- Every conformal disk in `ℂ` equals its filled hull (`TauCeti.filledHull U = U`). -/
theorem IsConformalDisk.filledHull_eq {U : Set ℂ} (hU : IsConformalDisk U) :
    TauCeti.filledHull U = U :=
  Subset.antisymm (hU.isSimplyConnected.filledHull_subset hU.isOpen) TauCeti.subset_filledHull

/-- No conformal disk equals `Set.univ` (by Liouville's theorem). -/
theorem IsConformalDisk.ne_univ {U : Set ℂ} (hU : IsConformalDisk U) : U ≠ univ := by
  rintro rfl; obtain ⟨f, hf⟩ := hU; obtain ⟨hfd, hbij, -⟩ := isBiholomorphicOn_iff.mp hf
  have hbdd : IsBounded (range f) := by rw [← image_univ, hbij.image_eq]; exact isBounded_ball
  obtain ⟨c, hc⟩ := (differentiableOn_univ.mp hfd).exists_const_forall_eq_of_bounded hbdd
  exact zero_ne_one (hbij.injOn (mem_univ 0) (mem_univ 1) ((hc 0).trans (hc 1).symm))

/-- Every open ball `Metric.ball c r` (`0 < r`) in `ℂ` is a conformal disk. -/
theorem isConformalDisk_ball (c : ℂ) {r : ℝ} (hr : 0 < r) : IsConformalDisk (ball c r) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨fun z ↦ (z - c) / r, IsBiholomorphicOn.of_inv (g := fun w ↦ c + r * w)
    ((differentiableOn_id.sub (differentiableOn_const c)).div_const _)
    ((differentiableOn_id.const_mul _).const_add c) (fun z hz ↦ ?_) (fun w hw ↦ ?_)
    (fun _ _ ↦ by dsimp; rw [mul_div_cancel₀ _ hr_ne]; ring)
    (fun _ _ ↦ by dsimp; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr_ne])⟩
  · rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (div_lt_one hr).mpr hz
  · rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hw

/-- The open unit disk `Metric.ball (0 : ℂ) 1` is a conformal disk. -/
theorem isConformalDisk_unitBall : IsConformalDisk (ball 0 1) :=
  ⟨id, isBiholomorphicOn_id (ball 0 1)⟩

/-- Biholomorphic invariance of `Complex.IsConformalDisk`. -/
theorem IsBiholomorphicOn.isConformalDisk_iff {f : ℂ → ℂ} {U V : Set ℂ}
    (hf : IsBiholomorphicOn f U V) : IsConformalDisk U ↔ IsConformalDisk V :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g ∘ Function.invFunOn f U, hg.comp hf.symm⟩,
    fun ⟨g, hg⟩ ↦ ⟨g ∘ f, hg.comp hf⟩⟩

/-- **Riemann Mapping Characterization**: `U ⊆ ℂ` is a conformal disk iff open, nonempty, simply
connected, and `U ≠ Set.univ`. -/
theorem isConformalDisk_iff_isSimplyConnected {U : Set ℂ} :
    IsConformalDisk U ↔ IsOpen U ∧ U.Nonempty ∧ IsSimplyConnected U ∧ U ≠ univ := by
  refine ⟨fun hU ↦ ⟨hU.isOpen, hU.nonempty, hU.isSimplyConnected, hU.ne_univ⟩,
    fun ⟨hUo, _, hUsc, hUne⟩ ↦ ?_⟩
  obtain ⟨f, hbij, hfd, -⟩ := TauCeti.exists_bijOn_differentiableOn_invFunOn_of_isSimplyConnected
    hUo hUsc hUne isOpen_ball (isSimplyConnected_ball_complex zero_lt_one)
    isConformalDisk_unitBall.ne_univ
  exact ⟨f, (isBiholomorphicOn_iff_of_isOpen hUo).mpr ⟨hfd, hbij⟩⟩

/-- **Basepoint Homogeneity**: for any conformal disk `U` and `z₁ ∈ U`, there exists `φ`
biholomorphic from `U` onto `Metric.ball 0 1` with `φ z₁ = 0`. -/
theorem IsConformalDisk.exists_isBiholomorphicOn_apply_eq_zero {U : Set ℂ}
    (hU : IsConformalDisk U) {z₁ : ℂ} (hz₁ : z₁ ∈ U) :
    ∃ φ : ℂ → ℂ, IsBiholomorphicOn φ U (ball 0 1) ∧ φ z₁ = 0 := by
  obtain ⟨f, hf⟩ := hU
  obtain ⟨ψ, hψ_bij, hψ_diff, _, hψ_zero⟩ :=
    TauCeti.exists_bijOn_self_apply_eq_of_isSimplyConnected isOpen_ball
      (isSimplyConnected_ball_complex zero_lt_one)
      ((isBiholomorphicOn_iff.mp hf).2.1.mapsTo hz₁) (mem_ball_self zero_lt_one)
  exact ⟨ψ ∘ f, ((isBiholomorphicOn_iff_of_isOpen isOpen_ball).mpr ⟨hψ_diff, hψ_bij⟩).comp hf,
    hψ_zero⟩

/-- Positive witness for `Complex.IsConformalDisk`. -/
theorem exists_isConformalDisk : ∃ U : Set ℂ, IsConformalDisk U :=
  ⟨ball 0 1, isConformalDisk_unitBall⟩

/-- `Set.univ : Set ℂ` is not a conformal disk. -/
theorem not_isConformalDisk_univ : ¬ IsConformalDisk (univ : Set ℂ) := fun h ↦ h.ne_univ rfl

/-- Negative witness for `Complex.IsConformalDisk`. -/
theorem exists_not_isConformalDisk : ∃ U : Set ℂ, ¬ IsConformalDisk U :=
  ⟨univ, not_isConformalDisk_univ⟩

/-- `A ⊆ ℂ` is a **conformal annulus with radii `(r₁, r₂)`** if `0 < r₁ < r₂` and
`openAnnulusAt 0 r₁ r₂` maps biholomorphically onto `A`. -/
def IsConformalAnnulusWith (A : Set ℂ) (r₁ r₂ : ℝ) : Prop :=
  0 < r₁ ∧ r₁ < r₂ ∧ ∃ f : ℂ → ℂ, IsBiholomorphicOn f (openAnnulusAt 0 r₁ r₂) A

/-- Definitional unfolding of `Complex.IsConformalAnnulusWith`. -/
theorem isConformalAnnulusWith_def (A : Set ℂ) (r₁ r₂ : ℝ) :
    IsConformalAnnulusWith A r₁ r₂ =
      (0 < r₁ ∧ r₁ < r₂ ∧ ∃ f : ℂ → ℂ, IsBiholomorphicOn f (openAnnulusAt 0 r₁ r₂) A) := by rfl

/-- Equivalence characterization of `Complex.IsConformalAnnulusWith`. -/
@[simp, grind =] theorem isConformalAnnulusWith_iff {A : Set ℂ} {r₁ r₂ : ℝ} :
    IsConformalAnnulusWith A r₁ r₂ ↔
      0 < r₁ ∧ r₁ < r₂ ∧ ∃ f : ℂ → ℂ, IsBiholomorphicOn f (openAnnulusAt 0 r₁ r₂) A := by rfl

/-- `A ⊆ ℂ` is a **conformal annulus** if `IsConformalAnnulusWith A r₁ r₂` holds for some radii. -/
def IsConformalAnnulus (A : Set ℂ) : Prop := ∃ r₁ r₂ : ℝ, IsConformalAnnulusWith A r₁ r₂

/-- Definitional unfolding of `Complex.IsConformalAnnulus`. -/
theorem isConformalAnnulus_def (A : Set ℂ) :
    IsConformalAnnulus A = ∃ r₁ r₂ : ℝ, IsConformalAnnulusWith A r₁ r₂ := by rfl

/-- Equivalence characterization of `Complex.IsConformalAnnulus`. -/
@[simp, grind =] theorem isConformalAnnulus_iff {A : Set ℂ} :
    IsConformalAnnulus A ↔ ∃ r₁ r₂ : ℝ, IsConformalAnnulusWith A r₁ r₂ := by rfl

/-- Every conformal annulus with radii `(r₁, r₂)` is open. -/
theorem IsConformalAnnulusWith.isOpen {A : Set ℂ} {r₁ r₂ : ℝ}
    (hA : IsConformalAnnulusWith A r₁ r₂) : IsOpen A :=
  let ⟨_, _, _, hf⟩ := hA; hf.isOpen_iff.mp (isOpen_openAnnulusAt 0 r₁ r₂)

/-- Every conformal annulus with radii `(r₁, r₂)` is connected. -/
theorem IsConformalAnnulusWith.isConnected {A : Set ℂ} {r₁ r₂ : ℝ}
    (hA : IsConformalAnnulusWith A r₁ r₂) : IsConnected A := by
  obtain ⟨hr₁, hr, f, hf⟩ := hA; obtain ⟨hfd, hbij, -⟩ := isBiholomorphicOn_iff.mp hf
  exact hbij.image_eq ▸ (isConnected_openAnnulusAt hr₁.le hr).image f hfd.continuousOn

/-- Every conformal annulus is open. -/
theorem IsConformalAnnulus.isOpen {A : Set ℂ} (hA : IsConformalAnnulus A) : IsOpen A :=
  let ⟨_, _, h⟩ := hA; h.isOpen

/-- Every conformal annulus is connected. -/
theorem IsConformalAnnulus.isConnected {A : Set ℂ} (hA : IsConformalAnnulus A) : IsConnected A :=
  let ⟨_, _, h⟩ := hA; h.isConnected

/-- Every conformal annulus is nonempty. -/
theorem IsConformalAnnulus.nonempty {A : Set ℂ} (hA : IsConformalAnnulus A) : A.Nonempty :=
  hA.isConnected.nonempty

/-- Unpack `IsConformalAnnulus A` into radii `0 < r₁ < r₂` and a biholomorphism `g`. -/
theorem IsConformalAnnulus.exists_isBiholomorphicOn {A : Set ℂ} (hA : IsConformalAnnulus A) :
    ∃ (r₁ r₂ : ℝ) (g : ℂ → ℂ),
      0 < r₁ ∧ r₁ < r₂ ∧ IsBiholomorphicOn g (openAnnulusAt 0 r₁ r₂) A := by
  obtain ⟨r₁, r₂, hr₁, hr, g, hg⟩ := hA; exact ⟨r₁, r₂, g, hr₁, hr, hg⟩

/-- Every concentric open annulus `openAnnulusAt c r₁ r₂` (`0 < r₁ < r₂`) has radii `(r₁, r₂)`. -/
theorem isConformalAnnulusWith_openAnnulusAt (c : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsConformalAnnulusWith (openAnnulusAt c r₁ r₂) r₁ r₂ :=
  ⟨hr₁, hr, fun z ↦ c + z, IsBiholomorphicOn.of_inv (g := fun w ↦ w - c)
    (differentiableOn_id.const_add c) (differentiableOn_id.sub (differentiableOn_const c))
    (fun z hz ↦ by simpa [mem_openAnnulusAt] using hz)
    (fun w hw ↦ by simpa [mem_openAnnulusAt] using hw)
    (fun _ _ ↦ by dsimp; ring) (fun _ _ ↦ by dsimp; ring)⟩

/-- Every concentric open annulus `openAnnulusAt c r₁ r₂` (`0 < r₁ < r₂`) is a conformal annulus. -/
theorem isConformalAnnulus_openAnnulusAt (c : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsConformalAnnulus (openAnnulusAt c r₁ r₂) :=
  ⟨r₁, r₂, isConformalAnnulusWith_openAnnulusAt c hr₁ hr⟩

/-- For `0 < r₁ < r₂`, the center `c` lies in `TauCeti.filledHull (openAnnulusAt c r₁ r₂)`. -/
theorem center_mem_filledHull_openAnnulusAt (c : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    c ∈ TauCeti.filledHull (openAnnulusAt c r₁ r₂) := by
  let ρ := (r₁ + r₂) / 2
  have hρ : ρ ∈ Ioo r₁ r₂ := ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  have hρ_pos : 0 < ρ := hr₁.trans hρ.1
  exact TauCeti.subset_filledHull_of_frontier_subset isBounded_closedBall
    ((frontier_closedBall c hρ_pos.ne').trans_subset (sphere_subset_openAnnulusAt hρ))
    (mem_closedBall_self hρ_pos.le)

/-- For `0 < r₁ < r₂`, `openAnnulusAt c r₁ r₂` is not simply connected. -/
theorem not_isSimplyConnected_openAnnulusAt (c : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ¬ IsSimplyConnected (openAnnulusAt c r₁ r₂) := fun hsc ↦ by
  have hmem := hsc.filledHull_subset (isOpen_openAnnulusAt c r₁ r₂)
    (center_mem_filledHull_openAnnulusAt c hr₁ hr)
  rw [mem_openAnnulusAt, sub_self, norm_zero] at hmem; linarith [hmem.1]

/-- No conformal annulus in `ℂ` is simply connected. -/
theorem IsConformalAnnulus.not_isSimplyConnected {A : Set ℂ} (hA : IsConformalAnnulus A) :
    ¬ IsSimplyConnected A := by
  have hAo : IsOpen A := hA.isOpen
  obtain ⟨r₁, r₂, hr₁, hr, f, hf⟩ := hA; intro hsc
  obtain ⟨hgd, hgbij, -⟩ := isBiholomorphicOn_iff.mp hf.symm
  exact not_isSimplyConnected_openAnnulusAt 0 hr₁ hr
    (hgbij.image_eq ▸ TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn
      hAo hsc hgd hgbij.injOn)

/-- No conformal annulus in `ℂ` is a conformal disk. -/
theorem IsConformalAnnulus.not_isConformalDisk {A : Set ℂ} (hA : IsConformalAnnulus A) :
    ¬ IsConformalDisk A := fun hD ↦ hA.not_isSimplyConnected hD.isSimplyConnected

/-- No open ball `Metric.ball c r` (`0 < r`) in `ℂ` is a conformal annulus. -/
theorem not_isConformalAnnulus_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ IsConformalAnnulus (ball c r) := fun hA ↦ hA.not_isConformalDisk (isConformalDisk_ball c hr)

/-- Positive witness for `Complex.IsConformalAnnulus`. -/
theorem exists_isConformalAnnulus : ∃ A : Set ℂ, IsConformalAnnulus A :=
  ⟨openAnnulusAt 0 1 2, isConformalAnnulus_openAnnulusAt 0 zero_lt_one one_lt_two⟩

/-- Negative witness for `Complex.IsConformalAnnulus`. -/
theorem exists_not_isConformalAnnulus : ∃ A : Set ℂ, ¬ IsConformalAnnulus A :=
  ⟨ball 0 1, not_isConformalAnnulus_ball 0 zero_lt_one⟩

/-- Biholomorphic pushforward of `Complex.IsConformalAnnulusWith`. -/
theorem IsBiholomorphicOn.isConformalAnnulusWith {f : ℂ → ℂ} {A B : Set ℂ} {r₁ r₂ : ℝ}
    (hf : IsBiholomorphicOn f A B) (hA : IsConformalAnnulusWith A r₁ r₂) :
    IsConformalAnnulusWith B r₁ r₂ := let ⟨hr₁, hr, g, hg⟩ := hA; ⟨hr₁, hr, f ∘ g, hf.comp hg⟩

/-- Biholomorphic invariance of `Complex.IsConformalAnnulus`. -/
theorem IsBiholomorphicOn.isConformalAnnulus_iff {f : ℂ → ℂ} {A B : Set ℂ}
    (hf : IsBiholomorphicOn f A B) : IsConformalAnnulus A ↔ IsConformalAnnulus B :=
  ⟨fun ⟨r₁, r₂, hA⟩ ↦ ⟨r₁, r₂, hf.isConformalAnnulusWith hA⟩,
    fun ⟨r₁, r₂, hB⟩ ↦ ⟨r₁, r₂, hf.symm.isConformalAnnulusWith hB⟩⟩

/-- **Ring Modulus** $\mathrm{Mod}(A) = (2\pi)^{-1} \log(r_2 / r_1)$ of a conformal annulus,
taking the value `0` when `A` is not a conformal annulus. -/
noncomputable def ringModulus (A : Set ℂ) : ℝ :=
  @dite ℝ (IsConformalAnnulus A) (Classical.propDecidable _)
    (fun h ↦ (2 * π)⁻¹ *
      Real.log ((isConformalAnnulus_iff.mp h).choose_spec.choose /
        (isConformalAnnulus_iff.mp h).choose))
    (fun _ ↦ 0)

/-- Definitional unfolding of `Complex.ringModulus`. -/
theorem ringModulus_def (A : Set ℂ) :
    ringModulus A = @dite ℝ (IsConformalAnnulus A) (Classical.propDecidable _)
      (fun h ↦ (2 * π)⁻¹ *
        Real.log ((isConformalAnnulus_iff.mp h).choose_spec.choose /
          (isConformalAnnulus_iff.mp h).choose))
      (fun _ ↦ 0) := by rfl

/-- Outside the class of conformal annuli, `Complex.ringModulus` vanishes. -/
theorem ringModulus_of_not_isConformalAnnulus {A : Set ℂ} (hA : ¬ IsConformalAnnulus A) :
    ringModulus A = 0 := by rw [ringModulus_def, dite_eq_right_of_eq_false (eq_false hA)]

/-- **Well-definedness of Ring Modulus**: if `IsConformalAnnulusWith A r₁ r₂`, then
`ringModulus A = (2 * Real.pi)⁻¹ * Real.log (r₂ / r₁)`. -/
theorem ringModulus_eq_of_isConformalAnnulusWith {A : Set ℂ} {r₁ r₂ : ℝ}
    (hA : IsConformalAnnulusWith A r₁ r₂) :
    ringModulus A = (2 * π)⁻¹ * Real.log (r₂ / r₁) := by
  have hex : IsConformalAnnulus A := ⟨r₁, r₂, hA⟩
  rw [ringModulus_def, dite_eq_left_of_eq_true (eq_true hex)]
  set s₁ := (isConformalAnnulus_iff.mp hex).choose
  set s₂ := (isConformalAnnulus_iff.mp hex).choose_spec.choose
  obtain ⟨hs₁, hs_lt, g, hg⟩ := (isConformalAnnulus_iff.mp hex).choose_spec.choose_spec
  obtain ⟨hr₁, hr, f, hf⟩ := hA
  have hequiv : IsBiholomorphicEquiv (openAnnulusAt 0 s₁ s₂) (openAnnulusAt 0 r₁ r₂) :=
    isBiholomorphicEquiv_iff.mpr ⟨Function.invFunOn f (openAnnulusAt 0 r₁ r₂) ∘ g, hf.symm.comp hg⟩
  rw [(isBiholomorphicEquiv_openAnnulusAt_iff hs₁ hs_lt hr₁ hr).mp hequiv]

/-- For `0 < r₁ < r₂`, `ringModulus (openAnnulusAt c r₁ r₂) = (2 * π)⁻¹ * Real.log (r₂ / r₁)`. -/
@[simp] theorem ringModulus_openAnnulusAt (c : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ringModulus (openAnnulusAt c r₁ r₂) = (2 * π)⁻¹ * Real.log (r₂ / r₁) :=
  ringModulus_eq_of_isConformalAnnulusWith (isConformalAnnulusWith_openAnnulusAt c hr₁ hr)

/-- Every conformal annulus has strictly positive ring modulus. -/
theorem IsConformalAnnulus.ringModulus_pos {A : Set ℂ} (hA : IsConformalAnnulus A) :
    0 < ringModulus A := by
  obtain ⟨r₁, r₂, h⟩ := hA; rw [ringModulus_eq_of_isConformalAnnulusWith h]
  exact mul_pos (inv_pos.mpr (by positivity)) (Real.log_pos ((one_lt_div h.1).mpr h.2.1))

/-- Strict positivity of `Complex.ringModulus` implies that `A` is a conformal annulus. -/
theorem isConformalAnnulus_of_ringModulus_pos {A : Set ℂ} (h : 0 < ringModulus A) :
    IsConformalAnnulus A := by
  by_contra hA; exact (ringModulus_of_not_isConformalAnnulus hA ▸ h).false

/-- `0 < ringModulus A` holds if and only if `A` is a conformal annulus. -/
@[simp, grind =] theorem ringModulus_pos_iff {A : Set ℂ} :
    0 < ringModulus A ↔ IsConformalAnnulus A :=
  ⟨isConformalAnnulus_of_ringModulus_pos, IsConformalAnnulus.ringModulus_pos⟩

/-- `Complex.ringModulus` is nonnegative for every subset `A ⊆ ℂ`. -/
theorem ringModulus_nonneg (A : Set ℂ) : 0 ≤ ringModulus A := by
  by_cases hA : IsConformalAnnulus A
  · exact hA.ringModulus_pos.le
  · simp [ringModulus_of_not_isConformalAnnulus hA]

/-- **Conformal Invariance of Ring Modulus**: biholomorphic images have equal `ringModulus`. -/
theorem IsBiholomorphicOn.ringModulus_eq {f : ℂ → ℂ} {A B : Set ℂ}
    (hf : IsBiholomorphicOn f A B) : ringModulus A = ringModulus B := by
  by_cases hA : IsConformalAnnulus A
  · obtain ⟨r₁, r₂, hAr⟩ := hA
    rw [ringModulus_eq_of_isConformalAnnulusWith hAr,
      ringModulus_eq_of_isConformalAnnulusWith (hf.isConformalAnnulusWith hAr)]
  · rw [ringModulus_of_not_isConformalAnnulus hA,
      ringModulus_of_not_isConformalAnnulus (mt hf.isConformalAnnulus_iff.mpr hA)]

/-- Biholomorphically equivalent subsets of `ℂ` have equal ring modulus. -/
theorem IsBiholomorphicEquiv.ringModulus_eq {A B : Set ℂ} (h : IsBiholomorphicEquiv A B) :
    ringModulus A = ringModulus B := let ⟨_, hf⟩ := isBiholomorphicEquiv_iff.mp h; hf.ringModulus_eq

end Complex
