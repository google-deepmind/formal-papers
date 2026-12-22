/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.FugledeExtension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The Fuglede–Jorgensen–Pedersen Correspondence

Establishes the forward and converse Fuglede–Jorgensen–Pedersen spectral-set correspondence for
commuting self-adjoint momentum extensions on open subsets $\Omega \subseteq \mathbb{R}^d$:

1. **Forward Fuglede–Jorgensen–Pedersen theorem** (requiring only `IsOpen Ω`): every Lebesgue
   spectrum $\Lambda$ of $\Omega$ determines a unique commuting momentum extension
   `momentumExtensionOfSpectrum hΛ` whose coordinate domains contain
   $\{e_\lambda : \lambda \in \Lambda\}$ with $H_j e_\lambda = \lambda_j e_\lambda$ and joint
   eigenvalue spectrum $\Lambda$.
2. **Converse Fuglede–Jorgensen–Pedersen theorem** (connected open $\Omega$,
   $0 < \mathrm{vol}(\Omega) < \infty$): a reproducing-kernel Hilbert space argument on spectral
   cutoff subspaces $V_R$ yields `hasLebesgueSpectrum_jointEigenvalueSpectrum_of_isConnected`,
   `hasMomentumExtensionProperty_iff_isSpectralSet_of_isConnected`, the canonical bijections
   `lebesgueSpectrumEquivCommutingMomentumExtension` and `lebesgueSpectrumEquivJointSpectrum`, and
   `topologicalClosure_iSup_jointEigenspace_eq_top`.

## Main declarations

* `MeasureTheory.inner_coreMomentumOp_posExpCharLp`,
  `MeasureTheory.momentumExtensionOfSpectrum`,
  `MeasureTheory.posExpCharLp_mem_momentumExtensionOfSpectrum`,
  `MeasureTheory.isCommutingMomentumExtension_momentumExtensionOfSpectrum`,
  `MeasureTheory.jointEigenvalueSpectrum_momentumExtensionOfSpectrum`,
  `MeasureTheory.eq_momentumExtensionOfSpectrum_of_eigenvalues`,
  `MeasureTheory.existsUnique_isCommutingMomentumExtension_of_hasLebesgueSpectrum`,
  `MeasureTheory.hasMomentumExtensionProperty_of_hasLebesgueSpectrum`,
  `MeasureTheory.hasMomentumExtensionProperty_of_isSpectralSet`
* `MeasureTheory.hasLebesgueSpectrum_jointEigenvalueSpectrum_of_isConnected`,
  `MeasureTheory.hasMomentumExtensionProperty_iff_isSpectralSet_of_isConnected`,
  `MeasureTheory.setOf_hasLebesgueSpectrum_eq_setOf_jointEigenvalueSpectrum`,
  `MeasureTheory.lebesgueSpectrumEquivCommutingMomentumExtension`,
  `MeasureTheory.lebesgueSpectrumEquivJointSpectrum`,
  `MeasureTheory.topologicalClosure_iSup_jointEigenspace_eq_top`

## References

* Dorin Ervin Dutkay, Palle E. T. Jorgensen, *The momentum operator on a union of intervals and
  the Fuglede conjecture*, arXiv:2301.11377 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace LinearPMap
  Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Forward Fuglede–Jorgensen–Pedersen theorem and uniqueness -/

section ForwardFJP

variable {d : ℕ}

private lemma l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : _ → ℂ) x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def]
  change Complex.reCLM (∫ x, ⟪(f : _ → ℂ) x, (f : _ → ℂ) x⟫_ℂ ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  exact integral_congr_ae <| Eventually.of_forall fun x ↦
    inner_self_eq_norm_sq (𝕜 := ℂ) ((f : _ → ℂ) x)

/-- Integration-by-parts eigenvalue pairing of `coreMomentumOp Ω j` against `posExpCharLp Ω lam`. -/
theorem inner_coreMomentumOp_posExpCharLp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤) (lam : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (u : (coreMomentumOp Ω j).domain) :
    ⟪coreMomentumOp Ω j u, posExpCharLp Ω lam⟫_ℂ =
      ⟪(u : Lp ℂ 2 (volume.restrict Ω)), (lam j : ℂ) • posExpCharLp Ω lam⟫_ℂ := by
  obtain ⟨φ, hφ_diff, hφ_comp, hφ_supp, hφ_ae⟩ :=
    (mem_coreMomentumOp_domain_iff hopen j (u : _)).mp u.property
  obtain ⟨hf_d, hcore_ae⟩ := coreMomentumOp_apply_ae hopen j hφ_diff hφ_comp hφ_supp hφ_ae
  change ⟪coreMomentumOp Ω j ⟨(u : _), hf_d⟩, posExpCharLp Ω lam⟫_ℂ = _
  let v := EuclideanSpace.single j (1 : ℝ)
  let c : ℂ := (2 * Real.pi * Complex.I)⁻¹
  let sφ : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ star (φ y)
  have hc_conj : starRingEnd ℂ c = -c := by simp [c, map_ofNat]
  have hsφ_diff : ContDiff ℝ (⊤ : ℕ∞) sφ := Complex.conjCLE.contDiff.comp hφ_diff
  have hsφ_comp : HasCompactSupport sφ := hφ_comp.comp_left (star_zero (R := ℂ))
  have hd_sφ (x) : star (lineDeriv ℝ φ x v) = fderiv ℝ sφ x v := by
    rw [(hφ_diff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    simpa [Function.comp_def, sφ] using (congrArg (fun L ↦ L v)
      ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp x
        ((hφ_diff.differentiable (by simp) x).hasFDerivAt)).fderiv).symm
  rw [inner_smul_right, L2.inner_def, L2.inner_def]
  have hL : ∫ x in Ω, ⟪(coreMomentumOp Ω j ⟨(u : _), hf_d⟩ : _ → ℂ) x,
      (posExpCharLp Ω lam : _ → ℂ) x⟫_ℂ ∂volume =
      (-c) * ∫ x, fderiv ℝ sφ x v * posExpChar lam x ∂volume := by
    rw [← integral_const_mul]
    trans ∫ x in Ω, (-c) * (fderiv ℝ sφ x v * posExpChar lam x) ∂volume
    · refine integral_congr_ae ?_
      filter_upwards [hcore_ae, posExpCharLp_ae_eq hfin lam] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, map_mul, hc_conj, ← Complex.star_def, hd_sφ]; ring
    · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
        rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ sφ) fun hc ↦
          hxΩ (hφ_supp ((tsupport_fderiv_subset ℝ).trans
            (tsupport_comp_subset (star_zero (R := ℂ)) φ) hc)), zero_apply, zero_mul, mul_zero]
  have hR : ∫ x in Ω, ⟪((u : Lp ℂ 2 (volume.restrict Ω)) : _ → ℂ) x,
      (posExpCharLp Ω lam : _ → ℂ) x⟫_ℂ ∂volume = ∫ x, sφ x * posExpChar lam x ∂volume := by
    trans ∫ x in Ω, sφ x * posExpChar lam x ∂volume
    · refine integral_congr_ae ?_
      filter_upwards [hφ_ae, posExpCharLp_ae_eq hfin lam] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm, ← Complex.star_def]
    · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
        rw [image_eq_zero_of_notMem_tsupport (f := sφ) fun hc ↦
          hxΩ (hφ_supp (tsupport_comp_subset (star_zero (R := ℂ)) φ hc)), zero_mul]
  have hd_pos (x) : fderiv ℝ (posExpChar lam) x v =
      (2 * Real.pi * Complex.I) * (lam j : ℂ) * posExpChar lam x := by
    rw [← ((contDiff_posExpChar lam).differentiable (by simp) x).lineDeriv_eq_fderiv,
      lineDeriv_posExpChar_single]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := sφ) (g := posExpChar lam) (v := v)
    ((((hsφ_diff.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous.mul
      (continuous_posExpChar lam)).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ ↦ L v)
        (hsφ_comp.fderiv ℝ) rfl).mul_right)
    ((hsφ_diff.continuous.mul (by simp_rw [hd_pos]; fun_prop)).integrable_of_hasCompactSupport
      hsφ_comp.mul_right)
    ((hsφ_diff.continuous.mul (continuous_posExpChar lam)).integrable_of_hasCompactSupport
      hsφ_comp.mul_right)
    (fun x _ ↦ hsφ_diff.differentiable (by simp) x)
    (fun x _ ↦ (contDiff_posExpChar lam).differentiable (by simp) x)
  simp_rw [hd_pos] at hibp
  have hneg : ∫ x, fderiv ℝ sφ x v * posExpChar lam x ∂volume =
      -((2 * Real.pi * Complex.I * (lam j : ℂ)) * ∫ x, sφ x * posExpChar lam x ∂volume) := by
    rw [← integral_const_mul, show (fun x ↦ 2 * Real.pi * Complex.I * (lam j : ℂ) *
      (sφ x * posExpChar lam x)) = fun x ↦ sφ x * (2 * Real.pi * Complex.I * (lam j : ℂ) *
      posExpChar lam x) from funext fun x ↦ by ring, hibp, neg_neg]
  rw [hL, hR, hneg]; dsimp only [c]
  field_simp [mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero]

/-- Diagonal operators in a common Hilbert basis with real eigenvalues strongly commute. -/
theorem stronglyCommute_diagonalPMap {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (ev₁ ev₂ : ι → ℝ) :
    (b.diagonalPMap fun m ↦ (ev₁ m : ℂ)).StronglyCommute
      (b.diagonalPMap fun m ↦ (ev₂ m : ℂ)) := by
  have h1 := b.isSelfAdjoint_diagonalPMap (c := fun m ↦ (ev₁ m : ℂ))
    (funext fun m ↦ Complex.conj_ofReal _)
  have h2 := b.isSelfAdjoint_diagonalPMap (c := fun m ↦ (ev₂ m : ℂ))
    (funext fun m ↦ Complex.conj_ofReal _)
  refine ((LinearPMap.stronglyCommute_tfae h1 h2).out 3 1).mp fun s t hs ht ↦ ?_
  rw [LinearPMap.realSpectralPVM_eq_eigenbasisPVM h1 b
      (fun i ↦ ⟨b.self_mem_diagonalPMap_domain _ i, b.diagonalPMap_apply_self _ i⟩),
    LinearPMap.realSpectralPVM_eq_eigenbasisPVM h2 b
      (fun i ↦ ⟨b.self_mem_diagonalPMap_domain _ i, b.diagonalPMap_apply_self _ i⟩)]
  refine ContinuousLinearMap.ext fun f ↦ b.repr.injective ?_
  ext i; rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  simp only [mul_apply_eq_comp, TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj]
  classical
  by_cases h1i : ev₁ i ∈ s <;> by_cases h2i : ev₂ i ∈ t <;> simp [h1i, h2i]

/-- Every Lebesgue spectrum `Λ` of `Ω` admits an orthonormal basis of normalized exponentials. -/
theorem hasLebesgueSpectrum_exists_basis {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : HasLebesgueSpectrum Ω Λ) :
    ∃ b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω)),
      ∀ l : Λ, b l = ((volume.real Ω).sqrt : ℂ)⁻¹ • posExpCharLp Ω l.val :=
  ((hasLebesgueSpectrum_def Ω Λ).mp hΛ).2.2.2

/-- The commuting self-adjoint momentum extension constructed from a Lebesgue spectrum
`hΛ : HasLebesgueSpectrum Ω Λ` by diagonalizing coordinate multiplication along the orthonormal
exponential basis `{|Ω|^{-1/2} e_λ : λ ∈ Λ}`. -/
def momentumExtensionOfSpectrum {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : HasLebesgueSpectrum Ω Λ) (j : Fin d) :
    Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  (Classical.choose (hasLebesgueSpectrum_exists_basis hΛ)).diagonalPMap fun l : Λ ↦ (l.val j : ℂ)

/-- Every exponential `posExpCharLp Ω l` (`l ∈ Λ`) is a joint eigenvector of
`momentumExtensionOfSpectrum hΛ` with eigenvalue `l`. -/
theorem posExpCharLp_mem_momentumExtensionOfSpectrum {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : HasLebesgueSpectrum Ω Λ) {lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ Λ) :
    posExpCharLp Ω lam ∈ jointEigenspace (momentumExtensionOfSpectrum hΛ) lam := by
  let b := Classical.choose (hasLebesgueSpectrum_exists_basis hΛ)
  have hc_ne : ((volume.real Ω).sqrt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (ENNReal.toReal_pos hΛ.volume_pos.ne' hΛ.volume_lt_top.ne)).ne'
  rw [show posExpCharLp Ω lam = ((volume.real Ω).sqrt : ℂ) • b ⟨lam, hlam⟩ by
    rw [Classical.choose_spec (hasLebesgueSpectrum_exists_basis hΛ) ⟨lam, hlam⟩,
      smul_smul, mul_inv_cancel₀ hc_ne, one_smul]]
  exact (jointEigenspace (momentumExtensionOfSpectrum hΛ) lam).smul_mem _
    (mem_jointEigenspace_iff.mpr fun j ↦
      ⟨b.self_mem_diagonalPMap_domain _ ⟨lam, hlam⟩, b.diagonalPMap_apply_self _ ⟨lam, hlam⟩⟩)

/-- **Fuglede–Jorgensen–Pedersen (forward direction)**: on any open set $\Omega$ admitting a
Lebesgue spectrum $\Lambda$ (without requiring connectedness), `momentumExtensionOfSpectrum hΛ`
is a commuting momentum extension. -/
theorem isCommutingMomentumExtension_momentumExtensionOfSpectrum
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hΛ : HasLebesgueSpectrum Ω Λ) :
    IsCommutingMomentumExtension Ω (momentumExtensionOfSpectrum hΛ) := by
  let b := Classical.choose (hasLebesgueSpectrum_exists_basis hΛ)
  have hb := Classical.choose_spec (hasLebesgueSpectrum_exists_basis hΛ)
  rw [isCommutingMomentumExtension_def]
  refine ⟨fun j ↦ b.isSelfAdjoint_diagonalPMap (funext fun l ↦ Complex.conj_ofReal _),
    fun j ↦ (b.le_diagonalPMap_iff _).mpr fun u l ↦ ?_,
    fun j k ↦ stronglyCommute_diagonalPMap b (fun l : Λ ↦ l.val j) (fun l : Λ ↦ l.val k)⟩
  rw [hb l, inner_smul_left, inner_smul_left]
  have hconj := congrArg (starRingEnd ℂ)
    (inner_coreMomentumOp_posExpCharLp hopen hΛ.volume_lt_top l.val j u)
  rw [inner_conj_symm, inner_conj_symm, inner_smul_left, Complex.conj_ofReal] at hconj
  rw [hconj]; ring

/-- The joint eigenvalue spectrum of `momentumExtensionOfSpectrum hΛ` equals `Λ`. -/
theorem jointEigenvalueSpectrum_momentumExtensionOfSpectrum
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : HasLebesgueSpectrum Ω Λ) :
    jointEigenvalueSpectrum (momentumExtensionOfSpectrum hΛ) = Λ := by
  let b := Classical.choose (hasLebesgueSpectrum_exists_basis hΛ)
  have hb := Classical.choose_spec (hasLebesgueSpectrum_exists_basis hΛ)
  have hSA j := b.isSelfAdjoint_diagonalPMap (c := fun l : Λ ↦ (l.val j : ℂ))
    (funext fun l ↦ Complex.conj_ofReal _)
  ext lam; rw [mem_jointEigenvalueSpectrum_iff]; constructor
  · intro hmem; by_contra hnot
    obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmem
    apply hf_ne; apply b.repr.injective; ext l
    rw [map_zero, FunLike.coe_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
    have hbl : b l ∈ jointEigenspace (momentumExtensionOfSpectrum hΛ) l.val := by
      rw [hb l]; exact (jointEigenspace _ l.val).smul_mem _
        (posExpCharLp_mem_momentumExtensionOfSpectrum hΛ l.property)
    exact Submodule.isOrtho_iff_inner_eq.mp
      (jointEigenspace_orthogonal (fun j ↦ (hSA j).isFormalAdjoint)
        (fun h : l.val = lam ↦ hnot (h ▸ l.property))) _ hbl _ hf_mem
  · intro hlam hbot
    exact posExpCharLp_ne_zero hΛ.volume_pos hΛ.volume_lt_top lam
      (by simpa [hbot] using posExpCharLp_mem_momentumExtensionOfSpectrum hΛ hlam)

/-- Uniqueness of the commuting momentum extension determined by a Lebesgue spectrum `Λ`:
any commuting momentum extension whose coordinate domains contain all exponentials
`posExpCharLp Ω lam` (`lam ∈ Λ`) equals `momentumExtensionOfSpectrum hΛ`. -/
theorem eq_momentumExtensionOfSpectrum_of_eigenvalues {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hΛ : HasLebesgueSpectrum Ω Λ)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H)
    (heig : ∀ lam ∈ Λ, ∀ j, posExpCharLp Ω lam ∈ (H j).domain) :
    H = momentumExtensionOfSpectrum hΛ := by
  let b := Classical.choose (hasLebesgueSpectrum_exists_basis hΛ)
  have hb := Classical.choose_spec (hasLebesgueSpectrum_exists_basis hΛ)
  funext j
  refine (hH.isSelfAdjoint j).eq_diagonalPMap (b := b)
    (lam := fun l : Λ ↦ (l.val j : ℂ)) fun l ↦ ?_
  have hmem := (jointEigenspace H l.val).smul_mem ((volume.real Ω).sqrt : ℂ)⁻¹
    ((posExpCharLp_mem_jointEigenspace_iff hopen hΛ.volume_lt_top hH l.val).mp
        (heig l.val l.property))
  rw [← hb l] at hmem; exact (mem_jointEigenspace_iff.mp hmem) j

/-- Every Lebesgue spectrum $\Lambda$ of an open set $\Omega$ uniquely determines a commuting
momentum extension $H$ whose coordinate domains contain $\{e_\lambda : \lambda \in \Lambda\}$
(with $H_j e_\lambda = \lambda_j e_\lambda$). -/
theorem existsUnique_isCommutingMomentumExtension_of_hasLebesgueSpectrum
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hΛ : HasLebesgueSpectrum Ω Λ) :
    ∃! H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω),
      IsCommutingMomentumExtension Ω H ∧
        ∀ lam ∈ Λ, posExpCharLp Ω lam ∈ jointEigenspace H lam :=
  ⟨momentumExtensionOfSpectrum hΛ,
    ⟨isCommutingMomentumExtension_momentumExtensionOfSpectrum hopen hΛ,
      fun _ hlam ↦ posExpCharLp_mem_momentumExtensionOfSpectrum hΛ hlam⟩,
    fun _ ⟨hH, heig⟩ ↦ eq_momentumExtensionOfSpectrum_of_eigenvalues hopen hΛ hH
      fun lam hlam j ↦ ((mem_jointEigenspace_iff.mp (heig lam hlam)) j).1⟩

theorem hasMomentumExtensionProperty_of_hasLebesgueSpectrum
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hΛ : HasLebesgueSpectrum Ω Λ) :
    HasMomentumExtensionProperty Ω :=
  (hasMomentumExtensionProperty_def Ω).mpr
    ⟨momentumExtensionOfSpectrum hΛ,
      isCommutingMomentumExtension_momentumExtensionOfSpectrum hopen hΛ⟩

theorem hasMomentumExtensionProperty_of_isSpectralSet {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hspec : IsSpectralSet Ω) : HasMomentumExtensionProperty Ω := by
  obtain ⟨Λ, hΛ⟩ := exists_hasLebesgueSpectrum_iff_isSpectralSet.mpr hspec
  exact hasMomentumExtensionProperty_of_hasLebesgueSpectrum hopen hΛ

end ForwardFJP

/-! ### 2. Converse Fuglede–Jorgensen–Pedersen theorem and canonical bijections -/

section ConverseFJP

open TauCeti (BoundedBorelFunction)
open TauCeti.ProjValMeasure (expISymbol)

variable {d : ℕ}

private lemma unitaryRep_eq_list_prod {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)} (hU : IsEuclideanUnitaryRep U)
    (t : EuclideanSpace ℝ (Fin d)) :
    U t = ((List.finRange d).map fun j ↦ U (t j • EuclideanSpace.single j (1 : ℝ))).prod := by
  have hlist (l : List (Fin d)) :
      U ((l.map fun j ↦ t j • EuclideanSpace.single j (1 : ℝ)).sum) =
        (l.map fun j ↦ U (t j • EuclideanSpace.single j (1 : ℝ))).prod := by
    induction l with
    | nil => simp [hU.map_zero]
    | cons j tl ih => simp only [List.map_cons, List.sum_cons, hU.map_add, List.prod_cons, ih]
  rw [← hlist (List.finRange d), ← Fin.sum_univ_def,
    show ∑ j : Fin d, t j • EuclideanSpace.single j (1 : ℝ) = t by
      ext i; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [EuclideanSpace.single]]

private lemma commute_list_prod_right {ι M : Type*} [Monoid M] {x : M} {f : ι → M}
    (l : List ι) (h : ∀ i, Commute x (f i)) : Commute x (l.map f).prod := by
  induction l with
  | nil => exact Commute.one_right x
  | cons i tl ih => rw [List.map_cons, List.prod_cons]; exact (h i).mul_right ih

private lemma list_prod_mul_of_comm {ι M : Type*} [Monoid M] {a b : ι → M}
    (l : List ι) (hab : ∀ i j, Commute (a i) (b j)) :
    (l.map fun i ↦ a i * b i).prod = (l.map a).prod * (l.map b).prod := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    simp only [List.map_cons, List.prod_cons, ih, mul_assoc]
    rw [← mul_assoc (b i), (commute_list_prod_right tl fun j ↦ (hab j i).symm).eq, mul_assoc]

private lemma star_list_prod_of_comm {ι M : Type*} [Monoid M] [StarMul M] {f : ι → M}
    (hsa : ∀ i, star (f i) = f i) (hcomm : ∀ i j, Commute (f i) (f j)) (l : List ι) :
    star (l.map f).prod = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    rw [List.map_cons, List.prod_cons, star_mul, ih, hsa i,
      (commute_list_prod_right tl (hcomm i)).eq]

private lemma list_prod_absorb_of_mem {ι M : Type*} [Monoid M] {f : ι → M}
    (hidem : ∀ i, f i * f i = f i) (hcomm : ∀ i j, Commute (f i) (f j))
    (l : List ι) {j : ι} (hj : j ∈ l) : f j * (l.map f).prod = (l.map f).prod := by
  induction l with
  | nil => cases hj
  | cons i tl ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hj with rfl | hj_tl
    · rw [← mul_assoc, hidem]
    · rw [← mul_assoc, (hcomm j i).eq, mul_assoc, ih hj_tl]

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    set w : ℂ := Complex.I * ((θ / 2 : ℝ) : ℂ)
    rw [Complex.ofReal_sin, Complex.sin,
      show Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp w * Complex.exp w by
        rw [← Complex.exp_add]; congr 1; simp only [w]; push_cast; ring,
      show ((θ / 2 : ℝ) : ℂ) * Complex.I = w by ring,
      show -((θ / 2 : ℝ) : ℂ) * Complex.I = -w by ring,
      show (1 : ℂ) = Complex.exp w * Complex.exp (-w) by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]]
    ring_nf; rw [Complex.I_sq]; ring
  rw [h1, norm_mul, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc 2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |θ| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma norm_list_prod_sub_one_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : ι → E →L[ℂ] E) (hU : ∀ i, ‖U i‖ ≤ 1) (l : List ι) (x : E) :
    ‖(l.map U).prod x - x‖ ≤ (l.map fun i ↦ ‖U i x - x‖).sum := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_apply_eq_comp]
    calc ‖U i ((tl.map U).prod x) - x‖
        ≤ ‖U i ((tl.map U).prod x - x)‖ + ‖U i x - x‖ := by
          simpa [map_sub, sub_add_sub_cancel] using
            norm_add_le (U i ((tl.map U).prod x - x)) (U i x - x)
      _ ≤ ‖(tl.map U).prod x - x‖ + ‖U i x - x‖ :=
          add_le_add (((U i).le_opNorm _).trans
            (by simpa using mul_le_mul_of_nonneg_right (hU i) (norm_nonneg _))) le_rfl
      _ ≤ (tl.map fun j ↦ ‖U j x - x‖).sum + ‖U i x - x‖ := add_le_add ih le_rfl
      _ = ‖U i x - x‖ + (tl.map fun j ↦ ‖U j x - x‖).sum := add_comm _ _

private lemma finiteDimensional_of_bounded_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {M : ℕ}
    (hM : ∀ (N : ℕ) (e : Fin N → E), Orthonormal ℂ e → N ≤ M) :
    FiniteDimensional ℂ E := by
  by_contra hinf
  have hex (n : ℕ) : ∃ e : Fin n → E, Orthonormal ℂ e := by
    induction n with
    | zero => exact ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    | succ n ih =>
      obtain ⟨e, he⟩ := ih
      let S : Submodule ℂ E := Submodule.span ℂ (Set.range e)
      have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
      have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
      have hne : S ≠ ⊤ := fun htop ↦
        hinf (LinearEquiv.finiteDimensional ((LinearEquiv.ofEq S ⊤ htop).trans Submodule.topEquiv))
      have horth_ne : Sᗮ ≠ ⊥ := fun hbot ↦
        hne (by simpa [hbot] using S.orthogonal_orthogonal.symm)
      obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
      let u : E := (‖v‖ : ℂ)⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      have hu_orth (i : Fin n) : ⟪e i, u⟫_ℂ = 0 := by
        rw [inner_smul_right, (Submodule.mem_orthogonal S v).mp hvS (e i)
          (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
      refine ⟨Fin.snoc e u, ⟨Fin.lastCases (by simpa [Fin.snoc_last] using hu_norm)
        (fun i' ↦ by simpa [Fin.snoc_castSucc] using he.1 i'), fun i j hij ↦ ?_⟩⟩
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · exact absurd rfl hij
      · next j' => rw [Fin.snoc_last, Fin.snoc_castSucc, ← inner_conj_symm, hu_orth j', map_zero]
      · next i' => rw [Fin.snoc_castSucc, Fin.snoc_last, hu_orth i']
      · next i' j' =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact he.2 fun h ↦ hij (congrArg Fin.castSucc h)
  obtain ⟨e, he⟩ := hex (M + 1)
  exact Nat.not_succ_le_self M (hM (M + 1) e he)

private lemma iSup_jointEigenspace_bounded_eq_top :
    ∀ (k : ℕ) {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
      (T : Fin k → W →ₗ[ℂ] W),
      (∀ j, (T j).IsSymmetric) → (∀ j l, Commute (T j) (T l)) →
      ⨆ (lam : Fin k → ℝ),
        (⨅ j : Fin k, Module.End.eigenspace (T j) (lam j : ℂ)) = (⊤ : Submodule ℂ W)
  | 0, W, _, _, _, _, _, _ =>
    eq_top_iff.mpr fun _ _ ↦ Submodule.mem_iSup_of_mem Fin.elim0 (by simp)
  | k + 1, W, _, _, _, T, hsym, hcomm => by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    let n := Module.finrank ℂ W
    let b := (hsym 0).eigenvectorBasis (rfl : Module.finrank ℂ W = n)
    rw [← b.sum_repr' x]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    set μ : ℝ := (hsym 0).eigenvalues (rfl : Module.finrank ℂ W = n) r
    let Eμ : Submodule ℂ W := Module.End.eigenspace (T 0) (μ : ℂ)
    have hinv (j : Fin k) : ∀ v ∈ Eμ, T j.succ v ∈ Eμ := fun v hv ↦ by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hc := congrArg (fun L : W →ₗ[ℂ] W ↦ L v) (hcomm 0 j.succ).eq
      change T 0 (T j.succ v) = T j.succ (T 0 v) at hc
      rw [hc, hv, map_smul]
    let T' : Fin k → Eμ →ₗ[ℂ] Eμ := fun j ↦ (T j.succ).restrict (hinv j)
    have hIH := iSup_jointEigenspace_bounded_eq_top k T'
      (fun j u v ↦ hsym j.succ u.val v.val)
      (fun j l ↦ by ext u; exact congrArg (fun L : W →ₗ[ℂ] W ↦ L u.val) (hcomm j.succ l.succ).eq)
    have hbr_mem : b r ∈ Eμ :=
      Module.End.mem_eigenspace_iff.mpr ((hsym 0).apply_eigenvectorBasis _ r)
    have hmap_le : Submodule.map Eμ.subtype
        (⨆ (lam' : Fin k → ℝ), ⨅ j : Fin k, Module.End.eigenspace (T' j) (lam' j : ℂ)) ≤
        ⨆ (lam : Fin (k + 1) → ℝ), ⨅ j : Fin (k + 1), Module.End.eigenspace (T j) (lam j : ℂ) := by
      rw [Submodule.map_iSup]
      refine iSup_le fun lam' ↦ le_trans ?_ (le_iSup _ (Fin.cons μ lam'))
      rintro _ ⟨v, hv, rfl⟩
      rw [Submodule.mem_iInf]
      have hv' := (Submodule.mem_iInf _).mp hv
      intro j; refine Fin.cases (by simp) (fun j' ↦ ?_) j
      exact Module.End.mem_eigenspace_iff.mpr
        (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp (hv' j')))
    exact hmap_le ⟨⟨b r, hbr_mem⟩, by rw [hIH]; trivial, rfl⟩

private lemma tendsto_list_prod_clm {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : ι → ℕ → E →L[ℂ] E) (hnorm : ∀ i n, ‖A i n‖ ≤ 1)
    (htend : ∀ i (v : E), Tendsto (fun n ↦ A i n v) atTop (𝓝 v))
    (l : List ι) (v : E) :
    Tendsto (fun n ↦ ((l.map fun i ↦ A i n).prod) v) atTop (𝓝 v) := by
  induction l generalizing v with
  | nil => simp
  | cons i tl ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum_t : Tendsto (fun n ↦ ‖((tl.map fun j ↦ A j n).prod) v - v‖ + ‖A i n v - v‖)
        atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (ih v)).add
        (tendsto_iff_norm_sub_tendsto_zero.mp (htend i v))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_t
    calc ‖A i n (((tl.map fun j ↦ A j n).prod) v) - v‖
        ≤ ‖A i n (((tl.map fun j ↦ A j n).prod) v - v)‖ + ‖A i n v - v‖ := by
          simpa [map_sub, sub_add_sub_cancel] using
            norm_add_le (A i n (((tl.map fun j ↦ A j n).prod) v - v)) (A i n v - v)
      _ ≤ ‖((tl.map fun j ↦ A j n).prod) v - v‖ + ‖A i n v - v‖ :=
          add_le_add (((A i n).le_opNorm _).trans
            (by simpa using mul_le_mul_of_nonneg_right (hnorm i n) (norm_nonneg _))) le_rfl

private lemma norm_integral_expISymbol_sub_one_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (P : TauCeti.ProjValMeasure ℝ E)
    {R : ℝ} (hR : 0 < R) (s : ℝ) {v : E} (hv : (P.diag v) (Icc (-R) R)ᶜ = 0) :
    ‖P.integral (expISymbol s) v - v‖ ≤ |s| * R * ‖v‖ := by
  let f : BoundedBorelFunction ℝ := expISymbol s - 1
  rw [show P.integral (expISymbol s) v - v = P.integral f v by
    simp only [f, map_sub, map_one, sub_apply, one_apply_eq_self]]
  have hsq : ‖P.integral f v‖ ^ 2 ≤ (|s| * R * ‖v‖) ^ 2 := by
    rw [P.norm_sq_integral_apply]
    have hint : Integrable (fun lam ↦ ‖f lam‖ ^ 2) (P.diag v) :=
      Integrable.of_bound (f.measurable.norm.pow_const 2).aestronglyMeasurable (‖f‖ ^ 2)
        (Eventually.of_forall fun lam ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm lam) 2)
    calc ∫ lam, ‖f lam‖ ^ 2 ∂P.diag v
        ≤ ∫ _lam, (|s| * R) ^ 2 ∂P.diag v := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [ae_iff.mpr hv] with lam hlam
          have hbd : ‖f lam‖ ≤ |s| * R := by
            simp only [f, sub_apply, one_apply, TauCeti.ProjValMeasure.expISymbol_apply, mul_assoc,
              ← Complex.ofReal_mul]
            exact (norm_exp_I_mul_sub_one_le _).trans <| by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hlam) (abs_nonneg s)
          exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
      _ = (|s| * R * ‖v‖) ^ 2 := by rw [integral_const, smul_eq_mul, P.diag_real_univ]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Local integral kernel representation of a mollified unitary averaging operator `S` on a ball
`ball x₀ (2 * δ)` inside `Ω`. -/
private lemma mollifier_avg_ae_eq_inner {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H)
    {x₀ : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ) (hball3 : closedBall x₀ (3 * δ) ⊆ Ω)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : Continuous η) (hη_comp : HasCompactSupport η)
    (hη_zero : ∀ {t}, t ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) δ → η t = 0)
    (χ : EuclideanSpace ℝ (Fin d) → Lp ℂ 2 (volume.restrict Ω))
    (hχ_cont : Continuous χ)
    (hχ_ae : ∀ x, (χ x : _ → ℂ) =ᵐ[volume.restrict Ω] fun y ↦ (η (y - x) : ℂ))
    (g : Lp ℂ 2 (volume.restrict Ω))
    (hU_int : Integrable (fun t ↦ η t • unitaryRepOfMomentumExtension hH t g) volume) :
    ∀ᵐ x ∂volume.restrict (ball x₀ (2 * δ)),
      ((∫ t, η t • unitaryRepOfMomentumExtension hH t g ∂volume :
        Lp ℂ 2 (volume.restrict Ω)) : _ → ℂ) x = ⟪χ x, g⟫_ℂ := by
  let L2Ω := Lp ℂ 2 (volume.restrict Ω)
  let U := unitaryRepOfMomentumExtension hH
  let Sg : L2Ω := ∫ t, η t • U t g ∂volume
  let W := ball x₀ (2 * δ)
  have hW_sub : W ⊆ Ω := fun y hy ↦ hball3 (mem_closedBall.mpr
    ((mem_ball.mp hy).le.trans (by linarith)))
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  have hloc_Sg : LocallyIntegrableOn (Sg : _ → ℂ) W volume :=
    (IntegrableOn.mono_set ((Lp.memLp Sg).integrable one_le_two) hW_sub).locallyIntegrableOn
  have hloc_chi : LocallyIntegrableOn (fun x ↦ ⟪χ x, g⟫_ℂ) W volume :=
    ((hχ_cont.inner continuous_const).locallyIntegrable).locallyIntegrableOn W
  let gm : EuclideanSpace ℝ (Fin d) → ℂ := (Lp.aestronglyMeasurable g).mk (g : _ → ℂ)
  have hgm_sm : StronglyMeasurable gm := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hgm_ae : (g : _ → ℂ) =ᵐ[volume.restrict Ω] gm := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hae : ∀ᵐ x ∂volume, x ∈ W → (Sg : _ → ℂ) x - ⟪χ x, g⟫_ℂ = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hloc_Sg.sub hloc_chi) fun φ hφ_diff hφ_comp hφ_supp ↦ ?_
    have hφ_memLp : MemLp (fun x ↦ (φ x : ℂ)) 2 (volume.restrict Ω) :=
      ((Complex.ofRealCLM.contDiff.comp hφ_diff).continuous.memLp_of_hasCompactSupport
        (μ := volume) (hφ_comp.comp_left Complex.ofReal_zero)).mono_measure
        Measure.restrict_le_self
    let ψLp : L2Ω := hφ_memLp.toLp (fun x ↦ (φ x : ℂ))
    have hinner_S : ⟪ψLp, Sg⟫_ℂ = ∫ t in closedBall 0 δ, η t • ⟪ψLp, U t g⟫_ℂ ∂volume := by
      have hcomm := (innerSL ℂ ψLp).integral_comp_comm hU_int
      change (innerSL ℂ ψLp) (∫ t, η t • U t g ∂volume) = _
      rw [← hcomm, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [hη_zero ht, zero_smul, map_zero]]
      refine setIntegral_congr_fun measurableSet_closedBall fun t _ ↦ ?_
      change ⟪ψLp, η t • U t g⟫_ℂ = _; rw [inner_smul_right_eq_smul]
    have hLHS : ⟪ψLp, Sg⟫_ℂ = ∫ x, φ x • (Sg : _ → ℂ) x ∂volume := by
      rw [L2.inner_def]
      trans ∫ x in Ω, φ x • (Sg : _ → ℂ) x ∂volume
      · refine integral_congr_ae ?_
        filter_upwards [hφ_memLp.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, mul_comm, Complex.conj_ofReal, Complex.real_smul]
      · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hxΩ (hW_sub (hφ_supp hc)), zero_smul]
    have hterm (t : EuclideanSpace ℝ (Fin d)) (ht : t ∈ closedBall 0 δ) :
        ⟪ψLp, U t g⟫_ℂ = ∫ x in W, φ x • gm (x + t) ∂volume := by
      have hseg : ∀ x ∈ W, ∀ θ ∈ Icc (0 : ℝ) 1, x + θ • t ∈ Ω := fun x hx θ hθ ↦ by
        refine hball3 (mem_closedBall.mpr ((dist_triangle _ x x₀).trans ?_))
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
        linarith [mul_le_mul hθ.2 (mem_closedBall_zero_iff.mp ht) (norm_nonneg t) zero_le_one,
          mem_ball.mp hx]
      have hgm_shift : ∀ᵐ x ∂volume.restrict W, (g : _ → ℂ) (x + t) = gm (x + t) := by
        have hN0 : volume {y ∈ Ω | (g : _ → ℂ) y ≠ gm y} = 0 := by
          have h0 := ae_iff.mp hgm_ae
          rwa [Measure.restrict_apply' hopen.measurableSet, inter_comm] at h0
        refine (ae_restrict_iff' measurableSet_ball).mpr (ae_iff.mpr ?_)
        refine measure_mono_null (fun x hx ↦ ?_)
          (by rw [measure_preimage_add_right, hN0] :
            volume ((· + t) ⁻¹' {y ∈ Ω | (g : _ → ℂ) y ≠ gm y}) = 0)
        push Not at hx; exact ⟨by simpa using hseg x hx.1 1 ⟨zero_le_one, le_rfl⟩, hx.2⟩
      rw [L2.inner_def]
      trans ∫ x in Ω, φ x • (U t g : _ → ℂ) x ∂volume
      · refine integral_congr_ae ?_
        filter_upwards [hφ_memLp.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, mul_comm, Complex.conj_ofReal, Complex.real_smul]
      · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
            rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hxΩ (hW_sub (hφ_supp hc)), zero_smul],
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) fun x hxW ↦ by
            rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hxW (hφ_supp hc), zero_smul]]
        refine integral_congr_ae ?_
        filter_upwards [unitaryRepOfMomentumExtension_ae_eq_translate hopen hH t isOpen_ball hseg g,
          hgm_shift] with x hx1 hx2; rw [hx1, hx2]
    have hRHS_eq : ∫ t in closedBall 0 δ, η t • ⟪ψLp, U t g⟫_ℂ ∂volume =
        ∫ x, φ x • ⟪χ x, g⟫_ℂ ∂volume := by
      rw [setIntegral_congr_fun measurableSet_closedBall fun t ht ↦ by
        rw [hterm t ht, ← integral_smul]]
      have hint_prod : Integrable (Function.uncurry fun t x ↦ η t • (φ x • gm (x + t)))
          ((volume.restrict (closedBall 0 δ)).prod (volume.restrict W)) := by
        have hsm_prod : StronglyMeasurable (Function.uncurry fun t x ↦ η t • (φ x • gm (x + t))) :=
          (hη_cont.comp continuous_fst).stronglyMeasurable.smul
            ((hφ_diff.continuous.comp continuous_snd).stronglyMeasurable.smul
              (hgm_sm.comp_measurable (measurable_snd.add measurable_fst)))
        rw [integrable_prod_iff hsm_prod.aestronglyMeasurable]
        obtain ⟨Mφ, hMφ⟩ := hφ_comp.exists_bound_of_continuous hφ_diff.continuous
        obtain ⟨Mη, hMη⟩ := hη_comp.exists_bound_of_continuous hη_cont
        have hMφ_nn : 0 ≤ Mφ := (norm_nonneg (φ 0)).trans (hMφ 0)
        have hMη_nn : 0 ≤ Mη := (norm_nonneg (η 0)).trans (hMη 0)
        have hgm_intΩ : IntegrableOn gm Ω volume :=
          ((Lp.memLp g).integrable one_le_two).congr hgm_ae
        have hslice (t : EuclideanSpace ℝ (Fin d)) (ht : t ∈ closedBall 0 δ) :
            Integrable (fun x ↦ η t • (φ x • gm (x + t))) (volume.restrict W) ∧
            ∫ x in W, ‖η t • (φ x • gm (x + t))‖ ∂volume ≤
              Mη * (Mφ * ∫ y in closedBall x₀ (3 * δ), ‖gm y‖ ∂volume) := by
          have hsub_t : (· + t) '' W ⊆ closedBall x₀ (3 * δ) := by
            rintro _ ⟨x, hx, rfl⟩
            refine mem_closedBall.mpr ((dist_triangle (x + t) x x₀).trans ?_)
            rw [dist_eq_norm, add_sub_cancel_left]
            linarith [mem_closedBall_zero_iff.mp ht, mem_ball.mp hx]
          have hshift_int : IntegrableOn (fun x ↦ gm (x + t)) W volume := by
            rw [← Set.preimage_image_eq W (add_left_injective t)]
            exact ((measurePreserving_add_right volume t).integrableOn_comp_preimage
              (Homeomorph.addRight t).measurableEmbedding).mpr
              ((hgm_intΩ.mono_set hball3).mono_set hsub_t)
          have hint_t : IntegrableOn (fun x ↦ η t • (φ x • gm (x + t))) W volume :=
            ((Integrable.bdd_mul (c := Mφ) hshift_int
              (Complex.continuous_ofReal.comp hφ_diff.continuous).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by simpa using hMφ x)).congr
              (Eventually.of_forall fun x ↦ (Complex.real_smul ..).symm)).smul (η t)
          refine ⟨hint_t, ?_⟩
          have hnorm_shift : ∫ x in W, ‖gm (x + t)‖ ∂volume ≤
              ∫ y in closedBall x₀ (3 * δ), ‖gm y‖ ∂volume := by
            rw [show ∫ x in W, ‖gm (x + t)‖ ∂volume = ∫ y in (· + t) '' W, ‖gm y‖ ∂volume by
              simpa only [Set.preimage_image_eq W (add_left_injective t)] using
                (measurePreserving_add_right volume t).setIntegral_preimage_emb
                  (Homeomorph.addRight t).measurableEmbedding (fun y ↦ ‖gm y‖) ((· + t) '' W)]
            exact setIntegral_mono_set (hgm_intΩ.mono_set hball3).norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub_t)
          calc ∫ x in W, ‖η t • (φ x • gm (x + t))‖ ∂volume
              ≤ ∫ x in W, Mη * (Mφ * ‖gm (x + t)‖) ∂volume :=
                integral_mono hint_t.norm ((hshift_int.norm.const_mul Mφ).const_mul Mη) fun x ↦ by
                  rw [norm_smul, norm_smul]
                  exact mul_le_mul (hMη t) (mul_le_mul_of_nonneg_right (hMφ x) (norm_nonneg _))
                    (by positivity) hMη_nn
            _ = Mη * (Mφ * ∫ x in W, ‖gm (x + t)‖ ∂volume) := by
                rw [integral_const_mul, integral_const_mul]
            _ ≤ Mη * (Mφ * ∫ y in closedBall x₀ (3 * δ), ‖gm y‖ ∂volume) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_shift hMφ_nn) hMη_nn
        refine ⟨(ae_restrict_mem measurableSet_closedBall).mono fun t ht ↦ (hslice t ht).1,
          Integrable.mono' (g := fun _ ↦ Mη * (Mφ * ∫ y in closedBall x₀ (3 * δ), ‖gm y‖ ∂volume))
            (integrableOn_const measure_closedBall_lt_top.ne)
            (hsm_prod.norm.integral_prod_right').aestronglyMeasurable ?_⟩
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with t ht
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact (hslice t ht).2
      rw [integral_integral_swap hint_prod]
      have hW_int : ∫ x, φ x • ⟪χ x, g⟫_ℂ ∂volume = ∫ x in W, φ x • ⟪χ x, g⟫_ℂ ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) fun x hxW ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hxW (hφ_supp hc), zero_smul]).symm
      rw [hW_int]
      refine setIntegral_congr_fun measurableSet_ball fun x hxW ↦ ?_
      rw [show ∫ t in closedBall 0 δ, η t • (φ x • gm (x + t)) ∂volume =
          φ x • ∫ t in closedBall 0 δ, η t • gm (x + t) ∂volume by
        simp_rw [smul_comm (η _) (φ x)]; exact integral_smul (φ x) _]
      congr 1; rw [L2.inner_def]
      have hball_x : closedBall x δ ⊆ Ω := fun y hy ↦ hball3 (mem_closedBall.mpr
        ((dist_triangle y x x₀).trans (by linarith [mem_closedBall.mp hy, mem_ball.mp hxW])))
      trans ∫ y in Ω, η (y - x) • gm y ∂volume
      · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
            rw [hη_zero ht, zero_smul],
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y hyΩ ↦ by
            rw [hη_zero fun hc ↦ hyΩ (hball_x (mem_closedBall.mpr
              (by simpa [dist_eq_norm] using hc))), zero_smul]]
        simpa [add_sub_cancel_left] using
          integral_add_left_eq_self (μ := volume) (fun y ↦ η (y - x) • gm y) x
      · refine integral_congr_ae ?_
        filter_upwards [hχ_ae x, hgm_ae] with y hy1 hy2
        rw [hy1, hy2, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
    let ψ : 𝓓(⟨W, isOpen_ball⟩, ℝ) := TestFunction.mk φ hφ_diff hφ_comp hφ_supp
    change ∫ x, ψ x • ((Sg : _ → ℂ) x - ⟪χ x, g⟫_ℂ) ∂volume = 0
    simp_rw [smul_sub]
    rw [integral_sub (ψ.integrable_smul hloc_Sg) (ψ.integrable_smul hloc_chi)]
    change (∫ x, φ x • (Sg : _ → ℂ) x ∂volume) - (∫ x, φ x • ⟪χ x, g⟫_ℂ ∂volume) = 0
    rw [← hLHS, hinner_S, hRHS_eq, sub_self]
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mpr hae] with x hx
  exact sub_eq_zero.mp hx

private lemma completeSpace_range_of_idem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {Q : E →L[ℂ] E} (hQ_idem : Q * Q = Q) :
    CompleteSpace (LinearMap.range Q.toLinearMap) := by
  have hmem (g : E) : g ∈ LinearMap.range Q.toLinearMap ↔ Q g = g :=
    ⟨fun ⟨x, hx⟩ ↦ hx ▸ congrArg (fun M : E →L[ℂ] E ↦ M x) hQ_idem, fun hg ↦ ⟨g, hg⟩⟩
  exact (show IsClosed (LinearMap.range Q.toLinearMap : Set E) by
    rw [show (LinearMap.range Q.toLinearMap : Set E) = {g | Q g = g} from Set.ext hmem]
    exact isClosed_eq Q.continuous continuous_id).completeSpace_coe

/-- On a spectral cutoff subspace `V = ran(Q)`, averaging `U(t)` against a compactly supported
nonnegative probability kernel supported in `closedBall 0 δ` (with `2π R √d δ ≤ 1/2`) yields an
invertible operator `SV : V →L[ℂ] V`. -/
private lemma exists_mollifier_avg_unit {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {R δ : ℝ} (hR : 0 < R)
    (hδ_C : 2 * Real.pi * R * Real.sqrt d * δ ≤ 1 / 2)
    {Q : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hQ_idem : Q * Q = Q)
    (hQ_comm_U : ∀ t, Commute Q (unitaryRepOfMomentumExtension hH t))
    (hdiag_compl : ∀ (j : Fin d) (v : LinearMap.range Q.toLinearMap),
      (((H j).realSpectralPVM (hH.isSelfAdjoint j)).diag v.val) (Icc (-R) R)ᶜ = 0)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : Continuous η) (hη_nn : ∀ t, 0 ≤ η t)
    (hη_comp : HasCompactSupport η)
    (hη_zero : ∀ {t}, t ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) δ → η t = 0)
    (hη_int : Integrable η volume) (hη_sum : ∫ t, η t ∂volume = 1) :
    let L2Ω := Lp ℂ 2 (volume.restrict Ω)
    let U := unitaryRepOfMomentumExtension hH
    let V : Submodule ℂ L2Ω := LinearMap.range Q.toLinearMap
    ∃ SVinv : V →L[ℂ] V,
      (∀ g : L2Ω, Integrable (fun t ↦ η t • U t g) volume) ∧
      (∀ v : V, ∫ t, η t • U t (SVinv v).val ∂volume = v.val) := by
  let L2Ω := Lp ℂ 2 (volume.restrict Ω)
  let U := unitaryRepOfMomentumExtension hH
  let hU := isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH
  let V : Submodule ℂ L2Ω := LinearMap.range Q.toLinearMap
  have hV_mem (g : L2Ω) : g ∈ V ↔ Q g = g :=
    ⟨fun ⟨x, hx⟩ ↦ hx ▸ congrArg (fun M ↦ M x) hQ_idem, fun hg ↦ ⟨g, hg⟩⟩
  have : CompleteSpace V := completeSpace_range_of_idem hQ_idem
  have hU_int (g : L2Ω) : Integrable (fun t ↦ η t • U t g) volume :=
    (hη_cont.smul (hU.continuous_apply g)).integrable_of_hasCompactSupport hη_comp.smul_right
  let S : L2Ω →L[ℂ] L2Ω := LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ t, η t • U t g ∂volume
      map_add' := fun g₁ g₂ ↦ by
        simp_rw [map_add, smul_add]; exact integral_add (hU_int g₁) (hU_int g₂)
      map_smul' := fun z g ↦ by simp_rw [map_smul, smul_comm (η _) z]; exact integral_smul z _ }
    1 fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]
      calc ‖∫ t, η t • U t g ∂volume‖
          ≤ ∫ t, ‖η t • U t g‖ ∂volume := norm_integral_le_integral_norm _
        _ = ∫ t, η t * ‖g‖ ∂volume := integral_congr_ae <| Eventually.of_forall fun t ↦ by
            dsimp only; rw [norm_smul, Real.norm_of_nonneg (hη_nn t), hU.norm_map]
        _ = ‖g‖ := by rw [integral_mul_const, hη_sum, one_mul]
  have hS_invV : ∀ g ∈ V, S g ∈ V := fun g hg ↦ by
    rw [hV_mem]; change Q (∫ t, η t • U t g ∂volume) = ∫ t, η t • U t g ∂volume
    rw [← ContinuousLinearMap.integral_comp_comm Q (hU_int g)]
    refine congrArg (integral volume) (funext fun t ↦ ?_)
    rw [Q.map_smul_of_tower]
    exact congrArg (η t • ·) <|
      (congrArg (fun M : L2Ω →L[ℂ] L2Ω ↦ M g) (hQ_comm_U t).eq).trans
        (congrArg (U t) ((hV_mem g).mp hg))
  let SV : V →L[ℂ] V := S.restrict hS_invV
  have hUt_est (v : V) (t : EuclideanSpace ℝ (Fin d)) (ht : t ∈ closedBall 0 δ) :
      ‖U t v.val - v.val‖ ≤ (1 / 2 : ℝ) * ‖v.val‖ := by
    have hcoord_est (j : Fin d) :
        ‖U (t j • EuclideanSpace.single j 1) v.val - v.val‖ ≤
            2 * Real.pi * R * |t j| * ‖v.val‖ := by
      change ‖unitaryRepOfMomentumExtension hH (t j • EuclideanSpace.single j 1) v.val - v.val‖ ≤ _
      rw [unitaryRepOfMomentumExtension_single hH j (t j)]
      refine (norm_integral_expISymbol_sub_one_le _ hR _ (hdiag_compl j v)).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]; ring
    have hsum_le : ∑ j : Fin d, |t j| ≤ Real.sqrt d * ‖t‖ := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ |t j|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hnsq : ∑ j : Fin d, t j ^ 2 = ‖t‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs]
      rwa [hnsq, Real.sqrt_sq (norm_nonneg t)] at hcs
    calc ‖U t v.val - v.val‖
        ≤ ((List.finRange d).map fun j ↦
            ‖U (t j • EuclideanSpace.single j 1) v.val - v.val‖).sum := by
          change ‖unitaryRepOfMomentumExtension hH t v.val - v.val‖ ≤ _
          rw [unitaryRep_eq_list_prod hU t]
          exact norm_list_prod_sub_one_le _ (fun j ↦ hU.opNorm_le_one _) _ v.val
      _ = ∑ j : Fin d, ‖U (t j • EuclideanSpace.single j 1) v.val - v.val‖ :=
          (Fin.sum_univ_def _).symm
      _ ≤ ∑ j : Fin d, 2 * Real.pi * R * |t j| * ‖v.val‖ := Finset.sum_le_sum fun j _ ↦ hcoord_est j
      _ = 2 * Real.pi * R * (∑ j : Fin d, |t j|) * ‖v.val‖ := by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (2 * Real.pi * R * Real.sqrt d * δ) * ‖v.val‖ := by
          have h1 := hsum_le.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp ht)
            (Real.sqrt_nonneg _))
          linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity :
            0 ≤ 2 * Real.pi * R)) (norm_nonneg v.val)]
      _ ≤ (1 / 2 : ℝ) * ‖v.val‖ := mul_le_mul_of_nonneg_right hδ_C (norm_nonneg _)
  have h1sub_norm : ‖(1 : V →L[ℂ] V) - SV‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    change ‖v.val - S v.val‖ ≤ (1 / 2) * ‖v.val‖
    have hsub_eq : v.val - S v.val = ∫ t, η t • (v.val - U t v.val) ∂volume := by
      have h1 : v.val - S v.val = (∫ t, η t • v.val ∂volume) - ∫ t, η t • U t v.val ∂volume :=
        congrArg (· - S v.val) (by rw [integral_smul_const, hη_sum, one_smul])
      rw [h1, ← integral_sub (hη_int.smul_const v.val) (hU_int v.val)]
      exact integral_congr_ae <| Eventually.of_forall fun t ↦ (smul_sub _ _ _).symm
    have hint_diff : Integrable (fun t ↦ η t • (v.val - U t v.val)) volume :=
      ((hη_int.smul_const v.val).sub (hU_int v.val)).congr
        (Eventually.of_forall fun t ↦ (smul_sub _ _ _).symm)
    rw [hsub_eq]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hint_diff.norm (hη_int.mul_const _) fun t ↦ ?_).trans_eq
        (by rw [integral_mul_const, hη_sum, one_mul]))
    rw [norm_smul, Real.norm_of_nonneg (hη_nn t)]
    by_cases ht : t ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) δ
    · rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hUt_est v t ht) (hη_nn t)
    · rw [hη_zero ht]; simp
  have hSV_unit : IsUnit SV := by
    simpa only [sub_sub_cancel] using
      isUnit_one_sub_of_norm_lt_one (lt_of_le_of_lt h1sub_norm (by norm_num))
  exact ⟨↑hSV_unit.unit⁻¹, hU_int, fun v ↦ congrArg (fun M : V →L[ℂ] V ↦ (M v).val)
    hSV_unit.unit.mul_inv⟩

/-- Translation invariance of the local reproducing kernel on `ball x₀ δ`. -/
private lemma local_rkhs_norm_const {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H)
    {Q : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hQ_sa : star Q = Q) (hQ_idem : Q * Q = Q)
    (hQ_comm_U : ∀ t, Commute Q (unitaryRepOfMomentumExtension hH t))
    {x₀ : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ) (hball3 : closedBall x₀ (3 * δ) ⊆ Ω)
    {k : EuclideanSpace ℝ (Fin d) → Lp ℂ 2 (volume.restrict Ω)} (hk_cont : Continuous k)
    (hk_mem : ∀ x, Q (k x) = k x)
    (hk_reprod : ∀ v : Lp ℂ 2 (volume.restrict Ω), Q v = v →
      ∀ᵐ x ∂volume.restrict (ball x₀ (2 * δ)), (v : _ → ℂ) x = ⟪k x, v⟫_ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball x₀ δ) : ‖k x‖ = ‖k x₀‖ := by
  let U := unitaryRepOfMomentumExtension hH
  let hU := isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH
  let t := x - x₀
  have ht_norm : ‖t‖ < δ := by simpa [t, dist_eq_norm] using mem_ball.mp hx
  have hU_inv (s : EuclideanSpace ℝ (Fin d)) {v : Lp ℂ 2 (volume.restrict Ω)} (hv : Q v = v) :
      Q (U s v) = U s v := by
    simpa only [mul_apply_eq_comp, hv] using congrArg (fun M ↦ M v) (hQ_comm_U s).eq
  have hseg : ∀ y ∈ ball x₀ δ, ∀ θ ∈ Icc (0 : ℝ) 1, y + θ • t ∈ Ω := fun y hy θ hθ ↦ by
    refine hball3 (mem_closedBall.mpr ((dist_triangle _ y x₀).trans ?_))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    linarith [mul_le_mul hθ.2 ht_norm.le (norm_nonneg t) zero_le_one, mem_ball.mp hy]
  have hinner_Q (v : Lp ℂ 2 (volume.restrict Ω)) (hv : Q v = v) :
      ⟪k x, v⟫_ℂ = ⟪U (-t) (k x₀), v⟫_ℂ := by
    have h3 : ∀ᵐ y ∂volume.restrict (ball x₀ δ), (v : _ → ℂ) (y + t) = ⟪k (y + t), v⟫_ℂ := by
      have hN0 : volume {z ∈ ball x₀ (2 * δ) | (v : _ → ℂ) z ≠ ⟪k z, v⟫_ℂ} = 0 := by
        have h0 := ae_iff.mp (hk_reprod v hv)
        rwa [Measure.restrict_apply' measurableSet_ball, inter_comm] at h0
      refine (ae_restrict_iff' measurableSet_ball).mpr (ae_iff.mpr ?_)
      refine measure_mono_null (fun y hy ↦ ?_)
        (by rw [measure_preimage_add_right, hN0] :
          volume ((· + t) ⁻¹' {z ∈ ball x₀ (2 * δ) | (v : _ → ℂ) z ≠ ⟪k z, v⟫_ℂ}) = 0)
      have hy' := not_imp.mp hy
      refine ⟨mem_ball.mpr ((dist_triangle _ y x₀).trans_lt ?_), hy'.2⟩
      rw [dist_eq_norm, add_sub_cancel_left]; linarith [mem_ball.mp hy'.1]
    have hae_eq : ∀ᵐ y ∂volume.restrict (ball x₀ δ), ⟪k (y + t), v⟫_ℂ = ⟪k y, U t v⟫_ℂ := by
      filter_upwards [unitaryRepOfMomentumExtension_ae_eq_translate hopen hH t isOpen_ball hseg v,
        ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith : δ ≤ 2 * δ))
          (hk_reprod (U t v) (hU_inv t hv)), h3] with y hy1 hy2 hy3
      rw [← hy3, ← hy1, hy2]
    have hx0_eq : ⟪k (x₀ + t), v⟫_ℂ = ⟪k x₀, U t v⟫_ℂ := by
      by_contra hne
      have hopen_ne : IsOpen {z ∈ ball x₀ δ | ⟪k (z + t), v⟫_ℂ ≠ ⟪k z, U t v⟫_ℂ} :=
        isOpen_ball.inter (isOpen_ne_fun
          ((hk_cont.comp (continuous_id.add continuous_const)).inner continuous_const)
          (hk_cont.inner continuous_const))
      exact (hopen_ne.measure_pos volume ⟨x₀, mem_ball_self hδ, hne⟩).ne' (by
        have h0 := ae_iff.mp hae_eq
        rwa [Measure.restrict_apply' measurableSet_ball, inter_comm] at h0)
    rw [show x₀ + t = x by simp [t]] at hx0_eq; rw [hx0_eq]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hU.star_eq_neg]
  have hkx_eq : k x = U (-t) (k x₀) := ext_inner_right ℂ fun w ↦ by
    have hQ_in (u : Lp ℂ 2 (volume.restrict Ω)) (hu : Q u = u) : ⟪u, w⟫_ℂ = ⟪u, Q w⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hQ_sa, hu]
    rw [hQ_in _ (hk_mem x), hQ_in _ (hU_inv (-t) (hk_mem x₀))]
    exact hinner_Q (Q w) (congrArg (fun M ↦ M w) hQ_idem)
  rw [hkx_eq, hU.norm_map]

private lemma exists_prob_mollifier {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous η ∧ (∀ t, 0 ≤ η t) ∧ HasCompactSupport η ∧
      (∀ {t}, t ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) δ → η t = 0) ∧
      Integrable η volume ∧ ∫ t, η t ∂volume = 1 := by
  let B : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨δ / 2, δ, half_pos hδ, by linarith⟩
  have hB_int : Integrable (B : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport
  have hB_pos : 0 < ∫ t, B t ∂volume :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 0) B.continuous hB_int (fun t ↦ B.nonneg' t)
      (by rw [B.one_of_mem_closedBall (mem_closedBall_self B.rIn_pos.le)]; exact one_ne_zero)
  let η : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ (∫ s, B s ∂volume)⁻¹ * B t
  refine ⟨η, continuous_const.mul B.continuous,
    fun t ↦ mul_nonneg (inv_nonneg.mpr hB_pos.le) (B.nonneg' t), B.hasCompactSupport.mul_left,
    fun {t} ht ↦ image_eq_zero_of_notMem_tsupport (f := η) fun hc ↦ ht (by
      have hsub := tsupport_mul_subset_right (f := fun _ ↦ (∫ s, B s ∂volume)⁻¹) (g := B)
      rw [B.tsupport_eq] at hsub; exact hsub hc),
    hB_int.const_mul _, by dsimp only [η]; rw [integral_const_mul, inv_mul_cancel₀ hB_pos.ne']⟩

private lemma continuous_toLp_translate_mollifier {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : Continuous η) (hη_comp : HasCompactSupport η)
    (hχ_memLp : ∀ x : EuclideanSpace ℝ (Fin d),
      MemLp (fun y ↦ (η (y - x) : ℂ)) 2 (volume.restrict Ω)) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      (hχ_memLp x).toLp (fun y ↦ (η (y - x) : ℂ)) := by
  rw [Metric.continuous_iff]; intro x ε hε
  have hvr_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  let δ₀ : ℝ := (ε / 2) / (volume.real Ω).sqrt
  have hδ₀_pos : 0 < δ₀ := div_pos (half_pos hε) (Real.sqrt_pos.mpr hvr_pos)
  obtain ⟨η', hη', hη'_lt⟩ :=
    Metric.uniformContinuous_iff.mp (hη_comp.uniformContinuous_of_continuous hη_cont) δ₀ hδ₀_pos
  refine ⟨η', hη', fun y hy ↦ ?_⟩
  rw [dist_eq_norm]
  let φy : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ (η (z - y) : ℂ)
  let φx : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ (η (z - x) : ℂ)
  have hsub_mem : MemLp (φy - φx) 2 (volume.restrict Ω) := (hχ_memLp y).sub (hχ_memLp x)
  have hsub_eq : (hχ_memLp y).toLp φy - (hχ_memLp x).toLp φx = hsub_mem.toLp (φy - φx) :=
    (MemLp.toLp_sub (hχ_memLp y) (hχ_memLp x)).symm
  rw [hsub_eq]
  have hle_const : ∀ z : EuclideanSpace ℝ (Fin d), ‖(φy - φx) z‖ ≤ δ₀ := fun z ↦ by
    dsimp only [φy, φx, Pi.sub_apply]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
    exact (hη'_lt (by simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using hy)).le
  have hbd : ‖hsub_mem.toLp (φy - φx)‖ ≤ δ₀ * (volume.real Ω) ^ (1 / 2 : ℝ) := by
    have hsn := eLpNorm_le_of_ae_bound (μ := volume.restrict Ω) (p := 2)
      hsub_mem.aestronglyMeasurable (Eventually.of_forall hle_const)
    rw [Lp.norm_toLp (φy - φx) hsub_mem]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hsn.trans ?_)
    rw [Measure.restrict_apply_univ, mul_comm, ENNReal.ofReal_mul hδ₀_pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num), Measure.real,
      ENNReal.ofReal_toReal hfin.ne, show (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) by norm_num]
  rw [← Real.sqrt_eq_rpow] at hbd
  have hε2 : δ₀ * (volume.real Ω).sqrt = ε / 2 := by
    dsimp only [δ₀]; rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hvr_pos).ne']
  exact (hbd.trans_eq hε2).trans_lt (half_lt_self hε)

/-- Local reproducing-kernel construction on a spectral cutoff subspace `V = ran(Q)` using a
smooth compactly supported mollifier `η`. -/
private lemma exists_local_rkhs_on_cutoff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {R : ℝ} (hR : 0 < R)
    {Q : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hQ_sa : star Q = Q) (hQ_idem : Q * Q = Q)
    (hQ_comm_U : ∀ t, Commute Q (unitaryRepOfMomentumExtension hH t))
    (hdiag_compl : ∀ (j : Fin d) (v : LinearMap.range Q.toLinearMap),
      (((H j).realSpectralPVM (hH.isSelfAdjoint j)).diag v.val) (Icc (-R) R)ᶜ = 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : x₀ ∈ Ω) :
    ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∃ k : EuclideanSpace ℝ (Fin d) → Lp ℂ 2 (volume.restrict Ω),
        Continuous k ∧
        (∀ x, Q (k x) = k x) ∧
        (∀ v : Lp ℂ 2 (volume.restrict Ω), Q v = v →
          ∀ᵐ x ∂volume.restrict (ball x₀ r), (v : _ → ℂ) x = ⟪k x, v⟫_ℂ) ∧
        (∀ x ∈ ball x₀ r, ‖k x‖ = ‖k x₀‖) := by
  have hV_mem (g : Lp ℂ 2 (volume.restrict Ω)) : g ∈ LinearMap.range Q.toLinearMap ↔ Q g = g :=
    ⟨fun ⟨x, hx⟩ ↦ hx ▸ congrArg (fun M ↦ M x) hQ_idem, fun hg ↦ ⟨g, hg⟩⟩
  let C₀ : ℝ := 2 * Real.pi * R * Real.sqrt d + 1
  have hC₀_pos : 0 < C₀ := by positivity
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  let δ : ℝ := min (r₀ / 4) (1 / (2 * C₀))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_C : 2 * Real.pi * R * Real.sqrt d * δ ≤ 1 / 2 :=
    (mul_le_mul (by dsimp only [C₀]; linarith) (min_le_right _ _) hδ.le hC₀_pos.le).trans_eq
      (by field_simp [hC₀_pos.ne'])
  have hball3 : closedBall x₀ (3 * δ) ⊆ Ω := fun y hy ↦
    hball₀ (lt_of_le_of_lt (mem_closedBall.mp hy)
      (by linarith [min_le_left (r₀ / 4) (1 / (2 * C₀))]))
  obtain ⟨η, hη_cont, hη_nn, hη_comp, hη_zero, hη_int, hη_sum⟩ := exists_prob_mollifier hδ
  obtain ⟨SVinv, hU_int, hSVinv_eq⟩ := exists_mollifier_avg_unit hH hR hδ_C hQ_idem hQ_comm_U
    hdiag_compl hη_cont hη_nn hη_comp hη_zero hη_int hη_sum
  -- Extend `SVinv` to a continuous linear map `Tinv : L²(Ω) →L[ℂ] L²(Ω)` via `Q`.
  let projQ : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] LinearMap.range Q.toLinearMap :=
    Q.codRestrict (LinearMap.range Q.toLinearMap) fun x ↦ ⟨x, rfl⟩
  let Tinv : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
    (LinearMap.range Q.toLinearMap).subtypeL.comp (SVinv.comp projQ)
  have hTinv_val (v : Lp ℂ 2 (volume.restrict Ω)) (hv : Q v = v) :
      Tinv v = (SVinv ⟨v, (hV_mem v).mpr hv⟩).val := by
    change (SVinv ⟨Q v, ⟨v, rfl⟩⟩).val = _
    congr 2; exact Subtype.ext hv
  have hχ_memLp (x : EuclideanSpace ℝ (Fin d)) :
      MemLp (fun y ↦ (η (y - x) : ℂ)) 2 (volume.restrict Ω) :=
    ((Complex.continuous_ofReal.comp
        (hη_cont.comp (continuous_id.sub continuous_const))).memLp_of_hasCompactSupport
      ((hη_comp.comp_homeomorph (Homeomorph.subRight x)).comp_left
        Complex.ofReal_zero)).mono_measure Measure.restrict_le_self
  let χ (x : EuclideanSpace ℝ (Fin d)) : Lp ℂ 2 (volume.restrict Ω) :=
    (hχ_memLp x).toLp (fun y ↦ (η (y - x) : ℂ))
  have hχ_cont : Continuous χ :=
    continuous_toLp_translate_mollifier hpos hfin hη_cont hη_comp hχ_memLp
  let k : EuclideanSpace ℝ (Fin d) → Lp ℂ 2 (volume.restrict Ω) :=
    fun x ↦ Q ((star Tinv) (χ x))
  have hk_cont : Continuous k := Q.continuous.comp ((star Tinv).continuous.comp hχ_cont)
  have hk_mem (x : EuclideanSpace ℝ (Fin d)) : Q (k x) = k x :=
    congrArg (fun M ↦ M ((star Tinv) (χ x))) hQ_idem
  have hk_reprod (v : Lp ℂ 2 (volume.restrict Ω)) (hv : Q v = v) :
      ∀ᵐ x ∂volume.restrict (ball x₀ (2 * δ)), (v : _ → ℂ) x = ⟪k x, v⟫_ℂ := by
    let vV : LinearMap.range Q.toLinearMap := ⟨v, (hV_mem v).mpr hv⟩
    filter_upwards [mollifier_avg_ae_eq_inner hopen hfin hH hδ hball3 hη_cont hη_comp hη_zero χ
      hχ_cont (fun x ↦ (hχ_memLp x).coeFn_toLp) (SVinv vV).val (hU_int (SVinv vV).val)] with x hx
    rw [congrArg (fun u : Lp ℂ 2 (volume.restrict Ω) ↦ (u : _ → ℂ) x) (hSVinv_eq vV).symm, hx]
    rw [show ⟪k x, v⟫_ℂ = ⟪(star Tinv) (χ x), v⟫_ℂ by
        dsimp only [k]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hQ_sa,
          hv],
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hTinv_val v hv]
  exact ⟨δ, hδ, fun y hy ↦ hball3 (mem_closedBall.mpr ((mem_closedBall.mp hy).trans (by linarith))),
    k, hk_cont, hk_mem, fun v hv ↦ ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by linarith : δ ≤ 2 * δ)) (hk_reprod v hv),
    fun x hx ↦ local_rkhs_norm_const hopen hH hQ_sa hQ_idem hQ_comm_U hδ hball3 hk_cont hk_mem
      hk_reprod hx⟩

/-- On a connected open set $\Omega$ of positive finite volume, any closed subspace
$V \subseteq L^2(\Omega)$ admitting local continuous reproducing kernels of locally constant norm
is finite-dimensional. -/
private lemma finiteDimensional_of_local_rkhs {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hconn : IsConnected Ω) (hfin : volume Ω < ⊤)
    (V : Submodule ℂ (Lp ℂ 2 (volume.restrict Ω)))
    (hRKHS_local : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∃ k : EuclideanSpace ℝ (Fin d) → V,
        ContinuousOn k (ball x₀ r) ∧
        (∀ v : V, ∀ᵐ x ∂volume.restrict (ball x₀ r), (v.val : _ → ℂ) x = ⟪k x, v⟫_ℂ) ∧
        (∀ x ∈ ball x₀ r, ‖k x‖ = ‖k x₀‖)) :
    FiniteDimensional ℂ V := by
  have hagree : ∀ {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ}
      {k₁ k₂ : EuclideanSpace ℝ (Fin d) → V},
      ContinuousOn k₁ (ball x₁ r₁) → ContinuousOn k₂ (ball x₂ r₂) →
      (∀ v : V, ∀ᵐ x ∂volume.restrict (ball x₁ r₁), (v.val : _ → ℂ) x = ⟪k₁ x, v⟫_ℂ) →
      (∀ v : V, ∀ᵐ x ∂volume.restrict (ball x₂ r₂), (v.val : _ → ℂ) x = ⟪k₂ x, v⟫_ℂ) →
      ∀ y ∈ ball x₁ r₁ ∩ ball x₂ r₂, k₁ y = k₂ y := by
    intro x₁ x₂ r₁ r₂ k₁ k₂ hc₁ hc₂ hae₁ hae₂ y hy
    refine ext_inner_right ℂ fun v ↦ ?_
    by_contra hne
    have hW_open : IsOpen (ball x₁ r₁ ∩ ball x₂ r₂) := isOpen_ball.inter isOpen_ball
    have hne_open : IsOpen {z ∈ ball x₁ r₁ ∩ ball x₂ r₂ | ⟪k₁ z, v⟫_ℂ ≠ ⟪k₂ z, v⟫_ℂ} := by
      have hc1 : ContinuousOn (fun z ↦ ⟪k₁ z, v⟫_ℂ) (ball x₁ r₁ ∩ ball x₂ r₂) :=
        (hc₁.mono inter_subset_left).inner (continuousOn_const (c := v))
      have hc2 : ContinuousOn (fun z ↦ ⟪k₂ z, v⟫_ℂ) (ball x₁ r₁ ∩ ball x₂ r₂) :=
        (hc₂.mono inter_subset_right).inner (continuousOn_const (c := v))
      have hpre := (hc1.sub hc2).isOpen_inter_preimage hW_open (isOpen_ne (x := (0 : ℂ)))
      rwa [show ball x₁ r₁ ∩ ball x₂ r₂ ∩
          ((fun z ↦ ⟪k₁ z, v⟫_ℂ) - fun z ↦ ⟪k₂ z, v⟫_ℂ) ⁻¹' {y | y ≠ 0} =
          {z ∈ ball x₁ r₁ ∩ ball x₂ r₂ | ⟪k₁ z, v⟫_ℂ ≠ ⟪k₂ z, v⟫_ℂ} by
        ext z; simp [sub_ne_zero]] at hpre
    have hae12 : ∀ᵐ z ∂volume.restrict (ball x₁ r₁ ∩ ball x₂ r₂), ⟪k₁ z, v⟫_ℂ = ⟪k₂ z, v⟫_ℂ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae₁ v),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae₂ v)] with z hz1 hz2
      rw [← hz1, hz2]
    exact (hne_open.measure_pos volume ⟨y, hy, hne⟩).ne' (by
      have h0 := ae_iff.mp hae12
      rwa [Measure.restrict_apply' hW_open.measurableSet, inter_comm] at h0)
  obtain ⟨x_base, hx_base⟩ := hconn.nonempty
  let fnorm : Ω → ℝ := fun x ↦
    ‖(Classical.choose (Classical.choose_spec (hRKHS_local x.val x.property)).2.2) x.val‖
  let C : ℝ := fnorm ⟨x_base, hx_base⟩
  have hfnorm_eq (x : Ω) {r : ℝ} {k : EuclideanSpace ℝ (Fin d) → V}
      (hr : 0 < r) (hc : ContinuousOn k (ball x.val r))
      (hae : ∀ v : V, ∀ᵐ y ∂volume.restrict (ball x.val r), (v.val : _ → ℂ) y = ⟪k y, v⟫_ℂ) :
      fnorm x = ‖k x.val‖ := by
    let hs := Classical.choose_spec (hRKHS_local x.val x.property)
    let hs2 := Classical.choose_spec hs.2.2
    exact congrArg (‖·‖) (hagree hs2.1 hc hs2.2.1 hae x.val ⟨mem_ball_self hs.1, mem_ball_self hr⟩)
  have hloc_const : IsLocallyConstant fnorm := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    obtain ⟨r, hr, _, k, hc, hae, hkn⟩ := hRKHS_local x.val x.property
    filter_upwards [(isOpen_ball.preimage continuous_subtypeVal).mem_nhds (mem_ball_self hr)]
      with y hy
    obtain ⟨ry, hry, hry_sub⟩ := Metric.isOpen_iff.mp isOpen_ball y.val hy
    rw [hfnorm_eq y hry (hc.mono hry_sub)
        (fun v ↦ ae_restrict_of_ae_restrict_of_subset hry_sub (hae v)),
      hfnorm_eq x hr hc hae, hkn y.val hy]
  have : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  have hnorm_global (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ Ω) : ∃ r > 0, ball x r ⊆ Ω ∧
      ∃ k : EuclideanSpace ℝ (Fin d) → V,
        (∀ v : V, ∀ᵐ y ∂volume.restrict (ball x r), (v.val : _ → ℂ) y = ⟪k y, v⟫_ℂ) ∧
        ∀ y ∈ ball x r, ‖k y‖ = C := by
    obtain ⟨r, hr, hsub, k, hc, hae, hkn⟩ := hRKHS_local x hx
    exact ⟨r, hr, fun y hy ↦ hsub (ball_subset_closedBall hy), k, hae, fun y hy ↦ by
      rw [hkn y hy, ← hfnorm_eq ⟨x, hx⟩ hr hc hae,
        hloc_const.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x_base, hx_base⟩]⟩
  refine finiteDimensional_of_bounded_orthonormal (M := Nat.floor (C ^ 2 * volume.real Ω))
    fun N e he ↦ ?_
  have hpt_ae : ∀ᵐ y ∂volume.restrict Ω, ∑ i : Fin N, ‖((e i).val : _ → ℂ) y‖ ^ 2 ≤ C ^ 2 := by
    have hcov : Ω ⊆ ⋃ x : Ω, ball x.val (Classical.choose (hnorm_global x.val x.property)) :=
        fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (Classical.choose_spec (hnorm_global x hx)).1⟩
    obtain ⟨s, hs_count, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : Ω ↦ ball x.val (Classical.choose (hnorm_global x.val x.property)))
          (fun _ ↦ isOpen_ball)
    have hΩ_sub : Ω ⊆ ⋃ x ∈ s, ball x.val (Classical.choose (hnorm_global x.val x.property)) :=
      hcov.trans (by rw [hs_cov])
    rw [ae_restrict_iff' hopen.measurableSet, ae_iff]
    let Nset (x : Ω) : Set (EuclideanSpace ℝ (Fin d)) :=
      ball x.val (Classical.choose (hnorm_global x.val x.property)) ∩
        {y | ¬ (∑ i : Fin N, ‖((e i).val : _ → ℂ) y‖ ^ 2 ≤ C ^ 2)}
    refine measure_mono_null (t := ⋃ x ∈ s, Nset x) (fun y hy ↦ ?_)
      ((measure_biUnion_null_iff hs_count).mpr fun x _ ↦ ?_)
    · have hy' : y ∈ Ω ∧ ¬ (∑ i : Fin N, ‖((e i).val : _ → ℂ) y‖ ^ 2 ≤ C ^ 2) := not_imp.mp hy
      obtain ⟨x, hxs, hyb⟩ := mem_iUnion₂.mp (hΩ_sub hy'.1)
      exact mem_biUnion hxs ⟨hyb, hy'.2⟩
    · obtain ⟨k, hkae, hkn⟩ := (Classical.choose_spec (hnorm_global x.val x.property)).2.2
      have hball_ae : ∀ᵐ y ∂volume.restrict
          (ball x.val (Classical.choose (hnorm_global x.val x.property))),
          ∑ i : Fin N, ‖((e i).val : _ → ℂ) y‖ ^ 2 ≤ C ^ 2 := by
        filter_upwards [ae_all_iff.mpr fun i ↦ hkae (e i), ae_restrict_mem measurableSet_ball]
          with y hyi hyb
        simp_rw [hyi]
        calc ∑ i : Fin N, ‖⟪k y, e i⟫_ℂ‖ ^ 2
            = ∑ i : Fin N, ‖⟪e i, k y⟫_ℂ‖ ^ 2 :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [← inner_conj_symm, Complex.norm_conj]
          _ ≤ ‖k y‖ ^ 2 := he.sum_inner_products_le (k y)
          _ = C ^ 2 := by rw [hkn y hyb]
      have h0 := ae_iff.mp hball_ae
      rwa [Measure.restrict_apply' measurableSet_ball, inter_comm] at h0
  have hint_e (i : Fin N) : Integrable (fun y ↦ ‖((e i).val : _ → ℂ) y‖ ^ 2) (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (e i).val)
  have hsum_aux (s : Finset (Fin N)) :
      Integrable (fun y ↦ ∑ i ∈ s, ‖((e i).val : _ → ℂ) y‖ ^ 2) (volume.restrict Ω) ∧
      ∫ y in Ω, (∑ i ∈ s, ‖((e i).val : _ → ℂ) y‖ ^ 2) ∂volume = (s.card : ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      refine ⟨(hint_e i).add ih.1, ?_⟩
      rw [integral_add (hint_e i) ih.1, ← l2_norm_sq_eq_integral,
        show ‖(e i).val‖ = 1 from he.1 i, one_pow, ih.2, Finset.card_insert_of_notMem hi]
      push_cast; ring
  refine Nat.le_floor <|
    (show (N : ℝ) = ∫ y in Ω, (∑ i : Fin N, ‖((e i).val : _ → ℂ) y‖ ^ 2) ∂volume by
      simpa using (hsum_aux Finset.univ).2.symm).trans_le <|
    (integral_mono_ae (hsum_aux Finset.univ).1 (integrableOn_const hfin.ne) hpt_ae).trans_eq <| by
      rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma commute_restrict_of_stronglyCommute {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A B : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hAB : A.StronglyCommute B) {V : Submodule ℂ E}
    (hA_dom : ∀ v : V, v.val ∈ A.domain) (hB_dom : ∀ v : V, v.val ∈ B.domain)
    (TA TB : V →ₗ[ℂ] V) (hTA : ∀ v : V, (TA v).val = A ⟨v.val, hA_dom v⟩)
    (hTB : ∀ v : V, (TB v).val = B ⟨v.val, hB_dom v⟩) : Commute TA TB := by
  have hres_inv (C : E →ₗ.[ℂ] E) (hC : IsSelfAdjoint C) {w₁ w₂ : E}
      (h : C.resolvent (-Complex.I) w₁ = C.resolvent (-Complex.I) w₂) : w₁ = w₂ := by
    have hm := hC.neg_I_mem_continuousResolventSet
    rw [← LinearPMap.smul_sub_apply_resolvent hm w₁, ← LinearPMap.smul_sub_apply_resolvent hm w₂,
      show (⟨C.resolvent (-Complex.I) w₁, _⟩ : C.domain) = ⟨_, _⟩ from Subtype.ext h, h]
  have hRes_comm : Commute (A.resolvent (-Complex.I)) (B.resolvent (-Complex.I)) := by
    have hall : ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 → Commute (A.resolvent z) (B.resolvent w) :=
      ((LinearPMap.stronglyCommute_tfae hA hB).out 1 5).mp hAB
    exact hall (-Complex.I) (-Complex.I) (by simp) (by simp)
  have hTA_res (v : V) : A.resolvent (-Complex.I) ((-Complex.I) • v.val - (TA v).val) = v.val := by
    rw [hTA v]
    exact LinearPMap.resolvent_smul_sub_apply hA.neg_I_mem_continuousResolventSet ⟨v.val, hA_dom v⟩
  have hTB_res (v : V) : B.resolvent (-Complex.I) ((-Complex.I) • v.val - (TB v).val) = v.val := by
    rw [hTB v]
    exact LinearPMap.resolvent_smul_sub_apply hB.neg_I_mem_continuousResolventSet ⟨v.val, hB_dom v⟩
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  let SA : V →ₗ[ℂ] V := (-Complex.I) • LinearMap.id - TA
  let SB : V →ₗ[ℂ] V := (-Complex.I) • LinearMap.id - TB
  have hEq : (SA (SB v)).val = (SB (SA v)).val := by
    apply hres_inv B hB; apply hres_inv A hA
    have hc := congrArg (fun M : E →L[ℂ] E ↦ M (SA (SB v)).val) hRes_comm.eq
    change A.resolvent (-Complex.I) (B.resolvent (-Complex.I) (SA (SB v)).val) =
      B.resolvent (-Complex.I) (A.resolvent (-Complex.I) (SA (SB v)).val) at hc
    rw [hc]
    have hL : B.resolvent (-Complex.I) (A.resolvent (-Complex.I) (SA (SB v)).val) = v.val :=
      (congrArg _ (hTA_res (SB v))).trans (hTB_res v)
    have hR : A.resolvent (-Complex.I) (B.resolvent (-Complex.I) (SB (SA v)).val) = v.val :=
      (congrArg _ (hTB_res (SA v))).trans (hTA_res v)
    exact hL.trans hR.symm
  change (-Complex.I) • ((-Complex.I) • v.val - (TB v).val) - (TA ((-Complex.I) • v - TB v)).val =
    (-Complex.I) • ((-Complex.I) • v.val - (TA v).val) - (TB ((-Complex.I) • v - TA v)).val at hEq
  simp only [smul_sub, map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul_of_tower] at hEq
  change (TA (TB v)).val = (TB (TA v)).val
  exact add_right_cancel (b := (-Complex.I) • (-Complex.I) • v.val - (-Complex.I) • (TB v).val -
    (-Complex.I) • (TA v).val) (by
    calc _ = (-Complex.I) • (-Complex.I) • v.val - (-Complex.I) • (TB v).val -
            ((-Complex.I) • (TA v).val - (TA (TB v)).val) := by abel
      _ = (-Complex.I) • (-Complex.I) • v.val - (-Complex.I) • (TA v).val -
            ((-Complex.I) • (TB v).val - (TB (TA v)).val) := hEq
      _ = _ := by abel)

/-- Each spectral cutoff projection `Q` on `[-R, R]^d` maps `L²(Ω)` into the algebraic span of
joint Fourier eigenfunctions on a connected open domain `Ω` of positive finite volume. -/
private lemma spectralCutoff_mem_span_posExpCharLp
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {R : ℝ} (hR : 0 < R)
    {Q : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hQ_sa : star Q = Q) (hQ_idem : Q * Q = Q)
    (hQ_absorb : ∀ j : Fin d,
      ((H j).realSpectralPVM (hH.isSelfAdjoint j)).proj (Icc (-R) R) measurableSet_Icc * Q = Q)
    (hQ_comm_U : ∀ t, Commute Q (unitaryRepOfMomentumExtension hH t))
    (hQ_comm_P : ∀ (j : Fin d) (s : Set ℝ) (hs : MeasurableSet s),
      Commute Q (((H j).realSpectralPVM (hH.isSelfAdjoint j)).proj s hs))
    (f : Lp ℂ 2 (volume.restrict Ω)) :
    Q f ∈ Submodule.span ℂ
        (Set.range fun l : jointEigenvalueSpectrum H ↦ posExpCharLp Ω l.val) := by
  let L2Ω := Lp ℂ 2 (volume.restrict Ω)
  let P (j : Fin d) := (H j).realSpectralPVM (hH.isSelfAdjoint j)
  let V : Submodule ℂ L2Ω := LinearMap.range Q.toLinearMap
  have hV_mem (g : L2Ω) : g ∈ V ↔ Q g = g :=
    ⟨fun ⟨x, hx⟩ ↦ hx ▸ congrArg (fun M : L2Ω →L[ℂ] L2Ω ↦ M x) hQ_idem, fun hg ↦ ⟨g, hg⟩⟩
  have : CompleteSpace V := completeSpace_range_of_idem hQ_idem
  have hdiag_compl (j : Fin d) (v : V) : ((P j).diag v.val) (Icc (-R) R)ᶜ = 0 := by
    have hvP : (P j).proj (Icc (-R) R) measurableSet_Icc v.val = v.val := by
      simpa only [mul_apply_eq_comp, (hV_mem v.val).mp v.property] using
        congrArg (fun M : L2Ω →L[ℂ] L2Ω ↦ M v.val) (hQ_absorb j)
    have htr := (P j).norm_sq_proj_apply (Icc (-R) R)ᶜ measurableSet_Icc.compl v.val
    rw [(P j).proj_compl _ measurableSet_Icc] at htr
    simp only [sub_apply, ContinuousLinearMap.id_apply, hvP, sub_self, norm_zero,
      zero_pow two_ne_zero] at htr
    exact ((ENNReal.toReal_eq_zero_iff _).mp htr.symm).resolve_right (measure_ne_top _ _)
  have hV_dom (j : Fin d) (v : V) : v.val ∈ (H j).domain := by
    rw [LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM (hH.isSelfAdjoint j)]
    refine Integrable.mono' (integrable_const (R ^ 2))
      (by fun_prop : Continuous fun s : ℝ ↦ s ^ 2).aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr (hdiag_compl j v)] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_pos hR]; exact abs_le.mpr hs
  have hV_inv (j : Fin d) (v : V) : H j ⟨v.val, hV_dom j v⟩ ∈ V := by
    have hint := (LinearPMap.intertwines_iff_forall_commute_realSpectralPVM_proj
      (hH.isSelfAdjoint j) Q).mpr (hQ_comm_P j)
    rw [hV_mem, hint.apply_eq ⟨v.val, hV_dom j v⟩]
    exact congrArg (H j) (Subtype.ext ((hV_mem v.val).mp v.property))
  have hV_fin : FiniteDimensional ℂ V :=
    finiteDimensional_of_local_rkhs hopen hconn hfin V fun x₀ hx₀ ↦ by
      obtain ⟨r, hr, hsub, k, hk_cont, hk_mem, hk_reprod, hk_norm⟩ :=
        exists_local_rkhs_on_cutoff hopen hpos hfin hH hR hQ_sa hQ_idem hQ_comm_U hdiag_compl x₀ hx₀
      exact ⟨r, hr, hsub, fun x ↦ ⟨k x, (hV_mem _).mpr (hk_mem x)⟩,
        (hk_cont.subtype_mk _).continuousOn, fun v ↦ hk_reprod v.val
            ((hV_mem v.val).mp v.property), hk_norm⟩
  let T (j : Fin d) : V →ₗ[ℂ] V :=
    { toFun := fun v ↦ ⟨H j ⟨v.val, hV_dom j v⟩, hV_inv j v⟩
      map_add' := fun u v ↦ Subtype.ext <|
        LinearPMap.map_add (H j) ⟨u.val, hV_dom j u⟩ ⟨v.val, hV_dom j v⟩
      map_smul' := fun c v ↦ Subtype.ext (LinearPMap.map_smul (H j) c ⟨v.val, hV_dom j v⟩) }
  have hT_sym (j : Fin d) : (T j).IsSymmetric := fun u v ↦
    (hH.isSelfAdjoint j).isFormalAdjoint ⟨u.val, hV_dom j u⟩ ⟨v.val, hV_dom j v⟩
  have hT_comm (j k : Fin d) : Commute (T j) (T k) :=
    commute_restrict_of_stronglyCommute (hH.isSelfAdjoint j) (hH.isSelfAdjoint k)
      (hH.stronglyCommute j k) (hV_dom j) (hV_dom k) (T j) (T k) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hmap_le : Submodule.map V.subtype
      (⨆ (lam : Fin d → ℝ), ⨅ j : Fin d, Module.End.eigenspace (T j) (lam j : ℂ)) ≤
      Submodule.span ℂ (Set.range fun l : jointEigenvalueSpectrum H ↦ posExpCharLp Ω l.val) := by
    rw [Submodule.map_iSup]; refine iSup_le fun lam ↦ ?_
    rintro _ ⟨v, hv, rfl⟩
    let lamE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 lam
    have hv_eig : v.val ∈ jointEigenspace H lamE := mem_jointEigenspace_iff.mpr fun j ↦
      ⟨hV_dom j v, congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp
        ((Submodule.mem_iInf _).mp hv j))⟩
    change v.val ∈ _
    by_cases hv0 : v.val = 0
    · rw [hv0]; exact Submodule.zero_mem _
    · have hlam_mem : lamE ∈ jointEigenvalueSpectrum H :=
        mem_jointEigenvalueSpectrum_iff.mpr fun hbot ↦ hv0 (by simpa [hbot] using hv_eig)
      obtain ⟨c, hc⟩ :=
        exists_eq_smul_posExpCharLp_of_mem_jointEigenspace hopen hconn hfin hH hv_eig
      rw [hc]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨lamE, hlam_mem⟩, rfl⟩)
  exact hmap_le ⟨⟨Q f, ⟨f, rfl⟩⟩,
    (iSup_jointEigenspace_bounded_eq_top d T hT_sym hT_comm).symm ▸ Submodule.mem_top, rfl⟩

/-- **Fuglede–Jorgensen–Pedersen (converse direction)**: on a connected open set
$\Omega \subseteq \mathbb{R}^d$ with $0 < \mathrm{vol}(\Omega) < \infty$, the joint eigenvalue
spectrum of any commuting momentum extension `H` is a Lebesgue spectrum for $\Omega$. -/
theorem hasLebesgueSpectrum_jointEigenvalueSpectrum_of_isConnected
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) :
    HasLebesgueSpectrum Ω (jointEigenvalueSpectrum H) := by
  let L2Ω := Lp ℂ 2 (volume.restrict Ω)
  let U := unitaryRepOfMomentumExtension hH
  let hU := isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH
  let P (j : Fin d) := (H j).realSpectralPVM (hH.isSelfAdjoint j)
  have hP_comm (j k : Fin d) (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      Commute ((P j).proj s hs) ((P k).proj t ht) := by
    have hall : ∀ (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t),
        Commute ((P j).proj s hs) ((P k).proj t ht) :=
      ((LinearPMap.stronglyCommute_tfae (hH.isSelfAdjoint j) (hH.isSelfAdjoint k)).out 1 3).mp
        (hH.stronglyCommute j k)
    exact hall s t hs ht
  let Q (R : ℝ) : L2Ω →L[ℂ] L2Ω :=
    ((List.finRange d).map fun j ↦ (P j).proj (Icc (-R) R) measurableSet_Icc).prod
  have hQ_sa (R : ℝ) : star (Q R) = Q R := star_list_prod_of_comm
    (fun j ↦ ((P j).isStarProjection_proj _ measurableSet_Icc).isSelfAdjoint.star_eq)
    (fun j k ↦ hP_comm j k _ _ measurableSet_Icc measurableSet_Icc) _
  have hQ_idem (R : ℝ) : Q R * Q R = Q R := by
    dsimp only [Q]
    rw [← list_prod_mul_of_comm _ fun j k ↦ hP_comm j k _ _ measurableSet_Icc measurableSet_Icc]
    congr 1; exact List.map_congr_left fun j _ ↦
      ((P j).isStarProjection_proj _ measurableSet_Icc).isIdempotentElem
  have hQ_absorb (R : ℝ) (j : Fin d) : (P j).proj (Icc (-R) R) measurableSet_Icc * Q R = Q R :=
    list_prod_absorb_of_mem
      (fun k ↦ ((P k).isStarProjection_proj _ measurableSet_Icc).isIdempotentElem)
      (fun a b ↦ hP_comm a b _ _ measurableSet_Icc measurableSet_Icc) _ (List.mem_finRange j)
  have hQ_comm_U (R : ℝ) (t : EuclideanSpace ℝ (Fin d)) : Commute (Q R) (U t) := by
    change Commute (Q R) (unitaryRepOfMomentumExtension hH t)
    rw [unitaryRep_eq_list_prod hU t]
    refine commute_list_prod_right _ fun k ↦ (commute_list_prod_right _ fun j ↦ ?_).symm
    rw [unitaryRepOfMomentumExtension_single hH k (t k)]
    exact (((P k).forall_commute_integral_iff _).mpr
      (fun s hs ↦ hP_comm j k _ s measurableSet_Icc hs) _).symm
  have hQ_comm_P (R : ℝ) (j : Fin d) (s : Set ℝ) (hs : MeasurableSet s) :
      Commute (Q R) ((P j).proj s hs) :=
    (commute_list_prod_right _ fun k ↦ (hP_comm k j _ _ measurableSet_Icc hs).symm).symm
  rw [hasLebesgueSpectrum_iff_orthogonal]
  refine ⟨hopen.measurableSet, hpos, hfin, fun l₁ l₂ hne ↦ ?_, eq_top_iff.mpr fun f _ ↦ ?_⟩
  · have hmem (l : jointEigenvalueSpectrum H) : posExpCharLp Ω l.val ∈ jointEigenspace H l.val :=
      (posExpCharLp_mem_jointEigenspace_iff hopen hfin hH l.val).mp
        ((mem_jointEigenvalueSpectrum_iff_mem_domain hopen hconn hpos hfin hH l.val).mp l.property)
    exact Submodule.isOrtho_iff_inner_eq.mp
      (jointEigenspace_orthogonal (fun j ↦ (hH.isSelfAdjoint j).isFormalAdjoint)
        fun h ↦ hne (Subtype.ext h)) _ (hmem l₁) _ (hmem l₂)
  · have htend : Tendsto (fun n : ℕ ↦ Q ((n : ℝ) + 1) f) atTop (𝓝 f) := by
      let Aproj : Fin d → ℕ → (L2Ω →L[ℂ] L2Ω) :=
        fun j n ↦ (P j).proj (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) measurableSet_Icc
      refine tendsto_list_prod_clm Aproj
        (fun j n ↦ ((P j).isStarProjection_proj _ measurableSet_Icc).norm_le) (fun j v ↦ ?_)
        (List.finRange d) f
      let F : ℕ → BoundedBorelFunction ℝ := fun n ↦
        BoundedBorelFunction.indicator (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) measurableSet_Icc 1
      have hconv := (P j).tendsto_integral_apply_filter_of_dominated_convergence
        (F := F) (f := 1) (M := 1) v
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
          dsimp only [F]; rw [BoundedBorelFunction.indicator_apply]
          by_cases hx : x ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
          · rw [indicator_of_mem hx, one_apply, norm_one]
          · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one)
        (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
          filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with n hn
          have hmem : x ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
            abs_le.mp ((Nat.le_ceil |x|).trans (by exact_mod_cast hn.trans (Nat.le_succ n)))
          dsimp only [F]; rw [BoundedBorelFunction.indicator_apply, indicator_of_mem hmem])
      rw [map_one, one_apply_eq_self] at hconv
      exact hconv.congr fun n ↦ by
        dsimp only [F, Aproj]; rw [(P j).integral_indicator measurableSet_Icc]
    exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦
      spectralCutoff_mem_span_posExpCharLp hopen hconn hpos hfin hH (by positivity)
        (hQ_sa _) (hQ_idem _) (hQ_absorb _) (hQ_comm_U _) (hQ_comm_P _) f)

/-- **Fuglede–Jorgensen–Pedersen Theorem**: a connected open set $\Omega \subseteq \mathbb{R}^d$
with $0 < \mathrm{vol}(\Omega) < \infty$ satisfies the momentum extension property if and only if
$\Omega$ is a spectral set. -/
theorem hasMomentumExtensionProperty_iff_isSpectralSet_of_isConnected
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    HasMomentumExtensionProperty Ω ↔ IsSpectralSet Ω :=
  ⟨fun h ↦ let ⟨_, hH⟩ := (hasMomentumExtensionProperty_def Ω).mp h
      (hasLebesgueSpectrum_jointEigenvalueSpectrum_of_isConnected
        hopen hconn hpos hfin hH).isSpectralSet,
   hasMomentumExtensionProperty_of_isSpectralSet hopen⟩

/-- Set-level spectral correspondence: on a connected open set $\Omega \subseteq \mathbb{R}^d$
with $0 < \mathrm{vol}(\Omega) < \infty$, the set of Lebesgue spectra of $\Omega$ coincides with
the set of joint eigenvalue spectra of commuting momentum extensions on $L^2(\Omega)$. -/
theorem setOf_hasLebesgueSpectrum_eq_setOf_jointEigenvalueSpectrum
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    {Λ : Set (EuclideanSpace ℝ (Fin d)) | HasLebesgueSpectrum Ω Λ} =
      {Λ | ∃ H, IsCommutingMomentumExtension Ω H ∧ jointEigenvalueSpectrum H = Λ} := by
  ext Λ
  exact ⟨fun hΛ ↦ ⟨momentumExtensionOfSpectrum hΛ,
      isCommutingMomentumExtension_momentumExtensionOfSpectrum hopen hΛ,
      jointEigenvalueSpectrum_momentumExtensionOfSpectrum hΛ⟩,
    fun ⟨_, hH, h⟩ ↦ h ▸ hasLebesgueSpectrum_jointEigenvalueSpectrum_of_isConnected
      hopen hconn hpos hfin hH⟩

/-- **Canonical bijection**: on a connected open set $\Omega \subseteq \mathbb{R}^d$ with
$0 < \mathrm{vol}(\Omega) < \infty$, Lebesgue spectra of $\Omega$ are in canonical bijection with
commuting momentum extensions on $L^2(\Omega)$. -/
@[expose] def lebesgueSpectrumEquivCommutingMomentumExtension {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hconn : IsConnected Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    {Λ : Set (EuclideanSpace ℝ (Fin d)) // HasLebesgueSpectrum Ω Λ} ≃
      {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω) //
        IsCommutingMomentumExtension Ω H} where
  toFun Λ := ⟨momentumExtensionOfSpectrum Λ.property,
    isCommutingMomentumExtension_momentumExtensionOfSpectrum hopen Λ.property⟩
  invFun H := ⟨jointEigenvalueSpectrum H.val,
    hasLebesgueSpectrum_jointEigenvalueSpectrum_of_isConnected hopen hconn hpos hfin H.property⟩
  left_inv Λ := Subtype.ext (jointEigenvalueSpectrum_momentumExtensionOfSpectrum Λ.property)
  right_inv H := Subtype.ext <|
    (eq_momentumExtensionOfSpectrum_of_eigenvalues hopen
      (hasLebesgueSpectrum_jointEigenvalueSpectrum_of_isConnected hopen hconn hpos hfin H.property)
      H.property fun lam hlam ↦
        (mem_jointEigenvalueSpectrum_iff_mem_domain hopen hconn hpos hfin H.property lam).mp
            hlam).symm

/-- Canonical equivalence between `{Λ // HasLebesgueSpectrum Ω Λ}` and the subtype of joint
eigenvalue spectra of commuting momentum extensions on $L^2(\Omega)$. -/
def lebesgueSpectrumEquivJointSpectrum {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hconn : IsConnected Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    {Λ : Set (EuclideanSpace ℝ (Fin d)) // HasLebesgueSpectrum Ω Λ} ≃
      {Λ : Set (EuclideanSpace ℝ (Fin d)) //
        ∃ H, IsCommutingMomentumExtension Ω H ∧ jointEigenvalueSpectrum H = Λ} :=
  Equiv.subtypeEquivRight fun Λ ↦ by
    simpa using Set.ext_iff.mp
      (setOf_hasLebesgueSpectrum_eq_setOf_jointEigenvalueSpectrum hopen hconn hpos hfin) Λ

/-- **Eigenspace decomposition summary**: on a connected open set $\Omega \subseteq \mathbb{R}^d$
with $0 < \mathrm{vol}(\Omega) < \infty$, the joint eigenspaces of any commuting momentum
extension `H` are pairwise orthogonal one-dimensional Fourier lines spanning a dense subspace of
$L^2(\Omega)$. -/
theorem topologicalClosure_iSup_jointEigenspace_eq_top {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hconn : IsConnected Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) :
    (⨆ lam ∈ jointEigenvalueSpectrum H, jointEigenspace H lam).topologicalClosure = ⊤ := by
  have hspec := hasLebesgueSpectrum_jointEigenvalueSpectrum_of_isConnected hopen hconn hpos hfin hH
  have hdense := (hasLebesgueSpectrum_iff_orthogonal.mp hspec).2.2.2.2
  refine eq_top_iff.mpr (hdense ▸ Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨l, rfl⟩
  refine Submodule.mem_iSup_of_mem l.val (Submodule.mem_iSup_of_mem l.property ?_)
  exact (posExpCharLp_mem_jointEigenspace_iff hopen hfin hH l.val).mp
    ((mem_jointEigenvalueSpectrum_iff_mem_domain hopen hconn hpos hfin hH l.val).mp l.property)

/-- Forward action of `lebesgueSpectrumEquivCommutingMomentumExtension`. -/
@[simp] theorem lebesgueSpectrumEquivCommutingMomentumExtension_apply
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (Λ : {Λ : Set (EuclideanSpace ℝ (Fin d)) // HasLebesgueSpectrum Ω Λ}) :
    (lebesgueSpectrumEquivCommutingMomentumExtension hopen hconn hpos hfin Λ).val =
      momentumExtensionOfSpectrum Λ.property := rfl

/-- Inverse action of `lebesgueSpectrumEquivCommutingMomentumExtension`. -/
@[simp] theorem lebesgueSpectrumEquivCommutingMomentumExtension_symm_apply
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (H : {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω) //
      IsCommutingMomentumExtension Ω H}) :
    ((lebesgueSpectrumEquivCommutingMomentumExtension hopen hconn hpos hfin).symm H).val =
      jointEigenvalueSpectrum H.val := rfl

end ConverseFJP

end MeasureTheory
