/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Counting
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Geometry

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rigid Isometry Invariance and Dilation Scaling of Variational Dirichlet Spectra

Establishes under standard Lean axioms rigid affine-isometry invariance and positive dilation
scaling laws for the Courant–Fischer variational Dirichlet eigenvalues
`TauCeti.PDE.dirichletVariationalEigenvalue` and non-strict counting function
`TauCeti.PDE.dirichletCountingLe` on arbitrary open subsets `Ω ⊆ ℝ^n`.

## Main declarations

* `DirichletLaplacian.dirichletVariationalEigenvalue_mapOpen`: rigid isometry invariance
  `λ_k(e Ω) = λ_k(Ω)` for every affine isometry equivalence `e` of `ℝ^n`.
* `DirichletLaplacian.dirichletCountingLe_mapOpen`: rigid isometry invariance
  `N_{e Ω}(λ) = N_Ω(λ)`.
* `DirichletLaplacian.dirichletVariationalEigenvalue_scaleOpen`: dilation scaling law
  `λ_k(a Ω) = λ_k(Ω) / a²` for `a > 0`.
* `DirichletLaplacian.dirichletCountingLe_scaleOpen`: dilation scaling law
  `N_{a Ω}(λ) = N_Ω(a² λ)` for `a > 0`.
* `DirichletLaplacian.dirichletVariationalEigenvalue_scaleOpen_two_unitSquareDomain_one`,
  `DirichletLaplacian.dirichletVariationalEigenvalue_vaddConst_unitSquareDomain_one`,
  `DirichletLaplacian.dirichletCountingLe_scaleOpen_two_unitSquareDomain_half_pi_sq`,
  `DirichletLaplacian.dirichletCountingLe_scaleOpen_two_unitSquareDomain_quarter_pi_sq`,
  `DirichletLaplacian.dirichletCountingLe_vaddConst_unitSquareDomain_five_pi_sq`: concrete
  non-vacuity and sharpness witnesses on `(0, 1)²`.

## References

* Kei Funano, *Some universal inequalities for Dirichlet eigenvalues of the Laplacian on a
  Euclidean convex domain*, arXiv:2604.11114 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DirichletLaplacian

open Filter _root_.MeasureTheory Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### Abstract Rayleigh Scaling Transfer -/

section AbstractScaling

private theorem sSup_subspaceInf_eq_mul_of_linearEquiv {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (R₁ : V₁ → ℝ) (R₂ : V₂ → ℝ) (T : V₁ ≃ₗ[ℝ] V₂) {c : ℝ} (hc : 0 < c)
    (hR : ∀ u, R₁ u = c * R₂ (T u)) (m : ℕ) :
    sSup {y : ℝ | ∃ F : V₁ →ₗ[ℝ] (Fin m → ℝ), (LinearMap.ker F : Set V₁).Nontrivial ∧
        sInf {r : ℝ | ∃ u ∈ LinearMap.ker F, u ≠ 0 ∧ R₁ u = r} = y} =
      c * sSup {y : ℝ | ∃ G : V₂ →ₗ[ℝ] (Fin m → ℝ), (LinearMap.ker G : Set V₂).Nontrivial ∧
        sInf {r : ℝ | ∃ v ∈ LinearMap.ker G, v ≠ 0 ∧ R₂ v = r} = y} := by
  have hset_E (E : Submodule ℝ V₁) :
      {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ R₁ u = r} =
        c • {r : ℝ | ∃ v ∈ E.map T.toLinearMap, v ≠ 0 ∧ R₂ v = r} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, Submodule.mem_map]
    constructor
    · rintro ⟨u, huE, hu0, rfl⟩
      refine ⟨R₂ (T u), ⟨T u, ⟨u, huE, rfl⟩, ?_, rfl⟩, (hR u).symm⟩
      exact fun h ↦ hu0 (T.injective (h.trans (map_zero T).symm))
    · rintro ⟨_, ⟨v, ⟨u, huE, rfl⟩, hv0, rfl⟩, rfl⟩
      exact ⟨u, huE, fun h ↦ hv0 (h ▸ map_zero T.toLinearMap), hR u⟩
  have hinf_E (E : Submodule ℝ V₁) :
      sInf {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ R₁ u = r} =
        c * sInf {r : ℝ | ∃ v ∈ E.map T.toLinearMap, v ≠ 0 ∧ R₂ v = r} := by
    rw [hset_E, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]
  have hset :
      {y : ℝ | ∃ F : V₁ →ₗ[ℝ] (Fin m → ℝ), (LinearMap.ker F : Set V₁).Nontrivial ∧
        sInf {r : ℝ | ∃ u ∈ LinearMap.ker F, u ≠ 0 ∧ R₁ u = r} = y} =
      c • {y : ℝ | ∃ G : V₂ →ₗ[ℝ] (Fin m → ℝ), (LinearMap.ker G : Set V₂).Nontrivial ∧
        sInf {r : ℝ | ∃ v ∈ LinearMap.ker G, v ≠ 0 ∧ R₂ v = r} = y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨F, ⟨x, hx, y', hy', hxy⟩, rfl⟩
      let G : V₂ →ₗ[ℝ] (Fin m → ℝ) := F.comp T.symm.toLinearMap
      have hker_eq : LinearMap.ker G = (LinearMap.ker F).map T.toLinearMap := by
        ext v
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          Submodule.mem_map, G]
        exact ⟨fun hv ↦ ⟨T.symm v, hv, T.apply_symm_apply v⟩,
          fun ⟨u, hu, huv⟩ ↦ by simpa only [← huv, T.symm_apply_apply] using hu⟩
      have hkerG : (LinearMap.ker G : Set V₂).Nontrivial := by
        rw [hker_eq]
        exact ⟨T x, ⟨x, hx, rfl⟩, T y', ⟨y', hy', rfl⟩, fun h ↦ hxy (T.injective h)⟩
      refine ⟨sInf {r : ℝ | ∃ v ∈ LinearMap.ker G, v ≠ 0 ∧ R₂ v = r}, ⟨G, hkerG, rfl⟩, ?_⟩
      rw [hinf_E (LinearMap.ker F), hker_eq]
    · rintro ⟨_, ⟨G, ⟨x, hx, y', hy', hxy⟩, rfl⟩, rfl⟩
      let F : V₁ →ₗ[ℝ] (Fin m → ℝ) := G.comp T.toLinearMap
      have hker_eq : (LinearMap.ker F).map T.toLinearMap = LinearMap.ker G := by
        ext v
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, F]
        exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu,
          fun hv ↦ ⟨T.symm v, by simpa only [T.apply_symm_apply] using hv, T.apply_symm_apply v⟩⟩
      have hkerF : (LinearMap.ker F : Set V₁).Nontrivial :=
        ⟨T.symm x, by simpa [F] using hx, T.symm y', by simpa [F] using hy',
          fun h ↦ hxy (T.symm.injective h)⟩
      refine ⟨F, hkerF, ?_⟩
      rw [hinf_E (LinearMap.ker F), hker_eq]
  rw [hset, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]

/-- Transfer `dirichletVariationalEigenvalue` along a linear equivalence `T` scaling the Dirichlet
Rayleigh quotient by a positive constant `c`. -/
private theorem dirichletVariationalEigenvalue_eq_mul_of_linearEquiv {n₁ n₂ : ℕ}
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (T : W1p0 volume Ω₁ 2 ≃ₗ[ℝ] W1p0 volume Ω₂ 2) {c : ℝ} (hc : 0 < c)
    (hR : ∀ u, dirichletRayleighQuotient u = c * dirichletRayleighQuotient (T u)) (k : ℕ) :
    dirichletVariationalEigenvalue Ω₁ k = c * dirichletVariationalEigenvalue Ω₂ k := by
  rw [dirichletVariationalEigenvalue_def, dirichletVariationalEigenvalue_def]
  simp_rw [subspaceRayleighInf_def]
  exact sSup_subspaceInf_eq_mul_of_linearEquiv dirichletRayleighQuotient
    dirichletRayleighQuotient T hc hR (k - 1)

end AbstractScaling

/-! ### Rigid Isometry Invariance -/

section IsometryInvariance

variable {n : ℕ}

/-- Pullback continuous linear map `W^{1,2}(e Ω) →L[ℝ] W^{1,2}(Ω)` for an affine isometry `e`. -/
private def mapOpenPullL (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p volume (mapOpen e Ω) 2 →L[ℝ] W1p volume Ω 2 :=
  W1p.compAffineIsometryEquivL (p := 2) e (e.injective.preimage_image _).symm

/-- Pushforward continuous linear map `W^{1,2}(Ω) →L[ℝ] W^{1,2}(e Ω)` for an affine isometry `e`. -/
private def mapOpenPushL (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p volume Ω 2 →L[ℝ] W1p volume (mapOpen e Ω) 2 :=
  W1p.compAffineIsometryEquivL (p := 2) e.symm (e.toEquiv.image_eq_preimage_symm _)

/-- Pullback linear equivalence `W^{1,2}_0(e Ω) ≃ₗ[ℝ] W^{1,2}_0(Ω)` for an affine isometry `e`. -/
private def mapOpenW1p0Equiv (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume (mapOpen e Ω) 2 ≃ₗ[ℝ] W1p0 volume Ω 2 where
  toFun u := ⟨mapOpenPullL e Ω (u : W1p volume (mapOpen e Ω) 2),
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule e (e.injective.preimage_image _).symm u.property⟩
  invFun v := ⟨mapOpenPushL e Ω (v : W1p volume Ω 2),
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule e.symm
      (e.toEquiv.image_eq_preimage_symm _) v.property⟩
  map_add' u v := Subtype.ext (map_add (mapOpenPullL e Ω)
    (u : W1p volume (mapOpen e Ω) 2) (v : W1p volume (mapOpen e Ω) 2))
  map_smul' r u := Subtype.ext (map_smul (mapOpenPullL e Ω) r
    (u : W1p volume (mapOpen e Ω) 2))
  left_inv u := Subtype.ext <| W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
    e (e.injective.preimage_image _).symm (e.toEquiv.image_eq_preimage_symm _)
    (u : W1p volume (mapOpen e Ω) 2)
  right_inv v := Subtype.ext <| W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
    e.symm (e.toEquiv.image_eq_preimage_symm _) (e.injective.preimage_image _).symm
    (v : W1p volume Ω 2)

private theorem coe_mapOpenW1p0Equiv
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p0 volume (mapOpen e Ω) 2) :
    (mapOpenW1p0Equiv e Ω u : W1p volume Ω 2) =
      mapOpenPullL e Ω (u : W1p volume (mapOpen e Ω) 2) :=
  rfl

private theorem dirichletEnergy_mapOpenW1p0Equiv
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p0 volume (mapOpen e Ω) 2) :
    dirichletEnergy (mapOpenW1p0Equiv e Ω u) = dirichletEnergy u := by
  let u' : W1p volume (mapOpen e Ω) 2 := u
  have hpre : (Ω : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (mapOpen e Ω : Set _) :=
    (e.injective.preimage_image _).symm
  have hgrad := W1p.gradient_compAffineIsometryEquivL_ae (p := 2) e hpre u'
  rw [dirichletEnergy_eq_setIntegral (mapOpenW1p0Equiv e Ω u), coe_mapOpenW1p0Equiv,
    dirichletEnergy_eq_setIntegral u]
  calc ∫ x in (Ω : Set _), ‖W1p.gradient (mapOpenPullL e Ω u') x‖ ^ 2
      = ∫ x in (Ω : Set _), ‖W1p.gradient u' (e x)‖ ^ 2 :=
        integral_congr_ae (hgrad.mono fun x hx ↦ by
          dsimp only; rw [mapOpenPullL, hx, e.linearIsometryEquiv.symm.norm_map])
    _ = ∫ y in (mapOpen e Ω : Set _), ‖W1p.gradient u' y‖ ^ 2 := by
        rw [hpre, e.measurePreserving.setIntegral_preimage_emb
          e.toHomeomorph.measurableEmbedding (fun y ↦ ‖W1p.gradient u' y‖ ^ 2)
          (mapOpen e Ω : Set _)]

private theorem dirichletL2NormSq_mapOpenW1p0Equiv
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p0 volume (mapOpen e Ω) 2) :
    dirichletL2NormSq (mapOpenW1p0Equiv e Ω u) = dirichletL2NormSq u := by
  let u' : W1p volume (mapOpen e Ω) 2 := u
  have hpre : (Ω : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (mapOpen e Ω : Set _) :=
    (e.injective.preimage_image _).symm
  have hval := W1p.value_compAffineIsometryEquivL_ae (p := 2) e hpre u'
  rw [dirichletL2NormSq_eq_setIntegral (mapOpenW1p0Equiv e Ω u), coe_mapOpenW1p0Equiv,
    dirichletL2NormSq_eq_setIntegral u]
  calc ∫ x in (Ω : Set _), (W1p.value (mapOpenPullL e Ω u') x) ^ 2
      = ∫ x in (Ω : Set _), (W1p.value u' (e x)) ^ 2 :=
        integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [mapOpenPullL, hx])
    _ = ∫ y in (mapOpen e Ω : Set _), (W1p.value u' y) ^ 2 := by
        rw [hpre, e.measurePreserving.setIntegral_preimage_emb
          e.toHomeomorph.measurableEmbedding (fun y ↦ (W1p.value u' y) ^ 2)
          (mapOpen e Ω : Set _)]

/-- **Rigid isometry invariance of variational Dirichlet eigenvalues**: for any affine isometry
equivalence `e` of `ℝ^n`, any open set `Ω ⊆ ℝ^n`, and every `k : ℕ`,
`λ_k(e Ω) = λ_k(Ω)`. -/
theorem dirichletVariationalEigenvalue_mapOpen
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    dirichletVariationalEigenvalue (mapOpen e Ω) k = dirichletVariationalEigenvalue Ω k := by
  have h := dirichletVariationalEigenvalue_eq_mul_of_linearEquiv (mapOpenW1p0Equiv e Ω) one_pos
    (fun u ↦ by
      rw [one_mul, dirichletRayleighQuotient_def u,
        dirichletRayleighQuotient_def (mapOpenW1p0Equiv e Ω u)]
      exact congrArg₂ (· / ·)
        (dirichletEnergy_mapOpenW1p0Equiv e Ω u).symm
        (dirichletL2NormSq_mapOpenW1p0Equiv e Ω u).symm) k
  simpa only [one_mul] using h

/-- **Rigid isometry invariance of the Dirichlet counting function**: for any affine isometry
equivalence `e` of `ℝ^n`, any open set `Ω ⊆ ℝ^n`, and any `lam : ℝ`,
`N_{e Ω}(lam) = N_Ω(lam)`. -/
theorem dirichletCountingLe_mapOpen
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    dirichletCountingLe (mapOpen e Ω) lam = dirichletCountingLe Ω lam := by
  simp only [dirichletCountingLe_def, dirichletVariationalEigenvalue_mapOpen]

end IsometryInvariance

/-! ### Dilation Scaling Laws -/

section ScalingLaws

variable {n : ℕ}

private def smulCLM (a : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))

private theorem fderiv_smul_eq (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ a • y) x = smulCLM a :=
  (smulCLM a).hasFDerivAt.fderiv

private theorem norm_fderiv_smul_le {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ a • y) x‖ ≤ a := by
  rw [fderiv_smul_eq, smulCLM, norm_smul, Real.norm_of_nonneg ha.le]
  exact mul_le_of_le_one_right ha.le ContinuousLinearMap.norm_id_le

private theorem abs_det_fderiv_smul {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin n)) :
    a ^ n ≤ |(fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ a • y) x).det| := by
  rw [fderiv_smul_eq, smulCLM, ContinuousLinearMap.det]
  have hcoe : ((a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = a • LinearMap.id := rfl
  rw [hcoe, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace,
    Fintype.card_fin, abs_of_pos (pow_pos ha n)]

private def scalePullL (a : ℝ) (ha : 0 < a) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p volume (scaleOpen a ha Ω) 2 →L[ℝ] W1p volume Ω 2 :=
  W1p.compL (U := Ω) (V := scaleOpen a ha Ω)
    (fun x : EuclideanSpace ℝ (Fin n) ↦ a • x) ENNReal.ofNat_ne_top
    (smulCLM a).differentiable.differentiableOn
    ((smul_right_injective _ ha.ne').injOn)
    (fun _ hx ↦ ⟨_, hx, rfl⟩)
    (fun x _ ↦ norm_fderiv_smul_le ha x)
    (pow_pos ha n)
    (fun x _ ↦ abs_det_fderiv_smul ha x)

private def scalePushL (a : ℝ) (ha : 0 < a) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p volume Ω 2 →L[ℝ] W1p volume (scaleOpen a ha Ω) 2 :=
  W1p.compL (U := scaleOpen a ha Ω) (V := Ω)
    (fun y : EuclideanSpace ℝ (Fin n) ↦ a⁻¹ • y) ENNReal.ofNat_ne_top
    (smulCLM a⁻¹).differentiable.differentiableOn
    ((smul_right_injective _ (inv_ne_zero ha.ne')).injOn)
    (by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
    (fun y _ ↦ norm_fderiv_smul_le (inv_pos.mpr ha) y)
    (pow_pos (inv_pos.mpr ha) n)
    (fun y _ ↦ abs_det_fderiv_smul (inv_pos.mpr ha) y)

private theorem value_scalePullL_ae (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume (scaleOpen a ha Ω) 2) :
    W1p.value (scalePullL a ha Ω u) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ W1p.value u (a • x) :=
  W1p.value_compL_ae (U := Ω) (V := scaleOpen a ha Ω) _ _ _ _ _ _ _ _ u

private theorem gradient_scalePullL_ae (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume (scaleOpen a ha Ω) 2) :
    W1p.gradient (scalePullL a ha Ω u) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ a • W1p.gradient u (a • x) := by
  have h := W1p.gradient_compL_ae (U := Ω) (V := scaleOpen a ha Ω)
    (fun x : EuclideanSpace ℝ (Fin n) ↦ a • x)
    ENNReal.ofNat_ne_top (smulCLM a).differentiable.differentiableOn
    ((smul_right_injective _ ha.ne').injOn) (fun _ hx ↦ ⟨_, hx, rfl⟩)
    (fun x _ ↦ norm_fderiv_smul_le ha x) (pow_pos ha n)
    (fun x _ ↦ abs_det_fderiv_smul ha x) u
  filter_upwards [h] with x hx
  rw [scalePullL, hx, fderiv_smul_eq, smulCLM, map_smul, ContinuousLinearMap.adjoint_id,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]

/-- Scaling pullback linear equivalence `W^{1,2}_0(a Ω) ≃ₗ[ℝ] W^{1,2}_0(Ω)` for `a > 0`. -/
private def scaleOpenW1p0Equiv (a : ℝ) (ha : 0 < a) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume (scaleOpen a ha Ω) 2 ≃ₗ[ℝ] W1p0 volume Ω 2 where
  toFun u := ⟨scalePullL a ha Ω (u : W1p volume (scaleOpen a ha Ω) 2),
    W1p.compL_mem_w1p0Submodule_of_leftInvOn (U := Ω) (V := scaleOpen a ha Ω)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ a • x) ENNReal.ofNat_ne_top
      (smulCLM a).differentiable.differentiableOn
      ((smul_right_injective _ ha.ne').injOn)
      (fun _ hx ↦ ⟨_, hx, rfl⟩)
      (fun x _ ↦ norm_fderiv_smul_le ha x)
      (pow_pos ha n)
      (fun x _ ↦ abs_det_fderiv_smul ha x)
      (Ψ := fun y : EuclideanSpace ℝ (Fin n) ↦ a⁻¹ • y)
      (smulCLM a⁻¹).continuous.continuousOn
      (by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
      (fun x _ ↦ inv_smul_smul₀ ha.ne' x) u.property⟩
  invFun v := ⟨scalePushL a ha Ω (v : W1p volume Ω 2),
    W1p.compL_mem_w1p0Submodule_of_leftInvOn (U := scaleOpen a ha Ω) (V := Ω)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ a⁻¹ • y) ENNReal.ofNat_ne_top
      (smulCLM a⁻¹).differentiable.differentiableOn
      ((smul_right_injective _ (inv_ne_zero ha.ne')).injOn)
      (by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
      (fun y _ ↦ norm_fderiv_smul_le (inv_pos.mpr ha) y)
      (pow_pos (inv_pos.mpr ha) n)
      (fun y _ ↦ abs_det_fderiv_smul (inv_pos.mpr ha) y)
      (Ψ := fun x : EuclideanSpace ℝ (Fin n) ↦ a • x)
      (smulCLM a).continuous.continuousOn
      (fun _ hx ↦ ⟨_, hx, rfl⟩)
      (fun y _ ↦ smul_inv_smul₀ ha.ne' y) v.property⟩
  map_add' u v := Subtype.ext (map_add (scalePullL a ha Ω)
    (u : W1p volume (scaleOpen a ha Ω) 2) (v : W1p volume (scaleOpen a ha Ω) 2))
  map_smul' r u := Subtype.ext (map_smul (scalePullL a ha Ω) r
    (u : W1p volume (scaleOpen a ha Ω) 2))
  left_inv u := Subtype.ext <| W1p.compL_compL_of_leftInvOn (U := scaleOpen a ha Ω) (V := Ω)
    (Φ := fun y : EuclideanSpace ℝ (Fin n) ↦ a⁻¹ • y)
    (Ψ := fun x : EuclideanSpace ℝ (Fin n) ↦ a • x)
    (hp := ENNReal.ofNat_ne_top)
    (hΦ := (smulCLM a⁻¹).differentiable.differentiableOn)
    (hinj := (smul_right_injective _ (inv_ne_zero ha.ne')).injOn)
    (hmaps := by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
    (hL := fun y _ ↦ norm_fderiv_smul_le (inv_pos.mpr ha) y)
    (hc := pow_pos (inv_pos.mpr ha) n)
    (hdet := fun y _ ↦ abs_det_fderiv_smul (inv_pos.mpr ha) y)
    (hΨ := (smulCLM a).differentiable.differentiableOn)
    (hΨinj := (smul_right_injective _ ha.ne').injOn)
    (hΨmaps := fun _ hx ↦ ⟨_, hx, rfl⟩)
    (hΨL := fun x _ ↦ norm_fderiv_smul_le ha x)
    (hc' := pow_pos ha n)
    (hΨdet := fun x _ ↦ abs_det_fderiv_smul ha x)
    (fun y _ ↦ smul_inv_smul₀ ha.ne' y) (u : W1p volume (scaleOpen a ha Ω) 2)
  right_inv v := Subtype.ext <| W1p.compL_compL_of_leftInvOn (U := Ω) (V := scaleOpen a ha Ω)
    (Φ := fun x : EuclideanSpace ℝ (Fin n) ↦ a • x)
    (Ψ := fun y : EuclideanSpace ℝ (Fin n) ↦ a⁻¹ • y)
    (hp := ENNReal.ofNat_ne_top)
    (hΦ := (smulCLM a).differentiable.differentiableOn)
    (hinj := (smul_right_injective _ ha.ne').injOn)
    (hmaps := fun _ hx ↦ ⟨_, hx, rfl⟩)
    (hL := fun x _ ↦ norm_fderiv_smul_le ha x)
    (hc := pow_pos ha n)
    (hdet := fun x _ ↦ abs_det_fderiv_smul ha x)
    (hΨ := (smulCLM a⁻¹).differentiable.differentiableOn)
    (hΨinj := (smul_right_injective _ (inv_ne_zero ha.ne')).injOn)
    (hΨmaps := by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
    (hΨL := fun y _ ↦ norm_fderiv_smul_le (inv_pos.mpr ha) y)
    (hc' := pow_pos (inv_pos.mpr ha) n)
    (hΨdet := fun y _ ↦ abs_det_fderiv_smul (inv_pos.mpr ha) y)
    (fun x _ ↦ inv_smul_smul₀ ha.ne' x) (v : W1p volume Ω 2)

private theorem coe_scaleOpenW1p0Equiv (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p0 volume (scaleOpen a ha Ω) 2) :
    (scaleOpenW1p0Equiv a ha Ω u : W1p volume Ω 2) =
      scalePullL a ha Ω (u : W1p volume (scaleOpen a ha Ω) 2) :=
  rfl

private theorem scale_integral_comp (a : ℝ) (ha : 0 < a) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    a ^ n * ∫ x in (Ω : Set _), f (a • x) = ∫ y in (scaleOpen a ha Ω : Set _), f y := by
  have hsmul := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y ↦ (scaleOpen a ha Ω : Set _).indicator f y) a (hR := ha.le)
  rw [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hsmul
  have hpre : (fun x ↦ (scaleOpen a ha Ω : Set _).indicator f (a • x)) =
      (Ω : Set _).indicator (fun x ↦ f (a • x)) := by
    funext x
    by_cases hx : x ∈ (Ω : Set _)
    · have hax : a • x ∈ (scaleOpen a ha Ω : Set _) := ⟨x, hx, rfl⟩
      rw [Set.indicator_of_mem hax, Set.indicator_of_mem hx]
    · have hax : a • x ∉ (scaleOpen a ha Ω : Set _) := by
        rintro ⟨z, hz, hzx⟩
        exact hx ((smul_right_injective _ ha.ne' hzx) ▸ hz)
      rw [Set.indicator_of_notMem hax, Set.indicator_of_notMem hx]
  rw [hpre, integral_indicator Ω.isOpen.measurableSet,
    integral_indicator (scaleOpen a ha Ω).isOpen.measurableSet] at hsmul
  have hpow : a ^ n ≠ 0 := (pow_pos ha n).ne'
  calc a ^ n * ∫ x in (Ω : Set _), f (a • x)
      = a ^ n * ((a ^ n)⁻¹ * ∫ y in (scaleOpen a ha Ω : Set _), f y) := by rw [hsmul]
    _ = ∫ y in (scaleOpen a ha Ω : Set _), f y := by field_simp [hpow]

private theorem dirichletEnergy_scaleOpenW1p0Equiv (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p0 volume (scaleOpen a ha Ω) 2) :
    a ^ n * dirichletEnergy (scaleOpenW1p0Equiv a ha Ω u) = a ^ 2 * dirichletEnergy u := by
  let u' : W1p volume (scaleOpen a ha Ω) 2 := u
  rw [dirichletEnergy_eq_setIntegral (scaleOpenW1p0Equiv a ha Ω u), coe_scaleOpenW1p0Equiv,
    dirichletEnergy_eq_setIntegral u]
  have heq : ∫ x in (Ω : Set _), ‖W1p.gradient (scalePullL a ha Ω u') x‖ ^ 2 =
      a ^ 2 * ∫ x in (Ω : Set _), ‖W1p.gradient u' (a • x)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((gradient_scalePullL_ae a ha Ω u').mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, norm_smul, Real.norm_of_nonneg ha.le, mul_pow]
  rw [heq, mul_left_comm, scale_integral_comp a ha Ω (fun y ↦ ‖W1p.gradient u' y‖ ^ 2)]

private theorem dirichletL2NormSq_scaleOpenW1p0Equiv (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p0 volume (scaleOpen a ha Ω) 2) :
    a ^ n * dirichletL2NormSq (scaleOpenW1p0Equiv a ha Ω u) = dirichletL2NormSq u := by
  let u' : W1p volume (scaleOpen a ha Ω) 2 := u
  rw [dirichletL2NormSq_eq_setIntegral (scaleOpenW1p0Equiv a ha Ω u), coe_scaleOpenW1p0Equiv,
    dirichletL2NormSq_eq_setIntegral u]
  have heq : ∫ x in (Ω : Set _), (W1p.value (scalePullL a ha Ω u') x) ^ 2 =
      ∫ x in (Ω : Set _), (W1p.value u' (a • x)) ^ 2 :=
    integral_congr_ae ((value_scalePullL_ae a ha Ω u').mono fun x hx ↦ by dsimp only; rw [hx])
  rw [heq, scale_integral_comp a ha Ω (fun y ↦ (W1p.value u' y) ^ 2)]

private theorem scale_rayleigh_helper {a_n a2 g' g v' v : ℝ} (hpow : a_n ≠ 0) (ha2 : a2 ≠ 0)
    (hg : a_n * g = a2 * g') (hv : a_n * v = v') :
    g' / v' = a2⁻¹ * (g / v) := by
  have hg' : g' = a2⁻¹ * (a_n * g) := by rw [hg, inv_mul_cancel_left₀ ha2]
  rw [hg', ← hv, mul_div_assoc, mul_div_mul_left _ _ hpow]

/-- **Dilation scaling law for variational Dirichlet eigenvalues**: for `a > 0`, any open set
`Ω ⊆ ℝ^n`, and every `k : ℕ`, `λ_k(a Ω) = λ_k(Ω) / a²`. -/
theorem dirichletVariationalEigenvalue_scaleOpen (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    dirichletVariationalEigenvalue (scaleOpen a ha Ω) k =
      dirichletVariationalEigenvalue Ω k / a ^ 2 := by
  rw [div_eq_inv_mul]
  exact dirichletVariationalEigenvalue_eq_mul_of_linearEquiv (scaleOpenW1p0Equiv a ha Ω)
    (inv_pos.mpr (sq_pos_of_pos ha)) (fun u ↦ by
      rw [dirichletRayleighQuotient_def u,
        dirichletRayleighQuotient_def (scaleOpenW1p0Equiv a ha Ω u)]
      exact scale_rayleigh_helper (pow_pos ha n).ne' (sq_pos_of_pos ha).ne'
        (dirichletEnergy_scaleOpenW1p0Equiv a ha Ω u)
        (dirichletL2NormSq_scaleOpenW1p0Equiv a ha Ω u)) k

/-- **Dilation scaling law for the variational Dirichlet counting function**: for `a > 0`, any
open set `Ω ⊆ ℝ^n`, and any `lam : ℝ`, `N_{a Ω}(lam) = N_Ω(a² lam)`. -/
theorem dirichletCountingLe_scaleOpen (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    dirichletCountingLe (scaleOpen a ha Ω) lam = dirichletCountingLe Ω (a ^ 2 * lam) := by
  rw [dirichletCountingLe_def, dirichletCountingLe_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, dirichletVariationalEigenvalue_scaleOpen]
  rw [div_le_iff₀ (sq_pos_of_pos ha), mul_comm lam (a ^ 2)]

end ScalingLaws

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity scaling witness on `(0, 1)²`: doubling the unit square scales the first
variational Dirichlet eigenvalue to `π² / 2`. -/
theorem dirichletVariationalEigenvalue_scaleOpen_two_unitSquareDomain_one :
    dirichletVariationalEigenvalue (scaleOpen 2 zero_lt_two unitSquareDomain) 1 =
      Real.pi ^ 2 / 2 := by
  rw [dirichletVariationalEigenvalue_scaleOpen, dirichletVariationalEigenvalue_unitSquareDomain_one]
  ring

/-- Non-vacuity translation witness on `(0, 1)²`: translating `(0, 1)²` by any vector `v ∈ ℝ²`
preserves its first variational Dirichlet eigenvalue `2π²`. -/
theorem dirichletVariationalEigenvalue_vaddConst_unitSquareDomain_one
    (v : EuclideanSpace ℝ (Fin 2)) :
    dirichletVariationalEigenvalue
        (mapOpen (AffineIsometryEquiv.vaddConst ℝ v) unitSquareDomain) 1 =
      2 * Real.pi ^ 2 := by
  rw [dirichletVariationalEigenvalue_mapOpen, dirichletVariationalEigenvalue_unitSquareDomain_one]

/-- Positive counting witness under scaling: on `2 • (0, 1)² = (0, 2)²`, exactly one variational
Dirichlet eigenvalue lies at or below `π² / 2`. -/
theorem dirichletCountingLe_scaleOpen_two_unitSquareDomain_half_pi_sq :
    dirichletCountingLe (scaleOpen 2 zero_lt_two unitSquareDomain) (Real.pi ^ 2 / 2) = 1 := by
  rw [dirichletCountingLe_scaleOpen,
    show (2 : ℝ) ^ 2 * (Real.pi ^ 2 / 2) = 2 * Real.pi ^ 2 by ring,
    dirichletCountingLe_unitSquareDomain_two_pi_sq]

/-- Sharpness counting witness under scaling: on `2 • (0, 1)² = (0, 2)²`, no variational
Dirichlet eigenvalue lies at or below `π² / 4`. -/
theorem dirichletCountingLe_scaleOpen_two_unitSquareDomain_quarter_pi_sq :
    dirichletCountingLe (scaleOpen 2 zero_lt_two unitSquareDomain) (Real.pi ^ 2 / 4) = 0 := by
  rw [dirichletCountingLe_scaleOpen,
    show (2 : ℝ) ^ 2 * (Real.pi ^ 2 / 4) = Real.pi ^ 2 by ring,
    dirichletCountingLe_unitSquareDomain_pi_sq]

/-- Counting invariance witness under translation: translating `(0, 1)²` by any vector `v ∈ ℝ²`
preserves `N_{(0,1)² + v}(5π²) = 3`. -/
theorem dirichletCountingLe_vaddConst_unitSquareDomain_five_pi_sq
    (v : EuclideanSpace ℝ (Fin 2)) :
    dirichletCountingLe
        (mapOpen (AffineIsometryEquiv.vaddConst ℝ v) unitSquareDomain) (5 * Real.pi ^ 2) = 3 := by
  rw [dirichletCountingLe_mapOpen, dirichletCountingLe_unitSquareDomain_five_pi_sq]

end Witnesses

end DirichletLaplacian
