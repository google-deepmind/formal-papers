/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Analytic.GermRing
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.Analysis.Analytic.Complexification.Germ
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Germ

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Dimension
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Noetherian
import TauCeti.RingTheory.Flat.Noetherian
import TauCeti.RingTheory.RegularLocalRing.Flat
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Universal Complexification, Faithful Flatness, and Regularity and Factoriality of Analytic Germs

Universal tensor-product complexification, Schwarz Galois descent, multilinear operator-norm and
convergence-radius comparisons, holomorphic stalk comparison, and Noetherianity, exact Krull
dimension, regularity, and Auslander–Buchsbaum unique factorization for analytic germ rings.

## Main declarations

* `PaperLib.AnalyticGerms.conjAut`, `PaperLib.AnalyticGerms.reGerm`,
  `PaperLib.AnalyticGerms.imGerm`, `PaperLib.AnalyticGerms.complexifyBasis`,
  `PaperLib.AnalyticGerms.tensorComplexAlgEquiv`
* `PaperLib.AnalyticGerms.instFaithfullyFlatComplexify`,
  `PaperLib.AnalyticGerms.map_maximalIdeal_complexify`
* `PaperLib.ContinuousMultilinearMap.hadamardBilinear`,
  `PaperLib.FormalMultilinearSeries.hadamardPowerSeries`
* `PaperLib.holomorphicStalkAlgEquiv`, `PaperLib.AnalyticGerms.instIsNoetherianRing`,
  `PaperLib.AnalyticGerms.ringKrullDim_eq_finrank`,
  `PaperLib.AnalyticGerms.instIsRegularLocalRing`,
  `PaperLib.AnalyticGerms.instUniqueFactorizationMonoid`
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal TensorProduct

namespace PaperLib.AnalyticGerms
open TauCeti TauCeti.analyticGerms
section SemilinearTransport
private lemma analyticAt_of_semilinearIsometry {𝕜₁ 𝕜₂ E₁ E₂ : Type*}
    [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜₁ E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜₂ E₂]
    (σ : 𝕜₁ ≃+* 𝕜₂) (hσ : ∀ c, ‖σ c‖ = ‖c‖) (e : E₁ ≃+ E₂)
    (he_smul : ∀ (c : 𝕜₁) (x : E₁), e (c • x) = σ c • e x) (he_norm : ∀ x, ‖e x‖ = ‖x‖)
    {a : E₁} {b : E₂} (hab : e a = b) {f : E₂ → 𝕜₂} (hf : AnalyticAt 𝕜₂ f b) :
    AnalyticAt 𝕜₁ (fun x ↦ σ.symm (f (e x))) a := by
  subst hab; obtain ⟨p, r, hp⟩ := hf
  have hσs (d : 𝕜₂) : ‖σ.symm d‖ = ‖d‖ := by simpa using (hσ (σ.symm d)).symm
  have hσi : Isometry σ.symm := AddMonoidHomClass.isometry_of_norm σ.symm hσs
  refine ⟨fun n ↦ MultilinearMap.mkContinuous
    { toFun v := σ.symm (p n (e ∘ v))
      map_update_add' := by
        intro dec m i x y; rw [Function.comp_update, Function.comp_update, Function.comp_update,
          map_add e x y, (p n).map_update_add, map_add]
      map_update_smul' := by
        intro dec m i c x; rw [Function.comp_update, Function.comp_update, he_smul,
          (p n).map_update_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply, smul_eq_mul,
          RingHom.id_apply] }
    ‖p n‖ (fun v ↦ by
      change ‖σ.symm (p n (e ∘ v))‖ ≤ ‖p n‖ * ∏ i, ‖v i‖
      rw [hσs]; exact ((p n).le_opNorm (e ∘ v)).trans_eq (by simp [he_norm])),
    r, ⟨hp.r_le.trans <| FormalMultilinearSeries.radius_le_of_le fun n ↦
      MultilinearMap.mkContinuous_norm_le _ (norm_nonneg (p n)) _, hp.r_pos, fun {y} hy ↦ ?_⟩⟩
  have hey : e y ∈ Metric.eball (0 : E₂) r := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy ⊢; rwa [he_norm]
  have hsum := hp.hasSum hey; rw [← map_add e a y] at hsum
  exact ((hσi.continuous.tendsto _).comp hsum).congr fun s ↦ by rw [comp_apply, map_sum]; rfl

private noncomputable def ringEquivOfSemilinearIsometry {𝕜₁ 𝕜₂ E₁ E₂ : Type*}
    [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜₁ E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜₂ E₂]
    (σ : 𝕜₁ ≃+* 𝕜₂) (hσ : ∀ c, ‖σ c‖ = ‖c‖) (e : E₁ ≃+ E₂)
    (he_smul : ∀ (c : 𝕜₁) (x : E₁), e (c • x) = σ c • e x) (he_norm : ∀ x, ‖e x‖ = ‖x‖)
    {a : E₁} {b : E₂} (hab : e a = b) : analyticGerms 𝕜₂ b ≃+* analyticGerms 𝕜₁ a := by
  have hei : Isometry e := AddMonoidHomClass.isometry_of_norm e he_norm
  have he_sn (y : E₂) : ‖e.symm y‖ = ‖y‖ := by simpa using (he_norm (e.symm y)).symm
  have he_si : Isometry e.symm := AddMonoidHomClass.isometry_of_norm e.symm he_sn
  have hσ_sn (d : 𝕜₂) : ‖σ.symm d‖ = ‖d‖ := by simpa using (hσ (σ.symm d)).symm
  have he_ss (d : 𝕜₂) (y : E₂) : e.symm (d • y) = σ.symm d • e.symm y :=
    e.injective (by rw [e.apply_symm_apply, he_smul, σ.apply_symm_apply, e.apply_symm_apply])
  have hba : e.symm b = a := e.injective (by rw [e.apply_symm_apply, hab])
  refine
    { toFun φ := ⟨Germ.map σ.symm (φ.val.compTendsto e (hab ▸ hei.continuous.tendsto a)), ?_⟩
      invFun ψ := ⟨Germ.map σ (ψ.val.compTendsto e.symm (hba ▸ he_si.continuous.tendsto b)), ?_⟩
      left_inv φ := Subtype.ext ?_, right_inv ψ := Subtype.ext ?_
      map_mul' φ₁ φ₂ := Subtype.ext ?_, map_add' φ₁ φ₂ := Subtype.ext ?_ }
  · obtain ⟨_, hf, hφ⟩ := mem_analyticGerms_iff.1 φ.property
    rw [← hφ, Germ.coe_compTendsto, Germ.map_coe, coe_mem_analyticGerms]
    exact analyticAt_of_semilinearIsometry σ hσ e he_smul he_norm hab hf
  · obtain ⟨_, hg, hψ⟩ := mem_analyticGerms_iff.1 ψ.property
    rw [← hψ, Germ.coe_compTendsto, Germ.map_coe, coe_mem_analyticGerms]
    exact analyticAt_of_semilinearIsometry σ.symm hσ_sn e.symm he_ss he_sn hba hg
  · obtain ⟨_, _, hφ⟩ := mem_analyticGerms_iff.1 φ.property; dsimp
    rw [← hφ, Germ.coe_compTendsto, Germ.map_coe, Germ.coe_compTendsto, Germ.map_coe]
    exact Germ.coe_eq.2 (.of_forall fun _ ↦ by simp)
  · obtain ⟨_, _, hψ⟩ := mem_analyticGerms_iff.1 ψ.property; dsimp
    rw [← hψ, Germ.coe_compTendsto, Germ.map_coe, Germ.coe_compTendsto, Germ.map_coe]
    exact Germ.coe_eq.2 (.of_forall fun _ ↦ by simp)
  · obtain ⟨_, _, h₁⟩ := mem_analyticGerms_iff.1 φ₁.property
    obtain ⟨_, _, h₂⟩ := mem_analyticGerms_iff.1 φ₂.property
    simp only [Subring.coe_mul, ← h₁, ← h₂, ← Germ.coe_mul, Germ.coe_compTendsto, Germ.map_coe]
    exact Germ.coe_eq.2 (.of_forall fun _ ↦ map_mul σ.symm _ _)
  · obtain ⟨_, _, h₁⟩ := mem_analyticGerms_iff.1 φ₁.property
    obtain ⟨_, _, h₂⟩ := mem_analyticGerms_iff.1 φ₂.property
    simp only [Subring.coe_add, ← h₁, ← h₂, ← Germ.coe_add, Germ.coe_compTendsto, Germ.map_coe]
    exact Germ.coe_eq.2 (.of_forall fun _ ↦ map_add σ.symm _ _)
end SemilinearTransport
section GaloisAndBasis
private lemma star_ofReal_pi {ι : Type*} (a : ι → ℝ) :
    star (fun i ↦ (a i : ℂ)) = fun i ↦ (a i : ℂ) := by ext i; simp

/-- Coordinatewise complex conjugation sends `𝓝 a_ℂ` to itself for any real point `a : ι → ℝ`. -/
theorem tendsto_star_ofReal_pi {ι : Type*} (a : ι → ℝ) :
    Tendsto (star : (ι → ℂ) → (ι → ℂ)) (𝓝 (fun i ↦ (a i : ℂ))) (𝓝 (fun i ↦ (a i : ℂ))) := by
  simpa only [star_ofReal_pi a] using continuous_star.tendsto (fun i ↦ (a i : ℂ))

variable {ι : Type*} [Fintype ι]
/-- For `F` holomorphic at `a_ℂ`, `z ↦ star (F (star z))` is holomorphic at `a_ℂ`. -/
theorem analyticAt_conj_comp {a : ι → ℝ} {F : (ι → ℂ) → ℂ}
    (hF : AnalyticAt ℂ F (fun i ↦ (a i : ℂ))) :
    AnalyticAt ℂ (fun z ↦ star (F (star z))) (fun i ↦ (a i : ℂ)) := by
  simpa only [Function.comp_def, star_ofReal_pi a] using hF.star_star

private lemma analyticAt_clm_comp {a : ι → ℝ} (p : ℂ →L[ℝ] ℝ) {F : (ι → ℂ) → ℂ}
    (hF : AnalyticAt ℂ F (fun i ↦ (a i : ℂ))) :
    AnalyticAt ℝ (fun x : ι → ℝ ↦ p (F fun i ↦ (x i : ℂ))) a :=
  let u : (ι → ℝ) →L[ℝ] (ι → ℂ) := ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  (p.analyticAt _).comp ((hF.restrictScalars (𝕜 := ℝ)).compContinuousLinearMap (u := u))

/-- Restricting a holomorphic function at `a_ℂ` to `ℝ^ι` and taking real parts is real-analytic. -/
theorem analyticAt_re_comp {a : ι → ℝ} {F : (ι → ℂ) → ℂ} (hF : AnalyticAt ℂ F (fun i ↦ (a i : ℂ))) :
    AnalyticAt ℝ (fun x ↦ (F fun i ↦ (x i : ℂ)).re) a := analyticAt_clm_comp Complex.reCLM hF

/-- Restricting a holomorphic function at `a_ℂ` to `ℝ^ι` and taking imaginary parts is analytic. -/
theorem analyticAt_im_comp {a : ι → ℝ} {F : (ι → ℂ) → ℂ} (hF : AnalyticAt ℂ F (fun i ↦ (a i : ℂ))) :
    AnalyticAt ℝ (fun x ↦ (F fun i ↦ (x i : ℂ)).im) a := analyticAt_clm_comp Complex.imCLM hF

/-- **Schwarz conjugation involution** `σ_a` sending `[F]` to `[z ↦ star (F (star z))]`. -/
noncomputable def conjAut (a : ι → ℝ) :
    analyticGerms ℂ (fun i ↦ (a i : ℂ)) ≃ₐ[ℝ] analyticGerms ℂ (fun i ↦ (a i : ℂ)) :=
  AlgEquiv.ofCommutes
    (ringEquivOfSemilinearIsometry Complex.conjAe.toRingEquiv Complex.norm_conj starAddEquiv
      (fun c z ↦ star_smul c z) norm_star (star_ofReal_pi a))
    fun c ↦ Subtype.ext <| by
      dsimp [ringEquivOfSemilinearIsometry]
      change Germ.map _ ((Germ.const (l := 𝓝 (fun i ↦ (a i : ℂ))) (c : ℂ)).compTendsto _
        (tendsto_star_ofReal_pi a)) = Germ.const (c : ℂ)
      rw [Germ.const_compTendsto, Germ.map_const]
      exact congrArg Germ.const (Complex.conj_ofReal c)

/-- Unfolding lemma for Schwarz conjugation `conjAut a` on underlying filter germs. -/
theorem conjAut_def (a : ι → ℝ) (ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))) :
    (conjAut a ψ : Germ (𝓝 (fun i ↦ (a i : ℂ))) ℂ) = Germ.map star
      ((ψ : Germ (𝓝 (fun i ↦ (a i : ℂ))) ℂ).compTendsto star (tendsto_star_ofReal_pi a)) := by rfl

@[simp, grind =] theorem conjAut_ofAnalyticAt {a : ι → ℝ} (F : (ι → ℂ) → ℂ)
    (hF : AnalyticAt ℂ F (fun i ↦ (a i : ℂ))) : conjAut a (ofAnalyticAt F hF) =
      ofAnalyticAt (fun z ↦ star (F (star z))) (analyticAt_conj_comp hF) := Subtype.ext <| by
  rw [conjAut_def, coe_ofAnalyticAt, Germ.coe_compTendsto, Germ.map_coe, coe_ofAnalyticAt]; rfl

/-- Schwarz conjugation `conjAut a` is involutive. -/
@[simp] theorem conjAut_conjAut (a : ι → ℝ) (ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))) :
    conjAut a (conjAut a ψ) = ψ := by
  obtain ⟨F, hF, rfl⟩ := exists_ofAnalyticAt ψ; rw [conjAut_ofAnalyticAt, conjAut_ofAnalyticAt]
  exact ofAnalyticAt_congr (.of_forall fun _ ↦ by simp)

@[simp] theorem conjAut_symm (a : ι → ℝ) : (conjAut a).symm = conjAut a :=
  AlgEquiv.ext fun ψ ↦ (conjAut a).injective (by rw [AlgEquiv.apply_symm_apply, conjAut_conjAut])

/-- Bundled `Function.Involutive` form of Schwarz conjugation `conjAut a`. -/
theorem conjAut_involutive (a : ι → ℝ) : Involutive (conjAut a) := conjAut_conjAut a

@[simp] theorem conjAut_algebraMap_complex (a : ι → ℝ) (c : ℂ) :
    conjAut a (algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) c) =
      algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) (star c) := by
  rw [analyticGerms.algebraMap_apply, conjAut_ofAnalyticAt, analyticGerms.algebraMap_apply]

/-- Schwarz conjugation negates `i · 1`. -/
theorem conjAut_I (a : ι → ℝ) :
    conjAut a (algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I) =
      -algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I := by
  rw [conjAut_algebraMap_complex, Complex.star_def, Complex.conj_I, map_neg]

/-- Canonical complexification lands inside the fixed subring of Schwarz conjugation. -/
@[simp] theorem conjAut_complexify (a : ι → ℝ) (φ : analyticGerms ℝ a) :
    conjAut a (complexify a φ) = complexify a φ := by
  obtain ⟨F, hF, hφ⟩ := exists_ofAnalyticAt (complexify a φ)
  have hstar := (exists_complexify_eq_iff_eventually_apply_star hF).1 ⟨φ, hφ.symm⟩
  rw [← hφ, conjAut_ofAnalyticAt]
  exact ofAnalyticAt_congr (hstar.mono fun z hz ↦ (congrArg star hz).trans (star_star (F z)))

/-- **Schwarz Galois fixed-subring characterization.** A holomorphic germ at `a_ℂ` is fixed by
`conjAut a` if and only if it belongs to the range of `complexify a`. -/
theorem conjAut_eq_self_iff_mem_range_complexify {a : ι → ℝ}
    {ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))} :
    conjAut a ψ = ψ ↔ ψ ∈ Set.range (complexify a) := by
  refine ⟨fun hfix ↦ ?_, fun ⟨φ, hφ⟩ ↦ hφ ▸ conjAut_complexify a φ⟩
  obtain ⟨F, hF, rfl⟩ := exists_ofAnalyticAt ψ
  rw [conjAut_ofAnalyticAt, ofAnalyticAt_eq_ofAnalyticAt_iff] at hfix
  refine (exists_complexify_eq_iff_eventually_apply_star hF).2 ?_
  filter_upwards [(tendsto_star_ofReal_pi a).eventually hfix] with z hz
  simpa only [star_star] using hz.symm

/-- `analyticGerms ℝ a`-algebra structure on `analyticGerms ℂ a_ℂ` via `complexify a`. -/
noncomputable instance instAlgebraComplexify (a : ι → ℝ) :
    Algebra (analyticGerms ℝ a) (analyticGerms ℂ (fun i ↦ (a i : ℂ))) := (complexify a).toAlgebra

@[simp] theorem algebraMap_complexify_apply (a : ι → ℝ) (φ : analyticGerms ℝ a) :
    algebraMap (analyticGerms ℝ a) (analyticGerms ℂ (fun i ↦ (a i : ℂ))) φ = complexify a φ := rfl

@[simp] theorem complexify_algebraMap (a : ι → ℝ) (c : ℝ) :
    complexify a (algebraMap ℝ (analyticGerms ℝ a) c) =
      algebraMap ℝ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) c := by
  rw [analyticGerms.algebraMap_apply, IsScalarTower.algebraMap_apply ℝ ℂ,
    analyticGerms.algebraMap_apply]
  exact complexify_ofAnalyticAt _ _ _ _ (.of_forall fun _ ↦ rfl)

/-- Real scalars act compatibly through `analyticGerms ℝ a` and `ℂ` on complexified germs. -/
instance instIsScalarTowerComplexify (a : ι → ℝ) :
    IsScalarTower ℝ (analyticGerms ℝ a) (analyticGerms ℂ (fun i ↦ (a i : ℂ))) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ (complexify_algebraMap a c).symm

/-- Scalar actions of `ℂ` and `analyticGerms ℝ a` commute on complexified germs. -/
instance instSMulCommClassComplexComplexify (a : ι → ℝ) :
    SMulCommClass ℂ (analyticGerms ℝ a) (analyticGerms ℂ (fun i ↦ (a i : ℂ))) where
  smul_comm _ _ _ := by simp only [Algebra.smul_def]; ring

/-- Base-point evaluation of a complexified germ equals the real evaluation coerced to `ℂ`. -/
@[simp] theorem eval_complexify (a : ι → ℝ) (φ : analyticGerms ℝ a) :
    eval (fun i ↦ (a i : ℂ)) (complexify a φ) = (eval (𝕜 := ℝ) a φ : ℂ) := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  obtain ⟨F, hF, hEq⟩ := exists_ofAnalyticAt (complexify a (ofAnalyticAt f hf))
  rw [← hEq, eval_ofAnalyticAt, eval_ofAnalyticAt]
  exact ((complexify_ofAnalyticAt_eq_iff f hf F hF).1 hEq.symm).self_of_nhds

private noncomputable def projRealGerm (p : ℂ →L[ℝ] ℝ) (a : ι → ℝ) :
    analyticGerms ℂ (fun i ↦ (a i : ℂ)) →ₗ[ℝ] analyticGerms ℝ a where
  toFun ψ := ⟨Germ.map p (realRestriction a ψ), by
    obtain ⟨F, hF, rfl⟩ := exists_ofAnalyticAt ψ
    rw [realRestriction_ofAnalyticAt, Germ.map_coe, coe_mem_analyticGerms]
    exact analyticAt_clm_comp p hF⟩
  map_add' ψ₁ ψ₂ := Subtype.ext <| by
    obtain ⟨F, hF, rfl⟩ := exists_ofAnalyticAt ψ₁; obtain ⟨G, hG, rfl⟩ := exists_ofAnalyticAt ψ₂
    dsimp; rw [← ofAnalyticAt_add]
    simp only [realRestriction_ofAnalyticAt, Germ.map_coe, ← Germ.coe_add]
    exact Germ.coe_eq.2 (.of_forall fun _ ↦ map_add p _ _)
  map_smul' c ψ := Subtype.ext <| by
    obtain ⟨F, hF, rfl⟩ := exists_ofAnalyticAt ψ
    change Germ.map p (realRestriction a ((c : ℂ) • ofAnalyticAt F hF)) =
      c • Germ.map p (realRestriction a _)
    rw [← ofAnalyticAt_smul, realRestriction_ofAnalyticAt, realRestriction_ofAnalyticAt,
      Germ.map_coe, Germ.map_coe, ← Germ.coe_smul]
    exact Germ.coe_eq.2 (.of_forall fun x ↦ by simpa using p.map_smul c (F fun i ↦ (x i : ℂ)))

/-- **Real-part germ projection** `Re_a : 𝒪_{ℂ^I, a_ℂ}(ℂ) →ₗ[ℝ] 𝒪_{ℝ^I, a}(ℝ)`. -/
noncomputable def reGerm (a : ι → ℝ) :
    analyticGerms ℂ (fun i ↦ (a i : ℂ)) →ₗ[ℝ] analyticGerms ℝ a := projRealGerm Complex.reCLM a

/-- Unfolding lemma for the real-part germ projection `reGerm a` on underlying filter germs. -/
theorem reGerm_def (a : ι → ℝ) (ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))) :
    (reGerm a ψ : Germ (𝓝 a) ℝ) = Germ.map Complex.re (realRestriction a ψ) := by rfl

@[simp, grind =] theorem reGerm_ofAnalyticAt {a : ι → ℝ} (F : (ι → ℂ) → ℂ)
    (hF : AnalyticAt ℂ F (fun i ↦ (a i : ℂ))) : reGerm a (ofAnalyticAt F hF) =
      ofAnalyticAt (fun x : ι → ℝ ↦ (F fun i ↦ (x i : ℂ)).re) (analyticAt_re_comp hF) := by
  ext1; rw [reGerm_def, realRestriction_ofAnalyticAt, Germ.map_coe, coe_ofAnalyticAt]; rfl

/-- **Imaginary-part germ projection** `Im_a : 𝒪_{ℂ^I, a_ℂ}(ℂ) →ₗ[ℝ] 𝒪_{ℝ^I, a}(ℝ)`. -/
noncomputable def imGerm (a : ι → ℝ) :
    analyticGerms ℂ (fun i ↦ (a i : ℂ)) →ₗ[ℝ] analyticGerms ℝ a := projRealGerm Complex.imCLM a

/-- Unfolding lemma for the imaginary-part germ projection `imGerm a` on underlying filter germs. -/
theorem imGerm_def (a : ι → ℝ) (ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))) :
    (imGerm a ψ : Germ (𝓝 a) ℝ) = Germ.map Complex.im (realRestriction a ψ) := by rfl

@[simp, grind =] theorem imGerm_ofAnalyticAt {a : ι → ℝ} (F : (ι → ℂ) → ℂ)
    (hF : AnalyticAt ℂ F (fun i ↦ (a i : ℂ))) : imGerm a (ofAnalyticAt F hF) =
      ofAnalyticAt (fun x : ι → ℝ ↦ (F fun i ↦ (x i : ℂ)).im) (analyticAt_im_comp hF) := by
  ext1; rw [imGerm_def, realRestriction_ofAnalyticAt, Germ.map_coe, coe_ofAnalyticAt]; rfl

@[simp] theorem eval_reGerm (a : ι → ℝ) (ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))) :
    eval a (reGerm a ψ) = (eval (fun i ↦ (a i : ℂ)) ψ).re := by
  obtain ⟨F, hF, rfl⟩ := exists_ofAnalyticAt ψ
  rw [reGerm_ofAnalyticAt, eval_ofAnalyticAt, eval_ofAnalyticAt]

@[simp] theorem eval_imGerm (a : ι → ℝ) (ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))) :
    eval a (imGerm a ψ) = (eval (fun i ↦ (a i : ℂ)) ψ).im := by
  obtain ⟨F, hF, rfl⟩ := exists_ofAnalyticAt ψ
  rw [imGerm_ofAnalyticAt, eval_ofAnalyticAt, eval_ofAnalyticAt]

private lemma projRealGerm_complexify_and_I_mul (a : ι → ℝ) (φ : analyticGerms ℝ a) :
    (reGerm a (complexify a φ) = φ ∧ imGerm a (complexify a φ) = 0) ∧
    (reGerm a (algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I * complexify a φ) = 0 ∧
      imGerm a (algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I * complexify a φ) =
        φ) := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  refine ⟨⟨Subtype.ext ?_, Subtype.ext ?_⟩, ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · rw [reGerm_def, realRestriction_complexify, coe_ofAnalyticAt, Germ.map_coe, Germ.map_coe]
    exact Germ.coe_eq.2 (.of_forall fun x ↦ Complex.ofReal_re (f x))
  · rw [imGerm_def, realRestriction_complexify, coe_ofAnalyticAt, Germ.map_coe, Germ.map_coe,
      Subring.coe_zero, ← Germ.coe_zero]
    exact Germ.coe_eq.2 (.of_forall fun x ↦ Complex.ofReal_im (f x))
  · rw [reGerm_def, map_mul, realRestriction_complexify, analyticGerms.algebraMap_apply,
      realRestriction_ofAnalyticAt, coe_ofAnalyticAt, Germ.map_coe, ← Germ.coe_mul, Germ.map_coe,
      Subring.coe_zero, ← Germ.coe_zero]
    exact Germ.coe_eq.2 (.of_forall fun _ ↦ by simp)
  · rw [imGerm_def, map_mul, realRestriction_complexify, analyticGerms.algebraMap_apply,
      realRestriction_ofAnalyticAt, coe_ofAnalyticAt, Germ.map_coe, ← Germ.coe_mul, Germ.map_coe]
    exact Germ.coe_eq.2 (.of_forall fun _ ↦ by simp)

@[simp] theorem reGerm_complexify (a : ι → ℝ) (φ : analyticGerms ℝ a) :
    reGerm a (complexify a φ) = φ := (projRealGerm_complexify_and_I_mul a φ).1.1

@[simp] theorem imGerm_complexify (a : ι → ℝ) (φ : analyticGerms ℝ a) :
    imGerm a (complexify a φ) = 0 := (projRealGerm_complexify_and_I_mul a φ).1.2

@[simp] theorem reGerm_I_mul_complexify (a : ι → ℝ) (φ : analyticGerms ℝ a) :
    reGerm a (algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I * complexify a φ) =
      0 := (projRealGerm_complexify_and_I_mul a φ).2.1

@[simp] theorem imGerm_I_mul_complexify (a : ι → ℝ) (φ : analyticGerms ℝ a) :
    imGerm a (algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I * complexify a φ) =
      φ := (projRealGerm_complexify_and_I_mul a φ).2.2

/-- **Canonical real-imaginary decomposition** of a holomorphic germ at `a_ℂ`:
`ψ = complexify a (reGerm a ψ) + i * complexify a (imGerm a ψ)`. -/
theorem complexify_reGerm_add_I_mul_complexify_imGerm (a : ι → ℝ)
    (ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))) :
    complexify a (reGerm a ψ) + algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I *
      complexify a (imGerm a ψ) = ψ := by
  obtain ⟨F, hF, rfl⟩ := exists_ofAnalyticAt ψ; apply realRestriction_injective a
  rw [map_add, map_mul, realRestriction_complexify, realRestriction_complexify,
    analyticGerms.algebraMap_apply, realRestriction_ofAnalyticAt, realRestriction_ofAnalyticAt,
    reGerm_ofAnalyticAt, imGerm_ofAnalyticAt, coe_ofAnalyticAt, coe_ofAnalyticAt, Germ.map_coe,
    Germ.map_coe, ← Germ.coe_mul, ← Germ.coe_add]
  exact Germ.coe_eq.2 (.of_forall fun x ↦ by
    change ((F fun i ↦ (x i : ℂ)).re : ℂ) + Complex.I * ((F fun i ↦ (x i : ℂ)).im : ℂ) = _
    rw [mul_comm Complex.I, Complex.re_add_im])

/-- **Uniqueness of the `(1, i)` germ decomposition** over `analyticGerms ℝ a`. -/
theorem eq_reGerm_and_imGerm_of_complexify_eq {a : ι → ℝ}
    {ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))} {φ₀ φ₁ : analyticGerms ℝ a}
    (h : complexify a φ₀ +
      algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I * complexify a φ₁ = ψ) :
    φ₀ = reGerm a ψ ∧ φ₁ = imGerm a ψ :=
  ⟨by have hre := congrArg (reGerm a) h
      rwa [map_add, reGerm_complexify, reGerm_I_mul_complexify, add_zero] at hre,
   by have him := congrArg (imGerm a) h
      rwa [map_add, imGerm_complexify, imGerm_I_mul_complexify, zero_add] at him⟩

/-- Symmetrization formula `2 * complexify a (reGerm a ψ) = ψ + conjAut a ψ`. -/
theorem two_mul_complexify_reGerm (a : ι → ℝ) (ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))) :
    2 * complexify a (reGerm a ψ) = ψ + conjAut a ψ := by
  conv_rhs => rw [← complexify_reGerm_add_I_mul_complexify_imGerm a ψ]
  rw [map_add, map_mul, conjAut_complexify, conjAut_I, conjAut_complexify]; ring

/-- Antisymmetrization formula `2 * i * complexify a (imGerm a ψ) = ψ - conjAut a ψ`. -/
theorem two_mul_I_mul_complexify_imGerm (a : ι → ℝ) (ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))) :
    2 * algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I * complexify a (imGerm a ψ) =
      ψ - conjAut a ψ := by
  conv_rhs => rw [← complexify_reGerm_add_I_mul_complexify_imGerm a ψ]
  rw [map_add, map_mul, conjAut_complexify, conjAut_I, conjAut_complexify]; ring

/-- The **free rank-two basis** `![1, i]` of `analyticGerms ℂ a_ℂ` over `analyticGerms ℝ a`. -/
noncomputable def complexifyBasis (a : ι → ℝ) :
    Module.Basis (Fin 2) (analyticGerms ℝ a) (analyticGerms ℂ (fun i ↦ (a i : ℂ))) :=
  Module.Basis.ofEquivFun
    { toFun ψ := ![reGerm a ψ, imGerm a ψ]
      map_add' _ _ := by ext j; fin_cases j <;> simp
      map_smul' φ ψ := by
        have hd : φ • ψ = complexify a (φ * reGerm a ψ) +
            algebraMap ℂ _ Complex.I * complexify a (φ * imGerm a ψ) := by
          rw [Algebra.smul_def, algebraMap_complexify_apply]
          conv_lhs => rw [← complexify_reGerm_add_I_mul_complexify_imGerm a ψ]
          rw [map_mul, map_mul]; ring
        obtain ⟨h0, h1⟩ := eq_reGerm_and_imGerm_of_complexify_eq hd.symm
        ext j; fin_cases j <;> simp [← h0, ← h1]
      invFun c := complexify a (c 0) +
        algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I * complexify a (c 1)
      left_inv ψ := by simpa using complexify_reGerm_add_I_mul_complexify_imGerm a ψ
      right_inv c := by
        obtain ⟨h0, h1⟩ :=
          eq_reGerm_and_imGerm_of_complexify_eq (a := a) (φ₀ := c 0) (φ₁ := c 1) rfl
        ext j; fin_cases j <;> simp [← h0, ← h1] }

/-- Explicit evaluation of `complexifyBasis a` as the two-element tuple `![1, i]`. -/
theorem complexifyBasis_def (a : ι → ℝ) :
    ⇑(complexifyBasis a) = ![1, algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I] :=
  funext fun j ↦ (complexifyBasis a).repr.injective <| Finsupp.ext fun k ↦ by
    fin_cases j <;> fin_cases k <;> simp [complexifyBasis]

@[simp] theorem complexifyBasis_zero (a : ι → ℝ) : complexifyBasis a 0 = 1 := by
  rw [complexifyBasis_def]; rfl

@[simp] theorem complexifyBasis_one (a : ι → ℝ) :
    complexifyBasis a 1 = algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I := by
  rw [complexifyBasis_def]; rfl

@[simp] theorem coe_complexifyBasis_repr (a : ι → ℝ) (ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))) :
    ⇑((complexifyBasis a).repr ψ) = ![reGerm a ψ, imGerm a ψ] := by ext j; simp [complexifyBasis]

/-- `analyticGerms ℂ (fun i ↦ (a i : ℂ))` is a free module over `analyticGerms ℝ a`. -/
instance instFreeComplexify (a : ι → ℝ) :
    Module.Free (analyticGerms ℝ a) (analyticGerms ℂ (fun i ↦ (a i : ℂ))) :=
  .of_basis (complexifyBasis a)

/-- `analyticGerms ℂ (fun i ↦ (a i : ℂ))` is a finite module over `analyticGerms ℝ a`. -/
instance instFiniteComplexify (a : ι → ℝ) :
    Module.Finite (analyticGerms ℝ a) (analyticGerms ℂ (fun i ↦ (a i : ℂ))) :=
  .of_basis (complexifyBasis a)

/-- **Faithful flatness of analytic complexification.** -/
instance instFaithfullyFlatComplexify (a : ι → ℝ) :
    Module.FaithfullyFlat (analyticGerms ℝ a) (analyticGerms ℂ (fun i ↦ (a i : ℂ))) := inferInstance

/-- Canonical complexification `complexify a` is a local ring homomorphism. -/
instance instIsLocalHomComplexify (a : ι → ℝ) : IsLocalHom (complexify a) where
  map_nonunit _ hφ := analyticGerms.isUnit_iff.2 <| by
    rwa [analyticGerms.isUnit_iff, eval_complexify, Ne, Complex.ofReal_eq_zero] at hφ

/-- **Extension of the maximal ideal:** `𝔪_{ℝ^I, a} · 𝒪_{ℂ^I, a_ℂ}(ℂ) = 𝔪_{ℂ^I, a_ℂ}`. -/
theorem map_maximalIdeal_complexify (a : ι → ℝ) :
    (IsLocalRing.maximalIdeal (analyticGerms ℝ a)).map (complexify a) =
      IsLocalRing.maximalIdeal (analyticGerms ℂ (fun i ↦ (a i : ℂ))) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun φ hφ ↦ ?_) fun ψ hψ ↦ ?_
  · rw [Ideal.mem_comap, mem_maximalIdeal_iff, eval_complexify,
      mem_maximalIdeal_iff.1 hφ, Complex.ofReal_zero]
  · rw [mem_maximalIdeal_iff] at hψ; rw [← complexify_reGerm_add_I_mul_complexify_imGerm a ψ]
    exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ (by rw [mem_maximalIdeal_iff, eval_reGerm, hψ,
      Complex.zero_re])) (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _
      (by rw [mem_maximalIdeal_iff, eval_imGerm, hψ, Complex.zero_im])))

/-- Canonical complexification bundled as an `ℝ`-algebra homomorphism. -/
noncomputable def complexifyAlgHom (a : ι → ℝ) :
    analyticGerms ℝ a →ₐ[ℝ] analyticGerms ℂ (fun i ↦ (a i : ℂ)) :=
  { complexify a with commutes' := complexify_algebraMap a }

/-- **Universal base-change isomorphism:** `ℂ ⊗[ℝ] 𝒪_{ℝ^I, a}(ℝ) ≃ₐ[ℂ] 𝒪_{ℂ^I, a_ℂ}(ℂ)` sending
`z ⊗ₜ φ` to `z • complexify a φ`. -/
noncomputable def tensorComplexAlgEquiv (a : ι → ℝ) :
    (ℂ ⊗[ℝ] analyticGerms ℝ a) ≃ₐ[ℂ] analyticGerms ℂ (fun i ↦ (a i : ℂ)) :=
  let f := Algebra.TensorProduct.lift (Algebra.ofId ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))))
    (complexifyAlgHom a) fun _ _ ↦ Commute.all _ _
  let g : analyticGerms ℂ (fun i ↦ (a i : ℂ)) →ₗ[ℝ] (ℂ ⊗[ℝ] analyticGerms ℝ a) :=
    { toFun ψ := (1 : ℂ) ⊗ₜ[ℝ] reGerm a ψ + Complex.I ⊗ₜ[ℝ] imGerm a ψ
      map_add' _ _ := by rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]; abel
      map_smul' _ _ := by
        rw [map_smul, map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
          RingHom.id_apply, smul_add] }
  AlgEquiv.ofBijective f <| bijective_iff_has_inverse.2 ⟨g, fun t ↦ TensorProduct.inductionOn t
    (fun z φ ↦ by
      rw [Algebra.TensorProduct.lift_tmul]
      have hd : algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) z * complexify a φ =
          complexify a (z.re • φ) + algebraMap ℂ _ Complex.I * complexify a (z.im • φ) := by
        conv_lhs => rw [show z = (z.re : ℂ) + Complex.I * (z.im : ℂ) by
          rw [mul_comm Complex.I, Complex.re_add_im]]
        rw [map_add, map_mul, add_mul, mul_assoc, Algebra.smul_def, Algebra.smul_def, map_mul,
          map_mul, complexify_algebraMap, complexify_algebraMap]; rfl
      obtain ⟨h0, h1⟩ := eq_reGerm_and_imGerm_of_complexify_eq hd.symm
      change (1 : ℂ) ⊗ₜ[ℝ] reGerm a (algebraMap ℂ _ z * complexify a φ) +
        Complex.I ⊗ₜ[ℝ] imGerm a (algebraMap ℂ _ z * complexify a φ) = z ⊗ₜ[ℝ] φ
      rw [← h0, ← h1, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.add_tmul]
      exact congrArg (· ⊗ₜ[ℝ] φ) ((by simp : z.re • (1 : ℂ) + z.im • Complex.I = _).trans
        (Complex.re_add_im z)))
    (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]),
    fun ψ ↦ by
      change f ((1 : ℂ) ⊗ₜ[ℝ] reGerm a ψ + Complex.I ⊗ₜ[ℝ] imGerm a ψ) = ψ
      rw [map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      change algebraMap ℂ _ 1 * complexify a (reGerm a ψ) +
        algebraMap ℂ _ Complex.I * complexify a (imGerm a ψ) = ψ
      rw [map_one, one_mul, complexify_reGerm_add_I_mul_complexify_imGerm]⟩

/-- Unfolding lemma for `tensorComplexAlgEquiv a` via `Algebra.TensorProduct.lift`. -/
theorem tensorComplexAlgEquiv_def (a : ι → ℝ) (t : ℂ ⊗[ℝ] analyticGerms ℝ a) :
    tensorComplexAlgEquiv a t = Algebra.TensorProduct.lift (Algebra.ofId ℂ _)
      (complexifyAlgHom a) (fun _ _ ↦ Commute.all _ _) t := by rfl

@[simp, grind =] theorem tensorComplexAlgEquiv_tmul (a : ι → ℝ) (z : ℂ) (φ : analyticGerms ℝ a) :
    tensorComplexAlgEquiv a (z ⊗ₜ[ℝ] φ) = z • complexify a φ := by
  rw [tensorComplexAlgEquiv_def, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
    Algebra.smul_def]; rfl

/-- Inverse of `tensorComplexAlgEquiv a` decomposes `ψ` into `1 ⊗ₜ reGerm a ψ + i ⊗ₜ imGerm a ψ`. -/
theorem tensorComplexAlgEquiv_symm_apply (a : ι → ℝ) (ψ : analyticGerms ℂ (fun i ↦ (a i : ℂ))) :
    (tensorComplexAlgEquiv a).symm ψ = (1 : ℂ) ⊗ₜ[ℝ] reGerm a ψ + Complex.I ⊗ₜ[ℝ] imGerm a ψ :=
  (tensorComplexAlgEquiv a).injective <| by
    rw [AlgEquiv.apply_symm_apply, map_add, tensorComplexAlgEquiv_tmul, tensorComplexAlgEquiv_tmul,
      one_smul, Algebra.smul_def, complexify_reGerm_add_I_mul_complexify_imGerm]

@[simp] theorem tensorComplexAlgEquiv_symm_complexify (a : ι → ℝ) (φ : analyticGerms ℝ a) :
    (tensorComplexAlgEquiv a).symm (complexify a φ) = (1 : ℂ) ⊗ₜ[ℝ] φ := by
  rw [tensorComplexAlgEquiv_symm_apply, reGerm_complexify, imGerm_complexify,
    TensorProduct.tmul_zero, add_zero]

/-- Inverse of `tensorComplexAlgEquiv a` sends the constant germ `i · 1` to `i ⊗ₜ 1`. -/
theorem tensorComplexAlgEquiv_symm_I (a : ι → ℝ) :
    (tensorComplexAlgEquiv a).symm (algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I) =
      Complex.I ⊗ₜ[ℝ] 1 := by
  have h1 : algebraMap ℂ (analyticGerms ℂ (fun i ↦ (a i : ℂ))) Complex.I =
      algebraMap ℂ _ Complex.I * complexify a 1 := by rw [map_one, mul_one]
  rw [tensorComplexAlgEquiv_symm_apply, h1, reGerm_I_mul_complexify, imGerm_I_mul_complexify,
    TensorProduct.tmul_zero, zero_add]
end GaloisAndBasis
end PaperLib.AnalyticGerms

section
open ContinuousMultilinearMap
namespace PaperLib.ContinuousMultilinearMap
section NormComparisons
variable {ν ι : Type*} [Fintype ν] [Fintype ι]
  (f : ContinuousMultilinearMap ℝ (fun _ : ν ↦ ι → ℝ) ℝ)
/-- Restricting `f.complexifyPi` to real vectors shows `‖f‖ ≤ ‖f.complexifyPi‖`. -/
theorem norm_le_norm_complexifyPi : ‖f‖ ≤ ‖f.complexifyPi‖ := by
  refine opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
  have hv (k : ν) : ‖fun i : ι ↦ (v k i : ℂ)‖ = ‖v k‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
        simpa only [Complex.norm_real] using norm_le_pi_norm (v k) i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
        simpa only [← Complex.norm_real] using norm_le_pi_norm (fun j ↦ (v k j : ℂ)) i)
  simpa only [complexifyPi_apply_ofReal, Complex.norm_real, hv] using
    f.complexifyPi.le_opNorm (fun k i ↦ (v k i : ℂ))

/-- At degree `0` or `1` (`[Subsingleton ν]`), multilinear complexification on `(ι → ℝ, ‖·‖_∞)` is
isometric in every coordinate dimension `|ι|`. -/
theorem norm_complexifyPi_of_subsingleton_dom [Subsingleton ν] : ‖f.complexifyPi‖ = ‖f‖ := by
  classical
  refine le_antisymm (opNorm_le_bound (norm_nonneg f) fun z ↦ ?_) (norm_le_norm_complexifyPi f)
  by_cases hν : Nonempty ν
  · obtain ⟨k₀⟩ := hν; let _ : Unique ν := uniqueOfSubsingleton k₀
    let L : (ι → ℝ) →L[ℝ] ℝ := (ofSubsingletonₗᵢ ℝ (ι → ℝ) (G' := ℝ) k₀).symm f
    have hp {M : Type} [CommMonoid M] (g : ν → M) : (∏ k : ν, g k) = g k₀ :=
      Finset.prod_eq_single k₀ (fun k _ hk ↦ absurd (Subsingleton.elim k k₀) hk)
        (fun hm ↦ absurd (Finset.mem_univ k₀) hm)
    have hsum : f.complexifyPi z = ∑ i : ι, ((L (Pi.single i 1) : ℝ) : ℂ) * z k₀ i := by
      rw [complexifyPi_apply]; refine Fintype.sum_equiv (Equiv.funUnique ν ι) _ _ fun r ↦ ?_
      rw [show (fun k : ν ↦ Pi.single (M := fun _ ↦ ℝ) (r k) 1) =
          fun _ ↦ Pi.single (M := fun _ ↦ ℝ) (r k₀) 1 from
        funext fun k ↦ by rw [Subsingleton.elim k k₀], hp fun k ↦ z k (r k)]; rfl
    set s : ι → ℝ := fun i ↦ if 0 ≤ L (Pi.single i 1) then 1 else -1
    have hs_abs : ∑ i : ι, |L (Pi.single i 1)| = L s := by
      conv_rhs => rw [pi_eq_sum_univ' s, _root_.map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [L.map_smul, smul_eq_mul]; dsimp [s]
      split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, h, not_le.1]
    have hsum_abs : ∑ i : ι, |L (Pi.single i 1)| ≤ ‖f‖ := by
      rw [hs_abs, ← LinearIsometryEquiv.norm_map (ofSubsingletonₗᵢ ℝ (ι → ℝ) (G' := ℝ) k₀).symm f]
      exact (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <| (L.le_opNorm s).trans
        (mul_le_of_le_one_right (norm_nonneg L) <| (pi_norm_le_iff_of_nonneg zero_le_one).2
          fun i ↦ by dsimp [s]; split_ifs <;> norm_num)
    rw [hsum, hp]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hsum_abs (norm_nonneg _))))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (z k₀) i) (abs_nonneg _)
  · have : IsEmpty ν := not_nonempty_iff.1 hν
    rw [show z = fun k i ↦ ((0 : ν → ι → ℝ) k i : ℂ) from funext fun k ↦ isEmptyElim k,
      complexifyPi_apply_ofReal, Complex.norm_real]
    simpa [Finset.univ_eq_empty] using f.le_opNorm 0

/-- In coordinate dimension `|ι| ≤ 1` (`[Subsingleton ι]`), multilinear complexification is
isometric in every degree `ν`. -/
@[simp] theorem norm_complexifyPi_of_subsingleton [Subsingleton ι] : ‖f.complexifyPi‖ = ‖f‖ := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    exact le_antisymm (by simpa [Fintype.card_eq_one_iff.2 ⟨i₀, fun i ↦ Subsingleton.elim i i₀⟩]
      using f.norm_complexifyPi_le) (norm_le_norm_complexifyPi f)
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    by_cases hν : Nonempty ν
    · obtain ⟨k₀⟩ := hν
      have hf0 : f = 0 := by
        ext v; have hv : v = Function.update v k₀ 0 := funext fun _ ↦ funext fun i ↦ isEmptyElim i
        rw [hv, f.map_coord_zero k₀ (Function.update_self k₀ 0 v)]; rfl
      simp [hf0]
    · have : IsEmpty ν := not_nonempty_iff.1 hν; exact norm_complexifyPi_of_subsingleton_dom f
end NormComparisons
section HadamardBilinear
private def coordProd {𝕜 : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜]
    (i j : Fin 2) : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ Fin 2 → 𝕜) 𝕜 :=
  (ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin 2) 𝕜).compContinuousLinearMap
    ![ContinuousLinearMap.proj i, ContinuousLinearMap.proj j]

@[simp] private lemma coordProd_apply {𝕜 : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalSemiring 𝕜] (i j : Fin 2) (u : Fin 2 → Fin 2 → 𝕜) :
    coordProd i j u = u 0 i * u 1 j := by simp [coordProd]

/-- The **planar Hadamard bilinear form** `H : ℝ² × ℝ² → ℝ` given by
`H(u, v) = (1 / 2) * (u₀ v₀ + u₀ v₁ + u₁ v₀ - u₁ v₁)`, witnessing strict norm growth
`‖H‖ = 1 < √2 = ‖H_ℂ‖` under complexification on `(ℝ², ‖·‖_∞)`. -/
noncomputable def hadamardBilinear : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin 2 → ℝ) ℝ :=
  (1 / 2 : ℝ) • (coordProd 0 0 + coordProd 0 1 + coordProd 1 0 - coordProd 1 1)

@[simp, grind =] theorem hadamardBilinear_apply (u : Fin 2 → Fin 2 → ℝ) : hadamardBilinear u =
    (1 / 2 : ℝ) * (u 0 0 * u 1 0 + u 0 0 * u 1 1 + u 0 1 * u 1 0 - u 0 1 * u 1 1) := by
  simp [hadamardBilinear]

private lemma half_norm_hadamard_le {𝕜 : Type*} [RCLike 𝕜] {C : ℝ} (u : Fin 2 → Fin 2 → 𝕜)
    (h1 : ‖u 1 0 + u 1 1‖ + ‖u 1 0 - u 1 1‖ ≤ 2 * C * ‖u 1‖) :
    ‖(1 / 2 : 𝕜) * (u 0 0 * u 1 0 + u 0 0 * u 1 1 + u 0 1 * u 1 0 - u 0 1 * u 1 1)‖ ≤
      C * (‖u 0‖ * ‖u 1‖) := by
  have hhalf : ‖(1 / 2 : 𝕜)‖ = (1 / 2 : ℝ) := by norm_num
  rw [show (1 / 2 : 𝕜) * (u 0 0 * u 1 0 + u 0 0 * u 1 1 + u 0 1 * u 1 0 - u 0 1 * u 1 1) =
        (1 / 2 : 𝕜) * (u 0 0 * (u 1 0 + u 1 1) + u 0 1 * (u 1 0 - u 1 1)) by ring,
    norm_mul, hhalf]
  have h0 : ‖u 0 0 * (u 1 0 + u 1 1) + u 0 1 * (u 1 0 - u 1 1)‖ ≤
      ‖u 0‖ * (‖u 1 0 + u 1 1‖ + ‖u 1 0 - u 1 1‖) := by
    calc ‖u 0 0 * (u 1 0 + u 1 1) + u 0 1 * (u 1 0 - u 1 1)‖
        ≤ ‖u 0 0‖ * ‖u 1 0 + u 1 1‖ + ‖u 0 1‖ * ‖u 1 0 - u 1 1‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ ‖u 0‖ * ‖u 1 0 + u 1 1‖ + ‖u 0‖ * ‖u 1 0 - u 1 1‖ := by
          gcongr <;> exact norm_le_pi_norm (u 0) _
      _ = ‖u 0‖ * (‖u 1 0 + u 1 1‖ + ‖u 1 0 - u 1 1‖) := by ring
  nlinarith [norm_nonneg (u 0)]

/-- The real operator norm of `hadamardBilinear` on `(ℝ², ‖·‖_∞)` equals `1`. -/
@[simp] theorem norm_hadamardBilinear : ‖hadamardBilinear‖ = 1 := by
  refine le_antisymm (opNorm_le_bound zero_le_one fun u ↦ ?_) ?_
  · rw [hadamardBilinear_apply, Fin.prod_univ_two]; refine half_norm_hadamard_le u ?_
    have hu (j : Fin 2) : |u 1 j| ≤ ‖u 1‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u 1) j
    simp only [Real.norm_eq_abs]; cases abs_cases (u 1 0 + u 1 1) <;>
      cases abs_cases (u 1 0 - u 1 1) <;> cases abs_cases (u 1 0) <;>
      cases abs_cases (u 1 1) <;> linarith [hu 0, hu 1]
  · let u : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 1]]
    have hu (i : Fin 2) : ‖u i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ by
      fin_cases i <;> fin_cases j <;> simp [u]
    have hbd := hadamardBilinear.le_opNorm u
    rw [show ‖hadamardBilinear u‖ = 1 by norm_num [u, hadamardBilinear_apply],
      Fin.prod_univ_two] at hbd
    exact hbd.trans (mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_mul (hu 0) (hu 1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))

@[simp, grind =] theorem complexifyPi_hadamardBilinear_apply (z : Fin 2 → Fin 2 → ℂ) :
    hadamardBilinear.complexifyPi z =
      (1 / 2 : ℂ) * (z 0 0 * z 1 0 + z 0 0 * z 1 1 + z 0 1 * z 1 0 - z 0 1 * z 1 1) := by
  have hG : ((1 / 2 : ℂ) • (coordProd 0 0 + coordProd 0 1 + coordProd 1 0 - coordProd 1 1)) =
      hadamardBilinear.complexifyPi :=
    eq_complexifyPi_of_forall_ofReal _ fun v ↦ by simp [hadamardBilinear_apply]
  rw [← hG]; simp

/-- The complexified operator norm of `hadamardBilinear` on `(ℂ², ‖·‖_∞)` equals `√2`. -/
@[simp] theorem norm_complexifyPi_hadamardBilinear :
    ‖hadamardBilinear.complexifyPi‖ = Real.sqrt 2 := by
  refine le_antisymm (opNorm_le_bound (Real.sqrt_nonneg 2) fun z ↦ ?_) ?_
  · rw [complexifyPi_hadamardBilinear_apply, Fin.prod_univ_two]
    refine half_norm_hadamard_le z (le_of_sq_le_sq ?_ (by positivity))
    have hsq : ‖z 1 0 + z 1 1‖ ^ 2 + ‖z 1 0 - z 1 1‖ ^ 2 = 2 * (‖z 1 0‖ ^ 2 + ‖z 1 1‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
    have h8 : (‖z 1 0 + z 1 1‖ + ‖z 1 0 - z 1 1‖) ^ 2 ≤ 8 * ‖z 1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖z 1 0 + z 1 1‖ - ‖z 1 0 - z 1 1‖), norm_le_pi_norm (z 1) 0,
        norm_le_pi_norm (z 1) 1, norm_nonneg (z 1 0), norm_nonneg (z 1 1)]
    exact h8.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring)
  · set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let z : Fin 2 → Fin 2 → ℂ := ![![c * (1 - Complex.I), c * (1 + Complex.I)], ![1, Complex.I]]
    have hc : ‖c‖ = (Real.sqrt 2)⁻¹ := by simp [c, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hn (w : ℂ) (hw : Complex.normSq w = 2) : ‖w‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hw]
    have hz0 : ‖z 0‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ by
      fin_cases j <;> simp [z, hc, hn (1 - Complex.I) (by norm_num [Complex.normSq_apply]),
        hn (1 + Complex.I) (by norm_num [Complex.normSq_apply])]
    have hz1 : ‖z 1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ by
      fin_cases j <;> simp [z]
    have hval : hadamardBilinear.complexifyPi z = ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [complexifyPi_hadamardBilinear_apply]; dsimp [z, c]
      have hcalc : (1 / 2 : ℂ) * ((c * (1 - Complex.I)) * 1 + (c * (1 - Complex.I)) * Complex.I +
          (c * (1 + Complex.I)) * 1 - (c * (1 + Complex.I)) * Complex.I) = c * 2 := by
        ring_nf; rw [Complex.I_sq]; ring
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt two_pos.le
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.2 two_pos
      rw [hcalc, ← hsq2, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hbd := hadamardBilinear.complexifyPi.le_opNorm z
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Fin.prod_univ_two] at hbd
    exact hbd.trans (mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_mul hz0 hz1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
end HadamardBilinear
end PaperLib.ContinuousMultilinearMap
end

section
open FormalMultilinearSeries
namespace PaperLib.FormalMultilinearSeries
section RadiusComparisons
variable {ι : Type*} [Fintype ι] (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ)
/-- Termwise complexification never increases the convergence radius. -/
theorem radius_complexifyPi_le : p.complexifyPi.radius ≤ p.radius :=
  radius_le_of_le fun n ↦ by
    rw [complexifyPi_apply]
    exact PaperLib.ContinuousMultilinearMap.norm_le_norm_complexifyPi (p n)

/-- For `[Subsingleton ι]`, termwise complexification preserves exact convergence radius. -/
@[simp] theorem radius_complexifyPi_of_subsingleton [Subsingleton ι] :
    p.complexifyPi.radius = p.radius :=
  le_antisymm (radius_complexifyPi_le p) <| radius_le_of_le fun n ↦ by
    rw [complexifyPi_apply,
      PaperLib.ContinuousMultilinearMap.norm_complexifyPi_of_subsingleton (p n)]
end RadiusComparisons
section HadamardPowerSeries
/-- Iterated disjoint-variable tensor power of a continuous bilinear form `B` on `E`, producing a
continuous `2k`-multilinear form `E^{2k} → 𝕜`. -/
noncomputable def bilinearTensorPow {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (B : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ E) 𝕜) :
    ∀ k : ℕ, ContinuousMultilinearMap 𝕜 (fun _ : Fin (2 * k) ↦ E) 𝕜
  | 0 => ContinuousMultilinearMap.uncurry0 𝕜 E (1 : 𝕜)
  | k + 1 => (((bilinearTensorPow B k).smulRight B).uncurrySum).domDomCongr finSumFinEquiv

private lemma norm_bilinearTensorPow {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (B : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ E) 𝕜) (k : ℕ) :
    ‖bilinearTensorPow B k‖ = ‖B‖ ^ k := by
  induction k with
  | zero =>
    change ‖(continuousMultilinearCurryFin0 𝕜 E 𝕜).symm (1 : 𝕜)‖ = ‖B‖ ^ 0
    rw [LinearIsometryEquiv.norm_map, norm_one, pow_zero]
  | succ k ih =>
    change ‖(ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 E 𝕜 finSumFinEquiv)
      ((ContinuousMultilinearMap.currySumEquiv 𝕜 (Fin (2 * k)) (Fin 2) E 𝕜).symm _)‖ = ‖B‖ ^ (k + 1)
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      ContinuousMultilinearMap.norm_smulRight, ih, pow_succ]

private lemma complexifyPi_bilinearTensorPow
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin 2 → ℝ) ℝ) (k : ℕ) :
    (bilinearTensorPow B k).complexifyPi = bilinearTensorPow B.complexifyPi k := by
  induction k with
  | zero =>
    exact (ContinuousMultilinearMap.eq_complexifyPi_of_forall_ofReal _ fun v ↦ by
      change ContinuousMultilinearMap.uncurry0 ℂ (Fin 2 → ℂ) 1 _ =
        ((ContinuousMultilinearMap.uncurry0 ℝ (Fin 2 → ℝ) 1 v : ℝ) : ℂ); simp).symm
  | succ k ih =>
    exact (ContinuousMultilinearMap.eq_complexifyPi_of_forall_ofReal _ fun v ↦ by
      change (((bilinearTensorPow B.complexifyPi k).smulRight B.complexifyPi).uncurrySum
        ((fun m i ↦ (v m i : ℂ)) ∘ finSumFinEquiv)) =
        ((((bilinearTensorPow B k).smulRight B).uncurrySum (v ∘ finSumFinEquiv) : ℝ) : ℂ)
      rw [ContinuousMultilinearMap.uncurrySum_apply, ContinuousMultilinearMap.uncurrySum_apply,
        ContinuousMultilinearMap.smulRight_apply, ContinuousMultilinearMap.smulRight_apply, ← ih]
      simp [Function.comp_def]).symm

/-- The **planar Hadamard tensor-power series** on `ℝ²` whose degree-`2k` term is the `k`-fold
disjoint-variable tensor power of `PaperLib.ContinuousMultilinearMap.hadamardBilinear` and whose
odd-degree terms vanish. -/
noncomputable def hadamardPowerSeries : FormalMultilinearSeries ℝ (Fin 2 → ℝ) ℝ := fun n ↦
  if h : n % 2 = 0 then (bilinearTensorPow PaperLib.ContinuousMultilinearMap.hadamardBilinear
    (n / 2)).domDomCongr (finCongr (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h))) else 0

/-- Unfolding lemma for the `n`-th term of `hadamardPowerSeries`. -/
theorem hadamardPowerSeries_def (n : ℕ) : hadamardPowerSeries n = if h : n % 2 = 0 then
    (bilinearTensorPow PaperLib.ContinuousMultilinearMap.hadamardBilinear (n / 2)).domDomCongr
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h))) else 0 := by rfl

@[simp] theorem norm_hadamardPowerSeries_two_mul (k : ℕ) : ‖hadamardPowerSeries (2 * k)‖ = 1 := by
  have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
  rw [hadamardPowerSeries_def, dite_eq_left_of_eq_true (eq_true hmod)]
  change ‖(ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Fin 2 → ℝ) ℝ _) _‖ = 1
  rw [LinearIsometryEquiv.norm_map, Nat.mul_div_right k two_pos, norm_bilinearTensorPow,
    PaperLib.ContinuousMultilinearMap.norm_hadamardBilinear, one_pow]

@[simp] theorem hadamardPowerSeries_two_mul_add_one (k : ℕ) : hadamardPowerSeries (2 * k + 1) = 0 :=
  dite_eq_right_of_eq_false (eq_false (by omega : (2 * k + 1) % 2 ≠ 0))

@[simp] theorem norm_complexifyPi_hadamardPowerSeries_two_mul (k : ℕ) :
    ‖(hadamardPowerSeries (2 * k)).complexifyPi‖ = (Real.sqrt 2) ^ k := by
  have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
  rw [hadamardPowerSeries_def, dite_eq_left_of_eq_true (eq_true hmod)]
  set σ := finCongr (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod))
  have hcomp : ((bilinearTensorPow PaperLib.ContinuousMultilinearMap.hadamardBilinear
      ((2 * k) / 2)).domDomCongr σ).complexifyPi =
      ((bilinearTensorPow PaperLib.ContinuousMultilinearMap.hadamardBilinear
        ((2 * k) / 2)).complexifyPi).domDomCongr σ :=
    (ContinuousMultilinearMap.eq_complexifyPi_of_forall_ofReal _ fun v ↦ by
      change (bilinearTensorPow PaperLib.ContinuousMultilinearMap.hadamardBilinear
        ((2 * k) / 2)).complexifyPi (fun m i ↦ (v (σ m) i : ℂ)) = _
      rw [ContinuousMultilinearMap.complexifyPi_apply_ofReal]; rfl).symm
  rw [hcomp]
  change ‖(ContinuousMultilinearMap.domDomCongrₗᵢ ℂ (Fin 2 → ℂ) ℂ σ) _‖ = _
  rw [LinearIsometryEquiv.norm_map, Nat.mul_div_right k two_pos, complexifyPi_bilinearTensorPow,
    norm_bilinearTensorPow, PaperLib.ContinuousMultilinearMap.norm_complexifyPi_hadamardBilinear]

private lemma radius_eq_of_even_geometric {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E 𝕜)
    {c : ℝ} {ρ : ℝ≥0} (hc : 0 < c) (hρ : c * (ρ : ℝ) ^ 2 = 1)
    (heven : ∀ k, ‖p (2 * k)‖ = c ^ k) (hodd : ∀ k, p (2 * k + 1) = 0) : p.radius = ρ := by
  refine le_antisymm (ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr ↦ ?_)
    (p.le_radius_of_bound 1 fun n ↦ ?_)
  · rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; by_contra! hgt
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr
    have hbase : 1 < c * (r : ℝ) ^ 2 :=
      hρ ▸ mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hgt ρ.coe_nonneg two_ne_zero) hc
    obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hbase).eventually_gt_atTop C).exists
    have hbd := hC (2 * N); rw [heven, pow_mul, ← mul_pow] at hbd; linarith
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [heven, pow_mul, ← mul_pow, hρ, one_pow]
    · simp [hodd]

/-- The real Hadamard tensor-power series on `(ℝ², ‖·‖_∞)` has radius of convergence `1`. -/
@[simp] theorem radius_hadamardPowerSeries : hadamardPowerSeries.radius = 1 := by
  simpa using radius_eq_of_even_geometric hadamardPowerSeries (ρ := 1) zero_lt_one (by norm_num)
    (fun k ↦ by simp) hadamardPowerSeries_two_mul_add_one

/-- Complexified convergence radius of `hadamardPowerSeries` on `(ℂ², ‖·‖_∞)` equals `2^{-1/4}`. -/
@[simp] theorem radius_complexifyPi_hadamardPowerSeries :
    hadamardPowerSeries.complexifyPi.radius = ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 4 : ℝ))) := by
  let ρnn : ℝ≥0 := ⟨(2 : ℝ) ^ (-(1 / 4 : ℝ)), (Real.rpow_pos_of_pos two_pos _).le⟩
  have hsq : Real.sqrt 2 * (ρnn : ℝ) ^ 2 = 1 := by
    change Real.sqrt 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (2 : ℕ) = 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_add two_pos]; norm_num
  change hadamardPowerSeries.complexifyPi.radius = ENNReal.ofReal (ρnn : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact radius_eq_of_even_geometric _ (Real.sqrt_pos.2 two_pos) hsq
    (fun k ↦ by rw [complexifyPi_apply, norm_complexifyPi_hadamardPowerSeries_two_mul]) fun k ↦ by
      rw [complexifyPi_apply, hadamardPowerSeries_two_mul_add_one,
        ContinuousMultilinearMap.complexifyPi_zero]

/-- **Strict convergence-radius contraction** on `(ℝ², ‖·‖_∞) ↪ (ℂ², ‖·‖_∞)`:
`hadamardPowerSeries.complexifyPi.radius < hadamardPowerSeries.radius`. -/
theorem radius_complexifyPi_hadamardPowerSeries_lt :
    hadamardPowerSeries.complexifyPi.radius < hadamardPowerSeries.radius := by
  rw [radius_complexifyPi_hadamardPowerSeries, radius_hadamardPowerSeries, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 <|
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
end HadamardPowerSeries
end PaperLib.FormalMultilinearSeries
end

namespace PaperLib
open TauCeti
section HolomorphicStalkComparison
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- The `ℂ`-algebra structure map on the holomorphic stalk sends `c` to the germ of `fun _ ↦ c`. -/
theorem holomorphicStructureSheaf.algebraMap_stalk_apply (z : V) (c : ℂ) :
    algebraMap ℂ ((holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk z) c =
      TauCeti.holomorphicStructureSheaf.germOfContMDiff (fun _ : V ↦ c) contMDiff_const z :=
  TauCeti.holomorphicStructureSheaf.toFilterGerm_nhds_injective z <| by
    rw [TauCeti.holomorphicStructureSheaf.toFilterGerm_algebraMap_stalk,
      TauCeti.holomorphicStructureSheaf.toFilterGerm_germOfContMDiff]; rfl

/-- **Holomorphic stalk comparison.** On any complex normed space `V` and `z ∈ V`, passing to
neighborhood function germs identifies the holomorphic structure-sheaf stalk at `z` with
`TauCeti.analyticGerms ℂ z` as a `ℂ`-algebra. -/
noncomputable def holomorphicStalkAlgEquiv (z : V) :
    (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk z ≃ₐ[ℂ] analyticGerms ℂ z :=
  AlgEquiv.ofBijective
    { toFun s := ⟨TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, V) V z (𝓝 z) le_rfl s, by
        obtain ⟨f, hf, hfs⟩ :=
          TauCeti.holomorphicStructureSheaf.exists_analyticAt_toFilterGerm_eq z s
        rw [hfs (𝓝 z) le_rfl, coe_mem_analyticGerms]; exact hf⟩
      map_zero' := Subtype.ext (map_zero _), map_one' := Subtype.ext (map_one _)
      map_add' s t := Subtype.ext (map_add _ s t), map_mul' s t := Subtype.ext (map_mul _ s t)
      commutes' c := Subtype.ext <|
        TauCeti.holomorphicStructureSheaf.toFilterGerm_algebraMap_stalk le_rfl c }
    ⟨fun _ _ hst ↦
      TauCeti.holomorphicStructureSheaf.toFilterGerm_nhds_injective z (congrArg Subtype.val hst),
      fun φ ↦ by
        obtain ⟨f, hf, rfl⟩ := analyticGerms.exists_ofAnalyticAt φ
        obtain ⟨s, hs⟩ :=
          TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq_of_analyticAt hf
        exact ⟨s, Subtype.ext ((hs (𝓝 z) le_rfl).trans (analyticGerms.coe_ofAnalyticAt f hf).symm)⟩⟩

@[simp, grind =] theorem coe_holomorphicStalkAlgEquiv_apply (z : V)
    (s : (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk z) :
    (holomorphicStalkAlgEquiv z s : Germ (𝓝 z) ℂ) =
      TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, V) V z (𝓝 z) le_rfl s := by rfl

@[simp] theorem holomorphicStalkAlgEquiv_germOfContMDiff (z : V) (f : V → ℂ)
    (hf : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ) ω f) (hfa : AnalyticAt ℂ f z) :
    holomorphicStalkAlgEquiv z (TauCeti.holomorphicStructureSheaf.germOfContMDiff f hf z) =
      analyticGerms.ofAnalyticAt f hfa := Subtype.ext <| by
  rw [coe_holomorphicStalkAlgEquiv_apply,
    TauCeti.holomorphicStructureSheaf.toFilterGerm_germOfContMDiff,
    analyticGerms.coe_ofAnalyticAt]

@[simp] theorem toFilterGerm_holomorphicStalkAlgEquiv_symm (z : V) (φ : analyticGerms ℂ z) :
    TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, V) V z (𝓝 z) le_rfl
        ((holomorphicStalkAlgEquiv z).symm φ) = (φ : Germ (𝓝 z) ℂ) := by
  change (holomorphicStalkAlgEquiv z ((holomorphicStalkAlgEquiv z).symm φ) : Germ (𝓝 z) ℂ) = _
  rw [AlgEquiv.apply_symm_apply]
end HolomorphicStalkComparison

namespace AnalyticGerms
open TauCeti.analyticGerms
section RegularAndFactorial
private lemma spanFinrank_maximalIdeal_le_finrank {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (a : E) :
    (IsLocalRing.maximalIdeal (analyticGerms 𝕜 a)).spanFinrank ≤ Module.finrank 𝕜 E := by
  let b := Module.finBasis 𝕜 E; rw [maximalIdeal_eq_span_coordGerm b a]
  let g : Fin (Module.finrank 𝕜 E) → analyticGerms 𝕜 a := fun i ↦
    coordGerm a (LinearMap.toContinuousLinearMap (b.coord i))
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range g)).trans ?_
  rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans_eq (by simp)

private lemma isNoetherianRing_complex_fin (n : ℕ) (z : Fin n → ℂ) :
    IsNoetherianRing (analyticGerms ℂ z) :=
  isNoetherianRing_of_ringEquiv _ (holomorphicStalkAlgEquiv z).toRingEquiv

private lemma ringKrullDim_complex_fin (n : ℕ) (z : Fin n → ℂ) :
    ringKrullDim (analyticGerms ℂ z) = n := by
  have := isNoetherianRing_complex_fin n z
  refine le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans ?_) ?_
  · have h := spanFinrank_maximalIdeal_le_finrank (𝕜 := ℂ) z
    rw [Module.finrank_fin_fun] at h; exact_mod_cast h
  · rw [← (holomorphicStalkAlgEquiv z).toRingEquiv.ringKrullDim]
    simpa [Module.finrank_fin_fun] using
      holomorphicStructureSheaf.finrank_le_ringKrullDim_stalk_modelSpace z

private lemma isNoetherianRing_real_fin (n : ℕ) (x : Fin n → ℝ) :
    IsNoetherianRing (analyticGerms ℝ x) := by
  have := isNoetherianRing_complex_fin n (fun i ↦ (x i : ℂ))
  exact IsNoetherianRing.of_faithfullyFlat (analyticGerms ℂ (fun i ↦ (x i : ℂ)))

private lemma ringKrullDim_real_fin (n : ℕ) (x : Fin n → ℝ) :
    ringKrullDim (analyticGerms ℝ x) = n := by
  have := isNoetherianRing_complex_fin n (fun i ↦ (x i : ℂ)); have := isNoetherianRing_real_fin n x
  exact (TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq
    (R := analyticGerms ℝ x) (S := analyticGerms ℂ (fun i ↦ (x i : ℂ)))
    (map_maximalIdeal_complexify x)).symm.trans (ringKrullDim_complex_fin n _)

private lemma piCongrRight_norm {𝕜₁ 𝕜₂ : Type*} [NormedRing 𝕜₁] [NormedRing 𝕜₂]
    (σ : 𝕜₁ ≃+* 𝕜₂) (hσ : ∀ c, ‖σ c‖ = ‖c‖) (n : ℕ) (v : Fin n → 𝕜₁) :
    ‖AddEquiv.piCongrRight (fun _ : Fin n ↦ σ.toAddEquiv) v‖ = ‖v‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦ by
      change ‖σ (v i)‖ ≤ ‖v‖; rw [hσ]; exact norm_le_pi_norm v i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
      rw [← hσ (v i)]
      exact norm_le_pi_norm (AddEquiv.piCongrRight (fun _ : Fin n ↦ σ.toAddEquiv) v) i)

private lemma exists_ringEquiv_modelFin (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (a : E) :
    (∃ x : Fin (Module.finrank 𝕜 E) → ℝ, Nonempty (analyticGerms ℝ x ≃+* analyticGerms 𝕜 a)) ∨
      ∃ z : Fin (Module.finrank 𝕜 E) → ℂ, Nonempty (analyticGerms ℂ z ≃+* analyticGerms 𝕜 a) := by
  set n := Module.finrank 𝕜 E
  let eL : E ≃L[𝕜] (Fin n → 𝕜) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let eqvE := equivOfInverse eL eL.symm (eL.analyticAt a) (eL.symm.analyticAt (eL a)) rfl
    (.of_forall eL.symm_apply_apply) (.of_forall eL.apply_symm_apply)
  obtain hI | hI := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · let σ := RCLike.realRingEquiv hI
    have hσ (c : 𝕜) : ‖σ c‖ = ‖c‖ := (RCLike.realLinearIsometryEquiv hI).norm_map c
    exact Or.inl ⟨_, ⟨(ringEquivOfSemilinearIsometry σ hσ
      (AddEquiv.piCongrRight fun _ : Fin n ↦ σ.toAddEquiv)
      (fun c v ↦ funext fun i ↦ map_mul σ c (v i)) (piCongrRight_norm σ hσ n) rfl).trans
      eqvE⟩⟩
  · let σ := RCLike.complexRingEquiv hI
    have hσ (c : 𝕜) : ‖σ c‖ = ‖c‖ := (RCLike.complexLinearIsometryEquiv hI).norm_map c
    exact Or.inr ⟨_, ⟨(ringEquivOfSemilinearIsometry σ hσ
      (AddEquiv.piCongrRight fun _ : Fin n ↦ σ.toAddEquiv)
      (fun c v ↦ funext fun i ↦ map_mul σ c (v i)) (piCongrRight_norm σ hσ n) rfl).trans
      eqvE⟩⟩

section
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
/-- **Noetherianity of finite-dimensional analytic germ rings** over `[RCLike 𝕜]`. -/
instance instIsNoetherianRing (a : E) : IsNoetherianRing (analyticGerms 𝕜 a) := by
  rcases exists_ringEquiv_modelFin 𝕜 a with ⟨x, ⟨eqv⟩⟩ | ⟨z, ⟨eqv⟩⟩
  · have := isNoetherianRing_real_fin _ x; exact isNoetherianRing_of_ringEquiv _ eqv
  · have := isNoetherianRing_complex_fin _ z; exact isNoetherianRing_of_ringEquiv _ eqv

/-- **Exact Krull dimension of analytic germ rings:** over any `[RCLike 𝕜]` field (`ℝ` or `ℂ`) and
finite-dimensional normed space `E`, `ringKrullDim (analyticGerms 𝕜 a) = Module.finrank 𝕜 E`. -/
theorem ringKrullDim_eq_finrank (a : E) :
    ringKrullDim (analyticGerms 𝕜 a) = Module.finrank 𝕜 E := by
  rcases exists_ringEquiv_modelFin 𝕜 a with ⟨x, ⟨eqv⟩⟩ | ⟨z, ⟨eqv⟩⟩
  · rw [← eqv.ringKrullDim, ringKrullDim_real_fin]
  · rw [← eqv.ringKrullDim, ringKrullDim_complex_fin]

/-- **Regularity of finite-dimensional analytic germ rings** over `[RCLike 𝕜]`. -/
instance instIsRegularLocalRing (a : E) : IsRegularLocalRing (analyticGerms 𝕜 a) := by
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  rw [ringKrullDim_eq_finrank]; exact_mod_cast spanFinrank_maximalIdeal_le_finrank a

/-- **Auslander–Buchsbaum unique factorization for analytic germ rings.** Over any `[RCLike 𝕜]`
field (`ℝ` or `ℂ`) and finite-dimensional normed vector space `E`, `analyticGerms 𝕜 a` is a unique
factorization domain (`UniqueFactorizationMonoid`). -/
instance instUniqueFactorizationMonoid (a : E) : UniqueFactorizationMonoid (analyticGerms 𝕜 a) :=
  TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
end
end RegularAndFactorial
section Witnesses
/-- `z ↦ Complex.exp (z 0)` is complex-analytic at `0 : Fin 1 → ℂ`. -/
theorem analyticAt_exp_coord0_complex :
    AnalyticAt ℂ (fun z : Fin 1 → ℂ ↦ Complex.exp (z 0)) (fun _ ↦ (0 : ℂ)) :=
  let p0 : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0; analyticAt_cexp.comp (p0.analyticAt _)

/-- `x ↦ Real.exp (x 0)` is real-analytic at `0 : Fin 1 → ℝ`. -/
theorem analyticAt_exp_coord0_real : AnalyticAt ℝ (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) 0 :=
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0; analyticAt_rexp.comp (p0.analyticAt _)

/-- `z ↦ Complex.I + z 0` is complex-analytic at `0 : Fin 1 → ℂ`. -/
theorem analyticAt_I_add_coord0_complex :
    AnalyticAt ℂ (fun z : Fin 1 → ℂ ↦ Complex.I + z 0) (fun _ ↦ (0 : ℂ)) :=
  let p0 : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0; analyticAt_const.add (p0.analyticAt _)

/-- At `0 : Fin 1 → ℝ`, the holomorphic exponential germ `[z ↦ exp(z 0)]_0` is fixed by Schwarz
conjugation `conjAut 0` and equals `complexify 0 [x ↦ Real.exp (x 0)]_0`. -/
theorem conjAut_exp_pi_zero_and_eq_complexify :
    conjAut (0 : Fin 1 → ℝ)
        (ofAnalyticAt (fun z : Fin 1 → ℂ ↦ Complex.exp (z 0)) analyticAt_exp_coord0_complex) =
      ofAnalyticAt (fun z : Fin 1 → ℂ ↦ Complex.exp (z 0)) analyticAt_exp_coord0_complex ∧
    ofAnalyticAt (fun z : Fin 1 → ℂ ↦ Complex.exp (z 0)) analyticAt_exp_coord0_complex =
      complexify (0 : Fin 1 → ℝ)
        (ofAnalyticAt (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) analyticAt_exp_coord0_real) := by
  have hc : complexify (0 : Fin 1 → ℝ)
      (ofAnalyticAt (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) analyticAt_exp_coord0_real) =
      ofAnalyticAt (fun z : Fin 1 → ℂ ↦ Complex.exp (z 0)) analyticAt_exp_coord0_complex :=
    complexify_ofAnalyticAt _ _ _ _ (.of_forall fun x ↦ (Complex.ofReal_exp (x 0)).symm)
  exact ⟨hc ▸ conjAut_complexify (0 : Fin 1 → ℝ) _, hc.symm⟩

/-- At `0 : Fin 1 → ℝ`, the holomorphic germ `[z ↦ i + z 0]_0` is moved to `[z ↦ -i + z 0]_0 ≠
[z ↦ i + z 0]_0` by `conjAut 0` and does not belong to `Set.range (complexify 0)`. -/
theorem conjAut_I_add_coord_ne_self_and_notMem_range_complexify :
    conjAut (0 : Fin 1 → ℝ)
        (ofAnalyticAt (fun z : Fin 1 → ℂ ↦ Complex.I + z 0) analyticAt_I_add_coord0_complex) ≠
      ofAnalyticAt (fun z : Fin 1 → ℂ ↦ Complex.I + z 0) analyticAt_I_add_coord0_complex ∧
    ofAnalyticAt (fun z : Fin 1 → ℂ ↦ Complex.I + z 0) analyticAt_I_add_coord0_complex ∉
      Set.range (complexify (0 : Fin 1 → ℝ)) := by
  have hne : conjAut (0 : Fin 1 → ℝ)
      (ofAnalyticAt (fun z : Fin 1 → ℂ ↦ Complex.I + z 0) analyticAt_I_add_coord0_complex) ≠
      ofAnalyticAt (fun z : Fin 1 → ℂ ↦ Complex.I + z 0) analyticAt_I_add_coord0_complex := by
    intro heq; have hev := congrArg (analyticGerms.eval (fun _ : Fin 1 ↦ (0 : ℂ))) heq
    rw [conjAut_ofAnalyticAt, eval_ofAnalyticAt, eval_ofAnalyticAt] at hev
    have him := congrArg Complex.im hev; norm_num [Complex.star_def] at him
  exact ⟨hne, fun hmem ↦ hne (conjAut_eq_self_iff_mem_range_complexify.2 hmem)⟩
end Witnesses
end AnalyticGerms
end PaperLib
