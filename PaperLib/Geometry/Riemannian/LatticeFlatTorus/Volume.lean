/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.LatticeFlatTorus.Metric

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

/-!
# Lattice Flat Tori: Riemannian Volume, Haar Integral Comparison, and Green's Identities

This module identifies under standard Lean axioms the Riemannian volume measure of the lattice
flat torus `UnitAddTorus.LatticeFlatTorus hB` as `|det B|` times Haar measure, compares Bochner and
Lebesgue integrals against Haar integration on `UnitAddTorus (Fin d)`, and specializes the
divergence theorem and Green's first and second identities to `LatticeFlatTorus hB`.

## Main declarations

* `UnitAddTorus.riemannianVolume_latticeTorus_eq`: `vol_{g_B} = |det B| • (toWithMetric)_* μ_Haar`.
* `UnitAddTorus.riemannianVolume_latticeFlatTorus_univ`,
  `UnitAddTorus.riemannianTotalVolume_latticeFlatTorus`: total Riemannian volume equals `|det B|`.
* `UnitAddTorus.integral_riemannianVolume_latticeTorus`,
  `UnitAddTorus.lintegral_riemannianVolume_latticeTorus`: Bochner and Lebesgue integrals against
  `vol_{g_B}` reduce to `|det B|` times Haar integrals on `UnitAddTorus (Fin d)`.
* `UnitAddTorus.integral_divergence_latticeTorus_eq_zero`,
  `UnitAddTorus.integral_laplaceBeltrami_latticeTorus_eq_zero`,
  `UnitAddTorus.integral_mul_divergence_latticeTorus`,
  `UnitAddTorus.integral_mul_laplaceBeltrami_latticeTorus`,
  `UnitAddTorus.integral_mul_laplaceBeltrami_latticeTorus_right_eq_left`: divergence theorem,
  integration by parts, and Green's first and second identities on `LatticeFlatTorus hB`.

## References

* Chiu-Yen Kao, Braxton Osting, Jackson C. Turner, *Flat tori with large Laplacian eigenvalues
  in dimensions up to eight*, arXiv:2202.08351 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Matrix MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Real

namespace UnitAddTorus

section Volume

variable {d : ℕ}

private lemma isOpen_euclIoo (a : Fin d → ℝ) :
    IsOpen {v : EuclideanSpace ℝ (Fin d) | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)} := by
  rw [show {v : EuclideanSpace ℝ (Fin d) | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)} =
      ⋂ i : Fin d, (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) ⁻¹' Ioo (a i) (a i + 1) by
    ext v; simp]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage ((continuous_apply i).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous)

private lemma injOn_ofEuclidean_Ioo (a : Fin d → ℝ) :
    InjOn (ofEuclidean d)
      {v : EuclideanSpace ℝ (Fin d) | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)} := by
  intro v hv w hw hvw
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  ext i
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self (hv i))
    (Ioo_subset_Ico_self (hw i))).1 (by simpa [ofEuclidean_apply] using congrFun hvw i)

section FlatHelper

open scoped FlatTorus

private lemma riemannianJacobian_ofEuclidean_flatMetric (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.riemannianJacobian (I := TorusModel d)
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (ofEuclidean d) x = 1 := by
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
  have hmf (k : Fin d) :
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
        (ofEuclidean d) x ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis k) : Fin d → ℝ) =
        Pi.single k 1 := by
    rw [mfderiv_ofEuclidean_apply]
    funext m
    change ((EuclideanSpace.basisFun (Fin d) ℝ) k).ofLp m = _
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hgram : Matrix.gram ℝ (fun i : Fin d ↦
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
        (ofEuclidean d) x ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis i)) = 1 := by
    ext i j
    rw [Matrix.gram_apply, Matrix.one_apply, inner_flatTorus, hmf i, hmf j]
    simp [Pi.single_apply, eq_comm]
  rw [hgram, Matrix.det_one, Real.sqrt_one]

private lemma map_ofEuclidean_volume_restrict_Ioo (a : Fin d → ℝ) :
    Measure.map (ofEuclidean d) ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        {v | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)}) =
      (volume : Measure (UnitAddTorus (Fin d))).restrict (ofEuclidean d ''
        {v : EuclideanSpace ℝ (Fin d) | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)}) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {v | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)}
  let Φ := ((isLocalDiffeomorph_ofEuclidean 1).isLocalDiffeomorphOn U).partialDiffeomorphOfInjOn
    (isOpen_euclIoo a) (injOn_ofEuclidean_Ioo a)
  have hriem := Φ.map_withDensity_riemannianJacobian one_ne_zero
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hwd : ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.addHaar.restrict Φ.source).withDensity
      (fun x ↦ ENNReal.ofReal (TauCeti.riemannianJacobian (I := TorusModel d)
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis Φ x)) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict U := by
    rw [OrthonormalBasis.addHaar_eq_volume, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
    refine Measure.ext fun s hs ↦ ?_
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
    have hcongr : ∫⁻ x in s ∩ U, ENNReal.ofReal (TauCeti.riemannianJacobian (I := TorusModel d)
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis Φ x) ∂volume =
        ∫⁻ _ in s ∩ U, (1 : ENNReal) ∂volume :=
      setLIntegral_congr_fun (hs.inter (isOpen_euclIoo a).measurableSet) fun x _ ↦ by
        have hcoe : (⇑Φ : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d)) = ofEuclidean d :=
          IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
        rw [hcoe, riemannianJacobian_ofEuclidean_flatMetric, ENNReal.ofReal_one]
    rw [hcongr, setLIntegral_one, Measure.restrict_apply hs]
  have hmap : Measure.map Φ ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict U) =
      Measure.map (ofEuclidean d) ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict U) :=
    Measure.map_congr
      (ae_restrict_of_forall_mem (isOpen_euclIoo a).measurableSet fun _ _ ↦ by simp [Φ])
  rw [hwd, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target, hmap,
    riemannianVolume_flatMetric_eq_volume] at hriem
  exact hriem

end FlatHelper

private lemma isLocalDiffeomorph_toWithMetric_ofEuclidean {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (k : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) k
      (WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) := fun x ↦ by
  simpa only [WithMetric.coe_diffeomorph_symm] using
    ((isLocalDiffeomorph_ofEuclidean k) x).comp _ _
      ((WithMetric.diffeomorph (latticeFlatMetric hB) k).symm.isLocalDiffeomorph (ofEuclidean d x))

private lemma riemannianJacobian_toWithMetric_ofEuclidean {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.riemannianJacobian (I := TorusModel d)
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) x = |B.det| := by
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
  have hmf (k : Fin d) :
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
          (WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) x
          ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis k) : Fin d → ℝ) =
        Pi.single k 1 := by
    have hc := (WithMetric.hasMFDerivAt_toWithMetric (g := latticeFlatMetric hB)
      (ofEuclidean d x)).comp x (hasMFDerivAt_ofEuclidean x)
    rw [hc.mfderiv]
    funext m
    change ((EuclideanSpace.basisFun (Fin d) ℝ) k).ofLp m = _
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hgram : Matrix.gram ℝ (fun i : Fin d ↦
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
        (WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) x
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis i)) = Bᵀ * B := by
    ext i j
    rw [Matrix.gram_apply, inner_latticeTorus, hmf i, hmf j]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply]
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-- **Riemannian volume of the lattice flat torus.** On `LatticeFlatTorus hB`, the Riemannian volume
measure equals `|det B|` times the pushforward of Haar `volume` along `WithMetric.toWithMetric`. -/
theorem riemannianVolume_latticeTorus_eq {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) =
      ENNReal.ofReal |B.det| •
        Measure.map (WithMetric.toWithMetric (latticeFlatMetric hB))
          (volume : Measure (UnitAddTorus (Fin d))) := by
  let f : EuclideanSpace ℝ (Fin d) → LatticeFlatTorus hB :=
    WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d
  let box (a : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)}
  let U (a : Fin d → ℝ) : Set (LatticeFlatTorus hB) := f '' box a
  have hlocal (a : Fin d → ℝ) :
      (TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB)).restrict (U a) =
        (ENNReal.ofReal |B.det| •
          Measure.map (WithMetric.toWithMetric (latticeFlatMetric hB))
            (volume : Measure (UnitAddTorus (Fin d)))).restrict (U a) := by
    have hinj : InjOn (WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) (box a) :=
      (WithMetric.toWithMetric_injective _).injOn.comp (injOn_ofEuclidean_Ioo a)
        (mapsTo_image _ _)
    let Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
        (EuclideanSpace ℝ (Fin d)) (LatticeFlatTorus hB) 1 :=
      ((isLocalDiffeomorph_toWithMetric_ofEuclidean hB 1).isLocalDiffeomorphOn
        (box a)).partialDiffeomorphOfInjOn (isOpen_euclIoo a) hinj
    have hriem := Φ.map_withDensity_riemannianJacobian one_ne_zero
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    have hwd : ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.addHaar.restrict Φ.source).withDensity
        (fun x ↦ ENNReal.ofReal (TauCeti.riemannianJacobian (I := TorusModel d)
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis Φ x)) =
        ENNReal.ofReal |B.det| •
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (box a)) := by
      rw [OrthonormalBasis.addHaar_eq_volume, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
      refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, Measure.restrict_restrict hs]
      have hcongr : ∫⁻ x in s ∩ box a, ENNReal.ofReal (TauCeti.riemannianJacobian
            (I := TorusModel d) (EuclideanSpace.basisFun (Fin d) ℝ).toBasis Φ x) ∂volume =
          ∫⁻ _ in s ∩ box a, ENNReal.ofReal |B.det| ∂volume :=
        setLIntegral_congr_fun (hs.inter (isOpen_euclIoo a).measurableSet) fun x _ ↦ by
          have hcoe : (⇑Φ : EuclideanSpace ℝ (Fin d) → LatticeFlatTorus hB) = f :=
            IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
          rw [hcoe, riemannianJacobian_toWithMetric_ofEuclidean hB]
      rw [hcongr, setLIntegral_const, Measure.restrict_apply hs, mul_comm]
    have hphi_ae : (⇑Φ : EuclideanSpace ℝ (Fin d) → LatticeFlatTorus hB) =ᵐ[(volume : Measure
          (EuclideanSpace ℝ (Fin d))).restrict (box a)] f :=
      ae_restrict_of_forall_mem (isOpen_euclIoo a).measurableSet fun _ _ ↦ by
        rw [IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn]
    have hf_meas : Measurable f :=
      WithMetric.continuous_toWithMetric.measurable.comp (continuous_ofEuclidean d).measurable
    have hphi_aem : AEMeasurable (⇑Φ)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (box a)) :=
      hf_meas.aemeasurable.congr hphi_ae.symm
    have hmap : Measure.map Φ (ENNReal.ofReal |B.det| •
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (box a))) =
        Measure.map f (ENNReal.ofReal |B.det| •
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (box a))) := by
      rw [Measure.map_smul _ hphi_aem, Measure.map_smul _ hf_meas.aemeasurable]
      congr 1
      exact Measure.map_congr hphi_ae
    rw [hwd, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target, hmap] at hriem
    have hemb : MeasurableEmbedding (WithMetric.toWithMetric (latticeFlatMetric hB)) := by
      simpa only [WithMetric.coe_homeomorph_symm] using
        (WithMetric.homeomorph (latticeFlatMetric hB)).symm.measurableEmbedding
    have hpush : Measure.map f (ENNReal.ofReal |B.det| •
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (box a))) =
        (ENNReal.ofReal |B.det| • Measure.map (WithMetric.toWithMetric (latticeFlatMetric hB))
          (volume : Measure (UnitAddTorus (Fin d)))).restrict (U a) := by
      rw [Measure.map_smul _ hf_meas.aemeasurable,
        show f = WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d from rfl,
        ← Measure.map_map hemb.measurable (continuous_ofEuclidean d).measurable,
        map_ofEuclidean_volume_restrict_Ioo a, Measure.restrict_smul, hemb.restrict_map,
        show U a = WithMetric.toWithMetric (latticeFlatMetric hB) '' (ofEuclidean d '' box a) from
          Set.image_comp _ _ _,
        hemb.injective.preimage_image]
    exact (hpush.symm.trans hriem).symm
  have hopen (a : Fin d → ℝ) : IsOpen (U a) :=
    (isLocalDiffeomorph_toWithMetric_ofEuclidean hB 1).isOpenMap _ (isOpen_euclIoo a)
  have hcov : ∀ z : LatticeFlatTorus hB, ∃ a : Fin d → ℝ, z ∈ U a := fun z ↦ by
    obtain ⟨v, hv⟩ := surjective_ofEuclidean d z.ofWithMetric
    refine ⟨fun i ↦ v.ofLp i - 1 / 2, v, fun i ↦ ⟨by linarith, by linarith⟩, ?_⟩
    exact WithMetric.ofWithMetric_injective hv
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun z : LatticeFlatTorus hB ↦ U (hcov z).choose)
    fun z ↦ (hopen _).mem_nhds (hcov z).choose_spec
  exact Measure.ext_of_biUnion_eq_univ ht hcover fun z _ ↦ hlocal (hcov z).choose

/-- Total measure of `LatticeFlatTorus hB` under Riemannian volume is `ENNReal.ofReal |B.det|`. -/
theorem riemannianVolume_latticeFlatTorus_univ {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) Set.univ =
      ENNReal.ofReal |B.det| := by
  rw [riemannianVolume_latticeTorus_eq, smul_apply, smul_eq_mul,
    Measure.map_apply WithMetric.continuous_toWithMetric.measurable MeasurableSet.univ,
    preimage_univ, show (Set.univ : Set (UnitAddTorus (Fin d))) =
      Set.univ.pi fun _ : Fin d ↦ Set.univ by ext x; simp,
    MeasureTheory.volume_pi_pi]
  simp

/-- The total Riemannian volume of `LatticeFlatTorus hB` is `|B.det|`. -/
theorem riemannianTotalVolume_latticeFlatTorus {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    TauCeti.riemannianTotalVolume (TorusModel d) (LatticeFlatTorus hB) = |B.det| := by
  rw [TauCeti.riemannianTotalVolume_def, Measure.real, riemannianVolume_latticeFlatTorus_univ,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Bochner integration on `LatticeFlatTorus hB` equals `|B.det|` times Haar integration on
`UnitAddTorus (Fin d)`. -/
theorem integral_riemannianVolume_latticeTorus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (f : LatticeFlatTorus hB → F) :
    ∫ z, f z ∂TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) =
      |B.det| • ∫ z : UnitAddTorus (Fin d),
        f (WithMetric.toWithMetric (latticeFlatMetric hB) z) := by
  have hemb : MeasurableEmbedding (WithMetric.toWithMetric (latticeFlatMetric hB)) := by
    simpa only [WithMetric.coe_homeomorph_symm] using
      (WithMetric.homeomorph (latticeFlatMetric hB)).symm.measurableEmbedding
  rw [riemannianVolume_latticeTorus_eq, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), hemb.integral_map]

/-- Lebesgue integration against the Riemannian volume of `LatticeFlatTorus hB` equals
`ENNReal.ofReal |B.det|` times Haar integration on `UnitAddTorus (Fin d)`. -/
theorem lintegral_riemannianVolume_latticeTorus {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (f : LatticeFlatTorus hB → ENNReal) :
    ∫⁻ z, f z ∂TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) =
      ENNReal.ofReal |B.det| * ∫⁻ z : UnitAddTorus (Fin d),
        f (WithMetric.toWithMetric (latticeFlatMetric hB) z) := by
  have hemb : MeasurableEmbedding (WithMetric.toWithMetric (latticeFlatMetric hB)) := by
    simpa only [WithMetric.coe_homeomorph_symm] using
      (WithMetric.homeomorph (latticeFlatMetric hB)).symm.measurableEmbedding
  rw [riemannianVolume_latticeTorus_eq, lintegral_smul_measure, hemb.lintegral_map,
    smul_eq_mul]

/-- **Divergence theorem on `LatticeFlatTorus hB`.** -/
theorem integral_divergence_latticeTorus_eq_zero {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {X : (z : LatticeFlatTorus hB) → TangentSpace (TorusModel d) z}
    (hX : ContMDiff (TorusModel d) (TorusModel d).tangent 1
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (TorusModel d) (LatticeFlatTorus hB)))) :
    ∫ z : LatticeFlatTorus hB, divergence (TorusModel d) X z
        ∂TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) = 0 :=
  TauCeti.Manifold.integral_divergence_eq_zero hX (HasCompactSupport.of_compactSpace _)

/-- The Laplace–Beltrami operator of a `C²` function on `LatticeFlatTorus hB` has integral `0`. -/
theorem integral_laplaceBeltrami_latticeTorus_eq_zero {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {f : LatticeFlatTorus hB → ℝ}
    (hf : ContMDiff (TorusModel d) 𝓘(ℝ) 2 f) :
    ∫ z : LatticeFlatTorus hB, laplaceBeltrami (TorusModel d) f z
        ∂TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) = 0 :=
  TauCeti.Manifold.integral_laplaceBeltrami_eq_zero hf (HasCompactSupport.of_compactSpace _)

/-- Integration by parts for the divergence on `LatticeFlatTorus hB`. -/
theorem integral_mul_divergence_latticeTorus {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {f : LatticeFlatTorus hB → ℝ}
    {X : (z : LatticeFlatTorus hB) → TangentSpace (TorusModel d) z}
    (hf : ContMDiff (TorusModel d) 𝓘(ℝ) 1 f)
    (hX : ContMDiff (TorusModel d) (TorusModel d).tangent 1
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (TorusModel d) (LatticeFlatTorus hB)))) :
    ∫ z : LatticeFlatTorus hB, f z * divergence (TorusModel d) X z
        ∂TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) =
      -∫ z : LatticeFlatTorus hB, mvfderiv (TorusModel d) f z (X z)
        ∂TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) :=
  TauCeti.Manifold.integral_mul_divergence hf (HasCompactSupport.of_compactSpace _) hX

/-- **Green's first identity on `LatticeFlatTorus hB`.** -/
theorem integral_mul_laplaceBeltrami_latticeTorus {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {f g : LatticeFlatTorus hB → ℝ}
    (hf : ContMDiff (TorusModel d) 𝓘(ℝ) 1 f) (hg : ContMDiff (TorusModel d) 𝓘(ℝ) 2 g) :
    ∫ z : LatticeFlatTorus hB, f z * laplaceBeltrami (TorusModel d) g z
        ∂TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) =
      -∫ z : LatticeFlatTorus hB,
        inner ℝ (mgradient (TorusModel d) f z) (mgradient (TorusModel d) g z)
        ∂TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) :=
  TauCeti.Manifold.integral_mul_laplaceBeltrami hf (HasCompactSupport.of_compactSpace _) hg

/-- **Green's second identity on `LatticeFlatTorus hB`.** -/
theorem integral_mul_laplaceBeltrami_latticeTorus_right_eq_left {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {f g : LatticeFlatTorus hB → ℝ}
    (hf : ContMDiff (TorusModel d) 𝓘(ℝ) 2 f) (hg : ContMDiff (TorusModel d) 𝓘(ℝ) 2 g) :
    ∫ z : LatticeFlatTorus hB, f z * laplaceBeltrami (TorusModel d) g z
        ∂TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) =
      ∫ z : LatticeFlatTorus hB, laplaceBeltrami (TorusModel d) f z * g z
        ∂TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) :=
  TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left hf
    (HasCompactSupport.of_compactSpace _) hg

end Volume

end UnitAddTorus
