module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.Riemannian.Circle.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Circle.Length
public import TauCeti.Geometry.Manifold.Riemannian.Circle.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.Circle.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.Circle.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

/-!
# Isometric Embedding Witnesses: Circle, Flat 2-Torus, and Pseudosphere

Explicit (under standard Lean axioms) base-case and sharpness witnesses for isometric immersions,
isometric embeddings,
and strictly short embeddings: the non-short circle obstruction, the flat `2`-torus Clifford
embedding into `ℝ⁴` and strictly short embedding into `ℝ³`, and the pseudosphere immersion of a
horoball in the hyperbolic plane `ℍ²` into `ℝ³`.

## Main declarations
- `TauCeti.circleChartedSpaceAux`, `TauCeti.instIsContMDiffRiemannianBundleCircleIso`.
- `TauCeti.exists_not_approx_isIsometricImmersion_circle`.
- `TauCeti.flatTorusTwoCliffordEmbedding`,
  `TauCeti.isIsometricEmbedding_flatTorusTwoCliffordEmbedding`,
  `TauCeti.curvatureTensor_flatTorusTwo_eq_zero`.
- `TauCeti.flatTorusTwoShortEmbedding`,
  `TauCeti.isStrictlyShortEmbedding_flatTorusTwoShortEmbedding`.
- `TauCeti.UpperHalfSpace.horoballGtOne`, `TauCeti.UpperHalfSpace.mem_horoballGtOne`,
  `TauCeti.UpperHalfSpace.instNonemptyHoroballGtOne`,
  `TauCeti.UpperHalfSpace.pseudosphereMap`,
  `TauCeti.UpperHalfSpace.isIsometricImmersion_pseudosphereMap`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Set Topology
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal TauCeti Topology
noncomputable section

namespace TauCeti

/-! ### 1. Circle sharpness obstruction and flat 2-torus witnesses -/

section CircleAndTorus

attribute [local instance] roundMetricCircle finrank_real_complex_fact'

/-- Local `1`-dimensional charted-space instance on `Circle` for product-torus proofs. -/
local instance circleChartedSpaceAux :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

/-- Local `C^n` Riemannian bundle instance for the round metric on `Circle`. -/
local instance instIsContMDiffRiemannianBundleCircleIso (n : ℕ∞ω) :
    IsContMDiffRiemannianBundle (𝓡 1) n (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  RoundCircle.instIsContMDiffRiemannianBundleCircle.of_le le_top

private lemma isIsometricEmbedding_coe_circle :
    IsIsometricEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := by
  rw [isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding,
    isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  exact ⟨⟨(contMDiff_coe_sphere (E := ℂ) (n := 1)).of_le le_top,
    fun x v w ↦ (Circle.roundMetricCircle_inner x v w).symm⟩, IsEmbedding.subtypeVal⟩

/-- **Strict-shortness sharpness obstruction.** On `S¹`, `z ↦ 10 • (z.re, z.im)` is a non-short
smooth embedding that cannot be approximated within distance `1` by any `C^1` isometric
immersion `S¹ → ℝ²`. -/
theorem exists_not_approx_isIsometricImmersion_circle :
    ∃ f₀ : Circle → EuclideanSpace ℝ (Fin 2),
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ f₀ ∧
      ¬ IsShortMap (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 f₀ ∧
      ∀ f : Circle → EuclideanSpace ℝ (Fin 2),
        IsIsometricImmersion (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 f →
        ¬ ∀ z, dist (f z) (f₀ z) < 1 := by
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (10 : ℝ) (by norm_num)))
  let f₀ : Circle → EuclideanSpace ℝ (Fin 2) := fun z ↦ L (z : ℂ)
  let Ldiff : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) :=
    ⟨L.toHomeomorph, L.contDiff.contMDiff, L.symm.contDiff.contMDiff⟩
  let p : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  let q : Metric.sphere (0 : ℂ) 1 := ⟨.I, by simp⟩
  have hpq : inner ℝ (p : ℂ) (q : ℂ) = 0 := by simp [p, q, Complex.inner]
  let γ : ℝ → Circle := sphereGreatCircle p q hpq
  have hγ_cmd : ContMDiff 𝓘(ℝ) (𝓡 1) ω γ := contMDiff_sphereGreatCircle p q hpq
  have hγ0 : γ 0 = (1 : Circle) := Subtype.ext (by simp [γ, p])
  have hγpi : γ Real.pi = (-1 : Circle) := Subtype.ext <| by
    change (sphereGreatCircle p q hpq Real.pi : ℂ) = -1
    rw [coe_sphereGreatCircle]
    simp [p, q]
  have hγ_unit : ∀ t : ℝ, ‖Manifold.curveVelocity (𝓡 1) γ t‖ = 1 := fun t ↦ by
    have hcoe :=
      isIsometricEmbedding_coe_circle.norm_mfderiv (γ t) (Manifold.curveVelocity (𝓡 1) γ t)
    rw [norm_mfderiv_eq_norm_mvfderiv] at hcoe
    exact hcoe.symm.trans <| (norm_tangentSpace_sphere (E := ℂ) (n := 1)
      (sphereGreatCircle p q hpq t) (Manifold.curveVelocity (𝓡 1) (sphereGreatCircle p q hpq) t))
      |>.symm.trans (norm_curveVelocity_sphereGreatCircle (E := ℂ) (n := 1) p q hpq t)
  refine ⟨f₀, Ldiff.isSmoothEmbedding_comp (by simp)
    isIsometricEmbedding_coe_circle.isSmoothEmbedding, ?_, ?_⟩
  · intro hshort
    let z₀ : Circle := γ 0
    let v : TangentSpace (𝓡 1) z₀ := Manifold.curveVelocity (𝓡 1) γ 0
    have hdf₀ : ‖mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f₀ z₀ v‖ = 10 := by
      have h1 : mvfderiv (𝓡 1) f₀ z₀ v = L (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) z₀ v) :=
        mvfderiv_comp_hasFDerivAt L.toContinuousLinearMap.hasFDerivAt
          (isIsometricEmbedding_coe_circle.contMDiff.mdifferentiableAt (by simp)) v
      rw [norm_mfderiv_eq_norm_mvfderiv, h1, show ∀ z : ℂ, ‖L z‖ = 10 * ‖z‖ from fun z ↦ by
          simp [L, norm_smul],
        ← norm_mfderiv_eq_norm_mvfderiv, isIsometricEmbedding_coe_circle.norm_mfderiv,
        hγ_unit 0, mul_one]
    linarith [hshort.norm_mfderiv_le z₀ v, hγ_unit 0]
  · intro f hf hclose
    have hlen : pathELength (𝓡 1) γ 0 Real.pi = ENNReal.ofReal Real.pi := by
      rw [pathELength_eq_lintegral_mfderiv_Ioo,
        MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (1 : ℝ≥0∞))
          fun t _ ↦ by
            rw [← ENNReal.ofReal_one, ← hγ_unit t, ofReal_norm, Manifold.curveVelocity_apply]
            rfl,
        MeasureTheory.setLIntegral_one, Real.volume_Ioo, sub_zero]
    have hdist_f : dist (f (1 : Circle)) (f (-1 : Circle)) ≤ Real.pi := by
      rw [← ENNReal.ofReal_le_ofReal_iff Real.pi_pos.le, ← edist_dist]
      exact (hf.edist_le_riemannianEDist le_rfl 1 (-1)).trans <|
        (riemannianEDist_le_pathELength (hγ_cmd.of_le le_top).contMDiffOn
          hγ0 hγpi Real.pi_pos.le).trans_eq hlen
    have hdist_f₀ : dist (f₀ (1 : Circle)) (f₀ (-1 : Circle)) = 20 := by
      rw [dist_eq_norm, show f₀ (1 : Circle) - f₀ (-1 : Circle) = L ((1 : ℂ) + 1) by
        simp [f₀, map_add]]
      simp [L, norm_smul, one_add_one_eq_two]
      norm_num
    have h1 := hclose (1 : Circle)
    rw [dist_comm] at h1
    linarith [hclose (-1 : Circle), Real.pi_le_four,
      dist_triangle (f₀ (1 : Circle)) (f (1 : Circle)) (f (-1 : Circle)),
      dist_triangle (f₀ (1 : Circle)) (f (-1 : Circle)) (f₀ (-1 : Circle))]

private lemma contMDiff_circleProdCoe :
    ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : Circle × Circle ↦ ((p.1 : ℂ), (p.2 : ℂ))) :=
  (isIsometricEmbedding_coe_circle.contMDiff.comp contMDiff_fst).prodMk_space
    (isIsometricEmbedding_coe_circle.contMDiff.comp contMDiff_snd)

private lemma mvfderiv_circleProdCoe (p : Circle × Circle)
    (v : TangentSpace ((𝓡 1).prod (𝓡 1)) p) :
    mvfderiv ((𝓡 1).prod (𝓡 1)) (fun q : Circle × Circle ↦ ((q.1 : ℂ), (q.2 : ℂ))) p v =
      (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) p.1 (Manifold.tangentSpaceProdEquiv p v).1,
        mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) p.2 (Manifold.tangentSpaceProdEquiv p v).2) := by
  have hmd := contMDiff_circleProdCoe.mdifferentiableAt (by simp) (x := p)
  have hc (z : Circle) :=
    isIsometricEmbedding_coe_circle.contMDiff.mdifferentiableAt (by simp) (x := z)
  refine Prod.ext ?_ ?_
  · change ContinuousLinearMap.fst ℝ ℂ ℂ _ = _
    rw [← mvfderiv_comp_hasFDerivAt (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt hmd v,
      show (⇑(ContinuousLinearMap.fst ℝ ℂ ℂ) ∘ fun q : Circle × Circle ↦ ((q.1 : ℂ), (q.2 : ℂ))) =
        (fun z : Circle ↦ (z : ℂ)) ∘ Prod.fst from rfl,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mfderiv_comp_apply p (hc p.1) ((contMDiff_fst (n := ∞)).mdifferentiableAt (by simp)) v,
      mfderiv_fst]
    dsimp only
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, Manifold.tangentSpaceProdEquiv_apply]
    rfl
  · change ContinuousLinearMap.snd ℝ ℂ ℂ _ = _
    rw [← mvfderiv_comp_hasFDerivAt (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt hmd v,
      show (⇑(ContinuousLinearMap.snd ℝ ℂ ℂ) ∘ fun q : Circle × Circle ↦ ((q.1 : ℂ), (q.2 : ℂ))) =
        (fun z : Circle ↦ (z : ℂ)) ∘ Prod.snd from rfl,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mfderiv_comp_apply p (hc p.2) ((contMDiff_snd (n := ∞)).mdifferentiableAt (by simp)) v,
      mfderiv_snd]
    dsimp only
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, Manifold.tangentSpaceProdEquiv_apply]
    rfl

/-- **Base-case witness 3.** The Clifford embedding `S¹ × S¹ ↪ ℝ⁴`. -/
def flatTorusTwoCliffordEmbedding (p : Circle × Circle) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(p.1 : ℂ).re, (p.1 : ℂ).im, (p.2 : ℂ).re, (p.2 : ℂ).im]

/-- Definitional formula for the Clifford embedding `S¹ × S¹ ↪ ℝ⁴`. -/
theorem flatTorusTwoCliffordEmbedding_def (p : Circle × Circle) :
    flatTorusTwoCliffordEmbedding p =
      WithLp.toLp 2 ![(p.1 : ℂ).re, (p.1 : ℂ).im, (p.2 : ℂ).re, (p.2 : ℂ).im] := by rfl

/-- Coordinate evaluation of the Clifford embedding `S¹ × S¹ ↪ ℝ⁴`. -/
@[simp, grind =]
theorem flatTorusTwoCliffordEmbedding_apply (p : Circle × Circle) (i : Fin 4) :
    flatTorusTwoCliffordEmbedding p i =
      ![(p.1 : ℂ).re, (p.1 : ℂ).im, (p.2 : ℂ).re, (p.2 : ℂ).im] i := by rfl

private def complexProdToEuclideanFour : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun p : ℂ × ℂ ↦ WithLp.toLp 2 ![p.1.re, p.1.im, p.2.re, p.2.im]
       invFun := fun v : EuclideanSpace ℝ (Fin 4) ↦ (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
       left_inv := fun _ ↦ Prod.ext (Complex.ext rfl rfl) (Complex.ext rfl rfl)
       right_inv := fun v ↦ by ext i; fin_cases i <;> simp
       map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun (_ : ℝ) _ ↦ by ext i; fin_cases i <;> simp } :
      (ℂ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4))

/-- The Clifford torus embedding `S¹ × S¹ ↪ ℝ⁴` is a `C^∞` isometric embedding. -/
theorem isIsometricEmbedding_flatTorusTwoCliffordEmbedding :
    IsIsometricEmbedding ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      flatTorusTwoCliffordEmbedding := by
  let L := complexProdToEuclideanFour
  refine isIsometricEmbedding_of_isIsometricImmersion_of_injective ?_
    (L.injective.comp (Subtype.val_injective.prodMap Subtype.val_injective))
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨L.contDiff.contMDiff.comp contMDiff_circleProdCoe, fun p v w ↦ ?_⟩
  have hmv : ∀ u, mvfderiv ((𝓡 1).prod (𝓡 1)) flatTorusTwoCliffordEmbedding p u =
      L (mvfderiv ((𝓡 1).prod (𝓡 1)) (fun q : Circle × Circle ↦ ((q.1 : ℂ), (q.2 : ℂ))) p u) :=
    fun u ↦ mvfderiv_comp_hasFDerivAt L.toContinuousLinearMap.hasFDerivAt
      (contMDiff_circleProdCoe.mdifferentiableAt (by simp)) u
  have hLinner : ∀ a b : ℂ × ℂ, inner ℝ (L a) (L b) = inner ℝ a.1 b.1 + inner ℝ a.2 b.2 := by
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [L, complexProdToEuclideanFour, Complex.inner]
    ring
  rw [inner_mfderiv_eq_inner_mvfderiv, hmv v, hmv w, hLinner, mvfderiv_circleProdCoe,
    mvfderiv_circleProdCoe, Manifold.inner_tangentSpace_prod,
    ← inner_mfderiv_eq_inner_mvfderiv, ← inner_mfderiv_eq_inner_mvfderiv,
    isIsometricEmbedding_coe_circle.inner_mfderiv, isIsometricEmbedding_coe_circle.inner_mfderiv]

/-- The product round metric on the 2-torus `S¹ × S¹` is flat (`R ≡ 0`). -/
theorem curvatureTensor_flatTorusTwo_eq_zero (p : Circle × Circle)
    (u v w : TangentSpace ((𝓡 1).prod (𝓡 1)) p) :
    (leviCivitaConnection ((𝓡 1).prod (𝓡 1)) (Circle × Circle)).curvatureTensor p u v w = 0 := by
  have hflat : ∀ (z : Circle) (a b c : TangentSpace (𝓡 1) z),
      (leviCivitaConnection (𝓡 1) Circle).curvatureTensor z a b c = 0 := fun z a b c ↦ by
    let e : TangentSpace (𝓡 1) z := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
    let coord : TangentSpace (𝓡 1) z → ℝ := fun t ↦ WithLp.ofLp (t : EuclideanSpace ℝ (Fin 1)) 0
    have hsm : ∀ t : TangentSpace (𝓡 1) z, t = coord t • e := fun t ↦
      PiLp.ext fun i ↦ by fin_cases i; exact (mul_one _).symm
    rw [hsm a, hsm b, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, curvatureTensor_self, LinearMap.zero_apply, smul_zero, smul_zero]
  apply (Manifold.tangentSpaceProdEquiv p).injective
  rw [Manifold.tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    hflat, hflat, map_zero]
  rfl

/-- **Base-case witness 4.** Torus of revolution `S¹ × S¹ ↪ ℝ³` with radii `1/2` and `1/4`. -/
def flatTorusTwoShortEmbedding (p : Circle × Circle) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![((1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.2 : ℂ).re) * (p.1 : ℂ).re,
    ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.2 : ℂ).re) * (p.1 : ℂ).im, (1 / 4 : ℝ) * (p.2 : ℂ).im]

/-- Definitional formula for the strictly short torus of revolution `S¹ × S¹ ↪ ℝ³`. -/
theorem flatTorusTwoShortEmbedding_def (p : Circle × Circle) :
    flatTorusTwoShortEmbedding p = WithLp.toLp 2
      ![((1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.2 : ℂ).re) * (p.1 : ℂ).re,
        ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.2 : ℂ).re) * (p.1 : ℂ).im,
        (1 / 4 : ℝ) * (p.2 : ℂ).im] := by rfl

/-- Coordinate evaluation of the strictly short torus of revolution `S¹ × S¹ ↪ ℝ³`. -/
@[simp, grind =]
theorem flatTorusTwoShortEmbedding_apply (p : Circle × Circle) (i : Fin 3) :
    flatTorusTwoShortEmbedding p i =
      ![((1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.2 : ℂ).re) * (p.1 : ℂ).re,
        ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.2 : ℂ).re) * (p.1 : ℂ).im,
        (1 / 4 : ℝ) * (p.2 : ℂ).im] i := by rfl

/-- `flatTorusTwoShortEmbedding` is a `C^∞` strictly short embedding of `S¹ × S¹` into `ℝ³`. -/
theorem isStrictlyShortEmbedding_flatTorusTwoShortEmbedding :
    IsStrictlyShortEmbedding ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      flatTorusTwoShortEmbedding := by
  let I₂ := (𝓡 1).prod (𝓡 1)
  let E₃ := EuclideanSpace ℝ (Fin 3)
  let f3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  let rL := Complex.reCLM.comp (.fst ℝ ℂ ℂ)
  let iL := Complex.imCLM.comp (.fst ℝ ℂ ℂ)
  let rR := Complex.reCLM.comp (.snd ℝ ℂ ℂ)
  let iR := Complex.imCLM.comp (.snd ℝ ℂ ℂ)
  let Φ : ℂ × ℂ → E₃ := fun q ↦ WithLp.toLp 2 ![((1 / 2 : ℝ) + (1 / 4 : ℝ) * q.2.re) * q.1.re,
    ((1 / 2 : ℝ) + (1 / 4 : ℝ) * q.2.re) * q.1.im, (1 / 4 : ℝ) * q.2.im]
  have hΦ_cd : ContDiff ℝ ∞ Φ := f3.contDiff.comp <| contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact (contDiff_const.add (contDiff_const.mul rR.contDiff)).mul rL.contDiff
    · exact (contDiff_const.add (contDiff_const.mul rR.contDiff)).mul iL.contDiff
    · exact contDiff_const.mul iR.contDiff
  have hcmd : ContMDiff I₂ 𝓘(ℝ, E₃) ∞ flatTorusTwoShortEmbedding :=
    hΦ_cd.contMDiff.comp contMDiff_circleProdCoe
  let dΦ (q : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] E₃ := f3.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun i ↦ match i with
    | ⟨0, _⟩ => ((1 / 4 : ℝ) * q.1.re) • rR + ((1 / 2 : ℝ) + (1 / 4 : ℝ) * q.2.re) • rL
    | ⟨1, _⟩ => ((1 / 4 : ℝ) * q.1.im) • rR + ((1 / 2 : ℝ) + (1 / 4 : ℝ) * q.2.re) • iL
    | ⟨2, _⟩ => (1 / 4 : ℝ) • iR
  have hΦ_fd : ∀ q, HasFDerivAt Φ (dΦ q) q := fun q ↦ by
    have h1 := (rR.hasFDerivAt (x := q).const_mul (1 / 4 : ℝ)).const_add (1 / 2 : ℝ)
    refine f3.hasFDerivAt.comp q (hasFDerivAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · have hm := h1.fun_mul rL.hasFDerivAt
      rwa [show ((1 / 2 : ℝ) + (1 / 4 : ℝ) * rR q) • rL + rL q • ((1 / 4 : ℝ) • rR) =
          ((1 / 4 : ℝ) * q.1.re) • rR + ((1 / 2 : ℝ) + (1 / 4 : ℝ) * q.2.re) • rL from
        ContinuousLinearMap.ext fun v ↦ by simp [rL, rR]; ring] at hm
    · have hm := h1.fun_mul iL.hasFDerivAt
      rwa [show ((1 / 2 : ℝ) + (1 / 4 : ℝ) * rR q) • iL + iL q • ((1 / 4 : ℝ) • rR) =
          ((1 / 4 : ℝ) * q.1.im) • rR + ((1 / 2 : ℝ) + (1 / 4 : ℝ) * q.2.re) • iL from
        ContinuousLinearMap.ext fun v ↦ by simp [iL, rR]; ring] at hm
    · exact iR.hasFDerivAt.const_mul (1 / 4 : ℝ)
  have hunit : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z ↦ by
    have h : ‖(z : ℂ)‖ ^ 2 = 1 := by simp
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    linarith
  let e := TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) (M := Circle) (N := Circle)
  have hnorm_sq : ∀ (p : Circle × Circle) (v : TangentSpace I₂ p),
      ‖mfderiv I₂ 𝓘(ℝ, E₃) flatTorusTwoShortEmbedding p v‖ ^ 2 =
        ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.2 : ℂ).re) ^ 2 * ‖(e p v).1‖ ^ 2 +
          (1 / 16 : ℝ) * ‖(e p v).2‖ ^ 2 := fun p v ↦ by
    set v₁ := (e p v).1
    set v₂ := (e p v).2
    set dz : ℂ := mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) p.1 v₁
    set dw : ℂ := mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) p.2 v₂
    have hdz_orth : (p.1 : ℂ).re * dz.re + (p.1 : ℂ).im * dz.im = 0 := by
      have h : inner ℝ (p.1 : ℂ) dz = 0 :=
        inner_coe_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) p.1 v₁
      rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
      linarith
    have hcn : ∀ (z : Circle) (u : TangentSpace (𝓡 1) z),
        ‖u‖ ^ 2 = (mvfderiv (𝓡 1) (fun t : Circle ↦ (t : ℂ)) z u).re ^ 2 +
          (mvfderiv (𝓡 1) (fun t : Circle ↦ (t : ℂ)) z u).im ^ 2 := fun z u ↦ by
      rw [← isIsometricEmbedding_coe_circle.norm_mfderiv z u, norm_mfderiv_eq_norm_mvfderiv,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    have hchain : mvfderiv I₂ flatTorusTwoShortEmbedding p v = dΦ (p.1, p.2) (dz, dw) := by
      rw [show flatTorusTwoShortEmbedding = Φ ∘ (fun q : Circle × Circle ↦ ((q.1 : ℂ), (q.2 : ℂ)))
          from rfl,
        mvfderiv_comp_hasFDerivAt (hΦ_fd _) (contMDiff_circleProdCoe.mdifferentiableAt (by simp)) v,
        mvfderiv_circleProdCoe]
    rw [norm_mfderiv_eq_norm_mvfderiv, hchain, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      hcn p.1 v₁, hcn p.2 v₂]
    let r : ℝ := (1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.2 : ℂ).re
    change ‖(1 / 4 * (p.1 : ℂ).re) * dw.re + r * dz.re‖ ^ 2 +
        ‖(1 / 4 * (p.1 : ℂ).im) * dw.re + r * dz.im‖ ^ 2 + ‖(1 / 4 : ℝ) * dw.im‖ ^ 2 =
      r ^ 2 * (dz.re ^ 2 + dz.im ^ 2) + 1 / 16 * (dw.re ^ 2 + dw.im ^ 2)
    simp only [Real.norm_eq_abs, sq_abs]
    linear_combination (1 / 16 * dw.re ^ 2) * hunit p.1 + (1 / 2 * r * dw.re) * hdz_orth
  have hr_bounds : ∀ w : Circle, (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) + (1 / 4 : ℝ) * (w : ℂ).re ∧
      (1 / 2 : ℝ) + (1 / 4 : ℝ) * (w : ℂ).re ≤ 3 / 4 := fun w ↦ by
    rcases abs_le.mp (by simpa using Complex.abs_re_le_norm (w : ℂ)) with ⟨h1, h2⟩
    constructor <;> linarith
  have hinj : Injective flatTorusTwoShortEmbedding := fun p q hpq ↦ by
    have h0 := congrArg (fun x : E₃ ↦ x 0) hpq
    have h1 := congrArg (fun x : E₃ ↦ x 1) hpq
    have h2 := congrArg (fun x : E₃ ↦ x 2) hpq
    simp only [flatTorusTwoShortEmbedding_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    let rp : ℝ := (1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.2 : ℂ).re
    let rq : ℝ := (1 / 2 : ℝ) + (1 / 4 : ℝ) * (q.2 : ℂ).re
    have hrp : 0 < rp := by dsimp [rp]; linarith [(hr_bounds p.2).1]
    have hrq : 0 < rq := by dsimp [rq]; linarith [(hr_bounds q.2).1]
    have hr_sq : rp ^ 2 = rq ^ 2 := by
      have hp1 : (rp * (p.1 : ℂ).re) ^ 2 + (rp * (p.1 : ℂ).im) ^ 2 = rp ^ 2 := by
        linear_combination rp ^ 2 * hunit p.1
      have hq1 : (rq * (q.1 : ℂ).re) ^ 2 + (rq * (q.1 : ℂ).im) ^ 2 = rq ^ 2 := by
        linear_combination rq ^ 2 * hunit q.1
      rw [← hp1, h0, h1, hq1]
    have hr_eq : rp = rq := by nlinarith
    exact Prod.ext (Subtype.ext (Complex.ext (mul_left_cancel₀ hrp.ne' (by rw [h0, hr_eq]))
        (mul_left_cancel₀ hrp.ne' (by rw [h1, hr_eq]))))
      (Subtype.ext (Complex.ext (by dsimp [rp, rq] at hr_eq; linarith) (by linarith)))
  have hnorm_v : ∀ (p : Circle × Circle) (v : TangentSpace I₂ p),
      ‖v‖ ^ 2 = ‖(e p v).1‖ ^ 2 + ‖(e p v).2‖ ^ 2 := fun p v ↦ by
    rw [← real_inner_self_eq_norm_sq, TauCeti.Manifold.inner_tangentSpace_prod,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have himm : Manifold.IsImmersion I₂ 𝓘(ℝ, E₃) ∞ flatTorusTwoShortEmbedding :=
    hcmd.isImmersion_of_injective_mfderiv (by simp) fun p v w hvw ↦ by
      have h0 : ‖mfderiv I₂ 𝓘(ℝ, E₃) flatTorusTwoShortEmbedding p (v - w)‖ ^ 2 = 0 := by
        rw [map_sub, hvw, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [hnorm_sq p (v - w)] at h0
      have hr1 : (1 / 16 : ℝ) ≤ ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.2 : ℂ).re) ^ 2 := by
        nlinarith [(hr_bounds p.2).1]
      exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        nlinarith [hnorm_v p (v - w), sq_nonneg ‖(e p (v - w)).1‖, sq_nonneg ‖(e p (v - w)).2‖]
  refine isStrictlyShortEmbedding_iff.mpr
    ⟨himm.isSmoothEmbedding_of_isProperMap hinj hcmd.continuous.isProperMap, fun p v hv ↦ ?_⟩
  have hlt_sq : ‖mfderiv I₂ 𝓘(ℝ, E₃) flatTorusTwoShortEmbedding p v‖ ^ 2 < ‖v‖ ^ 2 := by
    rw [hnorm_sq p v, hnorm_v p v]
    have hr2 : ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.2 : ℂ).re) ^ 2 ≤ 9 / 16 := by
      nlinarith [(hr_bounds p.2).1, (hr_bounds p.2).2]
    nlinarith [hnorm_v p v, sq_pos_of_pos (norm_pos_iff.mpr hv),
      sq_nonneg ‖(e p v).1‖, sq_nonneg ‖(e p v).2‖]
  nlinarith [norm_nonneg (mfderiv I₂ 𝓘(ℝ, E₃) flatTorusTwoShortEmbedding p v), norm_nonneg v]

end CircleAndTorus

/-! ### 2. Pseudosphere horoball witness -/

namespace UpperHalfSpace

/-- **Base-case witness 5 (completeness sharpness for Hilbert's theorem).** The open horoball
`{(x, y) ∈ ℍ² | y > 1}` in the upper half-plane model of the hyperbolic plane. -/
def horoballGtOne : TopologicalSpace.Opens (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :=
  ⟨{p | 1 < height p}, isOpen_lt continuous_const <| by
    rw [show (height (E := EuclideanSpace ℝ (Fin 1))) = fun p ↦ (coe p).snd from
      funext fun p ↦ (snd_coe p).symm]
    exact (WithLp.continuous_snd 2 _ ℝ).comp contMDiff_coe.continuous⟩

/-- Membership characterization for the open horoball `{y > 1}` in the upper half-plane. -/
@[simp]
theorem mem_horoballGtOne (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :
    p ∈ horoballGtOne ↔ 1 < height p := by rfl

/-- Nonemptiness witness for the open horoball `{y > 1}` in the upper half-plane, via `(0, 2)`. -/
instance instNonemptyHoroballGtOne : Nonempty horoballGtOne :=
  ⟨⟨mk (WithLp.toLp 2 (0, 2)) (by norm_num), by change (1 : ℝ) < height _; simp⟩⟩

/-- The classical tractricoid / pseudosphere isometric immersion `{y > 1} ⊂ ℍ² → ℝ³`. -/
def pseudosphereMap (p : horoballGtOne) : EuclideanSpace ℝ (Fin 3) :=
  let x : ℝ := (p.val : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).fst 0
  let y : ℝ := height p.val
  WithLp.toLp 2 ![Real.cos x / y, Real.sin x / y,
    Real.log (y + Real.sqrt (y ^ 2 - 1)) - Real.sqrt (y ^ 2 - 1) / y]

/-- Definitional formula for the pseudosphere immersion `{y > 1} ⊂ ℍ² → ℝ³`. -/
theorem pseudosphereMap_def (p : horoballGtOne) : pseudosphereMap p =
    let x : ℝ := (p.val : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).fst 0
    let y : ℝ := height p.val
    WithLp.toLp 2 ![Real.cos x / y, Real.sin x / y,
      Real.log (y + Real.sqrt (y ^ 2 - 1)) - Real.sqrt (y ^ 2 - 1) / y] := by rfl

/-- Coordinate evaluation of the pseudosphere immersion `{y > 1} ⊂ ℍ² → ℝ³`. -/
@[simp, grind =]
theorem pseudosphereMap_apply (p : horoballGtOne) (i : Fin 3) :
    pseudosphereMap p i =
      let x : ℝ := (p.val : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).fst 0
      let y : ℝ := height p.val
      ![Real.cos x / y, Real.sin x / y,
        Real.log (y + Real.sqrt (y ^ 2 - 1)) - Real.sqrt (y ^ 2 - 1) / y] i := by rfl

private lemma hasDerivAt_tractricoid_z {y : ℝ} (hy1 : 1 < y) :
    HasDerivAt (fun t : ℝ ↦ Real.log (t + Real.sqrt (t ^ 2 - 1)) - Real.sqrt (t ^ 2 - 1) / t)
      (Real.sqrt (y ^ 2 - 1) / y ^ 2) y := by
  set s : ℝ := Real.sqrt (y ^ 2 - 1)
  have hy_pos : 0 < y := by linarith
  have hy_sq : 0 < y ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_sq
  have hs_sq : s ^ 2 = y ^ 2 - 1 := Real.sq_sqrt hy_sq.le
  have hlog_pos : 0 < y + s := by linarith
  have hsr : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1)) (y / s) y := by
    have h1 := ((by simpa using (hasDerivAt_pow 2 y).sub_const (1 : ℝ)) :
      HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * y) y).sqrt hy_sq.ne'
    rwa [show Real.sqrt (y ^ 2 - 1) = s from rfl,
      show 2 * y / (2 * s) = y / s by field_simp [hs_pos.ne']] at h1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t + Real.sqrt (t ^ 2 - 1))) (1 / s) y := by
    have h1 := ((hasDerivAt_id' y).fun_add hsr).log (by simpa [s] using hlog_pos.ne')
    rwa [show Real.sqrt (y ^ 2 - 1) = s from rfl,
      show (1 + y / s) / (y + s) = 1 / s by field_simp [hs_pos.ne', hlog_pos.ne']; ring] at h1
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1) / t) (1 / (s * y ^ 2)) y := by
    have h1 := hsr.fun_div (hasDerivAt_id' y) hy_pos.ne'
    rwa [show Real.sqrt (y ^ 2 - 1) = s from rfl, show (y / s * y - s * 1) / y ^ 2 =
      1 / (s * y ^ 2) by field_simp [hs_pos.ne', hy_pos.ne']; nlinarith [hs_sq]] at h1
  have hsub := hlog.fun_sub hdiv
  rwa [show 1 / s - 1 / (s * y ^ 2) = s / y ^ 2 by
    field_simp [hs_pos.ne', hy_pos.ne']; nlinarith [hs_sq]] at hsub

/-- `pseudosphereMap` is a `C^∞` isometric immersion of `{y > 1} ⊂ ℍ²` into `ℝ³`. -/
theorem isIsometricImmersion_pseudosphereMap :
    IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ pseudosphereMap := by
  let HP := WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)
  let dxL : HP →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)
  let dyL : HP →L[ℝ] ℝ := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
  let Ψ : HP → EuclideanSpace ℝ (Fin 3) := fun q ↦
    WithLp.toLp 2 ![Real.cos (dxL q) / dyL q, Real.sin (dxL q) / dyL q,
      Real.log (dyL q + Real.sqrt (dyL q ^ 2 - 1)) - Real.sqrt (dyL q ^ 2 - 1) / dyL q]
  let incl : horoballGtOne → HP := fun p ↦ (p.val : _)
  let f3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hcomp : pseudosphereMap = Ψ ∘ incl := funext fun p ↦ by
    dsimp only [pseudosphereMap, Function.comp_apply, Ψ]
    rw [show dxL (incl p) = (p.val : HP).fst 0 from rfl, show dyL (incl p) = height p.val from
      snd_coe p.val]
  have hincl_cmd : ContMDiff 𝓘(ℝ, HP) 𝓘(ℝ, HP) ∞ incl :=
    (UpperHalfSpace.contMDiff_coe.of_le le_top).comp contMDiff_subtypeVal
  have hΨ_fd : ∀ p : horoballGtOne,
      let x := dxL (incl p)
      let y := UpperHalfSpace.height p.val
      let s := Real.sqrt (y ^ 2 - 1)
      HasFDerivAt Ψ (f3.toContinuousLinearMap.comp <| ContinuousLinearMap.pi fun i ↦ match i with
        | ⟨0, _⟩ => (-(Real.sin x / y)) • dxL + (-(Real.cos x / y ^ 2)) • dyL
        | ⟨1, _⟩ => (Real.cos x / y) • dxL + (-(Real.sin x / y ^ 2)) • dyL
        | ⟨2, _⟩ => (s / y ^ 2) • dyL) (incl p) := fun p ↦ by
    set x := dxL (incl p)
    set y := UpperHalfSpace.height p.val
    have hdy : dyL (incl p) = y := UpperHalfSpace.snd_coe p.val
    have hy1 : 1 < y := p.property
    have hy_pos : 0 < y := by linarith
    have hcos := HasDerivAt.comp_hasFDerivAt (incl p) (Real.hasDerivAt_cos x) dxL.hasFDerivAt
    have hsin := HasDerivAt.comp_hasFDerivAt (incl p) (Real.hasDerivAt_sin x) dxL.hasFDerivAt
    have hinv : HasFDerivAt (fun q ↦ (dyL q)⁻¹) ((-(y ^ 2)⁻¹) • dyL) (incl p) := by
      have h1 := HasDerivAt.comp_hasFDerivAt (incl p)
        (hasDerivAt_inv (by rw [hdy]; exact hy_pos.ne')) dyL.hasFDerivAt
      rwa [hdy] at h1
    refine f3.hasFDerivAt.comp _ (hasFDerivAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · dsimp only [Matrix.cons_val_zero]
      convert hcos.fun_mul hinv using 1
      · funext q; exact div_eq_mul_inv _ _
      · ext v
        simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul, hdy]
        field_simp [hy_pos.ne']
        ring
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      convert hsin.fun_mul hinv using 1
      · funext q; exact div_eq_mul_inv _ _
      · ext v
        simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul, hdy]
        field_simp [hy_pos.ne']
        ring
    · exact HasDerivAt.comp_hasFDerivAt (incl p)
        (by rw [hdy]; exact hasDerivAt_tractricoid_z hy1) dyL.hasFDerivAt
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨by
    rw [hcomp]
    intro p
    refine ContDiffAt.contMDiffAt ?_ |>.comp p (hincl_cmd p)
    set y := UpperHalfSpace.height p.val
    have hdy : dyL (incl p) = y := UpperHalfSpace.snd_coe p.val
    have hy1 : 1 < y := p.property
    have hy_pos : 0 < y := by linarith
    have hy_sq : 0 < y ^ 2 - 1 := by nlinarith
    have hlog_pos : 0 < y + Real.sqrt (y ^ 2 - 1) := by positivity
    have hfst : ContDiffAt ℝ ∞ dxL (incl p) := dxL.contDiff.contDiffAt
    have hsnd : ContDiffAt ℝ ∞ dyL (incl p) := dyL.contDiff.contDiffAt
    have hsqrt : ContDiffAt ℝ ∞ (fun q ↦ Real.sqrt (dyL q ^ 2 - 1)) (incl p) :=
      ContDiffAt.sqrt ((hsnd.pow 2).sub contDiffAt_const) (by rw [hdy]; exact hy_sq.ne')
    refine f3.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (Real.contDiff_cos.contDiffAt.comp _ hfst).div hsnd (by rw [hdy]; exact hy_pos.ne')
    · exact (Real.contDiff_sin.contDiffAt.comp _ hfst).div hsnd (by rw [hdy]; exact hy_pos.ne')
    · exact ((hsnd.add hsqrt).log (by rw [hdy]; exact hlog_pos.ne')).sub
        (hsqrt.div hsnd (by rw [hdy]; exact hy_pos.ne')),
    fun p v w ↦ ?_⟩
  set x := dxL (incl p)
  set y := UpperHalfSpace.height p.val
  set s := Real.sqrt (y ^ 2 - 1)
  have hy1 : 1 < y := p.property
  have hy_pos : 0 < y := by linarith
  have hs_sq : s ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hmv (u) : mvfderiv 𝓘(ℝ, HP) pseudosphereMap p u =
      fderiv ℝ Ψ (incl p) (tangentSpaceCastModel 𝓘(ℝ, HP) p.val
        (TauCeti.Manifold.tangentSpaceOpenEquiv p u)) := by
    rw [hcomp, mvfderiv_comp_hasFDerivAt (hΨ_fd p).differentiableAt.hasFDerivAt
      (hincl_cmd.mdifferentiableAt (by simp)) u,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      show incl = UpperHalfSpace.coe ∘ (Subtype.val : horoballGtOne → UpperHalfSpace _) from rfl,
      mfderiv_comp_apply p (UpperHalfSpace.contMDiff_coe.mdifferentiableAt (by simp))
        ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)),
      TauCeti.Manifold.mfderiv_subtype_val,
      show (UpperHalfSpace.coe (E := EuclideanSpace ℝ (Fin 1))) = extChartAt 𝓘(ℝ, HP) p.val from
        funext fun q ↦ (UpperHalfSpace.chartAt_apply p.val q).symm,
      TauCeti.mfderiv_extChartAt_eq_id p.val]
    rfl
  rw [inner_mfderiv_eq_inner_mvfderiv, hmv v, hmv w, (hΨ_fd p).fderiv,
    TauCeti.Manifold.inner_tangentSpace_open]
  change _ = inner ℝ (TauCeti.Manifold.tangentSpaceOpenEquiv p v)
    (TauCeti.Manifold.tangentSpaceOpenEquiv p w)
  rw [UpperHalfSpace.inner_def]
  set v' := tangentSpaceCastModel 𝓘(ℝ, HP) p.val (TauCeti.Manifold.tangentSpaceOpenEquiv p v)
  set w' := tangentSpaceCastModel 𝓘(ℝ, HP) p.val (TauCeti.Manifold.tangentSpaceOpenEquiv p w)
  have hinnerP : inner ℝ v' w' = dxL v' * dxL w' + dyL v' * dyL w' := by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_one]
    change w'.fst 0 * v'.fst 0 + w'.snd * v'.snd = v'.fst 0 * w'.fst 0 + v'.snd * w'.snd
    ring
  rw [hinnerP, PiLp.inner_apply, Fin.sum_univ_three]
  change (-(Real.sin x / y) * dxL w' + -(Real.cos x / y ^ 2) * dyL w') *
      (-(Real.sin x / y) * dxL v' + -(Real.cos x / y ^ 2) * dyL v') +
    (Real.cos x / y * dxL w' + -(Real.sin x / y ^ 2) * dyL w') *
      (Real.cos x / y * dxL v' + -(Real.sin x / y ^ 2) * dyL v') +
    (s / y ^ 2 * dyL w') * (s / y ^ 2 * dyL v') = (dxL v' * dxL w' + dyL v' * dyL w') / y ^ 2
  field_simp [hy_pos.ne']
  linear_combination (y ^ 2 * dxL v' * dxL w' + dyL v' * dyL w') * Real.sin_sq_add_cos_sq x +
    (dyL v' * dyL w') * hs_sq

end UpperHalfSpace

end TauCeti

end
