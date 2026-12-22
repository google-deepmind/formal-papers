module

public import PaperLib.Geometry.Complex.CRManifold.KoranyiCalculus
public import PaperLib.Geometry.Complex.CRManifold.LegendrianArcLength
public import PaperLib.Geometry.Complex.CRManifold.StrictPseudoconvexity

import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Contact Structure of the Heisenberg Group and Spherical CR Manifolds

Heisenberg contact-CR geometry (`CRHeisenberg.standardContactForm`,
`CRHeisenberg.standardCRGenerator`, `CRHeisenberg.standardCRStructure`), open-set equivalences
between intrinsic manifold CR functions, CR maps, and Legendrian curves and their analytic
Heisenberg counterparts, and `C^k` spherical CR atlases `CRManifold.SphericalCRAtlas` on real
3-manifolds inducing a unique strictly pseudoconvex `C^{k'}` CR structure (`1 ≤ k'`, `k' + 1 ≤ k`).

## Main declarations

- `CRHeisenberg.tangentEquivEuclid`, `CRHeisenberg.standardContactForm`,
  `CRHeisenberg.isContactForm_standardContactForm`, `CRHeisenberg.standardCRGenerator`,
  `CRHeisenberg.standardCRStructure`, `CRHeisenberg.isStrictlyPseudoconvex_standardCRStructure`.
- `CRHeisenberg.isCRFunctionOn_standardCRStructure_iff`,
  `CRHeisenberg.isCRMapOn_standardCRStructure_iff`,
  `CRHeisenberg.isLegendrianCurveOn_standardCRStructure_iff`.
- `CRManifold.SphericalCRAtlas`, `CRManifold.SphericalCRAtlas.inducedCRStructure`,
  `CRManifold.SphericalCRAtlas.existsUnique_crStructure`,
  `CRManifold.SphericalCRAtlas.isStrictlyPseudoconvex_inducedCRStructure`,
  `CRHeisenberg.sphericalCRAtlas`, `CRHeisenberg.sphericalCRAtlasOfOpenCover`.

## References

* Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the Heisenberg
  group*, arXiv:2012.02694 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold TensorProduct Topology

namespace CRHeisenberg
/-! ### 1. Standard contact form and strictly pseudoconvex CR structure on `CRHeisenberg 1` -/
section StandardContactCR
local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)

/-- Continuous linear equivalence identifying `TangentSpace (𝓡 3) p` with `ℝ³`. -/
def tangentEquivEuclid (p : CRHeisenberg 1) : TangentSpace (𝓡 3) p ≃L[ℝ] Euclid3 :=
  ContinuousLinearEquiv.refl ℝ Euclid3

/-- Manifold vector derivative of `euclidCoords 1` equals `tangentEquivEuclid p`. -/
theorem mvfderiv_euclidCoords_one (p : CRHeisenberg 1) (v : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) (euclidCoords 1) p v = tangentEquivEuclid p v :=
  mvfderiv_apply_of_eventuallyEq_extChartAt (Eventually.of_forall fun _ ↦ by simp [extChartAt]) v

private lemma mvfderiv_eq_fderiv_euclidCoords {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : CRHeisenberg 1 → F} {p : CRHeisenberg 1} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) f p)
    (v : TangentSpace (𝓡 3) p) : mvfderiv (𝓡 3) f p v =
      fderiv ℝ (f ∘ (euclidCoords 1).symm) (euclidCoords 1 p) (tangentEquivEuclid p v) := by
  conv_lhs => rw [show f = (f ∘ (euclidCoords 1).symm) ∘ euclidCoords 1 from
    funext fun q ↦ congrArg f ((euclidCoords 1).symm_apply_apply q).symm]
  rw [mvfderiv_comp_apply_of_differentiableAt
    ((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hf)
    ((contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero p) v, mvfderiv_euclidCoords_one]

private def contactModelFun (v : Euclid3) : ℝ × ℝ × ℝ := (-4 * v 0, v 1, v 2 - 2 * v 0 * v 1)

private def contactModelDiffeomorph : CRHeisenberg 1 ≃ₘ⟮𝓡 3, 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) := by
  let pr := fun i : Fin 3 ↦ (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ)
  let invF (u : ℝ × ℝ × ℝ) : Euclid3 := (-u.1 / 4) • EuclideanSpace.single 0 (1 : ℝ) +
    u.2.1 • EuclideanSpace.single 1 (1 : ℝ) + (u.2.2 - u.1 * u.2.1 / 2) • EuclideanSpace.single 2 1
  have hi (u : ℝ × ℝ × ℝ) :
      invF u 0 = -u.1 / 4 ∧ invF u 1 = u.2.1 ∧ invF u 2 = u.2.2 - u.1 * u.2.1 / 2 :=
    ⟨by simp [invF], by simp [invF], by simp [invF]⟩
  have hc1 : ContDiff ℝ ∞ contactModelFun := (contDiff_const.mul (pr 0).contDiff).prodMk <|
    (pr 1).contDiff.prodMk ((pr 2).contDiff.sub ((contDiff_const.mul (pr 0).contDiff).mul
      (pr 1).contDiff))
  have hc2 : ContDiff ℝ ∞ invF := (((contDiff_fst.neg.div_const 4).smul contDiff_const).add
    ((contDiff_fst.comp contDiff_snd).smul contDiff_const)).add (((contDiff_snd.comp
      contDiff_snd).sub ((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).div_const 2)).smul
      contDiff_const)
  refine ⟨⟨fun p ↦ contactModelFun (euclidCoords 1 p), fun u ↦ (euclidCoords 1).symm (invF u),
    fun p ↦ ?_, fun ⟨a, b, c⟩ ↦ ?_⟩, hc1.contMDiff.comp (contMDiff_euclidCoords 1 ∞),
    (contMDiff_euclidCoords_symm 1 ∞).comp hc2.contMDiff⟩
  · convert (euclidCoords 1).symm_apply_apply p using 2
    rcases hi (contactModelFun (euclidCoords 1 p)) with ⟨h0, h1, h2⟩
    ext i; fin_cases i
    · rw [Fin.zero_eta, h0]; dsimp [contactModelFun]; ring
    · rw [Fin.mk_one, h1]; rfl
    · change (invF (contactModelFun (euclidCoords 1 p))) 2 = _; rw [h2]; dsimp [contactModelFun]
      ring
  · dsimp only; rw [(euclidCoords 1).apply_symm_apply]
    rcases hi (a, b, c) with ⟨h0, h1, h2⟩
    rw [Prod.mk.injEq, Prod.mk.injEq]; dsimp [contactModelFun]; rw [h0, h1, h2]
    exact ⟨by ring, rfl, by ring⟩

private lemma mfderiv_contactModelDiffeomorph_apply (p : CRHeisenberg 1)
    (v : TangentSpace (𝓡 3) p) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) contactModelDiffeomorph p v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (contactModelDiffeomorph p)).symm
        (-4 * tangentEquivEuclid p v 0, tangentEquivEuclid p v 1, tangentEquivEuclid p v 2 -
          2 * p.zCoord.im * tangentEquivEuclid p v 0 -
          2 * p.zCoord.re * tangentEquivEuclid p v 1) := by
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (contactModelDiffeomorph p)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mvfderiv_eq_fderiv_euclidCoords (contactModelDiffeomorph.mdifferentiable (by simp) p) v,
    show (contactModelDiffeomorph : CRHeisenberg 1 → ℝ × ℝ × ℝ) ∘ (euclidCoords 1).symm =
      contactModelFun from funext fun u ↦
        congrArg contactModelFun ((euclidCoords 1).apply_symm_apply u)]
  let pr := fun i : Fin 3 ↦ (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ); let u := euclidCoords 1 p
  have h0 : HasFDerivAt (fun w : Euclid3 ↦ -4 * w 0) ((-4 : ℝ) • pr 0) u := by
    simpa [pr] using (pr 0).hasFDerivAt.const_mul (-4 : ℝ)
  have ha : HasFDerivAt (fun w : Euclid3 ↦ 2 * w 0) ((2 : ℝ) • pr 0) u := by
    simpa [pr] using (pr 0).hasFDerivAt.const_mul (2 : ℝ)
  have hd := h0.prodMk ((pr 1).hasFDerivAt.prodMk
    (((pr 2).hasFDerivAt (x := u)).sub (ha.mul (pr 1).hasFDerivAt)))
  have hfun : (fun x : Euclid3 ↦ (-4 * x 0, pr 1 x,
      (⇑(pr 2) - (fun w : Euclid3 ↦ 2 * w 0) * ⇑(pr 1)) x)) = contactModelFun := by
    funext x; simp [contactModelFun, pr]
  have hval (w : Euclid3) : (((-4 : ℝ) • pr 0).prod ((pr 1).prod
      (pr 2 - ((2 * u 0) • pr 1 + pr 1 u • (2 : ℝ) • pr 0)))) w =
      (-4 * w 0, w 1, w 2 - (2 * u 0 * w 1 + u 1 * (2 * w 0))) := by simp [pr, smul_eq_mul]
  change (fderiv ℝ contactModelFun u) (tangentEquivEuclid p v) = _
  rw [← hfun, hd.fderiv, hval, Prod.mk.injEq, Prod.mk.injEq]
  have hu : u 0 = p.zCoord.re ∧ u 1 = p.zCoord.im := ⟨by simp [u], by simp [u]⟩
  rw [hu.1, hu.2]; exact ⟨rfl, rfl, by ring⟩

/-- Left-invariant horizontal tangent vector `X(p) = ∂_x|_p + 2 y ∂_t|_p` on `CRHeisenberg 1`. -/
def leftXTangent (p : CRHeisenberg 1) : TangentSpace (𝓡 3) p := (tangentEquivEuclid p).symm
  (EuclideanSpace.single 0 (1 : ℝ) + (2 * p.zCoord.im) • EuclideanSpace.single 2 (1 : ℝ))

@[simp] theorem tangentEquivEuclid_leftXTangent (p : CRHeisenberg 1) :
    tangentEquivEuclid p (leftXTangent p) =
      EuclideanSpace.single 0 (1 : ℝ) + (2 * p.zCoord.im) • EuclideanSpace.single 2 (1 : ℝ) :=
  (tangentEquivEuclid p).apply_symm_apply _

/-- Left-invariant horizontal tangent vector `Y(p) = ∂_y|_p - 2 x ∂_t|_p` on `CRHeisenberg 1`. -/
def leftYTangent (p : CRHeisenberg 1) : TangentSpace (𝓡 3) p := (tangentEquivEuclid p).symm
  (EuclideanSpace.single 1 (1 : ℝ) - (2 * p.zCoord.re) • EuclideanSpace.single 2 (1 : ℝ))

@[simp] theorem tangentEquivEuclid_leftYTangent (p : CRHeisenberg 1) :
    tangentEquivEuclid p (leftYTangent p) =
      EuclideanSpace.single 1 (1 : ℝ) - (2 * p.zCoord.re) • EuclideanSpace.single 2 (1 : ℝ) :=
  (tangentEquivEuclid p).apply_symm_apply _

/-- Bi-invariant vertical Reeb tangent vector `T(p) = ∂_t|_p` on `CRHeisenberg 1`. -/
def vertTTangent (p : CRHeisenberg 1) : TangentSpace (𝓡 3) p :=
  (tangentEquivEuclid p).symm (EuclideanSpace.single 2 (1 : ℝ))

@[simp] theorem tangentEquivEuclid_vertTTangent (p : CRHeisenberg 1) :
    tangentEquivEuclid p (vertTTangent p) = EuclideanSpace.single 2 (1 : ℝ) :=
  (tangentEquivEuclid p).apply_symm_apply _

/-- The **standard contact `1`-form** `ω_ℍ = dt + 2(x dy - y dx)` on `CRHeisenberg 1`. -/
def standardContactForm : SmoothForm (𝓡 3) (CRHeisenberg 1) ℝ 1 :=
  SmoothForm.mpullback contactModelDiffeomorph contactModelDiffeomorph.contMDiff
    TauCeti.standardContactForm

/-- Coordinate evaluation of `CRHeisenberg.standardContactForm` at `p = (x + i y, t)`. -/
@[simp] theorem standardContactForm_apply (p : CRHeisenberg 1) (v : TangentSpace (𝓡 3) p) :
    standardContactForm.val p ![v] = tangentEquivEuclid p v 2 +
      2 * (p.zCoord.re * tangentEquivEuclid p v 1 - p.zCoord.im * tangentEquivEuclid p v 0) := by
  rw [standardContactForm, SmoothForm.coe_mpullback, TauCeti.mpullback_apply,
    show (fun i : Fin 1 ↦ mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) contactModelDiffeomorph p (![v] i)) =
      ![mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) contactModelDiffeomorph p v] by ext i; fin_cases i; rfl,
    TauCeti.standardContactForm_apply, mfderiv_contactModelDiffeomorph_apply,
    NormedSpace.fromTangentSpace_symm_apply]
  change _ - (contactModelFun (euclidCoords 1 p)).1 * _ = _
  simp only [contactModelFun, euclidCoords_apply, coords_one_zero]; ring

/-- `CRHeisenberg.standardContactForm` annihilates `leftXTangent p`. -/
theorem standardContactForm_leftXTangent (p : CRHeisenberg 1) :
    standardContactForm.val p ![leftXTangent p] = 0 := by simp

/-- `CRHeisenberg.standardContactForm` annihilates `leftYTangent p`. -/
theorem standardContactForm_leftYTangent (p : CRHeisenberg 1) :
    standardContactForm.val p ![leftYTangent p] = 0 := by simp

/-- `CRHeisenberg.standardContactForm` evaluates to `1` on the Reeb vector `vertTTangent p`. -/
theorem standardContactForm_vertTTangent (p : CRHeisenberg 1) :
    standardContactForm.val p ![vertTTangent p] = 1 := by simp

/-- Exterior derivative of `CRHeisenberg.standardContactForm`: `dω_ℍ = 4 dx ∧ dy`. -/
theorem mextDeriv_standardContactForm_apply (p : CRHeisenberg 1) (v w : TangentSpace (𝓡 3) p) :
    mextDeriv standardContactForm.val p ![v, w] = 4 * (tangentEquivEuclid p v 0 *
      tangentEquivEuclid p w 1 - tangentEquivEuclid p w 0 * tangentEquivEuclid p v 1) := by
  rw [standardContactForm, ← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.coe_mpullback, TauCeti.mpullback_apply, mextDerivₗ_apply,
    show (fun i : Fin 2 ↦ mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) contactModelDiffeomorph p (![v, w] i)) =
      ![mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) contactModelDiffeomorph p v,
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) contactModelDiffeomorph p w] by ext i; fin_cases i <;> rfl,
    TauCeti.mextDeriv_standardContactForm_apply, mfderiv_contactModelDiffeomorph_apply,
    mfderiv_contactModelDiffeomorph_apply, NormedSpace.fromTangentSpace_symm_apply,
    NormedSpace.fromTangentSpace_symm_apply]; ring

/-- Evaluation `dω_ℍ(X(p), Y(p)) = 4` on the horizontal frame. -/
@[simp] theorem mextDeriv_standardContactForm_leftXTangent_leftYTangent (p : CRHeisenberg 1) :
    mextDeriv standardContactForm.val p ![leftXTangent p, leftYTangent p] = 4 := by
  rw [mextDeriv_standardContactForm_apply]; simp

/-- The standard one-form `ω_ℍ = dt + 2(x dy - y dx)` on `CRHeisenberg 1` is a contact form. -/
theorem isContactForm_standardContactForm : standardContactForm.IsContactForm :=
  (contactModelDiffeomorph.isContactForm_mpullback_iff TauCeti.standardContactForm).mpr
    TauCeti.isContactForm_standardContactForm

/-- Nonvanishing contact volume `ω_ℍ ∧ (dω_ℍ)¹ ≠ 0` on `CRHeisenberg 1`. -/
theorem wedge_wedgePow_standardContactForm_ne_zero (p : CRHeisenberg 1) :
    (SmoothForm.wedge standardContactForm
      ((mextDerivₗ (𝓡 3) 1 standardContactForm).wedgePow 1)).val p ≠ 0 :=
  (SmoothForm.isContactForm_iff_wedge_wedgePow_apply_ne_zero (by simp)
    standardContactForm).mp isContactForm_standardContactForm p

private lemma contMDiff_of_euclid {V : Π p : CRHeisenberg 1, TangentSpace (𝓡 3) p}
    {W : Euclid3 → Euclid3} (hW : ContDiff ℝ ω W)
    (hV : ∀ p, tangentEquivEuclid p (V p) = W (euclidCoords 1 p)) (k : ℕ∞ω) :
    ContMDiff (𝓡 3) (𝓡 3).tangent k (T% V) := by
  let WT : Π u : Euclid3, TangentSpace (𝓡 3) u := W
  have hinv (p : CRHeisenberg 1) : (mfderiv (𝓡 3) (𝓡 3) (euclidCoords 1) p).IsInvertible := by
    rw [show (euclidCoords 1 : CRHeisenberg 1 → Euclid3) = extChartAt (𝓡 3) p from
      funext fun _ ↦ by simp [extChartAt]]
    exact isInvertible_mfderiv_extChartAt (mem_extChartAt_source p)
  let VP := VectorField.mpullback (𝓡 3) (𝓡 3) (euclidCoords 1) WT
  have heq (p : CRHeisenberg 1) : V p = VP p := by
    have hmfd : mfderiv (𝓡 3) (𝓡 3) (euclidCoords 1) p (V p) = WT (euclidCoords 1 p) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (euclidCoords 1 p)).injective <| by
        rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mvfderiv_euclidCoords_one, hV]
        exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (euclidCoords 1 p) _).symm
    rw [show VP p = _ from VectorField.mpullback_apply, ← hmfd, (hinv p).inverse_apply_self]
  rw [show (T% V) = (T% VP) from funext fun p ↦ congrArg (TotalSpace.mk' Euclid3 p) (heq p)]
  exact ((contMDiff_vectorSpace_iff_contDiff.mpr hW).mpullback_vectorField
    (contMDiff_euclidCoords 1 ω) hinv (by simp)).of_le le_top

/-- The global real-analytic `(1, 0)` generator `Z(p) = (1/2)(1 ⊗ X(p) - i ⊗ Y(p))`. -/
def standardCRGenerator (p : CRHeisenberg 1) : ℂ ⊗[ℝ] TangentSpace (𝓡 3) p :=
  (2⁻¹ : ℝ) • ((1 : ℂ) ⊗ₜ[ℝ] leftXTangent p - Complex.I ⊗ₜ[ℝ] leftYTangent p)

/-- Definitional formula for `CRHeisenberg.standardCRGenerator`. -/
theorem standardCRGenerator_def (p : CRHeisenberg 1) : standardCRGenerator p =
    (2⁻¹ : ℝ) • ((1 : ℂ) ⊗ₜ[ℝ] leftXTangent p - Complex.I ⊗ₜ[ℝ] leftYTangent p) := (rfl)

@[simp] theorem realPart_standardCRGenerator (p : CRHeisenberg 1) :
    realPart (TangentSpace (𝓡 3) p) (standardCRGenerator p) = (2⁻¹ : ℝ) • leftXTangent p := by
  simp [standardCRGenerator_def]

@[simp] theorem imaginaryPart_standardCRGenerator (p : CRHeisenberg 1) :
    imaginaryPart (TangentSpace (𝓡 3) p) (standardCRGenerator p) = -(2⁻¹ : ℝ) • leftYTangent p := by
  simp [standardCRGenerator_def]

/-- The `(1, 0)` generator `standardCRGenerator p` vanishes nowhere on `CRHeisenberg 1`. -/
theorem standardCRGenerator_ne_zero (p : CRHeisenberg 1) : standardCRGenerator p ≠ 0 := fun h ↦ by
  have h0 : tangentEquivEuclid p (realPart (TangentSpace (𝓡 3) p) (standardCRGenerator p)) 0 =
      (2⁻¹ : ℝ) := by simp
  rw [h, map_zero, map_zero] at h0; norm_num at h0

/-- Pointwise CR transversality `ℂ Z(p) ∩ ℂ Z̄(p) = {0}` on `CRHeisenberg 1`. -/
theorem disjoint_span_standardCRGenerator (p : CRHeisenberg 1) :
    Disjoint (Submodule.span ℂ {standardCRGenerator p})
      (CRManifold.conjSubmodule (Submodule.span ℂ {standardCRGenerator p})) := by
  rw [Submodule.disjoint_def]; intro u hu hconj; rw [Submodule.mem_span_singleton] at hu
  rw [CRManifold.mem_conjSubmodule_iff, Submodule.mem_span_singleton] at hconj
  obtain ⟨c, rfl⟩ := hu; obtain ⟨d, hd⟩ := hconj
  have hre0 : ∀ z : ℂ,
      tangentEquivEuclid p (realPart (TangentSpace (𝓡 3) p) (z • standardCRGenerator p)) 0 =
        z.re * 2⁻¹ := fun _ ↦ by simp [smul_eq_mul]
  have hre1 : ∀ z : ℂ,
      tangentEquivEuclid p (realPart (TangentSpace (𝓡 3) p) (z • standardCRGenerator p)) 1 =
        -(z.im * -2⁻¹) := fun _ ↦ by simp [smul_eq_mul]
  have him0 : ∀ z : ℂ,
      tangentEquivEuclid p (imaginaryPart (TangentSpace (𝓡 3) p) (z • standardCRGenerator p)) 0 =
        z.im * 2⁻¹ := fun _ ↦ by simp [smul_eq_mul]
  have him1 : ∀ z : ℂ,
      tangentEquivEuclid p (imaginaryPart (TangentSpace (𝓡 3) p) (z • standardCRGenerator p)) 1 =
        z.re * -2⁻¹ := fun _ ↦ by simp [smul_eq_mul]
  have h1 := congrArg (fun w ↦ tangentEquivEuclid p (realPart (TangentSpace (𝓡 3) p) w) 0) hd
  have h2 := congrArg (fun w ↦ tangentEquivEuclid p (realPart (TangentSpace (𝓡 3) p) w) 1) hd
  have h3 := congrArg (fun w ↦ tangentEquivEuclid p (imaginaryPart (TangentSpace (𝓡 3) p) w) 0) hd
  have h4 := congrArg (fun w ↦ tangentEquivEuclid p (imaginaryPart (TangentSpace (𝓡 3) p) w) 1) hd
  dsimp only at h1 h2 h3 h4
  rw [realPart_tmulConj, hre0, hre0] at h1; rw [realPart_tmulConj, hre1, hre1] at h2
  rw [imaginaryPart_tmulConj, map_neg, PiLp.neg_apply, him0, him0] at h3
  rw [imaginaryPart_tmulConj, map_neg, PiLp.neg_apply, him1, him1] at h4
  rw [show c = 0 from Complex.ext (by rw [Complex.zero_re]; linarith)
    (by rw [Complex.zero_im]; linarith), zero_smul]

private lemma contMDiff_realPart_standardCRGenerator (k : ℕ∞ω) : ContMDiff (𝓡 3) (𝓡 3).tangent k
    (T% fun p : CRHeisenberg 1 ↦ realPart (TangentSpace (𝓡 3) p) (standardCRGenerator p)) := by
  let pr1 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact contMDiff_of_euclid (((contDiff_const (c := EuclideanSpace.single 0 (1 : ℝ))).add
    (((contDiff_const (c := (2 : ℝ))).mul pr1.contDiff).smul
      (contDiff_const (c := EuclideanSpace.single 2 (1 : ℝ))))).const_smul (2⁻¹ : ℝ))
    (fun p ↦ by simp [pr1]) k

private lemma contMDiff_imaginaryPart_standardCRGenerator (k : ℕ∞ω) :
    ContMDiff (𝓡 3) (𝓡 3).tangent k (T% fun p : CRHeisenberg 1 ↦
      imaginaryPart (TangentSpace (𝓡 3) p) (standardCRGenerator p)) := by
  let pr0 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact contMDiff_of_euclid (((contDiff_const (c := EuclideanSpace.single 1 (1 : ℝ))).sub
    (((contDiff_const (c := (2 : ℝ))).mul pr0.contDiff).smul
      (contDiff_const (c := EuclideanSpace.single 2 (1 : ℝ))))).const_smul (-(2⁻¹ : ℝ)))
    (fun p ↦ by simp [pr0]) k

/-- The **standard real-analytic (`C^ω`) CR structure** of CR dimension `1` on `CRHeisenberg 1`. -/
def standardCRStructure : CRManifold.CRStructure (𝓡 3) (CRHeisenberg 1) ω 1 :=
  CRManifold.CRStructure.mkOfRankOne (by simp) (fun p ↦ Submodule.span ℂ {standardCRGenerator p})
    (fun p ↦ finrank_span_singleton (standardCRGenerator_ne_zero p))
    disjoint_span_standardCRGenerator
    (fun p ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ p, fun _ q ↦ standardCRGenerator q,
      fun _ ↦ (contMDiff_realPart_standardCRGenerator ω).contMDiffOn,
      fun _ ↦ (contMDiff_imaginaryPart_standardCRGenerator ω).contMDiffOn,
      fun q _ ↦ linearIndependent_unique_iff.mpr (standardCRGenerator_ne_zero q),
      fun _ _ ↦ by rw [Set.range_const]⟩)

@[simp] theorem standardCRStructure_dist (p : CRHeisenberg 1) :
    standardCRStructure.dist p = Submodule.span ℂ {standardCRGenerator p} := by
  unfold standardCRStructure; rw [CRManifold.CRStructure.mkOfRankOne_dist]

@[simp] theorem standardCRStructure_conjDist (p : CRHeisenberg 1) : standardCRStructure.conjDist p =
    Submodule.span ℂ {tmulConj (TangentSpace (𝓡 3) p) (standardCRGenerator p)} := by
  ext w; rw [CRManifold.CRStructure.mem_conjDist_iff, standardCRStructure_dist,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨starRingEnd ℂ c, by
      rw [← map_smulₛₗ (tmulConj (TangentSpace (𝓡 3) p)), hc, tmulConj_tmulConj]⟩,
    fun ⟨c, hc⟩ ↦ ⟨starRingEnd ℂ c, hc ▸ by rw [map_smulₛₗ, tmulConj_tmulConj]⟩⟩

/-- The real distribution of `standardCRStructure` equals `standardContactForm.kerDistribution`. -/
theorem realDistribution_standardCRStructure_eq_kerDistribution :
    standardCRStructure.realDistribution = standardContactForm.kerDistribution := by
  funext p; rw [CRManifold.CRStructure.realDistribution_def, standardCRStructure_dist]
  set P := CRManifold.realDistributionSubmodule (Submodule.span ℂ {standardCRGenerator p})
  have hX : leftXTangent p ∈ P := by
    have h := CRManifold.two_smul_realPart_mem_realDistributionSubmodule
      (Submodule.mem_span_singleton_self (standardCRGenerator p))
    rwa [realPart_standardCRGenerator, smul_smul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul] at h
  have hY : leftYTangent p ∈ P := by
    have h := P.smul_mem (-2 : ℝ) (CRManifold.imaginaryPart_mem_realDistributionSubmodule
      (Submodule.mem_span_singleton_self (standardCRGenerator p)))
    rwa [imaginaryPart_standardCRGenerator, smul_smul, show (-2 : ℝ) * -(2⁻¹ : ℝ) = 1 by norm_num,
      one_smul] at h
  have hle : standardContactForm.kerDistribution p ≤ P := fun v hv ↦ by
    rw [SmoothForm.mem_kerDistribution, standardContactForm_apply] at hv
    let w := tangentEquivEuclid p v 0 • leftXTangent p + tangentEquivEuclid p v 1 • leftYTangent p
    have hw2 : tangentEquivEuclid p w 2 = tangentEquivEuclid p v 0 * (2 * p.zCoord.im) +
        tangentEquivEuclid p v 1 * -(2 * p.zCoord.re) := by simp [w, smul_eq_mul]
    have hv_eq : v = w := (tangentEquivEuclid p).injective <| by
      ext i; fin_cases i
      · simp [w]
      · simp [w]
      · change tangentEquivEuclid p v 2 = tangentEquivEuclid p w 2; rw [hw2]; linarith
    rw [hv_eq]; exact P.add_mem (P.smul_mem _ hX) (P.smul_mem _ hY)
  have hP_fin : Module.finrank ℝ ↥P = 2 := by
    have h := standardCRStructure.finrank_realDistribution p
    rwa [CRManifold.CRStructure.realDistribution_def, standardCRStructure_dist] at h
  have hker_fin : Module.finrank ℝ ↥(standardContactForm.kerDistribution p) = 2 := by
    have h := isContactForm_standardContactForm.finrank_kerDistribution_add_one p
    rw [finrank_euclideanSpace_fin] at h; omega
  have hfinP : FiniteDimensional ℝ ↥P := Module.finite_of_finrank_pos (by omega)
  exact (@Submodule.eq_of_le_of_finrank_eq _ _ _ _ _ _ _ hfinP
    hle (hker_fin.trans hP_fin.symm)).symm

/-- For `hk : k ≤ ω`, `(standardCRStructure.ofLe hk).realDistribution` equals `ker ω_ℍ`. -/
theorem realDistribution_standardCRStructure_ofLe_eq_kerDistribution {k : ℕ∞ω} (hk : k ≤ ω) :
    (standardCRStructure.ofLe hk).realDistribution = standardContactForm.kerDistribution := by
  rw [← realDistribution_standardCRStructure_eq_kerDistribution]; funext p
  rw [CRManifold.CRStructure.realDistribution_def, CRManifold.CRStructure.ofLe_dist,
    ← CRManifold.CRStructure.realDistribution_def]

/-- For every `hk : k ≤ ω`, `standardCRStructure.ofLe hk` is strictly pseudoconvex. -/
theorem isStrictlyPseudoconvex_standardCRStructure_ofLe {k : ℕ∞ω} (hk : k ≤ ω) :
    (standardCRStructure.ofLe hk).IsStrictlyPseudoconvex := by
  have hcd : IsContactDistribution (𝓡 3) ∞ standardContactForm.kerDistribution :=
    isContactForm_standardContactForm.isContactDistribution_kerDistribution
  rw [← realDistribution_standardCRStructure_ofLe_eq_kerDistribution hk] at hcd
  rw [CRManifold.CRStructure.isStrictlyPseudoconvex_iff]
  refine ⟨by simp, ⟨?_, hcd.ne_top, hcd.bijective_distributionLeviForm⟩⟩
  simpa using (standardCRStructure.ofLe hk).isContMDiffDistribution_realDistribution

/-- The standard real-analytic CR structure on `CRHeisenberg 1` is strictly pseudoconvex. -/
theorem isStrictlyPseudoconvex_standardCRStructure : standardCRStructure.IsStrictlyPseudoconvex :=
  (show standardCRStructure.ofLe le_rfl = standardCRStructure by ext p : 2; simp) ▸
    isStrictlyPseudoconvex_standardCRStructure_ofLe le_rfl

private lemma mvfderiv_leftXTangent_and_leftYTangent {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) f p) :
    mvfderiv (𝓡 3) f p (leftXTangent p) = leftXC 0 f p ∧
      mvfderiv (𝓡 3) f p (leftYTangent p) = leftYC 0 f p :=
  ⟨by rw [mvfderiv_eq_fderiv_euclidCoords hf, tangentEquivEuclid_leftXTangent,
      leftXC_zero_eq_fderiv_euclidCoords hf, map_add, map_smul, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat],
   by rw [mvfderiv_eq_fderiv_euclidCoords hf, tangentEquivEuclid_leftYTangent,
      leftYC_zero_eq_fderiv_euclidCoords hf, map_sub, map_smul, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]⟩

/-- Evaluation of `CRManifold.complexDirDeriv` along `standardCRGenerator p` via `crZ1 f p`. -/
theorem complexDirDeriv_standardCRGenerator {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) f p) :
    CRManifold.complexDirDeriv (𝓡 3) (standardCRGenerator p) f = crZ1 f p := by
  obtain ⟨hX, hY⟩ := mvfderiv_leftXTangent_and_leftYTangent hf
  have hgen : standardCRGenerator p =
      (2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ[ℝ] leftXTangent p + (-Complex.I) ⊗ₜ[ℝ] leftYTangent p) := by
    rw [standardCRGenerator_def, ← algebraMap_smul ℂ (2⁻¹ : ℝ), sub_eq_add_neg,
      ← TensorProduct.neg_tmul]; simp
  rw [hgen, CRManifold.complexDirDeriv_smul_left, CRManifold.complexDirDeriv_add_left,
    CRManifold.complexDirDeriv_tmul, CRManifold.complexDirDeriv_tmul, hX, hY, crZ1_def, crZ_def]
  ring

/-- Evaluation of `CRManifold.complexDirDeriv` along `tmulConj _ (standardCRGenerator p)` via
`crZBar1 f p`. -/
theorem complexDirDeriv_tmulConj_standardCRGenerator {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) f p) :
    CRManifold.complexDirDeriv (𝓡 3) (tmulConj (TangentSpace (𝓡 3) p) (standardCRGenerator p)) f =
      crZBar1 f p := by
  obtain ⟨hX, hY⟩ := mvfderiv_leftXTangent_and_leftYTangent hf
  have hconj : tmulConj (TangentSpace (𝓡 3) p) (standardCRGenerator p) =
      (2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ[ℝ] leftXTangent p + Complex.I ⊗ₜ[ℝ] leftYTangent p) := by
    rw [standardCRGenerator_def, ← algebraMap_smul ℂ (2⁻¹ : ℝ), map_smulₛₗ, map_sub,
      tmulConj_tmul, tmulConj_tmul]; simp [map_inv₀, map_ofNat, TensorProduct.neg_tmul,
      sub_eq_add_neg]
  rw [hconj, CRManifold.complexDirDeriv_smul_left, CRManifold.complexDirDeriv_add_left,
    CRManifold.complexDirDeriv_tmul, CRManifold.complexDirDeriv_tmul, hX, hY, crZBar1_def,
    crZBar_def]; ring
end StandardContactCR

/-! ### 2. Intrinsic manifold vs. analytic Heisenberg CR equivalences -/
section Equivalences
local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)

/-- On open `U ⊆ CRHeisenberg 1`, intrinsic CR functions coincide with `IsAnalyticCRFunctionOn`. -/
theorem isCRFunctionOn_standardCRStructure_iff {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {f : CRHeisenberg 1 → ℂ} :
    CRManifold.IsCRFunctionOn (𝓡 3) standardCRStructure U f ↔ IsAnalyticCRFunctionOn U f := by
  rw [CRManifold.isCRFunctionOn_iff, isAnalyticCRFunctionOn_iff]
  refine and_congr_right fun hf ↦ forall₂_congr fun p hp ↦ ?_
  have hfd := ((hf p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero
  rw [standardCRStructure_conjDist, ← complexDirDeriv_tmulConj_standardCRGenerator hfd]
  refine ⟨fun h ↦ h _ (Submodule.mem_span_singleton_self _), fun h w hw ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [CRManifold.complexDirDeriv_smul_left, h, mul_zero]

/-- Global CR functions on `CRHeisenberg 1` coincide with `IsAnalyticCRFunctionOn Set.univ`. -/
theorem isCRFunction_standardCRStructure_iff {f : CRHeisenberg 1 → ℂ} :
    CRManifold.IsCRFunction (𝓡 3) standardCRStructure f ↔ IsAnalyticCRFunctionOn Set.univ f := by
  rw [← CRManifold.isCRFunctionOn_univ, isCRFunctionOn_standardCRStructure_iff isOpen_univ]

private lemma eq_of_forall_complexDirDeriv_eq {q : CRHeisenberg 1}
    {w₁ w₂ : ℂ ⊗[ℝ] TangentSpace (𝓡 3) q}
    (h : ∀ F : CRHeisenberg 1 → ℂ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) F q →
      CRManifold.complexDirDeriv (𝓡 3) w₁ F = CRManifold.complexDirDeriv (𝓡 3) w₂ F) : w₁ = w₂ := by
  let clm (i : Fin 3) : Euclid3 →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ)
  let fc : Fin 3 → CRHeisenberg 1 → ℂ := fun i r ↦ clm i (euclidCoords 1 r)
  have hfc (i : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fc i) q :=
    ((clm i).contDiff.contMDiff.comp (contMDiff_euclidCoords 1 1)).mdifferentiable one_ne_zero q
  have heval (i : Fin 3) (w : ℂ ⊗[ℝ] TangentSpace (𝓡 3) q) :
      CRManifold.complexDirDeriv (𝓡 3) w (fc i) =
        (tangentEquivEuclid q (realPart (TangentSpace (𝓡 3) q) w) i : ℂ) + Complex.I *
          (tangentEquivEuclid q (imaginaryPart (TangentSpace (𝓡 3) q) w) i : ℂ) := by
    have hmv (v : TangentSpace (𝓡 3) q) :
        mvfderiv (𝓡 3) (fc i) q v = (tangentEquivEuclid q v i : ℂ) := by
      change mvfderiv (𝓡 3) (clm i ∘ euclidCoords 1) q v = _
      rw [ContinuousLinearMap.mvfderiv_comp_apply _
        ((contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero q) v, mvfderiv_euclidCoords_one]
      rfl
    conv_lhs => rw [← one_tmul_realPart_add_I_tmul_imaginaryPart (TangentSpace (𝓡 3) q) w]
    rw [CRManifold.complexDirDeriv_one_tmul_add_I_tmul, hmv, hmv]
  apply complexification_ext <;> apply (tangentEquivEuclid q).injective <;> ext i
  · simpa [heval] using congrArg Complex.re (h (fc i) (hfc i))
  · simpa [heval] using congrArg Complex.im (h (fc i) (hfc i))

/-- Along an analytic CR map `g` on open `U`, `complexMfderiv` scales `standardCRGenerator p` by
`crZ1 (zCoord ∘ g) p`. -/
theorem complexMfderiv_standardCRGenerator_of_isAnalyticCRMapOn {U : Set (CRHeisenberg 1)}
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg : IsAnalyticCRMapOn U g) (hU : IsOpen U)
    {p : CRHeisenberg 1} (hp : p ∈ U) :
    CRManifold.complexMfderiv (𝓡 3) (𝓡 3) g p (standardCRGenerator p) =
      crZ1 (zCoord ∘ g) p • standardCRGenerator (g p) := by
  have hgd := ((hg.1 p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero
  refine eq_of_forall_complexDirDeriv_eq fun F hF ↦ ?_
  rw [← CRManifold.complexDirDeriv_comp (𝓡 3) (𝓡 3) hF hgd,
    complexDirDeriv_standardCRGenerator (hF.comp p hgd), hg.crZ1_comp hU hp hF,
    CRManifold.complexDirDeriv_smul_left, complexDirDeriv_standardCRGenerator hF, mul_comm]

/-- On open `U ⊆ CRHeisenberg 1`, intrinsic CR self-maps coincide with `IsAnalyticCRMapOn`. -/
theorem isCRMapOn_standardCRStructure_iff {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} :
    CRManifold.IsCRMapOn (𝓡 3) (𝓡 3) standardCRStructure standardCRStructure U g ↔
      IsAnalyticCRMapOn U g := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ CRManifold.isCRMapOn_iff.mpr ⟨hg.1, fun p hp ↦ ?_⟩⟩
  · have hz := (isCRFunctionOn_standardCRStructure_iff isOpen_univ).mpr
      (isAnalyticCRFunctionOn_zCoord Set.univ)
    have hu := (isCRFunctionOn_standardCRStructure_iff isOpen_univ).mpr
      (isAnalyticCRFunctionOn_complexPotential Set.univ)
    exact ⟨(CRManifold.isCRMapOn_iff.mp hg).1, ((isCRFunctionOn_standardCRStructure_iff hU).mp
      (hz.comp_isCRMapOn hg hU isOpen_univ (mapsTo_univ g U))).2,
      ((isCRFunctionOn_standardCRStructure_iff hU).mp
        (hu.comp_isCRMapOn hg hU isOpen_univ (mapsTo_univ g U))).2⟩
  · rw [standardCRStructure_dist, standardCRStructure_dist, Submodule.map_span, Set.image_singleton,
      Submodule.span_singleton_le_iff_mem,
      complexMfderiv_standardCRGenerator_of_isAnalyticCRMapOn hg hU hp]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Global CR self-maps of `CRHeisenberg 1` coincide with `IsAnalyticCRMapOn Set.univ`. -/
theorem isCRMap_standardCRStructure_iff {g : CRHeisenberg 1 → CRHeisenberg 1} :
    CRManifold.IsCRMap (𝓡 3) (𝓡 3) standardCRStructure standardCRStructure g ↔
      IsAnalyticCRMapOn Set.univ g := by
  rw [← CRManifold.isCRMapOn_univ, isCRMapOn_standardCRStructure_iff isOpen_univ]

/-- On open `s ⊆ ℝ`, intrinsic Legendrian curves in `CRHeisenberg 1` coincide with
`IsAnalyticLegendrianOn`. -/
theorem isLegendrianCurveOn_standardCRStructure_iff {s : Set ℝ} (hs : IsOpen s)
    {γ : ℝ → CRHeisenberg 1} :
    CRManifold.IsLegendrianCurveOn (𝓡 3) standardCRStructure s γ ↔ IsAnalyticLegendrianOn s γ := by
  have hreg : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 γ s ↔
      ContDiffOn ℝ 1 (zCoord ∘ γ) s ∧ ContDiffOn ℝ 1 (CRHeisenberg.vert ∘ γ) s :=
    ⟨fun hγ ↦ ⟨contMDiffOn_iff_contDiffOn.mp ((contMDiff_zCoord (k := 1)).comp_contMDiffOn hγ),
      contMDiffOn_iff_contDiffOn.mp ((contMDiff_vert_one (k := 1)).comp_contMDiffOn hγ)⟩,
     fun ⟨hz, ht⟩ ↦ by
      rw [show γ = (complexProdDiffeomorph 1).symm ∘
        fun u ↦ ((zCoord ∘ γ) u, (CRHeisenberg.vert ∘ γ) u) from
        funext fun u ↦ (mk1_zCoord_vert (γ u)).symm]
      exact (complexProdDiffeomorph 1).symm.contMDiff.comp_contMDiffOn
        (contMDiffOn_iff_contDiffOn.mpr (hz.prodMk ht))⟩
  rw [CRManifold.isLegendrianCurveOn_iff, isAnalyticLegendrianOn_iff, ← and_assoc, hreg]
  refine and_congr_right fun hzc ↦ forall₂_congr fun t ht ↦ ?_
  have hγd := (((hreg.mpr hzc) t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt one_ne_zero
  have hdz := (hzc.1.contDiffAt (hs.mem_nhds ht)).differentiableAt one_ne_zero
  let v : TangentSpace (𝓡 3) (γ t) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)
  let ve : Euclid3 := tangentEquivEuclid (γ t) v
  have hcoord (i : Fin 3) : ve i = deriv (fun u ↦ euclidCoords 1 (γ u) i) t := by
    let gi : CRHeisenberg 1 → ℝ := (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ) ∘ euclidCoords 1
    have hgi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) gi (γ t) :=
      ((EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).contDiff.contMDiff.comp
        (contMDiff_euclidCoords 1 1)).mdifferentiable one_ne_zero (γ t)
    let oneT : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
    have hmv : mvfderiv (𝓡 3) gi (γ t) v = ve i := by
      rw [ContinuousLinearMap.mvfderiv_comp_apply _
        ((contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero _) v, mvfderiv_euclidCoords_one]
      rfl
    exact hmv.symm.trans ((mvfderiv_comp_apply t hgi hγd oneT).symm.trans
      (by rw [mvfderiv_eq_fderiv_apply]; rfl))
  have hv0 : ve 0 = (deriv (zCoord ∘ γ) t).re := by
    rw [hcoord 0, show (fun u ↦ euclidCoords 1 (γ u) 0) = fun u ↦ ((zCoord ∘ γ) u).re by
      funext u; simp]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdz.hasDerivAt).deriv
  have hv1 : ve 1 = (deriv (zCoord ∘ γ) t).im := by
    rw [hcoord 1, show (fun u ↦ euclidCoords 1 (γ u) 1) = fun u ↦ ((zCoord ∘ γ) u).im by
      funext u; simp]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdz.hasDerivAt).deriv
  rw [realDistribution_standardCRStructure_eq_kerDistribution, SmoothForm.mem_kerDistribution,
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) = v from rfl, standardContactForm_apply]
  change ve 2 + 2 * ((γ t).zCoord.re * ve 1 - (γ t).zCoord.im * ve 0) = 0 ↔ _
  rw [hv0, hv1, hcoord 2, show (fun u ↦ euclidCoords 1 (γ u) 2) = CRHeisenberg.vert ∘ γ from rfl,
    show (star (γ t).zCoord * deriv (zCoord ∘ γ) t).im =
      (γ t).zCoord.re * (deriv (zCoord ∘ γ) t).im - (γ t).zCoord.im * (deriv (zCoord ∘ γ) t).re by
      simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
end Equivalences
end CRHeisenberg

/-! ### 3. Spherical CR atlases and induced strictly pseudoconvex CR structures -/
namespace CRManifold
section SphericalAtlas
local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)

/-- A **`C^k` spherical CR atlas** indexed by `ι` on a `C^2` real 3-manifold `M` modeled on `ℝ³`. -/
structure SphericalCRAtlas {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ Euclid3 H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] (k : ℕ∞ω) (ι : Type*) where
  /-- Indexed family of `C^k` spherical CR charts into `CRHeisenberg 1`. -/
  chart : ι → PartialDiffeomorph I (𝓡 3) M (CRHeisenberg 1) k
  /-- The chart sources cover `M`. -/
  cover : (⋃ i, (chart i).source) = Set.univ
  /-- Overlap transitions `(chart j) ∘ (chart i).symm` are analytic CR maps. -/
  transition_cr : ∀ i j,
    CRHeisenberg.IsAnalyticCRMapOn ((chart i).symm ⁻¹' (chart j).source ∩ (chart i).target)
      ((chart j) ∘ (chart i).symm)

namespace SphericalCRAtlas
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Euclid3 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {k k' : ℕ∞ω} {ι : Type*}

/-- Every point `x : M` belongs to the source of at least one chart in `A`. -/
theorem exists_mem_source (A : SphericalCRAtlas I M k ι) (x : M) :
    ∃ i : ι, x ∈ (A.chart i).source := mem_iUnion.mp (A.cover.symm ▸ mem_univ x)

/-- Overlap transition `C^k` partial diffeomorphism `(A.chart i).symm.trans (A.chart j)`. -/
def transitionPartialDiffeomorph (A : SphericalCRAtlas I M k ι) (i j : ι) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (CRHeisenberg 1) (CRHeisenberg 1) k :=
  (A.chart i).symm.trans (A.chart j)

/-- Image of `(A.chart i).source ∩ (A.chart j).source` under `A.chart i`. -/
theorem image_source_inter_eq (A : SphericalCRAtlas I M k ι) (i j : ι) :
    (A.chart i) '' ((A.chart i).source ∩ (A.chart j).source) =
      (A.chart i).symm ⁻¹' (A.chart j).source ∩ (A.chart i).target := by
  ext p; exact ⟨fun ⟨x, ⟨hxi, hxj⟩, hpx⟩ ↦ hpx ▸
    ⟨by simpa [(A.chart i).left_inv hxi] using hxj, (A.chart i).map_source hxi⟩,
    fun ⟨hpj, hpi⟩ ↦ ⟨(A.chart i).symm p, ⟨(A.chart i).map_target hpi, hpj⟩,
      (A.chart i).right_inv hpi⟩⟩

/-- Openness of `(A.chart i).symm ⁻¹' (A.chart j).source ∩ (A.chart i).target`. -/
theorem isOpen_overlap (A : SphericalCRAtlas I M k ι) (i j : ι) :
    IsOpen ((A.chart i).symm ⁻¹' (A.chart j).source ∩ (A.chart i).target) := by
  rw [inter_comm]; exact (A.transitionPartialDiffeomorph i j).open_source

/-- Every transition partial diffeomorphism of `A` is an intrinsic CR map on its source. -/
theorem isCRMapOn_transition (A : SphericalCRAtlas I M k ι) (i j : ι) :
    IsCRMapOn (𝓡 3) (𝓡 3) CRHeisenberg.standardCRStructure CRHeisenberg.standardCRStructure
      (A.transitionPartialDiffeomorph i j).source (A.transitionPartialDiffeomorph i j) := by
  rw [CRHeisenberg.isCRMapOn_standardCRStructure_iff
    (A.transitionPartialDiffeomorph i j).open_source]
  have hsrc : (A.transitionPartialDiffeomorph i j).source =
      (A.chart i).symm ⁻¹' (A.chart j).source ∩ (A.chart i).target := by
    rw [transitionPartialDiffeomorph, PartialDiffeomorph.trans_source, inter_comm]; rfl
  rw [hsrc, show (A.transitionPartialDiffeomorph i j : CRHeisenberg 1 → CRHeisenberg 1) =
    (A.chart j) ∘ (A.chart i).symm from PartialDiffeomorph.coe_trans _ _]
  exact A.transition_cr i j

/-- Chart-independence of the pulled-back `(1, 0)`-subspace on chart overlaps when `k ≠ 0`. -/
theorem comap_dist_eq_of_mem_source (A : SphericalCRAtlas I M k ι) (hk : k ≠ 0) {i j : ι} {x : M}
    (hxi : x ∈ (A.chart i).source) (hxj : x ∈ (A.chart j).source) :
    (CRHeisenberg.standardCRStructure.dist (A.chart i x)).comap
        (complexMfderiv I (𝓡 3) (A.chart i) x) =
      (CRHeisenberg.standardCRStructure.dist (A.chart j x)).comap
        (complexMfderiv I (𝓡 3) (A.chart j) x) := by
  let g := A.transitionPartialDiffeomorph i j; let p := A.chart i x
  have hp : p ∈ g.source :=
    ⟨(A.chart i).map_source hxi, by simpa [p, (A.chart i).left_inv hxi] using hxj⟩
  have hgp : g p = A.chart j x := by
    simp only [g, transitionPartialDiffeomorph, PartialDiffeomorph.trans_toPartialEquiv]
    exact congrArg (A.chart j) ((A.chart i).left_inv hxi)
  have hmap := g.map_dist_eq_of_isCRMapOn hk (A.isCRMapOn_transition i j) hp
  let ec : CRHeisenberg 1 → Euclid3 := CRHeisenberg.euclidCoords 1
  have hec (q : CRHeisenberg 1) : MDifferentiableAt (𝓡 3) (𝓡 3) ec q :=
    (CRHeisenberg.contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero q
  have hmf (v : TangentSpace I x) :
      CRHeisenberg.tangentEquivEuclid (A.chart j x) (mfderiv I (𝓡 3) (A.chart j) x v) =
        CRHeisenberg.tangentEquivEuclid (g p)
          (mfderiv (𝓡 3) (𝓡 3) g p (mfderiv I (𝓡 3) (A.chart i) x v)) := by
    have hev : (ec ∘ A.chart j) =ᶠ[𝓝 x] (ec ∘ g ∘ A.chart i) :=
      eventually_of_mem ((A.chart i).open_source.mem_nhds hxi) fun y hy ↦ by
        simp only [Function.comp_apply, g, transitionPartialDiffeomorph,
          PartialDiffeomorph.coe_trans]
        exact congrArg ec (congrArg (A.chart j) ((A.chart i).left_inv hy)).symm
    have h1 : mvfderiv I (ec ∘ A.chart j) x v =
        CRHeisenberg.tangentEquivEuclid (A.chart j x) (mfderiv I (𝓡 3) (A.chart j) x v) := by
      rw [mvfderiv_comp_apply x (hec _) ((A.chart j).mdifferentiableAt hk hxj) v,
        CRHeisenberg.mvfderiv_euclidCoords_one]
    have h2 : mvfderiv I (ec ∘ g ∘ A.chart i) x v = CRHeisenberg.tangentEquivEuclid (g p)
        (mfderiv (𝓡 3) (𝓡 3) g p (mfderiv I (𝓡 3) (A.chart i) x v)) := by
      rw [show ec ∘ g ∘ A.chart i = ec ∘ (g ∘ A.chart i) from rfl, mvfderiv_comp_apply x (hec _)
          ((g.mdifferentiableAt hk hp).comp x ((A.chart i).mdifferentiableAt hk hxi)) v,
        CRHeisenberg.mvfderiv_euclidCoords_one,
        mfderiv_comp_apply x (g.mdifferentiableAt hk hp) ((A.chart i).mdifferentiableAt hk hxi) v]
      rfl
    exact h1.symm.trans ((congrArg (fun L ↦ L v) hev.mvfderiv_eq).trans h2)
  let toE (q : CRHeisenberg 1) : (ℂ ⊗[ℝ] TangentSpace (𝓡 3) q) →ₗ[ℂ] (ℂ ⊗[ℝ] Euclid3) :=
    (CRHeisenberg.tangentEquivEuclid q).toLinearMap.baseChange ℂ
  let frE (q : CRHeisenberg 1) : (ℂ ⊗[ℝ] Euclid3) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace (𝓡 3) q) :=
    (CRHeisenberg.tangentEquivEuclid q).symm.toLinearMap.baseChange ℂ
  have hcmf (u : ℂ ⊗[ℝ] TangentSpace I x) :
      toE (A.chart j x) (complexMfderiv I (𝓡 3) (A.chart j) x u) =
        toE (g p) (complexMfderiv (𝓡 3) (𝓡 3) g p (complexMfderiv I (𝓡 3) (A.chart i) x u)) := by
    induction u using TensorProduct.inductionOn with
    | tmul c v => simp only [toE, complexMfderiv_tmul, LinearMap.baseChange_tmul]
                  exact congrArg (c ⊗ₜ[ℝ] ·) (hmf v)
    | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  have hleftE (q : CRHeisenberg 1) (w : ℂ ⊗[ℝ] TangentSpace (𝓡 3) q) : frE q (toE q w) = w := by
    induction w using TensorProduct.inductionOn with
    | tmul c v => simp [frE, toE]
    | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  ext u; rw [Submodule.mem_comap, Submodule.mem_comap]
  let memDistE (q : CRHeisenberg 1) (w : ℂ ⊗[ℝ] Euclid3) : Prop :=
    frE q w ∈ CRHeisenberg.standardCRStructure.dist q
  have hiff := (congrArg₂ memDistE hgp.symm (hcmf u)).to_iff
  simp only [memDistE, hleftE] at hiff; rw [hiff, ← hmap]
  exact ⟨Submodule.mem_map_of_mem, fun ⟨w, hw, hweq⟩ ↦
    (g.bijective_complexMfderiv hk hp).injective hweq ▸ hw⟩

/-- Canonical choice-free `(1, 0)`-distribution induced on `M` by a spherical CR atlas `A`. -/
def inducedDist (A : SphericalCRAtlas I M k ι) (x : M) : Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x) :=
  ⨅ (i : ι) (_ : x ∈ (A.chart i).source),
    (CRHeisenberg.standardCRStructure.dist (A.chart i x)).comap
      (complexMfderiv I (𝓡 3) (A.chart i) x)

/-- Definitional formula for `CRManifold.SphericalCRAtlas.inducedDist`. -/
theorem inducedDist_def (A : SphericalCRAtlas I M k ι) (x : M) : A.inducedDist x =
    ⨅ (i : ι) (_ : x ∈ (A.chart i).source),
      (CRHeisenberg.standardCRStructure.dist (A.chart i x)).comap
        (complexMfderiv I (𝓡 3) (A.chart i) x) := (rfl)

/-- Pullback characterization of `A.inducedDist x` on any chart containing `x` (`k ≠ 0`). -/
theorem inducedDist_eq_comap (A : SphericalCRAtlas I M k ι) (hk : k ≠ 0) {i : ι} {x : M}
    (hx : x ∈ (A.chart i).source) : A.inducedDist x =
      (CRHeisenberg.standardCRStructure.dist (A.chart i x)).comap
        (complexMfderiv I (𝓡 3) (A.chart i) x) :=
  le_antisymm (iInf₂_le i hx) (le_iInf₂ fun _ hj ↦ (A.comap_dist_eq_of_mem_source hk hx hj).le)

/-- Pushforward characterization of `A.inducedDist x` on any chart containing `x` (`k ≠ 0`). -/
theorem map_inducedDist_eq (A : SphericalCRAtlas I M k ι) (hk : k ≠ 0) {i : ι} {x : M}
    (hx : x ∈ (A.chart i).source) :
    (A.inducedDist x).map (complexMfderiv I (𝓡 3) (A.chart i) x) =
      CRHeisenberg.standardCRStructure.dist (A.chart i x) := by
  rw [A.inducedDist_eq_comap hk hx]
  exact Submodule.map_comap_eq_of_surjective
    ((A.chart i).bijective_complexMfderiv hk hx).surjective _

private lemma inducedDist_exists_local_frame (A : SphericalCRAtlas I M k ι) (hkk' : k' + 1 ≤ k)
    (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ Z : Fin 1 → Π y : M, ℂ ⊗[ℝ] TangentSpace I y,
        (∀ i, CMDiff[U] k' (T% fun y ↦ realPart (TangentSpace I y) (Z i y))) ∧
        (∀ i, CMDiff[U] k' (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z i y))) ∧
        (∀ y ∈ U, LinearIndependent ℂ (fun i ↦ Z i y)) ∧
        (∀ y ∈ U, Submodule.span ℂ (Set.range (fun i ↦ Z i y)) = A.inducedDist y) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
  obtain ⟨i, hx⟩ := A.exists_mem_source x; let φ := A.chart i
  have hφinv (y : M) (hy : y ∈ φ.source) : (mfderivWithin I (𝓡 3) φ φ.source y).IsInvertible := by
    rw [φ.mfderivWithin_source hy]
    exact (φ.isLocalDiffeomorphAt I (𝓡 3) k hy).isInvertible_mfderiv hk0
  have pull (VH : Π q : CRHeisenberg 1, TangentSpace (𝓡 3) q)
      (hVH : ContMDiff (𝓡 3) (𝓡 3).tangent k' (T% VH)) :
      CMDiff[φ.source] k' (T% fun y ↦ VectorField.mpullbackWithin I (𝓡 3) φ VH φ.source y) ∧
        ∀ y ∈ φ.source, mfderiv I (𝓡 3) φ y
          (VectorField.mpullbackWithin I (𝓡 3) φ VH φ.source y) = VH (φ y) := by
    have hVH_on : ContMDiffOn (𝓡 3) (𝓡 3).tangent k' (T% VH) Set.univ := hVH.contMDiffOn
    have h1 := hVH_on.mpullbackWithin_vectorField_inter φ.contMDiffOn
      (fun y hy ↦ hφinv y hy.1) φ.open_source.uniqueMDiffOn hkk'
    rw [preimage_univ, inter_univ] at h1; refine ⟨h1, fun y hy ↦ ?_⟩
    rw [VectorField.mpullbackWithin_apply, φ.mfderivWithin_source hy]
    exact ((φ.isLocalDiffeomorphAt I (𝓡 3) k hy).isInvertible_mfderiv hk0).self_apply_inverse _
  let VX : Π q : CRHeisenberg 1, TangentSpace (𝓡 3) q :=
    fun q ↦ realPart (TangentSpace (𝓡 3) q) (CRHeisenberg.standardCRGenerator q)
  let VY : Π q : CRHeisenberg 1, TangentSpace (𝓡 3) q :=
    fun q ↦ imaginaryPart (TangentSpace (𝓡 3) q) (CRHeisenberg.standardCRGenerator q)
  obtain ⟨hXM, hinvX⟩ := pull VX (CRHeisenberg.contMDiff_realPart_standardCRGenerator k')
  obtain ⟨hYM, hinvY⟩ := pull VY (CRHeisenberg.contMDiff_imaginaryPart_standardCRGenerator k')
  let Z : Fin 1 → Π y : M, ℂ ⊗[ℝ] TangentSpace I y := fun _ y ↦
    (1 : ℂ) ⊗ₜ[ℝ] VectorField.mpullbackWithin I (𝓡 3) φ VX φ.source y +
      Complex.I ⊗ₜ[ℝ] VectorField.mpullbackWithin I (𝓡 3) φ VY φ.source y
  have hZmap (y : M) (hy : y ∈ φ.source) :
      complexMfderiv I (𝓡 3) φ y (Z 0 y) = CRHeisenberg.standardCRGenerator (φ y) := by
    simp only [Z, map_add, complexMfderiv_tmul, hinvX y hy, hinvY y hy, VX, VY]
    exact one_tmul_realPart_add_I_tmul_imaginaryPart _ _
  refine ⟨φ.source, φ.open_source, hx, Z, fun _ ↦ by simpa [Z] using hXM,
    fun _ ↦ by simpa [Z] using hYM,
    fun y hy ↦ linearIndependent_unique_iff.mpr fun h0 ↦
      CRHeisenberg.standardCRGenerator_ne_zero (φ y) (by rw [← hZmap y hy, h0, map_zero]),
    fun y hy ↦ ?_⟩
  apply Submodule.map_injective_of_injective (φ.bijective_complexMfderiv hk0 hy).injective
  rw [A.map_inducedDist_eq hk0 hy, Set.range_unique, Submodule.map_span, Set.image_singleton,
    hZmap y hy, CRHeisenberg.standardCRStructure_dist]

/-- The **induced `C^{k'}` CR structure** of CR dimension `1` on `M` (`1 ≤ k'`, `k' + 1 ≤ k`). -/
def inducedCRStructure (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k) :
    CRStructure I M k' 1 := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
  refine CRStructure.mkOfRankOne hk' A.inducedDist (fun x ↦ ?_) (fun x ↦ ?_)
    (A.inducedDist_exists_local_frame hkk')
  · obtain ⟨i, hx⟩ := A.exists_mem_source x
    rw [(Submodule.equivMapOfInjective _ ((A.chart i).bijective_complexMfderiv hk0 hx).injective
      (A.inducedDist x)).finrank_eq, A.map_inducedDist_eq hk0 hx,
      CRHeisenberg.standardCRStructure.finrank_eq]
  · obtain ⟨i, hx⟩ := A.exists_mem_source x
    rw [Submodule.disjoint_def]; intro u hu hconj; rw [mem_conjSubmodule_iff] at hconj
    have hu' : complexMfderiv I (𝓡 3) (A.chart i) x u ∈
        CRHeisenberg.standardCRStructure.dist (A.chart i x) :=
      A.map_inducedDist_eq hk0 hx ▸ Submodule.mem_map_of_mem hu
    have hconj' : complexMfderiv I (𝓡 3) (A.chart i) x u ∈
        conjSubmodule (CRHeisenberg.standardCRStructure.dist (A.chart i x)) := by
      rw [mem_conjSubmodule_iff, tmulConj_complexMfderiv]
      exact A.map_inducedDist_eq hk0 hx ▸ Submodule.mem_map_of_mem hconj
    exact ((A.chart i).bijective_complexMfderiv hk0 hx).injective (by
      simpa using Submodule.disjoint_def.mp
        (CRHeisenberg.standardCRStructure.disjoint_conj (A.chart i x)) _ hu' hconj')

@[simp] theorem inducedCRStructure_dist (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) : (A.inducedCRStructure hk' hkk').dist = A.inducedDist := by
  unfold inducedCRStructure; rw [CRStructure.mkOfRankOne_dist]

/-- Every chart `A.chart i` pushes forward `(A.inducedCRStructure hk' hkk').dist x` onto
`CRHeisenberg.standardCRStructure.dist (A.chart i x)`. -/
theorem map_inducedCRStructure_dist (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (i : ι) {x : M} (hx : x ∈ (A.chart i).source) :
    ((A.inducedCRStructure hk' hkk').dist x).map (complexMfderiv I (𝓡 3) (A.chart i) x) =
      CRHeisenberg.standardCRStructure.dist (A.chart i x) := by
  rw [A.inducedCRStructure_dist hk' hkk']
  exact A.map_inducedDist_eq (by rintro rfl; simp at hkk') hx

/-- **Uniqueness of the induced CR structure** carried into `standardCRStructure` by `A`. -/
theorem eq_inducedCRStructure_of_map_dist_eq (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) {V : CRStructure I M k' 1}
    (hV : ∀ i : ι, ∀ x ∈ (A.chart i).source,
      (V.dist x).map (complexMfderiv I (𝓡 3) (A.chart i) x) =
        CRHeisenberg.standardCRStructure.dist (A.chart i x)) :
    V = A.inducedCRStructure hk' hkk' := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
  ext x : 2; obtain ⟨i, hx⟩ := A.exists_mem_source x
  apply Submodule.map_injective_of_injective ((A.chart i).bijective_complexMfderiv hk0 hx).injective
  rw [hV i x hx, A.map_inducedCRStructure_dist hk' hkk' i hx]

/-- **Existence and uniqueness of the CR structure induced by a spherical CR atlas**. -/
theorem existsUnique_crStructure (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) : ∃! V : CRStructure I M k' 1, ∀ i : ι, ∀ x ∈ (A.chart i).source,
      (V.dist x).map (complexMfderiv I (𝓡 3) (A.chart i) x) =
        CRHeisenberg.standardCRStructure.dist (A.chart i x) :=
  ⟨A.inducedCRStructure hk' hkk', A.map_inducedCRStructure_dist hk' hkk',
    fun _ hV ↦ A.eq_inducedCRStructure_of_map_dist_eq hk' hkk' hV⟩

/-- **Strict pseudoconvexity of the induced CR structure** (`1 ≤ k'`, `k' + 1 ≤ k`). -/
theorem isStrictlyPseudoconvex_inducedCRStructure (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) : (A.inducedCRStructure hk' hkk').IsStrictlyPseudoconvex := by
  have hk2 : 2 ≤ k := (add_le_add_left hk' 1).trans hkk'
  have hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
  set V := A.inducedCRStructure hk' hkk'
  have hreal_eq : (V.ofLe hk').realDistribution = V.realDistribution := by
    funext x
    rw [CRStructure.realDistribution_def, CRStructure.ofLe_dist, ← CRStructure.realDistribution_def]
  have hdist1 : IsContMDiffDistribution I 1 (Module.finrank ℝ Euclid3 - 1) V.realDistribution := by
    rw [← hreal_eq]; simpa using (V.ofLe hk').isContMDiffDistribution_realDistribution
  have hcd1 : IsContactDistribution I 1 V.realDistribution := by
    have : IsManifold I (1 + 1) M := inferInstanceAs (IsManifold I 2 M)
    rw [isContactDistribution_iff_forall_exists_isContactFormAt hdist1 le_rfl]
    intro x; obtain ⟨i, hx⟩ := A.exists_mem_source x; let φ := A.chart i
    have hφ_cr : IsCRMapOn I (𝓡 3) V CRHeisenberg.standardCRStructure φ.source φ :=
      isCRMapOn_iff.mpr ⟨φ.contMDiffOn.of_le (le_trans (by simp) hk2),
        fun y hy ↦ (A.map_inducedCRStructure_dist hk' hkk' i hy).le⟩
    let α : RoughForm I M ℝ 1 := TauCeti.mpullback I (𝓡 3) φ CRHeisenberg.standardContactForm.val
    have hφ2 : ContMDiffAt I (𝓡 3) 2 φ x :=
      ((φ.contMDiffOn x hx).contMDiffAt (φ.open_source.mem_nhds hx)).of_le hk2
    have hω1 : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Euclid3 [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (Euclid3 [⋀^Fin 1]→L[ℝ] ℝ) y
          (CRHeisenberg.standardContactForm.val y)) (φ x) :=
      CRHeisenberg.standardContactForm.contMDiff.of_le (by simp) (φ x)
    have hbij (y : M) (hy : y ∈ φ.source) : Function.Bijective (mfderiv I (𝓡 3) φ y) :=
      ((φ.isLocalDiffeomorphAt I (𝓡 3) k hy).isInvertible_mfderiv hk0).bijective
    refine ⟨α, (hω1.mpullback_form hφ2 le_rfl).mdifferentiableAt one_ne_zero,
      eventually_of_mem (φ.open_source.mem_nhds hx) fun y hy ↦ ?_, ?_⟩
    · have hmap_real : (V.realDistribution y).map (mfderiv I (𝓡 3) φ y).toLinearMap =
          CRHeisenberg.standardCRStructure.realDistribution (φ y) := by
        have hfin : FiniteDimensional ℝ
            ↥(CRHeisenberg.standardCRStructure.realDistribution (φ y)) :=
          Module.finite_of_finrank_pos (by
            rw [CRHeisenberg.standardCRStructure.finrank_realDistribution]; omega)
        refine @Submodule.eq_of_le_of_finrank_eq _ _ _ _ _ _ _ hfin
          (hφ_cr.map_realDistribution_le hy) ?_
        rw [(Submodule.equivMapOfInjective _ (hbij y hy).injective _).symm.finrank_eq,
          V.finrank_realDistribution, CRHeisenberg.standardCRStructure.finrank_realDistribution]
      ext v
      rw [RoughForm.mem_ker, TauCeti.mpullback_apply,
        show (fun j : Fin 1 ↦ mfderiv I (𝓡 3) φ y (![v] j)) = ![mfderiv I (𝓡 3) φ y v] by
          ext j; fin_cases j; rfl,
        ← SmoothForm.mem_kerDistribution,
        ← CRHeisenberg.realDistribution_standardCRStructure_eq_kerDistribution, ← hmap_real]
      exact ⟨fun ⟨u, hu, huv⟩ ↦ (hbij y hy).injective huv ▸ hu, Submodule.mem_map_of_mem⟩
    · rw [isContactFormAt_mpullback_iff hφ2 hω1 (hbij x hx)]
      exact SmoothForm.isContactForm_iff_forall_isContactFormAt.mp
        CRHeisenberg.isContactForm_standardContactForm (φ x)
  rw [CRStructure.isStrictlyPseudoconvex_iff]
  exact ⟨by simp, ⟨by simpa using V.isContMDiffDistribution_realDistribution,
    hcd1.ne_top, hcd1.bijective_distributionLeviForm⟩⟩
end SphericalCRAtlas
end SphericalAtlas
end CRManifold

namespace CRHeisenberg
section HeisenbergAtlas
private def idPartialDiffeomorph (k : ℕ∞ω) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (CRHeisenberg 1) (CRHeisenberg 1) k where
  toPartialEquiv := PartialEquiv.refl (CRHeisenberg 1)
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := contMDiffOn_id
  contMDiffOn_invFun := contMDiffOn_id

/-- The **canonical global `C^k` spherical CR atlas** on `CRHeisenberg 1`. -/
def sphericalCRAtlas (k : ℕ∞ω) :
    CRManifold.SphericalCRAtlas (𝓡 3) (CRHeisenberg 1) k Unit where
  chart _ := idPartialDiffeomorph k
  cover := by ext p; simp [idPartialDiffeomorph]
  transition_cr _ _ := IsAnalyticCRMapOn.id _

@[simp] theorem sphericalCRAtlas_chart_apply (k : ℕ∞ω) (u : Unit) (p : CRHeisenberg 1) :
    (sphericalCRAtlas k).chart u p = p := (rfl)

@[simp] theorem sphericalCRAtlas_chart_source (k : ℕ∞ω) (u : Unit) :
    ((sphericalCRAtlas k).chart u).source = Set.univ := (rfl)

/-- Multi-chart `C^k` spherical CR atlas on `CRHeisenberg 1` from an open cover `(U i)_{i : ι}`. -/
def sphericalCRAtlasOfOpenCover {ι : Type*} (k : ℕ∞ω) (U : ι → Set (CRHeisenberg 1))
    (hopen : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ) :
    CRManifold.SphericalCRAtlas (𝓡 3) (CRHeisenberg 1) k ι where
  chart i := (idPartialDiffeomorph k).restrOpen (U i) (hopen i)
  cover := by simpa [idPartialDiffeomorph] using hcover
  transition_cr i j := by
    rw [PartialDiffeomorph.coe_restrOpen, PartialDiffeomorph.symm_toPartialEquiv,
      PartialDiffeomorph.coe_restrOpen_symm]
    exact IsAnalyticCRMapOn.id _

/-- The `C^{k'}` CR structure induced by `sphericalCRAtlas k` equals
`standardCRStructure.ofLe le_top`. -/
@[simp] theorem inducedCRStructure_sphericalCRAtlas {k k' : ℕ∞ω} (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) :
    (sphericalCRAtlas k).inducedCRStructure hk' hkk' = standardCRStructure.ofLe le_top :=
  ((sphericalCRAtlas k).eq_inducedCRStructure_of_map_dist_eq hk' hkk' fun _ p _ ↦ by
    rw [CRManifold.CRStructure.ofLe_dist]
    change (standardCRStructure.dist p).map (CRManifold.complexMfderiv (𝓡 3) (𝓡 3) id p) =
      standardCRStructure.dist p
    simp).symm
end HeisenbergAtlas
end CRHeisenberg
